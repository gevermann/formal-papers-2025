module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Ramos, Anjolina Oliveira, Ruy de
   Queiroz, Tiago de Veras, "A Modular Lean 4 Framework for Confluence and Strong Normalization
   of Lambda Calculi with Products and Sums", arXiv:2512.09280,
   https://arxiv.org/abs/2512.09280. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
import Cslib.Foundations.Relation.Confluence
import Cslib.Foundations.Relation.Termination

/-!
# Generic Abstract Rewriting Systems Framework

This module formalizes Sections 2 and 3 (`sec:prelim`, `sec:framework`) of `arXiv:2512.09280`
directly on top of `Cslib.Foundations.Relation` (`Relation.ReflTransGen`, `Relation.Join`,
`Relation.Diamond`, `Relation.LocallyConfluent`, `Relation.Confluent`, `Relation.Terminating`,
`Relation.Commute`, `Relation.SN`).

## Main definitions

* `Star`, `Joinable`, `OneStepDiamond`, `LocalConfluent`, `Confluent`, `Terminating`,
  `Commute`, `SN`: transparent abbreviations for the canonical `Cslib.Foundations.Relation`
  and `Mathlib.Logic.Relation` predicates.

## Main results

* `diamond_strip`: single-step diamond implies semi-confluence (`main.tex:211-212`).
* `confluent_of_diamond`: one-step diamond property implies confluence (`main.tex:207-209`,
  repaired from local confluence to one-step diamond).
* `not_confluent_of_locallyConfluent`: 4-element counterexample showing that local confluence
  alone (the literal `Diamond` definition of `main.tex:174, 181-193`) does not imply confluence.
* `newman`: Newman's lemma (`main.tex:218-220`).
* `hindley_rosen`: Hindley-Rosen lemma (`main.tex:228-230`).
-/

public section

namespace Papers.arxiv_2512_09280.Rewriting

/-- Reflexive-transitive closure of a binary relation (`Star` in `main.tex:188-190`). -/
public abbrev Star {α : Type*} (r : α → α → Prop) : α → α → Prop :=
  Relation.ReflTransGen r

/-- Multi-step joinability (`Joinable` in `main.tex:173`). -/
public abbrev Joinable {α : Type*} (r : α → α → Prop) : α → α → Prop :=
  Relation.Join (Relation.ReflTransGen r)

/-- One-step diamond property (`Relation.Diamond` in `Cslib.Foundations.Relation.Defs`). -/
public abbrev OneStepDiamond {α : Type*} (r : α → α → Prop) : Prop :=
  Relation.Diamond r

/-- Local confluence (`Diamond` / `LocalConfluent` in `main.tex:174, 192-193`). -/
public abbrev LocalConfluent {α : Type*} (r : α → α → Prop) : Prop :=
  Relation.LocallyConfluent r

/-- Confluence (`Confluent` in `main.tex:175, 195-196`). -/
public abbrev Confluent {α : Type*} (r : α → α → Prop) : Prop :=
  Relation.Confluent r

/-- Termination / well-foundedness of the reverse reduction (`main.tex:176`). -/
public abbrev Terminating {α : Type*} (r : α → α → Prop) : Prop :=
  Relation.Terminating r

/-- Strong normalization of an element (`SN` in `Cslib.Foundations.Relation.Defs`). -/
public abbrev SN {α : Type*} (r : α → α → Prop) : α → Prop :=
  Relation.SN r

/-- Commutation of two abstract rewriting relations (`main.tex:228-230`). -/
public abbrev Commute {α : Type*} (r s : α → α → Prop) : Prop :=
  Relation.Commute r s

/-- Strip lemma: one-step diamond implies semi-confluence (`main.tex:211-212`). -/
public theorem diamond_strip {α : Type*} {r : α → α → Prop}
    (hd : OneStepDiamond r) : Relation.SemiConfluent r :=
  hd.to_semiConfluent

/-- Repaired Theorem `confluent_of_diamond` (`main.tex:207-209`): the one-step diamond property
implies confluence. -/
public theorem confluent_of_diamond {α : Type*} {r : α → α → Prop}
    (hd : OneStepDiamond r) : Confluent r :=
  hd.to_confluent

/-- Newman's lemma (`main.tex:218-220`): termination and local confluence imply confluence. -/
public theorem newman {α : Type*} {r : α → α → Prop}
    (ht : Terminating r) (hlc : LocalConfluent r) : Confluent r :=
  hlc.terminating_toConfluent ht

/-- Hindley-Rosen lemma (`main.tex:228-230`): the union of two commuting confluent relations is
confluent. -/
public theorem hindley_rosen {α : Type*} {r s : α → α → Prop}
    (hr : Confluent r) (hs : Confluent s) (hcomm : Commute r s) :
    Confluent (r ⊔ s) :=
  hcomm.join_confluent hr hs

/-- Confluence transfers across relations with identical reflexive-transitive closures. -/
public theorem confluent_of_star_eq {α : Type*} {r s : α → α → Prop}
    (heq : ∀ a b, Star r a b ↔ Star s a b) (hs : Confluent s) : Confluent r := by
  intro a b c hab hac
  obtain ⟨d, hbd, hcd⟩ := hs ((heq a b).mp hab) ((heq a c).mp hac)
  exact ⟨d, (heq b d).mpr hbd, (heq c d).mpr hcd⟩

/-- If `r ≤ s ≤ Star r` and `s` has the one-step diamond property, then `r` is confluent. -/
public theorem confluent_of_sandwich_diamond {α : Type*} {r s : α → α → Prop}
    (h1 : ∀ a b, r a b → s a b)
    (h2 : ∀ a b, s a b → Star r a b)
    (hd : OneStepDiamond s) : Confluent r := by
  have heq : ∀ a b, Star r a b ↔ Star s a b := by
    intro a b
    constructor
    · intro h
      exact Relation.ReflTransGen.mono h1 a b h
    · intro h
      induction h with
      | refl => exact .refl
      | tail _ hstep ih => exact ih.trans (h2 _ _ hstep)
  intro a b c hab hac
  exact confluent_of_star_eq heq (confluent_of_diamond hd) hab hac

/-- Normal forms in a confluent system are unique. -/
public theorem unique_normal_form {α : Type*} {r : α → α → Prop}
    (hc : Confluent r) {a b c : α}
    (hab : Star r a b) (hac : Star r a c)
    (hb : Relation.Normal r b) (hc_norm : Relation.Normal r c) : b = c := by
  obtain ⟨d, hbd, hcd⟩ := hc hab hac
  have h1 : b = d := by
    cases hbd using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hstep _ _ => exact False.elim (hb ⟨_, hstep⟩)
  have h2 : c = d := by
    cases hcd using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hstep _ _ => exact False.elim (hc_norm ⟨_, hstep⟩)
  exact h1.trans h2.symm

/-- Classic 4-state non-terminating relation (`0 ↔ 1`, `0 → 2`, `1 → 3`) used to refute the
literal claim `LocalConfluent r → Confluent r` of `main.tex:174, 181-193, 207-209`. -/
public inductive CounterRel : Fin 4 → Fin 4 → Prop where
  /-- Edge `0 → 1`. -/
  | step01 : CounterRel 0 1
  /-- Edge `1 → 0`. -/
  | step10 : CounterRel 1 0
  /-- Edge `0 → 2`. -/
  | step02 : CounterRel 0 2
  /-- Edge `1 → 3`. -/
  | step13 : CounterRel 1 3

private lemma counterRel_star_two {x : Fin 4} (h : Star CounterRel 2 x) : x = 2 := by
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hstep _ _ => cases hstep

private lemma counterRel_star_three {x : Fin 4} (h : Star CounterRel 3 x) : x = 3 := by
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hstep _ _ => cases hstep

/-- Counterexample to the literal statement of Theorem `confluent_of_diamond` in
`main.tex:174, 181-193, 207-209`: local confluence alone does not imply confluence without
termination (or strengthening local confluence to the one-step diamond property). -/
public theorem not_confluent_of_locallyConfluent :
    ∃ (α : Type) (r : α → α → Prop), LocalConfluent r ∧ ¬ Confluent r := by
  refine ⟨Fin 4, CounterRel, ?_, ?_⟩
  · intro a b c hab hac
    cases hab <;> cases hac
    · exact ⟨1, .refl, .refl⟩
    · exact ⟨2, Relation.ReflTransGen.trans (.single .step10) (.single .step02), .refl⟩
    · exact ⟨0, .refl, .refl⟩
    · exact ⟨3, Relation.ReflTransGen.trans (.single .step01) (.single .step13), .refl⟩
    · exact ⟨2, .refl, Relation.ReflTransGen.trans (.single .step10) (.single .step02)⟩
    · exact ⟨2, .refl, .refl⟩
    · exact ⟨3, .refl, Relation.ReflTransGen.trans (.single .step01) (.single .step13)⟩
    · exact ⟨3, .refl, .refl⟩
  · intro hconf
    have h02 : Star CounterRel 0 2 := .single .step02
    have h03 : Star CounterRel 0 3 :=
      Relation.ReflTransGen.trans (.single .step01) (.single .step13)
    obtain ⟨d, h2d, h3d⟩ := hconf h02 h03
    have hd2 : d = 2 := counterRel_star_two h2d
    have hd3 : d = 3 := counterRel_star_three h3d
    have h23 : (2 : Fin 4) = 3 := hd2.symm.trans hd3
    exact absurd h23 (by decide)

/-- Non-vacuity witness for `confluent_of_diamond`, `newman`, and `hindley_rosen` on a
non-degenerate finite transition system on `Fin 3`. -/
public theorem framework_nonvacuity_witness :
    ∃ r s : Fin 3 → Fin 3 → Prop,
      (∃ a b, r a b ∧ a ≠ b) ∧
      (∃ a b, s a b ∧ a ≠ b) ∧
      Terminating r ∧ LocalConfluent r ∧ Confluent r ∧
      Confluent s ∧ Commute r s ∧ Confluent (r ⊔ s) := by
  let r : Fin 3 → Fin 3 → Prop := fun a b ↦ a = 0 ∧ b = 1
  let s : Fin 3 → Fin 3 → Prop := fun a b ↦ a = 1 ∧ b = 2
  have hr_term : Terminating r := by
    refine InvImage.wf (fun x : Fin 3 ↦ 3 - x.val) Nat.lt_wfRel.wf |>.mono ?_
    intro a b hab
    rcases hab with ⟨rfl, rfl⟩
    change 3 - 1 < 3 - 0
    omega
  have hr_lc : LocalConfluent r := by
    rintro a b c ⟨rfl, rfl⟩ ⟨_, rfl⟩
    exact ⟨1, .refl, .refl⟩
  have hr_conf : Confluent r := newman hr_term hr_lc
  have hs_term : Terminating s := by
    refine InvImage.wf (fun x : Fin 3 ↦ 3 - x.val) Nat.lt_wfRel.wf |>.mono ?_
    intro a b hab
    rcases hab with ⟨rfl, rfl⟩
    change 3 - 2 < 3 - 1
    omega
  have hs_lc : LocalConfluent s := by
    rintro a b c ⟨rfl, rfl⟩ ⟨_, rfl⟩
    exact ⟨2, .refl, .refl⟩
  have hs_conf : Confluent s := newman hs_term hs_lc
  have hcomm : Commute r s := by
    intro a b c hab hac
    cases hab using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨c, hac, .refl⟩
    | head hstep hrest _ =>
      rcases hstep with ⟨rfl, rfl⟩
      cases hac using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨b, .refl, .head ⟨rfl, rfl⟩ hrest⟩
      | head hstep2 _ _ => exact False.elim (by cases hstep2.1)
  refine ⟨r, s, ⟨0, 1, ⟨rfl, rfl⟩, by decide⟩, ⟨1, 2, ⟨rfl, rfl⟩, by decide⟩,
    hr_term, hr_lc, hr_conf, hs_conf, hcomm, hindley_rosen hr_conf hs_conf hcomm⟩

end Papers.arxiv_2512_09280.Rewriting
