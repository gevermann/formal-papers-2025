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

public import Mathlib.Computability.RegularExpressions
public import Cslib.Foundations.Semantics.LTS.Bisimulation

/-!
# Process-Algebraic Bisimilarity for Regular Expressions (`main.tex:591-691`, Figure 7)

This module formalizes Section 5 of Tobias Kappé's *"On Propositional Program Equivalence
(extended abstract)"* (`arXiv:2507.07480`), directly on Mathlib's `RegularExpression` and
Cslib's `Cslib.LTS.HomBisimilarity`:

- **Figure 7 (`main.tex:593-666`)**: Operational termination (`RegTerm`, $e \downarrow$) and
  labelled transition (`RegStep`, $e \xrightarrow{p} e'$) relations on `RegularExpression A`,
  together with operational adequacy against Mathlib's `RegularExpression.matchEpsilon` and
  `RegularExpression.matches'`.
- **Bisimilarity (`main.tex:672-674`)**: `RegBisimilar` defined via
  `Cslib.LTS.HomBisimilarity` on the Figure 7 LTS `regLTS`, together with the proof that
  bisimilar regular expressions denote the same regular language
  (`regBisimilar_implies_matches'_eq`).
- **Counterexamples (`main.tex:675-677`)**: Explicit separation of language equivalence from
  bisimilarity via left-distributivity $p_1 \cdot (p_2 + p_3)$ vs.
  $p_1 \cdot p_2 + p_1 \cdot p_3$ (`reg_left_distrib_counterexample`) and right-annihilation
  $p_1 \cdot 0$ vs. $0$ (`reg_right_zero_counterexample`).
- **Milner's Equational System (`main.tex:677`)**: `MilnerEquiv` (Kleene algebra without left
  distributivity and without $e \cdot 0 \equiv 0$, with Salomaa's guarded unique fixed point rule)
  and its soundness `milnerEquiv_sound` for `RegBisimilar`.

## Main definitions

- `RegTerm`, `RegStep`, `RegAccepts`: Figure 7 termination, transition, and word acceptance.
- `regLTS`, `IsRegBisim`, `RegBisimilar`: Labelled transition system and bisimilarity on
  regular expressions (`Cslib.LTS.HomBisimilarity`).
- `MilnerEquiv`: Milner's equational proof system for regular-expression bisimilarity.

## Main results

- `regTerm_iff_matchEpsilon`, `regAccepts_iff_mem_matches'`: Operational adequacy of Figure 7.
- `regBisimilar_implies_matches'_eq`: Bisimilarity implies regular-language equality
  (`main.tex:674`).
- `reg_left_distrib_counterexample`: `p₁ · (p₂ + p₃)` and `p₁ · p₂ + p₁ · p₃` have equal
  regular languages yet are not bisimilar whenever `p₂ ≠ p₃` (`main.tex:675-676`).
- `reg_right_zero_counterexample`: `p₁ · 0` and `0` have equal regular languages yet are not
  bisimilar (`main.tex:677`).
- `milnerEquiv_sound`: Soundness of Milner's equational system for `RegBisimilar` (`main.tex:677`).
-/

public section

namespace Papers.arxiv_2507_07480

universe u

/-! ## Figure 7 operational semantics for regular expressions (`main.tex:593-666`) -/

/-- Immediate termination predicate `e ↓` on regular expressions (Figure 7, `main.tex:596-622`). -/
inductive RegTerm {A : Type u} : RegularExpression A → Prop where
  /-- `1 ↓`. -/
  | epsilon : RegTerm .epsilon
  /-- `e ↓ ⟹ e + f ↓`. -/
  | plus_left {e f : RegularExpression A} : RegTerm e → RegTerm (.plus e f)
  /-- `f ↓ ⟹ e + f ↓`. -/
  | plus_right {e f : RegularExpression A} : RegTerm f → RegTerm (.plus e f)
  /-- `e ↓ ∧ f ↓ ⟹ e · f ↓`. -/
  | comp {e f : RegularExpression A} : RegTerm e → RegTerm f → RegTerm (.comp e f)
  /-- `e* ↓`. -/
  | star (e : RegularExpression A) : RegTerm (.star e)

/-- Labelled operational step relation `e —p→ e'` on regular expressions (Figure 7,
`main.tex:624-660`). -/
inductive RegStep {A : Type u} :
    RegularExpression A → A → RegularExpression A → Prop where
  /-- `p —p→ 1`. -/
  | char (p : A) : RegStep (.char p) p .epsilon
  /-- `e —p→ e' ⟹ e + f —p→ e'`. -/
  | plus_left {e f e' : RegularExpression A} {p : A} :
      RegStep e p e' → RegStep (.plus e f) p e'
  /-- `f —p→ f' ⟹ e + f —p→ f'`. -/
  | plus_right {e f f' : RegularExpression A} {p : A} :
      RegStep f p f' → RegStep (.plus e f) p f'
  /-- `e —p→ e' ⟹ e · f —p→ e' · f`. -/
  | comp_left {e f e' : RegularExpression A} {p : A} :
      RegStep e p e' → RegStep (.comp e f) p (.comp e' f)
  /-- `e ↓ ∧ f —p→ f' ⟹ e · f —p→ f'`. -/
  | comp_right {e f f' : RegularExpression A} {p : A} :
      RegTerm e → RegStep f p f' → RegStep (.comp e f) p f'
  /-- `e —p→ e' ⟹ e* —p→ e' · e*`. -/
  | star {e e' : RegularExpression A} {p : A} :
      RegStep e p e' → RegStep (.star e) p (.comp e' (.star e))

@[simp] theorem regTerm_zero {A : Type u} : ¬ RegTerm (0 : RegularExpression A) := by
  intro h; cases h

@[simp] theorem regTerm_one {A : Type u} : RegTerm (1 : RegularExpression A) :=
  .epsilon

@[simp] theorem regTerm_char {A : Type u} (p : A) : ¬ RegTerm (.char p) := by
  intro h; cases h

@[simp] theorem regTerm_add {A : Type u} (e f : RegularExpression A) :
    RegTerm (e + f) ↔ RegTerm e ∨ RegTerm f := by
  constructor
  · intro h
    cases h with
    | plus_left he => exact Or.inl he
    | plus_right hf => exact Or.inr hf
  · rintro (he | hf)
    · exact .plus_left he
    · exact .plus_right hf

@[simp] theorem regTerm_mul {A : Type u} (e f : RegularExpression A) :
    RegTerm (e * f) ↔ RegTerm e ∧ RegTerm f := by
  constructor
  · intro h; cases h with | comp he hf => exact ⟨he, hf⟩
  · rintro ⟨he, hf⟩; exact .comp he hf

@[simp] theorem regTerm_star {A : Type u} (e : RegularExpression A) :
    RegTerm e.star :=
  .star e

/-- `RegTerm e` coincides with Mathlib's `RegularExpression.matchEpsilon`. -/
theorem regTerm_iff_matchEpsilon {A : Type u} (e : RegularExpression A) :
    RegTerm e ↔ e.matchEpsilon = true := by
  induction e with
  | zero => simp [RegularExpression.matchEpsilon, RegularExpression.zero_def]
  | epsilon => simp [RegularExpression.matchEpsilon, RegularExpression.one_def]
  | char p => simp [RegularExpression.matchEpsilon]
  | plus e f ihe ihf =>
    rw [RegularExpression.plus_def, regTerm_add]
    change _ ↔ (e.matchEpsilon || f.matchEpsilon) = true
    simp [ihe, ihf]
  | comp e f ihe ihf =>
    rw [RegularExpression.comp_def, regTerm_mul]
    change _ ↔ (e.matchEpsilon && f.matchEpsilon) = true
    simp [ihe, ihf]
  | star e _ => simp [RegularExpression.matchEpsilon]

/-- Operational termination `RegTerm e` holds iff the empty word `[]` belongs to `e.matches'`. -/
theorem regTerm_iff_nil_mem_matches' {A : Type u} (e : RegularExpression A) :
    RegTerm e ↔ [] ∈ e.matches' := by
  classical
  rw [regTerm_iff_matchEpsilon, ← RegularExpression.rmatch_iff_matches']
  rfl

/-- Operational step adequacy: `(p :: w) ∈ e.matches'` iff `e —p→ e'` for some `e'` with
`w ∈ e'.matches'`. -/
theorem regStep_iff_cons_mem_matches' {A : Type u} (e : RegularExpression A) (p : A) (w : List A) :
    (∃ e', RegStep e p e' ∧ w ∈ e'.matches') ↔ (p :: w) ∈ e.matches' := by
  induction e generalizing w with
  | zero =>
    rw [RegularExpression.zero_def, RegularExpression.matches'_zero]
    exact ⟨fun ⟨_, h, _⟩ ↦ (by cases h), False.elim⟩
  | epsilon =>
    rw [RegularExpression.one_def, RegularExpression.matches'_epsilon]
    exact ⟨fun ⟨_, h, _⟩ ↦ (by cases h), fun h ↦ by
      rw [Language.mem_one] at h
      exact (List.cons_ne_nil p w h).elim⟩
  | char q =>
    rw [RegularExpression.matches'_char]
    constructor
    · rintro ⟨e', h, hw⟩
      cases h
      rw [RegularExpression.one_def, RegularExpression.matches'_epsilon, Language.mem_one] at hw
      subst hw
      rfl
    · intro h
      have h' : p :: w = [q] := h
      simp only [List.cons.injEq] at h'
      rcases h' with ⟨rfl, rfl⟩
      refine ⟨.epsilon, .char p, ?_⟩
      rw [RegularExpression.one_def, RegularExpression.matches'_epsilon, Language.mem_one]
  | plus e f ihe ihf =>
    rw [RegularExpression.plus_def, RegularExpression.matches'_add, Language.mem_add]
    constructor
    · rintro ⟨u, h, hu⟩
      cases h with
      | plus_left he => exact Or.inl ((ihe w).mp ⟨u, he, hu⟩)
      | plus_right hf => exact Or.inr ((ihf w).mp ⟨u, hf, hu⟩)
    · rintro (he | hf)
      · rcases (ihe w).mpr he with ⟨u, hu, hw⟩
        exact ⟨u, .plus_left hu, hw⟩
      · rcases (ihf w).mpr hf with ⟨u, hu, hw⟩
        exact ⟨u, .plus_right hu, hw⟩
  | comp e f ihe ihf =>
    rw [RegularExpression.comp_def, RegularExpression.matches'_mul, Language.mem_mul]
    constructor
    · rintro ⟨u, h, hu⟩
      cases h with
      | comp_left he =>
        rw [RegularExpression.comp_def, RegularExpression.matches'_mul, Language.mem_mul] at hu
        rcases hu with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
        exact ⟨p :: w₁, (ihe w₁).mp ⟨_, he, hw₁⟩, w₂, hw₂, rfl⟩
      | comp_right hterm hf =>
        exact ⟨[], (regTerm_iff_nil_mem_matches' e).mp hterm, p :: w,
          (ihf w).mp ⟨u, hf, hu⟩, rfl⟩
    · rintro ⟨w₁, hw₁, w₂, hw₂, hcat⟩
      cases w₁ with
      | nil =>
        have hterm : RegTerm e := (regTerm_iff_nil_mem_matches' e).mpr hw₁
        have hpw : p :: w = w₂ := hcat.symm
        rw [← hpw] at hw₂
        rcases (ihf w).mpr hw₂ with ⟨f', hf', hw'⟩
        exact ⟨f', .comp_right hterm hf', hw'⟩
      | cons q w₁' =>
        simp only [List.cons_append, List.cons.injEq] at hcat
        rcases hcat with ⟨rfl, rfl⟩
        rcases (ihe w₁').mpr hw₁ with ⟨e', he', hw₁'⟩
        refine ⟨.comp e' f, .comp_left he', ?_⟩
        rw [RegularExpression.comp_def, RegularExpression.matches'_mul, Language.mem_mul]
        exact ⟨w₁', hw₁', w₂, hw₂, rfl⟩
  | star e ihe =>
    rw [RegularExpression.matches'_star]
    constructor
    · rintro ⟨u, h, hu⟩
      cases h with
      | star he =>
        rw [RegularExpression.comp_def, RegularExpression.matches'_mul, Language.mem_mul] at hu
        rcases hu with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
        rw [RegularExpression.matches'_star, Language.mem_kstar] at hw₂
        rcases hw₂ with ⟨L, rfl, hL⟩
        rw [Language.mem_kstar]
        refine ⟨(p :: w₁) :: L, rfl, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hyL
        · exact (ihe w₁).mp ⟨_, he, hw₁⟩
        · exact hL y hyL
    · intro h
      rw [Language.mem_kstar] at h
      rcases h with ⟨L, hcat, hL⟩
      induction L with
      | nil => simp at hcat
      | cons u L ihL =>
        cases u with
        | nil =>
          exact ihL (by simpa using hcat) (fun y hy ↦ hL y (List.mem_cons_of_mem [] hy))
        | cons q u' =>
          simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at hcat
          rcases hcat with ⟨rfl, rfl⟩
          have hu_mem : (p :: u') ∈ e.matches' := hL (p :: u') List.mem_cons_self
          rcases (ihe u').mpr hu_mem with ⟨e', he', hu'⟩
          refine ⟨.comp e' (.star e), .star he', ?_⟩
          rw [RegularExpression.comp_def, RegularExpression.matches'_mul, Language.mem_mul]
          refine ⟨u', hu', L.flatten, ?_, rfl⟩
          rw [RegularExpression.matches'_star, Language.mem_kstar]
          exact ⟨L, rfl, fun y hy ↦ hL y (List.mem_cons_of_mem _ hy)⟩

/-- Operational word acceptance induced by Figure 7 (`RegTerm` and `RegStep`). -/
inductive RegAccepts {A : Type u} : RegularExpression A → List A → Prop where
  | nil {e : RegularExpression A} : RegTerm e → RegAccepts e []
  | cons {e e' : RegularExpression A} {p : A} {w : List A} :
      RegStep e p e' → RegAccepts e' w → RegAccepts e (p :: w)

/-- Figure 7 operational word acceptance coincides with Mathlib's `RegularExpression.matches'`. -/
theorem regAccepts_iff_mem_matches' {A : Type u} (e : RegularExpression A) (w : List A) :
    RegAccepts e w ↔ w ∈ e.matches' := by
  induction w generalizing e with
  | nil =>
    rw [← regTerm_iff_nil_mem_matches']
    exact ⟨fun h ↦ by cases h with | nil ht => exact ht, .nil⟩
  | cons p w ih =>
    rw [← regStep_iff_cons_mem_matches']
    constructor
    · intro h
      cases h with
      | cons hst hacc => exact ⟨_, hst, (ih _).mp hacc⟩
    · rintro ⟨e', hst, hw⟩
      exact .cons hst ((ih e').mpr hw)

/-! ## Bisimilarity via `Cslib.LTS.HomBisimilarity` (`main.tex:672-674`) -/

/-- Labelled transition system (`Cslib.LTS`) induced by Figure 7 (`main.tex:593-666`), with `none`
as the termination sink state and `none : Option A` as the termination label. -/
def regLTS (A : Type u) : Cslib.LTS (Option (RegularExpression A)) (Option A) where
  Tr s μ s' :=
    match s, μ, s' with
    | some e, none, none => RegTerm e
    | some e, some p, some e' => RegStep e p e'
    | _, _, _ => False

@[simp] theorem regLTS_tr_term {A : Type u} (e : RegularExpression A) :
    (regLTS A).Tr (some e) none none ↔ RegTerm e := Iff.rfl

@[simp] theorem regLTS_tr_step {A : Type u} (e e' : RegularExpression A) (p : A) :
    (regLTS A).Tr (some e) (some p) (some e') ↔ RegStep e p e' := Iff.rfl

/-- Direct two-way bisimulation relation on regular expressions under Figure 7. -/
def IsRegBisim {A : Type u} (R : RegularExpression A → RegularExpression A → Prop) : Prop :=
  ∀ e f, R e f →
    (RegTerm e ↔ RegTerm f) ∧
    (∀ p e', RegStep e p e' → ∃ f', RegStep f p f' ∧ R e' f') ∧
    (∀ p f', RegStep f p f' → ∃ e', RegStep e p e' ∧ R e' f')

/-- Characterization of `IsRegBisim`. -/
theorem isRegBisim_iff {A : Type u} {R : RegularExpression A → RegularExpression A → Prop} :
    IsRegBisim R ↔
      ∀ e f, R e f →
        (RegTerm e ↔ RegTerm f) ∧
        (∀ p e', RegStep e p e' → ∃ f', RegStep f p f' ∧ R e' f') ∧
        (∀ p f', RegStep f p f' → ∃ e', RegStep e p e' ∧ R e' f') := Iff.rfl

/-- Milner bisimilarity on regular expressions defined via `Cslib.LTS.HomBisimilarity (regLTS A)`
(`main.tex:672`). -/
def RegBisimilar {A : Type u} (e f : RegularExpression A) : Prop :=
  Cslib.LTS.HomBisimilarity (regLTS A) (some e) (some f)

/-- Reflexivity of `RegBisimilar`. -/
theorem regBisimilar_refl {A : Type u} (e : RegularExpression A) : RegBisimilar e e :=
  Cslib.LTS.HomBisimilarity.refl (some e)

/-- Symmetry of `RegBisimilar`. -/
theorem regBisimilar_symm {A : Type u} {e f : RegularExpression A}
    (h : RegBisimilar e f) : RegBisimilar f e :=
  Cslib.LTS.Bisimilarity.symm h

/-- Transitivity of `RegBisimilar`. -/
theorem regBisimilar_trans {A : Type u} {e f g : RegularExpression A}
    (h₁ : RegBisimilar e f) (h₂ : RegBisimilar f g) : RegBisimilar e g :=
  Cslib.LTS.Bisimilarity.trans h₁ h₂

/-- `RegBisimilar` coincides with the existence of a direct Figure-7 bisimulation `IsRegBisim`. -/
theorem regBisimilar_iff_exists_isRegBisim {A : Type u} (e f : RegularExpression A) :
    RegBisimilar e f ↔ ∃ R, R e f ∧ IsRegBisim R := by
  constructor
  · intro h
    refine ⟨RegBisimilar, h, fun u v huv ↦ ?_⟩
    refine ⟨⟨fun ht ↦ ?_, fun ht ↦ ?_⟩, ?_, ?_⟩
    · rcases Cslib.LTS.Bisimilarity.follow_fst huv
        (μ := none) (s₁' := none) ((regLTS_tr_term u).mpr ht) with ⟨s₂', htr, _⟩
      cases s₂' with
      | none => exact (regLTS_tr_term v).mp htr
      | some _ => exact htr.elim
    · rcases Cslib.LTS.Bisimilarity.follow_snd huv
        (μ := none) (s₂' := none) ((regLTS_tr_term v).mpr ht) with ⟨s₁', htr, _⟩
      cases s₁' with
      | none => exact (regLTS_tr_term u).mp htr
      | some _ => exact htr.elim
    · intro p u' hst
      rcases Cslib.LTS.Bisimilarity.follow_fst huv
        (μ := some p) (s₁' := some u') ((regLTS_tr_step u u' p).mpr hst) with ⟨s₂', htr, hbis⟩
      cases s₂' with
      | none => exact htr.elim
      | some v' => exact ⟨v', (regLTS_tr_step v v' p).mp htr, hbis⟩
    · intro p v' hst
      rcases Cslib.LTS.Bisimilarity.follow_snd huv
        (μ := some p) (s₂' := some v') ((regLTS_tr_step v v' p).mpr hst) with ⟨s₁', htr, hbis⟩
      cases s₁' with
      | none => exact htr.elim
      | some u' => exact ⟨u', (regLTS_tr_step u u' p).mp htr, hbis⟩
  · rintro ⟨R, href, hR⟩
    let R' : Option (RegularExpression A) → Option (RegularExpression A) → Prop := fun s₁ s₂ ↦
      match s₁, s₂ with
      | none, none => True
      | some u, some v => R u v
      | _, _ => False
    have hbis : Cslib.LTS.IsHomBisimulation (regLTS A) R' := by
      intro s₁ s₂ hr μ
      cases s₁ with
      | none =>
        cases s₂ with
        | none => constructor <;> intro s' htr <;> cases htr
        | some _ => exact hr.elim
      | some u =>
        cases s₂ with
        | none => exact hr.elim
        | some v =>
          obtain ⟨hterm, hfwd, hbwd⟩ := hR u v hr
          constructor
          · intro s₁' htr
            cases μ with
            | none =>
              cases s₁' with
              | none => exact ⟨none, (regLTS_tr_term v).mpr (hterm.mp htr), trivial⟩
              | some _ => exact htr.elim
            | some p =>
              cases s₁' with
              | none => exact htr.elim
              | some u' =>
                rcases hfwd p u' htr with ⟨v', hv', hr'⟩
                exact ⟨some v', hv', hr'⟩
          · intro s₂' htr
            cases μ with
            | none =>
              cases s₂' with
              | none => exact ⟨none, (regLTS_tr_term u).mpr (hterm.mpr htr), trivial⟩
              | some _ => exact htr.elim
            | some p =>
              cases s₂' with
              | none => exact htr.elim
              | some v' =>
                rcases hbwd p v' htr with ⟨u', hu', hr'⟩
                exact ⟨some u', hu', hr'⟩
    exact Cslib.LTS.IsBisimulation.le_bisimilarity hbis (some e) (some f) href

/-- **Bisimilarity implies regular language equality (`main.tex:674`)**: if `e` and `f` are
bisimilar under Figure 7, then `e.matches' = f.matches'`. -/
theorem regBisimilar_implies_matches'_eq {A : Type u} {e f : RegularExpression A}
    (h : RegBisimilar e f) : e.matches' = f.matches' := by
  ext w
  rw [← regAccepts_iff_mem_matches', ← regAccepts_iff_mem_matches']
  induction w generalizing e f with
  | nil =>
    rcases (regBisimilar_iff_exists_isRegBisim e f).mp h with ⟨R, hR, hRb⟩
    have hterm := (hRb e f hR).1
    constructor <;> intro hacc <;> cases hacc with | nil ht => exact .nil (by tauto)
  | cons p w ih =>
    rcases (regBisimilar_iff_exists_isRegBisim e f).mp h with ⟨R, hR, hRb⟩
    constructor
    · intro hacc
      cases hacc with
      | cons hst hacc' =>
        rcases (hRb e f hR).2.1 p _ hst with ⟨f', hf', hR'⟩
        have hbis' : RegBisimilar _ f' :=
          (regBisimilar_iff_exists_isRegBisim _ f').mpr ⟨R, hR', hRb⟩
        exact .cons hf' ((ih hbis').mp hacc')
    · intro hacc
      cases hacc with
      | cons hst hacc' =>
        rcases (hRb e f hR).2.2 p _ hst with ⟨e', he', hR'⟩
        have hbis' : RegBisimilar e' _ :=
          (regBisimilar_iff_exists_isRegBisim e' _).mpr ⟨R, hR', hRb⟩
        exact .cons he' ((ih hbis').mpr hacc')

/-! ## Counterexamples separating language equivalence from bisimilarity (`main.tex:675-677`) -/

/-- **Failure of left distributivity for regular-expression bisimilarity (`main.tex:675-676`)**:
for any letters `p₁, p₂, p₃` with `p₂ ≠ p₃`, `p₁ · (p₂ + p₃)` and `p₁ · p₂ + p₁ · p₃` recognize
the same regular language yet are not bisimilar. -/
theorem reg_left_distrib_counterexample {A : Type u} {p₁ p₂ p₃ : A} (hne : p₂ ≠ p₃) :
    (RegularExpression.char p₁ * (RegularExpression.char p₂ + RegularExpression.char p₃)).matches' =
      (RegularExpression.char p₁ * RegularExpression.char p₂ +
        RegularExpression.char p₁ * RegularExpression.char p₃).matches' ∧
    ¬ RegBisimilar
      (RegularExpression.char p₁ * (RegularExpression.char p₂ + RegularExpression.char p₃))
      (RegularExpression.char p₁ * RegularExpression.char p₂ +
        RegularExpression.char p₁ * RegularExpression.char p₃) := by
  constructor
  · simp [mul_add]
  · intro hbis
    rcases (regBisimilar_iff_exists_isRegBisim _ _).mp hbis with ⟨R, hR, hRb⟩
    have hstepL : RegStep
        (.comp (.char p₁) (.plus (.char p₂) (.char p₃))) p₁
        (.comp .epsilon (.plus (.char p₂) (.char p₃))) :=
      .comp_left (.char p₁)
    rcases (hRb _ _ hR).2.1 p₁ _ hstepL with ⟨v, hv, hRv⟩
    have hstep2 : RegStep (.comp .epsilon (.plus (.char p₂) (.char p₃))) p₂ .epsilon :=
      .comp_right .epsilon (.plus_left (.char p₂))
    have hstep3 : RegStep (.comp .epsilon (.plus (.char p₂) (.char p₃))) p₃ .epsilon :=
      .comp_right .epsilon (.plus_right (.char p₃))
    rcases (hRb _ v hRv).2.1 p₂ _ hstep2 with ⟨v₂, hv₂, _⟩
    rcases (hRb _ v hRv).2.1 p₃ _ hstep3 with ⟨v₃, hv₃, _⟩
    cases hv with
    | plus_left hv₁ =>
      cases hv₁ with
      | comp_left hc =>
        cases hc
        cases hv₃ with
        | comp_left he => cases he
        | comp_right _ hc₃ => cases hc₃; exact hne rfl
      | comp_right ht _ => cases ht
    | plus_right hv₁ =>
      cases hv₁ with
      | comp_left hc =>
        cases hc
        cases hv₂ with
        | comp_left he => cases he
        | comp_right _ hc₂ => cases hc₂; exact hne rfl
      | comp_right ht _ => cases ht

/-- **Failure of right annihilation `e · 0 ≡ 0` for bisimilarity (`main.tex:677`)**: for any
letter `p₁`, `p₁ · 0` and `0` recognize the same (empty) regular language yet are not bisimilar. -/
theorem reg_right_zero_counterexample {A : Type u} (p₁ : A) :
    (RegularExpression.char p₁ * 0).matches' = (0 : RegularExpression A).matches' ∧
    ¬ RegBisimilar (RegularExpression.char p₁ * 0) (0 : RegularExpression A) := by
  constructor
  · simp
  · intro hbis
    rcases (regBisimilar_iff_exists_isRegBisim _ _).mp hbis with ⟨R, hR, hRb⟩
    rcases (hRb _ _ hR).2.1 p₁ _ (.comp_left (.char p₁)) with ⟨v, hv, _⟩
    cases hv

/-! ## Milner's equational axiomatization of bisimilarity (`main.tex:677`) -/

/-- Milner's equational proof system for regular-expression bisimilarity (`main.tex:677`):
standard Kleene algebra axioms with left distributivity and right annihilation `e · 0 ≡ 0`
dropped, together with Salomaa's guarded unique fixed point rule (`ufp`). -/
inductive MilnerEquiv {A : Type u} : RegularExpression A → RegularExpression A → Prop where
  | refl (e : RegularExpression A) : MilnerEquiv e e
  | symm {e f : RegularExpression A} : MilnerEquiv e f → MilnerEquiv f e
  | trans {e f g : RegularExpression A} : MilnerEquiv e f → MilnerEquiv f g → MilnerEquiv e g
  | add_congr {e e' f f' : RegularExpression A} :
      MilnerEquiv e e' → MilnerEquiv f f' → MilnerEquiv (e + f) (e' + f')
  | mul_congr {e e' f f' : RegularExpression A} :
      MilnerEquiv e e' → MilnerEquiv f f' → MilnerEquiv (e * f) (e' * f')
  | star_congr {e e' : RegularExpression A} :
      MilnerEquiv e e' → MilnerEquiv e.star e'.star
  | add_assoc (e f g : RegularExpression A) : MilnerEquiv ((e + f) + g) (e + (f + g))
  | add_comm (e f : RegularExpression A) : MilnerEquiv (e + f) (f + e)
  | add_idem (e : RegularExpression A) : MilnerEquiv (e + e) e
  | add_zero (e : RegularExpression A) : MilnerEquiv (e + 0) e
  | mul_assoc (e f g : RegularExpression A) : MilnerEquiv ((e * f) * g) (e * (f * g))
  | one_mul (e : RegularExpression A) : MilnerEquiv (1 * e) e
  | mul_one (e : RegularExpression A) : MilnerEquiv (e * 1) e
  | zero_mul (e : RegularExpression A) : MilnerEquiv (0 * e) 0
  | right_distrib (e f g : RegularExpression A) : MilnerEquiv ((e + f) * g) (e * g + f * g)
  | star_unroll (e : RegularExpression A) : MilnerEquiv e.star (1 + e * e.star)
  | star_loop_peel (e : RegularExpression A) : MilnerEquiv (1 + e).star e.star
  | ufp {e f g : RegularExpression A} :
      ¬ RegTerm e → MilnerEquiv g (e * g + f) → MilnerEquiv g (e.star * f)

private theorem regBisimilar_of_same_behavior {A : Type u} (e f : RegularExpression A)
    (hterm : RegTerm e ↔ RegTerm f)
    (hstep : ∀ p u, RegStep e p u ↔ RegStep f p u) :
    RegBisimilar e f := by
  rw [regBisimilar_iff_exists_isRegBisim]
  refine ⟨fun u v ↦ (u = e ∧ v = f) ∨ u = v, Or.inl ⟨rfl, rfl⟩, fun u v huv ↦ ?_⟩
  rcases huv with ⟨rfl, rfl⟩ | rfl
  · exact ⟨hterm, fun p u' h ↦ ⟨u', (hstep p u').mp h, Or.inr rfl⟩,
      fun p v' h ↦ ⟨v', (hstep p v').mpr h, Or.inr rfl⟩⟩
  · exact ⟨Iff.rfl, fun _ u' h ↦ ⟨u', h, Or.inr rfl⟩, fun _ v' h ↦ ⟨v', h, Or.inr rfl⟩⟩

private theorem regBisimilar_step_spec {A : Type u} {u v : RegularExpression A}
    (h : RegBisimilar u v) :
    (RegTerm u ↔ RegTerm v) ∧
    (∀ p u', RegStep u p u' → ∃ v', RegStep v p v' ∧ RegBisimilar u' v') ∧
    (∀ p v', RegStep v p v' → ∃ u', RegStep u p u' ∧ RegBisimilar u' v') := by
  rcases (regBisimilar_iff_exists_isRegBisim u v).mp h with ⟨S, hS, hSb⟩
  refine ⟨(hSb u v hS).1, fun p u' hu' ↦ ?_, fun p v' hv' ↦ ?_⟩
  · rcases (hSb u v hS).2.1 p u' hu' with ⟨v', hv', hS'⟩
    exact ⟨v', hv', (regBisimilar_iff_exists_isRegBisim u' v').mpr ⟨S, hS', hSb⟩⟩
  · rcases (hSb u v hS).2.2 p v' hv' with ⟨u', hu', hS'⟩
    exact ⟨u', hu', (regBisimilar_iff_exists_isRegBisim u' v').mpr ⟨S, hS', hSb⟩⟩

private theorem regBisimilar_add_congr {A : Type u} {e e' f f' : RegularExpression A}
    (he : RegBisimilar e e') (hf : RegBisimilar f f') : RegBisimilar (e + f) (e' + f') := by
  rw [regBisimilar_iff_exists_isRegBisim]
  refine ⟨fun u v ↦ (u = e + f ∧ v = e' + f') ∨ RegBisimilar u v, Or.inl ⟨rfl, rfl⟩,
    fun u v huv ↦ ?_⟩
  rcases huv with ⟨rfl, rfl⟩ | hbis
  · obtain ⟨hte, hfe, hbe⟩ := regBisimilar_step_spec he
    obtain ⟨htf, hff, hbf⟩ := regBisimilar_step_spec hf
    refine ⟨by simp [hte, htf], fun p u' hst ↦ ?_, fun p v' hst ↦ ?_⟩
    · cases hst with
      | plus_left h =>
        rcases hfe p u' h with ⟨v', hv', hb'⟩
        exact ⟨v', .plus_left hv', Or.inr hb'⟩
      | plus_right h =>
        rcases hff p u' h with ⟨v', hv', hb'⟩
        exact ⟨v', .plus_right hv', Or.inr hb'⟩
    · cases hst with
      | plus_left h =>
        rcases hbe p v' h with ⟨u', hu', hb'⟩
        exact ⟨u', .plus_left hu', Or.inr hb'⟩
      | plus_right h =>
        rcases hbf p v' h with ⟨u', hu', hb'⟩
        exact ⟨u', .plus_right hu', Or.inr hb'⟩
  · obtain ⟨ht, hf', hb'⟩ := regBisimilar_step_spec hbis
    exact ⟨ht, fun p u' h ↦ let ⟨v', hv', h'⟩ := hf' p u' h; ⟨v', hv', Or.inr h'⟩,
      fun p v' h ↦ let ⟨u', hu', h'⟩ := hb' p v' h; ⟨u', hu', Or.inr h'⟩⟩

private theorem regBisimilar_mul_congr {A : Type u} {e e' f f' : RegularExpression A}
    (he : RegBisimilar e e') (hf : RegBisimilar f f') : RegBisimilar (e * f) (e' * f') := by
  rw [regBisimilar_iff_exists_isRegBisim]
  let R : RegularExpression A → RegularExpression A → Prop := fun u v ↦
    RegBisimilar u v ∨ ∃ u₁ v₁, RegBisimilar u₁ v₁ ∧ u = u₁ * f ∧ v = v₁ * f'
  refine ⟨R, Or.inr ⟨e, e', he, rfl, rfl⟩, fun u v huv ↦ ?_⟩
  rcases huv with hbis | ⟨u₁, v₁, h₁, rfl, rfl⟩
  · obtain ⟨ht, hfwd, hbwd⟩ := regBisimilar_step_spec hbis
    exact ⟨ht, fun p u' h ↦ let ⟨v', hv', h'⟩ := hfwd p u' h; ⟨v', hv', Or.inl h'⟩,
      fun p v' h ↦ let ⟨u', hu', h'⟩ := hbwd p v' h; ⟨u', hu', Or.inl h'⟩⟩
  · obtain ⟨ht₁, hf₁, hb₁⟩ := regBisimilar_step_spec h₁
    obtain ⟨ht₂, hf₂, hb₂⟩ := regBisimilar_step_spec hf
    refine ⟨by simp [ht₁, ht₂], fun p u' hst ↦ ?_, fun p v' hst ↦ ?_⟩
    · cases hst with
      | comp_left h =>
        rcases hf₁ p _ h with ⟨v₁', hv₁', h'⟩
        exact ⟨v₁' * f', .comp_left hv₁', Or.inr ⟨_, v₁', h', rfl, rfl⟩⟩
      | comp_right ht h =>
        rcases hf₂ p u' h with ⟨v', hv', h'⟩
        exact ⟨v', .comp_right (ht₁.mp ht) hv', Or.inl h'⟩
    · cases hst with
      | comp_left h =>
        rcases hb₁ p _ h with ⟨u₁', hu₁', h'⟩
        exact ⟨u₁' * f, .comp_left hu₁', Or.inr ⟨u₁', _, h', rfl, rfl⟩⟩
      | comp_right ht h =>
        rcases hb₂ p v' h with ⟨u', hu', h'⟩
        exact ⟨u', .comp_right (ht₁.mpr ht) hu', Or.inl h'⟩

private theorem regBisimilar_star_congr {A : Type u} {e e' : RegularExpression A}
    (he : RegBisimilar e e') : RegBisimilar e.star e'.star := by
  rw [regBisimilar_iff_exists_isRegBisim]
  let R : RegularExpression A → RegularExpression A → Prop := fun u v ↦
    (u = e.star ∧ v = e'.star) ∨ ∃ u₁ v₁, RegBisimilar u₁ v₁ ∧ u = u₁ * e.star ∧ v = v₁ * e'.star
  refine ⟨R, Or.inl ⟨rfl, rfl⟩, fun u v huv ↦ ?_⟩
  obtain ⟨_, hfe, hbe⟩ := regBisimilar_step_spec he
  rcases huv with ⟨rfl, rfl⟩ | ⟨u₁, v₁, h₁, rfl, rfl⟩
  · refine ⟨by simp, fun p u' hst ↦ ?_, fun p v' hst ↦ ?_⟩
    · cases hst with
      | star h =>
        rcases hfe p _ h with ⟨v₁', hv₁', h'⟩
        exact ⟨v₁' * e'.star, .star hv₁', Or.inr ⟨_, v₁', h', rfl, rfl⟩⟩
    · cases hst with
      | star h =>
        rcases hbe p _ h with ⟨u₁', hu₁', h'⟩
        exact ⟨u₁' * e.star, .star hu₁', Or.inr ⟨u₁', _, h', rfl, rfl⟩⟩
  · obtain ⟨ht₁, hf₁, hb₁⟩ := regBisimilar_step_spec h₁
    refine ⟨by simp [ht₁], fun p u' hst ↦ ?_, fun p v' hst ↦ ?_⟩
    · cases hst with
      | comp_left h =>
        rcases hf₁ p _ h with ⟨v₁', hv₁', h'⟩
        exact ⟨v₁' * e'.star, .comp_left hv₁', Or.inr ⟨_, v₁', h', rfl, rfl⟩⟩
      | comp_right ht h =>
        cases h with
        | star hs =>
          rcases hfe p _ hs with ⟨v₁', hv₁', h'⟩
          exact ⟨v₁' * e'.star, .comp_right (ht₁.mp ht) (.star hv₁'), Or.inr ⟨_, v₁', h', rfl, rfl⟩⟩
    · cases hst with
      | comp_left h =>
        rcases hb₁ p _ h with ⟨u₁', hu₁', h'⟩
        exact ⟨u₁' * e.star, .comp_left hu₁', Or.inr ⟨u₁', _, h', rfl, rfl⟩⟩
      | comp_right ht h =>
        cases h with
        | star hs =>
          rcases hbe p _ hs with ⟨u₁', hu₁', h'⟩
          exact ⟨u₁' * e.star, .comp_right (ht₁.mpr ht) (.star hu₁'), Or.inr ⟨u₁', _, h', rfl, rfl⟩⟩

private theorem regBisimilar_mul_assoc {A : Type u} (e f g : RegularExpression A) :
    RegBisimilar ((e * f) * g) (e * (f * g)) := by
  rw [regBisimilar_iff_exists_isRegBisim]
  refine ⟨fun u v ↦ u = v ∨ ∃ a, u = (a * f) * g ∧ v = a * (f * g), Or.inr ⟨e, rfl, rfl⟩,
    fun u v huv ↦ ?_⟩
  rcases huv with rfl | ⟨a, rfl, rfl⟩
  · exact ⟨Iff.rfl, fun _ w h ↦ ⟨w, h, Or.inl rfl⟩, fun _ w h ↦ ⟨w, h, Or.inl rfl⟩⟩
  · refine ⟨by simp [and_assoc], fun p u' hst ↦ ?_, fun p v' hst ↦ ?_⟩
    · cases hst with
      | comp_left h₁ =>
        cases h₁ with
        | comp_left ha => exact ⟨_ * (f * g), .comp_left ha, Or.inr ⟨_, rfl, rfl⟩⟩
        | comp_right ha hf => exact ⟨_ * g, .comp_right ha (.comp_left hf), Or.inl rfl⟩
      | comp_right hacc hg =>
        rw [regTerm_mul] at hacc
        exact ⟨u', .comp_right hacc.1 (.comp_right hacc.2 hg), Or.inl rfl⟩
    · cases hst with
      | comp_left ha => exact ⟨(_ * f) * g, .comp_left (.comp_left ha), Or.inr ⟨_, rfl, rfl⟩⟩
      | comp_right ha hfg =>
        cases hfg with
        | comp_left hf => exact ⟨_ * g, .comp_left (.comp_right ha hf), Or.inl rfl⟩
        | comp_right hf hg => exact ⟨v', .comp_right (.comp ha hf) hg, Or.inl rfl⟩

private inductive MilnerUFPRel {A : Type u} (e f g : RegularExpression A) :
    RegularExpression A → RegularExpression A → Prop where
  | bisim {u v : RegularExpression A} : RegBisimilar u v → MilnerUFPRel e f g u v
  | base : MilnerUFPRel e f g g (e.star * f)
  | mul (a : RegularExpression A) {u v : RegularExpression A} :
      MilnerUFPRel e f g u v → MilnerUFPRel e f g (a * u) (a * v)
  | trans_bisim {u u' v' v : RegularExpression A} :
      RegBisimilar u u' → MilnerUFPRel e f g u' v' → RegBisimilar v' v → MilnerUFPRel e f g u v

private theorem regBisimilar_ufp {A : Type u} {e f g : RegularExpression A}
    (hne : ¬ RegTerm e) (hsol : RegBisimilar g (e * g + f)) :
    RegBisimilar g (e.star * f) := by
  rw [regBisimilar_iff_exists_isRegBisim]
  refine ⟨MilnerUFPRel e f g, .base, fun u v hrel ↦ ?_⟩
  obtain ⟨htsol, hfsol, hbsol⟩ := regBisimilar_step_spec hsol
  induction hrel with
  | bisim h =>
    obtain ⟨ht, hfwd, hbwd⟩ := regBisimilar_step_spec h
    exact ⟨ht, fun p u' hu' ↦ let ⟨v', hv', h'⟩ := hfwd p u' hu'; ⟨v', hv', .bisim h'⟩,
      fun p v' hv' ↦ let ⟨u', hu', h'⟩ := hbwd p v' hv'; ⟨u', hu', .bisim h'⟩⟩
  | base =>
    refine ⟨?_, fun p u' hu' ↦ ?_, fun p v' hv' ↦ ?_⟩
    · rw [htsol, regTerm_add, regTerm_mul, regTerm_mul]
      simp [hne]
    · rcases hfsol p u' hu' with ⟨w, hw, hbw⟩
      cases hw with
      | plus_left h =>
        cases h with
        | comp_left he =>
          exact ⟨(_ * e.star) * f, .comp_left (.star he),
            .trans_bisim hbw (.mul _ .base) (regBisimilar_symm (regBisimilar_mul_assoc _ _ _))⟩
        | comp_right ht _ => exact (hne ht).elim
      | plus_right hf =>
        exact ⟨w, .comp_right (.star e) hf, .bisim hbw⟩
    · cases hv' with
      | comp_left h =>
        cases h with
        | star he =>
          rcases hbsol p _ (.plus_left (.comp_left he)) with ⟨u', hu', hbu⟩
          exact ⟨u', hu',
            .trans_bisim hbu (.mul _ .base) (regBisimilar_symm (regBisimilar_mul_assoc _ _ _))⟩
      | comp_right _ hf =>
        rcases hbsol p v' (.plus_right hf) with ⟨u', hu', hbu⟩
        exact ⟨u', hu', .bisim hbu⟩
  | mul a hrel ih =>
    refine ⟨by simp [ih.1], fun p u' hst ↦ ?_, fun p v' hst ↦ ?_⟩
    · cases hst with
      | comp_left ha => exact ⟨_ * _, .comp_left ha, .mul _ hrel⟩
      | comp_right ht hu' =>
        rcases ih.2.1 p u' hu' with ⟨v', hv', hr'⟩
        exact ⟨v', .comp_right ht hv', hr'⟩
    · cases hst with
      | comp_left ha => exact ⟨_ * _, .comp_left ha, .mul _ hrel⟩
      | comp_right ht hv' =>
        rcases ih.2.2 p v' hv' with ⟨u', hu', hr'⟩
        exact ⟨u', .comp_right ht hu', hr'⟩
  | trans_bisim h₁ _ h₂ ih =>
    obtain ⟨ht₁, hf₁, hb₁⟩ := regBisimilar_step_spec h₁
    obtain ⟨ht₂, hf₂, hb₂⟩ := regBisimilar_step_spec h₂
    refine ⟨ht₁.trans (ih.1.trans ht₂), fun p u₁ hu₁ ↦ ?_, fun p v₁ hv₁ ↦ ?_⟩
    · rcases hf₁ p u₁ hu₁ with ⟨u₂, hu₂, h'₁⟩
      rcases ih.2.1 p u₂ hu₂ with ⟨v₂, hv₂, hr'⟩
      rcases hf₂ p v₂ hv₂ with ⟨v₁, hv₁, h'₂⟩
      exact ⟨v₁, hv₁, .trans_bisim h'₁ hr' h'₂⟩
    · rcases hb₂ p v₁ hv₁ with ⟨v₂, hv₂, h'₂⟩
      rcases ih.2.2 p v₂ hv₂ with ⟨u₂, hu₂, hr'⟩
      rcases hb₁ p u₂ hu₂ with ⟨u₁, hu₁, h'₁⟩
      exact ⟨u₁, hu₁, .trans_bisim h'₁ hr' h'₂⟩

/-- **Soundness of Milner's equational system (`main.tex:677`)**: every equivalence provable in
`MilnerEquiv` holds up to Figure 7 bisimilarity `RegBisimilar`. -/
theorem milnerEquiv_sound {A : Type u} {e f : RegularExpression A}
    (h : MilnerEquiv e f) : RegBisimilar e f := by
  induction h with
  | refl e => exact regBisimilar_refl e
  | symm _ ih => exact regBisimilar_symm ih
  | trans _ _ ih₁ ih₂ => exact regBisimilar_trans ih₁ ih₂
  | add_congr _ _ ih₁ ih₂ => exact regBisimilar_add_congr ih₁ ih₂
  | mul_congr _ _ ih₁ ih₂ => exact regBisimilar_mul_congr ih₁ ih₂
  | star_congr _ ih => exact regBisimilar_star_congr ih
  | add_assoc e f g =>
    exact regBisimilar_of_same_behavior _ _ (by simp [or_assoc]) fun p u ↦
      ⟨fun h ↦ by
        cases h with
        | plus_left h₁ =>
          cases h₁ with
          | plus_left he => exact .plus_left he
          | plus_right hf => exact .plus_right (.plus_left hf)
        | plus_right hg => exact .plus_right (.plus_right hg),
      fun h ↦ by
        cases h with
        | plus_left he => exact .plus_left (.plus_left he)
        | plus_right h₁ =>
          cases h₁ with
          | plus_left hf => exact .plus_left (.plus_right hf)
          | plus_right hg => exact .plus_right hg⟩
  | add_comm e f =>
    exact regBisimilar_of_same_behavior _ _ (by simp [or_comm]) fun p u ↦
      ⟨fun h ↦ by
        cases h with | plus_left h => exact .plus_right h | plus_right h => exact .plus_left h,
      fun h ↦ by
        cases h with | plus_left h => exact .plus_right h | plus_right h => exact .plus_left h⟩
  | add_idem e =>
    exact regBisimilar_of_same_behavior _ _ (by simp) fun p u ↦
      ⟨fun h ↦ by cases h with | plus_left h => exact h | plus_right h => exact h, .plus_left⟩
  | add_zero e =>
    exact regBisimilar_of_same_behavior _ _ (by simp) fun p u ↦
      ⟨fun h ↦ (by cases h with | plus_left h => exact h | plus_right h => cases h),
      .plus_left⟩
  | mul_assoc e f g => exact regBisimilar_mul_assoc e f g
  | one_mul e =>
    exact regBisimilar_of_same_behavior _ _ (by simp) fun p u ↦
      ⟨fun h ↦ (by cases h with | comp_left h₁ => cases h₁ | comp_right _ he => exact he),
      fun h ↦ .comp_right .epsilon h⟩
  | mul_one e =>
    rw [regBisimilar_iff_exists_isRegBisim]
    refine ⟨fun u v ↦ u = v * 1, rfl, fun u v huv ↦ ?_⟩
    subst huv
    refine ⟨by simp, fun p u' hst ↦ ?_, fun p v' hst ↦ ?_⟩
    · cases hst with
      | comp_left hv => exact ⟨_, hv, rfl⟩
      | comp_right _ h₁ => cases h₁
    · exact ⟨v' * 1, .comp_left hst, rfl⟩
  | zero_mul e =>
    exact regBisimilar_of_same_behavior _ _ (by simp) fun p u ↦
      ⟨fun h ↦ (by cases h with | comp_left h₁ => cases h₁ | comp_right ht _ => cases ht),
      fun h ↦ (by cases h)⟩
  | right_distrib e f g =>
    exact regBisimilar_of_same_behavior _ _ (by simp [or_and_right]) fun p u ↦
      ⟨fun h ↦ by
        cases h with
        | comp_left h₁ =>
          cases h₁ with
          | plus_left he => exact .plus_left (.comp_left he)
          | plus_right hf => exact .plus_right (.comp_left hf)
        | comp_right ht hg =>
          rw [regTerm_add] at ht
          rcases ht with he | hf
          · exact .plus_left (.comp_right he hg)
          · exact .plus_right (.comp_right hf hg),
      fun h ↦ by
        cases h with
        | plus_left h₁ =>
          cases h₁ with
          | comp_left he => exact .comp_left (.plus_left he)
          | comp_right ht hg => exact .comp_right (.plus_left ht) hg
        | plus_right h₁ =>
          cases h₁ with
          | comp_left hf => exact .comp_left (.plus_right hf)
          | comp_right ht hg => exact .comp_right (.plus_right ht) hg⟩
  | star_unroll e =>
    exact regBisimilar_of_same_behavior _ _ (by simp) fun p u ↦
      ⟨fun h ↦ by
        cases h with
        | star he => exact .plus_right (.comp_left he),
      fun h ↦ by
        cases h with
        | plus_left h₁ => cases h₁
        | plus_right h₁ =>
          cases h₁ with
          | comp_left he => exact .star he
          | comp_right _ h₂ =>
            cases h₂ with
            | star he => exact .star he⟩
  | star_loop_peel e =>
    rw [regBisimilar_iff_exists_isRegBisim]
    let S₁ : RegularExpression A := (1 + e).star
    let S₂ : RegularExpression A := e.star
    refine ⟨fun u v ↦ (u = S₁ ∧ v = S₂) ∨ ∃ a, u = a * S₁ ∧ v = a * S₂,
      Or.inl ⟨rfl, rfl⟩, fun u v huv ↦ ?_⟩
    have hstep_s : ∀ p a, RegStep S₁ p (a * S₁) ↔ RegStep S₂ p (a * S₂) := by
      intro p a
      constructor
      · intro h
        dsimp only [S₁] at h
        cases h with
        | star h₁ =>
          cases h₁ with
          | plus_left h₂ => cases h₂
          | plus_right he => exact .star he
      · intro h
        dsimp only [S₂] at h
        cases h with
        | star he => exact .star (.plus_right he)
    rcases huv with ⟨rfl, rfl⟩ | ⟨a, rfl, rfl⟩
    · refine ⟨by simp [S₁, S₂], fun p u' hst ↦ ?_, fun p v' hst ↦ ?_⟩
      · dsimp only [S₁] at hst
        cases hst with
        | star h₁ => exact ⟨_ * S₂, (hstep_s p _).mp (.star h₁), Or.inr ⟨_, rfl, rfl⟩⟩
      · dsimp only [S₂] at hst
        cases hst with
        | star he => exact ⟨_ * S₁, (hstep_s p _).mpr (.star he), Or.inr ⟨_, rfl, rfl⟩⟩
    · refine ⟨by simp [S₁, S₂], fun p u' hst ↦ ?_, fun p v' hst ↦ ?_⟩
      · cases hst with
        | comp_left ha => exact ⟨_ * S₂, .comp_left ha, Or.inr ⟨_, rfl, rfl⟩⟩
        | comp_right ht hS =>
          dsimp only [S₁] at hS
          cases hS with
          | star h₁ =>
            exact ⟨_ * S₂, .comp_right ht ((hstep_s p _).mp (.star h₁)), Or.inr ⟨_, rfl, rfl⟩⟩
      · cases hst with
        | comp_left ha => exact ⟨_ * S₁, .comp_left ha, Or.inr ⟨_, rfl, rfl⟩⟩
        | comp_right ht hS =>
          dsimp only [S₂] at hS
          cases hS with
          | star he =>
            exact ⟨_ * S₁, .comp_right ht ((hstep_s p _).mpr (.star he)), Or.inr ⟨_, rfl, rfl⟩⟩
  | ufp hne _ ih => exact regBisimilar_ufp hne ih

end Papers.arxiv_2507_07480

end
