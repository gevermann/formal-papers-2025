module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexader V. Gheorghiu, Tao Gu, "On the
   Logical Content of Knowledge Bases", arXiv:2503.05355, https://arxiv.org/abs/2503.05355.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Logics.Propositional.NaturalDeduction.Basic
public import Papers.arxiv_2503_05355.Semantics
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union

/-!
# Intrinsic Fragment and Hereditary Harrop Logic Programming

This module formalizes the correspondence between the intrinsic fragment of Figure 1 and
propositional hereditary Harrop logic programming in the style of Miller and Harland
(`arXiv:2503.05355`, `main.tex`, line 438).

## Main definitions

- `GoalFormula`: propositional hereditary Harrop goal formulae (`atom`, `and`, `or`, and clause
  implication `D → G` where `D` is a non-empty list of atomic rules / definite clauses).
- `GoalFormula.toFormula`, `ruleToProp`, and `GoalFormula.toProp`: embeddings of goal formulae and
  atomic rules into Figure 1's `Formula` and into `Cslib.Logic.PL.Proposition`.
- `GoalDerives`: operational proof-search semantics for hereditary Harrop logic programming
  (backchaining on atomic rules, conjunction/disjunction goal decomposition, and program
  augmentation for implication).

## Main results

- `goalDerives_atom_iff_derives`: atomic backchaining agrees with atomic-system derivability.
- `intrinsic_supports_basisOmega_iff_goalDerives`,
  `intrinsic_supports_basis1_iff_goalDerives`, and
  `intrinsic_supports_basis2_iff_goalDerives`: exact equivalence between Figure 1's intrinsic
  base-extension semantics and hereditary Harrop operational semantics (`main.tex:438`).
- `derivable_ipl_of_goalDerives`: operational proof-search soundness with respect to
  `Cslib.Logic.PL.IPL`.
-/

public section

universe u

namespace Papers.arxiv_2503_05355

open Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction Cslib.Logic.InferenceSystem

/-- Propositional hereditary Harrop goal formulae (`main.tex:438`): atoms, conjunctions,
disjunctions, and implications `D → G` whose antecedent `D` is a non-empty definite clause
(represented as a non-empty list of atomic rules `r :: rs`). -/
inductive GoalFormula (Atom : Type u) : Type u where
  /-- Atomic goal `P`. -/
  | atom (p : Atom)
  /-- Conjunctive goal `G₁ ∧ G₂`. -/
  | and (g₁ g₂ : GoalFormula Atom)
  /-- Disjunctive goal `G₁ ∨ G₂`. -/
  | or (g₁ g₂ : GoalFormula Atom)
  /-- Hypothetical goal `⟦r :: rs⟧ → G` augmenting the program with rules `r :: rs`. -/
  | imp (r : AtomicRule Atom) (rs : List (AtomicRule Atom)) (g : GoalFormula Atom)

namespace GoalFormula

variable {Atom : Type u}

/-- Embed a hereditary Harrop goal formula into Figure 1's `Formula` using intrinsic connectives
(`→, ∧, ∨`) and $\llbracket - \rrbracket$ on definite clauses. -/
def toFormula : GoalFormula Atom → Formula Atom
  | .atom p => .atom p
  | .and g₁ g₂ => .andI g₁.toFormula g₂.toFormula
  | .or g₁ g₂ => .orI g₁.toFormula g₂.toFormula
  | .imp r rs g =>
      .impI (Formula.conjINonempty (ruleToForm r) (rs.map ruleToForm)) g.toFormula

@[simp]
theorem toFormula_atom (p : Atom) : (GoalFormula.atom p).toFormula = .atom p := by
  simp [toFormula]

@[simp]
theorem toFormula_and (g₁ g₂ : GoalFormula Atom) :
    (GoalFormula.and g₁ g₂).toFormula = .andI g₁.toFormula g₂.toFormula := by
  simp [toFormula]

@[simp]
theorem toFormula_or (g₁ g₂ : GoalFormula Atom) :
    (GoalFormula.or g₁ g₂).toFormula = .orI g₁.toFormula g₂.toFormula := by
  simp [toFormula]

@[simp]
theorem toFormula_imp (r : AtomicRule Atom) (rs : List (AtomicRule Atom)) (g : GoalFormula Atom) :
    (GoalFormula.imp r rs g).toFormula =
      .impI (Formula.conjINonempty (ruleToForm r) (rs.map ruleToForm)) g.toFormula := by
  simp [toFormula]

/-- Predicate asserting that every definite-clause rule occurring in a goal has level at most `n`.
-/
def AllRulesHaveLevel (n : ℕ) : GoalFormula Atom → Prop
  | .atom _ => True
  | .and g₁ g₂ => g₁.AllRulesHaveLevel n ∧ g₂.AllRulesHaveLevel n
  | .or g₁ g₂ => g₁.AllRulesHaveLevel n ∧ g₂.AllRulesHaveLevel n
  | .imp r rs g => (∀ s ∈ r :: rs, s.HasLevel n) ∧ g.AllRulesHaveLevel n

@[simp]
theorem allRulesHaveLevel_atom (n : ℕ) (p : Atom) :
    (GoalFormula.atom p).AllRulesHaveLevel n := by
  simp [AllRulesHaveLevel]

theorem allRulesHaveLevel_and (n : ℕ) (g₁ g₂ : GoalFormula Atom) :
    (GoalFormula.and g₁ g₂).AllRulesHaveLevel n ↔
      g₁.AllRulesHaveLevel n ∧ g₂.AllRulesHaveLevel n := by
  simp [AllRulesHaveLevel]

theorem allRulesHaveLevel_or (n : ℕ) (g₁ g₂ : GoalFormula Atom) :
    (GoalFormula.or g₁ g₂).AllRulesHaveLevel n ↔
      g₁.AllRulesHaveLevel n ∧ g₂.AllRulesHaveLevel n := by
  simp [AllRulesHaveLevel]

theorem allRulesHaveLevel_imp (n : ℕ) (r : AtomicRule Atom) (rs : List (AtomicRule Atom))
    (g : GoalFormula Atom) :
    (GoalFormula.imp r rs g).AllRulesHaveLevel n ↔
      (∀ s ∈ r :: rs, s.HasLevel n) ∧ g.AllRulesHaveLevel n := by
  simp [AllRulesHaveLevel]

private theorem ruleToForm_isIntrinsic (r : AtomicRule Atom) : (ruleToForm r).IsIntrinsic := by
  induction r using AtomicRule.recOnSubrule with
  | step ps c ih =>
    cases ps with
    | nil =>
      rw [ruleToForm_mk_nil]
      exact .atom c
    | cons pr prs =>
      rw [ruleToForm_mk_cons]
      have hconj : ∀ (φ : Formula Atom) (rest : List (Formula Atom)),
          φ.IsIntrinsic → (∀ ψ ∈ rest, ψ.IsIntrinsic) →
          (Formula.conjINonempty φ rest).IsIntrinsic := by
        intro φ rest
        induction rest generalizing φ with
        | nil => intro hφ _; simpa using hφ
        | cons ψ rest ihc =>
          intro hφ hrest
          rw [Formula.conjINonempty_cons]
          exact .andI hφ (ihc ψ (hrest ψ (List.mem_cons_self ..))
            (fun χ hχ ↦ hrest χ (List.mem_cons_of_mem _ hχ)))
      have hprem : ∀ q ∈ pr :: prs, (premiseToForm q).IsIntrinsic := by
        intro q hq
        rcases q with ⟨ds, p⟩
        cases ds with
        | nil =>
          rw [premiseToForm_nil]
          exact .atom p
        | cons s ss =>
          rw [premiseToForm_cons]
          exact .impI (hconj _ _ (ih (s :: ss, p) hq s (List.mem_cons_self ..))
            (fun χ hχ ↦ by
              rcases List.mem_map.mp hχ with ⟨t, ht, rfl⟩
              exact ih (s :: ss, p) hq t (List.mem_cons_of_mem _ ht))) (.atom p)
      exact .impI (hconj _ _ (hprem pr (List.mem_cons_self ..))
        (fun χ hχ ↦ by
          rcases List.mem_map.mp hχ with ⟨q, hq, rfl⟩
          exact hprem q (List.mem_cons_of_mem _ hq))) (.atom c)

/-- Every hereditary Harrop goal embeds into the intrinsic fragment of Figure 1. -/
theorem isIntrinsic_toFormula (g : GoalFormula Atom) : g.toFormula.IsIntrinsic := by
  induction g with
  | atom p => exact .atom p
  | and _ _ ih1 ih2 => exact .andI ih1 ih2
  | or _ _ ih1 ih2 => exact .orI ih1 ih2
  | imp r rs _ ih =>
    have hconj : ∀ (φ : Formula Atom) (rest : List (Formula Atom)),
        φ.IsIntrinsic → (∀ ψ ∈ rest, ψ.IsIntrinsic) →
        (Formula.conjINonempty φ rest).IsIntrinsic := by
      intro φ rest
      induction rest generalizing φ with
      | nil => intro hφ _; simpa using hφ
      | cons ψ rest ihc =>
        intro hφ hrest
        rw [Formula.conjINonempty_cons]
        exact .andI hφ (ihc ψ (hrest ψ (List.mem_cons_self ..))
          (fun χ hχ ↦ hrest χ (List.mem_cons_of_mem _ hχ)))
    refine .impI (hconj _ _ (ruleToForm_isIntrinsic r) ?_) ih
    intro χ hχ
    rcases List.mem_map.mp hχ with ⟨t, _, rfl⟩
    exact ruleToForm_isIntrinsic t

end GoalFormula

/-- Operational proof-search semantics for propositional hereditary Harrop logic programming
(`main.tex:438`, Miller 1989 / Harland 1991): atomic goals proceed by backchaining through rules
in the program `P`, conjunctions and disjunctions decompose goals, and implications augment the
program. -/
inductive GoalDerives {Atom : Type u} : AtomicSystem Atom → GoalFormula Atom → Prop where
  /-- Atomic backchaining on a program rule `r ∈ P`. -/
  | atom {P : AtomicSystem Atom} (r : AtomicRule Atom) (hr : r ∈ P)
      (hprems : ∀ pr ∈ r.premises, GoalDerives (P ∪ {s | s ∈ pr.1}) (.atom pr.2)) :
      GoalDerives P (.atom r.conclusion)
  /-- Conjunctive goal introduction. -/
  | and {P : AtomicSystem Atom} {g₁ g₂ : GoalFormula Atom} :
      GoalDerives P g₁ → GoalDerives P g₂ → GoalDerives P (.and g₁ g₂)
  /-- Disjunctive goal left choice. -/
  | orLeft {P : AtomicSystem Atom} {g₁ g₂ : GoalFormula Atom} :
      GoalDerives P g₁ → GoalDerives P (.or g₁ g₂)
  /-- Disjunctive goal right choice. -/
  | orRight {P : AtomicSystem Atom} {g₁ g₂ : GoalFormula Atom} :
      GoalDerives P g₂ → GoalDerives P (.or g₁ g₂)
  /-- Hypothetical goal execution augmenting the program with `r :: rs`. -/
  | imp {P : AtomicSystem Atom} {r : AtomicRule Atom} {rs : List (AtomicRule Atom)}
      {g : GoalFormula Atom} :
      GoalDerives (P ∪ {s | s ∈ r :: rs}) g → GoalDerives P (.imp r rs g)

/-- Atomic backchaining in `GoalDerives` is equivalent to atomic-system derivability `Derives`. -/
theorem goalDerives_atom_iff_derives {Atom : Type u} (P : AtomicSystem Atom) (p : Atom) :
    GoalDerives P (.atom p) ↔ Derives P ∅ p := by
  constructor
  · intro h
    have hgen : ∀ {Q : AtomicSystem Atom} {g : GoalFormula Atom},
        GoalDerives Q g → ∀ q : Atom, g = .atom q → Derives Q ∅ q := by
      intro Q g hd
      induction hd with
      | atom r hr _ ih =>
        intro q hq
        injection hq with hEq
        subst hEq
        refine Derives.step r (Or.inl hr) fun pr hpr ↦ ?_
        rw [Derives.derives_iff_union]
        have hsub := ih pr hpr pr.2 rfl
        simpa [Set.empty_union] using hsub
      | and _ _ _ _ => intro _ h; cases h
      | orLeft _ _ => intro _ h; cases h
      | orRight _ _ => intro _ h; cases h
      | imp _ _ => intro _ h; cases h
    exact hgen h p rfl
  · intro h
    have hgen : ∀ {P' Γ : AtomicSystem Atom} {q : Atom},
        Derives P' Γ q → GoalDerives (P' ∪ Γ) (.atom q) := by
      intro P' Γ q hd
      induction hd with
      | @step Γ' r hr _ ih =>
        refine GoalDerives.atom r ?_ fun pr hpr ↦ ?_
        · exact hr.elim Or.inl Or.inr
        · rw [Set.union_assoc]
          exact ih pr hpr
    simpa [Set.union_empty] using hgen h

private theorem formToRules_conjINonempty_rules {Atom : Type u}
    (r : AtomicRule Atom) (rs : List (AtomicRule Atom)) :
    formToRules (Formula.conjINonempty (ruleToForm r) (rs.map ruleToForm)) = some (r :: rs) := by
  have h := formToRules_rulesToForm (rs := r :: rs) (List.cons_ne_nil r rs)
  rw [rulesToForm_cons] at h
  exact h

/-- General equivalence between Figure 1's intrinsic base-extension semantics and hereditary Harrop
operational semantics over any basis `𝔖` closed under finite rule extensions (`main.tex:438`). -/
theorem intrinsic_supports_iff_goalDerives {Atom : Type u} {𝔖 : Basis Atom}
    (hclosed : ∀ (Q : AtomicSystem Atom) (rs : List (AtomicRule Atom)),
      Q ∈ 𝔖 → Q ∪ {s | s ∈ rs} ∈ 𝔖)
    {P : AtomicSystem Atom} (hP : P ∈ 𝔖) (g : GoalFormula Atom) :
    Supports 𝔖 P g.toFormula ↔ GoalDerives P g := by
  induction g generalizing P with
  | atom p =>
    rw [GoalFormula.toFormula_atom, supports_atom_iff, goalDerives_atom_iff_derives]
  | and g₁ g₂ ih1 ih2 =>
    rw [GoalFormula.toFormula_and, supports_andI_iff, ih1 hP, ih2 hP]
    exact ⟨fun ⟨h1, h2⟩ ↦ .and h1 h2, fun h ↦ by cases h with | and h1 h2 => exact ⟨h1, h2⟩⟩
  | or g₁ g₂ ih1 ih2 =>
    rw [GoalFormula.toFormula_or, supports_orI_iff, ih1 hP, ih2 hP]
    exact ⟨fun h ↦ h.elim .orLeft .orRight, fun h ↦ by
      cases h with
      | orLeft h1 => exact Or.inl h1
      | orRight h2 => exact Or.inr h2⟩
  | imp r rs g ih =>
    have hmem : P ∪ {s | s ∈ r :: rs} ∈ 𝔖 := hclosed P (r :: rs) hP
    rw [GoalFormula.toFormula_imp,
      supports_impI_iff (formToRules_conjINonempty_rules r rs) hmem, ih hmem]
    exact ⟨.imp, fun h ↦ by cases h with | imp h' => exact h'⟩

/-- Equivalence between Figure 1's intrinsic semantics over $\mathfrak{B}_\omega$ and hereditary
Harrop operational semantics (`main.tex:438`). -/
theorem intrinsic_supports_basisOmega_iff_goalDerives {Atom : Type u}
    (P : AtomicSystem Atom) (g : GoalFormula Atom) :
    Supports (basisOmega Atom) P g.toFormula ↔ GoalDerives P g :=
  intrinsic_supports_iff_goalDerives (fun _ _ _ ↦ mem_basisOmega _) (mem_basisOmega P) g

/-- Equivalence between Figure 1's intrinsic semantics over $\mathfrak{B}_1$ and Horn-clause
operational semantics for first-level programs and goals (`main.tex:438`). -/
theorem intrinsic_supports_basis1_iff_goalDerives {Atom : Type u}
    {P : AtomicSystem Atom} (hP : P ∈ basis1 Atom) {g : GoalFormula Atom}
    (hg : g.AllRulesHaveLevel 1) :
    Supports (basis1 Atom) P g.toFormula ↔ GoalDerives P g := by
  induction g generalizing P with
  | atom p =>
    rw [GoalFormula.toFormula_atom, supports_atom_iff, goalDerives_atom_iff_derives]
  | and g₁ g₂ ih1 ih2 =>
    rw [GoalFormula.toFormula_and, supports_andI_iff, ih1 hP hg.1, ih2 hP hg.2]
    exact ⟨fun ⟨h1, h2⟩ ↦ .and h1 h2, fun h ↦ by cases h with | and h1 h2 => exact ⟨h1, h2⟩⟩
  | or g₁ g₂ ih1 ih2 =>
    rw [GoalFormula.toFormula_or, supports_orI_iff, ih1 hP hg.1, ih2 hP hg.2]
    exact ⟨fun h ↦ h.elim .orLeft .orRight, fun h ↦ by
      cases h with
      | orLeft h1 => exact Or.inl h1
      | orRight h2 => exact Or.inr h2⟩
  | imp r rs g ih =>
    have hmem : P ∪ {s | s ∈ r :: rs} ∈ basis1 Atom :=
      union_mem_basis1 hP (mem_basis1_iff.mpr fun s hs ↦ hg.1 s hs)
    rw [GoalFormula.toFormula_imp,
      supports_impI_iff (formToRules_conjINonempty_rules r rs) hmem, ih hmem hg.2]
    exact ⟨.imp, fun h ↦ by cases h with | imp h' => exact h'⟩

/-- Equivalence between Figure 1's intrinsic semantics over $\mathfrak{B}_2$ and second-level
hereditary Harrop operational semantics (`main.tex:438`). -/
theorem intrinsic_supports_basis2_iff_goalDerives {Atom : Type u}
    {P : AtomicSystem Atom} (hP : P ∈ basis2 Atom) {g : GoalFormula Atom}
    (hg : g.AllRulesHaveLevel 2) :
    Supports (basis2 Atom) P g.toFormula ↔ GoalDerives P g := by
  induction g generalizing P with
  | atom p =>
    rw [GoalFormula.toFormula_atom, supports_atom_iff, goalDerives_atom_iff_derives]
  | and g₁ g₂ ih1 ih2 =>
    rw [GoalFormula.toFormula_and, supports_andI_iff, ih1 hP hg.1, ih2 hP hg.2]
    exact ⟨fun ⟨h1, h2⟩ ↦ .and h1 h2, fun h ↦ by cases h with | and h1 h2 => exact ⟨h1, h2⟩⟩
  | or g₁ g₂ ih1 ih2 =>
    rw [GoalFormula.toFormula_or, supports_orI_iff, ih1 hP hg.1, ih2 hP hg.2]
    exact ⟨fun h ↦ h.elim .orLeft .orRight, fun h ↦ by
      cases h with
      | orLeft h1 => exact Or.inl h1
      | orRight h2 => exact Or.inr h2⟩
  | imp r rs g ih =>
    have hmem : P ∪ {s | s ∈ r :: rs} ∈ basis2 Atom :=
      union_mem_basis2 hP (mem_basis2_iff.mpr fun s hs ↦ hg.1 s hs)
    rw [GoalFormula.toFormula_imp,
      supports_impI_iff (formToRules_conjINonempty_rules r rs) hmem, ih hmem hg.2]
    exact ⟨.imp, fun h ↦ by cases h with | imp h' => exact h'⟩

/-! ### Soundness of Hereditary Harrop Operational Semantics in `Cslib.Logic.PL.IPL` -/

/-- Right-associated conjunction of a non-empty list of `Cslib.Logic.PL.Proposition`s. -/
def propConjNonempty {Atom : Type u} (φ : Proposition Atom) :
    List (Proposition Atom) → Proposition Atom
  | [] => φ
  | ψ :: rest => .and φ (propConjNonempty ψ rest)

private def propConjList {Atom : Type u} (default : Proposition Atom) :
    List (Proposition Atom) → Proposition Atom
  | [] => default
  | φ :: rest => propConjNonempty φ rest

private def ruleToPropAux {Atom : Type u} (r : AtomicRule Atom) : Proposition Atom :=
  match hr : r with
  | .mk [] c => .atom c
  | .mk (pr :: prs) c =>
    let premP (q : {q // q ∈ (pr :: prs)}) : Proposition Atom :=
      match hq : q.1 with
      | ([], p) => .atom p
      | (s :: ss, p) =>
        let rsP : List (Proposition Atom) := (s :: ss).attach.map fun (t : {t // t ∈ (s :: ss)}) ↦
          have : t.1.level < (AtomicRule.mk (pr :: prs) c).level := by
            have hlt := AtomicRule.level_lt_of_mem_premise (r := AtomicRule.mk (pr :: prs) c)
              (p := q.1) (by simp only [AtomicRule.premises_mk]; exact q.2)
              (by rw [hq]; exact t.2)
            omega
          ruleToPropAux t.1
        .imp (propConjList (.atom p) rsP) (.atom p)
    .imp (propConjList (.atom c) ((pr :: prs).attach.map premP)) (.atom c)
termination_by r.level

/-- Translate an atomic rule directly to a `Cslib.Logic.PL.Proposition`
(matching $\llbracket - \rrbracket$). -/
def ruleToProp {Atom : Type u} (r : AtomicRule Atom) : Proposition Atom := ruleToPropAux r

/-- Translate a single premise `(Σ, P)` to a `Cslib.Logic.PL.Proposition`. -/
def premiseToProp {Atom : Type u} : List (AtomicRule Atom) × Atom → Proposition Atom
  | ([], p) => .atom p
  | (s :: ss, p) => .imp (propConjNonempty (ruleToProp s) (ss.map ruleToProp)) (.atom p)

private theorem ruleToProp_mk_nil {Atom : Type u} (c : Atom) :
    ruleToProp (.mk [] c) = .atom c := by
  unfold ruleToProp
  rw [ruleToPropAux.eq_def]

private theorem ruleToProp_mk_cons {Atom : Type u} (pr : List (AtomicRule Atom) × Atom)
    (prs : List (List (AtomicRule Atom) × Atom)) (c : Atom) :
    ruleToProp (.mk (pr :: prs) c) =
      .imp (propConjNonempty (premiseToProp pr) (prs.map premiseToProp)) (.atom c) := by
  unfold ruleToProp
  rw [ruleToPropAux.eq_def]
  dsimp only
  have hmap :
      ((pr :: prs).attach.map fun q ↦
        match hq : q.1 with
        | ([], p) => Proposition.atom p
        | (s :: ss, p) =>
          Proposition.imp
            (propConjList (Proposition.atom p)
              ((s :: ss).attach.map fun t ↦ ruleToPropAux t.1))
            (Proposition.atom p)) = (pr :: prs).map premiseToProp := by
    have hpt : ∀ (q : {q // q ∈ (pr :: prs)}),
        (match hq : q.1 with
          | ([], p) => Proposition.atom p
          | (s :: ss, p) =>
            Proposition.imp
              (propConjList (Proposition.atom p)
                ((s :: ss).attach.map fun t ↦ ruleToPropAux t.1))
              (Proposition.atom p)) = premiseToProp q.1 := by
      rintro ⟨⟨ds, p⟩, hq⟩
      cases ds with
      | nil => rfl
      | cons s ss =>
        simp only [premiseToProp, ruleToProp]
        have hlist :
            (s :: ss).attach.map (fun t ↦ ruleToPropAux t.1) =
              ruleToPropAux s :: ss.map ruleToPropAux := by
          rw [List.map_attach_eq_pmap, List.pmap_eq_map, List.map_cons]
        rw [hlist]
        rfl
    calc
      _ = (pr :: prs).attach.map (fun q ↦ premiseToProp q.1) := by
        apply List.map_congr_left
        intro q _
        exact hpt q
      _ = (pr :: prs).map premiseToProp := by
        rw [List.map_attach_eq_pmap, List.pmap_eq_map]
  rw [hmap, List.map_cons]
  rfl

/-- Translate a hereditary Harrop goal formula to a `Cslib.Logic.PL.Proposition`. -/
def GoalFormula.toProp {Atom : Type u} : GoalFormula Atom → Proposition Atom
  | .atom p => .atom p
  | .and g₁ g₂ => .and g₁.toProp g₂.toProp
  | .or g₁ g₂ => .or g₁.toProp g₂.toProp
  | .imp r rs g => .imp (propConjNonempty (ruleToProp r) (rs.map ruleToProp)) g.toProp

private theorem derivable_propConjNonempty_intro {Atom : Type u} [DecidableEq Atom]
    {Γ : Ctx Atom} {φ : Proposition Atom} {rest : List (Proposition Atom)}
    (h : ∀ ψ ∈ φ :: rest, DerivableIn (ND (IPL Atom)) (Γ ⊢ ψ)) :
    DerivableIn (ND (IPL Atom)) (Γ ⊢ propConjNonempty φ rest) := by
  induction rest generalizing φ with
  | nil => exact h φ (List.mem_cons_self ..)
  | cons ψ rest ih =>
    rcases h φ (List.mem_cons_self ..) with ⟨d1⟩
    rcases ih (fun χ hχ ↦ h χ (List.mem_cons_of_mem _ hχ)) with ⟨d2⟩
    exact ⟨Derivation.andI d1 d2⟩

private theorem derivable_mem_of_propConjNonempty {Atom : Type u} [DecidableEq Atom]
    {Γ : Ctx Atom} {φ : Proposition Atom} {rest : List (Proposition Atom)}
    (hd : DerivableIn (ND (IPL Atom)) (Γ ⊢ propConjNonempty φ rest))
    {ψ : Proposition Atom} (hψ : ψ ∈ φ :: rest) :
    DerivableIn (ND (IPL Atom)) (Γ ⊢ ψ) := by
  induction rest generalizing φ with
  | nil =>
    simp only [List.mem_singleton] at hψ
    subst hψ
    exact hd
  | cons χ rest ih =>
    rcases hd with ⟨d⟩
    rcases List.mem_cons.mp hψ with rfl | hrest
    · exact ⟨Derivation.andE₁ d⟩
    · exact ih ⟨Derivation.andE₂ d⟩ hrest

private theorem derivable_imp_propConjNonempty {Atom : Type u} [DecidableEq Atom]
    {Γ : Ctx Atom} {φ : Proposition Atom} {rest : List (Proposition Atom)} {χ : Proposition Atom}
    (h : DerivableIn (ND (IPL Atom)) ((Γ ∪ (φ :: rest).toFinset) ⊢ χ)) :
    DerivableIn (ND (IPL Atom)) (Γ ⊢ Proposition.imp (propConjNonempty φ rest) χ) := by
  let conj := propConjNonempty φ rest
  have hcut : DerivableIn (ND (IPL Atom)) (insert conj Γ ⊢ χ) := by
    refine derivableIn_cut_away (Γ := insert conj Γ) (Γ' := (φ :: rest).toFinset) ?_ ?_
    · intro ψ hψ
      exact derivable_mem_of_propConjNonempty ⟨Derivation.ass (Finset.mem_insert_self ..)⟩
        (List.mem_toFinset.mp hψ)
    · refine derivableIn_weaken_ctx h ?_
      intro a ha
      rcases Finset.mem_union.mp ha with hΓ | hL
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hΓ)
      · exact Finset.mem_union_right _ hL
  rcases hcut with ⟨d⟩
  exact ⟨Derivation.impI Γ d⟩

/-- Soundness of hereditary Harrop operational semantics with respect to `Cslib.Logic.PL.IPL`:
every operational derivation `GoalDerives P g` is witnessed by a finite subprogram `Pf ⊆ P` whose
rule formulae derive `g.toProp` in `ND (IPL Atom)`. -/
theorem derivable_ipl_of_goalDerives {Atom : Type u} [DecidableEq Atom]
    {P : AtomicSystem Atom} {g : GoalFormula Atom} (h : GoalDerives P g) :
    ∃ Pf : Finset (AtomicRule Atom), (∀ r ∈ Pf, r ∈ P) ∧
      DerivableIn (ND (IPL Atom)) (Pf.image ruleToProp ⊢ g.toProp) := by
  classical
  induction h with
  | @atom P' r hr _ ih =>
    rcases r with ⟨ps, c⟩
    cases ps with
    | nil =>
      refine ⟨{AtomicRule.mk [] c}, fun s hs ↦ by simpa [Finset.mem_singleton.mp hs] using hr, ?_⟩
      rw [AtomicRule.conclusion_mk]
      change DerivableIn (ND (IPL Atom))
        (({AtomicRule.mk [] c} : Finset _).image ruleToProp ⊢ .atom c)
      rw [Finset.image_singleton, ruleToProp_mk_nil]
      exact ⟨Derivation.ass (Finset.mem_singleton_self ..)⟩
    | cons pr prs =>
      have hex : ∀ q : {q // q ∈ pr :: prs},
          ∃ Pf : Finset (AtomicRule Atom),
            (∀ s ∈ Pf, s ∈ P' ∪ {s | s ∈ q.1.1}) ∧
            DerivableIn (ND (IPL Atom)) (Pf.image ruleToProp ⊢ .atom q.1.2) :=
        fun q ↦ ih q.1 (by simp only [AtomicRule.premises_mk]; exact q.2)
      choose Pf hPfsub hPfd using hex
      let PfClean (q : {q // q ∈ pr :: prs}) : Finset (AtomicRule Atom) :=
        Pf q \ q.1.1.toFinset
      let PfAll : Finset (AtomicRule Atom) :=
        insert (AtomicRule.mk (pr :: prs) c) (Finset.univ.biUnion PfClean)
      refine ⟨PfAll, ?_, ?_⟩
      · intro s hs
        rcases Finset.mem_insert.mp hs with rfl | hsU
        · exact hr
        · rcases Finset.mem_biUnion.mp hsU with ⟨q, _, hsq⟩
          have hmem := hPfsub q s (Finset.mem_sdiff.mp hsq).1
          have hnot : s ∉ q.1.1 := fun hq1 ↦ (Finset.mem_sdiff.mp hsq).2 (List.mem_toFinset.mpr hq1)
          exact hmem.resolve_right hnot
      · have hruleMem : ruleToProp (AtomicRule.mk (pr :: prs) c) ∈ PfAll.image ruleToProp :=
          Finset.mem_image.mpr ⟨AtomicRule.mk (pr :: prs) c, Finset.mem_insert_self .., rfl⟩
        have hdRule : Derivation (IPL Atom) (PfAll.image ruleToProp)
            (Proposition.imp (propConjNonempty (premiseToProp pr) (prs.map premiseToProp))
              (.atom c)) := by
          rw [← ruleToProp_mk_cons]
          exact Derivation.ass hruleMem
        have hpremsDer : ∀ χ ∈ premiseToProp pr :: prs.map premiseToProp,
            DerivableIn (ND (IPL Atom)) (PfAll.image ruleToProp ⊢ χ) := by
          intro χ hχ
          have hexq : ∃ q ∈ pr :: prs, premiseToProp q = χ := by
            rcases List.mem_cons.mp hχ with rfl | hrest
            · exact ⟨pr, List.mem_cons_self .., rfl⟩
            · rcases List.mem_map.mp hrest with ⟨q, hq, rfl⟩
              exact ⟨q, List.mem_cons_of_mem _ hq, rfl⟩
          rcases hexq with ⟨⟨ds, p⟩, hqmem, rfl⟩
          let q : {q // q ∈ pr :: prs} := ⟨(ds, p), hqmem⟩
          cases ds with
          | nil =>
            simp only [premiseToProp]
            refine derivableIn_weaken_ctx (hPfd q) ?_
            intro a ha
            rcases Finset.mem_image.mp ha with ⟨s, hs, rfl⟩
            refine Finset.mem_image.mpr ⟨s, Finset.mem_insert_of_mem ?_, rfl⟩
            exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q,
              Finset.mem_sdiff.mpr ⟨hs, by simp [q]⟩⟩
          | cons s ss =>
            simp only [premiseToProp]
            refine derivable_imp_propConjNonempty ?_
            refine derivableIn_weaken_ctx (hPfd q) ?_
            intro a ha
            rcases Finset.mem_image.mp ha with ⟨t, ht, rfl⟩
            by_cases htin : t ∈ s :: ss
            · exact Finset.mem_union_right _ (List.mem_toFinset.mpr
                (by
                  rcases List.mem_cons.mp htin with rfl | htss
                  · exact List.mem_cons_self ..
                  · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t, htss, rfl⟩)))
            · refine Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨t, Finset.mem_insert_of_mem ?_, rfl⟩)
              exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q,
                Finset.mem_sdiff.mpr ⟨ht, fun hmem ↦ htin (List.mem_toFinset.mp hmem)⟩⟩
        rcases derivable_propConjNonempty_intro hpremsDer with ⟨dprems⟩
        rw [AtomicRule.conclusion_mk]
        exact ⟨Derivation.impE hdRule dprems⟩
  | and _ _ ih1 ih2 =>
    rcases ih1 with ⟨P1, hP1, ⟨d1⟩⟩
    rcases ih2 with ⟨P2, hP2, ⟨d2⟩⟩
    refine ⟨P1 ∪ P2, fun r hr ↦ (Finset.mem_union.mp hr).elim (hP1 r) (hP2 r), ⟨Derivation.andI
      (d1.weakenCtx (Finset.image_subset_image Finset.subset_union_left))
      (d2.weakenCtx (Finset.image_subset_image Finset.subset_union_right))⟩⟩
  | orLeft _ ih =>
    rcases ih with ⟨P1, hP1, ⟨d1⟩⟩
    exact ⟨P1, hP1, ⟨Derivation.orI₁ d1⟩⟩
  | orRight _ ih =>
    rcases ih with ⟨P2, hP2, ⟨d2⟩⟩
    exact ⟨P2, hP2, ⟨Derivation.orI₂ d2⟩⟩
  | @imp P' r rs g _ ih =>
    rcases ih with ⟨Pf, hPf, hd⟩
    let PfClean : Finset (AtomicRule Atom) := Pf \ (r :: rs).toFinset
    refine ⟨PfClean, fun s hs ↦ ?_, ?_⟩
    · have hmem := hPf s (Finset.mem_sdiff.mp hs).1
      have hnot : s ∉ r :: rs := fun h1 ↦ (Finset.mem_sdiff.mp hs).2 (List.mem_toFinset.mpr h1)
      exact hmem.resolve_right hnot
    · change DerivableIn (ND (IPL Atom))
        (PfClean.image ruleToProp ⊢
          Proposition.imp (propConjNonempty (ruleToProp r) (rs.map ruleToProp)) g.toProp)
      refine derivable_imp_propConjNonempty ?_
      refine derivableIn_weaken_ctx hd ?_
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨t, ht, rfl⟩
      by_cases htin : t ∈ r :: rs
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr
          (by
            rcases List.mem_cons.mp htin with rfl | htrs
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t, htrs, rfl⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨t, Finset.mem_sdiff.mpr ⟨ht, fun hmem ↦ htin (List.mem_toFinset.mp hmem)⟩, rfl⟩)

end Papers.arxiv_2503_05355
