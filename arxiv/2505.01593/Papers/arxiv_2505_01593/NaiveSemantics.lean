module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Barroso-Nascimento, Maria Osório,
   "Bilateral base-extension semantics", arXiv:2505.01593, https://arxiv.org/abs/2505.01593v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01593.Base

/-!
# Naive Bilateral Base-Extension Semantics and Counterexamples

Naive bilateral base-extension support and entailment relations (Definition 18) obtained by
restricting the clauses for $\bot (+)$, $\top (-)$, $\lor (+)$, and $\land (-)$ to single-sign
atomic conditions, together with atomic support-derivability equivalence and all four failure
counterexamples of Proposition 2 (`sn-article.tex` §2.3).

## Main declarations

- `Papers.arxiv_2505_01593.naiveBaseSupports`, `naiveBaseSupports_mono`: naive bilateral proof
  and refutation support $\Vdash^s_{\mathcal{B}} \varphi$ and monotonicity under base extension.
- `Papers.arxiv_2505_01593.naiveBaseEntails`, `Papers.arxiv_2505_01593.naiveBesEntails`:
  naive material entailment in a base and logical entailment across all bases.
- `Papers.arxiv_2505_01593.naiveBaseEntails_atom_iff_atomicDerives`: equivalence of naive atomic
  entailment and bilateral atomic derivability (Lemma 1 adapted to the naive semantics).
- `Papers.arxiv_2505_01593.not_naiveBesEntails_bot_neg`,
  `Papers.arxiv_2505_01593.not_naiveBesEntails_top_pos`,
  `Papers.arxiv_2505_01593.exists_base_naive_or_elim_neg_counterexample`,
  `Papers.arxiv_2505_01593.exists_base_naive_and_elim_pos_counterexample`: all four parts of
  Proposition 2 refuting soundness of generalized $\bot (+)$, $\top (-)$, $\lor (+)$, and
  $\land (-)$ elimination under the naive semantic clauses.
- `Papers.arxiv_2505_01593.andLiteralCounterBase`,
  `Papers.arxiv_2505_01593.not_naiveBaseSupports_andLiteralCounterBase`: literal transcription
  of rule $R1 - s$ from line 1849 of `sn-article.tex` and refutation of naive refutation
  support for $p \land q$ under that literal text.

## Source correspondence

- `sn-article.tex` §2.3 ("On the adequate representation of
  semantic conditions by syntactic rules", lines 1706–1903):
  - Definition 18 (`sn-article.tex:1711`): `naiveBaseSupports`, `naiveBaseEntails`,
    `naiveBesEntails`.
  - Lemma 1 (`sn-article.tex:1451`, naive atomic support):
    `naiveBaseEntails_atom_iff_atomicDerives`.
  - Proposition 2 (items 1–4, `sn-article.tex:1739–1903`): `not_naiveBesEntails_bot_neg`,
    `not_naiveBesEntails_top_pos`, `exists_base_naive_or_elim_neg_counterexample`,
    `exists_base_naive_and_elim_pos_counterexample`.

## Formalization Notes

- In `sn-article.tex` (§2.3, proof of Proposition 2, item 4,
  line 1849, `arXiv:2505.01593v1`), the left premise of the refutation rule $R1 - s$ is printed
  with conclusion atom $r$ rather than $s$. Under that literal reading (`andLiteralCounterBase`),
  naive refutation support for $p \land q$ fails whenever $p \neq r$
  (`not_naiveBaseSupports_andLiteralCounterBase`). Replacing the left premise atom $r$ by $s$
  (`andCounterBase`, matching "Straightforward adaptation of the previous case" and $R1 - s$ in
  item 3) yields `exists_base_naive_and_elim_pos_counterexample`.
-/

public section

namespace Papers.arxiv_2505_01593

universe u

/-! ### Private Helpers -/

private lemma forall₂_one {α β : Type*} {P : α → β → Prop} {a : α} {l : List β}
    (h : List.Forall₂ P [a] l) : ∃ x, l = [x] ∧ P a x := by
  cases h with
  | cons ha hnil =>
    cases hnil
    exact ⟨_, rfl, ha⟩

private lemma forall₂_two {α β : Type*} {P : α → β → Prop} {a b : α} {l : List β}
    (h : List.Forall₂ P [a, b] l) : ∃ x y, l = [x, y] ∧ P a x ∧ P b y := by
  cases h with
  | cons ha hrest =>
    cases hrest with
    | cons hb hnil =>
      cases hnil
      exact ⟨_, _, rfl, ha, hb⟩

/-! ### Naive Bilateral Support and Entailment (Definition 18) -/

section NaiveSemantics

/-- Naive bilateral base-extension support relation $\Vdash^s_{\mathcal{B}} \varphi$
(Definition 18, `sn-article.tex:1711`): matches the standard bilateral validity clauses
(Definition 17) except for replacing $\bot (+)$, $\top (-)$, $\lor (+)$, and $\land (-)$ by the
naive clauses $(N\ \bot +)$, $(N\ \top -)$, $(N\lor +)$, and $(N\land -)$. -/
def naiveBaseSupports {At : Type u} : (B : Base At) → Sign → Formula At → Prop
  | B, .pos, .atom p => AtomicDerives B .pos ∅ ∅ p
  | B, .neg, .atom p => AtomicDerives B .neg ∅ ∅ p
  | B, .pos, .bot => ∀ p : At, naiveBaseSupports B .pos (.atom p)
  | _, .neg, .bot => True
  | _, .pos, .top => True
  | B, .neg, .top => ∀ p : At, naiveBaseSupports B .neg (.atom p)
  | B, .pos, .and φ ψ => naiveBaseSupports B .pos φ ∧ naiveBaseSupports B .pos ψ
  | B, .neg, .and φ ψ =>
      ∀ (C : Base At), B ⊆ C → ∀ p : At,
        (∀ D : Base At, C ⊆ D → naiveBaseSupports D .neg φ → naiveBaseSupports D .neg (.atom p)) →
        (∀ D : Base At, C ⊆ D → naiveBaseSupports D .neg ψ → naiveBaseSupports D .neg (.atom p)) →
        naiveBaseSupports C .neg (.atom p)
  | B, .pos, .or φ ψ =>
      ∀ (C : Base At), B ⊆ C → ∀ p : At,
        (∀ D : Base At, C ⊆ D → naiveBaseSupports D .pos φ → naiveBaseSupports D .pos (.atom p)) →
        (∀ D : Base At, C ⊆ D → naiveBaseSupports D .pos ψ → naiveBaseSupports D .pos (.atom p)) →
        naiveBaseSupports C .pos (.atom p)
  | B, .neg, .or φ ψ => naiveBaseSupports B .neg φ ∧ naiveBaseSupports B .neg ψ
  | B, .pos, .imp φ ψ =>
      ∀ (C : Base At), B ⊆ C → naiveBaseSupports C .pos φ → naiveBaseSupports C .pos ψ
  | B, .neg, .imp φ ψ => naiveBaseSupports B .pos φ ∧ naiveBaseSupports B .neg ψ
  | B, .pos, .coimp φ ψ => naiveBaseSupports B .pos φ ∧ naiveBaseSupports B .neg ψ
  | B, .neg, .coimp φ ψ =>
      ∀ (C : Base At), B ⊆ C → naiveBaseSupports C .neg ψ → naiveBaseSupports C .neg φ
termination_by _ _ φ => φ.complexity + match φ with | .atom _ => 0 | _ => 1
decreasing_by
  all_goals
    simp only [Formula.complexity_atom, Formula.complexity_bot, Formula.complexity_top,
      Formula.complexity_and, Formula.complexity_or, Formula.complexity_imp,
      Formula.complexity_coimp]
    repeat' split
    all_goals omega

/-- Definitional unfolding of `naiveBaseSupports`. -/
lemma naiveBaseSupports_def {At : Type u} (B : Base At) (s : Sign) (φ : Formula At) :
    naiveBaseSupports B s φ =
      match s, φ with
      | .pos, .atom p => AtomicDerives B .pos ∅ ∅ p
      | .neg, .atom p => AtomicDerives B .neg ∅ ∅ p
      | .pos, .bot => ∀ p : At, naiveBaseSupports B .pos (.atom p)
      | .neg, .bot => True
      | .pos, .top => True
      | .neg, .top => ∀ p : At, naiveBaseSupports B .neg (.atom p)
      | .pos, .and φ ψ => naiveBaseSupports B .pos φ ∧ naiveBaseSupports B .pos ψ
      | .neg, .and φ ψ =>
          ∀ (C : Base At), B ⊆ C → ∀ p : At,
            (∀ D : Base At, C ⊆ D → naiveBaseSupports D .neg φ →
              naiveBaseSupports D .neg (.atom p)) →
            (∀ D : Base At, C ⊆ D → naiveBaseSupports D .neg ψ →
              naiveBaseSupports D .neg (.atom p)) →
            naiveBaseSupports C .neg (.atom p)
      | .pos, .or φ ψ =>
          ∀ (C : Base At), B ⊆ C → ∀ p : At,
            (∀ D : Base At, C ⊆ D → naiveBaseSupports D .pos φ →
              naiveBaseSupports D .pos (.atom p)) →
            (∀ D : Base At, C ⊆ D → naiveBaseSupports D .pos ψ →
              naiveBaseSupports D .pos (.atom p)) →
            naiveBaseSupports C .pos (.atom p)
      | .neg, .or φ ψ => naiveBaseSupports B .neg φ ∧ naiveBaseSupports B .neg ψ
      | .pos, .imp φ ψ =>
          ∀ (C : Base At), B ⊆ C → naiveBaseSupports C .pos φ → naiveBaseSupports C .pos ψ
      | .neg, .imp φ ψ => naiveBaseSupports B .pos φ ∧ naiveBaseSupports B .neg ψ
      | .pos, .coimp φ ψ => naiveBaseSupports B .pos φ ∧ naiveBaseSupports B .neg ψ
      | .neg, .coimp φ ψ =>
          ∀ (C : Base At), B ⊆ C → naiveBaseSupports C .neg ψ → naiveBaseSupports C .neg φ := by
  cases s <;> cases φ <;> rw [naiveBaseSupports]

section NaiveSimp

variable {At : Type u} (B : Base At)

/-- Positive naive support of an atom `atom p` coincides with atomic proof derivability. -/
lemma naiveBaseSupports_pos_atom (p : At) :
    naiveBaseSupports B .pos (.atom p) ↔ AtomicDerives B .pos ∅ ∅ p := by
  rw [naiveBaseSupports]

/-- Negative naive support of an atom `atom p` coincides with atomic refutation derivability. -/
lemma naiveBaseSupports_neg_atom (p : At) :
    naiveBaseSupports B .neg (.atom p) ↔ AtomicDerives B .neg ∅ ∅ p := by
  rw [naiveBaseSupports]

/-- Naive support of an atom `atom p` at arbitrary sign `s`. -/
lemma naiveBaseSupports_atom (s : Sign) (p : At) :
    naiveBaseSupports B s (.atom p) ↔ AtomicDerives B s ∅ ∅ p := by
  cases s <;> rw [naiveBaseSupports]

/-- Clause `(N ⊥ +)`: positive naive support of `bot`. -/
@[simp, grind =] lemma naiveBaseSupports_pos_bot :
    naiveBaseSupports B .pos .bot ↔ ∀ p : At, naiveBaseSupports B .pos (.atom p) := by
  rw [naiveBaseSupports]

/-- Clause `(⊥ -)`: negative naive support of `bot`. -/
@[simp, grind =] lemma naiveBaseSupports_neg_bot :
    naiveBaseSupports B .neg .bot ↔ True := by
  rw [naiveBaseSupports]

/-- Clause `(⊤ +)`: positive naive support of `top`. -/
@[simp, grind =] lemma naiveBaseSupports_pos_top :
    naiveBaseSupports B .pos .top ↔ True := by
  rw [naiveBaseSupports]

/-- Clause `(N ⊤ -)`: negative naive support of `top`. -/
@[simp, grind =] lemma naiveBaseSupports_neg_top :
    naiveBaseSupports B .neg .top ↔ ∀ p : At, naiveBaseSupports B .neg (.atom p) := by
  rw [naiveBaseSupports]

/-- Clause `(∧ +)`: positive naive support of `φ.and ψ`. -/
@[simp, grind =] lemma naiveBaseSupports_pos_and (φ ψ : Formula At) :
    naiveBaseSupports B .pos (φ.and ψ) ↔
      naiveBaseSupports B .pos φ ∧ naiveBaseSupports B .pos ψ := by
  rw [naiveBaseSupports]

/-- Clause `(N ∧ -)`: negative naive support of `φ.and ψ`. -/
@[simp, grind =] lemma naiveBaseSupports_neg_and (φ ψ : Formula At) :
    naiveBaseSupports B .neg (φ.and ψ) ↔
      ∀ (C : Base At), B ⊆ C → ∀ p : At,
        (∀ D : Base At, C ⊆ D → naiveBaseSupports D .neg φ →
          naiveBaseSupports D .neg (.atom p)) →
        (∀ D : Base At, C ⊆ D → naiveBaseSupports D .neg ψ →
          naiveBaseSupports D .neg (.atom p)) →
        naiveBaseSupports C .neg (.atom p) := by
  rw [naiveBaseSupports]

/-- Clause `(N ∨ +)`: positive naive support of `φ.or ψ`. -/
@[simp, grind =] lemma naiveBaseSupports_pos_or (φ ψ : Formula At) :
    naiveBaseSupports B .pos (φ.or ψ) ↔
      ∀ (C : Base At), B ⊆ C → ∀ p : At,
        (∀ D : Base At, C ⊆ D → naiveBaseSupports D .pos φ →
          naiveBaseSupports D .pos (.atom p)) →
        (∀ D : Base At, C ⊆ D → naiveBaseSupports D .pos ψ →
          naiveBaseSupports D .pos (.atom p)) →
        naiveBaseSupports C .pos (.atom p) := by
  rw [naiveBaseSupports]

/-- Clause `(∨ -)`: negative naive support of `φ.or ψ`. -/
@[simp, grind =] lemma naiveBaseSupports_neg_or (φ ψ : Formula At) :
    naiveBaseSupports B .neg (φ.or ψ) ↔
      naiveBaseSupports B .neg φ ∧ naiveBaseSupports B .neg ψ := by
  rw [naiveBaseSupports]

/-- Clause `(→ +)`: positive naive support of `φ.imp ψ`. -/
@[simp, grind =] lemma naiveBaseSupports_pos_imp (φ ψ : Formula At) :
    naiveBaseSupports B .pos (φ.imp ψ) ↔
      ∀ (C : Base At), B ⊆ C → naiveBaseSupports C .pos φ → naiveBaseSupports C .pos ψ := by
  rw [naiveBaseSupports]

/-- Clause `(→ -)`: negative naive support of `φ.imp ψ`. -/
@[simp, grind =] lemma naiveBaseSupports_neg_imp (φ ψ : Formula At) :
    naiveBaseSupports B .neg (φ.imp ψ) ↔
      naiveBaseSupports B .pos φ ∧ naiveBaseSupports B .neg ψ := by
  rw [naiveBaseSupports]

/-- Clause `(↤ +)`: positive naive support of `φ.coimp ψ`. -/
@[simp, grind =] lemma naiveBaseSupports_pos_coimp (φ ψ : Formula At) :
    naiveBaseSupports B .pos (φ.coimp ψ) ↔
      naiveBaseSupports B .pos φ ∧ naiveBaseSupports B .neg ψ := by
  rw [naiveBaseSupports]

/-- Clause `(↤ -)`: negative naive support of `φ.coimp ψ`. -/
@[simp, grind =] lemma naiveBaseSupports_neg_coimp (φ ψ : Formula At) :
    naiveBaseSupports B .neg (φ.coimp ψ) ↔
      ∀ (C : Base At), B ⊆ C → naiveBaseSupports C .neg ψ → naiveBaseSupports C .neg φ := by
  rw [naiveBaseSupports]

end NaiveSimp

/-- Monotonicity of naive support under base extension `B ⊆ C`. -/
theorem naiveBaseSupports_mono {At : Type u} {B C : Base At} (hBC : B ⊆ C)
    {s : Sign} {φ : Formula At} (h : naiveBaseSupports B s φ) :
    naiveBaseSupports C s φ := by
  induction φ generalizing B C s with
  | atom p =>
    rw [naiveBaseSupports_atom] at h ⊢
    exact h.mono hBC Set.Subset.rfl Set.Subset.rfl
  | bot =>
    cases s with
    | pos =>
      rw [naiveBaseSupports_pos_bot] at h ⊢
      intro p
      rw [naiveBaseSupports_pos_atom]
      exact ((naiveBaseSupports_pos_atom B p).mp (h p)).mono hBC Set.Subset.rfl Set.Subset.rfl
    | neg => rw [naiveBaseSupports_neg_bot]; trivial
  | top =>
    cases s with
    | pos => rw [naiveBaseSupports_pos_top]; trivial
    | neg =>
      rw [naiveBaseSupports_neg_top] at h ⊢
      intro p
      rw [naiveBaseSupports_neg_atom]
      exact ((naiveBaseSupports_neg_atom B p).mp (h p)).mono hBC Set.Subset.rfl Set.Subset.rfl
  | and _ _ ih₁ ih₂ =>
    cases s with
    | pos =>
      rw [naiveBaseSupports_pos_and] at h ⊢
      exact ⟨ih₁ hBC h.1, ih₂ hBC h.2⟩
    | neg =>
      rw [naiveBaseSupports_neg_and] at h ⊢
      exact fun D hCD p ↦ h D (hBC.trans hCD) p
  | or _ _ ih₁ ih₂ =>
    cases s with
    | pos =>
      rw [naiveBaseSupports_pos_or] at h ⊢
      exact fun D hCD p ↦ h D (hBC.trans hCD) p
    | neg =>
      rw [naiveBaseSupports_neg_or] at h ⊢
      exact ⟨ih₁ hBC h.1, ih₂ hBC h.2⟩
  | imp _ _ ih₁ ih₂ =>
    cases s with
    | pos =>
      rw [naiveBaseSupports_pos_imp] at h ⊢
      exact fun D hCD ↦ h D (hBC.trans hCD)
    | neg =>
      rw [naiveBaseSupports_neg_imp] at h ⊢
      exact ⟨ih₁ hBC h.1, ih₂ hBC h.2⟩
  | coimp _ _ ih₁ ih₂ =>
    cases s with
    | pos =>
      rw [naiveBaseSupports_pos_coimp] at h ⊢
      exact ⟨ih₁ hBC h.1, ih₂ hBC h.2⟩
    | neg =>
      rw [naiveBaseSupports_neg_coimp] at h ⊢
      exact fun D hCD ↦ h D (hBC.trans hCD)

/-- Naive bilateral material entailment $\Gamma; \Delta \Vdash^s_{\mathcal{B}} \chi$
in base `B` (`(Inf +)` / `(Inf -)`). -/
def naiveBaseEntails {At : Type u} (B : Base At) (s : Sign)
    (Γ Δ : Set (Formula At)) (χ : Formula At) : Prop :=
  ∀ C : Base At, B ⊆ C →
    (∀ φ ∈ Γ, naiveBaseSupports C .pos φ) →
    (∀ ψ ∈ Δ, naiveBaseSupports C .neg ψ) →
    naiveBaseSupports C s χ

/-- Definitional unfolding of `naiveBaseEntails`. -/
lemma naiveBaseEntails_def {At : Type u} (B : Base At) (s : Sign)
    (Γ Δ : Set (Formula At)) (χ : Formula At) :
    naiveBaseEntails B s Γ Δ χ =
      ∀ C : Base At, B ⊆ C →
        (∀ φ ∈ Γ, naiveBaseSupports C .pos φ) →
        (∀ ψ ∈ Δ, naiveBaseSupports C .neg ψ) →
        naiveBaseSupports C s χ := by rfl

/-- Characterization of `naiveBaseEntails`. -/
@[simp, grind =] lemma naiveBaseEntails_iff {At : Type u} {B : Base At} {s : Sign}
    {Γ Δ : Set (Formula At)} {χ : Formula At} :
    naiveBaseEntails B s Γ Δ χ ↔
      ∀ C : Base At, B ⊆ C →
        (∀ φ ∈ Γ, naiveBaseSupports C .pos φ) →
        (∀ ψ ∈ Δ, naiveBaseSupports C .neg ψ) →
        naiveBaseSupports C s χ := Iff.rfl

/-- Empty-context naive material entailment coincides with naive support in `B`. -/
theorem naiveBaseEntails_empty_iff {At : Type u} {B : Base At} {s : Sign} {χ : Formula At} :
    naiveBaseEntails B s ∅ ∅ χ ↔ naiveBaseSupports B s χ := by
  refine ⟨fun h ↦ h B Set.Subset.rfl (fun _ hf ↦ False.elim hf) (fun _ hf ↦ False.elim hf),
    fun h C hBC _ _ ↦ naiveBaseSupports_mono hBC h⟩

/-- Monotonicity of `naiveBaseEntails` under base extension and context enlargement. -/
theorem naiveBaseEntails.mono {At : Type u} {B C : Base At} {s : Sign}
    {Γ Γ' Δ Δ' : Set (Formula At)} {χ : Formula At}
    (hBC : B ⊆ C) (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ')
    (h : naiveBaseEntails B s Γ Δ χ) : naiveBaseEntails C s Γ' Δ' χ :=
  fun D hCD hΓ' hΔ' ↦ h D (hBC.trans hCD) (fun φ hφ ↦ hΓ' φ (hΓ hφ)) (fun ψ hψ ↦ hΔ' ψ (hΔ hψ))

/-- Naive bilateral logical entailment $\Gamma; \Delta \Vdash^s \chi$ across all bases
(`(2Int +)` / `(2Int -)`). -/
def naiveBesEntails {At : Type u} (s : Sign)
    (Γ Δ : Set (Formula At)) (χ : Formula At) : Prop :=
  ∀ B : Base At, naiveBaseEntails B s Γ Δ χ

/-- Definitional unfolding of `naiveBesEntails`. -/
lemma naiveBesEntails_def {At : Type u} (s : Sign)
    (Γ Δ : Set (Formula At)) (χ : Formula At) :
    naiveBesEntails s Γ Δ χ = ∀ B : Base At, naiveBaseEntails B s Γ Δ χ := by rfl

/-- Characterization of `naiveBesEntails`. -/
@[simp, grind =] lemma naiveBesEntails_iff {At : Type u} {s : Sign}
    {Γ Δ : Set (Formula At)} {χ : Formula At} :
    naiveBesEntails s Γ Δ χ ↔
      ∀ B C : Base At, B ⊆ C →
        (∀ φ ∈ Γ, naiveBaseSupports C .pos φ) →
        (∀ ψ ∈ Δ, naiveBaseSupports C .neg ψ) →
        naiveBaseSupports C s χ := Iff.rfl

/-- Equivalence between naive atomic material entailment and bilateral atomic derivability
(Lemma 1 adapted for the naive semantics). -/
theorem naiveBaseEntails_atom_iff_atomicDerives {At : Type u} {B : Base At} {s : Sign}
    {Γ Δ : Set At} {p : At} :
    naiveBaseEntails B s (Formula.atom '' Γ) (Formula.atom '' Δ) (.atom p) ↔
      AtomicDerives B s Γ Δ p := by
  constructor
  · intro h
    let C : Base At :=
      B ∪ {R : AtomicRule At | (∃ q ∈ Γ, R = ⟨[], q, .pos⟩) ∨ (∃ r ∈ Δ, R = ⟨[], r, .neg⟩)}
    have hBC : B ⊆ C := fun _ hR ↦ Or.inl hR
    have hΓ : ∀ φ ∈ Formula.atom '' Γ, naiveBaseSupports C .pos φ := by
      rintro _ ⟨q, hq, rfl⟩
      rw [naiveBaseSupports_pos_atom]
      exact AtomicDerives.ofAxiom (Or.inr (Or.inl ⟨q, hq, rfl⟩))
        (AtomicRule.isAxiom_iff (R := ⟨[], q, .pos⟩).mpr rfl)
    have hΔ : ∀ ψ ∈ Formula.atom '' Δ, naiveBaseSupports C .neg ψ := by
      rintro _ ⟨r, hr, rfl⟩
      rw [naiveBaseSupports_neg_atom]
      exact AtomicDerives.ofAxiom (Or.inr (Or.inr ⟨r, hr, rfl⟩))
        (AtomicRule.isAxiom_iff (R := ⟨[], r, .neg⟩).mpr rfl)
    have hCp : AtomicDerives C s ∅ ∅ p := (naiveBaseSupports_atom C s p).mp (h C hBC hΓ hΔ)
    have hBp : AtomicDerives B s (∅ ∪ Γ) (∅ ∪ Δ) p := by
      refine AtomicDerives.elim_axioms hCp fun R hR ↦ ?_
      rcases hR with hRB | ⟨q, hq, rfl⟩ | ⟨r, hr, rfl⟩
      · exact Or.inl hRB
      · exact Or.inr (Or.inl ⟨AtomicRule.isAxiom_iff.mpr rfl,
          AtomicRule.isProofRule_iff.mpr rfl, hq⟩)
      · exact Or.inr (Or.inr ⟨AtomicRule.isAxiom_iff.mpr rfl,
          AtomicRule.isRefutRule_iff.mpr rfl, hr⟩)
    exact hBp.mono Set.Subset.rfl (by simp) (by simp)
  · intro h C hBC hΓ hΔ
    rw [naiveBaseSupports_atom]
    refine (h.mono hBC Set.Subset.rfl Set.Subset.rfl).cut ?_ ?_
    · intro q hq
      exact (naiveBaseSupports_pos_atom C q).mp (hΓ (.atom q) ⟨q, hq, rfl⟩)
    · intro r hr
      exact (naiveBaseSupports_neg_atom C r).mp (hΔ (.atom r) ⟨r, hr, rfl⟩)

end NaiveSemantics

/-! ### Proposition 2: Failure of Generalized Elimination Rules in Naive Semantics -/

section Counterexamples

/-- Bilateral base containing an atomic proof axiom for every atom `p : At` and no refutation
rules. -/
def allPosAxiomBase (At : Type u) : Base At :=
  {R : AtomicRule At | ∃ p : At, R = ⟨[], p, .pos⟩}

/-- Bilateral base containing an atomic refutation axiom for every atom `p : At` and no proof
rules. -/
def allNegAxiomBase (At : Type u) : Base At :=
  {R : AtomicRule At | ∃ p : At, R = ⟨[], p, .neg⟩}

/-- Under the naive clauses, $\bot; \emptyset \Vdash^- r$ does not hold in general. -/
theorem not_naiveBesEntails_bot_neg {At : Type u} (r : At) :
    ¬ naiveBesEntails .neg {Formula.bot} ∅ (.atom r) := by
  intro h
  have hbot : naiveBaseSupports (allPosAxiomBase At) .pos .bot := by
    rw [naiveBaseSupports_pos_bot]
    intro p
    rw [naiveBaseSupports_pos_atom]
    exact AtomicDerives.ofAxiom (R := ⟨[], p, .pos⟩) ⟨p, rfl⟩ (AtomicRule.isAxiom_iff.mpr rfl)
  have hnr : naiveBaseSupports (allPosAxiomBase At) .neg (.atom r) :=
    h (allPosAxiomBase At) (allPosAxiomBase At) Set.Subset.rfl
      (fun φ hφ ↦ by simp only [Set.mem_singleton_iff] at hφ; rw [hφ]; exact hbot)
      (fun _ hψ ↦ False.elim hψ)
  rw [naiveBaseSupports_neg_atom] at hnr
  obtain ⟨t, ht, _, hsign, _, hΔ⟩ := atomicDerives_iff.mp hnr
  cases t with
  | assumePos _ => simp at hsign
  | assumeNeg a =>
    have ha : a ∈ (∅ : Set At) := hΔ (by simp)
    exact False.elim ha
  | rule R children =>
    rw [AtomicTree.isDeductionIn_rule] at ht
    obtain ⟨p, rfl⟩ := ht.1
    simp at hsign

/-- Under the naive clauses, $\emptyset; \top \Vdash^+ r$ does not hold in general. -/
theorem not_naiveBesEntails_top_pos {At : Type u} (r : At) :
    ¬ naiveBesEntails .pos ∅ {Formula.top} (.atom r) := by
  intro h
  have htop : naiveBaseSupports (allNegAxiomBase At) .neg .top := by
    rw [naiveBaseSupports_neg_top]
    intro p
    rw [naiveBaseSupports_neg_atom]
    exact AtomicDerives.ofAxiom (R := ⟨[], p, .neg⟩) ⟨p, rfl⟩ (AtomicRule.isAxiom_iff.mpr rfl)
  have hpr : naiveBaseSupports (allNegAxiomBase At) .pos (.atom r) :=
    h (allNegAxiomBase At) (allNegAxiomBase At) Set.Subset.rfl
      (fun _ hφ ↦ False.elim hφ)
      (fun ψ hψ ↦ by simp only [Set.mem_singleton_iff] at hψ; rw [hψ]; exact htop)
  rw [naiveBaseSupports_pos_atom] at hpr
  obtain ⟨t, ht, _, hsign, hΓ, _⟩ := atomicDerives_iff.mp hpr
  cases t with
  | assumePos a =>
    have ha : a ∈ (∅ : Set At) := hΓ (by simp)
    exact False.elim ha
  | assumeNeg _ => simp at hsign
  | rule R children =>
    rw [AtomicTree.isDeductionIn_rule] at ht
    obtain ⟨p, rfl⟩ := ht.1
    simp at hsign

/-- Rule `R1 - s` for the naive disjunction counterexample base: proves `s` from `[p] ⊢^+ s` and
`[q] ⊢^+ s`. -/
def orCounterRule1 {At : Type u} (s p q : At) : AtomicRule At :=
  ⟨[⟨s, .pos, {p}, ∅⟩, ⟨s, .pos, {q}, ∅⟩], s, .pos⟩

/-- Rule `R2` for the naive disjunction counterexample base: refutes `r` from proof of `p`. -/
def orCounterRule2 {At : Type u} (p r : At) : AtomicRule At :=
  ⟨[⟨p, .pos, ∅, ∅⟩], r, .neg⟩

/-- Rule `R3` for the naive disjunction counterexample base: refutes `r` from proof of `q`. -/
def orCounterRule3 {At : Type u} (q r : At) : AtomicRule At :=
  ⟨[⟨q, .pos, ∅, ∅⟩], r, .neg⟩

/-- Bilateral base for the naive disjunction counterexample. -/
def orCounterBase {At : Type u} (p q r : At) : Base At :=
  {R : AtomicRule At |
    (∃ s : At, R = orCounterRule1 s p q) ∨ R = orCounterRule2 p r ∨ R = orCounterRule3 q r}

private lemma orCounterBase_pos_invariant {At : Type u} {p q r : At} (hpq : p ≠ q)
    {t : AtomicTree At} (ht : t.IsDeductionIn (orCounterBase p q r))
    (hsign : t.conclSign = .pos) :
    (t.concl = p → p ∈ t.proofAssumps) ∧ (t.concl = q → q ∈ t.proofAssumps) := by
  induction t using AtomicTree.recOn' with
  | assumePos a =>
    constructor <;> (intro h; subst h; simp)
  | assumeNeg _ => simp at hsign
  | rule R children ih =>
    rw [AtomicTree.isDeductionIn_rule] at ht
    rcases ht.1 with ⟨s, rfl⟩ | rfl | rfl
    · obtain ⟨ch₀, ch₁, rfl, h₀, h₁⟩ := forall₂_two ht.2
      have ih₀ := ih ch₀ (by simp) h₀.1 h₀.2.2
      have ih₁ := ih ch₁ (by simp) h₁.1 h₁.2.2
      simp only [AtomicTree.concl_rule, orCounterRule1]
      constructor
      · intro hs
        have hp_mem : p ∈ ch₁.proofAssumps := ih₁.1 (h₁.2.1.trans hs)
        rw [AtomicTree.proofAssumps_rule, Set.mem_iUnion]
        refine ⟨(⟨s, .pos, {q}, ∅⟩, ch₁), Set.mem_iUnion.mpr ⟨?_, hp_mem, ?_⟩⟩
        · simp
        · simpa using hpq
      · intro hs
        have hq_mem : q ∈ ch₀.proofAssumps := ih₀.2 (h₀.2.1.trans hs)
        rw [AtomicTree.proofAssumps_rule, Set.mem_iUnion]
        refine ⟨(⟨s, .pos, {p}, ∅⟩, ch₀), Set.mem_iUnion.mpr ⟨?_, hq_mem, ?_⟩⟩
        · simp
        · simpa using hpq.symm
    · simp [orCounterRule2] at hsign
    · simp [orCounterRule3] at hsign

/-- Counterexample for generalized disjunction elimination into negative conclusions under the naive
clauses: in `orCounterBase p q r`, whenever `p ≠ q`, `p ∨ q` has naive proof support and both
`p; ∅ ⊩^- r` and `q; ∅ ⊩^- r` hold, while `r` has no naive refutation support. -/
theorem exists_base_naive_or_elim_neg_counterexample {At : Type u} {p q r : At}
    (hpq : p ≠ q) :
    ∃ B : Base At,
      naiveBaseSupports B .pos ((Formula.atom p).or (.atom q)) ∧
      naiveBaseEntails B .neg {Formula.atom p} ∅ (.atom r) ∧
      naiveBaseEntails B .neg {Formula.atom q} ∅ (.atom r) ∧
      ¬ naiveBaseSupports B .neg (.atom r) := by
  refine ⟨orCounterBase p q r, ?_, ?_, ?_, ?_⟩
  · rw [naiveBaseSupports_pos_or]
    intro C hBC s hp_ent hq_ent
    have hp_der : AtomicDerives C .pos {p} ∅ s := by
      refine naiveBaseEntails_atom_iff_atomicDerives.mp fun D hCD hD _ ↦
        hp_ent D hCD (hD (.atom p) (Set.mem_image_of_mem _ (Set.mem_singleton p)))
    have hq_der : AtomicDerives C .pos {q} ∅ s := by
      refine naiveBaseEntails_atom_iff_atomicDerives.mp fun D hCD hD _ ↦
        hq_ent D hCD (hD (.atom q) (Set.mem_image_of_mem _ (Set.mem_singleton q)))
    have hR1 : orCounterRule1 s p q ∈ C := hBC (Or.inl ⟨s, rfl⟩)
    rw [naiveBaseSupports_pos_atom]
    refine AtomicDerives.ofRule hR1 fun i hi ↦ ?_
    match i with
    | 0 => exact hp_der.mono Set.Subset.rfl (by simp [orCounterRule1]) (by simp [orCounterRule1])
    | 1 => exact hq_der.mono Set.Subset.rfl (by simp [orCounterRule1]) (by simp [orCounterRule1])
  · intro C hBC hp _
    have hp_der : AtomicDerives C .pos ∅ ∅ p :=
      (naiveBaseSupports_pos_atom C p).mp (hp (.atom p) (Set.mem_singleton _))
    have hR2 : orCounterRule2 p r ∈ C := hBC (Or.inr (Or.inl rfl))
    rw [naiveBaseSupports_neg_atom]
    refine AtomicDerives.ofRule hR2 fun i hi ↦ ?_
    match i with
    | 0 => exact hp_der.mono Set.Subset.rfl (by simp) (by simp)
  · intro C hBC hq _
    have hq_der : AtomicDerives C .pos ∅ ∅ q :=
      (naiveBaseSupports_pos_atom C q).mp (hq (.atom q) (Set.mem_singleton _))
    have hR3 : orCounterRule3 q r ∈ C := hBC (Or.inr (Or.inr rfl))
    rw [naiveBaseSupports_neg_atom]
    refine AtomicDerives.ofRule hR3 fun i hi ↦ ?_
    match i with
    | 0 => exact hq_der.mono Set.Subset.rfl (by simp) (by simp)
  · intro hnr
    rw [naiveBaseSupports_neg_atom] at hnr
    obtain ⟨t, ht, _, hsign, hΓ, hΔ⟩ := atomicDerives_iff.mp hnr
    cases t with
    | assumePos _ => simp at hsign
    | assumeNeg a =>
      have ha : a ∈ (∅ : Set At) := hΔ (by simp)
      exact False.elim ha
    | rule R children =>
      rw [AtomicTree.isDeductionIn_rule] at ht
      rcases ht.1 with ⟨s, rfl⟩ | rfl | rfl
      · simp [orCounterRule1] at hsign
      · obtain ⟨ch₀, rfl, h₀⟩ := forall₂_one ht.2
        have hp_mem : p ∈ ch₀.proofAssumps :=
          (orCounterBase_pos_invariant hpq h₀.1 h₀.2.2).1 h₀.2.1
        have hp_in_tree : p ∈ (AtomicTree.rule (orCounterRule2 p r) [ch₀]).proofAssumps := by
          rw [AtomicTree.proofAssumps_rule, Set.mem_iUnion]
          exact ⟨(⟨p, .pos, ∅, ∅⟩, ch₀), Set.mem_iUnion.mpr ⟨by simp [orCounterRule2], hp_mem,
            Set.notMem_empty p⟩⟩
        exact False.elim (hΓ hp_in_tree)
      · obtain ⟨ch₀, rfl, h₀⟩ := forall₂_one ht.2
        have hq_mem : q ∈ ch₀.proofAssumps :=
          (orCounterBase_pos_invariant hpq h₀.1 h₀.2.2).2 h₀.2.1
        have hq_in_tree : q ∈ (AtomicTree.rule (orCounterRule3 q r) [ch₀]).proofAssumps := by
          rw [AtomicTree.proofAssumps_rule, Set.mem_iUnion]
          exact ⟨(⟨q, .pos, ∅, ∅⟩, ch₀), Set.mem_iUnion.mpr ⟨by simp [orCounterRule3], hq_mem,
            Set.notMem_empty q⟩⟩
        exact False.elim (hΓ hq_in_tree)

/-- Rule `R1 - s` for the naive conjunction counterexample base: refutes `s` from
$\llbracket p \rrbracket \vdash^- s$ and $\llbracket q \rrbracket \vdash^- s$. -/
def andCounterRule1 {At : Type u} (s p q : At) : AtomicRule At :=
  ⟨[⟨s, .neg, ∅, {p}⟩, ⟨s, .neg, ∅, {q}⟩], s, .neg⟩

/-- Rule `R2` for the naive conjunction counterexample base: proves `r` from refutation of `p`. -/
def andCounterRule2 {At : Type u} (p r : At) : AtomicRule At :=
  ⟨[⟨p, .neg, ∅, ∅⟩], r, .pos⟩

/-- Rule `R3` for the naive conjunction counterexample base: proves `r` from refutation of `q`. -/
def andCounterRule3 {At : Type u} (q r : At) : AtomicRule At :=
  ⟨[⟨q, .neg, ∅, ∅⟩], r, .pos⟩

/-- Bilateral base for the naive conjunction counterexample (with the left premise conclusion atom
of `R1 - s` set to `s`). -/
def andCounterBase {At : Type u} (p q r : At) : Base At :=
  {R : AtomicRule At |
    (∃ s : At, R = andCounterRule1 s p q) ∨ R = andCounterRule2 p r ∨ R = andCounterRule3 q r}

private lemma andCounterBase_neg_invariant {At : Type u} {p q r : At} (hpq : p ≠ q)
    {t : AtomicTree At} (ht : t.IsDeductionIn (andCounterBase p q r))
    (hsign : t.conclSign = .neg) :
    (t.concl = p → p ∈ t.refutAssumps) ∧ (t.concl = q → q ∈ t.refutAssumps) := by
  induction t using AtomicTree.recOn' with
  | assumePos _ => simp at hsign
  | assumeNeg a =>
    constructor <;> (intro h; subst h; simp)
  | rule R children ih =>
    rw [AtomicTree.isDeductionIn_rule] at ht
    rcases ht.1 with ⟨s, rfl⟩ | rfl | rfl
    · obtain ⟨ch₀, ch₁, rfl, h₀, h₁⟩ := forall₂_two ht.2
      have ih₀ := ih ch₀ (by simp) h₀.1 h₀.2.2
      have ih₁ := ih ch₁ (by simp) h₁.1 h₁.2.2
      simp only [AtomicTree.concl_rule, andCounterRule1]
      constructor
      · intro hs
        have hp_mem : p ∈ ch₁.refutAssumps := ih₁.1 (h₁.2.1.trans hs)
        rw [AtomicTree.refutAssumps_rule, Set.mem_iUnion]
        refine ⟨(⟨s, .neg, ∅, {q}⟩, ch₁), Set.mem_iUnion.mpr ⟨?_, hp_mem, ?_⟩⟩
        · simp
        · simpa using hpq
      · intro hs
        have hq_mem : q ∈ ch₀.refutAssumps := ih₀.2 (h₀.2.1.trans hs)
        rw [AtomicTree.refutAssumps_rule, Set.mem_iUnion]
        refine ⟨(⟨s, .neg, ∅, {p}⟩, ch₀), Set.mem_iUnion.mpr ⟨?_, hq_mem, ?_⟩⟩
        · simp
        · simpa using hpq.symm
    · simp [andCounterRule2] at hsign
    · simp [andCounterRule3] at hsign

/-- Counterexample for generalized conjunction refutation elimination into positive conclusions
under the naive clauses: in `andCounterBase p q r`, whenever `p ≠ q`, `p ∧ q` has naive
refutation support and both `∅; p ⊩^+ r` and `∅; q ⊩^+ r` hold, while `r` has no naive proof
support. -/
theorem exists_base_naive_and_elim_pos_counterexample {At : Type u} {p q r : At}
    (hpq : p ≠ q) :
    ∃ B : Base At,
      naiveBaseSupports B .neg ((Formula.atom p).and (.atom q)) ∧
      naiveBaseEntails B .pos ∅ {Formula.atom p} (.atom r) ∧
      naiveBaseEntails B .pos ∅ {Formula.atom q} (.atom r) ∧
      ¬ naiveBaseSupports B .pos (.atom r) := by
  refine ⟨andCounterBase p q r, ?_, ?_, ?_, ?_⟩
  · rw [naiveBaseSupports_neg_and]
    intro C hBC s hp_ent hq_ent
    have hp_der : AtomicDerives C .neg ∅ {p} s := by
      refine naiveBaseEntails_atom_iff_atomicDerives.mp fun D hCD _ hD ↦
        hp_ent D hCD (hD (.atom p) (Set.mem_image_of_mem _ (Set.mem_singleton p)))
    have hq_der : AtomicDerives C .neg ∅ {q} s := by
      refine naiveBaseEntails_atom_iff_atomicDerives.mp fun D hCD _ hD ↦
        hq_ent D hCD (hD (.atom q) (Set.mem_image_of_mem _ (Set.mem_singleton q)))
    have hR1 : andCounterRule1 s p q ∈ C := hBC (Or.inl ⟨s, rfl⟩)
    rw [naiveBaseSupports_neg_atom]
    refine AtomicDerives.ofRule hR1 fun i hi ↦ ?_
    match i with
    | 0 => exact hp_der.mono Set.Subset.rfl (by simp [andCounterRule1]) (by simp [andCounterRule1])
    | 1 => exact hq_der.mono Set.Subset.rfl (by simp [andCounterRule1]) (by simp [andCounterRule1])
  · intro C hBC _ hp
    have hp_der : AtomicDerives C .neg ∅ ∅ p :=
      (naiveBaseSupports_neg_atom C p).mp (hp (.atom p) (Set.mem_singleton _))
    have hR2 : andCounterRule2 p r ∈ C := hBC (Or.inr (Or.inl rfl))
    rw [naiveBaseSupports_pos_atom]
    refine AtomicDerives.ofRule hR2 fun i hi ↦ ?_
    match i with
    | 0 => exact hp_der.mono Set.Subset.rfl (by simp) (by simp)
  · intro C hBC _ hq
    have hq_der : AtomicDerives C .neg ∅ ∅ q :=
      (naiveBaseSupports_neg_atom C q).mp (hq (.atom q) (Set.mem_singleton _))
    have hR3 : andCounterRule3 q r ∈ C := hBC (Or.inr (Or.inr rfl))
    rw [naiveBaseSupports_pos_atom]
    refine AtomicDerives.ofRule hR3 fun i hi ↦ ?_
    match i with
    | 0 => exact hq_der.mono Set.Subset.rfl (by simp) (by simp)
  · intro hpr_sup
    rw [naiveBaseSupports_pos_atom] at hpr_sup
    obtain ⟨t, ht, _, hsign, hΓ, hΔ⟩ := atomicDerives_iff.mp hpr_sup
    cases t with
    | assumePos a =>
      have ha : a ∈ (∅ : Set At) := hΓ (by simp)
      exact False.elim ha
    | assumeNeg _ => simp at hsign
    | rule R children =>
      rw [AtomicTree.isDeductionIn_rule] at ht
      rcases ht.1 with ⟨s, rfl⟩ | rfl | rfl
      · simp [andCounterRule1] at hsign
      · obtain ⟨ch₀, rfl, h₀⟩ := forall₂_one ht.2
        have hp_mem : p ∈ ch₀.refutAssumps :=
          (andCounterBase_neg_invariant hpq h₀.1 h₀.2.2).1 h₀.2.1
        have hp_in_tree : p ∈ (AtomicTree.rule (andCounterRule2 p r) [ch₀]).refutAssumps := by
          rw [AtomicTree.refutAssumps_rule, Set.mem_iUnion]
          exact ⟨(⟨p, .neg, ∅, ∅⟩, ch₀), Set.mem_iUnion.mpr ⟨by simp [andCounterRule2], hp_mem,
            Set.notMem_empty p⟩⟩
        exact False.elim (hΔ hp_in_tree)
      · obtain ⟨ch₀, rfl, h₀⟩ := forall₂_one ht.2
        have hq_mem : q ∈ ch₀.refutAssumps :=
          (andCounterBase_neg_invariant hpq h₀.1 h₀.2.2).2 h₀.2.1
        have hq_in_tree : q ∈ (AtomicTree.rule (andCounterRule3 q r) [ch₀]).refutAssumps := by
          rw [AtomicTree.refutAssumps_rule, Set.mem_iUnion]
          exact ⟨(⟨q, .neg, ∅, ∅⟩, ch₀), Set.mem_iUnion.mpr ⟨by simp [andCounterRule3], hq_mem,
            Set.notMem_empty q⟩⟩
        exact False.elim (hΔ hq_in_tree)

/-! ### Literal Premise Witness (`andLiteralCounterBase`) -/

/-- Literal refutation rule `R1 - s` where the left premise concludes `r` instead of `s`. -/
def andLiteralRule1 {At : Type u} (s p q r : At) : AtomicRule At :=
  ⟨[⟨r, .neg, ∅, {p}⟩, ⟨s, .neg, ∅, {q}⟩], s, .neg⟩

/-- Bilateral base using `andLiteralRule1` together with `andCounterRule2` and `andCounterRule3`. -/
def andLiteralCounterBase {At : Type u} (p q r : At) : Base At :=
  {R : AtomicRule At |
    (∃ s : At, R = andLiteralRule1 s p q r) ∨ R = andCounterRule2 p r ∨ R = andCounterRule3 q r}

private def andLiteralExtRule {At : Type u} (p q : At) : AtomicRule At :=
  ⟨[⟨q, .neg, ∅, ∅⟩], p, .neg⟩

private lemma andLiteralExtBase_r_invariant {At : Type u} {p q r : At} (hpr : p ≠ r)
    {t : AtomicTree At}
    (ht : t.IsDeductionIn (insert (andLiteralExtRule p q) (andLiteralCounterBase p q r)))
    (hsign : t.conclSign = .neg) (hconcl : t.concl = r) :
    r ∈ t.refutAssumps := by
  induction t using AtomicTree.recOn' with
  | assumePos _ => simp at hsign
  | assumeNeg a => simp only [AtomicTree.concl_assumeNeg] at hconcl; subst hconcl; simp
  | rule R children ih =>
    rw [AtomicTree.isDeductionIn_rule] at ht
    rcases ht.1 with rfl | ⟨s, rfl⟩ | rfl | rfl
    · simp only [AtomicTree.concl_rule, andLiteralExtRule] at hconcl
      exact absurd hconcl hpr
    · obtain ⟨ch₀, ch₁, rfl, h₀, _⟩ := forall₂_two ht.2
      have hr_mem : r ∈ ch₀.refutAssumps := ih ch₀ (by simp) h₀.1 h₀.2.2 h₀.2.1
      rw [AtomicTree.refutAssumps_rule, Set.mem_iUnion]
      refine ⟨(⟨r, .neg, ∅, {p}⟩, ch₀), Set.mem_iUnion.mpr ⟨?_, hr_mem, ?_⟩⟩
      · simp [andLiteralRule1]
      · simpa using hpr.symm
    · simp [andCounterRule2] at hsign
    · simp [andCounterRule3] at hsign

private lemma andLiteralExtBase_nonempty_refutAssumps {At : Type u} {p q r : At} (hpr : p ≠ r)
    {t : AtomicTree At}
    (ht : t.IsDeductionIn (insert (andLiteralExtRule p q) (andLiteralCounterBase p q r)))
    (hsign : t.conclSign = .neg) :
    t.refutAssumps.Nonempty := by
  induction t using AtomicTree.recOn' with
  | assumePos _ => simp at hsign
  | assumeNeg a => exact ⟨a, by simp⟩
  | rule R children ih =>
    rw [AtomicTree.isDeductionIn_rule] at ht
    rcases ht.1 with rfl | ⟨s, rfl⟩ | rfl | rfl
    · obtain ⟨ch₀, rfl, h₀⟩ := forall₂_one ht.2
      obtain ⟨a, ha⟩ := ih ch₀ (by simp) h₀.1 h₀.2.2
      refine ⟨a, ?_⟩
      rw [AtomicTree.refutAssumps_rule, Set.mem_iUnion]
      exact ⟨(⟨q, .neg, ∅, ∅⟩, ch₀), Set.mem_iUnion.mpr ⟨by simp [andLiteralExtRule], ha,
        Set.notMem_empty a⟩⟩
    · obtain ⟨ch₀, ch₁, rfl, h₀, _⟩ := forall₂_two ht.2
      have hr_mem : r ∈ ch₀.refutAssumps :=
        andLiteralExtBase_r_invariant hpr h₀.1 h₀.2.2 h₀.2.1
      refine ⟨r, ?_⟩
      rw [AtomicTree.refutAssumps_rule, Set.mem_iUnion]
      refine ⟨(⟨r, .neg, ∅, {p}⟩, ch₀), Set.mem_iUnion.mpr ⟨?_, hr_mem, ?_⟩⟩
      · simp [andLiteralRule1]
      · simpa using hpr.symm
    · simp [andCounterRule2] at hsign
    · simp [andCounterRule3] at hsign

/-- Under the literal left-premise conclusion atom `r` in `andLiteralRule1`, naive refutation
support for `p ∧ q` fails in `andLiteralCounterBase p q r` whenever `p ≠ r`. -/
theorem not_naiveBaseSupports_andLiteralCounterBase {At : Type u} {p q r : At} (hpr : p ≠ r) :
    ¬ naiveBaseSupports (andLiteralCounterBase p q r) .neg ((Formula.atom p).and (.atom q)) := by
  intro hsup
  rw [naiveBaseSupports_neg_and] at hsup
  let C : Base At := insert (andLiteralExtRule p q) (andLiteralCounterBase p q r)
  have hBC : andLiteralCounterBase p q r ⊆ C := Set.subset_insert _ _
  have hp_imp : ∀ D : Base At, C ⊆ D →
      naiveBaseSupports D .neg (.atom p) → naiveBaseSupports D .neg (.atom p) :=
    fun _ _ h ↦ h
  have hq_imp : ∀ D : Base At, C ⊆ D →
      naiveBaseSupports D .neg (.atom q) → naiveBaseSupports D .neg (.atom p) := by
    intro D hCD hq
    rw [naiveBaseSupports_neg_atom] at hq ⊢
    have hRext : andLiteralExtRule p q ∈ D := hCD (Set.mem_insert _ _)
    refine AtomicDerives.ofRule hRext fun i hi ↦ ?_
    match i with
    | 0 => exact hq.mono Set.Subset.rfl (by simp) (by simp)
  have hp_sup : naiveBaseSupports C .neg (.atom p) := hsup C hBC p hp_imp hq_imp
  rw [naiveBaseSupports_neg_atom] at hp_sup
  obtain ⟨t, ht, _, hsign, _, hΔ⟩ := atomicDerives_iff.mp hp_sup
  obtain ⟨a, ha⟩ := andLiteralExtBase_nonempty_refutAssumps hpr ht hsign
  exact False.elim (hΔ ha)

end Counterexamples

end Papers.arxiv_2505_01593
