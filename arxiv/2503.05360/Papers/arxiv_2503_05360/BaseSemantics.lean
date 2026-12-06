module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander V. Gheorghiu, "On an inferential semantics for intuitionistic sentential logic",
arXiv:2503.05360, https://arxiv.org/abs/2503.05360 (Journal of Logic and Computation, 2025).
Original paper copyright (c) 2025 the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Logic.Intuitionistic.Lindenbaum
public import Mathlib.Data.Finset.Basic

/-!
# Sandqvist's Base-Extension Semantics for Intuitionistic Sentential Logic

Formalization of Section 2 ("Sandqvist's Base-extension Semantics") of Alexander V. Gheorghiu,
*On an inferential semantics for intuitionistic sentential logic* (`arXiv:2503.05360`), over an
arbitrary universe-polymorphic carrier `P : Type u` of basic sentences.

## Main declarations

- `IntFormula.logicalWeight`: logical weight `w(φ)` used for well-founded semantic induction.
- `BaseExtension.AtomicRule`, `BaseExtension.AtomicRule.nullary`,
  `BaseExtension.AtomicRule.atoms`, `BaseExtension.Base`: atomic rules, nullary rules, finite
  occurring-atom sets, and bases as sets of atomic rules.
- `BaseExtension.BaseDerives`, `BaseExtension.BaseDerives.mono_base`,
  `BaseExtension.BaseDerives.mono_ctx`, `BaseExtension.BaseDerives.cut`,
  `BaseExtension.baseDerives_insert_iff`, `BaseExtension.baseDerives_iff_forall_extension`:
  derivability in a base, base/context monotonicity, cut, and Sandqvist's extension lemma for
  discharged assumptions.
- `BaseExtension.suppEmpty`, `BaseExtension.suppCtx`, `BaseExtension.SuppValid`,
  `BaseExtension.suppEmpty_mono`, `BaseExtension.suppCtx_mono`,
  `BaseExtension.suppValid_iff_suppCtx_empty`, `BaseExtension.suppValid_empty_iff_suppEmpty_empty`:
  base support from the empty context, contextual support, base validity, monotonicity, and the
  empty-base reduction lemma.
- `BaseExtension.suppEmpty_efq`, `BaseExtension.suppEmpty_or_elim`,
  `BaseExtension.suppCtx_of_intProvable`, `IntProvable.suppValid`: ex falso, disjunction
  elimination, and soundness of intuitionistic Hilbert provability `IntProvable` with respect to
  base-extension semantics.
- `BaseExtension.suppEmpty_imp_self`, `BaseExtension.not_suppValid_empty_bot`,
  `BaseExtension.exists_baseDerives_nonempty`: non-vacuity and concrete rule-derivation checks.

## Source correspondence

- `main.tex` (Section 2, lines 93–189):
  - Atomic rule and base: `BaseExtension.AtomicRule`, `BaseExtension.AtomicRule.nullary`,
    `BaseExtension.AtomicRule.atoms`, `BaseExtension.Base`.
  - Definition 3 (`main.tex:122–129`): `BaseExtension.BaseDerives`,
    `BaseExtension.BaseDerives.mono_base`, `BaseExtension.BaseDerives.mono_ctx`,
    `BaseExtension.BaseDerives.cut`, `BaseExtension.baseDerives_insert_iff`,
    `BaseExtension.baseDerives_iff_forall_extension`.
  - Definition 4 and Figure 1 (`main.tex:132–160`): `IntFormula.logicalWeight`,
    `BaseExtension.suppEmpty`, `BaseExtension.suppCtx`, `BaseExtension.SuppValid`,
    `BaseExtension.suppEmpty_mono`, `BaseExtension.suppCtx_mono`,
    `BaseExtension.suppEmpty_efq`, `BaseExtension.suppEmpty_or_elim`,
    `BaseExtension.suppCtx_of_intProvable`, `IntProvable.suppValid`.
  - Lemma 1 (`main.tex:183–186`): `BaseExtension.suppValid_iff_suppCtx_empty`,
    `BaseExtension.suppValid_empty_iff_suppEmpty_empty`.
-/

public section

universe u

namespace Papers.arxiv_2503_05360

namespace IntFormula

open _root_.IntFormula

section LogicalWeight

variable {P : Type u}

/-- Logical weight `w(φ)` of an intuitionistic formula `φ : IntFormula P` used for well-founded
semantic induction in base-extension semantics: `0` on atoms, `1` on `⊥`, and
`w(φ₁) + w(φ₂) + 1` on binary connectives. -/
@[expose] def logicalWeight : IntFormula P → ℕ
  | .var _ => 0
  | .bot => 1
  | .and φ ψ | .or φ ψ | .imp φ ψ => logicalWeight φ + logicalWeight ψ + 1

/-- Atomic variables have logical weight `0`. -/
@[simp, grind =] lemma logicalWeight_var (p : P) : logicalWeight (var p) = 0 := rfl

/-- Falsum `bot` has logical weight `1`. -/
@[simp, grind =] lemma logicalWeight_bot : logicalWeight (bot : IntFormula P) = 1 := rfl

/-- Logical weight of a conjunction is `logicalWeight φ + logicalWeight ψ + 1`. -/
@[simp, grind =] lemma logicalWeight_and (φ ψ : IntFormula P) :
    logicalWeight (φ.and ψ) = logicalWeight φ + logicalWeight ψ + 1 := rfl

/-- Logical weight of a disjunction is `logicalWeight φ + logicalWeight ψ + 1`. -/
@[simp, grind =] lemma logicalWeight_or (φ ψ : IntFormula P) :
    logicalWeight (φ.or ψ) = logicalWeight φ + logicalWeight ψ + 1 := rfl

/-- Logical weight of an implication is `logicalWeight φ + logicalWeight ψ + 1`. -/
@[simp, grind =] lemma logicalWeight_imp (φ ψ : IntFormula P) :
    logicalWeight (φ.imp ψ) = logicalWeight φ + logicalWeight ψ + 1 := rfl

/-- Syntactic verum `top` has logical weight `3`. -/
@[simp, grind =] lemma logicalWeight_top : logicalWeight (top : IntFormula P) = 3 := rfl

/-- Logical weight of `φ.neg` equals `logicalWeight φ + 2`. -/
@[simp, grind =] lemma logicalWeight_neg (φ : IntFormula P) :
    logicalWeight φ.neg = logicalWeight φ + 2 := by
  simp [neg_def]

/-- Variable renaming `IntFormula.map f` preserves logical weight. -/
@[simp, grind =] lemma logicalWeight_map {Q : Type*} (f : P → Q) (φ : IntFormula P) :
    logicalWeight (φ.map f) = logicalWeight φ := by
  induction φ <;> simp [*]

end LogicalWeight

end IntFormula

namespace BaseExtension

/-! ### Atomic Rules, Bases, and Base Derivability -/

/-- An atomic inference rule `(P₁ ⇒ p₁), …, (Pₙ ⇒ pₙ) ⇒ c` over basic sentences `P : Type u`,
pairing each discharged premise assumption set `Pᵢ : Finset P` with its premise atom `pᵢ : P`,
and recording conclusion atom `c : P`. -/
@[ext]
structure AtomicRule (P : Type u) where
  /-- List of discharged premise pairs `(Pᵢ, pᵢ)` representing `Pᵢ ⇒ pᵢ`. -/
  premises : List (Finset P × P)
  /-- Conclusion basic sentence `c` of the rule. -/
  conclusion : P
  deriving DecidableEq

namespace AtomicRule

section API

variable {P : Type u}

/-- Nullary atomic rule `ε ⇒ c` having no premises and conclusion `c`. -/
abbrev nullary (c : P) : AtomicRule P := ⟨[], c⟩

/-- Definitional unfolding of `AtomicRule.nullary`. -/
lemma nullary_def (c : P) : nullary c = ⟨[], c⟩ := rfl

/-- `AtomicRule.nullary` is injective. -/
theorem nullary_injective : Function.Injective (nullary : P → AtomicRule P) :=
  fun _ _ h ↦ (mk.inj h).2

/-- Equivalence characterizing equality of nullary rules. -/
lemma nullary_inj {c d : P} : nullary c = nullary d ↔ c = d :=
  nullary_injective.eq_iff

/-- Finite set of all basic sentences occurring in an atomic rule `r` (its conclusion together with
all premise conclusions and discharged assumption atoms). -/
@[expose] def atoms [DecidableEq P] (r : AtomicRule P) : Finset P :=
  insert r.conclusion (r.premises.foldr (fun pr acc ↦ insert pr.2 (pr.1 ∪ acc)) ∅)

/-- Definitional unfolding of `AtomicRule.atoms`. -/
lemma atoms_def [DecidableEq P] (r : AtomicRule P) :
    r.atoms =
      insert r.conclusion (r.premises.foldr (fun pr acc ↦ insert pr.2 (pr.1 ∪ acc)) ∅) := rfl

private lemma mem_foldr_atoms_iff [DecidableEq P] (l : List (Finset P × P)) (p : P) :
    p ∈ l.foldr (fun pr acc ↦ insert pr.2 (pr.1 ∪ acc)) ∅ ↔
      ∃ pr ∈ l, p ∈ pr.1 ∨ p = pr.2 := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldr_cons, Finset.mem_insert, Finset.mem_union, List.mem_cons,
      exists_eq_or_imp, ih]
    grind

/-- Membership in `r.atoms` holds iff `p` is the conclusion or appears in a premise of `r`. -/
@[simp, grind =] lemma mem_atoms_iff [DecidableEq P] {r : AtomicRule P} {p : P} :
    p ∈ r.atoms ↔ p = r.conclusion ∨ ∃ pr ∈ r.premises, p ∈ pr.1 ∨ p = pr.2 := by
  rw [atoms_def, Finset.mem_insert, mem_foldr_atoms_iff]

/-- The atoms of a nullary rule `ε ⇒ c` are precisely `{c}`. -/
@[simp, grind =] lemma atoms_nullary [DecidableEq P] (c : P) :
    (nullary c).atoms = {c} := by
  ext p; simp

/-- The conclusion of an atomic rule always belongs to `r.atoms`. -/
lemma conclusion_mem_atoms [DecidableEq P] (r : AtomicRule P) : r.conclusion ∈ r.atoms :=
  mem_atoms_iff.mpr (Or.inl rfl)

/-- The premise target atom `pr.2` belongs to `r.atoms` for every `pr ∈ r.premises`. -/
lemma premise_snd_mem_atoms [DecidableEq P] {r : AtomicRule P} {pr : Finset P × P}
    (hpr : pr ∈ r.premises) : pr.2 ∈ r.atoms :=
  mem_atoms_iff.mpr (Or.inr ⟨pr, hpr, Or.inr rfl⟩)

/-- Discharged premise assumptions `pr.1` are contained in `r.atoms` for every `pr ∈ r.premises`. -/
lemma premise_fst_subset_atoms [DecidableEq P] {r : AtomicRule P} {pr : Finset P × P}
    (hpr : pr ∈ r.premises) : pr.1 ⊆ r.atoms :=
  fun _ hp ↦ mem_atoms_iff.mpr (Or.inr ⟨pr, hpr, Or.inl hp⟩)

end API

end AtomicRule

/-- A base over `P : Type u` is a set of atomic rules. -/
abbrev Base (P : Type u) := Set (AtomicRule P)

/-- Derivability `BaseDerives B Q p` (`Q ⊢_B p`) of a basic sentence `p : P` from assumptions
`Q : Set P` in a base `B : Base P`. -/
inductive BaseDerives {P : Type u} (B : Base P) : Set P → P → Prop where
  /-- Hypothesis rule: every `p ∈ Q` is derivable from `Q`. -/
  | hyp {Q : Set P} {p : P} : p ∈ Q → BaseDerives B Q p
  /-- Nullary rule: if `ε ⇒ c` belongs to `B`, then `c` is derivable from any `Q`. -/
  | nullary {Q : Set P} {c : P} : AtomicRule.nullary c ∈ B → BaseDerives B Q c
  /-- General rule application: if `r ∈ B` and `Q ∪ pr.1 ⊢_B pr.2` for all `pr ∈ r.premises`,
  then `Q ⊢_B r.conclusion`. -/
  | rule {Q : Set P} {r : AtomicRule P} : r ∈ B →
      (∀ pr ∈ r.premises, BaseDerives B (Q ∪ pr.1) pr.2) →
      BaseDerives B Q r.conclusion

section BaseDerivesMetatheory

variable {P : Type u} {B C : Base P} {Q R : Set P} {q p : P}

/-- Base monotonicity for `BaseDerives`: if `B ⊆ C` and `Q ⊢_B p`, then `Q ⊢_C p`. -/
theorem BaseDerives.mono_base (hBC : B ⊆ C) (h : BaseDerives B Q p) : BaseDerives C Q p := by
  induction h with
  | hyp ha => exact .hyp ha
  | nullary hc => exact .nullary (hBC hc)
  | rule hr _ ih => exact .rule (hBC hr) ih

/-- Context monotonicity (weakening) for `BaseDerives`: if `Q ⊆ R` and `Q ⊢_B p`, then
`R ⊢_B p`. -/
theorem BaseDerives.mono_ctx (hQR : Q ⊆ R) (h : BaseDerives B Q p) : BaseDerives B R p := by
  induction h generalizing R with
  | hyp ha => exact .hyp (hQR ha)
  | nullary hc => exact .nullary hc
  | rule hr _ ih =>
    exact .rule hr fun pr hpr ↦ ih pr hpr (Set.union_subset_union_left _ hQR)

/-- Cut (transitivity of derivability) for `BaseDerives`: if `R ⊢_B p` and `Q ⊢_B a` for every
`a ∈ R`, then `Q ⊢_B p`. -/
theorem BaseDerives.cut (h : BaseDerives B R p) (hRQ : ∀ a ∈ R, BaseDerives B Q a) :
    BaseDerives B Q p := by
  induction h generalizing Q with
  | hyp ha => exact hRQ _ ha
  | nullary hc => exact .nullary hc
  | rule hr _ ih =>
    refine .rule hr fun pr hpr ↦ ih pr hpr fun a ha ↦ ?_
    rcases ha with haR | hapr
    · exact (hRQ a haR).mono_ctx Set.subset_union_left
    · exact .hyp (Set.mem_union_right _ hapr)

private lemma baseDerives_of_union_nullary {B : Base P} {Q R : Set P} {p : P}
    (h : BaseDerives (B ∪ AtomicRule.nullary '' Q) R p) : BaseDerives B (Q ∪ R) p := by
  induction h with
  | hyp ha => exact .hyp (Set.mem_union_right _ ha)
  | @nullary _ c hc =>
    rcases hc with hcB | ⟨a, haQ, hEq⟩
    · exact .nullary hcB
    · cases hEq; exact .hyp (Set.mem_union_left _ haQ)
  | @rule _ r hr _ ih =>
    rcases hr with hrB | ⟨a, haQ, hEq⟩
    · refine .rule hrB fun pr hpr ↦ (ih pr hpr).mono_ctx ?_
      rw [Set.union_assoc]
    · cases hEq; exact .hyp (Set.mem_union_left _ haQ)

/-- Sandqvist's extension characterization of contextual base derivability: `Q ⊢_B p` holds iff
every base `C ⊇ B` deriving all atoms of `Q` from `∅` also derives `p` from `∅`. -/
theorem baseDerives_iff_forall_extension :
    BaseDerives B Q p ↔
      ∀ C : Base P, B ⊆ C → (∀ a ∈ Q, BaseDerives C ∅ a) → BaseDerives C ∅ p := by
  refine ⟨fun h C hBC hQ ↦ (h.mono_base hBC).cut hQ, fun h ↦ ?_⟩
  have hC : BaseDerives (B ∪ AtomicRule.nullary '' Q) ∅ p :=
    h (B ∪ AtomicRule.nullary '' Q) Set.subset_union_left fun a ha ↦
      .nullary (Set.mem_union_right _ ⟨a, ha, rfl⟩)
  simpa only [Set.union_empty] using baseDerives_of_union_nullary hC

/-- Discharge characterization for an inserted assumption: `insert q Q ⊢_B p` holds iff every
extension `C ⊇ B` deriving `q` from `Q` also derives `p` from `Q`. -/
theorem baseDerives_insert_iff :
    BaseDerives B (insert q Q) p ↔
      ∀ C : Base P, B ⊆ C → BaseDerives C Q q → BaseDerives C Q p := by
  refine ⟨fun h C hBC hq ↦ (h.mono_base hBC).cut fun a ha ↦ ?_, fun h ↦ ?_⟩
  · rcases Set.mem_insert_iff.mp ha with rfl | haQ
    · exact hq
    · exact .hyp haQ
  · have hC : BaseDerives (B ∪ AtomicRule.nullary '' {q}) Q p :=
      h (B ∪ AtomicRule.nullary '' {q}) Set.subset_union_left
        (.nullary (Set.mem_union_right _ ⟨q, Set.mem_singleton q, rfl⟩))
    simpa only [Set.singleton_union] using baseDerives_of_union_nullary hC

/-- Singleton assumption characterization for base derivability: `{q} ⊢_B p` holds iff every
extension `C ⊇ B` deriving `q` from `∅` derives `p` from `∅`. -/
theorem baseDerives_singleton_iff :
    BaseDerives B {q} p ↔
      ∀ C : Base P, B ⊆ C → BaseDerives C ∅ q → BaseDerives C ∅ p := by
  simpa using baseDerives_insert_iff (B := B) (Q := ∅) (q := q) (p := p)

end BaseDerivesMetatheory

/-! ### Sandqvist's Support Relation and Base Validity -/

section Support

variable {P : Type u}

/-- Empty-context support `⊩_B φ` (`suppEmpty B φ`) in Sandqvist's base-extension semantics,
defined by well-founded recursion on `φ.logicalWeight`. -/
def suppEmpty (B : Base P) (φ : IntFormula P) : Prop :=
  match φ with
  | .var p => BaseDerives B ∅ p
  | .bot => ∀ p : P, suppEmpty B (.var p)
  | .and φ ψ => suppEmpty B φ ∧ suppEmpty B ψ
  | .imp φ ψ => ∀ C : Base P, B ⊆ C → suppEmpty C φ → suppEmpty C ψ
  | .or φ ψ =>
    ∀ C : Base P, B ⊆ C → ∀ p : P,
      (∀ D : Base P, C ⊆ D → suppEmpty D φ → suppEmpty D (.var p)) →
      (∀ D : Base P, C ⊆ D → suppEmpty D ψ → suppEmpty D (.var p)) →
      suppEmpty C (.var p)
termination_by IntFormula.logicalWeight φ
decreasing_by all_goals (simp only [IntFormula.logicalWeight]; omega)

/-- Definitional unfolding of `BaseExtension.suppEmpty`. -/
lemma suppEmpty_def (B : Base P) (φ : IntFormula P) :
    suppEmpty B φ =
      match φ with
      | .var p => BaseDerives B ∅ p
      | .bot => ∀ p : P, suppEmpty B (.var p)
      | .and φ ψ => suppEmpty B φ ∧ suppEmpty B ψ
      | .imp φ ψ => ∀ C : Base P, B ⊆ C → suppEmpty C φ → suppEmpty C ψ
      | .or φ ψ =>
        ∀ C : Base P, B ⊆ C → ∀ p : P,
          (∀ D : Base P, C ⊆ D → suppEmpty D φ → suppEmpty D (.var p)) →
          (∀ D : Base P, C ⊆ D → suppEmpty D ψ → suppEmpty D (.var p)) →
          suppEmpty C (.var p) := by
  cases φ <;> rw [suppEmpty]

/-- Atomic support clause `(At)`: `⊩_B p ↔ ∅ ⊢_B p`. -/
@[simp, grind =] lemma suppEmpty_var (B : Base P) (p : P) :
    suppEmpty B (.var p) ↔ BaseDerives B ∅ p := by
  rw [suppEmpty]

/-- Falsum support clause `(⊥)`: `⊩_B ⊥ ↔ ∀ p : P, ⊩_B p`. -/
@[grind =] lemma suppEmpty_bot (B : Base P) :
    suppEmpty B (.bot : IntFormula P) ↔ ∀ p : P, suppEmpty B (.var p) := by
  rw [suppEmpty]

/-- Conjunction support clause `(∧)`: `⊩_B φ ∧ ψ ↔ ⊩_B φ ∧ ⊩_B ψ`. -/
@[simp, grind =] lemma suppEmpty_and (B : Base P) (φ ψ : IntFormula P) :
    suppEmpty B (φ.and ψ) ↔ suppEmpty B φ ∧ suppEmpty B ψ := by
  rw [suppEmpty]

/-- Implication support clause `(→)`: `⊩_B φ → ψ ↔ ∀ C ⊇ B, ⊩_C φ → ⊩_C ψ`. -/
@[simp, grind =] lemma suppEmpty_imp (B : Base P) (φ ψ : IntFormula P) :
    suppEmpty B (φ.imp ψ) ↔ ∀ C : Base P, B ⊆ C → suppEmpty C φ → suppEmpty C ψ := by
  rw [suppEmpty]

/-- Disjunction support clause `(∨)`. -/
@[grind =] lemma suppEmpty_or (B : Base P) (φ ψ : IntFormula P) :
    suppEmpty B (φ.or ψ) ↔
      ∀ C : Base P, B ⊆ C → ∀ p : P,
        (∀ D : Base P, C ⊆ D → suppEmpty D φ → suppEmpty D (.var p)) →
        (∀ D : Base P, C ⊆ D → suppEmpty D ψ → suppEmpty D (.var p)) →
        suppEmpty C (.var p) := by
  rw [suppEmpty]

/-- Base monotonicity of empty-context support: if `B ⊆ C` and `⊩_B φ`, then `⊩_C φ`. -/
theorem suppEmpty_mono {B C : Base P} {φ : IntFormula P} (hBC : B ⊆ C) (h : suppEmpty B φ) :
    suppEmpty C φ := by
  induction hn : IntFormula.logicalWeight φ using Nat.strong_induction_on generalizing φ B C with
  | ind n ih =>
    cases φ with
    | var p =>
      rw [suppEmpty_var] at h ⊢
      exact h.mono_base hBC
    | bot =>
      rw [suppEmpty_bot] at h ⊢
      intro p
      have hlt : IntFormula.logicalWeight (.var p : IntFormula P) < n := by
        rw [← hn]; simp
      exact ih _ hlt hBC (h p) rfl
    | and φ₁ φ₂ =>
      rw [suppEmpty_and] at h ⊢
      have hlt₁ : IntFormula.logicalWeight φ₁ < n := by rw [← hn]; simp; omega
      have hlt₂ : IntFormula.logicalWeight φ₂ < n := by rw [← hn]; simp; omega
      exact ⟨ih _ hlt₁ hBC h.1 rfl, ih _ hlt₂ hBC h.2 rfl⟩
    | imp φ₁ φ₂ =>
      rw [suppEmpty_imp] at h ⊢
      intro D hCD h₁
      exact h D (hBC.trans hCD) h₁
    | or φ₁ φ₂ =>
      rw [suppEmpty_or] at h ⊢
      intro D hCD p k₁ k₂
      exact h D (hBC.trans hCD) p k₁ k₂

/-- Contextual support `Γ ⊩_B φ` (`suppCtx B Γ φ`): every base extension `C ⊇ B` supporting all
formulas in `Γ` also supports `φ`. -/
@[expose] def suppCtx (B : Base P) (Γ : Set (IntFormula P)) (φ : IntFormula P) : Prop :=
  ∀ C : Base P, B ⊆ C → (∀ ψ ∈ Γ, suppEmpty C ψ) → suppEmpty C φ

/-- Definitional unfolding of `BaseExtension.suppCtx`. -/
lemma suppCtx_def (B : Base P) (Γ : Set (IntFormula P)) (φ : IntFormula P) :
    suppCtx B Γ φ = ∀ C : Base P, B ⊆ C → (∀ ψ ∈ Γ, suppEmpty C ψ) → suppEmpty C φ := rfl

/-- Characterization of contextual support `BaseExtension.suppCtx`. -/
@[grind =] theorem suppCtx_iff {B : Base P} {Γ : Set (IntFormula P)} {φ : IntFormula P} :
    suppCtx B Γ φ ↔ ∀ C : Base P, B ⊆ C → (∀ ψ ∈ Γ, suppEmpty C ψ) → suppEmpty C φ := Iff.rfl

/-- Contextual support from the empty context coincides with empty-context support:
`∅ ⊩_B φ ↔ ⊩_B φ`. -/
@[simp, grind =] theorem suppCtx_empty_iff {B : Base P} {φ : IntFormula P} :
    suppCtx B ∅ φ ↔ suppEmpty B φ :=
  ⟨fun h ↦ h B Set.Subset.rfl fun _ hmem ↦ hmem.elim,
   fun h _ hBC _ ↦ suppEmpty_mono hBC h⟩

/-- Contextual support from a singleton context coincides with implication support:
`{φ} ⊩_B ψ ↔ ⊩_B φ → ψ`. -/
@[simp, grind =] theorem suppCtx_singleton_iff {B : Base P} {φ ψ : IntFormula P} :
    suppCtx B {φ} ψ ↔ suppEmpty B (φ.imp ψ) := by
  rw [suppCtx_iff, suppEmpty_imp]
  exact ⟨fun h C hBC hφ ↦ h C hBC (by simpa),
    fun h C hBC hmem ↦ h C hBC (hmem φ (Set.mem_singleton φ))⟩

/-- Contextual-support characterization of implication support `(→)`:
`⊩_B φ → ψ ↔ {φ} ⊩_B ψ`. -/
theorem suppEmpty_imp_iff_suppCtx {B : Base P} {φ ψ : IntFormula P} :
    suppEmpty B (φ.imp ψ) ↔ suppCtx B {φ} ψ :=
  suppCtx_singleton_iff.symm

/-- Contextual-support characterization of disjunction support `(∨)`:
`⊩_B φ ∨ ψ ↔ ∀ C ⊇ B, ∀ p : P, {φ} ⊩_C p → {ψ} ⊩_C p → ⊩_C p`. -/
theorem suppEmpty_or_iff_suppCtx {B : Base P} {φ ψ : IntFormula P} :
    suppEmpty B (φ.or ψ) ↔
      ∀ C : Base P, B ⊆ C → ∀ p : P,
        suppCtx C {φ} (.var p) → suppCtx C {ψ} (.var p) → suppEmpty C (.var p) := by
  rw [suppEmpty_or]
  simp only [suppCtx_singleton_iff, suppEmpty_imp]

/-- Semantic deduction theorem for contextual support:
`insert θ Γ ⊩_B ψ ↔ Γ ⊩_B θ → ψ`. -/
theorem suppCtx_insert_iff {B : Base P} {Γ : Set (IntFormula P)} {θ ψ : IntFormula P} :
    suppCtx B (insert θ Γ) ψ ↔ suppCtx B Γ (θ.imp ψ) := by
  rw [suppCtx_iff, suppCtx_iff]
  refine ⟨fun h C hBC hΓ ↦ (suppEmpty_imp C θ ψ).mpr fun D hCD hθ ↦ ?_,
    fun h C hBC hins ↦ ?_⟩
  · refine h D (hBC.trans hCD) fun α hα ↦ ?_
    rcases Set.mem_insert_iff.mp hα with rfl | hαΓ
    · exact hθ
    · exact suppEmpty_mono hCD (hΓ α hαΓ)
  · exact (suppEmpty_imp C θ ψ).mp
      (h C hBC fun α hα ↦ hins α (Set.mem_insert_of_mem θ hα))
      C Set.Subset.rfl (hins θ (Set.mem_insert θ Γ))

/-- Base monotonicity of contextual support: if `B ⊆ C` and `Γ ⊩_B φ`, then `Γ ⊩_C φ`. -/
theorem suppCtx_mono {B C : Base P} {Γ : Set (IntFormula P)} {φ : IntFormula P}
    (hBC : B ⊆ C) (h : suppCtx B Γ φ) : suppCtx C Γ φ :=
  fun D hCD hΓ ↦ h D (hBC.trans hCD) hΓ

/-- Context monotonicity (weakening) of contextual support: if `Γ ⊆ Δ` and `Γ ⊩_B φ`, then
`Δ ⊩_B φ`. -/
theorem suppCtx_mono_ctx {B : Base P} {Γ Δ : Set (IntFormula P)} {φ : IntFormula P}
    (hΓΔ : Γ ⊆ Δ) (h : suppCtx B Γ φ) : suppCtx B Δ φ :=
  fun C hBC hΔ ↦ h C hBC fun ψ hψ ↦ hΔ ψ (hΓΔ hψ)

/-- Universal base validity `Γ ⊩ φ` (`SuppValid Γ φ`): `Γ ⊩_B φ` holds in every base `B`. -/
@[expose] def SuppValid (Γ : Set (IntFormula P)) (φ : IntFormula P) : Prop :=
  ∀ B : Base P, suppCtx B Γ φ

/-- Definitional unfolding of `BaseExtension.SuppValid`. -/
lemma suppValid_def (Γ : Set (IntFormula P)) (φ : IntFormula P) :
    SuppValid Γ φ = ∀ B : Base P, suppCtx B Γ φ := rfl

/-- Characterization of universal base validity `BaseExtension.SuppValid`. -/
@[grind =] theorem suppValid_iff {Γ : Set (IntFormula P)} {φ : IntFormula P} :
    SuppValid Γ φ ↔ ∀ B : Base P, suppCtx B Γ φ := Iff.rfl

/-- Empty-base characterization of universal validity: `Γ ⊩ φ ↔ Γ ⊩_∅ φ`. -/
theorem suppValid_iff_suppCtx_empty {Γ : Set (IntFormula P)} {φ : IntFormula P} :
    SuppValid Γ φ ↔ suppCtx ∅ Γ φ :=
  ⟨fun h ↦ h ∅, fun h B ↦ suppCtx_mono (Set.empty_subset B) h⟩

/-- Empty-base, empty-context validity characterization: `∅ ⊩ φ ↔ ⊩_∅ φ`. -/
theorem suppValid_empty_iff_suppEmpty_empty {φ : IntFormula P} :
    SuppValid ∅ φ ↔ suppEmpty ∅ φ := by
  rw [suppValid_iff_suppCtx_empty, suppCtx_empty_iff]

end Support

/-! ### Soundness of Intuitionistic Provability -/

section Soundness

variable {P : Type u}

/-- Ex falso quodlibet for empty-context support: if `⊩_B ⊥`, then `⊩_B φ` for every formula
`φ`. -/
theorem suppEmpty_efq {B : Base P} (φ : IntFormula P) (h : suppEmpty B .bot) :
    suppEmpty B φ := by
  induction φ generalizing B with
  | var p => exact (suppEmpty_bot B).mp h p
  | bot => exact h
  | and φ₁ φ₂ ih₁ ih₂ => exact (suppEmpty_and B φ₁ φ₂).mpr ⟨ih₁ h, ih₂ h⟩
  | imp φ₁ φ₂ _ ih₂ =>
    exact (suppEmpty_imp B φ₁ φ₂).mpr fun C hBC _ ↦ ih₂ (suppEmpty_mono hBC h)
  | or φ₁ φ₂ _ _ =>
    refine (suppEmpty_or B φ₁ φ₂).mpr fun C hBC p _ _ ↦ ?_
    exact (suppEmpty_bot C).mp (suppEmpty_mono hBC h) p

/-- Disjunction elimination for empty-context support: if `⊩_C φ ∨ ψ`, `⊩_C φ → χ`, and
`⊩_C ψ → χ`, then `⊩_C χ`. -/
theorem suppEmpty_or_elim {C : Base P} {φ ψ χ : IntFormula P}
    (hor : suppEmpty C (φ.or ψ))
    (h₁ : suppEmpty C (φ.imp χ))
    (h₂ : suppEmpty C (ψ.imp χ)) : suppEmpty C χ := by
  induction χ generalizing C with
  | var p =>
    rw [suppEmpty_or] at hor
    rw [suppEmpty_imp] at h₁ h₂
    exact hor C Set.Subset.rfl p h₁ h₂
  | bot =>
    rw [suppEmpty_bot]
    rw [suppEmpty_or] at hor
    rw [suppEmpty_imp] at h₁ h₂
    intro p
    exact hor C Set.Subset.rfl p
      (fun D hCD hφ ↦ (suppEmpty_bot D).mp (h₁ D hCD hφ) p)
      (fun D hCD hψ ↦ (suppEmpty_bot D).mp (h₂ D hCD hψ) p)
  | and χ₁ χ₂ ih₁ ih₂ =>
    rw [suppEmpty_imp] at h₁ h₂
    rw [suppEmpty_and]
    exact ⟨ih₁ hor ((suppEmpty_imp C φ χ₁).mpr fun D hCD hφ ↦
          ((suppEmpty_and D χ₁ χ₂).mp (h₁ D hCD hφ)).1)
        ((suppEmpty_imp C ψ χ₁).mpr fun D hCD hψ ↦
          ((suppEmpty_and D χ₁ χ₂).mp (h₂ D hCD hψ)).1),
      ih₂ hor ((suppEmpty_imp C φ χ₂).mpr fun D hCD hφ ↦
          ((suppEmpty_and D χ₁ χ₂).mp (h₁ D hCD hφ)).2)
        ((suppEmpty_imp C ψ χ₂).mpr fun D hCD hψ ↦
          ((suppEmpty_and D χ₁ χ₂).mp (h₂ D hCD hψ)).2)⟩
  | imp χ₁ χ₂ _ ih₂ =>
    rw [suppEmpty_imp] at h₁ h₂ ⊢
    intro D hCD hχ₁
    refine ih₂ (suppEmpty_mono hCD hor) ?_ ?_
    · rw [suppEmpty_imp]
      intro E hDE hφ
      exact (suppEmpty_imp E χ₁ χ₂).mp (h₁ E (hCD.trans hDE) hφ) E Set.Subset.rfl
        (suppEmpty_mono hDE hχ₁)
    · rw [suppEmpty_imp]
      intro E hDE hψ
      exact (suppEmpty_imp E χ₁ χ₂).mp (h₂ E (hCD.trans hDE) hψ) E Set.Subset.rfl
        (suppEmpty_mono hDE hχ₁)
  | or χ₁ χ₂ _ _ =>
    rw [suppEmpty_or]
    intro D hCD p k₁ k₂
    refine (suppEmpty_or D φ ψ).mp (suppEmpty_mono hCD hor) D Set.Subset.rfl p ?_ ?_
    · intro E hDE hφ
      have hE : suppEmpty E (χ₁.or χ₂) :=
        (suppEmpty_imp C φ (χ₁.or χ₂)).mp h₁ E (hCD.trans hDE) hφ
      exact (suppEmpty_or E χ₁ χ₂).mp hE E Set.Subset.rfl p
        (fun F hEF hχ₁ ↦ k₁ F (hDE.trans hEF) hχ₁)
        (fun F hEF hχ₂ ↦ k₂ F (hDE.trans hEF) hχ₂)
    · intro E hDE hψ
      have hE : suppEmpty E (χ₁.or χ₂) :=
        (suppEmpty_imp C ψ (χ₁.or χ₂)).mp h₂ E (hCD.trans hDE) hψ
      exact (suppEmpty_or E χ₁ χ₂).mp hE E Set.Subset.rfl p
        (fun F hEF hχ₁ ↦ k₁ F (hDE.trans hEF) hχ₁)
        (fun F hEF hχ₂ ↦ k₂ F (hDE.trans hEF) hχ₂)

/-- Soundness of intuitionistic Hilbert provability `IntProvable` relative to any base `B`:
if `Γ ⊢_IPC φ`, then `Γ ⊩_B φ`. -/
theorem suppCtx_of_intProvable {B : Base P} {Γ : Set (IntFormula P)} {φ : IntFormula P}
    (h : IntProvable Γ φ) : suppCtx B Γ φ := by
  induction h with
  | hyp hmem =>
    intro C _ hΓ
    exact hΓ _ hmem
  | mp _ _ ih₁ ih₂ =>
    intro C hBC hΓ
    exact (suppEmpty_imp C _ _).mp (ih₁ C hBC hΓ) C Set.Subset.rfl (ih₂ C hBC hΓ)
  | axI1 φ ψ =>
    intro C _ _
    refine (suppEmpty_imp C φ (ψ.imp φ)).mpr fun D _ hφ ↦ ?_
    exact (suppEmpty_imp D ψ φ).mpr fun E hDE _ ↦ suppEmpty_mono hDE hφ
  | axI2 φ ψ χ =>
    intro C _ _
    refine (suppEmpty_imp C (φ.imp (ψ.imp χ)) ((φ.imp ψ).imp (φ.imp χ))).mpr fun D _ h₁ ↦ ?_
    refine (suppEmpty_imp D (φ.imp ψ) (φ.imp χ)).mpr fun E hDE h₂ ↦ ?_
    refine (suppEmpty_imp E φ χ).mpr fun F hEF hφ ↦ ?_
    have hDF : D ⊆ F := hDE.trans hEF
    have hψχ : suppEmpty F (ψ.imp χ) := (suppEmpty_imp D φ (ψ.imp χ)).mp h₁ F hDF hφ
    have hψ : suppEmpty F ψ := (suppEmpty_imp E φ ψ).mp h₂ F hEF hφ
    exact (suppEmpty_imp F ψ χ).mp hψχ F Set.Subset.rfl hψ
  | axC1 φ ψ =>
    intro C _ _
    exact (suppEmpty_imp C (φ.and ψ) φ).mpr fun D _ h ↦ ((suppEmpty_and D φ ψ).mp h).1
  | axC2 φ ψ =>
    intro C _ _
    exact (suppEmpty_imp C (φ.and ψ) ψ).mpr fun D _ h ↦ ((suppEmpty_and D φ ψ).mp h).2
  | axC3 φ ψ =>
    intro C _ _
    refine (suppEmpty_imp C φ (ψ.imp (φ.and ψ))).mpr fun D _ hφ ↦ ?_
    exact (suppEmpty_imp D ψ (φ.and ψ)).mpr fun E hDE hψ ↦
      (suppEmpty_and E φ ψ).mpr ⟨suppEmpty_mono hDE hφ, hψ⟩
  | axD1 φ ψ =>
    intro C _ _
    refine (suppEmpty_imp C φ (φ.or ψ)).mpr fun D _ hφ ↦ ?_
    exact (suppEmpty_or D φ ψ).mpr fun E hDE p k₁ _ ↦
      k₁ E Set.Subset.rfl (suppEmpty_mono hDE hφ)
  | axD2 φ ψ =>
    intro C _ _
    refine (suppEmpty_imp C ψ (φ.or ψ)).mpr fun D _ hψ ↦ ?_
    exact (suppEmpty_or D φ ψ).mpr fun E hDE p _ k₂ ↦
      k₂ E Set.Subset.rfl (suppEmpty_mono hDE hψ)
  | axD3 φ ψ χ =>
    intro C _ _
    refine (suppEmpty_imp C (φ.imp χ) ((ψ.imp χ).imp ((φ.or ψ).imp χ))).mpr fun D _ h₁ ↦ ?_
    refine (suppEmpty_imp D (ψ.imp χ) ((φ.or ψ).imp χ)).mpr fun E hDE h₂ ↦ ?_
    refine (suppEmpty_imp E (φ.or ψ) χ).mpr fun F hEF hor ↦ ?_
    exact suppEmpty_or_elim hor (suppEmpty_mono (hDE.trans hEF) h₁) (suppEmpty_mono hEF h₂)
  | axEFQ φ =>
    intro C _ _
    exact (suppEmpty_imp C .bot φ).mpr fun D _ hbot ↦ suppEmpty_efq φ hbot

end Soundness

/-! ### Non-Vacuity and Sanity Checks -/

section SanityChecks

/-- Every base supports the self-implication `φ → φ`. -/
theorem suppEmpty_imp_self {P : Type u} (B : Base P) (φ : IntFormula P) :
    suppEmpty B (φ.imp φ) :=
  (suppEmpty_imp B φ φ).mpr fun _ _ h ↦ h

/-- Only hypotheses in `Q` are derivable from `Q` in the empty base `∅`. -/
theorem mem_of_baseDerives_empty {P : Type u} {Q : Set P} {p : P}
    (h : BaseDerives (∅ : Base P) Q p) : p ∈ Q := by
  induction h with
  | hyp ha => exact ha
  | nullary hc => exact hc.elim
  | rule hr _ => exact hr.elim

/-- No basic sentence is derivable from the empty context in the empty base `∅`. -/
theorem not_baseDerives_empty {P : Type u} (p : P) : ¬ BaseDerives (∅ : Base P) ∅ p :=
  fun h ↦ mem_of_baseDerives_empty h

/-- Falsum `⊥` is not supported in the empty base when the atom carrier `P` is nonempty. -/
theorem not_suppEmpty_empty_bot {P : Type u} [Nonempty P] :
    ¬ suppEmpty (∅ : Base P) (.bot : IntFormula P) := by
  obtain ⟨p⟩ := ‹Nonempty P›
  intro h
  exact not_baseDerives_empty p ((suppEmpty_var (∅ : Base P) p).mp ((suppEmpty_bot ∅).mp h p))

/-- Falsum `⊥` is not universally base-valid when the atom carrier `P` is nonempty. -/
theorem not_suppValid_empty_bot {P : Type u} [Nonempty P] :
    ¬ SuppValid (∅ : Set (IntFormula P)) (.bot : IntFormula P) := by
  rw [suppValid_empty_iff_suppEmpty_empty]
  exact not_suppEmpty_empty_bot

/-- Concrete non-vacuity check on `ℕ`: there exists a base containing no nullary rules that
nonetheless derives an atom from `∅` via a discharged premise rule. -/
theorem exists_baseDerives_nonempty :
    ∃ (B : Base ℕ) (p : ℕ), (∀ q, AtomicRule.nullary q ∉ B) ∧ BaseDerives B ∅ p := by
  let r₁ : AtomicRule ℕ := ⟨[(∅, 0)], 1⟩
  let r₂ : AtomicRule ℕ := ⟨[({0}, 1)], 2⟩
  refine ⟨{r₁, r₂}, 2, fun q hq ↦ ?_, ?_⟩
  · rcases hq with h1 | h2
    · exact List.cons_ne_nil _ _ (congrArg AtomicRule.premises h1).symm
    · exact List.cons_ne_nil _ _ (congrArg AtomicRule.premises h2).symm
  · refine .rule (Set.mem_insert_of_mem r₁ (Set.mem_singleton r₂)) fun pr hpr ↦ ?_
    rcases List.mem_singleton.mp hpr with rfl
    refine .rule (Set.mem_insert r₁ {r₂}) fun pr' hpr' ↦ ?_
    rcases List.mem_singleton.mp hpr' with rfl
    exact .hyp (by simp)

end SanityChecks

end BaseExtension

/-- Universal soundness of intuitionistic Hilbert provability for base-extension semantics:
if `Γ ⊢_IPC φ`, then `Γ ⊩ φ`. -/
theorem IntProvable.suppValid {P : Type u} {Γ : Set (IntFormula P)} {φ : IntFormula P}
    (h : IntProvable Γ φ) : BaseExtension.SuppValid Γ φ :=
  fun _ ↦ BaseExtension.suppCtx_of_intProvable h

end Papers.arxiv_2503_05360
