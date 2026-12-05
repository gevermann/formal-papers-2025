module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Barroso-Nascimento, Ekaterina
   Piotrovskaya, Elaine Pimentel, "A Proof-Theoretic Approach to the Semantics of Classical
   Linear Logic", arXiv:2504.08349v7, https://arxiv.org/abs/2504.08349v7, DOI:
   https://doi.org/10.46298/entics.16888. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Logic.LinearLogic.MALL
public import Mathlib.Order.Basic

import Mathlib.Data.Multiset.AddSub

/-!
# Base-Extension Semantics for Classical $\mathrm{MALL}$

This module formalizes Section 3 (Base-extension Semantics) and the corresponding Appendix proofs
of Barroso-Nascimento, Piotrovskaya, and Pimentel, *"A Proof-Theoretic Approach to the Semantics of
Classical Linear Logic"* (`arXiv:2504.08349v7`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_08349.BaseAtom`, `Papers.arxiv_2504_08349.AtomicSequent`,
  `Papers.arxiv_2504_08349.AtomicRule`, `Papers.arxiv_2504_08349.AtomicBase`: atomic formulas
  extended with $\bot$, atomic sequents, atomic inference rules closed under `Ax` and `Subs`,
  base extensions, and the structural base $\mathcal{S}$.
- `Papers.arxiv_2504_08349.BaseDerives`: atomic derivability $\Gamma_{\At} \vdash_{\mathcal{B}} p$
  with monotonicity and the elimination characterization `baseDerives_iff_forall_extension`.
- `Papers.arxiv_2504_08349.SupportsAtom`, `Papers.arxiv_2504_08349.Supports`,
  `Papers.arxiv_2504_08349.InfSupports`, `Papers.arxiv_2504_08349.Valid`: base-extension
  support and validity for $\mathrm{MALL}$ formulas and inferences.
- `Papers.arxiv_2504_08349.exists_supports_empty_not_baseDerives`: counterexample showing atomic
  support does not imply atomic derivability in general.
- `Papers.arxiv_2504_08349.supports_bot_iff`, `Papers.arxiv_2504_08349.Supports.mono`,
  `Papers.arxiv_2504_08349.InfSupports.mono`,
  `Papers.arxiv_2504_08349.valid_iff_infSupports_structural`,
  `Papers.arxiv_2504_08349.infSupports_map_bot_iff`,
  `Papers.arxiv_2504_08349.infSupports_map_iff`,
  `Papers.arxiv_2504_08349.InfSupports.partial`,
  `Papers.arxiv_2504_08349.infSupports_singleton_bot_iff`,
  `Papers.arxiv_2504_08349.infSupports_singleton_iff`, and the generic elimination lemmas
  `supports_generic_tensor`, `supports_generic_lolli`, `supports_generic_one`,
  `supports_generic_plus`, `supports_generic_zero`.

## Source correspondence

Corresponds to `BeS.tex` (Section 3) and
`appendix.tex` (Appendix proofs for Section 3):

- Section 3.1 (Atomic Derivability): `BaseAtom`, `AtomicSequent`, `AtomicRule`, `AtomicBase`,
  `BaseDerives`.
- Section 3.2 (Semantics): `SupportsAtom`, `Supports`, `InfSupports`, `Valid`, and all Section 3
  propositions, lemmas, remarks, and generic elimination lemmas.
-/

@[expose] public section

namespace Papers.arxiv_2504_08349

open LinearLogic

universe u

/-! ### Atomic bases and atomic derivability -/

/-- Atomic formulas extended with `\bot`, representing `\At \cup \{\bot\}` in atomic bases. -/
inductive BaseAtom (α : Type u) : Type u
  /-- Propositional atom `a`. -/
  | atom (a : α)
  /-- Falsum constant `\bot`. -/
  | bot
  deriving DecidableEq

namespace BaseAtom

variable {α : Type u}

/-- Embeds a `BaseAtom` into `MALLFormula`. -/
def toFormula : BaseAtom α → MALLFormula α
  | .atom a => .atom a
  | .bot => .bot

/-- Embedding of an atom `a`. -/
@[simp]
theorem toFormula_atom (a : α) : (atom a).toFormula = MALLFormula.atom a := rfl

/-- Embedding of `\bot`. -/
@[simp]
theorem toFormula_bot : (bot : BaseAtom α).toFormula = MALLFormula.bot := rfl

/-- `BaseAtom.toFormula` is injective. -/
theorem toFormula_injective : Function.Injective (toFormula : BaseAtom α → MALLFormula α) := by
  intro p q h
  cases p <;> cases q <;> simp_all

/-- Injectivity equivalence for `BaseAtom.toFormula`. -/
@[simp, grind =]
theorem toFormula_inj {p q : BaseAtom α} : p.toFormula = q.toFormula ↔ p = q :=
  toFormula_injective.eq_iff

end BaseAtom

/-- An atomic sequent `\Gamma_{\At} \vdash p` over `BaseAtom \alpha`. -/
@[ext]
structure AtomicSequent (α : Type u) : Type u where
  /-- Antecedent multiset `\Gamma_{\At}`. -/
  antecedent : Multiset (BaseAtom α)
  /-- Consequent atom `p`. -/
  consequent : BaseAtom α
  deriving DecidableEq

/-- An atomic inference rule consisting of a list of premise sequents and a conclusion sequent. -/
@[ext]
structure AtomicRule (α : Type u) : Type u where
  /-- Premise sequents `\Gamma_{\At}^1 \vdash p^1, \dots, \Gamma_{\At}^n \vdash p^n`. -/
  premises : List (AtomicSequent α)
  /-- Conclusion sequent `\Delta_{\At} \vdash q`. -/
  conclusion : AtomicSequent α
  deriving DecidableEq

namespace AtomicRule

variable {α : Type u}

/-- Atomic identity axiom rule `p \vdash p` with no premises. -/
def ax (p : BaseAtom α) : AtomicRule α where
  premises := []
  conclusion := ⟨{p}, p⟩

/-- Premises of `AtomicRule.ax`. -/
@[simp]
theorem premises_ax (p : BaseAtom α) : (ax p).premises = [] := rfl

/-- Conclusion of `AtomicRule.ax`. -/
@[simp]
theorem conclusion_ax (p : BaseAtom α) : (ax p).conclusion = ⟨{p}, p⟩ := rfl

/-- Atomic substitution rule from `\Gamma \vdash p` and `\Delta, p \vdash r` to
`\Gamma, \Delta \vdash r`. -/
def subs (Γ Δ : Multiset (BaseAtom α)) (p r : BaseAtom α) : AtomicRule α where
  premises := [⟨Γ, p⟩, ⟨Δ + {p}, r⟩]
  conclusion := ⟨Γ + Δ, r⟩

/-- Premises of `AtomicRule.subs`. -/
@[simp]
theorem premises_subs (Γ Δ : Multiset (BaseAtom α)) (p r : BaseAtom α) :
    (subs Γ Δ p r).premises = [⟨Γ, p⟩, ⟨Δ + {p}, r⟩] := rfl

/-- Conclusion of `AtomicRule.subs`. -/
@[simp]
theorem conclusion_subs (Γ Δ : Multiset (BaseAtom α)) (p r : BaseAtom α) :
    (subs Γ Δ p r).conclusion = ⟨Γ + Δ, r⟩ := rfl

end AtomicRule

/-- An atomic system (base): a set of atomic rules closed under `Ax` and `Subs`. -/
@[ext]
structure AtomicBase (α : Type u) : Type u where
  /-- Set of atomic rules belonging to the base. -/
  rules : Set (AtomicRule α)
  /-- Closure under `Ax`. -/
  ax_mem : ∀ p : BaseAtom α, AtomicRule.ax p ∈ rules
  /-- Closure under `Subs`. -/
  subs_mem : ∀ (Γ Δ : Multiset (BaseAtom α)) (p r : BaseAtom α),
    AtomicRule.subs Γ Δ p r ∈ rules

namespace AtomicBase

variable {α : Type u}

instance : PartialOrder (AtomicBase α) where
  le B C := B.rules ⊆ C.rules
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ h₁ h₂ := Set.Subset.trans h₁ h₂
  le_antisymm _ _ h₁ h₂ := AtomicBase.ext (Set.Subset.antisymm h₁ h₂)

/-- Definitional characterization of base extensions `B \le C`. -/
theorem le_def {B C : AtomicBase α} : B ≤ C ↔ B.rules ⊆ C.rules := Iff.rfl

/-- Extension of a base `B` by a set `R` of additional atomic rules. -/
def extend (B : AtomicBase α) (R : Set (AtomicRule α)) : AtomicBase α where
  rules := B.rules ∪ R
  ax_mem p := Set.mem_union_left R (B.ax_mem p)
  subs_mem Γ Δ p r := Set.mem_union_left R (B.subs_mem Γ Δ p r)

/-- Rules of `B.extend R`. -/
@[simp]
theorem rules_extend (B : AtomicBase α) (R : Set (AtomicRule α)) :
    (B.extend R).rules = B.rules ∪ R := rfl

/-- Any base is extended by `B.extend R`. -/
theorem le_extend (B : AtomicBase α) (R : Set (AtomicRule α)) : B ≤ B.extend R :=
  Set.subset_union_left

/-- The structural base `\mathcal{S}`, containing only instances of `Ax` and `Subs`. -/
def structural : AtomicBase α where
  rules := {r | (∃ p, r = AtomicRule.ax p) ∨
    (∃ Γ Δ p r', r = AtomicRule.subs Γ Δ p r')}
  ax_mem p := Or.inl ⟨p, rfl⟩
  subs_mem Γ Δ p r := Or.inr ⟨Γ, Δ, p, r, rfl⟩

/-- Every base extends the structural base `\mathcal{S}`. -/
theorem structural_le (B : AtomicBase α) : structural ≤ B := by
  intro r hr
  rcases hr with ⟨p, rfl⟩ | ⟨Γ, Δ, p, r', rfl⟩
  · exact B.ax_mem p
  · exact B.subs_mem Γ Δ p r'

/-- The base generated by a set `R` of atomic rules (the closure of `R` under `Ax` and `Subs`). -/
def ofRules (R : Set (AtomicRule α)) : AtomicBase α :=
  (structural : AtomicBase α).extend R

/-- Rules of `AtomicBase.ofRules R`. -/
@[simp]
theorem rules_ofRules (R : Set (AtomicRule α)) :
    (ofRules R).rules = (structural : AtomicBase α).rules ∪ R := rfl

/-- Every rule in `R` belongs to `AtomicBase.ofRules R`. -/
theorem subset_rules_ofRules (R : Set (AtomicRule α)) : R ⊆ (ofRules R).rules :=
  Set.subset_union_right

/-- Extension order equivalence `B.extend R ≤ C ↔ B ≤ C ∧ R ⊆ C.rules`. -/
theorem extend_le_iff {B C : AtomicBase α} {R : Set (AtomicRule α)} :
    B.extend R ≤ C ↔ B ≤ C ∧ R ⊆ C.rules :=
  Set.union_subset_iff

/-- Membership characterization for `AtomicBase.ofRules R`. -/
theorem mem_ofRules_iff {R : Set (AtomicRule α)} {r : AtomicRule α} :
    r ∈ (ofRules R).rules ↔ r ∈ (structural : AtomicBase α).rules ∨ r ∈ R :=
  Iff.rfl

/-- Order characterization for `AtomicBase.ofRules R`. -/
theorem ofRules_le_iff {R : Set (AtomicRule α)} {C : AtomicBase α} :
    ofRules R ≤ C ↔ R ⊆ C.rules := by
  rw [ofRules, extend_le_iff]
  exact and_iff_right (structural_le C)

end AtomicBase

/-- Atomic derivability `\Gamma_{\At} \vdash_{\mathcal{B}} p` in an atomic base `\mathcal{B}`. -/
inductive BaseDerives {α : Type u} (B : AtomicBase α) :
    Multiset (BaseAtom α) → BaseAtom α → Prop
  /-- Application of an atomic rule `r \in \mathcal{B}` whose premises are all derivable in
  `\mathcal{B}`. -/
  | rule {r : AtomicRule α} :
      r ∈ B.rules →
      (∀ s ∈ r.premises, BaseDerives B s.antecedent s.consequent) →
      BaseDerives B r.conclusion.antecedent r.conclusion.consequent

namespace BaseDerives

variable {α : Type u}

/-- Atomic identity derivation `p \vdash_{\mathcal{B}} p`. -/
theorem ax (B : AtomicBase α) (p : BaseAtom α) : BaseDerives B {p} p := by
  have h : BaseDerives B (AtomicRule.ax p).conclusion.antecedent
      (AtomicRule.ax p).conclusion.consequent :=
    rule (B.ax_mem p) (fun _ hs => by simp at hs)
  simpa using h

/-- Atomic substitution derivation: from `\Gamma \vdash_{\mathcal{B}} p` and
`\Delta, p \vdash_{\mathcal{B}} r`, infer `\Gamma, \Delta \vdash_{\mathcal{B}} r`. -/
theorem subs {B : AtomicBase α} {Γ Δ : Multiset (BaseAtom α)} {p r : BaseAtom α}
    (h₁ : BaseDerives B Γ p) (h₂ : BaseDerives B (Δ + {p}) r) : BaseDerives B (Γ + Δ) r := by
  have h : BaseDerives B (AtomicRule.subs Γ Δ p r).conclusion.antecedent
      (AtomicRule.subs Γ Δ p r).conclusion.consequent :=
    rule (B.subs_mem Γ Δ p r) (by
      intro s hs
      simp only [AtomicRule.premises_subs, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> assumption)
  simpa using h

/-- Monotonicity of atomic derivability under base extensions `B \le C`. -/
theorem mono {B C : AtomicBase α} {Γ : Multiset (BaseAtom α)} {p : BaseAtom α}
    (h : BaseDerives B Γ p) (hBC : B ≤ C) : BaseDerives C Γ p := by
  induction h with
  | rule hr _ ih => exact rule (hBC hr) ih

end BaseDerives

/-- Characterization of `BaseDerives` separating zero-premise axiomatic rules and non-empty
premise rules. -/
theorem baseDerives_iff {α : Type u} {B : AtomicBase α}
    {Γ : Multiset (BaseAtom α)} {p : BaseAtom α} :
    BaseDerives B Γ p ↔
      (⟨[], ⟨Γ, p⟩⟩ ∈ B.rules) ∨
      (∃ r ∈ B.rules, r.premises ≠ [] ∧ r.conclusion = ⟨Γ, p⟩ ∧
        ∀ s ∈ r.premises, BaseDerives B s.antecedent s.consequent) := by
  constructor
  · intro h
    cases h with
    | @rule r hr hprem =>
      by_cases hemp : r.premises = []
      · left
        have hEq : r = ⟨[], ⟨r.conclusion.antecedent, r.conclusion.consequent⟩⟩ :=
          AtomicRule.ext hemp rfl
        exact hEq ▸ hr
      · right
        exact ⟨r, hr, hemp, rfl, hprem⟩
  · rintro (hax | ⟨r, hr, _, hconcl, hprem⟩)
    · exact BaseDerives.rule hax (fun _ hs => by simp at hs)
    · have h := BaseDerives.rule hr hprem
      simpa [hconcl] using h

/-! ### Support and validity -/

/-- Atomic support `\Vdash^{\Gamma_{\At}}_{\mathcal{B}} p` for `p \in \At \cup \{\bot\}`. -/
def SupportsAtom {α : Type u} (B : AtomicBase α) (Γ : Multiset (BaseAtom α))
    (p : BaseAtom α) : Prop :=
  ∀ C, B ≤ C → ∀ Δ, BaseDerives C (Δ + {p}) .bot → BaseDerives C (Γ + Δ) .bot

/-- Definitional unfolding of `SupportsAtom`. -/
theorem supportsAtom_def {α : Type u} (B : AtomicBase α) (Γ : Multiset (BaseAtom α))
    (p : BaseAtom α) :
    SupportsAtom B Γ p ↔
      ∀ C, B ≤ C → ∀ Δ, BaseDerives C (Δ + {p}) .bot → BaseDerives C (Γ + Δ) .bot :=
  Iff.rfl

/-- Monotonicity of `SupportsAtom` under base extensions. -/
theorem SupportsAtom.mono {α : Type u} {B C : AtomicBase α} {Γ : Multiset (BaseAtom α)}
    {p : BaseAtom α} (h : SupportsAtom B Γ p) (hBC : B ≤ C) : SupportsAtom C Γ p :=
  fun D hCD Δ hΔ => h D (le_trans hBC hCD) Δ hΔ

/-- Base-extension support relation `\Vdash^{\Gamma_{\At}}_{\mathcal{B}} \phi` defined by
structural recursion on `MALLFormula`. -/
def Supports {α : Type u} (B : AtomicBase α) (Γ : Multiset (BaseAtom α)) :
    MALLFormula α → Prop
  | .atom a => SupportsAtom B Γ (.atom a)
  | .bot => SupportsAtom B Γ .bot
  | .tensor φ ψ =>
      ∀ C, B ≤ C → ∀ Δ,
        (∀ D, C ≤ D → ∀ Ξ₁ Ξ₂,
          Supports D Ξ₁ φ → Supports D Ξ₂ ψ → SupportsAtom D (Ξ₁ + Ξ₂ + Δ) .bot) →
        SupportsAtom C (Γ + Δ) .bot
  | .lolli φ ψ =>
      ∀ C, B ≤ C → ∀ Δ Θ,
        Supports C Δ φ →
        (∀ D, C ≤ D → ∀ Ξ, Supports D Ξ ψ → SupportsAtom D (Ξ + Θ) .bot) →
        SupportsAtom C (Γ + Δ + Θ) .bot
  | .one =>
      ∀ C, B ≤ C → ∀ Δ, SupportsAtom C Δ .bot → SupportsAtom C (Γ + Δ) .bot
  | .parr φ ψ =>
      ∀ C, B ≤ C → ∀ Δ Θ,
        (∀ D, C ≤ D → ∀ Ξ₁, Supports D Ξ₁ φ → SupportsAtom D (Ξ₁ + Δ) .bot) →
        (∀ D, C ≤ D → ∀ Ξ₂, Supports D Ξ₂ ψ → SupportsAtom D (Ξ₂ + Θ) .bot) →
        SupportsAtom C (Γ + Δ + Θ) .bot
  | .amp φ ψ => Supports B Γ φ ∧ Supports B Γ ψ
  | .plus φ ψ =>
      ∀ C, B ≤ C → ∀ Δ,
        (∀ D, C ≤ D → ∀ Ξ₁, Supports D Ξ₁ φ → SupportsAtom D (Ξ₁ + Δ) .bot) →
        (∀ D, C ≤ D → ∀ Ξ₂, Supports D Ξ₂ ψ → SupportsAtom D (Ξ₂ + Δ) .bot) →
        SupportsAtom C (Γ + Δ) .bot
  | .top => True
  | .zero => ∀ Δ, SupportsAtom B (Γ + Δ) .bot

/-- Inferential support `\Gamma \Vdash^{\Theta_{\At}}_{\mathcal{B}} \phi` for a multiset of
formulas `\Gamma` and atomic context `\Theta_{\At}`. -/
def InfSupports {α : Type u} (B : AtomicBase α) (Γ : Multiset (MALLFormula α))
    (Θ : Multiset (BaseAtom α)) (φ : MALLFormula α) : Prop :=
  ∀ C, B ≤ C → ∀ Δ : Multiset (MALLFormula α × Multiset (BaseAtom α)),
    Δ.map Prod.fst = Γ →
    (∀ x ∈ Δ, Supports C x.2 x.1) →
    Supports C ((Δ.map Prod.snd).sum + Θ) φ

/-- Definitional unfolding of `InfSupports`. -/
theorem infSupports_def {α : Type u} (B : AtomicBase α) (Γ : Multiset (MALLFormula α))
    (Θ : Multiset (BaseAtom α)) (φ : MALLFormula α) :
    InfSupports B Γ Θ φ ↔
      ∀ C, B ≤ C → ∀ Δ : Multiset (MALLFormula α × Multiset (BaseAtom α)),
        Δ.map Prod.fst = Γ →
        (∀ x ∈ Δ, Supports C x.2 x.1) →
        Supports C ((Δ.map Prod.snd).sum + Θ) φ :=
  Iff.rfl

/-- Validity `\Gamma \Vdash \phi` of an inference in base-extension semantics. -/
def Valid {α : Type u} (Γ : Multiset (MALLFormula α)) (φ : MALLFormula α) : Prop :=
  ∀ B : AtomicBase α, InfSupports B Γ 0 φ

/-- Definitional unfolding of `Valid`. -/
theorem valid_def {α : Type u} (Γ : Multiset (MALLFormula α)) (φ : MALLFormula α) :
    Valid Γ φ ↔ ∀ B : AtomicBase α, InfSupports B Γ 0 φ :=
  Iff.rfl

private theorem multiset_map_eq_add {α β : Type*} {f : α → β} {s : Multiset α}
    {t₁ t₂ : Multiset β} :
    s.map f = t₁ + t₂ ↔ ∃ s₁ s₂, s = s₁ + s₂ ∧ s₁.map f = t₁ ∧ s₂.map f = t₂ := by
  classical
  constructor
  · induction t₁ using Multiset.induction_on generalizing s with
    | empty =>
      intro h
      exact ⟨0, s, (zero_add s).symm, rfl, by simpa using h⟩
    | @cons b t₁ ih =>
      intro h
      rw [Multiset.cons_add] at h
      obtain ⟨a, ha, rfl, h'⟩ := (Multiset.map_eq_cons f s (t₁ + t₂) b).mpr h
      obtain ⟨s₁, s₂, hsplit, h₁, h₂⟩ := ih h'
      refine ⟨a ::ₘ s₁, s₂, ?_, ?_, h₂⟩
      · rw [← Multiset.cons_erase ha, hsplit, Multiset.cons_add]
      · simp [h₁]
  · rintro ⟨s₁, s₂, rfl, rfl, rfl⟩
    exact Multiset.map_add f s₁ s₂

section API

variable {α : Type u}

/-- Characterization of `InfSupports` with empty antecedent `0` via base extensions. -/
theorem infSupports_zero_iff_forall {B : AtomicBase α}
    {Θ : Multiset (BaseAtom α)} {φ : MALLFormula α} :
    InfSupports B 0 Θ φ ↔ ∀ C, B ≤ C → Supports C Θ φ := by
  constructor
  · intro h C hBC
    have h0 := h C hBC 0 rfl (by simp)
    simpa using h0
  · intro h C hBC Δ hmap _
    have hΔ : Δ = 0 := Multiset.map_eq_zero.mp hmap
    subst hΔ
    simpa using h C hBC

/-- Characterization of `InfSupports` with singleton antecedent `{\psi}`. -/
theorem infSupports_singleton_iff_forall {B : AtomicBase α}
    {ψ φ : MALLFormula α} {Θ : Multiset (BaseAtom α)} :
    InfSupports B {ψ} Θ φ ↔
      ∀ C, B ≤ C → ∀ Ξ, Supports C Ξ ψ → Supports C (Ξ + Θ) φ := by
  constructor
  · intro h C hBC Ξ hΞ
    have h1 := h C hBC {(ψ, Ξ)} (by simp) (by simpa using hΞ)
    simpa using h1
  · intro h C hBC Δ hmap hsupp
    obtain ⟨x, rfl, hx⟩ := Multiset.map_eq_singleton.mp hmap
    have hxsupp : Supports C x.2 ψ := hx ▸ hsupp x (Multiset.mem_singleton_self x)
    simpa using h C hBC x.2 hxsupp

/-- Characterization of `InfSupports` with pair antecedent `{\phi, \psi}`. -/
theorem infSupports_pair_iff_forall {B : AtomicBase α}
    {φ ψ χ : MALLFormula α} {Θ : Multiset (BaseAtom α)} :
    InfSupports B {φ, ψ} Θ χ ↔
      ∀ C, B ≤ C → ∀ Ξ₁ Ξ₂,
        Supports C Ξ₁ φ → Supports C Ξ₂ ψ → Supports C (Ξ₁ + Ξ₂ + Θ) χ := by
  constructor
  · intro h C hBC Ξ₁ Ξ₂ h₁ h₂
    have hpair : ({(φ, Ξ₁), (ψ, Ξ₂)} :
        Multiset (MALLFormula α × Multiset (BaseAtom α))).map Prod.fst = {φ, ψ} := by
      simp
    have hmem : ∀ x ∈ ({(φ, Ξ₁), (ψ, Ξ₂)} :
        Multiset (MALLFormula α × Multiset (BaseAtom α))), Supports C x.2 x.1 := by
      intro x hx
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hres := h C hBC {(φ, Ξ₁), (ψ, Ξ₂)} hpair hmem
    simpa [add_comm, add_left_comm, add_assoc] using hres
  · intro h C hBC Δ hmap hsupp
    have hpair : ({φ, ψ} : Multiset (MALLFormula α)) = {φ} + {ψ} := by
      rw [Multiset.insert_eq_cons, ← Multiset.singleton_add]
    rw [hpair] at hmap
    obtain ⟨Δ₁, Δ₂, rfl, h₁, h₂⟩ := multiset_map_eq_add.mp hmap
    obtain ⟨x₁, rfl, hx₁⟩ := Multiset.map_eq_singleton.mp h₁
    obtain ⟨x₂, rfl, hx₂⟩ := Multiset.map_eq_singleton.mp h₂
    have hs₁ : Supports C x₁.2 φ :=
      hx₁ ▸ hsupp x₁ (Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self x₁)))
    have hs₂ : Supports C x₂.2 ψ :=
      hx₂ ▸ hsupp x₂ (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self x₂)))
    have hres := h C hBC x₁.2 x₂.2 hs₁ hs₂
    simpa [add_assoc] using hres

/-- Characterization of `InfSupports` on a sum `Γ₁ + Γ₂` via `multiset_map_eq_add`. -/
theorem infSupports_add_iff_forall {B : AtomicBase α}
    {Γ₁ Γ₂ : Multiset (MALLFormula α)} {Θ : Multiset (BaseAtom α)} {χ : MALLFormula α} :
    InfSupports B (Γ₁ + Γ₂) Θ χ ↔
      ∀ C, B ≤ C → ∀ Δ₁ Δ₂ : Multiset (MALLFormula α × Multiset (BaseAtom α)),
        Δ₁.map Prod.fst = Γ₁ → Δ₂.map Prod.fst = Γ₂ →
        (∀ x ∈ Δ₁, Supports C x.2 x.1) → (∀ x ∈ Δ₂, Supports C x.2 x.1) →
        Supports C ((Δ₁.map Prod.snd).sum + (Δ₂.map Prod.snd).sum + Θ) χ := by
  constructor
  · intro h C hBC Δ₁ Δ₂ h₁ h₂ hs₁ hs₂
    have hmap : (Δ₁ + Δ₂).map Prod.fst = Γ₁ + Γ₂ := by
      rw [Multiset.map_add, h₁, h₂]
    have hsupp : ∀ x ∈ Δ₁ + Δ₂, Supports C x.2 x.1 := by
      intro x hx
      rcases Multiset.mem_add.mp hx with hx₁ | hx₂
      · exact hs₁ x hx₁
      · exact hs₂ x hx₂
    have hres := h C hBC (Δ₁ + Δ₂) hmap hsupp
    simpa [Multiset.map_add, Multiset.sum_add] using hres
  · intro h C hBC Δ hmap hsupp
    obtain ⟨Δ₁, Δ₂, rfl, h₁, h₂⟩ := multiset_map_eq_add.mp hmap
    have hs₁ : ∀ x ∈ Δ₁, Supports C x.2 x.1 :=
      fun x hx => hsupp x (Multiset.mem_add.mpr (Or.inl hx))
    have hs₂ : ∀ x ∈ Δ₂, Supports C x.2 x.1 :=
      fun x hx => hsupp x (Multiset.mem_add.mpr (Or.inr hx))
    have hres := h C hBC Δ₁ Δ₂ h₁ h₂ hs₁ hs₂
    simpa [Multiset.map_add, Multiset.sum_add] using hres

/-- Support of `p.toFormula` coincides with `SupportsAtom` for `p : BaseAtom \alpha`. -/
theorem supports_baseAtom_iff {B : AtomicBase α}
    {Γ : Multiset (BaseAtom α)} {p : BaseAtom α} :
    Supports B Γ p.toFormula ↔ SupportsAtom B Γ p := by
  cases p <;> rfl

/-- Support of an atomic formula `.atom a` coincides with `SupportsAtom`. -/
theorem supports_atom_iff {B : AtomicBase α}
    {Γ : Multiset (BaseAtom α)} {a : α} :
    Supports B Γ (.atom a) ↔ SupportsAtom B Γ (.atom a) :=
  Iff.rfl

/-- Support clause `(\otimes)` for tensor formulas. -/
theorem supports_tensor_iff {B : AtomicBase α}
    {Γ : Multiset (BaseAtom α)} {φ ψ : MALLFormula α} :
    Supports B Γ (φ.tensor ψ) ↔
      ∀ C, B ≤ C → ∀ Δ, InfSupports C {φ, ψ} Δ .bot → Supports C (Γ + Δ) .bot := by
  simp only [Supports, infSupports_pair_iff_forall]

/-- Support clause `(\multimap)` for linear implication formulas. -/
theorem supports_lolli_iff {B : AtomicBase α}
    {Γ : Multiset (BaseAtom α)} {φ ψ : MALLFormula α} :
    Supports B Γ (φ.lolli ψ) ↔
      ∀ C, B ≤ C → ∀ Δ Θ,
        Supports C Δ φ → InfSupports C {ψ} Θ .bot → Supports C (Γ + Δ + Θ) .bot := by
  simp only [Supports, infSupports_singleton_iff_forall]

/-- Support clause `(1)` for multiplicative unit. -/
theorem supports_one_iff {B : AtomicBase α} {Γ : Multiset (BaseAtom α)} :
    Supports B Γ .one ↔
      ∀ C, B ≤ C → ∀ Δ, Supports C Δ .bot → Supports C (Γ + Δ) .bot :=
  Iff.rfl

/-- Support clause `(\parr)` for multiplicative disjunction formulas. -/
theorem supports_parr_iff {B : AtomicBase α}
    {Γ : Multiset (BaseAtom α)} {φ ψ : MALLFormula α} :
    Supports B Γ (φ.parr ψ) ↔
      ∀ C, B ≤ C → ∀ Δ Θ,
        InfSupports C {φ} Δ .bot → InfSupports C {ψ} Θ .bot → Supports C (Γ + Δ + Θ) .bot := by
  simp only [Supports, infSupports_singleton_iff_forall]

/-- Support clause `(\with)` for additive conjunction formulas. -/
theorem supports_amp_iff {B : AtomicBase α}
    {Γ : Multiset (BaseAtom α)} {φ ψ : MALLFormula α} :
    Supports B Γ (φ.amp ψ) ↔ Supports B Γ φ ∧ Supports B Γ ψ :=
  Iff.rfl

/-- Support clause `(\oplus)` for additive disjunction formulas. -/
theorem supports_plus_iff {B : AtomicBase α}
    {Γ : Multiset (BaseAtom α)} {φ ψ : MALLFormula α} :
    Supports B Γ (φ.plus ψ) ↔
      ∀ C, B ≤ C → ∀ Δ,
        InfSupports C {φ} Δ .bot → InfSupports C {ψ} Δ .bot → Supports C (Γ + Δ) .bot := by
  simp only [Supports, infSupports_singleton_iff_forall]

/-- Support clause `(\top)` for additive truth. -/
theorem supports_top_iff {B : AtomicBase α} {Γ : Multiset (BaseAtom α)} :
    Supports B Γ .top ↔ True :=
  Iff.rfl

/-- Support clause `(0)` for additive falsum. -/
theorem supports_zero_iff {B : AtomicBase α} {Γ : Multiset (BaseAtom α)} :
    Supports B Γ .zero ↔ ∀ Δ, Supports B (Γ + Δ) .bot :=
  Iff.rfl

end API

/-! ### Section 3 Propositions and Lemmas -/

section Section3

variable {α : Type u}

/-- Elimination-style characterization of atomic derivability across base extensions. -/
theorem baseDerives_iff_forall_extension {B : AtomicBase α}
    {Γ : Multiset (BaseAtom α)} {p : BaseAtom α} :
    BaseDerives B Γ p ↔
      ∀ C : AtomicBase α, B ≤ C → ∀ (q : BaseAtom α) (Δ : Multiset (BaseAtom α)),
        BaseDerives C (Δ + {p}) q → BaseDerives C (Δ + Γ) q := by
  constructor
  · intro h C hBC q Δ hΔ
    rw [add_comm Δ Γ]
    exact BaseDerives.subs (h.mono hBC) hΔ
  · intro h
    have hax : BaseDerives B (0 + ({p} : Multiset (BaseAtom α))) p := by
      simpa using BaseDerives.ax B p
    simpa using h B le_rfl p 0 hax

/-- Atomic derivability `\Gamma_{\At} \vdash_{\mathcal{B}} p` implies `SupportsAtom`. -/
theorem supportsAtom_of_baseDerives {B : AtomicBase α}
    {Γ : Multiset (BaseAtom α)} {p : BaseAtom α} (h : BaseDerives B Γ p) :
    SupportsAtom B Γ p :=
  fun _ hBC _ hΔ => BaseDerives.subs (h.mono hBC) hΔ

/-- Atomic derivability `\Gamma_{\At} \vdash_{\mathcal{B}} p` implies support
`\Vdash^{\Gamma_{\At}}_{\mathcal{B}} p`. -/
theorem supports_of_baseDerives {B : AtomicBase α}
    {Γ : Multiset (BaseAtom α)} {p : BaseAtom α} (h : BaseDerives B Γ p) :
    Supports B Γ p.toFormula :=
  supports_baseAtom_iff.mpr (supportsAtom_of_baseDerives h)

private theorem baseDerives_elimRule_invariant {B : AtomicBase α} {p : BaseAtom α}
    (hB : B = AtomicBase.ofRules
      {r | ∃ Θ : Multiset (BaseAtom α), r = ⟨[⟨Θ + {p}, .bot⟩], ⟨Θ, .bot⟩⟩})
    {Δ : Multiset (BaseAtom α)} {q : BaseAtom α} (h : BaseDerives B Δ q) :
    q = .bot ∨ Δ = {q} := by
  induction h with
  | @rule r hr _ ih =>
    rw [hB] at hr
    rcases hr with (⟨s, rfl⟩ | ⟨Γ, Δ', s, t, rfl⟩) | ⟨Θ, rfl⟩
    · exact Or.inr rfl
    · have ih₁ : s = .bot ∨ Γ = {s} := ih ⟨Γ, s⟩ (by simp)
      have ih₂ : t = .bot ∨ Δ' + {s} = {t} := ih ⟨Δ' + {s}, t⟩ (by simp)
      rcases ih₂ with rfl | hΔ'
      · exact Or.inl rfl
      · have hcard : (Δ' + {s}).card = ({t} : Multiset (BaseAtom α)).card :=
          congr_arg Multiset.card hΔ'
        simp only [Multiset.card_add, Multiset.card_singleton, Nat.add_eq_right] at hcard
        have hΔ'0 : Δ' = 0 := Multiset.card_eq_zero.mp hcard
        subst hΔ'0
        simp only [zero_add, Multiset.singleton_inj] at hΔ'
        subst hΔ'
        rcases ih₁ with rfl | rfl
        · exact Or.inl rfl
        · simp
    · exact Or.inl rfl

/-- Atomic support does not in general imply atomic derivability: for any atom `a`, there exists
a base `\mathcal{B}` such that `\Vdash_{\mathcal{B}} a` while `\nvdash_{\mathcal{B}} a`. -/
theorem exists_supports_empty_not_baseDerives (a : α) :
    ∃ B : AtomicBase α, Supports B 0 (.atom a) ∧ ¬ BaseDerives B 0 (.atom a) := by
  let p : BaseAtom α := .atom a
  let R : Set (AtomicRule α) :=
    {r | ∃ Θ : Multiset (BaseAtom α), r = ⟨[⟨Θ + {p}, .bot⟩], ⟨Θ, .bot⟩⟩}
  let B : AtomicBase α := AtomicBase.ofRules R
  refine ⟨B, ?_, ?_⟩
  · intro C hBC Δ hΔ
    have hr : (⟨[⟨Δ + {p}, .bot⟩], ⟨Δ, .bot⟩⟩ : AtomicRule α) ∈ C.rules :=
      hBC (AtomicBase.subset_rules_ofRules R ⟨Δ, rfl⟩)
    have hprem : ∀ s ∈ ([⟨Δ + {p}, .bot⟩] : List (AtomicSequent α)),
        BaseDerives C s.antecedent s.consequent := by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      subst hs
      exact hΔ
    simpa using BaseDerives.rule hr hprem
  · intro hderiv
    have hinv := baseDerives_elimRule_invariant (B := B) (p := p) rfl hderiv
    rcases hinv with hbot | hzero
    · cases hbot
    · have hcard := congr_arg Multiset.card hzero
      simp at hcard

/-- Support of `\bot` coincides with atomic derivability of `\bot`:
`\Vdash^{\Gamma_{\At}}_{\mathcal{B}} \bot \iff \Gamma_{\At} \vdash_{\mathcal{B}} \bot`. -/
theorem supports_bot_iff {B : AtomicBase α} {Γ : Multiset (BaseAtom α)} :
    Supports B Γ .bot ↔ BaseDerives B Γ .bot := by
  constructor
  · intro h
    have hax : BaseDerives B (0 + {.bot}) .bot := by
      simpa using BaseDerives.ax B .bot
    simpa using h B le_rfl 0 hax
  · intro h
    exact supports_of_baseDerives h

/-- Monotonicity of `Supports` with respect to base extensions `B \le C`. -/
theorem Supports.mono {B C : AtomicBase α} {Γ : Multiset (BaseAtom α)}
    {φ : MALLFormula α} (h : Supports B Γ φ) (hBC : B ≤ C) : Supports C Γ φ := by
  induction φ with
  | atom a => exact SupportsAtom.mono h hBC
  | bot => exact SupportsAtom.mono h hBC
  | tensor φ ψ _ _ =>
    intro D hCD Δ hΔ
    exact h D (le_trans hBC hCD) Δ hΔ
  | lolli φ ψ _ _ =>
    intro D hCD Δ Θ hΔ hΘ
    exact h D (le_trans hBC hCD) Δ Θ hΔ hΘ
  | one =>
    intro D hCD Δ hΔ
    exact h D (le_trans hBC hCD) Δ hΔ
  | parr φ ψ _ _ =>
    intro D hCD Δ Θ hΔ hΘ
    exact h D (le_trans hBC hCD) Δ Θ hΔ hΘ
  | amp φ ψ ih₁ ih₂ =>
    exact ⟨ih₁ h.1, ih₂ h.2⟩
  | plus φ ψ _ _ =>
    intro D hCD Δ h₁ h₂
    exact h D (le_trans hBC hCD) Δ h₁ h₂
  | top => trivial
  | zero =>
    intro Δ
    exact SupportsAtom.mono (h Δ) hBC

/-- Monotonicity of `InfSupports` with respect to base extensions `B \le C`. -/
theorem InfSupports.mono {B C : AtomicBase α} {Γ : Multiset (MALLFormula α)}
    {Θ : Multiset (BaseAtom α)} {φ : MALLFormula α}
    (h : InfSupports B Γ Θ φ) (hBC : B ≤ C) : InfSupports C Γ Θ φ :=
  fun D hCD Δ hmap hsupp => h D (le_trans hBC hCD) Δ hmap hsupp

/-- Inferential support with empty antecedent `0` is equivalent to support:
`\Vdash^{\Theta_{\At}}_{\mathcal{B}} \phi`. -/
theorem infSupports_zero_iff {B : AtomicBase α}
    {Θ : Multiset (BaseAtom α)} {φ : MALLFormula α} :
    InfSupports B 0 Θ φ ↔ Supports B Θ φ := by
  rw [infSupports_zero_iff_forall]
  exact ⟨fun h => h B le_rfl, fun h _ hBC => h.mono hBC⟩

/-- Curried characterization of `InfSupports` on a multiset sum `Γ₁ + Γ₂`. -/
theorem infSupports_add_iff {B : AtomicBase α}
    {Γ₁ Γ₂ : Multiset (MALLFormula α)} {Θ : Multiset (BaseAtom α)} {χ : MALLFormula α} :
    InfSupports B (Γ₁ + Γ₂) Θ χ ↔
      ∀ C, B ≤ C → ∀ Δ₁ : Multiset (MALLFormula α × Multiset (BaseAtom α)),
        Δ₁.map Prod.fst = Γ₁ →
        (∀ x ∈ Δ₁, Supports C x.2 x.1) →
        InfSupports C Γ₂ ((Δ₁.map Prod.snd).sum + Θ) χ := by
  rw [infSupports_add_iff_forall]
  constructor
  · intro h C hBC Δ₁ h₁ hs₁ D hCD Δ₂ h₂ hs₂
    have hs₁' : ∀ x ∈ Δ₁, Supports D x.2 x.1 := fun x hx => (hs₁ x hx).mono hCD
    have hres := h D (le_trans hBC hCD) Δ₁ Δ₂ h₁ h₂ hs₁' hs₂
    simpa [add_comm, add_left_comm, add_assoc] using hres
  · intro h C hBC Δ₁ Δ₂ h₁ h₂ hs₁ hs₂
    have hres := h C hBC Δ₁ h₁ hs₁ C le_rfl Δ₂ h₂ hs₂
    simpa [add_comm, add_left_comm, add_assoc] using hres

/-- Validity is equivalent to inferential support in the structural base `\mathcal{S}`:
`\Gamma \Vdash \phi \iff \Gamma \Vdash_{\mathcal{S}} \phi`. -/
theorem valid_iff_infSupports_structural {Γ : Multiset (MALLFormula α)} {φ : MALLFormula α} :
    Valid Γ φ ↔ InfSupports AtomicBase.structural Γ 0 φ := by
  constructor
  · intro h
    exact h AtomicBase.structural
  · intro h B
    exact h.mono (AtomicBase.structural_le B)

private theorem multiset_map_atom_singleton_sum (Γ : Multiset (BaseAtom α)) :
    ((Γ.map fun p => (p.toFormula, ({p} : Multiset (BaseAtom α)))).map Prod.snd).sum = Γ := by
  induction Γ using Multiset.induction_on with
  | empty => simp
  | @cons p Γ ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.singleton_add]

private theorem baseDerives_bot_of_infSupports_map {C : AtomicBase α}
    (Γ : Multiset (BaseAtom α))
    (M : Multiset (MALLFormula α × Multiset (BaseAtom α)))
    (Δ : Multiset (BaseAtom α))
    (hmap : M.map Prod.fst = Γ.map BaseAtom.toFormula)
    (hsupp : ∀ x ∈ M, Supports C x.2 x.1)
    (hderiv : BaseDerives C (Γ + Δ) .bot) :
    BaseDerives C ((M.map Prod.snd).sum + Δ) .bot := by
  classical
  induction Γ using Multiset.induction_on generalizing M Δ with
  | empty =>
    simp only [Multiset.map_zero, Multiset.map_eq_zero] at hmap
    subst hmap
    simpa using hderiv
  | @cons p Γ ih =>
    have hmem : p.toFormula ∈ M.map Prod.fst := by
      rw [hmap, Multiset.map_cons]
      exact Multiset.mem_cons_self _ _
    obtain ⟨x, hxM, hxfst⟩ := Multiset.mem_map.mp hmem
    have hcons : x ::ₘ M.erase x = M := Multiset.cons_erase hxM
    have hmap' : (M.erase x).map Prod.fst = Γ.map BaseAtom.toFormula := by
      have h1 : (x ::ₘ M.erase x).map Prod.fst = p.toFormula ::ₘ Γ.map BaseAtom.toFormula := by
        rw [hcons, hmap, Multiset.map_cons]
      rw [Multiset.map_cons, hxfst] at h1
      exact (Multiset.cons_inj_right p.toFormula).mp h1
    have hsupp' : ∀ y ∈ M.erase x, Supports C y.2 y.1 :=
      fun y hy => hsupp y (Multiset.mem_of_mem_erase hy)
    have hxsupp : SupportsAtom C x.2 p :=
      supports_baseAtom_iff.mp (hxfst ▸ hsupp x hxM)
    have hderiv' : BaseDerives C ((Γ + Δ) + {p}) .bot := by
      rw [Multiset.cons_add, ← Multiset.singleton_add] at hderiv
      simpa [add_comm, add_left_comm, add_assoc] using hderiv
    have hderiv'' : BaseDerives C (Γ + (x.2 + Δ)) .bot := by
      simpa [add_comm, add_left_comm, add_assoc] using hxsupp C le_rfl (Γ + Δ) hderiv'
    have ihres := ih (M.erase x) (x.2 + Δ) hmap' hsupp' hderiv''
    have hsum : (M.map Prod.snd).sum + Δ = ((M.erase x).map Prod.snd).sum + (x.2 + Δ) := by
      conv_lhs => rw [← hcons]
      rw [Multiset.map_cons, Multiset.sum_cons]
      simp only [add_comm, add_assoc]
    rwa [hsum]

/-- Floating atomic antecedent into the superscript context for `\bot`:
`\Gamma_{\At} \Vdash^{\Delta_{\At}}_{\mathcal{B}} \bot \iff
\Vdash^{\Gamma_{\At}, \Delta_{\At}}_{\mathcal{B}} \bot`. -/
theorem infSupports_map_bot_iff {B : AtomicBase α}
    {Γ Δ : Multiset (BaseAtom α)} :
    InfSupports B (Γ.map BaseAtom.toFormula) Δ .bot ↔ Supports B (Γ + Δ) .bot := by
  constructor
  · intro h
    let M : Multiset (MALLFormula α × Multiset (BaseAtom α)) :=
      Γ.map fun p => (p.toFormula, {p})
    have hmap : M.map Prod.fst = Γ.map BaseAtom.toFormula := by
      simp [M]
    have hsupp : ∀ x ∈ M, Supports B x.2 x.1 := by
      intro x hx
      obtain ⟨p, _, rfl⟩ := Multiset.mem_map.mp hx
      exact supports_of_baseDerives (BaseDerives.ax B p)
    have hres := h B le_rfl M hmap hsupp
    simpa [M, multiset_map_atom_singleton_sum] using hres
  · intro h C hBC M hmap hsupp
    rw [supports_bot_iff] at h ⊢
    exact baseDerives_bot_of_infSupports_map Γ M Δ hmap hsupp (h.mono hBC)

/-- Interchangeability of atomic multisets between antecedent and superscript context:
`\Gamma_{\At} \Vdash_{\mathcal{B}} \phi \iff \Vdash^{\Gamma_{\At}}_{\mathcal{B}} \phi`. -/
theorem infSupports_map_iff {B : AtomicBase α}
    {Γ : Multiset (BaseAtom α)} {φ : MALLFormula α} :
    InfSupports B (Γ.map BaseAtom.toFormula) 0 φ ↔ Supports B Γ φ := by
  constructor
  · intro h
    let M : Multiset (MALLFormula α × Multiset (BaseAtom α)) :=
      Γ.map fun p => (p.toFormula, {p})
    have hmap : M.map Prod.fst = Γ.map BaseAtom.toFormula := by
      simp [M]
    have hsupp : ∀ x ∈ M, Supports B x.2 x.1 := by
      intro x hx
      obtain ⟨p, _, rfl⟩ := Multiset.mem_map.mp hx
      exact supports_of_baseDerives (BaseDerives.ax B p)
    have hres := h B le_rfl M hmap hsupp
    simpa [M, multiset_map_atom_singleton_sum] using hres
  · induction φ generalizing B Γ with
    | atom a =>
      intro h C hBC M hmap hsupp D hCD Θ hΘ
      have hbot : Supports D (Γ + Θ) .bot :=
        supports_bot_iff.mpr (h D (le_trans hBC hCD) Θ hΘ)
      have hinf : InfSupports D (Γ.map BaseAtom.toFormula) Θ .bot :=
        infSupports_map_bot_iff.mpr hbot
      have hsuppD : ∀ x ∈ M, Supports D x.2 x.1 := fun x hx => (hsupp x hx).mono hCD
      have hres := hinf D le_rfl M hmap hsuppD
      have hderiv := supports_bot_iff.mp hres
      simpa [add_assoc] using hderiv
    | bot =>
      intro h
      have h0 : Supports B (Γ + 0) .bot := by simpa using h
      simpa using infSupports_map_bot_iff.mpr h0
    | tensor φ ψ _ _ =>
      intro h C hBC M hmap hsupp
      rw [supports_tensor_iff]
      intro D hCD Θ hΘ
      have hbot : Supports D (Γ + Θ) .bot :=
        (supports_tensor_iff.mp h) D (le_trans hBC hCD) Θ hΘ
      have hinf : InfSupports D (Γ.map BaseAtom.toFormula) Θ .bot :=
        infSupports_map_bot_iff.mpr hbot
      have hsuppD : ∀ x ∈ M, Supports D x.2 x.1 := fun x hx => (hsupp x hx).mono hCD
      have hres := hinf D le_rfl M hmap hsuppD
      simpa [add_assoc] using hres
    | lolli φ ψ _ _ =>
      intro h C hBC M hmap hsupp
      rw [supports_lolli_iff]
      intro D hCD Θ₁ Θ₂ h₁ h₂
      have hbot : Supports D (Γ + (Θ₁ + Θ₂)) .bot := by
        simpa [add_assoc] using (supports_lolli_iff.mp h) D (le_trans hBC hCD) Θ₁ Θ₂ h₁ h₂
      have hinf : InfSupports D (Γ.map BaseAtom.toFormula) (Θ₁ + Θ₂) .bot :=
        infSupports_map_bot_iff.mpr hbot
      have hsuppD : ∀ x ∈ M, Supports D x.2 x.1 := fun x hx => (hsupp x hx).mono hCD
      have hres := hinf D le_rfl M hmap hsuppD
      simpa [add_assoc] using hres
    | one =>
      intro h C hBC M hmap hsupp
      rw [supports_one_iff]
      intro D hCD Θ hΘ
      have hbot : Supports D (Γ + Θ) .bot :=
        (supports_one_iff.mp h) D (le_trans hBC hCD) Θ hΘ
      have hinf : InfSupports D (Γ.map BaseAtom.toFormula) Θ .bot :=
        infSupports_map_bot_iff.mpr hbot
      have hsuppD : ∀ x ∈ M, Supports D x.2 x.1 := fun x hx => (hsupp x hx).mono hCD
      have hres := hinf D le_rfl M hmap hsuppD
      simpa [add_assoc] using hres
    | parr φ ψ _ _ =>
      intro h C hBC M hmap hsupp
      rw [supports_parr_iff]
      intro D hCD Θ₁ Θ₂ h₁ h₂
      have hbot : Supports D (Γ + (Θ₁ + Θ₂)) .bot := by
        simpa [add_assoc] using (supports_parr_iff.mp h) D (le_trans hBC hCD) Θ₁ Θ₂ h₁ h₂
      have hinf : InfSupports D (Γ.map BaseAtom.toFormula) (Θ₁ + Θ₂) .bot :=
        infSupports_map_bot_iff.mpr hbot
      have hsuppD : ∀ x ∈ M, Supports D x.2 x.1 := fun x hx => (hsupp x hx).mono hCD
      have hres := hinf D le_rfl M hmap hsuppD
      simpa [add_assoc] using hres
    | amp φ ψ ih₁ ih₂ =>
      intro h C hBC M hmap hsupp
      exact ⟨ih₁ h.1 C hBC M hmap hsupp, ih₂ h.2 C hBC M hmap hsupp⟩
    | plus φ ψ _ _ =>
      intro h C hBC M hmap hsupp
      rw [supports_plus_iff]
      intro D hCD Θ h₁ h₂
      have hbot : Supports D (Γ + Θ) .bot :=
        (supports_plus_iff.mp h) D (le_trans hBC hCD) Θ h₁ h₂
      have hinf : InfSupports D (Γ.map BaseAtom.toFormula) Θ .bot :=
        infSupports_map_bot_iff.mpr hbot
      have hsuppD : ∀ x ∈ M, Supports D x.2 x.1 := fun x hx => (hsupp x hx).mono hCD
      have hres := hinf D le_rfl M hmap hsuppD
      simpa [add_assoc] using hres
    | top =>
      intro _ _ _ _ _ _
      trivial
    | zero =>
      intro h C hBC M hmap hsupp Θ
      have hbot : Supports C (Γ + Θ) .bot := (h.mono hBC) Θ
      have hinf : InfSupports C (Γ.map BaseAtom.toFormula) Θ .bot :=
        infSupports_map_bot_iff.mpr hbot
      have hres := hinf C le_rfl M hmap hsupp
      have hres' : Supports C (((M.map Prod.snd).sum + 0) + Θ) .bot := by
        simpa [add_assoc] using hres
      exact hres'

/-- General partial instantiation of `InfSupports` across a multiset split `\Gamma_1 + \Gamma_2`. -/
theorem InfSupports.partial_add {B C : AtomicBase α}
    {Γ₁ Γ₂ : Multiset (MALLFormula α)} {ψ : MALLFormula α} {Δ : Multiset (BaseAtom α)}
    (h : InfSupports B (Γ₁ + Γ₂) Δ ψ) (hBC : B ≤ C)
    {M : Multiset (MALLFormula α × Multiset (BaseAtom α))}
    (hmap : M.map Prod.fst = Γ₁) (hsupp : ∀ x ∈ M, Supports C x.2 x.1) :
    InfSupports C Γ₂ ((M.map Prod.snd).sum + Δ) ψ :=
  (infSupports_add_iff.mp h) C hBC M hmap hsupp

/-- Partial instantiation of `InfSupports`: from `\Gamma, \phi \Vdash^{\Delta_{\At}}_{\mathcal{B}}
\psi` and supports of all formulas in `\Gamma` at an extension `\mathcal{C} \ge \mathcal{B}`,
infer `\phi \Vdash^{\Delta_{\At}, \Theta^1_{\At}, \dots, \Theta^n_{\At}}_{\mathcal{C}} \psi`. -/
theorem InfSupports.partial {B C : AtomicBase α}
    {Γ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α} {Δ : Multiset (BaseAtom α)}
    (h : InfSupports B (Γ + {φ}) Δ ψ) (hBC : B ≤ C)
    {M : Multiset (MALLFormula α × Multiset (BaseAtom α))}
    (hmap : M.map Prod.fst = Γ) (hsupp : ∀ x ∈ M, Supports C x.2 x.1) :
    InfSupports C {φ} ((M.map Prod.snd).sum + Δ) ψ :=
  h.partial_add hBC hmap hsupp

/-- Equivalence between supporting `\bot` from `\phi` and supporting `\neg \phi`:
`\phi \Vdash^{\Gamma_{\At}}_{\mathcal{B}} \bot \iff \Vdash^{\Gamma_{\At}}_{\mathcal{B}} \neg \phi`.
-/
theorem infSupports_singleton_bot_iff {B : AtomicBase α}
    {Γ : Multiset (BaseAtom α)} {φ : MALLFormula α} :
    InfSupports B {φ} Γ .bot ↔ Supports B Γ φ.neg := by
  rw [MALLFormula.neg_def, supports_lolli_iff, infSupports_singleton_iff_forall]
  constructor
  · intro h C hBC Δ Θ hΔ hΘ
    have h1 : Supports C (Δ + Γ) .bot := h C hBC Δ hΔ
    have h2 : Supports C ((Δ + Γ) + Θ) .bot :=
      (infSupports_singleton_iff_forall.mp hΘ) C le_rfl (Δ + Γ) h1
    simpa [add_comm, add_left_comm, add_assoc] using h2
  · intro h C hBC Δ hΔ
    have hax : Supports C ({BaseAtom.bot} : Multiset (BaseAtom α))
        (BaseAtom.bot : BaseAtom α).toFormula :=
      supports_of_baseDerives (BaseDerives.ax C .bot)
    have hbot : InfSupports C {.bot} 0 .bot := by
      have hmap :
          ({BaseAtom.bot} : Multiset (BaseAtom α)).map BaseAtom.toFormula = {.bot} := by
        simp
      rw [← hmap]
      exact infSupports_map_iff.mpr hax
    have hres := h C hBC Δ 0 hΔ hbot
    simpa [add_comm] using hres

private theorem infSupports_to_bot_atom {B : AtomicBase α}
    {Λ : Multiset (MALLFormula α)} {Δ : Multiset (BaseAtom α)} {p : BaseAtom α}
    (h : InfSupports B Λ Δ p.toFormula) :
    ∀ C, B ≤ C → ∀ Ξ, BaseDerives C (Ξ + {p}) .bot → InfSupports C Λ (Δ + Ξ) .bot := by
  intro C hBC Ξ hderiv D hCD M hmap hsupp
  have h1 : Supports D ((M.map Prod.snd).sum + Δ) p.toFormula :=
    h D (le_trans hBC hCD) M hmap hsupp
  have h2 : BaseDerives D (((M.map Prod.snd).sum + Δ) + Ξ) .bot :=
    (supports_baseAtom_iff.mp h1) D le_rfl Ξ (hderiv.mono hCD)
  simpa [add_assoc] using supports_bot_iff.mpr h2

private theorem infSupports_to_bot_tensor {B : AtomicBase α}
    {Λ : Multiset (MALLFormula α)} {Δ : Multiset (BaseAtom α)} {φ ψ : MALLFormula α}
    (h : InfSupports B Λ Δ (φ.tensor ψ)) :
    ∀ C, B ≤ C → ∀ Ξ, InfSupports C {φ, ψ} Ξ .bot → InfSupports C Λ (Δ + Ξ) .bot := by
  intro C hBC Ξ hΞ D hCD M hmap hsupp
  have h1 : Supports D ((M.map Prod.snd).sum + Δ) (φ.tensor ψ) :=
    h D (le_trans hBC hCD) M hmap hsupp
  have h2 : Supports D (((M.map Prod.snd).sum + Δ) + Ξ) .bot :=
    (supports_tensor_iff.mp h1) D le_rfl Ξ (hΞ.mono hCD)
  simpa [add_assoc] using h2

private theorem infSupports_to_bot_lolli {B : AtomicBase α}
    {Λ : Multiset (MALLFormula α)} {Δ : Multiset (BaseAtom α)} {φ ψ : MALLFormula α}
    (h : InfSupports B Λ Δ (φ.lolli ψ)) :
    ∀ C, B ≤ C → ∀ Ξ₁ Ξ₂,
      Supports C Ξ₁ φ → InfSupports C {ψ} Ξ₂ .bot → InfSupports C Λ (Δ + (Ξ₁ + Ξ₂)) .bot := by
  intro C hBC Ξ₁ Ξ₂ h₁ h₂ D hCD M hmap hsupp
  have hs : Supports D ((M.map Prod.snd).sum + Δ) (φ.lolli ψ) :=
    h D (le_trans hBC hCD) M hmap hsupp
  have hres : Supports D (((M.map Prod.snd).sum + Δ) + Ξ₁ + Ξ₂) .bot :=
    (supports_lolli_iff.mp hs) D le_rfl Ξ₁ Ξ₂ (h₁.mono hCD) (h₂.mono hCD)
  simpa [add_assoc] using hres

private theorem infSupports_to_bot_one {B : AtomicBase α}
    {Λ : Multiset (MALLFormula α)} {Δ : Multiset (BaseAtom α)}
    (h : InfSupports B Λ Δ .one) :
    ∀ C, B ≤ C → ∀ Ξ, Supports C Ξ .bot → InfSupports C Λ (Δ + Ξ) .bot := by
  intro C hBC Ξ hΞ D hCD M hmap hsupp
  have h1 : Supports D ((M.map Prod.snd).sum + Δ) .one :=
    h D (le_trans hBC hCD) M hmap hsupp
  have h2 : Supports D (((M.map Prod.snd).sum + Δ) + Ξ) .bot :=
    (supports_one_iff.mp h1) D le_rfl Ξ (hΞ.mono hCD)
  simpa [add_assoc] using h2

private theorem infSupports_to_bot_parr {B : AtomicBase α}
    {Λ : Multiset (MALLFormula α)} {Δ : Multiset (BaseAtom α)} {φ ψ : MALLFormula α}
    (h : InfSupports B Λ Δ (φ.parr ψ)) :
    ∀ C, B ≤ C → ∀ Ξ₁ Ξ₂,
      InfSupports C {φ} Ξ₁ .bot → InfSupports C {ψ} Ξ₂ .bot →
      InfSupports C Λ (Δ + (Ξ₁ + Ξ₂)) .bot := by
  intro C hBC Ξ₁ Ξ₂ h₁ h₂ D hCD M hmap hsupp
  have hs : Supports D ((M.map Prod.snd).sum + Δ) (φ.parr ψ) :=
    h D (le_trans hBC hCD) M hmap hsupp
  have hres : Supports D (((M.map Prod.snd).sum + Δ) + Ξ₁ + Ξ₂) .bot :=
    (supports_parr_iff.mp hs) D le_rfl Ξ₁ Ξ₂ (h₁.mono hCD) (h₂.mono hCD)
  simpa [add_assoc] using hres

private theorem infSupports_to_amp {B : AtomicBase α}
    {Λ : Multiset (MALLFormula α)} {Δ : Multiset (BaseAtom α)} {φ ψ : MALLFormula α}
    (h : InfSupports B Λ Δ (φ.amp ψ)) :
    InfSupports B Λ Δ φ ∧ InfSupports B Λ Δ ψ :=
  ⟨fun C hBC M hmap hsupp => (h C hBC M hmap hsupp).1,
   fun C hBC M hmap hsupp => (h C hBC M hmap hsupp).2⟩

private theorem infSupports_to_bot_plus {B : AtomicBase α}
    {Λ : Multiset (MALLFormula α)} {Δ : Multiset (BaseAtom α)} {φ ψ : MALLFormula α}
    (h : InfSupports B Λ Δ (φ.plus ψ)) :
    ∀ C, B ≤ C → ∀ Ξ,
      InfSupports C {φ} Ξ .bot → InfSupports C {ψ} Ξ .bot → InfSupports C Λ (Δ + Ξ) .bot := by
  intro C hBC Ξ h₁ h₂ D hCD M hmap hsupp
  have hs : Supports D ((M.map Prod.snd).sum + Δ) (φ.plus ψ) :=
    h D (le_trans hBC hCD) M hmap hsupp
  have hres : Supports D (((M.map Prod.snd).sum + Δ) + Ξ) .bot :=
    (supports_plus_iff.mp hs) D le_rfl Ξ (h₁.mono hCD) (h₂.mono hCD)
  simpa [add_assoc] using hres

private theorem infSupports_to_bot_zero {B : AtomicBase α}
    {Λ : Multiset (MALLFormula α)} {Δ : Multiset (BaseAtom α)}
    (h : InfSupports B Λ Δ .zero) :
    ∀ Ξ, InfSupports B Λ (Δ + Ξ) .bot := by
  intro Ξ C hBC M hmap hsupp
  have hs : Supports C ((M.map Prod.snd).sum + Δ) .zero := h C hBC M hmap hsupp
  have hs' : Supports C (((M.map Prod.snd).sum + Δ) + Ξ) .bot := hs Ξ
  simpa [add_assoc] using hs'

private theorem supports_of_infSupports_pair {B : AtomicBase α}
    {Λ₁ Λ₂ : Multiset (MALLFormula α)} {Δ Ω : Multiset (BaseAtom α)} {χ : MALLFormula α}
    (h₁ : InfSupports B Λ₁ Δ χ) (h₂ : InfSupports B Λ₂ Δ χ)
    (hbot : ∀ C, B ≤ C → ∀ Ξ,
      InfSupports C Λ₁ (Δ + Ξ) .bot → InfSupports C Λ₂ (Δ + Ξ) .bot →
      Supports C (Ω + Ξ) .bot) :
    Supports B Ω χ := by
  induction χ with
  | atom a =>
    intro C hBC Ξ hderiv
    exact supports_bot_iff.mp (hbot C hBC Ξ
      (infSupports_to_bot_atom (p := .atom a) h₁ C hBC Ξ hderiv)
      (infSupports_to_bot_atom (p := .atom a) h₂ C hBC Ξ hderiv))
  | bot =>
    intro C hBC Ξ hderiv
    exact supports_bot_iff.mp (hbot C hBC Ξ
      (infSupports_to_bot_atom (p := .bot) h₁ C hBC Ξ hderiv)
      (infSupports_to_bot_atom (p := .bot) h₂ C hBC Ξ hderiv))
  | tensor φ ψ _ _ =>
    rw [supports_tensor_iff]
    intro C hBC Ξ hΞ
    exact hbot C hBC Ξ
      (infSupports_to_bot_tensor h₁ C hBC Ξ hΞ)
      (infSupports_to_bot_tensor h₂ C hBC Ξ hΞ)
  | lolli φ ψ _ _ =>
    rw [supports_lolli_iff]
    intro C hBC Ξ₁ Ξ₂ hs₁ hs₂
    have hres := hbot C hBC (Ξ₁ + Ξ₂)
      (infSupports_to_bot_lolli h₁ C hBC Ξ₁ Ξ₂ hs₁ hs₂)
      (infSupports_to_bot_lolli h₂ C hBC Ξ₁ Ξ₂ hs₁ hs₂)
    simpa [add_assoc] using hres
  | one =>
    rw [supports_one_iff]
    intro C hBC Ξ hΞ
    exact hbot C hBC Ξ
      (infSupports_to_bot_one h₁ C hBC Ξ hΞ)
      (infSupports_to_bot_one h₂ C hBC Ξ hΞ)
  | parr φ ψ _ _ =>
    rw [supports_parr_iff]
    intro C hBC Ξ₁ Ξ₂ hs₁ hs₂
    have hres := hbot C hBC (Ξ₁ + Ξ₂)
      (infSupports_to_bot_parr h₁ C hBC Ξ₁ Ξ₂ hs₁ hs₂)
      (infSupports_to_bot_parr h₂ C hBC Ξ₁ Ξ₂ hs₁ hs₂)
    simpa [add_assoc] using hres
  | amp φ ψ ih₁ ih₂ =>
    exact ⟨ih₁ (infSupports_to_amp h₁).1 (infSupports_to_amp h₂).1,
           ih₂ (infSupports_to_amp h₁).2 (infSupports_to_amp h₂).2⟩
  | plus φ ψ _ _ =>
    rw [supports_plus_iff]
    intro C hBC Ξ hs₁ hs₂
    exact hbot C hBC Ξ
      (infSupports_to_bot_plus h₁ C hBC Ξ hs₁ hs₂)
      (infSupports_to_bot_plus h₂ C hBC Ξ hs₁ hs₂)
  | top => trivial
  | zero =>
    intro Ξ
    exact hbot B le_rfl Ξ
      (infSupports_to_bot_zero h₁ Ξ)
      (infSupports_to_bot_zero h₂ Ξ)

private theorem supports_of_forall_bot {B : AtomicBase α}
    {Ω : Multiset (BaseAtom α)} {χ : MALLFormula α}
    (hbot : ∀ C, B ≤ C → ∀ Ξ, Supports C (Ω + Ξ) .bot) :
    Supports B Ω χ := by
  induction χ with
  | atom _ =>
    intro C hBC Ξ _
    exact supports_bot_iff.mp (hbot C hBC Ξ)
  | bot =>
    intro C hBC Ξ _
    exact supports_bot_iff.mp (hbot C hBC Ξ)
  | tensor φ ψ _ _ =>
    rw [supports_tensor_iff]
    intro C hBC Ξ _
    exact hbot C hBC Ξ
  | lolli φ ψ _ _ =>
    rw [supports_lolli_iff]
    intro C hBC Ξ₁ Ξ₂ _ _
    simpa [add_assoc] using hbot C hBC (Ξ₁ + Ξ₂)
  | one =>
    rw [supports_one_iff]
    intro C hBC Ξ _
    exact hbot C hBC Ξ
  | parr φ ψ _ _ =>
    rw [supports_parr_iff]
    intro C hBC Ξ₁ Ξ₂ _ _
    simpa [add_assoc] using hbot C hBC (Ξ₁ + Ξ₂)
  | amp φ ψ ih₁ ih₂ =>
    exact ⟨ih₁, ih₂⟩
  | plus φ ψ _ _ =>
    rw [supports_plus_iff]
    intro C hBC Ξ _ _
    exact hbot C hBC Ξ
  | top => trivial
  | zero =>
    intro Ξ
    exact hbot B le_rfl Ξ

/-- Generic tensor elimination for support:
if `\Vdash^{\Gamma_{\At}}_{\mathcal{B}} \phi \otimes \psi` and
`\phi, \psi \Vdash^{\Delta_{\At}}_{\mathcal{B}} \chi`, then
`\Vdash^{\Gamma_{\At}, \Delta_{\At}}_{\mathcal{B}} \chi`. -/
theorem supports_generic_tensor {B : AtomicBase α}
    {Γ Δ : Multiset (BaseAtom α)} {φ ψ χ : MALLFormula α}
    (h₁ : Supports B Γ (φ.tensor ψ)) (h₂ : InfSupports B {φ, ψ} Δ χ) :
    Supports B (Γ + Δ) χ := by
  refine supports_of_infSupports_pair h₂ h₂ ?_
  intro C hBC Ξ hbot _
  simpa [add_assoc] using (supports_tensor_iff.mp h₁) C hBC (Δ + Ξ) hbot

/-- Generic linear implication elimination for support:
if `\Vdash^{\Gamma_{\At}}_{\mathcal{B}} \phi \multimap \psi`,
`\Vdash^{\Delta_{\At}}_{\mathcal{B}} \phi`, and
`\psi \Vdash^{\Theta_{\At}}_{\mathcal{B}} \chi`, then
`\Vdash^{\Gamma_{\At}, \Delta_{\At}, \Theta_{\At}}_{\mathcal{B}} \chi`. -/
theorem supports_generic_lolli {B : AtomicBase α}
    {Γ Δ Θ : Multiset (BaseAtom α)} {φ ψ χ : MALLFormula α}
    (h₁ : Supports B Γ (φ.lolli ψ)) (h₂ : Supports B Δ φ) (h₃ : InfSupports B {ψ} Θ χ) :
    Supports B (Γ + Δ + Θ) χ := by
  refine supports_of_infSupports_pair h₃ h₃ ?_
  intro C hBC Ξ hbot _
  simpa [add_assoc] using (supports_lolli_iff.mp h₁) C hBC Δ (Θ + Ξ) (h₂.mono hBC) hbot

/-- Generic multiplicative unit elimination for support:
if `\Vdash^{\Gamma_{\At}}_{\mathcal{B}} 1` and `\Vdash^{\Delta_{\At}}_{\mathcal{B}} \chi`,
then `\Vdash^{\Gamma_{\At}, \Delta_{\At}}_{\mathcal{B}} \chi`. -/
theorem supports_generic_one {B : AtomicBase α}
    {Γ Δ : Multiset (BaseAtom α)} {χ : MALLFormula α}
    (h₁ : Supports B Γ .one) (h₂ : Supports B Δ χ) :
    Supports B (Γ + Δ) χ := by
  have h₂' : InfSupports B 0 Δ χ := infSupports_zero_iff.mpr h₂
  refine supports_of_infSupports_pair h₂' h₂' ?_
  intro C hBC Ξ hbot _
  simpa [add_assoc] using (supports_one_iff.mp h₁) C hBC (Δ + Ξ) (infSupports_zero_iff.mp hbot)

/-- Generic additive disjunction elimination for support:
if `\Vdash^{\Gamma_{\At}}_{\mathcal{B}} \phi \oplus \psi`,
`\phi \Vdash^{\Delta_{\At}}_{\mathcal{B}} \chi`, and
`\psi \Vdash^{\Delta_{\At}}_{\mathcal{B}} \chi`, then
`\Vdash^{\Gamma_{\At}, \Delta_{\At}}_{\mathcal{B}} \chi`. -/
theorem supports_generic_plus {B : AtomicBase α}
    {Γ Δ : Multiset (BaseAtom α)} {φ ψ χ : MALLFormula α}
    (h₁ : Supports B Γ (φ.plus ψ))
    (h₂ : InfSupports B {φ} Δ χ) (h₃ : InfSupports B {ψ} Δ χ) :
    Supports B (Γ + Δ) χ := by
  refine supports_of_infSupports_pair h₂ h₃ ?_
  intro C hBC Ξ hbot₁ hbot₂
  simpa [add_assoc] using (supports_plus_iff.mp h₁) C hBC (Δ + Ξ) hbot₁ hbot₂

/-- Generic additive falsum elimination for support:
if `\Vdash^{\Gamma_{\At}}_{\mathcal{B}} 0`, then
`\Vdash^{\Gamma_{\At}, \Delta_{\At}}_{\mathcal{B}} \chi`. -/
theorem supports_generic_zero {B : AtomicBase α}
    {Γ Δ : Multiset (BaseAtom α)} {χ : MALLFormula α}
    (h : Supports B Γ .zero) :
    Supports B (Γ + Δ) χ := by
  refine supports_of_forall_bot ?_
  intro C hBC Ξ
  have hs : Supports C (Γ + (Δ + Ξ)) .bot := (h.mono hBC) (Δ + Ξ)
  simpa [add_assoc] using hs

/-- Equivalence between singleton inferential support and linear implication support:
`\phi \Vdash^{\Gamma_{\At}}_{\mathcal{B}} \psi \iff
\Vdash^{\Gamma_{\At}}_{\mathcal{B}} \phi \multimap \psi`. -/
theorem infSupports_singleton_iff {B : AtomicBase α}
    {Γ : Multiset (BaseAtom α)} {φ ψ : MALLFormula α} :
    InfSupports B {φ} Γ ψ ↔ Supports B Γ (φ.lolli ψ) := by
  rw [supports_lolli_iff, infSupports_singleton_iff_forall]
  constructor
  · intro h C hBC Δ Θ hΔ hΘ
    have h1 : Supports C (Δ + Γ) ψ := h C hBC Δ hΔ
    have h2 : Supports C ((Δ + Γ) + Θ) .bot :=
      (infSupports_singleton_iff_forall.mp hΘ) C le_rfl (Δ + Γ) h1
    simpa [add_comm, add_left_comm, add_assoc] using h2
  · intro h C hBC Δ hΔ
    have hl : Supports C Γ (φ.lolli ψ) :=
      supports_lolli_iff.mpr (fun D hCD => h D (le_trans hBC hCD))
    have hψ : InfSupports C {ψ} 0 ψ :=
      infSupports_singleton_iff_forall.mpr (fun _ _ Ξ hΞ => by simpa using hΞ)
    simpa [add_comm] using supports_generic_lolli hl hΔ hψ

end Section3

end Papers.arxiv_2504_08349
