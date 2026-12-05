module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Forsman, "Semi-abelian by Design:
   Johnstone Algebras Unifying Implication and Division", arXiv:2504.19877 (v1),
   https://arxiv.org/abs/2504.19877v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.UniversalAlgebra.EquationalBasis

import TauCeti.ModelTheory.Term.Substitution

/-!
# Equational Deduction, Soundness and Completeness, Quasi-Equations, and Equational Orders

This module formalizes the foundational universal-algebraic and equational-order framework from
Section 1 (up to Corollary 1.10) of David Forsman, *"Semi-abelian by Design: Johnstone Algebras
Unifying Implication and Division"* (`arXiv:2504.19877v1`).

Working over an arbitrary first-order language `L : FirstOrder.Language.{u, v}` (alongside the
signature-pair bridge `FirstOrder.Language.ofSignature` turning `(F, arity : F → ℕ)` into an
algebraic language), we formalize:

1. Variable-occurrence formulas for term substitution and relabelling (`Term.varFinset_subst`,
   `Term.varFinset_relabel`), balanced equations (`Equation.IsBalanced`), and balanced equational
   theories (`IsBalancedTheory`).
2. Forsman's five-rule syntactic equational deduction calculus `Ded` over `ℕ`-indexed variables,
   derived congruence/substitution/relabelling/language-map rules, invariance of balanced equations
   under deduction (`IsBalancedTheory.isBalanced_of_ded`), and equivalence with Birkhoff's
   `FirstOrder.Language.Derives` (`ded_finEquationsToNat_iff_derives`).
3. Theory models (`ModelsTheory`), semantic consequence (`SemConsequence`), syntactic congruence
   `dedCongruence`, the quotient term algebra `TermAlgebra`, and Soundness and Completeness for
   equations (`ded_iff_semConsequence`, `ded_iff_forall_modelsTheory_max`).
4. Syntactic deduction of quasi-equations via fresh constants in `L[[ℕ]]` (`DedQuasi`) and its
   semantic soundness and completeness characterization (`dedQuasi_iff_forall_modelsTheory`,
   `DedQuasi.sound`).
5. Equationally defined `T`-orders (`IsPReflexive`, `IsPAntisymmetric`, `IsPTransitive`,
   `IsEquationalOrder`), semi-determination, determination, and strong determination by a binary
   term `t(x, y)` (`IsSemiDeterminedBy`, `IsDeterminedBy`, `IsStronglyDeterminedBy`), the
   equational characterizations of implication, reflexivity, anti-symmetry, and transitivity, and
   the three-axiom `t`-order theory (`tOrderTheory`, `isEquationalOrder_of_tTheory`), concluded by
   non-vacuity benchmarks on `(ℕ, max)`.

## Main declarations

- `FirstOrder.Language.ofSignature`, `FirstOrder.Language.instIsAlgebraicOfSignature`: algebraic
  first-order language associated to a signature pair `(F, arity : F → ℕ)`.
- `FirstOrder.Language.Term.varFinset_subst`, `FirstOrder.Language.Term.varFinset_relabel`,
  `FirstOrder.Language.Equation.IsBalanced`, `FirstOrder.Language.IsBalancedTheory`: variable
  finsets under substitution/relabelling and balanced equations/theories.
- `FirstOrder.Language.Ded`, `FirstOrder.Language.Ded.func`,
  `FirstOrder.Language.IsBalancedTheory.isBalanced_of_ded`,
  `FirstOrder.Language.finEquationsToNat`, `FirstOrder.Language.ded_finEquationsToNat_iff_derives`:
  five-rule equational deduction, balanced-equation invariance, and equivalence with `Derives`.
- `FirstOrder.Language.ModelsTheory`, `FirstOrder.Language.SemConsequence`,
  `FirstOrder.Language.Ded.sound`, `FirstOrder.Language.dedCongruence`,
  `FirstOrder.Language.TermAlgebra`, `FirstOrder.Language.modelsTheory_termAlgebra`,
  `FirstOrder.Language.satisfiesEquation_termAlgebra_iff`,
  `FirstOrder.Language.ded_iff_semConsequence`: theory models, term algebra, and equational
  soundness and completeness.
- `FirstOrder.Language.termEvalAtFreshConsts`, `FirstOrder.Language.liftTheoryToFreshConsts`,
  `FirstOrder.Language.instPremisesAtFreshConsts`, `FirstOrder.Language.DedQuasi`,
  `FirstOrder.Language.DedQuasi.sound`, `FirstOrder.Language.dedQuasi_iff_forall_modelsTheory`:
  quasi-equational deduction via fresh constants and its semantic characterization.
- `FirstOrder.Language.Equation.instVars2`, `FirstOrder.Language.Equation.substSnd2`,
  `FirstOrder.Language.Term.binV`, `FirstOrder.Language.Term.binAssoc2`,
  `FirstOrder.Language.Equation.ofBinTerm`, `FirstOrder.Language.IsPReflexive`,
  `FirstOrder.Language.IsPAntisymmetric`, `FirstOrder.Language.IsPTransitive`,
  `FirstOrder.Language.IsEquationalOrder`, `FirstOrder.Language.IsSemiDeterminedBy`,
  `FirstOrder.Language.IsDeterminedBy`, `FirstOrder.Language.IsStronglyDeterminedBy`: equational
  `T`-orders and determination predicates.
- `FirstOrder.Language.dedQuasi_of_ded_substSnd2`,
  `FirstOrder.Language.ded_substSnd2_iff_dedQuasi_of_isStronglyDeterminedBy`,
  `FirstOrder.Language.isPReflexive_iff_ded_diag_of_isDeterminedBy`,
  `FirstOrder.Language.isPAntisymmetric_of_ded_binV`,
  `FirstOrder.Language.isPTransitive_of_ded_binAssoc2`,
  `FirstOrder.Language.isPTransitive_iff_ded_binAssoc2_of_isStronglyDeterminedBy`,
  `FirstOrder.Language.tOrderTheory`, `FirstOrder.Language.isEquationalOrder_of_tTheory`,
  `FirstOrder.Language.isEquationalOrder_tOrderTheory`: equational reductions of order axioms and
  the `t`-order corollary.

## Source correspondence

- Source preprint: `main.tex` (`arXiv:2504.19877v1`), Section 1,
  lines 116–363.
- Definition 1.1 (Signatures, Terms, and Equations, lines 122–148):
  `FirstOrder.Language.ofSignature`, `FirstOrder.Language.instIsAlgebraicOfSignature`,
  `FirstOrder.Language.Term.varFinset_subst`, `FirstOrder.Language.Term.varFinset_relabel`,
  `FirstOrder.Language.Equation.IsBalanced`, `FirstOrder.Language.IsBalancedTheory`,
  `FirstOrder.Language.Ded`, `FirstOrder.Language.IsBalancedTheory.isBalanced_of_ded`,
  `FirstOrder.Language.ded_finEquationsToNat_iff_derives`.
- Definition 1.2 (Algebras and Homomorphisms, lines 150–168):
  `FirstOrder.Language.ModelsTheory`, `FirstOrder.Language.SemConsequence`.
- Definition 1.4 (Term Algebra, lines 242–252):
  `FirstOrder.Language.dedCongruence`, `FirstOrder.Language.TermAlgebra`.
- Theorem 1.5 (`\label{Soundness and completeness}`, lines 254–271):
  `FirstOrder.Language.Ded.sound`, `FirstOrder.Language.modelsTheory_termAlgebra`,
  `FirstOrder.Language.satisfiesEquation_termAlgebra_iff`,
  `FirstOrder.Language.ded_iff_semConsequence`,
  `FirstOrder.Language.ded_iff_forall_modelsTheory_max`.
- Definition 1.6 (`\label{def:DeducingQuasi}`, lines 272–274):
  `FirstOrder.Language.termEvalAtFreshConsts`, `FirstOrder.Language.liftTheoryToFreshConsts`,
  `FirstOrder.Language.instPremisesAtFreshConsts`, `FirstOrder.Language.DedQuasi`.
- Theorem 1.7 (lines 276–281):
  `FirstOrder.Language.DedQuasi.sound`, `FirstOrder.Language.dedQuasi_iff_forall_modelsTheory`,
  `FirstOrder.Language.dedQuasi_iff_forall_modelsTheory_max`.
- Definition 1.8 (lines 282–299):
  `FirstOrder.Language.IsPReflexive`, `FirstOrder.Language.IsPAntisymmetric`,
  `FirstOrder.Language.IsPTransitive`, `FirstOrder.Language.IsEquationalOrder`,
  `FirstOrder.Language.IsSemiDeterminedBy`, `FirstOrder.Language.IsDeterminedBy`,
  `FirstOrder.Language.IsStronglyDeterminedBy`,
  `FirstOrder.Language.IsStronglyDeterminedBy.isDeterminedBy`.
- Theorem 1.9 (`\label{thm: characterizing reflectivity and transitivity}`, lines 302–339):
  `FirstOrder.Language.dedQuasi_of_ded_substSnd2`,
  `FirstOrder.Language.ded_substSnd2_iff_dedQuasi_of_isStronglyDeterminedBy`,
  `FirstOrder.Language.isPReflexive_iff_ded_diag_of_isDeterminedBy`,
  `FirstOrder.Language.isPAntisymmetric_of_ded_binV_comm`,
  `FirstOrder.Language.isPAntisymmetric_of_ded_binV_absorb`,
  `FirstOrder.Language.isPAntisymmetric_of_ded_binV`,
  `FirstOrder.Language.isPTransitive_of_ded_binAssoc2`,
  `FirstOrder.Language.isPTransitive_iff_ded_binAssoc2_of_isStronglyDeterminedBy`.
- Corollary 1.10 (`\label{Order corollary}`, lines 351–362):
  `FirstOrder.Language.tOrderTheory`, `FirstOrder.Language.isEquationalOrder_of_tTheory`,
  `FirstOrder.Language.isEquationalOrder_tOrderTheory`.

## Formalization Notes

None.
-/

@[expose] public section

universe u v u' v' w w'

open FirstOrder

namespace FirstOrder.Language

/-! ### 1. Signature-Pair Bridge, Variable Finsets, and Balanced Equations -/

section SignatureAndVariables

/-- Algebraic first-order language associated to a signature `(F, arity : F → ℕ)`, with `n`-ary
function symbols `{f : F // arity f = n}` and empty relation types. -/
def ofSignature (F : Type u) (arity : F → ℕ) : Language.{u, 0} where
  Functions n := {f : F // arity f = n}
  Relations _ := Empty
/-- Definitional unfolding of `Language.ofSignature`. -/
theorem ofSignature_def (F : Type u) (arity : F → ℕ) :
    ofSignature F arity = ⟨fun n ↦ {f : F // arity f = n}, fun _ ↦ Empty⟩ := rfl
/-- The `n`-ary function symbols of `ofSignature F arity` are `{f : F // arity f = n}`. -/
@[simp, grind =] theorem ofSignature_functions (F : Type u) (arity : F → ℕ) (n : ℕ) :
    (ofSignature F arity).Functions n = {f : F // arity f = n} := rfl
/-- All relation types of `ofSignature F arity` are `Empty`. -/
@[simp, grind =] theorem ofSignature_relations (F : Type u) (arity : F → ℕ) (n : ℕ) :
    (ofSignature F arity).Relations n = Empty := rfl
/-- Constant symbols of `ofSignature F arity` are elements of `F` of arity `0`. -/
@[simp] theorem ofSignature_constants (F : Type u) (arity : F → ℕ) :
    (ofSignature F arity).Constants = {f : F // arity f = 0} := rfl

/-- Every language built via `ofSignature` is purely algebraic (has no relation symbols). -/
instance instIsAlgebraicOfSignature (F : Type u) (arity : F → ℕ) :
    (ofSignature F arity).IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

namespace Term

variable {L : Language.{u, v}} {α β : Type*}

/-- The variable finset of a substituted term `t.subst σ` is the union of `(σ a).varFinset` over
all `a ∈ t.varFinset`. -/
@[simp] theorem varFinset_subst [DecidableEq α] [DecidableEq β] (t : L.Term α)
    (σ : α → L.Term β) :
    (t.subst σ).varFinset = t.varFinset.biUnion fun a ↦ (σ a).varFinset := by
  induction t with
  | var _ => simp
  | func _ _ ih => simp only [subst, varFinset, ih, Finset.biUnion_biUnion]

/-- The variable finset of a relabelled term `t.relabel g` is the image `t.varFinset.image g`. -/
@[simp] theorem varFinset_relabel [DecidableEq α] [DecidableEq β] (t : L.Term α) (g : α → β) :
    (t.relabel g).varFinset = t.varFinset.image g := by
  rw [t.relabel_eq_subst, varFinset_subst]
  ext b
  simp [eq_comm]

/-- Two substitutions agreeing on `t.varFinset` produce identical substituted terms. -/
theorem subst_congr_varFinset [DecidableEq α] {t : L.Term α} {σ₁ σ₂ : α → L.Term β}
    (h : ∀ a ∈ t.varFinset, σ₁ a = σ₂ a) : t.subst σ₁ = t.subst σ₂ := by
  induction t with
  | var a => exact h a (Finset.mem_singleton_self a)
  | func _ _ ih =>
    simp only [subst]; congr 1; funext i
    exact ih i fun a ha ↦ h a (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ha⟩)

/-- Two valuations agreeing on `t.varFinset` realize `t` to the same element of `M`. -/
theorem realize_congr_varFinset [DecidableEq α] {M : Type w} [L.Structure M] {t : L.Term α}
    {v₁ v₂ : α → M} (h : ∀ a ∈ t.varFinset, v₁ a = v₂ a) : t.realize v₁ = t.realize v₂ := by
  induction t with
  | var a => exact h a (Finset.mem_singleton_self a)
  | func _ _ ih =>
    simp only [realize_func]; congr 1; funext i
    exact ih i fun a ha ↦ h a (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ha⟩)

end Term

namespace LHom

variable {L : Language.{u, v}} {L' : Language.{u', v'}} {α : Type*}

/-- Mapping a term along a language homomorphism preserves its finset of variables. -/
@[simp] theorem varFinset_onTerm [DecidableEq α] (φ : L →ᴸ L') (t : L.Term α) :
    (φ.onTerm t).varFinset = t.varFinset := by
  induction t with
  | var _ => rfl
  | func _ _ ih => simp [onTerm, ih]

end LHom

section Balanced

variable {L : Language.{u, v}}

/-- A formal equation `e = (t₁, t₂)` over `α` is *balanced* when `t₁` and `t₂` contain the exact
same finset of occurring variables. -/
def Equation.IsBalanced {α : Type*} [DecidableEq α] (e : L.Equation α) : Prop :=
  e.1.varFinset = e.2.varFinset
/-- Definitional equality for `Equation.IsBalanced`. -/
theorem Equation.isBalanced_def {α : Type*} [DecidableEq α] (e : L.Equation α) :
    Equation.IsBalanced e = (e.1.varFinset = e.2.varFinset) := rfl
/-- `Equation.IsBalanced e` holds iff `e.1.varFinset = e.2.varFinset`. -/
@[simp, grind =] theorem Equation.isBalanced_iff {α : Type*} [DecidableEq α] {e : L.Equation α} :
    Equation.IsBalanced e ↔ e.1.varFinset = e.2.varFinset := Iff.rfl

/-- Every reflexive equation `(t, t)` is balanced. -/
theorem Equation.IsBalanced.refl {α : Type*} [DecidableEq α] (t : L.Term α) :
    Equation.IsBalanced (t, t) := rfl

/-- Symmetry of balanced equations. -/
theorem Equation.IsBalanced.symm {α : Type*} [DecidableEq α] {t₁ t₂ : L.Term α}
    (h : Equation.IsBalanced (t₁, t₂)) : Equation.IsBalanced (t₂, t₁) :=
  Equation.isBalanced_iff.mpr (Equation.isBalanced_iff.mp h).symm

/-- Transitivity of balanced equations. -/
theorem Equation.IsBalanced.trans {α : Type*} [DecidableEq α] {t₁ t₂ t₃ : L.Term α}
    (h₁ : Equation.IsBalanced (t₁, t₂)) (h₂ : Equation.IsBalanced (t₂, t₃)) :
    Equation.IsBalanced (t₁, t₃) :=
  Equation.isBalanced_iff.mpr
    ((Equation.isBalanced_iff.mp h₁).trans (Equation.isBalanced_iff.mp h₂))

/-- Simultaneous substitution of balanced term pairs on the occurring variables of a balanced
equation produces a balanced equation. -/
theorem Equation.IsBalanced.subst_congr {α β : Type*} [DecidableEq α] [DecidableEq β]
    {t₁ t₂ : L.Term α} {σ₁ σ₂ : α → L.Term β} (ht : Equation.IsBalanced (t₁, t₂))
    (hσ : ∀ x ∈ t₁.varFinset ∪ t₂.varFinset, Equation.IsBalanced (σ₁ x, σ₂ x)) :
    Equation.IsBalanced (t₁.subst σ₁, t₂.subst σ₂) := by
  rw [Equation.isBalanced_iff, Term.varFinset_subst, Term.varFinset_subst,
    Equation.isBalanced_iff.mp ht]
  exact Finset.biUnion_congr rfl fun x hx ↦
    Equation.isBalanced_iff.mp (hσ x (Finset.mem_union_right _ hx))

/-- An equational theory `T : Set (L.Equation ℕ)` is *balanced* if every equation in `T` is
balanced. -/
def IsBalancedTheory (T : Set (L.Equation ℕ)) : Prop :=
  ∀ e ∈ T, Equation.IsBalanced e
/-- Definitional equality for `IsBalancedTheory`. -/
theorem isBalancedTheory_def (T : Set (L.Equation ℕ)) :
    IsBalancedTheory T = ∀ e ∈ T, Equation.IsBalanced e := rfl
/-- `IsBalancedTheory T` holds iff every equation in `T` is balanced. -/
@[grind =] theorem isBalancedTheory_iff {T : Set (L.Equation ℕ)} :
    IsBalancedTheory T ↔ ∀ e ∈ T, Equation.IsBalanced e := Iff.rfl
/-- The empty equational theory is balanced. -/
@[simp] theorem isBalancedTheory_empty : IsBalancedTheory (∅ : Set (L.Equation ℕ)) :=
  fun _ h ↦ False.elim h
/-- A singleton theory `{e}` is balanced iff `e` is balanced. -/
@[simp] theorem isBalancedTheory_singleton {e : L.Equation ℕ} :
    IsBalancedTheory ({e} : Set (L.Equation ℕ)) ↔ e.1.varFinset = e.2.varFinset := by
  simp [isBalancedTheory_iff]
/-- Inserting `e` into `T` preserves `IsBalancedTheory` iff `e` and `T` are balanced. -/
@[simp] theorem isBalancedTheory_insert {e : L.Equation ℕ} {T : Set (L.Equation ℕ)} :
    IsBalancedTheory (insert e T) ↔ e.1.varFinset = e.2.varFinset ∧ IsBalancedTheory T := by
  simp [isBalancedTheory_iff]
/-- Union of two equational theories is balanced iff both theories are balanced. -/
@[simp] theorem isBalancedTheory_union {T₁ T₂ : Set (L.Equation ℕ)} :
    IsBalancedTheory (T₁ ∪ T₂) ↔ IsBalancedTheory T₁ ∧ IsBalancedTheory T₂ :=
  ⟨fun h ↦ ⟨fun e he ↦ h e (Or.inl he), fun e he ↦ h e (Or.inr he)⟩,
   fun ⟨h₁, h₂⟩ e he ↦ he.elim (h₁ e) (h₂ e)⟩

/-- Subsets of balanced equational theories are balanced. -/
theorem IsBalancedTheory.mono {T₁ T₂ : Set (L.Equation ℕ)} (hsub : T₁ ⊆ T₂)
    (h₂ : IsBalancedTheory T₂) : IsBalancedTheory T₁ :=
  fun e he ↦ h₂ e (hsub he)

end Balanced

end SignatureAndVariables

/-! ### 2. Five-Rule Syntactic Equational Deduction and Bridge to `Derives` -/

section Deduction

variable {L : Language.{u, v}}

/-- Syntactic equational deduction `T ⊢ t₁ ≈ t₂` over `ℕ`-indexed variables, generated by
extension from `T`, reflexivity, symmetry, transitivity, and simultaneous substitution on the
variables occurring in `t₁` or `t₂`. -/
inductive Ded (T : Set (L.Equation ℕ)) : L.Term ℕ → L.Term ℕ → Prop
  /-- Extension: every equation in `T` is deducible from `T`. -/
  | ext {t₁ t₂ : L.Term ℕ} : (t₁, t₂) ∈ T → Ded T t₁ t₂
  /-- Reflexivity: `t ≈ t` is deducible for every term `t`. -/
  | refl (t : L.Term ℕ) : Ded T t t
  /-- Symmetry: if `t ≈ s` is deducible, then `s ≈ t` is deducible. -/
  | symm {t s : L.Term ℕ} : Ded T t s → Ded T s t
  /-- Transitivity: if `p ≈ q` and `q ≈ r` are deducible, then `p ≈ r` is deducible. -/
  | trans {p q r : L.Term ℕ} : Ded T p q → Ded T q r → Ded T p r
  /-- Simultaneous substitution on occurring variables: if `t₁ ≈ t₂` and `σ₁ x ≈ σ₂ x` for every
  variable `x` occurring in `t₁` or `t₂`, then `t₁.subst σ₁ ≈ t₂.subst σ₂` is deducible. -/
  | subst {t₁ t₂ : L.Term ℕ} {σ₁ σ₂ : ℕ → L.Term ℕ} :
      Ded T t₁ t₂ →
      (∀ x ∈ t₁.varFinset ∪ t₂.varFinset, Ded T (σ₁ x) (σ₂ x)) →
      Ded T (t₁.subst σ₁) (t₂.subst σ₂)

/-- Simultaneous substitution when `σ₁ x ≈ σ₂ x` holds for every `x : ℕ`. -/
theorem Ded.subst_of_forall {T : Set (L.Equation ℕ)} {t₁ t₂ : L.Term ℕ}
    {σ₁ σ₂ : ℕ → L.Term ℕ} (ht : Ded T t₁ t₂) (hσ : ∀ x, Ded T (σ₁ x) (σ₂ x)) :
    Ded T (t₁.subst σ₁) (t₂.subst σ₂) :=
  Ded.subst ht fun x _ ↦ hσ x

/-- Uniform substitution of a single map `σ : ℕ → L.Term ℕ` into both sides of a deduction. -/
theorem Ded.subst_single {T : Set (L.Equation ℕ)} {t₁ t₂ : L.Term ℕ} (ht : Ded T t₁ t₂)
    (σ : ℕ → L.Term ℕ) : Ded T (t₁.subst σ) (t₂.subst σ) :=
  ht.subst_of_forall fun x ↦ Ded.refl (σ x)

/-- Substituting pointwise `Ded T`-related terms on `t.varFinset` into a single term `t`. -/
theorem Ded.subst_congr {T : Set (L.Equation ℕ)} (t : L.Term ℕ) {σ₁ σ₂ : ℕ → L.Term ℕ}
    (hσ : ∀ x ∈ t.varFinset, Ded T (σ₁ x) (σ₂ x)) : Ded T (t.subst σ₁) (t.subst σ₂) :=
  Ded.subst (Ded.refl t) fun x hx ↦ by
    rw [Finset.union_idempotent] at hx; exact hσ x hx

/-- Relabelling variables along `g : ℕ → ℕ` preserves equational deduction. -/
theorem Ded.relabel {T : Set (L.Equation ℕ)} {t₁ t₂ : L.Term ℕ} (ht : Ded T t₁ t₂)
    (g : ℕ → ℕ) : Ded T (t₁.relabel g) (t₂.relabel g) := by
  rw [Term.relabel_eq_subst, Term.relabel_eq_subst]
  exact ht.subst_single (Term.var ∘ g)

/-- Congruence of `Ded T` under every `n`-ary function symbol `f : L.Functions n`, derived from
`Ded.refl` on `f(x_0, …, x_{n-1})` and `Ded.subst`. -/
theorem Ded.func {T : Set (L.Equation ℕ)} {n : ℕ} (f : L.Functions n)
    {ts₁ ts₂ : Fin n → L.Term ℕ} (h : ∀ i, Ded T (ts₁ i) (ts₂ i)) :
    Ded T (Term.func f ts₁) (Term.func f ts₂) := by
  let u : L.Term ℕ := Term.func f fun i : Fin n ↦ Term.var i.1
  let σ₁ : ℕ → L.Term ℕ := fun k ↦ if hk : k < n then ts₁ ⟨k, hk⟩ else Term.var k
  let σ₂ : ℕ → L.Term ℕ := fun k ↦ if hk : k < n then ts₂ ⟨k, hk⟩ else Term.var k
  have hu₁ : u.subst σ₁ = Term.func f ts₁ := by
    simp only [u, Term.subst]; congr 1; funext i; simp only [σ₁, i.2, ↓reduceDIte]
  have hu₂ : u.subst σ₂ = Term.func f ts₂ := by
    simp only [u, Term.subst]; congr 1; funext i; simp only [σ₂, i.2, ↓reduceDIte]
  rw [← hu₁, ← hu₂]
  refine (Ded.refl u).subst_of_forall fun k ↦ ?_
  by_cases hk : k < n
  · simp only [σ₁, σ₂, hk, ↓reduceDIte]; exact h ⟨k, hk⟩
  · simp only [σ₁, σ₂, hk, ↓reduceDIte]; exact Ded.refl (Term.var k)

/-- Monotonicity of `Ded` in the axiom set `T`. -/
theorem Ded.mono {T₁ T₂ : Set (L.Equation ℕ)} (hsub : T₁ ⊆ T₂) {t₁ t₂ : L.Term ℕ}
    (h : Ded T₁ t₁ t₂) : Ded T₂ t₁ t₂ := by
  induction h with
  | ext he => exact Ded.ext (hsub he)
  | refl t => exact Ded.refl t
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | subst _ _ ih_t ih_σ => exact Ded.subst ih_t ih_σ

/-- Cut (transitivity) rule for `Ded`: if `T₂ ⊢ t₁ ≈ t₂` and `T₁` proves every equation in `T₂`,
then `T₁ ⊢ t₁ ≈ t₂`. -/
theorem Ded.cut {T₁ T₂ : Set (L.Equation ℕ)} {t₁ t₂ : L.Term ℕ} (h : Ded T₂ t₁ t₂)
    (h₁₂ : ∀ e ∈ T₂, Ded T₁ e.1 e.2) : Ded T₁ t₁ t₂ := by
  induction h with
  | ext he => exact h₁₂ _ he
  | refl t => exact Ded.refl t
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | subst _ _ ih_t ih_σ => exact Ded.subst ih_t ih_σ

/-- Pushing an equational deduction forward along any language homomorphism `φ : L →ᴸ L'`. -/
theorem Ded.onTerm {L' : Language.{u', v'}} (φ : L →ᴸ L') {T : Set (L.Equation ℕ)}
    {t₁ t₂ : L.Term ℕ} (h : Ded T t₁ t₂) :
    Ded ((fun e : L.Equation ℕ ↦ (φ.onTerm e.1, φ.onTerm e.2)) '' T)
      (φ.onTerm t₁) (φ.onTerm t₂) := by
  induction h with
  | ext he => exact Ded.ext ⟨_, he, rfl⟩
  | refl t => exact Ded.refl (φ.onTerm t)
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | subst _ _ ih_t ih_σ =>
    rw [LHom.onTerm_subst, LHom.onTerm_subst]
    exact Ded.subst ih_t fun x hx ↦ ih_σ x (by simpa only [LHom.varFinset_onTerm] using hx)

/-- Every equation deducible from a balanced theory `T` is itself balanced. -/
theorem IsBalancedTheory.isBalanced_of_ded {T : Set (L.Equation ℕ)} (hT : IsBalancedTheory T)
    {t₁ t₂ : L.Term ℕ} (h : Ded T t₁ t₂) : Equation.IsBalanced (t₁, t₂) := by
  induction h with
  | ext he => exact hT _ he
  | refl t => exact Equation.IsBalanced.refl t
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | subst _ _ ih_t ih_σ => exact ih_t.subst_congr ih_σ

/-- Embedding a set of finitary equations `E : Set L.FinEquation` into `Set (L.Equation ℕ)` by
relabelling `Fin n` into `ℕ` along `Fin.val`. -/
def finEquationsToNat (E : Set L.FinEquation) : Set (L.Equation ℕ) :=
  (fun e : L.FinEquation ↦ (e.2.1.relabel Fin.val, e.2.2.relabel Fin.val)) '' E
/-- Definitional equality for `finEquationsToNat`. -/
theorem finEquationsToNat_def (E : Set L.FinEquation) :
    finEquationsToNat E =
      (fun e : L.FinEquation ↦ (e.2.1.relabel Fin.val, e.2.2.relabel Fin.val)) '' E := rfl

private theorem derives_subst_congr_varFinset {E : Set L.FinEquation} (t : L.Term ℕ)
    {σ₁ σ₂ : ℕ → L.Term ℕ} (hσ : ∀ x ∈ t.varFinset, Derives E (σ₁ x) (σ₂ x)) :
    Derives E (t.subst σ₁) (t.subst σ₂) := by
  induction t with
  | var x => exact hσ x (Finset.mem_singleton_self x)
  | func f _ ih =>
    exact Derives.func f fun i ↦
      ih i fun x hx ↦ hσ x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)

/-- Over `ℕ`-indexed terms, Forsman's five-rule calculus `Ded (finEquationsToNat E)` derives the
exact same equations as Birkhoff's `Derives E`. -/
theorem ded_finEquationsToNat_iff_derives (E : Set L.FinEquation) (t₁ t₂ : L.Term ℕ) :
    Ded (finEquationsToNat E) t₁ t₂ ↔ Derives E t₁ t₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | ext he =>
      obtain ⟨⟨n, s, t⟩, heE, hEq⟩ := he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      rw [Term.relabel_eq_subst, Term.relabel_eq_subst]
      exact Derives.of_mem heE (Term.var ∘ Fin.val)
    | refl t => exact Derives.refl t
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | @subst s₁ s₂ σ₁ σ₂ _ _ ih_t ih_σ =>
      exact (ih_t.subst σ₁).trans
        (derives_subst_congr_varFinset s₂ fun x hx ↦ ih_σ x (Finset.mem_union_right _ hx))
  · induction h with
    | @of_mem n s t he σ =>
      have hmem : (s.relabel Fin.val, t.relabel Fin.val) ∈ finEquationsToNat E :=
        ⟨⟨n, s, t⟩, he, rfl⟩
      let σ' : ℕ → L.Term ℕ := fun k ↦ if hk : k < n then σ ⟨k, hk⟩ else Term.var 0
      have hcomp : σ' ∘ Fin.val = σ := by
        funext i; simp only [Function.comp_apply, σ', i.2, ↓reduceDIte]
      have hd := (Ded.ext hmem).subst_single σ'
      rwa [Term.subst_relabel, Term.subst_relabel, hcomp] at hd
    | refl t => exact Ded.refl t
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | func f _ ih => exact Ded.func f ih

end Deduction

/-! ### 3. Models of Theories, Term Algebra, and Soundness & Completeness -/

section SoundnessAndCompleteness

variable {L : Language.{u, v}}

/-- An `L`-structure `M` is a `T`-algebra (`ModelsTheory T M`) when `M` satisfies every formal
equation in `T`. -/
def ModelsTheory (T : Set (L.Equation ℕ)) (M : Type w) [L.Structure M] : Prop :=
  ∀ e ∈ T, SatisfiesEquation M e.1 e.2
/-- Definitional equality for `ModelsTheory`. -/
theorem modelsTheory_def (T : Set (L.Equation ℕ)) (M : Type w) [L.Structure M] :
    ModelsTheory T M = ∀ e ∈ T, SatisfiesEquation M e.1 e.2 := rfl
/-- `ModelsTheory T M` holds iff every equation `e ∈ T` is satisfied in `M`. -/
@[simp, grind =] theorem modelsTheory_iff {T : Set (L.Equation ℕ)} {M : Type w} [L.Structure M] :
    ModelsTheory T M ↔ ∀ e ∈ T, SatisfiesEquation M e.1 e.2 := Iff.rfl

/-- Every `L`-structure models the empty equational theory. -/
theorem ModelsTheory.empty (M : Type w) [L.Structure M] :
    ModelsTheory (∅ : Set (L.Equation ℕ)) M :=
  fun _ h ↦ False.elim h

/-- `ModelsTheory` is antitone in the theory `T`. -/
theorem ModelsTheory.mono {T₁ T₂ : Set (L.Equation ℕ)} {M : Type w} [L.Structure M]
    (hsub : T₁ ⊆ T₂) (hM : ModelsTheory T₂ M) : ModelsTheory T₁ M :=
  fun e he ↦ hM e (hsub he)

/-- `M` models `T₁ ∪ T₂` iff `M` models both `T₁` and `T₂`. -/
theorem ModelsTheory.union {T₁ T₂ : Set (L.Equation ℕ)} {M : Type w} [L.Structure M] :
    ModelsTheory (T₁ ∪ T₂) M ↔ ModelsTheory T₁ M ∧ ModelsTheory T₂ M :=
  ⟨fun h ↦ ⟨fun e he ↦ h e (Or.inl he), fun e he ↦ h e (Or.inr he)⟩,
   fun ⟨h₁, h₂⟩ e he ↦ he.elim (h₁ e) (h₂ e)⟩

/-- The one-element `L`-structure `PUnit` models every equational theory `T`. -/
theorem ModelsTheory.punit (T : Set (L.Equation ℕ)) : ModelsTheory T PUnit.{w + 1} :=
  fun e _ ↦ SatisfiesEquation.punit e.1 e.2

/-- Binary direct products of `T`-algebras are `T`-algebras. -/
theorem ModelsTheory.prod {T : Set (L.Equation ℕ)} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (hM : ModelsTheory T M) (hN : ModelsTheory T N) :
    ModelsTheory T (M × N) :=
  fun e he ↦ (hM e he).prod (hN e he)

/-- Indexed direct products of `T`-algebras are `T`-algebras. -/
theorem ModelsTheory.pi {T : Set (L.Equation ℕ)} {ι : Type*} {M : ι → Type w}
    [∀ i, L.Structure (M i)] (h : ∀ i, ModelsTheory T (M i)) : ModelsTheory T (∀ i, M i) :=
  fun e he ↦ SatisfiesEquation.pi fun i ↦ h i e he

/-- Surjective `L`-homomorphisms push forward `ModelsTheory T`. -/
theorem ModelsTheory.of_surjective {T : Set (L.Equation ℕ)} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (φ : M →[L] N) (hφ : Function.Surjective φ)
    (hM : ModelsTheory T M) : ModelsTheory T N :=
  fun e he ↦ (hM e he).of_surjective φ hφ

/-- Injective `L`-homomorphisms pull back `ModelsTheory T`. -/
theorem ModelsTheory.of_injective {T : Set (L.Equation ℕ)} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (φ : N →[L] M) (hφ : Function.Injective φ)
    (hM : ModelsTheory T M) : ModelsTheory T N :=
  fun e he ↦ (hM e he).of_injective φ hφ

/-- Isomorphic `L`-structures model the same equational theories. -/
theorem Equiv.modelsTheory_iff {T : Set (L.Equation ℕ)} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    ModelsTheory T M ↔ ModelsTheory T N :=
  ⟨ModelsTheory.of_surjective e.toHom e.surjective,
   ModelsTheory.of_injective e.toHom e.injective⟩

/-- `ULift` preserves `ModelsTheory` across universes. -/
theorem modelsTheory_ulift_iff {T : Set (L.Equation ℕ)} {M : Type w} [L.Structure M] :
    ModelsTheory T (ULift.{w'} M) ↔ ModelsTheory T M :=
  (Equiv.ulift L M).modelsTheory_iff

/-- Semantic consequence `T ⊨ e`: every `T`-algebra in universe `u` satisfies `e`. -/
def SemConsequence (T : Set (L.Equation ℕ)) (e : L.Equation ℕ) : Prop :=
  ∀ (M : Type u) [L.Structure M], ModelsTheory T M → SatisfiesEquation M e.1 e.2
/-- Definitional equality for `SemConsequence`. -/
theorem semConsequence_def (T : Set (L.Equation ℕ)) (e : L.Equation ℕ) :
    SemConsequence T e =
      (∀ (M : Type u) [L.Structure M], ModelsTheory T M → SatisfiesEquation M e.1 e.2) := rfl
/-- Unfolding lemma for `SemConsequence`. -/
@[grind =] theorem semConsequence_iff {T : Set (L.Equation ℕ)} {e : L.Equation ℕ} :
    SemConsequence T e ↔
      ∀ (M : Type u) [L.Structure M], ModelsTheory T M → SatisfiesEquation M e.1 e.2 := Iff.rfl

/-- Soundness of syntactic equational deduction `Ded`: every `T`-algebra `M` in any universe `w`
satisfies every equation deducible from `T`. -/
theorem Ded.sound {T : Set (L.Equation ℕ)} {M : Type w} [L.Structure M] (hM : ModelsTheory T M)
    {t₁ t₂ : L.Term ℕ} (h : Ded T t₁ t₂) : SatisfiesEquation M t₁ t₂ := by
  induction h with
  | ext he => exact modelsTheory_iff.mp hM _ he
  | refl t => exact SatisfiesEquation.refl M t
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | @subst s₁ s₂ σ₁ σ₂ _ _ ih_t ih_σ =>
    rw [satisfiesEquation_iff]; intro v
    rw [Term.realize_subst, Term.realize_subst, satisfiesEquation_iff.mp ih_t _]
    exact Term.realize_congr_varFinset fun x hx ↦
      satisfiesEquation_iff.mp (ih_σ x (Finset.mem_union_right _ hx)) v

/-- The syntactic `L`-congruence on `L.Term ℕ` induced by `Ded T`. -/
def dedCongruence (T : Set (L.Equation ℕ)) : L.Congruence (L.Term ℕ) where
  toSetoid := ⟨Ded T, ⟨Ded.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩⟩
  fun_equiv' := fun f _ _ h ↦ Ded.func f h
/-- Definitional equality for the underlying binary relation of `dedCongruence T`. -/
theorem dedCongruence_def (T : Set (L.Equation ℕ)) :
    (dedCongruence T : L.Term ℕ → L.Term ℕ → Prop) = Ded T := rfl
/-- Two terms are related by `dedCongruence T` iff `Ded T t₁ t₂`. -/
@[simp, grind =] theorem dedCongruence_rel {T : Set (L.Equation ℕ)} {t₁ t₂ : L.Term ℕ} :
    dedCongruence T t₁ t₂ ↔ Ded T t₁ t₂ := Iff.rfl
/-- `dedCongruence T` is a fully invariant congruence on `L.Term ℕ`. -/
@[simp] theorem dedCongruence_isFullyInvariant (T : Set (L.Equation ℕ)) :
    (dedCongruence T).IsFullyInvariant :=
  Congruence.isFullyInvariant_iff_subst.mpr fun σ _ _ h ↦ h.subst_single σ

/-- The quotient term algebra `Term / ~` of an equational theory `T : Set (L.Equation ℕ)`. -/
abbrev TermAlgebra (T : Set (L.Equation ℕ)) : Type u := (dedCongruence T).Quotient

/-- An equation `e` holds in `TermAlgebra T` if and only if `T` syntactically deduces `e`. -/
theorem satisfiesEquation_termAlgebra_iff (T : Set (L.Equation ℕ)) (e : L.Equation ℕ) :
    SatisfiesEquation (TermAlgebra T) e.1 e.2 ↔ Ded T e.1 e.2 := by
  simpa only [dedCongruence_rel] using
    ((dedCongruence T).isFullyInvariant_iff_quotient.mp
      (dedCongruence_isFullyInvariant T) e.1 e.2).symm

/-- The term algebra `TermAlgebra T` is a `T`-algebra. -/
theorem modelsTheory_termAlgebra (T : Set (L.Equation ℕ)) : ModelsTheory T (TermAlgebra T) :=
  modelsTheory_iff.mpr fun e he ↦ (satisfiesEquation_termAlgebra_iff T e).mpr (Ded.ext he)

/-- Soundness and completeness of equational deduction: `T` syntactically deduces `e` if and only
if `e` is a semantic consequence of `T`. -/
theorem ded_iff_semConsequence (T : Set (L.Equation ℕ)) (e : L.Equation ℕ) :
    Ded T e.1 e.2 ↔ SemConsequence T e :=
  ⟨fun h _ _ hM ↦ h.sound hM,
   fun hsem ↦ (satisfiesEquation_termAlgebra_iff T e).mp
     (hsem (TermAlgebra T) (modelsTheory_termAlgebra T))⟩

/-- Universe-polymorphic soundness and completeness over `Type (max u w)`: `Ded T e.1 e.2` holds
iff every `T`-algebra in universe `max u w` satisfies `e`. -/
theorem ded_iff_forall_modelsTheory_max (T : Set (L.Equation ℕ)) (e : L.Equation ℕ) :
    Ded T e.1 e.2 ↔
      ∀ (M : Type (max u w)) [L.Structure M], ModelsTheory T M → SatisfiesEquation M e.1 e.2 := by
  refine ⟨fun h _ _ hM ↦ h.sound hM, fun hsem ↦ ?_⟩
  have hQ : ModelsTheory T (ULift.{w} (TermAlgebra T)) :=
    modelsTheory_ulift_iff.mpr (modelsTheory_termAlgebra T)
  exact (satisfiesEquation_termAlgebra_iff T e).mp
    ((Equiv.ulift L (TermAlgebra T)).satisfiesEquation_iff.mp
      (hsem (ULift.{w} (TermAlgebra T)) hQ))

end SoundnessAndCompleteness

/-! ### 4. Syntactic Deduction of Quasi-Equations via Fresh Constants -/

section QuasiEquations

variable {L : Language.{u, v}}

/-- Instantiation of an `L`-term `t : L.Term ℕ` at the pairwise distinct fresh constant symbols
`Sum.inr i : L[[ℕ]].Constants` in the constant-expanded language `L[[ℕ]]`. -/
def termEvalAtFreshConsts (t : L.Term ℕ) : L[[ℕ]].Term ℕ :=
  ((L.lhomWithConstants ℕ).onTerm t).subst fun i ↦ Constants.term (Sum.inr i)
/-- Definitional equality for `termEvalAtFreshConsts`. -/
theorem termEvalAtFreshConsts_def (t : L.Term ℕ) :
    termEvalAtFreshConsts t =
      ((L.lhomWithConstants ℕ).onTerm t).subst fun i ↦ Constants.term (Sum.inr i) := rfl

/-- Lifting an equational theory `T` from `L` to the constant-expanded language `L[[ℕ]]` without
instantiating its variables. -/
def liftTheoryToFreshConsts (T : Set (L.Equation ℕ)) : Set (L[[ℕ]].Equation ℕ) :=
  (fun e ↦ ((L.lhomWithConstants ℕ).onTerm e.1, (L.lhomWithConstants ℕ).onTerm e.2)) '' T
/-- Definitional equality for `liftTheoryToFreshConsts`. -/
theorem liftTheoryToFreshConsts_def (T : Set (L.Equation ℕ)) :
    liftTheoryToFreshConsts T =
      (fun e ↦ ((L.lhomWithConstants ℕ).onTerm e.1, (L.lhomWithConstants ℕ).onTerm e.2)) '' T := rfl

/-- Instantiating a premise set `T'` of `L`-equations at the fresh constant symbols of `L[[ℕ]]`. -/
def instPremisesAtFreshConsts (T' : Set (L.Equation ℕ)) : Set (L[[ℕ]].Equation ℕ) :=
  (fun q ↦ (termEvalAtFreshConsts q.1, termEvalAtFreshConsts q.2)) '' T'
/-- Definitional equality for `instPremisesAtFreshConsts`. -/
theorem instPremisesAtFreshConsts_def (T' : Set (L.Equation ℕ)) :
    instPremisesAtFreshConsts T' =
      (fun q ↦ (termEvalAtFreshConsts q.1, termEvalAtFreshConsts q.2)) '' T' := rfl

/-- Syntactic quasi-equational entailment `T ⊢ ⋀ T' ⇒ P`: the expanded theory in `L[[ℕ]]` formed
by `T` together with `T'` evaluated at the fresh constants `a_i` deduces `P` evaluated at `a_i`. -/
def DedQuasi (T T' : Set (L.Equation ℕ)) (P : L.Equation ℕ) : Prop :=
  Ded (liftTheoryToFreshConsts T ∪ instPremisesAtFreshConsts T')
    (termEvalAtFreshConsts P.1) (termEvalAtFreshConsts P.2)
/-- Definitional equality for `DedQuasi`. -/
theorem dedQuasi_def (T T' : Set (L.Equation ℕ)) (P : L.Equation ℕ) :
    DedQuasi T T' P =
      Ded (liftTheoryToFreshConsts T ∪ instPremisesAtFreshConsts T')
        (termEvalAtFreshConsts P.1) (termEvalAtFreshConsts P.2) := rfl
/-- Unfolding lemma for `DedQuasi`. -/
@[grind =] theorem dedQuasi_iff {T T' : Set (L.Equation ℕ)} {P : L.Equation ℕ} :
    DedQuasi T T' P ↔
      Ded (liftTheoryToFreshConsts T ∪ instPremisesAtFreshConsts T')
        (termEvalAtFreshConsts P.1) (termEvalAtFreshConsts P.2) := Iff.rfl

private theorem realize_onTerm_withConstants {M : Type w} (SL : L.Structure M)
    (SE : L[[ℕ]].Structure M) (hexp : @LHom.IsExpansionOn L L[[ℕ]] (L.lhomWithConstants ℕ) M SL SE)
    (t : L.Term ℕ) (v : ℕ → M) :
    @Term.realize L[[ℕ]] M SE ℕ v ((L.lhomWithConstants ℕ).onTerm t) =
      @Term.realize L M SL ℕ v t := by
  induction t with
  | var _ => rfl
  | func _ _ ih =>
    simp only [LHom.onTerm, @Term.realize_func L[[ℕ]] M SE, @Term.realize_func L M SL,
      hexp.map_onFunction, ih]

private theorem realize_termEvalAtFreshConsts {M : Type w} (SL : L.Structure M)
    (SE : L[[ℕ]].Structure M) (hexp : @LHom.IsExpansionOn L L[[ℕ]] (L.lhomWithConstants ℕ) M SL SE)
    (t : L.Term ℕ) (v : ℕ → M) :
    @Term.realize L[[ℕ]] M SE ℕ v (termEvalAtFreshConsts t) =
      @Term.realize L M SL ℕ (fun i ↦ @Structure.funMap L[[ℕ]] M SE 0 (Sum.inr i) Fin.elim0) t := by
  rw [termEvalAtFreshConsts_def, @Term.realize_subst L[[ℕ]] M SE,
    realize_onTerm_withConstants SL SE hexp]
  congr 1; funext i
  exact congrArg (@Structure.funMap L[[ℕ]] M SE 0 (Sum.inr i)) (Subsingleton.elim _ _)

private theorem modelsTheory_liftTheoryToFreshConsts_iff {M : Type w} (SL : L.Structure M)
    (SE : L[[ℕ]].Structure M) (hexp : @LHom.IsExpansionOn L L[[ℕ]] (L.lhomWithConstants ℕ) M SL SE)
    (T : Set (L.Equation ℕ)) :
    @ModelsTheory L[[ℕ]] (liftTheoryToFreshConsts T) M SE ↔ @ModelsTheory L T M SL := by
  simp only [@modelsTheory_iff L[[ℕ]] _ M SE, @modelsTheory_iff L _ M SL,
    liftTheoryToFreshConsts_def, Set.forall_mem_image,
    @satisfiesEquation_iff L[[ℕ]] M SE, @satisfiesEquation_iff L M SL,
    realize_onTerm_withConstants SL SE hexp]

/-- Universe-polymorphic soundness of `DedQuasi`: if `T ⊢ ⋀ T' ⇒ P`, then in any `T`-algebra `M`
in any universe `w`, every assignment `r : ℕ → M` satisfying all equations in `T'` satisfies `P`. -/
theorem DedQuasi.sound {T T' : Set (L.Equation ℕ)} {P : L.Equation ℕ} (h : DedQuasi T T' P)
    {M : Type w} [L.Structure M] (hM : ModelsTheory T M) (r : ℕ → M)
    (hr : ∀ q ∈ T', q.1.realize r = q.2.realize r) : P.1.realize r = P.2.realize r := by
  let sL : L.Structure M := inferInstance
  let cS : (constantsOn ℕ).Structure M := constantsOn.structure r
  let expS : L[[ℕ]].Structure M := @withConstantsStructure L M sL ℕ cS
  have hexp : @LHom.IsExpansionOn L L[[ℕ]] (L.lhomWithConstants ℕ) M sL expS :=
    @withConstants_expansion L M sL ℕ cS
  have hT_exp : @ModelsTheory L[[ℕ]] (liftTheoryToFreshConsts T) M expS :=
    (modelsTheory_liftTheoryToFreshConsts_iff sL expS hexp T).mpr hM
  have hT'_exp : @ModelsTheory L[[ℕ]] (instPremisesAtFreshConsts T') M expS := by
    rw [@modelsTheory_iff L[[ℕ]] _ M expS]
    rintro _ ⟨q, hq, rfl⟩
    rw [@satisfiesEquation_iff L[[ℕ]] M expS]; intro v
    rw [realize_termEvalAtFreshConsts sL expS hexp q.1 v,
      realize_termEvalAtFreshConsts sL expS hexp q.2 v]
    exact hr q hq
  have hU : @ModelsTheory L[[ℕ]] (liftTheoryToFreshConsts T ∪ instPremisesAtFreshConsts T') M
      expS := (@ModelsTheory.union L[[ℕ]] _ _ M expS).mpr ⟨hT_exp, hT'_exp⟩
  have hP := (@satisfiesEquation_iff L[[ℕ]] M expS ℕ _ _).mp
    (@Ded.sound L[[ℕ]] _ M expS hU _ _ h) r
  rwa [realize_termEvalAtFreshConsts sL expS hexp P.1 r,
    realize_termEvalAtFreshConsts sL expS hexp P.2 r] at hP

/-- Soundness and completeness for quasi-equations: `T ⊢ ⋀ T' ⇒ P` holds if and only if for every
`T`-algebra `M : Type u` and every `r : ℕ → M`, satisfaction of all `q ∈ T'` at `r` implies
satisfaction of `P` at `r`. -/
theorem dedQuasi_iff_forall_modelsTheory (T T' : Set (L.Equation ℕ)) (P : L.Equation ℕ) :
    DedQuasi T T' P ↔
      ∀ (M : Type u) [L.Structure M], ModelsTheory T M →
        ∀ r : ℕ → M, (∀ q ∈ T', q.1.realize r = q.2.realize r) → P.1.realize r = P.2.realize r := by
  refine ⟨fun h M _ hM r hr ↦ h.sound hM r hr, fun hsem ↦ ?_⟩
  rw [dedQuasi_iff,
    ded_iff_semConsequence _ (termEvalAtFreshConsts P.1, termEvalAtFreshConsts P.2),
    semConsequence_iff]
  intro N SN hN
  rw [ModelsTheory.union] at hN
  obtain ⟨hNT, hNT'⟩ := hN
  let redS : L.Structure N := (L.lhomWithConstants ℕ).reduct N
  have hexp : @LHom.IsExpansionOn L L[[ℕ]] (L.lhomWithConstants ℕ) N redS SN :=
    (L.lhomWithConstants ℕ).isExpansionOn_reduct N
  have hM_red : @ModelsTheory L T N redS :=
    (modelsTheory_liftTheoryToFreshConsts_iff redS SN hexp T).mp hNT
  let r₀ : ℕ → N := fun i ↦ @Structure.funMap L[[ℕ]] N SN 0 (Sum.inr i) Fin.elim0
  have hr₀ : ∀ q ∈ T', @Term.realize L N redS ℕ r₀ q.1 = @Term.realize L N redS ℕ r₀ q.2 := by
    intro q hq
    have hqN := satisfiesEquation_iff.mp (modelsTheory_iff.mp hNT' _ ⟨q, hq, rfl⟩) r₀
    rwa [realize_termEvalAtFreshConsts redS SN hexp q.1 r₀,
      realize_termEvalAtFreshConsts redS SN hexp q.2 r₀] at hqN
  have hPr₀ := @hsem N redS hM_red r₀ hr₀
  rw [satisfiesEquation_iff]; intro v
  rw [realize_termEvalAtFreshConsts redS SN hexp P.1 v,
    realize_termEvalAtFreshConsts redS SN hexp P.2 v]
  exact hPr₀

/-- Universe-polymorphic characterization of `DedQuasi` over `T`-algebras in `Type (max u w)`. -/
theorem dedQuasi_iff_forall_modelsTheory_max (T T' : Set (L.Equation ℕ)) (P : L.Equation ℕ) :
    DedQuasi T T' P ↔
      ∀ (M : Type (max u w)) [L.Structure M], ModelsTheory T M →
        ∀ r : ℕ → M, (∀ q ∈ T', q.1.realize r = q.2.realize r) → P.1.realize r = P.2.realize r := by
  refine ⟨fun h M _ hM r hr ↦ h.sound hM r hr, fun hsem ↦ ?_⟩
  rw [dedQuasi_iff_forall_modelsTheory]
  intro M _ hM r hr
  have hMU : ModelsTheory T (ULift.{w} M) := modelsTheory_ulift_iff.mpr hM
  let rU : ℕ → ULift.{w} M := ⇑(Equiv.ulift L M).symm ∘ r
  have hrel : ∀ t : L.Term ℕ, t.realize rU = ULift.up (t.realize r) := fun t ↦ by
    simpa only [Equiv.ulift_symm_apply] using HomClass.realize_term (Equiv.ulift L M).symm (v := r)
  have hrU : ∀ q ∈ T', q.1.realize rU = q.2.realize rU := fun q hq ↦ by
    rw [hrel, hrel, hr q hq]
  have hPU := hsem (ULift.{w} M) hMU rU hrU
  rw [hrel, hrel] at hPU
  exact congrArg ULift.down hPU

/-- Every equation deducible from `T` is quasi-deducible under any premise set `T'`. -/
theorem DedQuasi.of_ded {T T' : Set (L.Equation ℕ)} {P : L.Equation ℕ} (h : Ded T P.1 P.2) :
    DedQuasi T T' P := by
  rw [dedQuasi_iff, termEvalAtFreshConsts_def, termEvalAtFreshConsts_def]
  exact ((h.onTerm (L.lhomWithConstants ℕ)).subst_single _).mono Set.subset_union_left

/-- Every premise `P ∈ T'` is quasi-deducible from `T` and `T'`. -/
theorem DedQuasi.of_mem {T T' : Set (L.Equation ℕ)} {P : L.Equation ℕ} (h : P ∈ T') :
    DedQuasi T T' P :=
  Ded.ext (Or.inr ⟨P, h, rfl⟩)

/-- Reflexivity of `DedQuasi`. -/
theorem DedQuasi.refl (T T' : Set (L.Equation ℕ)) (t : L.Term ℕ) : DedQuasi T T' (t, t) :=
  Ded.refl _

/-- Symmetry of `DedQuasi`. -/
theorem DedQuasi.symm {T T' : Set (L.Equation ℕ)} {P : L.Equation ℕ} (h : DedQuasi T T' P) :
    DedQuasi T T' (P.2, P.1) :=
  Ded.symm h

/-- Transitivity of `DedQuasi`. -/
theorem DedQuasi.trans {T T' : Set (L.Equation ℕ)} {t₁ t₂ t₃ : L.Term ℕ}
    (h₁ : DedQuasi T T' (t₁, t₂)) (h₂ : DedQuasi T T' (t₂, t₃)) :
    DedQuasi T T' (t₁, t₃) :=
  Ded.trans h₁ h₂

/-- Monotonicity of `DedQuasi` in the ambient theory `T`. -/
theorem DedQuasi.mono_left {T₁ T₂ T' : Set (L.Equation ℕ)} {P : L.Equation ℕ}
    (hT : T₁ ⊆ T₂) (h : DedQuasi T₁ T' P) : DedQuasi T₂ T' P :=
  Ded.mono (Set.union_subset_union_left _ (Set.image_mono hT)) h

/-- Monotonicity of `DedQuasi` in the premise set `T'`. -/
theorem DedQuasi.mono_right {T T₁' T₂' : Set (L.Equation ℕ)} {P : L.Equation ℕ}
    (hT' : T₁' ⊆ T₂') (h : DedQuasi T T₁' P) : DedQuasi T T₂' P :=
  Ded.mono (Set.union_subset_union_right _ (Set.image_mono hT')) h

/-- Cut rule for `DedQuasi` over premise sets. -/
theorem DedQuasi.cut {T T₁' T₂' : Set (L.Equation ℕ)} {P : L.Equation ℕ}
    (h : DedQuasi T T₂' P) (hcut : ∀ q ∈ T₂', DedQuasi T T₁' q) : DedQuasi T T₁' P := by
  refine Ded.cut h ?_
  rintro e (heT | ⟨q, hq, rfl⟩)
  · exact Ded.ext (Or.inl heT)
  · exact hcut q hq

/-- With empty premise set `∅`, `DedQuasi T ∅ P` is equivalent to `Ded T P.1 P.2`. -/
theorem dedQuasi_empty_iff_ded (T : Set (L.Equation ℕ)) (P : L.Equation ℕ) :
    DedQuasi T ∅ P ↔ Ded T P.1 P.2 := by
  refine ⟨fun h ↦ ?_, DedQuasi.of_ded⟩
  rw [ded_iff_semConsequence, semConsequence_iff]; intro M _ hM
  rw [satisfiesEquation_iff]; intro r
  exact h.sound hM r fun _ hq ↦ False.elim hq

end QuasiEquations

/-! ### 5. Equational `T`-Orders, Term Determination, and Equational Reductions -/

section EquationalOrders

variable {L : Language.{u, v}}

private def pairNat {α : Type*} (x y : α) : ℕ → α
  | 0 => x
  | _ + 1 => y

private def tripleNat {α : Type*} (x y z : α) : ℕ → α
  | 0 => x
  | 1 => y
  | _ + 2 => z

private theorem comp_vec2 {α : Type*} (r : ℕ → α) (i j : ℕ) : r ∘ ![i, j] = ![r i, r j] := by
  funext k; fin_cases k <;> rfl

private theorem comp_vec3 {α : Type*} (r : ℕ → α) (i j m : ℕ) :
    r ∘ ![i, j, m] = ![r i, r j, r m] := by
  funext k; fin_cases k <;> rfl

private theorem realize_subst_snd {M : Type w} [L.Structure M] (s t : L.Term (Fin 2))
    (x y : M) :
    (s.subst ![Term.var 0, t]).realize ![x, y] = s.realize ![x, (t.realize ![x, y])] := by
  rw [Term.realize_subst]; congr 1; funext k; fin_cases k <;> rfl

/-- Instantiate a binary equation `P : L.Equation (Fin 2)` at variables `i, j : ℕ` via
`relabel ![i, j]`. -/
def Equation.instVars2 (P : L.Equation (Fin 2)) (i j : ℕ) : L.Equation ℕ :=
  (P.1.relabel ![i, j], P.2.relabel ![i, j])
/-- Definitional equality for `Equation.instVars2`. -/
theorem Equation.instVars2_def (P : L.Equation (Fin 2)) (i j : ℕ) :
    P.instVars2 i j = (P.1.relabel ![i, j], P.2.relabel ![i, j]) := rfl
/-- Left-hand term of `P.instVars2 i j`. -/
@[simp, grind =] theorem Equation.instVars2_fst (P : L.Equation (Fin 2)) (i j : ℕ) :
    (P.instVars2 i j).1 = P.1.relabel ![i, j] := rfl
/-- Right-hand term of `P.instVars2 i j`. -/
@[simp, grind =] theorem Equation.instVars2_snd (P : L.Equation (Fin 2)) (i j : ℕ) :
    (P.instVars2 i j).2 = P.2.relabel ![i, j] := rfl

/-- Substitute `t(x, y)` into the second variable of a binary equation `E(x, y)`, forming
`E(x, t(x, y))`. -/
def Equation.substSnd2 (E : L.Equation (Fin 2)) (t : L.Term (Fin 2)) : L.Equation (Fin 2) :=
  (E.1.subst ![Term.var 0, t], E.2.subst ![Term.var 0, t])
/-- Definitional equality for `Equation.substSnd2`. -/
theorem Equation.substSnd2_def (E : L.Equation (Fin 2)) (t : L.Term (Fin 2)) :
    E.substSnd2 t = (E.1.subst ![Term.var 0, t], E.2.subst ![Term.var 0, t]) := rfl
/-- Left-hand term of `E.substSnd2 t`. -/
@[simp, grind =] theorem Equation.substSnd2_fst (E : L.Equation (Fin 2)) (t : L.Term (Fin 2)) :
    (E.substSnd2 t).1 = E.1.subst ![Term.var 0, t] := rfl
/-- Right-hand term of `E.substSnd2 t`. -/
@[simp, grind =] theorem Equation.substSnd2_snd (E : L.Equation (Fin 2)) (t : L.Term (Fin 2)) :
    (E.substSnd2 t).2 = E.2.subst ![Term.var 0, t] := rfl

/-- The derived binary term `v(x, y) := t(t(x, y), x)` associated to `t : L.Term (Fin 2)`. -/
def Term.binV (t : L.Term (Fin 2)) : L.Term (Fin 2) :=
  t.subst ![t, Term.var 0]
/-- Definitional equality for `Term.binV`. -/
theorem Term.binV_def (t : L.Term (Fin 2)) : t.binV = t.subst ![t, Term.var 0] := rfl
/-- Realizing `t.binV` at `![x, y]` computes `t(t(x, y), x)`. -/
@[simp, grind =] theorem Term.realize_binV {M : Type w} [L.Structure M] (t : L.Term (Fin 2))
    (x y : M) : t.binV.realize ![x, y] = t.realize ![(t.realize ![x, y]), x] := by
  rw [Term.binV_def, Term.realize_subst]; congr 1; funext k; fin_cases k <;> rfl

/-- The ternary left-iterated term `t(t(x, y), z) : L.Term (Fin 3)` associated to
`t : L.Term (Fin 2)`. -/
def Term.binAssoc2 (t : L.Term (Fin 2)) : L.Term (Fin 3) :=
  t.subst ![t.relabel ![0, 1], Term.var 2]
/-- Definitional equality for `Term.binAssoc2`. -/
theorem Term.binAssoc2_def (t : L.Term (Fin 2)) :
    t.binAssoc2 = t.subst ![t.relabel ![0, 1], Term.var 2] := rfl
/-- Realizing `t.binAssoc2` at `![x, y, z]` computes `t(t(x, y), z)`. -/
@[simp, grind =] theorem Term.realize_binAssoc2 {M : Type w} [L.Structure M] (t : L.Term (Fin 2))
    (x y z : M) : t.binAssoc2.realize ![x, y, z] = t.realize ![(t.realize ![x, y]), z] := by
  rw [Term.binAssoc2_def, Term.realize_subst]; congr 1; funext k; fin_cases k
  · change (t.relabel ![0, 1]).realize ![x, y, z] = t.realize ![x, y]
    rw [Term.realize_relabel]; congr 1; funext j; fin_cases j <;> rfl
  · rfl

/-- The binary equation `t(x, y) ≈ y` associated to a binary term `t : L.Term (Fin 2)`. -/
def Equation.ofBinTerm (t : L.Term (Fin 2)) : L.Equation (Fin 2) :=
  (t, Term.var 1)
/-- Definitional equality for `Equation.ofBinTerm`. -/
theorem Equation.ofBinTerm_def (t : L.Term (Fin 2)) : Equation.ofBinTerm t = (t, Term.var 1) := rfl
/-- Left-hand term of `Equation.ofBinTerm t`. -/
@[simp, grind =] theorem Equation.ofBinTerm_fst (t : L.Term (Fin 2)) :
    (Equation.ofBinTerm t).1 = t := rfl
/-- Right-hand term of `Equation.ofBinTerm t`. -/
@[simp, grind =] theorem Equation.ofBinTerm_snd (t : L.Term (Fin 2)) :
    (Equation.ofBinTerm t).2 = Term.var 1 := rfl

/-- `P`-reflexivity in `T`: `T` proves `P(x_0, x_0)`. -/
def IsPReflexive (T : Set (L.Equation ℕ)) (P : L.Equation (Fin 2)) : Prop :=
  Ded T (P.instVars2 0 0).1 (P.instVars2 0 0).2
/-- Definitional equality for `IsPReflexive`. -/
theorem isPReflexive_def (T : Set (L.Equation ℕ)) (P : L.Equation (Fin 2)) :
    IsPReflexive T P = Ded T (P.instVars2 0 0).1 (P.instVars2 0 0).2 := rfl
/-- Unfolding lemma for `IsPReflexive`. -/
@[grind =] theorem isPReflexive_iff {T : Set (L.Equation ℕ)} {P : L.Equation (Fin 2)} :
    IsPReflexive T P ↔ Ded T (P.instVars2 0 0).1 (P.instVars2 0 0).2 := Iff.rfl

/-- `P`-anti-symmetry in `T`: `T` proves `(P(x_0, x_1) ∧ P(x_1, x_0)) ⇒ x_0 ≈ x_1`. -/
def IsPAntisymmetric (T : Set (L.Equation ℕ)) (P : L.Equation (Fin 2)) : Prop :=
  DedQuasi T {P.instVars2 0 1, P.instVars2 1 0} (Term.var 0, Term.var 1)
/-- Definitional equality for `IsPAntisymmetric`. -/
theorem isPAntisymmetric_def (T : Set (L.Equation ℕ)) (P : L.Equation (Fin 2)) :
    IsPAntisymmetric T P =
      DedQuasi T {P.instVars2 0 1, P.instVars2 1 0} (Term.var 0, Term.var 1) := rfl
/-- Unfolding lemma for `IsPAntisymmetric`. -/
@[grind =] theorem isPAntisymmetric_iff {T : Set (L.Equation ℕ)} {P : L.Equation (Fin 2)} :
    IsPAntisymmetric T P ↔
      DedQuasi T {P.instVars2 0 1, P.instVars2 1 0} (Term.var 0, Term.var 1) := Iff.rfl

/-- `P`-transitivity in `T`: `T` proves `(P(x_0, x_1) ∧ P(x_1, x_2)) ⇒ P(x_0, x_2)`. -/
def IsPTransitive (T : Set (L.Equation ℕ)) (P : L.Equation (Fin 2)) : Prop :=
  DedQuasi T {P.instVars2 0 1, P.instVars2 1 2} (P.instVars2 0 2)
/-- Definitional equality for `IsPTransitive`. -/
theorem isPTransitive_def (T : Set (L.Equation ℕ)) (P : L.Equation (Fin 2)) :
    IsPTransitive T P = DedQuasi T {P.instVars2 0 1, P.instVars2 1 2} (P.instVars2 0 2) := rfl
/-- Unfolding lemma for `IsPTransitive`. -/
@[grind =] theorem isPTransitive_iff {T : Set (L.Equation ℕ)} {P : L.Equation (Fin 2)} :
    IsPTransitive T P ↔ DedQuasi T {P.instVars2 0 1, P.instVars2 1 2} (P.instVars2 0 2) := Iff.rfl

/-- `P(x, y)` defines an *equational `T`-order* when `P` is reflexive, anti-symmetric, and
transitive in `T`. -/
def IsEquationalOrder (T : Set (L.Equation ℕ)) (P : L.Equation (Fin 2)) : Prop :=
  IsPReflexive T P ∧ IsPAntisymmetric T P ∧ IsPTransitive T P
/-- Definitional equality for `IsEquationalOrder`. -/
theorem isEquationalOrder_def (T : Set (L.Equation ℕ)) (P : L.Equation (Fin 2)) :
    IsEquationalOrder T P = (IsPReflexive T P ∧ IsPAntisymmetric T P ∧ IsPTransitive T P) := rfl
/-- Unfolding lemma for `IsEquationalOrder`. -/
@[grind =] theorem isEquationalOrder_iff {T : Set (L.Equation ℕ)} {P : L.Equation (Fin 2)} :
    IsEquationalOrder T P ↔ IsPReflexive T P ∧ IsPAntisymmetric T P ∧ IsPTransitive T P := Iff.rfl

/-- `P(x, y)` is *semi-determined* by `t(x, y)` in `T` when `T ⊢ P(x, y) ⇒ t(x, y) ≈ y`. -/
def IsSemiDeterminedBy (T : Set (L.Equation ℕ)) (P : L.Equation (Fin 2))
    (t : L.Term (Fin 2)) : Prop :=
  DedQuasi T {P.instVars2 0 1} ((Equation.ofBinTerm t).instVars2 0 1)
/-- Definitional equality for `IsSemiDeterminedBy`. -/
theorem isSemiDeterminedBy_def (T : Set (L.Equation ℕ)) (P : L.Equation (Fin 2))
    (t : L.Term (Fin 2)) :
    IsSemiDeterminedBy T P t =
      DedQuasi T {P.instVars2 0 1} ((Equation.ofBinTerm t).instVars2 0 1) := rfl
/-- Unfolding lemma for `IsSemiDeterminedBy`. -/
@[grind =] theorem isSemiDeterminedBy_iff {T : Set (L.Equation ℕ)} {P : L.Equation (Fin 2)}
    {t : L.Term (Fin 2)} :
    IsSemiDeterminedBy T P t ↔
      DedQuasi T {P.instVars2 0 1} ((Equation.ofBinTerm t).instVars2 0 1) := Iff.rfl

/-- `P(x, y)` is *determined* by `t(x, y)` in `T` when `P` is semi-determined by `t` and
`T ⊢ t(x, y) ≈ y ⇒ P(x, y)`. -/
def IsDeterminedBy (T : Set (L.Equation ℕ)) (P : L.Equation (Fin 2))
    (t : L.Term (Fin 2)) : Prop :=
  IsSemiDeterminedBy T P t ∧ DedQuasi T {(Equation.ofBinTerm t).instVars2 0 1} (P.instVars2 0 1)
/-- Definitional equality for `IsDeterminedBy`. -/
theorem isDeterminedBy_def (T : Set (L.Equation ℕ)) (P : L.Equation (Fin 2))
    (t : L.Term (Fin 2)) :
    IsDeterminedBy T P t =
      (IsSemiDeterminedBy T P t ∧
        DedQuasi T {(Equation.ofBinTerm t).instVars2 0 1} (P.instVars2 0 1)) := rfl
/-- Unfolding lemma for `IsDeterminedBy`. -/
@[grind =] theorem isDeterminedBy_iff {T : Set (L.Equation ℕ)} {P : L.Equation (Fin 2)}
    {t : L.Term (Fin 2)} :
    IsDeterminedBy T P t ↔
      IsSemiDeterminedBy T P t ∧
        DedQuasi T {(Equation.ofBinTerm t).instVars2 0 1} (P.instVars2 0 1) := Iff.rfl

/-- `P(x, y)` is *strongly determined* by `t(x, y)` in `T` when `P` is semi-determined by `t` and
`T` proves `P(x, t(x, y))`. -/
def IsStronglyDeterminedBy (T : Set (L.Equation ℕ)) (P : L.Equation (Fin 2))
    (t : L.Term (Fin 2)) : Prop :=
  IsSemiDeterminedBy T P t ∧
    Ded T ((P.substSnd2 t).instVars2 0 1).1 ((P.substSnd2 t).instVars2 0 1).2
/-- Definitional equality for `IsStronglyDeterminedBy`. -/
theorem isStronglyDeterminedBy_def (T : Set (L.Equation ℕ)) (P : L.Equation (Fin 2))
    (t : L.Term (Fin 2)) :
    IsStronglyDeterminedBy T P t =
      (IsSemiDeterminedBy T P t ∧
        Ded T ((P.substSnd2 t).instVars2 0 1).1 ((P.substSnd2 t).instVars2 0 1).2) := rfl
/-- Unfolding lemma for `IsStronglyDeterminedBy`. -/
@[grind =] theorem isStronglyDeterminedBy_iff {T : Set (L.Equation ℕ)} {P : L.Equation (Fin 2)}
    {t : L.Term (Fin 2)} :
    IsStronglyDeterminedBy T P t ↔
      IsSemiDeterminedBy T P t ∧
        Ded T ((P.substSnd2 t).instVars2 0 1).1 ((P.substSnd2 t).instVars2 0 1).2 := Iff.rfl

/-- Semantic soundness of `IsPReflexive` in any `T`-algebra `M`. -/
theorem IsPReflexive.sound {T : Set (L.Equation ℕ)} {P : L.Equation (Fin 2)}
    (h : IsPReflexive T P) {M : Type w} [L.Structure M] (hM : ModelsTheory T M) (x : M) :
    P.1.realize ![x, x] = P.2.realize ![x, x] := by
  simpa only [Equation.instVars2_fst, Equation.instVars2_snd, Term.realize_relabel,
    comp_vec2] using satisfiesEquation_iff.mp (Ded.sound hM h) (fun _ ↦ x)

/-- Semantic characterization of `IsPReflexive` across all `T`-algebras in universe `u`. -/
theorem isPReflexive_iff_forall_modelsTheory (T : Set (L.Equation ℕ)) (P : L.Equation (Fin 2)) :
    IsPReflexive T P ↔
      ∀ (M : Type u) [L.Structure M], ModelsTheory T M →
        ∀ x : M, P.1.realize ![x, x] = P.2.realize ![x, x] := by
  refine ⟨fun h M _ hM x ↦ h.sound hM x, fun hsem ↦ ?_⟩
  rw [isPReflexive_iff, ded_iff_semConsequence, semConsequence_iff]; intro M _ hM
  rw [satisfiesEquation_iff]; intro r
  simpa only [Equation.instVars2_fst, Equation.instVars2_snd, Term.realize_relabel,
    comp_vec2] using hsem M hM (r 0)

/-- Semantic soundness of `IsPAntisymmetric` in any `T`-algebra `M`. -/
theorem IsPAntisymmetric.sound {T : Set (L.Equation ℕ)} {P : L.Equation (Fin 2)}
    (h : IsPAntisymmetric T P) {M : Type w} [L.Structure M] (hM : ModelsTheory T M) {x y : M}
    (hxy : P.1.realize ![x, y] = P.2.realize ![x, y])
    (hyx : P.1.realize ![y, x] = P.2.realize ![y, x]) : x = y := by
  refine DedQuasi.sound h hM (pairNat x y) ?_
  rintro q (rfl | rfl)
  · simpa only [Equation.instVars2_fst, Equation.instVars2_snd, Term.realize_relabel,
      comp_vec2, pairNat] using hxy
  · simpa only [Equation.instVars2_fst, Equation.instVars2_snd, Term.realize_relabel,
      comp_vec2, pairNat] using hyx

/-- Semantic characterization of `IsPAntisymmetric` across all `T`-algebras in universe `u`. -/
theorem isPAntisymmetric_iff_forall_modelsTheory (T : Set (L.Equation ℕ))
    (P : L.Equation (Fin 2)) :
    IsPAntisymmetric T P ↔
      ∀ (M : Type u) [L.Structure M], ModelsTheory T M →
        ∀ x y : M, P.1.realize ![x, y] = P.2.realize ![x, y] →
          P.1.realize ![y, x] = P.2.realize ![y, x] → x = y := by
  refine ⟨fun h M _ hM _ _ hxy hyx ↦ h.sound hM hxy hyx, fun hsem ↦ ?_⟩
  rw [isPAntisymmetric_iff, dedQuasi_iff_forall_modelsTheory]; intro M _ hM r hr
  have h01 := hr (P.instVars2 0 1) (Or.inl rfl)
  have h10 := hr (P.instVars2 1 0) (Or.inr rfl)
  simp only [Equation.instVars2_fst, Equation.instVars2_snd, Term.realize_relabel,
    comp_vec2] at h01 h10
  exact hsem M hM (r 0) (r 1) h01 h10

/-- Semantic soundness of `IsPTransitive` in any `T`-algebra `M`. -/
theorem IsPTransitive.sound {T : Set (L.Equation ℕ)} {P : L.Equation (Fin 2)}
    (h : IsPTransitive T P) {M : Type w} [L.Structure M] (hM : ModelsTheory T M) {x y z : M}
    (hxy : P.1.realize ![x, y] = P.2.realize ![x, y])
    (hyz : P.1.realize ![y, z] = P.2.realize ![y, z]) :
    P.1.realize ![x, z] = P.2.realize ![x, z] := by
  have h02 := DedQuasi.sound h hM (tripleNat x y z) (by
    rintro q (rfl | rfl)
    · simpa only [Equation.instVars2_fst, Equation.instVars2_snd, Term.realize_relabel,
        comp_vec2, tripleNat] using hxy
    · simpa only [Equation.instVars2_fst, Equation.instVars2_snd, Term.realize_relabel,
        comp_vec2, tripleNat] using hyz)
  simpa only [Equation.instVars2_fst, Equation.instVars2_snd, Term.realize_relabel,
    comp_vec2, tripleNat] using h02

/-- Semantic characterization of `IsPTransitive` across all `T`-algebras in universe `u`. -/
theorem isPTransitive_iff_forall_modelsTheory (T : Set (L.Equation ℕ)) (P : L.Equation (Fin 2)) :
    IsPTransitive T P ↔
      ∀ (M : Type u) [L.Structure M], ModelsTheory T M →
        ∀ x y z : M, P.1.realize ![x, y] = P.2.realize ![x, y] →
          P.1.realize ![y, z] = P.2.realize ![y, z] →
          P.1.realize ![x, z] = P.2.realize ![x, z] := by
  refine ⟨fun h M _ hM _ _ _ hxy hyz ↦ h.sound hM hxy hyz, fun hsem ↦ ?_⟩
  rw [isPTransitive_iff, dedQuasi_iff_forall_modelsTheory]; intro M _ hM r hr
  have h01 := hr (P.instVars2 0 1) (Or.inl rfl)
  have h12 := hr (P.instVars2 1 2) (Or.inr rfl)
  simp only [Equation.instVars2_fst, Equation.instVars2_snd, Term.realize_relabel,
    comp_vec2] at h01 h12 ⊢
  exact hsem M hM (r 0) (r 1) (r 2) h01 h12

/-- Any equational `T`-order `P` induces a genuine `PartialOrder` on every `T`-algebra `M`. -/
@[instance_reducible]
def IsEquationalOrder.partialOrder {T : Set (L.Equation ℕ)} {P : L.Equation (Fin 2)}
    (h : IsEquationalOrder T P) (M : Type w) [L.Structure M] (hM : ModelsTheory T M) :
    PartialOrder M where
  le x y := P.1.realize ![x, y] = P.2.realize ![x, y]
  le_refl x := h.1.sound hM x
  le_trans _ _ _ hxy hyz := h.2.2.sound hM hxy hyz
  le_antisymm _ _ hxy hyx := h.2.1.sound hM hxy hyx

/-- Semantic soundness of `IsSemiDeterminedBy` in any `T`-algebra `M`. -/
theorem IsSemiDeterminedBy.sound {T : Set (L.Equation ℕ)} {P : L.Equation (Fin 2)}
    {t : L.Term (Fin 2)} (h : IsSemiDeterminedBy T P t) {M : Type w} [L.Structure M]
    (hM : ModelsTheory T M) {x y : M} (hxy : P.1.realize ![x, y] = P.2.realize ![x, y]) :
    t.realize ![x, y] = y := by
  have ht := DedQuasi.sound h hM (pairNat x y) (by
    rintro q rfl
    simpa only [Equation.instVars2_fst, Equation.instVars2_snd, Term.realize_relabel,
      comp_vec2, pairNat] using hxy)
  simpa only [Equation.instVars2_fst, Equation.instVars2_snd, Equation.ofBinTerm_fst,
    Equation.ofBinTerm_snd, Term.realize_relabel, comp_vec2, Term.realize_var, Matrix.cons_val_one,
    Matrix.cons_val_zero, pairNat] using ht

/-- Semantic characterization of `IsSemiDeterminedBy` across all `T`-algebras in universe `u`. -/
theorem isSemiDeterminedBy_iff_forall_modelsTheory (T : Set (L.Equation ℕ))
    (P : L.Equation (Fin 2)) (t : L.Term (Fin 2)) :
    IsSemiDeterminedBy T P t ↔
      ∀ (M : Type u) [L.Structure M], ModelsTheory T M →
        ∀ x y : M, P.1.realize ![x, y] = P.2.realize ![x, y] → t.realize ![x, y] = y := by
  refine ⟨fun h M _ hM _ _ hxy ↦ h.sound hM hxy, fun hsem ↦ ?_⟩
  rw [isSemiDeterminedBy_iff, dedQuasi_iff_forall_modelsTheory]; intro M _ hM r hr
  have h01 := hr (P.instVars2 0 1) rfl
  simp only [Equation.instVars2_fst, Equation.instVars2_snd, Equation.ofBinTerm_fst,
    Equation.ofBinTerm_snd, Term.realize_relabel, comp_vec2, Term.realize_var,
    Matrix.cons_val_one, Matrix.cons_val_zero] at h01 ⊢
  exact hsem M hM (r 0) (r 1) h01

/-- The equation `Equation.ofBinTerm t` (`t(x, y) ≈ y`) is semi-determined by `t` in every theory
`T`. -/
@[simp] theorem isSemiDeterminedBy_ofBinTerm (T : Set (L.Equation ℕ)) (t : L.Term (Fin 2)) :
    IsSemiDeterminedBy T (Equation.ofBinTerm t) t :=
  DedQuasi.of_mem rfl

/-- The equation `Equation.ofBinTerm t` (`t(x, y) ≈ y`) is determined by `t` in every theory
`T`. -/
@[simp] theorem isDeterminedBy_ofBinTerm (T : Set (L.Equation ℕ)) (t : L.Term (Fin 2)) :
    IsDeterminedBy T (Equation.ofBinTerm t) t :=
  ⟨isSemiDeterminedBy_ofBinTerm T t, DedQuasi.of_mem rfl⟩

/-- Semantic equivalence in any `T`-algebra `M` when `P` is determined by `t`. -/
theorem IsDeterminedBy.sound_iff {T : Set (L.Equation ℕ)} {P : L.Equation (Fin 2)}
    {t : L.Term (Fin 2)} (h : IsDeterminedBy T P t) {M : Type w} [L.Structure M]
    (hM : ModelsTheory T M) (x y : M) :
    P.1.realize ![x, y] = P.2.realize ![x, y] ↔ t.realize ![x, y] = y := by
  refine ⟨h.1.sound hM, fun hty ↦ ?_⟩
  have hP := DedQuasi.sound h.2 hM (pairNat x y) (by
    rintro q rfl
    simpa only [Equation.instVars2_fst, Equation.instVars2_snd, Equation.ofBinTerm_fst,
      Equation.ofBinTerm_snd, Term.realize_relabel, comp_vec2, Term.realize_var,
      Matrix.cons_val_one, Matrix.cons_val_zero, pairNat] using hty)
  simpa only [Equation.instVars2_fst, Equation.instVars2_snd, Term.realize_relabel, comp_vec2,
    pairNat] using hP

/-- Semantic soundness of the second clause `P(x, t(x, y))` of `IsStronglyDeterminedBy`. -/
theorem IsStronglyDeterminedBy.sound_substSnd2 {T : Set (L.Equation ℕ)} {P : L.Equation (Fin 2)}
    {t : L.Term (Fin 2)} (h : IsStronglyDeterminedBy T P t) {M : Type w} [L.Structure M]
    (hM : ModelsTheory T M) (x y : M) :
    P.1.realize ![x, (t.realize ![x, y])] = P.2.realize ![x, (t.realize ![x, y])] := by
  have hv := satisfiesEquation_iff.mp (Ded.sound hM h.2) (pairNat x y)
  simp only [Equation.instVars2_fst, Equation.instVars2_snd, Equation.substSnd2_fst,
    Equation.substSnd2_snd, Term.realize_relabel, comp_vec2, pairNat] at hv
  rwa [realize_subst_snd, realize_subst_snd] at hv

/-- Every equation strongly determined by `t` in `T` is determined by `t` in `T`. -/
theorem IsStronglyDeterminedBy.isDeterminedBy {T : Set (L.Equation ℕ)} {P : L.Equation (Fin 2)}
    {t : L.Term (Fin 2)} (h : IsStronglyDeterminedBy T P t) : IsDeterminedBy T P t := by
  refine ⟨h.1, ?_⟩
  rw [dedQuasi_iff_forall_modelsTheory]; intro M _ hM r hr
  have ht := hr ((Equation.ofBinTerm t).instVars2 0 1) rfl
  simp only [Equation.instVars2_fst, Equation.instVars2_snd, Equation.ofBinTerm_fst,
    Equation.ofBinTerm_snd, Term.realize_relabel, comp_vec2, Term.realize_var,
    Matrix.cons_val_one, Matrix.cons_val_zero] at ht
  have hPt := h.sound_substSnd2 hM (r 0) (r 1)
  rw [ht] at hPt
  simpa only [Equation.instVars2_fst, Equation.instVars2_snd, Term.realize_relabel,
    comp_vec2] using hPt

/-- If `P` is semi-determined by `t` in `T`, then `T ⊢ E(x, t(x, y))` implies
`T ⊢ P(x, y) ⇒ E(x, y)`. -/
theorem dedQuasi_of_ded_substSnd2 {T : Set (L.Equation ℕ)} {P : L.Equation (Fin 2)}
    {t : L.Term (Fin 2)} (hsemi : IsSemiDeterminedBy T P t) (E : L.Equation (Fin 2))
    (hE : Ded T ((E.substSnd2 t).instVars2 0 1).1 ((E.substSnd2 t).instVars2 0 1).2) :
    DedQuasi T {P.instVars2 0 1} (E.instVars2 0 1) := by
  rw [dedQuasi_iff_forall_modelsTheory]; intro M _ hM r hr
  have hP := hr (P.instVars2 0 1) rfl
  simp only [Equation.instVars2_fst, Equation.instVars2_snd, Term.realize_relabel,
    comp_vec2] at hP ⊢
  have ht : t.realize ![r 0, r 1] = r 1 := hsemi.sound hM hP
  have hEr := satisfiesEquation_iff.mp (Ded.sound hM hE) r
  simpa only [Equation.instVars2_fst, Equation.instVars2_snd, Equation.substSnd2_fst,
    Equation.substSnd2_snd, Term.realize_relabel, comp_vec2, realize_subst_snd, ht] using hEr

/-- When `P` is strongly determined by `t` in `T`, `T ⊢ E(x, t(x, y))` is equivalent to
`T ⊢ P(x, y) ⇒ E(x, y)` for every binary equation `E(x, y)`. -/
theorem ded_substSnd2_iff_dedQuasi_of_isStronglyDeterminedBy {T : Set (L.Equation ℕ)}
    {P : L.Equation (Fin 2)} {t : L.Term (Fin 2)} (hstrong : IsStronglyDeterminedBy T P t)
    (E : L.Equation (Fin 2)) :
    Ded T ((E.substSnd2 t).instVars2 0 1).1 ((E.substSnd2 t).instVars2 0 1).2 ↔
      DedQuasi T {P.instVars2 0 1} (E.instVars2 0 1) := by
  refine ⟨dedQuasi_of_ded_substSnd2 hstrong.1 E, fun hq ↦ ?_⟩
  rw [ded_iff_semConsequence, semConsequence_iff]; intro M _ hM
  rw [satisfiesEquation_iff]; intro v
  let r : ℕ → M := pairNat (v 0) (t.realize ![v 0, v 1])
  have hEr := DedQuasi.sound hq hM r (by
    rintro q rfl
    simpa only [Equation.instVars2_fst, Equation.instVars2_snd, Term.realize_relabel,
      comp_vec2, r, pairNat] using hstrong.sound_substSnd2 hM (v 0) (v 1))
  simp only [Equation.instVars2_fst, Equation.instVars2_snd, Term.realize_relabel, comp_vec2, r,
    pairNat] at hEr
  simpa only [Equation.instVars2_fst, Equation.instVars2_snd, Equation.substSnd2_fst,
    Equation.substSnd2_snd, Term.realize_relabel, comp_vec2, realize_subst_snd] using hEr

/-- When `P` is determined by `t` in `T`, `P` is reflexive in `T` if and only if
`T ⊢ t(x, x) ≈ x`. -/
theorem isPReflexive_iff_ded_diag_of_isDeterminedBy {T : Set (L.Equation ℕ)}
    {P : L.Equation (Fin 2)} {t : L.Term (Fin 2)} (hdet : IsDeterminedBy T P t) :
    IsPReflexive T P ↔ Ded T (t.relabel ![0, 0]) (Term.var 0) := by
  rw [isPReflexive_iff_forall_modelsTheory,
    ded_iff_semConsequence T (t.relabel ![0, 0], Term.var 0), semConsequence_iff]
  refine ⟨fun hrefl M _ hM ↦ ?_, fun hdiag M _ hM x ↦ ?_⟩
  · rw [satisfiesEquation_iff]; intro v
    simpa only [Term.realize_relabel, comp_vec2, Term.realize_var] using
      (hdet.sound_iff hM (v 0) (v 0)).mp (hrefl M hM (v 0))
  · have hv := satisfiesEquation_iff.mp (hdiag M hM) (fun _ ↦ x)
    simp only [Term.realize_relabel, comp_vec2, Term.realize_var] at hv
    exact (hdet.sound_iff hM x x).mpr hv

/-- If `P` is semi-determined by `t` in `T` and `T` proves the Cornish equation
`v(x, y) ≈ v(y, x)`, then `P` is anti-symmetric in `T`. -/
theorem isPAntisymmetric_of_ded_binV_comm {T : Set (L.Equation ℕ)} {P : L.Equation (Fin 2)}
    {t : L.Term (Fin 2)} (hsemi : IsSemiDeterminedBy T P t)
    (hcomm : Ded T ((Term.binV t).relabel ![0, 1]) ((Term.binV t).relabel ![1, 0])) :
    IsPAntisymmetric T P := by
  rw [isPAntisymmetric_iff_forall_modelsTheory]; intro M _ hM a b hab hba
  have htab : t.realize ![a, b] = b := hsemi.sound hM hab
  have htba : t.realize ![b, a] = a := hsemi.sound hM hba
  have hv := satisfiesEquation_iff.mp (Ded.sound hM hcomm) (pairNat a b)
  simpa only [Term.realize_relabel, comp_vec2, pairNat, Term.realize_binV, htab, htba] using hv

/-- If `P` is semi-determined by `t` in `T` and `T` proves `v(x, y) ≈ t(v(x, y), y)`, then `P` is
anti-symmetric in `T`. -/
theorem isPAntisymmetric_of_ded_binV_absorb {T : Set (L.Equation ℕ)} {P : L.Equation (Fin 2)}
    {t : L.Term (Fin 2)} (hsemi : IsSemiDeterminedBy T P t)
    (habsorb : Ded T ((Term.binV t).relabel ![0, 1])
      ((t.subst ![Term.binV t, Term.var 1]).relabel ![0, 1])) :
    IsPAntisymmetric T P := by
  rw [isPAntisymmetric_iff_forall_modelsTheory]; intro M _ hM a b hab hba
  have htab : t.realize ![a, b] = b := hsemi.sound hM hab
  have htba : t.realize ![b, a] = a := hsemi.sound hM hba
  have hv := satisfiesEquation_iff.mp (Ded.sound hM habsorb) (pairNat a b)
  simp only [Term.realize_relabel, comp_vec2, pairNat, Term.realize_subst] at hv
  have hsubst : (fun k : Fin 2 ↦ (![Term.binV t, Term.var 1] k).realize ![a, b]) = ![a, b] := by
    funext k; fin_cases k
    · change (Term.binV t).realize ![a, b] = a
      simp only [Term.realize_binV, htab, htba]
    · rfl
  rwa [hsubst, Term.realize_binV, htab, htba] at hv

/-- If `P` is semi-determined by `t` in `T` and `T` proves either `v(x, y) ≈ v(y, x)` or
`v(x, y) ≈ t(v(x, y), y)`, then `P` is anti-symmetric in `T`. -/
theorem isPAntisymmetric_of_ded_binV {T : Set (L.Equation ℕ)} {P : L.Equation (Fin 2)}
    {t : L.Term (Fin 2)} (hsemi : IsSemiDeterminedBy T P t)
    (h : Ded T ((Term.binV t).relabel ![0, 1]) ((Term.binV t).relabel ![1, 0]) ∨
      Ded T ((Term.binV t).relabel ![0, 1])
        ((t.subst ![Term.binV t, Term.var 1]).relabel ![0, 1])) :
    IsPAntisymmetric T P :=
  h.elim (isPAntisymmetric_of_ded_binV_comm hsemi) (isPAntisymmetric_of_ded_binV_absorb hsemi)

private theorem realize_subst_binAssoc2 {M : Type w} [L.Structure M] (s t : L.Term (Fin 2))
    (r : ℕ → M) :
    (s.subst ![Term.var 0, ((Term.binAssoc2 t).relabel ![0, 1, 2])]).realize r =
      s.realize ![r 0, (t.realize ![(t.realize ![r 0, r 1]), r 2])] := by
  rw [Term.realize_subst]; congr 1; funext k; fin_cases k
  · rfl
  · change ((Term.binAssoc2 t).relabel ![0, 1, 2]).realize r =
        t.realize ![(t.realize ![r 0, r 1]), r 2]
    simp only [Term.realize_relabel, comp_vec3, Term.realize_binAssoc2]

/-- If `P` is semi-determined by `t` in `T` and `T` proves `P(x, t(t(x, y), z))`, then `P` is
transitive in `T`. -/
theorem isPTransitive_of_ded_binAssoc2 {T : Set (L.Equation ℕ)} {P : L.Equation (Fin 2)}
    {t : L.Term (Fin 2)} (hsemi : IsSemiDeterminedBy T P t)
    (hded : Ded T (P.1.subst ![Term.var 0, ((Term.binAssoc2 t).relabel ![0, 1, 2])])
      (P.2.subst ![Term.var 0, ((Term.binAssoc2 t).relabel ![0, 1, 2])])) :
    IsPTransitive T P := by
  rw [isPTransitive_iff_forall_modelsTheory]; intro M _ hM a b c hab hbc
  have htab : t.realize ![a, b] = b := hsemi.sound hM hab
  have htbc : t.realize ![b, c] = c := hsemi.sound hM hbc
  have hv := satisfiesEquation_iff.mp (Ded.sound hM hded) (tripleNat a b c)
  rw [realize_subst_binAssoc2, realize_subst_binAssoc2] at hv
  simpa only [tripleNat, htab, htbc] using hv

/-- When `P` is strongly determined by `t` in `T`, `P` is transitive in `T` if and only if `T`
proves `P(x, t(t(x, y), z))`. -/
theorem isPTransitive_iff_ded_binAssoc2_of_isStronglyDeterminedBy {T : Set (L.Equation ℕ)}
    {P : L.Equation (Fin 2)} {t : L.Term (Fin 2)} (hstrong : IsStronglyDeterminedBy T P t) :
    IsPTransitive T P ↔
      Ded T (P.1.subst ![Term.var 0, ((Term.binAssoc2 t).relabel ![0, 1, 2])])
        (P.2.subst ![Term.var 0, ((Term.binAssoc2 t).relabel ![0, 1, 2])]) := by
  refine ⟨fun htrans ↦ ?_, isPTransitive_of_ded_binAssoc2 hstrong.1⟩
  rw [ded_iff_semConsequence T (_, _), semConsequence_iff]; intro M _ hM
  rw [satisfiesEquation_iff]; intro r
  rw [realize_subst_binAssoc2, realize_subst_binAssoc2]
  exact htrans.sound hM (hstrong.sound_substSnd2 hM (r 0) (r 1))
    (hstrong.sound_substSnd2 hM (t.realize ![r 0, r 1]) (r 2))

/-- The three-axiom equational `t`-order theory consisting of `t(x, x) ≈ x`,
`v(x, y) ≈ t(v(x, y), y)`, and `t(x, t(t(x, y), z)) ≈ t(t(x, y), z)`. -/
def tOrderTheory (t : L.Term (Fin 2)) : Set (L.Equation ℕ) :=
  {(t.relabel ![0, 0], Term.var 0),
   ((Term.binV t).relabel ![0, 1], (t.subst ![Term.binV t, Term.var 1]).relabel ![0, 1]),
   (t.subst ![Term.var 0, ((Term.binAssoc2 t).relabel ![0, 1, 2])],
    (Term.binAssoc2 t).relabel ![0, 1, 2])}
/-- Definitional equality for `tOrderTheory`. -/
theorem tOrderTheory_def (t : L.Term (Fin 2)) :
    tOrderTheory t =
      {(t.relabel ![0, 0], Term.var 0),
       ((Term.binV t).relabel ![0, 1], (t.subst ![Term.binV t, Term.var 1]).relabel ![0, 1]),
       (t.subst ![Term.var 0, ((Term.binAssoc2 t).relabel ![0, 1, 2])],
        (Term.binAssoc2 t).relabel ![0, 1, 2])} := rfl

/-- For any binary term `t(x, y)` and any equational theory `T` proving `t(x, x) ≈ x`,
`v(x, y) ≈ t(v(x, y), y)`, and `t(x, t(t(x, y), z)) ≈ t(t(x, y), z)`, the equation
`t(x, y) ≈ y` (`Equation.ofBinTerm t`) defines an equational `T`-order. -/
theorem isEquationalOrder_of_tTheory {T : Set (L.Equation ℕ)} (t : L.Term (Fin 2))
    (hrefl : Ded T (t.relabel ![0, 0]) (Term.var 0))
    (hanti : Ded T ((Term.binV t).relabel ![0, 1])
      ((t.subst ![Term.binV t, Term.var 1]).relabel ![0, 1]))
    (htrans : Ded T (t.subst ![Term.var 0, ((Term.binAssoc2 t).relabel ![0, 1, 2])])
      ((Term.binAssoc2 t).relabel ![0, 1, 2])) :
    IsEquationalOrder T (Equation.ofBinTerm t) :=
  ⟨(isPReflexive_iff_ded_diag_of_isDeterminedBy (isDeterminedBy_ofBinTerm T t)).mpr hrefl,
   isPAntisymmetric_of_ded_binV_absorb (isSemiDeterminedBy_ofBinTerm T t) hanti,
   isPTransitive_of_ded_binAssoc2 (isSemiDeterminedBy_ofBinTerm T t) htrans⟩

/-- Over the three-axiom theory `tOrderTheory t`, `t(x, y) ≈ y` defines an equational order. -/
theorem isEquationalOrder_tOrderTheory (t : L.Term (Fin 2)) :
    IsEquationalOrder (tOrderTheory t) (Equation.ofBinTerm t) :=
  isEquationalOrder_of_tTheory t
    (Ded.ext (Or.inl rfl))
    (Ded.ext (Or.inr (Or.inl rfl)))
    (Ded.ext (Or.inr (Or.inr rfl)))

/-- Over `tOrderTheory t`, the equation `t(x, y) ≈ y` is strongly determined by `t` (left
absorption `t(x, t(x, y)) ≈ t(x, y)` follows by substituting `y := x, z := y` into
`t`-transitivity and applying `t`-reflexivity). -/
theorem isStronglyDeterminedBy_tOrderTheory (t : L.Term (Fin 2)) :
    IsStronglyDeterminedBy (tOrderTheory t) (Equation.ofBinTerm t) t := by
  refine ⟨isSemiDeterminedBy_ofBinTerm (tOrderTheory t) t, ?_⟩
  rw [ded_iff_semConsequence, semConsequence_iff]; intro M _ hM
  rw [satisfiesEquation_iff]; intro r
  have hrefl := satisfiesEquation_iff.mp (modelsTheory_iff.mp hM _ (Or.inl rfl)) (fun _ ↦ r 0)
  simp only [Term.realize_relabel, comp_vec2, Term.realize_var] at hrefl
  have htrans := satisfiesEquation_iff.mp (modelsTheory_iff.mp hM _ (Or.inr (Or.inr rfl)))
    (tripleNat (r 0) (r 0) (r 1))
  rw [realize_subst_binAssoc2] at htrans
  simp only [Term.realize_relabel, comp_vec3, Term.realize_binAssoc2, tripleNat, hrefl] at htrans
  simpa only [Equation.instVars2_fst, Equation.instVars2_snd, Equation.substSnd2_fst,
    Equation.substSnd2_snd, Equation.ofBinTerm_fst, Equation.ofBinTerm_snd, Term.realize_relabel,
    comp_vec2, realize_subst_snd, Term.realize_var, Matrix.cons_val_one,
    Matrix.cons_val_zero] using htrans

/-- Whenever a binary term `t : L.Term (Fin 2)` contains both variables `0` and `1`, its
three-axiom equational order theory `tOrderTheory t` is balanced. -/
theorem isBalancedTheory_tOrderTheory_of_mem_varFinset {t : L.Term (Fin 2)}
    (h0 : (0 : Fin 2) ∈ t.varFinset) (h1 : (1 : Fin 2) ∈ t.varFinset) :
    IsBalancedTheory (tOrderTheory t) := by
  have ht_vars : t.varFinset = ({0, 1} : Finset (Fin 2)) := by
    ext k; fin_cases k <;> simp [h0, h1]
  have hbinV_vars : (Term.binV t).varFinset = ({0, 1} : Finset (Fin 2)) := by
    rw [Term.binV_def, Term.varFinset_subst, ht_vars]
    ext k; fin_cases k <;> simp [ht_vars]
  have hbinAssoc_vars : (Term.binAssoc2 t).varFinset = ({0, 1, 2} : Finset (Fin 3)) := by
    rw [Term.binAssoc2_def, Term.varFinset_subst, ht_vars]
    ext k; fin_cases k <;> simp [ht_vars]
  rw [tOrderTheory_def]
  rintro e (rfl | rfl | rfl)
  · rw [Equation.isBalanced_iff, Term.varFinset_relabel, ht_vars]
    ext m; simp
  · rw [Equation.isBalanced_iff, Term.varFinset_relabel, Term.varFinset_relabel,
      Term.varFinset_subst, ht_vars, hbinV_vars]
    ext m; simp [hbinV_vars]
  · rw [Equation.isBalanced_iff, Term.varFinset_subst, Term.varFinset_relabel, ht_vars,
      hbinAssoc_vars]
    ext m; simp [hbinAssoc_vars]

end EquationalOrders

/-! ### 6. Domain-Authentic Non-Vacuity & Separation Benchmarks -/

section Benchmarks

/-- Signature with a single binary operation symbol `⋆`, constructed via `Language.ofSignature`. -/
def binOpLang : Language.{0, 0} := ofSignature Unit (fun _ ↦ 2)
/-- Definitional equality for `binOpLang`. -/
theorem binOpLang_def : binOpLang = ofSignature Unit (fun _ ↦ 2) := rfl

/-- Fundamental binary operation term `x ⋆ y` over `binOpLang`. -/
def binOpTerm : binOpLang.Term (Fin 2) :=
  Term.func (⟨(), rfl⟩ : binOpLang.Functions 2) ![Term.var 0, Term.var 1]
/-- Definitional equality for `binOpTerm`. -/
theorem binOpTerm_def :
    binOpTerm = Term.func (⟨(), rfl⟩ : binOpLang.Functions 2) ![Term.var 0, Term.var 1] := rfl

/-- `binOpLang`-structure on `ℕ` interpreting the binary operation symbol as `max`. -/
@[instance_reducible]
def natMaxStructure : binOpLang.Structure ℕ where
  funMap f v := max (v (Fin.cast f.2 0)) (v (Fin.cast f.2 1))
  RelMap _ _ := False
/-- Definitional equality for `natMaxStructure`. -/
theorem natMaxStructure_def :
    natMaxStructure =
      { funMap := fun {_} f v ↦ max (v (Fin.cast f.2 0)) (v (Fin.cast f.2 1))
        RelMap := fun _ _ ↦ False } := rfl

/-- The `t`-order theory of `x ⋆ y` is a balanced theory. -/
theorem isBalancedTheory_tOrderTheory_binOpTerm :
    IsBalancedTheory (tOrderTheory binOpTerm) := by
  apply isBalancedTheory_tOrderTheory_of_mem_varFinset
  · simp [binOpTerm_def]
  · simp [binOpTerm_def]

/-- Over `tOrderTheory binOpTerm`, the equation `x ⋆ y ≈ y` defines an equational order. -/
theorem isEquationalOrder_tOrderTheory_binOpTerm :
    IsEquationalOrder (tOrderTheory binOpTerm) (Equation.ofBinTerm binOpTerm) :=
  isEquationalOrder_tOrderTheory binOpTerm

/-- `(ℕ, max)` models `tOrderTheory binOpTerm`, witnessing an infinite non-discrete model whose
induced equational order satisfies `0 ≤ 1` and `¬ (1 ≤ 0)`. -/
theorem modelsTheory_tOrderTheory_natMax :
    let _ : binOpLang.Structure ℕ := natMaxStructure
    ModelsTheory (tOrderTheory binOpTerm) ℕ ∧
      (Equation.ofBinTerm binOpTerm).1.realize ![0, 1] =
        (Equation.ofBinTerm binOpTerm).2.realize ![0, 1] ∧
      (Equation.ofBinTerm binOpTerm).1.realize ![1, 0] ≠
        (Equation.ofBinTerm binOpTerm).2.realize ![1, 0] := by
  let _ : binOpLang.Structure ℕ := natMaxStructure
  have heval : ∀ a b : ℕ, binOpTerm.realize ![a, b] = max a b := fun _ _ ↦ rfl
  refine ⟨modelsTheory_iff.mpr ?_, by simp [heval], by simp [heval]⟩
  rw [tOrderTheory_def]
  rintro e (rfl | rfl | rfl)
  · rw [satisfiesEquation_iff]; intro v
    simp only [Term.realize_relabel, comp_vec2, Term.realize_var, heval, max_self]
  · rw [satisfiesEquation_iff]; intro v
    simp only [Term.realize_relabel, comp_vec2, Term.realize_subst, Term.realize_binV, heval]
    have hpair : (fun i : Fin 2 ↦
        (![Term.binV binOpTerm, Term.var 1] i).realize ![v 0, v 1]) =
        ![max (max (v 0) (v 1)) (v 0), v 1] := by
      funext i; fin_cases i
      · change (Term.binV binOpTerm).realize ![v 0, v 1] = max (max (v 0) (v 1)) (v 0)
        simp only [Term.realize_binV, heval]
      · rfl
    rw [hpair, heval]; omega
  · rw [satisfiesEquation_iff]; intro v
    rw [realize_subst_binAssoc2]
    simp only [Term.realize_relabel, comp_vec3, Term.realize_binAssoc2, heval]; omega

/-- Non-collapse of `tOrderTheory binOpTerm`: `x_0 ≈ x_1` is not balanced and hence not deducible
from `tOrderTheory binOpTerm`. -/
theorem not_ded_tOrderTheory_var_eq :
    ¬ Ded (tOrderTheory binOpTerm) (Term.var 0) (Term.var 1) := by
  intro h
  have hbal := isBalancedTheory_tOrderTheory_binOpTerm.isBalanced_of_ded h
  rw [Equation.isBalanced_iff] at hbal
  revert hbal; decide

/-- Non-tautology witness: over the empty theory `∅`, `x ⋆ y ≈ y` is not an equational order. -/
theorem not_isEquationalOrder_empty_binOpTerm :
    ¬ IsEquationalOrder (∅ : Set (binOpLang.Equation ℕ)) (Equation.ofBinTerm binOpTerm) := by
  intro h
  let addS : binOpLang.Structure ℕ :=
    { funMap := fun {_} f v ↦ v (Fin.cast f.2 0) + v (Fin.cast f.2 1)
      RelMap := fun _ _ ↦ False }
  have hrefl := @IsPReflexive.sound binOpLang _ _ h.1 ℕ addS (@ModelsTheory.empty _ ℕ addS) 1
  change (1 : ℕ) + 1 = 1 at hrefl
  omega

end Benchmarks

end FirstOrder.Language
