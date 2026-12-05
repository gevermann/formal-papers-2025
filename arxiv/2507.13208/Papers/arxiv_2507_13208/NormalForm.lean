module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Besik Dundua, Temur Kutsia, "Higher-Order
   Pattern Unification Modulo Similarity Relations", arXiv:2507.13208 (v1),
   https://arxiv.org/abs/2507.13208. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13208.Term
public import Mathlib.Tactic

/-!
# Beta-Eta Reduction, Eta-Long Beta-Normal Forms, and Higher-Order Patterns

This module formalizes $\beta$-reduction, $\eta$-expansion, canonical $\eta$-long
$\beta$-normal forms (`NormalTerm`), normalization by evaluation (`etaLongBetaNorm`) with Kripke
logical-relations soundness, rigid vs. flexible terms, and higher-order patterns (both in
$\eta$-long $\beta$-normal form and in Nipkow's unexpanded-variable-argument representation
`NipkowTerm`).

## Main declarations

- `BetaStep`, `BetaRed`, `EtaStep`: single-step and reflexive-transitive $\beta$-reduction and
  $\eta$-expansion on simply-typed $\lambda$-terms.
- `HeadAtom`, `IsRigid`, `IsFlexible`: head symbols (constants, bound variables, free variables)
  and rigid vs. flexible classification.
- `NormalTerm`, `NormalTerm.toTerm`, `NormalTerm.WellTyped`, `IsEtaLongBetaNormal`: canonical
  $\eta$-long $\beta$-normal form syntax $\lambda x_1 \dots x_n.\, h(t_1, \dots, t_m)$ of basic
  target type, embedding into `Term`, and inductive well-formedness.
- `Sem`, `reflect`, `reify`, `eval`, `etaLongBetaNorm`: normalization by evaluation computing
  the $\eta$-long $\beta$-normal form $t\updownarrow_\beta^\eta$ of every well-typed term,
  together with typing soundness, idempotence, and substitution commutation on rigid/$\lambda$
  constructors.
- `IsPatternNormal`, `IsHigherOrderPattern`, `NipkowTerm`, `NipkowTerm.IsPattern`,
  `NipkowTerm.WellTyped`: higher-order patterns on $\eta$-long $\beta$-normal forms and Nipkow's
  representation.

## Source correspondence

Corresponds to `TR-DK-Fuzzy-hopu.tex` (`arXiv:2507.13208v1`):

- Section 2 (`\label{sect:prelim}`, Term Language & Definition of Higher-order patterns):
  `BetaStep`, `EtaStep`, `HeadAtom`, `IsRigid`, `IsFlexible`, `NormalTerm`, `IsEtaLongBetaNormal`,
  `etaLongBetaNorm`, `IsHigherOrderPattern`, `NipkowTerm`.

## Formalization Notes

None in this module.
-/

universe u v w

@[expose] public section

namespace Papers.arxiv_2507_13208

open SimpleType Term

section BetaEta

variable {B F V : Type*}

/-- Shift bound variables at index `≥ cutoff` up by `1` (used for $\eta$-expansion). -/
def shiftBVar (cutoff : ℕ) : Term B F V → Term B F V
  | .bvar i => if cutoff ≤ i then .bvar (i + 1) else .bvar i
  | .fvar X => .fvar X
  | .const c => .const c
  | .lam τ body => .lam τ (shiftBVar (cutoff + 1) body)
  | .app t₁ t₂ => .app (shiftBVar cutoff t₁) (shiftBVar cutoff t₂)

/-- Single-step $\beta$-reduction `t →_β t'`. -/
inductive BetaStep : Term B F V → Term B F V → Prop
  | beta (τ : SimpleType B) (body u : Term B F V) :
      BetaStep (.app (.lam τ body) u) (openBVar 0 u body)
  | lam {τ : SimpleType B} {body body' : Term B F V} (h : BetaStep body body') :
      BetaStep (.lam τ body) (.lam τ body')
  | appLeft {t₁ t₁' t₂ : Term B F V} (h : BetaStep t₁ t₁') :
      BetaStep (.app t₁ t₂) (.app t₁' t₂)
  | appRight {t₁ t₂ t₂' : Term B F V} (h : BetaStep t₂ t₂') :
      BetaStep (.app t₁ t₂) (.app t₁ t₂')

/-- Reflexive-transitive closure `t ↠_β t'` of single-step $\beta$-reduction. -/
abbrev BetaRed : Term B F V → Term B F V → Prop := Relation.ReflTransGen BetaStep

/-- Single-step $\eta$-expansion `t →_η t'` at function type `τ₁ ⟹ τ₂`. -/
inductive EtaStep (sig : Signature B F V) :
    List (SimpleType B) → Term B F V → Term B F V → Prop
  | eta {Γ : List (SimpleType B)} {t : Term B F V} {τ₁ τ₂ : SimpleType B}
      (ht : HasType sig Γ t (τ₁ ⟹ τ₂)) :
      EtaStep sig Γ t (.lam τ₁ (.app (shiftBVar 0 t) (.bvar 0)))
  | lam {Γ : List (SimpleType B)} {τ₁ : SimpleType B} {body body' : Term B F V}
      (h : EtaStep sig (τ₁ :: Γ) body body') :
      EtaStep sig Γ (.lam τ₁ body) (.lam τ₁ body')
  | appLeft {Γ : List (SimpleType B)} {t₁ t₁' t₂ : Term B F V}
      (h : EtaStep sig Γ t₁ t₁') :
      EtaStep sig Γ (.app t₁ t₂) (.app t₁' t₂)
  | appRight {Γ : List (SimpleType B)} {t₁ t₂ t₂' : Term B F V}
      (h : EtaStep sig Γ t₂ t₂') :
      EtaStep sig Γ (.app t₁ t₂) (.app t₁ t₂')

end BetaEta

/-! ### Canonical Eta-Long Beta-Normal Forms (`NormalTerm`) -/

section NormalTerms

variable {B F V : Type*}

/-- A head atom `h` is either a bound variable `bvar i`, a free variable `fvar X`, or a constant
`const c`. -/
inductive HeadAtom (F V : Type*) : Type _
  | bvar : ℕ → HeadAtom F V
  | fvar : V → HeadAtom F V
  | const : F → HeadAtom F V
  deriving DecidableEq, Repr

/-- Convert a head atom to a `Term`. -/
def HeadAtom.toTerm : HeadAtom F V → Term B F V
  | .bvar i => .bvar i
  | .fvar X => .fvar X
  | .const c => .const c

@[simp]
lemma HeadAtom.toTerm_bvar (i : ℕ) :
    (HeadAtom.bvar i : HeadAtom F V).toTerm = (Term.bvar i : Term B F V) := rfl

@[simp]
lemma HeadAtom.toTerm_fvar (X : V) :
    (HeadAtom.fvar X : HeadAtom F V).toTerm = (Term.fvar X : Term B F V) := rfl

@[simp]
lemma HeadAtom.toTerm_const (c : F) :
    (HeadAtom.const c : HeadAtom F V).toTerm = (Term.const c : Term B F V) := rfl

/-- Assigned type of a head atom in context `Γ` and signature `sig`. -/
def HeadAtom.hasType (sig : Signature B F V) (Γ : List (SimpleType B)) :
    HeadAtom F V → SimpleType B → Prop
  | .bvar i, τ => Γ[i]? = some τ
  | .fvar X, τ => sig.varType X = τ
  | .const c, τ => sig.constType c = τ

@[simp]
lemma HeadAtom.hasType_bvar (sig : Signature B F V) (Γ : List (SimpleType B))
    (i : ℕ) (τ : SimpleType B) :
    (HeadAtom.bvar i : HeadAtom F V).hasType sig Γ τ ↔ Γ[i]? = some τ := Iff.rfl

@[simp]
lemma HeadAtom.hasType_fvar (sig : Signature B F V) (Γ : List (SimpleType B))
    (X : V) (τ : SimpleType B) :
    (HeadAtom.fvar X : HeadAtom F V).hasType sig Γ τ ↔ sig.varType X = τ := Iff.rfl

@[simp]
lemma HeadAtom.hasType_const (sig : Signature B F V) (Γ : List (SimpleType B))
    (c : F) (τ : SimpleType B) :
    (HeadAtom.const c : HeadAtom F V).hasType sig Γ τ ↔ sig.constType c = τ := Iff.rfl

/-- Convert a well-typed head atom to a `HasType` derivation. -/
lemma HeadAtom.hasType_toTerm {sig : Signature B F V} {Γ : List (SimpleType B)}
    {h : HeadAtom F V} {τ : SimpleType B} (hh : h.hasType sig Γ τ) :
    HasType sig Γ h.toTerm τ := by
  cases h with
  | bvar i => exact HasType.bvar hh
  | fvar X => exact hh ▸ HasType.fvar
  | const c => exact hh ▸ HasType.const

/-- Free variables of a head atom. -/
def HeadAtom.fv : HeadAtom F V → Finset V
  | .bvar _ => ∅
  | .fvar X => {X}
  | .const _ => ∅

/-- A head symbol is rigid if it is a constant or a bound variable. -/
def IsRigid : HeadAtom F V → Prop
  | .const _ => True
  | .bvar _ => True
  | .fvar _ => False

/-- A head symbol is flexible if it is a free variable. -/
def IsFlexible : HeadAtom F V → Prop
  | .fvar _ => True
  | .const _ => False
  | .bvar _ => False

/-- Rigid and flexible head classifications are complementary. -/
lemma isRigid_iff_not_isFlexible (h : HeadAtom F V) : IsRigid h ↔ ¬ IsFlexible h := by
  cases h <;> simp [IsRigid, IsFlexible]

/-- Canonical syntax tree of $\eta$-long $\beta$-normal forms:
`lam τ body` or `neutral h args` representing $\lambda x_1 \dots x_n.\, h(t_1, \dots, t_m)$. -/
inductive NormalTerm (B F V : Type*) : Type _
  | lam : SimpleType B → NormalTerm B F V → NormalTerm B F V
  | neutral : HeadAtom F V → List (NormalTerm B F V) → NormalTerm B F V
  deriving Repr

/-- Embed a `NormalTerm` back into `Term`. -/
def NormalTerm.toTerm : NormalTerm B F V → Term B F V
  | .lam τ body => Term.lam τ body.toTerm
  | .neutral h args => h.toTerm.apps (args.map NormalTerm.toTerm)

@[simp]
lemma NormalTerm.toTerm_lam (τ : SimpleType B) (body : NormalTerm B F V) :
    (NormalTerm.lam τ body).toTerm = Term.lam τ body.toTerm := by
  simp [NormalTerm.toTerm]

@[simp]
lemma NormalTerm.toTerm_neutral (h : HeadAtom F V) (args : List (NormalTerm B F V)) :
    (NormalTerm.neutral h args).toTerm = h.toTerm.apps (args.map NormalTerm.toTerm) := by
  simp [NormalTerm.toTerm]

/-- Structural size of a `NormalTerm` (agreeing with `toTerm.size`). -/
def NormalTerm.size : NormalTerm B F V → ℕ
  | .lam _ body => 1 + body.size
  | .neutral _ args => 1 + (args.map NormalTerm.size).sum

@[simp]
lemma NormalTerm.size_lam (τ : SimpleType B) (body : NormalTerm B F V) :
    (NormalTerm.lam τ body).size = 1 + body.size := by
  rw [NormalTerm.size]

@[simp]
lemma NormalTerm.size_neutral (h : HeadAtom F V) (args : List (NormalTerm B F V)) :
    (NormalTerm.neutral h args).size = 1 + (args.map NormalTerm.size).sum := by
  rw [NormalTerm.size]

/-- Every `NormalTerm` has positive structural size. -/
@[simp]
lemma NormalTerm.size_pos : (t : NormalTerm B F V) → 0 < t.size
  | .lam _ _ => by simp
  | .neutral _ _ => by simp

/-- `NormalTerm.size` equals the `Term.size` of its embedded `Term`. -/
@[simp]
lemma NormalTerm.size_toTerm : (t : NormalTerm B F V) → t.toTerm.size = t.size
  | .lam τ body => by
      have hlt : body.size < (NormalTerm.lam τ body).size := by simp
      rw [NormalTerm.toTerm_lam, Term.size_lam, size_toTerm body]
      simp
  | .neutral h args => by
      have hhead : (h.toTerm : Term B F V).size = 1 := by cases h <;> rfl
      have hmap : ∀ (as : List (NormalTerm B F V)),
          (∀ a ∈ as, a.size < (NormalTerm.neutral h args).size) →
          (as.map NormalTerm.toTerm).map Term.size = as.map NormalTerm.size := by
        intro as has
        induction as with
        | nil => rfl
        | cons a as iha =>
          simp only [List.map_cons]
          have hlt_a : a.size < 1 + (args.map NormalTerm.size).sum := by
            simpa [NormalTerm.size_neutral] using has a List.mem_cons_self
          rw [size_toTerm a, iha (fun b hb ↦ has b (List.mem_cons_of_mem _ hb))]
      have hlt : ∀ a ∈ args, a.size < (NormalTerm.neutral h args).size := by
        intro a ha
        simp only [NormalTerm.size_neutral]
        have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := NormalTerm.size) ha)
        omega
      simp [hhead, hmap args hlt]
termination_by t => t.size

/-- Free variables occurring in a `NormalTerm`. -/
def NormalTerm.fv [DecidableEq V] : NormalTerm B F V → Finset V
  | .lam _ body => body.fv
  | .neutral h args => h.fv ∪ args.foldr (fun a acc ↦ a.fv ∪ acc) ∅

@[simp]
lemma NormalTerm.fv_lam [DecidableEq V] (τ : SimpleType B) (body : NormalTerm B F V) :
    (NormalTerm.lam τ body).fv = body.fv := by
  rw [NormalTerm.fv]

@[simp]
lemma NormalTerm.fv_neutral [DecidableEq V] (h : HeadAtom F V) (args : List (NormalTerm B F V)) :
    (NormalTerm.neutral h args).fv = h.fv ∪ args.foldr (fun a acc ↦ a.fv ∪ acc) ∅ := by
  rw [NormalTerm.fv]

/-- Appending an argument to a neutral normal term. -/
def NormalTerm.appendArg : NormalTerm B F V → NormalTerm B F V → NormalTerm B F V
  | .neutral h args, a => .neutral h (args ++ [a])
  | .lam τ body, _ => .lam τ body

@[simp]
lemma NormalTerm.appendArg_neutral (h : HeadAtom F V)
    (args : List (NormalTerm B F V)) (a : NormalTerm B F V) :
    (NormalTerm.neutral h args).appendArg a = .neutral h (args ++ [a]) := rfl

@[simp]
lemma NormalTerm.appendArg_lam (τ : SimpleType B) (body a : NormalTerm B F V) :
    (NormalTerm.lam τ body).appendArg a = .lam τ body := rfl

/-- Folding `NormalTerm.appendArg` over a neutral term appends the argument list. -/
@[simp]
lemma NormalTerm.foldl_appendArg_neutral (h : HeadAtom F V)
    (acc args : List (NormalTerm B F V)) :
    args.foldl NormalTerm.appendArg (.neutral h acc) = .neutral h (acc ++ args) := by
  induction args generalizing acc with
  | nil => simp
  | cons a args ih =>
    simp only [List.foldl_cons, NormalTerm.appendArg, ih, List.append_assoc,
      List.singleton_append]

/-- Well-typed $\eta$-long $\beta$-normal form judgement: neutral spines must reach a basic type
`.base δ`. -/
inductive NormalTerm.WellTyped (sig : Signature B F V) :
    List (SimpleType B) → (nt : NormalTerm B F V) → SimpleType B → Prop
  | lam {Γ : List (SimpleType B)} {τ₁ τ₂ : SimpleType B} {body : NormalTerm B F V}
      (h : NormalTerm.WellTyped sig (τ₁ :: Γ) body τ₂) :
      NormalTerm.WellTyped sig Γ (.lam τ₁ body) (τ₁ ⟹ τ₂)
  | neutral {Γ : List (SimpleType B)} {h : HeadAtom F V} {τs : List (SimpleType B)} {δ : B}
      {args : List (NormalTerm B F V)}
      (hh : h.hasType sig Γ (mkArrow τs (.base δ)))
      (hlen : args.length = τs.length)
      (hargs : ∀ (k : ℕ) (hk : k < args.length),
        NormalTerm.WellTyped sig Γ args[k] (τs[k]'(hlen ▸ hk))) :
      NormalTerm.WellTyped sig Γ (.neutral h args) (.base δ)

/-- Every well-typed `NormalTerm` embeds to a well-typed `Term` of the same type. -/
theorem NormalTerm.WellTyped.toTerm_hasType {sig : Signature B F V} {Γ : List (SimpleType B)}
    {t : NormalTerm B F V} {τ : SimpleType B} (ht : NormalTerm.WellTyped sig Γ t τ) :
    HasType sig Γ t.toTerm τ := by
  induction ht with
  | lam _ ih =>
    rw [NormalTerm.toTerm_lam]
    exact HasType.lam ih
  | @neutral Γ ha τs δ args hh hlen _ ih =>
    rw [NormalTerm.toTerm_neutral]
    refine HasType.apps (HeadAtom.hasType_toTerm hh) ?_
    rw [List.forall₂_iff_get]
    refine ⟨by simp [hlen], fun k hk₁ hk₂ ↦ ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map]
    exact ih k (by simpa using hk₁)

/-- A term `t : Term B F V` is in $\eta$-long $\beta$-normal form at type `τ` in context `Γ` iff
it is the image of a well-typed `NormalTerm`. -/
def IsEtaLongBetaNormal (sig : Signature B F V) (Γ : List (SimpleType B))
    (t : Term B F V) (τ : SimpleType B) : Prop :=
  ∃ nt : NormalTerm B F V, NormalTerm.WellTyped sig Γ nt τ ∧ nt.toTerm = t

/-! ### Normalization by Evaluation (NbE) -/

/-- Semantic domain `Sem B F V τ` for normalization by evaluation, indexed by binder depth `ℕ` at
base types. -/
def Sem (B : Type u) (F : Type v) (V : Type w) : SimpleType B → Type (max u v w)
  | .base _ => ℕ → NormalTerm B F V
  | .arrow τ₁ τ₂ => Sem B F V τ₁ → Sem B F V τ₂

mutual
  /-- Reflect a neutral normal term family into the semantic domain `Sem B F V τ`. -/
  def reflect (B : Type u) (F : Type v) (V : Type w) :
      (τ : SimpleType B) → (ℕ → NormalTerm B F V) → Sem B F V τ
    | .base _, ne => ne
    | .arrow τ₁ τ₂, ne => fun a ↦
        reflect B F V τ₂ (fun lvl ↦ (ne lvl).appendArg (reify B F V τ₁ a lvl))

  /-- Reify a semantic value of type `τ` at binder depth `lvl` into an $\eta$-long $\beta$-normal
  form. -/
  def reify (B : Type u) (F : Type v) (V : Type w) :
      (τ : SimpleType B) → Sem B F V τ → ℕ → NormalTerm B F V
    | .base _, v => v
    | .arrow τ₁ τ₂, f => fun lvl ↦
        NormalTerm.lam τ₁
          (reify B F V τ₂
            (f (reflect B F V τ₁ (fun lvl' ↦ NormalTerm.neutral (.bvar (lvl' - 1 - lvl)) [])))
            (lvl + 1))
end

@[simp]
lemma reflect_base (B : Type u) (F : Type v) (V : Type w) (δ : B)
    (ne : ℕ → NormalTerm B F V) :
    reflect B F V (.base δ) ne = ne := rfl

@[simp]
lemma reflect_arrow (B : Type u) (F : Type v) (V : Type w) (τ₁ τ₂ : SimpleType B)
    (ne : ℕ → NormalTerm B F V) :
    reflect B F V (τ₁ ⟹ τ₂) ne = fun a ↦
      reflect B F V τ₂ (fun lvl ↦ (ne lvl).appendArg (reify B F V τ₁ a lvl)) := rfl

@[simp]
lemma reify_base (B : Type u) (F : Type v) (V : Type w) (δ : B)
    (v : Sem B F V (.base δ)) (lvl : ℕ) :
    reify B F V (.base δ) v lvl = v lvl := rfl

@[simp]
lemma reify_arrow (B : Type u) (F : Type v) (V : Type w) (τ₁ τ₂ : SimpleType B)
    (f : Sem B F V (τ₁ ⟹ τ₂)) (lvl : ℕ) :
    reify B F V (τ₁ ⟹ τ₂) f lvl =
      NormalTerm.lam τ₁
        (reify B F V τ₂
          (f (reflect B F V τ₁ (fun lvl' ↦ NormalTerm.neutral (.bvar (lvl' - 1 - lvl)) [])))
          (lvl + 1)) := rfl

/-- Semantic environment for typing context `Γ`. -/
def SemEnv (B : Type u) (F : Type v) (V : Type w) (Γ : List (SimpleType B)) :
    Type (max u v w) :=
  ∀ (i : ℕ) (τ : SimpleType B), Γ[i]? = some τ → Sem B F V τ

/-- Empty semantic environment. -/
def SemEnv.empty (B : Type u) (F : Type v) (V : Type w) : SemEnv B F V [] :=
  fun _ _ h ↦ by simp at h

/-- Extend a semantic environment with a value of type `τ₁`. -/
def SemEnv.cons {B : Type u} {F : Type v} {V : Type w}
    {Γ : List (SimpleType B)} {τ₁ : SimpleType B}
    (v : Sem B F V τ₁) (ρ : SemEnv B F V Γ) : SemEnv B F V (τ₁ :: Γ)
  | 0, _, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      exact h ▸ v
  | i + 1, τ, h => ρ i τ (by simpa using h)

/-- Inductive `Prop`-valued big-step semantic evaluation relation for NbE. -/
inductive EvalRel {B : Type u} {F : Type v} {V : Type w} (sig : Signature B F V) :
    {Γ : List (SimpleType B)} → (t : Term B F V) → {τ : SimpleType B} →
    SemEnv B F V Γ → Sem B F V τ → Prop
  | bvar {Γ i τ} (hi : Γ[i]? = some τ) (ρ : SemEnv B F V Γ) :
      EvalRel sig (.bvar i) ρ (ρ i τ hi)
  | fvar {Γ X} (ρ : SemEnv B F V Γ) :
      EvalRel sig (.fvar X) ρ (reflect B F V (sig.varType X) (fun _ ↦ .neutral (.fvar X) []))
  | const {Γ c} (ρ : SemEnv B F V Γ) :
      EvalRel sig (.const c) ρ (reflect B F V (sig.constType c) (fun _ ↦ .neutral (.const c) []))
  | lam {Γ τ₁ τ₂ body} {ρ : SemEnv B F V Γ} {f : Sem B F V (τ₁ ⟹ τ₂)}
      (h : ∀ a : Sem B F V τ₁, EvalRel sig body (SemEnv.cons a ρ) (f a)) :
      EvalRel sig (.lam τ₁ body) ρ f
  | app {Γ t₁ t₂ τ₁ τ₂} {ρ : SemEnv B F V Γ}
      {f : Sem B F V (τ₁ ⟹ τ₂)} {a : Sem B F V τ₁}
      (hf : EvalRel sig t₁ ρ f) (ha : EvalRel sig t₂ ρ a) :
      EvalRel sig (.app t₁ t₂) ρ (f a)

/-- Every semantic domain `Sem B F V τ` is inhabited. -/
def Sem.default (B : Type u) (F : Type v) (V : Type w) : (τ : SimpleType B) → Sem B F V τ
  | .base _ => fun _ ↦ .neutral (.bvar 0) []
  | .arrow _ τ₂ => fun _ ↦ Sem.default B F V τ₂

/-- Any term related by `EvalRel` is well-typed. -/
theorem EvalRel.hasType {B : Type u} {F : Type v} {V : Type w} {sig : Signature B F V}
    {Γ : List (SimpleType B)} {t : Term B F V} {τ : SimpleType B}
    {ρ : SemEnv B F V Γ} {v : Sem B F V τ}
    (h : EvalRel sig t ρ v) : HasType sig Γ t τ := by
  induction h with
  | bvar hi _ => exact HasType.bvar hi
  | fvar _ => exact HasType.fvar
  | const _ => exact HasType.const
  | lam _ ih => exact HasType.lam (ih (Sem.default B F V _))
  | app _ _ ihf iha => exact HasType.app ihf iha

/-- Uniqueness of semantic values in `EvalRel`. -/
theorem EvalRel.unique {B : Type u} {F : Type v} {V : Type w} {sig : Signature B F V}
    {Γ : List (SimpleType B)} {t : Term B F V} {τ : SimpleType B}
    {ρ : SemEnv B F V Γ} {v₁ v₂ : Sem B F V τ}
    (h₁ : EvalRel sig t ρ v₁) (h₂ : EvalRel sig t ρ v₂) : v₁ = v₂ := by
  induction h₁ with
  | bvar _ _ =>
    cases h₂ with
    | bvar _ _ => rfl
  | fvar _ =>
    cases h₂; rfl
  | const _ =>
    cases h₂; rfl
  | lam _ ih =>
    cases h₂ with
    | lam h₂' =>
      funext a
      exact ih a (h₂' a)
  | @app _ _ _ _ τ₁ _ f₁ a₁ hf₁ ha₁ ihf iha =>
    cases h₂ with
    | @app _ _ _ _ τ₁' _ f₂ a₂ hf₂ ha₂ =>
      have hτ := (SimpleType.arrow_inj.mp (hf₁.hasType.unique hf₂.hasType)).1
      subst hτ
      rw [ihf hf₂, iha ha₂]

/-- Every well-typed term has a semantic value in `EvalRel`. -/
theorem exists_evalRel {B : Type u} {F : Type v} {V : Type w} {sig : Signature B F V}
    {Γ : List (SimpleType B)} {t : Term B F V} {τ : SimpleType B}
    (ht : HasType sig Γ t τ) (ρ : SemEnv B F V Γ) :
    ∃ v : Sem B F V τ, EvalRel sig t ρ v := by
  induction ht with
  | bvar hi => exact ⟨ρ _ _ hi, EvalRel.bvar hi ρ⟩
  | @fvar _ X =>
    exact ⟨reflect B F V (sig.varType X) (fun _ ↦ .neutral (.fvar X) []), EvalRel.fvar ρ⟩
  | @const _ c =>
    exact ⟨reflect B F V (sig.constType c) (fun _ ↦ .neutral (.const c) []), EvalRel.const ρ⟩
  | lam _ ih =>
    exact ⟨fun a ↦ Classical.choose (ih (SemEnv.cons a ρ)),
      EvalRel.lam fun a ↦ Classical.choose_spec (ih (SemEnv.cons a ρ))⟩
  | app _ _ ih₁ ih₂ =>
    exact ⟨(Classical.choose (ih₁ ρ)) (Classical.choose (ih₂ ρ)),
      EvalRel.app (Classical.choose_spec (ih₁ ρ)) (Classical.choose_spec (ih₂ ρ))⟩

/-- Evaluate a well-typed term in a semantic environment. -/
noncomputable def eval {B : Type u} {F : Type v} {V : Type w} {sig : Signature B F V}
    {Γ : List (SimpleType B)} {t : Term B F V} {τ : SimpleType B}
    (ht : HasType sig Γ t τ) (ρ : SemEnv B F V Γ) : Sem B F V τ :=
  Classical.choose (exists_evalRel ht ρ)

/-- Specification of `eval`: `eval ht ρ` satisfies `EvalRel`. -/
theorem eval_spec {B : Type u} {F : Type v} {V : Type w} {sig : Signature B F V}
    {Γ : List (SimpleType B)} {t : Term B F V} {τ : SimpleType B}
    (ht : HasType sig Γ t τ) (ρ : SemEnv B F V Γ) :
    EvalRel sig t ρ (eval ht ρ) :=
  Classical.choose_spec (exists_evalRel ht ρ)

@[simp]
lemma eval_bvar {B : Type u} {F : Type v} {V : Type w} {sig : Signature B F V}
    {Γ : List (SimpleType B)} {i : ℕ} {τ : SimpleType B}
    (hi : Γ[i]? = some τ) (ρ : SemEnv B F V Γ) :
    eval (HasType.bvar (sig := sig) hi) ρ = ρ i τ hi :=
  (eval_spec _ ρ).unique (EvalRel.bvar hi ρ)

@[simp]
lemma eval_fvar {B : Type u} {F : Type v} {V : Type w} {sig : Signature B F V}
    {Γ : List (SimpleType B)} {X : V} (ρ : SemEnv B F V Γ) :
    eval (HasType.fvar (sig := sig) (Γ := Γ) (X := X)) ρ =
      reflect B F V (sig.varType X) (fun _ ↦ .neutral (.fvar X) []) :=
  (eval_spec _ ρ).unique (EvalRel.fvar ρ)

@[simp]
lemma eval_const {B : Type u} {F : Type v} {V : Type w} {sig : Signature B F V}
    {Γ : List (SimpleType B)} {c : F} (ρ : SemEnv B F V Γ) :
    eval (HasType.const (sig := sig) (Γ := Γ) (c := c)) ρ =
      reflect B F V (sig.constType c) (fun _ ↦ .neutral (.const c) []) :=
  (eval_spec _ ρ).unique (EvalRel.const ρ)

@[simp]
lemma eval_lam {B : Type u} {F : Type v} {V : Type w} {sig : Signature B F V}
    {Γ : List (SimpleType B)} {τ₁ τ₂ : SimpleType B} {body : Term B F V}
    (hbody : HasType sig (τ₁ :: Γ) body τ₂) (ρ : SemEnv B F V Γ) :
    eval (HasType.lam hbody) ρ = fun a ↦ eval hbody (SemEnv.cons a ρ) :=
  (eval_spec _ ρ).unique (EvalRel.lam fun a ↦ eval_spec hbody (SemEnv.cons a ρ))

lemma eval_app {B : Type u} {F : Type v} {V : Type w} {sig : Signature B F V}
    {Γ : List (SimpleType B)} {t₁ t₂ : Term B F V} {τ₁ τ₂ : SimpleType B}
    (hfun : HasType sig Γ t₁ (τ₁ ⟹ τ₂)) (harg : HasType sig Γ t₂ τ₁) (ρ : SemEnv B F V Γ) :
    eval (HasType.app hfun harg) ρ = (eval hfun ρ) (eval harg ρ) :=
  (eval_spec _ ρ).unique (EvalRel.app (eval_spec hfun ρ) (eval_spec harg ρ))

/-- Identity semantic environment mapping context variable `i` (at level `Γ.length - 1 - i`) to its
reflected neutral variable. -/
def idSemEnv (B : Type u) (F : Type v) (V : Type w) (Γ : List (SimpleType B)) :
    SemEnv B F V Γ :=
  fun i τ _ ↦
    reflect B F V τ (fun lvl' ↦ NormalTerm.neutral (.bvar (lvl' - 1 - (Γ.length - 1 - i))) [])

/-- Compute the $\eta$-long $\beta$-normal form $t\updownarrow_\beta^\eta$ of a well-typed term. -/
noncomputable def etaLongBetaNorm {B : Type u} {F : Type v} {V : Type w} {sig : Signature B F V}
    {Γ : List (SimpleType B)} {t : Term B F V} {τ : SimpleType B}
    (ht : HasType sig Γ t τ) : NormalTerm B F V :=
  reify B F V τ (eval ht (idSemEnv B F V Γ)) Γ.length

/-- Semantic equality relation `RelSem` on `Sem B F V τ` for logical-relations soundness. -/
def RelSem (B : Type u) (F : Type v) (V : Type w) :
    (τ : SimpleType B) → Sem B F V τ → Sem B F V τ → Prop
  | .base _, v₁, v₂ => ∀ lvl, v₁ lvl = v₂ lvl
  | .arrow τ₁ τ₂, f₁, f₂ =>
      ∀ a₁ a₂, RelSem B F V τ₁ a₁ a₂ → RelSem B F V τ₂ (f₁ a₁) (f₂ a₂)

/-- Fundamental reification/reflection property of `RelSem`. -/
theorem relSem_reify_and_reflect (B : Type u) (F : Type v) (V : Type w) (τ : SimpleType B) :
    (∀ v₁ v₂, RelSem B F V τ v₁ v₂ → ∀ lvl, reify B F V τ v₁ lvl = reify B F V τ v₂ lvl) ∧
    (∀ ne₁ ne₂, (∀ lvl, ne₁ lvl = ne₂ lvl) →
      RelSem B F V τ (reflect B F V τ ne₁) (reflect B F V τ ne₂)) := by
  induction τ with
  | base δ =>
    exact ⟨fun _ _ h lvl ↦ h lvl, fun _ _ h lvl ↦ h lvl⟩
  | arrow τ₁ τ₂ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · intro f₁ f₂ hf lvl
      simp only [reify_arrow]
      congr 1
      apply ih₂.1
      apply hf
      exact ih₁.2 _ _ (fun _ ↦ rfl)
    · intro ne₁ ne₂ hne a₁ a₂ ha
      apply ih₂.2
      intro lvl
      rw [hne lvl, ih₁.1 a₁ a₂ ha lvl]

/-- Reification of `RelSem`-related semantic values produces identical `NormalTerm`s. -/
lemma RelSem.reify_eq {B : Type u} {F : Type v} {V : Type w}
    {τ : SimpleType B} {v₁ v₂ : Sem B F V τ}
    (hv : RelSem B F V τ v₁ v₂) (lvl : ℕ) :
    reify B F V τ v₁ lvl = reify B F V τ v₂ lvl :=
  (relSem_reify_and_reflect B F V τ).1 v₁ v₂ hv lvl

/-- Pointwise equal neutral term families reflect to `RelSem`-related values. -/
lemma relSem_reflect {B : Type u} {F : Type v} {V : Type w}
    {τ : SimpleType B} {ne₁ ne₂ : ℕ → NormalTerm B F V}
    (hne : ∀ lvl, ne₁ lvl = ne₂ lvl) :
    RelSem B F V τ (reflect B F V τ ne₁) (reflect B F V τ ne₂) :=
  (relSem_reify_and_reflect B F V τ).2 ne₁ ne₂ hne

/-- Pointwise `RelSem` equivalence of semantic environments. -/
def RelSemEnv (B : Type u) (F : Type v) (V : Type w) (Γ : List (SimpleType B))
    (ρ₁ ρ₂ : SemEnv B F V Γ) : Prop :=
  ∀ (i : ℕ) (τ : SimpleType B) (hi : Γ[i]? = some τ),
    RelSem B F V τ (ρ₁ i τ hi) (ρ₂ i τ hi)

/-- `RelSemEnv.cons` preserves `RelSemEnv`. -/
lemma RelSemEnv.cons {B : Type u} {F : Type v} {V : Type w}
    {Γ : List (SimpleType B)} {τ₁ : SimpleType B}
    {v₁ v₂ : Sem B F V τ₁} (hv : RelSem B F V τ₁ v₁ v₂)
    {ρ₁ ρ₂ : SemEnv B F V Γ} (hρ : RelSemEnv B F V Γ ρ₁ ρ₂) :
    RelSemEnv B F V (τ₁ :: Γ) (SemEnv.cons v₁ ρ₁) (SemEnv.cons v₂ ρ₂)
  | 0, _, hi => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact hv
  | i + 1, τ, hi => hρ i τ (by simpa using hi)

/-- Fundamental theorem of logical relations for `eval`: evaluating a well-typed term in
`RelSemEnv`-related environments yields `RelSem`-related semantic values. -/
theorem eval_relSem {B : Type u} {F : Type v} {V : Type w}
    {sig : Signature B F V} {Γ : List (SimpleType B)} {t : Term B F V}
    {τ : SimpleType B} (ht : HasType sig Γ t τ)
    {ρ₁ ρ₂ : SemEnv B F V Γ} (hρ : RelSemEnv B F V Γ ρ₁ ρ₂) :
    RelSem B F V τ (eval ht ρ₁) (eval ht ρ₂) := by
  induction ht with
  | bvar hi =>
    rw [eval_bvar, eval_bvar]
    exact hρ _ _ hi
  | fvar =>
    rw [eval_fvar, eval_fvar]
    exact relSem_reflect (fun _ ↦ rfl)
  | const =>
    rw [eval_const, eval_const]
    exact relSem_reflect (fun _ ↦ rfl)
  | lam _ ih =>
    rw [eval_lam, eval_lam]
    exact fun a₁ a₂ ha ↦ ih (hρ.cons ha)
  | app h₁ h₂ ih₁ ih₂ =>
    rw [eval_app h₁ h₂, eval_app h₁ h₂]
    exact ih₁ hρ _ _ (ih₂ hρ)

/-- `etaLongBetaNorm` is proof-irrelevant in the typing derivation. -/
theorem etaLongBetaNorm_irrel {B : Type u} {F : Type v} {V : Type w}
    {sig : Signature B F V} {Γ : List (SimpleType B)}
    {t : Term B F V} {τ : SimpleType B} (h₁ h₂ : HasType sig Γ t τ) :
    etaLongBetaNorm h₁ = etaLongBetaNorm h₂ := by
  have heq : h₁ = h₂ := Subsingleton.elim h₁ h₂
  rw [heq]

/-- `etaLongBetaNorm` respects propositional equality of terms. -/
theorem etaLongBetaNorm_congr_term {B : Type u} {F : Type v} {V : Type w}
    {sig : Signature B F V} {Γ : List (SimpleType B)}
    {t₁ t₂ : Term B F V} {τ : SimpleType B} (heq : t₁ = t₂)
    (h₁ : HasType sig Γ t₁ τ) (h₂ : HasType sig Γ t₂ τ) :
    etaLongBetaNorm h₁ = etaLongBetaNorm h₂ := by
  subst heq
  exact etaLongBetaNorm_irrel h₁ h₂

/-! ### Kripke Typing Soundness and Idempotence of NbE -/

/-- Kripke typing logical relation `ValidSemAt sig Γ₀ τ v` over all context extensions
`Δ ++ Γ₀`. -/
def ValidSemAt {B : Type u} {F : Type v} {V : Type w}
    (sig : Signature B F V) (Γ₀ : List (SimpleType B)) :
    (τ : SimpleType B) → Sem B F V τ → Prop
  | .base δ, v => ∀ (Δ : List (SimpleType B)),
      NormalTerm.WellTyped sig (Δ ++ Γ₀) (v (Δ ++ Γ₀).length) (.base δ)
  | .arrow τ₁ τ₂, f => ∀ (Δ₀ : List (SimpleType B)) (a : Sem B F V τ₁),
      ValidSemAt sig (Δ₀ ++ Γ₀) τ₁ a → ValidSemAt sig (Δ₀ ++ Γ₀) τ₂ (f a)

/-- `ValidSemAt` is closed under context extension `Δ₀ ++ Γ₀`. -/
lemma ValidSemAt.weaken {B : Type u} {F : Type v} {V : Type w}
    {sig : Signature B F V} {Γ₀ Δ₀ : List (SimpleType B)}
    {τ : SimpleType B} {v : Sem B F V τ} (hv : ValidSemAt sig Γ₀ τ v) :
    ValidSemAt sig (Δ₀ ++ Γ₀) τ v := by
  cases τ with
  | base δ =>
    intro Δ
    simpa [List.append_assoc] using hv (Δ ++ Δ₀)
  | arrow τ₁ τ₂ =>
    intro Δ₁ a ha
    have ha' : ValidSemAt sig ((Δ₁ ++ Δ₀) ++ Γ₀) τ₁ a := by
      simpa [List.append_assoc] using ha
    simpa [List.append_assoc] using hv (Δ₁ ++ Δ₀) a ha'

/-- Neutral family validity at base context `Γ₀`: `ne` is a neutral spine `h args` whose
remaining arguments have types `τ.argTypes` leading to `.base τ.target`. -/
def ValidNeutralAt {B : Type u} {F : Type v} {V : Type w}
    (sig : Signature B F V) (Γ₀ : List (SimpleType B)) (τ : SimpleType B)
    (ne : ℕ → NormalTerm B F V) : Prop :=
  ∀ (Δ : List (SimpleType B)),
    ∃ (h : HeadAtom F V) (σs : List (SimpleType B)) (args : List (NormalTerm B F V))
      (hlen : args.length = σs.length),
      ne (Δ ++ Γ₀).length = .neutral h args ∧
      h.hasType sig (Δ ++ Γ₀) (mkArrow (σs ++ τ.argTypes) (.base τ.target)) ∧
      ∀ (k : ℕ) (hk : k < args.length),
        NormalTerm.WellTyped sig (Δ ++ Γ₀) args[k] (σs[k]'(hlen ▸ hk))

/-- Kripke reification/reflection typing soundness. -/
theorem validSemAt_reify_and_reflect {B : Type u} {F : Type v} {V : Type w}
    (sig : Signature B F V) (τ : SimpleType B) :
    (∀ Γ₀ v, ValidSemAt sig Γ₀ τ v →
      NormalTerm.WellTyped sig Γ₀ (reify B F V τ v Γ₀.length) τ) ∧
    (∀ Γ₀ ne, ValidNeutralAt sig Γ₀ τ ne → ValidSemAt sig Γ₀ τ (reflect B F V τ ne)) := by
  induction τ with
  | base δ =>
    refine ⟨fun Γ₀ _ hv ↦ by simpa using hv [], fun Γ₀ ne hne Δ ↦ ?_⟩
    obtain ⟨h, σs, args, hlen, heq, hh, hargs⟩ := hne Δ
    simp only [reflect_base, heq]
    simp only [SimpleType.argTypes_base, List.append_nil, SimpleType.target_base] at hh
    exact NormalTerm.WellTyped.neutral hh hlen hargs
  | arrow τ₁ τ₂ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · intro Γ₀ f hf
      simp only [reify_arrow]
      apply NormalTerm.WellTyped.lam
      have hlen : (τ₁ :: Γ₀).length = Γ₀.length + 1 := rfl
      rw [← hlen]
      apply ih₂.1 (τ₁ :: Γ₀)
      have hvar : ValidSemAt sig ([τ₁] ++ Γ₀) τ₁
          (reflect B F V τ₁ (fun lvl' ↦ .neutral (.bvar (lvl' - 1 - Γ₀.length)) [])) := by
        apply ih₁.2
        intro Δ
        refine ⟨.bvar Δ.length, [], [], rfl, ?_, ?_, fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
        · simp
        · simp [HeadAtom.hasType]
      exact hf [τ₁] _ hvar
    · intro Γ₀ ne hne Δ₀ a ha
      apply ih₂.2
      intro Δ
      obtain ⟨h, σs, args, hlen, heq, hh, hargs⟩ := hne (Δ ++ Δ₀)
      let aNorm := reify B F V τ₁ a (Δ ++ Δ₀ ++ Γ₀).length
      have haTy : NormalTerm.WellTyped sig (Δ ++ Δ₀ ++ Γ₀) aNorm τ₁ :=
        ih₁.1 (Δ ++ Δ₀ ++ Γ₀) a (by simpa [List.append_assoc] using ha.weaken (Δ₀ := Δ))
      have hlen' : (args ++ [aNorm]).length = (σs ++ [τ₁]).length := by simp [hlen]
      refine ⟨h, σs ++ [τ₁], args ++ [aNorm], hlen', ?_, ?_, ?_⟩
      · have hlen_eq : (Δ ++ (Δ₀ ++ Γ₀)).length = (Δ ++ Δ₀ ++ Γ₀).length := by
          simp [List.append_assoc]
        simp only [hlen_eq, heq, NormalTerm.appendArg, aNorm]
      · simpa [List.append_assoc, SimpleType.argTypes_arrow] using hh
      · intro k hk
        have hk_add : k < args.length + 1 := by
          simpa [List.length_append, List.length_singleton] using hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk_add with hlt | heq_k
        · have h1 : (args ++ [aNorm])[k] = args[k] := List.getElem_append_left hlt
          have h2 : (σs ++ [τ₁])[k]'(hlen' ▸ hk) = σs[k]'(hlen ▸ hlt) :=
            List.getElem_append_left (hlen ▸ hlt)
          rw [h1, h2]
          simpa [List.append_assoc] using hargs k hlt
        · subst heq_k
          have h1 : (args ++ [aNorm])[args.length] = aNorm := by simp
          have h2 : (σs ++ [τ₁])[args.length]'(hlen' ▸ hk) = τ₁ := by
            simp [hlen]
          rw [h1, h2]
          simpa [List.append_assoc] using haTy

/-- Kripke `eval` soundness: evaluating a well-typed term in a `ValidSemAt`-valid environment
produces a `ValidSemAt` value. -/
theorem eval_validSemAt {B : Type u} {F : Type v} {V : Type w}
    {sig : Signature B F V} {Γ : List (SimpleType B)} {t : Term B F V}
    {τ : SimpleType B} (ht : HasType sig Γ t τ) {Γ₀ : List (SimpleType B)}
    {ρ : SemEnv B F V Γ}
    (hρ : ∀ (i : ℕ) (σ : SimpleType B) (hi : Γ[i]? = some σ), ValidSemAt sig Γ₀ σ (ρ i σ hi)) :
    ValidSemAt sig Γ₀ τ (eval ht ρ) := by
  induction ht generalizing Γ₀ with
  | bvar hi =>
    · rw [eval_bvar]
      exact hρ _ _ hi
  | @fvar _ X =>
    · rw [eval_fvar]
      apply (validSemAt_reify_and_reflect sig (sig.varType X)).2
      intro Δ
      exact ⟨.fvar X, [], [], rfl, rfl, by simp [HeadAtom.hasType],
        fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
  | @const _ c =>
    · rw [eval_const]
      apply (validSemAt_reify_and_reflect sig (sig.constType c)).2
      intro Δ
      exact ⟨.const c, [], [], rfl, rfl, by simp [HeadAtom.hasType],
        fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
  | lam hbody ih =>
    · rw [eval_lam hbody]
      intro Δ₀ a ha
      refine ih (Γ₀ := Δ₀ ++ Γ₀) ?_
      intro i σ hi
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        exact ha
      | succ k =>
        exact (hρ k σ (by simpa using hi)).weaken
  | app h₁ h₂ ih₁ ih₂ =>
    · rw [eval_app h₁ h₂]
      have hf := ih₁ hρ [] _ (ih₂ hρ)
      simpa using hf

/-- Every well-typed term normalizes via `etaLongBetaNorm` to a well-typed `NormalTerm`. -/
theorem etaLongBetaNorm_wellTyped {B : Type u} {F : Type v} {V : Type w}
    {sig : Signature B F V} {Γ : List (SimpleType B)}
    {t : Term B F V} {τ : SimpleType B} (ht : HasType sig Γ t τ) :
    NormalTerm.WellTyped sig Γ (etaLongBetaNorm ht) τ := by
  apply (validSemAt_reify_and_reflect sig τ).1
  apply eval_validSemAt ht
  intro i σ hi
  apply (validSemAt_reify_and_reflect sig σ).2
  intro Δ
  have hilt : i < Γ.length := by
    by_contra hge
    rw [Nat.not_lt] at hge
    rw [List.getElem?_eq_none hge] at hi
    cases hi
  refine ⟨.bvar (Δ.length + i), [], [], rfl, ?_, ?_, fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
  · simp only [List.length_append]
    congr 2
    omega
  · simp only [HeadAtom.hasType, List.nil_append, mkArrow_argTypes_target]
    rw [List.getElem?_append_right (Nat.le_add_right _ _)]
    simpa using hi

/-- Every well-typed term normalizes to a term satisfying `IsEtaLongBetaNormal`. -/
theorem isEtaLongBetaNormal_etaLongBetaNorm {B : Type u} {F : Type v} {V : Type w}
    {sig : Signature B F V} {Γ : List (SimpleType B)}
    {t : Term B F V} {τ : SimpleType B} (ht : HasType sig Γ t τ) :
    IsEtaLongBetaNormal sig Γ (etaLongBetaNorm ht).toTerm τ :=
  ⟨etaLongBetaNorm ht, etaLongBetaNorm_wellTyped ht, rfl⟩

/-- Injectivity of `mkArrow τs (.base δ)` in `τs` and `δ`. -/
lemma mkArrow_base_inj {B : Type*} {δ₁ δ₂ : B} :
    ∀ {τs₁ τs₂ : List (SimpleType B)},
      mkArrow τs₁ (.base δ₁) = mkArrow τs₂ (.base δ₂) → τs₁ = τs₂ ∧ δ₁ = δ₂
  | [], [], h => ⟨rfl, SimpleType.base.inj h⟩
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h
  | τ₁ :: τs₁, τ₂ :: τs₂, h => by
    obtain ⟨hτ, hrest⟩ := SimpleType.arrow_inj.mp h
    obtain ⟨hτs, hδ⟩ := mkArrow_base_inj hrest
    exact ⟨congrArg₂ (· :: ·) hτ hτs, hδ⟩

/-- Spine evaluation lemma for `reflect` along `List.Forall₂` in `idSemEnv` at binder level
`Γ.length`. -/
lemma eval_apps_reflect {B : Type u} {F : Type v} {V : Type w}
    {sig : Signature B F V} {Γ : List (SimpleType B)}
    (h : Term B F V) (ne : ℕ → NormalTerm B F V) {δ : B}
    (hh_eval : ∀ (τs : List (SimpleType B)) (hh : HasType sig Γ h (mkArrow τs (.base δ))),
      RelSem B F V (mkArrow τs (.base δ)) (eval hh (idSemEnv B F V Γ))
        (reflect B F V (mkArrow τs (.base δ)) ne)) :
    ∀ (τs : List (SimpleType B)) (ts : List (Term B F V))
      (hh : HasType sig Γ h (mkArrow τs (.base δ)))
      (hts : List.Forall₂ (HasType sig Γ) ts τs),
      ∃ (args' : List (NormalTerm B F V)),
        eval (HasType.apps hh hts) (idSemEnv B F V Γ) Γ.length =
          args'.foldl NormalTerm.appendArg (ne Γ.length) ∧
        List.Forall₂ (fun t a ↦ ∃ (τ : SimpleType B) (ht : HasType sig Γ t τ),
          a = reify B F V τ (eval ht (idSemEnv B F V Γ)) Γ.length) ts args' := by
  intro τs
  induction τs generalizing h ne with
  | nil =>
    intro ts hh hts
    cases hts
    exact ⟨[], hh_eval [] hh Γ.length, List.Forall₂.nil⟩
  | cons τ τs ih =>
    intro ts hh hts
    cases hts with
    | @cons t _ ts' _ ht hts' =>
      have hstep : ∀ (τs' : List (SimpleType B))
          (hh' : HasType sig Γ (.app h t) (mkArrow τs' (.base δ))),
          RelSem B F V (mkArrow τs' (.base δ)) (eval hh' (idSemEnv B F V Γ))
            (reflect B F V (mkArrow τs' (.base δ))
              (fun l ↦ (ne l).appendArg (reify B F V τ (eval ht (idSemEnv B F V Γ)) l))) := by
        intro τs' hh'
        obtain ⟨hτs, _⟩ := mkArrow_base_inj (HasType.unique hh' (HasType.app hh ht))
        subst hτs
        have hirrel : hh' = HasType.app hh ht := Subsingleton.elim _ _
        subst hirrel
        rw [eval_app hh ht]
        exact hh_eval (τ :: τs') hh _ _
          (eval_relSem ht (fun _ _ _ ↦ relSem_reflect (fun _ ↦ rfl)))
      obtain ⟨args', hev, hrel⟩ := ih (.app h t)
        (fun l ↦ (ne l).appendArg (reify B F V τ (eval ht (idSemEnv B F V Γ)) l))
        hstep ts' (HasType.app hh ht) hts'
      refine ⟨reify B F V τ (eval ht (idSemEnv B F V Γ)) Γ.length :: args', ?_, ?_⟩
      · exact hev
      · exact List.Forall₂.cons ⟨τ, ht, rfl⟩ hrel

/-- Binder-depth-aware neutral term family for a head atom in context `Γ`. -/
def HeadAtom.neutralFamily {B : Type u} {F : Type v} {V : Type w}
    (Γ : List (SimpleType B)) : HeadAtom F V → ℕ → NormalTerm B F V
  | .bvar i, lvl' => .neutral (.bvar (lvl' - 1 - (Γ.length - 1 - i))) []
  | .fvar X, _ => .neutral (.fvar X) []
  | .const c, _ => .neutral (.const c) []

lemma HeadAtom.neutralFamily_at_length {B : Type u} {F : Type v} {V : Type w}
    {sig : Signature B F V} {Γ : List (SimpleType B)}
    (ha : HeadAtom F V) {τ : SimpleType B} (hh : HeadAtom.hasType sig Γ ha τ) :
    HeadAtom.neutralFamily (B := B) Γ ha Γ.length = .neutral ha [] := by
  cases ha with
  | bvar i =>
    dsimp [HeadAtom.hasType] at hh
    have hilt : i < Γ.length := by
      by_contra hge
      rw [Nat.not_lt] at hge
      rw [List.getElem?_eq_none hge] at hh
      cases hh
    simp only [HeadAtom.neutralFamily]
    congr 2
    omega
  | fvar _ | const _ => rfl

/-- Evaluation of a well-typed head atom in `idSemEnv` relates to its reflected neutral term. -/
lemma eval_headAtom {B : Type u} {F : Type v} {V : Type w}
    {sig : Signature B F V} {Γ : List (SimpleType B)}
    (ha : HeadAtom F V) {τ : SimpleType B}
    (hh : HeadAtom.hasType sig Γ ha τ)
    (hh' : HasType sig Γ ha.toTerm τ) :
    RelSem B F V τ (eval hh' (idSemEnv B F V Γ))
      (reflect B F V τ (HeadAtom.neutralFamily Γ ha)) := by
  cases ha with
  | bvar i =>
    dsimp [HeadAtom.hasType] at hh
    simp only [HeadAtom.toTerm] at hh' ⊢
    have hirrel : hh' = HasType.bvar hh := Subsingleton.elim _ _
    rw [hirrel, eval_bvar hh, idSemEnv]
    exact relSem_reflect (fun _ ↦ rfl)
  | fvar X =>
    simp only [HeadAtom.toTerm] at hh' ⊢
    have hτ : sig.varType X = τ := hh
    subst hτ
    have hirrel : hh' = HasType.fvar := Subsingleton.elim _ _
    rw [hirrel, eval_fvar]
    exact relSem_reflect (fun _ ↦ rfl)
  | const c =>
    simp only [HeadAtom.toTerm] at hh' ⊢
    have hτ : sig.constType c = τ := hh
    subst hτ
    have hirrel : hh' = HasType.const := Subsingleton.elim _ _
    rw [hirrel, eval_const]
    exact relSem_reflect (fun _ ↦ rfl)

/-- Normalizing a term already in $\eta$-long $\beta$-normal form returns it unchanged. -/
theorem etaLongBetaNorm_eq_self {B : Type u} {F : Type v} {V : Type w}
    {sig : Signature B F V} {Γ : List (SimpleType B)}
    {nt : NormalTerm B F V} {τ : SimpleType B} (hnt : NormalTerm.WellTyped sig Γ nt τ) :
    etaLongBetaNorm hnt.toTerm_hasType = nt := by
  induction hnt with
  | @lam Γ τ₁ τ₂ body hbody ih =>
    have heval_lam : eval (NormalTerm.WellTyped.lam hbody).toTerm_hasType (idSemEnv B F V Γ) =
        fun a ↦ eval hbody.toTerm_hasType (SemEnv.cons a (idSemEnv B F V Γ)) :=
      (eval_spec _ _).unique (by
        rw [NormalTerm.toTerm_lam]
        exact EvalRel.lam fun a ↦ eval_spec hbody.toTerm_hasType (SemEnv.cons a _))
    simp only [etaLongBetaNorm, heval_lam]
    change NormalTerm.lam τ₁ _ = NormalTerm.lam τ₁ body
    congr 1
    have hid : RelSemEnv B F V (τ₁ :: Γ)
        (SemEnv.cons
          (reflect B F V τ₁ (fun lvl' ↦ NormalTerm.neutral (.bvar (lvl' - 1 - Γ.length)) []))
          (idSemEnv B F V Γ))
        (idSemEnv B F V (τ₁ :: Γ)) := by
      intro i σ hi
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        exact relSem_reflect (fun _ ↦ rfl)
      | succ k =>
        exact relSem_reflect (fun lvl' ↦ by
          simp only [List.length_cons]
          congr 2
          omega)
    exact ((eval_relSem hbody.toTerm_hasType hid).reify_eq (Γ.length + 1)).trans ih
  | @neutral Γ ha τs δ args hh hlen hargs ih =>
    have hts : List.Forall₂ (HasType sig Γ) (args.map NormalTerm.toTerm) τs := by
      rw [List.forall₂_iff_get]
      refine ⟨by simp [hlen], fun k hk₁ hk₂ ↦ ?_⟩
      simp only [List.get_eq_getElem, List.getElem_map]
      exact (hargs k (by simpa using hk₁)).toTerm_hasType
    obtain ⟨args', hev, hrel⟩ := eval_apps_reflect
      ha.toTerm (HeadAtom.neutralFamily Γ ha)
      (fun τs' hh' ↦ by
        obtain ⟨hτs, _⟩ := mkArrow_base_inj ((HeadAtom.hasType_toTerm hh).unique hh')
        subst hτs
        exact eval_headAtom ha hh hh')
      τs (args.map NormalTerm.toTerm) (HeadAtom.hasType_toTerm hh) hts
    have hargs_eq : args' = args := by
      have hlen' : args'.length = args.length := by
        have h1 := hrel.length_eq
        simp at h1
        exact h1.symm
      refine List.ext_getElem hlen' fun k hk₁ hk₂ ↦ ?_
      have hk_map : k < (args.map NormalTerm.toTerm).length := by simpa using hk₂
      obtain ⟨τk, htk, heq_k⟩ := (List.forall₂_iff_get.mp hrel).2 k hk_map hk₁
      simp only [List.get_eq_getElem, List.getElem_map] at htk heq_k ⊢
      have hτk : τk = τs[k] := htk.unique (hargs k hk₂).toTerm_hasType
      subst hτk
      exact heq_k.trans ((etaLongBetaNorm_irrel htk (hargs k hk₂).toTerm_hasType).trans (ih k hk₂))
    have heval_apps :
        eval (NormalTerm.WellTyped.neutral hh hlen hargs).toTerm_hasType (idSemEnv B F V Γ) =
        eval (HasType.apps (HeadAtom.hasType_toTerm hh) hts) (idSemEnv B F V Γ) :=
      (eval_spec _ _).unique (by
        rw [NormalTerm.toTerm_neutral]
        exact eval_spec (HasType.apps (HeadAtom.hasType_toTerm hh) hts) _)
    rw [etaLongBetaNorm, heval_apps, reify_base, hev, HeadAtom.neutralFamily_at_length ha hh,
      NormalTerm.foldl_appendArg_neutral, List.nil_append, hargs_eq]

/-- Idempotence of $\eta$-long $\beta$-normalization: `(t↓)↓ = t↓`. -/
theorem etaLongBetaNorm_idem {B : Type u} {F : Type v} {V : Type w}
    {sig : Signature B F V} {Γ : List (SimpleType B)}
    {t : Term B F V} {τ : SimpleType B} (ht : HasType sig Γ t τ) :
    etaLongBetaNorm (etaLongBetaNorm_wellTyped ht).toTerm_hasType = etaLongBetaNorm ht :=
  etaLongBetaNorm_eq_self (etaLongBetaNorm_wellTyped ht)

/-- Normalization under substitution commutes with outer $\lambda$-abstraction. -/
theorem etaLongBetaNorm_subst_lam {B : Type u} {F : Type v} {V : Type w}
    {sig : Signature B F V} {σ : Subst B F V}
    (hσ : IsWellTypedSubst sig σ) {Γ : List (SimpleType B)}
    {τ₁ τ₂ : SimpleType B} {body : Term B F V}
    (hbody : HasType sig (τ₁ :: Γ) body τ₂) :
    etaLongBetaNorm (hasType_subst hσ (HasType.lam hbody)) =
      .lam τ₁ (etaLongBetaNorm (hasType_subst hσ hbody)) := by
  have heval_lam : eval (hasType_subst hσ (HasType.lam hbody)) (idSemEnv B F V Γ) =
      fun a ↦ eval (hasType_subst hσ hbody) (SemEnv.cons a (idSemEnv B F V Γ)) :=
    (eval_spec _ _).unique (by
      rw [subst_lam]
      exact EvalRel.lam fun a ↦ eval_spec (hasType_subst hσ hbody) (SemEnv.cons a _))
  simp only [etaLongBetaNorm, heval_lam]
  change NormalTerm.lam τ₁ _ = NormalTerm.lam τ₁ _
  congr 1
  have hid : RelSemEnv B F V (τ₁ :: Γ)
      (SemEnv.cons
        (reflect B F V τ₁ (fun lvl' ↦ NormalTerm.neutral (.bvar (lvl' - 1 - Γ.length)) []))
        (idSemEnv B F V Γ))
      (idSemEnv B F V (τ₁ :: Γ)) := by
    intro i σ' hi
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact relSem_reflect (fun _ ↦ rfl)
    | succ k =>
      exact relSem_reflect (fun lvl' ↦ by
        simp only [List.length_cons]
        congr 2
        omega)
  exact (eval_relSem (hasType_subst hσ hbody) hid).reify_eq (Γ.length + 1)

/-- Normalization under substitution commutes with rigid constant spine applications. -/
theorem etaLongBetaNorm_subst_const_apps {B : Type u} {F : Type v} {V : Type w}
    {sig : Signature B F V} {σ : Subst B F V}
    (hσ : IsWellTypedSubst sig σ) {Γ : List (SimpleType B)} {c : F}
    {τs : List (SimpleType B)} {δ : B} {ts : List (Term B F V)}
    (hc : sig.constType c = mkArrow τs (.base δ))
    (hts : List.Forall₂ (HasType sig Γ) ts τs) :
    ∃ (args' : List (NormalTerm B F V)),
      etaLongBetaNorm (hasType_subst hσ (HasType.apps (hc ▸ HasType.const) hts)) =
        .neutral (.const c) args' ∧
      List.Forall₂ (fun t a ↦ ∃ (τ : SimpleType B) (ht : HasType sig Γ t τ),
        a = etaLongBetaNorm (hasType_subst hσ ht)) ts args' := by
  have hts_sub : List.Forall₂ (HasType sig Γ) (ts.map (Term.subst σ)) τs := by
    clear hc
    induction hts with
    | nil => exact List.Forall₂.nil
    | cons ht _ ih => exact List.Forall₂.cons (hasType_subst hσ ht) ih
  obtain ⟨args', hev, hrel⟩ := eval_apps_reflect
    (.const c) (fun _ ↦ .neutral (.const c) [])
    (fun τs' hh' ↦ by
      obtain ⟨hτs, _⟩ := mkArrow_base_inj ((hc ▸ HasType.const).unique hh')
      subst hτs
      exact eval_headAtom (.const c) hc hh')
    τs (ts.map (Term.subst σ)) (hc ▸ HasType.const) hts_sub
  have hcongr := etaLongBetaNorm_congr_term (subst_apps σ (.const c) ts)
    (hasType_subst hσ (HasType.apps (hc ▸ HasType.const) hts))
    (HasType.apps (hc ▸ HasType.const) hts_sub)
  refine ⟨args', ?_, ?_⟩
  · rw [hcongr]
    exact hev.trans (by simp)
  · rw [List.forall₂_iff_get] at hrel ⊢
    obtain ⟨hlen, hget⟩ := hrel
    simp only [List.length_map] at hlen
    refine ⟨hlen, fun k hk₁ hk₂ ↦ ?_⟩
    have hk_τs : k < τs.length := hts.length_eq ▸ hk₁
    obtain ⟨τk, htk, heq_k⟩ := hget k (by simpa using hk₁) hk₂
    simp only [List.get_eq_getElem, List.getElem_map] at htk heq_k ⊢
    have htk_orig : HasType sig Γ ts[k] τs[k] :=
      (List.forall₂_iff_get.mp hts).2 k hk₁ hk_τs
    have huniq := HasType.unique htk (hasType_subst hσ htk_orig)
    subst huniq
    exact ⟨τs[k], htk_orig, heq_k.trans (etaLongBetaNorm_irrel htk (hasType_subst hσ htk_orig))⟩

/-- Normalization under substitution commutes with rigid bound-variable spine applications. -/
theorem etaLongBetaNorm_subst_bvar_apps {B : Type u} {F : Type v} {V : Type w}
    {sig : Signature B F V} {σ : Subst B F V}
    (hσ : IsWellTypedSubst sig σ) {Γ : List (SimpleType B)} {i : ℕ}
    {τs : List (SimpleType B)} {δ : B} {ts : List (Term B F V)}
    (hi : Γ[i]? = some (mkArrow τs (.base δ)))
    (hts : List.Forall₂ (HasType sig Γ) ts τs) :
    ∃ (args' : List (NormalTerm B F V)),
      etaLongBetaNorm (hasType_subst hσ (HasType.apps (HasType.bvar hi) hts)) =
        .neutral (.bvar i) args' ∧
      List.Forall₂ (fun t a ↦ ∃ (τ : SimpleType B) (ht : HasType sig Γ t τ),
        a = etaLongBetaNorm (hasType_subst hσ ht)) ts args' := by
  have hts_sub : List.Forall₂ (HasType sig Γ) (ts.map (Term.subst σ)) τs := by
    clear hi
    induction hts with
    | nil => exact List.Forall₂.nil
    | cons ht _ ih => exact List.Forall₂.cons (hasType_subst hσ ht) ih
  obtain ⟨args', hev, hrel⟩ := eval_apps_reflect
    (.bvar i) (HeadAtom.neutralFamily Γ (.bvar i))
    (fun τs' hh' ↦ by
      obtain ⟨hτs, _⟩ := mkArrow_base_inj ((HasType.bvar hi).unique hh')
      subst hτs
      exact eval_headAtom (.bvar i) hi hh')
    τs (ts.map (Term.subst σ)) (HasType.bvar hi) hts_sub
  have hcongr := etaLongBetaNorm_congr_term (subst_apps σ (.bvar i) ts)
    (hasType_subst hσ (HasType.apps (HasType.bvar hi) hts))
    (HasType.apps (HasType.bvar hi) hts_sub)
  refine ⟨args', ?_, ?_⟩
  · rw [hcongr]
    rw [HeadAtom.neutralFamily_at_length (sig := sig) (ha := .bvar i) hi] at hev
    exact hev.trans (by simp)
  · rw [List.forall₂_iff_get] at hrel ⊢
    obtain ⟨hlen, hget⟩ := hrel
    simp only [List.length_map] at hlen
    refine ⟨hlen, fun k hk₁ hk₂ ↦ ?_⟩
    have hk_τs : k < τs.length := hts.length_eq ▸ hk₁
    obtain ⟨τk, htk, heq_k⟩ := hget k (by simpa using hk₁) hk₂
    simp only [List.get_eq_getElem, List.getElem_map] at htk heq_k ⊢
    have htk_orig : HasType sig Γ ts[k] τs[k] :=
      (List.forall₂_iff_get.mp hts).2 k hk₁ hk_τs
    have huniq := HasType.unique htk (hasType_subst hσ htk_orig)
    subst huniq
    exact ⟨τs[k], htk_orig, heq_k.trans (etaLongBetaNorm_irrel htk (hasType_subst hσ htk_orig))⟩

/-! ### Higher-Order Patterns and Nipkow Representation -/

/-- Canonical $\eta$-long expansion of bound variable `i` of type `τ` at binder depth `lvl`. -/
def boundVarNormal (B : Type u) (F : Type v) (V : Type w)
    (τ : SimpleType B) (i lvl : ℕ) : NormalTerm B F V :=
  reify B F V τ (reflect B F V τ (fun lvl' ↦ .neutral (.bvar (lvl' - 1 - (lvl - 1 - i))) [])) lvl

/-- A `NormalTerm` is a higher-order pattern if every free variable head `fvar F` is applied to
a list of pairwise distinct ($\eta$-long expansions of) bound variables. -/
def IsPatternNormal : NormalTerm B F V → Prop
  | .lam _ body => IsPatternNormal body
  | .neutral (.const _) args => ∀ u ∈ args, IsPatternNormal u
  | .neutral (.bvar _) args => ∀ u ∈ args, IsPatternNormal u
  | .neutral (.fvar _) args =>
      ∃ (lvl : ℕ) (is : List ℕ), is.Nodup ∧ (∀ i ∈ is, i < lvl) ∧
        List.Forall₂
          (fun u i ↦ ∃ (τ : SimpleType B), u = boundVarNormal B F V τ i lvl)
          args is

@[simp]
lemma isPatternNormal_lam (τ : SimpleType B) (body : NormalTerm B F V) :
    IsPatternNormal (.lam τ body) ↔ IsPatternNormal body := by simp [IsPatternNormal]

@[simp]
lemma isPatternNormal_neutral_const (c : F) (args : List (NormalTerm B F V)) :
    IsPatternNormal (.neutral (.const c) args) ↔ ∀ u ∈ args, IsPatternNormal u := by
  simp [IsPatternNormal]

@[simp]
lemma isPatternNormal_neutral_bvar (i : ℕ) (args : List (NormalTerm B F V)) :
    IsPatternNormal (.neutral (.bvar i) args) ↔ ∀ u ∈ args, IsPatternNormal u := by
  simp [IsPatternNormal]

@[simp]
lemma isPatternNormal_neutral_fvar (X : V) (args : List (NormalTerm B F V)) :
    IsPatternNormal (.neutral (.fvar X) args) ↔
      ∃ (lvl : ℕ) (is : List ℕ), is.Nodup ∧ (∀ i ∈ is, i < lvl) ∧
        List.Forall₂
          (fun u i ↦ ∃ (τ : SimpleType B), u = boundVarNormal B F V τ i lvl)
          args is := by
  simp [IsPatternNormal]

/-- A well-typed term `t` is a higher-order pattern if its $\eta$-long $\beta$-normal form
satisfies `IsPatternNormal`. -/
def IsHigherOrderPattern {sig : Signature B F V} {Γ : List (SimpleType B)}
    {t : Term B F V} {τ : SimpleType B} (ht : HasType sig Γ t τ) : Prop :=
  IsPatternNormal (etaLongBetaNorm ht)

private lemma boundVarNormal_eq_bvar_zero_imp {B : Type u} {F : Type v} {V : Type w}
    {τ : SimpleType B} {i lvl : ℕ} (hlt : i < lvl)
    (heq : (NormalTerm.neutral (.bvar 0) [] : NormalTerm B F V) =
      boundVarNormal B F V τ i lvl) :
    i = 0 := by
  cases τ with
  | base δ =>
    change (NormalTerm.neutral (.bvar 0) [] : NormalTerm B F V) =
      .neutral (.bvar (lvl - 1 - (lvl - 1 - i))) [] at heq
    injection heq with hhead
    injection hhead with hidx
    omega
  | arrow τ₁ τ₂ =>
    change (NormalTerm.neutral (.bvar 0) [] : NormalTerm B F V) = .lam τ₁ _ at heq
    cases heq

/-- The non-pattern `λ x. X(x, x)` violates `IsHigherOrderPattern`. -/
theorem not_isHigherOrderPattern_dup_bvar {B : Type u} {F : Type v} {V : Type w}
    {sig : Signature B F V} {X : V} {δ : B}
    (hX : sig.varType X = .base δ ⟹ .base δ ⟹ .base δ) :
    ¬ IsHigherOrderPattern
      (HasType.lam (.app (.app (hX ▸ HasType.fvar (sig := sig) (Γ := [.base δ]) (X := X))
        (.bvar (i := 0) rfl)) (.bvar (i := 0) rfl))) := by
  intro hp
  have hnorm :
      etaLongBetaNorm
          (HasType.lam (.app (.app (hX ▸ HasType.fvar (sig := sig) (Γ := [.base δ]) (X := X))
            (.bvar (i := 0) rfl)) (.bvar (i := 0) rfl))) =
        .lam (.base δ)
          (.neutral (.fvar X) [.neutral (.bvar 0) [], .neutral (.bvar 0) []]) := by
    rw [etaLongBetaNorm,
      (eval_spec _ (idSemEnv B F V [])).unique
        (.lam fun _ ↦
          .app (.app (hX ▸ EvalRel.fvar _) (.bvar (i := 0) rfl _)) (.bvar (i := 0) rfl _))]
    rfl
  rw [IsHigherOrderPattern, hnorm, isPatternNormal_lam, isPatternNormal_neutral_fvar] at hp
  rcases hp with ⟨lvl, is, hnodup, hlt, hrel⟩
  rcases hrel with _ | ⟨hi₁, hrel₁⟩
  rcases hrel₁ with _ | ⟨hi₂, hnil⟩
  cases hnil
  rename_i i₁ i₂
  obtain ⟨τ₁, hτ₁⟩ := hi₁
  obtain ⟨τ₂, hτ₂⟩ := hi₂
  have hz₁ := boundVarNormal_eq_bvar_zero_imp (hlt i₁ List.mem_cons_self) hτ₁
  have hz₂ := boundVarNormal_eq_bvar_zero_imp
    (hlt i₂ (List.mem_cons_of_mem _ List.mem_cons_self)) hτ₂
  exact (List.nodup_cons.mp hnodup).1 (hz₁.trans hz₂.symm ▸ List.mem_cons_self)

/-- Nipkow's pattern term representation (Section 2, $\eta$-expanded except free-variable
arguments are raw bound variables `bvar i`). -/
inductive NipkowTerm (B F V : Type*) : Type _
  | lam : SimpleType B → NipkowTerm B F V → NipkowTerm B F V
  | rigid : HeadAtom F V → List (NipkowTerm B F V) → NipkowTerm B F V
  | flex : V → List ℕ → NipkowTerm B F V
  deriving Repr

/-- Embed a `NipkowTerm` into a general `Term`. -/
def NipkowTerm.toTerm : NipkowTerm B F V → Term B F V
  | .lam τ body => Term.lam τ body.toTerm
  | .rigid h args => h.toTerm.apps (args.map NipkowTerm.toTerm)
  | .flex F xs => (Term.fvar F).apps (xs.map Term.bvar)

@[simp]
lemma NipkowTerm.toTerm_lam (τ : SimpleType B) (body : NipkowTerm B F V) :
    (NipkowTerm.lam τ body).toTerm = Term.lam τ body.toTerm := by
  simp [NipkowTerm.toTerm]

@[simp]
lemma NipkowTerm.toTerm_rigid (h : HeadAtom F V) (args : List (NipkowTerm B F V)) :
    (NipkowTerm.rigid h args).toTerm = h.toTerm.apps (args.map NipkowTerm.toTerm) := by
  simp [NipkowTerm.toTerm]

@[simp]
lemma NipkowTerm.toTerm_flex (X : V) (xs : List ℕ) :
    (NipkowTerm.flex (B := B) (F := F) X xs).toTerm = (Term.fvar X).apps (xs.map Term.bvar) := by
  simp [NipkowTerm.toTerm]

/-- Pattern condition on `NipkowTerm`: rigid heads have pattern arguments, and every flexible
head `flex F xs` has pairwise distinct bound-variable arguments `xs.Nodup`. -/
def NipkowTerm.IsPattern : NipkowTerm B F V → Prop
  | .lam _ body => body.IsPattern
  | .rigid h args => IsRigid h ∧ ∀ u ∈ args, u.IsPattern
  | .flex _ xs => xs.Nodup

/-- Structural size of a `NipkowTerm`. -/
def NipkowTerm.size : NipkowTerm B F V → ℕ
  | .lam _ body => 1 + body.size
  | .rigid _ args => 1 + (args.map NipkowTerm.size).sum
  | .flex _ xs => 1 + xs.length

/-- Every `NipkowTerm` has positive size. -/
@[simp]
lemma NipkowTerm.size_pos (t : NipkowTerm B F V) : 0 < t.size := by
  cases t <;> simp [NipkowTerm.size]

/-- Free variables of a `NipkowTerm`. -/
def NipkowTerm.fv [DecidableEq V] : NipkowTerm B F V → Finset V
  | .lam _ body => body.fv
  | .rigid h args => h.fv ∪ args.foldr (fun a acc ↦ a.fv ∪ acc) ∅
  | .flex F _ => {F}

/-- Typing judgement for `NipkowTerm`. -/
inductive NipkowTerm.WellTyped (sig : Signature B F V) :
    List (SimpleType B) → (t : NipkowTerm B F V) → SimpleType B → Prop
  | lam {Γ : List (SimpleType B)} {τ₁ τ₂ : SimpleType B} {body : NipkowTerm B F V}
      (h : NipkowTerm.WellTyped sig (τ₁ :: Γ) body τ₂) :
      NipkowTerm.WellTyped sig Γ (.lam τ₁ body) (τ₁ ⟹ τ₂)
  | rigid {Γ : List (SimpleType B)} {h : HeadAtom F V} {τs : List (SimpleType B)} {δ : B}
      {args : List (NipkowTerm B F V)}
      (hr : IsRigid h)
      (hh : h.hasType sig Γ (mkArrow τs (.base δ)))
      (hlen : args.length = τs.length)
      (hargs : ∀ (k : ℕ) (hk : k < args.length),
        NipkowTerm.WellTyped sig Γ args[k] (τs[k]'(hlen ▸ hk))) :
      NipkowTerm.WellTyped sig Γ (.rigid h args) (.base δ)
  | flex {Γ : List (SimpleType B)} {F : V} {τs : List (SimpleType B)} {δ : B} {xs : List ℕ}
      (hF : sig.varType F = mkArrow τs (.base δ))
      (hlen : xs.length = τs.length)
      (hxs : ∀ (k : ℕ) (hk : k < xs.length), Γ[xs[k]]? = some (τs[k]'(hlen ▸ hk))) :
      NipkowTerm.WellTyped sig Γ (.flex F xs) (.base δ)

/-- Every well-typed `NipkowTerm` embeds to a well-typed `Term` of the same type. -/
theorem NipkowTerm.WellTyped.toTerm_hasType {sig : Signature B F V} {Γ : List (SimpleType B)}
    {t : NipkowTerm B F V} {τ : SimpleType B} (ht : NipkowTerm.WellTyped sig Γ t τ) :
    HasType sig Γ t.toTerm τ := by
  induction ht with
  | lam _ ih =>
    rw [NipkowTerm.toTerm_lam]
    exact HasType.lam ih
  | @rigid Γ ha τs δ args _ hh hlen _ ih =>
    rw [NipkowTerm.toTerm_rigid]
    refine HasType.apps (HeadAtom.hasType_toTerm hh) ?_
    rw [List.forall₂_iff_get]
    refine ⟨by simp [hlen], fun k hk₁ hk₂ ↦ ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map]
    exact ih k (by simpa using hk₁)
  | @flex Γ F τs δ xs hF hlen hxs =>
    rw [NipkowTerm.toTerm_flex]
    refine HasType.apps (hF ▸ HasType.fvar) ?_
    rw [List.forall₂_iff_get]
    refine ⟨by simp [hlen], fun k hk₁ hk₂ ↦ ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map]
    exact HasType.bvar (hxs k (by simpa using hk₁))

end NormalTerms

end Papers.arxiv_2507_13208
