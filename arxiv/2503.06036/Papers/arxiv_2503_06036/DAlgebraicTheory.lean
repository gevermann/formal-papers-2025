module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengyu Zhou, Qingguo Li, "Some Consistent
   Power Constructions", arXiv:2503.06036, https://arxiv.org/abs/2503.06036. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Order.Category.PartOrd
public import Papers.arxiv_2503_06036.DomainTheory

import Mathlib.Basic.ENNReal.Operations

/-!
# D-Algebraic Theories and Order Bound Systems

Formalizes Section 2.2 (`main.tex:147-264`) of Zhou and Li, *Some Consistent Power Constructions*
(`arXiv:2503.06036`): $D$-algebraic theories $\mathbb{T}$, dcpo $\mathbb{T}$-algebras and their
homomorphisms, order bound systems $\Omega$, order bound dcpo $\mathbb{T}$-algebras
$\mathbf{DCPO}(\mathbb{T}, \Omega)$, the dcpo cone theory $\mathbb{C}$, and the comparison of
order bounds $\Omega^+_1, \Omega^+_2, \Omega^+_3$.

## Main definitions

- `Papers.arxiv_2503_06036.DSignature`, `Papers.arxiv_2503_06036.DTerm`,
  `Papers.arxiv_2503_06036.DLaw`, `Papers.arxiv_2503_06036.DTheory`: $D$-algebraic theories
  (`main.tex:152-161`).
- `Papers.arxiv_2503_06036.DerivesLe`: inequational deduction from $\Lambda$ and monotonicity of
  operations (`main.tex:241`).
- `Papers.arxiv_2503_06036.DcpoAlgebra`, `Papers.arxiv_2503_06036.DcpoAlgebraHom`:
  dcpo $\mathbb{T}$-algebras and homomorphisms (`main.tex:185-204`).
- `Papers.arxiv_2503_06036.OrderBound`, `Papers.arxiv_2503_06036.OrderBoundSystem`:
  order bound functors $\mathbf{POS} \to \mathbf{SET}$ and systems (`main.tex:210-224`).
- `Papers.arxiv_2503_06036.PartialScottContinuous`, `Papers.arxiv_2503_06036.Obda`,
  `Papers.arxiv_2503_06036.ObdaHom`: order bound dcpo $\mathbb{T}$-algebras and homomorphisms
  (`main.tex:232-252`).
- `Papers.arxiv_2503_06036.coneTheory`: dcpo cone theory $\mathbb{C}$ (`main.tex:163-181`).
- `Papers.arxiv_2503_06036.upperConsistentBound`,
  `Papers.arxiv_2503_06036.lowerConsistentBound`,
  `Papers.arxiv_2503_06036.totalOrderBound`: the order bounds $\Omega^+_1, \Omega^+_2, \Omega^+_3$
  (`main.tex:256-264`).

## Main results

- `Papers.arxiv_2503_06036.obdaTotalEquivDcpoAlgebra`: equivalence between
  $\mathbf{DCPO}(\mathbb{T}, \Omega_{\mathrm{total}})$ and $\mathbf{DCPO}\mathbb{T}$
  (`main.tex:253-255`).
- `Papers.arxiv_2503_06036.orderBounds_pairwise_ne`: $\Omega^+_1, \Omega^+_2, \Omega^+_3$ are
  pairwise distinct functors.
- `Papers.arxiv_2503_06036.coneObdaLowerEquivTotal`: formalization-note result showing that
  because $0 \star x = \underline{0} \le 1 \star x = x$ forces $\underline{0}$ to be a least
  element in every $(\mathbb{C}, \Omega)$-algebra, $\Omega^+_2(L) = L \times L$ on every carrier,
  so $\mathbf{DCPO}(\mathbb{C}, \{\Omega^+_2\})$ is equivalent to
  $\mathbf{DCPO}(\mathbb{C}, \{\Omega^+_3\})$ and $\mathbf{DCPO}\mathbb{C}$.
- `Papers.arxiv_2503_06036.exists_upperConsistentCone_carrier_not_total`: witness that
  $\mathbf{DCPO}(\mathbb{C}, \{\Omega^+_1\})$ strictly extends $\mathbf{DCPO}\mathbb{C}$.
-/

public section

namespace Papers.arxiv_2503_06036

open Set CategoryTheory

universe w u v

section DTheory

/-- The signature of a $D$-algebraic theory: operator sets `Σ₀` and `Σ₁`, arities, fixed parameter
dcpos `M`, and slot assignment `θ : (g : Σ₁) → Fin (arity1 g) → Option M` (`none` denotes `*`,
`some m` denotes `m ∈ M`) (`main.tex:152-158`). -/
structure DSignature : Type (w + 1) where
  /-- Carrier-only operators `Σ₀`. -/
  Op0 : Type w
  /-- Mixed parameter/carrier operators `Σ₁`. -/
  Op1 : Type w
  /-- Arity of each operator in `Σ₀`. -/
  arity0 : Op0 → ℕ
  /-- Arity of each operator in `Σ₁`. -/
  arity1 : Op1 → ℕ
  /-- Index type for the fixed dcpos `M`. -/
  ParamIdx : Type w
  /-- Underlying carrier type of each fixed dcpo `m ∈ M`. -/
  ParamCarrier : ParamIdx → Type w
  /-- Partial order on each fixed dcpo `m ∈ M`. -/
  paramOrder : ∀ m : ParamIdx, PartialOrder (ParamCarrier m)
  /-- Dcpo property of each fixed dcpo `m ∈ M`. -/
  paramDcpo : ∀ m : ParamIdx, @IsDcpo (ParamCarrier m) (paramOrder m)
  /-- Slot typing `θ`: `none` means the carrier `*`, `some m` means fixed dcpo `m`. -/
  theta : (g : Op1) → Fin (arity1 g) → Option ParamIdx

attribute [instance] DSignature.paramOrder DSignature.paramDcpo

/-- Input tuple for a mixed operator `g ∈ Σ₁` on a carrier type `L`: fixed parameters on slots
where `θ g k = some m` and carrier elements on slots where `θ g k = none`. -/
@[ext]
structure Op1Input (S : DSignature.{w}) (L : Type u) (g : S.Op1) : Type (max w u) where
  /-- Fixed-dcpo parameter arguments. -/
  param : ∀ (k : Fin (S.arity1 g)) (m : S.ParamIdx), S.theta g k = some m → S.ParamCarrier m
  /-- Carrier arguments. -/
  carrier : ∀ (k : Fin (S.arity1 g)), S.theta g k = none → L

instance instPartialOrderOp1Input {S : DSignature.{w}} {L : Type u} [PartialOrder L] {g : S.Op1} :
    PartialOrder (Op1Input S L g) where
  le a b :=
    (∀ k m h, a.param k m h ≤ b.param k m h) ∧
    (∀ k h, a.carrier k h ≤ b.carrier k h)
  le_refl _ := ⟨fun _ _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
  le_trans _ _ _ hab hbc :=
    ⟨fun k m h ↦ (hab.1 k m h).trans (hbc.1 k m h),
     fun k h ↦ (hab.2 k h).trans (hbc.2 k h)⟩
  le_antisymm _ _ hab hba := by
    ext k m h
    · exact le_antisymm (hab.1 k m h) (hba.1 k m h)
    · exact le_antisymm (hab.2 k m) (hba.2 k m)

/-- `Op1Input S L g` is a dcpo whenever `L` is a dcpo (coordinatewise directed suprema). -/
instance instIsDcpoOp1Input {S : DSignature.{w}} {L : Type u} [PartialOrder L] [IsDcpo L]
    {g : S.Op1} : IsDcpo (Op1Input S L g) where
  directed_has_lub d hne hdir := by
    have hp : ∀ k m h, ∃ a : S.ParamCarrier m,
        IsLUB ((fun x : Op1Input S L g ↦ x.param k m h) '' d) a := fun k m h ↦
      IsDcpo.directed_has_lub (hne.image _)
        (directedOn_image.mpr (hdir.mono fun _ _ hle ↦ hle.1 k m h))
    have hc : ∀ k h, ∃ a : L,
        IsLUB ((fun x : Op1Input S L g ↦ x.carrier k h) '' d) a := fun k h ↦
      IsDcpo.directed_has_lub (hne.image _)
        (directedOn_image.mpr (hdir.mono fun _ _ hle ↦ hle.2 k h))
    refine ⟨⟨fun k m h ↦ (hp k m h).choose, fun k h ↦ (hc k h).choose⟩, ?_, ?_⟩
    · intro x hx
      exact ⟨fun k m h ↦ (hp k m h).choose_spec.1 ⟨x, hx, rfl⟩,
             fun k h ↦ (hc k h).choose_spec.1 ⟨x, hx, rfl⟩⟩
    · intro u hu
      exact ⟨fun k m h ↦ (hp k m h).choose_spec.2
        (by rintro _ ⟨x, hx, rfl⟩; exact (hu hx).1 k m h),
             fun k h ↦ (hc k h).choose_spec.2
        (by rintro _ ⟨x, hx, rfl⟩; exact (hu hx).2 k h)⟩

/-- Apply a map `h : L → M` to the carrier slots of an `Op1Input`, leaving fixed parameters
unchanged (`main.tex:202`). -/
@[expose] def Op1Input.map {S : DSignature.{w}} {L M : Type*} {g : S.Op1} (h : L → M)
    (x : Op1Input S L g) : Op1Input S M g where
  param := x.param
  carrier k hk := h (x.carrier k hk)

/-- `Op1Input.map` is monotone when `h` is monotone. -/
theorem Op1Input.map_mono {S : DSignature.{w}} {L M : Type*} [PartialOrder L] [PartialOrder M]
    {g : S.Op1} {h : L → M} (hh : Monotone h) : Monotone (Op1Input.map (S := S) (g := g) h) :=
  fun _ _ hle ↦ ⟨hle.1, fun k hk ↦ hh (hle.2 k hk)⟩

/-- `Op1Input.map` is Scott continuous when `h` is Scott continuous. -/
theorem Op1Input.map_scottContinuous {S : DSignature.{w}} {L M : Type*} [PartialOrder L]
    [PartialOrder M] {g : S.Op1} {h : L → M} (hh : ScottContinuous h) :
    ScottContinuous (Op1Input.map (S := S) (g := g) h) := by
  intro d hne hdir a ha
  refine ⟨fun y hy ↦ ?_, fun u hu ↦ ?_⟩
  · rcases hy with ⟨x, hx, rfl⟩
    exact Op1Input.map_mono hh.monotone (ha.1 hx)
  · refine ⟨fun k m hk ↦ ?_, fun k hk ↦ ?_⟩
    · have hlub : IsLUB ((fun x : Op1Input S L g ↦ x.param k m hk) '' d) (a.param k m hk) := by
        refine ⟨by rintro _ ⟨x, hx, rfl⟩; exact (ha.1 hx).1 k m hk, fun b hb ↦ ?_⟩
        classical
        let u' : Op1Input S L g :=
          ⟨fun k' m' hk' ↦ if hkk : k' = k then
            (by subst hkk; cases hk.symm.trans hk'; exact b) else a.param k' m' hk',
           a.carrier⟩
        have hu' : ∀ x ∈ d, x ≤ u' := fun x hx ↦ ⟨fun k' m' hk' ↦ by
          dsimp [u']
          split_ifs with hkk
          · subst hkk; cases hk.symm.trans hk'; exact hb ⟨x, hx, rfl⟩
          · exact (ha.1 hx).1 k' m' hk', fun k' hk' ↦ (ha.1 hx).2 k' hk'⟩
        simpa [u'] using (ha.2 hu').1 k m hk
      exact hlub.2 (by rintro _ ⟨x, hx, rfl⟩; exact (hu ⟨x, hx, rfl⟩).1 k m hk)
    · have hlub : IsLUB ((fun x : Op1Input S L g ↦ x.carrier k hk) '' d) (a.carrier k hk) := by
        refine ⟨by rintro _ ⟨x, hx, rfl⟩; exact (ha.1 hx).2 k hk, fun b hb ↦ ?_⟩
        classical
        let u' : Op1Input S L g :=
          ⟨a.param, fun k' hk' ↦ if k' = k then b else a.carrier k' hk'⟩
        have hu' : ∀ x ∈ d, x ≤ u' := fun x hx ↦ ⟨fun k' m' hk' ↦ (ha.1 hx).1 k' m' hk',
          fun k' hk' ↦ by
            dsimp [u']
            split_ifs with hkk
            · subst hkk; exact hb ⟨x, hx, rfl⟩
            · exact (ha.1 hx).2 k' hk'⟩
        simpa [u'] using (ha.2 hu').2 k hk
      have hh' := hh (hne.image _)
        (directedOn_image.mpr (hdir.mono fun _ _ hle ↦ hle.2 k hk)) hlub
      exact hh'.2 (by rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact (hu ⟨x, hx, rfl⟩).2 k hk)

/-- Terms over a $D$-algebraic signature `S` built from carrier variables, operators in `Σ₀`,
and mixed operators in `Σ₁` with fixed parameter arguments from `M` (`main.tex:159`). -/
inductive DTerm (S : DSignature.{w}) : Type w where
  /-- Carrier variable `x_n`. -/
  | var : ℕ → DTerm S
  /-- Application of `f ∈ Σ₀` to `|f|` subterms. -/
  | op0 : (f : S.Op0) → (Fin (S.arity0 f) → DTerm S) → DTerm S
  /-- Application of `g ∈ Σ₁` to parameter values and carrier subterms. -/
  | op1 : (g : S.Op1) →
      (∀ (k : Fin (S.arity1 g)) (m : S.ParamIdx), S.theta g k = some m → S.ParamCarrier m) →
      (∀ (k : Fin (S.arity1 g)), S.theta g k = none → DTerm S) →
      DTerm S

/-- Simultaneous substitution of carrier variables in a `DTerm`. -/
@[expose] def DTerm.subst {S : DSignature.{w}} (σ : ℕ → DTerm S) : DTerm S → DTerm S
  | .var n => σ n
  | .op0 f args => .op0 f fun k ↦ (args k).subst σ
  | .op1 g pvals subs => .op1 g pvals fun k hk ↦ (subs k hk).subst σ

/-- Substitution on a variable term. -/
@[simp] theorem DTerm.subst_var_apply {S : DSignature.{w}} (σ : ℕ → DTerm S) (n : ℕ) :
    (DTerm.var n).subst σ = σ n := rfl

/-- Substitution distributes over `Σ₀` operators. -/
@[simp] theorem DTerm.subst_op0 {S : DSignature.{w}} (σ : ℕ → DTerm S) (f : S.Op0)
    (args : Fin (S.arity0 f) → DTerm S) :
    (DTerm.op0 f args).subst σ = .op0 f fun k ↦ (args k).subst σ := rfl

/-- Substitution distributes over `Σ₁` operators. -/
@[simp] theorem DTerm.subst_op1 {S : DSignature.{w}} (σ : ℕ → DTerm S) (g : S.Op1)
    (pvals : ∀ (k : Fin (S.arity1 g)) (m : S.ParamIdx), S.theta g k = some m → S.ParamCarrier m)
    (subs : ∀ (k : Fin (S.arity1 g)), S.theta g k = none → DTerm S) :
    (DTerm.op1 g pvals subs).subst σ = .op1 g pvals fun k hk ↦ (subs k hk).subst σ := rfl

/-- Identity substitution leaves every `DTerm` unchanged. -/
theorem DTerm.subst_var {S : DSignature.{w}} (t : DTerm S) : t.subst DTerm.var = t := by
  induction t with
  | var => rfl
  | op0 f args ih => simp only [DTerm.subst]; congr 1; ext k; exact ih k
  | op1 g pvals subs ih => simp only [DTerm.subst]; congr 1; funext k hk; exact ih k hk

/-- A law in a $D$-algebraic theory: either an equation `e₁ = e₂` or an inequation `e₁ ⊑ e₂`
(`main.tex:159`). -/
inductive DLaw (S : DSignature.{w}) : Type w where
  /-- Equational law `e₁ = e₂`. -/
  | eq : DTerm S → DTerm S → DLaw S
  /-- Inequational law `e₁ ⊑ e₂`. -/
  | le : DTerm S → DTerm S → DLaw S

/-- A $D$-algebraic theory `𝕋 = (Σ₀, Σ₁, |·|, M, θ, Λ)` (`main.tex:152-161`). -/
structure DTheory : Type (w + 1) extends DSignature.{w} where
  /-- The set `Λ` of equational and inequational laws. -/
  laws : Set (DLaw toDSignature)

/-- Inequational deduction `DerivesLe T t₁ t₂`: `t₁ ⊑ t₂` is deducible from the laws `T.laws`
and order-preservation of all operations in `Σ₀` and `Σ₁` (`main.tex:241`). -/
inductive DerivesLe (T : DTheory.{w}) :
    DTerm T.toDSignature → DTerm T.toDSignature → Prop where
  /-- Reflexivity. -/
  | refl (t : DTerm T.toDSignature) : DerivesLe T t t
  /-- Transitivity. -/
  | trans {t₁ t₂ t₃} : DerivesLe T t₁ t₂ → DerivesLe T t₂ t₃ → DerivesLe T t₁ t₃
  /-- Instantiation of an inequational law `e₁ ⊑ e₂ ∈ Λ`. -/
  | law_le {e₁ e₂} : DLaw.le e₁ e₂ ∈ T.laws → ∀ σ, DerivesLe T (e₁.subst σ) (e₂.subst σ)
  /-- Forward instantiation of an equational law `e₁ = e₂ ∈ Λ`. -/
  | law_eq_left {e₁ e₂} : DLaw.eq e₁ e₂ ∈ T.laws → ∀ σ, DerivesLe T (e₁.subst σ) (e₂.subst σ)
  /-- Reverse instantiation of an equational law `e₁ = e₂ ∈ Λ`. -/
  | law_eq_right {e₁ e₂} : DLaw.eq e₁ e₂ ∈ T.laws → ∀ σ, DerivesLe T (e₂.subst σ) (e₁.subst σ)
  /-- Monotonicity of operators in `Σ₀`. -/
  | cong_op0 (f : T.Op0) {a b : Fin (T.arity0 f) → DTerm T.toDSignature} :
      (∀ k, DerivesLe T (a k) (b k)) → DerivesLe T (.op0 f a) (.op0 f b)
  /-- Monotonicity of operators in `Σ₁` in both parameter and carrier arguments. -/
  | cong_op1 (g : T.Op1)
      {pa pb : ∀ k m, T.theta g k = some m → T.ParamCarrier m}
      {sa sb : ∀ k, T.theta g k = none → DTerm T.toDSignature} :
      (∀ k m h, pa k m h ≤ pb k m h) →
      (∀ k h, DerivesLe T (sa k h) (sb k h)) →
      DerivesLe T (.op1 g pa sa) (.op1 g pb sb)

/-- Equational deduction `DerivesEq T t₁ t₂`: both `t₁ ⊑ t₂` and `t₂ ⊑ t₁` are deducible. -/
@[expose] def DerivesEq (T : DTheory.{w}) (t₁ t₂ : DTerm T.toDSignature) : Prop :=
  DerivesLe T t₁ t₂ ∧ DerivesLe T t₂ t₁

/-- `DerivesEq` is reflexive. -/
theorem DerivesEq.refl {T : DTheory.{w}} (t : DTerm T.toDSignature) : DerivesEq T t t :=
  ⟨.refl t, .refl t⟩

/-- `DerivesEq` is symmetric. -/
theorem DerivesEq.symm {T : DTheory.{w}} {t₁ t₂} (h : DerivesEq T t₁ t₂) : DerivesEq T t₂ t₁ :=
  ⟨h.2, h.1⟩

/-- `DerivesEq` is transitive. -/
theorem DerivesEq.trans {T : DTheory.{w}} {t₁ t₂ t₃} (h₁ : DerivesEq T t₁ t₂)
    (h₂ : DerivesEq T t₂ t₃) : DerivesEq T t₁ t₃ :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- `DerivesEq` from a law in `T.laws`. -/
theorem DerivesEq.of_law {T : DTheory.{w}} {e₁ e₂} (h : DLaw.eq e₁ e₂ ∈ T.laws) (σ) :
    DerivesEq T (e₁.subst σ) (e₂.subst σ) :=
  ⟨.law_eq_left h σ, .law_eq_right h σ⟩

/-- `DerivesEq` congruence for `op0`. -/
theorem DerivesEq.cong_op0 {T : DTheory.{w}} (f : T.Op0)
    {a b : Fin (T.arity0 f) → DTerm T.toDSignature} (h : ∀ k, DerivesEq T (a k) (b k)) :
    DerivesEq T (.op0 f a) (.op0 f b) :=
  ⟨.cong_op0 f fun k ↦ (h k).1, .cong_op0 f fun k ↦ (h k).2⟩

/-- `DerivesEq` congruence for `op1` (with fixed parameters). -/
theorem DerivesEq.cong_op1 {T : DTheory.{w}} (g : T.Op1)
    (p : ∀ k m, T.theta g k = some m → T.ParamCarrier m)
    {sa sb : ∀ k, T.theta g k = none → DTerm T.toDSignature}
    (h : ∀ k hk, DerivesEq T (sa k hk) (sb k hk)) :
    DerivesEq T (.op1 g p sa) (.op1 g p sb) :=
  ⟨.cong_op1 g (fun _ _ _ ↦ le_rfl) fun k hk ↦ (h k hk).1,
   .cong_op1 g (fun _ _ _ ↦ le_rfl) fun k hk ↦ (h k hk).2⟩

/-- Substitution preserves `DerivesLe`. -/
theorem DerivesLe.subst {T : DTheory.{w}} {t₁ t₂ : DTerm T.toDSignature}
    (h : DerivesLe T t₁ t₂) (τ : ℕ → DTerm T.toDSignature) :
    DerivesLe T (t₁.subst τ) (t₂.subst τ) := by
  have hcomp : ∀ (σ : ℕ → DTerm T.toDSignature) (e : DTerm T.toDSignature),
      (e.subst σ).subst τ = e.subst (fun n ↦ (σ n).subst τ) := by
    intro σ e
    induction e with
    | var n => rfl
    | op0 f args ih => simp only [DTerm.subst]; congr 1; ext k; exact ih k
    | op1 g pvals subs ih => simp only [DTerm.subst]; congr 1; funext k hk; exact ih k hk
  induction h with
  | refl => exact .refl _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | law_le hl σ => rw [hcomp, hcomp]; exact .law_le hl _
  | law_eq_left hl σ => rw [hcomp, hcomp]; exact .law_eq_left hl _
  | law_eq_right hl σ => rw [hcomp, hcomp]; exact .law_eq_right hl _
  | cong_op0 f _ ih => exact .cong_op0 f ih
  | cong_op1 g hp _ ih => exact .cong_op1 g hp ih

end DTheory

section TotalAlgebras

/-- Total evaluation of a `DTerm` given total interpretations of `Σ₀` and `Σ₁`. -/
@[expose] def evalTotal {S : DSignature.{w}} {L : Type u}
    (op0 : ∀ f : S.Op0, (Fin (S.arity0 f) → L) → L)
    (op1 : ∀ g : S.Op1, Op1Input S L g → L)
    (ρ : ℕ → L) : DTerm S → L
  | .var n => ρ n
  | .op0 f args => op0 f fun k ↦ evalTotal op0 op1 ρ (args k)
  | .op1 g pvals subs => op1 g ⟨pvals, fun k hk ↦ evalTotal op0 op1 ρ (subs k hk)⟩

/-- Total evaluation of a variable term. -/
@[simp] theorem evalTotal_var {S : DSignature.{w}} {L : Type u}
    (op0 : ∀ f : S.Op0, (Fin (S.arity0 f) → L) → L)
    (op1 : ∀ g : S.Op1, Op1Input S L g → L) (ρ : ℕ → L) (n : ℕ) :
    evalTotal op0 op1 ρ (.var n) = ρ n := rfl

/-- Total evaluation of a `Σ₀` operator term. -/
@[simp] theorem evalTotal_op0 {S : DSignature.{w}} {L : Type u}
    (op0 : ∀ f : S.Op0, (Fin (S.arity0 f) → L) → L)
    (op1 : ∀ g : S.Op1, Op1Input S L g → L) (ρ : ℕ → L) (f : S.Op0)
    (args : Fin (S.arity0 f) → DTerm S) :
    evalTotal op0 op1 ρ (.op0 f args) = op0 f fun k ↦ evalTotal op0 op1 ρ (args k) := rfl

/-- Total evaluation of a `Σ₁` operator term. -/
@[simp] theorem evalTotal_op1 {S : DSignature.{w}} {L : Type u}
    (op0 : ∀ f : S.Op0, (Fin (S.arity0 f) → L) → L)
    (op1 : ∀ g : S.Op1, Op1Input S L g → L) (ρ : ℕ → L) (g : S.Op1)
    (pvals : ∀ (k : Fin (S.arity1 g)) (m : S.ParamIdx), S.theta g k = some m → S.ParamCarrier m)
    (subs : ∀ (k : Fin (S.arity1 g)), S.theta g k = none → DTerm S) :
    evalTotal op0 op1 ρ (.op1 g pvals subs) =
      op1 g ⟨pvals, fun k hk ↦ evalTotal op0 op1 ρ (subs k hk)⟩ := rfl

/-- Substitution lemma for `evalTotal`. -/
theorem evalTotal_subst {S : DSignature.{w}} {L : Type u}
    (op0 : ∀ f : S.Op0, (Fin (S.arity0 f) → L) → L)
    (op1 : ∀ g : S.Op1, Op1Input S L g → L)
    (ρ : ℕ → L) (σ : ℕ → DTerm S) (t : DTerm S) :
    evalTotal op0 op1 ρ (t.subst σ) = evalTotal op0 op1 (fun n ↦ evalTotal op0 op1 ρ (σ n)) t := by
  induction t with
  | var n => rfl
  | op0 f args ih => simp only [DTerm.subst, evalTotal]; congr 1; ext k; exact ih k
  | op1 g pvals subs ih =>
    simp only [DTerm.subst, evalTotal]; congr 1; ext k hk
    · rfl
    · exact ih k hk

/-- A dcpo `𝕋`-algebra `(L, i)` (`main.tex:185-194`): a carrier dcpo `L` with Scott-continuous
interpretations of all operators in `Σ₀` and `Σ₁` obeying all laws in `𝕋.laws`. -/
structure DcpoAlgebra (T : DTheory.{w}) (L : Type u) [PartialOrder L] [IsDcpo L] where
  /-- Interpretation of `f ∈ Σ₀`. -/
  op0 : ∀ f : T.Op0, (Fin (T.arity0 f) → L) → L
  /-- Scott continuity of each `op0 f`. -/
  op0_scott : ∀ f : T.Op0, ScottContinuous (op0 f)
  /-- Interpretation of `g ∈ Σ₁`. -/
  op1 : ∀ g : T.Op1, Op1Input T.toDSignature L g → L
  /-- Scott continuity of each `op1 g`. -/
  op1_scott : ∀ g : T.Op1, ScottContinuous (op1 g)
  /-- Validity of every law in `T.laws` under every variable assignment. -/
  obeys_laws : ∀ ⦃l : DLaw T.toDSignature⦄, l ∈ T.laws → ∀ ρ : ℕ → L,
    match l with
    | .eq e₁ e₂ => evalTotal op0 op1 ρ e₁ = evalTotal op0 op1 ρ e₂
    | .le e₁ e₂ => evalTotal op0 op1 ρ e₁ ≤ evalTotal op0 op1 ρ e₂

/-- Soundness of `DerivesLe` in every total dcpo `𝕋`-algebra. -/
theorem DcpoAlgebra.evalTotal_mono_of_derivesLe {T : DTheory.{w}} {L : Type u} [PartialOrder L]
    [IsDcpo L] (A : DcpoAlgebra T L) {t₁ t₂ : DTerm T.toDSignature}
    (h : DerivesLe T t₁ t₂) (ρ : ℕ → L) :
    evalTotal A.op0 A.op1 ρ t₁ ≤ evalTotal A.op0 A.op1 ρ t₂ := by
  induction h with
  | refl => exact le_rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | law_le hl _ => rw [evalTotal_subst, evalTotal_subst]; exact A.obeys_laws hl _
  | law_eq_left hl _ => rw [evalTotal_subst, evalTotal_subst]; exact le_of_eq (A.obeys_laws hl _)
  | law_eq_right hl _ =>
    rw [evalTotal_subst, evalTotal_subst]; exact le_of_eq (A.obeys_laws hl _).symm
  | cong_op0 f _ ih => exact (A.op0_scott f).monotone fun k ↦ ih k
  | cong_op1 g hp _ ih => exact (A.op1_scott g).monotone ⟨hp, fun k hk ↦ ih k hk⟩

/-- A homomorphism between dcpo `𝕋`-algebras (`main.tex:198-204`). -/
@[ext]
structure DcpoAlgebraHom {T : DTheory.{w}} {X Y : Type u} [PartialOrder X] [IsDcpo X]
    [PartialOrder Y] [IsDcpo Y] (A : DcpoAlgebra T X) (B : DcpoAlgebra T Y) where
  /-- Underlying function. -/
  toFun : X → Y
  /-- Scott continuity. -/
  scottContinuous : ScottContinuous toFun
  /-- Preservation of `Σ₀` operations. -/
  map_op0 : ∀ (f : T.Op0) (x : Fin (T.arity0 f) → X),
    toFun (A.op0 f x) = B.op0 f (toFun ∘ x)
  /-- Preservation of `Σ₁` operations. -/
  map_op1 : ∀ (g : T.Op1) (x : Op1Input T.toDSignature X g),
    toFun (A.op1 g x) = B.op1 g (x.map toFun)

instance {T : DTheory.{w}} {X Y : Type u} [PartialOrder X] [IsDcpo X] [PartialOrder Y] [IsDcpo Y]
    {A : DcpoAlgebra T X} {B : DcpoAlgebra T Y} : FunLike (DcpoAlgebraHom A B) X Y where
  coe h := h.toFun
  coe_injective h₁ h₂ heq := by cases h₁; cases h₂; congr

end TotalAlgebras

section OrderBoundSystem

/-- An order bound `Ω^f` of arity `n` (`main.tex:210-224`): a subfunctor of `U ∘ ∏^n : POS → SET`
picking a subset `Ω^f(P) ⊆ P^n` preserved by every order-preserving map. -/
@[ext]
structure OrderBound (n : ℕ) : Type (u + 1) where
  /-- Subset `Ω^f(P) ⊆ (Fin n → P)` for each poset `P`. -/
  pred : ∀ (P : Type u) [PartialOrder P], Set (Fin n → P)
  /-- Functoriality: monotone maps preserve `pred`. -/
  map_mem : ∀ {P Q : Type u} [PartialOrder P] [PartialOrder Q] {h : P → Q},
    Monotone h → ∀ ⦃x : Fin n → P⦄, x ∈ pred P → (h ∘ x) ∈ pred Q

/-- Every `OrderBound n` defines a functor `PartOrd.{u} ⥤ Type u` whose action on morphisms is the
restriction and co-restriction of `∏^n h` (`main.tex:212-221`). -/
def OrderBound.toFunctor {n : ℕ} (Ω : OrderBound.{u} n) : PartOrd.{u} ⥤ Type u where
  obj P := { x : Fin n → P // x ∈ Ω.pred P }
  map {_ _} h := TypeCat.ofHom fun x ↦ ⟨h.hom ∘ x.1, Ω.map_mem h.hom.monotone x.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Remark `UoDFuctors` (`main.tex:226-230`): the total order bound `U ∘ ∏^n` selecting all
`n`-tuples. -/
@[expose] def totalOrderBound (n : ℕ) : OrderBound.{u} n where
  pred _ _ := Set.univ
  map_mem _ _ _ := trivial

/-- An order bound system `Ω` of a $D$-algebraic theory `𝕋` assigns an order bound `Ω^f` to each
operator `f ∈ Σ₀` (`main.tex:210-224`). -/
structure OrderBoundSystem (S : DSignature.{w}) : Type (max w (u + 1)) where
  /-- Order bound `Ω^f` for each `f ∈ Σ₀`. -/
  bound : ∀ f : S.Op0, OrderBound.{u} (S.arity0 f)

/-- The total order bound system assigning `totalOrderBound |f|` to every `f ∈ Σ₀`
(`main.tex:253-255`). -/
@[expose] def totalOrderBoundSystem (S : DSignature.{w}) : OrderBoundSystem.{w, u} S where
  bound f := totalOrderBound (S.arity0 f)

/-- Partial Scott continuity (`main.tex:239`): a partial operation defined on `D ⊆ P` preserves
suprema of nonempty directed subsets `d ⊆ D` whose supremum `a` also lies in `D`. -/
@[expose] def PartialScottContinuous {P Q : Type*} [PartialOrder P] [PartialOrder Q] (D : Set P)
    (f : ∀ x : P, x ∈ D → Q) : Prop :=
  ∀ ⦃d : Set P⦄ (hd : d ⊆ D), d.Nonempty → DirectedOn (· ≤ ·) d →
    ∀ ⦃a : P⦄ (ha : a ∈ D), IsLUB d a →
      IsLUB { q : Q | ∃ x, ∃ hx : x ∈ d, f x (hd hx) = q } (f a ha)

/-- A partially Scott-continuous operation is monotone on its domain `D`. -/
theorem PartialScottContinuous.monotone {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    {D : Set P} {f : ∀ x : P, x ∈ D → Q} (hf : PartialScottContinuous D f)
    {x y : P} (hx : x ∈ D) (hy : y ∈ D) (hxy : x ≤ y) : f x hx ≤ f y hy := by
  have hsub : ({x, y} : Set P) ⊆ D := by
    intro z hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  have hlub : IsLUB ({x, y} : Set P) y := by
    refine ⟨fun z hz ↦ ?_, fun _ hu ↦ hu (Or.inr rfl)⟩
    rcases hz with rfl | rfl
    · exact hxy
    · exact le_rfl
  exact (hf hsub ⟨x, Or.inl rfl⟩ (directedOn_pair hxy) hy hlub).1 ⟨x, Or.inl rfl, rfl⟩

/-- Partial evaluation relation `EvalRel Ω op0 op1 ρ t v`: term `t` is defined at assignment `ρ`
(every `op0` application lies in `Ω.bound f L`) and evaluates to `v` (`main.tex:241`). -/
inductive EvalRel {S : DSignature.{w}} {L : Type u} [PartialOrder L]
    (Ω : OrderBoundSystem.{w, u} S)
    (op0 : ∀ (f : S.Op0) (x : Fin (S.arity0 f) → L), x ∈ (Ω.bound f).pred L → L)
    (op1 : ∀ g : S.Op1, Op1Input S L g → L)
    (ρ : ℕ → L) : DTerm S → L → Prop where
  /-- Carrier variable evaluation. -/
  | var (n : ℕ) : EvalRel Ω op0 op1 ρ (.var n) (ρ n)
  /-- Partial `Σ₀`-operator evaluation when all subterms evaluate and the tuple lies in `Ω^f(L)`. -/
  | op0 (f : S.Op0) (args : Fin (S.arity0 f) → DTerm S) (vals : Fin (S.arity0 f) → L)
      (hargs : ∀ k, EvalRel Ω op0 op1 ρ (args k) (vals k))
      (hmem : vals ∈ (Ω.bound f).pred L) :
      EvalRel Ω op0 op1 ρ (.op0 f args) (op0 f vals hmem)
  /-- Total `Σ₁`-operator evaluation when all carrier subterms evaluate. -/
  | op1 (g : S.Op1)
      (pvals : ∀ k m, S.theta g k = some m → S.ParamCarrier m)
      (subs : ∀ k, S.theta g k = none → DTerm S)
      (cvals : ∀ k, S.theta g k = none → L)
      (hsubs : ∀ k hk, EvalRel Ω op0 op1 ρ (subs k hk) (cvals k hk)) :
      EvalRel Ω op0 op1 ρ (.op1 g pvals subs) (op1 g ⟨pvals, cvals⟩)

/-- `EvalRel` is deterministic: every term evaluates to at most one value. -/
theorem EvalRel.unique {S : DSignature.{w}} {L : Type u} [PartialOrder L]
    {Ω : OrderBoundSystem.{w, u} S}
    {op0 : ∀ (f : S.Op0) (x : Fin (S.arity0 f) → L), x ∈ (Ω.bound f).pred L → L}
    {op1 : ∀ g : S.Op1, Op1Input S L g → L}
    {ρ : ℕ → L} {t : DTerm S} {v₁ v₂ : L}
    (h₁ : EvalRel Ω op0 op1 ρ t v₁) (h₂ : EvalRel Ω op0 op1 ρ t v₂) : v₁ = v₂ := by
  induction h₁ generalizing v₂ with
  | var => cases h₂; rfl
  | op0 f args vals _ _ ih =>
    cases h₂ with
    | op0 _ _ vals₂ hargs₂ _ =>
      have hvals : vals = vals₂ := funext fun k ↦ ih k (hargs₂ k)
      subst hvals; rfl
  | op1 g pvals subs cvals _ ih =>
    cases h₂ with
    | op1 _ _ _ cvals₂ hsubs₂ =>
      have hc : cvals = cvals₂ := funext fun k ↦ funext fun hk ↦ ih k hk (hsubs₂ k hk)
      subst hc; rfl

/-- Definition `Obda` (`main.tex:232-252`): an order bound dcpo `𝕋`-algebra `(L, i)` in
`DCPO(𝕋, Ω)`. -/
structure Obda (T : DTheory.{w}) (Ω : OrderBoundSystem.{w, u} T.toDSignature)
    (L : Type u) [PartialOrder L] [IsDcpo L] where
  /-- Partial interpretation of `f ∈ Σ₀` on `Ω^f(L)`. -/
  op0 : ∀ (f : T.Op0) (x : Fin (T.arity0 f) → L), x ∈ (Ω.bound f).pred L → L
  /-- Partial Scott continuity of `op0 f` (`main.tex:239`). -/
  op0_scott : ∀ f : T.Op0, PartialScottContinuous ((Ω.bound f).pred L) (op0 f)
  /-- Scott-continuous interpretation of `g ∈ Σ₁` (`main.tex:240`). -/
  op1 : ∀ g : T.Op1, Op1Input T.toDSignature L g → L
  /-- Scott continuity of `op1 g`. -/
  op1_scott : ∀ g : T.Op1, ScottContinuous (op1 g)
  /-- Skipped obeying the laws (`main.tex:241`): every derived inequality `t₁ ⊑ t₂` holds
  whenever both sides are defined in `(L, i)`. -/
  skipped_laws : ∀ ⦃t₁ t₂ : DTerm T.toDSignature⦄, DerivesLe T t₁ t₂ →
    ∀ (ρ : ℕ → L) ⦃v₁ v₂ : L⦄,
      EvalRel Ω op0 op1 ρ t₁ v₁ → EvalRel Ω op0 op1 ρ t₂ v₂ → v₁ ≤ v₂

/-- Skipped obeying equational derivations: `DerivesEq T t₁ t₂` yields `v₁ = v₂` whenever both
sides evaluate. -/
theorem Obda.skipped_eq {T : DTheory.{w}} {Ω : OrderBoundSystem.{w, u} T.toDSignature}
    {L : Type u} [PartialOrder L] [IsDcpo L] (A : Obda T Ω L)
    {t₁ t₂ : DTerm T.toDSignature} (h : DerivesEq T t₁ t₂) (ρ : ℕ → L) {v₁ v₂ : L}
    (hv₁ : EvalRel Ω A.op0 A.op1 ρ t₁ v₁) (hv₂ : EvalRel Ω A.op0 A.op1 ρ t₂ v₂) : v₁ = v₂ :=
  le_antisymm (A.skipped_laws h.1 ρ hv₁ hv₂) (A.skipped_laws h.2 ρ hv₂ hv₁)

/-- A homomorphism of order bound dcpo `𝕋`-algebras (`main.tex:243-251`). -/
@[ext]
structure ObdaHom {T : DTheory.{w}} {Ω : OrderBoundSystem.{w, u} T.toDSignature}
    {X Y : Type u} [PartialOrder X] [IsDcpo X] [PartialOrder Y] [IsDcpo Y]
    (A : Obda T Ω X) (B : Obda T Ω Y) where
  /-- Underlying function. -/
  toFun : X → Y
  /-- Scott continuity. -/
  scottContinuous : ScottContinuous toFun
  /-- Preservation of defined `Σ₀` operations (`main.tex:245-248`). -/
  map_op0 : ∀ (f : T.Op0) (x : Fin (T.arity0 f) → X) (hx : x ∈ (Ω.bound f).pred X),
    toFun (A.op0 f x hx) = B.op0 f (toFun ∘ x) ((Ω.bound f).map_mem scottContinuous.monotone hx)
  /-- Preservation of `Σ₁` operations (`main.tex:249`). -/
  map_op1 : ∀ (g : T.Op1) (x : Op1Input T.toDSignature X g),
    toFun (A.op1 g x) = B.op1 g (x.map toFun)

instance {T : DTheory.{w}} {Ω : OrderBoundSystem.{w, u} T.toDSignature}
    {X Y : Type u} [PartialOrder X] [IsDcpo X] [PartialOrder Y] [IsDcpo Y]
    {A : Obda T Ω X} {B : Obda T Ω Y} : FunLike (ObdaHom A B) X Y where
  coe h := h.toFun
  coe_injective h₁ h₂ heq := by cases h₁; cases h₂; congr

/-- Identity homomorphism in `DCPO(𝕋, Ω)`. -/
def ObdaHom.id {T : DTheory.{w}} {Ω : OrderBoundSystem.{w, u} T.toDSignature}
    {X : Type u} [PartialOrder X] [IsDcpo X] (A : Obda T Ω X) : ObdaHom A A where
  toFun := _root_.id
  scottContinuous := ScottContinuous.id
  map_op0 _ _ _ := rfl
  map_op1 _ _ := rfl

/-- Composition of homomorphisms in `DCPO(𝕋, Ω)`. -/
def ObdaHom.comp {T : DTheory.{w}} {Ω : OrderBoundSystem.{w, u} T.toDSignature}
    {X Y Z : Type u} [PartialOrder X] [IsDcpo X] [PartialOrder Y] [IsDcpo Y]
    [PartialOrder Z] [IsDcpo Z]
    {A : Obda T Ω X} {B : Obda T Ω Y} {C : Obda T Ω Z}
    (g : ObdaHom B C) (f : ObdaHom A B) : ObdaHom A C where
  toFun := g.toFun ∘ f.toFun
  scottContinuous := f.scottContinuous.comp g.scottContinuous
  map_op0 op x hx := by
    change g.toFun (f.toFun (A.op0 op x hx)) = _
    rw [f.map_op0 op x hx, g.map_op0 op (f.toFun ∘ x)]
    rfl
  map_op1 op x := by
    change g.toFun (f.toFun (A.op1 op x)) = _
    rw [f.map_op1 op x, g.map_op1 op (x.map f.toFun)]
    rfl

/-- Every total dcpo `𝕋`-algebra restricts to an order bound dcpo `𝕋`-algebra for any order bound
system `Ω`. -/
@[expose] def DcpoAlgebra.toObda {T : DTheory.{w}} {L : Type u} [PartialOrder L] [IsDcpo L]
    (A : DcpoAlgebra T L) (Ω : OrderBoundSystem.{w, u} T.toDSignature) : Obda T Ω L where
  op0 f x _ := A.op0 f x
  op0_scott f d _ hne hdir _ _ hlub := by
    convert A.op0_scott f hne hdir hlub using 1
    ext q; simp only [mem_ofPred_eq, mem_image]
    exact ⟨fun ⟨x, hx, hq⟩ ↦ ⟨x, hx, hq⟩, fun ⟨x, hx, hq⟩ ↦ ⟨x, hx, hq⟩⟩
  op1 := A.op1
  op1_scott := A.op1_scott
  skipped_laws := by
    intro t₁ t₂ h ρ v₁ v₂ hv₁ hv₂
    have heval : ∀ {t v}, EvalRel Ω (fun f x _ ↦ A.op0 f x) A.op1 ρ t v →
        v = evalTotal A.op0 A.op1 ρ t := by
      intro t v hv
      induction hv with
      | var => rfl
      | op0 f args vals _ _ ih => simp only [evalTotal]; congr 1; ext k; exact ih k
      | op1 g pvals subs cvals _ ih =>
        simp only [evalTotal]; congr 1; ext k hk
        · rfl
        · exact ih k hk
    rw [heval hv₁, heval hv₂]
    exact A.evalTotal_mono_of_derivesLe h ρ

/-- Every `DcpoAlgebraHom` is an `ObdaHom` for any order bound system `Ω`. -/
def DcpoAlgebraHom.toObdaHom {T : DTheory.{w}} {X Y : Type u} [PartialOrder X] [IsDcpo X]
    [PartialOrder Y] [IsDcpo Y] {A : DcpoAlgebra T X} {B : DcpoAlgebra T Y}
    (h : DcpoAlgebraHom A B) (Ω : OrderBoundSystem.{w, u} T.toDSignature) :
    ObdaHom (A.toObda Ω) (B.toObda Ω) where
  toFun := h.toFun
  scottContinuous := h.scottContinuous
  map_op0 f x _ := h.map_op0 f x
  map_op1 := h.map_op1

/-- Remark (`main.tex:253-255`): an order bound dcpo `𝕋`-algebra for `totalOrderBoundSystem`
corresponds bijectively to a total dcpo `𝕋`-algebra. -/
def obdaTotalEquivDcpoAlgebra (T : DTheory.{w}) (L : Type u) [PartialOrder L] [IsDcpo L] :
    Obda T (totalOrderBoundSystem T.toDSignature) L ≃ DcpoAlgebra T L where
  toFun A := {
    op0 := fun f x ↦ A.op0 f x trivial
    op0_scott := fun f d hne hdir _ hlub ↦ by
      convert A.op0_scott f (subset_univ d) hne hdir trivial hlub using 1
      ext q; simp only [mem_ofPred_eq, mem_image]
      exact ⟨fun ⟨x, hx, hq⟩ ↦ ⟨x, hx, hq⟩, fun ⟨x, hx, hq⟩ ↦ ⟨x, hx, hq⟩⟩
    op1 := A.op1
    op1_scott := A.op1_scott
    obeys_laws := by
      have heval : ∀ (ρ : ℕ → L) (t : DTerm T.toDSignature),
          EvalRel (totalOrderBoundSystem T.toDSignature) A.op0 A.op1 ρ t
            (evalTotal (fun f x ↦ A.op0 f x trivial) A.op1 ρ t) := by
        intro ρ t
        induction t with
        | var n => exact .var n
        | op0 f args ih => exact .op0 f args _ ih trivial
        | op1 g pvals subs ih => exact .op1 g pvals subs _ ih
      intro l hl ρ
      cases l with
      | eq e₁ e₂ =>
        have hd₁ : DerivesLe T e₁ e₂ := by
          simpa [DTerm.subst_var] using DerivesLe.law_eq_left (T := T) hl DTerm.var
        have hd₂ : DerivesLe T e₂ e₁ := by
          simpa [DTerm.subst_var] using DerivesLe.law_eq_right (T := T) hl DTerm.var
        exact le_antisymm (A.skipped_laws hd₁ ρ (heval ρ e₁) (heval ρ e₂))
          (A.skipped_laws hd₂ ρ (heval ρ e₂) (heval ρ e₁))
      | le e₁ e₂ =>
        have hd : DerivesLe T e₁ e₂ := by
          simpa [DTerm.subst_var] using DerivesLe.law_le (T := T) hl DTerm.var
        exact A.skipped_laws hd ρ (heval ρ e₁) (heval ρ e₂)
  }
  invFun A := A.toObda (totalOrderBoundSystem T.toDSignature)
  left_inv A := by cases A; rfl
  right_inv A := by cases A; rfl

/-- Homomorphisms for `totalOrderBoundSystem` correspond bijectively to `DcpoAlgebraHom`
(`main.tex:253-255`). -/
def obdaTotalHomEquivDcpoAlgebraHom {T : DTheory.{w}} {X Y : Type u} [PartialOrder X] [IsDcpo X]
    [PartialOrder Y] [IsDcpo Y] (A : DcpoAlgebra T X) (B : DcpoAlgebra T Y) :
    ObdaHom (A.toObda (totalOrderBoundSystem T.toDSignature))
      (B.toObda (totalOrderBoundSystem T.toDSignature)) ≃ DcpoAlgebraHom A B where
  toFun h := {
    toFun := h.toFun
    scottContinuous := h.scottContinuous
    map_op0 := fun f x ↦ h.map_op0 f x trivial
    map_op1 := h.map_op1
  }
  invFun h := h.toObdaHom (totalOrderBoundSystem T.toDSignature)
  left_inv h := by cases h; rfl
  right_inv h := by cases h; rfl

end OrderBoundSystem

section ConeTheoryAndBounds

/-- Operators in `Σ₀` for dcpo cones and quasi-cones: binary addition `+` and nullary `0`
(`main.tex:166`). -/
inductive ConeOp0 : Type where
  /-- Binary addition `+`. -/
  | add : ConeOp0
  /-- Constant zero `0`. -/
  | zero : ConeOp0
  deriving DecidableEq

/-- Operators in `Σ₁` for dcpo cones and quasi-cones: scalar multiplication `⋆` (`main.tex:167`). -/
inductive ConeOp1 : Type where
  /-- Scalar multiplication `⋆`. -/
  | smul : ConeOp1
  deriving DecidableEq

/-- Signature of the dcpo cone theory `ℂ` and quasi-cone theory `ℚℂ` (`main.tex:163-170`). -/
@[expose, reducible] def coneSignature : DSignature.{0} where
  Op0 := ConeOp0
  Op1 := ConeOp1
  arity0
    | .add => 2
    | .zero => 0
  arity1
    | .smul => 2
  ParamIdx := PUnit
  ParamCarrier _ := ENNReal
  paramOrder _ := inferInstance
  paramDcpo _ := inferInstance
  theta _ k := if k.1 = 0 then some PUnit.unit else none

/-- Helper constructing the binary addition term `t₁ + t₂` in `coneSignature`. -/
@[expose] def coneAddTerm (t₁ t₂ : DTerm coneSignature) : DTerm coneSignature :=
  .op0 ConeOp0.add fun k ↦ if k.1 = 0 then t₁ else t₂

/-- Helper constructing the zero constant term `0` in `coneSignature`. -/
@[expose] def coneZeroTerm : DTerm coneSignature :=
  .op0 ConeOp0.zero fun k ↦ Fin.elim0 k

/-- Helper constructing the scalar multiplication term `r ⋆ t` in `coneSignature`. -/
@[expose] def coneSmulTerm (r : ENNReal) (t : DTerm coneSignature) : DTerm coneSignature :=
  .op1 ConeOp1.smul (fun _ _ _ ↦ r) (fun _ _ ↦ t)

/-- Substitution into `coneAddTerm`. -/
@[simp]
theorem coneAddTerm_subst (σ : ℕ → DTerm coneSignature) (t₁ t₂ : DTerm coneSignature) :
    (coneAddTerm t₁ t₂).subst σ = coneAddTerm (t₁.subst σ) (t₂.subst σ) := by
  simp only [coneAddTerm, DTerm.subst]
  congr 1; ext k; split_ifs <;> rfl

/-- Substitution into `coneZeroTerm`. -/
@[simp]
theorem coneZeroTerm_subst (σ : ℕ → DTerm coneSignature) :
    coneZeroTerm.subst σ = coneZeroTerm := by
  simp only [coneZeroTerm, DTerm.subst]
  congr 1; ext k; exact k.elim0

/-- Substitution into `coneSmulTerm`. -/
@[simp]
theorem coneSmulTerm_subst (σ : ℕ → DTerm coneSignature) (r : ENNReal) (t : DTerm coneSignature) :
    (coneSmulTerm r t).subst σ = coneSmulTerm r (t.subst σ) := by
  simp [coneSmulTerm]

/-- Helper constructing an `Op1Input` for scalar multiplication `(r, x)`. -/
@[expose] def coneSmulInput {L : Type u} (r : ENNReal) (x : L) :
    Op1Input coneSignature L ConeOp1.smul where
  param _ _ _ := r
  carrier _ _ := x

/-- `coneSmulInput` is monotone in `(r, x)`. -/
theorem coneSmulInput_le_iff {L : Type u} [PartialOrder L] {r₁ r₂ : ENNReal} {x₁ x₂ : L} :
    coneSmulInput r₁ x₁ ≤ coneSmulInput r₂ x₂ ↔ r₁ ≤ r₂ ∧ x₁ ≤ x₂ :=
  ⟨fun h ↦ ⟨h.1 ⟨0, by decide⟩ PUnit.unit rfl, h.2 ⟨1, by decide⟩ rfl⟩,
   fun ⟨hr, hx⟩ ↦ ⟨fun _ _ _ ↦ hr, fun _ _ ↦ hx⟩⟩

/-- `coneSmulInput` is Scott continuous as a map `ℝ≥0∞ × L → Op1Input coneSignature L .smul`. -/
theorem coneSmulInput_scottContinuous {L : Type u} [PartialOrder L] :
    ScottContinuous (fun p : ENNReal × L ↦ coneSmulInput p.1 p.2) := by
  intro d _ _ ⟨r, x⟩ hrx
  have hlub := isLUB_prod.mp hrx
  refine ⟨by rintro _ ⟨⟨r', x'⟩, hp, rfl⟩; exact coneSmulInput_le_iff.mpr (hrx.1 hp),
    fun u hu ↦ ⟨fun k m hk ↦ ?_, fun k hk ↦ ?_⟩⟩
  · exact hlub.1.2 (by rintro _ ⟨⟨r', x'⟩, hp, rfl⟩; exact (hu ⟨(r', x'), hp, rfl⟩).1 k m hk)
  · exact hlub.2.2 (by rintro _ ⟨⟨r', x'⟩, hp, rfl⟩; exact (hu ⟨(r', x'), hp, rfl⟩).2 k hk)

/-- The seven laws shared by dcpo cones and dcpo quasi-cones (laws (1)–(7) of
`main.tex:172-177`). -/
@[expose] def coneBaseLaws : Set (DLaw coneSignature) :=
  { .eq (coneAddTerm (.var 0) (.var 1)) (coneAddTerm (.var 1) (.var 0)),
    .eq (coneAddTerm (coneAddTerm (.var 0) (.var 1)) (.var 2))
      (coneAddTerm (.var 0) (coneAddTerm (.var 1) (.var 2))),
    .eq (coneAddTerm coneZeroTerm (.var 0)) (.var 0),
    .eq (coneSmulTerm 1 (.var 0)) (.var 0),
    .eq (coneSmulTerm 0 (.var 0)) coneZeroTerm } ∪
  { l | ∃ r s : ENNReal,
      l = .eq (coneSmulTerm (r * s) (.var 0)) (coneSmulTerm r (coneSmulTerm s (.var 0))) } ∪
  { l | ∃ r : ENNReal,
      l = .eq (coneSmulTerm r (coneAddTerm (.var 0) (.var 1)))
        (coneAddTerm (coneSmulTerm r (.var 0)) (coneSmulTerm r (.var 1))) }

/-- Law (8) of dcpo cones: `(r + s) ⋆ x = r ⋆ x + s ⋆ x` (`main.tex:176`). -/
@[expose] def coneAddSmulLaws : Set (DLaw coneSignature) :=
  { l | ∃ r s : ENNReal,
      l = .eq (coneSmulTerm (r + s) (.var 0))
        (coneAddTerm (coneSmulTerm r (.var 0)) (coneSmulTerm s (.var 0))) }

/-- Example (`main.tex:163-181`): the dcpo cone theory `ℂ`. -/
@[expose, reducible] def coneTheory : DTheory.{0} where
  toDSignature := coneSignature
  laws := coneBaseLaws ∪ coneAddSmulLaws

/-- Upper-bounded consistency order bound `Ω⁺₁(P) = { (x, y) | {x, y}^u ≠ ∅ }` (`main.tex:259`). -/
@[expose] def upperConsistentBound : OrderBound.{u} 2 where
  pred P _ := { x : Fin 2 → P | ∃ u : P, x 0 ≤ u ∧ x 1 ≤ u }
  map_mem {_ _ _ _ h} hh _ := fun ⟨u, hu₀, hu₁⟩ ↦ ⟨h u, hh hu₀, hh hu₁⟩

/-- Lower-bounded consistency order bound `Ω⁺₂(P) = { (x, y) | {x, y}^l ≠ ∅ }` (`main.tex:260`). -/
def lowerConsistentBound : OrderBound.{u} 2 where
  pred P _ := { x : Fin 2 → P | ∃ l : P, l ≤ x 0 ∧ l ≤ x 1 }
  map_mem {_ _ _ _ h} hh _ := fun ⟨l, hl₀, hl₁⟩ ↦ ⟨h l, hh hl₀, hh hl₁⟩

/-- Order bound system for `coneSignature` with a chosen binary bound on `+` and total bound
on `0`. -/
@[expose, reducible] def coneOrderBoundSystem (B : OrderBound.{u} 2) :
    OrderBoundSystem.{0, u} coneSignature where
  bound
    | ConeOp0.add => B
    | ConeOp0.zero => totalOrderBound 0

private inductive VPoset : Type where
  | bot | left | right
  deriving DecidableEq

private instance : PartialOrder VPoset where
  le a b := a = .bot ∨ a = b
  lt a b := a = .bot ∧ b ≠ .bot
  le_refl _ := Or.inr rfl
  le_trans _ _ _ hab hbc := by
    rcases hab with rfl | rfl
    · exact Or.inl rfl
    · exact hbc
  le_antisymm _ _ hab hba := by
    rcases hab with rfl | rfl
    · rcases hba with rfl | h
      · rfl
      · exact h.symm
    · rfl
  lt_iff_le_not_ge a b := by cases a <;> cases b <;> decide

private inductive DiscTwo : Type where
  | a | b
  deriving DecidableEq

private instance : PartialOrder DiscTwo where
  le := Eq
  lt _ _ := False
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h
  lt_iff_le_not_ge x y := by cases x <;> cases y <;> decide

/-- The three binary order bounds `Ω⁺₁`, `Ω⁺₂`, `Ω⁺₃ = U ∘ ∏²` (`main.tex:256-264`) are pairwise
distinct functors on `POS`. -/
theorem orderBounds_pairwise_ne :
    upperConsistentBound.{0} ≠ lowerConsistentBound.{0} ∧
    upperConsistentBound.{0} ≠ totalOrderBound.{0} 2 ∧
    lowerConsistentBound.{0} ≠ totalOrderBound.{0} 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    let p : Fin 2 → VPoset := ![VPoset.left, VPoset.right]
    have hmem : p ∈ lowerConsistentBound.pred VPoset := ⟨VPoset.bot, Or.inl rfl, Or.inl rfl⟩
    rw [← h] at hmem
    rcases hmem with ⟨u, hu₀, hu₁⟩
    cases u <;> simp [p, LE.le] at hu₀ hu₁
  · intro h
    let p : Fin 2 → DiscTwo := ![DiscTwo.a, DiscTwo.b]
    have hmem : p ∈ (totalOrderBound 2).pred DiscTwo := trivial
    rw [← h] at hmem
    rcases hmem with ⟨u, hu₀, hu₁⟩
    exact DiscTwo.noConfusion (hu₀.trans hu₁.symm)
  · intro h
    let p : Fin 2 → DiscTwo := ![DiscTwo.a, DiscTwo.b]
    have hmem : p ∈ (totalOrderBound 2).pred DiscTwo := trivial
    rw [← h] at hmem
    rcases hmem with ⟨l, hl₀, hl₁⟩
    exact DiscTwo.noConfusion (hl₀.symm.trans hl₁)

/-- In `coneTheory`, `0 ⊑ x` is derivable from `0 ⋆ x = 0`, `1 ⋆ x = x`, and monotonicity of `⋆`. -/
theorem coneTheory_derives_zero_le (t : DTerm coneSignature) :
    DerivesLe coneTheory coneZeroTerm t := by
  have hl0 : DLaw.eq (coneSmulTerm 0 (.var 0)) coneZeroTerm ∈ coneTheory.laws :=
    Or.inl (Or.inl (Or.inl (by simp)))
  have hl1 : DLaw.eq (coneSmulTerm 1 (.var 0)) (.var 0) ∈ coneTheory.laws :=
    Or.inl (Or.inl (Or.inl (by simp)))
  have h0 : DerivesLe coneTheory coneZeroTerm (coneSmulTerm 0 t) := by
    simpa [coneSmulTerm_subst, coneZeroTerm_subst, DTerm.subst] using
      DerivesLe.law_eq_right (T := coneTheory) hl0 (fun _ ↦ t)
  have h01 : DerivesLe coneTheory (coneSmulTerm 0 t) (coneSmulTerm 1 t) :=
    DerivesLe.cong_op1 (T := coneTheory) ConeOp1.smul (fun _ _ _ ↦ zero_le)
      (fun _ _ ↦ .refl _)
  have h1 : DerivesLe coneTheory (coneSmulTerm 1 t) t := by
    simpa [coneSmulTerm_subst, DTerm.subst] using
      DerivesLe.law_eq_left (T := coneTheory) hl1 (fun _ ↦ t)
  exact (h0.trans h01).trans h1

/-- In any order-bound algebra for `coneTheory` (with total `0`), the element `0` is a least
element of the carrier: `0 = 0 ⋆ x ≤ 1 ⋆ x = x`. -/
theorem coneObda_zero_le {B : OrderBound.{u} 2} {L : Type u} [PartialOrder L] [IsDcpo L]
    (A : Obda coneTheory (coneOrderBoundSystem B) L) (x : L) :
    A.op0 ConeOp0.zero Fin.elim0 trivial ≤ x := by
  have hz : EvalRel (coneOrderBoundSystem B) A.op0 A.op1 (fun _ ↦ x) coneZeroTerm
      (A.op0 ConeOp0.zero Fin.elim0 trivial) := by
    unfold coneZeroTerm
    exact EvalRel.op0 (Ω := coneOrderBoundSystem B) ConeOp0.zero Fin.elim0 Fin.elim0
      (fun k ↦ Fin.elim0 k) trivial
  exact A.skipped_laws (coneTheory_derives_zero_le (.var 0)) (fun _ ↦ x) hz (.var 0)

/-- Formalization Note (`main.tex:256-264`): because every `(ℂ, Ω⁺₂)`-algebra has least element `0`,
every pair `(x, y)` has lower bound `0`, so `Ω⁺₂(L) = L × L` on every carrier and
`DCPO(ℂ, {Ω⁺₂})` is equivalent to `DCPO(ℂ, {Ω⁺₃})` (and thus to `DCPO ℂ`). -/
def coneObdaLowerEquivTotal (L : Type u) [PartialOrder L] [IsDcpo L] :
    Obda coneTheory (coneOrderBoundSystem lowerConsistentBound) L ≃
      Obda coneTheory (totalOrderBoundSystem coneSignature) L where
  toFun A := {
    op0 := fun f x _ ↦
      match f with
      | ConeOp0.add => A.op0 ConeOp0.add x ⟨A.op0 ConeOp0.zero Fin.elim0 trivial,
          coneObda_zero_le A (x 0), coneObda_zero_le A (x 1)⟩
      | ConeOp0.zero => A.op0 ConeOp0.zero x trivial
    op0_scott := by
      intro f d _ hne hdir a _ hlub
      cases f with
      | add =>
        have hd' : d ⊆ lowerConsistentBound.pred L := fun y _ ↦
          ⟨A.op0 ConeOp0.zero Fin.elim0 trivial,
           coneObda_zero_le A (y 0), coneObda_zero_le A (y 1)⟩
        exact A.op0_scott ConeOp0.add hd' hne hdir
          ⟨A.op0 ConeOp0.zero Fin.elim0 trivial,
           coneObda_zero_le A (a 0), coneObda_zero_le A (a 1)⟩ hlub
      | zero =>
        exact A.op0_scott ConeOp0.zero (subset_univ d) hne hdir trivial hlub
    op1 := A.op1
    op1_scott := A.op1_scott
    skipped_laws := by
      have heval : ∀ (ρ : ℕ → L) {t v},
          EvalRel (totalOrderBoundSystem coneSignature)
            (fun f x _ ↦ match f with
              | ConeOp0.add => A.op0 ConeOp0.add x ⟨A.op0 ConeOp0.zero Fin.elim0 trivial,
                  coneObda_zero_le A (x 0), coneObda_zero_le A (x 1)⟩
              | ConeOp0.zero => A.op0 ConeOp0.zero x trivial)
            A.op1 ρ t v →
          EvalRel (coneOrderBoundSystem lowerConsistentBound) A.op0 A.op1 ρ t v := by
        intro ρ t v hv
        induction hv with
        | var n => exact .var n
        | op0 f args vals _ _ ih =>
          cases f with
          | add =>
            exact EvalRel.op0 (Ω := coneOrderBoundSystem lowerConsistentBound)
              ConeOp0.add args vals ih
              ⟨A.op0 ConeOp0.zero Fin.elim0 trivial,
               coneObda_zero_le A (vals 0), coneObda_zero_le A (vals 1)⟩
          | zero =>
            exact EvalRel.op0 (Ω := coneOrderBoundSystem lowerConsistentBound)
              ConeOp0.zero args vals ih trivial
        | op1 g pvals subs cvals _ ih => exact .op1 g pvals subs cvals ih
      intro t₁ t₂ h ρ v₁ v₂ hv₁ hv₂
      exact A.skipped_laws h ρ (heval ρ hv₁) (heval ρ hv₂)
  }
  invFun A := {
    op0 := fun f x _ ↦ A.op0 f x trivial
    op0_scott := fun f d _ hne hdir _ _ hlub ↦
      A.op0_scott f (subset_univ d) hne hdir trivial hlub
    op1 := A.op1
    op1_scott := A.op1_scott
    skipped_laws := by
      have heval : ∀ (ρ : ℕ → L) {t v},
          EvalRel (coneOrderBoundSystem lowerConsistentBound) (fun f x _ ↦ A.op0 f x trivial)
            A.op1 ρ t v →
          EvalRel (totalOrderBoundSystem coneSignature) A.op0 A.op1 ρ t v := by
        intro ρ t v hv
        induction hv with
        | var n => exact .var n
        | op0 f args vals _ _ ih => exact .op0 f args vals ih trivial
        | op1 g pvals subs cvals _ ih => exact .op1 g pvals subs cvals ih
      intro t₁ t₂ h ρ v₁ v₂ hv₁ hv₂
      exact A.skipped_laws h ρ (heval ρ hv₁) (heval ρ hv₂)
  }
  left_inv A := by
    cases A; dsimp only; congr 1; funext f x hx; cases f <;> rfl
  right_inv A := by
    cases A; dsimp only; congr 1; funext f x hx; cases f <;> rfl

/-- Canonical dcpo cone structure on `ℝ≥0∞`. -/
noncomputable def ennConeAlgebra : DcpoAlgebra coneTheory ENNReal where
  op0 f x := match f with
    | ConeOp0.add => x 0 + x 1
    | ConeOp0.zero => 0
  op0_scott f := by
    cases f with
    | zero => exact ScottContinuous.const 0
    | add =>
      intro d hne hdir a hlub
      have hl₀ : IsLUB ((fun x : Fin 2 → ENNReal ↦ x 0) '' d) (a 0) := (isLUB_pi.mp hlub) 0
      have hl₁ : IsLUB ((fun x : Fin 2 → ENNReal ↦ x 1) '' d) (a 1) := (isLUB_pi.mp hlub) 1
      refine ⟨by rintro _ ⟨x, hx, rfl⟩; exact add_le_add (hlub.1 hx 0) (hlub.1 hx 1),
        fun u hu ↦ ?_⟩
      dsimp only
      rw [← hl₀.sSup_eq, ← hl₁.sSup_eq, ENNReal.sSup_add (hne.image _)]
      refine iSup₂_le fun b hb ↦ ?_
      rcases hb with ⟨x, hx, rfl⟩
      rw [ENNReal.add_sSup (hne.image _)]
      refine iSup₂_le fun c hc ↦ ?_
      rcases hc with ⟨y, hy, rfl⟩
      obtain ⟨z, hz, hxz, hyz⟩ := hdir x hx y hy
      exact (add_le_add (hxz 0) (hyz 1)).trans (hu ⟨z, hz, rfl⟩)
  op1 g inp := match g with
    | ConeOp1.smul => inp.param ⟨0, by decide⟩ PUnit.unit rfl * inp.carrier ⟨1, by decide⟩ rfl
  op1_scott g := by
    cases g
    intro d hne hdir a hlub
    have hl₀ : IsLUB ((fun x : Op1Input coneSignature ENNReal ConeOp1.smul ↦
        x.param ⟨0, by decide⟩ PUnit.unit rfl) '' d) (a.param ⟨0, by decide⟩ PUnit.unit rfl) := by
      refine ⟨by rintro _ ⟨x, hx, rfl⟩; exact (hlub.1 hx).1 _ _ _, fun u hu ↦ ?_⟩
      have hle : a ≤ coneSmulInput u (a.carrier ⟨1, by decide⟩ rfl) :=
        hlub.2 fun x hx ↦ ⟨fun k m hk ↦ by
          have hk0 : k = ⟨0, by decide⟩ := by
            ext; by_contra h; simp [coneSignature, h] at hk
          subst hk0; exact hu ⟨x, hx, rfl⟩,
         fun k hk ↦ by
          have hk1 : k = ⟨1, by decide⟩ := by
            cases k with | mk v hv =>
              have hv2 : v < 2 := hv
              have hv0 : v ≠ 0 := fun h0 ↦ by simp [coneSignature, h0] at hk
              ext; dsimp; omega
          subst hk1; exact (hlub.1 hx).2 ⟨1, by decide⟩ rfl⟩
      exact hle.1 ⟨0, by decide⟩ PUnit.unit rfl
    have hl₁ : IsLUB ((fun x : Op1Input coneSignature ENNReal ConeOp1.smul ↦
        x.carrier ⟨1, by decide⟩ rfl) '' d) (a.carrier ⟨1, by decide⟩ rfl) := by
      refine ⟨by rintro _ ⟨x, hx, rfl⟩; exact (hlub.1 hx).2 _ _, fun u hu ↦ ?_⟩
      have hle : a ≤ coneSmulInput (a.param ⟨0, by decide⟩ PUnit.unit rfl) u :=
        hlub.2 fun x hx ↦ ⟨fun k m hk ↦ by
          have hk0 : k = ⟨0, by decide⟩ := by
            ext; by_contra h; simp [coneSignature, h] at hk
          subst hk0; exact (hlub.1 hx).1 ⟨0, by decide⟩ PUnit.unit rfl,
         fun k hk ↦ by
          have hk1 : k = ⟨1, by decide⟩ := by
            cases k with | mk v hv =>
              have hv2 : v < 2 := hv
              have hv0 : v ≠ 0 := fun h0 ↦ by simp [coneSignature, h0] at hk
              ext; dsimp; omega
          subst hk1; exact hu ⟨x, hx, rfl⟩⟩
      exact hle.2 ⟨1, by decide⟩ rfl
    refine ⟨by rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul' ((hlub.1 hx).1 _ _ _) ((hlub.1 hx).2 _ _),
      fun u hu ↦ ?_⟩
    dsimp only
    rw [← hl₀.sSup_eq, ← hl₁.sSup_eq, ENNReal.sSup_mul]
    refine iSup₂_le fun b hb ↦ ?_
    rcases hb with ⟨x, hx, rfl⟩
    rw [ENNReal.mul_sSup]
    refine iSup₂_le fun c hc ↦ ?_
    rcases hc with ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hxz, hyz⟩ := hdir x hx y hy
    exact (mul_le_mul' (hxz.1 _ _ _) (hyz.2 _ _)).trans (hu ⟨z, hz, rfl⟩)
  obeys_laws := by
    intro l hl ρ
    rcases hl with ((hl | ⟨r, s, rfl⟩) | ⟨r, rfl⟩) | ⟨r, s, rfl⟩
    · simp only [mem_insert_iff, mem_singleton_iff] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl <;>
        simp [evalTotal, coneAddTerm, coneZeroTerm, coneSmulTerm, add_comm, add_assoc]
    · simp [evalTotal, coneSmulTerm, mul_assoc]
    · simp [evalTotal, coneSmulTerm, coneAddTerm, mul_add]
    · simp [evalTotal, coneSmulTerm, coneAddTerm, add_mul]

/-- Product of two dcpo `𝕋`-algebras. -/
def DcpoAlgebra.prod {T : DTheory.{w}} {X Y : Type u} [PartialOrder X] [IsDcpo X]
    [PartialOrder Y] [IsDcpo Y] (A : DcpoAlgebra T X) (B : DcpoAlgebra T Y) :
    DcpoAlgebra T (X × Y) where
  op0 f x := (A.op0 f (Prod.fst ∘ x), B.op0 f (Prod.snd ∘ x))
  op0_scott f :=
    (ScottContinuous.comp (f := fun x : Fin (T.arity0 f) → X × Y ↦ Prod.fst ∘ x)
      (fun _ _ _ _ hlub ↦ isLUB_pi.mpr fun k ↦ by
        convert (isLUB_prod.mp ((isLUB_pi.mp hlub) k)).1 using 1
        · ext y; simp only [mem_image, Function.eval, Function.comp_apply, exists_exists_and_eq_and]
        · rfl)
      (A.op0_scott f)).prodMk
    (ScottContinuous.comp (f := fun x : Fin (T.arity0 f) → X × Y ↦ Prod.snd ∘ x)
      (fun _ _ _ _ hlub ↦ isLUB_pi.mpr fun k ↦ by
        convert (isLUB_prod.mp ((isLUB_pi.mp hlub) k)).2 using 1
        · ext y; simp only [mem_image, Function.eval, Function.comp_apply, exists_exists_and_eq_and]
        · rfl)
      (B.op0_scott f))
  op1 g inp := (A.op1 g (inp.map Prod.fst), B.op1 g (inp.map Prod.snd))
  op1_scott g :=
    ((Op1Input.map_scottContinuous ScottContinuous.fst).comp (A.op1_scott g)).prodMk
      ((Op1Input.map_scottContinuous ScottContinuous.snd).comp (B.op1_scott g))
  obeys_laws := by
    have hfst : ∀ ρ t, (evalTotal
        (fun f (x : Fin (T.arity0 f) → X × Y) ↦ (A.op0 f (Prod.fst ∘ x), B.op0 f (Prod.snd ∘ x)))
        (fun g inp ↦ (A.op1 g (inp.map Prod.fst), B.op1 g (inp.map Prod.snd))) ρ t).1 =
        evalTotal A.op0 A.op1 (Prod.fst ∘ ρ) t := by
      intro ρ t
      induction t with
      | var => rfl
      | op0 f args ih => simp only [evalTotal]; congr 1; ext k; exact ih k
      | op1 g pvals subs ih =>
        simp only [evalTotal, Op1Input.map]; congr 1; ext k hk
        · rfl
        · exact ih k hk
    have hsnd : ∀ ρ t, (evalTotal
        (fun f (x : Fin (T.arity0 f) → X × Y) ↦ (A.op0 f (Prod.fst ∘ x), B.op0 f (Prod.snd ∘ x)))
        (fun g inp ↦ (A.op1 g (inp.map Prod.fst), B.op1 g (inp.map Prod.snd))) ρ t).2 =
        evalTotal B.op0 B.op1 (Prod.snd ∘ ρ) t := by
      intro ρ t
      induction t with
      | var => rfl
      | op0 f args ih => simp only [evalTotal]; congr 1; ext k; exact ih k
      | op1 g pvals subs ih =>
        simp only [evalTotal, Op1Input.map]; congr 1; ext k hk
        · rfl
        · exact ih k hk
    intro l hl ρ
    cases l with
    | eq e₁ e₂ =>
      exact Prod.ext (by rw [hfst, hfst]; exact A.obeys_laws hl _)
        (by rw [hsnd, hsnd]; exact B.obeys_laws hl _)
    | le e₁ e₂ =>
      exact ⟨by rw [hfst, hfst]; exact A.obeys_laws hl _,
             by rw [hsnd, hsnd]; exact B.obeys_laws hl _⟩

/-- The two-axis subset `{(r, 0)} ∪ {(0, r)} ⊆ ℝ≥0∞ × ℝ≥0∞`, which is a subdcpo and carries an
upper-consistent dcpo cone `(ℂ, Ω⁺₁)` whose carrier admits no total dcpo cone structure. -/
private abbrev AxesSet : Set (ENNReal × ENNReal) :=
  { p | p.1 = 0 ∨ p.2 = 0 }

private theorem dirSupClosed_axesSet : DirSupClosed AxesSet := by
  intro d hd _ hdir ⟨a, b⟩ hab
  by_contra h
  simp only [AxesSet, mem_ofPred_eq, not_or] at h
  have hl := isLUB_prod.mp hab
  have ha : ∃ p ∈ d, p.1 ≠ 0 := by
    by_contra h0; push Not at h0
    have : a ≤ 0 := hl.1.2 (by rintro _ ⟨p, hp, rfl⟩; exact le_of_eq (h0 p hp))
    exact h.1 (nonpos_iff_eq_zero.mp this)
  have hb : ∃ q ∈ d, q.2 ≠ 0 := by
    by_contra h0; push Not at h0
    have : b ≤ 0 := hl.2.2 (by rintro _ ⟨q, hq, rfl⟩; exact le_of_eq (h0 q hq))
    exact h.2 (nonpos_iff_eq_zero.mp this)
  obtain ⟨p, hp, hp1⟩ := ha
  obtain ⟨q, hq, hq2⟩ := hb
  obtain ⟨w, hw, hpw, hqw⟩ := hdir p hp q hq
  rcases hd hw with hw1 | hw2
  · exact hp1 (nonpos_iff_eq_zero.mp (hw1 ▸ hpw.1))
  · exact hq2 (nonpos_iff_eq_zero.mp (hw2 ▸ hqw.2))

/-- Witness that `DCPO(ℂ, {Ω⁺₁})` genuinely differs from `DCPO ℂ`: the two-axis subdcpo
`{(r, 0)} ∪ {(0, r)} ⊆ ℝ≥0∞ × ℝ≥0∞` carries an `(ℂ, Ω⁺₁)`-algebra, whereas its carrier admits no
total dcpo cone structure (`main.tex:256-264`). -/
theorem exists_upperConsistentCone_carrier_not_total :
    ∃ (L : Type) (_ : PartialOrder L) (_ : IsDcpo L),
      Nonempty (Obda coneTheory (coneOrderBoundSystem upperConsistentBound) L) ∧
      ¬ Nonempty (DcpoAlgebra coneTheory L) := by
  let L := { p : ENNReal × ENNReal // p ∈ AxesSet }
  have hdcpo : IsDcpo L := isDcpo_subtype_of_dirSupClosed dirSupClosed_axesSet
  let prodAlg := ennConeAlgebra.prod ennConeAlgebra
  have hadd_mem : ∀ (x : Fin 2 → L), x ∈ upperConsistentBound.pred L →
      prodAlg.op0 ConeOp0.add (Subtype.val ∘ x) ∈ AxesSet := by
    rintro x ⟨u, hu₀, hu₁⟩
    rcases u.2 with hu | hu
    · exact Or.inl (by
        have h0 : (x 0).1.1 = 0 := nonpos_iff_eq_zero.mp (hu ▸ hu₀.1)
        have h1 : (x 1).1.1 = 0 := nonpos_iff_eq_zero.mp (hu ▸ hu₁.1)
        simp [prodAlg, DcpoAlgebra.prod, ennConeAlgebra, h0, h1])
    · exact Or.inr (by
        have h0 : (x 0).1.2 = 0 := nonpos_iff_eq_zero.mp (hu ▸ hu₀.2)
        have h1 : (x 1).1.2 = 0 := nonpos_iff_eq_zero.mp (hu ▸ hu₁.2)
        simp [prodAlg, DcpoAlgebra.prod, ennConeAlgebra, h0, h1])
  have hsmul_mem : ∀ (inp : Op1Input coneSignature L ConeOp1.smul),
      prodAlg.op1 ConeOp1.smul (inp.map Subtype.val) ∈ AxesSet := by
    intro inp
    rcases (inp.carrier ⟨1, by decide⟩ rfl).2 with h0 | h0
    · exact Or.inl (by
        change inp.param ⟨0, by decide⟩ PUnit.unit rfl * (inp.carrier ⟨1, by decide⟩ rfl).1.1 = 0
        rw [h0, mul_zero])
    · exact Or.inr (by
        change inp.param ⟨0, by decide⟩ PUnit.unit rfl * (inp.carrier ⟨1, by decide⟩ rfl).1.2 = 0
        rw [h0, mul_zero])
  have hval_scott : ScottContinuous (Subtype.val : L → ENNReal × ENNReal) :=
    scottContinuous_subtype_val_of_dirSupClosed dirSupClosed_axesSet
  have hObda : Nonempty (Obda coneTheory (coneOrderBoundSystem upperConsistentBound) L) := by
    let op0Fun : ∀ (f : ConeOp0) (x : Fin (coneSignature.arity0 f) → L),
        x ∈ ((coneOrderBoundSystem upperConsistentBound).bound f).pred L → L :=
      fun f x hx ↦ match f with
        | ConeOp0.add => ⟨prodAlg.op0 ConeOp0.add (Subtype.val ∘ x), hadd_mem x hx⟩
        | ConeOp0.zero => ⟨(0, 0), Or.inl rfl⟩
    let op1Fun : ∀ g : ConeOp1, Op1Input coneSignature L g → L := fun g inp ↦
      match g with
      | ConeOp1.smul => ⟨prodAlg.op1 ConeOp1.smul (inp.map Subtype.val), hsmul_mem inp⟩
    refine ⟨{
      op0 := op0Fun
      op0_scott := fun f ↦ by
        cases f with
        | zero =>
          intro d _ hne _ _ _ _
          exact ⟨by rintro _ ⟨_, _, rfl⟩; exact le_rfl,
            fun _ hu ↦ hu ⟨hne.some, hne.some_mem, rfl⟩⟩
        | add =>
          intro d _ hne hdir a _ hlub
          have hd' : IsLUB ((fun x : Fin 2 → L ↦ Subtype.val ∘ x) '' d) (Subtype.val ∘ a) :=
            isLUB_pi.mpr fun k ↦ by
              have hk := hval_scott (hne.image fun x : Fin 2 → L ↦ x k)
                (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h k)) ((isLUB_pi.mp hlub) k)
              convert hk using 1
              · ext y; simp only [mem_image, Function.comp_apply, exists_exists_and_eq_and]
              · rfl
          have hp := prodAlg.op0_scott ConeOp0.add (hne.image _)
            (directedOn_image.mpr (hdir.mono fun _ _ h k ↦ h k)) hd'
          refine ⟨by rintro _ ⟨x, hx, rfl⟩; exact hp.1 ⟨_, ⟨x, hx, rfl⟩, rfl⟩,
            fun _ hu ↦ hp.2 (by rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact hu ⟨x, hx, rfl⟩)⟩
      op1 := op1Fun
      op1_scott := fun g d hne hdir a hlub ↦ by
        cases g
        have hd' := Op1Input.map_scottContinuous (S := coneSignature) (g := ConeOp1.smul)
          hval_scott hne hdir hlub
        have hp := prodAlg.op1_scott ConeOp1.smul (hne.image _)
          (directedOn_image.mpr (hdir.mono fun _ _ h ↦
            Op1Input.map_mono (S := coneSignature) (g := ConeOp1.smul)
              (h := Subtype.val) (fun _ _ hle ↦ hle) h)) hd'
        refine ⟨by rintro _ ⟨x, hx, rfl⟩; exact hp.1 ⟨_, ⟨x, hx, rfl⟩, rfl⟩,
          fun _ hu ↦ hp.2 (by rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact hu ⟨x, hx, rfl⟩)⟩
      skipped_laws := by
        have heval : ∀ (ρ : ℕ → L) {t v},
            EvalRel (coneOrderBoundSystem upperConsistentBound) op0Fun op1Fun ρ t v →
            v.1 = evalTotal prodAlg.op0 prodAlg.op1 (Subtype.val ∘ ρ) t := by
          intro ρ t v hv
          induction hv with
          | var => rfl
          | op0 f args vals _ _ ih =>
            cases f with
            | add =>
              simp only [op0Fun, evalTotal]
              exact congrArg (prodAlg.op0 ConeOp0.add) (funext fun k ↦ ih k)
            | zero => rfl
          | op1 g pvals subs cvals _ ih =>
            cases g
            simp only [op1Fun, evalTotal, Op1Input.map]
            exact congrArg (prodAlg.op1 ConeOp1.smul)
              (Op1Input.ext rfl (funext fun k ↦ funext fun hk ↦ ih k hk))
        intro t₁ t₂ h ρ v₁ v₂ hv₁ hv₂
        change v₁.1 ≤ v₂.1
        rw [heval ρ hv₁, heval ρ hv₂]
        exact prodAlg.evalTotal_mono_of_derivesLe h (Subtype.val ∘ ρ)
    }⟩
  have hnotTotal : ¬ Nonempty (DcpoAlgebra coneTheory L) := by
    rintro ⟨A⟩
    let a : L := ⟨(⊤, 0), Or.inr rfl⟩
    let b : L := ⟨(0, ⊤), Or.inl rfl⟩
    have hlz : DLaw.eq (coneAddTerm coneZeroTerm (.var 0)) (.var 0) ∈ coneTheory.laws :=
      Or.inl (Or.inl (Or.inl (by simp)))
    have hlc : DLaw.eq (coneAddTerm (.var 0) (.var 1)) (coneAddTerm (.var 1) (.var 0)) ∈
        coneTheory.laws := Or.inl (Or.inl (Or.inl (by simp)))
    have hlaw₁ : DerivesLe coneTheory (.var 0) (coneAddTerm (.var 0) (.var 1)) := by
      have h1 : DerivesLe coneTheory (.var 0) (coneAddTerm coneZeroTerm (.var 0)) := by
        simpa [coneAddTerm_subst, coneZeroTerm_subst, DTerm.subst] using
          DerivesLe.law_eq_right (T := coneTheory) hlz DTerm.var
      have h2 : DerivesLe coneTheory (coneAddTerm coneZeroTerm (.var 0))
          (coneAddTerm (.var 0) coneZeroTerm) := by
        simpa [coneAddTerm_subst, coneZeroTerm_subst, DTerm.subst] using
          DerivesLe.law_eq_left (T := coneTheory) hlc
            (fun n ↦ if n = 0 then coneZeroTerm else .var 0)
      have h3 : DerivesLe coneTheory (coneAddTerm (.var 0) coneZeroTerm)
          (coneAddTerm (.var 0) (.var 1)) :=
        DerivesLe.cong_op0 (T := coneTheory) ConeOp0.add fun k ↦ by
          by_cases hk0 : k.1 = 0
          · simp only [hk0, ↓reduceIte]; exact .refl _
          · simp only [hk0, ↓reduceIte]; exact coneTheory_derives_zero_le (.var 1)
      exact (h1.trans h2).trans h3
    have hlaw₂ : DerivesLe coneTheory (.var 1) (coneAddTerm (.var 0) (.var 1)) := by
      have h1 : DerivesLe coneTheory (.var 1) (coneAddTerm coneZeroTerm (.var 1)) := by
        simpa [coneAddTerm_subst, coneZeroTerm_subst, DTerm.subst] using
          DerivesLe.law_eq_right (T := coneTheory) hlz (fun _ ↦ .var 1)
      have h2 : DerivesLe coneTheory (coneAddTerm coneZeroTerm (.var 1))
          (coneAddTerm (.var 0) (.var 1)) :=
        DerivesLe.cong_op0 (T := coneTheory) ConeOp0.add fun k ↦ by
          by_cases hk0 : k.1 = 0
          · simp only [hk0, ↓reduceIte]; exact coneTheory_derives_zero_le (.var 0)
          · simp only [hk0, ↓reduceIte]; exact .refl _
      exact h1.trans h2
    have heq_add : (fun k : Fin 2 ↦ evalTotal A.op0 A.op1 (fun n ↦ if n = 0 then a else b)
        (if k.1 = 0 then DTerm.var 0 else DTerm.var 1)) =
        fun k : Fin 2 ↦ if k.1 = 0 then a else b := by
      funext k; split_ifs <;> rfl
    have ha_le : a ≤ A.op0 ConeOp0.add (fun k ↦ if k.1 = 0 then a else b) := by
      have h := A.evalTotal_mono_of_derivesLe hlaw₁ (fun n ↦ if n = 0 then a else b)
      simpa only [evalTotal, coneAddTerm, ↓reduceIte, heq_add] using h
    have hb_le : b ≤ A.op0 ConeOp0.add (fun k ↦ if k.1 = 0 then a else b) := by
      have h := A.evalTotal_mono_of_derivesLe hlaw₂ (fun n ↦ if n = 0 then a else b)
      simpa only [evalTotal, coneAddTerm, Nat.one_ne_zero, ↓reduceIte, heq_add] using h
    rcases (A.op0 ConeOp0.add (fun k ↦ if k.1 = 0 then a else b)).2 with h1 | h2
    · exact ENNReal.top_ne_zero (nonpos_iff_eq_zero.mp (h1 ▸ ha_le.1))
    · exact ENNReal.top_ne_zero (nonpos_iff_eq_zero.mp (h2 ▸ hb_le.2))
  exact ⟨L, inferInstance, hdcpo, hObda, hnotTotal⟩

end ConeTheoryAndBounds

end Papers.arxiv_2503_06036
