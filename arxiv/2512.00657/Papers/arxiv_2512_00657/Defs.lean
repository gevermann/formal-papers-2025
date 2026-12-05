module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur F. Ramos, Tiago M. L. de Veras, Ruy
   J. G. B. de Queiroz, Anjolina G. de Oliveira, "Computational Paths Form a Weak ω-Groupoid",
   arXiv:2512.00657, https://arxiv.org/abs/2512.00657. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Notation
public import Mathlib.Logic.Relation

/-!
# Computational Paths, the LND_EQ-TRS, and Weak ω-Groupoid Structures

Core definitions for the formalization of *Computational Paths Form a Weak ω-Groupoid*
(arXiv:2512.00657, Section 2):

## Main definitions

* `Papers.arxiv_2512_00657.Path`: Inductive type of computational paths recording explicit
  sequences of labeled rewrite steps, reflexivity (`refl`), symmetry (`symm`), and transitivity
  (`trans`), together with the `REWR` eliminator (`Path.rewr`), congruence (`Path.congrArg`),
  and evaluation (`Path.app`).
* `Papers.arxiv_2512_00657.BasicStep` and `Papers.arxiv_2512_00657.Step`: Propositional
  single-step rewrite relations for the groupoid fragment of the LND_EQ-TRS (plus its
  Knuth-Bendix right-cancellation completion rules, which preserve rewrite equivalence and make
  the system convergent).
* `Papers.arxiv_2512_00657.Rw` and `Papers.arxiv_2512_00657.RwEq`: Reflexive-transitive
  closure (`Relation.ReflTransGen`) and equivalence closure (`Relation.EqvGen`) of `Step`,
  along with the quotient `PathQuot`.
* `Papers.arxiv_2512_00657.GlobularSet`, `Papers.arxiv_2512_00657.WeakOmegaCategory`, and
  `Papers.arxiv_2512_00657.WeakOmegaGroupoid`: Globular sets, weak ω-categories, and weak
  ω-groupoids with explicit coherence witnesses (associator, unitors, inverse laws, pentagon,
  triangle, interchange) and Batanin-style contractibility at dimensions `≥ 3`.
-/

namespace Papers.arxiv_2512_00657

public section

universe u v w

/-! ### Section 2.3–2.4: Computational Paths and the Path-Based Identity Type -/

/-- A computational path from `a` to `b` in `A` (`main.tex:145-147`, Definition: Computational
Path). Each atomic step `atom label eq` names a definitional-equality rule application witnessing
`a = b`, and compound paths are formed by reflexivity `refl`, symmetry `symm`, and transitivity
`trans`. -/
inductive Path {A : Type u} : A → A → Type u where
  /-- An atomic rewrite step labeled by the rule name witnessing `a = b`. -/
  | atom {a b : A} (label : String) (eq : a = b) : Path a b
  /-- The reflexivity path `ρ_a` of zero steps (`main.tex:167`). -/
  | refl (a : A) : Path a a
  /-- Symmetry `σ(p)` reversing a path (`main.tex:169`). -/
  | symm {a b : A} (p : Path a b) : Path b a
  /-- Transitivity `τ(p, q)` concatenating composable paths (`main.tex:171`). -/
  | trans {a b c : A} (p : Path a b) (q : Path b c) : Path a c

namespace Path

/-- Underlying propositional equality witnessed by a computational path (`main.tex:188`). -/
theorem toEq {A : Type u} : {a b : A} → Path a b → a = b
  | _, _, .atom _ h => h
  | _, _, .refl _ => rfl
  | _, _, .symm p => p.toEq.symm
  | _, _, .trans p q => p.toEq.trans q.toEq

/-- Canonical computational path induced by a propositional equality `a = b` (`main.tex:189`). -/
@[expose]
def ofEq {A : Type u} {a b : A} (h : a = b) : Path a b :=
  h ▸ Path.refl a

/-- The `REWR` elimination rule for the path-based identity type (`main.tex:193-198`). -/
@[expose]
def rewr {A : Type u} {a b : A} {C : Path a b → Sort v} (m : Path a b)
    (h : (g : Path a b) → C g) : C m :=
  h m

/-- Function congruence `μ_f` lifting a path along `f : A → B` (`main.tex:177`). -/
@[expose]
def congrArg {A : Type u} {B : Type v} (f : A → B) :
    {a b : A} → Path a b → Path (f a) (f b)
  | _, _, .atom l h => .atom l (_root_.congrArg f h)
  | _, _, .refl a => .refl (f a)
  | _, _, .symm p => .symm (congrArg f p)
  | _, _, .trans p q => .trans (congrArg f p) (congrArg f q)

/-- Application congruence `ν` evaluating a path between functions at an argument `x`
(`main.tex:135, 255`). -/
@[expose]
def app {A : Type u} {B : Type v} {f g : A → B} (p : Path f g) (x : A) :
    Path (f x) (g x) :=
  congrArg (fun k ↦ k x) p

/-- Lambda-abstraction congruence `ξ` lifting a pointwise equality family to a path between
functions (`main.tex:133, 178`). -/
@[expose]
def xi {A : Type u} {B : Type v} {f g : A → B} (label : String)
    (h : ∀ x : A, Path (f x) (g x)) : Path f g :=
  .atom label (funext fun x ↦ (h x).toEq)

/-- Example computational path `τ(η, τ(β, β))` recording a three-step `βη`-reduction sequence
(`main.tex:149-162`, Example). -/
@[expose]
def exampleBetaEtaPath {A : Type u} {a b c d : A}
    (hη : a = b) (hβ₁ : b = c) (hβ₂ : c = d) : Path a d :=
  .trans (.atom "eta" hη) (.trans (.atom "beta" hβ₁) (.atom "beta" hβ₂))

@[simp]
theorem ofEq_rfl {A : Type u} (a : A) : Path.ofEq (rfl : a = a) = Path.refl a :=
  rfl

/-- Extracting the equality proof from `Path.ofEq h` recovers `h`. -/
theorem toEq_ofEq {A : Type u} {a b : A} (h : a = b) : (Path.ofEq h).toEq = h := by
  cases h
  rfl

@[simp]
theorem congrArg_refl {A : Type u} {B : Type v} (f : A → B) (a : A) :
    congrArg f (.refl a) = .refl (f a) :=
  rfl

@[simp]
theorem congrArg_symm {A : Type u} {B : Type v} (f : A → B) {a b : A} (p : Path a b) :
    congrArg f (.symm p) = .symm (congrArg f p) :=
  rfl

@[simp]
theorem congrArg_trans {A : Type u} {B : Type v} (f : A → B) {a b c : A}
    (p : Path a b) (q : Path b c) :
    congrArg f (.trans p q) = .trans (congrArg f p) (congrArg f q) :=
  rfl

/-- Congruence composition law `▷_{cf}`: `μ_g(μ_f(p)) = μ_{g ∘ f}(p)` (`main.tex:245`). -/
theorem congrArg_comp {A : Type u} {B : Type v} {C : Type w}
    (g : B → C) (f : A → B) {a b : A} (p : Path a b) :
    congrArg g (congrArg f p) = congrArg (g ∘ f) p := by
  induction p with
  | atom _ _ => rfl
  | refl _ => rfl
  | symm p ih => simp only [congrArg_symm, ih]
  | trans p q ihp ihq => simp only [congrArg_trans, ihp, ihq]

/-- Congruence identity law `▷_{ci}`: `μ_id(p) = p` (`main.tex:246`). -/
theorem congrArg_id {A : Type u} {a b : A} (p : Path a b) :
    congrArg id p = p := by
  induction p with
  | atom _ _ => rfl
  | refl _ => rfl
  | symm p ih => simp only [congrArg_symm, ih]
  | trans p q ihp ihq => simp only [congrArg_trans, ihp, ihq]

end Path

/-! ### Section 2.5–2.6: The LND_EQ-TRS Rewrite Step, Rewrite Closure, and Rewrite Equivalence -/

/-- The 8-rule core groupoid fragment of the LND_EQ-TRS closed under subterm positions
(`main.tex:210-237`): `▷_{sr}`, `▷_{ss}`, `▷_{tr}`, `▷_{tsr}`, `▷_{trr}`, `▷_{tlr}`, `▷_{tt}`,
and `▷_{stss}`, plus congruence under `symm` and `trans`. -/
inductive BasicStep {A : Type u} : {a b : A} → Path a b → Path a b → Prop where
  /-- `▷_{sr}`: `σ(ρ) ⇝ ρ` (`main.tex:211`). -/
  | symm_refl (a : A) : BasicStep (.symm (.refl a)) (.refl a)
  /-- `▷_{ss}`: `σ(σ(r)) ⇝ r` (`main.tex:212`). -/
  | symm_symm {a b : A} (p : Path a b) : BasicStep (.symm (.symm p)) p
  /-- `▷_{tr}`: `τ(r, σ(r)) ⇝ ρ` (`main.tex:213`). -/
  | trans_symm {a b : A} (p : Path a b) : BasicStep (.trans p (.symm p)) (.refl a)
  /-- `▷_{tsr}`: `τ(σ(r), r) ⇝ ρ` (`main.tex:214`). -/
  | symm_trans {a b : A} (p : Path a b) : BasicStep (.trans (.symm p) p) (.refl b)
  /-- `▷_{trr}`: `τ(r, ρ) ⇝ r` (`main.tex:215`). -/
  | trans_refl_right {a b : A} (p : Path a b) : BasicStep (.trans p (.refl b)) p
  /-- `▷_{tlr}`: `τ(ρ, r) ⇝ r` (`main.tex:216`). -/
  | trans_refl_left {a b : A} (p : Path a b) : BasicStep (.trans (.refl a) p) p
  /-- `▷_{tt}`: `τ(τ(r, s), t) ⇝ τ(r, τ(s, t))` (`main.tex:225`). -/
  | trans_assoc {a b c d : A} (p : Path a b) (q : Path b c) (r : Path c d) :
      BasicStep (.trans (.trans p q) r) (.trans p (.trans q r))
  /-- `▷_{stss}`: `σ(τ(r, s)) ⇝ τ(σ(s), σ(r))` (`main.tex:234`). -/
  | symm_trans_congr {a b c : A} (p : Path a b) (q : Path b c) :
      BasicStep (.symm (.trans p q)) (.trans (.symm q) (.symm p))
  /-- Subterm rewrite under `symm` (`main.tex:265`). -/
  | symm_congr {a b : A} {p q : Path a b} (h : BasicStep p q) :
      BasicStep (.symm p) (.symm q)
  /-- Subterm rewrite on the left argument of `trans` (`main.tex:265`). -/
  | trans_congr_left {a b c : A} {p₁ p₂ : Path a b} (q : Path b c) (h : BasicStep p₁ p₂) :
      BasicStep (.trans p₁ q) (.trans p₂ q)
  /-- Subterm rewrite on the right argument of `trans` (`main.tex:265`). -/
  | trans_congr_right {a b c : A} (p : Path a b) {q₁ q₂ : Path b c} (h : BasicStep q₁ q₂) :
      BasicStep (.trans p q₁) (.trans p q₂)

/-- Propositional single-step rewrite relation `Step(p, q)` (`main.tex:264-275`, Definitions:
Rewrite Step Relation and Step Type). Includes the 8 basic LND_EQ-TRS groupoid rules, the 2
Knuth-Bendix right-associated inverse cancellation rules (which preserve `RwEq` and yield
convergence), and subterm congruence rules. Because `Step` lands in `Prop`, it is
automatically propositional (`Subsingleton`). -/
inductive Step {A : Type u} : {a b : A} → Path a b → Path a b → Prop where
  /-- `▷_{sr}`: `σ(ρ) ⇝ ρ` (`main.tex:211`). -/
  | symm_refl (a : A) : Step (.symm (.refl a)) (.refl a)
  /-- `▷_{ss}`: `σ(σ(r)) ⇝ r` (`main.tex:212`). -/
  | symm_symm {a b : A} (p : Path a b) : Step (.symm (.symm p)) p
  /-- `▷_{tr}`: `τ(r, σ(r)) ⇝ ρ` (`main.tex:213`). -/
  | trans_symm {a b : A} (p : Path a b) : Step (.trans p (.symm p)) (.refl a)
  /-- `▷_{tsr}`: `τ(σ(r), r) ⇝ ρ` (`main.tex:214`). -/
  | symm_trans {a b : A} (p : Path a b) : Step (.trans (.symm p) p) (.refl b)
  /-- `▷_{trr}`: `τ(r, ρ) ⇝ r` (`main.tex:215`). -/
  | trans_refl_right {a b : A} (p : Path a b) : Step (.trans p (.refl b)) p
  /-- `▷_{tlr}`: `τ(ρ, r) ⇝ r` (`main.tex:216`). -/
  | trans_refl_left {a b : A} (p : Path a b) : Step (.trans (.refl a) p) p
  /-- `▷_{tt}`: `τ(τ(r, s), t) ⇝ τ(r, τ(s, t))` (`main.tex:225`). -/
  | trans_assoc {a b c d : A} (p : Path a b) (q : Path b c) (r : Path c d) :
      Step (.trans (.trans p q) r) (.trans p (.trans q r))
  /-- `▷_{stss}`: `σ(τ(r, s)) ⇝ τ(σ(s), σ(r))` (`main.tex:234`). -/
  | symm_trans_congr {a b c : A} (p : Path a b) (q : Path b c) :
      Step (.symm (.trans p q)) (.trans (.symm q) (.symm p))
  /-- Knuth-Bendix right-associated right-inverse cancellation: `τ(r, τ(σ(r), s)) ⇝ s`. -/
  | trans_symm_cancel {a b c : A} (p : Path a b) (q : Path a c) :
      Step (.trans p (.trans (.symm p) q)) q
  /-- Knuth-Bendix right-associated left-inverse cancellation: `τ(σ(r), τ(r, s)) ⇝ s`. -/
  | symm_trans_cancel {a b c : A} (p : Path a b) (q : Path b c) :
      Step (.trans (.symm p) (.trans p q)) q
  /-- Subterm rewrite under `symm` (`main.tex:265`). -/
  | symm_congr {a b : A} {p q : Path a b} (h : Step p q) :
      Step (.symm p) (.symm q)
  /-- Subterm rewrite on the left argument of `trans` (`main.tex:265`). -/
  | trans_congr_left {a b c : A} {p₁ p₂ : Path a b} (q : Path b c) (h : Step p₁ p₂) :
      Step (.trans p₁ q) (.trans p₂ q)
  /-- Subterm rewrite on the right argument of `trans` (`main.tex:265`). -/
  | trans_congr_right {a b c : A} (p : Path a b) {q₁ q₂ : Path b c} (h : Step q₁ q₂) :
      Step (.trans p q₁) (.trans p q₂)

/-- Every `Step p q` is a proposition: any two witnesses with the same endpoints are equal
(`main.tex:274, 305`, Definition `def:step` and Remark `rem:proof-irrel`). -/
theorem step_subsingleton {A : Type u} {a b : A} {p q : Path a b}
    (s₁ s₂ : Step p q) : s₁ = s₂ :=
  Subsingleton.elim s₁ s₂

/-- Rewrite closure `Rw`: the reflexive-transitive closure of `Step` (`main.tex:277-279`,
Definition: Rewrite Closure). -/
@[expose]
def Rw {A : Type u} {a b : A} : Path a b → Path a b → Prop :=
  Relation.ReflTransGen Step

/-- Rewrite equivalence `RwEq` (`~`): the equivalence closure of `Rw` (equivalently of `Step`)
(`main.tex:281-286`, Definition: Rewrite Equivalence). -/
@[expose]
def RwEq {A : Type u} {a b : A} : Path a b → Path a b → Prop :=
  Relation.EqvGen Step

/-- Setoid of computational paths under rewrite equivalence `RwEq`. -/
@[expose]
def rwEqSetoid {A : Type u} (a b : A) : Setoid (Path a b) :=
  Relation.EqvGen.setoid (r := @Step A a b)

/-- Quotient of computational paths `Path a b` by rewrite equivalence `RwEq`. -/
@[expose]
def PathQuot {A : Type u} (a b : A) : Type u :=
  Quotient (rwEqSetoid a b)

/-- Equivalence closure of `Rw` coincides with `RwEq` (`main.tex:281-286`). -/
theorem rwEq_iff_eqvGen_rw {A : Type u} {a b : A} {p q : Path a b} :
    RwEq p q ↔ Relation.EqvGen Rw p q := by
  constructor
  · intro h
    exact Relation.EqvGen.mono (fun _ _ hs ↦ Relation.ReflTransGen.single hs) _ _ h
  · intro h
    induction h with
    | rel _ _ hr =>
      induction hr with
      | refl => exact Relation.EqvGen.refl _
      | tail _ hs ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hs)
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-! ### Section 2.7: Globular Sets, Weak ω-Categories, and Weak ω-Groupoids -/

/-- A globular set (`main.tex:314-321`, Definition: Globular Set): a sequence of cell types
`Cell n` with source and target maps satisfying the globular identities
`src(src(c)) = src(tgt(c))` and `tgt(src(c)) = tgt(tgt(c))`. -/
structure GlobularSet where
  /-- Type of `n`-cells for each dimension `n : ℕ`. -/
  Cell : ℕ → Type u
  /-- Source boundary map `src : Cell (n + 1) → Cell n`. -/
  src : (n : ℕ) → Cell (n + 1) → Cell n
  /-- Target boundary map `tgt : Cell (n + 1) → Cell n`. -/
  tgt : (n : ℕ) → Cell (n + 1) → Cell n
  /-- First globular identity: `src(src(c)) = src(tgt(c))` (`main.tex:317`). -/
  globular_src : ∀ (n : ℕ) (c : Cell (n + 2)),
    src n (src (n + 1) c) = src n (tgt (n + 1) c)
  /-- Second globular identity: `tgt(src(c)) = tgt(tgt(c))` (`main.tex:318`). -/
  globular_tgt : ∀ (n : ℕ) (c : Cell (n + 2)),
    tgt n (src (n + 1) c) = tgt n (tgt (n + 1) c)

/-- Underlying operations and levelwise 1-categorical coherence data of a weak ω-category
(`main.tex:333-344`, items 1–4 of Definition: Weak ω-Category): globular cells, identities,
composition, associator, unitors, and whiskering on 2-cells. -/
structure WeakOmegaPreCategory extends GlobularSet.{u} where
  /-- Identity `(n + 1)`-cell on an `n`-cell. -/
  idCell : (n : ℕ) → Cell n → Cell (n + 1)
  /-- Source of an identity cell is the original cell (`main.tex:712`). -/
  src_idCell : ∀ (n : ℕ) (c : Cell n), src n (idCell n c) = c
  /-- Target of an identity cell is the original cell (`main.tex:713`). -/
  tgt_idCell : ∀ (n : ℕ) (c : Cell n), tgt n (idCell n c) = c
  /-- Composition of composable `(n + 1)`-cells with `tgt n f = src n g`. -/
  compCell : (n : ℕ) → (f g : Cell (n + 1)) → tgt n f = src n g → Cell (n + 1)
  /-- Source of a composite cell (`main.tex:751`). -/
  src_compCell : ∀ (n : ℕ) (f g : Cell (n + 1)) (h : tgt n f = src n g),
    src n (compCell n f g h) = src n f
  /-- Target of a composite cell (`main.tex:752`). -/
  tgt_compCell : ∀ (n : ℕ) (f g : Cell (n + 1)) (h : tgt n f = src n g),
    tgt n (compCell n f g h) = tgt n g
  /-- Associator `(n + 2)`-cell witnessing `(f ∘ g) ∘ h → f ∘ (g ∘ h)` (`main.tex:848-855`). -/
  assoc : ∀ (n : ℕ) (f g h : Cell (n + 1))
    (hfg : tgt n f = src n g) (hgh : tgt n g = src n h),
    { α : Cell (n + 2) //
      src (n + 1) α =
        compCell n (compCell n f g hfg) h ((tgt_compCell n f g hfg).trans hgh) ∧
      tgt (n + 1) α =
        compCell n f (compCell n g h hgh) (hfg.trans (src_compCell n g h hgh).symm) }
  /-- Left unitor `(n + 2)`-cell witnessing `id(src(f)) ∘ f → f` (`main.tex:883-889`). -/
  leftUnit : ∀ (n : ℕ) (f : Cell (n + 1)),
    { l : Cell (n + 2) //
      src (n + 1) l = compCell n (idCell n (src n f)) f (tgt_idCell n (src n f)) ∧
      tgt (n + 1) l = f }
  /-- Right unitor `(n + 2)`-cell witnessing `f ∘ id(tgt(f)) → f` (`main.tex:914-920`). -/
  rightUnit : ∀ (n : ℕ) (f : Cell (n + 1)),
    { r : Cell (n + 2) //
      src (n + 1) r = compCell n f (idCell n (tgt n f)) (src_idCell n (tgt n f)).symm ∧
      tgt (n + 1) r = f }
  /-- Left whiskering of a 2-cell `α` by a composable 1-cell `h` (`main.tex:1030`). -/
  whiskerLeft : (h : Cell 1) → (α : Cell 2) → tgt 0 h = src 0 (src 1 α) → Cell 2
  /-- Source of a left-whiskered 2-cell. -/
  src_whiskerLeft : ∀ (h : Cell 1) (α : Cell 2) (hc : tgt 0 h = src 0 (src 1 α)),
    src 1 (whiskerLeft h α hc) = compCell 0 h (src 1 α) hc
  /-- Target of a left-whiskered 2-cell. -/
  tgt_whiskerLeft : ∀ (h : Cell 1) (α : Cell 2) (hc : tgt 0 h = src 0 (src 1 α)),
    tgt 1 (whiskerLeft h α hc) =
      compCell 0 h (tgt 1 α) (hc.trans (globular_src 0 α))
  /-- Right whiskering of a 2-cell `α` by a composable 1-cell `g` (`main.tex:1029`). -/
  whiskerRight : (α : Cell 2) → (g : Cell 1) → tgt 0 (src 1 α) = src 0 g → Cell 2
  /-- Source of a right-whiskered 2-cell. -/
  src_whiskerRight : ∀ (α : Cell 2) (g : Cell 1) (hc : tgt 0 (src 1 α) = src 0 g),
    src 1 (whiskerRight α g hc) = compCell 0 (src 1 α) g hc
  /-- Target of a right-whiskered 2-cell. -/
  tgt_whiskerRight : ∀ (α : Cell 2) (g : Cell 1) (hc : tgt 0 (src 1 α) = src 0 g),
    tgt 1 (whiskerRight α g hc) =
      compCell 0 (tgt 1 α) g ((globular_tgt 0 α).symm.trans hc)

namespace WeakOmegaPreCategory

/-- Congruence of `compCell` in both cell arguments (independent of the proof argument). -/
theorem compCell_congr (C : WeakOmegaPreCategory.{u}) {n : ℕ}
    {f₁ f₂ g₁ g₂ : C.Cell (n + 1)} (hf : f₁ = f₂) (hg : g₁ = g₂)
    (h₁ : C.tgt n f₁ = C.src n g₁) (h₂ : C.tgt n f₂ = C.src n g₂) :
    C.compCell n f₁ g₁ h₁ = C.compCell n f₂ g₂ h₂ := by
  subst hf
  subst hg
  rfl

/-- Left composite 2-cell of the pentagon diagram (`main.tex:1056`). -/
@[expose]
def pentagonLeft (C : WeakOmegaPreCategory.{u}) (f g h k : C.Cell 1)
    (hfg : C.tgt 0 f = C.src 0 g) (hgh : C.tgt 0 g = C.src 0 h)
    (hhk : C.tgt 0 h = C.src 0 k) : C.Cell 2 :=
  let fg := C.compCell 0 f g hfg
  let hk := C.compCell 0 h k hhk
  let hfg_h : C.tgt 0 fg = C.src 0 h := (C.tgt_compCell 0 f g hfg).trans hgh
  let hg_hk : C.tgt 0 g = C.src 0 hk := hgh.trans (C.src_compCell 0 h k hhk).symm
  let α₁ := (C.assoc 0 fg h k hfg_h hhk).1
  let α₂ := (C.assoc 0 f g hk hfg hg_hk).1
  C.compCell 1 α₁ α₂
    ((C.assoc 0 fg h k hfg_h hhk).2.2.trans (C.assoc 0 f g hk hfg hg_hk).2.1.symm)

/-- Right composite 2-cell of the pentagon diagram (`main.tex:1057`). -/
@[expose]
def pentagonRight (C : WeakOmegaPreCategory.{u}) (f g h k : C.Cell 1)
    (hfg : C.tgt 0 f = C.src 0 g) (hgh : C.tgt 0 g = C.src 0 h)
    (hhk : C.tgt 0 h = C.src 0 k) : C.Cell 2 :=
  let gh := C.compCell 0 g h hgh
  let hf_gh : C.tgt 0 f = C.src 0 gh := hfg.trans (C.src_compCell 0 g h hgh).symm
  let hgh_k : C.tgt 0 gh = C.src 0 k := (C.tgt_compCell 0 g h hgh).trans hhk
  let α₃ := (C.assoc 0 f g h hfg hgh).1
  let α₄ := (C.assoc 0 f gh k hf_gh hgh_k).1
  let α₅ := (C.assoc 0 g h k hgh hhk).1
  let hwR : C.tgt 0 (C.src 1 α₃) = C.src 0 k := by
    rw [(C.assoc 0 f g h hfg hgh).2.1, C.tgt_compCell]
    exact hhk
  let wR := C.whiskerRight α₃ k hwR
  let hwL : C.tgt 0 f = C.src 0 (C.src 1 α₅) := by
    rw [(C.assoc 0 g h k hgh hhk).2.1, C.src_compCell, C.src_compCell]
    exact hfg
  let wL := C.whiskerLeft f α₅ hwL
  let hM : C.tgt 1 wR = C.src 1 α₄ := by
    rw [C.tgt_whiskerRight, (C.assoc 0 f gh k hf_gh hgh_k).2.1]
    exact C.compCell_congr (C.assoc 0 f g h hfg hgh).2.2 rfl _ _
  let mid := C.compCell 1 wR α₄ hM
  let hR : C.tgt 1 mid = C.src 1 wL := by
    rw [C.tgt_compCell, C.src_whiskerLeft, (C.assoc 0 f gh k hf_gh hgh_k).2.2]
    exact C.compCell_congr rfl (C.assoc 0 g h k hgh hhk).2.1.symm _ _
  C.compCell 1 mid wL hR

/-- Left composite 2-cell of the triangle diagram (`main.tex:1081`). -/
@[expose]
def triangleLeft (C : WeakOmegaPreCategory.{u}) (f g : C.Cell 1)
    (hfg : C.tgt 0 f = C.src 0 g) : C.Cell 2 :=
  let i := C.idCell 0 (C.tgt 0 f)
  let hf_i : C.tgt 0 f = C.src 0 i := (C.src_idCell 0 (C.tgt 0 f)).symm
  let hi_g : C.tgt 0 i = C.src 0 g := (C.tgt_idCell 0 (C.tgt 0 f)).trans hfg
  let α := (C.assoc 0 f i g hf_i hi_g).1
  let l := (C.leftUnit 0 g).1
  let hwL : C.tgt 0 f = C.src 0 (C.src 1 l) := by
    rw [(C.leftUnit 0 g).2.1, C.src_compCell, C.src_idCell]
    exact hfg
  let wL := C.whiskerLeft f l hwL
  let hTri : C.tgt 1 α = C.src 1 wL := by
    rw [(C.assoc 0 f i g hf_i hi_g).2.2, C.src_whiskerLeft]
    apply C.compCell_congr rfl
    rw [(C.leftUnit 0 g).2.1]
    exact C.compCell_congr (_root_.congrArg (C.idCell 0) hfg) rfl _ _
  C.compCell 1 α wL hTri

/-- Right 2-cell of the triangle diagram (`main.tex:1082`). -/
@[expose]
def triangleRight (C : WeakOmegaPreCategory.{u}) (f g : C.Cell 1)
    (hfg : C.tgt 0 f = C.src 0 g) : C.Cell 2 :=
  let r := (C.rightUnit 0 f).1
  let hwR : C.tgt 0 (C.src 1 r) = C.src 0 g := by
    rw [(C.rightUnit 0 f).2.1, C.tgt_compCell, C.tgt_idCell]
    exact hfg
  C.whiskerRight r g hwR

/-- Left whiskering composite in the interchange law (`main.tex:1102`). -/
@[expose]
def interchangeLeft (C : WeakOmegaPreCategory.{u}) (α β : C.Cell 2)
    (hc : C.tgt 0 (C.src 1 α) = C.src 0 (C.src 1 β)) : C.Cell 2 :=
  let h₁ : C.tgt 0 (C.tgt 1 α) = C.src 0 (C.src 1 β) :=
    (C.globular_tgt 0 α).symm.trans hc
  C.compCell 1 (C.whiskerRight α (C.src 1 β) hc) (C.whiskerLeft (C.tgt 1 α) β h₁)
    ((C.tgt_whiskerRight α (C.src 1 β) hc).trans (C.src_whiskerLeft (C.tgt 1 α) β h₁).symm)

/-- Right whiskering composite in the interchange law (`main.tex:1102`). -/
@[expose]
def interchangeRight (C : WeakOmegaPreCategory.{u}) (α β : C.Cell 2)
    (hc : C.tgt 0 (C.src 1 α) = C.src 0 (C.src 1 β)) : C.Cell 2 :=
  let h₂ : C.tgt 0 (C.src 1 α) = C.src 0 (C.tgt 1 β) :=
    hc.trans (C.globular_src 0 β)
  C.compCell 1 (C.whiskerLeft (C.src 1 α) β hc) (C.whiskerRight α (C.tgt 1 β) h₂)
    ((C.tgt_whiskerLeft (C.src 1 α) β hc).trans (C.src_whiskerRight α (C.tgt 1 β) h₂).symm)

end WeakOmegaPreCategory

/-- A weak ω-category (`main.tex:333-344`, Definition: Weak ω-Category): a weak
ω-precategory equipped with pentagon, triangle, and interchange 3-cells and Batanin-style
contractibility at all dimensions `≥ 3`. -/
structure WeakOmegaCategory extends WeakOmegaPreCategory.{u} where
  /-- Pentagon coherence 3-cell for four composable 1-cells (`main.tex:1048-1059`). -/
  pentagon : ∀ (f g h k : Cell 1)
    (hfg : tgt 0 f = src 0 g) (hgh : tgt 0 g = src 0 h) (hhk : tgt 0 h = src 0 k),
    { π : Cell 3 //
      src 2 π = toWeakOmegaPreCategory.pentagonLeft f g h k hfg hgh hhk ∧
      tgt 2 π = toWeakOmegaPreCategory.pentagonRight f g h k hfg hgh hhk }
  /-- Triangle coherence 3-cell for two composable 1-cells (`main.tex:1073-1084`). -/
  triangle : ∀ (f g : Cell 1) (hfg : tgt 0 f = src 0 g),
    { θ : Cell 3 //
      src 2 θ = toWeakOmegaPreCategory.triangleLeft f g hfg ∧
      tgt 2 θ = toWeakOmegaPreCategory.triangleRight f g hfg }
  /-- Interchange 3-cell relating horizontal whiskerings (`main.tex:1098-1105`). -/
  interchange : ∀ (α β : Cell 2) (hc : tgt 0 (src 1 α) = src 0 (src 1 β)),
    { ι : Cell 3 //
      src 2 ι = toWeakOmegaPreCategory.interchangeLeft α β hc ∧
      tgt 2 ι = toWeakOmegaPreCategory.interchangeRight α β hc }
  /-- Batanin-style contractibility at all dimensions `≥ 3` (`main.tex:635-642, 668-675`):
  any two parallel `(n + 2)`-cells are connected by an `(n + 3)`-cell. -/
  contract : ∀ (n : ℕ) (c₁ c₂ : Cell (n + 2)),
    src (n + 1) c₁ = src (n + 1) c₂ → tgt (n + 1) c₁ = tgt (n + 1) c₂ →
    { χ : Cell (n + 3) // src (n + 2) χ = c₁ ∧ tgt (n + 2) χ = c₂ }

/-- A weak ω-groupoid (`main.tex:346-348`, Definition: Weak ω-Groupoid): a weak ω-category
in which every `(n + 1)`-cell has an inverse witnessed by `(n + 2)`-cells for left inverse,
right inverse, and double inverse. -/
structure WeakOmegaGroupoid extends WeakOmegaCategory.{u} where
  /-- Inverse of an `(n + 1)`-cell. -/
  invCell : (n : ℕ) → Cell (n + 1) → Cell (n + 1)
  /-- Source of an inverse cell is the target of the original (`main.tex:788`). -/
  src_invCell : ∀ (n : ℕ) (f : Cell (n + 1)), src n (invCell n f) = tgt n f
  /-- Target of an inverse cell is the source of the original (`main.tex:789`). -/
  tgt_invCell : ∀ (n : ℕ) (f : Cell (n + 1)), tgt n (invCell n f) = src n f
  /-- Left inverse `(n + 2)`-cell witnessing `inv(f) ∘ f → id(tgt(f))` (`main.tex:936-942`). -/
  leftInv : ∀ (n : ℕ) (f : Cell (n + 1)),
    { ιL : Cell (n + 2) //
      src (n + 1) ιL = compCell n (invCell n f) f (tgt_invCell n f) ∧
      tgt (n + 1) ιL = idCell n (tgt n f) }
  /-- Right inverse `(n + 2)`-cell witnessing `f ∘ inv(f) → id(src(f))` (`main.tex:962-968`). -/
  rightInv : ∀ (n : ℕ) (f : Cell (n + 1)),
    { ιR : Cell (n + 2) //
      src (n + 1) ιR = compCell n f (invCell n f) (src_invCell n f).symm ∧
      tgt (n + 1) ιR = idCell n (src n f) }
  /-- Double inverse `(n + 2)`-cell witnessing `inv(inv(f)) → f` (`main.tex:984-989`). -/
  doubleInv : ∀ (n : ℕ) (f : Cell (n + 1)),
    { δ : Cell (n + 2) //
      src (n + 1) δ = invCell n (invCell n f) ∧ tgt (n + 1) δ = f }

end

end Papers.arxiv_2512_00657
