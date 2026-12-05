module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Płaczek, "Complexity of
   Nonassociative Lambek Calculus with classical logic", arXiv:2501.00493,
   https://arxiv.org/abs/2501.00493, DOI: https://doi.org/10.4204/EPTCS.415.15. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.ResiduatedGroupoid

/-!
# Algebraic Models and Sequent Calculus for BFNL

Under standard Lean axioms, this module formalizes the nonassociative residuated algebraic
hierarchy and the bunched sequent calculus for the Boolean Full Nonassociative Lambek Calculus
(BFNL), following Sections 1, 2, and 4 of Płaczek (`arXiv:2501.00493`, `example.tex`).

## Main definitions

- `Papers.arxiv_2501_00493.ResiduatedGroupoid`,
  `Papers.arxiv_2501_00493.UnitalResiduatedGroupoid`,
  `Papers.arxiv_2501_00493.NonAssocResiduatedLattice`,
  `Papers.arxiv_2501_00493.ResiduatedBooleanAlgebra`: 1-to-1 recalls of the nonassociative
  residuated algebraic structures of Section 1 (`example.tex:105-145`) from `PaperLib`.
- `Papers.arxiv_2501_00493.Formula`, `Papers.arxiv_2501_00493.Formula.size`,
  `Papers.arxiv_2501_00493.sequentSize`, `Papers.arxiv_2501_00493.Bunch`,
  `Papers.arxiv_2501_00493.Context`, `Papers.arxiv_2501_00493.BunchEquiv`,
  `Papers.arxiv_2501_00493.Sequent`: BFNL syntax, syntactic size measure `s`, biunital
  bigroupoid equivalence on bunches, and bunched sequents (`example.tex:160-171`, `550-559`).
- `Papers.arxiv_2501_00493.Provable`, `Papers.arxiv_2501_00493.Formula.eval`,
  `Papers.arxiv_2501_00493.Bunch.eval`, `Papers.arxiv_2501_00493.Bunch.toFormula`: bunched
  sequent calculus rules (`example.tex:173-192`) and algebraic valuation (`example.tex:194-202`).
- `Papers.arxiv_2501_00493.Entails`, `Papers.arxiv_2501_00493.EntailsSequents`: finitary
  semantic consequence for formula sequents and general bunched sequents (`example.tex:548`, `585`).

## Main results

- `Papers.arxiv_2501_00493.Provable.sound`: soundness of the bunched sequent calculus with
  respect to all residuated Boolean algebras.
- `Papers.arxiv_2501_00493.entailsSequents_iff_entails`: equivalence of semantic consequence for
  general bunched sequents with semantic consequence for their formula translations
  (`example.tex:548`).
-/

public section

namespace Papers.arxiv_2501_00493

open PaperLib

/-! ### Nonassociative residuated algebraic hierarchy (Section 1) -/

/-- Definition 1.1 (`example.tex:105-111`): a nonassociative residuated groupoid
`G = (G, ⊗, \, /, ≤)`. -/
abbrev ResiduatedGroupoid (G : Type*) := PaperLib.ResiduatedGroupoid G

/-- Definition 1.2 (`example.tex:117-123`): a unital residuated groupoid
`(G, ⊗, \, /, 1, ≤)`. -/
abbrev UnitalResiduatedGroupoid (G : Type*) := PaperLib.UnitalResiduatedGroupoid G

/-- Definition 1.3 (`example.tex:129-131`): a nonassociative residuated lattice
`(G, ⊗, \, /, ∨, ∧, 1, ⊤, ⊥, ≤)`. -/
abbrev NonAssocResiduatedLattice (G : Type*) := PaperLib.NonAssocResiduatedLattice G

/-- Definition 1.4 (`example.tex:143-145`): a residuated Boolean algebra
`(G, ⊗, \, /, ∨, ∧, ¬, 1, ⊤, ⊥, ≤)`. -/
abbrev ResiduatedBooleanAlgebra (G : Type*) := PaperLib.ResiduatedBooleanAlgebra G

/-! ### BFNL syntax: formulas, bunches, contexts, and sequents (Sections 2 and 4) -/

/-- Formulas of the Boolean Full Nonassociative Lambek Calculus (BFNL) over a variable type `V`
(`example.tex:160`). -/
inductive Formula (V : Type*) where
  /-- Propositional variable. -/
  | var (v : V)
  /-- Multiplicative unit constant `1`. -/
  | one
  /-- Additive top constant `⊤`. -/
  | top
  /-- Additive bottom constant `⊥`. -/
  | bot
  /-- Classical negation `¬`. -/
  | neg (a : Formula V)
  /-- Nonassociative product `⊗`. -/
  | prod (a b : Formula V)
  /-- Left residual `\`. -/
  | ldiv (a b : Formula V)
  /-- Right residual `/`. -/
  | rdiv (a b : Formula V)
  /-- Additive conjunction `∧`. -/
  | inf (a b : Formula V)
  /-- Additive disjunction `∨`. -/
  | sup (a b : Formula V)
  deriving DecidableEq

/-- Syntactic size `s(A)` of a BFNL formula (`example.tex:550-558`): atoms and constants have size
`1`, negation adds `1`, and each binary connective sums its subformula sizes plus `1`. -/
@[expose]
def Formula.size {V : Type*} : Formula V → ℕ
  | .var _ => 1
  | .one => 1
  | .top => 1
  | .bot => 1
  | .neg a => a.size + 1
  | .prod a b => a.size + b.size + 1
  | .ldiv a b => a.size + b.size + 1
  | .rdiv a b => a.size + b.size + 1
  | .inf a b => a.size + b.size + 1
  | .sup a b => a.size + b.size + 1

@[simp, grind =] theorem Formula.size_var {V : Type*} (v : V) : (Formula.var v).size = 1 := rfl
@[simp, grind =] theorem Formula.size_one {V : Type*} : (Formula.one : Formula V).size = 1 := rfl
@[simp, grind =] theorem Formula.size_top {V : Type*} : (Formula.top : Formula V).size = 1 := rfl
@[simp, grind =] theorem Formula.size_bot {V : Type*} : (Formula.bot : Formula V).size = 1 := rfl
@[simp, grind =] theorem Formula.size_neg {V : Type*} (a : Formula V) :
    (Formula.neg a).size = a.size + 1 := rfl
@[simp, grind =] theorem Formula.size_prod {V : Type*} (a b : Formula V) :
    (Formula.prod a b).size = a.size + b.size + 1 := rfl
@[simp, grind =] theorem Formula.size_ldiv {V : Type*} (a b : Formula V) :
    (Formula.ldiv a b).size = a.size + b.size + 1 := rfl
@[simp, grind =] theorem Formula.size_rdiv {V : Type*} (a b : Formula V) :
    (Formula.rdiv a b).size = a.size + b.size + 1 := rfl
@[simp, grind =] theorem Formula.size_inf {V : Type*} (a b : Formula V) :
    (Formula.inf a b).size = a.size + b.size + 1 := rfl
@[simp, grind =] theorem Formula.size_sup {V : Type*} (a b : Formula V) :
    (Formula.sup a b).size = a.size + b.size + 1 := rfl

/-- Every formula has strictly positive syntactic size. -/
theorem Formula.size_pos {V : Type*} (a : Formula V) : 0 < a.size := by
  cases a <;> simp [Formula.size]

/-- Size `s(G ⇒ C) = s(G) + s(C)` of a formula sequent `g ⇒ c` (`example.tex:558`). -/
@[expose]
def sequentSize {V : Type*} (g c : Formula V) : ℕ := g.size + c.size

@[simp, grind =]
theorem sequentSize_eq {V : Type*} (g c : Formula V) :
    sequentSize g c = g.size + c.size := rfl

/-- Bunches for the nonassociative sequent calculus (`example.tex:164-168`): binary trees over
formulas and the two structural units `ε` (for comma) and `δ` (for semicolon). -/
inductive Bunch (V : Type*) where
  /-- Single formula leaf. -/
  | form (a : Formula V)
  /-- Multiplicative unit leaf `ε` (empty bunch). -/
  | eps
  /-- Additive unit leaf `δ`. -/
  | delta
  /-- Multiplicative structural connective `,`. -/
  | comma (l r : Bunch V)
  /-- Additive structural connective `;`. -/
  | semi (l r : Bunch V)
  deriving DecidableEq

/-- A one-hole bunch context `Γ[_]` (`example.tex:168`). -/
inductive Context (V : Type*) where
  /-- The hole `_`. -/
  | hole
  /-- Hole in the left subtree of a comma node. -/
  | commaL (c : Context V) (r : Bunch V)
  /-- Hole in the right subtree of a comma node. -/
  | commaR (l : Bunch V) (c : Context V)
  /-- Hole in the left subtree of a semicolon node. -/
  | semiL (c : Context V) (r : Bunch V)
  /-- Hole in the right subtree of a semicolon node. -/
  | semiR (l : Bunch V) (c : Context V)
  deriving DecidableEq

/-- Substitution `Γ[Δ]` of a bunch `Δ` into the unique hole of a context `Γ[_]`. -/
@[expose]
def Context.fill {V : Type*} : Context V → Bunch V → Bunch V
  | .hole, b => b
  | .commaL c r, b => .comma (c.fill b) r
  | .commaR l c, b => .comma l (c.fill b)
  | .semiL c r, b => .semi (c.fill b) r
  | .semiR l c, b => .semi l (c.fill b)

@[simp, grind =] theorem Context.fill_hole {V : Type*} (b : Bunch V) :
    Context.hole.fill b = b := rfl
@[simp, grind =] theorem Context.fill_commaL {V : Type*} (c : Context V) (r b : Bunch V) :
    (Context.commaL c r).fill b = .comma (c.fill b) r := rfl
@[simp, grind =] theorem Context.fill_commaR {V : Type*} (l : Bunch V) (c : Context V)
    (b : Bunch V) : (Context.commaR l c).fill b = .comma l (c.fill b) := rfl
@[simp, grind =] theorem Context.fill_semiL {V : Type*} (c : Context V) (r b : Bunch V) :
    (Context.semiL c r).fill b = .semi (c.fill b) r := rfl
@[simp, grind =] theorem Context.fill_semiR {V : Type*} (l : Bunch V) (c : Context V)
    (b : Bunch V) : (Context.semiR l c).fill b = .semi l (c.fill b) := rfl

/-- Free biunital bigroupoid equivalence on bunches (`example.tex:164`): `ε` is a two-sided unit
for `,` and `δ` is a two-sided unit for `;`. -/
inductive BunchEquiv {V : Type*} : Bunch V → Bunch V → Prop where
  /-- Reflexivity. -/
  | refl (b : Bunch V) : BunchEquiv b b
  /-- Symmetry. -/
  | symm {b₁ b₂ : Bunch V} : BunchEquiv b₁ b₂ → BunchEquiv b₂ b₁
  /-- Transitivity. -/
  | trans {b₁ b₂ b₃ : Bunch V} : BunchEquiv b₁ b₂ → BunchEquiv b₂ b₃ → BunchEquiv b₁ b₃
  /-- Congruence for comma. -/
  | comma_congr {l₁ l₂ r₁ r₂ : Bunch V} :
      BunchEquiv l₁ l₂ → BunchEquiv r₁ r₂ → BunchEquiv (.comma l₁ r₁) (.comma l₂ r₂)
  /-- Congruence for semicolon. -/
  | semi_congr {l₁ l₂ r₁ r₂ : Bunch V} :
      BunchEquiv l₁ l₂ → BunchEquiv r₁ r₂ → BunchEquiv (.semi l₁ r₁) (.semi l₂ r₂)
  /-- Left unit law `(ε, Γ) ≡ Γ`. -/
  | eps_comma (b : Bunch V) : BunchEquiv (.comma .eps b) b
  /-- Right unit law `(Γ, ε) ≡ Γ`. -/
  | comma_eps (b : Bunch V) : BunchEquiv (.comma b .eps) b
  /-- Left unit law `(δ; Γ) ≡ Γ`. -/
  | delta_semi (b : Bunch V) : BunchEquiv (.semi .delta b) b
  /-- Right unit law `(Γ; δ) ≡ Γ`. -/
  | semi_delta (b : Bunch V) : BunchEquiv (.semi b .delta) b

/-- Biunital bigroupoid equivalence is preserved under substituting into any bunch context. -/
theorem BunchEquiv.fill_congr {V : Type*} (c : Context V) {b₁ b₂ : Bunch V}
    (h : BunchEquiv b₁ b₂) : BunchEquiv (c.fill b₁) (c.fill b₂) := by
  induction c with
  | hole => exact h
  | commaL c r ih => exact .comma_congr ih (.refl r)
  | commaR l c ih => exact .comma_congr (.refl l) ih
  | semiL c r ih => exact .semi_congr ih (.refl r)
  | semiR l c ih => exact .semi_congr (.refl l) ih

/-- A bunched sequent `Γ ⇒ A` (`example.tex:170`). -/
@[ext]
structure Sequent (V : Type*) where
  /-- Antecedent bunch `Γ`. -/
  lhs : Bunch V
  /-- Succedent formula `A`. -/
  rhs : Formula V
  deriving DecidableEq

/-! ### Sequent calculus for BFNL (`example.tex:173-192`) -/

/-- Derivability `Γ ⇒ A` in the bunched sequent calculus for BFNL. -/
inductive Provable {V : Type*} : Bunch V → Formula V → Prop where
  /-- Identity axiom `A ⇒ A`. -/
  | id (a : Formula V) : Provable (.form a) a
  /-- Cut rule. -/
  | cut (c : Context V) {Γ : Bunch V} {a b : Formula V} :
      Provable Γ a → Provable (c.fill (.form a)) b → Provable (c.fill Γ) b
  /-- Left product rule `(⊗ ⇒)`. -/
  | prod_left (c : Context V) {a b d : Formula V} :
      Provable (c.fill (.comma (.form a) (.form b))) d →
      Provable (c.fill (.form (.prod a b))) d
  /-- Right product rule `(⇒ ⊗)`. -/
  | prod_right {Γ Δ : Bunch V} {a b : Formula V} :
      Provable Γ a → Provable Δ b → Provable (.comma Γ Δ) (.prod a b)
  /-- Left `\` rule `(\ ⇒)`. -/
  | ldiv_left (c : Context V) {Θ : Bunch V} {a b d : Formula V} :
      Provable (c.fill (.form b)) d → Provable Θ a →
      Provable (c.fill (.comma Θ (.form (.ldiv a b)))) d
  /-- Right `\` rule `(⇒ \)`. -/
  | ldiv_right {Γ : Bunch V} {a b : Formula V} :
      Provable (.comma (.form a) Γ) b → Provable Γ (.ldiv a b)
  /-- Left `/` rule `(/ ⇒)`. -/
  | rdiv_left (c : Context V) {Θ : Bunch V} {a b d : Formula V} :
      Provable (c.fill (.form a)) d → Provable Θ b →
      Provable (c.fill (.comma (.form (.rdiv a b)) Θ)) d
  /-- Right `/` rule `(⇒ /)`. -/
  | rdiv_right {Γ : Bunch V} {a b : Formula V} :
      Provable (.comma Γ (.form b)) a → Provable Γ (.rdiv a b)
  /-- Left conjunction rule `(∧ ⇒)`. -/
  | inf_left (c : Context V) {a b d : Formula V} :
      Provable (c.fill (.semi (.form a) (.form b))) d →
      Provable (c.fill (.form (.inf a b))) d
  /-- Right conjunction rule `(⇒ ∧)`. -/
  | inf_right {Γ : Bunch V} {a b : Formula V} :
      Provable Γ a → Provable Γ b → Provable Γ (.inf a b)
  /-- Left disjunction rule `(∨ ⇒)`. -/
  | sup_left (c : Context V) {a b d : Formula V} :
      Provable (c.fill (.form a)) d → Provable (c.fill (.form b)) d →
      Provable (c.fill (.form (.sup a b))) d
  /-- First right disjunction rule `(⇒ ∨)`. -/
  | sup_right_l {Γ : Bunch V} {a b : Formula V} :
      Provable Γ a → Provable Γ (.sup a b)
  /-- Second right disjunction rule `(⇒ ∨)`. -/
  | sup_right_r {Γ : Bunch V} {a b : Formula V} :
      Provable Γ b → Provable Γ (.sup a b)
  /-- First left top rule `(⊤ ⇒)`. -/
  | top_left_l (c : Context V) {Δ : Bunch V} {d : Formula V} :
      Provable (c.fill Δ) d → Provable (c.fill (.semi (.form .top) Δ)) d
  /-- Second left top rule `(⊤ ⇒)`. -/
  | top_left_r (c : Context V) {Δ : Bunch V} {d : Formula V} :
      Provable (c.fill Δ) d → Provable (c.fill (.semi Δ (.form .top))) d
  /-- Right top axiom `(⇒ ⊤)`. -/
  | top_right (Γ : Bunch V) : Provable Γ .top
  /-- Left bottom axiom `(⊥ ⇒)`. -/
  | bot_left (c : Context V) (d : Formula V) : Provable (c.fill (.form .bot)) d
  /-- Semicolon associativity (forward). -/
  | semi_assoc_l (c : Context V) {Δ₁ Δ₂ Δ₃ : Bunch V} {d : Formula V} :
      Provable (c.fill (.semi Δ₁ (.semi Δ₂ Δ₃))) d →
      Provable (c.fill (.semi (.semi Δ₁ Δ₂) Δ₃)) d
  /-- Semicolon associativity (backward). -/
  | semi_assoc_r (c : Context V) {Δ₁ Δ₂ Δ₃ : Bunch V} {d : Formula V} :
      Provable (c.fill (.semi (.semi Δ₁ Δ₂) Δ₃)) d →
      Provable (c.fill (.semi Δ₁ (.semi Δ₂ Δ₃))) d
  /-- Semicolon exchange `(∧-ex)`. -/
  | semi_ex (c : Context V) {Δ Θ : Bunch V} {d : Formula V} :
      Provable (c.fill (.semi Δ Θ)) d → Provable (c.fill (.semi Θ Δ)) d
  /-- Semicolon weakening `(∧-weak)`. -/
  | semi_weak (c : Context V) {Δ Θ : Bunch V} {d : Formula V} :
      Provable (c.fill Δ) d → Provable (c.fill (.semi Δ Θ)) d
  /-- Semicolon contraction `(∧-cont)`. -/
  | semi_cont (c : Context V) {Δ : Bunch V} {d : Formula V} :
      Provable (c.fill (.semi Δ Δ)) d → Provable (c.fill Δ) d
  /-- Left negation axiom `A ∧ ¬A ⇒ ⊥`. -/
  | neg_left (a : Formula V) : Provable (.form (.inf a (.neg a))) .bot
  /-- Right negation axiom `⊤ ⇒ A ∨ ¬A`. -/
  | neg_right (a : Formula V) : Provable (.form .top) (.sup a (.neg a))
  /-- First left unit rule `(1 ⇒)`. -/
  | one_left_l (c : Context V) {Δ : Bunch V} {d : Formula V} :
      Provable (c.fill Δ) d → Provable (c.fill (.comma (.form .one) Δ)) d
  /-- Second left unit rule `(1 ⇒)`. -/
  | one_left_r (c : Context V) {Δ : Bunch V} {d : Formula V} :
      Provable (c.fill Δ) d → Provable (c.fill (.comma Δ (.form .one))) d
  /-- Right unit axiom `ε ⇒ 1`. -/
  | one_right : Provable .eps .one
  /-- Structural congruence under biunital bigroupoid equivalence of bunches. -/
  | equiv_left {Γ Γ' : Bunch V} {a : Formula V} :
      BunchEquiv Γ Γ' → Provable Γ a → Provable Γ' a

/-! ### Algebraic semantics, soundness, and semantic consequence -/

/-- Homomorphic evaluation of a BFNL formula in a residuated Boolean algebra `G`
(`example.tex:194`). -/
@[expose]
def Formula.eval {V G : Type*} [ResiduatedBooleanAlgebra G] (v : V → G) : Formula V → G
  | .var x => v x
  | .one => 1
  | .top => ⊤
  | .bot => ⊥
  | .neg a => (a.eval v)ᶜ
  | .prod a b => a.eval v * b.eval v
  | .ldiv a b => PaperLib.ResiduatedGroupoid.ldiv (a.eval v) (b.eval v)
  | .rdiv a b => PaperLib.ResiduatedGroupoid.rdiv (a.eval v) (b.eval v)
  | .inf a b => a.eval v ⊓ b.eval v
  | .sup a b => a.eval v ⊔ b.eval v

section FormulaEvalSimp

variable {V G : Type*} [ResiduatedBooleanAlgebra G] (v : V → G)

@[simp, grind =] theorem Formula.eval_var (x : V) : (Formula.var x).eval v = v x := rfl
@[simp, grind =] theorem Formula.eval_one : (Formula.one : Formula V).eval v = 1 := rfl
@[simp, grind =] theorem Formula.eval_top : (Formula.top : Formula V).eval v = ⊤ := rfl
@[simp, grind =] theorem Formula.eval_bot : (Formula.bot : Formula V).eval v = ⊥ := rfl
@[simp, grind =] theorem Formula.eval_neg (a : Formula V) :
    (Formula.neg a).eval v = (a.eval v)ᶜ := rfl
@[simp, grind =] theorem Formula.eval_prod (a b : Formula V) :
    (Formula.prod a b).eval v = a.eval v * b.eval v := rfl
@[simp, grind =] theorem Formula.eval_ldiv (a b : Formula V) :
    (Formula.ldiv a b).eval v = PaperLib.ResiduatedGroupoid.ldiv (a.eval v) (b.eval v) := rfl
@[simp, grind =] theorem Formula.eval_rdiv (a b : Formula V) :
    (Formula.rdiv a b).eval v = PaperLib.ResiduatedGroupoid.rdiv (a.eval v) (b.eval v) := rfl
@[simp, grind =] theorem Formula.eval_inf (a b : Formula V) :
    (Formula.inf a b).eval v = a.eval v ⊓ b.eval v := rfl
@[simp, grind =] theorem Formula.eval_sup (a b : Formula V) :
    (Formula.sup a b).eval v = a.eval v ⊔ b.eval v := rfl

end FormulaEvalSimp

/-- Homomorphic evaluation of a bunch in a residuated Boolean algebra `G`
(`example.tex:195-200`). -/
@[expose]
def Bunch.eval {V G : Type*} [ResiduatedBooleanAlgebra G] (v : V → G) : Bunch V → G
  | .form a => a.eval v
  | .eps => 1
  | .delta => ⊤
  | .comma l r => l.eval v * r.eval v
  | .semi l r => l.eval v ⊓ r.eval v

section BunchEvalSimp

variable {V G : Type*} [ResiduatedBooleanAlgebra G] (v : V → G)

@[simp, grind =] theorem Bunch.eval_form (a : Formula V) :
    (Bunch.form a).eval v = a.eval v := rfl
@[simp, grind =] theorem Bunch.eval_eps : (Bunch.eps : Bunch V).eval v = 1 := rfl
@[simp, grind =] theorem Bunch.eval_delta : (Bunch.delta : Bunch V).eval v = ⊤ := rfl
@[simp, grind =] theorem Bunch.eval_comma (l r : Bunch V) :
    (Bunch.comma l r).eval v = l.eval v * r.eval v := rfl
@[simp, grind =] theorem Bunch.eval_semi (l r : Bunch V) :
    (Bunch.semi l r).eval v = l.eval v ⊓ r.eval v := rfl

end BunchEvalSimp

/-- Translation of a bunch into a semantically equivalent formula (`example.tex:548`), replacing
`,` by `⊗`, `;` by `∧`, `ε` by `1`, and `δ` by `⊤`. -/
@[expose]
def Bunch.toFormula {V : Type*} : Bunch V → Formula V
  | .form a => a
  | .eps => .one
  | .delta => .top
  | .comma l r => .prod l.toFormula r.toFormula
  | .semi l r => .inf l.toFormula r.toFormula

@[simp, grind =] theorem Bunch.toFormula_form {V : Type*} (a : Formula V) :
    (Bunch.form a).toFormula = a := rfl
@[simp, grind =] theorem Bunch.toFormula_eps {V : Type*} :
    (Bunch.eps : Bunch V).toFormula = .one := rfl
@[simp, grind =] theorem Bunch.toFormula_delta {V : Type*} :
    (Bunch.delta : Bunch V).toFormula = .top := rfl
@[simp, grind =] theorem Bunch.toFormula_comma {V : Type*} (l r : Bunch V) :
    (Bunch.comma l r).toFormula = .prod l.toFormula r.toFormula := rfl
@[simp, grind =] theorem Bunch.toFormula_semi {V : Type*} (l r : Bunch V) :
    (Bunch.semi l r).toFormula = .inf l.toFormula r.toFormula := rfl

/-- Evaluating the formula translation of a bunch agrees with evaluating the bunch directly. -/
@[simp, grind =]
theorem Bunch.eval_toFormula {V G : Type*} [ResiduatedBooleanAlgebra G] (v : V → G)
    (Γ : Bunch V) : Γ.toFormula.eval v = Γ.eval v := by
  induction Γ with
  | form _ => rfl
  | eps => rfl
  | delta => rfl
  | comma _ _ ihl ihr => simp [ihl, ihr]
  | semi _ _ ihl ihr => simp [ihl, ihr]

/-- Biunital bigroupoid equivalence preserves bunch evaluation in every residuated Boolean
algebra. -/
theorem BunchEquiv.eval_eq {V G : Type*} [ResiduatedBooleanAlgebra G] (v : V → G)
    {Γ Γ' : Bunch V} (h : BunchEquiv Γ Γ') : Γ.eval v = Γ'.eval v := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comma_congr _ _ ihl ihr => simp [ihl, ihr]
  | semi_congr _ _ ihl ihr => simp [ihl, ihr]
  | eps_comma _ => simp
  | comma_eps _ => simp
  | delta_semi _ => simp
  | semi_delta _ => simp

/-- Context substitution is monotone with respect to bunch evaluation. -/
theorem Context.eval_fill_mono {V G : Type*} [ResiduatedBooleanAlgebra G] (v : V → G)
    (c : Context V) {Δ₁ Δ₂ : Bunch V} (h : Δ₁.eval v ≤ Δ₂.eval v) :
    (c.fill Δ₁).eval v ≤ (c.fill Δ₂).eval v := by
  induction c with
  | hole => exact h
  | commaL _ _ ih => exact PaperLib.ResiduatedGroupoid.mul_le_mul_right' ih
  | commaR _ _ ih => exact PaperLib.ResiduatedGroupoid.mul_le_mul_left' ih
  | semiL _ r ih => exact inf_le_inf_right (r.eval v) ih
  | semiR l _ ih => exact inf_le_inf_left (l.eval v) ih

/-- Evaluating a context with `⊥` in the hole yields `⊥`. -/
theorem Context.eval_fill_bot {V G : Type*} [ResiduatedBooleanAlgebra G] (v : V → G)
    (c : Context V) : (c.fill (.form .bot)).eval v = ⊥ := by
  induction c with
  | hole => simp
  | commaL _ _ ih => simp [ih]
  | commaR _ _ ih => simp [ih]
  | semiL _ _ ih => simp [ih]
  | semiR _ _ ih => simp [ih]

/-- Context evaluation distributes over binary disjunctions in the hole. -/
theorem Context.eval_fill_sup {V G : Type*} [ResiduatedBooleanAlgebra G] (v : V → G)
    (c : Context V) (a b : Formula V) :
    (c.fill (.form (.sup a b))).eval v =
      (c.fill (.form a)).eval v ⊔ (c.fill (.form b)).eval v := by
  induction c with
  | hole => simp
  | commaL _ _ ih => simp [ih, PaperLib.NonAssocResiduatedLattice.sup_mul]
  | commaR _ _ ih => simp [ih, PaperLib.NonAssocResiduatedLattice.mul_sup]
  | semiL _ _ ih => simp [ih, inf_sup_right]
  | semiR _ _ ih => simp [ih, inf_sup_left]

/-- Soundness of the bunched sequent calculus for BFNL with respect to all residuated Boolean
algebras (`example.tex:173-202`). -/
theorem Provable.sound {V : Type*} {Γ : Bunch V} {a : Formula V} (h : Provable Γ a) :
    ∀ {G : Type*} [ResiduatedBooleanAlgebra G] (v : V → G), Γ.eval v ≤ a.eval v := by
  induction h with
  | id _ => intro G _ v; exact le_rfl
  | cut c _ _ ih₁ ih₂ =>
    intro G _ v
    exact (c.eval_fill_mono v (ih₁ v)).trans (ih₂ v)
  | prod_left c _ ih =>
    intro G _ v
    exact (c.eval_fill_mono v (by simp)).trans (ih v)
  | prod_right _ _ ih₁ ih₂ =>
    intro G _ v
    exact PaperLib.ResiduatedGroupoid.mul_le_mul' (ih₁ v) (ih₂ v)
  | @ldiv_left c Θ a b _ _ _ ih₁ ih₂ =>
    intro G _ v
    have hstep : (Bunch.comma Θ (.form (.ldiv a b))).eval v ≤ (Bunch.form b).eval v := by
      simp only [Bunch.eval_comma, Bunch.eval_form, Formula.eval_ldiv]
      exact (PaperLib.ResiduatedGroupoid.mul_le_mul_right' (ih₂ v)).trans
        (PaperLib.ResiduatedGroupoid.mul_ldiv_le (a.eval v) (b.eval v))
    exact (c.eval_fill_mono v hstep).trans (ih₁ v)
  | ldiv_right _ ih =>
    intro G _ v
    exact (PaperLib.ResiduatedGroupoid.mul_le_iff_le_ldiv _ _ _).mp (ih v)
  | @rdiv_left c Θ a b _ _ _ ih₁ ih₂ =>
    intro G _ v
    have hstep : (Bunch.comma (.form (.rdiv a b)) Θ).eval v ≤ (Bunch.form a).eval v := by
      simp only [Bunch.eval_comma, Bunch.eval_form, Formula.eval_rdiv]
      exact (PaperLib.ResiduatedGroupoid.mul_le_mul_left' (ih₂ v)).trans
        (PaperLib.ResiduatedGroupoid.rdiv_mul_le (a.eval v) (b.eval v))
    exact (c.eval_fill_mono v hstep).trans (ih₁ v)
  | rdiv_right _ ih =>
    intro G _ v
    exact (PaperLib.ResiduatedGroupoid.mul_le_iff_le_rdiv _ _ _).mp (ih v)
  | inf_left c _ ih =>
    intro G _ v
    exact (c.eval_fill_mono v (by simp)).trans (ih v)
  | inf_right _ _ ih₁ ih₂ =>
    intro G _ v
    exact le_inf (ih₁ v) (ih₂ v)
  | sup_left c _ _ ih₁ ih₂ =>
    intro G _ v
    rw [c.eval_fill_sup]
    exact sup_le (ih₁ v) (ih₂ v)
  | sup_right_l _ ih =>
    intro G _ v
    exact (ih v).trans le_sup_left
  | sup_right_r _ ih =>
    intro G _ v
    exact (ih v).trans le_sup_right
  | top_left_l c _ ih =>
    intro G _ v
    exact (c.eval_fill_mono v (by simp)).trans (ih v)
  | top_left_r c _ ih =>
    intro G _ v
    exact (c.eval_fill_mono v (by simp)).trans (ih v)
  | top_right _ =>
    intro G _ v
    exact le_top
  | bot_left c _ =>
    intro G _ v
    rw [c.eval_fill_bot]
    exact bot_le
  | semi_assoc_l c _ ih =>
    intro G _ v
    exact (c.eval_fill_mono v (by simp [inf_assoc])).trans (ih v)
  | semi_assoc_r c _ ih =>
    intro G _ v
    exact (c.eval_fill_mono v (by simp [inf_assoc])).trans (ih v)
  | semi_ex c _ ih =>
    intro G _ v
    exact (c.eval_fill_mono v (by simp [inf_comm])).trans (ih v)
  | semi_weak c _ ih =>
    intro G _ v
    exact (c.eval_fill_mono v (by simp)).trans (ih v)
  | semi_cont c _ ih =>
    intro G _ v
    exact (c.eval_fill_mono v (by simp)).trans (ih v)
  | neg_left _ =>
    intro G _ v
    simp
  | neg_right _ =>
    intro G _ v
    simp
  | one_left_l c _ ih =>
    intro G _ v
    exact (c.eval_fill_mono v (by simp)).trans (ih v)
  | one_left_r c _ ih =>
    intro G _ v
    exact (c.eval_fill_mono v (by simp)).trans (ih v)
  | one_right =>
    intro G _ v
    exact le_rfl
  | equiv_left heq _ ih =>
    intro G _ v
    rw [← heq.eval_eq v]
    exact ih v

/-- Finitary semantic consequence for BFNL formula sequents over residuated Boolean algebras in
universe `u` (`example.tex:548`, `585`): every valuation satisfying all premises in `Φ` satisfies
`g ⇒ c`. -/
@[expose]
def Entails.{u, v} {V : Type v} (Φ : List (Formula V × Formula V)) (g c : Formula V) : Prop :=
  ∀ (G : Type u) [ResiduatedBooleanAlgebra G] (v : V → G),
    (∀ p ∈ Φ, p.1.eval v ≤ p.2.eval v) → g.eval v ≤ c.eval v

/-- Characterization of `Entails`. -/
theorem entails_iff.{u, v} {V : Type v} (Φ : List (Formula V × Formula V)) (g c : Formula V) :
    Entails.{u} Φ g c ↔
      ∀ (G : Type u) [ResiduatedBooleanAlgebra G] (v : V → G),
        (∀ p ∈ Φ, p.1.eval v ≤ p.2.eval v) → g.eval v ≤ c.eval v := by
  rfl

/-- Finitary semantic consequence for general bunched sequents over residuated Boolean algebras in
universe `u` (`example.tex:202`, `548`). -/
@[expose]
def EntailsSequents.{u, v} {V : Type v} (Φ : List (Sequent V)) (s : Sequent V) : Prop :=
  ∀ (G : Type u) [ResiduatedBooleanAlgebra G] (v : V → G),
    (∀ p ∈ Φ, p.lhs.eval v ≤ p.rhs.eval v) → s.lhs.eval v ≤ s.rhs.eval v

/-- Characterization of `EntailsSequents`. -/
theorem entailsSequents_iff.{u, v} {V : Type v} (Φ : List (Sequent V)) (s : Sequent V) :
    EntailsSequents.{u} Φ s ↔
      ∀ (G : Type u) [ResiduatedBooleanAlgebra G] (v : V → G),
        (∀ p ∈ Φ, p.lhs.eval v ≤ p.rhs.eval v) → s.lhs.eval v ≤ s.rhs.eval v := by
  rfl

/-- Semantic consequence for general bunched sequents is equivalent to semantic consequence for
their formula translations via `Bunch.toFormula` (`example.tex:548`). -/
theorem entailsSequents_iff_entails.{u, v} {V : Type v} (Φ : List (Sequent V)) (s : Sequent V) :
    EntailsSequents.{u} Φ s ↔
      Entails.{u} (Φ.map fun p ↦ (p.lhs.toFormula, p.rhs)) s.lhs.toFormula s.rhs := by
  rw [entailsSequents_iff, entails_iff]
  constructor
  · intro h G _ v hΦ
    rw [Bunch.eval_toFormula]
    apply h G v
    intro p hp
    have hp' := hΦ (p.lhs.toFormula, p.rhs) (List.mem_map_of_mem hp)
    simpa [Bunch.eval_toFormula] using hp'
  · intro h G _ v hΦ
    have hs := h G v fun q hq ↦ by
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      simpa [Bunch.eval_toFormula] using hΦ p hp
    simpa [Bunch.eval_toFormula] using hs

end Papers.arxiv_2501_00493

end
