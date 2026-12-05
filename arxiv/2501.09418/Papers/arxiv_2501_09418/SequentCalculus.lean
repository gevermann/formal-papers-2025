module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Guilloud, Clément Pit-Claudel,
   "Verified and Optimized Implementation of Orthologic Proof Search", arXiv:2501.09418,
   https://arxiv.org/abs/2501.09418. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09418.Ortholattice

/-!
# Orthologic Sequent Calculus: Syntax, Semantics, Soundness, and Completeness

This module formalizes Section 2 (`sect:orthologic`, "Orthologic") of Guilloud and Pit-Claudel
(`arXiv:2501.09418`): ortholattice terms (`Term`), term evaluation (`Term.eval`), annotated
terms (`AnTerm`) and two-formula sequents (`Sequent`), the dependent inductive proof system
`OLProof` (with explicit `Swap`, `Contract`, and `Cut` rules), its soundness with respect to
every ortholattice, and its completeness via the Lindenbaum–Tarski quotient ortholattice
(also establishing congruence of syntactic equivalence for `≤`, `⊓`, `⊔`, and `ᶜ`).

## Main definitions

- `Papers.arxiv_2501_09418.Term`: Syntax of ortholattice terms (`var`, `meet`, `join`, `not`).
- `Papers.arxiv_2501_09418.AnTerm` and `Sequent`: Annotated terms (`N`, `L`, `R`) and pairs.
- `Papers.arxiv_2501_09418.OLProof`: Dependent inductive proof system for orthologic.
- `Papers.arxiv_2501_09418.Lindenbaum`: Free ortholattice on `ℕ` constructed as a quotient.

## Main results

- `Papers.arxiv_2501_09418.OLProof.sound`: Soundness of `OLProof` in every `Ortholattice`.
- `Papers.arxiv_2501_09418.OLProof.complete`: Completeness of `OLProof` wrt all ortholattices.
- `Papers.arxiv_2501_09418.OLProof.provable_iff_valid`: Soundness and completeness equivalence.
- `Papers.arxiv_2501_09418.not_olProof_distrib`: Distributivity is unprovable in orthologic
  (witnessed by `MO₂`).
-/

public section

namespace Papers.arxiv_2501_09418

/-- Ortholattice terms over variables indexed by `ℕ` (`sect:orthologic`). -/
inductive Term : Type
  /-- Propositional variable `Var n`. -/
  | var : ℕ → Term
  /-- Conjunction / meet `a ∩ b`. -/
  | meet : Term → Term → Term
  /-- Disjunction / join `a ∪ b`. -/
  | join : Term → Term → Term
  /-- Orthocomplement / negation `¬ a`. -/
  | not : Term → Term
  deriving DecidableEq, Repr, BEq

namespace Term

/-- Structural size (number of AST nodes) of an orthologic term. -/
@[expose]
def size : Term → ℕ
  | .var _ => 1
  | .meet a b => 1 + a.size + b.size
  | .join a b => 1 + a.size + b.size
  | .not a => 1 + a.size

@[simp] theorem size_var (n : ℕ) : (Term.var n).size = 1 := rfl
@[simp] theorem size_meet (a b : Term) : (Term.meet a b).size = 1 + a.size + b.size := rfl
@[simp] theorem size_join (a b : Term) : (Term.join a b).size = 1 + a.size + b.size := rfl
@[simp] theorem size_not (a : Term) : (Term.not a).size = 1 + a.size := rfl

/-- Every term has positive structural size. -/
theorem size_pos (t : Term) : 0 < t.size := by
  cases t <;> simp only [size] <;> omega

/-- Evaluation of a term in an arbitrary ortholattice (`sect:orthologic`). -/
@[expose]
def eval {α : Type*} [Ortholattice α] (t : Term) (v : ℕ → α) : α :=
  match t with
  | .var n => v n
  | .meet a b => a.eval v ⊓ b.eval v
  | .join a b => a.eval v ⊔ b.eval v
  | .not a => (a.eval v)ᶜ

@[simp]
theorem eval_var {α : Type*} [Ortholattice α] (n : ℕ) (v : ℕ → α) :
    (Term.var n).eval v = v n := rfl

@[simp]
theorem eval_meet {α : Type*} [Ortholattice α] (a b : Term) (v : ℕ → α) :
    (Term.meet a b).eval v = a.eval v ⊓ b.eval v := rfl

@[simp]
theorem eval_join {α : Type*} [Ortholattice α] (a b : Term) (v : ℕ → α) :
    (Term.join a b).eval v = a.eval v ⊔ b.eval v := rfl

@[simp]
theorem eval_not {α : Type*} [Ortholattice α] (a : Term) (v : ℕ → α) :
    (Term.not a).eval v = (a.eval v)ᶜ := rfl

end Term

/-- Annotated terms (`sect:orthologic`): `N` (absent), `L t` (left of `⊢`), or `R t`
(right of `⊢`). -/
inductive AnTerm : Type
  /-- Empty formula slot. -/
  | N : AnTerm
  /-- Left-annotated formula `t^L`. -/
  | L : Term → AnTerm
  /-- Right-annotated formula `t^R`. -/
  | R : Term → AnTerm
  deriving DecidableEq, Repr, BEq

namespace AnTerm

/-- Structural size of an annotated term (`0` for `N`, `t.size` for `L t` or `R t`). -/
@[expose]
def size : AnTerm → ℕ
  | .N => 0
  | .L t => t.size
  | .R t => t.size

@[simp] theorem size_N : AnTerm.N.size = 0 := rfl
@[simp] theorem size_L (t : Term) : (AnTerm.L t).size = t.size := rfl
@[simp] theorem size_R (t : Term) : (AnTerm.R t).size = t.size := rfl

/-- Left-slot interpretation of an annotated term in an ortholattice:
`N ↦ ⊤`, `L t ↦ ⟦t⟧`, `R t ↦ ⟦t⟧ᶜ`. -/
@[expose]
def evalL {α : Type*} [Ortholattice α] (a : AnTerm) (v : ℕ → α) : α :=
  match a with
  | .N => ⊤
  | .L t => t.eval v
  | .R t => (t.eval v)ᶜ

@[simp] theorem evalL_N {α : Type*} [Ortholattice α] (v : ℕ → α) :
    AnTerm.N.evalL v = ⊤ := rfl
@[simp] theorem evalL_L {α : Type*} [Ortholattice α] (t : Term) (v : ℕ → α) :
    (AnTerm.L t).evalL v = t.eval v := rfl
@[simp] theorem evalL_R {α : Type*} [Ortholattice α] (t : Term) (v : ℕ → α) :
    (AnTerm.R t).evalL v = (t.eval v)ᶜ := rfl

/-- Right-slot interpretation of an annotated term in an ortholattice:
`N ↦ ⊥`, `L t ↦ ⟦t⟧ᶜ`, `R t ↦ ⟦t⟧`. -/
@[expose]
def evalR {α : Type*} [Ortholattice α] (a : AnTerm) (v : ℕ → α) : α :=
  match a with
  | .N => ⊥
  | .L t => (t.eval v)ᶜ
  | .R t => t.eval v

@[simp] theorem evalR_N {α : Type*} [Ortholattice α] (v : ℕ → α) :
    AnTerm.N.evalR v = ⊥ := rfl
@[simp] theorem evalR_L {α : Type*} [Ortholattice α] (t : Term) (v : ℕ → α) :
    (AnTerm.L t).evalR v = (t.eval v)ᶜ := rfl
@[simp] theorem evalR_R {α : Type*} [Ortholattice α] (t : Term) (v : ℕ → α) :
    (AnTerm.R t).evalR v = t.eval v := rfl

/-- Duality between left-slot and right-slot interpretations: `evalL a v = (evalR a v)ᶜ`. -/
theorem evalL_eq_compl_evalR {α : Type*} [Ortholattice α] (a : AnTerm) (v : ℕ → α) :
    a.evalL v = (a.evalR v)ᶜ := by
  cases a with
  | N => exact Ortholattice.compl_bot.symm
  | L t => exact (Ortholattice.compl_compl (t.eval v)).symm
  | R t => rfl

/-- Converse duality: `evalR a v = (evalL a v)ᶜ`. -/
theorem evalR_eq_compl_evalL {α : Type*} [Ortholattice α] (a : AnTerm) (v : ℕ → α) :
    a.evalR v = (a.evalL v)ᶜ := by
  rw [evalL_eq_compl_evalR, Ortholattice.compl_compl]

/-- Swapping the two slots of a sequent preserves semantic validity in any ortholattice. -/
theorem evalL_le_evalR_swap {α : Type*} [Ortholattice α] (g d : AnTerm) (v : ℕ → α) :
    g.evalL v ≤ d.evalR v ↔ d.evalL v ≤ g.evalR v := by
  rw [evalL_eq_compl_evalR g, evalL_eq_compl_evalR d, Ortholattice.compl_le_iff_compl_le]

end AnTerm

/-- An orthologic sequent is an ordered pair of annotated terms (`sect:orthologic`). -/
abbrev Sequent : Type := AnTerm × AnTerm

/-- Semantic validity of a sequent in a fixed ortholattice `α`:
`evalL g v ≤ evalR d v` for every valuation `v : ℕ → α`. -/
def Sequent.ValidIn (α : Type*) [Ortholattice α] (s : Sequent) : Prop :=
  ∀ v : ℕ → α, s.1.evalL v ≤ s.2.evalR v

/-- Apply semantic validity of a sequent in `α` to a valuation `v`. -/
theorem Sequent.ValidIn.eval_le {α : Type*} [Ortholattice α] {s : Sequent}
    (h : s.ValidIn α) (v : ℕ → α) : s.1.evalL v ≤ s.2.evalR v :=
  h v

/-- Semantic validity of a sequent across all ortholattices in universe `u`. -/
def Sequent.Valid.{u} (s : Sequent) : Prop :=
  ∀ (α : Type u) [Ortholattice α], s.ValidIn α

/-- Lifting an ortholattice along `ULift` preserves all ortholattice laws. -/
instance instOrtholatticeULift.{u, v} {α : Type u} [Ortholattice α] :
    Ortholattice (ULift.{v} α) where
  le x y := x.down ≤ y.down
  lt x y := x.down < y.down
  le_refl x := le_refl x.down
  le_trans _ _ _ h1 h2 := le_trans h1 h2
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h1 h2 := ULift.ext (le_antisymm h1 h2)
  sup x y := ⟨x.down ⊔ y.down⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ h1 h2 := sup_le h1 h2
  inf x y := ⟨x.down ⊓ y.down⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ h1 h2 := le_inf h1 h2
  top := ⟨⊤⟩
  le_top _ := le_top
  bot := ⟨⊥⟩
  bot_le _ := bot_le
  compl x := ⟨x.downᶜ⟩
  compl_compl x := ULift.ext (Ortholattice.compl_compl x.down)
  compl_le_compl h := Ortholattice.compl_le_compl h
  sup_compl_eq_top x := ULift.ext (Ortholattice.sup_compl_eq_top x.down)

private theorem eval_ulift.{u, v} {α : Type u} [Ortholattice α] (t : Term) (f : ℕ → α) :
    t.eval (fun n ↦ ULift.up.{v} (f n)) = ULift.up.{v} (t.eval f) := by
  induction t with
  | var _ => rfl
  | meet a b iha ihb =>
    simp only [Term.eval_meet, iha, ihb]
    rfl
  | join a b iha ihb =>
    simp only [Term.eval_join, iha, ihb]
    rfl
  | not a iha =>
    simp only [Term.eval_not, iha]
    rfl

private theorem evalL_ulift.{u, v} {α : Type u} [Ortholattice α] (a : AnTerm) (f : ℕ → α) :
    a.evalL (fun n ↦ ULift.up.{v} (f n)) = ULift.up.{v} (a.evalL f) := by
  cases a with
  | N => rfl
  | L t => exact eval_ulift t f
  | R t =>
    change (t.eval (fun n ↦ ULift.up.{v} (f n)))ᶜ = ULift.up.{v} (t.eval f)ᶜ
    rw [eval_ulift]
    rfl

private theorem evalR_ulift.{u, v} {α : Type u} [Ortholattice α] (a : AnTerm) (f : ℕ → α) :
    a.evalR (fun n ↦ ULift.up.{v} (f n)) = ULift.up.{v} (a.evalR f) := by
  cases a with
  | N => rfl
  | L t =>
    change (t.eval (fun n ↦ ULift.up.{v} (f n)))ᶜ = ULift.up.{v} (t.eval f)ᶜ
    rw [eval_ulift]
    rfl
  | R t => exact eval_ulift t f

/-- Dependent inductive proof system for orthologic (`sect:orthologic`, `OLProof`).
A sequent never holds more than two formulas; `swap` and `contract` encode the set-like
behavior of ordered pairs, and `cut` is eliminated in `CutElimination.lean`. -/
inductive OLProof : Sequent → Type
  /-- Atomic identity axiom `x^L, x^R`. -/
  | hyp (n : ℕ) : OLProof (.L (.var n), .R (.var n))
  /-- Weakening in the second slot: from `(Γ, N)` derive `(Γ, Δ)`. -/
  | weaken {g d : AnTerm} : OLProof (g, .N) → OLProof (g, d)
  /-- Contraction in the second slot: from `(Γ, Γ)` derive `(Γ, N)`. -/
  | contract {g : AnTerm} : OLProof (g, g) → OLProof (g, .N)
  /-- Left meet introduction (first projection): from `(a^L, Δ)` derive `((a ∩ b)^L, Δ)`. -/
  | leftAnd1 {a b : Term} {d : AnTerm} : OLProof (.L a, d) → OLProof (.L (.meet a b), d)
  /-- Left meet introduction (second projection): from `(b^L, Δ)` derive `((a ∩ b)^L, Δ)`. -/
  | leftAnd2 {a b : Term} {d : AnTerm} : OLProof (.L b, d) → OLProof (.L (.meet a b), d)
  /-- Left join introduction: from `(a^L, Δ)` and `(b^L, Δ)` derive `((a ∪ b)^L, Δ)`. -/
  | leftOr {a b : Term} {d : AnTerm} :
      OLProof (.L a, d) → OLProof (.L b, d) → OLProof (.L (.join a b), d)
  /-- Left negation introduction: from `(a^R, Δ)` derive `((¬a)^L, Δ)`. -/
  | leftNot {a : Term} {d : AnTerm} : OLProof (.R a, d) → OLProof (.L (.not a), d)
  /-- Right join introduction (first injection): from `(Γ, a^R)` derive `(Γ, (a ∪ b)^R)`. -/
  | rightOr1 {a b : Term} {g : AnTerm} : OLProof (g, .R a) → OLProof (g, .R (.join a b))
  /-- Right join introduction (second injection): from `(Γ, b^R)` derive `(Γ, (a ∪ b)^R)`. -/
  | rightOr2 {a b : Term} {g : AnTerm} : OLProof (g, .R b) → OLProof (g, .R (.join a b))
  /-- Right meet introduction: from `(Γ, a^R)` and `(Γ, b^R)` derive `(Γ, (a ∩ b)^R)`. -/
  | rightAnd {a b : Term} {g : AnTerm} :
      OLProof (g, .R a) → OLProof (g, .R b) → OLProof (g, .R (.meet a b))
  /-- Right negation introduction: from `(Γ, a^L)` derive `(Γ, (¬a)^R)`. -/
  | rightNot {a : Term} {g : AnTerm} : OLProof (g, .L a) → OLProof (g, .R (.not a))
  /-- Commutativity of sequent slots: from `(Δ, Γ)` derive `(Γ, Δ)`. -/
  | swap {g d : AnTerm} : OLProof (d, g) → OLProof (g, d)
  /-- Cut rule: from `(Γ, b^R)` and `(b^L, Δ)` derive `(Γ, Δ)`. -/
  | cut {b : Term} {g d : AnTerm} : OLProof (g, .R b) → OLProof (.L b, d) → OLProof (g, d)

namespace OLProof

/-- Predicate asserting that an `OLProof` contains no applications of the `cut` rule. -/
@[expose]
def isCutFree : {s : Sequent} → OLProof s → Prop
  | _, .hyp _ => True
  | _, .weaken p => p.isCutFree
  | _, .contract p => p.isCutFree
  | _, .leftAnd1 p => p.isCutFree
  | _, .leftAnd2 p => p.isCutFree
  | _, .leftOr p q => p.isCutFree ∧ q.isCutFree
  | _, .leftNot p => p.isCutFree
  | _, .rightOr1 p => p.isCutFree
  | _, .rightOr2 p => p.isCutFree
  | _, .rightAnd p q => p.isCutFree ∧ q.isCutFree
  | _, .rightNot p => p.isCutFree
  | _, .swap p => p.isCutFree
  | _, .cut _ _ => False

/-- Total number of rule nodes in an `OLProof` tree. -/
@[expose]
def size : {s : Sequent} → OLProof s → ℕ
  | _, .hyp _ => 1
  | _, .weaken p => 1 + p.size
  | _, .contract p => 1 + p.size
  | _, .leftAnd1 p => 1 + p.size
  | _, .leftAnd2 p => 1 + p.size
  | _, .leftOr p q => 1 + p.size + q.size
  | _, .leftNot p => 1 + p.size
  | _, .rightOr1 p => 1 + p.size
  | _, .rightOr2 p => 1 + p.size
  | _, .rightAnd p q => 1 + p.size + q.size
  | _, .rightNot p => 1 + p.size
  | _, .swap p => 1 + p.size
  | _, .cut p q => 1 + p.size + q.size

/-- Height (maximum root-to-leaf node count) of an `OLProof` tree. -/
@[expose]
def depth : {s : Sequent} → OLProof s → ℕ
  | _, .hyp _ => 1
  | _, .weaken p => 1 + p.depth
  | _, .contract p => 1 + p.depth
  | _, .leftAnd1 p => 1 + p.depth
  | _, .leftAnd2 p => 1 + p.depth
  | _, .leftOr p q => 1 + max p.depth q.depth
  | _, .leftNot p => 1 + p.depth
  | _, .rightOr1 p => 1 + p.depth
  | _, .rightOr2 p => 1 + p.depth
  | _, .rightAnd p q => 1 + max p.depth q.depth
  | _, .rightNot p => 1 + p.depth
  | _, .swap p => 1 + p.depth
  | _, .cut p q => 1 + max p.depth q.depth

@[simp] theorem depth_hyp (n : ℕ) : (OLProof.hyp n).depth = 1 := rfl
@[simp] theorem depth_weaken {g d : AnTerm} (p : OLProof (g, .N)) :
    (OLProof.weaken (d := d) p).depth = 1 + p.depth := rfl
@[simp] theorem depth_contract {g : AnTerm} (p : OLProof (g, g)) :
    (OLProof.contract p).depth = 1 + p.depth := rfl
@[simp] theorem depth_leftAnd1 {a b : Term} {d : AnTerm} (p : OLProof (.L a, d)) :
    (OLProof.leftAnd1 (b := b) p).depth = 1 + p.depth := rfl
@[simp] theorem depth_leftAnd2 {a b : Term} {d : AnTerm} (p : OLProof (.L b, d)) :
    (OLProof.leftAnd2 (a := a) p).depth = 1 + p.depth := rfl
@[simp] theorem depth_leftOr {a b : Term} {d : AnTerm}
    (p : OLProof (.L a, d)) (q : OLProof (.L b, d)) :
    (OLProof.leftOr p q).depth = 1 + max p.depth q.depth := rfl
@[simp] theorem depth_leftNot {a : Term} {d : AnTerm} (p : OLProof (.R a, d)) :
    (OLProof.leftNot p).depth = 1 + p.depth := rfl
@[simp] theorem depth_rightOr1 {a b : Term} {g : AnTerm} (p : OLProof (g, .R a)) :
    (OLProof.rightOr1 (b := b) p).depth = 1 + p.depth := rfl
@[simp] theorem depth_rightOr2 {a b : Term} {g : AnTerm} (p : OLProof (g, .R b)) :
    (OLProof.rightOr2 (a := a) p).depth = 1 + p.depth := rfl
@[simp] theorem depth_rightAnd {a b : Term} {g : AnTerm}
    (p : OLProof (g, .R a)) (q : OLProof (g, .R b)) :
    (OLProof.rightAnd p q).depth = 1 + max p.depth q.depth := rfl
@[simp] theorem depth_rightNot {a : Term} {g : AnTerm} (p : OLProof (g, .L a)) :
    (OLProof.rightNot p).depth = 1 + p.depth := rfl
@[simp] theorem depth_swap {g d : AnTerm} (p : OLProof (d, g)) :
    (OLProof.swap p).depth = 1 + p.depth := rfl
@[simp] theorem depth_cut {b : Term} {g d : AnTerm}
    (p : OLProof (g, .R b)) (q : OLProof (.L b, d)) :
    (OLProof.cut p q).depth = 1 + max p.depth q.depth := rfl

/-- Every proof has positive size. -/
theorem size_pos {s : Sequent} (p : OLProof s) : 0 < p.size := by
  cases p <;> simp only [size] <;> omega

/-- Every proof has positive depth. -/
theorem depth_pos {s : Sequent} (p : OLProof s) : 0 < p.depth := by
  cases p <;> simp only [depth] <;> omega

/-- Generalized identity derivation: `(t^L, t^R)` has a cut-free proof for every term `t`. -/
def hypTerm (t : Term) : OLProof (.L t, .R t) :=
  match t with
  | .var n => .hyp n
  | .meet a b => .rightAnd (.leftAnd1 (hypTerm a)) (.leftAnd2 (hypTerm b))
  | .join a b => .leftOr (.rightOr1 (hypTerm a)) (.rightOr2 (hypTerm b))
  | .not a => .rightNot (.leftNot (.swap (hypTerm a)))

/-- `hypTerm t` is always cut-free. -/
theorem hypTerm_isCutFree (t : Term) : (hypTerm t).isCutFree := by
  induction t with
  | var _ => trivial
  | meet _ _ iha ihb => exact ⟨iha, ihb⟩
  | join _ _ iha ihb => exact ⟨iha, ihb⟩
  | not _ iha => exact iha

/-- Soundness of the orthologic proof system (`sect:orthologic`):
every derivable sequent `(g, d)` is semantically valid in every ortholattice. -/
theorem sound {s : Sequent} (p : OLProof s) :
    ∀ {α : Type*} [Ortholattice α], s.ValidIn α := by
  induction p with
  | hyp n =>
    intro α _ v
    exact le_refl (v n)
  | weaken _ ih =>
    intro α _ v
    exact le_trans (ih v) bot_le
  | @contract g _ ih =>
    intro α _ v
    have h := ih v
    change g.evalL v ≤ ⊥
    rw [AnTerm.evalR_eq_compl_evalL] at h
    exact (Ortholattice.eq_bot_of_le_compl h).le
  | leftAnd1 _ ih =>
    intro α _ v
    exact le_trans inf_le_left (ih v)
  | leftAnd2 _ ih =>
    intro α _ v
    exact le_trans inf_le_right (ih v)
  | leftOr _ _ iha ihb =>
    intro α _ v
    exact sup_le (iha v) (ihb v)
  | leftNot _ ih =>
    intro α _ v
    exact ih v
  | rightOr1 _ ih =>
    intro α _ v
    exact le_trans (ih v) le_sup_left
  | rightOr2 _ ih =>
    intro α _ v
    exact le_trans (ih v) le_sup_right
  | rightAnd _ _ iha ihb =>
    intro α _ v
    exact le_inf (iha v) (ihb v)
  | rightNot _ ih =>
    intro α _ v
    exact ih v
  | swap _ ih =>
    intro α _ v
    exact (AnTerm.evalL_le_evalR_swap _ _ v).mpr (ih v)
  | cut _ _ iha ihb =>
    intro α _ v
    exact le_trans (iha v) (ihb v)

/-- Soundness specialized to term inequalities: `OLProof (L s, R t)` implies
`s.eval v ≤ t.eval v` in every ortholattice. -/
theorem sound_le {s t : Term} (p : OLProof (.L s, .R t))
    {α : Type*} [Ortholattice α] (v : ℕ → α) : s.eval v ≤ t.eval v :=
  p.sound v

/-- Soundness specialized to term equalities: mutual provability implies
`s.eval v = t.eval v` in every ortholattice. -/
theorem sound_eq {s t : Term} (p₁ : OLProof (.L s, .R t)) (p₂ : OLProof (.L t, .R s))
    {α : Type*} [Ortholattice α] (v : ℕ → α) : s.eval v = t.eval v :=
  le_antisymm (p₁.sound v) (p₂.sound v)

end OLProof

/-- Syntactic provable preorder on terms: `s ≤_OL t` iff `(s^L, t^R)` is provable. -/
@[expose]
def olLeq (s t : Term) : Prop :=
  Nonempty (OLProof (.L s, .R t))

/-- Syntactic provable equivalence on terms: `s ≈_OL t` iff `s ≤_OL t` and `t ≤_OL s`. -/
@[expose]
def olEquiv (s t : Term) : Prop :=
  olLeq s t ∧ olLeq t s

/-- Reflexivity of `olLeq`. -/
theorem olLeq_refl (t : Term) : olLeq t t :=
  ⟨OLProof.hypTerm t⟩

/-- Transitivity of `olLeq`. -/
theorem olLeq_trans {a b c : Term} (h1 : olLeq a b) (h2 : olLeq b c) : olLeq a c :=
  let ⟨p1⟩ := h1
  let ⟨p2⟩ := h2
  ⟨OLProof.cut p1 p2⟩

/-- Congruence of `olLeq` for meet. -/
theorem olLeq_meet {a₁ a₂ b₁ b₂ : Term} (ha : olLeq a₁ a₂) (hb : olLeq b₁ b₂) :
    olLeq (.meet a₁ b₁) (.meet a₂ b₂) :=
  let ⟨pa⟩ := ha
  let ⟨pb⟩ := hb
  ⟨.rightAnd (.leftAnd1 pa) (.leftAnd2 pb)⟩

/-- Congruence of `olLeq` for join. -/
theorem olLeq_join {a₁ a₂ b₁ b₂ : Term} (ha : olLeq a₁ a₂) (hb : olLeq b₁ b₂) :
    olLeq (.join a₁ b₁) (.join a₂ b₂) :=
  let ⟨pa⟩ := ha
  let ⟨pb⟩ := hb
  ⟨.leftOr (.rightOr1 pa) (.rightOr2 pb)⟩

/-- Antitonicity of `olLeq` for negation. -/
theorem olLeq_not {a b : Term} (h : olLeq a b) : olLeq (.not b) (.not a) :=
  let ⟨p⟩ := h
  ⟨.rightNot (.leftNot (.swap p))⟩

/-- `olEquiv` is an equivalence relation on `Term`. -/
theorem olEquiv_equivalence : Equivalence olEquiv where
  refl t := ⟨olLeq_refl t, olLeq_refl t⟩
  symm h := ⟨h.2, h.1⟩
  trans h1 h2 := ⟨olLeq_trans h1.1 h2.1, olLeq_trans h2.2 h1.2⟩

/-- Syntactic equivalence `olEquiv` is a congruence for `olLeq`, `meet`, `join`, and `not`
(`sect:orthologic`). -/
theorem olEquiv_congr {a₁ a₂ b₁ b₂ : Term} (ha : olEquiv a₁ a₂) (hb : olEquiv b₁ b₂) :
    (olLeq a₁ b₁ ↔ olLeq a₂ b₂) ∧
    olEquiv (.meet a₁ b₁) (.meet a₂ b₂) ∧
    olEquiv (.join a₁ b₁) (.join a₂ b₂) ∧
    olEquiv (.not a₁) (.not a₂) :=
  ⟨⟨fun h ↦ olLeq_trans ha.2 (olLeq_trans h hb.1),
    fun h ↦ olLeq_trans ha.1 (olLeq_trans h hb.2)⟩,
   ⟨olLeq_meet ha.1 hb.1, olLeq_meet ha.2 hb.2⟩,
   ⟨olLeq_join ha.1 hb.1, olLeq_join ha.2 hb.2⟩,
   ⟨olLeq_not ha.2, olLeq_not ha.1⟩⟩

/-- Canonical `Setoid` on `Term` given by mutual orthologic provability. -/
@[expose]
def olSetoid : Setoid Term where
  r := olEquiv
  iseqv := olEquiv_equivalence

/-- The Lindenbaum–Tarski free ortholattice on `ℕ`: terms modulo provable equivalence. -/
abbrev Lindenbaum : Type := Quotient olSetoid

/-- Canonical bottom term `x₀ ∩ ¬x₀`. -/
@[expose]
def botTerm : Term := .meet (.var 0) (.not (.var 0))

/-- Canonical top term `x₀ ∪ ¬x₀`. -/
@[expose]
def topTerm : Term := .join (.var 0) (.not (.var 0))

/-- Proof that `botTerm` is unsatisfiable: `(botTerm^L, N)`. -/
def botTerm_proof : OLProof (.L botTerm, .N) :=
  .contract (.leftAnd1 (.swap (.leftAnd2 (.leftNot (.swap (.hyp 0))))))

/-- Proof that `t ∪ ¬t` is valid: `(N, (t ∪ ¬t)^R)`. -/
def excludedMiddle_proof (t : Term) : OLProof (.N, .R (.join t (.not t))) :=
  .swap (.contract (.rightOr2 (.rightNot (.swap (.rightOr1 (OLProof.hypTerm t))))))

/-- Proof that `topTerm` is valid: `(N, topTerm^R)`. -/
def topTerm_proof : OLProof (.N, .R topTerm) :=
  excludedMiddle_proof (.var 0)

namespace Lindenbaum

/-- Partial order on the Lindenbaum–Tarski ortholattice induced by `olLeq`. -/
@[expose]
def le : Lindenbaum → Lindenbaum → Prop :=
  Quotient.lift₂ olLeq (fun _ _ _ _ ha hb ↦ propext (olEquiv_congr ha hb).1)

/-- Meet on the Lindenbaum–Tarski ortholattice induced by `Term.meet`. -/
@[expose]
def inf : Lindenbaum → Lindenbaum → Lindenbaum :=
  Quotient.lift₂ (fun a b ↦ Quotient.mk olSetoid (.meet a b))
    (fun _ _ _ _ ha hb ↦ Quotient.sound (olEquiv_congr ha hb).2.1)

/-- Join on the Lindenbaum–Tarski ortholattice induced by `Term.join`. -/
@[expose]
def sup : Lindenbaum → Lindenbaum → Lindenbaum :=
  Quotient.lift₂ (fun a b ↦ Quotient.mk olSetoid (.join a b))
    (fun _ _ _ _ ha hb ↦ Quotient.sound (olEquiv_congr ha hb).2.2.1)

/-- Orthocomplement on the Lindenbaum–Tarski ortholattice induced by `Term.not`. -/
@[expose]
def compl : Lindenbaum → Lindenbaum :=
  Quotient.lift (fun a ↦ Quotient.mk olSetoid (.not a))
    (fun _ _ ha ↦ Quotient.sound (olEquiv_congr ha ha).2.2.2)

instance instLattice : Lattice Lindenbaum where
  le := Lindenbaum.le
  sup := Lindenbaum.sup
  inf := Lindenbaum.inf
  le_refl x := Quotient.inductionOn x olLeq_refl
  le_trans x y z := Quotient.inductionOn₃ x y z (fun _ _ _ h1 h2 ↦ olLeq_trans h1 h2)
  le_antisymm x y := Quotient.inductionOn₂ x y
    (fun _ _ h1 h2 ↦ Quotient.sound (s := olSetoid) ⟨h1, h2⟩)
  le_sup_left x y := Quotient.inductionOn₂ x y (fun a _ ↦ ⟨.rightOr1 (OLProof.hypTerm a)⟩)
  le_sup_right x y := Quotient.inductionOn₂ x y (fun _ b ↦ ⟨.rightOr2 (OLProof.hypTerm b)⟩)
  sup_le x y z := Quotient.inductionOn₃ x y z
    (fun _ _ _ ⟨h1⟩ ⟨h2⟩ ↦ ⟨.leftOr h1 h2⟩)
  inf_le_left x y := Quotient.inductionOn₂ x y (fun a _ ↦ ⟨.leftAnd1 (OLProof.hypTerm a)⟩)
  inf_le_right x y := Quotient.inductionOn₂ x y (fun _ b ↦ ⟨.leftAnd2 (OLProof.hypTerm b)⟩)
  le_inf x y z := Quotient.inductionOn₃ x y z
    (fun _ _ _ ⟨h1⟩ ⟨h2⟩ ↦ ⟨.rightAnd h1 h2⟩)

instance instBoundedOrder : BoundedOrder Lindenbaum where
  top := Quotient.mk olSetoid topTerm
  bot := Quotient.mk olSetoid botTerm
  le_top x := Quotient.inductionOn x (fun _ ↦ ⟨.swap (.weaken (.swap topTerm_proof))⟩)
  bot_le x := Quotient.inductionOn x (fun _ ↦ ⟨.weaken botTerm_proof⟩)

instance instCompl : Compl Lindenbaum where
  compl := Lindenbaum.compl

instance instOrtholattice : Ortholattice Lindenbaum where
  compl_compl x := Quotient.inductionOn x fun t ↦
    Quotient.sound (s := olSetoid)
      ⟨⟨.leftNot (.swap (.rightNot (.swap (OLProof.hypTerm t))))⟩,
       ⟨.rightNot (.swap (.leftNot (.swap (OLProof.hypTerm t))))⟩⟩
  compl_le_compl {x y} := Quotient.inductionOn₂ x y (fun _ _ h ↦ olLeq_not h)
  sup_compl_eq_top x := Quotient.inductionOn x fun t ↦
    Quotient.sound (s := olSetoid)
      ⟨⟨.swap (.weaken (.swap topTerm_proof))⟩,
       ⟨.swap (.weaken (.swap (excludedMiddle_proof t)))⟩⟩

/-- Canonical variable valuation into the Lindenbaum–Tarski ortholattice. -/
def canonicalVal (n : ℕ) : Lindenbaum :=
  Quotient.mk olSetoid (.var n)

/-- Under the canonical valuation, every term evaluates to its own equivalence class. -/
theorem eval_canonicalVal (t : Term) : t.eval canonicalVal = Quotient.mk olSetoid t := by
  induction t with
  | var _ => rfl
  | meet a b iha ihb =>
    simp only [Term.eval_meet, iha, ihb]
    rfl
  | join a b iha ihb =>
    simp only [Term.eval_join, iha, ihb]
    rfl
  | not a iha =>
    simp only [Term.eval_not, iha]
    rfl

end Lindenbaum

private def AnTerm.toLeftTerm : AnTerm → Term
  | .N => topTerm
  | .L t => t
  | .R t => .not t

private def AnTerm.toRightTerm : AnTerm → Term
  | .N => botTerm
  | .L t => .not t
  | .R t => t

private theorem AnTerm.evalL_canonicalVal (g : AnTerm) :
    g.evalL Lindenbaum.canonicalVal = Quotient.mk olSetoid g.toLeftTerm := by
  cases g with
  | N => rfl
  | L t => exact Lindenbaum.eval_canonicalVal t
  | R t =>
    change (t.eval Lindenbaum.canonicalVal)ᶜ = Quotient.mk olSetoid (.not t)
    rw [Lindenbaum.eval_canonicalVal]
    rfl

private theorem AnTerm.evalR_canonicalVal (d : AnTerm) :
    d.evalR Lindenbaum.canonicalVal = Quotient.mk olSetoid d.toRightTerm := by
  cases d with
  | N => rfl
  | L t =>
    change (t.eval Lindenbaum.canonicalVal)ᶜ = Quotient.mk olSetoid (.not t)
    rw [Lindenbaum.eval_canonicalVal]
    rfl
  | R t => exact Lindenbaum.eval_canonicalVal t

private def OLProof.fromLeftTerm {g d : AnTerm} (p : OLProof (.L g.toLeftTerm, d)) :
    OLProof (g, d) :=
  match g with
  | .N => .cut topTerm_proof p
  | .L _ => p
  | .R t => .cut (.rightNot (.swap (OLProof.hypTerm t))) p

private def OLProof.fromRightTerm {g d : AnTerm} (p : OLProof (g, .R d.toRightTerm)) :
    OLProof (g, d) :=
  match d with
  | .N => .cut p botTerm_proof
  | .L t => .cut p (.leftNot (.swap (OLProof.hypTerm t)))
  | .R _ => p

/-- Completeness of the orthologic proof system (`sect:orthologic`):
if a sequent holds in every ortholattice (in any fixed universe `u`), then it is provable in
`OLProof`. -/
theorem OLProof.complete.{u} {s : Sequent} (h : s.Valid.{u}) : Nonempty (OLProof s) := by
  rcases s with ⟨g, d⟩
  have hval : g.evalL Lindenbaum.canonicalVal ≤ d.evalR Lindenbaum.canonicalVal := by
    have hU := h (ULift.{u} Lindenbaum) (fun n ↦ ULift.up.{u} (Lindenbaum.canonicalVal n))
    rw [evalL_ulift, evalR_ulift] at hU
    exact hU
  rw [AnTerm.evalL_canonicalVal, AnTerm.evalR_canonicalVal] at hval
  rcases hval with ⟨p⟩
  exact ⟨OLProof.fromRightTerm (OLProof.fromLeftTerm p)⟩

/-- Soundness and completeness equivalence for orthologic sequents (`sect:orthologic`). -/
theorem OLProof.provable_iff_valid.{u} (s : Sequent) :
    Nonempty (OLProof s) ↔ s.Valid.{u} :=
  ⟨fun ⟨p⟩ _ _ ↦ p.sound, OLProof.complete⟩

/-- Soundness and completeness for ortholattice inequalities (`sect:tactic`). -/
theorem OLProof.le_iff_valid.{u} (s t : Term) :
    Nonempty (OLProof (.L s, .R t)) ↔
      ∀ (α : Type u) [Ortholattice α] (v : ℕ → α), s.eval v ≤ t.eval v :=
  OLProof.provable_iff_valid (.L s, .R t)

/-- Soundness and completeness for ortholattice equalities (`sect:tactic`):
`s = t` in every ortholattice iff both `(s^L, t^R)` and `(t^L, s^R)` are provable. -/
theorem OLProof.eq_iff_valid.{u} (s t : Term) :
    (Nonempty (OLProof (.L s, .R t)) ∧ Nonempty (OLProof (.L t, .R s))) ↔
      ∀ (α : Type u) [Ortholattice α] (v : ℕ → α), s.eval v = t.eval v := by
  constructor
  · rintro ⟨⟨p1⟩, ⟨p2⟩⟩ α _ v
    exact OLProof.sound_eq p1 p2 v
  · intro h
    exact
      ⟨(OLProof.le_iff_valid.{u} s t).mpr (fun α _ v ↦ (h α v).le),
       (OLProof.le_iff_valid.{u} t s).mpr (fun α _ v ↦ (h α v).ge)⟩

/-- Sharpness witness: distributivity `x₀ ∩ (x₁ ∪ x₂) ≤ (x₀ ∩ x₁) ∪ (x₀ ∩ x₂)` is NOT
provable in orthologic, witnessed by the 6-element non-distributive ortholattice `MO₂`. -/
theorem not_olProof_distrib :
    IsEmpty (OLProof (.L (.meet (.var 0) (.join (.var 1) (.var 2))),
      .R (.join (.meet (.var 0) (.var 1)) (.meet (.var 0) (.var 2))))) := by
  refine ⟨fun p ↦ ?_⟩
  let v : ℕ → MO2 := fun n ↦
    match n with
    | 0 => .a
    | 1 => .b
    | _ => .bCompl
  have hle : (Term.meet (.var 0) (.join (.var 1) (.var 2))).eval v ≤
      (Term.join (.meet (.var 0) (.var 1)) (.meet (.var 0) (.var 2))).eval v :=
    p.sound v
  have hfalse : ¬ (MO2.a ≤ MO2.bot) := by decide
  exact hfalse hle

end Papers.arxiv_2501_09418
