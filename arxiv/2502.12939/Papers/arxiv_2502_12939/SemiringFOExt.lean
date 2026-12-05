module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Barlag, Nicolas Fröhlich, Teemu
   Hankala, Miika Hannula, Minna Hirvonen, Vivian Holzapfel, Juha Kontinen, Arne Meier, Laura
   Strieker, "Logic and Computation through the Lens of Semirings", arXiv:2502.12939v1,
   https://arxiv.org/abs/2502.12939v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12939.SemiringFO
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort

/-!
# Extended Semiring First-Order Logic `FO(O, F)` with Built-In Relations (`Arb_K`)

This module formalizes Section 2.4 (`main.tex:1046-1148`) of `arXiv:2502.12939`:

* `ArbFamily K`: size-dependent built-in `K`-valued function families `f_n : {1, ..., n}^k → K`.
* `FOExtFormula τ σ O`: syntax of `FO(O, F)` over signature `(τ, σ)`, with nested comparisons and
  the `IsPureExtFO` / `IsUnnested` predicates tracking the literal BNF of `main.tex:817`.
* `BuiltInInterp σ K`, `FOExtFormula.evalOpt`, `FOExtFormula.eval`, `FOExtFormula.evalSentence`,
  and `FOExtFormula.evalSentenceOn`.
* `InFOKOnVocab` and `InUnnestedFOKOnVocab`: the function classes `FO_K(O, F)` on encoded
  `K`-interpretations (`main.tex:1128-1148`).
-/

public section

namespace Papers.arxiv_2502_12939

universe u

/-- The family `Arb_K` of all size-dependent built-in `K`-valued functions
`f_n : {1, ..., n}^k → K` (`main.tex:1046-1052`). -/
structure ArbFamily (K : Type u) : Type u where
  /-- Arity `k ∈ ℕ`. -/
  arity : ℕ
  /-- Value on each finite domain size `n ∈ ℕ` and `k`-tuple in `Fin n`. -/
  eval : ∀ n : ℕ, (Fin arity → Fin n) → K

/-- Formulas of `FO(O, F)` over signature `(τ, σ)` (`main.tex:1056-1063`), extending `FO(O)` with
built-in atoms `P(x̄)` and `¬P(x̄)` for `P ∈ σ`. -/
inductive FOExtFormula (τ σ : RelVocab) (O : Set RelOp) : Type
  /-- Variable equality `x = y`. -/
  | eqVar (x y : ℕ)
  /-- Variable disequality `x ≠ y`. -/
  | neqVar (x y : ℕ)
  /-- Positive input atom `R(x̄)`, `R ∈ τ`. -/
  | relAtom (R : Fin τ.numRels) (vars : Fin (τ.arity R) → ℕ)
  /-- Negated input atom `¬R(x̄)`, `R ∈ τ`. -/
  | negRelAtom (R : Fin τ.numRels) (vars : Fin (τ.arity R) → ℕ)
  /-- Positive built-in atom `P(x̄)`, `P ∈ σ`. -/
  | builtInAtom (P : Fin σ.numRels) (vars : Fin (σ.arity P) → ℕ)
  /-- Negated built-in atom `¬P(x̄)`, `P ∈ σ`. -/
  | negBuiltInAtom (P : Fin σ.numRels) (vars : Fin (σ.arity P) → ℕ)
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : FOExtFormula τ σ O)
  /-- Disjunction `φ ∨ ψ`. -/
  | or (φ ψ : FOExtFormula τ σ O)
  /-- Existential quantifier `∃ x φ`. -/
  | exists_ (x : ℕ) (φ : FOExtFormula τ σ O)
  /-- Universal quantifier `∀ x φ`. -/
  | forall_ (x : ℕ) (φ : FOExtFormula τ σ O)
  /-- Formula comparison `φ ∘ ψ`, `∘ ∈ O`. -/
  | cmp (op : RelOp) (hop : op ∈ O) (φ ψ : FOExtFormula τ σ O)

/-- A family `ρ = (ρ_n)_{n ∈ ℕ}` of `K`-interpretations for built-in vocabulary `σ`
(`main.tex:1111`). -/
abbrev BuiltInInterp (σ : RelVocab) (K : Type u) : Type u :=
  ∀ n : ℕ, KInterp σ (Fin n) K

/-- `ρ` draws its interpretations of `P` and `¬P` from the set `F ⊆ Arb_K` (`main.tex:1111`). -/
@[expose] def BuiltInInterp.InFamily {σ : RelVocab} {K : Type u} (F : Set (ArbFamily K))
    (ρ : BuiltInInterp σ K) : Prop :=
  ∀ P : Fin σ.numRels,
    (∃ f ∈ F, ∃ h : f.arity = σ.arity P,
      ∀ (n : ℕ) (a : Fin (σ.arity P) → Fin n), ρ n ⟨P, true, a⟩ = f.eval n (a ∘ Fin.cast h)) ∧
    (∃ f' ∈ F, ∃ h' : f'.arity = σ.arity P,
      ∀ (n : ℕ) (a : Fin (σ.arity P) → Fin n), ρ n ⟨P, false, a⟩ = f'.eval n (a ∘ Fin.cast h'))

/-- Every `BuiltInInterp σ K` belongs to the full family `Set.univ : Set (ArbFamily K)`. -/
theorem BuiltInInterp.inFamily_univ {σ : RelVocab} {K : Type u} (ρ : BuiltInInterp σ K) :
    ρ.InFamily Set.univ := fun P =>
  ⟨⟨⟨σ.arity P, fun n a => ρ n ⟨P, true, a⟩⟩, trivial, rfl, fun _ _ => rfl⟩,
   ⟨⟨σ.arity P, fun n a => ρ n ⟨P, false, a⟩⟩, trivial, rfl, fun _ _ => rfl⟩⟩

namespace FOExtFormula

variable {τ σ : RelVocab} {O : Set RelOp}

/-- Pure comparison-free `FO(∅, F)` subformula predicate. -/
@[expose] def IsPureExtFO : FOExtFormula τ σ O → Prop
  | .eqVar _ _ => True
  | .neqVar _ _ => True
  | .relAtom _ _ => True
  | .negRelAtom _ _ => True
  | .builtInAtom _ _ => True
  | .negBuiltInAtom _ _ => True
  | .and φ ψ => φ.IsPureExtFO ∧ ψ.IsPureExtFO
  | .or φ ψ => φ.IsPureExtFO ∧ ψ.IsPureExtFO
  | .exists_ _ φ => φ.IsPureExtFO
  | .forall_ _ φ => φ.IsPureExtFO
  | .cmp _ _ _ _ => False

/-- Unnested comparison predicate matching literal `main.tex:817` + `main.tex:1058`. -/
@[expose] def IsUnnested : FOExtFormula τ σ O → Prop
  | .eqVar _ _ => True
  | .neqVar _ _ => True
  | .relAtom _ _ => True
  | .negRelAtom _ _ => True
  | .builtInAtom _ _ => True
  | .negBuiltInAtom _ _ => True
  | .and φ ψ => φ.IsUnnested ∧ ψ.IsUnnested
  | .or φ ψ => φ.IsUnnested ∧ ψ.IsUnnested
  | .exists_ _ φ => φ.IsUnnested
  | .forall_ _ φ => φ.IsUnnested
  | .cmp _ _ φ ψ => φ.IsPureExtFO ∧ ψ.IsPureExtFO

@[simp] theorem isPureExtFO_eqVar (x y : ℕ) :
    (FOExtFormula.eqVar (τ := τ) (σ := σ) (O := O) x y).IsPureExtFO := trivial
@[simp] theorem isPureExtFO_neqVar (x y : ℕ) :
    (FOExtFormula.neqVar (τ := τ) (σ := σ) (O := O) x y).IsPureExtFO := trivial
@[simp] theorem isPureExtFO_relAtom (R : Fin τ.numRels) (vs : Fin (τ.arity R) → ℕ) :
    (FOExtFormula.relAtom (σ := σ) (O := O) R vs).IsPureExtFO := trivial
@[simp] theorem isPureExtFO_negRelAtom (R : Fin τ.numRels) (vs : Fin (τ.arity R) → ℕ) :
    (FOExtFormula.negRelAtom (σ := σ) (O := O) R vs).IsPureExtFO := trivial
@[simp] theorem isPureExtFO_builtInAtom (P : Fin σ.numRels) (vs : Fin (σ.arity P) → ℕ) :
    (FOExtFormula.builtInAtom (τ := τ) (O := O) P vs).IsPureExtFO := trivial
@[simp] theorem isPureExtFO_negBuiltInAtom (P : Fin σ.numRels) (vs : Fin (σ.arity P) → ℕ) :
    (FOExtFormula.negBuiltInAtom (τ := τ) (O := O) P vs).IsPureExtFO := trivial

@[simp] theorem isUnnested_eqVar (x y : ℕ) :
    (FOExtFormula.eqVar (τ := τ) (σ := σ) (O := O) x y).IsUnnested := trivial
@[simp] theorem isUnnested_neqVar (x y : ℕ) :
    (FOExtFormula.neqVar (τ := τ) (σ := σ) (O := O) x y).IsUnnested := trivial
@[simp] theorem isUnnested_relAtom (R : Fin τ.numRels) (vs : Fin (τ.arity R) → ℕ) :
    (FOExtFormula.relAtom (σ := σ) (O := O) R vs).IsUnnested := trivial
@[simp] theorem isUnnested_negRelAtom (R : Fin τ.numRels) (vs : Fin (τ.arity R) → ℕ) :
    (FOExtFormula.negRelAtom (σ := σ) (O := O) R vs).IsUnnested := trivial
@[simp] theorem isUnnested_builtInAtom (P : Fin σ.numRels) (vs : Fin (σ.arity P) → ℕ) :
    (FOExtFormula.builtInAtom (τ := τ) (O := O) P vs).IsUnnested := trivial
@[simp] theorem isUnnested_negBuiltInAtom (P : Fin σ.numRels) (vs : Fin (σ.arity P) → ℕ) :
    (FOExtFormula.negBuiltInAtom (τ := τ) (O := O) P vs).IsUnnested := trivial

/-- Free variables of an `FO(O, F)` formula. -/
def freeVars : FOExtFormula τ σ O → Finset ℕ
  | .eqVar x y => {x, y}
  | .neqVar x y => {x, y}
  | .relAtom _ vs => Finset.univ.image vs
  | .negRelAtom _ vs => Finset.univ.image vs
  | .builtInAtom _ vs => Finset.univ.image vs
  | .negBuiltInAtom _ vs => Finset.univ.image vs
  | .and φ ψ => φ.freeVars ∪ ψ.freeVars
  | .or φ ψ => φ.freeVars ∪ ψ.freeVars
  | .exists_ x φ => φ.freeVars.erase x
  | .forall_ x φ => φ.freeVars.erase x
  | .cmp _ _ φ ψ => φ.freeVars ∪ ψ.freeVars

/-- Sentence predicate (`FV(φ) = ∅`). -/
def IsSentence (φ : FOExtFormula τ σ O) : Prop :=
  φ.freeVars = ∅

/-- Embed an `FO(O)` formula into `FO(O, F)` with built-in vocabulary `σ`. -/
def ofFOFormula : FOFormula τ O → FOExtFormula τ σ O
  | .eqVar x y => .eqVar x y
  | .neqVar x y => .neqVar x y
  | .relAtom R vs => .relAtom R vs
  | .negRelAtom R vs => .negRelAtom R vs
  | .and φ ψ => .and (ofFOFormula φ) (ofFOFormula ψ)
  | .or φ ψ => .or (ofFOFormula φ) (ofFOFormula ψ)
  | .exists_ x φ => .exists_ x (ofFOFormula φ)
  | .forall_ x φ => .forall_ x (ofFOFormula φ)
  | .cmp op hop φ ψ => .cmp op hop (ofFOFormula φ) (ofFOFormula ψ)

@[simp] theorem ofFOFormula_eqVar (x y : ℕ) :
    ofFOFormula (σ := σ) (FOFormula.eqVar (τ := τ) (O := O) x y) = .eqVar x y := by rfl
@[simp] theorem ofFOFormula_neqVar (x y : ℕ) :
    ofFOFormula (σ := σ) (FOFormula.neqVar (τ := τ) (O := O) x y) = .neqVar x y := by rfl
@[simp] theorem ofFOFormula_relAtom (R : Fin τ.numRels) (vs : Fin (τ.arity R) → ℕ) :
    ofFOFormula (σ := σ) (FOFormula.relAtom (O := O) R vs) = .relAtom R vs := by rfl
@[simp] theorem ofFOFormula_negRelAtom (R : Fin τ.numRels) (vs : Fin (τ.arity R) → ℕ) :
    ofFOFormula (σ := σ) (FOFormula.negRelAtom (O := O) R vs) = .negRelAtom R vs := by rfl
@[simp] theorem ofFOFormula_and (φ ψ : FOFormula τ O) :
    ofFOFormula (σ := σ) (FOFormula.and φ ψ) = .and (ofFOFormula φ) (ofFOFormula ψ) := by rfl
@[simp] theorem ofFOFormula_or (φ ψ : FOFormula τ O) :
    ofFOFormula (σ := σ) (FOFormula.or φ ψ) = .or (ofFOFormula φ) (ofFOFormula ψ) := by rfl
@[simp] theorem ofFOFormula_exists_ (x : ℕ) (φ : FOFormula τ O) :
    ofFOFormula (σ := σ) (FOFormula.exists_ x φ) = .exists_ x (ofFOFormula φ) := by rfl
@[simp] theorem ofFOFormula_forall_ (x : ℕ) (φ : FOFormula τ O) :
    ofFOFormula (σ := σ) (FOFormula.forall_ x φ) = .forall_ x (ofFOFormula φ) := by rfl
@[simp] theorem ofFOFormula_cmp (op : RelOp) (hop : op ∈ O) (φ ψ : FOFormula τ O) :
    ofFOFormula (σ := σ) (FOFormula.cmp op hop φ ψ) =
      .cmp op hop (ofFOFormula φ) (ofFOFormula ψ) := by rfl

/-- Evaluate an `FO(O, F)` formula on `Fin m` with partial assignment `s : ℕ → Option (Fin m)`. -/
noncomputable def evalOpt {K : Type u} [CommSemiring K] (bo : BranchOrder K) {m : ℕ}
    (π : KInterp τ (Fin m) K) (ρ : BuiltInInterp σ K) (s : ℕ → Option (Fin m)) :
    FOExtFormula τ σ O → K
  | .eqVar x y =>
    match s x, s y with
    | some a, some b => if a = b then 1 else 0
    | _, _ => 0
  | .neqVar x y =>
    match s x, s y with
    | some a, some b => if a ≠ b then 1 else 0
    | _, _ => 0
  | .relAtom R vs =>
    if h : ∀ i, (s (vs i)).isSome then
      π ⟨R, true, fun i => (s (vs i)).get (h i)⟩
    else 0
  | .negRelAtom R vs =>
    if h : ∀ i, (s (vs i)).isSome then
      π ⟨R, false, fun i => (s (vs i)).get (h i)⟩
    else 0
  | .builtInAtom P vs =>
    if h : ∀ i, (s (vs i)).isSome then
      ρ m ⟨P, true, fun i => (s (vs i)).get (h i)⟩
    else 0
  | .negBuiltInAtom P vs =>
    if h : ∀ i, (s (vs i)).isSome then
      ρ m ⟨P, false, fun i => (s (vs i)).get (h i)⟩
    else 0
  | .and φ ψ => φ.evalOpt bo π ρ s * ψ.evalOpt bo π ρ s
  | .or φ ψ => φ.evalOpt bo π ρ s + ψ.evalOpt bo π ρ s
  | .exists_ x φ => ∑ a : Fin m, φ.evalOpt bo π ρ (Function.update s x (some a))
  | .forall_ x φ => ∏ a : Fin m, φ.evalOpt bo π ρ (Function.update s x (some a))
  | .cmp op _ φ ψ => bo.relChar op (φ.evalOpt bo π ρ s) (ψ.evalOpt bo π ρ s)

/-- Evaluation under a total assignment `s : ℕ → Fin m`. -/
noncomputable def eval {K : Type u} [CommSemiring K] (bo : BranchOrder K) {m : ℕ}
    (π : KInterp τ (Fin m) K) (ρ : BuiltInInterp σ K) (s : ℕ → Fin m) (φ : FOExtFormula τ σ O) :
    K :=
  φ.evalOpt bo π ρ (fun x => some (s x))

/-- Evaluate a sentence on any domain `Fin m` (including `m = 0`) using the empty assignment `∅`
(`main.tex:865`, `main.tex:1132`). -/
noncomputable def evalSentence {K : Type u} [CommSemiring K] (bo : BranchOrder K) {m : ℕ}
    (π : KInterp τ (Fin m) K) (ρ : BuiltInInterp σ K) (φ : FOExtFormula τ σ O) : K :=
  φ.evalOpt bo π ρ (fun _ => none)

theorem evalOpt_congr_freeVars {K : Type u} [CommSemiring K] (bo : BranchOrder K) {m : ℕ}
    (π : KInterp τ (Fin m) K) (ρ : BuiltInInterp σ K) {s₁ s₂ : ℕ → Option (Fin m)}
    (φ : FOExtFormula τ σ O) (h : ∀ x ∈ φ.freeVars, s₁ x = s₂ x) :
    φ.evalOpt bo π ρ s₁ = φ.evalOpt bo π ρ s₂ := by
  induction φ generalizing s₁ s₂ with
  | eqVar x y =>
    have hx : s₁ x = s₂ x := h x (by simp [freeVars])
    have hy : s₁ y = s₂ y := h y (by simp [freeVars])
    simp [evalOpt, hx, hy]
  | neqVar x y =>
    have hx : s₁ x = s₂ x := h x (by simp [freeVars])
    have hy : s₁ y = s₂ y := h y (by simp [freeVars])
    simp [evalOpt, hx, hy]
  | relAtom R vs =>
    have hvs : ∀ i, s₁ (vs i) = s₂ (vs i) := fun i => h (vs i) (by simp [freeVars])
    simp only [evalOpt, hvs]
  | negRelAtom R vs =>
    have hvs : ∀ i, s₁ (vs i) = s₂ (vs i) := fun i => h (vs i) (by simp [freeVars])
    simp only [evalOpt, hvs]
  | builtInAtom P vs =>
    have hvs : ∀ i, s₁ (vs i) = s₂ (vs i) := fun i => h (vs i) (by simp [freeVars])
    simp only [evalOpt, hvs]
  | negBuiltInAtom P vs =>
    have hvs : ∀ i, s₁ (vs i) = s₂ (vs i) := fun i => h (vs i) (by simp [freeVars])
    simp only [evalOpt, hvs]
  | and φ ψ ih1 ih2 =>
    simp only [evalOpt]
    rw [ih1 fun x hx => h x (Finset.mem_union_left _ hx),
        ih2 fun x hx => h x (Finset.mem_union_right _ hx)]
  | or φ ψ ih1 ih2 =>
    simp only [evalOpt]
    rw [ih1 fun x hx => h x (Finset.mem_union_left _ hx),
        ih2 fun x hx => h x (Finset.mem_union_right _ hx)]
  | exists_ x φ ih =>
    simp only [evalOpt]
    refine Finset.sum_congr rfl fun a _ => ih fun y hy => ?_
    by_cases hyx : y = x
    · subst hyx; simp
    · simp only [Function.update_of_ne hyx]
      exact h y (Finset.mem_erase.mpr ⟨hyx, hy⟩)
  | forall_ x φ ih =>
    simp only [evalOpt]
    refine Finset.prod_congr rfl fun a _ => ih fun y hy => ?_
    by_cases hyx : y = x
    · subst hyx; simp
    · simp only [Function.update_of_ne hyx]
      exact h y (Finset.mem_erase.mpr ⟨hyx, hy⟩)
  | cmp op hop φ ψ ih1 ih2 =>
    simp only [evalOpt]
    rw [ih1 fun x hx => h x (Finset.mem_union_left _ hx),
        ih2 fun x hx => h x (Finset.mem_union_right _ hx)]

theorem evalSentence_eq_eval {K : Type u} [CommSemiring K] (bo : BranchOrder K) {m : ℕ}
    (π : KInterp τ (Fin m) K) (ρ : BuiltInInterp σ K) {φ : FOExtFormula τ σ O}
    (hsent : φ.IsSentence) (s : ℕ → Fin m) :
    φ.evalSentence bo π ρ = φ.eval bo π ρ s :=
  evalOpt_congr_freeVars bo π ρ φ fun x hx => by simp [IsSentence] at hsent; simp [hsent] at hx

theorem eval_ofFOFormula {K : Type u} [CommSemiring K] (bo : BranchOrder K) {m : ℕ}
    (π : KInterp τ (Fin m) K) (ρ : BuiltInInterp σ K) (s : ℕ → Fin m) (φ : FOFormula τ O) :
    (ofFOFormula (σ := σ) φ).eval bo π ρ s = φ.eval bo π s := by
  induction φ generalizing s with
  | eqVar _ _ => simp [ofFOFormula, eval, evalOpt, FOFormula.eval_eqVar]
  | neqVar _ _ => simp [ofFOFormula, eval, evalOpt, FOFormula.eval_neqVar]
  | relAtom _ _ => simp [ofFOFormula, eval, evalOpt, FOFormula.eval_relAtom]
  | negRelAtom _ _ => simp [ofFOFormula, eval, evalOpt, FOFormula.eval_negRelAtom]
  | and _ _ ih1 ih2 =>
    simp only [ofFOFormula, eval, evalOpt, FOFormula.eval_and]
    exact congrArg₂ (· * ·) (ih1 s) (ih2 s)
  | or _ _ ih1 ih2 =>
    simp only [ofFOFormula, eval, evalOpt, FOFormula.eval_or]
    exact congrArg₂ (· + ·) (ih1 s) (ih2 s)
  | exists_ x φ ih =>
    simp only [ofFOFormula, eval, evalOpt, FOFormula.eval_exists_]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hupd : Function.update (fun y => some (s y)) x (some a) =
        fun y => some (Function.update s x a y) := by
      funext y; by_cases hy : y = x <;> simp [hy]
    rw [hupd]
    exact ih (Function.update s x a)
  | forall_ x φ ih =>
    simp only [ofFOFormula, eval, evalOpt, FOFormula.eval_forall_]
    refine Finset.prod_congr rfl fun a _ => ?_
    have hupd : Function.update (fun y => some (s y)) x (some a) =
        fun y => some (Function.update s x a y) := by
      funext y; by_cases hy : y = x <;> simp [hy]
    rw [hupd]
    exact ih (Function.update s x a)
  | cmp _ _ _ _ ih1 ih2 =>
    simp only [ofFOFormula, eval, evalOpt, FOFormula.eval_cmp]
    exact congrArg₂ (bo.relChar _) (ih1 s) (ih2 s)

/-- Evaluate a sentence on any finite linearly ordered set `A` via its unique ranking isomorphism
`Fin |A| ≃o A` (`main.tex:1116-1119`). -/
noncomputable def evalSentenceOn {K : Type u} [CommSemiring K] (bo : BranchOrder K)
    {A : Type*} [Fintype A] [LinearOrder A] (π : KInterp τ A K) (ρ : BuiltInInterp σ K)
    (φ : FOExtFormula τ σ O) : K :=
  let e : Fin (Fintype.card A) ≃o (Finset.univ : Finset A) := Finset.univ.orderIsoOfFin rfl
  φ.evalSentence bo (fun l => π ⟨l.rel, l.pos, fun i => (e (l.args i)).1⟩) ρ

theorem evalSentenceOn_eq {K : Type u} [CommSemiring K] (bo : BranchOrder K)
    {A : Type*} [Fintype A] [LinearOrder A] (π : KInterp τ A K) (ρ : BuiltInInterp σ K)
    (φ : FOExtFormula τ σ O) :
    φ.evalSentenceOn bo π ρ =
      φ.evalSentence bo
        (fun l => π ⟨l.rel, l.pos, fun i => ((Finset.univ.orderIsoOfFin rfl) (l.args i)).1⟩) ρ := by
  rfl

theorem evalSentence_eq {K : Type u} [CommSemiring K] (bo : BranchOrder K) {m : ℕ}
    (π : KInterp τ (Fin m) K) (ρ : BuiltInInterp σ K) (φ : FOExtFormula τ σ O) :
    φ.evalSentence bo π ρ = φ.evalOpt bo π ρ (fun _ => none) := by rfl

theorem isSentence_iff_freeVars (φ : FOExtFormula τ σ O) :
    φ.IsSentence ↔ φ.freeVars = ∅ := Iff.rfl

@[simp] theorem freeVars_eqVar (x y : ℕ) :
    (FOExtFormula.eqVar (τ := τ) (σ := σ) (O := O) x y).freeVars = {x, y} := by rfl
@[simp] theorem freeVars_neqVar (x y : ℕ) :
    (FOExtFormula.neqVar (τ := τ) (σ := σ) (O := O) x y).freeVars = {x, y} := by rfl
@[simp] theorem freeVars_relAtom (R : Fin τ.numRels) (vs : Fin (τ.arity R) → ℕ) :
    (FOExtFormula.relAtom (σ := σ) (O := O) R vs).freeVars = Finset.univ.image vs := by rfl
@[simp] theorem freeVars_negRelAtom (R : Fin τ.numRels) (vs : Fin (τ.arity R) → ℕ) :
    (FOExtFormula.negRelAtom (σ := σ) (O := O) R vs).freeVars = Finset.univ.image vs := by rfl
@[simp] theorem freeVars_builtInAtom (P : Fin σ.numRels) (vs : Fin (σ.arity P) → ℕ) :
    (FOExtFormula.builtInAtom (τ := τ) (O := O) P vs).freeVars = Finset.univ.image vs := by rfl
@[simp] theorem freeVars_negBuiltInAtom (P : Fin σ.numRels) (vs : Fin (σ.arity P) → ℕ) :
    (FOExtFormula.negBuiltInAtom (τ := τ) (O := O) P vs).freeVars = Finset.univ.image vs := by rfl
@[simp] theorem freeVars_and (φ ψ : FOExtFormula τ σ O) :
    (FOExtFormula.and φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by rfl
@[simp] theorem freeVars_or (φ ψ : FOExtFormula τ σ O) :
    (FOExtFormula.or φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by rfl
@[simp] theorem freeVars_exists_ (x : ℕ) (φ : FOExtFormula τ σ O) :
    (FOExtFormula.exists_ x φ).freeVars = φ.freeVars.erase x := by rfl
@[simp] theorem freeVars_forall_ (x : ℕ) (φ : FOExtFormula τ σ O) :
    (FOExtFormula.forall_ x φ).freeVars = φ.freeVars.erase x := by rfl
@[simp] theorem freeVars_cmp (op : RelOp) (hop : op ∈ O) (φ ψ : FOExtFormula τ σ O) :
    (FOExtFormula.cmp op hop φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by rfl

@[simp] theorem evalOpt_eqVar {K : Type u} [CommSemiring K] (bo : BranchOrder K) {m : ℕ}
    (π : KInterp τ (Fin m) K) (ρ : BuiltInInterp σ K) (s : ℕ → Option (Fin m)) (x y : ℕ) :
    (FOExtFormula.eqVar (τ := τ) (σ := σ) (O := O) x y).evalOpt bo π ρ s =
      match s x, s y with | some a, some b => if a = b then 1 else 0 | _, _ => 0 := by rfl
@[simp] theorem evalOpt_neqVar {K : Type u} [CommSemiring K] (bo : BranchOrder K) {m : ℕ}
    (π : KInterp τ (Fin m) K) (ρ : BuiltInInterp σ K) (s : ℕ → Option (Fin m)) (x y : ℕ) :
    (FOExtFormula.neqVar (τ := τ) (σ := σ) (O := O) x y).evalOpt bo π ρ s =
      match s x, s y with | some a, some b => if a ≠ b then 1 else 0 | _, _ => 0 := by rfl
@[simp] theorem evalOpt_relAtom {K : Type u} [CommSemiring K] (bo : BranchOrder K) {m : ℕ}
    (π : KInterp τ (Fin m) K) (ρ : BuiltInInterp σ K) (s : ℕ → Option (Fin m))
    (R : Fin τ.numRels) (vs : Fin (τ.arity R) → ℕ) :
    (FOExtFormula.relAtom (σ := σ) (O := O) R vs).evalOpt bo π ρ s =
      if h : ∀ i, (s (vs i)).isSome then π ⟨R, true, fun i => (s (vs i)).get (h i)⟩ else 0 := by
  rfl
@[simp] theorem evalOpt_negRelAtom {K : Type u} [CommSemiring K] (bo : BranchOrder K) {m : ℕ}
    (π : KInterp τ (Fin m) K) (ρ : BuiltInInterp σ K) (s : ℕ → Option (Fin m))
    (R : Fin τ.numRels) (vs : Fin (τ.arity R) → ℕ) :
    (FOExtFormula.negRelAtom (σ := σ) (O := O) R vs).evalOpt bo π ρ s =
      if h : ∀ i, (s (vs i)).isSome then π ⟨R, false, fun i => (s (vs i)).get (h i)⟩ else 0 := by
  rfl
@[simp] theorem evalOpt_builtInAtom {K : Type u} [CommSemiring K] (bo : BranchOrder K) {m : ℕ}
    (π : KInterp τ (Fin m) K) (ρ : BuiltInInterp σ K) (s : ℕ → Option (Fin m))
    (P : Fin σ.numRels) (vs : Fin (σ.arity P) → ℕ) :
    (FOExtFormula.builtInAtom (τ := τ) (O := O) P vs).evalOpt bo π ρ s =
      if h : ∀ i, (s (vs i)).isSome then ρ m ⟨P, true, fun i => (s (vs i)).get (h i)⟩ else 0 := by
  rfl
@[simp] theorem evalOpt_negBuiltInAtom {K : Type u} [CommSemiring K] (bo : BranchOrder K) {m : ℕ}
    (π : KInterp τ (Fin m) K) (ρ : BuiltInInterp σ K) (s : ℕ → Option (Fin m))
    (P : Fin σ.numRels) (vs : Fin (σ.arity P) → ℕ) :
    (FOExtFormula.negBuiltInAtom (τ := τ) (O := O) P vs).evalOpt bo π ρ s =
      if h : ∀ i, (s (vs i)).isSome then ρ m ⟨P, false, fun i => (s (vs i)).get (h i)⟩ else 0 := by
  rfl
@[simp] theorem evalOpt_and {K : Type u} [CommSemiring K] (bo : BranchOrder K) {m : ℕ}
    (π : KInterp τ (Fin m) K) (ρ : BuiltInInterp σ K) (s : ℕ → Option (Fin m))
    (φ ψ : FOExtFormula τ σ O) :
    (FOExtFormula.and φ ψ).evalOpt bo π ρ s = φ.evalOpt bo π ρ s * ψ.evalOpt bo π ρ s := by rfl
@[simp] theorem evalOpt_or {K : Type u} [CommSemiring K] (bo : BranchOrder K) {m : ℕ}
    (π : KInterp τ (Fin m) K) (ρ : BuiltInInterp σ K) (s : ℕ → Option (Fin m))
    (φ ψ : FOExtFormula τ σ O) :
    (FOExtFormula.or φ ψ).evalOpt bo π ρ s = φ.evalOpt bo π ρ s + ψ.evalOpt bo π ρ s := by rfl
@[simp] theorem evalOpt_exists_ {K : Type u} [CommSemiring K] (bo : BranchOrder K) {m : ℕ}
    (π : KInterp τ (Fin m) K) (ρ : BuiltInInterp σ K) (s : ℕ → Option (Fin m))
    (x : ℕ) (φ : FOExtFormula τ σ O) :
    (FOExtFormula.exists_ x φ).evalOpt bo π ρ s =
      ∑ a : Fin m, φ.evalOpt bo π ρ (Function.update s x (some a)) := by rfl
@[simp] theorem evalOpt_forall_ {K : Type u} [CommSemiring K] (bo : BranchOrder K) {m : ℕ}
    (π : KInterp τ (Fin m) K) (ρ : BuiltInInterp σ K) (s : ℕ → Option (Fin m))
    (x : ℕ) (φ : FOExtFormula τ σ O) :
    (FOExtFormula.forall_ x φ).evalOpt bo π ρ s =
      ∏ a : Fin m, φ.evalOpt bo π ρ (Function.update s x (some a)) := by rfl
@[simp] theorem evalOpt_cmp {K : Type u} [CommSemiring K] (bo : BranchOrder K) {m : ℕ}
    (π : KInterp τ (Fin m) K) (ρ : BuiltInInterp σ K) (s : ℕ → Option (Fin m))
    (op : RelOp) (hop : op ∈ O) (φ ψ : FOExtFormula τ σ O) :
    (FOExtFormula.cmp op hop φ ψ).evalOpt bo π ρ s =
      bo.relChar op (φ.evalOpt bo π ρ s) (ψ.evalOpt bo π ρ s) := by rfl

theorem isPureExtFO_and_iff (φ ψ : FOExtFormula τ σ O) :
    (FOExtFormula.and φ ψ).IsPureExtFO ↔ φ.IsPureExtFO ∧ ψ.IsPureExtFO := Iff.rfl
theorem isPureExtFO_or_iff (φ ψ : FOExtFormula τ σ O) :
    (FOExtFormula.or φ ψ).IsPureExtFO ↔ φ.IsPureExtFO ∧ ψ.IsPureExtFO := Iff.rfl
theorem isPureExtFO_exists_iff (x : ℕ) (φ : FOExtFormula τ σ O) :
    (FOExtFormula.exists_ x φ).IsPureExtFO ↔ φ.IsPureExtFO := Iff.rfl
theorem isPureExtFO_forall_iff (x : ℕ) (φ : FOExtFormula τ σ O) :
    (FOExtFormula.forall_ x φ).IsPureExtFO ↔ φ.IsPureExtFO := Iff.rfl
theorem not_isPureExtFO_cmp (op : RelOp) (hop : op ∈ O) (φ ψ : FOExtFormula τ σ O) :
    ¬ (FOExtFormula.cmp op hop φ ψ).IsPureExtFO := id

theorem isUnnested_and_iff (φ ψ : FOExtFormula τ σ O) :
    (FOExtFormula.and φ ψ).IsUnnested ↔ φ.IsUnnested ∧ ψ.IsUnnested := Iff.rfl
theorem isUnnested_or_iff (φ ψ : FOExtFormula τ σ O) :
    (FOExtFormula.or φ ψ).IsUnnested ↔ φ.IsUnnested ∧ ψ.IsUnnested := Iff.rfl
theorem isUnnested_exists_iff (x : ℕ) (φ : FOExtFormula τ σ O) :
    (FOExtFormula.exists_ x φ).IsUnnested ↔ φ.IsUnnested := Iff.rfl
theorem isUnnested_forall_iff (x : ℕ) (φ : FOExtFormula τ σ O) :
    (FOExtFormula.forall_ x φ).IsUnnested ↔ φ.IsUnnested := Iff.rfl
theorem isUnnested_cmp_iff (op : RelOp) (hop : op ∈ O) (φ ψ : FOExtFormula τ σ O) :
    (FOExtFormula.cmp op hop φ ψ).IsUnnested ↔ φ.IsPureExtFO ∧ ψ.IsPureExtFO := Iff.rfl

end FOExtFormula

/-- The function class `FO_K(O, F)` on encoded `K`-interpretations over vocabulary `τ`
(`main.tex:1128-1148`): functions `f : K^* → K` agreeing on every encoded `K`-interpretation
`enc(π)` (over any finite linearly ordered set `A`) with `⟦φ⟧_{π, ρ}` for some `FO(O, F)` sentence
`φ` and built-in interpretation `ρ` drawn from `F`. -/
@[expose] def InFOKOnVocab (K : Type u) [CommSemiring K] (bo : BranchOrder K) (τ : RelVocab)
    (O : Set RelOp) (F : Set (ArbFamily K)) (f : List K → K) : Prop :=
  ∃ (σ : RelVocab) (ρ : BuiltInInterp σ K) (φ : FOExtFormula τ σ O),
    ρ.InFamily F ∧ φ.IsSentence ∧
    ∀ (m : ℕ) (π : KInterp τ (Fin m) K), f (encodeInterpFin τ π) = φ.evalSentence bo π ρ

/-- Variant of `InFOKOnVocab` matching the literal unnested BNF of `main.tex:817`. -/
@[expose] def InUnnestedFOKOnVocab (K : Type u) [CommSemiring K] (bo : BranchOrder K) (τ : RelVocab)
    (O : Set RelOp) (F : Set (ArbFamily K)) (f : List K → K) : Prop :=
  ∃ (σ : RelVocab) (ρ : BuiltInInterp σ K) (φ : FOExtFormula τ σ O),
    ρ.InFamily F ∧ φ.IsSentence ∧ φ.IsUnnested ∧
    ∀ (m : ℕ) (π : KInterp τ (Fin m) K), f (encodeInterpFin τ π) = φ.evalSentence bo π ρ

/-- Evaluation on `encodeInterp τ π` for an arbitrary finite linearly ordered set `A` agrees with
`encodeInterpFin` on `Fin (Fintype.card A)`. -/
theorem InFOKOnVocab.eval_any_linearOrder {K : Type u} [CommSemiring K] {bo : BranchOrder K}
    {τ : RelVocab} {O : Set RelOp} {F : Set (ArbFamily K)} {f : List K → K}
    (hf : InFOKOnVocab K bo τ O F f) :
    ∃ (σ : RelVocab) (ρ : BuiltInInterp σ K) (φ : FOExtFormula τ σ O),
      ρ.InFamily F ∧ φ.IsSentence ∧
      ∀ (A : Type) [Fintype A] [LinearOrder A] (π : KInterp τ A K),
        f (encodeInterp τ π) = φ.evalSentenceOn bo π ρ := by
  obtain ⟨σ, ρ, φ, hρ, hsent, h⟩ := hf
  refine ⟨σ, ρ, φ, hρ, hsent, fun A _ _ π => ?_⟩
  rw [encodeInterp_eq, FOExtFormula.evalSentenceOn_eq]
  exact h (Fintype.card A) _

/-- Semantic expansion of `FOExtFormula.eval` in terms of `evalOpt`. -/
theorem FOExtFormula.eval_eq_evalOpt {K : Type u} [CommSemiring K] (bo : BranchOrder K)
    {τ σ : RelVocab} {O : Set RelOp} {m : ℕ} (π : KInterp τ (Fin m) K) (ρ : BuiltInInterp σ K)
    (s : ℕ → Fin m) (φ : FOExtFormula τ σ O) :
    φ.eval bo π ρ s = φ.evalOpt bo π ρ (fun x => some (s x)) := by rfl

theorem FOExtFormula.evalSentence_eq_evalOpt_none {K : Type u} [CommSemiring K] (bo : BranchOrder K)
    {τ σ : RelVocab} {O : Set RelOp} {m : ℕ} (π : KInterp τ (Fin m) K) (ρ : BuiltInInterp σ K)
    (φ : FOExtFormula τ σ O) :
    φ.evalSentence bo π ρ = φ.evalOpt bo π ρ (fun _ => none) := by rfl

/-- Embedding `FOFormula` into `FOExtFormula` preserves free variables. -/
theorem FOExtFormula.freeVars_ofFOFormula {τ σ : RelVocab} {O : Set RelOp} (φ : FOFormula τ O) :
    (FOExtFormula.ofFOFormula (σ := σ) φ).freeVars = φ.freeVars := by
  induction φ with
  | eqVar _ _ => simp [FOExtFormula.ofFOFormula]
  | neqVar _ _ => simp [FOExtFormula.ofFOFormula]
  | relAtom _ _ => simp [FOExtFormula.ofFOFormula]
  | negRelAtom _ _ => simp [FOExtFormula.ofFOFormula]
  | and _ _ ih1 ih2 => simp [FOExtFormula.ofFOFormula, ih1, ih2]
  | or _ _ ih1 ih2 => simp [FOExtFormula.ofFOFormula, ih1, ih2]
  | exists_ _ _ ih => simp [FOExtFormula.ofFOFormula, ih]
  | forall_ _ _ ih => simp [FOExtFormula.ofFOFormula, ih]
  | cmp _ _ _ _ ih1 ih2 => simp [FOExtFormula.ofFOFormula, ih1, ih2]

end Papers.arxiv_2502_12939
