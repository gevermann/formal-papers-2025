module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai Prunescu, "On the first-order theory
   of the remainder", arXiv:2506.03204, https://arxiv.org/abs/2506.03204. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Decidability.EffectiveSyntax
public import Mathlib.Data.PNat.Basic

/-!
# First-Order Languages for Remainder Operations and Positive-Integer Arithmetic

This module defines the computable first-order languages used in Mihai Prunescu's
*On the first-order theory of the remainder* (`arXiv:2506.03204`), together with their canonical
structures on `ℕ` and `ℕ+`, symbol finiteness and `ComputableLanguage` instances, and the abstract
remainder axioms `IsRemLike`.

## Main declarations

- `Papers.arxiv_2506_03204.remFunc`, `Papers.arxiv_2506_03204.remLanguage`: first-order
  language of a single binary operation `#` on `ℕ`, with `ComputableLanguage` and `Finite`
  symbol instances and `remStructureOfOp`.
- `Papers.arxiv_2506_03204.IsRemLike`: the three conditions (1)–(3) characterizing remainder-like
  binary operations `# : ℕ → ℕ → ℕ`, together with `isRemLike_cond1_iff_forall_self` showing
  that condition (1) is equivalent to `∀ y, y # y = 0`.
- `Papers.arxiv_2506_03204.orderDvdRel`, `Papers.arxiv_2506_03204.orderDvdLanguage`:
  first-order language of strict order `<` and divisibility `∣`, with `ComputableLanguage`,
  `Finite` symbol instances, and `orderDvdStructurePNat` on `ℕ+`.
- `Papers.arxiv_2506_03204.mulSuccLanguage`, `Papers.arxiv_2506_03204.mulLtLanguage`,
  `Papers.arxiv_2506_03204.succDvdLanguage`: first-order languages for `(ℕ+, *, S)`, `(ℕ+, *, <)`,
  and `(ℕ+, S, ∣)` appearing in the citations of Robinson (1949) Theorems 1.1 and 1.2.

## Source correspondence

- `modundecidable.tex` (`arXiv:2506.03204`):
  - Lines 112–121 (unnumbered Lemma): `remLanguage`, `remStructureOfOp`, `IsRemLike`,
    `isRemLike_cond1_iff_forall_self`, `orderDvdLanguage`.
  - Lines 123–125: `mulSuccLanguage`, `mulLtLanguage`, `succDvdLanguage`, `orderDvdLanguage`.
-/

@[expose] public section

namespace Papers.arxiv_2506_03204

open FirstOrder FirstOrder.Language

/-! ### 1. Binary Operation Language `(ℕ, #)` and Remainder Conditions -/

/-- Function symbol family for a single binary operation `#`. -/
inductive remFunc : ℕ → Type
  /-- The binary operation symbol `#`. -/
  | rem : remFunc 2
  deriving DecidableEq

/-- First-order language with a single binary operation symbol `#` and no relation symbols. -/
def remLanguage : Language.{0, 0} :=
  { Functions := remFunc, Relations := fun _ ↦ Empty }

/-- Definitional unfolding of `remLanguage`. -/
lemma remLanguage_def :
    remLanguage = { Functions := remFunc, Relations := fun _ ↦ Empty } := rfl

/-- `remLanguage` has finitely many function symbols. -/
instance instFiniteRemFunctions : Finite (Σ n, remLanguage.Functions n) :=
  Finite.of_equiv Unit
    ⟨fun _ ↦ ⟨2, remFunc.rem⟩, fun _ ↦ (), fun _ ↦ rfl, fun ⟨_, f⟩ ↦ by cases f; rfl⟩

/-- `remLanguage` has finitely many relation symbols. -/
instance instFiniteRemRelations : Finite (Σ n, remLanguage.Relations n) :=
  Finite.of_equiv Empty
    ⟨Empty.elim, fun ⟨_, r⟩ ↦ r.elim, fun x ↦ Empty.elim x, fun ⟨_, r⟩ ↦ r.elim⟩

/-- `remLanguage` is a computable language. -/
@[no_expose]
instance instComputableLanguageRem : ComputableLanguage remLanguage where
  encodeFunc {n} f := match n, f with | 2, .rem => 0
  encodeFunc_injective {n} f₁ f₂ _ := by cases f₁; cases f₂; rfl
  encodeRel r := r.elim
  encodeRel_injective {n} r₁ _ _ := r₁.elim
  computablePred_funcRange := by
    have hpred : ComputablePred fun p : ℕ × ℕ ↦ p = (2, 0) :=
      Computable.computablePred
        ((Primrec.eq (α := ℕ × ℕ)).decide.to_comp.comp Computable.id (Computable.const (2, 0)))
    refine hpred.of_eq fun ⟨n, c⟩ ↦ ⟨?_, ?_⟩
    · rintro h; obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. |>.mp h; exact ⟨.rem, rfl⟩
    · rintro ⟨f, hf⟩; cases f; exact Prod.ext rfl hf.symm
  computablePred_relRange := by
    refine (Computable.computablePred (p := fun _ : ℕ × ℕ ↦ False)
      (Computable.const false)).of_eq fun ⟨_, _⟩ ↦
      ⟨False.elim, fun ⟨r, _⟩ ↦ r.elim⟩

/-- `remLanguage`-structure on a carrier `M` induced by a binary operation `op : M → M → M`. -/
@[instance_reducible]
def remStructureOfOp {M : Type*} (op : M → M → M) : remLanguage.Structure M where
  funMap {n} f zs := match n, f with | 2, .rem => op (zs 0) (zs 1)
  RelMap r := r.elim

/-- Evaluating `remFunc.rem` in `remStructureOfOp op` applies `op`. -/
lemma funMap_rem_eq {M : Type*} (op : M → M → M) (zs : Fin 2 → M) :
    @Structure.funMap remLanguage M (remStructureOfOp op) 2 remFunc.rem zs = op (zs 0) (zs 1) :=
  rfl

/-- Helper term applying `#` to two `remLanguage`-terms. -/
def remOpTerm {α : Type*} (t₁ t₂ : remLanguage.Term α) : remLanguage.Term α :=
  Term.func (remFunc.rem : remLanguage.Functions 2) ![t₁, t₂]

/-- Realizing `remOpTerm t₁ t₂` in `remStructureOfOp op` evaluates `op` on the two subterms. -/
lemma realize_remOpTerm {M α : Type*} (op : M → M → M) (v : α → M)
    (t₁ t₂ : remLanguage.Term α) :
    @Term.realize remLanguage M (remStructureOfOp op) α v (remOpTerm t₁ t₂) =
      op (@Term.realize remLanguage M (remStructureOfOp op) α v t₁)
        (@Term.realize remLanguage M (remStructureOfOp op) α v t₂) :=
  rfl

/-- The three conditions on a binary operation `# : ℕ → ℕ → ℕ` in Prunescu's Lemma:
(1) `x = 0 ↔ ∃ y, y # y = x`,
(2) `x < y ↔ (x = 0 ∧ y ≠ 0) ∨ (x ≠ 0 ∧ y ≠ 0 ∧ x # y = x)`,
(3) `y ∣ x ↔ x = 0 ∨ (x ≠ 0 ∧ x # y = 0)`. -/
def IsRemLike (op : ℕ → ℕ → ℕ) : Prop :=
  (∀ x : ℕ, x = 0 ↔ ∃ y : ℕ, op y y = x) ∧
  (∀ x y : ℕ, x < y ↔ (x = 0 ∧ y ≠ 0) ∨ (x ≠ 0 ∧ y ≠ 0 ∧ op x y = x)) ∧
  (∀ x y : ℕ, y ∣ x ↔ x = 0 ∨ (x ≠ 0 ∧ op x y = 0))

/-- Definitional unfolding of `IsRemLike`. -/
lemma isRemLike_def (op : ℕ → ℕ → ℕ) :
    IsRemLike op =
      ((∀ x : ℕ, x = 0 ↔ ∃ y : ℕ, op y y = x) ∧
       (∀ x y : ℕ, x < y ↔ (x = 0 ∧ y ≠ 0) ∨ (x ≠ 0 ∧ y ≠ 0 ∧ op x y = x)) ∧
       (∀ x y : ℕ, y ∣ x ↔ x = 0 ∨ (x ≠ 0 ∧ op x y = 0))) := rfl

/-- Characterization of `IsRemLike op`. -/
@[simp, grind =]
lemma isRemLike_iff (op : ℕ → ℕ → ℕ) :
    IsRemLike op ↔
      (∀ x : ℕ, x = 0 ↔ ∃ y : ℕ, op y y = x) ∧
      (∀ x y : ℕ, x < y ↔ (x = 0 ∧ y ≠ 0) ∨ (x ≠ 0 ∧ y ≠ 0 ∧ op x y = x)) ∧
      (∀ x y : ℕ, y ∣ x ↔ x = 0 ∨ (x ≠ 0 ∧ op x y = 0)) := Iff.rfl

/-- Condition (1) of `IsRemLike` is equivalent to `∀ y : ℕ, op y y = 0`. -/
theorem isRemLike_cond1_iff_forall_self (op : ℕ → ℕ → ℕ) :
    (∀ x : ℕ, x = 0 ↔ ∃ y : ℕ, op y y = x) ↔ ∀ y : ℕ, op y y = 0 := by
  refine ⟨fun h y ↦ ((h (op y y)).mpr ⟨y, rfl⟩), fun h x ↦ ⟨?_, fun ⟨y, hy⟩ ↦ hy ▸ h y⟩⟩
  rintro rfl; exact ⟨0, h 0⟩

/-! ### 2. Language `(ℕ+, <, ∣)` of Positive Integers with Order and Divisibility -/

/-- Binary relation symbols `<` and `∣` for `(ℕ+, <, ∣)`. -/
inductive orderDvdRel : ℕ → Type
  /-- Strict order relation `<`. -/
  | lt : orderDvdRel 2
  /-- Divisibility relation `∣`. -/
  | dvd : orderDvdRel 2
  deriving DecidableEq

/-- First-order language with binary relations `<` and `∣` and no function symbols. -/
def orderDvdLanguage : Language.{0, 0} :=
  { Functions := fun _ ↦ Empty, Relations := orderDvdRel }

/-- Definitional unfolding of `orderDvdLanguage`. -/
lemma orderDvdLanguage_def :
    orderDvdLanguage = { Functions := fun _ ↦ Empty, Relations := orderDvdRel } := rfl

/-- `orderDvdLanguage` has finitely many function symbols. -/
instance instFiniteOrderDvdFunctions : Finite (Σ n, orderDvdLanguage.Functions n) :=
  Finite.of_equiv Empty
    ⟨Empty.elim, fun ⟨_, f⟩ ↦ f.elim, fun x ↦ Empty.elim x, fun ⟨_, f⟩ ↦ f.elim⟩

/-- `orderDvdLanguage` has finitely many relation symbols. -/
instance instFiniteOrderDvdRelations : Finite (Σ n, orderDvdLanguage.Relations n) :=
  Finite.of_equiv Bool
    ⟨fun b ↦ if b then ⟨2, orderDvdRel.lt⟩ else ⟨2, orderDvdRel.dvd⟩,
     fun ⟨_, r⟩ ↦ match r with | .lt => true | .dvd => false,
     fun b ↦ by cases b <;> rfl,
     fun ⟨_, r⟩ ↦ by cases r <;> rfl⟩

/-- `orderDvdLanguage` is a computable language. -/
@[no_expose]
instance instComputableLanguageOrderDvd : ComputableLanguage orderDvdLanguage where
  encodeFunc f := f.elim
  encodeFunc_injective {n} f₁ _ _ := f₁.elim
  encodeRel {n} r := match n, r with | 2, .lt => 0 | 2, .dvd => 1
  encodeRel_injective {n} r₁ r₂ h := by cases r₁ <;> cases r₂ <;> first | rfl | cases h
  computablePred_funcRange := by
    refine (Computable.computablePred (p := fun _ : ℕ × ℕ ↦ False)
      (Computable.const false)).of_eq fun ⟨_, _⟩ ↦
      ⟨False.elim, fun ⟨f, _⟩ ↦ f.elim⟩
  computablePred_relRange := by
    have hpred : ComputablePred fun p : ℕ × ℕ ↦ p = (2, 0) ∨ p = (2, 1) :=
      Computable.computablePred <| (Primrec.or.to_comp.comp
        ((Primrec.eq (α := ℕ × ℕ)).decide.to_comp.comp Computable.id (Computable.const (2, 0)))
        ((Primrec.eq (α := ℕ × ℕ)).decide.to_comp.comp Computable.id
          (Computable.const (2, 1)))).of_eq fun _ ↦ by simp
    refine hpred.of_eq fun ⟨n, c⟩ ↦ ⟨?_, ?_⟩
    · rintro (h | h) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. |>.mp h
      · exact ⟨.lt, rfl⟩
      · exact ⟨.dvd, rfl⟩
    · rintro ⟨r, hr⟩; cases r
      · exact Or.inl (Prod.ext rfl hr.symm)
      · exact Or.inr (Prod.ext rfl hr.symm)

/-- Canonical `orderDvdLanguage`-structure on any type with `<` and `∣`. -/
@[instance_reducible]
def orderDvdStructureOf (M : Type*) [LT M] [Dvd M] : orderDvdLanguage.Structure M where
  funMap f := f.elim
  RelMap {n} r zs := match n, r with | 2, .lt => zs 0 < zs 1 | 2, .dvd => zs 0 ∣ zs 1

/-- Canonical `orderDvdLanguage`-structure on `ℕ+`. -/
@[instance_reducible]
noncomputable def orderDvdStructurePNat : orderDvdLanguage.Structure ℕ+ := orderDvdStructureOf ℕ+

/-- Realizing `orderDvdRel.lt` in `orderDvdStructureOf M`. -/
lemma relMap_orderDvd_lt {M : Type*} [LT M] [Dvd M] (zs : Fin 2 → M) :
    @Structure.RelMap orderDvdLanguage M (orderDvdStructureOf M) 2 orderDvdRel.lt zs ↔
      zs 0 < zs 1 := Iff.rfl

/-- Realizing `orderDvdRel.dvd` in `orderDvdStructureOf M`. -/
lemma relMap_orderDvd_dvd {M : Type*} [LT M] [Dvd M] (zs : Fin 2 → M) :
    @Structure.RelMap orderDvdLanguage M (orderDvdStructureOf M) 2 orderDvdRel.dvd zs ↔
      zs 0 ∣ zs 1 := Iff.rfl

/-- Atomic strict-order formula `t₁ < t₂` in `orderDvdLanguage`. -/
def orderDvdLt {α : Type*} {k : ℕ} (t₁ t₂ : orderDvdLanguage.Term (α ⊕ Fin k)) :
    orderDvdLanguage.BoundedFormula α k :=
  Relations.boundedFormula (orderDvdRel.lt : orderDvdLanguage.Relations 2) ![t₁, t₂]

/-- Atomic divisibility formula `t₁ ∣ t₂` in `orderDvdLanguage`. -/
def orderDvdDvd {α : Type*} {k : ℕ} (t₁ t₂ : orderDvdLanguage.Term (α ⊕ Fin k)) :
    orderDvdLanguage.BoundedFormula α k :=
  Relations.boundedFormula (orderDvdRel.dvd : orderDvdLanguage.Relations 2) ![t₁, t₂]

/-- Realization of `orderDvdLt t₁ t₂`. -/
lemma realize_orderDvdLt {M α : Type*} [LT M] [Dvd M] {k : ℕ} (v : α → M) (xs : Fin k → M)
    (t₁ t₂ : orderDvdLanguage.Term (α ⊕ Fin k)) :
    @BoundedFormula.Realize orderDvdLanguage M (orderDvdStructureOf M) α k
        (orderDvdLt t₁ t₂) v xs ↔
      @Term.realize orderDvdLanguage M (orderDvdStructureOf M) (α ⊕ Fin k) (Sum.elim v xs) t₁ <
        @Term.realize orderDvdLanguage M (orderDvdStructureOf M)
          (α ⊕ Fin k) (Sum.elim v xs) t₂ :=
  Iff.rfl

/-- Realization of `orderDvdDvd t₁ t₂`. -/
lemma realize_orderDvdDvd {M α : Type*} [LT M] [Dvd M] {k : ℕ} (v : α → M) (xs : Fin k → M)
    (t₁ t₂ : orderDvdLanguage.Term (α ⊕ Fin k)) :
    @BoundedFormula.Realize orderDvdLanguage M (orderDvdStructureOf M) α k
        (orderDvdDvd t₁ t₂) v xs ↔
      @Term.realize orderDvdLanguage M (orderDvdStructureOf M) (α ⊕ Fin k) (Sum.elim v xs) t₁ ∣
        @Term.realize orderDvdLanguage M (orderDvdStructureOf M)
          (α ⊕ Fin k) (Sum.elim v xs) t₂ :=
  Iff.rfl

/-! ### 3. Intermediate Languages `(ℕ+, *, S)`, `(ℕ+, *, <)`, and `(ℕ+, S, ∣)` -/

/-- Function symbols `S` (unary successor) and `*` (binary multiplication). -/
inductive mulSuccFunc : ℕ → Type
  /-- Unary successor `S(x) = x + 1`. -/
  | succ : mulSuccFunc 1
  /-- Binary multiplication `*`. -/
  | mul : mulSuccFunc 2
  deriving DecidableEq

/-- First-order language of multiplication and successor `(ℕ+, *, S)`. -/
def mulSuccLanguage : Language.{0, 0} :=
  { Functions := mulSuccFunc, Relations := fun _ ↦ Empty }

/-- Canonical `mulSuccLanguage`-structure on `ℕ+` (`S(x) = x + 1` and `*`). -/
@[instance_reducible]
def mulSuccStructurePNat : mulSuccLanguage.Structure ℕ+ where
  funMap {n} f zs := match n, f with | 1, .succ => zs 0 + 1 | 2, .mul => zs 0 * zs 1
  RelMap r := r.elim

/-- Evaluating `mulSuccFunc.succ` in `mulSuccStructurePNat`. -/
@[simp, grind =]
lemma funMap_mulSucc_succ (zs : Fin 1 → ℕ+) :
    @Structure.funMap mulSuccLanguage ℕ+ mulSuccStructurePNat 1 mulSuccFunc.succ zs = zs 0 + 1 :=
  rfl

/-- Evaluating `mulSuccFunc.mul` in `mulSuccStructurePNat`. -/
@[simp, grind =]
lemma funMap_mulSucc_mul (zs : Fin 2 → ℕ+) :
    @Structure.funMap mulSuccLanguage ℕ+ mulSuccStructurePNat 2 mulSuccFunc.mul zs = zs 0 * zs 1 :=
  rfl

/-- Function symbol `*` (binary multiplication) for `(ℕ+, *, <)`. -/
inductive mulLtFunc : ℕ → Type
  /-- Binary multiplication `*`. -/
  | mul : mulLtFunc 2
  deriving DecidableEq

/-- Binary strict-order relation `<`. -/
inductive strictOrderRel : ℕ → Type
  /-- Binary strict order `<`. -/
  | lt : strictOrderRel 2
  deriving DecidableEq

/-- First-order language of multiplication and strict order `(ℕ+, *, <)`. -/
def mulLtLanguage : Language.{0, 0} :=
  { Functions := mulLtFunc, Relations := strictOrderRel }

/-- Canonical `mulLtLanguage`-structure on `ℕ+`. -/
@[instance_reducible]
def mulLtStructurePNat : mulLtLanguage.Structure ℕ+ where
  funMap {n} f zs := match n, f with | 2, .mul => zs 0 * zs 1
  RelMap {n} r zs := match n, r with | 2, .lt => zs 0 < zs 1

/-- Evaluating `mulLtFunc.mul` in `mulLtStructurePNat`. -/
@[simp, grind =]
lemma funMap_mulLt_mul (zs : Fin 2 → ℕ+) :
    @Structure.funMap mulLtLanguage ℕ+ mulLtStructurePNat 2 mulLtFunc.mul zs = zs 0 * zs 1 := rfl

/-- Evaluating `strictOrderRel.lt` in `mulLtStructurePNat`. -/
@[simp, grind =]
lemma relMap_mulLt_lt (zs : Fin 2 → ℕ+) :
    @Structure.RelMap mulLtLanguage ℕ+ mulLtStructurePNat 2 strictOrderRel.lt zs ↔
      zs 0 < zs 1 := Iff.rfl

/-- Unary successor symbol `S` for `(ℕ+, S, ∣)`. -/
inductive succFunc : ℕ → Type
  /-- Unary successor `S(x) = x + 1`. -/
  | succ : succFunc 1
  deriving DecidableEq

/-- Binary divisibility relation `∣` for `(ℕ+, S, ∣)`. -/
inductive dvdRel : ℕ → Type
  /-- Binary divisibility `∣`. -/
  | dvd : dvdRel 2
  deriving DecidableEq

/-- First-order language of successor and divisibility `(ℕ+, S, ∣)`. -/
def succDvdLanguage : Language.{0, 0} :=
  { Functions := succFunc, Relations := dvdRel }

/-- Canonical `succDvdLanguage`-structure on `ℕ+`. -/
@[instance_reducible]
def succDvdStructurePNat : succDvdLanguage.Structure ℕ+ where
  funMap {n} f zs := match n, f with | 1, .succ => zs 0 + 1
  RelMap {n} r zs := match n, r with | 2, .dvd => zs 0 ∣ zs 1

/-- Evaluating `succFunc.succ` in `succDvdStructurePNat`. -/
@[simp, grind =]
lemma funMap_succDvd_succ (zs : Fin 1 → ℕ+) :
    @Structure.funMap succDvdLanguage ℕ+ succDvdStructurePNat 1 succFunc.succ zs = zs 0 + 1 := rfl

/-- Evaluating `dvdRel.dvd` in `succDvdStructurePNat`. -/
@[simp, grind =]
lemma relMap_succDvd_dvd (zs : Fin 2 → ℕ+) :
    @Structure.RelMap succDvdLanguage ℕ+ succDvdStructurePNat 2 dvdRel.dvd zs ↔ zs 0 ∣ zs 1 :=
  Iff.rfl

end Papers.arxiv_2506_03204
