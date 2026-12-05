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

public import PaperLib.ModelTheory.UniversalAlgebra.Quasivariety
public import Papers.arxiv_2504_19877.Defs
public import Papers.arxiv_2504_19877.EquationalOrder

import Mathlib.CategoryTheory.Equivalence
import TauCeti.ModelTheory.Term.Substitution

/-!
# Relative Closure Terms, Equationalized Anti-Symmetry, and Implicative Varieties

This module formalizes the relative closure term calculus, balancedness of the nine closure
identities, equationalization of anti-symmetry and its upgrade to the Cornish condition J, the
syntactic `(⇨, 1)` bridge for monotone-exchange commutative algebras, and the Birkhoff and
categorical variety theorems from Section 1 of David Forsman, *"Semi-abelian by Design: Johnstone
Algebras Unifying Implication and Division"* (`arXiv:2504.19877v1`).

## Main declarations

- `FirstOrder.Language.closureEqRefl`..`FirstOrder.Language.closureEqWeakStability`,
  `FirstOrder.Language.IsPreorderTerm`, `FirstOrder.Language.IsOrderTerm`,
  `FirstOrder.Language.IsRelativeClosureTerm`, `FirstOrder.Language.IsWeakRelativeClosureTerm`,
  `FirstOrder.Language.IsRelativeClosureTerm.isWeakRelativeClosureTerm`,
  `FirstOrder.Language.IsOrderTerm.isEquationalOrder`: closure equations and term predicates.
- `FirstOrder.Language.isBalanced_closureEquations_of_mem_varFinset`: balancedness of (1)–(9).
- `FirstOrder.Language.antisymm_iff_satisfiesEquation_binV_absorb`,
  `FirstOrder.Language.isPAntisymmetric_iff_ded_closureEqAntisymm`,
  `FirstOrder.Language.satisfiesEquation_cornish_of_binV_absorb`,
  `MCAlgebra.impV_eq_impClosure_impV`, `HBCKAlgebra.impV_comm`,
  `GroupAsImp.impV_eq_impClosure_impV_and_not_cornish`: equationalization of anti-symmetry, Cornish
  condition J, algebraic specializations, and separation witness on `GroupAsImp (Multiplicative ℤ)`.
- `FirstOrder.Language.ImpOneFunc`, `FirstOrder.Language.impOneLanguage`,
  `FirstOrder.Language.impOneStructureOfOps`, `FirstOrder.Language.impOneStructureEquiv`,
  `FirstOrder.Language.impClosureTerm`, `FirstOrder.Language.mcPreTheory`,
  `FirstOrder.Language.isPreorderTerm_impClosureTerm`,
  `FirstOrder.Language.isRelativeClosureTerm_impClosureTerm`: syntactic `(⇨, 1)` language.
- `FirstOrder.Language.mcVariety`..`FirstOrder.Language.hctVariety`,
  `FirstOrder.Language.hbckCornishVariety`, `FirstOrder.Language.hbckVariety_models_iff_cornish`,
  `FirstOrder.Language.isEquationalVariety_mcClass`..`isEquationalVariety_hctClass`,
  `ImpOneHom`, `MCAlgCat`..`HBCKAlgCat`, `MCAlgCat.equivModelCat`..`HBCKAlgCat.equivModelCat`:
  model-theoretic, Birkhoff, and categorical variety characterizations.

## Source correspondence

- Source preprint: `main.tex` (`arXiv:2504.19877v1`), Section 1,
  lines 167 and 365–478.
- Definition 1.11 (`\label{def: closure term}`, lines 365–381): `closureEqRefl`..
  `closureEqWeakStability`, `IsPreorderTerm`, `IsOrderTerm`, `IsRelativeClosureTerm`,
  `IsWeakRelativeClosureTerm`, `IsRelativeClosureTerm.isWeakRelativeClosureTerm`,
  `IsOrderTerm.isEquationalOrder`.
- Remark 1.12 (`\label{Rem: Antisymmetry upgrade}`, lines 382–384):
  `isBalanced_closureEquations_of_mem_varFinset`.
- Theorem 1.13 (`\label{thm: MC-algebras have relative closure term}`, lines 387–427):
  `impOneLanguage`, `impClosureTerm`, `mcPreTheory`, `isPreorderTerm_impClosureTerm`,
  `isRelativeClosureTerm_impClosureTerm`.
- Theorem 1.14 (`\label{thm: Anti-symmetry equationalized}`, lines 429–467):
  `antisymm_iff_satisfiesEquation_binV_absorb`, `isPAntisymmetric_iff_ded_closureEqAntisymm`,
  `satisfiesEquation_cornish_of_binV_absorb`, `MCAlgebra.impV_eq_impClosure_impV`,
  `HBCKAlgebra.impV_comm`, `GroupAsImp.impV_eq_impClosure_impV_and_not_cornish`.
- Corollary 1.15 (`\label{Algebras forming varieties}`, lines 469–477) & Definition 1.2 (line 167):
  `mcVariety`..`hctVariety`, `mcVariety_models_iff`..`hctVariety_models_iff`,
  `hbckVariety_models_iff_cornish`, `isEquationalVariety_mcClass`..`isEquationalVariety_hctClass`,
  `ImpOneHom`, `MCAlgCat`..`HBCKAlgCat`, `MCAlgCat.equivModelCat`..`HBCKAlgCat.equivModelCat`.

## Formalization Notes

None.
-/

@[expose] public section

universe u v w

open CategoryTheory FirstOrder

namespace FirstOrder.Language

/-! ### 1. Pre-Order, Order, Relative Closure, and Weak Relative Closure Terms -/

section ClosureTerms
variable {L : Language.{u, v}}

/-- Apply a binary term `t : L.Term (Fin 2)` to two terms `a, b : L.Term α`. -/
def Term.binApp {α : Type*} (t : L.Term (Fin 2)) (a b : L.Term α) : L.Term α := t.subst ![a, b]
/-- Definitional equality for `Term.binApp`. -/
theorem Term.binApp_def {α : Type*} (t : L.Term (Fin 2)) (a b : L.Term α) :
    t.binApp a b = t.subst ![a, b] := rfl
/-- Realizing `t.binApp a b` evaluates `t` at `![a.realize v, b.realize v]`. -/
@[simp, grind =] theorem Term.realize_binApp {α : Type*} {M : Type w} [L.Structure M]
    (t : L.Term (Fin 2)) (a b : L.Term α) (v : α → M) :
    (t.binApp a b).realize v = t.realize ![a.realize v, b.realize v] := by
  rw [Term.binApp_def, Term.realize_subst]; congr 1; funext k; fin_cases k <;> rfl
/-- Substituting `σ` into `t.binApp a b` pushes `σ` into `a` and `b`. -/
@[simp] theorem Term.binApp_subst {α β : Type*} (t : L.Term (Fin 2)) (a b : L.Term α)
    (σ : α → L.Term β) : (t.binApp a b).subst σ = t.binApp (a.subst σ) (b.subst σ) := by
  rw [Term.binApp_def, Term.binApp_def, Term.subst_subst]; congr 1; funext k; fin_cases k <;> rfl

private theorem varFinset_binApp {α : Type*} [DecidableEq α] (t : L.Term (Fin 2))
    (h0 : (0 : Fin 2) ∈ t.varFinset) (h1 : (1 : Fin 2) ∈ t.varFinset) (a b : L.Term α) :
    (t.binApp a b).varFinset = a.varFinset ∪ b.varFinset := by
  have ht : t.varFinset = ({0, 1} : Finset (Fin 2)) := by ext k; fin_cases k <;> simp [h0, h1]
  rw [Term.binApp_def, Term.varFinset_subst, ht]; ext v; simp

/-- Equation (1), `t`-reflexivity (idempotency): `x ≈ t(x, x)`. -/
def closureEqRefl (t : L.Term (Fin 2)) : L.Equation ℕ :=
  (Term.var 0, t.binApp (Term.var 0) (Term.var 0))
/-- Definitional equality for `closureEqRefl`. -/
theorem closureEqRefl_def (t : L.Term (Fin 2)) :
    closureEqRefl t = (Term.var 0, t.binApp (Term.var 0) (Term.var 0)) := rfl
/-- Equation (2), `t`-transitivity: `t(x, t(t(x, y), z)) ≈ t(t(x, y), z)`. -/
def closureEqTrans (t : L.Term (Fin 2)) : L.Equation ℕ :=
  let xbb := t.binApp (t.binApp (Term.var 0) (Term.var 1)) (Term.var 2)
  (t.binApp (Term.var 0) xbb, xbb)
/-- Definitional equality for `closureEqTrans`. -/
theorem closureEqTrans_def (t : L.Term (Fin 2)) :
    closureEqTrans t =
      let xbb := t.binApp (t.binApp (Term.var 0) (Term.var 1)) (Term.var 2)
      (t.binApp (Term.var 0) xbb, xbb) := rfl
/-- Equation (3), `t`-anti-symmetry: `t(x̄, x) ≈ t(t(x̄, x), y)`. -/
def closureEqAntisymm (t : L.Term (Fin 2)) : L.Equation ℕ :=
  let X := t.binApp (t.binApp (Term.var 0) (Term.var 1)) (Term.var 0)
  (X, t.binApp X (Term.var 1))
/-- Definitional equality for `closureEqAntisymm`. -/
theorem closureEqAntisymm_def (t : L.Term (Fin 2)) :
    closureEqAntisymm t =
      let X := t.binApp (t.binApp (Term.var 0) (Term.var 1)) (Term.var 0)
      (X, t.binApp X (Term.var 1)) := rfl
/-- Equation (4), left-absorption: `t(x, x̄) ≈ x̄`. -/
def closureEqLeftAbsorb (t : L.Term (Fin 2)) : L.Equation ℕ :=
  let xb := t.binApp (Term.var 0) (Term.var 1)
  (t.binApp (Term.var 0) xb, xb)
/-- Definitional equality for `closureEqLeftAbsorb`. -/
theorem closureEqLeftAbsorb_def (t : L.Term (Fin 2)) :
    closureEqLeftAbsorb t =
      let xb := t.binApp (Term.var 0) (Term.var 1)
      (t.binApp (Term.var 0) xb, xb) := rfl
/-- Equation (5), right-absorption: `t(t(x̄, y), x̄) ≈ x̄` (`x̄ y ≤_t x̄`). -/
def closureEqRightAbsorb (t : L.Term (Fin 2)) : L.Equation ℕ :=
  let xb := t.binApp (Term.var 0) (Term.var 1)
  (t.binApp (t.binApp xb (Term.var 1)) xb, xb)
/-- Definitional equality for `closureEqRightAbsorb`. -/
theorem closureEqRightAbsorb_def (t : L.Term (Fin 2)) :
    closureEqRightAbsorb t =
      let xb := t.binApp (Term.var 0) (Term.var 1)
      (t.binApp (t.binApp xb (Term.var 1)) xb, xb) := rfl
/-- Equation (6), left-monotonicity: `t(t(x, z), t(x̄, z)) ≈ t(x̄, z)` (`xz ≤_t x̄z`). -/
def closureEqLeftMono (t : L.Term (Fin 2)) : L.Equation ℕ :=
  let xbb := t.binApp (t.binApp (Term.var 0) (Term.var 1)) (Term.var 2)
  (t.binApp (t.binApp (Term.var 0) (Term.var 2)) xbb, xbb)
/-- Definitional equality for `closureEqLeftMono`. -/
theorem closureEqLeftMono_def (t : L.Term (Fin 2)) :
    closureEqLeftMono t =
      let xbb := t.binApp (t.binApp (Term.var 0) (Term.var 1)) (Term.var 2)
      (t.binApp (t.binApp (Term.var 0) (Term.var 2)) xbb, xbb) := rfl
/-- Equation (7), flattening: `t(x̄, t(x, z)) ≈ t(x̄, z)`. -/
def closureEqFlatten (t : L.Term (Fin 2)) : L.Equation ℕ :=
  let xb := t.binApp (Term.var 0) (Term.var 1)
  (t.binApp xb (t.binApp (Term.var 0) (Term.var 2)), t.binApp xb (Term.var 2))
/-- Definitional equality for `closureEqFlatten`. -/
theorem closureEqFlatten_def (t : L.Term (Fin 2)) :
    closureEqFlatten t =
      let xb := t.binApp (Term.var 0) (Term.var 1)
      (t.binApp xb (t.binApp (Term.var 0) (Term.var 2)), t.binApp xb (Term.var 2)) := rfl
/-- Equation (8), closure stability: `t(t(t(x̿, x̄), x), t(x̿, x)) ≈ t(x̿, x)`. -/
def closureEqStability (t : L.Term (Fin 2)) : L.Equation ℕ :=
  let xb := t.binApp (Term.var 0) (Term.var 1); let xbb := t.binApp xb (Term.var 2)
  (t.binApp (t.binApp (t.binApp xbb xb) (Term.var 0)) (t.binApp xbb (Term.var 0)),
   t.binApp xbb (Term.var 0))
/-- Definitional equality for `closureEqStability`. -/
theorem closureEqStability_def (t : L.Term (Fin 2)) :
    closureEqStability t =
      let xb := t.binApp (Term.var 0) (Term.var 1); let xbb := t.binApp xb (Term.var 2)
      (t.binApp (t.binApp (t.binApp xbb xb) (Term.var 0)) (t.binApp xbb (Term.var 0)),
       t.binApp xbb (Term.var 0)) := rfl
/-- Equation (9), weak closure stability: `t(t(t(X, x̄), x), t(X, x)) ≈ t(X, x)`. -/
def closureEqWeakStability (t : L.Term (Fin 2)) : L.Equation ℕ :=
  let xb := t.binApp (Term.var 0) (Term.var 1); let X := t.binApp xb (Term.var 0)
  (t.binApp (t.binApp (t.binApp X xb) (Term.var 0)) (t.binApp X (Term.var 0)),
   t.binApp X (Term.var 0))
/-- Definitional equality for `closureEqWeakStability`. -/
theorem closureEqWeakStability_def (t : L.Term (Fin 2)) :
    closureEqWeakStability t =
      let xb := t.binApp (Term.var 0) (Term.var 1); let X := t.binApp xb (Term.var 0)
      (t.binApp (t.binApp (t.binApp X xb) (Term.var 0)) (t.binApp X (Term.var 0)),
       t.binApp X (Term.var 0)) := rfl

/-- A binary term `t` is a *pre-order term* in `T` when `T` proves (1) and (2). -/
def IsPreorderTerm (T : Set (L.Equation ℕ)) (t : L.Term (Fin 2)) : Prop :=
  Ded T (closureEqRefl t).1 (closureEqRefl t).2 ∧ Ded T (closureEqTrans t).1 (closureEqTrans t).2
/-- Unfolding lemma for `IsPreorderTerm`. -/
@[grind =] theorem isPreorderTerm_iff {T : Set (L.Equation ℕ)} {t : L.Term (Fin 2)} :
    IsPreorderTerm T t ↔
      Ded T (closureEqRefl t).1 (closureEqRefl t).2 ∧
        Ded T (closureEqTrans t).1 (closureEqTrans t).2 := Iff.rfl

/-- A binary term `t` is an *order term* in `T` when it is a pre-order term and `T` proves (3). -/
def IsOrderTerm (T : Set (L.Equation ℕ)) (t : L.Term (Fin 2)) : Prop :=
  IsPreorderTerm T t ∧ Ded T (closureEqAntisymm t).1 (closureEqAntisymm t).2
/-- Unfolding lemma for `IsOrderTerm`. -/
@[grind =] theorem isOrderTerm_iff {T : Set (L.Equation ℕ)} {t : L.Term (Fin 2)} :
    IsOrderTerm T t ↔
      IsPreorderTerm T t ∧ Ded T (closureEqAntisymm t).1 (closureEqAntisymm t).2 := Iff.rfl

/-- A binary term `t` is a *relative closure term* in `T` when `T` proves (4)–(8). -/
def IsRelativeClosureTerm (T : Set (L.Equation ℕ)) (t : L.Term (Fin 2)) : Prop :=
  Ded T (closureEqLeftAbsorb t).1 (closureEqLeftAbsorb t).2 ∧
    Ded T (closureEqRightAbsorb t).1 (closureEqRightAbsorb t).2 ∧
    Ded T (closureEqLeftMono t).1 (closureEqLeftMono t).2 ∧
    Ded T (closureEqFlatten t).1 (closureEqFlatten t).2 ∧
    Ded T (closureEqStability t).1 (closureEqStability t).2
/-- Unfolding lemma for `IsRelativeClosureTerm`. -/
@[grind =] theorem isRelativeClosureTerm_iff {T : Set (L.Equation ℕ)} {t : L.Term (Fin 2)} :
    IsRelativeClosureTerm T t ↔
      Ded T (closureEqLeftAbsorb t).1 (closureEqLeftAbsorb t).2 ∧
        Ded T (closureEqRightAbsorb t).1 (closureEqRightAbsorb t).2 ∧
        Ded T (closureEqLeftMono t).1 (closureEqLeftMono t).2 ∧
        Ded T (closureEqFlatten t).1 (closureEqFlatten t).2 ∧
        Ded T (closureEqStability t).1 (closureEqStability t).2 := Iff.rfl

/-- A binary term `t` is a *weak relative closure term* in `T` when `T` proves (5), (7), (9). -/
def IsWeakRelativeClosureTerm (T : Set (L.Equation ℕ)) (t : L.Term (Fin 2)) : Prop :=
  Ded T (closureEqRightAbsorb t).1 (closureEqRightAbsorb t).2 ∧
    Ded T (closureEqFlatten t).1 (closureEqFlatten t).2 ∧
    Ded T (closureEqWeakStability t).1 (closureEqWeakStability t).2
/-- Unfolding lemma for `IsWeakRelativeClosureTerm`. -/
@[grind =] theorem isWeakRelativeClosureTerm_iff {T : Set (L.Equation ℕ)} {t : L.Term (Fin 2)} :
    IsWeakRelativeClosureTerm T t ↔
      Ded T (closureEqRightAbsorb t).1 (closureEqRightAbsorb t).2 ∧
        Ded T (closureEqFlatten t).1 (closureEqFlatten t).2 ∧
        Ded T (closureEqWeakStability t).1 (closureEqWeakStability t).2 := Iff.rfl

/-- Every relative closure term is a weak relative closure term (`x₂ ↦ x₀` in (8) gives (9)). -/
theorem IsRelativeClosureTerm.isWeakRelativeClosureTerm {T : Set (L.Equation ℕ)}
    {t : L.Term (Fin 2)} (h : IsRelativeClosureTerm T t) : IsWeakRelativeClosureTerm T t := by
  refine ⟨h.2.1, h.2.2.2.1, ?_⟩
  let σ : ℕ → L.Term ℕ := fun n ↦ if n = 2 then Term.var 0 else Term.var n
  simpa only [closureEqStability_def, closureEqWeakStability_def, Term.binApp_subst, Term.subst,
    σ, show (0 : ℕ) ≠ 2 by omega, show (1 : ℕ) ≠ 2 by omega, ↓reduceIte] using
    h.2.2.2.2.subst_single σ

private def tripleVal {M : Type w} (x y z : M) : ℕ → M
  | 0 => x | 1 => y | _ + 2 => z

/-- Every order term `t` in `T` defines an equational `T`-order `t(x, y) ≈ y`. -/
theorem IsOrderTerm.isEquationalOrder {T : Set (L.Equation ℕ)} {t : L.Term (Fin 2)}
    (h : IsOrderTerm T t) : IsEquationalOrder T (Equation.ofBinTerm t) := by
  rw [isEquationalOrder_iff, isPReflexive_iff_forall_modelsTheory,
    isPAntisymmetric_iff_forall_modelsTheory, isPTransitive_iff_forall_modelsTheory]
  refine ⟨fun M _ hM x ↦ ?_, fun M _ hM x y hxy hyx ↦ ?_, fun M _ hM x y z hxy hyz ↦ ?_⟩
  · simpa only [closureEqRefl_def, Equation.ofBinTerm_fst, Equation.ofBinTerm_snd,
      Term.realize_binApp, Term.realize_var, Matrix.cons_val_one, Matrix.cons_val_zero] using
      (satisfiesEquation_iff.mp (Ded.sound hM h.1.1) (fun _ ↦ x)).symm
  · simp only [Equation.ofBinTerm_fst, Equation.ofBinTerm_snd, Term.realize_var,
      Matrix.cons_val_one, Matrix.cons_val_zero] at hxy hyx
    simpa only [closureEqAntisymm_def, Term.realize_binApp, Term.realize_var, tripleVal,
      hxy, hyx] using satisfiesEquation_iff.mp (Ded.sound hM h.2) (tripleVal x y x)
  · simp only [Equation.ofBinTerm_fst, Equation.ofBinTerm_snd, Term.realize_var,
      Matrix.cons_val_one, Matrix.cons_val_zero] at hxy hyz ⊢
    simpa only [closureEqTrans_def, Term.realize_binApp, Term.realize_var, tripleVal,
      hxy, hyz] using satisfiesEquation_iff.mp (Ded.sound hM h.1.2) (tripleVal x y z)

/-! ### 2. Balancedness of the Nine Closure Equations -/

/-- If a binary term `t(x, y)` contains both variables `0` and `1`, then all nine equations
`closureEqRefl t` through `closureEqWeakStability t` are balanced. -/
theorem isBalanced_closureEquations_of_mem_varFinset {t : L.Term (Fin 2)}
    (h0 : (0 : Fin 2) ∈ t.varFinset) (h1 : (1 : Fin 2) ∈ t.varFinset) :
    Equation.IsBalanced (closureEqRefl t) ∧ Equation.IsBalanced (closureEqTrans t) ∧
    Equation.IsBalanced (closureEqAntisymm t) ∧ Equation.IsBalanced (closureEqLeftAbsorb t) ∧
    Equation.IsBalanced (closureEqRightAbsorb t) ∧ Equation.IsBalanced (closureEqLeftMono t) ∧
    Equation.IsBalanced (closureEqFlatten t) ∧ Equation.IsBalanced (closureEqStability t) ∧
    Equation.IsBalanced (closureEqWeakStability t) := by
  have hb := fun (a b : L.Term ℕ) ↦ varFinset_binApp t h0 h1 a b
  have hEq : ∀ a b : L.Term ℕ, a.varFinset = b.varFinset → Equation.IsBalanced (a, b) :=
    fun _ _ h ↦ h
  exact ⟨hEq _ _ (by simp [hb]), hEq _ _ (by simp only [hb, Term.varFinset]; ext n; simp),
    hEq _ _ (by simp only [hb, Term.varFinset]; ext n; simp),
    hEq _ _ (by simp only [hb, Term.varFinset]; ext n; simp),
    hEq _ _ (by simp only [hb, Term.varFinset]; ext n; simp),
    hEq _ _ (by simp only [hb, Term.varFinset]; ext n; simp),
    hEq _ _ (by simp only [hb, Term.varFinset]; ext n; simp),
    hEq _ _ (by simp only [hb, Term.varFinset]; ext n; simp),
    hEq _ _ (by simp only [hb, Term.varFinset]; ext n; simp)⟩

/-! ### 3. Equationalization of Anti-Symmetry and Cornish Condition J -/

section AntisymmetryEquationalized

private theorem satisfiesEquation_fin2_iff {M : Type w} [L.Structure M]
    (s₁ s₂ : L.Term (Fin 2)) :
    SatisfiesEquation M s₁ s₂ ↔ ∀ x y : M, s₁.realize ![x, y] = s₂.realize ![x, y] :=
  ⟨fun h x y ↦ satisfiesEquation_iff.mp h ![x, y],
   fun h ↦ satisfiesEquation_iff.mpr fun v ↦ by
     rw [show v = ![v 0, v 1] by funext k; fin_cases k <;> rfl]; exact h (v 0) (v 1)⟩

private theorem eval_weakClosure {T : Set (L.Equation ℕ)} {t : L.Term (Fin 2)}
    (hw : IsWeakRelativeClosureTerm T t) {M : Type w} [L.Structure M] (hM : ModelsTheory T M)
    (op : M → M → M) (hop : op = fun a b ↦ t.realize ![a, b]) :
    (∀ x y : M, op (op (op x y) y) (op x y) = op x y) ∧
    (∀ x y z : M, op (op x y) (op x z) = op (op x y) z) ∧
    (∀ x y : M,
      op (op (op (op (op x y) x) (op x y)) x) (op (op (op x y) x) x) = op (op (op x y) x) x) := by
  subst hop
  exact ⟨fun x y ↦ by simpa only [closureEqRightAbsorb_def, Term.realize_binApp, Term.realize_var,
      tripleVal] using satisfiesEquation_iff.mp (Ded.sound hM hw.1) (tripleVal x y x),
    fun x y z ↦ by simpa only [closureEqFlatten_def, Term.realize_binApp, Term.realize_var,
      tripleVal] using satisfiesEquation_iff.mp (Ded.sound hM hw.2.1) (tripleVal x y z),
    fun x y ↦ by simpa only [closureEqWeakStability_def, Term.realize_binApp, Term.realize_var,
      tripleVal] using satisfiesEquation_iff.mp (Ded.sound hM hw.2.2) (tripleVal x y x)⟩

private theorem rightAbsorb_eq_of_weakClosure_antisymm {M : Type w} (op : M → M → M)
    (hRA : ∀ x y : M, op (op (op x y) y) (op x y) = op x y)
    (hFlat : ∀ x y z : M, op (op x y) (op x z) = op (op x y) z)
    (hAnti : ∀ x y : M, op x y = y → op y x = x → x = y) (x y : M) :
    op (op x y) y = op x y := by
  set xb := op x y
  have h1 : op (op xb xb) xb = xb := by rw [show op xb xb = op xb y from hFlat x y y, hRA x y]
  have h2 : op xb (op xb xb) = op xb xb := by
    calc op xb (op xb xb) = op (op (op xb xb) xb) (op xb xb) := by rw [h1]
      _ = op xb xb := hRA xb xb
  exact ((hAnti xb (op xb xb) h2 h1).trans (hFlat x y y)).symm

private theorem binV_absorb_of_weakClosure_antisymm {M : Type w} (op : M → M → M)
    (hRA : ∀ x y : M, op (op (op x y) y) (op x y) = op x y)
    (hFlat : ∀ x y z : M, op (op x y) (op x z) = op (op x y) z)
    (hWStab : ∀ x y : M,
      op (op (op (op (op x y) x) (op x y)) x) (op (op (op x y) x) x) = op (op (op x y) x) x)
    (hAnti : ∀ x y : M, op x y = y → op y x = x → x = y) (x y : M) :
    op (op x y) x = op (op (op x y) x) y := by
  have hRA_eq := rightAbsorb_eq_of_weakClosure_antisymm op hRA hFlat hAnti
  set xb := op x y; set X := op xb x
  have hXx : op X x = X := hRA_eq xb x
  have hWStab_eq : op (op X xb) x = X := by
    have hle : op (op (op X xb) x) X = X := by simpa only [X, xb, hXx] using hWStab x y
    calc op (op X xb) x = op (op X xb) (op X x) := (hFlat X xb x).symm
      _ = op (op (op X xb) (op X x)) (op X x) := (hRA_eq (op X xb) (op X x)).symm
      _ = op (op (op X xb) x) X := by rw [hFlat X xb x, hXx]
      _ = X := hle
  have hXleXy : op X (op X y) = op X y := by
    calc op X (op X y) = op (op X x) (op X y) := by rw [hXx]
      _ = op X y := by rw [hFlat X x y, hXx]
  have hXxb : op X xb = op X y := by
    calc op X xb = op (op xb x) (op xb y) := by rw [hRA_eq x y]
      _ = op X y := hFlat xb x y
  have hXyleX : op (op X y) X = X := by
    calc op (op X y) X = op (op X y) (op X x) := by rw [hXx]
      _ = op (op X xb) x := by rw [hFlat X y x, hXxb]
      _ = X := hWStab_eq
  exact hAnti X (op X y) hXleXy hXyleX

private theorem realize_binV_absorb_eq {M : Type w} [L.Structure M] (t : L.Term (Fin 2))
    (x y : M) :
    (t.subst ![Term.binV t, Term.var 1]).realize ![x, y] =
      t.realize ![t.realize ![t.realize ![x, y], x], y] := by
  rw [Term.realize_subst]; congr 1; funext k; fin_cases k
  · exact Term.realize_binV t x y
  · rfl

/-- Equationalization of anti-symmetry: for any algebraic theory `T` with a weak relative closure
term `t(x, y)` and any `T`-algebra `M`, the relation `t(x, y) = y` is anti-symmetric in `M` if and
only if `M` satisfies `v(x, y) ≈ t(v(x, y), y)`. -/
theorem antisymm_iff_satisfiesEquation_binV_absorb {T : Set (L.Equation ℕ)} {t : L.Term (Fin 2)}
    (hw : IsWeakRelativeClosureTerm T t) {M : Type w} [L.Structure M] (hM : ModelsTheory T M) :
    (∀ x y : M, t.realize ![x, y] = y → t.realize ![y, x] = x → x = y) ↔
      SatisfiesEquation M (Term.binV t) (t.subst ![Term.binV t, Term.var 1]) := by
  rw [satisfiesEquation_fin2_iff]
  refine ⟨fun hAnti x y ↦ ?_, fun hEq x y hxy hyx ↦ ?_⟩
  · obtain ⟨hRA, hFlat, hWStab⟩ := eval_weakClosure hw hM (fun a b ↦ t.realize ![a, b]) rfl
    rw [Term.realize_binV, realize_binV_absorb_eq]
    exact binV_absorb_of_weakClosure_antisymm _ hRA hFlat hWStab hAnti x y
  · have h := hEq x y
    rw [Term.realize_binV, realize_binV_absorb_eq, hxy, hyx, hxy] at h; exact h

/-- Syntactic equationalization of anti-symmetry: when `t` is a weak relative closure term in `T`,
anti-symmetry of `t(x, y) ≈ y` is equivalent to deducibility of `closureEqAntisymm t` from `T`. -/
theorem isPAntisymmetric_iff_ded_closureEqAntisymm {T : Set (L.Equation ℕ)} {t : L.Term (Fin 2)}
    (hw : IsWeakRelativeClosureTerm T t) :
    IsPAntisymmetric T (Equation.ofBinTerm t) ↔
      Ded T (closureEqAntisymm t).1 (closureEqAntisymm t).2 := by
  rw [isPAntisymmetric_iff_forall_modelsTheory, ded_iff_semConsequence, semConsequence_iff]
  refine forall_congr' fun M ↦ forall_congr' fun _ ↦ imp_congr_right fun hM ↦ ?_
  have h1 : (∀ x y : M, (Equation.ofBinTerm t).1.realize ![x, y] =
      (Equation.ofBinTerm t).2.realize ![x, y] →
      (Equation.ofBinTerm t).1.realize ![y, x] = (Equation.ofBinTerm t).2.realize ![y, x] →
      x = y) ↔ SatisfiesEquation M (Term.binV t) (t.subst ![Term.binV t, Term.var 1]) := by
    simpa only [Equation.ofBinTerm_fst, Equation.ofBinTerm_snd, Term.realize_var,
      Matrix.cons_val_one, Matrix.cons_val_zero] using
      antisymm_iff_satisfiesEquation_binV_absorb hw hM
  rw [h1, satisfiesEquation_fin2_iff, satisfiesEquation_iff]
  refine ⟨fun h v ↦ ?_, fun h x y ↦ ?_⟩
  · simpa only [closureEqAntisymm_def, Term.realize_binApp, Term.realize_var,
      Term.realize_binV, realize_binV_absorb_eq] using h (v 0) (v 1)
  · simpa only [closureEqAntisymm_def, Term.realize_binApp, Term.realize_var, tripleVal,
      Term.realize_binV, realize_binV_absorb_eq] using h (tripleVal x y x)

/-- Cornish condition J from equationalized anti-symmetry: for any `T`-algebra `M` where `t` is a
weak relative closure term in `T`, if `M` satisfies `v(x, y) ≈ t(v(x, y), y)` and
`t(y, t(x, y)) ≈ t(x, y)` (`y ≤_t xy`), then `M` satisfies `v(x, y) ≈ v(y, x)`. -/
theorem satisfiesEquation_cornish_of_binV_absorb {T : Set (L.Equation ℕ)} {t : L.Term (Fin 2)}
    (hw : IsWeakRelativeClosureTerm T t) {M : Type w} [L.Structure M] (hM : ModelsTheory T M)
    (hAbs : SatisfiesEquation M (Term.binV t) (t.subst ![Term.binV t, Term.var 1]))
    (hLe : SatisfiesEquation M (t.subst ![Term.var 1, t]) t) :
    SatisfiesEquation M (Term.binV t) ((Term.binV t).relabel ![1, 0]) := by
  let op : M → M → M := fun a b ↦ t.realize ![a, b]
  obtain ⟨hRA, hFlat, _⟩ := eval_weakClosure hw hM op rfl
  have hAnti := (antisymm_iff_satisfiesEquation_binV_absorb hw hM).mpr hAbs
  have hRA_eq := rightAbsorb_eq_of_weakClosure_antisymm op hRA hFlat hAnti
  have hYle : ∀ a b : M, op b (op a b) = op a b := fun a b ↦ by
    have h := (satisfiesEquation_fin2_iff _ _).mp hLe a b; rw [Term.realize_subst] at h
    rwa [show (fun k : Fin 2 ↦ (![Term.var 1, t] k).realize ![a, b]) = ![b, op a b] by
      funext k; fin_cases k <;> rfl] at h
  have hVabs : ∀ a b : M, op (op (op a b) a) b = op (op a b) a := fun a b ↦ by
    have h := (satisfiesEquation_fin2_iff _ _).mp hAbs a b
    rw [Term.realize_binV, realize_binV_absorb_eq] at h; exact h.symm
  have hProd : ∀ a b : M, op (op a b) (op b a) = op (op a b) a := fun a b ↦ by
    calc op (op a b) (op b a) = op (op b (op a b)) (op b a) := by rw [hYle a b]
      _ = op (op a b) a := by rw [hFlat b (op a b) a, hYle a b]
  have hXY : ∀ a b : M, op (op (op a b) a) (op (op b a) b) = op (op a b) a := fun a b ↦ by
    have hbaX : op (op b a) (op (op a b) a) = op (op a b) a := by
      calc op (op b a) (op (op a b) a) = op (op b a) (op (op a b) (op b a)) := by rw [hProd a b]
        _ = op (op a b) a := by rw [hYle (op a b) (op b a), hProd a b]
    have hXab : op (op (op a b) a) (op a b) = op (op a b) a := by
      calc op (op (op a b) a) (op a b) = op (op (op a b) a) (op (op a b) b) := by rw [hRA_eq a b]
        _ = op (op a b) a := by rw [hFlat (op a b) a b, hVabs a b]
    calc op (op (op a b) a) (op (op b a) b)
        = op (op (op b a) (op (op a b) a)) (op (op b a) (op a b)) := by rw [hProd b a, hbaX]
      _ = op (op a b) a := by rw [hFlat (op b a) _ (op a b), hbaX, hXab]
  have hYX : ∀ a b : M, op (op (op b a) b) (op (op a b) a) = op (op a b) a := fun a b ↦ by
    calc op (op (op b a) b) (op (op a b) a) =
          op (op (op b a) b) (op (op (op a b) a) (op (op b a) b)) := by rw [hXY a b]
      _ = op (op a b) a := by rw [hYle, hXY a b]
  rw [satisfiesEquation_fin2_iff]; intro x y
  rw [Term.realize_relabel, show ![x, y] ∘ ![1, 0] = ![y, x] by funext k; fin_cases k <;> rfl,
    Term.realize_binV, Term.realize_binV]
  exact hAnti _ _ (hYX y x) (hYX x y)

end AntisymmetryEquationalized

end ClosureTerms

/-! ### 4. Syntactic `(⇨, 1)` Language and Syntactic Relative Closure Theorem -/

section ImpOneLanguage

/-- Function symbols of the algebraic signature `(⇨, 1)` of arities `(2, 0)`. -/
inductive ImpOneFunc : ℕ → Type
  /-- Binary implication symbol `⇨` of arity `2`. -/ | himp : ImpOneFunc 2
  /-- Constant symbol `1` of arity `0`. -/ | one : ImpOneFunc 0
  deriving DecidableEq

/-- The purely algebraic first-order language `impOneLanguage` of signature `(⇨, 1)`. -/
def impOneLanguage : Language.{0, 0} where
  Functions := ImpOneFunc
  Relations _ := Empty

/-- `impOneLanguage` is purely algebraic (has no relation symbols). -/
instance instIsAlgebraicImpOneLanguage : impOneLanguage.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)
/-- Syntactic binary implication `s ⇨ t` on `impOneLanguage.Term α`. -/
instance instHImpImpOneTerm {α : Type*} : HImp (impOneLanguage.Term α) :=
  ⟨fun s t ↦ Term.func (L := impOneLanguage) ImpOneFunc.himp ![s, t]⟩
/-- Syntactic unit constant `1` on `impOneLanguage.Term α`. -/
instance instOneImpOneTerm {α : Type*} : One (impOneLanguage.Term α) :=
  ⟨Constants.term (L := impOneLanguage) ImpOneFunc.one⟩

/-- Canonical `impOneLanguage.Structure` induced by `[HImp M] [One M]`. -/
@[instance_reducible]
def impOneStructureOfOps (M : Type w) [HImp M] [One M] : impOneLanguage.Structure M where
  funMap {n} f := match n, f with
    | _, ImpOneFunc.himp => fun x ↦ x 0 ⇨ x 1
    | _, ImpOneFunc.one => fun _ ↦ (1 : M)
  RelMap r := nomatch r

/-- Extract `[HImp M]` from an `impOneLanguage.Structure M`. -/
@[instance_reducible]
def himpOfImpOneStructure (M : Type w) [impOneLanguage.Structure M] : HImp M :=
  ⟨fun a b ↦ Structure.funMap (L := impOneLanguage) ImpOneFunc.himp ![a, b]⟩
/-- Extract `[One M]` from an `impOneLanguage.Structure M`. -/
@[instance_reducible]
def oneOfImpOneStructure (M : Type w) [impOneLanguage.Structure M] : One M :=
  ⟨Structure.funMap (L := impOneLanguage) ImpOneFunc.one Fin.elim0⟩

/-- Round-trip identity recovering an `impOneLanguage.Structure` from its extracted operations. -/
theorem impOneStructureOfOps_extracted (M : Type w) [S : impOneLanguage.Structure M] :
    @impOneStructureOfOps M (himpOfImpOneStructure M) (oneOfImpOneStructure M) = S := by
  apply Structure.ext
  · funext _ f x; cases f with
    | himp =>
      change @Structure.funMap impOneLanguage M S 2 ImpOneFunc.himp ![x 0, x 1] = _
      congr 1; funext k; fin_cases k <;> rfl
    | one =>
      change @Structure.funMap impOneLanguage M S 0 ImpOneFunc.one Fin.elim0 = _
      congr 1; exact Subsingleton.elim _ _
  · funext _ r; exact Empty.elim r

/-- Canonical bijection between `impOneLanguage.Structure M` and `HImp M × One M`. -/
def impOneStructureEquiv (M : Type w) : impOneLanguage.Structure M ≃ HImp M × One M :=
  ⟨fun S ↦ (@himpOfImpOneStructure M S, @oneOfImpOneStructure M S),
   fun p ↦ @impOneStructureOfOps M p.1 p.2,
   fun S ↦ @impOneStructureOfOps_extracted M S, fun ⟨⟨_⟩, ⟨_⟩⟩ ↦ rfl⟩

/-- Realizing `s ⇨ t` under `impOneStructureOfOps M` evaluates `s.realize v ⇨ t.realize v`. -/
@[simp, grind =] theorem realize_impOne_himp {M : Type w} [HImp M] [One M] {α : Type*}
    (s t : impOneLanguage.Term α) (v : α → M) :
    @Term.realize impOneLanguage M (impOneStructureOfOps M) α v (s ⇨ t) =
      @Term.realize impOneLanguage M (impOneStructureOfOps M) α v s ⇨
        @Term.realize impOneLanguage M (impOneStructureOfOps M) α v t := rfl
/-- Realizing `1` under `impOneStructureOfOps M` evaluates to `(1 : M)`. -/
@[simp, grind =] theorem realize_impOne_one {M : Type w} [HImp M] [One M] {α : Type*}
    (v : α → M) :
    @Term.realize impOneLanguage M (impOneStructureOfOps M) α v (1 : impOneLanguage.Term α) =
      (1 : M) := rfl

/-- Syntactic relative closure term `t(x, y) := (x ⇨ y) ⇨ y` in `impOneLanguage.Term (Fin 2)`. -/
def impClosureTerm : impOneLanguage.Term (Fin 2) := (Term.var 0 ⇨ Term.var 1) ⇨ Term.var 1
/-- Definitional equality for `impClosureTerm`. -/
theorem impClosureTerm_def :
    impClosureTerm = ((Term.var 0 ⇨ Term.var 1) ⇨ Term.var 1 : impOneLanguage.Term (Fin 2)) := rfl
/-- Realizing `impClosureTerm` under `impOneStructureOfOps M` evaluates `impClosure x y`. -/
@[simp, grind =] theorem realize_impClosureTerm {M : Type w} [HImp M] [One M] (x y : M) :
    @Term.realize impOneLanguage M (impOneStructureOfOps M) (Fin 2) ![x, y] impClosureTerm =
      impClosure x y := rfl

/-- The five equational axioms `{Refl, UnitRed, B, C, M}` over `impOneLanguage.Equation ℕ`. -/
def mcPreTheory : Set (impOneLanguage.Equation ℕ) :=
  {(Term.var 0 ⇨ Term.var 0, 1), (1 ⇨ Term.var 0, Term.var 0),
   ((Term.var 0 ⇨ Term.var 1) ⇨ ((Term.var 2 ⇨ Term.var 0) ⇨ (Term.var 2 ⇨ Term.var 1)), 1),
   (Term.var 0 ⇨ (Term.var 1 ⇨ Term.var 2), Term.var 1 ⇨ (Term.var 0 ⇨ Term.var 2)),
   ((((Term.var 0 ⇨ Term.var 1) ⇨ Term.var 1) ⇨ Term.var 0) ⇨
      (((Term.var 0 ⇨ Term.var 1) ⇨ Term.var 1) ⇨ Term.var 2), Term.var 0 ⇨ Term.var 2)}
/-- Definitional equality for `mcPreTheory`. -/
theorem mcPreTheory_def :
    mcPreTheory =
      {(Term.var 0 ⇨ Term.var 0, 1), (1 ⇨ Term.var 0, Term.var 0),
       ((Term.var 0 ⇨ Term.var 1) ⇨ ((Term.var 2 ⇨ Term.var 0) ⇨ (Term.var 2 ⇨ Term.var 1)), 1),
       (Term.var 0 ⇨ (Term.var 1 ⇨ Term.var 2), Term.var 1 ⇨ (Term.var 0 ⇨ Term.var 2)),
       ((((Term.var 0 ⇨ Term.var 1) ⇨ Term.var 1) ⇨ Term.var 0) ⇨
          (((Term.var 0 ⇨ Term.var 1) ⇨ Term.var 1) ⇨ Term.var 2), Term.var 0 ⇨ Term.var 2)} :=
  rfl

section LocalImpOneOps
attribute [local instance] impOneStructureOfOps

private theorem realize_binV_impClosure {M : Type w} [HImp M] [One M] (x y : M) :
    (Term.binV impClosureTerm).realize ![x, y] = impV x y := by
  rw [Term.realize_binV, realize_impClosureTerm, realize_impClosureTerm, impV_def]

private theorem realize_binV_absorb_impClosure {M : Type w} [HImp M] [One M] (x y : M) :
    (impClosureTerm.subst ![Term.binV impClosureTerm, Term.var 1]).realize ![x, y] =
      impClosure (impV x y) y := by
  rw [realize_binV_absorb_eq, realize_impClosureTerm, realize_impClosureTerm,
    realize_impClosureTerm, impV_def]

private theorem modelsTheory_mcPreTheory_of_ops {M : Type w} [HImp M] [One M]
    (hRefl : ∀ x : M, x ⇨ x = 1) (hUnit : ∀ x : M, 1 ⇨ x = x)
    (hB : ∀ x y z : M, (x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) = 1)
    (hC : ∀ x y z : M, x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z))
    (hM : ∀ x y z : M, (impClosure x y ⇨ x) ⇨ (impClosure x y ⇨ z) = x ⇨ z) :
    ModelsTheory mcPreTheory M := by
  rw [modelsTheory_iff, mcPreTheory_def]
  rintro e (rfl | rfl | rfl | rfl | rfl) <;> rw [satisfiesEquation_iff] <;> intro v
  · exact hRefl (v 0)
  · exact hUnit (v 0)
  · exact hB (v 0) (v 1) (v 2)
  · exact hC (v 0) (v 1) (v 2)
  · exact hM (v 0) (v 1) (v 2)

end LocalImpOneOps

private theorem ded_mcPreTheory_of_ops {e : impOneLanguage.Equation ℕ}
    (h : ∀ (M : Type) [HImp M] [One M],
      (∀ x : M, x ⇨ x = 1) → (∀ x : M, 1 ⇨ x = x) →
      (∀ (x : M) {y z : M}, impLe y z → impLe (x ⇨ y) (x ⇨ z)) →
      (∀ x y z : M, x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z)) →
      (∀ x y z : M, (impClosure x y ⇨ x) ⇨ (impClosure x y ⇨ z) = x ⇨ z) →
      ∀ v : ℕ → M,
        @Term.realize impOneLanguage M (impOneStructureOfOps M) ℕ v e.1 =
          @Term.realize impOneLanguage M (impOneStructureOfOps M) ℕ v e.2) :
    Ded mcPreTheory e.1 e.2 := by
  rw [ded_iff_semConsequence mcPreTheory e, semConsequence_iff]; intro M S hM
  let _ : HImp M := himpOfImpOneStructure M; let _ : One M := oneOfImpOneStructure M
  have hS : impOneStructureOfOps M = S := impOneStructureOfOps_extracted M
  rw [← hS] at hM ⊢
  have hRefl : ∀ x : M, x ⇨ x = 1 := fun x ↦
    (@satisfiesEquation_iff impOneLanguage M (impOneStructureOfOps M) _ _ _).mp
      (hM _ (Or.inl rfl)) (tripleVal x x x)
  have hUnit : ∀ x : M, 1 ⇨ x = x := fun x ↦
    (@satisfiesEquation_iff impOneLanguage M (impOneStructureOfOps M) _ _ _).mp
      (hM _ (Or.inr (Or.inl rfl))) (tripleVal x x x)
  have hB : ∀ x y z : M, (x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) = 1 := fun x y z ↦
    (@satisfiesEquation_iff impOneLanguage M (impOneStructureOfOps M) _ _ _).mp
      (hM _ (Or.inr (Or.inr (Or.inl rfl)))) (tripleVal x y z)
  have hC : ∀ x y z : M, x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z) := fun x y z ↦
    (@satisfiesEquation_iff impOneLanguage M (impOneStructureOfOps M) _ _ _).mp
      (hM _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (tripleVal x y z)
  have hMe : ∀ x y z : M, (impClosure x y ⇨ x) ⇨ (impClosure x y ⇨ z) = x ⇨ z := fun x y z ↦
    (@satisfiesEquation_iff impOneLanguage M (impOneStructureOfOps M) _ _ _).mp
      (hM _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) (tripleVal x y z)
  have hMono := (imp_mono_right_iff_compositionality hRefl hUnit hC).mpr hB
  exact (@satisfiesEquation_iff impOneLanguage M (impOneStructureOfOps M) _ _ _).mpr
    (h M hRefl hUnit (fun a _ _ hyz ↦ hMono a _ _ hyz) hC hMe)

section ClosureTermProofs
attribute [local instance] impOneStructureOfOps

/-- Syntactic bridge: in `mcPreTheory`, `impClosureTerm` is a pre-order term. -/
theorem isPreorderTerm_impClosureTerm : IsPreorderTerm mcPreTheory impClosureTerm :=
  ⟨ded_mcPreTheory_of_ops fun _ _ _ hRefl hUnit _ _ _ v ↦ by
     simpa only [closureEqRefl_def, Term.realize_binApp, Term.realize_var,
       realize_impClosureTerm] using (impClosure_self_of_himp_self hRefl hUnit (v 0)).symm,
   ded_mcPreTheory_of_ops fun _ _ _ hRefl hUnit _ hC hMe v ↦ by
     simpa only [closureEqTrans_def, Term.realize_binApp, Term.realize_var,
       realize_impClosureTerm] using
       impClosure_trans_of_monotone_exchange hRefl hUnit hMe hC (v 0) (v 1) (v 2)⟩

/-- Syntactic bridge: in `mcPreTheory`, `impClosureTerm` is a relative closure term (and hence a
weak relative closure term). -/
theorem isRelativeClosureTerm_impClosureTerm :
    IsRelativeClosureTerm mcPreTheory impClosureTerm :=
  ⟨ded_mcPreTheory_of_ops fun _ _ _ hRefl hUnit _ hC _ v ↦ by
     simpa only [closureEqLeftAbsorb_def, Term.realize_binApp, Term.realize_var,
       realize_impClosureTerm] using impClosure_left_absorb_of_imp_comm hRefl hUnit hC (v 0) (v 1),
   ded_mcPreTheory_of_ops fun _ _ _ hRefl hUnit hMono hC _ v ↦ by
     simpa only [closureEqRightAbsorb_def, Term.realize_binApp, Term.realize_var,
       realize_impClosureTerm] using
       impClosure_right_absorb_of_monotone_exchange hRefl hUnit hMono hC (v 0) (v 1),
   ded_mcPreTheory_of_ops fun _ _ _ hRefl hUnit hMono hC _ v ↦ by
     simpa only [closureEqLeftMono_def, Term.realize_binApp, Term.realize_var,
       realize_impClosureTerm] using
       impClosure_left_mono_eq_of_monotone_exchange hRefl hUnit hMono hC (v 0) (v 1) (v 2),
   ded_mcPreTheory_of_ops fun _ _ _ hRefl hUnit hMono hC hMe v ↦ by
     simpa only [closureEqFlatten_def, Term.realize_binApp, Term.realize_var,
       realize_impClosureTerm] using
       impClosure_flatten_of_monotone_exchange hRefl hUnit hMe hMono hC (v 0) (v 1) (v 2),
   ded_mcPreTheory_of_ops fun _ _ _ hRefl hUnit hMono hC hMe v ↦ by
     simpa only [closureEqStability_def, Term.realize_binApp, Term.realize_var,
       realize_impClosureTerm] using
       impClosure_stability_of_monotone_exchange hRefl hUnit hMe hMono hC (v 0) (v 1) (v 2)⟩

end ClosureTermProofs

end ImpOneLanguage

end FirstOrder.Language

/-! ### 5. Algebraic Specializations and Separation Witness -/

section AlgebraicSpecializations
open FirstOrder FirstOrder.Language
attribute [local instance] impOneStructureOfOps

/-- Every `MCAlgebra` satisfies `impV x y = impClosure (impV x y) y`. -/
theorem MCAlgebra.impV_eq_impClosure_impV {M : Type w} [MCAlgebra M] (x y : M) :
    impV x y = impClosure (impV x y) y := by
  have hMod := modelsTheory_mcPreTheory_of_ops (M := M) ImplicativeAlgebra.himp_self
    ImplicativeAlgebra.one_himp MCAlgebra.compositionality MCAlgebra.imp_comm
    MCAlgebra.monotone_exchange
  have hAnti : ∀ a b : M,
      impClosureTerm.realize ![a, b] = b → impClosureTerm.realize ![b, a] = a → a = b :=
    fun a b hab hba ↦ ImplicativeAlgebra.imp_antisymm
      ((MCAlgebra.impLe_iff_impClosure_eq a b).mpr hab)
      ((MCAlgebra.impLe_iff_impClosure_eq b a).mpr hba)
  have h := (satisfiesEquation_fin2_iff _ _).mp ((antisymm_iff_satisfiesEquation_binV_absorb
    isRelativeClosureTerm_impClosureTerm.isWeakRelativeClosureTerm hMod).mp hAnti) x y
  rwa [realize_binV_impClosure, realize_binV_absorb_impClosure] at h

/-- Every `HBCKAlgebra` satisfies the Cornish condition J: `impV x y = impV y x`. -/
theorem HBCKAlgebra.impV_comm {M : Type w} [HBCKAlgebra M] (x y : M) : impV x y = impV y x := by
  have hMod := modelsTheory_mcPreTheory_of_ops (M := M) ImplicativeAlgebra.himp_self
    ImplicativeAlgebra.one_himp HBCAlgebra.compositionality HBCAlgebra.imp_comm
    (@MCAlgebra.monotone_exchange M HBCAlgebra.toMBCAlgebra.toMCAlgebra)
  have hAbs : SatisfiesEquation M (Term.binV impClosureTerm)
      (impClosureTerm.subst ![Term.binV impClosureTerm, Term.var 1]) := by
    rw [satisfiesEquation_fin2_iff]; intro a b
    rw [realize_binV_impClosure, realize_binV_absorb_impClosure]
    exact MCAlgebra.impV_eq_impClosure_impV a b
  have hLe : SatisfiesEquation M (impClosureTerm.subst ![Term.var 1, impClosureTerm])
      impClosureTerm := by
    rw [satisfiesEquation_fin2_iff]; intro a b; rw [Term.realize_subst]
    rw [show (fun k : Fin 2 ↦ (![Term.var 1, impClosureTerm] k).realize ![a, b]) =
      ![b, impClosure a b] by funext k; fin_cases k <;> rfl, realize_impClosureTerm,
      realize_impClosureTerm]
    exact impClosure_eq_of_impLe ImplicativeAlgebra.one_himp
      (impLe_iff.mpr (HBCKAlgebra.proj_axiom b (a ⇨ b)))
  have h := (satisfiesEquation_fin2_iff _ _).mp (satisfiesEquation_cornish_of_binV_absorb
    isRelativeClosureTerm_impClosureTerm.isWeakRelativeClosureTerm hMod hAbs hLe) x y
  rwa [Term.realize_relabel, show ![x, y] ∘ ![1, 0] = ![y, x] by funext k; fin_cases k <;> rfl,
    realize_binV_impClosure, realize_binV_impClosure] at h

/-- Concrete separation witness on `GroupAsImp (Multiplicative ℤ)`: `impV x y =
impClosure (impV x y) y` holds universally, while Cornish condition J `impV x y = impV y x` fails
(as `y ≤_t xy` does not hold). -/
theorem GroupAsImp.impV_eq_impClosure_impV_and_not_cornish :
    (∀ x y : GroupAsImp (Multiplicative ℤ), impV x y = impClosure (impV x y) y) ∧
    ∃ x y : GroupAsImp (Multiplicative ℤ), impV x y ≠ impV y x := by
  refine ⟨MCAlgebra.impV_eq_impClosure_impV,
    ⟨Multiplicative.ofAdd 0⟩, ⟨Multiplicative.ofAdd 1⟩, fun h ↦ ?_⟩
  have hval := congrArg (fun u : GroupAsImp (Multiplicative ℤ) ↦ Multiplicative.toAdd u.val) h
  revert hval; decide

end AlgebraicSpecializations

/-! ### 6. Equational Varieties and Birkhoff Variety Theorem -/

namespace FirstOrder.Language

section ImpOneVarieties

/-- Reflexivity `x ⇨ x ≈ 1` as a finitary equation in `impOneLanguage`. -/
def reflFinEq : impOneLanguage.FinEquation := ⟨1, Term.var 0 ⇨ Term.var 0, 1⟩
/-- Unit-reduction `1 ⇨ x ≈ x` as a finitary equation in `impOneLanguage`. -/
def unitRedFinEq : impOneLanguage.FinEquation := ⟨1, 1 ⇨ Term.var 0, Term.var 0⟩
/-- Compositionality (B-axiom) as a finitary equation in `impOneLanguage`. -/
def bAxiomFinEq : impOneLanguage.FinEquation :=
  ⟨3, (Term.var 0 ⇨ Term.var 1) ⇨ ((Term.var 2 ⇨ Term.var 0) ⇨ (Term.var 2 ⇨ Term.var 1)), 1⟩
/-- Implicative commutativity (C-axiom) as a finitary equation in `impOneLanguage`. -/
def cAxiomFinEq : impOneLanguage.FinEquation :=
  ⟨3, Term.var 0 ⇨ (Term.var 1 ⇨ Term.var 2), Term.var 1 ⇨ (Term.var 0 ⇨ Term.var 2)⟩
/-- Monotone exchange (M-axiom) as a finitary equation in `impOneLanguage`. -/
def mAxiomFinEq : impOneLanguage.FinEquation :=
  ⟨3, (((Term.var 0 ⇨ Term.var 1) ⇨ Term.var 1) ⇨ Term.var 0) ⇨
      (((Term.var 0 ⇨ Term.var 1) ⇨ Term.var 1) ⇨ Term.var 2), Term.var 0 ⇨ Term.var 2⟩
/-- Equationalized anti-symmetry `v(x, y) ≈ t(v(x, y), y)` as a finitary equation. -/
def tAntiFinEq : impOneLanguage.FinEquation :=
  ⟨2, Term.binV impClosureTerm, impClosureTerm.subst ![Term.binV impClosureTerm, Term.var 1]⟩
/-- Conditional exchange (H-axiom) as a finitary equation in `impOneLanguage`. -/
def hAxiomFinEq : impOneLanguage.FinEquation :=
  ⟨3, (Term.var 0 ⇨ Term.var 1) ⇨ (Term.var 0 ⇨ Term.var 2),
    (Term.var 1 ⇨ Term.var 0) ⇨ (Term.var 1 ⇨ Term.var 2)⟩
/-- Projection (K-axiom) as a finitary equation in `impOneLanguage`. -/
def kAxiomFinEq : impOneLanguage.FinEquation := ⟨2, Term.var 0 ⇨ (Term.var 1 ⇨ Term.var 0), 1⟩
/-- Unit-absorption (T-axiom) as a finitary equation in `impOneLanguage`. -/
def tAxiomFinEq : impOneLanguage.FinEquation := ⟨1, Term.var 0 ⇨ 1, 1⟩
/-- Cornish condition J `v(x, y) ≈ v(y, x)` as a finitary equation in `impOneLanguage`. -/
def cornishFinEq : impOneLanguage.FinEquation :=
  ⟨2, Term.binV impClosureTerm, (Term.binV impClosureTerm).relabel ![1, 0]⟩

/-- Equational variety `mcVariety` of MC-algebras over `impOneLanguage`. -/
def mcVariety : impOneLanguage.Variety :=
  ⟨{reflFinEq, unitRedFinEq, bAxiomFinEq, cAxiomFinEq, mAxiomFinEq, tAntiFinEq}⟩
/-- Definitional equality for `mcVariety`. -/
theorem mcVariety_def :
    mcVariety = ⟨{reflFinEq, unitRedFinEq, bAxiomFinEq, cAxiomFinEq, mAxiomFinEq, tAntiFinEq}⟩ :=
  rfl
/-- Equational variety `mbcVariety` of MBC-algebras over `impOneLanguage`. -/
def mbcVariety : impOneLanguage.Variety := mcVariety
/-- Definitional equality for `mbcVariety`. -/
theorem mbcVariety_def : mbcVariety = mcVariety := rfl
/-- Equational variety `hbcVariety` of HBC-algebras over `impOneLanguage`. -/
def hbcVariety : impOneLanguage.Variety :=
  ⟨{reflFinEq, unitRedFinEq, bAxiomFinEq, cAxiomFinEq, hAxiomFinEq, tAntiFinEq}⟩
/-- Definitional equality for `hbcVariety`. -/
theorem hbcVariety_def :
    hbcVariety = ⟨{reflFinEq, unitRedFinEq, bAxiomFinEq, cAxiomFinEq, hAxiomFinEq, tAntiFinEq}⟩ :=
  rfl
/-- Equational variety `hbckVariety` of HBCK-algebras over `impOneLanguage`. -/
def hbckVariety : impOneLanguage.Variety := ⟨insert kAxiomFinEq hbcVariety.equations⟩
/-- Definitional equality for `hbckVariety`. -/
theorem hbckVariety_def : hbckVariety = ⟨insert kAxiomFinEq hbcVariety.equations⟩ := rfl
/-- Equational variety `hctVariety` of HCT-algebras over `impOneLanguage`. -/
def hctVariety : impOneLanguage.Variety := ⟨insert tAxiomFinEq hbcVariety.equations⟩
/-- Definitional equality for `hctVariety`. -/
theorem hctVariety_def : hctVariety = ⟨insert tAxiomFinEq hbcVariety.equations⟩ := rfl
/-- Equational variety `hbckCornishVariety` of HBCK-algebras using Cornish condition J. -/
def hbckCornishVariety : impOneLanguage.Variety :=
  ⟨{reflFinEq, unitRedFinEq, bAxiomFinEq, cAxiomFinEq, hAxiomFinEq, kAxiomFinEq, cornishFinEq}⟩
/-- Definitional equality for `hbckCornishVariety`. -/
theorem hbckCornishVariety_def :
    hbckCornishVariety =
      ⟨{reflFinEq, unitRedFinEq, bAxiomFinEq, cAxiomFinEq, hAxiomFinEq, kAxiomFinEq,
        cornishFinEq}⟩ := rfl

private theorem sat_eq1 {M : Type w} [impOneLanguage.Structure M]
    (s t : impOneLanguage.Term (Fin 1)) :
    SatisfiesEquation M s t ↔ ∀ x : M, s.realize ![x] = t.realize ![x] :=
  ⟨fun h x ↦ satisfiesEquation_iff.mp h ![x],
   fun h ↦ satisfiesEquation_iff.mpr fun v ↦ by
     rw [show v = ![v 0] by funext k; fin_cases k; rfl]; exact h (v 0)⟩

private theorem sat_eq3 {M : Type w} [impOneLanguage.Structure M]
    (s t : impOneLanguage.Term (Fin 3)) :
    SatisfiesEquation M s t ↔ ∀ x y z : M, s.realize ![x, y, z] = t.realize ![x, y, z] :=
  ⟨fun h x y z ↦ satisfiesEquation_iff.mp h ![x, y, z],
   fun h ↦ satisfiesEquation_iff.mpr fun v ↦ by
     rw [show v = ![v 0, v 1, v 2] by funext k; fin_cases k <;> rfl]; exact h (v 0) (v 1) (v 2)⟩

section VarietyExtractionOps
attribute [local instance] impOneStructureOfOps

private theorem sat_tAnti_iff {M : Type w} [HImp M] [One M] :
    SatisfiesEquation M (Term.binV impClosureTerm)
      (impClosureTerm.subst ![Term.binV impClosureTerm, Term.var 1]) ↔
      ∀ x y : M, impV x y = impClosure (impV x y) y := by
  rw [satisfiesEquation_fin2_iff]
  simp only [realize_binV_impClosure, realize_binV_absorb_impClosure]

private theorem sat_cornish_iff {M : Type w} [HImp M] [One M] :
    SatisfiesEquation M (Term.binV impClosureTerm) ((Term.binV impClosureTerm).relabel ![1, 0]) ↔
      ∀ x y : M, impV x y = impV y x := by
  rw [satisfiesEquation_fin2_iff]
  refine forall_congr' fun x ↦ forall_congr' fun y ↦ ?_
  rw [Term.realize_relabel, show ![x, y] ∘ ![1, 0] = ![y, x] by funext k; fin_cases k <;> rfl,
    realize_binV_impClosure, realize_binV_impClosure]

private theorem extract_bc {M : Type w} [HImp M] [One M] {E : Set impOneLanguage.FinEquation}
    (hM : Variety.Models ⟨E⟩ M) (hr : reflFinEq ∈ E) (hu : unitRedFinEq ∈ E)
    (hb : bAxiomFinEq ∈ E) (hc : cAxiomFinEq ∈ E) :
    (∀ x : M, x ⇨ x = 1) ∧ (∀ x : M, 1 ⇨ x = x) ∧
    (∀ x y z : M, (x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) = 1) ∧
    (∀ x y z : M, x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z)) ∧
    (∀ (x : M) {y z : M}, y ⇨ z = 1 → (x ⇨ y) ⇨ (x ⇨ z) = 1) := by
  have hRefl : ∀ x : M, x ⇨ x = 1 := (sat_eq1 _ _).mp (hM _ hr)
  have hUnit : ∀ x : M, 1 ⇨ x = x := (sat_eq1 _ _).mp (hM _ hu)
  have hB : ∀ x y z : M, (x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) = 1 := (sat_eq3 _ _).mp (hM _ hb)
  have hC : ∀ x y z : M, x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z) := (sat_eq3 _ _).mp (hM _ hc)
  exact ⟨hRefl, hUnit, hB, hC,
    fun x {_ _} hyz ↦ (imp_mono_right_iff_compositionality hRefl hUnit hC).mpr hB x _ _ hyz⟩

private theorem antisymm_of_mc_axioms {M : Type w} [HImp M] [One M]
    (hRefl : ∀ x : M, x ⇨ x = 1) (hUnit : ∀ x : M, 1 ⇨ x = x)
    (hB : ∀ x y z : M, (x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) = 1)
    (hC : ∀ x y z : M, x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z))
    (hMe : ∀ x y z : M, (impClosure x y ⇨ x) ⇨ (impClosure x y ⇨ z) = x ⇨ z)
    (hAntiEq : SatisfiesEquation M (Term.binV impClosureTerm)
      (impClosureTerm.subst ![Term.binV impClosureTerm, Term.var 1])) :
    ∀ {x y : M}, x ⇨ y = 1 → y ⇨ x = 1 → x = y := by
  have hAntiCl := (antisymm_iff_satisfiesEquation_binV_absorb
    isRelativeClosureTerm_impClosureTerm.isWeakRelativeClosureTerm
    (modelsTheory_mcPreTheory_of_ops hRefl hUnit hB hC hMe)).mpr hAntiEq
  exact fun {x y} hxy hyx ↦ hAntiCl x y
    (by rw [realize_impClosureTerm]; exact impClosure_eq_of_impLe hUnit hxy)
    (by rw [realize_impClosureTerm]; exact impClosure_eq_of_impLe hUnit hyx)

/-- Every `MCAlgebra M` models `mcVariety` under `impOneStructureOfOps M`. -/
theorem mcVariety_models_of_mcAlgebra (M : Type w) [MCAlgebra M] : mcVariety.Models M := by
  rw [Variety.models_iff, mcVariety_def]; rintro e (rfl | rfl | rfl | rfl | rfl | rfl)
  · exact (sat_eq1 _ _).mpr ImplicativeAlgebra.himp_self
  · exact (sat_eq1 _ _).mpr ImplicativeAlgebra.one_himp
  · exact (sat_eq3 _ _).mpr MCAlgebra.compositionality
  · exact (sat_eq3 _ _).mpr MCAlgebra.imp_comm
  · exact (sat_eq3 _ _).mpr MCAlgebra.monotone_exchange
  · exact sat_tAnti_iff.mpr MCAlgebra.impV_eq_impClosure_impV

/-- Every `HBCAlgebra M` models `hbcVariety` under `impOneStructureOfOps M`. -/
theorem hbcVariety_models_of_hbcAlgebra (M : Type w) [HBCAlgebra M] : hbcVariety.Models M := by
  rw [Variety.models_iff, hbcVariety_def]; rintro e (rfl | rfl | rfl | rfl | rfl | rfl)
  · exact (sat_eq1 _ _).mpr ImplicativeAlgebra.himp_self
  · exact (sat_eq1 _ _).mpr ImplicativeAlgebra.one_himp
  · exact (sat_eq3 _ _).mpr HBCAlgebra.compositionality
  · exact (sat_eq3 _ _).mpr HBCAlgebra.imp_comm
  · exact (sat_eq3 _ _).mpr HBCAlgebra.cond_exchange
  · exact sat_tAnti_iff.mpr MCAlgebra.impV_eq_impClosure_impV

end VarietyExtractionOps

/-- From `mcVariety.Models M`, derive all `MCAlgebra` laws on extracted operations. -/
theorem mc_props_of_models {M : Type w} [S : impOneLanguage.Structure M]
    (hM : mcVariety.Models M) :
    let _ : HImp M := himpOfImpOneStructure M; let _ : One M := oneOfImpOneStructure M
    (∀ x : M, x ⇨ x = 1) ∧ (∀ x : M, 1 ⇨ x = x) ∧
    (∀ {x y : M}, x ⇨ y = 1 → y ⇨ x = 1 → x = y) ∧
    (∀ (x : M) {y z : M}, y ⇨ z = 1 → (x ⇨ y) ⇨ (x ⇨ z) = 1) ∧
    (∀ x y z : M, x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z)) ∧
    (∀ x y z : M, (impClosure x y ⇨ x) ⇨ (impClosure x y ⇨ z) = x ⇨ z) := by
  let _ : HImp M := himpOfImpOneStructure M; let _ : One M := oneOfImpOneStructure M
  have hS : impOneStructureOfOps M = S := @impOneStructureOfOps_extracted M S
  let _ : impOneLanguage.Structure M := impOneStructureOfOps M
  have hM' : @Variety.Models impOneLanguage mcVariety M (impOneStructureOfOps M) := hS.symm ▸ hM
  obtain ⟨hRefl, hUnit, hB, hC, hMono⟩ := extract_bc hM' (Or.inl rfl) (Or.inr (Or.inl rfl))
    (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hMe : ∀ x y z : M, (impClosure x y ⇨ x) ⇨ (impClosure x y ⇨ z) = x ⇨ z :=
    (sat_eq3 _ _).mp (hM' _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  exact ⟨hRefl, hUnit, antisymm_of_mc_axioms hRefl hUnit hB hC hMe
    (hM' _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))), hMono, hC, hMe⟩

/-- Extract an `MCAlgebra M` instance from `mcVariety.Models M`. -/
@[instance_reducible]
def mcAlgebraOfModels (M : Type w) [impOneLanguage.Structure M] (hM : mcVariety.Models M) :
    MCAlgebra M where
  toHImp := himpOfImpOneStructure M; toOne := oneOfImpOneStructure M
  himp_self := (mc_props_of_models hM).1; one_himp := (mc_props_of_models hM).2.1
  imp_antisymm := (mc_props_of_models hM).2.2.1; imp_mono_right := (mc_props_of_models hM).2.2.2.1
  imp_comm := (mc_props_of_models hM).2.2.2.2.1
  monotone_exchange := (mc_props_of_models hM).2.2.2.2.2

/-- From `hbcVariety.Models M`, derive all `HBCAlgebra` laws on extracted operations. -/
theorem hbc_props_of_models {M : Type w} [S : impOneLanguage.Structure M]
    (hM : hbcVariety.Models M) :
    let _ : HImp M := himpOfImpOneStructure M; let _ : One M := oneOfImpOneStructure M
    (∀ x : M, x ⇨ x = 1) ∧ (∀ x : M, 1 ⇨ x = x) ∧
    (∀ {x y : M}, x ⇨ y = 1 → y ⇨ x = 1 → x = y) ∧
    (∀ (x : M) {y z : M}, y ⇨ z = 1 → (x ⇨ y) ⇨ (x ⇨ z) = 1) ∧
    (∀ x y z : M, (x ⇨ y) ⇨ (x ⇨ z) = (y ⇨ x) ⇨ (y ⇨ z)) ∧
    (∀ x y z : M, (x ⇨ y) ⇨ ((z ⇨ x) ⇨ (z ⇨ y)) = 1) ∧
    (∀ x y z : M, x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z)) := by
  let _ : HImp M := himpOfImpOneStructure M; let _ : One M := oneOfImpOneStructure M
  have hS : impOneStructureOfOps M = S := @impOneStructureOfOps_extracted M S
  let _ : impOneLanguage.Structure M := impOneStructureOfOps M
  have hM' : @Variety.Models impOneLanguage hbcVariety M (impOneStructureOfOps M) := hS.symm ▸ hM
  obtain ⟨hRefl, hUnit, hB, hC, hMono⟩ := extract_bc hM' (Or.inl rfl) (Or.inr (Or.inl rfl))
    (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hH : ∀ x y z : M, (x ⇨ y) ⇨ (x ⇨ z) = (y ⇨ x) ⇨ (y ⇨ z) :=
    (sat_eq3 _ _).mp (hM' _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  have hMe : ∀ x y z : M, (impClosure x y ⇨ x) ⇨ (impClosure x y ⇨ z) = x ⇨ z := fun x y z ↦ by
    rw [hH, modus_ponens_of_imp_comm hRefl hC, hUnit]
  exact ⟨hRefl, hUnit, antisymm_of_mc_axioms hRefl hUnit hB hC hMe
    (hM' _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))), hMono, hH, hB, hC⟩

/-- Extract an `HBCAlgebra M` instance from `hbcVariety.Models M`. -/
@[instance_reducible]
def hbcAlgebraOfModels (M : Type w) [impOneLanguage.Structure M] (hM : hbcVariety.Models M) :
    HBCAlgebra M where
  toHImp := himpOfImpOneStructure M; toOne := oneOfImpOneStructure M
  himp_self := (hbc_props_of_models hM).1; one_himp := (hbc_props_of_models hM).2.1
  imp_antisymm := (hbc_props_of_models hM).2.2.1
  imp_mono_right := (hbc_props_of_models hM).2.2.2.1
  cond_exchange := (hbc_props_of_models hM).2.2.2.2.1
  compositionality := (hbc_props_of_models hM).2.2.2.2.2.1
  imp_comm := (hbc_props_of_models hM).2.2.2.2.2.2

/-- Projection holds on any model of `hbckVariety`. -/
theorem k_prop_of_models {M : Type w} [S : impOneLanguage.Structure M]
    (hM : hbckVariety.Models M) :
    let _ : HImp M := himpOfImpOneStructure M; let _ : One M := oneOfImpOneStructure M
    ∀ x y : M, x ⇨ (y ⇨ x) = 1 := by
  let _ : HImp M := himpOfImpOneStructure M; let _ : One M := oneOfImpOneStructure M
  rw [← @impOneStructureOfOps_extracted M S] at hM
  exact (@satisfiesEquation_fin2_iff impOneLanguage M (impOneStructureOfOps M) _ _).mp
    (hM kAxiomFinEq (Set.mem_insert _ _))

/-- Extract an `HBCKAlgebra M` instance from `hbckVariety.Models M`. -/
@[instance_reducible]
def hbckAlgebraOfModels (M : Type w) [impOneLanguage.Structure M]
    (hM : hbckVariety.Models M) : HBCKAlgebra M where
  toHBCAlgebra := hbcAlgebraOfModels M fun e he ↦ hM e (Set.mem_insert_of_mem _ he)
  proj_axiom := k_prop_of_models hM

/-- An `impOneLanguage.Structure M` models `mcVariety` iff `M` carries a compatible `MCAlgebra`. -/
theorem mcVariety_models_iff (M : Type w) [S : impOneLanguage.Structure M] :
    mcVariety.Models M ↔
      ∃ inst : MCAlgebra M, @impOneStructureOfOps M inst.toHImp inst.toOne = S :=
  ⟨fun hM ↦ ⟨mcAlgebraOfModels M hM, impOneStructureOfOps_extracted M⟩,
   fun ⟨inst, hS⟩ ↦ hS ▸ @mcVariety_models_of_mcAlgebra M inst⟩

/-- An `impOneLanguage.Structure M` models `mbcVariety` iff `M` carries a compatible
`MBCAlgebra`. -/
theorem mbcVariety_models_iff (M : Type w) [S : impOneLanguage.Structure M] :
    mbcVariety.Models M ↔
      ∃ inst : MBCAlgebra M, @impOneStructureOfOps M inst.toHImp inst.toOne = S := by
  rw [mbcVariety_def, mcVariety_models_iff]
  exact ⟨fun ⟨inst, hS⟩ ↦ ⟨@MCAlgebra.toMBCAlgebra M inst, hS⟩,
    fun ⟨inst, hS⟩ ↦ ⟨inst.toMCAlgebra, hS⟩⟩

/-- An `impOneLanguage.Structure M` models `hbcVariety` iff `M` carries a compatible
`HBCAlgebra`. -/
theorem hbcVariety_models_iff (M : Type w) [S : impOneLanguage.Structure M] :
    hbcVariety.Models M ↔
      ∃ inst : HBCAlgebra M, @impOneStructureOfOps M inst.toHImp inst.toOne = S :=
  ⟨fun hM ↦ ⟨hbcAlgebraOfModels M hM, impOneStructureOfOps_extracted M⟩,
   fun ⟨inst, hS⟩ ↦ hS ▸ @hbcVariety_models_of_hbcAlgebra M inst⟩

/-- An `impOneLanguage.Structure M` models `hbckVariety` iff `M` carries a compatible
`HBCKAlgebra`. -/
theorem hbckVariety_models_iff (M : Type w) [S : impOneLanguage.Structure M] :
    hbckVariety.Models M ↔
      ∃ inst : HBCKAlgebra M, @impOneStructureOfOps M inst.toHImp inst.toOne = S := by
  refine ⟨fun hM ↦ ⟨hbckAlgebraOfModels M hM, impOneStructureOfOps_extracted M⟩,
    fun ⟨inst, hS⟩ ↦ ?_⟩
  rw [← hS]; let _ : HBCKAlgebra M := inst
  let _ : impOneLanguage.Structure M := impOneStructureOfOps M
  rw [Variety.models_iff, hbckVariety_def]; rintro e (rfl | he)
  · exact (satisfiesEquation_fin2_iff _ _).mpr HBCKAlgebra.proj_axiom
  · exact hbcVariety_models_of_hbcAlgebra M e he

/-- An `impOneLanguage.Structure M` models `hctVariety` iff `M` carries a compatible
`HCTAlgebra`. -/
theorem hctVariety_models_iff (M : Type w) [S : impOneLanguage.Structure M] :
    hctVariety.Models M ↔
      ∃ inst : HCTAlgebra M, @impOneStructureOfOps M inst.toHImp inst.toOne = S := by
  refine ⟨fun hM ↦ ?_, fun ⟨inst, hS⟩ ↦ ?_⟩
  · let instHBC := hbcAlgebraOfModels M fun e he ↦ hM e (Set.mem_insert_of_mem _ he)
    have hT : ∀ x : M, @HImp.himp M (himpOfImpOneStructure M) x
        (@One.one M (oneOfImpOneStructure M)) = @One.one M (oneOfImpOneStructure M) := by
      let _ : HImp M := himpOfImpOneStructure M; let _ : One M := oneOfImpOneStructure M
      rw [← @impOneStructureOfOps_extracted M S] at hM
      exact (@sat_eq1 M (impOneStructureOfOps M) _ _).mp (hM tAxiomFinEq (Set.mem_insert _ _))
    exact ⟨{ toImplicativeAlgebra := instHBC.toImplicativeAlgebra
             cond_exchange := instHBC.cond_exchange, imp_comm := instHBC.imp_comm
             unit_absorb := hT }, impOneStructureOfOps_extracted M⟩
  · rw [← hS]; let _ : HCTAlgebra M := inst; let _ : HBCKAlgebra M := HCTAlgebra.toHBCKAlgebra M
    let _ : impOneLanguage.Structure M := impOneStructureOfOps M
    rw [Variety.models_iff, hctVariety_def]; rintro e (rfl | he)
    · exact (sat_eq1 _ _).mpr HCTAlgebra.unit_absorb
    · exact hbcVariety_models_of_hbcAlgebra M e he

/-- Equivalence with the Cornish condition J presentation for HBCK-algebras. -/
theorem hbckVariety_models_iff_cornish (M : Type w) [S : impOneLanguage.Structure M] :
    hbckVariety.Models M ↔ hbckCornishVariety.Models M := by
  rw [hbckVariety_models_iff]
  refine ⟨fun ⟨inst, hS⟩ ↦ ?_, fun hM ↦ ?_⟩
  · rw [← hS]; let _ : HBCKAlgebra M := inst
    let _ : impOneLanguage.Structure M := impOneStructureOfOps M
    rw [Variety.models_iff, hbckCornishVariety_def]
    rintro e (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact (sat_eq1 _ _).mpr ImplicativeAlgebra.himp_self
    · exact (sat_eq1 _ _).mpr ImplicativeAlgebra.one_himp
    · exact (sat_eq3 _ _).mpr HBCAlgebra.compositionality
    · exact (sat_eq3 _ _).mpr HBCAlgebra.imp_comm
    · exact (sat_eq3 _ _).mpr HBCAlgebra.cond_exchange
    · exact (satisfiesEquation_fin2_iff _ _).mpr HBCKAlgebra.proj_axiom
    · exact sat_cornish_iff.mpr HBCKAlgebra.impV_comm
  · let _ : HImp M := himpOfImpOneStructure M; let _ : One M := oneOfImpOneStructure M
    have hS : impOneStructureOfOps M = S := @impOneStructureOfOps_extracted M S
    let _ : impOneLanguage.Structure M := impOneStructureOfOps M
    have hM' : @Variety.Models impOneLanguage hbckCornishVariety M (impOneStructureOfOps M) :=
      hS.symm ▸ hM
    obtain ⟨hRefl, hUnit, hB, hC, hMono⟩ := extract_bc hM' (Or.inl rfl) (Or.inr (Or.inl rfl))
      (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have hH : ∀ x y z : M, (x ⇨ y) ⇨ (x ⇨ z) = (y ⇨ x) ⇨ (y ⇨ z) :=
      (sat_eq3 _ _).mp (hM' _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    have hK : ∀ x y : M, x ⇨ (y ⇨ x) = 1 := (satisfiesEquation_fin2_iff _ _).mp
      (hM' _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    have hCorn := sat_cornish_iff.mp
      (hM' _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
    exact ⟨{ toHImp := himpOfImpOneStructure M, toOne := oneOfImpOneStructure M
             himp_self := hRefl, one_himp := hUnit
             imp_antisymm := fun {x y} hxy hyx ↦ by
               have hc := hCorn x y
               rwa [impV_def, impV_def, impClosure_eq_of_impLe hUnit hxy,
                 impClosure_eq_of_impLe hUnit hyx, impClosure_eq_of_impLe hUnit hxy] at hc
             imp_mono_right := hMono, cond_exchange := hH
             compositionality := hB, imp_comm := hC, proj_axiom := hK }, hS⟩

/-- Bundled class of MC-algebras in `Bundled.{w} impOneLanguage.Structure`. -/
def mcClass : Set (Bundled.{w} impOneLanguage.Structure) :=
  {A | ∃ inst : MCAlgebra A.α, @impOneStructureOfOps A.α inst.toHImp inst.toOne = A.str}
/-- Bundled class of MBC-algebras in `Bundled.{w} impOneLanguage.Structure`. -/
def mbcClass : Set (Bundled.{w} impOneLanguage.Structure) :=
  {A | ∃ inst : MBCAlgebra A.α, @impOneStructureOfOps A.α inst.toHImp inst.toOne = A.str}
/-- Bundled class of HBC-algebras in `Bundled.{w} impOneLanguage.Structure`. -/
def hbcClass : Set (Bundled.{w} impOneLanguage.Structure) :=
  {A | ∃ inst : HBCAlgebra A.α, @impOneStructureOfOps A.α inst.toHImp inst.toOne = A.str}
/-- Bundled class of HBCK-algebras in `Bundled.{w} impOneLanguage.Structure`. -/
def hbckClass : Set (Bundled.{w} impOneLanguage.Structure) :=
  {A | ∃ inst : HBCKAlgebra A.α, @impOneStructureOfOps A.α inst.toHImp inst.toOne = A.str}
/-- Bundled class of HCT-algebras in `Bundled.{w} impOneLanguage.Structure`. -/
def hctClass : Set (Bundled.{w} impOneLanguage.Structure) :=
  {A | ∃ inst : HCTAlgebra A.α, @impOneStructureOfOps A.α inst.toHImp inst.toOne = A.str}

/-- The class of MC-algebras forms an equational variety (`IsEquationalVariety`). -/
theorem isEquationalVariety_mcClass : IsEquationalVariety mcClass.{w} :=
  ⟨mcVariety.equations, Set.ext fun ⟨M, S⟩ ↦ (@mcVariety_models_iff M S).symm⟩
/-- The class of MBC-algebras forms an equational variety (`IsEquationalVariety`). -/
theorem isEquationalVariety_mbcClass : IsEquationalVariety mbcClass.{w} :=
  ⟨mbcVariety.equations, Set.ext fun ⟨M, S⟩ ↦ (@mbcVariety_models_iff M S).symm⟩
/-- The class of HBC-algebras forms an equational variety (`IsEquationalVariety`). -/
theorem isEquationalVariety_hbcClass : IsEquationalVariety hbcClass.{w} :=
  ⟨hbcVariety.equations, Set.ext fun ⟨M, S⟩ ↦ (@hbcVariety_models_iff M S).symm⟩
/-- The class of HBCK-algebras forms an equational variety (`IsEquationalVariety`). -/
theorem isEquationalVariety_hbckClass : IsEquationalVariety hbckClass.{w} :=
  ⟨hbckVariety.equations, Set.ext fun ⟨M, S⟩ ↦ (@hbckVariety_models_iff M S).symm⟩
/-- The class of HCT-algebras forms an equational variety (`IsEquationalVariety`). -/
theorem isEquationalVariety_hctClass : IsEquationalVariety hctClass.{w} :=
  ⟨hctVariety.equations, Set.ext fun ⟨M, S⟩ ↦ (@hctVariety_models_iff M S).symm⟩

end ImpOneVarieties

end FirstOrder.Language

/-! ### 7. Categorical Variety Equivalences -/

section CategoricalVarieties
open FirstOrder FirstOrder.Language

/-- A `(⇨, 1)`-algebra homomorphism preserving binary implication `⇨` and unit `1`. -/
@[ext]
structure ImpOneHom (M N : Type*) [HImp M] [One M] [HImp N] [One N] where
  /-- Underlying function `M → N`. -/ toFun : M → N
  /-- Preservation of binary implication `⇨`. -/
  map_himp' : ∀ x y : M, toFun (x ⇨ y) = toFun x ⇨ toFun y
  /-- Preservation of the distinguished constant `1`. -/ map_one' : toFun 1 = 1

namespace ImpOneHom

/-- Coerce an `ImpOneHom` to its underlying function. -/
instance instCoeFun {M N : Type*} [HImp M] [One M] [HImp N] [One N] :
    CoeFun (ImpOneHom M N) (fun _ ↦ M → N) := ⟨ImpOneHom.toFun⟩
/-- Preservation of `⇨` under an `ImpOneHom`. -/
@[simp, grind =] theorem map_himp {M N : Type*} [HImp M] [One M] [HImp N] [One N]
    (f : ImpOneHom M N) (x y : M) : f (x ⇨ y) = f x ⇨ f y := f.map_himp' x y
/-- Preservation of `1` under an `ImpOneHom`. -/
@[simp, grind =] theorem map_one {M N : Type*} [HImp M] [One M] [HImp N] [One N]
    (f : ImpOneHom M N) : f 1 = 1 := f.map_one'

/-- Identity `(⇨, 1)`-homomorphism. -/
def id (M : Type*) [HImp M] [One M] : ImpOneHom M M := ⟨_root_.id, fun _ _ ↦ rfl, rfl⟩
/-- Composition of `(⇨, 1)`-homomorphisms. -/
def comp {M N P : Type*} [HImp M] [One M] [HImp N] [One N] [HImp P] [One P]
    (g : ImpOneHom N P) (f : ImpOneHom M N) : ImpOneHom M P :=
  ⟨g.toFun ∘ f.toFun, fun x y ↦ by simp [Function.comp], by simp [Function.comp]⟩

/-- Convert an `ImpOneHom M N` into an `impOneLanguage`-homomorphism. -/
def toLHom {M N : Type*} [HImp M] [One M] [HImp N] [One N] (f : ImpOneHom M N) :
    @Language.Hom impOneLanguage M N (impOneStructureOfOps M) (impOneStructureOfOps N) :=
  @Language.Hom.mk impOneLanguage M N (impOneStructureOfOps M) (impOneStructureOfOps N) f.toFun
    (fun {n} op x ↦ match n, op with
      | _, ImpOneFunc.himp => f.map_himp (x 0) (x 1) | _, ImpOneFunc.one => f.map_one)
    (fun {_} r ↦ nomatch r)

/-- Convert an `impOneLanguage`-homomorphism into an `ImpOneHom` on extracted operations. -/
def ofLHom {M N : Type*} [impOneLanguage.Structure M] [impOneLanguage.Structure N]
    (f : M →[impOneLanguage] N) :
    @ImpOneHom M N (himpOfImpOneStructure M) (oneOfImpOneStructure M)
      (himpOfImpOneStructure N) (oneOfImpOneStructure N) :=
  @ImpOneHom.mk M N (himpOfImpOneStructure M) (oneOfImpOneStructure M)
    (himpOfImpOneStructure N) (oneOfImpOneStructure N) (fun x ↦ f x)
    (fun x y ↦ by
      have h := f.map_fun (L := impOneLanguage) ImpOneFunc.himp ![x, y]
      rwa [show (f ∘ ![x, y]) = ![f x, f y] by funext k; fin_cases k <;> rfl] at h)
    (by
      have h := f.map_fun (L := impOneLanguage) ImpOneFunc.one Fin.elim0
      rwa [show (f ∘ Fin.elim0) = Fin.elim0 from Subsingleton.elim _ _] at h)

/-- Canonical `impOneLanguage`-homomorphism from `impOneStructureOfOps` on extracted operations to
the original `impOneLanguage.Structure`. -/
def counitHom {M : Type w} [S : impOneLanguage.Structure M] :
    @Language.Hom impOneLanguage M M
      (@impOneStructureOfOps M (himpOfImpOneStructure M) (oneOfImpOneStructure M)) S :=
  @Language.Hom.mk impOneLanguage M M
    (@impOneStructureOfOps M (himpOfImpOneStructure M) (oneOfImpOneStructure M)) S _root_.id
    (by rw [@impOneStructureOfOps_extracted M S]; exact fun _ _ ↦ rfl) (fun {_} r ↦ nomatch r)

/-- Inverse of `counitHom`. -/
def counitInv {M : Type w} [S : impOneLanguage.Structure M] :
    @Language.Hom impOneLanguage M M
      S (@impOneStructureOfOps M (himpOfImpOneStructure M) (oneOfImpOneStructure M)) :=
  @Language.Hom.mk impOneLanguage M M
    S (@impOneStructureOfOps M (himpOfImpOneStructure M) (oneOfImpOneStructure M)) _root_.id
    (by rw [@impOneStructureOfOps_extracted M S]; exact fun _ _ ↦ rfl) (fun {_} r ↦ nomatch r)

/-- Canonical `Variety.ModelCat` isomorphism identifying `impOneStructureOfOps` on extracted
operations with the ambient model object `X`. -/
def modelSelfIso {V : impOneLanguage.Variety} (X : Variety.ModelCat.{0, 0, w} V) :
    @Variety.ModelCat.of impOneLanguage V X
      (@impOneStructureOfOps X (himpOfImpOneStructure X) (oneOfImpOneStructure X))
      ((@impOneStructureOfOps_extracted X X.str).symm ▸ X.models_variety) ≅ X :=
  ⟨@Quasivariety.ModelCat.ofHom _ _ (@Variety.ModelCat.of impOneLanguage V X
      (@impOneStructureOfOps X (himpOfImpOneStructure X) (oneOfImpOneStructure X))
      ((@impOneStructureOfOps_extracted X X.str).symm ▸ X.models_variety)) X (@counitHom X X.str),
   @Quasivariety.ModelCat.ofHom _ _ X (@Variety.ModelCat.of impOneLanguage V X
      (@impOneStructureOfOps X (himpOfImpOneStructure X) (oneOfImpOneStructure X))
      ((@impOneStructureOfOps_extracted X X.str).symm ▸ X.models_variety)) (@counitInv X X.str),
   Quasivariety.ModelCat.hom_ext fun _ ↦ rfl, Quasivariety.ModelCat.hom_ext fun _ ↦ rfl⟩

end ImpOneHom

/-- Concrete category of bundled `MCAlgebra`s and `(⇨, 1)`-homomorphisms in universe `w`. -/
structure MCAlgCat : Type (w + 1) where
  /-- Underlying carrier type. -/ carrier : Type w
  /-- `MCAlgebra` structure on `carrier`. -/ [str : MCAlgebra carrier]
attribute [instance] MCAlgCat.str

namespace MCAlgCat
/-- Coerce an object of `MCAlgCat` to its underlying carrier type. -/
instance instCoeSort : CoeSort MCAlgCat.{w} (Type w) := ⟨MCAlgCat.carrier⟩
/-- Wrap an `MCAlgebra` carrier as an object of `MCAlgCat`. -/
def of (M : Type w) [MCAlgebra M] : MCAlgCat.{w} := ⟨M⟩
/-- Category structure on `MCAlgCat` with `ImpOneHom` morphisms. -/
instance instCategory : Category.{w} MCAlgCat.{w} where
  Hom A B := ImpOneHom A B; id A := ImpOneHom.id A; comp f g := g.comp f
  id_comp _ := ImpOneHom.ext rfl; comp_id _ := ImpOneHom.ext rfl; assoc _ _ _ := ImpOneHom.ext rfl
/-- Categorical equivalence `MCAlgCat.{w} ≌ Variety.ModelCat.{0, 0, w} mcVariety`. -/
def equivModelCat : MCAlgCat.{w} ≌ Variety.ModelCat.{0, 0, w} mcVariety where
  functor :=
    { obj := fun A ↦ @Variety.ModelCat.of impOneLanguage mcVariety A (impOneStructureOfOps A)
        (mcVariety_models_of_mcAlgebra A)
      map := fun f ↦ Quasivariety.ModelCat.ofHom f.toLHom
      map_id := fun _ ↦ Quasivariety.ModelCat.hom_ext fun _ ↦ rfl
      map_comp := fun _ _ ↦ Quasivariety.ModelCat.hom_ext fun _ ↦ rfl }
  inverse :=
    { obj := fun X ↦ @of X (mcAlgebraOfModels X X.models_variety)
      map := fun {X Y} f ↦ @ImpOneHom.ofLHom X Y X.str Y.str f.hom
      map_id := fun _ ↦ ImpOneHom.ext rfl, map_comp := fun _ _ ↦ ImpOneHom.ext rfl }
  unitIso := NatIso.ofComponents
    (fun _ ↦ ⟨⟨id, fun _ _ ↦ rfl, rfl⟩, ⟨id, fun _ _ ↦ rfl, rfl⟩,
      ImpOneHom.ext rfl, ImpOneHom.ext rfl⟩) (fun _ ↦ ImpOneHom.ext rfl)
  counitIso := NatIso.ofComponents ImpOneHom.modelSelfIso
    (fun _ ↦ Quasivariety.ModelCat.hom_ext fun _ ↦ rfl)
  functor_unitIso_comp _ := Quasivariety.ModelCat.hom_ext fun _ ↦ rfl
end MCAlgCat

/-- Concrete category of bundled `MBCAlgebra`s and `(⇨, 1)`-homomorphisms in universe `w`. -/
structure MBCAlgCat : Type (w + 1) where
  /-- Underlying carrier type. -/ carrier : Type w
  /-- `MBCAlgebra` structure on `carrier`. -/ [str : MBCAlgebra carrier]
attribute [instance] MBCAlgCat.str

namespace MBCAlgCat
/-- Coerce an object of `MBCAlgCat` to its underlying carrier type. -/
instance instCoeSort : CoeSort MBCAlgCat.{w} (Type w) := ⟨MBCAlgCat.carrier⟩
/-- Wrap an `MBCAlgebra` carrier as an object of `MBCAlgCat`. -/
def of (M : Type w) [MBCAlgebra M] : MBCAlgCat.{w} := ⟨M⟩
/-- Category structure on `MBCAlgCat` with `ImpOneHom` morphisms. -/
instance instCategory : Category.{w} MBCAlgCat.{w} where
  Hom A B := ImpOneHom A B; id A := ImpOneHom.id A; comp f g := g.comp f
  id_comp _ := ImpOneHom.ext rfl; comp_id _ := ImpOneHom.ext rfl; assoc _ _ _ := ImpOneHom.ext rfl
/-- Categorical equivalence `MBCAlgCat.{w} ≌ Variety.ModelCat.{0, 0, w} mbcVariety`. -/
def equivModelCat : MBCAlgCat.{w} ≌ Variety.ModelCat.{0, 0, w} mbcVariety :=
  CategoryTheory.Equivalence.trans
    { functor := { obj := fun A ↦ MCAlgCat.of A, map := fun f ↦ f,
                   map_id := fun _ ↦ rfl, map_comp := fun _ _ ↦ rfl }
      inverse := { obj := fun A ↦ @of A (MCAlgebra.toMBCAlgebra A), map := fun f ↦ f,
                   map_id := fun _ ↦ rfl, map_comp := fun _ _ ↦ rfl }
      unitIso := NatIso.ofComponents
        (fun _ ↦ ⟨⟨id, fun _ _ ↦ rfl, rfl⟩, ⟨id, fun _ _ ↦ rfl, rfl⟩,
          ImpOneHom.ext rfl, ImpOneHom.ext rfl⟩) (fun _ ↦ ImpOneHom.ext rfl)
      counitIso := NatIso.ofComponents
        (fun _ ↦ ⟨⟨id, fun _ _ ↦ rfl, rfl⟩, ⟨id, fun _ _ ↦ rfl, rfl⟩,
          ImpOneHom.ext rfl, ImpOneHom.ext rfl⟩) (fun _ ↦ ImpOneHom.ext rfl)
      functor_unitIso_comp := fun _ ↦ ImpOneHom.ext rfl }
    MCAlgCat.equivModelCat
end MBCAlgCat

/-- Concrete category of bundled `HBCAlgebra`s and `(⇨, 1)`-homomorphisms in universe `w`. -/
structure HBCAlgCat : Type (w + 1) where
  /-- Underlying carrier type. -/ carrier : Type w
  /-- `HBCAlgebra` structure on `carrier`. -/ [str : HBCAlgebra carrier]
attribute [instance] HBCAlgCat.str

namespace HBCAlgCat
/-- Coerce an object of `HBCAlgCat` to its underlying carrier type. -/
instance instCoeSort : CoeSort HBCAlgCat.{w} (Type w) := ⟨HBCAlgCat.carrier⟩
/-- Wrap an `HBCAlgebra` carrier as an object of `HBCAlgCat`. -/
def of (M : Type w) [HBCAlgebra M] : HBCAlgCat.{w} := ⟨M⟩
/-- Category structure on `HBCAlgCat` with `ImpOneHom` morphisms. -/
instance instCategory : Category.{w} HBCAlgCat.{w} where
  Hom A B := ImpOneHom A B; id A := ImpOneHom.id A; comp f g := g.comp f
  id_comp _ := ImpOneHom.ext rfl; comp_id _ := ImpOneHom.ext rfl; assoc _ _ _ := ImpOneHom.ext rfl
/-- Categorical equivalence `HBCAlgCat.{w} ≌ Variety.ModelCat.{0, 0, w} hbcVariety`. -/
def equivModelCat : HBCAlgCat.{w} ≌ Variety.ModelCat.{0, 0, w} hbcVariety where
  functor :=
    { obj := fun A ↦ @Variety.ModelCat.of impOneLanguage hbcVariety A (impOneStructureOfOps A)
        (hbcVariety_models_of_hbcAlgebra A)
      map := fun f ↦ Quasivariety.ModelCat.ofHom f.toLHom
      map_id := fun _ ↦ Quasivariety.ModelCat.hom_ext fun _ ↦ rfl
      map_comp := fun _ _ ↦ Quasivariety.ModelCat.hom_ext fun _ ↦ rfl }
  inverse :=
    { obj := fun X ↦ @of X (hbcAlgebraOfModels X X.models_variety)
      map := fun {X Y} f ↦ @ImpOneHom.ofLHom X Y X.str Y.str f.hom
      map_id := fun _ ↦ ImpOneHom.ext rfl, map_comp := fun _ _ ↦ ImpOneHom.ext rfl }
  unitIso := NatIso.ofComponents
    (fun _ ↦ ⟨⟨id, fun _ _ ↦ rfl, rfl⟩, ⟨id, fun _ _ ↦ rfl, rfl⟩,
      ImpOneHom.ext rfl, ImpOneHom.ext rfl⟩) (fun _ ↦ ImpOneHom.ext rfl)
  counitIso := NatIso.ofComponents ImpOneHom.modelSelfIso
    (fun _ ↦ Quasivariety.ModelCat.hom_ext fun _ ↦ rfl)
  functor_unitIso_comp _ := Quasivariety.ModelCat.hom_ext fun _ ↦ rfl
end HBCAlgCat

/-- Concrete category of bundled `HBCKAlgebra`s and `(⇨, 1)`-homomorphisms in universe `w`. -/
structure HBCKAlgCat : Type (w + 1) where
  /-- Underlying carrier type. -/ carrier : Type w
  /-- `HBCKAlgebra` structure on `carrier`. -/ [str : HBCKAlgebra carrier]
attribute [instance] HBCKAlgCat.str

namespace HBCKAlgCat
/-- Coerce an object of `HBCKAlgCat` to its underlying carrier type. -/
instance instCoeSort : CoeSort HBCKAlgCat.{w} (Type w) := ⟨HBCKAlgCat.carrier⟩
/-- Wrap an `HBCKAlgebra` carrier as an object of `HBCKAlgCat`. -/
def of (M : Type w) [HBCKAlgebra M] : HBCKAlgCat.{w} := ⟨M⟩
/-- Category structure on `HBCKAlgCat` with `ImpOneHom` morphisms. -/
instance instCategory : Category.{w} HBCKAlgCat.{w} where
  Hom A B := ImpOneHom A B; id A := ImpOneHom.id A; comp f g := g.comp f
  id_comp _ := ImpOneHom.ext rfl; comp_id _ := ImpOneHom.ext rfl; assoc _ _ _ := ImpOneHom.ext rfl
/-- Categorical equivalence `HBCKAlgCat.{w} ≌ Variety.ModelCat.{0, 0, w} hbckVariety`. -/
def equivModelCat : HBCKAlgCat.{w} ≌ Variety.ModelCat.{0, 0, w} hbckVariety where
  functor :=
    { obj := fun A ↦ @Variety.ModelCat.of impOneLanguage hbckVariety A (impOneStructureOfOps A)
        ((@hbckVariety_models_iff A (impOneStructureOfOps A)).mpr ⟨A.str, rfl⟩)
      map := fun f ↦ Quasivariety.ModelCat.ofHom f.toLHom
      map_id := fun _ ↦ Quasivariety.ModelCat.hom_ext fun _ ↦ rfl
      map_comp := fun _ _ ↦ Quasivariety.ModelCat.hom_ext fun _ ↦ rfl }
  inverse :=
    { obj := fun X ↦ @of X (hbckAlgebraOfModels X X.models_variety)
      map := fun {X Y} f ↦ @ImpOneHom.ofLHom X Y X.str Y.str f.hom
      map_id := fun _ ↦ ImpOneHom.ext rfl, map_comp := fun _ _ ↦ ImpOneHom.ext rfl }
  unitIso := NatIso.ofComponents
    (fun _ ↦ ⟨⟨id, fun _ _ ↦ rfl, rfl⟩, ⟨id, fun _ _ ↦ rfl, rfl⟩,
      ImpOneHom.ext rfl, ImpOneHom.ext rfl⟩) (fun _ ↦ ImpOneHom.ext rfl)
  counitIso := NatIso.ofComponents ImpOneHom.modelSelfIso
    (fun _ ↦ Quasivariety.ModelCat.hom_ext fun _ ↦ rfl)
  functor_unitIso_comp _ := Quasivariety.ModelCat.hom_ext fun _ ↦ rfl
end HBCKAlgCat

/-- Non-degenerate intended-domain witnesses inhabiting `MCAlgCat`, `MBCAlgCat`, `HBCAlgCat`,
and `HBCKAlgCat` (`GroupAsImp (Multiplicative ℤ)`, `HeytingAsMul (Fin 3)`, and `NegIntHoop`). -/
theorem impOneAlgCats_inhabited_witnesses :
    Nontrivial (MCAlgCat.of (GroupAsImp (Multiplicative ℤ))) ∧
    Nontrivial (MBCAlgCat.of (GroupAsImp (Multiplicative ℤ))) ∧
    Nontrivial (HBCAlgCat.of (HeytingAsMul (Fin 3))) ∧
    Nontrivial (HBCKAlgCat.of NegIntHoop) :=
  ⟨show Nontrivial (GroupAsImp (Multiplicative ℤ)) from inferInstance,
   show Nontrivial (GroupAsImp (Multiplicative ℤ)) from inferInstance,
   show Nontrivial (HeytingAsMul (Fin 3)) from inferInstance,
   show Nontrivial NegIntHoop from inferInstance⟩

end CategoricalVarieties

end
