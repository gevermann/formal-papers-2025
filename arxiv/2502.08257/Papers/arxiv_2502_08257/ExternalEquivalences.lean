module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Carrara, Michele Pra Baldi,
   "The external version of a subclassical logic", arXiv:2502.08257,
   https://arxiv.org/abs/2502.08257v1, DOI: https://doi.org/10.1017/s1755020325100993. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08257.SubclassicalAlgebras
public import Papers.arxiv_2502_08257.KleeneConucleus

/-!
# External Equivalences and Concrete Section 4 Instantiations

Mutual term definability and exact deductive equivalences `Ł₃ ↔ K₃ᵉ` and `J₃ ↔ LPᵉ`, together
with concrete instantiations of `K₄ ∈ Alg(K₃)` and the Kleene-type Boolean conucleus criterion
(`0 ∨ ½ ≠ 0`) on `K₃`, `LP`, `B`, `PWK`, `RM₃` plus the `S₃` boundary check (`0 ∨ ½ = 0`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), following Carrara and Pra
Baldi, *The external version of a subclassical logic* (`arXiv:2502.08257v1`).

## Main declarations

- `l3ToK3e`, `k3eToL3`, `deductivelyEquivWith_logicL3_externalLogic_matK3`,
  `isDeductivelyEquiv_logicL3_externalLogic_matK3`,
  `deductivelyEquivWith_logicJ3_externalLogic_matLP`,
  `isDeductivelyEquiv_logicJ3_externalLogic_matLP`: equivalences `Ł₃ ↔ K₃ᵉ` and `J₃ ↔ LPᵉ`.
- `k4_mem_algClass_logicK3`, `not_admitsCompleteBooleanConucleus_k4_matK3`,
  `not_admitsExternalStructure_k4_matK3`: four-element Kleene chain `K₄` for `K₃`.
- `semOr_zeroVal_halfVal_ne_mat*`, `admitsExternalStructure_iff_booleanConucleus_mat*`
  (`matK3`, `matLP`, `matB`, `matPWK`, `matRM3`) and `semOr_zeroVal_halfVal_eq_zeroVal_matS`,
  `semOr_zeroVal_halfVal_eq_zeroVal_matSt`: `0 ∨ ½ ≠ 0` instantiations and `S₃` boundary check.

## Source correspondence

- `main.tex` (`arXiv:2502.08257v1`): Section 3, Example 4.9, and
  Theorem 4.11.
-/

public section

universe uV

namespace Papers.arxiv_2502_08257

open FirstOrder Language LogicalMatrix
open CategoryTheory (Bundled)

/-! ### 1. Mutual Term Definability and Exact Equivalences `Ł₃ ↔ K₃ᵉ` and `J₃ ↔ LPᵉ` -/

section ExternalEquivalences

/-- Translates `ImpPropLang` formulas (`Ł₃`/`J₃`) into `(ExternalLang classicalPropLang)` formulas
(`K₃ᵉ`/`LPᵉ`) by defining `x → y := (Δ₀ x ∨ (Δ_{½} x ∧ ((Δ_{½} y ∨ Δ₁ y) ∨ x))) ∨ (Δ₁ x ∧ y)`. -/
@[expose] def l3ToK3e {Var : Type uV} :
    ImpPropLang.Term Var → (ExternalLang classicalPropLang).Term Var
  | .var x => Term.var x
  | .func .andSym ts =>
    fragAnd (externalClassicalHom (LHom.id _)) (l3ToK3e (ts 0)) (l3ToK3e (ts 1))
  | .func .orSym ts =>
    fragOr (externalClassicalHom (LHom.id _)) (l3ToK3e (ts 0)) (l3ToK3e (ts 1))
  | .func .impSym ts =>
    let ge := externalClassicalHom (LHom.id classicalPropLang)
    fragOr ge
      (fragOr ge (extDeltaZero (LHom.id _) (l3ToK3e (ts 0)))
        (fragAnd ge (extDeltaHalf (LHom.id _) (l3ToK3e (ts 0)))
          (fragOr ge
            (fragOr ge (extDeltaHalf (LHom.id _) (l3ToK3e (ts 1))) (extDeltaOne (l3ToK3e (ts 1))))
            (l3ToK3e (ts 0)))))
      (fragAnd ge (extDeltaOne (l3ToK3e (ts 0))) (l3ToK3e (ts 1)))
  | .func .negSym ts => fragNeg (externalClassicalHom (LHom.id _)) (l3ToK3e (ts 0))

/-- Definitional equation for `l3ToK3e`. -/
theorem l3ToK3e_def {Var : Type uV} (φ : ImpPropLang.Term Var) :
    l3ToK3e φ = match φ with
      | .var x => Term.var x
      | .func .andSym ts =>
        fragAnd (externalClassicalHom (LHom.id _)) (l3ToK3e (ts 0)) (l3ToK3e (ts 1))
      | .func .orSym ts =>
        fragOr (externalClassicalHom (LHom.id _)) (l3ToK3e (ts 0)) (l3ToK3e (ts 1))
      | .func .impSym ts =>
        let ge := externalClassicalHom (LHom.id classicalPropLang)
        fragOr ge
          (fragOr ge (extDeltaZero (LHom.id _) (l3ToK3e (ts 0)))
            (fragAnd ge (extDeltaHalf (LHom.id _) (l3ToK3e (ts 0)))
              (fragOr ge
                (fragOr ge (extDeltaHalf (LHom.id _) (l3ToK3e (ts 1)))
                  (extDeltaOne (l3ToK3e (ts 1))))
                (l3ToK3e (ts 0)))))
          (fragAnd ge (extDeltaOne (l3ToK3e (ts 0))) (l3ToK3e (ts 1)))
      | .func .negSym ts => fragNeg (externalClassicalHom (LHom.id _)) (l3ToK3e (ts 0)) := by
  cases φ with | var _ => rfl | func f _ => cases f <;> rfl

@[simp] theorem l3ToK3e_var {Var : Type uV} (x : Var) : l3ToK3e (Term.var x) = Term.var x := rfl
@[simp] theorem l3ToK3e_func_andSym {Var : Type uV} (ts : Fin 2 → ImpPropLang.Term Var) :
    l3ToK3e (Term.func ImpPropFunc.andSym ts) =
      fragAnd (externalClassicalHom (LHom.id _)) (l3ToK3e (ts 0)) (l3ToK3e (ts 1)) := rfl
@[simp] theorem l3ToK3e_func_orSym {Var : Type uV} (ts : Fin 2 → ImpPropLang.Term Var) :
    l3ToK3e (Term.func ImpPropFunc.orSym ts) =
      fragOr (externalClassicalHom (LHom.id _)) (l3ToK3e (ts 0)) (l3ToK3e (ts 1)) := rfl
@[simp] theorem l3ToK3e_func_impSym {Var : Type uV} (ts : Fin 2 → ImpPropLang.Term Var) :
    l3ToK3e (Term.func ImpPropFunc.impSym ts) =
      let ge := externalClassicalHom (LHom.id classicalPropLang)
      fragOr ge
        (fragOr ge (extDeltaZero (LHom.id _) (l3ToK3e (ts 0)))
          (fragAnd ge (extDeltaHalf (LHom.id _) (l3ToK3e (ts 0)))
            (fragOr ge
              (fragOr ge (extDeltaHalf (LHom.id _) (l3ToK3e (ts 1)))
                (extDeltaOne (l3ToK3e (ts 1))))
              (l3ToK3e (ts 0)))))
        (fragAnd ge (extDeltaOne (l3ToK3e (ts 0))) (l3ToK3e (ts 1))) := rfl
@[simp] theorem l3ToK3e_func_negSym {Var : Type uV} (ts : Fin 1 → ImpPropLang.Term Var) :
    l3ToK3e (Term.func ImpPropFunc.negSym ts) =
      fragNeg (externalClassicalHom (LHom.id _)) (l3ToK3e (ts 0)) := rfl
@[simp] theorem l3ToK3e_impPropAnd {Var : Type uV} (φ ψ : ImpPropLang.Term Var) :
    l3ToK3e (impPropAnd φ ψ) =
      fragAnd (externalClassicalHom (LHom.id _)) (l3ToK3e φ) (l3ToK3e ψ) := rfl
@[simp] theorem l3ToK3e_impPropOr {Var : Type uV} (φ ψ : ImpPropLang.Term Var) :
    l3ToK3e (impPropOr φ ψ) =
      fragOr (externalClassicalHom (LHom.id _)) (l3ToK3e φ) (l3ToK3e ψ) := rfl
@[simp] theorem l3ToK3e_impPropImp {Var : Type uV} (φ ψ : ImpPropLang.Term Var) :
    l3ToK3e (impPropImp φ ψ) =
      let ge := externalClassicalHom (LHom.id classicalPropLang)
      fragOr ge
        (fragOr ge (extDeltaZero (LHom.id _) (l3ToK3e φ))
          (fragAnd ge (extDeltaHalf (LHom.id _) (l3ToK3e φ))
            (fragOr ge
              (fragOr ge (extDeltaHalf (LHom.id _) (l3ToK3e ψ)) (extDeltaOne (l3ToK3e ψ)))
              (l3ToK3e φ))))
        (fragAnd ge (extDeltaOne (l3ToK3e φ)) (l3ToK3e ψ)) := rfl
@[simp] theorem l3ToK3e_impPropNeg {Var : Type uV} (φ : ImpPropLang.Term Var) :
    l3ToK3e (impPropNeg φ) = fragNeg (externalClassicalHom (LHom.id _)) (l3ToK3e φ) := rfl

/-- Translates `(ExternalLang classicalPropLang)` formulas (`K₃ᵉ`/`LPᵉ`) into `ImpPropLang`
formulas (`Ł₃`/`J₃`) by defining `Δ₁ x := ¬(x → ¬x)`. -/
@[expose] def k3eToL3 {Var : Type uV} :
    (ExternalLang classicalPropLang).Term Var → ImpPropLang.Term Var
  | .var x => Term.var x
  | .func (.base .andSym) ts => impPropAnd (k3eToL3 (ts 0)) (k3eToL3 (ts 1))
  | .func (.base .orSym) ts => impPropOr (k3eToL3 (ts 0)) (k3eToL3 (ts 1))
  | .func (.base .negSym) ts => impPropNeg (k3eToL3 (ts 0))
  | .func .deltaOneSym ts =>
    impPropNeg (impPropImp (k3eToL3 (ts 0)) (impPropNeg (k3eToL3 (ts 0))))

/-- Definitional equation for `k3eToL3`. -/
theorem k3eToL3_def {Var : Type uV} (ψ : (ExternalLang classicalPropLang).Term Var) :
    k3eToL3 ψ = match ψ with
      | .var x => Term.var x
      | .func (.base .andSym) ts => impPropAnd (k3eToL3 (ts 0)) (k3eToL3 (ts 1))
      | .func (.base .orSym) ts => impPropOr (k3eToL3 (ts 0)) (k3eToL3 (ts 1))
      | .func (.base .negSym) ts => impPropNeg (k3eToL3 (ts 0))
      | .func .deltaOneSym ts =>
        impPropNeg (impPropImp (k3eToL3 (ts 0)) (impPropNeg (k3eToL3 (ts 0)))) := by
  cases ψ with
  | var _ => rfl
  | func f _ => cases f with | base g => cases g <;> rfl | deltaOneSym => rfl

@[simp] theorem k3eToL3_var {Var : Type uV} (x : Var) : k3eToL3 (Term.var x) = Term.var x := rfl
@[simp] theorem k3eToL3_func_andSym {Var : Type uV}
    (ts : Fin 2 → (ExternalLang classicalPropLang).Term Var) :
    k3eToL3 (Term.func (ExternalFunc.base ClassicalPropFunc.andSym) ts) =
      impPropAnd (k3eToL3 (ts 0)) (k3eToL3 (ts 1)) := rfl
@[simp] theorem k3eToL3_func_orSym {Var : Type uV}
    (ts : Fin 2 → (ExternalLang classicalPropLang).Term Var) :
    k3eToL3 (Term.func (ExternalFunc.base ClassicalPropFunc.orSym) ts) =
      impPropOr (k3eToL3 (ts 0)) (k3eToL3 (ts 1)) := rfl
@[simp] theorem k3eToL3_func_negSym {Var : Type uV}
    (ts : Fin 1 → (ExternalLang classicalPropLang).Term Var) :
    k3eToL3 (Term.func (ExternalFunc.base ClassicalPropFunc.negSym) ts) =
      impPropNeg (k3eToL3 (ts 0)) := rfl
@[simp] theorem k3eToL3_func_deltaOneSym {Var : Type uV}
    (ts : Fin 1 → (ExternalLang classicalPropLang).Term Var) :
    k3eToL3 (Term.func ExternalFunc.deltaOneSym ts) =
      impPropNeg (impPropImp (k3eToL3 (ts 0)) (impPropNeg (k3eToL3 (ts 0)))) := rfl
@[simp] theorem k3eToL3_fragAnd {Var : Type uV}
    (φ ψ : (ExternalLang classicalPropLang).Term Var) :
    k3eToL3 (fragAnd (externalClassicalHom (LHom.id _)) φ ψ) =
      impPropAnd (k3eToL3 φ) (k3eToL3 ψ) := rfl
@[simp] theorem k3eToL3_fragOr {Var : Type uV}
    (φ ψ : (ExternalLang classicalPropLang).Term Var) :
    k3eToL3 (fragOr (externalClassicalHom (LHom.id _)) φ ψ) =
      impPropOr (k3eToL3 φ) (k3eToL3 ψ) := rfl
@[simp] theorem k3eToL3_fragNeg {Var : Type uV}
    (φ : (ExternalLang classicalPropLang).Term Var) :
    k3eToL3 (fragNeg (externalClassicalHom (LHom.id _)) φ) = impPropNeg (k3eToL3 φ) := rfl
@[simp] theorem k3eToL3_extDeltaOne {Var : Type uV}
    (φ : (ExternalLang classicalPropLang).Term Var) :
    k3eToL3 (extDeltaOne φ) =
      impPropNeg (impPropImp (k3eToL3 φ) (impPropNeg (k3eToL3 φ))) := rfl

private noncomputable abbrev extEquiv (M₂ : classicalPropLang.LogicalMatrix.{0, 0, 0})
    (hM₂ : IsSubclassicalMatrix (LHom.id _) M₂) :
    ThreeVal ≃ externalMatrix M₂ (LHom.id _) hM₂ :=
  threeValEquiv (externalMatrix M₂ (LHom.id _) hM₂) (externalClassicalHom (LHom.id _))
    (isSubclassicalMatrix_externalMatrix M₂ _ hM₂)

private lemma realize_l3ToK3e_ext (M₂ : classicalPropLang.LogicalMatrix.{0, 0, 0})
    (hM₂ : IsSubclassicalMatrix (LHom.id _) M₂)
    (hAnd : ∀ a b : ThreeVal, semAnd (externalClassicalHom (LHom.id _))
      (extEquiv M₂ hM₂ a) (extEquiv M₂ hM₂ b) = extEquiv M₂ hM₂ (skAnd a b))
    (hOr : ∀ a b : ThreeVal, semOr (externalClassicalHom (LHom.id _))
      (extEquiv M₂ hM₂ a) (extEquiv M₂ hM₂ b) = extEquiv M₂ hM₂ (skOr a b))
    {Var : Type uV} (φ : ImpPropLang.Term Var) (v : Var → ThreeVal) :
    (l3ToK3e φ).realize (fun z ↦ extEquiv M₂ hM₂ (v z)) =
      extEquiv M₂ hM₂ (φ.realize fun z ↦ L3Val.ofVal (v z)).val := by
  have hd := semDeltaOne_threeValEquiv_externalMatrix M₂ (LHom.id _) hM₂
  have hn := semNeg_threeValEquiv (externalMatrix M₂ (LHom.id _) hM₂)
    (externalClassicalHom (LHom.id _)) (isSubclassicalMatrix_externalMatrix M₂ _ hM₂)
  induction φ with
  | var x => rfl
  | func f ts ih =>
    cases f with
    | andSym => simp only [l3ToK3e_func_andSym, realize_fragAnd, ih 0, ih 1, hAnd]; rfl
    | orSym => simp only [l3ToK3e_func_orSym, realize_fragOr, ih 0, ih 1, hOr]; rfl
    | negSym => simp only [l3ToK3e_func_negSym, realize_fragNeg, ih 0, hn]; rfl
    | impSym =>
      simp only [l3ToK3e_func_impSym, realize_fragOr, realize_fragAnd, realize_extDeltaZero,
        realize_extDeltaHalf, realize_extDeltaOne, ih 0, ih 1, hn, hd, hOr, hAnd]
      refine congrArg (extEquiv M₂ hM₂) ?_
      change _ = l3Imp ((ts 0).realize fun z ↦ L3Val.ofVal (v z)).val
        ((ts 1).realize fun z ↦ L3Val.ofVal (v z)).val
      cases ((ts 0).realize fun z ↦ L3Val.ofVal (v z)).val <;>
        cases ((ts 1).realize fun z ↦ L3Val.ofVal (v z)).val <;> decide

private lemma realize_k3eToL3_ext (M₂ : classicalPropLang.LogicalMatrix.{0, 0, 0})
    (hM₂ : IsSubclassicalMatrix (LHom.id _) M₂)
    (hAnd : ∀ a b : ThreeVal, semAnd (externalClassicalHom (LHom.id _))
      (extEquiv M₂ hM₂ a) (extEquiv M₂ hM₂ b) = extEquiv M₂ hM₂ (skAnd a b))
    (hOr : ∀ a b : ThreeVal, semOr (externalClassicalHom (LHom.id _))
      (extEquiv M₂ hM₂ a) (extEquiv M₂ hM₂ b) = extEquiv M₂ hM₂ (skOr a b))
    {Var : Type uV} (ψ : (ExternalLang classicalPropLang).Term Var) (v : Var → ThreeVal) :
    (k3eToL3 ψ).realize (fun z ↦ L3Val.ofVal (v z)) =
      L3Val.ofVal ((extEquiv M₂ hM₂).symm (ψ.realize fun z ↦ extEquiv M₂ hM₂ (v z))) := by
  have hd := semDeltaOne_threeValEquiv_externalMatrix M₂ (LHom.id _) hM₂
  have hn := semNeg_threeValEquiv (externalMatrix M₂ (LHom.id _) hM₂)
    (externalClassicalHom (LHom.id _)) (isSubclassicalMatrix_externalMatrix M₂ _ hM₂)
  let w : Var → externalMatrix M₂ (LHom.id _) hM₂ := fun z ↦ extEquiv M₂ hM₂ (v z)
  have h2 : ∀ ts : Fin 2 → (ExternalLang classicalPropLang).Term Var,
      (fun i : Fin 2 ↦ (ts i).realize w) = ![(ts 0).realize w, (ts 1).realize w] := fun ts ↦
    funext fun i ↦ Fin.cases rfl (fun j ↦ by rw [Fin.eq_zero j]; rfl) i
  have h1 : ∀ ts : Fin 1 → (ExternalLang classicalPropLang).Term Var,
      (fun i : Fin 1 ↦ (ts i).realize w) = ![(ts 0).realize w] := fun ts ↦
    funext fun i ↦ by rw [Fin.eq_zero i]; rfl
  induction ψ with
  | var x => exact congrArg L3Val.ofVal ((extEquiv M₂ hM₂).symm_apply_apply (v x)).symm
  | func f ts ih =>
    cases f with
    | base g =>
      cases g with
      | andSym =>
        simp only [k3eToL3_func_andSym, realize_impPropAnd, ih 0, ih 1, L3Val.semAnd_eq]
        change _ = L3Val.ofVal ((extEquiv M₂ hM₂).symm (Term.realize w (Term.func
          (ExternalFunc.base ClassicalPropFunc.andSym) ts)))
        rw [Term.realize_func, h2 ts]
        change _ = L3Val.ofVal ((extEquiv M₂ hM₂).symm
          (semAnd (externalClassicalHom (LHom.id _)) ((ts 0).realize w) ((ts 1).realize w)))
        generalize hx : (extEquiv M₂ hM₂).symm ((ts 0).realize w) = x
        generalize hy : (extEquiv M₂ hM₂).symm ((ts 1).realize w) = y
        rw [← (extEquiv M₂ hM₂).apply_symm_apply ((ts 0).realize w), hx,
          ← (extEquiv M₂ hM₂).apply_symm_apply ((ts 1).realize w), hy,
          hAnd, Equiv.symm_apply_apply]
      | orSym =>
        simp only [k3eToL3_func_orSym, realize_impPropOr, ih 0, ih 1, L3Val.semOr_eq]
        change _ = L3Val.ofVal ((extEquiv M₂ hM₂).symm (Term.realize w (Term.func
          (ExternalFunc.base ClassicalPropFunc.orSym) ts)))
        rw [Term.realize_func, h2 ts]
        change _ = L3Val.ofVal ((extEquiv M₂ hM₂).symm
          (semOr (externalClassicalHom (LHom.id _)) ((ts 0).realize w) ((ts 1).realize w)))
        generalize hx : (extEquiv M₂ hM₂).symm ((ts 0).realize w) = x
        generalize hy : (extEquiv M₂ hM₂).symm ((ts 1).realize w) = y
        rw [← (extEquiv M₂ hM₂).apply_symm_apply ((ts 0).realize w), hx,
          ← (extEquiv M₂ hM₂).apply_symm_apply ((ts 1).realize w), hy,
          hOr, Equiv.symm_apply_apply]
      | negSym =>
        simp only [k3eToL3_func_negSym, realize_impPropNeg, ih 0, L3Val.semNeg_eq]
        change _ = L3Val.ofVal ((extEquiv M₂ hM₂).symm (Term.realize w (Term.func
          (ExternalFunc.base ClassicalPropFunc.negSym) ts)))
        rw [Term.realize_func, h1 ts]
        change _ = L3Val.ofVal ((extEquiv M₂ hM₂).symm
          (semNeg (externalClassicalHom (LHom.id _)) ((ts 0).realize w)))
        generalize hx : (extEquiv M₂ hM₂).symm ((ts 0).realize w) = x
        rw [← (extEquiv M₂ hM₂).apply_symm_apply ((ts 0).realize w), hx, hn,
          Equiv.symm_apply_apply]
    | deltaOneSym =>
      simp only [k3eToL3_func_deltaOneSym, realize_impPropNeg, realize_impPropImp, ih 0,
        L3Val.semNeg_eq, L3Val.semImp_eq]
      change _ = L3Val.ofVal ((extEquiv M₂ hM₂).symm (Term.realize w (Term.func
        (ExternalFunc.deltaOneSym (L := classicalPropLang)) ts)))
      rw [Term.realize_func, h1 ts]
      change _ = L3Val.ofVal ((extEquiv M₂ hM₂).symm
        (semDeltaOne (L := classicalPropLang) ((ts 0).realize w)))
      generalize hx : (extEquiv M₂ hM₂).symm ((ts 0).realize w) = x
      rw [← (extEquiv M₂ hM₂).apply_symm_apply ((ts 0).realize w), hx, hd,
        Equiv.symm_apply_apply]
      cases x <;> exact congrArg L3Val.ofVal (by decide)

private lemma deductivelyEquivWith_l3_ext {F₁ : Set L3Val}
    (M₂ : classicalPropLang.LogicalMatrix.{0, 0, 0}) (hM₂ : IsSubclassicalMatrix (LHom.id _) M₂)
    (hAnd : ∀ a b : ThreeVal, semAnd (externalClassicalHom (LHom.id _))
      (extEquiv M₂ hM₂ a) (extEquiv M₂ hM₂ b) = extEquiv M₂ hM₂ (skAnd a b))
    (hOr : ∀ a b : ThreeVal, semOr (externalClassicalHom (LHom.id _))
      (extEquiv M₂ hM₂ a) (extEquiv M₂ hM₂ b) = extEquiv M₂ hM₂ (skOr a b))
    (hdes : ∀ x : ThreeVal, L3Val.ofVal x ∈ F₁ ↔
      extEquiv M₂ hM₂ x ∈ (externalMatrix M₂ (LHom.id _) hM₂).designated)
    (Var : Type uV) :
    ((LogicalMatrix.of ImpPropLang L3Val F₁).logic Var).DeductivelyEquivWith
      (externalLogic M₂ (LHom.id _) hM₂ Var) (fun φ ↦ {l3ToK3e φ}) (fun ψ ↦ {k3eToL3 ψ}) := by
  refine VarSententialLogic.DeductivelyEquivWith.ofSingleFormula (fun Γ φ ↦ ?_) (fun ψ ↦ ?_)
  · simp only [LogicalMatrix.logic_entails, externalLogic_def, LogicalMatrix.entails_iff]
    refine ⟨fun h w hw ↦ ?_, fun h u hu ↦ ?_⟩
    · have hreal (t : ImpPropLang.Term Var) : (l3ToK3e t).realize w =
          extEquiv M₂ hM₂ (t.realize fun z ↦ L3Val.ofVal ((extEquiv M₂ hM₂).symm (w z))).val := by
        rw [← realize_l3ToK3e_ext M₂ hM₂ hAnd hOr t (fun z ↦ (extEquiv M₂ hM₂).symm (w z))]
        exact congrArg (fun f ↦ (l3ToK3e t).realize f)
          (funext fun z ↦ ((extEquiv M₂ hM₂).apply_symm_apply (w z)).symm)
      have hres := h (fun z ↦ L3Val.ofVal ((extEquiv M₂ hM₂).symm (w z))) fun γ hγ ↦
        (hdes _).mpr (hreal γ ▸ hw (l3ToK3e γ) (Set.mem_image_of_mem _ hγ))
      rw [hreal φ]; exact (hdes _).mp hres
    · let u' : Var → L3Val := u
      have hu_eq : (fun z ↦ L3Val.ofVal (u' z).val) = u' := by funext z; cases u' z; rfl
      have hreal (t : ImpPropLang.Term Var) :
          (l3ToK3e t).realize (fun z ↦ extEquiv M₂ hM₂ (u' z).val) =
            extEquiv M₂ hM₂ (t.realize u').val := by
        rw [realize_l3ToK3e_ext M₂ hM₂ hAnd hOr t (fun z ↦ (u' z).val)]
        exact congrArg (fun x ↦ extEquiv M₂ hM₂ (Term.realize x t).val) hu_eq
      have hres := h (fun z ↦ extEquiv M₂ hM₂ (u' z).val) (by
        rintro _ ⟨γ, hγ, rfl⟩; rw [hreal γ]; exact (hdes _).mp (hu γ hγ))
      rw [hreal φ] at hres; exact (hdes _).mpr hres
  · have hround : ∀ w : Var → externalMatrix M₂ (LHom.id _) hM₂,
        (l3ToK3e (k3eToL3 ψ)).realize w = ψ.realize w := fun w ↦ by
      have hw' : (fun z ↦ extEquiv M₂ hM₂ ((extEquiv M₂ hM₂).symm (w z))) = w :=
        funext fun z ↦ (extEquiv M₂ hM₂).apply_symm_apply (w z)
      have hl := realize_l3ToK3e_ext M₂ hM₂ hAnd hOr (k3eToL3 ψ)
        (fun z ↦ (extEquiv M₂ hM₂).symm (w z))
      have hk := realize_k3eToL3_ext M₂ hM₂ hAnd hOr ψ (fun z ↦ (extEquiv M₂ hM₂).symm (w z))
      rw [hw'] at hl hk; rw [hl, hk]; exact (extEquiv M₂ hM₂).apply_symm_apply _
    rw [VarSententialLogic.Interderivable]
    refine ⟨?_, ?_⟩ <;> simp only [externalLogic_def, LogicalMatrix.logic_entails,
      LogicalMatrix.entails_iff] <;> intro w hw
    · rw [hround w]; exact hw ψ rfl
    · rw [← hround w]; exact hw (l3ToK3e (k3eToL3 ψ)) rfl

private lemma deductivelyEquivWith_sk_ext {F₁ : Set L3Val} {F₂ : Set SKVal}
    (hM₂ : IsSubclassicalMatrix (LHom.id _) (LogicalMatrix.of classicalPropLang SKVal F₂))
    (h0 : zeroVal _ (LHom.id _) hM₂ = SKVal.ofVal .zero)
    (hh : halfVal _ (LHom.id _) hM₂ = SKVal.ofVal .half)
    (h1 : oneVal _ (LHom.id _) hM₂ = SKVal.ofVal .one)
    (hdes : ∀ x : ThreeVal, L3Val.ofVal x ∈ F₁ ↔ SKVal.ofVal x ∈ F₂) (Var : Type uV) :
    ((LogicalMatrix.of ImpPropLang L3Val F₁).logic Var).DeductivelyEquivWith
      (externalLogic (LogicalMatrix.of classicalPropLang SKVal F₂) (LHom.id _) hM₂ Var)
      (fun φ ↦ {l3ToK3e φ}) (fun ψ ↦ {k3eToL3 ψ}) := by
  let M₂ := LogicalMatrix.of classicalPropLang SKVal F₂
  have he : ∀ x : ThreeVal, @id SKVal (extEquiv M₂ hM₂ x) = SKVal.ofVal x
    | .zero => (zeroVal_externalMatrix M₂ (LHom.id _) hM₂).trans h0
    | .half => (halfVal_externalMatrix M₂ (LHom.id _) hM₂).trans hh
    | .one => (oneVal_externalMatrix M₂ (LHom.id _) hM₂).trans h1
  refine deductivelyEquivWith_l3_ext M₂ hM₂
    (fun a b ↦ by
      change semAnd (LHom.id _) (@id SKVal (extEquiv M₂ hM₂ a))
        (@id SKVal (extEquiv M₂ hM₂ b)) = @id SKVal (extEquiv M₂ hM₂ (skAnd a b))
      rw [he a, he b, he (skAnd a b)]; rfl)
    (fun a b ↦ by
      change semOr (LHom.id _) (@id SKVal (extEquiv M₂ hM₂ a))
        (@id SKVal (extEquiv M₂ hM₂ b)) = @id SKVal (extEquiv M₂ hM₂ (skOr a b))
      rw [he a, he b, he (skOr a b)]; rfl)
    (fun x ↦ by
      rw [designated_externalMatrix]
      change L3Val.ofVal x ∈ F₁ ↔ @id SKVal (extEquiv M₂ hM₂ x) ∈ F₂
      rw [he x]; exact hdes x) Var

/-- Exact deductive equivalence `Ł₃ ↔ K₃ᵉ` via `(l3ToK3e, k3eToL3)`. -/
theorem deductivelyEquivWith_logicL3_externalLogic_matK3 (Var : Type uV) :
    (logicL3 Var).DeductivelyEquivWith
      (externalLogic matK3 (LHom.id _) isSubclassicalMatrix_matK3 Var)
      (fun φ ↦ {l3ToK3e φ}) (fun ψ ↦ {k3eToL3 ψ}) :=
  deductivelyEquivWith_sk_ext isSubclassicalMatrix_matK3 zeroVal_matK3 halfVal_matK3 oneVal_matK3
    (fun x ↦ by simp) Var

/-- `logicL3 Var` (`Ł₃`) and `externalLogic matK3 ... Var` (`K₃ᵉ`) are deductively equivalent. -/
theorem isDeductivelyEquiv_logicL3_externalLogic_matK3 (Var : Type uV) :
    (logicL3 Var).IsDeductivelyEquiv
      (externalLogic matK3 (LHom.id _) isSubclassicalMatrix_matK3 Var) :=
  ⟨_, _, deductivelyEquivWith_logicL3_externalLogic_matK3 Var⟩

/-- Exact deductive equivalence `J₃ ↔ LPᵉ` via `(l3ToK3e, k3eToL3)`. -/
theorem deductivelyEquivWith_logicJ3_externalLogic_matLP (Var : Type uV) :
    (logicJ3 Var).DeductivelyEquivWith
      (externalLogic matLP (LHom.id _) isSubclassicalMatrix_matLP Var)
      (fun φ ↦ {l3ToK3e φ}) (fun ψ ↦ {k3eToL3 ψ}) :=
  deductivelyEquivWith_sk_ext isSubclassicalMatrix_matLP zeroVal_matLP halfVal_matLP oneVal_matLP
    (fun x ↦ by simp) Var

/-- `logicJ3 Var` (`J₃`) and `externalLogic matLP ... Var` (`LPᵉ`) are deductively equivalent. -/
theorem isDeductivelyEquiv_logicJ3_externalLogic_matLP (Var : Type uV) :
    (logicJ3 Var).IsDeductivelyEquiv
      (externalLogic matLP (LHom.id _) isSubclassicalMatrix_matLP Var) :=
  ⟨_, _, deductivelyEquivWith_logicJ3_externalLogic_matLP Var⟩

end ExternalEquivalences

/-! ### 2. Concrete Four-Element Kleene Chain Counterexample for `K₃` -/

section ConcreteK4Example

private lemma threeValEquiv_matK3 (x : ThreeVal) :
    threeValEquiv matK3 (LHom.id classicalPropLang) isSubclassicalMatrix_matK3 x =
      SKVal.ofVal x := by
  cases x
  · exact (threeValEquiv_zero matK3 (LHom.id _) isSubclassicalMatrix_matK3).trans zeroVal_matK3
  · exact (threeValEquiv_half matK3 (LHom.id _) isSubclassicalMatrix_matK3).trans halfVal_matK3
  · exact (threeValEquiv_one matK3 (LHom.id _) isSubclassicalMatrix_matK3).trans oneVal_matK3

private lemma semAnd_threeValEquiv_matK3 (x y : ThreeVal) :
    semAnd (LHom.id classicalPropLang)
        (threeValEquiv matK3 (LHom.id _) isSubclassicalMatrix_matK3 x)
        (threeValEquiv matK3 (LHom.id _) isSubclassicalMatrix_matK3 y) =
      threeValEquiv matK3 (LHom.id _) isSubclassicalMatrix_matK3 (min x y) := by
  rw [threeValEquiv_matK3, threeValEquiv_matK3, threeValEquiv_matK3]
  change semAnd (LHom.id _) (SKVal.ofVal x) (SKVal.ofVal y) = SKVal.ofVal (min x y)
  rw [SKVal.semAnd_eq, SKVal.ofVal_inj]
  cases x <;> cases y <;> decide

private lemma semOr_threeValEquiv_matK3 (x y : ThreeVal) :
    semOr (LHom.id classicalPropLang)
        (threeValEquiv matK3 (LHom.id _) isSubclassicalMatrix_matK3 x)
        (threeValEquiv matK3 (LHom.id _) isSubclassicalMatrix_matK3 y) =
      threeValEquiv matK3 (LHom.id _) isSubclassicalMatrix_matK3 (max x y) := by
  rw [threeValEquiv_matK3, threeValEquiv_matK3, threeValEquiv_matK3]
  change semOr (LHom.id _) (SKVal.ofVal x) (SKVal.ofVal y) = SKVal.ofVal (max x y)
  rw [SKVal.semOr_eq, SKVal.ofVal_inj]
  cases x <;> cases y <;> decide

/-- The four-element Kleene chain `K₄` belongs to `Alg(K₃)`. -/
theorem k4_mem_algClass_logicK3 (Var : Type uV) :
    Bundled.of (c := classicalPropLang.Structure) K4 ∈ (logicK3 Var).algClass.{0, 0, uV, 0} := by
  rw [logicK3_def]
  exact k4_mem_algClass_of_skTables matK3 isSubclassicalMatrix_matK3
    semAnd_threeValEquiv_matK3 semOr_threeValEquiv_matK3 Var

/-- The four-element Kleene chain `K₄` admits no complete Boolean conucleus over `matK3`. -/
theorem not_admitsCompleteBooleanConucleus_k4_matK3 :
    ¬ AdmitsCompleteBooleanConucleus matK3 (LHom.id _) isSubclassicalMatrix_matK3 K4 :=
  not_admitsCompleteBooleanConucleus_k4 matK3 isSubclassicalMatrix_matK3 semAnd_threeValEquiv_matK3

/-- The four-element Kleene chain `K₄` cannot be expanded to an `Alg(K₃ᵉ)`-algebra. -/
theorem not_admitsExternalStructure_k4_matK3 (Var : Type uV) [Infinite Var] :
    ¬ AdmitsExternalStructure matK3 (LHom.id _) isSubclassicalMatrix_matK3 Var K4 :=
  not_admitsExternalStructure_k4 matK3 isSubclassicalMatrix_matK3 semAnd_threeValEquiv_matK3 Var

end ConcreteK4Example

/-! ### 3. Concrete Kleene-Type Conucleus Criterion (`K₃`, `LP`, `B`, `PWK`, `RM₃`) and `S₃` -/

section ConcreteKleeneConucleus

/-- In `matK3` (`SK`), `0 ∨ ½ ≠ 0`. -/
theorem semOr_zeroVal_halfVal_ne_matK3 :
    semOr (LHom.id classicalPropLang) (zeroVal matK3 (LHom.id _) isSubclassicalMatrix_matK3)
      (halfVal matK3 (LHom.id _) isSubclassicalMatrix_matK3) ≠
      zeroVal matK3 (LHom.id _) isSubclassicalMatrix_matK3 := by
  rw [zeroVal_matK3, halfVal_matK3]
  change semOr (LHom.id _) (SKVal.ofVal .zero) (SKVal.ofVal .half) ≠ SKVal.ofVal .zero
  rw [SKVal.semOr_eq, ne_eq, SKVal.ofVal_inj]; decide

/-- An algebra `B` admits a `K₃ᵉ`-expansion iff it carries a Boolean conucleus `σ` with
`x ≼ σ x ∨ ¬x`. -/
theorem admitsExternalStructure_iff_booleanConucleus_matK3
    {Var : Type uV} [Infinite Var] (B : Type) [classicalPropLang.Structure B] :
    AdmitsExternalStructure matK3 (LHom.id _) isSubclassicalMatrix_matK3 Var B ↔
      ∃ (I : Type) (C : classicalPropLang.Substructure (I → matK3))
        (h : B ≃[classicalPropLang] C) (σ : B → B),
        IsBooleanConucleus matK3 (LHom.id _) isSubclassicalMatrix_matK3 h σ ∧
          ∀ x : B, isoTruthLE matK3 (LHom.id _) isSubclassicalMatrix_matK3 h x
            (semOr (LHom.id _) (σ x) (semNeg (LHom.id _) x)) :=
  admitsExternalStructure_iff_exists_booleanConucleus_le_or_neg matK3 (LHom.id _)
    isSubclassicalMatrix_matK3 semOr_zeroVal_halfVal_ne_matK3 B

/-- In `matLP` (`SK`), `0 ∨ ½ ≠ 0`. -/
theorem semOr_zeroVal_halfVal_ne_matLP :
    semOr (LHom.id classicalPropLang) (zeroVal matLP (LHom.id _) isSubclassicalMatrix_matLP)
      (halfVal matLP (LHom.id _) isSubclassicalMatrix_matLP) ≠
      zeroVal matLP (LHom.id _) isSubclassicalMatrix_matLP := by
  rw [zeroVal_matLP, halfVal_matLP]
  change semOr (LHom.id _) (SKVal.ofVal .zero) (SKVal.ofVal .half) ≠ SKVal.ofVal .zero
  rw [SKVal.semOr_eq, ne_eq, SKVal.ofVal_inj]; decide

/-- An algebra `B` admits an `LPᵉ`-expansion iff it carries a Boolean conucleus `σ` with
`x ≼ σ x ∨ ¬x`. -/
theorem admitsExternalStructure_iff_booleanConucleus_matLP
    {Var : Type uV} [Infinite Var] (B : Type) [classicalPropLang.Structure B] :
    AdmitsExternalStructure matLP (LHom.id _) isSubclassicalMatrix_matLP Var B ↔
      ∃ (I : Type) (C : classicalPropLang.Substructure (I → matLP))
        (h : B ≃[classicalPropLang] C) (σ : B → B),
        IsBooleanConucleus matLP (LHom.id _) isSubclassicalMatrix_matLP h σ ∧
          ∀ x : B, isoTruthLE matLP (LHom.id _) isSubclassicalMatrix_matLP h x
            (semOr (LHom.id _) (σ x) (semNeg (LHom.id _) x)) :=
  admitsExternalStructure_iff_exists_booleanConucleus_le_or_neg matLP (LHom.id _)
    isSubclassicalMatrix_matLP semOr_zeroVal_halfVal_ne_matLP B

/-- In `matB` (`WK`), `0 ∨ ½ ≠ 0`. -/
theorem semOr_zeroVal_halfVal_ne_matB :
    semOr (LHom.id classicalPropLang) (zeroVal matB (LHom.id _) isSubclassicalMatrix_matB)
      (halfVal matB (LHom.id _) isSubclassicalMatrix_matB) ≠
      zeroVal matB (LHom.id _) isSubclassicalMatrix_matB := by
  rw [zeroVal_matB, halfVal_matB]
  change semOr (LHom.id _) (WKVal.ofVal .zero) (WKVal.ofVal .half) ≠ WKVal.ofVal .zero
  rw [WKVal.semOr_eq, ne_eq, WKVal.ofVal_inj]; decide

/-- An algebra `B` admits a `Bᵉ`-expansion iff it carries a Boolean conucleus `σ` with
`x ≼ σ x ∨ ¬x`. -/
theorem admitsExternalStructure_iff_booleanConucleus_matB
    {Var : Type uV} [Infinite Var] (B : Type) [classicalPropLang.Structure B] :
    AdmitsExternalStructure matB (LHom.id _) isSubclassicalMatrix_matB Var B ↔
      ∃ (I : Type) (C : classicalPropLang.Substructure (I → matB))
        (h : B ≃[classicalPropLang] C) (σ : B → B),
        IsBooleanConucleus matB (LHom.id _) isSubclassicalMatrix_matB h σ ∧
          ∀ x : B, isoTruthLE matB (LHom.id _) isSubclassicalMatrix_matB h x
            (semOr (LHom.id _) (σ x) (semNeg (LHom.id _) x)) :=
  admitsExternalStructure_iff_exists_booleanConucleus_le_or_neg matB (LHom.id _)
    isSubclassicalMatrix_matB semOr_zeroVal_halfVal_ne_matB B

/-- In `matPWK` (`WK`), `0 ∨ ½ ≠ 0`. -/
theorem semOr_zeroVal_halfVal_ne_matPWK :
    semOr (LHom.id classicalPropLang) (zeroVal matPWK (LHom.id _) isSubclassicalMatrix_matPWK)
      (halfVal matPWK (LHom.id _) isSubclassicalMatrix_matPWK) ≠
      zeroVal matPWK (LHom.id _) isSubclassicalMatrix_matPWK := by
  rw [zeroVal_matPWK, halfVal_matPWK]
  change semOr (LHom.id _) (WKVal.ofVal .zero) (WKVal.ofVal .half) ≠ WKVal.ofVal .zero
  rw [WKVal.semOr_eq, ne_eq, WKVal.ofVal_inj]; decide

/-- An algebra `B` admits a `PWKᵉ`-expansion iff it carries a Boolean conucleus `σ` with
`x ≼ σ x ∨ ¬x`. -/
theorem admitsExternalStructure_iff_booleanConucleus_matPWK
    {Var : Type uV} [Infinite Var] (B : Type) [classicalPropLang.Structure B] :
    AdmitsExternalStructure matPWK (LHom.id _) isSubclassicalMatrix_matPWK Var B ↔
      ∃ (I : Type) (C : classicalPropLang.Substructure (I → matPWK))
        (h : B ≃[classicalPropLang] C) (σ : B → B),
        IsBooleanConucleus matPWK (LHom.id _) isSubclassicalMatrix_matPWK h σ ∧
          ∀ x : B, isoTruthLE matPWK (LHom.id _) isSubclassicalMatrix_matPWK h x
            (semOr (LHom.id _) (σ x) (semNeg (LHom.id _) x)) :=
  admitsExternalStructure_iff_exists_booleanConucleus_le_or_neg matPWK (LHom.id _)
    isSubclassicalMatrix_matPWK semOr_zeroVal_halfVal_ne_matPWK B

/-- In `matRM3` (`Z₃`), `0 ∨ ½ ≠ 0`. -/
theorem semOr_zeroVal_halfVal_ne_matRM3 :
    semOr impPropClassicalHom
      (zeroVal matRM3 impPropClassicalHom isSubclassicalMatrix_matRM3)
      (halfVal matRM3 impPropClassicalHom isSubclassicalMatrix_matRM3) ≠
      zeroVal matRM3 impPropClassicalHom isSubclassicalMatrix_matRM3 := by
  rw [zeroVal_matRM3, halfVal_matRM3]
  change semOr impPropClassicalHom (Z3Val.ofVal .zero) (Z3Val.ofVal .half) ≠ Z3Val.ofVal .zero
  rw [Z3Val.semOr_eq, ne_eq, Z3Val.ofVal_inj]; decide

/-- An algebra `B` admits an `RM₃ᵉ`-expansion iff it carries a Boolean conucleus `σ` with
`x ≼ σ x ∨ ¬x`. -/
theorem admitsExternalStructure_iff_booleanConucleus_matRM3
    {Var : Type uV} [Infinite Var] (B : Type) [ImpPropLang.Structure B] :
    AdmitsExternalStructure matRM3 impPropClassicalHom isSubclassicalMatrix_matRM3 Var B ↔
      ∃ (I : Type) (C : ImpPropLang.Substructure (I → matRM3))
        (h : B ≃[ImpPropLang] C) (σ : B → B),
        IsBooleanConucleus matRM3 impPropClassicalHom isSubclassicalMatrix_matRM3 h σ ∧
          ∀ x : B, isoTruthLE matRM3 impPropClassicalHom isSubclassicalMatrix_matRM3 h x
            (semOr impPropClassicalHom (σ x) (semNeg impPropClassicalHom x)) :=
  admitsExternalStructure_iff_exists_booleanConucleus_le_or_neg matRM3 impPropClassicalHom
    isSubclassicalMatrix_matRM3 semOr_zeroVal_halfVal_ne_matRM3 B

/-- In `matS` (`S₃`), `0 ∨ ½ = 0`, showing why `S` falls outside the `0 ∨ ½ ≠ 0` criterion. -/
theorem semOr_zeroVal_halfVal_eq_zeroVal_matS :
    semOr (LHom.id classicalPropLang) (zeroVal matS (LHom.id _) isSubclassicalMatrix_matS)
      (halfVal matS (LHom.id _) isSubclassicalMatrix_matS) =
      zeroVal matS (LHom.id _) isSubclassicalMatrix_matS := by
  rw [zeroVal_matS, halfVal_matS]
  change semOr (LHom.id _) (S3Val.ofVal .zero) (S3Val.ofVal .half) = S3Val.ofVal .zero
  rw [S3Val.semOr_eq, S3Val.ofVal_inj]; rfl

/-- In `matSt` (`S₃`), `0 ∨ ½ = 0`, showing why `S_t` falls outside the `0 ∨ ½ ≠ 0` criterion. -/
theorem semOr_zeroVal_halfVal_eq_zeroVal_matSt :
    semOr (LHom.id classicalPropLang) (zeroVal matSt (LHom.id _) isSubclassicalMatrix_matSt)
      (halfVal matSt (LHom.id _) isSubclassicalMatrix_matSt) =
      zeroVal matSt (LHom.id _) isSubclassicalMatrix_matSt := by
  rw [zeroVal_matSt, halfVal_matSt]
  change semOr (LHom.id _) (S3Val.ofVal .zero) (S3Val.ofVal .half) = S3Val.ofVal .zero
  rw [S3Val.semOr_eq, S3Val.ofVal_inj]; rfl

end ConcreteKleeneConucleus

/-! ### 4. Public Unconditional Non-Vacuity Witnesses (`SKVal` and `K₄`) -/

section NonVacuityWitnesses

/-- The three-element Strong Kleene algebra `SKVal` belongs to `Alg(K₃)`. -/
theorem skVal_mem_algClass_logicK3 (Var : Type uV) :
    Bundled.of (c := classicalPropLang.Structure) SKVal ∈
      (logicK3 Var).algClass.{0, 0, uV, 0} := by
  rw [logicK3_def]
  exact classISP_subset_algClass_of_isSubclassicalMatrix matK3 (LHom.id _)
    isSubclassicalMatrix_matK3 Var
    (subset_classISP {Bundled.of (c := classicalPropLang.Structure) matK3} (Set.mem_singleton _))

/-- `SKVal` admits an external `K₃ᵉ`-structure. -/
theorem admitsExternalStructure_matK3_skVal (Var : Type uV) [Infinite Var] :
    AdmitsExternalStructure matK3 (LHom.id _) isSubclassicalMatrix_matK3 Var SKVal := by
  let Me := externalMatrix matK3 (LHom.id _) isSubclassicalMatrix_matK3
  let S : (ExternalLang classicalPropLang).Structure SKVal := Me.struc
  have hExp : @LHom.IsExpansionOn classicalPropLang (ExternalLang classicalPropLang)
      (externalIncl classicalPropLang) SKVal _ S :=
    ⟨fun _ _ ↦ rfl, fun r _ ↦ isEmptyElim r⟩
  refine ⟨S, hExp, ?_⟩
  rw [algClass_externalLogic_eq_classISP matK3 (LHom.id _) isSubclassicalMatrix_matK3 Var]
  exact subset_classISP {Bundled.of (c := (ExternalLang classicalPropLang).Structure) Me}
    (Set.mem_singleton _)

/-- `SKVal` admits a complete Boolean conucleus relative to `matK3`. -/
theorem admitsCompleteBooleanConucleus_matK3_skVal :
    AdmitsCompleteBooleanConucleus matK3 (LHom.id _) isSubclassicalMatrix_matK3 SKVal :=
  (admitsExternalStructure_iff_admitsCompleteBooleanConucleus
    matK3 (LHom.id _) isSubclassicalMatrix_matK3 SKVal).mp
    (admitsExternalStructure_matK3_skVal ℕ)

/-- Joint unconditional non-degenerate witness on the three-element non-Boolean algebra `SKVal`
for Assumption 1, `AdmitsExternalStructure`, `AdmitsCompleteBooleanConucleus`, and `(Sep)`. -/
theorem conucleusRepresentation_nonvacuous :
    Nontrivial SKVal ∧
      Bundled.of (c := classicalPropLang.Structure) SKVal ∈ (logicK3 ℕ).algClass.{0, 0, 0, 0} ∧
      AdmitsExternalStructure matK3 (LHom.id _) isSubclassicalMatrix_matK3 ℕ SKVal ∧
      AdmitsCompleteBooleanConucleus matK3 (LHom.id _) isSubclassicalMatrix_matK3 SKVal ∧
      (∃ (I : Type) (C : classicalPropLang.Substructure (I → matK3))
        (h : SKVal ≃[classicalPropLang] C) (σ : SKVal → SKVal),
        IsBooleanConucleus matK3 (LHom.id _) isSubclassicalMatrix_matK3 h σ ∧
          IsCompleteConucleus matK3 (LHom.id _) isSubclassicalMatrix_matK3 h σ ∧
          ∀ ⦃a b : SKVal⦄, a ≠ b → σ a = σ b →
            σ (semNeg (LHom.id _) a) ≠ σ (semNeg (LHom.id _) b)) :=
  ⟨⟨⟨SKVal.ofVal .zero, SKVal.ofVal .one, fun h ↦ by cases h⟩⟩,
    skVal_mem_algClass_logicK3 ℕ,
    admitsExternalStructure_matK3_skVal ℕ,
    admitsCompleteBooleanConucleus_matK3_skVal,
    separating_of_admitsCompleteBooleanConucleus isSubclassicalMatrix_matK3
      admitsCompleteBooleanConucleus_matK3_skVal⟩

/-- Joint unconditional non-degenerate witness on the four-element Kleene chain `K₄` for
Example 4.9 and Theorem 4.11 over `K₃`. -/
theorem k4_nonvacuous_matK3 :
    Nontrivial K4 ∧
      Bundled.of (c := classicalPropLang.Structure) K4 ∈ (logicK3 ℕ).algClass.{0, 0, 0, 0} ∧
      ¬ AdmitsCompleteBooleanConucleus matK3 (LHom.id _) isSubclassicalMatrix_matK3 K4 ∧
      ¬ AdmitsExternalStructure matK3 (LHom.id _) isSubclassicalMatrix_matK3 ℕ K4 ∧
      semOr (LHom.id classicalPropLang) (zeroVal matK3 (LHom.id _) isSubclassicalMatrix_matK3)
        (halfVal matK3 (LHom.id _) isSubclassicalMatrix_matK3) ≠
        zeroVal matK3 (LHom.id _) isSubclassicalMatrix_matK3 :=
  ⟨inferInstance, k4_mem_algClass_logicK3 ℕ, not_admitsCompleteBooleanConucleus_k4_matK3,
    not_admitsExternalStructure_k4_matK3 ℕ, semOr_zeroVal_halfVal_ne_matK3⟩

end NonVacuityWitnesses

end Papers.arxiv_2502_08257
