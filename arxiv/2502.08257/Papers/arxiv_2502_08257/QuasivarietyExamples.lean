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
public import Papers.arxiv_2502_08257.FilterSeparation

/-!
# Quasivariety Algebraic-Class Proofs for the Example Subclassical Logics

Unconditional proofs of Assumption 1 (`HasQuasivarietyAlg`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) for all nine logics of Example 3.2
(`K₃`, `LP`, `B`, `PWK`, `RM₃`, `S`, `S_t`, `Ł₃`, `J₃`) in Massimiliano Carrara and Michele
Pra Baldi, *The external version of a subclassical logic* (`arXiv:2502.08257v1`).

Four logics (`Ł₃`, `J₃`, `RM₃`, `S`) are proved algebraizable with respect to their singleton
defining algebras, yielding `HasQuasivarietyAlg` via Czelakowski's criterion. Four further logics
(`K₃`, `LP`, `PWK`, `S_t`) are handled by maximal-filter disjunction-prime separation, and Bochvar
logic `B` is proved by direct maximal-filter separation using weak-Kleene variable containment.

## Main declarations

- `evalImp`, `evalImp_def`, `realize_evalImp`: two-variable `ImpPropLang` evaluation on `ThreeVal`.
- `isAlgebraizableWith_logicL3`, `hasQuasivarietyAlg_matL3`, `isAlgebraizableWith_logicJ3`,
  `hasQuasivarietyAlg_matJ3`, `isAlgebraizableWith_logicRM3`, `hasQuasivarietyAlg_matRM3`,
  `isAlgebraizableWith_logicS`, `hasQuasivarietyAlg_matS`: algebraizability and Assumption 1 for
  `Ł₃`, `J₃`, `RM₃`, and `S`.
- `hasQuasivarietyAlg_matK3`, `hasQuasivarietyAlg_matLP`, `hasQuasivarietyAlg_matPWK`,
  `hasQuasivarietyAlg_matSt`: Assumption 1 for `K₃`, `LP`, `PWK`, and `S_t`.
- `wk_realize_eq_half_iff`, `matB_varFinset_subset_of_sat`, `hasQuasivarietyAlg_matB`:
  weak-Kleene variable-inclusion property and Assumption 1 for `B`.
- `hasQuasivarietyAlg_example_logics`: bundled Assumption 1 across all nine Example 3.2 logics.
-/

public section

universe uV

namespace Papers.arxiv_2502_08257

open FirstOrder Language LogicalMatrix
open CategoryTheory (Bundled)

/-! ### 1. Two-Variable `ImpPropLang` Term Evaluation -/

/-- Evaluates a two-variable `ImpPropLang` term on `ThreeVal` using Strong Kleene `∧`, `∨`,
standard negation, and implication table `fImp`. -/
@[expose] def evalImp (fImp : ThreeVal → ThreeVal → ThreeVal) :
    ImpPropLang.Term (Fin 2) → ThreeVal → ThreeVal → ThreeVal
  | .var i, a, b => if i = 0 then a else b
  | .func .andSym ts, a, b => skAnd (evalImp fImp (ts 0) a b) (evalImp fImp (ts 1) a b)
  | .func .orSym ts, a, b => skOr (evalImp fImp (ts 0) a b) (evalImp fImp (ts 1) a b)
  | .func .impSym ts, a, b => fImp (evalImp fImp (ts 0) a b) (evalImp fImp (ts 1) a b)
  | .func .negSym ts, a, b => (evalImp fImp (ts 0) a b).neg

/-- Definitional equation for `evalImp`. -/
theorem evalImp_def (fImp : ThreeVal → ThreeVal → ThreeVal)
    (t : ImpPropLang.Term (Fin 2)) (a b : ThreeVal) :
    evalImp fImp t a b = match t with
      | .var i => if i = 0 then a else b
      | .func .andSym ts => skAnd (evalImp fImp (ts 0) a b) (evalImp fImp (ts 1) a b)
      | .func .orSym ts => skOr (evalImp fImp (ts 0) a b) (evalImp fImp (ts 1) a b)
      | .func .impSym ts => fImp (evalImp fImp (ts 0) a b) (evalImp fImp (ts 1) a b)
      | .func .negSym ts => (evalImp fImp (ts 0) a b).neg := by
  cases t with
  | var i => rfl
  | func f ts => cases f <;> rfl

/-- Realization of a two-variable `ImpPropLang` term under `e : ThreeVal ≃ C`. -/
theorem realize_evalImp {C : Type} [ImpPropLang.Structure C] (e : ThreeVal ≃ C)
    {fImp : ThreeVal → ThreeVal → ThreeVal}
    (hAnd : ∀ x y, semAnd impPropClassicalHom (e x) (e y) = e (skAnd x y))
    (hOr : ∀ x y, semOr impPropClassicalHom (e x) (e y) = e (skOr x y))
    (hImp : ∀ x y, semImp (e x) (e y) = e (fImp x y))
    (hNeg : ∀ x, semNeg impPropClassicalHom (e x) = e x.neg)
    (t : ImpPropLang.Term (Fin 2)) (a b : ThreeVal) :
    t.realize ![e a, e b] = e (evalImp fImp t a b) := by
  induction t with
  | var i => fin_cases i <;> rfl
  | func f ts ih =>
    let v := ![e a, e b]
    cases f with
    | andSym =>
      have h2 : (fun i : Fin 2 ↦ (ts i).realize v) = ![(ts 0).realize v, (ts 1).realize v] :=
        funext fun i ↦ Fin.cases rfl (fun j ↦ by rw [Fin.eq_zero j]; rfl) i
      rw [Term.realize_func, h2]; change semAnd impPropClassicalHom _ _ = _
      rw [ih 0, ih 1, hAnd]; rfl
    | orSym =>
      have h2 : (fun i : Fin 2 ↦ (ts i).realize v) = ![(ts 0).realize v, (ts 1).realize v] :=
        funext fun i ↦ Fin.cases rfl (fun j ↦ by rw [Fin.eq_zero j]; rfl) i
      rw [Term.realize_func, h2]; change semOr impPropClassicalHom _ _ = _
      rw [ih 0, ih 1, hOr]; rfl
    | impSym =>
      have h2 : (fun i : Fin 2 ↦ (ts i).realize v) = ![(ts 0).realize v, (ts 1).realize v] :=
        funext fun i ↦ Fin.cases rfl (fun j ↦ by rw [Fin.eq_zero j]; rfl) i
      rw [Term.realize_func, h2]; change semImp _ _ = _
      rw [ih 0, ih 1, hImp]; rfl
    | negSym =>
      have h1 : (fun i : Fin 1 ↦ (ts i).realize v) = ![(ts 0).realize v] :=
        funext fun i ↦ by rw [Fin.eq_zero i]; rfl
      rw [Term.realize_func, h1]; change semNeg impPropClassicalHom _ = _
      rw [ih 0, hNeg]; rfl

/-! ### 2. Algebraizable Logics (`Ł₃`, `J₃`, `RM₃`, `S`) -/

/-- `logicL3 Var` is algebraizable with respect to `{Bundled.of L3Val}`. -/
theorem isAlgebraizableWith_logicL3 (Var : Type uV) :
    (logicL3 Var).IsAlgebraizableWith {Bundled.of (c := ImpPropLang.Structure) L3Val}
      {(Term.var 0, impPropImp (Term.var 0) (Term.var 0))}
      {impPropImp (Term.var 0) (Term.var 1), impPropImp (Term.var 1) (Term.var 0)} :=
  isAlgebraizableWith_singleton_of_pointwise matL3 Var _ _
    (fun (x : L3Val) ↦ by
      rcases x with ⟨x⟩
      simp only [Set.mem_singleton_iff, forall_eq]
      change L3Val.ofVal x ∈ ({L3Val.ofVal .one} : Set L3Val) ↔
        L3Val.ofVal x =
          (impPropImp (Term.var 0) (Term.var 0)).realize ![L3Val.ofVal x]
      simp only [Set.mem_singleton_iff, realize_impPropImp, Term.realize_var,
        Matrix.cons_val_zero, L3Val.semImp_eq, L3Val.ofVal_inj]
      cases x <;> decide)
    (fun (x y : L3Val) ↦ by
      rcases x with ⟨x⟩; rcases y with ⟨y⟩
      have h1 := realize_evalImp L3Val.equiv (fImp := l3Imp) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl) (fun _ ↦ rfl) (impPropImp (Term.var 0) (Term.var 1)) x y
      have h2 := realize_evalImp L3Val.equiv (fImp := l3Imp) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl) (fun _ ↦ rfl) (impPropImp (Term.var 1) (Term.var 0)) x y
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
      change L3Val.ofVal x = L3Val.ofVal y ↔
        (impPropImp (Term.var 0) (Term.var 1)).realize ![L3Val.equiv x, L3Val.equiv y] ∈
          ({L3Val.ofVal .one} : Set L3Val) ∧
        (impPropImp (Term.var 1) (Term.var 0)).realize ![L3Val.equiv x, L3Val.equiv y] ∈
          ({L3Val.ofVal .one} : Set L3Val)
      rw [h1, h2]
      simp only [Set.mem_singleton_iff, L3Val.equiv_apply, L3Val.ofVal_inj]
      cases x <;> cases y <;> decide)

/-- The algebraic class of `Ł₃` is the quasivariety generated by `L₃`. -/
theorem hasQuasivarietyAlg_matL3 (Var : Type uV) [Infinite Var] :
    HasQuasivarietyAlg matL3 (logicL3 Var) :=
  have : Finite matL3 := isSubclassicalMatrix_matL3.finite
  (isAlgebraizableWith_logicL3 Var).algClass_eq_classISP (matL3.isCharacteristicFor_logic Var)
    (isReducedModelOf_logic_of_isSubclassicalMatrix matL3 impPropClassicalHom
      isSubclassicalMatrix_matL3 Var)

/-- `logicJ3 Var` is algebraizable with respect to `{Bundled.of L3Val}`. -/
theorem isAlgebraizableWith_logicJ3 (Var : Type uV) :
    (logicJ3 Var).IsAlgebraizableWith {Bundled.of (c := ImpPropLang.Structure) L3Val}
      {(Term.var 0, impPropOr (Term.var 0) (impPropNeg (Term.var 0)))}
      {impPropNeg (impPropImp
        (impPropAnd (impPropImp (Term.var 0) (Term.var 1)) (impPropImp (Term.var 1) (Term.var 0)))
        (impPropNeg (impPropAnd (impPropImp (Term.var 0) (Term.var 1))
          (impPropImp (Term.var 1) (Term.var 0)))))} :=
  isAlgebraizableWith_singleton_of_pointwise matJ3 Var _ _
    (fun (x : L3Val) ↦ by
      rcases x with ⟨x⟩
      simp only [Set.mem_singleton_iff, forall_eq]
      change L3Val.ofVal x ∈ ({L3Val.ofVal .one, L3Val.ofVal .half} : Set L3Val) ↔
        L3Val.ofVal x =
          (impPropOr (Term.var 0) (impPropNeg (Term.var 0))).realize ![L3Val.ofVal x]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, realize_impPropOr,
        realize_impPropNeg, Term.realize_var, Matrix.cons_val_zero, L3Val.semOr_eq,
        L3Val.semNeg_eq, L3Val.ofVal_inj]
      cases x <;> decide)
    (fun (x y : L3Val) ↦ by
      rcases x with ⟨x⟩; rcases y with ⟨y⟩
      have h := realize_evalImp L3Val.equiv (fImp := l3Imp) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl) (fun _ ↦ rfl)
        (impPropNeg (impPropImp
          (impPropAnd (impPropImp (Term.var 0) (Term.var 1))
            (impPropImp (Term.var 1) (Term.var 0)))
          (impPropNeg (impPropAnd (impPropImp (Term.var 0) (Term.var 1))
            (impPropImp (Term.var 1) (Term.var 0)))))) x y
      simp only [Set.mem_singleton_iff, forall_eq]
      change L3Val.ofVal x = L3Val.ofVal y ↔
        (impPropNeg (impPropImp
          (impPropAnd (impPropImp (Term.var 0) (Term.var 1))
            (impPropImp (Term.var 1) (Term.var 0)))
          (impPropNeg (impPropAnd (impPropImp (Term.var 0) (Term.var 1))
            (impPropImp (Term.var 1) (Term.var 0)))))).realize ![L3Val.equiv x, L3Val.equiv y] ∈
          ({L3Val.ofVal .one, L3Val.ofVal .half} : Set L3Val)
      rw [h]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, L3Val.equiv_apply, L3Val.ofVal_inj]
      cases x <;> cases y <;> decide)

/-- The algebraic class of `J₃` is the quasivariety generated by `L₃`. -/
theorem hasQuasivarietyAlg_matJ3 (Var : Type uV) [Infinite Var] :
    HasQuasivarietyAlg matJ3 (logicJ3 Var) :=
  have : Finite matJ3 := isSubclassicalMatrix_matJ3.finite
  (isAlgebraizableWith_logicJ3 Var).algClass_eq_classISP (matJ3.isCharacteristicFor_logic Var)
    (isReducedModelOf_logic_of_isSubclassicalMatrix matJ3 impPropClassicalHom
      isSubclassicalMatrix_matJ3 Var)

/-- `logicRM3 Var` is algebraizable with respect to `{Bundled.of Z3Val}`. -/
theorem isAlgebraizableWith_logicRM3 (Var : Type uV) :
    (logicRM3 Var).IsAlgebraizableWith {Bundled.of (c := ImpPropLang.Structure) Z3Val}
      {(Term.var 0, impPropOr (Term.var 0) (impPropNeg (Term.var 0)))}
      {impPropAnd (impPropImp (Term.var 0) (Term.var 1))
        (impPropImp (Term.var 1) (Term.var 0))} :=
  isAlgebraizableWith_singleton_of_pointwise matRM3 Var _ _
    (fun (x : Z3Val) ↦ by
      rcases x with ⟨x⟩
      simp only [Set.mem_singleton_iff, forall_eq]
      change Z3Val.ofVal x ∈ ({Z3Val.ofVal .one, Z3Val.ofVal .half} : Set Z3Val) ↔
        Z3Val.ofVal x =
          (impPropOr (Term.var 0) (impPropNeg (Term.var 0))).realize ![Z3Val.ofVal x]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, realize_impPropOr,
        realize_impPropNeg, Term.realize_var, Matrix.cons_val_zero, Z3Val.semOr_eq,
        Z3Val.semNeg_eq, Z3Val.ofVal_inj]
      cases x <;> decide)
    (fun (x y : Z3Val) ↦ by
      rcases x with ⟨x⟩; rcases y with ⟨y⟩
      have h := realize_evalImp Z3Val.equiv (fImp := z3Imp) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl) (fun _ ↦ rfl)
        (impPropAnd (impPropImp (Term.var 0) (Term.var 1))
          (impPropImp (Term.var 1) (Term.var 0))) x y
      simp only [Set.mem_singleton_iff, forall_eq]
      change Z3Val.ofVal x = Z3Val.ofVal y ↔
        (impPropAnd (impPropImp (Term.var 0) (Term.var 1))
          (impPropImp (Term.var 1) (Term.var 0))).realize ![Z3Val.equiv x, Z3Val.equiv y] ∈
          ({Z3Val.ofVal .one, Z3Val.ofVal .half} : Set Z3Val)
      rw [h]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Z3Val.equiv_apply, Z3Val.ofVal_inj]
      cases x <;> cases y <;> decide)

/-- The algebraic class of `RM₃` is the quasivariety generated by `Z₃`. -/
theorem hasQuasivarietyAlg_matRM3 (Var : Type uV) [Infinite Var] :
    HasQuasivarietyAlg matRM3 (logicRM3 Var) :=
  have : Finite matRM3 := isSubclassicalMatrix_matRM3.finite
  (isAlgebraizableWith_logicRM3 Var).algClass_eq_classISP (matRM3.isCharacteristicFor_logic Var)
    (isReducedModelOf_logic_of_isSubclassicalMatrix matRM3 impPropClassicalHom
      isSubclassicalMatrix_matRM3 Var)

/-- `logicS Var` is algebraizable with respect to `{Bundled.of S3Val}`. -/
theorem isAlgebraizableWith_logicS (Var : Type uV) :
    (logicS Var).IsAlgebraizableWith {Bundled.of (c := classicalPropLang.Structure) S3Val}
      {(Term.var 0, classicalOr (Term.var 0) (classicalNeg (Term.var 0)))}
      {classicalAnd (classicalOr (Term.var 1) (classicalNeg (Term.var 0)))
        (classicalOr (classicalNeg (Term.var 1)) (Term.var 0))} :=
  isAlgebraizableWith_singleton_of_pointwise matS Var _ _
    (fun (x : S3Val) ↦ by
      rcases x with ⟨x⟩
      simp only [Set.mem_singleton_iff, forall_eq]
      change S3Val.ofVal x ∈ ({S3Val.ofVal .one, S3Val.ofVal .half} : Set S3Val) ↔
        S3Val.ofVal x =
          (classicalOr (Term.var 0) (classicalNeg (Term.var 0))).realize ![S3Val.ofVal x]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, realize_classicalOr,
        realize_classicalNeg, Term.realize_var, Matrix.cons_val_zero, S3Val.semOr_eq,
        S3Val.semNeg_eq, S3Val.ofVal_inj]
      cases x <;> decide)
    (fun (x y : S3Val) ↦ by
      rcases x with ⟨x⟩; rcases y with ⟨y⟩
      have h := realize_evalClass S3Val.equiv (fAnd := s3And) (fOr := s3Or)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
        (classicalAnd (classicalOr (Term.var 1) (classicalNeg (Term.var 0)))
          (classicalOr (classicalNeg (Term.var 1)) (Term.var 0))) x y
      simp only [Set.mem_singleton_iff, forall_eq]
      change S3Val.ofVal x = S3Val.ofVal y ↔
        (classicalAnd (classicalOr (Term.var 1) (classicalNeg (Term.var 0)))
          (classicalOr (classicalNeg (Term.var 1)) (Term.var 0))).realize
            ![S3Val.equiv x, S3Val.equiv y] ∈
          ({S3Val.ofVal .one, S3Val.ofVal .half} : Set S3Val)
      rw [h]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, S3Val.equiv_apply, S3Val.ofVal_inj]
      cases x <;> cases y <;> decide)

/-- The algebraic class of `S` is the quasivariety generated by `S₃`. -/
theorem hasQuasivarietyAlg_matS (Var : Type uV) [Infinite Var] :
    HasQuasivarietyAlg matS (logicS Var) :=
  have : Finite matS := isSubclassicalMatrix_matS.finite
  (isAlgebraizableWith_logicS Var).algClass_eq_classISP (matS.isCharacteristicFor_logic Var)
    (isReducedModelOf_logic_of_isSubclassicalMatrix matS (LHom.id _)
      isSubclassicalMatrix_matS Var)

/-! ### 3. Disjunction-Prime Separation Logics (`K₃`, `LP`, `PWK`, `S_t`) -/

/-- The algebraic class of `K₃` is the quasivariety generated by `SK`. -/
theorem hasQuasivarietyAlg_matK3 (Var : Type uV) [Infinite Var] :
    HasQuasivarietyAlg matK3 (logicK3 Var) := by
  have hdes : ∀ x : ThreeVal, SKVal.equiv x ∈ matK3.designated ↔ isOne x = true :=
    fun x ↦ by
      change SKVal.ofVal x ∈ ({SKVal.ofVal .one} : Set SKVal) ↔ isOne x = true
      simp only [Set.mem_singleton_iff, SKVal.ofVal_inj]
      cases x <;> decide
  refine hasQuasivarietyAlg_strict_sep matK3 isSubclassicalMatrix_matK3 SKVal.equiv
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) hdes Var (by decide)
    fun _ _ _ P hPmax hor_iff hnot_both x y ↦ ?_
  have hnor := filter_hnor_sk hPmax.1.1 SKVal.equiv (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) hdes (by decide) (by decide)
  exact strictSepFun_or isSubclassicalMatrix_matK3 SKVal.equiv zeroVal_matK3 halfVal_matK3
    oneVal_matK3 (fun _ _ ↦ rfl) hor_iff hnot_both (fun _ pnx _ pny ↦ pnx && pny)
    (fun x y _ pnx _ pny _ hpnx _ hpny ↦ by simp only [hnor, Bool.and_eq_true, hpnx, hpny])
    (by decide) x y

/-- The algebraic class of `LP` is the quasivariety generated by `SK`. -/
theorem hasQuasivarietyAlg_matLP (Var : Type uV) [Infinite Var] :
    HasQuasivarietyAlg matLP (logicLP Var) := by
  have hdes : ∀ x : ThreeVal, SKVal.equiv x ∈ matLP.designated ↔ isNonZero x = true :=
    fun x ↦ by
      change SKVal.ofVal x ∈ ({SKVal.ofVal .one, SKVal.ofVal .half} : Set SKVal) ↔
        isNonZero x = true
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, SKVal.ofVal_inj]
      cases x <;> decide
  refine hasQuasivarietyAlg_para_sep matLP isSubclassicalMatrix_matLP SKVal.equiv
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) hdes Var (by decide)
    fun _ _ _ P hPmax hor_iff hem x y ↦ ?_
  have hnor := filter_hnor_sk hPmax.1.1 SKVal.equiv (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) hdes (by decide) (by decide)
  exact paraSepFun_or isSubclassicalMatrix_matLP SKVal.equiv zeroVal_matLP halfVal_matLP
    oneVal_matLP (fun _ _ ↦ rfl) hor_iff hem (fun _ pnx _ pny ↦ pnx && pny)
    (fun x y _ pnx _ pny _ hpnx _ hpny ↦ by simp only [hnor, Bool.and_eq_true, hpnx, hpny])
    (by decide) x y

/-- The algebraic class of `PWK` is the quasivariety generated by `WK`. -/
theorem hasQuasivarietyAlg_matPWK (Var : Type uV) [Infinite Var] :
    HasQuasivarietyAlg matPWK (logicPWK Var) := by
  have hdes : ∀ x : ThreeVal, WKVal.equiv x ∈ matPWK.designated ↔ isNonZero x = true :=
    fun x ↦ by
      change WKVal.ofVal x ∈ ({WKVal.ofVal .one, WKVal.ofVal .half} : Set WKVal) ↔
        isNonZero x = true
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, WKVal.ofVal_inj]
      cases x <;> decide
  refine hasQuasivarietyAlg_para_sep matPWK isSubclassicalMatrix_matPWK WKVal.equiv
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) hdes Var (by decide)
    fun B _ _ P hPmax hor_iff hem x y ↦ ?_
  have hP := hPmax.1.1
  have hnor_iff : ∀ a b : B, semNeg (LHom.id _) (semOr (LHom.id _) a b) ∈ P ↔
      (semNeg (LHom.id _) a ∈ P ∧ semNeg (LHom.id _) b ∈ P) ∨
        (a ∈ P ∧ semNeg (LHom.id _) a ∈ P) ∨ (b ∈ P ∧ semNeg (LHom.id _) b ∈ P) := fun a b ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hh : (classicalNeg (classicalOr (Term.var 0) (Term.var 1))).realize ![a, b] ∈ P := by
        simpa only [realize_classicalNeg, realize_classicalOr, Term.realize_var,
          Matrix.cons_val_zero, Matrix.cons_val_one] using h
      have h1' : semNeg (LHom.id _) a ∈ P ∨ b ∈ P := (hor_iff _ _).mp <| by
        simpa only [realize_classicalOr, realize_classicalNeg, Term.realize_var,
          Matrix.cons_val_zero, Matrix.cons_val_one] using filter_eval₁ hP WKVal.equiv
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) hdes
          (classicalNeg (classicalOr (Term.var 0) (Term.var 1)))
          (classicalOr (classicalNeg (Term.var 0)) (Term.var 1)) (by decide) hh
      have h2' : semNeg (LHom.id _) b ∈ P ∨ a ∈ P := (hor_iff _ _).mp <| by
        simpa only [realize_classicalOr, realize_classicalNeg, Term.realize_var,
          Matrix.cons_val_zero, Matrix.cons_val_one] using filter_eval₁ hP WKVal.equiv
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) hdes
          (classicalNeg (classicalOr (Term.var 0) (Term.var 1)))
          (classicalOr (classicalNeg (Term.var 1)) (Term.var 0)) (by decide) hh
      have h3' : semNeg (LHom.id _) a ∈ P ∨ semNeg (LHom.id _) b ∈ P := (hor_iff _ _).mp <| by
        simpa only [realize_classicalOr, realize_classicalNeg, Term.realize_var,
          Matrix.cons_val_zero, Matrix.cons_val_one] using filter_eval₁ hP WKVal.equiv
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) hdes
          (classicalNeg (classicalOr (Term.var 0) (Term.var 1)))
          (classicalOr (classicalNeg (Term.var 0)) (classicalNeg (Term.var 1))) (by decide) hh
      rcases h3' with hna | hnb
      · by_cases hnb' : semNeg (LHom.id _) b ∈ P
        · exact Or.inl ⟨hna, hnb'⟩
        · exact Or.inr (Or.inl ⟨h2'.resolve_left hnb', hna⟩)
      · by_cases hna' : semNeg (LHom.id _) a ∈ P
        · exact Or.inl ⟨hna', hnb⟩
        · exact Or.inr (Or.inr ⟨h1'.resolve_left hna', hnb⟩)
    · rcases h with ⟨hna, hnb⟩ | ⟨ha, hna⟩ | ⟨hb, hnb⟩
      · simpa only [realize_classicalNeg, realize_classicalOr, Term.realize_var,
          Matrix.cons_val_zero, Matrix.cons_val_one] using filter_eval₂ hP WKVal.equiv
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) hdes
          (classicalNeg (Term.var 0)) (classicalNeg (Term.var 1))
          (classicalNeg (classicalOr (Term.var 0) (Term.var 1))) (by decide) (x := a) (y := b)
          (by simpa only [realize_classicalNeg, Term.realize_var, Matrix.cons_val_zero] using hna)
          (by simpa only [realize_classicalNeg, Term.realize_var, Matrix.cons_val_one,
            Matrix.cons_val_zero] using hnb)
      · simpa only [realize_classicalNeg, realize_classicalOr, Term.realize_var,
          Matrix.cons_val_zero, Matrix.cons_val_one] using filter_eval₂ hP WKVal.equiv
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) hdes
          (Term.var 0) (classicalNeg (Term.var 0))
          (classicalNeg (classicalOr (Term.var 0) (Term.var 1))) (by decide) (x := a) (y := b)
          (by simpa only [Term.realize_var, Matrix.cons_val_zero] using ha)
          (by simpa only [realize_classicalNeg, Term.realize_var, Matrix.cons_val_zero] using hna)
      · simpa only [realize_classicalNeg, realize_classicalOr, Term.realize_var,
          Matrix.cons_val_zero, Matrix.cons_val_one] using filter_eval₂ hP WKVal.equiv
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) hdes
          (Term.var 1) (classicalNeg (Term.var 1))
          (classicalNeg (classicalOr (Term.var 0) (Term.var 1))) (by decide) (x := a) (y := b)
          (by simpa only [Term.realize_var, Matrix.cons_val_one, Matrix.cons_val_zero] using hb)
          (by simpa only [realize_classicalNeg, Term.realize_var, Matrix.cons_val_one,
            Matrix.cons_val_zero] using hnb)
  exact paraSepFun_or isSubclassicalMatrix_matPWK WKVal.equiv zeroVal_matPWK halfVal_matPWK
    oneVal_matPWK (fun _ _ ↦ rfl) hor_iff hem
    (fun px pnx py pny ↦ (pnx && pny) || (px && pnx) || (py && pny))
    (fun a b px pnx py pny hpa hpna hpb hpnb ↦ by
      simp only [hnor_iff a b, Bool.or_eq_true, Bool.and_eq_true, hpa, hpna, hpb, hpnb, or_assoc])
    (by decide) x y

/-- The algebraic class of `S_t` is the quasivariety generated by `S₃`. -/
theorem hasQuasivarietyAlg_matSt (Var : Type uV) [Infinite Var] :
    HasQuasivarietyAlg matSt (logicSt Var) := by
  have hdes : ∀ x : ThreeVal, S3Val.equiv x ∈ matSt.designated ↔ isOne x = true :=
    fun x ↦ by
      change S3Val.ofVal x ∈ ({S3Val.ofVal .one} : Set S3Val) ↔ isOne x = true
      simp only [Set.mem_singleton_iff, S3Val.ofVal_inj]
      cases x <;> decide
  refine hasQuasivarietyAlg_strict_sep matSt isSubclassicalMatrix_matSt S3Val.equiv
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) hdes Var (by decide)
    fun B _ _ P hPmax hor_iff hnot_both x y ↦ ?_
  have hP := hPmax.1.1
  have hnor_iff : ∀ a b : B, semNeg (LHom.id _) (semOr (LHom.id _) a b) ∈ P ↔
      (semNeg (LHom.id _) a ∈ P ∨ semNeg (LHom.id _) b ∈ P) ∧ a ∉ P ∧ b ∉ P := fun a b ↦ by
    refine ⟨fun h ↦ ?_, fun ⟨hor_neg, ha, hb⟩ ↦ ?_⟩
    · refine ⟨(hor_iff _ _).mp ?_, fun ha ↦ hnot_both _ ⟨(hor_iff a b).mpr (Or.inl ha), h⟩,
        fun hb ↦ hnot_both _ ⟨(hor_iff a b).mpr (Or.inr hb), h⟩⟩
      simpa only [realize_classicalOr, realize_classicalNeg, Term.realize_var,
        Matrix.cons_val_zero, Matrix.cons_val_one] using filter_eval₁ hP S3Val.equiv
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) hdes
        (classicalNeg (classicalOr (Term.var 0) (Term.var 1)))
        (classicalOr (classicalNeg (Term.var 0)) (classicalNeg (Term.var 1))) (by decide)
        (x := a) (y := b) (by simpa only [realize_classicalNeg, realize_classicalOr,
          Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one] using h)
    · rcases hor_neg with hna | hnb
      · have r := filter_eval₁ hP S3Val.equiv (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
          hdes (classicalNeg (Term.var 0))
          (classicalOr (classicalNeg (classicalOr (Term.var 0) (Term.var 1))) (Term.var 1))
          (by decide) (x := a) (y := b)
          (by simpa only [realize_classicalNeg, Term.realize_var, Matrix.cons_val_zero] using hna)
        exact ((hor_iff _ _).mp (by simpa only [realize_classicalOr, realize_classicalNeg,
          Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one] using r)).resolve_right hb
      · have r := filter_eval₁ hP S3Val.equiv (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
          hdes (classicalNeg (Term.var 1))
          (classicalOr (classicalNeg (classicalOr (Term.var 0) (Term.var 1))) (Term.var 0))
          (by decide) (x := a) (y := b)
          (by simpa only [realize_classicalNeg, Term.realize_var, Matrix.cons_val_one,
            Matrix.cons_val_zero] using hnb)
        exact ((hor_iff _ _).mp (by simpa only [realize_classicalOr, realize_classicalNeg,
          Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one] using r)).resolve_right ha
  exact strictSepFun_or isSubclassicalMatrix_matSt S3Val.equiv zeroVal_matSt halfVal_matSt
    oneVal_matSt (fun _ _ ↦ rfl) hor_iff hnot_both
    (fun px pnx py pny ↦ (pnx || pny) && !px && !py)
    (fun a b px pnx py pny hpa hpna hpb hpnb ↦ by
      simp only [hnor_iff a b, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ne_eq,
        Bool.eq_false_iff, hpa, hpna, hpb, hpnb, and_assoc])
    (by decide) x y

/-! ### 4. Bochvar Logic `B` -/

/-- A term evaluates to `½` in `WK` if and only if some variable occurring in it evaluates to
`½`. -/
theorem wk_realize_eq_half_iff {Var : Type uV} [DecidableEq Var]
    (t : classicalPropLang.Term Var) (w : Var → WKVal) :
    t.realize w = WKVal.ofVal .half ↔ ∃ z ∈ t.varFinset, w z = WKVal.ofVal .half := by
  induction t with
  | var z => simp
  | func f ts ih =>
    have hbin : ∀ (ts' : Fin 2 → classicalPropLang.Term Var)
        (_ : ∀ i : Fin 2, (ts' i).realize w = WKVal.ofVal .half ↔
          ∃ z ∈ (ts' i).varFinset, w z = WKVal.ofVal .half)
        (g : WKVal → WKVal → WKVal),
        (∀ a b : WKVal, g a b = WKVal.ofVal .half ↔
          a = WKVal.ofVal .half ∨ b = WKVal.ofVal .half) →
        (g ((ts' 0).realize w) ((ts' 1).realize w) = WKVal.ofVal .half ↔
          ∃ z ∈ Finset.univ.biUnion (fun i ↦ (ts' i).varFinset), w z = WKVal.ofVal .half) := by
      intro ts' ih' g hg
      rw [hg, ih' 0, ih' 1]; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      refine ⟨fun h ↦ h.elim (fun ⟨z, hz, hw⟩ ↦ ⟨z, ⟨0, hz⟩, hw⟩)
          (fun ⟨z, hz, hw⟩ ↦ ⟨z, ⟨1, hz⟩, hw⟩),
        fun ⟨z, ⟨i, hi⟩, hw⟩ ↦ Fin.cases (fun h ↦ Or.inl ⟨z, h, hw⟩)
          (fun j h ↦ by rw [Fin.eq_zero j] at h; exact Or.inr ⟨z, h, hw⟩) i hi⟩
    cases f with
    | andSym =>
      change WKVal.ofVal (wkAnd ((ts 0).realize w).val ((ts 1).realize w).val) = _ ↔ _
      exact hbin ts ih (fun a b ↦ WKVal.ofVal (wkAnd a.val b.val))
        (fun ⟨a⟩ ⟨b⟩ ↦ by simp only [WKVal.ofVal_inj]; cases a <;> cases b <;> decide)
    | orSym =>
      change WKVal.ofVal (wkOr ((ts 0).realize w).val ((ts 1).realize w).val) = _ ↔ _
      exact hbin ts ih (fun a b ↦ WKVal.ofVal (wkOr a.val b.val))
        (fun ⟨a⟩ ⟨b⟩ ↦ by simp only [WKVal.ofVal_inj]; cases a <;> cases b <;> decide)
    | negSym =>
      have hwk : ∀ a : WKVal, WKVal.ofVal a.val.neg = WKVal.ofVal .half ↔
          a = WKVal.ofVal .half := fun ⟨a⟩ ↦ by
        simp only [WKVal.ofVal_inj]; cases a <;> decide
      change WKVal.ofVal ((ts 0).realize w).val.neg = _ ↔ _
      rw [hwk, ih 0]; simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨z, hz, hw⟩ ↦ ⟨z, ⟨0, hz⟩, hw⟩,
        fun ⟨z, ⟨i, hi⟩, hw⟩ ↦ ⟨z, by rw [Fin.eq_zero i] at hi; exact hi, hw⟩⟩

/-- Every conclusion entailed by a satisfiable finite premise set in `B` uses only variables
occurring in the premises. -/
theorem matB_varFinset_subset_of_sat {Var : Type uV} [DecidableEq Var]
    {Δ : Finset (classicalPropLang.Term Var)} {φ : classicalPropLang.Term Var}
    (hsat : ∃ w₀ : Var → WKVal, ∀ δ ∈ Δ, δ.realize w₀ ∈ matB.designated)
    (hent : matB.Entails (↑Δ : Set (classicalPropLang.Term Var)) φ) :
    φ.varFinset ⊆ Δ.biUnion Term.varFinset := by
  intro x hx; by_contra hxΔ; rcases hsat with ⟨w₀, hw₀⟩
  let w₁ : Var → WKVal := fun z ↦ if z = x then WKVal.ofVal .half else w₀ z
  have hΔ₁ : ∀ δ ∈ Δ, δ.realize w₁ ∈ matB.designated := fun δ hδ ↦ by
    rw [term_realize_congr (v₂ := w₀) fun z hz ↦ by
      dsimp only [w₁]; exact ite_eq_right_iff.mpr fun h ↦
        absurd (Finset.mem_biUnion.mpr ⟨δ, hδ, h ▸ hz⟩) hxΔ]
    exact hw₀ δ hδ
  have hφ₁ : φ.realize w₁ ∈ matB.designated := hent w₁ hΔ₁
  have hhalf := (wk_realize_eq_half_iff φ w₁).mpr ⟨x, hx, by simp [w₁]⟩
  rw [hhalf] at hφ₁
  change WKVal.ofVal .half ∈ ({WKVal.ofVal .one} : Set WKVal) at hφ₁
  simp only [Set.mem_singleton_iff, WKVal.ofVal_inj] at hφ₁
  exact absurd hφ₁ (by decide)

/-- The algebraic class of Bochvar logic `B` is the quasivariety generated by `WK`. -/
theorem hasQuasivarietyAlg_matB (Var : Type uV) [Infinite Var] :
    HasQuasivarietyAlg matB (logicB Var) := by
  have : Finite matB := isSubclassicalMatrix_matB.finite
  let toVal : matB → ThreeVal := WKVal.equiv.symm
  have hmemB : ∀ a : matB, a ∈ matB.designated ↔ toVal a = .one := fun a ↦ by
    obtain ⟨x, rfl⟩ := WKVal.equiv.surjective (a : WKVal)
    change WKVal.ofVal x ∈ ({WKVal.ofVal .one} : Set WKVal) ↔ x = .one
    simp only [Set.mem_singleton_iff, WKVal.ofVal_inj]
  have hnegB : ∀ a : matB, toVal (semNeg (LHom.id _) a) = (toVal a).neg := fun _ ↦ rfl
  have horB : ∀ a b : matB, toVal (semOr (LHom.id _) a b) = wkOr (toVal a) (toVal b) :=
    fun _ _ ↦ rfl
  have hdes : ∀ x : ThreeVal, WKVal.equiv x ∈ matB.designated ↔ isOne x = true := fun x ↦ by
    change WKVal.ofVal x ∈ ({WKVal.ofVal .one} : Set WKVal) ↔ isOne x = true
    simp only [Set.mem_singleton_iff, WKVal.ofVal_inj]
    cases x <;> decide
  refine hasQuasivarietyAlg_of_maximal_filter_sep matB (LHom.id _)
    isSubclassicalMatrix_matB Var fun B hB v₀ P hPmax ↦ ?_
  classical
  have hP := hPmax.1.1
  let C : Set B := {z : B | semOr (LHom.id _) z (semNeg (LHom.id _) z) ∈ P}
  have hdneg := semNeg_semNeg_of_algClass isSubclassicalMatrix_matB hB
  have hnot_both := filter_not_both_neg hP hPmax.1.2 (by
    rintro a ⟨h1, h2⟩
    rw [hmemB] at h1 h2; rw [hnegB] at h2
    cases ha : toVal a <;> rw [ha] at h1 h2 <;>
      first | exact absurd h1 (by decide) | exact absurd h2 (by decide))
  have hP_sub_C : P ⊆ C := fun z hz ↦ by
    simpa only [C, Set.mem_ofPred_eq, realize_classicalOr, realize_classicalNeg, Term.realize_var,
      Matrix.cons_val_zero] using filter_eval₁ hP WKVal.equiv (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ ↦ rfl) hdes (Term.var 0) (classicalOr (Term.var 0) (classicalNeg (Term.var 0)))
      (by decide) (x := z) (y := z)
      (by simpa only [Term.realize_var, Matrix.cons_val_zero] using hz)
  have hB_or_comm : ∀ x y : B, semOr (LHom.id _) x y = semOr (LHom.id _) y x := fun x y ↦ by
    simpa only [realize_classicalOr, Term.realize_var, Matrix.cons_val_zero,
      Matrix.cons_val_one] using algClass_eq_eval hB WKVal.equiv (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) (fun _ ↦ rfl) (classicalOr (Term.var 0) (Term.var 1))
      (classicalOr (Term.var 1) (Term.var 0)) (by decide) x y
  have hC_neg : ∀ z : B, semNeg (LHom.id _) z ∈ C ↔ z ∈ C := fun z ↦ by
    change semOr (LHom.id _) (semNeg (LHom.id _) z)
        (semNeg (LHom.id _) (semNeg (LHom.id _) z)) ∈ P ↔ _
    rw [hdneg z, hB_or_comm]; rfl
  have hC_or : ∀ x y : B, semOr (LHom.id _) x y ∈ C ↔ x ∈ C ∧ y ∈ C := fun x y ↦
    ⟨fun h ↦
      ⟨(by
        simpa only [C, Set.mem_ofPred_eq, realize_classicalOr, realize_classicalNeg,
          Term.realize_var, Matrix.cons_val_zero] using filter_eval₁ hP WKVal.equiv
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) hdes
          (classicalOr (classicalOr (Term.var 0) (Term.var 1))
            (classicalNeg (classicalOr (Term.var 0) (Term.var 1))))
          (classicalOr (Term.var 0) (classicalNeg (Term.var 0))) (by decide)
          (x := x) (y := y) (by simpa only [C, Set.mem_ofPred_eq, realize_classicalOr,
            realize_classicalNeg, Term.realize_var, Matrix.cons_val_zero,
            Matrix.cons_val_one] using h)),
       (by
        simpa only [C, Set.mem_ofPred_eq, realize_classicalOr, realize_classicalNeg,
          Term.realize_var, Matrix.cons_val_one, Matrix.cons_val_zero] using filter_eval₁ hP
          WKVal.equiv (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) hdes
          (classicalOr (classicalOr (Term.var 0) (Term.var 1))
            (classicalNeg (classicalOr (Term.var 0) (Term.var 1))))
          (classicalOr (Term.var 1) (classicalNeg (Term.var 1))) (by decide)
          (x := x) (y := y) (by simpa only [C, Set.mem_ofPred_eq, realize_classicalOr,
            realize_classicalNeg, Term.realize_var, Matrix.cons_val_zero,
            Matrix.cons_val_one] using h))⟩,
     fun ⟨hx, hy⟩ ↦ by
       simpa only [C, Set.mem_ofPred_eq, realize_classicalOr, realize_classicalNeg,
         Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one] using filter_eval₂ hP
         WKVal.equiv (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) hdes
         (classicalOr (Term.var 0) (classicalNeg (Term.var 0)))
         (classicalOr (Term.var 1) (classicalNeg (Term.var 1)))
         (classicalOr (classicalOr (Term.var 0) (Term.var 1))
           (classicalNeg (classicalOr (Term.var 0) (Term.var 1))))
         (by decide) (x := x) (y := y)
         (by simpa only [C, Set.mem_ofPred_eq, realize_classicalOr, realize_classicalNeg,
           Term.realize_var, Matrix.cons_val_zero] using hx)
         (by simpa only [C, Set.mem_ofPred_eq, realize_classicalOr, realize_classicalNeg,
           Term.realize_var, Matrix.cons_val_one, Matrix.cons_val_zero] using hy)⟩
  have hFu_imp : ∀ u : B, u ∈ C → u ∉ P → semNeg (LHom.id _) u ∉ P →
      semOr (LHom.id _) (semNeg (LHom.id _) u) v₀ ∈ P := fun u hu hu_not hnu ↦ by
    let Fu : Set B := {z : B | semOr (LHom.id _) (semNeg (LHom.id _) u) z ∈ P}
    have hP_Fu : P ⊆ Fu := fun z hz ↦ show semOr (LHom.id _) (semNeg (LHom.id _) u) z ∈ P from by
      simpa only [realize_classicalOr, realize_classicalNeg, Term.realize_var,
        Matrix.cons_val_zero, Matrix.cons_val_one] using filter_eval₂ hP WKVal.equiv
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) hdes
        (classicalOr (Term.var 0) (classicalNeg (Term.var 0))) (Term.var 1)
        (classicalOr (classicalNeg (Term.var 0)) (Term.var 1)) (by decide)
        (x := u) (y := z)
        (by simpa only [C, Set.mem_ofPred_eq, realize_classicalOr, realize_classicalNeg,
          Term.realize_var, Matrix.cons_val_zero] using hu)
        (by simpa only [Term.realize_var, Matrix.cons_val_one, Matrix.cons_val_zero] using hz)
    have hu_Fu : u ∈ Fu := by
      change semOr (LHom.id _) (semNeg (LHom.id _) u) u ∈ P; rw [hB_or_comm]; exact hu
    have hFu_filt : (matB.logic Var).IsLogicFilter Fu := fun Γ φ hΓφ v hv ↦ by
      obtain ⟨Δ, hΔΓ, hΔφ⟩ := matB.isFinitary_logic Var hΓφ
      obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (Δ.biUnion Term.varFinset ∪ φ.varFinset)
      have hyΔ : ∀ δ ∈ Δ, y ∉ δ.varFinset := fun δ hδ hm ↦
        hy (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨δ, hδ, hm⟩))
      have hyφ : y ∉ φ.varFinset := fun hm ↦ hy (Finset.mem_union_right _ hm)
      let v' : Var → B := fun z ↦ if z = y then u else v z
      have hv_congr : ∀ t : classicalPropLang.Term Var, y ∉ t.varFinset →
          t.realize v' = t.realize v := fun t ht ↦ term_realize_congr fun z hz ↦ by
        dsimp only [v']; exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hz) ht
      have hv'_prem : ∀ ψ ∈ insert (classicalOr (Term.var y) (classicalNeg (Term.var y)))
          ((fun δ ↦ classicalOr (classicalNeg (Term.var y)) δ) '' ↑Δ), ψ.realize v' ∈ P := by
        rintro ψ (rfl | ⟨δ, hδ, rfl⟩)
        · simp only [realize_classicalOr, realize_classicalNeg, Term.realize_var, v', ↓reduceIte]
          exact hu
        · simp only [realize_classicalOr, realize_classicalNeg, Term.realize_var, v', ↓reduceIte,
            hv_congr δ (hyΔ δ hδ)]
          exact hv δ (hΔΓ hδ)
      have h_all_sat : ∀ w : Var → matB, toVal (w y) = .one →
          (∀ ψ ∈ insert (classicalOr (Term.var y) (classicalNeg (Term.var y)))
            ((fun δ ↦ classicalOr (classicalNeg (Term.var y)) δ) '' ↑Δ),
            ψ.realize w ∈ matB.designated) → ∀ δ ∈ Δ, δ.realize w ∈ matB.designated :=
        fun w hy1 hw δ hδ ↦ by
          have hδw := hw _ (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hδ))
          simp only [hmemB, realize_classicalOr, realize_classicalNeg, Term.realize_var,
            horB, hnegB] at hδw ⊢
          rw [hy1] at hδw
          cases hd : toVal (δ.realize w)
          · rw [hd] at hδw; exact absurd hδw (by decide)
          · rw [hd] at hδw; exact absurd hδw (by decide)
          · rfl
      by_cases hsat : ∃ w₀ : Var → WKVal, ∀ δ ∈ Δ, δ.realize w₀ ∈ matB.designated
      · have hsub := matB_varFinset_subset_of_sat hsat hΔφ
        have hent : (matB.logic Var).Entails
            (insert (classicalOr (Term.var y) (classicalNeg (Term.var y)))
              ((fun δ ↦ classicalOr (classicalNeg (Term.var y)) δ) '' ↑Δ))
            (classicalOr (classicalNeg (Term.var y)) φ) := by
          rw [LogicalMatrix.logic_entails, LogicalMatrix.entails_iff]; intro w hw
          have hwy := hw _ (Set.mem_insert _ _)
          simp only [hmemB, realize_classicalOr, realize_classicalNeg, Term.realize_var,
            horB, hnegB] at hwy ⊢
          cases hy_val : toVal (w y) with
          | half => rw [hy_val] at hwy; exact absurd hwy (by decide)
          | zero =>
            have hφ_ne : toVal (φ.realize w) ≠ .half := fun hφh ↦ by
              obtain ⟨z, hz, hzh⟩ := (wk_realize_eq_half_iff φ w).mp (WKVal.ext hφh)
              obtain ⟨δ, hδ, hzδ⟩ := Finset.mem_biUnion.mp (hsub hz)
              have hδw := hw _ (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hδ))
              have hδ_half : toVal (δ.realize w) = .half :=
                congrArg WKVal.val ((wk_realize_eq_half_iff δ w).mpr ⟨z, hzδ, hzh⟩)
              simp only [hmemB, realize_classicalOr, realize_classicalNeg, Term.realize_var,
                horB, hnegB, hy_val, hδ_half] at hδw
              exact absurd hδw (by decide)
            cases hφv : toVal (φ.realize w) with
            | half => exact absurd hφv hφ_ne
            | zero => rfl
            | one => rfl
          | one =>
            have hφw := hΔφ w (h_all_sat w hy_val hw)
            rw [hmemB] at hφw
            rw [hφw]; rfl
        have hres := VarSententialLogic.isLogicFilter_iff.mp hP hent v' hv'_prem
        simp only [realize_classicalOr, realize_classicalNeg, Term.realize_var, v', ↓reduceIte,
          hv_congr φ hyφ] at hres
        exact hres
      · have hent : (matB.logic Var).Entails
            (insert (classicalOr (Term.var y) (classicalNeg (Term.var y)))
              ((fun δ ↦ classicalOr (classicalNeg (Term.var y)) δ) '' ↑Δ))
            (classicalNeg (Term.var y)) := by
          rw [LogicalMatrix.logic_entails, LogicalMatrix.entails_iff]; intro w hw
          have hwy := hw _ (Set.mem_insert _ _)
          simp only [hmemB, realize_classicalOr, realize_classicalNeg, Term.realize_var,
            horB, hnegB] at hwy ⊢
          cases hy_val : toVal (w y) with
          | zero => rfl
          | half => rw [hy_val] at hwy; exact absurd hwy (by decide)
          | one => exact absurd ⟨w, h_all_sat w hy_val hw⟩ hsat
        have hres := VarSententialLogic.isLogicFilter_iff.mp hP hent v' hv'_prem
        simp only [realize_classicalNeg, Term.realize_var, v', ↓reduceIte] at hres
        exact False.elim (hnu hres)
    by_contra hv₀F
    exact absurd (hPmax.2 ⟨hFu_filt, hv₀F⟩ hP_Fu hu_Fu) hu_not
  have hC_em : ∀ u : B, u ∈ C → u ∈ P ∨ semNeg (LHom.id _) u ∈ P := fun u hu ↦ by
    by_cases h1 : u ∈ P; · exact Or.inl h1
    by_cases h2 : semNeg (LHom.id _) u ∈ P; · exact Or.inr h2
    exfalso
    have hp1 := hFu_imp u hu h1 h2
    have hp2 : semOr (LHom.id _) u v₀ ∈ P := by
      have := hFu_imp (semNeg (LHom.id _) u) ((hC_neg u).mpr hu) h2 (by rwa [hdneg u])
      rwa [hdneg u] at this
    exact hPmax.1.2 <| by
      simpa only [Term.realize_var, Matrix.cons_val_one, Matrix.cons_val_zero] using
        filter_eval₃ hP WKVal.equiv (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) hdes
        (classicalOr (Term.var 0) (classicalNeg (Term.var 0)))
        (classicalOr (classicalNeg (Term.var 0)) (Term.var 1))
        (classicalOr (Term.var 0) (Term.var 1)) (Term.var 1) (by decide)
        (x := u) (y := v₀)
        (by simpa only [C, Set.mem_ofPred_eq, realize_classicalOr, realize_classicalNeg,
          Term.realize_var, Matrix.cons_val_zero] using hu)
        (by simpa only [realize_classicalOr, realize_classicalNeg, Term.realize_var,
          Matrix.cons_val_zero, Matrix.cons_val_one] using hp1)
        (by simpa only [realize_classicalOr, Term.realize_var, Matrix.cons_val_zero,
          Matrix.cons_val_one] using hp2)
  let f : B → matB := fun z ↦
    WKVal.ofVal (if z ∈ P then .one else if z ∈ C then .zero else .half)
  have hor_left_c : ∀ x y : B, x ∈ P → y ∈ C → semOr (LHom.id _) x y ∈ P := fun x y hx hy ↦ by
    simpa only [realize_classicalOr, Term.realize_var, Matrix.cons_val_zero,
      Matrix.cons_val_one] using filter_eval₂ hP WKVal.equiv (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ ↦ rfl) hdes (Term.var 0) (classicalOr (Term.var 1) (classicalNeg (Term.var 1)))
      (classicalOr (Term.var 0) (Term.var 1)) (by decide)
      (x := x) (y := y)
      (by simpa only [Term.realize_var, Matrix.cons_val_zero] using hx)
      (by simpa only [C, Set.mem_ofPred_eq, realize_classicalOr, realize_classicalNeg,
        Term.realize_var, Matrix.cons_val_one, Matrix.cons_val_zero] using hy)
  refine ⟨mkClassicalHom hB
    (by rintro (a : WKVal) (b : WKVal); rcases a with ⟨a⟩; rcases b with ⟨b⟩
        cases a <;> cases b <;> rfl)
    f (fun x ↦ ?_) (fun x y ↦ ?_), ?_, ?_⟩
  · dsimp only [f]
    change WKVal.ofVal _ = semNeg (LHom.id _) (WKVal.ofVal _)
    rw [WKVal.semNeg_eq, WKVal.val_ofVal]
    by_cases hxC : x ∈ C
    · rcases hC_em x hxC with hx | hnx
      · have hnx' : semNeg (LHom.id _) x ∉ P := fun h ↦ hnot_both x ⟨hx, h⟩
        simp only [(hC_neg x).mpr hxC, hx, hnx', ↓reduceIte, ThreeVal.neg_one]
      · have hx' : x ∉ P := fun h ↦ hnot_both x ⟨h, hnx⟩
        simp only [hxC, hx', hnx, ↓reduceIte, ThreeVal.neg_zero]
    · have hx' : x ∉ P := fun h ↦ hxC (hP_sub_C h)
      have hnxC : semNeg (LHom.id _) x ∉ C := fun h ↦ hxC ((hC_neg x).mp h)
      have hnx' : semNeg (LHom.id _) x ∉ P := fun h ↦ hnxC (hP_sub_C h)
      simp only [hxC, hnxC, hx', hnx', ↓reduceIte, ThreeVal.neg_half]
  · dsimp only [f]
    change WKVal.ofVal _ = semOr (LHom.id _) (WKVal.ofVal _) (WKVal.ofVal _)
    rw [WKVal.semOr_eq, WKVal.val_ofVal, WKVal.val_ofVal]
    by_cases hxC : x ∈ C
    · by_cases hyC : y ∈ C
      · have hxyC : semOr (LHom.id _) x y ∈ C := (hC_or x y).mpr ⟨hxC, hyC⟩
        by_cases hxP : x ∈ P <;> by_cases hyP : y ∈ P
        · simp only [hxP, hyP, hor_left_c x y hxP hyC, ↓reduceIte]; rfl
        · simp only [hxP, hyP, hyC, hor_left_c x y hxP hyC, ↓reduceIte]; rfl
        · have hxyP : semOr (LHom.id _) x y ∈ P := hB_or_comm y x ▸ hor_left_c y x hyP hxC
          simp only [hxP, hxC, hyP, hxyP, ↓reduceIte]; rfl
        · have hnor : semNeg (LHom.id _) (semOr (LHom.id _) x y) ∈ P := by
            simpa only [realize_classicalNeg, realize_classicalOr, Term.realize_var,
              Matrix.cons_val_zero, Matrix.cons_val_one] using filter_eval₂ hP WKVal.equiv
              (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) hdes
              (classicalNeg (Term.var 0)) (classicalNeg (Term.var 1))
              (classicalNeg (classicalOr (Term.var 0) (Term.var 1))) (by decide) (x := x) (y := y)
              (by simpa only [realize_classicalNeg, Term.realize_var,
                Matrix.cons_val_zero] using (hC_em x hxC).resolve_left hxP)
              (by simpa only [realize_classicalNeg, Term.realize_var,
                Matrix.cons_val_one, Matrix.cons_val_zero] using (hC_em y hyC).resolve_left hyP)
          have hxyP : semOr (LHom.id _) x y ∉ P := fun h ↦ hnot_both _ ⟨h, hnor⟩
          simp only [hxP, hxC, hyP, hyC, hxyP, hxyC, ↓reduceIte]; rfl
      · have hxyC : semOr (LHom.id _) x y ∉ C := fun h ↦ hyC ((hC_or x y).mp h).2
        have hxyP : semOr (LHom.id _) x y ∉ P := fun h ↦ hxyC (hP_sub_C h)
        have hyP : y ∉ P := fun h ↦ hyC (hP_sub_C h)
        simp only [hyP, hyC, hxyP, hxyC, ↓reduceIte]; split_ifs <;> rfl
    · have hxyC : semOr (LHom.id _) x y ∉ C := fun h ↦ hxC ((hC_or x y).mp h).1
      have hxyP : semOr (LHom.id _) x y ∉ P := fun h ↦ hxyC (hP_sub_C h)
      have hxP : x ∉ P := fun h ↦ hxC (hP_sub_C h)
      simp only [hxP, hxC, hxyP, hxyC, ↓reduceIte]; split_ifs <;> rfl
  · intro z hz
    rw [mkClassicalHom_apply, hmemB]
    change (if z ∈ P then ThreeVal.one else if z ∈ C then .zero else .half) = .one
    simp only [hz, ↓reduceIte]
  · rw [mkClassicalHom_apply, hmemB]
    change (if v₀ ∈ P then ThreeVal.one else if v₀ ∈ C then .zero else .half) ≠ .one
    simp only [hPmax.1.2, ↓reduceIte]
    split_ifs <;> decide

/-! ### 5. Bundled Summary Across All Nine Example Logics -/

/-- All nine subclassical logics (`K₃`, `LP`, `B`, `PWK`, `RM₃`, `S`, `S_t`, `Ł₃`, `J₃`) satisfy
the quasivariety algebraic-class property `HasQuasivarietyAlg` over any infinite variable set. -/
theorem hasQuasivarietyAlg_example_logics (Var : Type uV) [Infinite Var] :
    HasQuasivarietyAlg matK3 (logicK3 Var) ∧
    HasQuasivarietyAlg matLP (logicLP Var) ∧
    HasQuasivarietyAlg matB (logicB Var) ∧
    HasQuasivarietyAlg matPWK (logicPWK Var) ∧
    HasQuasivarietyAlg matRM3 (logicRM3 Var) ∧
    HasQuasivarietyAlg matS (logicS Var) ∧
    HasQuasivarietyAlg matSt (logicSt Var) ∧
    HasQuasivarietyAlg matL3 (logicL3 Var) ∧
    HasQuasivarietyAlg matJ3 (logicJ3 Var) :=
  ⟨hasQuasivarietyAlg_matK3 Var, hasQuasivarietyAlg_matLP Var, hasQuasivarietyAlg_matB Var,
   hasQuasivarietyAlg_matPWK Var, hasQuasivarietyAlg_matRM3 Var, hasQuasivarietyAlg_matS Var,
   hasQuasivarietyAlg_matSt Var, hasQuasivarietyAlg_matL3 Var, hasQuasivarietyAlg_matJ3 Var⟩

end Papers.arxiv_2502_08257
