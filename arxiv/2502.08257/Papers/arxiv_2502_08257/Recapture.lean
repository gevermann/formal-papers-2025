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
public import Papers.arxiv_2502_08257.ConucleusRepresentation
public import Papers.arxiv_2502_08257.ExternalEquivalences

/-!
# External Operators and Classical Recapture

Formalization of Section 5 (*External operators and classical recapture*,
`main.tex`, `arXiv:2502.08257v1`, lines 679–822) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): Proposition 5.1, Example 5.2,
Definition 5.3, Theorems 5.4–5.5 and `Ł₃` comparison,
Fact 5.6, and Definition 5.7 / Theorem 5.8.
-/

public section
universe u u₁ u₂ v v₁ v₂ uV w
namespace Papers.arxiv_2502_08257
open FirstOrder Language LogicalMatrix CategoryTheory

private lemma fin2_vec {α : Type*} (ts : Fin 2 → α) : ts = ![ts 0, ts 1] :=
  funext fun i ↦ Fin.cases rfl (fun j ↦ by rw [Fin.eq_zero j]; rfl) i
private lemma fin1_vec {α : Type*} (ts : Fin 1 → α) : ts = ![ts 0] :=
  funext fun i ↦ by rw [Fin.eq_zero i]; rfl
private lemma mem_singleton_val_iff {A : Type} (val : A → ThreeVal) (ofVal : ThreeVal → A)
    (h : ∀ a, ofVal (val a) = a) (hv : ∀ x, val (ofVal x) = x) (a : A) :
    a ∈ ({ofVal .one} : Set A) ↔ val a = .one :=
  ⟨fun ha ↦ by rw [Set.mem_singleton_iff.mp ha, hv], fun ha ↦ by rw [← h a, ha]; rfl⟩
private lemma mem_pair_val_iff {A : Type} (val : A → ThreeVal) (ofVal : ThreeVal → A)
    (h : ∀ a, ofVal (val a) = a) (hv : ∀ x, val (ofVal x) = x) (a : A) :
    a ∈ ({ofVal .one, ofVal .half} : Set A) ↔ val a = .one ∨ val a = .half :=
  ⟨fun ha ↦ (Set.mem_insert_iff.mp ha).imp (fun e ↦ by rw [e, hv])
    (fun e ↦ by rw [Set.mem_singleton_iff.mp e, hv]), fun ha ↦ ha.elim
    (fun e ↦ by rw [← h a, e]; exact Set.mem_insert _ _)
    (fun e ↦ by rw [← h a, e]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
private lemma realize_const_half {A : Type} [classicalPropLang.Structure A] (h : A)
    (hAnd : semAnd (LHom.id _) h h = h) (hOr : semOr (LHom.id _) h h = h)
    (hNeg : semNeg (LHom.id _) h = h) {Var : Type uV} (φ : classicalPropLang.Term Var) :
    φ.realize (fun _ ↦ h) = h := by
  induction φ with
  | var _ => rfl
  | func f ts ih =>
    rw [Term.realize_func, funext ih]; cases f
    · rw [fin2_vec (fun _ ↦ h)]; exact hAnd
    · rw [fin2_vec (fun _ ↦ h)]; exact hOr
    · rw [fin1_vec (fun _ ↦ h)]; exact hNeg
private lemma not_isTheorem_of_const_half {A : Type} [classicalPropLang.Structure A] (F : Set A)
    (h : A) (hnot : h ∉ F) (hAnd : semAnd (LHom.id _) h h = h) (hOr : semOr (LHom.id _) h h = h)
    (hNeg : semNeg (LHom.id _) h = h) {Var : Type uV} (φ : classicalPropLang.Term Var) :
    ¬ ((LogicalMatrix.of classicalPropLang A F).logic Var).IsTheorem φ := fun hthm ↦ by
  have h1 := (entails_empty (LogicalMatrix.of classicalPropLang A F)).mp
    ((logic_entails _).mp hthm) (fun _ ↦ h)
  change Term.realize (fun _ ↦ h) φ ∈ F at h1
  rw [realize_const_half h hAnd hOr hNeg φ] at h1; exact hnot h1

/-! ### 1. Inference Recapture and `PWKᵉ` / `Bᵉ` Examples -/

section InferenceRecapture
/-- Variable substitution `x ↦ Δ₁ x` into `(ExternalLang L).Term Var`. -/
@[expose] def deltaOneSubst (L : Language.{u, v}) (Var : Type uV) :
    Var → (ExternalLang L).Term Var := fun x ↦ extDeltaOne (Term.var x)
theorem deltaOneSubst_def (L : Language.{u, v}) (Var : Type uV) :
    deltaOneSubst L Var = fun x ↦ extDeltaOne (Term.var x) := rfl
@[simp] theorem deltaOneSubst_apply (L : Language.{u, v}) (Var : Type uV) (x : Var) :
    deltaOneSubst L Var x = extDeltaOne (Term.var x) := rfl

section ClassicalSubst
variable {L : Language.{u, v}} {Var : Type uV} (g : classicalPropLang →ᴸ L)
/-- Classical-to-external recapture translation `φ ↦ φ^g[x := Δ₁ x]`. -/
@[expose] def classicalToExtSubst (φ : classicalPropLang.Term Var) : (ExternalLang L).Term Var :=
  ((externalClassicalHom g).onTerm φ).subst (deltaOneSubst L Var)
theorem classicalToExtSubst_def (φ : classicalPropLang.Term Var) : classicalToExtSubst g φ =
    ((externalClassicalHom g).onTerm φ).subst (deltaOneSubst L Var) := rfl
@[simp] theorem classicalToExtSubst_var (x : Var) :
    classicalToExtSubst g (Term.var x) = extDeltaOne (Term.var x) := rfl
@[simp] theorem classicalToExtSubst_classicalAnd (φ ψ : classicalPropLang.Term Var) :
    classicalToExtSubst g (classicalAnd φ ψ) = fragAnd (externalClassicalHom g)
      (classicalToExtSubst g φ) (classicalToExtSubst g ψ) := by
  rw [classicalToExtSubst_def, onTerm_classicalAnd, subst_fragAnd]; rfl
@[simp] theorem classicalToExtSubst_classicalOr (φ ψ : classicalPropLang.Term Var) :
    classicalToExtSubst g (classicalOr φ ψ) = fragOr (externalClassicalHom g)
      (classicalToExtSubst g φ) (classicalToExtSubst g ψ) := by
  rw [classicalToExtSubst_def, onTerm_classicalOr, subst_fragOr]; rfl
@[simp] theorem classicalToExtSubst_classicalNeg (φ : classicalPropLang.Term Var) :
    classicalToExtSubst g (classicalNeg φ) =
      fragNeg (externalClassicalHom g) (classicalToExtSubst g φ) := by
  rw [classicalToExtSubst_def, onTerm_classicalNeg, subst_fragNeg]; rfl
@[simp] theorem classicalToExtSubst_classicalImp (φ ψ : classicalPropLang.Term Var) :
    classicalToExtSubst g (classicalImp φ ψ) = fragOr (externalClassicalHom g)
      (fragNeg (externalClassicalHom g) (classicalToExtSubst g φ)) (classicalToExtSubst g ψ) := by
  rw [classicalImp_def, classicalToExtSubst_classicalOr, classicalToExtSubst_classicalNeg]
end ClassicalSubst

section ExternalMapSection
variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {Var : Type uV} (g : L₁ →ᴸ L₂)
/-- Functorial extension of `g : L₁ →ᴸ L₂` to `ExternalLang L₁ →ᴸ ExternalLang L₂`. -/
@[expose] def externalMap : ExternalLang L₁ →ᴸ ExternalLang L₂ where
  onFunction | _, .base f => ExternalFunc.base (g.onFunction f) | _, .deltaOneSym => .deltaOneSym
  onRelation _ r := g.onRelation r
theorem externalMap_def : externalMap g = {
    onFunction := fun | _, .base f => .base (g.onFunction f) | _, .deltaOneSym => .deltaOneSym
    onRelation := fun _ r ↦ g.onRelation r } := rfl
@[simp] theorem externalMap_onFunction_base {n : ℕ} (f : L₁.Functions n) :
    (externalMap g).onFunction (ExternalFunc.base f) = ExternalFunc.base (g.onFunction f) := rfl
@[simp] theorem externalMap_onFunction_deltaOneSym :
    (externalMap g).onFunction (ExternalFunc.deltaOneSym (L := L₁)) = .deltaOneSym := rfl
theorem onTerm_externalMap_fragAnd (h : classicalPropLang →ᴸ L₁)
    (φ ψ : (ExternalLang L₁).Term Var) : (externalMap g).onTerm
    (fragAnd (externalClassicalHom h) φ ψ) = fragAnd (externalClassicalHom (g.comp h))
    ((externalMap g).onTerm φ) ((externalMap g).onTerm ψ) := by rw [onTerm_fragAnd]; rfl
theorem onTerm_externalMap_fragOr (h : classicalPropLang →ᴸ L₁)
    (φ ψ : (ExternalLang L₁).Term Var) : (externalMap g).onTerm
    (fragOr (externalClassicalHom h) φ ψ) = fragOr (externalClassicalHom (g.comp h))
    ((externalMap g).onTerm φ) ((externalMap g).onTerm ψ) := by rw [onTerm_fragOr]; rfl
theorem onTerm_externalMap_fragNeg (h : classicalPropLang →ᴸ L₁)
    (φ : (ExternalLang L₁).Term Var) : (externalMap g).onTerm (fragNeg (externalClassicalHom h) φ) =
    fragNeg (externalClassicalHom (g.comp h)) ((externalMap g).onTerm φ) := by
  rw [onTerm_fragNeg]; rfl
@[simp] theorem onTerm_externalMap_extDeltaOne (φ : (ExternalLang L₁).Term Var) :
    (externalMap g).onTerm (extDeltaOne φ) = extDeltaOne ((externalMap g).onTerm φ) := by
  rw [extDeltaOne_def, extDeltaOne_def]; change Term.func _ _ = Term.func _ _
  congr 1; funext i; rw [Fin.eq_zero i]; rfl
end ExternalMapSection

/-- Standard external Boolean `Structure` on `Bool` (`&&`, `||`, `!`, `Δ₁ = id`). -/
@[expose, instance_reducible] def boolExternalStruct :
    (ExternalLang classicalPropLang).Structure Bool where
  funMap
    | .base .andSym, xs => xs 0 && xs 1 | .base .orSym, xs => xs 0 || xs 1
    | .base .negSym, xs => !(xs 0) | .deltaOneSym, xs => xs 0
  RelMap r _ := Empty.elim r
/-- Two-element classical external matrix `⟨B₂ᵉ, {true}⟩` with `Δ₁ = id`. -/
@[expose] def boolExternalMatrix : (ExternalLang classicalPropLang).LogicalMatrix.{0, 0, 0} :=
  @LogicalMatrix.of (ExternalLang classicalPropLang) Bool boolExternalStruct {true}
theorem boolExternalMatrix_def : boolExternalMatrix =
    @LogicalMatrix.of (ExternalLang classicalPropLang) Bool boolExternalStruct {true} := rfl
@[simp] theorem coe_boolExternalMatrix : (boolExternalMatrix : Type) = Bool := rfl
@[simp, grind =] theorem designated_boolExternalMatrix :
    boolExternalMatrix.designated = {true} := rfl
theorem boolExternalMatrix_entails {Var : Type uV}
    {Γ : Set ((ExternalLang classicalPropLang).Term Var)}
    {φ : (ExternalLang classicalPropLang).Term Var} : boolExternalMatrix.Entails Γ φ ↔
    ∀ v : Var → Bool, (∀ γ ∈ Γ, @Term.realize _ Bool boolExternalStruct Var v γ = true) →
      @Term.realize _ Bool boolExternalStruct Var v φ = true := Iff.rfl
/-- The external version `CLᵉ` of classical propositional logic over `Var`. -/
@[expose] def boolExternalLogic (Var : Type uV) :
    (ExternalLang classicalPropLang).VarSententialLogic Var := boolExternalMatrix.logic Var
theorem boolExternalLogic_def (Var : Type uV) :
    boolExternalLogic Var = boolExternalMatrix.logic Var := rfl

private lemma realize_externalMap_subst_bool {L : Language.{u, v}} {Var : Type uV}
    (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M)
    (v : Var → externalMatrix M g hM) (ψ : (ExternalLang classicalPropLang).Term Var) :
    let _ := Classical.propDecidable; let Me := externalMatrix M g hM
    let ge := externalClassicalHom g; let he := isSubclassicalMatrix_externalMatrix M g hM
    (((externalMap g).onTerm ψ).subst (deltaOneSubst L Var)).realize v =
      threeValEquiv Me ge he (ThreeVal.ofBool (@Term.realize _ Bool boolExternalStruct Var
        (fun x ↦ decide (v x = oneVal Me ge he)) ψ)) := by
  classical
  let Me := externalMatrix M g hM; let ge := externalClassicalHom g
  let he := isSubclassicalMatrix_externalMatrix M g hM
  let b : Var → Bool := fun x ↦ decide (v x = oneVal Me ge he)
  let w : Var → Me := fun x ↦ (deltaOneSubst L Var x).realize v
  let rB : (ExternalLang classicalPropLang).Term Var → Bool :=
    @Term.realize _ Bool boolExternalStruct Var b
  rw [Term.realize_subst]; change ((externalMap g).onTerm ψ).realize w = _
  induction ψ with
  | var x =>
    change (deltaOneSubst L Var x).realize v = threeValEquiv Me ge he (.ofBool (b x))
    rw [deltaOneSubst_apply, realize_extDeltaOne, Term.realize_var]; dsimp only [b]
    rcases eq_zeroVal_or_halfVal_or_oneVal Me ge he (v x) with hx | hx | hx <;> rw [hx]
    · rw [semDeltaOne_zeroVal_externalMatrix, decide_eq_false (zeroVal_ne_oneVal Me ge he)]; rfl
    · rw [semDeltaOne_halfVal_externalMatrix, decide_eq_false (halfVal_ne_oneVal Me ge he)]; rfl
    · rw [semDeltaOne_oneVal_externalMatrix, decide_eq_true rfl]; rfl
  | func f ts ih =>
    have hfun : ((externalMap g).onTerm (Term.func f ts)).realize w = Structure.funMap
        ((externalMap g).onFunction f) (fun i ↦ ((externalMap g).onTerm (ts i)).realize w) := rfl
    cases f with
    | base bf => cases bf with
      | andSym =>
        rw [hfun, fin2_vec (fun i ↦ ((externalMap g).onTerm (ts i)).realize w),
          externalMap_onFunction_base]
        change semAnd ge _ _ = threeValEquiv Me ge he (.ofBool (rB (ts 0) && rB (ts 1)))
        rw [ih 0, ih 1, semAnd_threeValEquiv_ofBool]
      | orSym =>
        rw [hfun, fin2_vec (fun i ↦ ((externalMap g).onTerm (ts i)).realize w),
          externalMap_onFunction_base]
        change semOr ge _ _ = threeValEquiv Me ge he (.ofBool (rB (ts 0) || rB (ts 1)))
        rw [ih 0, ih 1, semOr_threeValEquiv_ofBool]
      | negSym =>
        rw [hfun, fin1_vec (fun i ↦ ((externalMap g).onTerm (ts i)).realize w),
          externalMap_onFunction_base]
        change semNeg ge _ = threeValEquiv Me ge he (.ofBool (!(rB (ts 0))))
        rw [ih 0, semNeg_threeValEquiv, ThreeVal.neg_ofBool]
    | deltaOneSym =>
      rw [hfun, fin1_vec (fun i ↦ ((externalMap g).onTerm (ts i)).realize w),
        externalMap_onFunction_deltaOneSym]
      change semDeltaOne (L := L) _ = threeValEquiv Me ge he (.ofBool (rB (ts 0)))
      rw [ih 0, semDeltaOne_threeValEquiv_externalMatrix, ThreeVal.deltaOne_ofBool]

/-- External Boolean inference recapture: every `CLᵉ`-valid consequence lifts via `x ↦ Δ₁ x` into
any external logic `Lᵉ`. -/
theorem inference_recapture_boolExternal {L : Language.{u, v}} (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) {Var : Type uV}
    {Γ : Set ((ExternalLang classicalPropLang).Term Var)}
    {φ : (ExternalLang classicalPropLang).Term Var} (hCLe : (boolExternalLogic Var).Entails Γ φ) :
    (externalLogic M g hM Var).Entails
      ((fun ψ ↦ ((externalMap g).onTerm ψ).subst (deltaOneSubst L Var)) '' Γ)
      (((externalMap g).onTerm φ).subst (deltaOneSubst L Var)) := by
  classical
  let Me := externalMatrix M g hM; let ge := externalClassicalHom g
  let he := isSubclassicalMatrix_externalMatrix M g hM
  have hmem : ∀ b : Bool, threeValEquiv Me ge he (.ofBool b) ∈ Me.designated ↔ b = true
    | false => iff_of_false (zeroVal_notMem_designated Me ge he) Bool.false_ne_true
    | true => iff_of_true (oneVal_mem_designated Me ge he) rfl
  rw [externalLogic_def, logic_entails, entails_iff]; intro v hv
  have h1 := realize_externalMap_subst_bool M g hM v φ; dsimp only at h1; rw [h1, hmem]
  refine (boolExternalMatrix_entails.mp ((logic_entails boolExternalMatrix).mp hCLe)) _
    fun γ hγ ↦ ?_
  have h2 := realize_externalMap_subst_bool M g hM v γ; dsimp only at h2
  rw [← hmem, ← h2]; exact hv _ (Set.mem_image_of_mem _ hγ)

/-- Classical inference recapture: every classically valid consequence `Γ ⊢_{CL} φ` yields
`(Δ₁-substituted Γ) ⊢_{Lᵉ} (Δ₁-substituted φ)` in any external logic `Lᵉ`. -/
theorem inference_recapture_classical {L : Language.{u, v}} (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) {Var : Type uV}
    {Γ : Set (classicalPropLang.Term Var)} {φ : classicalPropLang.Term Var}
    (hCL : (boolClassicalMatrix.logic Var).Entails Γ φ) :
    (externalLogic M g hM Var).Entails (classicalToExtSubst g '' Γ) (classicalToExtSubst g φ) := by
  have hsub (χ : classicalPropLang.Term Var) :
      ((externalMap g).onTerm ((externalClassicalHom (LHom.id _)).onTerm χ)).subst
        (deltaOneSubst L Var) = classicalToExtSubst g χ := by
    rw [classicalToExtSubst_def]; congr 1
    induction χ with
    | var _ => rfl
    | func _ _ ih => change Term.func _ _ = Term.func _ _; congr 1; funext i; exact ih i
  have hred : boolExternalMatrix.reduct (externalClassicalHom (LHom.id classicalPropLang)) =
      boolClassicalMatrix := congrArg (fun S ↦ @LogicalMatrix.mk classicalPropLang Bool S {true})
    (Structure.ext (funext fun _ ↦ funext fun f ↦ funext fun _ ↦ by cases f <;> rfl)
      (funext fun _ ↦ funext fun r ↦ Empty.elim r))
  have hCLe : (boolExternalLogic Var).Entails ((externalClassicalHom (LHom.id _)).onTerm '' Γ)
      ((externalClassicalHom (LHom.id _)).onTerm φ) := by
    rw [boolExternalLogic_def, logic_entails, ← boolExternalMatrix.entails_reduct_iff, hred]
    exact (logic_entails boolClassicalMatrix).mp hCL
  have hrec := inference_recapture_boolExternal M g hM hCLe; rw [hsub] at hrec
  have himg : (fun ψ ↦ ((externalMap g).onTerm ψ).subst (deltaOneSubst L Var)) ''
      ((externalClassicalHom (LHom.id _)).onTerm '' Γ) = classicalToExtSubst g '' Γ := by
    ext χ; simp [hsub]
  rwa [himg] at hrec

/-- Finite-list form of classical inference recapture (`γ₁, ..., γₙ ⊢ φ`). -/
theorem inference_recapture_classical_list {L : Language.{u, v}} (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) {Var : Type uV}
    (γs : List (classicalPropLang.Term Var)) (φ : classicalPropLang.Term Var)
    (hCL : (boolClassicalMatrix.logic Var).Entails {γ | γ ∈ γs} φ) :
    (externalLogic M g hM Var).Entails
      {ψ | ψ ∈ γs.map (classicalToExtSubst g)} (classicalToExtSubst g φ) := by
  have himg : classicalToExtSubst g '' {γ | γ ∈ γs} =
      {ψ | ψ ∈ γs.map (classicalToExtSubst g)} := by ext ψ; simp [eq_comm]
  simpa only [himg] using inference_recapture_classical M g hM hCL

/-- Modus ponens `{x, ¬x ∨ y} ⊢ y` fails in `PWK` whenever `x ≠ y`. -/
theorem not_mp_logicPWK {Var : Type uV} {x y : Var} (hxy : x ≠ y) : ¬ (logicPWK Var).Entails
    {Term.var x, classicalImp (Term.var x) (Term.var y)} (Term.var y) := by
  classical
  rw [logicPWK_def, matPWK_def, logic_entails, entails_iff]; push Not
  refine ⟨fun z ↦ if z = x then WKVal.ofVal .half else WKVal.ofVal .zero, fun γ hγ ↦ ?_, by
    change (if y = x then WKVal.ofVal .half else WKVal.ofVal .zero) ∉
      ({WKVal.ofVal .one, WKVal.ofVal .half} : Set WKVal); simp [hxy.symm]⟩
  rcases Set.mem_insert_iff.mp hγ with rfl | hγ'
  · change (if x = x then WKVal.ofVal .half else WKVal.ofVal .zero) ∈
      ({WKVal.ofVal .one, WKVal.ofVal .half} : Set WKVal); simp
  · rw [Set.mem_singleton_iff.mp hγ', classicalImp_def, classicalOr_def, classicalNeg_def]
    change semOr (LHom.id _) (semNeg (LHom.id _) (if x = x then WKVal.ofVal .half else _))
      (if y = x then WKVal.ofVal .half else WKVal.ofVal .zero) ∈
      ({WKVal.ofVal .one, WKVal.ofVal .half} : Set WKVal)
    simp only [↓reduceIte, hxy.symm, WKVal.semNeg_eq, WKVal.semOr_eq]; exact Or.inr rfl

/-- Recaptured modus ponens `{Δ₁ x, ¬Δ₁ x ∨ Δ₁ y} ⊢ Δ₁ y` in `PWKᵉ`. -/
theorem mp_recapture_externalLogic_matPWK {Var : Type uV} (x y : Var) :
    (externalLogic matPWK (LHom.id _) isSubclassicalMatrix_matPWK Var).Entails
      {extDeltaOne (Term.var x), (fragOr (externalClassicalHom (LHom.id _))
        (fragNeg (externalClassicalHom (LHom.id _)) (extDeltaOne (Term.var x)))
        (extDeltaOne (Term.var y)))} (extDeltaOne (Term.var y)) := by
  have hCL : (boolClassicalMatrix.logic Var).Entails
      {Term.var x, classicalImp (Term.var x) (Term.var y)} (Term.var y) := by
    rw [logic_entails, boolClassicalMatrix_entails]; intro v hv
    have hx := hv (Term.var x) (Set.mem_insert _ _)
    have himp := hv (classicalImp (Term.var x) (Term.var y)) (by simp)
    rw [Term.realize_var] at hx
    rw [realize_bool_classicalImp, Term.realize_var, Term.realize_var, hx] at himp; exact himp
  simpa [Set.image_insert_eq, Set.image_singleton] using
    inference_recapture_classical matPWK (LHom.id _) isSubclassicalMatrix_matPWK hCL

/-- Recaptured modus ponens `{Δ₁ φ, ¬Δ₁ φ ∨ Δ₁ ψ} ⊢ Δ₁ ψ` for arbitrary `PWKᵉ` formulas. -/
theorem mp_recapture_externalLogic_matPWK_formula {Var : Type uV}
    (φ ψ : (ExternalLang classicalPropLang).Term Var) :
    (externalLogic matPWK (LHom.id _) isSubclassicalMatrix_matPWK Var).Entails
      {extDeltaOne φ, (fragOr (externalClassicalHom (LHom.id _))
        (fragNeg (externalClassicalHom (LHom.id _)) (extDeltaOne φ)) (extDeltaOne ψ))}
      (extDeltaOne ψ) := by
  have hvar := mp_recapture_externalLogic_matPWK (Var := Fin 2) 0 1
  rw [externalLogic_def, logic_entails, entails_iff] at hvar ⊢; intro v hv
  have h0 := hv _ (Set.mem_insert _ _); have h1 := hv _ (Set.mem_insert_of_mem _ rfl)
  simpa only [realize_extDeltaOne, Term.realize_var, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    using hvar ![φ.realize v, ψ.realize v] fun γ hγ ↦ by
      rcases Set.mem_insert_iff.mp hγ with rfl | hγ'
      · simpa only [realize_extDeltaOne, Term.realize_var, Matrix.cons_val_zero] using h0
      · rw [Set.mem_singleton_iff.mp hγ']
        simpa only [realize_fragOr, realize_fragNeg, realize_extDeltaOne, Term.realize_var,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using h1

/-- Recaptured excluded middle `⊢ Δ₁ φ ∨ ¬Δ₁ φ` is a theorem of `Bᵉ`. -/
theorem isTheorem_em_recapture_externalLogic_matB {Var : Type uV}
    (φ : (ExternalLang classicalPropLang).Term Var) :
    (externalLogic matB (LHom.id _) isSubclassicalMatrix_matB Var).IsTheorem
      (fragOr (externalClassicalHom (LHom.id _)) (extDeltaOne φ)
        (fragNeg (externalClassicalHom (LHom.id _)) (extDeltaOne φ))) := by
  have hrec := inference_recapture_classical matB (LHom.id _) isSubclassicalMatrix_matB
    (isTheorem_em_boolClassicalLogic (Var := Fin 1) (Term.var 0))
  rw [externalLogic_def, logic_entails, entails_iff] at hrec
  rw [VarSententialLogic.isTheorem_iff, externalLogic_def, logic_entails, entails_iff]; intro v _
  simpa only [classicalToExtSubst_classicalOr, classicalToExtSubst_var,
    classicalToExtSubst_classicalNeg, realize_fragOr, realize_extDeltaOne, realize_fragNeg,
    Term.realize_var] using hrec (fun _ ↦ φ.realize v) (by simp)

/-- Excluded middle `x ∨ ¬x` is not a theorem of Bochvar logic `B`. -/
theorem not_isTheorem_em_logicB {Var : Type uV} (x : Var) :
    ¬ (logicB Var).IsTheorem (classicalOr (Term.var x) (classicalNeg (Term.var x))) := by
  rw [logicB_def, matB_def]
  exact not_isTheorem_of_const_half {WKVal.ofVal .one} (WKVal.ofVal .half) (by simp) rfl rfl rfl _

/-- `Δ₁(x ∨ ¬x)` is not a theorem of `Bᵉ`, showing necessity of the `x ↦ Δ₁ x` substitution. -/
theorem not_isTheorem_extDeltaOne_em_externalLogic_matB {Var : Type uV} (x : Var) :
    ¬ (externalLogic matB (LHom.id _) isSubclassicalMatrix_matB Var).IsTheorem
      (extDeltaOne (fragOr (externalClassicalHom (LHom.id _))
        (Term.var x) (fragNeg (externalClassicalHom (LHom.id _)) (Term.var x)))) := by
  rw [VarSententialLogic.isTheorem_iff, externalLogic_def, logic_entails, entails_empty]; push Not
  let Me := externalMatrix matB (LHom.id _) isSubclassicalMatrix_matB
  let ge := externalClassicalHom (LHom.id classicalPropLang)
  let he := isSubclassicalMatrix_externalMatrix matB (LHom.id _) isSubclassicalMatrix_matB
  refine ⟨fun _ ↦ halfVal Me ge he, ?_⟩
  rw [realize_extDeltaOne, realize_fragOr, realize_fragNeg, Term.realize_var, semNeg_halfVal]
  have hor : semOr ge (halfVal Me ge he) (halfVal Me ge he) = halfVal Me ge he :=
    (externalToBase matB (LHom.id _) isSubclassicalMatrix_matB).injective (by
      have h2 : (fun i : Fin 2 ↦ externalToBase matB (LHom.id _) isSubclassicalMatrix_matB
          (![halfVal Me ge he, halfVal Me ge he] i)) = ![WKVal.ofVal .half, WKVal.ofVal .half] :=
        funext fun i ↦ by fin_cases i <;> exact (externalToBase_halfVal _ _ _).trans halfVal_matB
      change externalToBase matB (LHom.id _) isSubclassicalMatrix_matB (Structure.funMap
        (L := ExternalLang classicalPropLang) (ExternalFunc.base ClassicalPropFunc.orSym)
        ![halfVal Me ge he, halfVal Me ge he]) = _
      rw [externalToBase_funMap_base, h2, externalToBase_halfVal, halfVal_matB]; rfl)
  rw [hor, semDeltaOne_halfVal_externalMatrix]; exact zeroVal_notMem_designated Me ge he
end InferenceRecapture

/-! ### 2. Derived Operators `Δ₀`, `Δ_{1/2}`, External Algebraizability, and `Ł₃` Comparison -/

section ExternalAlgebraizability
section SemDelta
variable {L : Language.{u, v}} (g : classicalPropLang →ᴸ L) {B : Type w}
  [(ExternalLang L).Structure B]
/-- Derived semantic falsity operator `Δ₀ a := Δ₁(¬_g a)` on an `(ExternalLang L)`-structure. -/
@[expose] def semDeltaZero (a : B) : B := semDeltaOne (L := L) (semNeg (externalClassicalHom g) a)
theorem semDeltaZero_def (a : B) :
    semDeltaZero g a = semDeltaOne (L := L) (semNeg (externalClassicalHom g) a) := rfl
/-- Derived semantic non-classicality operator `Δ_{1/2} a := ¬_g(Δ₁ a ∨_g Δ₁(¬_g a))`. -/
@[expose] def semDeltaHalf (a : B) : B := semNeg (externalClassicalHom g)
  (semOr (externalClassicalHom g) (semDeltaOne (L := L) a)
    (semDeltaOne (L := L) (semNeg (externalClassicalHom g) a)))
theorem semDeltaHalf_def (a : B) : semDeltaHalf g a = semNeg (externalClassicalHom g)
    (semOr (externalClassicalHom g) (semDeltaOne (L := L) a)
      (semDeltaOne (L := L) (semNeg (externalClassicalHom g) a))) := rfl
theorem realize_extDeltaZero_eq_semDeltaZero {Var : Type uV} (φ : (ExternalLang L).Term Var)
    (v : Var → B) : (extDeltaZero g φ).realize v = semDeltaZero g (φ.realize v) := by
  rw [realize_extDeltaZero, semDeltaZero_def]
theorem realize_extDeltaHalf_eq_semDeltaHalf {Var : Type uV} (φ : (ExternalLang L).Term Var)
    (v : Var → B) : (extDeltaHalf g φ).realize v = semDeltaHalf g (φ.realize v) := by
  rw [realize_extDeltaHalf, semDeltaHalf_def]
end SemDelta

section DeltaTruthTables
variable {L : Language.{u, v}} (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
  (hM : IsSubclassicalMatrix g M)
/-- Truth-table action of `semDeltaZero` on `externalMatrix M g hM`. -/
theorem semDeltaZero_threeValEquiv_externalMatrix (x : ThreeVal) :
    semDeltaZero g (threeValEquiv (externalMatrix M g hM) (externalClassicalHom g)
      (isSubclassicalMatrix_externalMatrix M g hM) x) = threeValEquiv (externalMatrix M g hM)
      (externalClassicalHom g) (isSubclassicalMatrix_externalMatrix M g hM) x.deltaZero := by
  rw [semDeltaZero_def, semNeg_threeValEquiv, semDeltaOne_threeValEquiv_externalMatrix,
    ThreeVal.deltaZero_eq_deltaOne_neg]
theorem semDeltaZero_zeroVal_externalMatrix : semDeltaZero g (zeroVal (externalMatrix M g hM)
    (externalClassicalHom g) (isSubclassicalMatrix_externalMatrix M g hM)) = oneVal
    (externalMatrix M g hM) (externalClassicalHom g) (isSubclassicalMatrix_externalMatrix M g hM) :=
  semDeltaZero_threeValEquiv_externalMatrix M g hM .zero
theorem semDeltaZero_halfVal_externalMatrix : semDeltaZero g (halfVal (externalMatrix M g hM)
    (externalClassicalHom g) (isSubclassicalMatrix_externalMatrix M g hM)) = zeroVal
    (externalMatrix M g hM) (externalClassicalHom g) (isSubclassicalMatrix_externalMatrix M g hM) :=
  semDeltaZero_threeValEquiv_externalMatrix M g hM .half
theorem semDeltaZero_oneVal_externalMatrix : semDeltaZero g (oneVal (externalMatrix M g hM)
    (externalClassicalHom g) (isSubclassicalMatrix_externalMatrix M g hM)) = zeroVal
    (externalMatrix M g hM) (externalClassicalHom g) (isSubclassicalMatrix_externalMatrix M g hM) :=
  semDeltaZero_threeValEquiv_externalMatrix M g hM .one
/-- Truth-table action of `semDeltaHalf` on `externalMatrix M g hM`. -/
theorem semDeltaHalf_threeValEquiv_externalMatrix (x : ThreeVal) :
    semDeltaHalf g (threeValEquiv (externalMatrix M g hM) (externalClassicalHom g)
      (isSubclassicalMatrix_externalMatrix M g hM) x) = threeValEquiv (externalMatrix M g hM)
      (externalClassicalHom g) (isSubclassicalMatrix_externalMatrix M g hM) x.deltaHalf := by
  have h := realize_extDeltaHalf_var_threeValEquiv M g hM (fun (_ : Fin 1) ↦ x) 0
  rwa [realize_extDeltaHalf_eq_semDeltaHalf, Term.realize_var] at h
theorem semDeltaHalf_zeroVal_externalMatrix : semDeltaHalf g (zeroVal (externalMatrix M g hM)
    (externalClassicalHom g) (isSubclassicalMatrix_externalMatrix M g hM)) = zeroVal
    (externalMatrix M g hM) (externalClassicalHom g) (isSubclassicalMatrix_externalMatrix M g hM) :=
  semDeltaHalf_threeValEquiv_externalMatrix M g hM .zero
theorem semDeltaHalf_halfVal_externalMatrix : semDeltaHalf g (halfVal (externalMatrix M g hM)
    (externalClassicalHom g) (isSubclassicalMatrix_externalMatrix M g hM)) = oneVal
    (externalMatrix M g hM) (externalClassicalHom g) (isSubclassicalMatrix_externalMatrix M g hM) :=
  semDeltaHalf_threeValEquiv_externalMatrix M g hM .half
theorem semDeltaHalf_oneVal_externalMatrix : semDeltaHalf g (oneVal (externalMatrix M g hM)
    (externalClassicalHom g) (isSubclassicalMatrix_externalMatrix M g hM)) = zeroVal
    (externalMatrix M g hM) (externalClassicalHom g) (isSubclassicalMatrix_externalMatrix M g hM) :=
  semDeltaHalf_threeValEquiv_externalMatrix M g hM .one
end DeltaTruthTables

/-- Classical propositional logic is algebraizable w.r.t. `{Bundled.of Bool}`. -/
theorem classical_isAlgebraizableWith (Var : Type uV) :
    (boolClassicalMatrix.logic Var).IsAlgebraizableWith
      {Bundled.of (c := classicalPropLang.Structure) Bool}
      {(Term.var 0, classicalOr (Term.var 0) (classicalNeg (Term.var 0)))}
      {classicalImp (Term.var 0) (Term.var 1), classicalImp (Term.var 1) (Term.var 0)} :=
  isAlgebraizableWith_boolClassicalLogic Var

/-- Czelakowski's theorem: if `Λ` is algebraizable with finite reduced characteristic matrix `M`,
then `Alg(Λ) = ISP(M)`. -/
theorem czelakowski_algClass_eq_classISP {L : Language.{u, v}} [L.IsAlgebraic] {Var : Type uV}
    [Infinite Var] {Λ : L.VarSententialLogic Var} {K : Set (Bundled.{w} L.Structure)}
    {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))} {ρ : Set (L.Term (Fin 2))}
    {M : L.LogicalMatrix.{u, v, w}} [Finite M] (hAlg : Λ.IsAlgebraizableWith K τ ρ)
    (hchar : M.IsCharacteristicFor Λ) (hred : M.IsReducedModelOf Λ) :
    Λ.algClass.{u, v, uV, w} = classISP {Bundled.of (c := L.Structure) M} :=
  hAlg.algClass_eq_classISP hchar hred

/-- Strict-designate external logic `L₁ᵉ` is algebraizable via `(tauExtOne g, rhoExt g)`. -/
theorem externalLogicOne_isAlgebraizableWith {L : Language.{u, v}} (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) (Var : Type uV) :
    (externalLogicOne M g hM Var).IsAlgebraizableWith
      {Bundled.of (c := (ExternalLang L).Structure)
        (externalMatrix (matrixOne M g hM) g (isSubclassicalMatrix_matrixOne M g hM))}
      (tauExtOne g) (rhoExt g) :=
  externalLogic_isAlgebraizableWith_of_notMem (matrixOne M g hM) g
    (isSubclassicalMatrix_matrixOne M g hM)
    (fun h ↦ halfVal_ne_oneVal M g hM (by rwa [halfVal_matrixOne, designated_matrixOne] at h))
    Var

/-- Paraconsistent external logic `L_{1/2}ᵉ` is algebraizable via `(tauExtHalf g, rhoExt g)`. -/
theorem externalLogicHalf_isAlgebraizableWith {L : Language.{u, v}} (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) (Var : Type uV) :
    (externalLogicHalf M g hM Var).IsAlgebraizableWith
      {Bundled.of (c := (ExternalLang L).Structure)
        (externalMatrix (matrixHalf M g hM) g (isSubclassicalMatrix_matrixHalf M g hM))}
      (tauExtHalf g) (rhoExt g) :=
  externalLogic_isAlgebraizableWith_of_mem (matrixHalf M g hM) g
    (isSubclassicalMatrix_matrixHalf M g hM)
    (by rw [halfVal_matrixHalf, designated_matrixHalf]; exact Or.inr rfl) Var

/-- `Lᵉ` is algebraizable with respect to `Alg(Lᵉ)` and satisfies `Alg(Lᵉ) = ISP(Aᵉ)`. -/
theorem externalLogic_isAlgebraizable_algClass_eq_classISP {L : Language.{u, v}} [L.IsAlgebraic]
    (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M)
    (Var : Type uV) [Infinite Var] :
    (externalLogic M g hM Var).IsAlgebraizable ((externalLogic M g hM Var).algClass.{u, v, uV, w})
      ∧ (externalLogic M g hM Var).algClass.{u, v, uV, w} =
        classISP {Bundled.of (c := (ExternalLang L).Structure) (externalMatrix M g hM)} :=
  let Me := externalMatrix M g hM; let he := isSubclassicalMatrix_externalMatrix M g hM
  ⟨(externalLogic_isAlgebraizable M g hM Var).of_algClass (Me.isCharacteristicFor_logic Var)
    (isReducedModelOf_logic_of_isSubclassicalMatrix Me _ he Var),
    algClass_externalLogic_eq_classISP M g hM Var⟩

/-- External implication `extImp` translated into `ImpPropLang` via `k3eToL3`. -/
@[expose] def extImpInL3 {Var : Type uV} (φ ψ : ImpPropLang.Term Var) : ImpPropLang.Term Var :=
  substPair (k3eToL3 (extImp (LHom.id _) (Term.var 0) (Term.var 1))) φ ψ
theorem extImpInL3_def {Var : Type uV} (φ ψ : ImpPropLang.Term Var) : extImpInL3 φ ψ =
    substPair (k3eToL3 (extImp (LHom.id _) (Term.var 0) (Term.var 1))) φ ψ := rfl

private lemma realize_extImpInL3_l3Val {Var : Type uV} (φ ψ : ImpPropLang.Term Var)
    (v : Var → L3Val) : (extImpInL3 φ ψ).realize v =
    L3Val.ofVal (ThreeVal.ofBool (decide ((φ.realize v).val ≤ (ψ.realize v).val))) := by
  rw [extImpInL3_def, realize_substPair]
  simp only [extImp_def, extDeltaZero_def, extDeltaHalf_def, k3eToL3_fragOr, k3eToL3_fragAnd,
    k3eToL3_fragNeg, k3eToL3_extDeltaOne, k3eToL3_var, realize_impPropOr, realize_impPropAnd,
    realize_impPropNeg, realize_impPropImp, Term.realize_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, L3Val.semOr_eq, L3Val.semAnd_eq, L3Val.semNeg_eq,
    L3Val.semImp_eq]
  cases φ.realize v with | ofVal x => cases ψ.realize v with | ofVal y =>
    cases x <;> cases y <;> exact congrArg L3Val.ofVal (by decide)

/-- In `Ł₃`, `extImpInL3` differs from `→_Ł`: at `(1, ½)` it gives `0 ≠ ½`. -/
theorem semExtImpInL3_ne_l3Imp :
    (extImpInL3 (Term.var (0 : Fin 2)) (Term.var 1)).realize
      ![L3Val.ofVal .one, L3Val.ofVal .half] ≠ (impPropImp (Term.var (0 : Fin 2))
      (Term.var 1)).realize ![L3Val.ofVal .one, L3Val.ofVal .half] := by
  rw [realize_extImpInL3_l3Val, realize_impPropImp, Term.realize_var, Term.realize_var,
    L3Val.semImp_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, L3Val.val_ofVal,
    ne_eq, L3Val.ofVal_inj]; decide

/-- On `L3Val`, `extImpInL3 φ ψ` only ever evaluates to `0` or `1`. -/
theorem semExtImpInL3_mem_bool {Var : Type uV} (φ ψ : ImpPropLang.Term Var) (v : Var → L3Val) :
    (extImpInL3 φ ψ).realize v = L3Val.ofVal .zero ∨
      (extImpInL3 φ ψ).realize v = L3Val.ofVal .one := by
  rw [realize_extImpInL3_l3Val]; cases decide ((φ.realize v).val ≤ (ψ.realize v).val) <;> simp

/-- `{extImpInL3 φ ψ, extImpInL3 ψ φ}` and `{φ →_Ł ψ, ψ →_Ł φ}` are interderivable in `Ł₃`. -/
theorem interderivable_rhoExt_rhoL3 {Var : Type uV} (φ ψ : ImpPropLang.Term Var) :
    (logicL3 Var).EntailsSet {extImpInL3 φ ψ, extImpInL3 ψ φ} {impPropImp φ ψ, impPropImp ψ φ} ∧
      (logicL3 Var).EntailsSet {impPropImp φ ψ, impPropImp ψ φ}
        {extImpInL3 φ ψ, extImpInL3 ψ φ} := by
  have hdes := mem_singleton_val_iff L3Val.val L3Val.ofVal (fun ⟨_⟩ ↦ rfl) (fun _ ↦ rfl)
  have heq (v : Var → L3Val) : ((extImpInL3 φ ψ).realize v ∈ ({L3Val.ofVal .one} : Set _) ∧
      (extImpInL3 ψ φ).realize v ∈ ({L3Val.ofVal .one} : Set _)) ↔
      ((impPropImp φ ψ).realize v ∈ ({L3Val.ofVal .one} : Set _) ∧
      (impPropImp ψ φ).realize v ∈ ({L3Val.ofVal .one} : Set _)) := by
    simp only [hdes, realize_extImpInL3_l3Val, realize_impPropImp, L3Val.semImp_eq]
    cases (φ.realize v).val <;> cases (ψ.realize v).val <;> decide
  simp only [VarSententialLogic.entailsSet_iff, logicL3_def, logic_entails, entails_iff,
    designated_matL3, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun χ hχ v hv ↦ ?_, fun χ hχ v hv ↦ ?_⟩
  · have := (heq (v : Var → L3Val)).mp ⟨hv _ (Or.inl rfl), hv _ (Or.inr rfl)⟩
    rcases hχ with rfl | rfl <;> tauto
  · have := (heq (v : Var → L3Val)).mpr ⟨hv _ (Or.inl rfl), hv _ (Or.inr rfl)⟩
    rcases hχ with rfl | rfl <;> tauto

/-- `Ł₃` is algebraizable w.r.t. `{Bundled.of matL3}` via `x₀ ≈ x₀ →_Ł x₀` and `extImpInL3`. -/
theorem isAlgebraizableWith_logicL3_extImp (Var : Type uV) :
    (logicL3 Var).IsAlgebraizableWith {Bundled.of (c := ImpPropLang.Structure) matL3}
      {(Term.var 0, impPropImp (Term.var 0) (Term.var 0))}
      {extImpInL3 (Term.var 0) (Term.var 1), extImpInL3 (Term.var 1) (Term.var 0)} := by
  let τ₀ : Set (ImpPropLang.Term (Fin 1) × ImpPropLang.Term (Fin 1)) :=
    {(Term.var 0, impPropImp (Term.var 0) (Term.var 0))}
  let ρ₀ : Set (ImpPropLang.Term (Fin 2)) :=
    {extImpInL3 (Term.var 0) (Term.var 1), extImpInL3 (Term.var 1) (Term.var 0)}
  have hdes := mem_singleton_val_iff L3Val.val L3Val.ofVal (fun ⟨_⟩ ↦ rfl) (fun _ ↦ rfl)
  have hτ (χ : ImpPropLang.Term Var) (v : Var → L3Val) :
      (∀ e ∈ tauSubst τ₀ χ, e.1.realize v = e.2.realize v) ↔
        χ.realize v ∈ ({L3Val.ofVal .one} : Set L3Val) := by
    rw [forall_realize_tauSubst_iff]; simp only [τ₀, Set.forall_mem_singleton, realize_impPropImp,
      Term.realize_var, Matrix.cons_val_zero, L3Val.semImp_eq, hdes]
    cases χ.realize v with | ofVal t => rw [L3Val.val_ofVal, L3Val.ofVal_inj]; cases t <;> decide
  have hτS (Γ : Set (ImpPropLang.Term Var)) (v : Var → L3Val) :
      (∀ e ∈ tauSubstSet τ₀ Γ, e.1.realize v = e.2.realize v) ↔
        ∀ γ ∈ Γ, γ.realize v ∈ ({L3Val.ofVal .one} : Set L3Val) :=
    (forall_realize_tauSubstSet_iff _ _ _).trans
      (forall₂_congr fun γ _ ↦ (forall_realize_tauSubst_iff τ₀ γ v).symm.trans (hτ γ v))
  have hρ (φ ψ : ImpPropLang.Term Var) (v : Var → L3Val) :
      (∀ e ∈ tauSubstSet τ₀ (rhoSubst ρ₀ (φ, ψ)), e.1.realize v = e.2.realize v) ↔
        φ.realize v = ψ.realize v := by
    rw [hτS, forall_realize_mem_rhoSubst_iff]; simp only [ρ₀, Set.forall_mem_insert,
      Set.forall_mem_singleton, realize_extImpInL3_l3Val, Term.realize_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, hdes, L3Val.val_ofVal]
    cases φ.realize v with | ofVal x => cases ψ.realize v with | ofVal y =>
      rw [L3Val.ofVal_inj]; cases x <;> cases y <;> decide
  refine ⟨fun Γ φ ↦ ?_, fun φ ψ ↦ ⟨fun e he A hA v hv ↦ ?_, ?_⟩⟩
  · rw [logicL3_def, logic_entails, entails_iff, equationalEntailsSet_iff]
    refine ⟨fun h e he A hA v hv ↦ ?_, fun h v hv ↦ (hτ φ (v : Var → L3Val)).mp fun e he ↦
        h e he (Bundled.of matL3) (Set.mem_singleton _) v ((hτS Γ _).mpr hv)⟩
    rcases Set.mem_singleton_iff.mp hA with rfl
    exact (hτ φ (v : Var → L3Val)).mpr (h v ((hτS Γ _).mp hv)) e he
  · rcases Set.mem_singleton_iff.mp hA with rfl
    exact (hρ φ ψ (v : Var → L3Val)).mpr (hv (φ, ψ) (Set.mem_singleton _)) e he
  · rw [equationalEntailsSet_singleton]; intro A hA v hv
    rcases Set.mem_singleton_iff.mp hA with rfl; exact (hρ φ ψ (v : Var → L3Val)).mp hv
end ExternalAlgebraizability

/-! ### 3. Deduction-Detachment Theorem (`DDT`) and Base-Logic Contrast -/

section DeductionDetachment
/-- Pointwise matrix criterion for a singleton DDT set `{t}`. -/
theorem hasDDTWith_singleton_of_pointwise {L : Language.{u, v}} (M : L.LogicalMatrix.{u, v, w})
    (Var : Type uV) (t : L.Term (Fin 2))
    (ht : ∀ a b : M, (a ∈ M.designated → b ∈ M.designated) ↔ t.realize ![a, b] ∈ M.designated) :
    (M.logic Var).HasDDTWith {t} := fun Γ φ ψ ↦ by
  rw [substPairSet_singleton, VarSententialLogic.entailsSet_singleton, logic_entails, logic_entails,
    entails_iff, entails_iff]
  exact ⟨fun h v hv ↦ by rw [realize_substPair, ← ht]; exact fun hφ ↦ h v fun γ hγ ↦
      (Set.mem_insert_iff.mp hγ).elim (fun e ↦ e ▸ hφ) (hv γ),
    fun h v hv ↦ by
      have hm := h v fun γ hγ ↦ hv γ (Set.mem_insert_of_mem φ hγ)
      rw [realize_substPair, ← ht] at hm; exact hm (hv φ (Set.mem_insert φ Γ))⟩

/-- Strict-designate external DDT formula `¬Δ₁ x₀ ∨ Δ₁ x₁` (`x₀ →₁ x₁`). -/
@[expose] def ddtImpOne {L : Language.{u, v}} (g : classicalPropLang →ᴸ L) :
    (ExternalLang L).Term (Fin 2) := fragOr (externalClassicalHom g)
  (fragNeg (externalClassicalHom g) (extDeltaOne (Term.var 0))) (extDeltaOne (Term.var 1))
theorem ddtImpOne_def {L : Language.{u, v}} (g : classicalPropLang →ᴸ L) : ddtImpOne g = fragOr
    (externalClassicalHom g) (fragNeg (externalClassicalHom g) (extDeltaOne (Term.var 0)))
    (extDeltaOne (Term.var 1)) := rfl

/-- Paraconsistent external DDT formula `¬(Δ₁ x₀ ∨ Δ_{1/2} x₀) ∨ (Δ₁ x₁ ∨ Δ_{1/2} x₁)`. -/
@[expose] def ddtImpHalf {L : Language.{u, v}} (g : classicalPropLang →ᴸ L) :
    (ExternalLang L).Term (Fin 2) := fragOr (externalClassicalHom g) (fragNeg
  (externalClassicalHom g) (fragOr (externalClassicalHom g) (extDeltaOne (Term.var 0))
  (extDeltaHalf g (Term.var 0)))) (fragOr (externalClassicalHom g) (extDeltaOne (Term.var 1))
  (extDeltaHalf g (Term.var 1)))
theorem ddtImpHalf_def {L : Language.{u, v}} (g : classicalPropLang →ᴸ L) : ddtImpHalf g =
    fragOr (externalClassicalHom g) (fragNeg (externalClassicalHom g)
      (fragOr (externalClassicalHom g) (extDeltaOne (Term.var 0)) (extDeltaHalf g (Term.var 0))))
      (fragOr (externalClassicalHom g) (extDeltaOne (Term.var 1)) (extDeltaHalf g (Term.var 1))) :=
  rfl

private lemma hasDDTWith_externalLogic_of_notMem {L : Language.{u, v}}
    (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M)
    (hhalf : halfVal M g hM ∉ M.designated) (Var : Type uV) :
    (externalLogic M g hM Var).HasDDTWith {ddtImpOne g} := by
  let Me := externalMatrix M g hM; let ge := externalClassicalHom g
  let he := isSubclassicalMatrix_externalMatrix M g hM
  refine hasDDTWith_singleton_of_pointwise Me Var (ddtImpOne g) fun a b ↦ ?_
  obtain ⟨x, rfl⟩ := (threeValEquiv Me ge he).surjective a
  obtain ⟨y, rfl⟩ := (threeValEquiv Me ge he).surjective b
  have hmem : ∀ z : ThreeVal, threeValEquiv Me ge he z ∈ Me.designated ↔ z = .one
    | .zero => iff_of_false (zeroVal_notMem_designated M g hM) (by decide)
    | .half => iff_of_false hhalf (by decide)
    | .one => iff_of_true (oneVal_mem_designated M g hM) rfl
  have hd (z : ThreeVal) : semDeltaOne (L := L) (threeValEquiv Me ge he z) =
      threeValEquiv Me ge he (ThreeVal.ofBool (decide (z = .one))) := by
    rw [semDeltaOne_threeValEquiv_externalMatrix]; cases z <;> rfl
  rw [ddtImpOne_def, realize_fragOr, realize_fragNeg, realize_extDeltaOne, realize_extDeltaOne,
    Term.realize_var, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, hd x, hd y, semNeg_threeValEquiv, ThreeVal.neg_ofBool,
    semOr_threeValEquiv_ofBool, hmem, hmem, hmem]; cases x <;> cases y <;> decide

private lemma hasDDTWith_externalLogic_of_mem {L : Language.{u, v}} (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M)
    (hhalf : halfVal M g hM ∈ M.designated) (Var : Type uV) :
    (externalLogic M g hM Var).HasDDTWith {ddtImpHalf g} := by
  let Me := externalMatrix M g hM; let ge := externalClassicalHom g
  let he := isSubclassicalMatrix_externalMatrix M g hM
  refine hasDDTWith_singleton_of_pointwise Me Var (ddtImpHalf g) fun a b ↦ ?_
  obtain ⟨x, rfl⟩ := (threeValEquiv Me ge he).surjective a
  obtain ⟨y, rfl⟩ := (threeValEquiv Me ge he).surjective b
  have hmem : ∀ z : ThreeVal, threeValEquiv Me ge he z ∈ Me.designated ↔ (z = .one ∨ z = .half)
    | .zero => iff_of_false (zeroVal_notMem_designated M g hM) (by decide)
    | .half => iff_of_true hhalf (Or.inr rfl)
    | .one => iff_of_true (oneVal_mem_designated M g hM) (Or.inl rfl)
  have hdisj (z : ThreeVal) : semOr ge (semDeltaOne (L := L) (threeValEquiv Me ge he z))
      (semDeltaHalf g (threeValEquiv Me ge he z)) =
      threeValEquiv Me ge he (ThreeVal.ofBool (decide (z = .one ∨ z = .half))) := by
    rw [semDeltaOne_threeValEquiv_externalMatrix, semDeltaHalf_threeValEquiv_externalMatrix]
    cases z
    · exact semOr_zeroVal_zeroVal Me ge he
    · exact semOr_zeroVal_oneVal Me ge he
    · exact semOr_oneVal_zeroVal Me ge he
  rw [ddtImpHalf_def, realize_fragOr, realize_fragNeg, realize_fragOr, realize_fragOr,
    realize_extDeltaOne, realize_extDeltaOne, realize_extDeltaHalf_eq_semDeltaHalf,
    realize_extDeltaHalf_eq_semDeltaHalf, Term.realize_var, Term.realize_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hdisj x, hdisj y,
    semNeg_threeValEquiv, ThreeVal.neg_ofBool, semOr_threeValEquiv_ofBool, hmem, hmem, hmem]
  cases x <;> cases y <;> decide

/-- `L₁ᵉ` has the Deduction-Detachment Theorem witnessed by `{ddtImpOne g}`. -/
theorem hasDDTWith_externalLogicOne {L : Language.{u, v}} (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) (Var : Type uV) :
    (externalLogicOne M g hM Var).HasDDTWith {ddtImpOne g} :=
  hasDDTWith_externalLogic_of_notMem (matrixOne M g hM) g (isSubclassicalMatrix_matrixOne M g hM)
    (fun h ↦ halfVal_ne_oneVal M g hM (by rwa [halfVal_matrixOne, designated_matrixOne] at h))
    Var

/-- `L_{1/2}ᵉ` has the Deduction-Detachment Theorem witnessed by `{ddtImpHalf g}`. -/
theorem hasDDTWith_externalLogicHalf {L : Language.{u, v}} (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) (Var : Type uV) :
    (externalLogicHalf M g hM Var).HasDDTWith {ddtImpHalf g} :=
  hasDDTWith_externalLogic_of_mem (matrixHalf M g hM) g (isSubclassicalMatrix_matrixHalf M g hM)
    (by rw [halfVal_matrixHalf, designated_matrixHalf]; exact Or.inr rfl) Var

/-- Every three-valued external logic `Lᵉ` has a finite DDT. -/
theorem hasFiniteDDT_externalLogic {L : Language.{u, v}} (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) (Var : Type uV) :
    (externalLogic M g hM Var).HasFiniteDDT := by
  by_cases hhalf : halfVal M g hM ∈ M.designated
  · exact ⟨{ddtImpHalf g}, by simpa using hasDDTWith_externalLogic_of_mem M g hM hhalf Var⟩
  · exact ⟨{ddtImpOne g}, by simpa using hasDDTWith_externalLogic_of_notMem M g hM hhalf Var⟩

/-- No formula is a theorem of Strong Kleene logic `K₃`. -/
theorem not_isTheorem_logicK3 {Var : Type uV} (φ : classicalPropLang.Term Var) :
    ¬ (logicK3 Var).IsTheorem φ := by
  rw [logicK3_def, matK3_def]
  exact not_isTheorem_of_const_half {SKVal.ofVal .one} (SKVal.ofVal .half) (by simp) rfl rfl rfl φ

/-- No formula is a theorem of Bochvar logic `B`. -/
theorem not_isTheorem_logicB {Var : Type uV} (φ : classicalPropLang.Term Var) :
    ¬ (logicB Var).IsTheorem φ := by
  rw [logicB_def, matB_def]
  exact not_isTheorem_of_const_half {WKVal.ofVal .one} (WKVal.ofVal .half) (by simp) rfl rfl rfl φ

private lemma not_hasDDT_of_no_thms {Var : Type uV} {A : Type} [classicalPropLang.Structure A]
    (F : Set A) (x : Var) (t : A) (ht : t ∈ F) (htn : semNeg (LHom.id _) t ∉ F)
    (hno : ∀ φ, ¬ ((LogicalMatrix.of classicalPropLang A F).logic Var).IsTheorem φ) :
    ¬ ((LogicalMatrix.of classicalPropLang A F).logic Var).HasDDT := by
  let M := LogicalMatrix.of classicalPropLang A F; rintro ⟨I, hI⟩
  by_cases hE : I.Nonempty
  · exact hno _ (VarSententialLogic.isTheorem_self_of_hasDDTWith hI (Term.var x) _ hE.some_mem)
  · rw [Set.not_nonempty_iff_eq_empty] at hE; subst hE
    have h1 := entails_iff.mp ((logic_entails M).mp
      ((hI ∅ (Term.var x) (classicalNeg (Term.var x))).mpr (by simp))) (fun _ ↦ (t : M))
      fun γ hγ ↦ (Set.mem_insert_iff.mp hγ).elim (fun h ↦ h ▸ ht) False.elim
    change (@Term.realize _ A _ Var (fun _ ↦ t) (classicalNeg (Term.var x))) ∈ F at h1
    rw [classicalNeg_def, Term.realize_functions_apply₁] at h1; exact htn h1

/-- Strong Kleene logic `K₃` does not have the Deduction-Detachment Theorem. -/
theorem not_hasDDT_logicK3 {Var : Type uV} [Nonempty Var] : ¬ (logicK3 Var).HasDDT := by
  obtain ⟨x⟩ := ‹Nonempty Var›; rw [logicK3_def, matK3_def]
  exact not_hasDDT_of_no_thms {SKVal.ofVal .one} x (SKVal.ofVal .one) rfl (by simp)
    (by simpa [logicK3_def, matK3_def] using not_isTheorem_logicK3 (Var := Var))

/-- Bochvar logic `B` does not have the Deduction-Detachment Theorem. -/
theorem not_hasDDT_logicB {Var : Type uV} [Nonempty Var] : ¬ (logicB Var).HasDDT := by
  obtain ⟨x⟩ := ‹Nonempty Var›; rw [logicB_def, matB_def]
  exact not_hasDDT_of_no_thms {WKVal.ofVal .one} x (WKVal.ofVal .one) rfl (by simp)
    (by simpa [logicB_def, matB_def] using not_isTheorem_logicB (Var := Var))

private def infoLE : ThreeVal → ThreeVal → Bool | .half, _ => true | a, b => decide (a = b)

private lemma not_hasDDT_paraconsistent {Var : Type uV} [Nontrivial Var] {A : Type}
    [classicalPropLang.Structure A] (F : Set A) (val : A → ThreeVal) (ofVal : ThreeVal → A)
    (fAnd fOr : ThreeVal → ThreeVal → ThreeVal) (hval_of : ∀ x, val (ofVal x) = x)
    (hdes : ∀ a : A, a ∈ F ↔ val a = .one ∨ val a = .half)
    (hAnd : ∀ a b : A, val (semAnd (LHom.id _) a b) = fAnd (val a) (val b))
    (hOr : ∀ a b : A, val (semOr (LHom.id _) a b) = fOr (val a) (val b))
    (hNeg : ∀ a : A, val (semNeg (LHom.id _) a) = (val a).neg)
    (hAnd_nh : ∀ x y, x ≠ .half → y ≠ .half → fAnd x y ≠ .half)
    (hOr_nh : ∀ x y, x ≠ .half → y ≠ .half → fOr x y ≠ .half)
    (hAnd_le : ∀ x₁ y₁ x₂ y₂,
      infoLE x₁ y₁ = true → infoLE x₂ y₂ = true → infoLE (fAnd x₁ x₂) (fAnd y₁ y₂) = true)
    (hOr_le : ∀ x₁ y₁ x₂ y₂,
      infoLE x₁ y₁ = true → infoLE x₂ y₂ = true → infoLE (fOr x₁ x₂) (fOr y₁ y₂) = true) :
    ¬ ((LogicalMatrix.of classicalPropLang A F).logic Var).HasDDT := by
  classical
  have hpres₁ (t : classicalPropLang.Term (Fin 2)) (v : Fin 2 → A)
      (hv : ∀ i, val (v i) ≠ .half) : val (t.realize v) ≠ .half := by
    induction t with | var i => exact hv i | func f ts ih => cases f with
    | andSym => rw [Term.realize_func, fin2_vec (fun i ↦ (ts i).realize v)]
                change val (semAnd (LHom.id _) _ _) ≠ .half; rw [hAnd]
                exact hAnd_nh _ _ (ih 0) (ih 1)
    | orSym => rw [Term.realize_func, fin2_vec (fun i ↦ (ts i).realize v)]
               change val (semOr (LHom.id _) _ _) ≠ .half; rw [hOr]
               exact hOr_nh _ _ (ih 0) (ih 1)
    | negSym => rw [Term.realize_func, fin1_vec (fun i ↦ (ts i).realize v)]
                change val (semNeg (LHom.id _) _) ≠ .half; rw [hNeg]
                have h0 := ih 0; cases h : val ((ts 0).realize v) <;> simp_all
  have hpres₂ (t : classicalPropLang.Term (Fin 2)) (v₁ v₂ : Fin 2 → A)
      (hv : ∀ i, infoLE (val (v₁ i)) (val (v₂ i)) = true) :
      infoLE (val (t.realize v₁)) (val (t.realize v₂)) = true := by
    induction t with | var i => exact hv i | func f ts ih => cases f with
    | andSym =>
      rw [Term.realize_func, Term.realize_func, fin2_vec (fun i ↦ (ts i).realize v₁),
        fin2_vec (fun i ↦ (ts i).realize v₂)]
      change infoLE (val (semAnd (LHom.id _) _ _)) (val (semAnd (LHom.id _) _ _)) = true
      rw [hAnd, hAnd]; exact hAnd_le _ _ _ _ (ih 0) (ih 1)
    | orSym =>
      rw [Term.realize_func, Term.realize_func, fin2_vec (fun i ↦ (ts i).realize v₁),
        fin2_vec (fun i ↦ (ts i).realize v₂)]
      change infoLE (val (semOr (LHom.id _) _ _)) (val (semOr (LHom.id _) _ _)) = true
      rw [hOr, hOr]; exact hOr_le _ _ _ _ (ih 0) (ih 1)
    | negSym =>
      rw [Term.realize_func, Term.realize_func, fin1_vec (fun i ↦ (ts i).realize v₁),
        fin1_vec (fun i ↦ (ts i).realize v₂)]
      change infoLE (val (semNeg (LHom.id _) _)) (val (semNeg (LHom.id _) _)) = true
      rw [hNeg, hNeg]; have h0 := ih 0
      cases h1 : val ((ts 0).realize v₁) <;> cases h2 : val ((ts 0).realize v₂) <;>
        simp_all [infoLE]
  let M := LogicalMatrix.of classicalPropLang A F
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Var; rintro ⟨I, hI⟩
  let v : Var → A := fun z ↦ if z = x then ofVal .half else ofVal .zero
  have hy := entails_iff.mp ((logic_entails M).mp
    (VarSententialLogic.entails_detachment_of_hasDDTWith hI (Term.var x)
      (Term.var y))) v fun γ hγ ↦ by
    rcases Set.mem_insert_iff.mp hγ with rfl | hγ'
    · change v x ∈ F; rw [hdes]; right; simp [v, hval_of]
    · rcases mem_substPairSet.mp hγ' with ⟨s, hs, rfl⟩
      have hs0 := (entails_empty M).mp ((logic_entails M).mp
        (VarSententialLogic.isTheorem_self_of_hasDDTWith hI (Term.var x) s hs)) fun _ ↦ ofVal .zero
      change (@Term.realize _ A _ Var (fun _ ↦ ofVal .zero)
        (substPair s (Term.var x) (Term.var x))) ∈ F at hs0
      rw [realize_substPair, Term.realize_var, hdes] at hs0
      have h00 : val (s.realize ![ofVal .zero, ofVal .zero]) = .one :=
        hs0.resolve_right (hpres₁ s _ fun i ↦ by fin_cases i <;> simp [hval_of])
      have hl := hpres₂ s ![ofVal .half, ofVal .zero] ![ofVal .zero, ofVal .zero] fun i ↦ by
        fin_cases i <;> simp [hval_of, infoLE]
      rw [h00] at hl
      change (@Term.realize _ A _ Var v (substPair s (Term.var x) (Term.var y))) ∈ F
      rw [realize_substPair, Term.realize_var, Term.realize_var, hdes]
      simp only [v, ↓reduceIte, hxy.symm]
      cases hsv : val (s.realize ![ofVal .half, ofVal .zero]) <;> simp_all [infoLE]
  change v y ∈ F at hy
  rw [hdes] at hy; simp only [v, hxy.symm, ↓reduceIte, hval_of] at hy
  rcases hy with h | h <;> exact absurd h (by decide)

/-- Logic of Paradox `LP` does not have the Deduction-Detachment Theorem. -/
theorem not_hasDDT_logicLP {Var : Type uV} [Nontrivial Var] : ¬ (logicLP Var).HasDDT := by
  rw [logicLP_def, matLP_def]
  exact not_hasDDT_paraconsistent {SKVal.ofVal .one, SKVal.ofVal .half} SKVal.val SKVal.ofVal
    skAnd skOr SKVal.val_ofVal (fun a ↦ by cases a with | ofVal t => simp)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (by decide) (by decide) (by decide) (by decide)

/-- Paraconsistent Weak Kleene logic `PWK` does not have the Deduction-Detachment Theorem. -/
theorem not_hasDDT_logicPWK {Var : Type uV} [Nontrivial Var] : ¬ (logicPWK Var).HasDDT := by
  rw [logicPWK_def, matPWK_def]
  exact not_hasDDT_paraconsistent {WKVal.ofVal .one, WKVal.ofVal .half} WKVal.val WKVal.ofVal
    wkAnd wkOr WKVal.val_ofVal (fun a ↦ by cases a with | ofVal t => simp)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (by decide) (by decide) (by decide) (by decide)

private lemma hasDDTWith_threeVal {L : Language.{u, v}} {A : Type} [L.Structure A]
    (F : Set A) (Var : Type uV) (ofVal : ThreeVal → A) (hsurj : Function.Surjective ofVal)
    (t : L.Term (Fin 2))
    (ht : ∀ x y, (ofVal x ∈ F → ofVal y ∈ F) ↔ t.realize ![ofVal x, ofVal y] ∈ F) :
    ((LogicalMatrix.of L A F).logic Var).HasDDTWith {t} :=
  hasDDTWith_singleton_of_pointwise (LogicalMatrix.of L A F) Var t fun a b ↦ by
    obtain ⟨x, hx⟩ := hsurj (a : A); obtain ⟨y, hy⟩ := hsurj (b : A)
    change ((a : A) ∈ F → (b : A) ∈ F) ↔ (@Term.realize L A _ (Fin 2) ![(a : A), (b : A)] t) ∈ F
    rw [← hx, ← hy]; exact ht x y

/-- `Ł₃` has a finite DDT witnessed by `{x₀ →_Ł (x₀ →_Ł x₁)}`. -/
theorem hasFiniteDDT_logicL3 (Var : Type uV) : (logicL3 Var).HasFiniteDDT := by
  rw [logicL3_def, matL3_def]; refine ⟨{_}, Finset.coe_singleton _ ▸
    hasDDTWith_threeVal _ Var L3Val.ofVal (fun ⟨x⟩ ↦ ⟨x, rfl⟩)
      (impPropImp (Term.var 0) (impPropImp (Term.var 0) (Term.var 1))) fun x y ↦ ?_⟩
  have h := mem_singleton_val_iff L3Val.val L3Val.ofVal (fun ⟨_⟩ ↦ rfl) (fun _ ↦ rfl)
  simp only [h, realize_impPropImp, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, L3Val.semImp_eq]; cases x <;> cases y <;> decide

/-- `J₃` has a finite DDT witnessed by `{¬(¬x₀ →_Ł x₀) ∨ x₁}`. -/
theorem hasFiniteDDT_logicJ3 (Var : Type uV) : (logicJ3 Var).HasFiniteDDT := by
  rw [logicJ3_def, matJ3_def]; refine ⟨{_}, Finset.coe_singleton _ ▸
    hasDDTWith_threeVal _ Var L3Val.ofVal (fun ⟨x⟩ ↦ ⟨x, rfl⟩)
      (impPropOr (impPropNeg (impPropImp (impPropNeg (Term.var 0)) (Term.var 0))) (Term.var 1))
      fun x y ↦ ?_⟩
  have h := mem_pair_val_iff L3Val.val L3Val.ofVal (fun ⟨_⟩ ↦ rfl) (fun _ ↦ rfl)
  simp only [h, realize_impPropOr, realize_impPropNeg, realize_impPropImp, Term.realize_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, L3Val.semOr_eq,
    L3Val.semNeg_eq, L3Val.semImp_eq]; cases x <;> cases y <;> decide

/-- Sobociński logic `S` has a finite DDT witnessed by `{(¬x₀ ∨ x₁) ∨ (x₀ ∧ x₁)}`. -/
theorem hasFiniteDDT_logicS (Var : Type uV) : (logicS Var).HasFiniteDDT := by
  rw [logicS_def, matS_def]; refine ⟨{_}, Finset.coe_singleton _ ▸
    hasDDTWith_threeVal _ Var S3Val.ofVal (fun ⟨x⟩ ↦ ⟨x, rfl⟩)
      (classicalOr (classicalOr (classicalNeg (Term.var 0)) (Term.var 1))
        (classicalAnd (Term.var 0) (Term.var 1))) fun x y ↦ ?_⟩
  have h := mem_pair_val_iff S3Val.val S3Val.ofVal (fun ⟨_⟩ ↦ rfl) (fun _ ↦ rfl)
  simp only [h, classicalOr_def, classicalNeg_def, classicalAnd_def,
    Term.realize_functions_apply₂, Term.realize_functions_apply₁, Term.realize_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  change _ ↔ S3Val.val (semOr (LHom.id _) (semOr (LHom.id _)
    (semNeg (LHom.id _) (S3Val.ofVal x)) (S3Val.ofVal y))
    (semAnd (LHom.id _) (S3Val.ofVal x) (S3Val.ofVal y))) = .one ∨ _
  simp only [S3Val.semOr_eq, S3Val.semNeg_eq, S3Val.semAnd_eq, S3Val.val_ofVal]
  cases x <;> cases y <;> decide

/-- `RM₃` has a finite DDT witnessed by `{(x₀ →_{Z₃} x₁) ∨ x₁}`. -/
theorem hasFiniteDDT_logicRM3 (Var : Type uV) : (logicRM3 Var).HasFiniteDDT := by
  rw [logicRM3_def, matRM3_def]; refine ⟨{_}, Finset.coe_singleton _ ▸
    hasDDTWith_threeVal _ Var Z3Val.ofVal (fun ⟨x⟩ ↦ ⟨x, rfl⟩)
      (impPropOr (impPropImp (Term.var 0) (Term.var 1)) (Term.var 1)) fun x y ↦ ?_⟩
  have h := mem_pair_val_iff Z3Val.val Z3Val.ofVal (fun ⟨_⟩ ↦ rfl) (fun _ ↦ rfl)
  simp only [h, realize_impPropOr, realize_impPropImp, Term.realize_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Z3Val.semOr_eq, Z3Val.semImp_eq]
  cases x <;> cases y <;> decide

private lemma realize_ddtL3InExt_l3Val (v : Fin 2 → L3Val) :
    (k3eToL3 (ddtImpOne (LHom.id _))).realize v =
      L3Val.ofVal (ThreeVal.ofBool (decide ((v 0).val = .one → (v 1).val = .one))) := by
  simp only [ddtImpOne_def, k3eToL3_fragOr, k3eToL3_fragNeg, k3eToL3_extDeltaOne, k3eToL3_var,
    realize_impPropOr, realize_impPropNeg, realize_impPropImp, Term.realize_var, L3Val.semOr_eq,
    L3Val.semNeg_eq, L3Val.semImp_eq]
  cases v 0 with | ofVal x => cases v 1 with | ofVal y =>
    cases x <;> cases y <;> exact congrArg L3Val.ofVal (by decide)

/-- In `Ł₃`, `k3eToL3 (ddtImpOne (LHom.id _))` differs from `x₀ →_Ł (x₀ →_Ł x₁)` at `(1, ½)`. -/
theorem ddtL3InExt_ne_ddtL3Std :
    (k3eToL3 (ddtImpOne (LHom.id _))).realize ![L3Val.ofVal .one, L3Val.ofVal .half] ≠
      (impPropImp (Term.var (0 : Fin 2)) (impPropImp (Term.var 0) (Term.var 1))).realize
        ![L3Val.ofVal .one, L3Val.ofVal .half] := by
  rw [realize_ddtL3InExt_l3Val]
  simp only [realize_impPropImp, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, L3Val.semImp_eq, L3Val.val_ofVal, ne_eq, L3Val.ofVal_inj]; decide

/-- On `L3Val`, `k3eToL3 (ddtImpOne (LHom.id _))` only takes values in `{0, 1}`. -/
theorem ddtL3InExt_mem_bool (v : Fin 2 → L3Val) :
    (k3eToL3 (ddtImpOne (LHom.id _))).realize v = L3Val.ofVal .zero ∨
      (k3eToL3 (ddtImpOne (LHom.id _))).realize v = L3Val.ofVal .one := by
  rw [realize_ddtL3InExt_l3Val]; cases decide ((v 0).val = .one → (v 1).val = .one) <;> simp

/-- `{k3eToL3 (ddtImpOne (LHom.id _))}` also witnesses the DDT for `Ł₃`. -/
theorem hasDDTWith_logicL3_externalDDT (Var : Type uV) :
    (logicL3 Var).HasDDTWith {k3eToL3 (ddtImpOne (LHom.id _))} := by
  rw [logicL3_def, matL3_def]
  refine hasDDTWith_threeVal _ Var L3Val.ofVal (fun ⟨x⟩ ↦ ⟨x, rfl⟩) _ fun x y ↦ ?_
  have h := mem_singleton_val_iff L3Val.val L3Val.ofVal (fun ⟨_⟩ ↦ rfl) (fun _ ↦ rfl)
  simp only [h, realize_ddtL3InExt_l3Val]; cases x <;> cases y <;> decide
end DeductionDetachment

/-! ### 4. Deductive Equivalence of `L₁ᵉ` and `L_{1/2}ᵉ` and Base-Pair Failure -/

section DeductiveEquivalence
private lemma threeValEquiv_matrixOne_eq {L : Language.{u, v}} (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) : ∀ z : ThreeVal,
    (threeValEquiv (externalMatrix (matrixOne M g hM) g (isSubclassicalMatrix_matrixOne M g hM))
      (externalClassicalHom g) (isSubclassicalMatrix_externalMatrix _ g _) z : M) =
      threeValEquiv M g hM z
  | .zero => (threeValEquiv_zero _ _ _).trans <| (zeroVal_externalMatrix _ g _).trans <|
      (zeroVal_matrixOne M g hM).trans (threeValEquiv_zero M g hM).symm
  | .half => (threeValEquiv_half _ _ _).trans <| (halfVal_externalMatrix _ g _).trans <|
      (halfVal_matrixOne M g hM).trans (threeValEquiv_half M g hM).symm
  | .one => (threeValEquiv_one _ _ _).trans <| (oneVal_externalMatrix _ g _).trans <|
      (oneVal_matrixOne M g hM).trans (threeValEquiv_one M g hM).symm

private lemma threeValEquiv_matrixHalf_eq {L : Language.{u, v}} (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) : ∀ z : ThreeVal,
    (threeValEquiv (externalMatrix (matrixHalf M g hM) g (isSubclassicalMatrix_matrixHalf M g hM))
      (externalClassicalHom g) (isSubclassicalMatrix_externalMatrix _ g _) z : M) =
      threeValEquiv M g hM z
  | .zero => (threeValEquiv_zero _ _ _).trans <| (zeroVal_externalMatrix _ g _).trans <|
      (zeroVal_matrixHalf M g hM).trans (threeValEquiv_zero M g hM).symm
  | .half => (threeValEquiv_half _ _ _).trans <| (halfVal_externalMatrix _ g _).trans <|
      (halfVal_matrixHalf M g hM).trans (threeValEquiv_half M g hM).symm
  | .one => (threeValEquiv_one _ _ _).trans <| (oneVal_externalMatrix _ g _).trans <|
      (oneVal_matrixHalf M g hM).trans (threeValEquiv_one M g hM).symm

private lemma externalMatrix_one_struc_eq_half {L : Language.{u, v}}
    (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) :
    ((externalMatrix (matrixOne M g hM) g (isSubclassicalMatrix_matrixOne M g hM)).struc :
        (ExternalLang L).Structure M) =
      (externalMatrix (matrixHalf M g hM) g (isSubclassicalMatrix_matrixHalf M g hM)).struc := by
  let h₁ := isSubclassicalMatrix_matrixOne M g hM
  let h₂ := isSubclassicalMatrix_matrixHalf M g hM
  let M₁ := externalMatrix (matrixOne M g hM) g h₁
  let M₂ := externalMatrix (matrixHalf M g hM) g h₂
  refine Structure.ext (funext fun _ ↦ funext fun f ↦ funext fun xs ↦ ?_)
    (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl)
  cases f with
  | base _ => rfl
  | deltaOneSym =>
    rw [fin1_vec xs]
    change (@semDeltaOne L M₁ M₁.struc (xs 0) : M) = (@semDeltaOne L M₂ M₂.struc (xs 0) : M)
    obtain ⟨x, hx⟩ := (threeValEquiv M g hM).surjective (xs 0)
    have e₁ := (congrArg (semDeltaOne (L := L) (B := M₁))
      (hx.symm.trans (threeValEquiv_matrixOne_eq M g hM x).symm)).trans
      ((semDeltaOne_threeValEquiv_externalMatrix _ g h₁ x).trans
        (threeValEquiv_matrixOne_eq M g hM x.deltaOne))
    have e₂ := (congrArg (semDeltaOne (L := L) (B := M₂))
      (hx.symm.trans (threeValEquiv_matrixHalf_eq M g hM x).symm)).trans
      ((semDeltaOne_threeValEquiv_externalMatrix _ g h₂ x).trans
        (threeValEquiv_matrixHalf_eq M g hM x.deltaOne))
    exact e₁.trans e₂.symm

/-- `L₁ᵉ` and `L_{1/2}ᵉ` are deductively equivalent via `τ(φ) = {Δ₁ φ}` and
`ρ(ψ) = {Δ₁ ψ ∨ Δ_{1/2} ψ}`. -/
theorem deductivelyEquivWith_externalLogicOne_externalLogicHalf {L : Language.{u, v}}
    (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M)
    (Var : Type uV) :
    (externalLogicOne M g hM Var).DeductivelyEquivWith (externalLogicHalf M g hM Var)
      (fun φ ↦ {extDeltaOne φ})
      (fun ψ ↦ {fragOr (externalClassicalHom g) (extDeltaOne ψ) (extDeltaHalf g ψ)}) := by
  let h₁ := isSubclassicalMatrix_matrixOne M g hM
  let h₂ := isSubclassicalMatrix_matrixHalf M g hM
  let M₁ := externalMatrix (matrixOne M g hM) g h₁
  let M₂ := externalMatrix (matrixHalf M g hM) g h₂
  let ge := externalClassicalHom g; let he₂ := isSubclassicalMatrix_externalMatrix _ g h₂
  have hS : (M₁.struc : (ExternalLang L).Structure M) = M₂.struc :=
    externalMatrix_one_struc_eq_half M g hM
  have hΔ (t : (ExternalLang L).Term Var) (v : Var → M) :
      @Term.realize _ M₂ M₂.struc Var v (extDeltaOne t) ∈ M₂.designated ↔
        @Term.realize _ M₁ M₁.struc Var v t ∈ M₁.designated := by
    let u : M := @Term.realize _ M M₁.struc Var v t
    obtain ⟨x, hx⟩ := (threeValEquiv M g hM).surjective u
    have ht : (@Term.realize _ M₂ M₂.struc Var v t : M₂) = threeValEquiv M₂ ge he₂ x :=
      (congrArg (fun S ↦ @Term.realize _ M S Var v t) hS).symm.trans
        (hx.symm.trans (threeValEquiv_matrixHalf_eq M g hM x).symm)
    change semDeltaOne (L := L) (B := M₂) (@Term.realize _ M₂ M₂.struc Var v t) ∈
        M₂.designated ↔ u ∈ ({oneVal M g hM} : Set M)
    rw [ht, semDeltaOne_threeValEquiv_externalMatrix, ← hx, ← threeValEquiv_one M g hM,
      Set.mem_singleton_iff, (threeValEquiv M g hM).injective.eq_iff]
    cases x
    · exact iff_of_false (zeroVal_notMem_designated M₂ ge he₂) (by decide)
    · exact iff_of_false (zeroVal_notMem_designated M₂ ge he₂) (by decide)
    · exact iff_of_true (oneVal_mem_designated M₂ ge he₂) rfl
  refine VarSententialLogic.DeductivelyEquivWith.ofSingleFormula (fun Γ φ ↦ ?_) (fun ψ ↦ ?_)
  · simp only [externalLogicOne_def, externalLogicHalf_def, externalLogic_def, logic_entails,
      entails_iff]
    exact ⟨fun h v hv ↦ (hΔ φ v).mpr (h v fun γ hγ ↦ (hΔ γ v).mp (hv _ ⟨γ, hγ, rfl⟩)),
      fun h v hv ↦ (hΔ φ v).mp (h v (by rintro _ ⟨γ, hγ, rfl⟩; exact (hΔ γ v).mpr (hv γ hγ)))⟩
  · have hψ (v : Var → M₂) : Term.realize v ψ ∈ M₂.designated ↔ Term.realize v
        (extDeltaOne (fragOr ge (extDeltaOne ψ) (extDeltaHalf g ψ))) ∈ M₂.designated := by
      rw [realize_extDeltaOne, realize_fragOr, realize_extDeltaOne,
        realize_extDeltaHalf_eq_semDeltaHalf]
      rcases eq_zeroVal_or_halfVal_or_oneVal M₂ ge he₂ (Term.realize v ψ) with h | h | h <;> rw [h]
      · rw [semDeltaOne_zeroVal_externalMatrix, semDeltaHalf_zeroVal_externalMatrix,
          semOr_zeroVal_zeroVal, semDeltaOne_zeroVal_externalMatrix]
      · rw [semDeltaOne_halfVal_externalMatrix, semDeltaHalf_halfVal_externalMatrix,
          semOr_zeroVal_oneVal, semDeltaOne_oneVal_externalMatrix]
        exact ⟨fun _ ↦ oneVal_mem_designated M₂ ge he₂, fun _ ↦ by
          rw [halfVal_externalMatrix, halfVal_matrixHalf, designated_externalMatrix,
            designated_matrixHalf]; exact Or.inr rfl⟩
      · rw [semDeltaOne_oneVal_externalMatrix, semDeltaHalf_oneVal_externalMatrix,
          semOr_oneVal_zeroVal, semDeltaOne_oneVal_externalMatrix]
    refine ⟨?_, ?_⟩ <;> simp only [externalLogicHalf_def, externalLogic_def, logic_entails,
        entails_iff] <;> intro v hv
    · exact (hψ v).mp (hv ψ rfl)
    · exact (hψ v).mpr (hv _ rfl)

/-- `L₁ᵉ` and `L_{1/2}ᵉ` are pairwise deductively equivalent. -/
theorem isDeductivelyEquiv_externalLogicOne_externalLogicHalf {L : Language.{u, v}}
    (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M)
    (Var : Type uV) :
    (externalLogicOne M g hM Var).IsDeductivelyEquiv (externalLogicHalf M g hM Var) :=
  ⟨_, _, deductivelyEquivWith_externalLogicOne_externalLogicHalf M g hM Var⟩

private lemma isAntitheoremAt_strict {Var : Type uV} [Nontrivial Var] {A : Type}
    [classicalPropLang.Structure A] (t : A) (hneg : semNeg (LHom.id _) t ≠ t) (x : Var) :
    ((LogicalMatrix.of classicalPropLang A {t}).logic Var).IsAntitheoremAt.{0, 0, uV, w}
      {Term.var x, classicalNeg (Term.var x)} := by
  let M := LogicalMatrix.of classicalPropLang A {t}; intro N hne hmod v
  obtain ⟨y, hxy⟩ := exists_ne x
  obtain ⟨a, ha⟩ : ∃ a : N, a ∉ N.designated := by
    by_contra hall; push Not at hall; exact hne (Set.eq_univ_of_forall hall)
  classical
  let v' : Var → N := fun z ↦ if z = x then v x else a
  by_contra hboth; push Not at hboth
  have hexp : M.Entails {Term.var x, classicalNeg (Term.var x)} (Term.var y) := by
    rw [entails_iff]; intro u hu
    have hx : (u x : A) = t := Set.mem_singleton_iff.mp (hu (Term.var x) (Set.mem_insert _ _))
    have hnx : (classicalNeg (Term.var x)).realize (u : Var → A) = t :=
      Set.mem_singleton_iff.mp (hu _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    rw [classicalNeg_def, Term.realize_functions_apply₁, Term.realize_var] at hnx
    exact absurd ((hx ▸ hnx) : semNeg (LHom.id _) t = t) hneg
  have hy := hmod ((logic_entails M).mpr hexp) v' fun γ hγ ↦ by
    rcases Set.mem_insert_iff.mp hγ with rfl | hγ'
    · simpa [v'] using hboth (Term.var x) (Set.mem_insert _ _)
    · rw [Set.mem_singleton_iff.mp hγ']
      simpa [v', classicalNeg_def] using hboth _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  simp only [Term.realize_var, v', hxy, ↓reduceIte] at hy; exact ha hy

/-- `{x, ¬x}` is an antitheorem of `K₃` at every universe `w`. -/
theorem isAntitheoremAt_var_and_neg_logicK3 {Var : Type uV} [Nontrivial Var] (x : Var) :
    (logicK3 Var).IsAntitheoremAt.{0, 0, uV, w} {Term.var x, classicalNeg (Term.var x)} := by
  rw [logicK3_def, matK3_def]; exact isAntitheoremAt_strict (SKVal.ofVal .one) (by simp) x

/-- `{x, ¬x}` is an antitheorem of `B` at every universe `w`. -/
theorem isAntitheoremAt_var_and_neg_logicB {Var : Type uV} [Nontrivial Var] (x : Var) :
    (logicB Var).IsAntitheoremAt.{0, 0, uV, w} {Term.var x, classicalNeg (Term.var x)} := by
  rw [logicB_def, matB_def]; exact isAntitheoremAt_strict (WKVal.ofVal .one) (by simp) x

private def uliftMatrix {L : Language.{u, v}} (M : L.LogicalMatrix.{u, v, 0}) :
    L.LogicalMatrix.{u, v, w} := @LogicalMatrix.of L (ULift.{w} M)
  { funMap := fun f xs ↦ ULift.up (@Structure.funMap L M M.struc _ f (fun i ↦ (xs i).down))
    RelMap := fun r xs ↦ @Structure.RelMap L M M.struc _ r (fun i ↦ (xs i).down) }
  {x | x.down ∈ M.designated}

private lemma realize_uliftMatrix {L : Language.{u, v}} (M : L.LogicalMatrix.{u, v, 0})
    {Var : Type uV} (v : Var → uliftMatrix.{u, v, w} M) (t : L.Term Var) :
    ((@Term.realize L (uliftMatrix.{u, v, w} M) (uliftMatrix.{u, v, w} M).struc Var v t :
      ULift.{w} M)).down = @Term.realize L M M.struc Var (fun z ↦ (v z : ULift.{w} M).down) t := by
  induction t with | var _ => rfl | func _ ts ih =>
    change @Structure.funMap L M M.struc _ _ _ = _; congr 1; funext i; exact ih i

private lemma not_isAntitheoremAt_of_const_half {Var : Type uV} {A : Type}
    [classicalPropLang.Structure A] (F : Set A) (a₀ h : A) (ha₀ : a₀ ∉ F) (hh_mem : h ∈ F)
    (hAnd : semAnd (LHom.id _) h h = h) (hOr : semOr (LHom.id _) h h = h)
    (hNeg : semNeg (LHom.id _) h = h) (Γ : Set (classicalPropLang.Term Var)) :
    ¬ ((LogicalMatrix.of classicalPropLang A F).logic Var).IsAntitheoremAt.{0, 0, uV, w} Γ := by
  let M := LogicalMatrix.of classicalPropLang A F; intro hant
  have hne : (uliftMatrix.{0, 0, w} M).designated ≠ Set.univ := fun heq ↦
    ha₀ (show ULift.up (a₀ : M) ∈ (uliftMatrix.{0, 0, w} M).designated from by rw [heq]; trivial)
  have hmod : (uliftMatrix.{0, 0, w} M).IsModelOf (M.logic Var) := fun _ _ hΓφ v hv ↦ by
    change (@Term.realize _ (uliftMatrix.{0, 0, w} M) _ _ v _ : ULift.{w} M).down ∈ M.designated
    rw [realize_uliftMatrix]
    exact hΓφ (fun z ↦ (v z : ULift.{w} M).down)
      fun γ hγ ↦ by rw [← realize_uliftMatrix]; exact hv γ hγ
  rcases hant (uliftMatrix.{0, 0, w} M) hne hmod (fun _ ↦ ULift.up (h : M)) with ⟨γ, _, hγ⟩
  apply hγ
  have hreal := realize_uliftMatrix.{0, 0, uV, w} M (fun _ ↦ ULift.up (h : M)) γ
  change (@Term.realize _ (uliftMatrix.{0, 0, w} M) _ _ _ γ : ULift.{w} M).down ∈ M.designated
  rw [hreal]; change γ.realize (fun _ ↦ h) ∈ F; rw [realize_const_half h hAnd hOr hNeg γ]
  exact hh_mem

/-- No set of formulas is an antitheorem of `LP` at any universe `w`. -/
theorem not_isAntitheoremAt_logicLP {Var : Type uV} (Γ : Set (classicalPropLang.Term Var)) :
    ¬ (logicLP Var).IsAntitheoremAt.{0, 0, uV, w} Γ := by
  rw [logicLP_def, matLP_def]; exact not_isAntitheoremAt_of_const_half
    {SKVal.ofVal .one, SKVal.ofVal .half} (SKVal.ofVal .zero) (SKVal.ofVal .half)
    (by simp) (Or.inr rfl) rfl rfl rfl Γ

/-- No set of formulas is an antitheorem of `PWK` at any universe `w`. -/
theorem not_isAntitheoremAt_logicPWK {Var : Type uV} (Γ : Set (classicalPropLang.Term Var)) :
    ¬ (logicPWK Var).IsAntitheoremAt.{0, 0, uV, w} Γ := by
  rw [logicPWK_def, matPWK_def]; exact not_isAntitheoremAt_of_const_half
    {WKVal.ofVal .one, WKVal.ofVal .half} (WKVal.ofVal .zero) (WKVal.ofVal .half)
    (by simp) (Or.inr rfl) rfl rfl rfl Γ

private lemma not_deductivelyEquivWith_substSingleSet_pair {Var : Type uV} [Nontrivial Var]
    {A : Type} [classicalPropLang.Structure A] (F₁ F₂ : Set A) (z h o : A)
    (hF₁ : ∀ a, a ∈ F₁ ↔ a = o) (hne_zo : z ≠ o) (hno₁ : semNeg (LHom.id _) o ∉ F₁)
    (hh₂ : h ∈ F₂) (hAnd_h : semAnd (LHom.id _) h h = h) (hOr_h : semOr (LHom.id _) h h = h)
    (hneg_h : semNeg (LHom.id _) h = h) (hexh : ∀ a : A, a = z ∨ a = h ∨ a = o)
    (τ₀ : Set (classicalPropLang.Term (Fin 1)))
    (ρ : classicalPropLang.Term Var → Set (classicalPropLang.Term Var)) :
    ¬ ((LogicalMatrix.of classicalPropLang A F₁).logic Var).DeductivelyEquivWith
      ((LogicalMatrix.of classicalPropLang A F₂).logic Var) (substSingleSet τ₀) ρ := by
  classical
  have hfix (φ : classicalPropLang.Term (Fin 1)) : φ.realize ![h] = h := by
    rw [← fin1_vec (fun _ ↦ h)]; exact realize_const_half h hAnd_h hOr_h hneg_h φ
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Var; rintro ⟨hEq1, _⟩
  by_cases hzero : ∃ t ∈ τ₀, t.realize ![z] ∉ F₂ ∨ t.realize ![o] ∉ F₂
  · rcases hzero with ⟨t, ht, htb⟩
    obtain ⟨b, htb_not⟩ : ∃ b : A, t.realize ![b] ∉ F₂ := htb.elim (fun h ↦ ⟨z, h⟩) (fun h ↦ ⟨o, h⟩)
    have h1 : ((LogicalMatrix.of classicalPropLang A F₁).logic Var).Entails
        {Term.var x, classicalNeg (Term.var x)} (Term.var y) := by
      rw [logic_entails, entails_iff]; intro v hv
      have hx : (v x : A) = o := (hF₁ _).mp (hv (Term.var x) (Set.mem_insert _ _))
      have hnx := hv (classicalNeg (Term.var x)) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      rw [classicalNeg_def, Term.realize_functions_apply₁, Term.realize_var] at hnx
      change semNeg (LHom.id _) (v x : A) ∈ F₁ at hnx; rw [hx] at hnx; exact absurd hnx hno₁
    have h2 := entails_iff.mp ((logic_entails _).mp ((hEq1 _ _).mp h1
      (substSingle t (Term.var y)) ⟨t, ht, rfl⟩))
    let v : Var → A := fun w ↦ if w = x then h else b
    refine htb_not ?_; have hy := h2 v fun δ hδ ↦ ?_
    · change (@Term.realize _ A _ Var v (substSingle t (Term.var y))) ∈ F₂ at hy
      rw [realize_substSingle, Term.realize_var] at hy
      simpa only [v, hxy.symm, ↓reduceIte] using hy
    · rcases Set.mem_iUnion₂.mp hδ with ⟨γ, hγ, s, _, rfl⟩
      have hγ_h : γ.realize v = h := by
        rcases Set.mem_insert_iff.mp hγ with rfl | hγ'
        · simp [v]
        · rw [Set.mem_singleton_iff.mp hγ', classicalNeg_def, Term.realize_functions_apply₁,
            Term.realize_var]; change semNeg (LHom.id _) (if x = x then h else b) = h; simp [hneg_h]
      change (@Term.realize _ A _ Var v (substSingle s γ)) ∈ F₂
      rw [realize_substSingle, hγ_h, hfix s]; exact hh₂
  · push Not at hzero
    have h2 : ((LogicalMatrix.of classicalPropLang A F₂).logic Var).EntailsSet
        (⋃ γ ∈ (∅ : Set _), substSingleSet τ₀ γ) (substSingleSet τ₀ (Term.var x)) := by
      rw [VarSententialLogic.entailsSet_iff]; intro χ ⟨t, ht, e⟩
      rw [logic_entails, entails_iff]; intro v _; subst e
      let v' : Var → A := v
      change (@Term.realize _ A _ Var v' (substSingle t (Term.var x))) ∈ F₂
      rw [realize_substSingle, Term.realize_var]
      rcases hexh (v' x) with ha | ha | ha <;> rw [ha]
      · exact (hzero t ht).1
      · rw [hfix t]; exact hh₂
      · exact (hzero t ht).2
    have h1 := entails_iff.mp ((logic_entails _).mp ((hEq1 ∅ (Term.var x)).mpr h2))
    exact hne_zo ((hF₁ _).mp (h1 (fun _ ↦ z) fun _ h ↦ by simp at h))

/-- No unary-schema translation witnesses deductive equivalence between `K₃` and `LP`. -/
theorem not_deductivelyEquivWith_substSingleSet_logicK3_logicLP {Var : Type uV} [Nontrivial Var]
    (τ₀ : Set (classicalPropLang.Term (Fin 1)))
    (ρ : classicalPropLang.Term Var → Set (classicalPropLang.Term Var)) :
    ¬ (logicK3 Var).DeductivelyEquivWith (logicLP Var) (substSingleSet τ₀) ρ := by
  rw [logicK3_def, matK3_def, logicLP_def, matLP_def]
  exact not_deductivelyEquivWith_substSingleSet_pair {SKVal.ofVal .one}
    {SKVal.ofVal .one, SKVal.ofVal .half} (SKVal.ofVal .zero) (SKVal.ofVal .half)
    (SKVal.ofVal .one) (fun _ ↦ Set.mem_singleton_iff) (by simp) (by simp) (Or.inr rfl)
    rfl rfl rfl (fun ⟨t⟩ ↦ by cases t <;> simp) τ₀ ρ

/-- No unary-schema translation witnesses deductive equivalence between `B` and `PWK`. -/
theorem not_deductivelyEquivWith_substSingleSet_logicB_logicPWK {Var : Type uV} [Nontrivial Var]
    (τ₀ : Set (classicalPropLang.Term (Fin 1)))
    (ρ : classicalPropLang.Term Var → Set (classicalPropLang.Term Var)) :
    ¬ (logicB Var).DeductivelyEquivWith (logicPWK Var) (substSingleSet τ₀) ρ := by
  rw [logicB_def, matB_def, logicPWK_def, matPWK_def]
  exact not_deductivelyEquivWith_substSingleSet_pair {WKVal.ofVal .one}
    {WKVal.ofVal .one, WKVal.ofVal .half} (WKVal.ofVal .zero) (WKVal.ofVal .half)
    (WKVal.ofVal .one) (fun _ ↦ Set.mem_singleton_iff) (by simp) (by simp) (Or.inr rfl)
    rfl rfl rfl (fun ⟨t⟩ ↦ by cases t <;> simp) τ₀ ρ
end DeductiveEquivalence

end Papers.arxiv_2502_08257
