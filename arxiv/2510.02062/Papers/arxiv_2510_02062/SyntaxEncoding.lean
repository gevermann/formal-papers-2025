module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Kamiński, "Definable sets in
   Skolem arithmetic", arXiv:2510.02062 (v1), https://arxiv.org/abs/2510.02062v1. Original paper
   copyright (c) 2025 Łukasz Kamiński, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Arithmetic.PresburgerDecidability
public import Papers.arxiv_2510_02062.Basic

/-!
# Effective Syntax Encoding and Presburger Zero-Evaluation Oracle

Constructs the recursion-theoretic Gödel-code primitives over `mulLanguage` and
`FirstOrder.Language.presburger` supporting computability of the Skolem-to-Presburger compiler and
decidability of Skolem arithmetic (`skolemTheory`) in Łukasz Kamiński's *Definable sets in Skolem
arithmetic* (`arXiv:2510.02062v1`, `skolem.tex`, lines 437–460).

## Main declarations

- `instComputableLanguageMulLanguage`: scoped `ComputableLanguage` instance on `mulLanguage`
  encoding `MulLanguageFunc.mul` as `0`.
- `mulTermToPresburgerTerm`, `realize_mulTermToPresburgerTerm`, `addSymCode`,
  `mulTermCodeToPresburgerTermCode`, `computable_mulTermCodeToPresburgerTermCode`,
  `mulTermCodeToPresburgerTermCode_encodeTerm`: syntactic and computable Gödel-code translation of
  `mulLanguage` terms to `Language.presburger` terms.
- `zeroTupleFormula`, `realize_zeroTupleFormula`, `zeroTupleFormulaCode`,
  `primrec_zeroTupleFormulaCode`, `encodeBoundedFormula_zeroTupleFormula`: Presburger formula
  asserting that a `d`-tuple of bound variables equals `0` and its primitive recursive Gödel code.
- `exsSentence`, `realize_exsSentence`, `realize_exsSentence_zeroTupleFormula_inf`,
  `exsSentenceCode`, `primrec₂_exsSentenceCode`,
  `encodeSentence_exsSentence_zeroTupleFormula_inf`: iterated existential sentence closure and its
  primitive recursive Gödel code.
- `decidePresburgerZeroCode`, `computable_decidePresburgerZeroCode`,
  `decidePresburgerZeroCode_encodeBoundedFormula`: computable Boolean Gödel-code oracle deciding
  satisfaction of a `d`-variable `Language.presburger` bounded formula at `0 : Fin d → ℕ`.

## Source correspondence

Corresponds to `skolem.tex` (`arXiv:2510.02062v1`):
- Conclusion — Decidability of Skolem arithmetic (`\label{thm:dec}`, lines 437–460):
  `instComputableLanguageMulLanguage`, `mulTermToPresburgerTerm`,
  `mulTermCodeToPresburgerTermCode`, `computable_mulTermCodeToPresburgerTermCode`,
  `zeroTupleFormula`, `exsSentence`, `decidePresburgerZeroCode`,
  `computable_decidePresburgerZeroCode`, `decidePresburgerZeroCode_encodeBoundedFormula`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_02062

open FirstOrder FirstOrder.Language

/-! ## Section 1: Computable Language Structure on `mulLanguage` -/

section ComputableMulLanguage

/-- `mulLanguage` is a computable first-order language encoding `MulLanguageFunc.mul` as `0` in
arity `2` with no relation symbols. -/
@[no_expose]
scoped instance instComputableLanguageMulLanguage : ComputableLanguage mulLanguage where
  encodeFunc {n} f := match n, f with | 2, .mul => 0
  encodeFunc_injective {n} f₁ f₂ _ := by cases f₁; cases f₂; rfl
  encodeRel r := r.elim
  encodeRel_injective {n} r := r.elim
  computablePred_funcRange := by
    have hcheck : Primrec fun p : ℕ × ℕ ↦ decide (p.1 = 2) && decide (p.2 = 0) :=
      Primrec.and.comp (Primrec.eq.decide.comp Primrec.fst (Primrec.const 2))
        (Primrec.eq.decide.comp Primrec.snd (Primrec.const 0))
    refine (Computable.computablePred
      (p := fun p : ℕ × ℕ ↦ (decide (p.1 = 2) && decide (p.2 = 0)) = true)
      (hcheck.to_comp.of_eq fun _ ↦ by simp)).of_eq fun ⟨n, c⟩ ↦ ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ ⟨MulLanguageFunc.mul, rfl⟩,
      fun ⟨f, hf⟩ ↦ by cases f; exact ⟨rfl, hf.symm⟩⟩
  computablePred_relRange :=
    (Computable.computablePred (p := fun _ : ℕ × ℕ ↦ false = true)
      ((Computable.const false).of_eq fun _ ↦ by simp)).of_eq fun _ ↦ by
        simp only [Bool.false_eq_true, false_iff, not_exists]; exact fun r ↦ r.elim

end ComputableMulLanguage

/-! ## Section 2: Term Translation from `mulLanguage` to `Language.presburger` -/

section TermTranslation

/-- Translates a `mulLanguage` term in `d` bound variables into the corresponding additive
`Language.presburger` term by mapping variables to themselves and binary multiplication to `+`. -/
def mulTermToPresburgerTerm {d : ℕ} :
    mulLanguage.Term (Empty ⊕ Fin d) → Language.presburger.Term (Empty ⊕ Fin d)
  | .var x => .var x
  | .func .mul ts => mulTermToPresburgerTerm (ts 0) + mulTermToPresburgerTerm (ts 1)

@[simp, grind =] lemma mulTermToPresburgerTerm_var {d : ℕ} (x : Empty ⊕ Fin d) :
    mulTermToPresburgerTerm (.var x) = .var x := by rfl

@[simp, grind =] lemma mulTermToPresburgerTerm_mul {d : ℕ}
    (ts : Fin 2 → mulLanguage.Term (Empty ⊕ Fin d)) :
    mulTermToPresburgerTerm (.func MulLanguageFunc.mul ts) =
      mulTermToPresburgerTerm (ts 0) + mulTermToPresburgerTerm (ts 1) := by rfl

/-- Evaluating `mulTermToPresburgerTerm t` on $V_p(\mathbf{w})$ in `ℕ` computes $V_p(t(\mathbf{w}))$
for $\mathbf{w} \in (\mathbb{N}_+)^d$. -/
@[simp, grind =] theorem realize_mulTermToPresburgerTerm {d : ℕ} (p : Nat.Primes)
    (w : Fin d → ℕ+) (t : mulLanguage.Term (Empty ⊕ Fin d)) :
    Term.realize (Sum.elim Empty.elim (valVec p w)) (mulTermToPresburgerTerm t) =
      valNat p (Term.realize (Sum.elim Empty.elim w) t) := by
  induction t with
  | var x => rcases x with e | i; exacts [e.elim, by simp]
  | func f ts ih =>
    cases f
    have hmul : Term.realize (Sum.elim Empty.elim w) (Term.func MulLanguageFunc.mul ts) =
        Term.realize (Sum.elim Empty.elim w) (ts 0) *
          Term.realize (Sum.elim Empty.elim w) (ts 1) := rfl
    rw [mulTermToPresburgerTerm_mul, Language.presburger.realize_add, ih 0, ih 1, hmul, valNat_mul]

/-- Gödel function-symbol code of binary addition `presburgerFunc.add` in `Language.presburger`. -/
def addSymCode : ℕ :=
  ComputableLanguage.encodeFunc (L := Language.presburger) FirstOrder.presburgerFunc.add

lemma addSymCode_def : addSymCode =
    ComputableLanguage.encodeFunc (L := Language.presburger) FirstOrder.presburgerFunc.add := by rfl

private lemma encodeTerm_presburger_add {α : Type*} [Encodable α]
    (t₁ t₂ : Language.presburger.Term α) :
    encodeTerm (t₁ + t₂) =
      funcCode 2 addSymCode (Encodable.encode [encodeTerm t₁, encodeTerm t₂]) := by rfl

private def argListOfCode (c : ℕ) : List ℕ :=
  Denumerable.ofNat (List ℕ) c.unpair.2.unpair.2.unpair.2

private def argCode (i c : ℕ) : ℕ := ((argListOfCode c)[i]?).getD 0

private lemma primrec_argCode (i : ℕ) : Primrec (argCode i) := by
  have hsnd : Primrec fun n : ℕ ↦ n.unpair.2 := Primrec.snd.comp Primrec.unpair
  have hlist : Primrec argListOfCode :=
    (Primrec.ofNat (List ℕ)).comp (hsnd.comp (hsnd.comp hsnd))
  exact Primrec.option_getD.comp (Primrec.list_getElem?.comp hlist (Primrec.const i))
    (Primrec.const 0)

/-- Total recursive function translating the Gödel code of a `mulLanguage` term into the Gödel code
of the corresponding `Language.presburger` term. -/
def mulTermCodeToPresburgerTermCode (c : ℕ) : ℕ :=
  match c.unpair.1 with
  | 0 => c
  | 1 =>
    let r₀ := if _ : argCode 0 c < c then mulTermCodeToPresburgerTermCode (argCode 0 c) else 0
    let r₁ := if _ : argCode 1 c < c then mulTermCodeToPresburgerTermCode (argCode 1 c) else 0
    funcCode 2 addSymCode (Encodable.encode [r₀, r₁])
  | _ => 0
termination_by c

private lemma computable_of_strong_rec {σ : Type*} [Primcodable σ] (f : ℕ → σ)
    {step : List σ → Option σ} (hstep : Computable step)
    (H : ∀ c, step ((List.range c).map f) = some (f c)) : Computable f :=
  (Computable.nat_strong_rec (fun (_ : Unit) (c : ℕ) ↦ f c) (hstep.comp Computable.snd).to₂
    fun _ c ↦ H c).comp (Computable.const ()) Computable.id

private lemma list_range_map_getD_zero (f : ℕ → ℕ) (c idx : ℕ) :
    (((List.range c).map f)[idx]?).getD 0 = if _ : idx < c then f idx else 0 := by
  by_cases h : idx < c
  · simp [h]
  · simp only [h, ↓reduceDIte]; rw [List.getElem?_eq_none (by simp; omega), Option.getD_none]

/-- `mulTermCodeToPresburgerTermCode` is a total computable function on `ℕ`. -/
theorem computable_mulTermCodeToPresburgerTermCode :
    Computable mulTermCodeToPresburgerTermCode := by
  have hc : Primrec (List.length : List ℕ → ℕ) := Primrec.list_length
  have htag : Primrec fun hist : List ℕ ↦ hist.length.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp hc)
  have hr (i : ℕ) : Primrec fun hist : List ℕ ↦ (hist[argCode i hist.length]?).getD 0 :=
    Primrec.option_getD.comp
      (Primrec.list_getElem?.comp Primrec.id ((primrec_argCode i).comp hc)) (Primrec.const 0)
  have hlist2 := Primrec.list_cons.comp (hr 0)
    (Primrec.list_cons.comp (hr 1) (Primrec.const ([] : List ℕ)))
  have hfunc := primrec_funcCode.comp
    ((Primrec.const (2, addSymCode)).pair (Primrec.encode.comp hlist2))
  have hbody := Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) hc
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) hfunc (Primrec.const 0))
  refine computable_of_strong_rec _ (Primrec.option_some.comp hbody).to_comp fun c ↦ ?_
  simp only [Option.some.injEq, List.length_map, List.length_range, list_range_map_getD_zero]
  conv_rhs => rw [mulTermCodeToPresburgerTermCode]
  rcases h : c.unpair.1 with _ | _ | _ <;> simp

/-- `mulTermCodeToPresburgerTermCode` commutes with `FirstOrder.Language.encodeTerm` on all
`mulLanguage` terms in `d` bound variables. -/
@[simp, grind =] theorem mulTermCodeToPresburgerTermCode_encodeTerm {d : ℕ}
    (t : mulLanguage.Term (Empty ⊕ Fin d)) :
    mulTermCodeToPresburgerTermCode (encodeTerm t) = encodeTerm (mulTermToPresburgerTerm t) := by
  induction t with
  | var x =>
    rw [encodeTerm_var, mulTermToPresburgerTerm_var, encodeTerm_var,
      mulTermCodeToPresburgerTermCode, varCode_def]; simp
  | func f ts ih =>
    cases f
    let c₀ := encodeTerm (ts 0); let c₁ := encodeTerm (ts 1)
    let mSym := ComputableLanguage.encodeFunc (L := mulLanguage) mulLanguageOp
    have hc : encodeTerm (Term.func MulLanguageFunc.mul ts) =
        funcCode 2 mSym (Encodable.encode [c₀, c₁]) := by
      change encodeTerm (Term.func mulLanguageOp ts) = _; rw [encodeTerm_func]; rfl
    have hlt₀ : c₀ < funcCode 2 mSym (Encodable.encode [c₀, c₁]) :=
      lt_funcCode_of_mem (List.mem_cons_self ..)
    have hlt₁ : c₁ < funcCode 2 mSym (Encodable.encode [c₀, c₁]) :=
      lt_funcCode_of_mem (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have ha₀ : argCode 0 (funcCode 2 mSym (Encodable.encode [c₀, c₁])) = c₀ := by
      rw [funcCode_def]; simp [argCode, argListOfCode]
    have ha₁ : argCode 1 (funcCode 2 mSym (Encodable.encode [c₀, c₁])) = c₁ := by
      rw [funcCode_def]; simp [argCode, argListOfCode]
    have htag : (funcCode 2 mSym (Encodable.encode [c₀, c₁])).unpair.1 = 1 := by
      rw [funcCode_def]; simp
    rw [hc, mulTermToPresburgerTerm_mul, encodeTerm_presburger_add,
      mulTermCodeToPresburgerTermCode]
    simp only [htag, ha₀, ha₁, hlt₀, hlt₁, ↓reduceDIte]; rw [ih 0, ih 1]

end TermTranslation

/-! ## Section 3: Presburger Zero-Evaluation Oracle -/

section PresburgerZeroOracle

/-- Bounded `Language.presburger` formula `⋀_{k < d} (&k = 0)` asserting that all `d` bound
variables evaluate to `0`. -/
def zeroTupleFormula (d : ℕ) : Language.presburger.BoundedFormula Empty d :=
  ((List.finRange d).map fun k : Fin d ↦
    ((&k : Language.presburger.Term (Empty ⊕ Fin d)).bdEqual 0)).foldr (· ⊓ ·) ⊤

lemma zeroTupleFormula_def (d : ℕ) : zeroTupleFormula d =
    ((List.finRange d).map fun k : Fin d ↦
      ((&k : Language.presburger.Term (Empty ⊕ Fin d)).bdEqual 0)).foldr (· ⊓ ·) ⊤ := by rfl

/-- `zeroTupleFormula d` holds on `v : Fin d → ℕ` if and only if `v = 0`. -/
@[simp, grind =] theorem realize_zeroTupleFormula {d : ℕ} (v : Fin d → ℕ) :
    (zeroTupleFormula d).Realize (M := ℕ) Empty.elim v ↔ v = 0 := by
  rw [zeroTupleFormula_def, BoundedFormula.realize_foldr_inf]
  simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
    forall_apply_eq_imp_iff, BoundedFormula.realize_bdEqual, Function.comp_apply,
    Term.realize_var, Sum.elim_inr, Language.presburger.realize_zero]
  exact ⟨fun h ↦ funext h, fun h k ↦ congrFun h k⟩

private def zeroSymCode : ℕ :=
  ComputableLanguage.encodeFunc (L := Language.presburger) FirstOrder.presburgerFunc.zero

private def presburgerZeroTermCode : ℕ := funcCode 0 zeroSymCode (Encodable.encode ([] : List ℕ))

private lemma encodeTerm_presburger_zero {α : Type*} [Encodable α] :
    encodeTerm (0 : Language.presburger.Term α) = presburgerZeroTermCode := by rfl

private lemma encodeBoundedFormula_foldr_inf {k : ℕ}
    (l : List (Language.presburger.BoundedFormula Empty k)) :
    encodeBoundedFormula (l.foldr (· ⊓ ·) ⊤) =
      (l.map encodeBoundedFormula).foldr andCode topCode := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [List.foldr_cons, List.map_cons, encodeBoundedFormula_inf, ih]

/-- Primitive recursive Gödel code of `zeroTupleFormula d`. -/
def zeroTupleFormulaCode (d : ℕ) : ℕ :=
  ((List.range d).map fun k ↦
    equalCode (varCode (2 * k + 1)) presburgerZeroTermCode).foldr andCode topCode

/-- `zeroTupleFormulaCode` is primitive recursive. -/
theorem primrec_zeroTupleFormulaCode : Primrec zeroTupleFormulaCode := by
  have hidx : Primrec fun k : ℕ ↦ 2 * k + 1 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 1)
  have hatom : Primrec fun k : ℕ ↦ equalCode (varCode (2 * k + 1)) presburgerZeroTermCode :=
    primrec₂_equalCode.comp (primrec_varCode.comp hidx) (Primrec.const presburgerZeroTermCode)
  have hmap := Primrec.list_map Primrec.list_range (hatom.comp Primrec.snd).to₂
  exact Primrec.list_foldr hmap (Primrec.const topCode)
    (primrec₂_andCode.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

/-- `encodeBoundedFormula` maps `zeroTupleFormula d` to `zeroTupleFormulaCode d`. -/
@[simp, grind =] theorem encodeBoundedFormula_zeroTupleFormula (d : ℕ) :
    encodeBoundedFormula (zeroTupleFormula d) = zeroTupleFormulaCode d := by
  rw [zeroTupleFormula_def, encodeBoundedFormula_foldr_inf]; dsimp only [zeroTupleFormulaCode]
  apply congrArg (List.foldr andCode topCode)
  have hfin : (List.finRange d).map Fin.val = List.range d :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [← hfin, List.map_map, List.map_map]
  refine List.map_congr_left fun k _ ↦ ?_
  simp only [Function.comp_apply, encodeBoundedFormula_bdEqual, encodeTerm_presburger_zero]; rfl

/-- Iterated existential closure turning a `d`-variable `Language.presburger` bounded formula into a
`Language.presburger` sentence. -/
def exsSentence : ∀ {d : ℕ},
    Language.presburger.BoundedFormula Empty d → Language.presburger.Sentence
  | 0, φ => φ
  | _ + 1, φ => exsSentence φ.ex

@[simp, grind =] lemma exsSentence_zero (φ : Language.presburger.BoundedFormula Empty 0) :
    exsSentence φ = φ := by rfl

@[simp, grind =] lemma exsSentence_succ {d : ℕ}
    (φ : Language.presburger.BoundedFormula Empty (d + 1)) :
    exsSentence φ = exsSentence φ.ex := by rfl

/-- `ℕ` satisfies `exsSentence φ` if and only if `φ` is satisfiable by some `v : Fin d → ℕ`. -/
@[simp, grind =] theorem realize_exsSentence {d : ℕ}
    (φ : Language.presburger.BoundedFormula Empty d) :
    ℕ ⊨ exsSentence φ ↔ ∃ v : Fin d → ℕ, φ.Realize (M := ℕ) Empty.elim v := by
  induction d with
  | zero =>
    rw [exsSentence_zero, Sentence.Realize, Formula.Realize]
    exact ⟨fun h ↦ ⟨0, by convert h⟩, fun ⟨v, hv⟩ ↦ by convert hv⟩
  | succ d ih =>
    rw [exsSentence_succ, ih]; simp only [BoundedFormula.realize_ex]
    exact ⟨fun ⟨u, a, h⟩ ↦ ⟨Fin.snoc u a, h⟩,
      fun ⟨v, hv⟩ ↦ ⟨Fin.init v, v (Fin.last d), (Fin.snoc_init_self v).symm ▸ hv⟩⟩

/-- Conjoining `zeroTupleFormula d` and existentially closing evaluates `θ` at `0 : Fin d → ℕ`. -/
theorem realize_exsSentence_zeroTupleFormula_inf {d : ℕ}
    (θ : Language.presburger.BoundedFormula Empty d) :
    ℕ ⊨ exsSentence (zeroTupleFormula d ⊓ θ) ↔ θ.Realize (M := ℕ) Empty.elim 0 := by simp

/-- `encodeSentence (exsSentence φ)` applies `exCode` `d` times to `encodeBoundedFormula φ`. -/
theorem encodeSentence_exsSentence {d : ℕ} (φ : Language.presburger.BoundedFormula Empty d) :
    encodeSentence (exsSentence φ) = Nat.iterate exCode d (encodeBoundedFormula φ) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [exsSentence_succ, ih, encodeBoundedFormula_ex]; rfl

/-- Primitive recursive Gödel code of `exsSentence (zeroTupleFormula d ⊓ θ)` from `d` and `c`. -/
def exsSentenceCode (d c : ℕ) : ℕ := Nat.iterate exCode d (andCode (zeroTupleFormulaCode d) c)

lemma exsSentenceCode_def (d c : ℕ) :
    exsSentenceCode d c = Nat.iterate exCode d (andCode (zeroTupleFormulaCode d) c) := by rfl

/-- `exsSentenceCode` is binary primitive recursive. -/
theorem primrec₂_exsSentenceCode : Primrec₂ exsSentenceCode :=
  (Primrec.nat_iterate Primrec.fst
    (primrec₂_andCode.comp (primrec_zeroTupleFormulaCode.comp Primrec.fst) Primrec.snd)
    (primrec_exCode.comp Primrec.snd).to₂).to₂

/-- `encodeSentence` maps `exsSentence (zeroTupleFormula d ⊓ θ)` to
`exsSentenceCode d (encodeBoundedFormula θ)`. -/
theorem encodeSentence_exsSentence_zeroTupleFormula_inf {d : ℕ}
    (θ : Language.presburger.BoundedFormula Empty d) :
    encodeSentence (exsSentence (zeroTupleFormula d ⊓ θ)) =
      exsSentenceCode d (encodeBoundedFormula θ) := by
  rw [encodeSentence_exsSentence, encodeBoundedFormula_inf, encodeBoundedFormula_zeroTupleFormula,
    exsSentenceCode_def]

/-- Total Boolean Gödel-code oracle deciding whether the `d`-variable Presburger formula with code
`c` holds at `0 : Fin d → ℕ`, via `Language.presburger.completeTheory ℕ`. -/
noncomputable def decidePresburgerZeroCode (d c : ℕ) : Bool :=
  @decide (theoryCodes Language.presburger (Language.presburger.completeTheory ℕ)
    (exsSentenceCode d c)) (Classical.propDecidable _)

lemma decidePresburgerZeroCode_def (d c : ℕ) : decidePresburgerZeroCode d c =
    @decide (theoryCodes Language.presburger (Language.presburger.completeTheory ℕ)
      (exsSentenceCode d c)) (Classical.propDecidable _) := by rfl

/-- `decidePresburgerZeroCode` is binary computable (`Computable₂`) by Presburger's theorem. -/
theorem computable_decidePresburgerZeroCode : Computable₂ decidePresburgerZeroCode := by
  classical
  have htc := (Theory.completeTheory_isDeductivelyClosed ℕ).isDecidable_iff.mp
    Language.presburger.completeTheory_nat_isDecidable
  have hcomp := htc.decide.comp primrec₂_exsSentenceCode.to_comp
  refine (hcomp.of_eq (g := fun p : ℕ × ℕ ↦ decidePresburgerZeroCode p.1 p.2) fun _ ↦ ?_).to₂
  dsimp only [Function.comp_apply, decidePresburgerZeroCode]

/-- On any `d`-variable `Language.presburger` bounded formula `θ`, `decidePresburgerZeroCode`
coincides with `Language.presburger.evalBoundedFormula θ 0`. -/
@[simp, grind =] theorem decidePresburgerZeroCode_encodeBoundedFormula {d : ℕ}
    (θ : Language.presburger.BoundedFormula Empty d) :
    decidePresburgerZeroCode d (encodeBoundedFormula θ) =
      Language.presburger.evalBoundedFormula θ 0 := by
  apply Bool.eq_iff_iff.mpr
  rw [decidePresburgerZeroCode_def, @decide_eq_true_iff,
    ← encodeSentence_exsSentence_zeroTupleFormula_inf, theoryCodes_encodeSentence_iff,
    Language.mem_completeTheory, realize_exsSentence_zeroTupleFormula_inf,
    Language.presburger.evalBoundedFormula_eq_true_iff]

/-- Positive sanity witness: `decidePresburgerZeroCode` evaluates `&0 = 0` at `0 : Fin 1 → ℕ` to
`true`. -/
theorem decidePresburgerZeroCode_eq_zero_true :
    decidePresburgerZeroCode 1
      (encodeBoundedFormula
        ((&0 : Language.presburger.Term (Empty ⊕ Fin 1)).bdEqual 0)) = true := by
  rw [decidePresburgerZeroCode_encodeBoundedFormula,
    Language.presburger.evalBoundedFormula_eq_true_iff]; simp

/-- Negative sanity witness: `decidePresburgerZeroCode` evaluates `&0 = 1` at `0 : Fin 1 → ℕ` to
`false`. -/
theorem decidePresburgerZeroCode_eq_one_false :
    decidePresburgerZeroCode 1
      (encodeBoundedFormula
        ((&0 : Language.presburger.Term (Empty ⊕ Fin 1)).bdEqual 1)) = false := by
  rw [decidePresburgerZeroCode_encodeBoundedFormula, Bool.eq_false_iff]
  intro h; rw [Language.presburger.evalBoundedFormula_eq_true_iff] at h; simp at h

end PresburgerZeroOracle

end Papers.arxiv_2510_02062
