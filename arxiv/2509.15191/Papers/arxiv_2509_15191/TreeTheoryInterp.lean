module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juvenal Murwanashyaka, "A non-sequential
   arithmetical theory with pairing", arXiv:2509.15191 (v1), https://arxiv.org/abs/2509.15191v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Interpretation.SyntacticInterpretation
public import PaperLib.ModelTheory.SequentialTheory.TheoryR
public import Papers.arxiv_2509_15191.Defs

import PaperLib.ModelTheory.SequentialTheory.FactFCut
import PaperLib.ModelTheory.SequentialTheory.PaMinusSequential
import PaperLib.ModelTheory.SequentialTheory.Sequential

/-!
# Direct Interpretation of the Tree Theory $\mathsf{T}$ in $\mathsf{Q} + \Theta$

This module formalizes the unrelativized one-dimensional direct interpretation of the tree theory
$\mathsf{T}$ (`treeTheory`) inside $\mathsf{Q} + \Theta$ (`qThetaTheory`) and the resulting
transfer of direct interpretability, Vaughtness, and sequentiality (`cantor_robinson.tex`,
lines 246–247 and 572–598) for Juvenal Murwanashyaka, *"A non-sequential arithmetical theory with
pairing"* (`arXiv:2509.15191v1`).

## Main definitions and results

* **Unrelativized direct theory interpretability** (`cantor_robinson.tex`, lines 246–247, 577–580):
  `DirectlyInterpretsTheory`, `exists_direct_structure_of_interpretsVia`,
  `DirectlyInterpretsTheory.exists_direct_structure`,
  `DirectlyInterpretsTheory.directlyInterprets_comp`, `DirectlyInterpretsTheory.isVaughtTheory`,
  `DirectlyInterpretsTheory.not_isVaughtTheory`, `DirectlyInterpretsTheory.isSequentialDirect`, and
  `DirectlyInterpretsTheory.not_isSequentialDirect`.
* **Interpreting `FirstOrder.Arithmetic.robinsonQ` in `qTheory`** (`cantor_robinson.tex`,
  line 589): `qArithmeticStructure`, `qToArithmeticInterp`, `qTheory_interpretsVia_robinsonQ`,
  `directlyInterpretsTheory_qTheory_robinsonQ`, and `qThetaTheory_interpretsVia_robinsonQ`.
* **Shifted pairing and Solovay two-sided sum-closed cut** (`cantor_robinson.tex`,
  lines 586–592): shifted pairing `qTreePair` ($G(x, y) = (x + y)^2 + x + 1$), Solovay-shortened
  definable cut `qTreeCutFormula`, `realize_qTreeCutFormula_qAdd_iff`, and exact cut equivalence
  `realize_qTreeCutFormula_qTreePair_iff`.
* **Direct interpretation of `treeTheory` in `qThetaTheory`** (`cantor_robinson.tex`,
  lines 581–598): `qThetaToTreeInterp`, `qThetaTheory_interpretsVia_treeTheory`,
  `directlyInterpretsTheory_qThetaTheory_treeTheory`,
  `isVaughtTheory_qThetaTheory_of_treeTheory`, `not_isVaughtTheory_treeTheory_of_qThetaTheory`,
  `isSequentialDirect_qThetaTheory_of_treeTheory`, and the unguarded-cut obstruction
  `not_models_t4Sentence_of_unguarded_cut_of_add_noncomm`.

All proofs in this module rely only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_15191

open FirstOrder FirstOrder.Language BoundedFormula
open scoped FirstOrder

universe u v u₁ v₁ u₂ v₂ w

/-! ### Private variable-manipulation helpers -/

private theorem fin_cases_two_one {α : Type*} (a b : α) :
    Fin.cases a (fun _ : Fin 1 ↦ b) (1 : Fin 2) = b := rfl

private theorem fin_snoc_0 {α : Type*} (a : α) : Fin.snoc (default : Fin 0 → α) a = ![a] := by
  ext i; fin_cases i; rfl

private theorem fin_snoc_1 {α : Type*} (a b : α) : Fin.snoc ![a] b = ![a, b] := by
  ext i; fin_cases i <;> rfl

private theorem fin_snoc_2 {α : Type*} (a b c : α) : Fin.snoc ![a, b] c = ![a, b, c] := by
  ext i; fin_cases i <;> rfl

private theorem fin_snoc_3 {α : Type*} (a b c d : α) :
    Fin.snoc ![a, b, c] d = ![a, b, c, d] := by
  ext i; fin_cases i <;> rfl

private theorem fin_snoc_4 {α : Type*} (a b c d e : α) :
    Fin.snoc ![a, b, c, d] e = ![a, b, c, d, e] := by
  ext i; fin_cases i <;> rfl

private theorem fin_snoc_5 {α : Type*} (a b c d e f : α) :
    Fin.snoc ![a, b, c, d, e] f = ![a, b, c, d, e, f] := by
  ext i; fin_cases i <;> rfl

private theorem fin_snoc_6 {α : Type*} (a b c d e f g : α) :
    Fin.snoc ![a, b, c, d, e, f] g = ![a, b, c, d, e, f, g] := by
  ext i; fin_cases i <;> rfl

private theorem realize_subst1 {L : Language.{u, v}} {M : Type w} [L.Structure M] {k : ℕ}
    (φ : L.BoundedFormula Empty 1) (t : L.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i; rfl)

private theorem realize_subst3 {L : Language.{u, v}} {M : Type w} [L.Structure M] {k : ℕ}
    (φ : L.BoundedFormula Empty 3) (t₀ t₁ t₂ : L.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁, t₂]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim
        ![t₀.realize (Sum.elim Empty.elim xs),
          t₁.realize (Sum.elim Empty.elim xs),
          t₂.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl)

private def boundToFree2 {L : Language.{u, v}} (ψ : L.BoundedFormula Empty 2) :
    L.BoundedFormula (Fin 2) 0 :=
  (ψ.relabel (Empty.elim : Empty → Fin 2 ⊕ Fin 0)).substBound
    ![Term.var (Sum.inl 0), Term.var (Sum.inl 1)]

private theorem realize_boundToFree2 {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (ψ : L.BoundedFormula Empty 2) (zs : Fin 2 → M) :
    (boundToFree2 ψ).Realize zs default ↔ ψ.Realize Empty.elim ![zs 0, zs 1] := by
  rw [boundToFree2, realize_substBound, BoundedFormula.realize_relabel]
  exact iff_of_eq <|
    congr (congrArg ψ.Realize (Subsingleton.elim _ _)) (funext fun i ↦ by fin_cases i <;> rfl)

/-! ### Unrelativized 1D direct theory interpretability and Vaughtness transfer -/

/-- Direct (unrelativized, identity-equality, one-dimensional) interpretability of an `L₂`-theory
`T₂` in an `L₁`-theory `T₁`: there exists a syntactic interpretation
`I : L₁.SyntacticInterpretation L₂` with full domain `⊤` and syntactic equality on `Fin 2` such
that `T₁.InterpretsVia T₂ I`. -/
def DirectlyInterpretsTheory {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (T₁ : L₁.Theory) (T₂ : L₂.Theory) : Prop :=
  ∃ I : L₁.SyntacticInterpretation L₂,
    I.domFormula = ⊤ ∧
    I.eqFormula = (Term.var (Sum.inl 0) =' Term.var (Sum.inl 1)) ∧
    T₁.InterpretsVia T₂ I

/-- Unapplied definitional equality for `DirectlyInterpretsTheory`. -/
theorem directlyInterpretsTheory_def {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} :
    (DirectlyInterpretsTheory (L₁ := L₁) (L₂ := L₂)) =
      fun (T₁ : L₁.Theory) (T₂ : L₂.Theory) ↦
        ∃ I : L₁.SyntacticInterpretation L₂,
          I.domFormula = ⊤ ∧
          I.eqFormula = (Term.var (Sum.inl 0) =' Term.var (Sum.inl 1)) ∧
          T₁.InterpretsVia T₂ I := by rfl

/-- Logical equivalence unfolding `DirectlyInterpretsTheory T₁ T₂`. -/
@[simp]
theorem directlyInterpretsTheory_iff {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {T₁ : L₁.Theory} {T₂ : L₂.Theory} :
    DirectlyInterpretsTheory T₁ T₂ ↔
      ∃ I : L₁.SyntacticInterpretation L₂,
        I.domFormula = ⊤ ∧
        I.eqFormula = (Term.var (Sum.inl 0) =' Term.var (Sum.inl 1)) ∧
        T₁.InterpretsVia T₂ I := by rfl

/-- Every direct theory interpretation yields a standard syntactic interpretation. -/
theorem DirectlyInterpretsTheory.interprets {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {T₁ : L₁.Theory} {T₂ : L₂.Theory} (h : DirectlyInterpretsTheory T₁ T₂) :
    T₁.Interprets T₂ := by
  rcases h with ⟨I, _, _, hI⟩
  exact (Theory.interprets_iff T₁ T₂).mpr ⟨I, hI⟩

/-- Direct theory interpretability is reflexive via `SyntacticInterpretation.id`. -/
theorem DirectlyInterpretsTheory.refl {L : Language.{u, v}} (T : L.Theory) :
    DirectlyInterpretsTheory T T :=
  ⟨SyntacticInterpretation.id L, SyntacticInterpretation.id_domFormula,
    SyntacticInterpretation.id_eqFormula, Theory.InterpretsVia.id T⟩

/-- Left monotonicity of `DirectlyInterpretsTheory` under strengthening the source theory. -/
theorem DirectlyInterpretsTheory.mono_left {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {T₁ T₁' : L₁.Theory} {T₂ : L₂.Theory}
    (h : DirectlyInterpretsTheory T₁ T₂) (hsub : T₁ ⊆ T₁') :
    DirectlyInterpretsTheory T₁' T₂ := by
  rcases h with ⟨I, hdom, heq, hI⟩
  exact ⟨I, hdom, heq, hI.mono_left hsub⟩

/-- Right monotonicity of `DirectlyInterpretsTheory` under weakening the target theory. -/
theorem DirectlyInterpretsTheory.mono_right {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {T₁ : L₁.Theory} {T₂ T₂' : L₂.Theory}
    (h : DirectlyInterpretsTheory T₁ T₂') (hsub : T₂ ⊆ T₂') :
    DirectlyInterpretsTheory T₁ T₂ := by
  rcases h with ⟨I, hdom, heq, hI⟩
  exact ⟨I, hdom, heq, hI.mono_right hsub⟩

/-- Given a syntactic interpretation `I : L₁.SyntacticInterpretation L₂` with `I.domFormula = ⊤`,
syntactic equality `I.eqFormula`, and `T₁.InterpretsVia T₂ I`, any nonempty model `M ⊨ T₁` carries
an induced `L₂.Structure M` on `M` itself along `_root_.id : M → M` modeling `T₂` and realizing
every translated `L₂`-bounded formula identically. -/
theorem exists_direct_structure_of_interpretsVia {L₁ : Language.{u₁, v₁}}
    {L₂ : Language.{u₂, v₂}} {T₁ : L₁.Theory} {T₂ : L₂.Theory}
    {I : L₁.SyntacticInterpretation L₂} (hdom : I.domFormula = ⊤)
    (heq : I.eqFormula = (Term.var (Sum.inl 0) =' Term.var (Sum.inl 1)))
    (hI : T₁.InterpretsVia T₂ I) (M : Type w) [Nonempty M] [L₁.Structure M] [M ⊨ T₁] :
    ∃ inst₂ : L₂.Structure M,
      @SyntacticInterpretation.Interprets L₁ L₂ I M _ M inst₂ _root_.id ∧
      @Theory.Model L₂ M inst₂ T₂ ∧
      ∀ {k : ℕ} (ψ : L₂.BoundedFormula Empty k) (xs : Fin k → M),
        (I.translateFormula false ψ).Realize Empty.elim xs ↔
          @BoundedFormula.Realize L₂ M inst₂ Empty k ψ Empty.elim xs := by
  classical
  have hmem : ∀ a : M, a ∈ I.domSet M := fun a ↦ by
    rw [SyntacticInterpretation.mem_domSet_iff, hdom]; simp
  have heq_iff : ∀ a₁ a₂ : M,
      I.eqFormula.Realize (Fin.cases a₁ fun _ ↦ a₂) default ↔ a₁ = a₂ := fun a₁ a₂ ↦ by
    rw [heq]
    simp [BoundedFormula.realize_bdEqual, fin_cases_two_one]
  have hV : I.ValidIn M := hI.validIn_of_models M
  rw [SyntacticInterpretation.validIn_def] at hV
  let inst₂ : L₂.Structure M :=
    { funMap := fun {m} f zs ↦ (hV.2.2.1 f zs fun i ↦ hmem (zs i)).choose
      RelMap := fun {m} R zs ↦ (I.relFormula R).Realize zs default }
  have hInt : @SyntacticInterpretation.Interprets L₁ L₂ I M _ M inst₂ _root_.id := by
    let _ : L₂.Structure M := inst₂
    rw [SyntacticInterpretation.interprets_iff]
    refine ⟨fun b ↦ ⟨b, hmem b, rfl⟩, fun _ _ ↦ heq_iff _ _, ?_, ?_⟩
    · intro m f zs y _ _
      have hex := hV.2.2.1 f zs fun i ↦ hmem (zs i)
      have hspec : (I.funFormula f).Realize (Sum.elim zs fun _ ↦ hex.choose) default :=
        hex.choose_spec.2
      change (I.funFormula f).Realize (Sum.elim zs fun _ ↦ y) default ↔ hex.choose = y
      refine ⟨fun hy ↦ ?_, fun hcy ↦ hcy ▸ hspec⟩
      exact (heq_iff _ _).mp
        (hV.2.2.2.1 f zs (fun i ↦ hmem (zs i)) (hmem hex.choose) (hmem y) hspec hy)
    · intro m R zs _
      rfl
  let _ : L₂.Structure M := inst₂
  have hMod : M ⊨ T₂ := by
    rw [Theory.model_iff]
    intro σ hσ
    have hsent := ((Theory.interpretsVia_iff T₁ T₂ I).mp hI).2 σ hσ
    exact (I.realize_translateSentence_iff hInt σ).mp (hsent.realize_sentence M)
  refine ⟨inst₂, hInt, hMod, fun {k} ψ xs ↦ ?_⟩
  have htr := I.realize_translateFormula_iff hInt ψ false
    (v := Empty.elim) (fun e ↦ e.elim) (xs := xs) (fun i ↦ hmem (xs i))
  simpa [Function.comp_def] using htr

/-- Semantic realization of `DirectlyInterpretsTheory T₁ T₂` on any nonempty model `M ⊨ T₁`. -/
theorem DirectlyInterpretsTheory.exists_direct_structure {L₁ : Language.{u₁, v₁}}
    {L₂ : Language.{u₂, v₂}} {T₁ : L₁.Theory} {T₂ : L₂.Theory}
    (h : DirectlyInterpretsTheory T₁ T₂) (M : Type w) [Nonempty M] [L₁.Structure M] [M ⊨ T₁] :
    ∃ (I : L₁.SyntacticInterpretation L₂) (inst₂ : L₂.Structure M),
      @SyntacticInterpretation.Interprets L₁ L₂ I M _ M inst₂ _root_.id ∧
      @Theory.Model L₂ M inst₂ T₂ ∧
      ∀ {k : ℕ} (ψ : L₂.BoundedFormula Empty k) (xs : Fin k → M),
        (I.translateFormula false ψ).Realize Empty.elim xs ↔
          @BoundedFormula.Realize L₂ M inst₂ Empty k ψ Empty.elim xs := by
  rcases h with ⟨I, hdom, heq, hI⟩
  obtain ⟨inst₂, hInt, hMod, htr⟩ := exists_direct_structure_of_interpretsVia hdom heq hI M
  exact ⟨I, inst₂, hInt, hMod, htr⟩

/-- Composing an unrelativized direct theory interpretation `DirectlyInterpretsTheory T₁ T₂` with
`DirectlyInterprets T₂ S` yields `DirectlyInterprets T₁ S`. -/
theorem DirectlyInterpretsTheory.directlyInterprets_comp {L₁ L₂ : Language.{u, v}}
    {T₁ : L₁.Theory} {T₂ : L₂.Theory} {S : Language.setTheory.Theory}
    (h₁₂ : DirectlyInterpretsTheory T₁ T₂) (h₂ : DirectlyInterprets T₂ S) :
    DirectlyInterprets T₁ S := by
  rcases h₁₂ with ⟨I, hdom, heq, hI⟩
  rcases directlyInterprets_iff.mp h₂ with ⟨k, α, φ, hM₂⟩
  rw [directlyInterprets_iff]
  refine ⟨k, I.translateFormula false α, I.translateFormula false φ, fun M ↦ ?_⟩
  obtain ⟨inst₂, _, hMod₂, htr⟩ := exists_direct_structure_of_interpretsVia hdom heq hI M
  let _ : L₂.Structure M := inst₂
  have _ : (M : Type (max u v)) ⊨ T₂ := hMod₂
  rcases hM₂ (Theory.ModelType.of T₂ (M : Type (max u v))) with ⟨⟨p, hp⟩, hall⟩
  refine ⟨⟨p, (htr α p).mpr hp⟩, fun q hq ↦ ?_⟩
  have hq' : α.Realize Empty.elim q := (htr α q).mp hq
  have hrel : (fun x y : M ↦
      (I.translateFormula false φ).Realize Empty.elim (Fin.append ![x, y] q)) =
      (fun x y : M ↦ φ.Realize Empty.elim (Fin.append ![x, y] q)) := by
    funext x y
    exact propext (htr φ (Fin.append ![x, y] q))
  rw [hrel]
  exact hall q hq'

/-- Vaughtness transfers backward along `DirectlyInterpretsTheory`. -/
theorem DirectlyInterpretsTheory.isVaughtTheory {L₁ L₂ : Language.{u, v}}
    {T₁ : L₁.Theory} {T₂ : L₂.Theory}
    (h₁₂ : DirectlyInterpretsTheory T₁ T₂) (h₂ : IsVaughtTheory T₂) :
    IsVaughtTheory T₁ :=
  isVaughtTheory_iff.mpr (h₁₂.directlyInterprets_comp (isVaughtTheory_iff.mp h₂))

/-- Non-Vaughtness transfers forward along `DirectlyInterpretsTheory`. -/
theorem DirectlyInterpretsTheory.not_isVaughtTheory {L₁ L₂ : Language.{u, v}}
    {T₁ : L₁.Theory} {T₂ : L₂.Theory}
    (h₁₂ : DirectlyInterpretsTheory T₁ T₂) (h₁ : ¬ IsVaughtTheory T₁) :
    ¬ IsVaughtTheory T₂ :=
  fun h₂ ↦ h₁ (h₁₂.isVaughtTheory h₂)

/-- Direct sequentiality transfers backward along `DirectlyInterpretsTheory`. -/
theorem DirectlyInterpretsTheory.isSequentialDirect {L₁ L₂ : Language.{u, v}}
    {T₁ : L₁.Theory} {T₂ : L₂.Theory}
    (h₁₂ : DirectlyInterpretsTheory T₁ T₂) (h₂ : IsSequentialDirect T₂) :
    IsSequentialDirect T₁ :=
  isSequentialDirect_iff.mpr (h₁₂.directlyInterprets_comp (isSequentialDirect_iff.mp h₂))

/-- Non-sequentiality transfers forward along `DirectlyInterpretsTheory`. -/
theorem DirectlyInterpretsTheory.not_isSequentialDirect {L₁ L₂ : Language.{u, v}}
    {T₁ : L₁.Theory} {T₂ : L₂.Theory}
    (h₁₂ : DirectlyInterpretsTheory T₁ T₂) (h₁ : ¬ IsSequentialDirect T₁) :
    ¬ IsSequentialDirect T₂ :=
  fun h₂ ↦ h₁ (h₁₂.isSequentialDirect h₂)

/-! ### Interpreting `FirstOrder.Arithmetic.robinsonQ` in `qTheory` and `qThetaTheory` -/

/-- Explicit `Language.arithmetic`-structure induced on any `robinsonLang`-structure `M` by
interpreting `0` as `qZero M`, `1` as `qSucc M (qZero M)`, `+` as `qAdd M`, `*` as `qMul M`, and
`x ≤ y` as `∃ z, qAdd M z x = y`. -/
@[instance_reducible]
def qArithmeticStructure (M : Type*) [robinsonLang.Structure M] :
    Language.arithmetic.Structure M where
  funMap {m} f xs :=
    match m, f with
    | 0, Sum.inl .zero => qZero M
    | 0, Sum.inl .one => qSucc M (qZero M)
    | 2, Sum.inl .add => qAdd M (xs 0) (xs 1)
    | 2, Sum.inl .mul => qMul M (xs 0) (xs 1)
    | _, Sum.inr f => f.elim
  RelMap {m} R xs :=
    match m, R with
    | _, Sum.inl r => r.elim
    | 2, Sum.inr .le => ∃ z : M, qAdd M z (xs 0) = xs 1

/-- Canonical direct syntactic interpretation of `Language.arithmetic` inside `robinsonLang`. -/
def qToArithmeticInterp : robinsonLang.SyntacticInterpretation Language.arithmetic where
  domFormula := ⊤
  eqFormula := Term.var (Sum.inl 0) =' Term.var (Sum.inl 1)
  funFormula {m} f :=
    match m, f with
    | 0, Sum.inl .zero => rZero =' Term.var (Sum.inl (Sum.inr 0))
    | 0, Sum.inl .one => rSucc rZero =' Term.var (Sum.inl (Sum.inr 0))
    | 2, Sum.inl .add =>
      rAdd (Term.var (Sum.inl (Sum.inl 0))) (Term.var (Sum.inl (Sum.inl 1))) ='
        Term.var (Sum.inl (Sum.inr 0))
    | 2, Sum.inl .mul =>
      rMul (Term.var (Sum.inl (Sum.inl 0))) (Term.var (Sum.inl (Sum.inl 1))) ='
        Term.var (Sum.inl (Sum.inr 0))
    | _, Sum.inr f => f.elim
  relFormula {m} R :=
    match m, R with
    | _, Sum.inl r => r.elim
    | 2, Sum.inr .le => (rAdd (&0) (Term.var (Sum.inl 0)) =' Term.var (Sum.inl 1)).ex

/-- Definitional unfolding of `qToArithmeticInterp`. -/
theorem qToArithmeticInterp_def :
    qToArithmeticInterp =
      { domFormula := ⊤
        eqFormula := Term.var (Sum.inl 0) =' Term.var (Sum.inl 1)
        funFormula := fun {m} f ↦
          match m, f with
          | 0, Sum.inl .zero => rZero =' Term.var (Sum.inl (Sum.inr 0))
          | 0, Sum.inl .one => rSucc rZero =' Term.var (Sum.inl (Sum.inr 0))
          | 2, Sum.inl .add =>
            rAdd (Term.var (Sum.inl (Sum.inl 0))) (Term.var (Sum.inl (Sum.inl 1))) ='
              Term.var (Sum.inl (Sum.inr 0))
          | 2, Sum.inl .mul =>
            rMul (Term.var (Sum.inl (Sum.inl 0))) (Term.var (Sum.inl (Sum.inl 1))) ='
              Term.var (Sum.inl (Sum.inr 0))
          | _, Sum.inr f => f.elim
        relFormula := fun {m} R ↦
          match m, R with
          | _, Sum.inl r => r.elim
          | 2, Sum.inr .le => (rAdd (&0) (Term.var (Sum.inl 0)) =' Term.var (Sum.inl 1)).ex } := by
  rfl

@[simp]
theorem qToArithmeticInterp_domFormula : qToArithmeticInterp.domFormula = ⊤ := by rfl

@[simp]
theorem qToArithmeticInterp_eqFormula :
    qToArithmeticInterp.eqFormula = (Term.var (Sum.inl 0) =' Term.var (Sum.inl 1)) := by rfl

/-- `qToArithmeticInterp` semantically interprets `(M, qArithmeticStructure M)` inside `M` along
`_root_.id`. -/
theorem qToArithmeticInterp_interprets (M : Type*) [robinsonLang.Structure M] :
    @SyntacticInterpretation.Interprets robinsonLang Language.arithmetic
      qToArithmeticInterp M _ M (qArithmeticStructure M) _root_.id := by
  let _ : Language.arithmetic.Structure M := qArithmeticStructure M
  rw [SyntacticInterpretation.interprets_iff]
  refine ⟨fun b ↦ ⟨b, by simp [SyntacticInterpretation.mem_domSet_iff], rfl⟩,
    fun _ _ ↦ by simp [BoundedFormula.realize_bdEqual, fin_cases_two_one], ?_, ?_⟩
  · intro m f zs y _ _
    rcases f with f | f
    · cases f with
      | zero => simp [qToArithmeticInterp, BoundedFormula.realize_bdEqual]; rfl
      | one => simp [qToArithmeticInterp, BoundedFormula.realize_bdEqual]; rfl
      | add => simp [qToArithmeticInterp, BoundedFormula.realize_bdEqual]; rfl
      | mul => simp [qToArithmeticInterp, BoundedFormula.realize_bdEqual]; rfl
    · exact f.elim
  · intro m R zs _
    rcases R with R | R
    · exact R.elim
    · cases R
      simp [qToArithmeticInterp, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
        Fin.snoc]
      rfl

/-- Every model `M ⊨ qTheory` satisfies `FirstOrder.Arithmetic.robinsonQ` when equipped with
`qArithmeticStructure M`. -/
theorem models_robinsonQ_qArithmeticStructure (M : Type*) [robinsonLang.Structure M]
    [M ⊨ qTheory] :
    @Theory.Model Language.arithmetic M (qArithmeticStructure M)
      FirstOrder.Arithmetic.robinsonQ := by
  let _ : Language.arithmetic.Structure M := qArithmeticStructure M
  let _ : Zero M := FirstOrder.Arithmetic.zeroOfStructure M
  let _ : One M := FirstOrder.Arithmetic.oneOfStructure M
  let _ : Add M := FirstOrder.Arithmetic.addOfStructure M
  let _ : Mul M := FirstOrder.Arithmetic.mulOfStructure M
  let _ : LE M := FirstOrder.Arithmetic.leOfStructure M
  let _ : FirstOrder.Arithmetic.CompatibleArithmetic M :=
    FirstOrder.Arithmetic.compatibleArithmeticOfStructure M
  have h0 : (0 : M) = qZero M := rfl
  have h1 : (1 : M) = qSucc M (qZero M) := rfl
  have hadd : ∀ a b : M, a + b = qAdd M a b := fun _ _ ↦ rfl
  have hmul : ∀ a b : M, a * b = qMul M a b := fun _ _ ↦ rfl
  have hle : ∀ a b : M, (a ≤ b) ↔ ∃ z : M, qAdd M z a = b := fun _ _ ↦ Iff.rfl
  have hadd1 : ∀ a : M, qAdd M a (qSucc M (qZero M)) = qSucc M a := fun a ↦ by
    rw [qAdd_qSucc, qAdd_qZero]
  rw [FirstOrder.Arithmetic.robinsonQ_def, Theory.model_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    Sentence.Realize, Formula.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
    BoundedFormula.realize_all, BoundedFormula.realize_not, BoundedFormula.realize_imp,
    BoundedFormula.realize_sup, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
    BoundedFormula.realize_bdEqual, Term.realize_le, FirstOrder.Arithmetic.realize_add,
    FirstOrder.Arithmetic.realize_mul, FirstOrder.Arithmetic.realize_zero,
    FirstOrder.Arithmetic.realize_one, fin_snoc_0, fin_snoc_1, fin_snoc_2,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    h0, h1, hadd, hmul, hle, hadd1]
  exact ⟨fun x ↦ qSucc_ne_qZero M x, fun _ _ ↦ qSucc_inj.mp, eq_qZero_or_exists_qSucc M,
    qAdd_qZero, qAdd_qSucc, qMul_qZero, qMul_qSucc, fun _ _ ↦ trivial⟩

/-- Purely functional `qTheory` interprets `FirstOrder.Arithmetic.robinsonQ` via
`qToArithmeticInterp`. -/
theorem qTheory_interpretsVia_robinsonQ :
    qTheory.InterpretsVia FirstOrder.Arithmetic.robinsonQ qToArithmeticInterp := by
  rw [Theory.interpretsVia_iff]
  refine ⟨fun σ hσ ↦ Theory.models_sentence_iff.mpr fun M ↦ ?_,
    fun σ hσ ↦ Theory.models_sentence_iff.mpr fun M ↦ ?_⟩
  · let _ : Language.arithmetic.Structure M := qArithmeticStructure M
    have hInt := qToArithmeticInterp_interprets M
    exact ((qToArithmeticInterp.models_validityTheory_iff M).mpr hInt.validIn).realize_of_mem σ hσ
  · let _ : Language.arithmetic.Structure M := qArithmeticStructure M
    have hInt := qToArithmeticInterp_interprets M
    have hMod := models_robinsonQ_qArithmeticStructure M
    exact (qToArithmeticInterp.realize_translateSentence_iff hInt σ).mpr
      (@Theory.realize_sentence_of_mem _ M _ FirstOrder.Arithmetic.robinsonQ hMod σ hσ)

/-- `qTheory` directly interprets `FirstOrder.Arithmetic.robinsonQ`. -/
theorem directlyInterpretsTheory_qTheory_robinsonQ :
    DirectlyInterpretsTheory qTheory FirstOrder.Arithmetic.robinsonQ :=
  ⟨qToArithmeticInterp, rfl, rfl, qTheory_interpretsVia_robinsonQ⟩

/-- `qThetaTheory` interprets `FirstOrder.Arithmetic.robinsonQ` via `qToArithmeticInterp`. -/
theorem qThetaTheory_interpretsVia_robinsonQ :
    qThetaTheory.InterpretsVia FirstOrder.Arithmetic.robinsonQ qToArithmeticInterp :=
  qTheory_interpretsVia_robinsonQ.mono_left qTheory_subset_qThetaTheory

/-- `qThetaTheory` directly interprets `FirstOrder.Arithmetic.robinsonQ`. -/
theorem directlyInterpretsTheory_qThetaTheory_robinsonQ :
    DirectlyInterpretsTheory qThetaTheory FirstOrder.Arithmetic.robinsonQ :=
  directlyInterpretsTheory_qTheory_robinsonQ.mono_left qTheory_subset_qThetaTheory

/-! ### Shifted pairing $G(x, y)$ and shortened two-sided sum-closed cut -/

/-- Shifted quadratic pairing operation $G(x, y) = \mathrm{S}(\pi(x, y)) = (x + y)^2 + x + 1$ in a
`robinsonLang`-structure `M`. -/
def qTreePair (M : Type*) [robinsonLang.Structure M] (x y : M) : M :=
  qSucc M (qPair M x y)

/-- Unapplied definitional equality for `qTreePair`. -/
theorem qTreePair_def (M : Type*) [robinsonLang.Structure M] :
    qTreePair M = fun x y ↦ qSucc M (qPair M x y) := by rfl

/-- Pointwise expansion of `qTreePair M x y`. -/
@[simp]
theorem qTreePair_apply (M : Type*) [robinsonLang.Structure M] (x y : M) :
    qTreePair M x y = qSucc M (qPair M x y) := by rfl

/-- In any model of `qTheory`, `qTreePair M x y` is never `qZero M`. -/
theorem qTreePair_ne_qZero (M : Type*) [robinsonLang.Structure M] [M ⊨ qTheory] (x y : M) :
    qTreePair M x y ≠ qZero M :=
  qSucc_ne_qZero M (qPair M x y)

/-- In any model of `qThetaTheory`, `qTreePair M` is injective in both coordinates. -/
theorem qTreePair_injective (M : Type*) [robinsonLang.Structure M] [M ⊨ qThetaTheory]
    {x y z w : M} (h : qTreePair M x y = qTreePair M z w) : x = z ∧ y = w := by
  have _ : M ⊨ qTheory := models_qTheory_of_models_qThetaTheory
  have hθ : M ⊨ thetaSentence := models_thetaSentence_of_models_qThetaTheory
  exact realize_thetaSentence.mp hθ x y z w (qSucc_inj.mp h)

/-- Syntactic term $G(t_1, t_2) = \mathrm{S}(\pi(t_1, t_2))$ in `robinsonLang`. -/
def rTreePairTerm {α : Type*} (t₁ t₂ : robinsonLang.Term α) : robinsonLang.Term α :=
  rSucc (rPairTerm t₁ t₂)

/-- Definitional unfolding of `rTreePairTerm`. -/
theorem rTreePairTerm_def {α : Type*} (t₁ t₂ : robinsonLang.Term α) :
    rTreePairTerm t₁ t₂ = rSucc (rPairTerm t₁ t₂) := by rfl

@[simp]
theorem realize_rTreePairTerm {M : Type*} [robinsonLang.Structure M] {α : Type*}
    (t₁ t₂ : robinsonLang.Term α) (val : α → M) :
    (rTreePairTerm t₁ t₂).realize val = qTreePair M (t₁.realize val) (t₂.realize val) := by
  simp [rTreePairTerm, qTreePair]

private def paBaseCutFormula : robinsonLang.BoundedFormula Empty 1 :=
  qToArithmeticInterp.paCutFormula

private def paBaseInterp : robinsonLang.SyntacticInterpretation Language.arithmetic :=
  qToArithmeticInterp.restrictCut paBaseCutFormula

private theorem qTheory_interpretsVia_paBaseInterp :
    qTheory.InterpretsVia FirstOrder.Arithmetic.paMinusTheory paBaseInterp :=
  qTheory_interpretsVia_robinsonQ.restrictCut_paCut

private theorem isDefinableCut_paBaseCutFormula :
    qToArithmeticInterp.IsDefinableCut qTheory paBaseCutFormula :=
  qToArithmeticInterp.isDefinableCut_paCut qTheory_interpretsVia_robinsonQ

private theorem cut_closure_in_qTheory {J : robinsonLang.BoundedFormula Empty 1}
    (hCut : qToArithmeticInterp.IsDefinableCut qTheory J)
    (M : Type) [Nonempty M] [robinsonLang.Structure M] [M ⊨ qTheory] :
    J.Realize Empty.elim ![qZero M] ∧
    (∀ x : M, J.Realize Empty.elim ![x] → J.Realize Empty.elim ![qSucc M x]) ∧
    (∀ x y : M, J.Realize Empty.elim ![x] → J.Realize Empty.elim ![y] →
      J.Realize Empty.elim ![qAdd M x y]) ∧
    (∀ x y : M, J.Realize Empty.elim ![x] → J.Realize Empty.elim ![y] →
      J.Realize Empty.elim ![qMul M x y]) ∧
    (∀ x y z : M, J.Realize Empty.elim ![x] → qAdd M z y = x →
      J.Realize Empty.elim ![y]) := by
  let _ : Language.arithmetic.Structure M := qArithmeticStructure M
  have hInt := qToArithmeticInterp_interprets M
  rw [SyntacticInterpretation.isDefinableCut_iff] at hCut
  rcases hCut with ⟨_, _, h0, hsucc, hadd, hmul, hdown⟩
  have hdom : ∀ a : M, a ∈ qToArithmeticInterp.domSet M := fun _ ↦ by
    simp [SyntacticInterpretation.mem_domSet_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨z0, _, hz0, hJz0⟩ :=
      (qToArithmeticInterp.realize_atNumeral_iff hInt J 0).mp (h0.realize_sentence M)
    have hz0' : z0 = qZero M := by
      rw [FirstOrder.Arithmetic.evalNumeral_zero] at hz0
      exact hz0
    exact hz0' ▸ hJz0
  · intro x hx
    have hs := (SyntacticInterpretation.realize_cutClosedSuccSentence_iff hInt J).mp
      (hsucc.realize_sentence M)
    exact hs x (qSucc M x) (hdom x) (hdom _) hx (by
      change qSucc M x = qAdd M x (qSucc M (qZero M))
      rw [qAdd_qSucc, qAdd_qZero])
  · intro x y hx hy
    have ha := (SyntacticInterpretation.realize_cutClosedAddSentence_iff hInt J).mp
      (hadd.realize_sentence M)
    exact ha x y (qAdd M x y) (hdom x) (hdom y) (hdom _) hx hy rfl
  · intro x y hx hy
    have hm := (SyntacticInterpretation.realize_cutClosedMulSentence_iff hInt J).mp
      (hmul.realize_sentence M)
    exact hm x y (qMul M x y) (hdom x) (hdom y) (hdom _) hx hy rfl
  · intro x y z hx hzx
    have hd := (SyntacticInterpretation.realize_cutDownwardClosedSentence_iff hInt J).mp
      (hdown.realize_sentence M)
    exact hd x y (hdom x) (hdom y) hx ⟨z, hzx⟩

private theorem paBaseCut_models_paMinusTheory (M : Type) [Nonempty M]
    [robinsonLang.Structure M] [M ⊨ qTheory] :
    ∃ (instS : Language.arithmetic.Structure {x : M // paBaseCutFormula.Realize Empty.elim ![x]})
      (πS : M → {x : M // paBaseCutFormula.Realize Empty.elim ![x]}),
      @SyntacticInterpretation.Interprets robinsonLang Language.arithmetic
        paBaseInterp M _ _ instS πS ∧
      @Theory.Model Language.arithmetic {x : M // paBaseCutFormula.Realize Empty.elim ![x]}
        instS FirstOrder.Arithmetic.paMinusTheory ∧
      (∀ x : M, paBaseCutFormula.Realize Empty.elim ![x] → (πS x).1 = x) ∧
      (@Structure.funMap Language.arithmetic _ instS 0
        FirstOrder.Arithmetic.zeroFunc ![]).1 = qZero M ∧
      (@Structure.funMap Language.arithmetic _ instS 0
        FirstOrder.Arithmetic.oneFunc ![]).1 = qSucc M (qZero M) ∧
      (∀ a b : {x : M // paBaseCutFormula.Realize Empty.elim ![x]},
        (@Structure.funMap Language.arithmetic _ instS 2
          FirstOrder.Arithmetic.addFunc ![a, b]).1 = qAdd M a.1 b.1 ∧
        (@Structure.funMap Language.arithmetic _ instS 2
          FirstOrder.Arithmetic.mulFunc ![a, b]).1 = qMul M a.1 b.1) := by
  classical
  rcases cut_closure_in_qTheory isDefinableCut_paBaseCutFormula M with
    ⟨h0, hsucc, hadd, hmul, _⟩
  have h1 : paBaseCutFormula.Realize Empty.elim ![qSucc M (qZero M)] := hsucc (qZero M) h0
  let S := {x : M // paBaseCutFormula.Realize Empty.elim ![x]}
  let instS : Language.arithmetic.Structure S :=
    { funMap := fun {m} f xs ↦
        match m, f with
        | 0, Sum.inl .zero => ⟨qZero M, h0⟩
        | 0, Sum.inl .one => ⟨qSucc M (qZero M), h1⟩
        | 2, Sum.inl .add => ⟨qAdd M (xs 0).1 (xs 1).1, hadd _ _ (xs 0).2 (xs 1).2⟩
        | 2, Sum.inl .mul => ⟨qMul M (xs 0).1 (xs 1).1, hmul _ _ (xs 0).2 (xs 1).2⟩
        | _, Sum.inr f => f.elim
      RelMap := fun {m} R xs ↦
        match m, R with
        | _, Sum.inl r => r.elim
        | 2, Sum.inr .le => ∃ z : M, qAdd M z (xs 0).1 = (xs 1).1 }
  let πS : M → S := fun x ↦
    if hx : paBaseCutFormula.Realize Empty.elim ![x] then ⟨x, hx⟩ else ⟨qZero M, h0⟩
  have hπS : ∀ x : M, paBaseCutFormula.Realize Empty.elim ![x] → (πS x).1 = x :=
    fun x hx ↦ by simp [πS, hx]
  have hdom : ∀ x : M, x ∈ paBaseInterp.domSet M ↔
      paBaseCutFormula.Realize Empty.elim ![x] := fun x ↦ by
    rw [paBaseInterp, qToArithmeticInterp.mem_domSet_restrictCut_iff]
    simp [SyntacticInterpretation.mem_domSet_iff]
  have hInt : @SyntacticInterpretation.Interprets robinsonLang Language.arithmetic
      paBaseInterp M _ S instS πS := by
    let _ : Language.arithmetic.Structure S := instS
    rw [SyntacticInterpretation.interprets_iff]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, (hdom x).mpr hx, Subtype.ext (hπS x hx)⟩, ?_, ?_, ?_⟩
    · intro a₁ a₂ ha₁ ha₂
      rw [paBaseInterp, SyntacticInterpretation.restrictCut_eqFormula,
        qToArithmeticInterp_eqFormula, Subtype.ext_iff,
        hπS a₁ ((hdom a₁).mp ha₁), hπS a₂ ((hdom a₂).mp ha₂)]
      simp [BoundedFormula.realize_bdEqual, fin_cases_two_one]
    · intro m f zs y hzs hy
      rw [paBaseInterp, SyntacticInterpretation.restrictCut_funFormula, Subtype.ext_iff,
        hπS y ((hdom y).mp hy)]
      rcases f with f | f
      · cases f with
        | zero => simp [qToArithmeticInterp, BoundedFormula.realize_bdEqual]; rfl
        | one => simp [qToArithmeticInterp, BoundedFormula.realize_bdEqual]; rfl
        | add =>
          simp only [qToArithmeticInterp, BoundedFormula.realize_bdEqual, Term.realize_var,
            realize_rAdd, Sum.elim_inl]
          change qAdd M (zs 0) (zs 1) = y ↔ qAdd M (πS (zs 0)).1 (πS (zs 1)).1 = y
          rw [hπS (zs 0) ((hdom _).mp (hzs 0)), hπS (zs 1) ((hdom _).mp (hzs 1))]
        | mul =>
          simp only [qToArithmeticInterp, BoundedFormula.realize_bdEqual, Term.realize_var,
            realize_rMul, Sum.elim_inl]
          change qMul M (zs 0) (zs 1) = y ↔ qMul M (πS (zs 0)).1 (πS (zs 1)).1 = y
          rw [hπS (zs 0) ((hdom _).mp (hzs 0)), hπS (zs 1) ((hdom _).mp (hzs 1))]
      · exact f.elim
    · intro m R zs hzs
      rw [paBaseInterp, SyntacticInterpretation.restrictCut_relFormula]
      rcases R with R | R
      · exact R.elim
      · cases R
        simp only [qToArithmeticInterp, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
          Function.comp_apply, Term.realize_var, realize_rAdd, Sum.elim_inl, Sum.elim_inr]
        change (∃ z : M, qAdd M z (zs 0) = zs 1) ↔
          ∃ z : M, qAdd M z (πS (zs 0)).1 = (πS (zs 1)).1
        rw [hπS (zs 0) ((hdom _).mp (hzs 0)), hπS (zs 1) ((hdom _).mp (hzs 1))]
  have hMod : @Theory.Model Language.arithmetic S instS FirstOrder.Arithmetic.paMinusTheory := by
    let _ : Language.arithmetic.Structure S := instS
    rw [Theory.model_iff]
    intro σ hσ
    exact (paBaseInterp.realize_translateSentence_iff hInt σ).mp
      ((qTheory_interpretsVia_paBaseInterp.2 σ hσ).realize_sentence M)
  exact ⟨instS, πS, hInt, hMod, hπS, rfl, rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩

private def sumClosedPreFormula : robinsonLang.BoundedFormula Empty 1 :=
  paBaseCutFormula ⊓
    (((rAdd (&1) (&2) =' &0).imp
      (paBaseCutFormula.substBound ![&1] ⊓ paBaseCutFormula.substBound ![&2])).all).all

private theorem realize_sumClosedPreFormula_iff {M : Type*} [robinsonLang.Structure M] (x : M) :
    sumClosedPreFormula.Realize Empty.elim ![x] ↔
      paBaseCutFormula.Realize Empty.elim ![x] ∧
        ∀ a b : M, qAdd M a b = x →
          paBaseCutFormula.Realize Empty.elim ![a] ∧
            paBaseCutFormula.Realize Empty.elim ![b] := by
  simp only [sumClosedPreFormula, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, realize_rAdd,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, realize_subst1, fin_snoc_1, fin_snoc_2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]

private theorem exists_qTreeCutFormula :
    ∃ J : robinsonLang.BoundedFormula Empty 1,
      paBaseInterp.IsDefinableCut qTheory J ∧
      qTheory ⊨ᵇ ∀' (J ⟹ sumClosedPreFormula) := by
  refine SyntacticInterpretation.exists_isDefinableCut_of_inductive
    qTheory_interpretsVia_paBaseInterp ?_ ?_ ?_
  · rw [SyntacticInterpretation.isExtensional_iff]
    refine Theory.models_sentence_iff.mpr fun M ↦ ?_
    rw [SyntacticInterpretation.realize_extensionalitySentence_iff]
    intro x y _ _ hxy
    have heq : x = y := by
      simpa [paBaseInterp, BoundedFormula.realize_bdEqual, fin_cases_two_one] using hxy
    rw [heq]
  · refine Theory.models_sentence_iff.mpr fun M ↦ ?_
    obtain ⟨instS, πS, hInt, _, hπS, h0_op, _, _⟩ := paBaseCut_models_paMinusTheory M
    let _ : Language.arithmetic.Structure {x : M // paBaseCutFormula.Realize Empty.elim ![x]} :=
      instS
    rcases cut_closure_in_qTheory isDefinableCut_paBaseCutFormula M with ⟨h0, _, _, _, _⟩
    rw [paBaseInterp.realize_atNumeral_iff hInt sumClosedPreFormula 0]
    refine ⟨qZero M, ?_, ?_, ?_⟩
    · rw [paBaseInterp, qToArithmeticInterp.mem_domSet_restrictCut_iff]
      exact ⟨by simp [SyntacticInterpretation.mem_domSet_iff], h0⟩
    · apply Subtype.ext
      rw [hπS (qZero M) h0, FirstOrder.Arithmetic.evalNumeral_zero, h0_op]
    · rw [realize_sumClosedPreFormula_iff]
      refine ⟨h0, fun a b hab ↦ ?_⟩
      rcases eq_qZero_or_exists_qSucc M b with rfl | ⟨b', rfl⟩
      · rw [qAdd_qZero] at hab
        subst hab
        exact ⟨h0, h0⟩
      · rw [qAdd_qSucc] at hab
        exact absurd hab (qSucc_ne_qZero M _)
  · refine Theory.models_sentence_iff.mpr fun M ↦ ?_
    obtain ⟨instS, πS, hInt, _, hπS, _, h1_op, hbin_op⟩ := paBaseCut_models_paMinusTheory M
    let _ : Language.arithmetic.Structure {x : M // paBaseCutFormula.Realize Empty.elim ![x]} :=
      instS
    rcases cut_closure_in_qTheory isDefinableCut_paBaseCutFormula M with ⟨h0, hsucc, _, _, _⟩
    rw [SyntacticInterpretation.realize_cutClosedSuccSentence_iff hInt sumClosedPreFormula]
    intro x y hx hy hΦx hy_eq
    have hxJ : paBaseCutFormula.Realize Empty.elim ![x] :=
      ((qToArithmeticInterp.mem_domSet_restrictCut_iff paBaseCutFormula M x).mp hx).2
    have hyJ : paBaseCutFormula.Realize Empty.elim ![y] :=
      ((qToArithmeticInterp.mem_domSet_restrictCut_iff paBaseCutFormula M y).mp hy).2
    have hy_succ : y = qSucc M x := by
      have hval := congrArg Subtype.val hy_eq
      rw [hπS y hyJ, (hbin_op (πS x) _).1, h1_op, hπS x hxJ, qAdd_qSucc, qAdd_qZero] at hval
      exact hval
    subst hy_succ
    rcases (realize_sumClosedPreFormula_iff x).mp hΦx with ⟨_, hsum⟩
    rw [realize_sumClosedPreFormula_iff]
    refine ⟨hyJ, fun a b hab ↦ ?_⟩
    rcases eq_qZero_or_exists_qSucc M b with rfl | ⟨b', rfl⟩
    · rw [qAdd_qZero] at hab
      subst hab
      exact ⟨hyJ, h0⟩
    · rw [qAdd_qSucc, qSucc_inj] at hab
      rcases hsum a b' hab with ⟨ha, hb'⟩
      exact ⟨ha, hsucc b' hb'⟩

/-- Solovay-shortened unary `robinsonLang` cut formula $J_1$ defining an initial segment contained
in the $\mathsf{PA}^-$ cut and closed downward under both left and right summands of `qAdd`. -/
noncomputable def qTreeCutFormula : robinsonLang.BoundedFormula Empty 1 :=
  Classical.choose exists_qTreeCutFormula

private theorem qTreeCutFormula_spec :
    paBaseInterp.IsDefinableCut qTheory qTreeCutFormula ∧
    qTheory ⊨ᵇ ∀' (qTreeCutFormula ⟹ sumClosedPreFormula) :=
  Classical.choose_spec exists_qTreeCutFormula

private theorem isDefinableCut_qTreeCutFormula :
    qToArithmeticInterp.IsDefinableCut qTheory qTreeCutFormula :=
  SyntacticInterpretation.IsDefinableCut.of_restrictCut
    qTheory_interpretsVia_robinsonQ isDefinableCut_paBaseCutFormula
    qTheory_interpretsVia_paBaseInterp.1 qTreeCutFormula_spec.1

private theorem qTreeCut_implies_sumClosed {M : Type} [Nonempty M]
    [robinsonLang.Structure M] [M ⊨ qTheory] {x : M}
    (hx : qTreeCutFormula.Realize Empty.elim ![x]) :
    sumClosedPreFormula.Realize Empty.elim ![x] := by
  have hm := qTreeCutFormula_spec.2.realize_sentence M
  simp only [Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → M) Empty.elim, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, fin_snoc_0] at hm
  exact hm x hx

/-- Two-sided `qAdd` downward and upward closure of `qTreeCutFormula` in any nonempty model of
`qTheory`: `qAdd M a b` belongs to `qTreeCutFormula` if and only if both `a` and `b` belong to
`qTreeCutFormula`. -/
theorem realize_qTreeCutFormula_qAdd_iff (M : Type) [Nonempty M] [robinsonLang.Structure M]
    [M ⊨ qTheory] (a b : M) :
    qTreeCutFormula.Realize Empty.elim ![qAdd M a b] ↔
      qTreeCutFormula.Realize Empty.elim ![a] ∧ qTreeCutFormula.Realize Empty.elim ![b] := by
  rcases cut_closure_in_qTheory isDefinableCut_qTreeCutFormula M with
    ⟨_, _, hadd₁, _, hdown₁⟩
  refine ⟨fun hab ↦ ?_, fun ⟨ha, hb⟩ ↦ hadd₁ a b ha hb⟩
  have hb : qTreeCutFormula.Realize Empty.elim ![b] := hdown₁ (qAdd M a b) b a hab rfl
  rcases ((realize_sumClosedPreFormula_iff (qAdd M a b)).mp
    (qTreeCut_implies_sumClosed hab)).2 a b rfl with ⟨ha₀, hb₀⟩
  obtain ⟨inst₀, _, _, hMod₀, _, _, _, hbin₀⟩ := paBaseCut_models_paMinusTheory M
  let S₀ := {x : M // paBaseCutFormula.Realize Empty.elim ![x]}
  let _ : Language.arithmetic.Structure S₀ := inst₀
  have _ : S₀ ⊨ FirstOrder.Arithmetic.paMinusTheory := hMod₀
  let _ : CommSemiring S₀ := FirstOrder.Arithmetic.commSemiringOfPaMinus S₀
  have hcomm : qAdd M a b = qAdd M b a := by
    have hEq := congrArg Subtype.val (add_comm (⟨a, ha₀⟩ : S₀) ⟨b, hb₀⟩)
    exact ((hbin₀ ⟨a, ha₀⟩ ⟨b, hb₀⟩).1.symm.trans hEq).trans (hbin₀ ⟨b, hb₀⟩ ⟨a, ha₀⟩).1
  exact ⟨hdown₁ (qAdd M a b) a b hab hcomm.symm, hb⟩

/-- In any nonempty model of `qTheory`, `qSucc M x` belongs to `qTreeCutFormula` if and only if `x`
belongs to `qTreeCutFormula`. -/
theorem realize_qTreeCutFormula_qSucc_iff (M : Type) [Nonempty M] [robinsonLang.Structure M]
    [M ⊨ qTheory] (x : M) :
    qTreeCutFormula.Realize Empty.elim ![qSucc M x] ↔
      qTreeCutFormula.Realize Empty.elim ![x] := by
  have hsucc_eq : qSucc M x = qAdd M x (qSucc M (qZero M)) := by
    rw [qAdd_qSucc, qAdd_qZero]
  rcases cut_closure_in_qTheory isDefinableCut_qTreeCutFormula M with ⟨h0, hsucc, _, _, _⟩
  rw [hsucc_eq, realize_qTreeCutFormula_qAdd_iff]
  exact and_iff_left (hsucc (qZero M) h0)

/-- Exact cut characterization of `qTreePair M y z`: in any nonempty model of `qTheory`,
`G(y, z)` belongs to `qTreeCutFormula` if and only if both `y` and `z` belong to
`qTreeCutFormula`. -/
theorem realize_qTreeCutFormula_qTreePair_iff (M : Type) [Nonempty M] [robinsonLang.Structure M]
    [M ⊨ qTheory] (y z : M) :
    qTreeCutFormula.Realize Empty.elim ![qTreePair M y z] ↔
      qTreeCutFormula.Realize Empty.elim ![y] ∧ qTreeCutFormula.Realize Empty.elim ![z] := by
  rcases cut_closure_in_qTheory isDefinableCut_qTreeCutFormula M with ⟨h0, _, _, hmul, _⟩
  rw [qTreePair_apply, realize_qTreeCutFormula_qSucc_iff, qPair_apply,
    realize_qTreeCutFormula_qAdd_iff]
  refine ⟨fun ⟨hsq, hy⟩ ↦ ⟨hy, ?_⟩, fun ⟨hy, hz⟩ ↦ ?_⟩
  · set s := qAdd M y z
    have hs : qTreeCutFormula.Realize Empty.elim ![s] := by
      rcases eq_qZero_or_exists_qSucc M s with h0s | ⟨u, hu⟩
      · exact h0s ▸ h0
      · rw [hu] at hsq ⊢
        rw [qMul_qSucc] at hsq
        exact ((realize_qTreeCutFormula_qAdd_iff M _ _).mp hsq).2
    exact ((realize_qTreeCutFormula_qAdd_iff M y z).mp hs).2
  · have hs : qTreeCutFormula.Realize Empty.elim ![qAdd M y z] :=
      (realize_qTreeCutFormula_qAdd_iff M y z).mpr ⟨hy, hz⟩
    exact ⟨hmul _ _ hs hs, hy⟩

/-! ### Sequence-coded subtree relation inside $\mathsf{PA}^-$ and interpretation of `treeTheory` -/

private noncomputable def treePathArithFormula : Language.arithmetic.BoundedFormula Empty 2 :=
  let gLeft : Language.arithmetic.Term (Empty ⊕ Fin 7) := (&6 + &5) * (&6 + &5) + &6 + 1
  let gRight : Language.arithmetic.Term (Empty ⊕ Fin 7) := (&5 + &6) * (&5 + &6) + &5 + 1
  ∃' ∃' (FirstOrder.Arithmetic.paSeqCutFormula.substBound ![&3] ⊓
    FirstOrder.Arithmetic.paMinusBetaFormula.substBound ![&0, 0, &2] ⊓
    FirstOrder.Arithmetic.paMinusBetaFormula.substBound ![&1, &3, &2] ⊓
    ∀' (Term.lt (L := Language.arithmetic) (&4) (&3) ⟹
      ∃' ∃' (FirstOrder.Arithmetic.paMinusBetaFormula.substBound ![&5, &4, &2] ⊓
        (FirstOrder.Arithmetic.paMinusBetaFormula.substBound ![gLeft, &4 + 1, &2] ⊔
          FirstOrder.Arithmetic.paMinusBetaFormula.substBound ![gRight, &4 + 1, &2]))))

private theorem vec7_five {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ a₆ : α) :
    ![a₀, a₁, a₂, a₃, a₄, a₅, a₆] 5 = a₅ := rfl

private theorem vec7_six {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ a₆ : α) :
    ![a₀, a₁, a₂, a₃, a₄, a₅, a₆] 6 = a₆ := rfl

private theorem realize_treePathArithFormula_iff {S : Type} [CommSemiring S] [LinearOrder S]
    [FirstOrder.Arithmetic.CompatibleArithmetic S] (u v : S) :
    treePathArithFormula.Realize Empty.elim ![u, v] ↔
      ∃ w ℓ : S,
        FirstOrder.Arithmetic.paSeqCutFormula.Realize Empty.elim ![ℓ] ∧
        FirstOrder.Arithmetic.paMinusBetaFormula.Realize Empty.elim ![u, 0, w] ∧
        FirstOrder.Arithmetic.paMinusBetaFormula.Realize Empty.elim ![v, ℓ, w] ∧
        ∀ j : S, j < ℓ →
          ∃ y g : S,
            FirstOrder.Arithmetic.paMinusBetaFormula.Realize Empty.elim ![y, j, w] ∧
            (FirstOrder.Arithmetic.paMinusBetaFormula.Realize Empty.elim
                ![(g + y) * (g + y) + g + 1, j + 1, w] ∨
              FirstOrder.Arithmetic.paMinusBetaFormula.Realize Empty.elim
                ![(y + g) * (y + g) + y + 1, j + 1, w]) := by
  simp only [treePathArithFormula, BoundedFormula.realize_ex, BoundedFormula.realize_all,
    BoundedFormula.realize_inf, BoundedFormula.realize_sup, BoundedFormula.realize_imp,
    Term.realize_lt, FirstOrder.Arithmetic.realize_add, FirstOrder.Arithmetic.realize_mul,
    FirstOrder.Arithmetic.realize_zero, FirstOrder.Arithmetic.realize_one, realize_subst1,
    realize_subst3, fin_snoc_2, fin_snoc_3, fin_snoc_4, fin_snoc_5, fin_snoc_6,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    vec7_five, vec7_six, Matrix.head_cons, Matrix.tail_cons, and_assoc]

private theorem paSeqCutFormula_properties {S : Type} [CommSemiring S] [LinearOrder S]
    [IsStrictOrderedRing S]
    [FirstOrder.Arithmetic.CompatibleArithmetic S] [S ⊨ FirstOrder.Arithmetic.paMinusTheory] :
    FirstOrder.Arithmetic.paSeqCutFormula.Realize Empty.elim ![(0 : S)] ∧
    (∀ x : S, FirstOrder.Arithmetic.paSeqCutFormula.Realize Empty.elim ![x] →
      FirstOrder.Arithmetic.paSeqCutFormula.Realize Empty.elim ![x + 1]) ∧
    (∀ x y : S, FirstOrder.Arithmetic.paSeqCutFormula.Realize Empty.elim ![x] → y ≤ x →
      FirstOrder.Arithmetic.paSeqCutFormula.Realize Empty.elim ![y]) ∧
    (∀ w x k : S, FirstOrder.Arithmetic.paSeqCutFormula.Realize Empty.elim ![k] →
      ∃ w' : S, ∀ i : S, FirstOrder.Arithmetic.paSeqCutFormula.Realize Empty.elim ![i] →
        i ≤ k → ∀ y : S,
          FirstOrder.Arithmetic.paMinusBetaFormula.Realize Empty.elim ![y, i, w'] ↔
            (i < k ∧ FirstOrder.Arithmetic.paMinusBetaFormula.Realize Empty.elim ![y, i, w]) ∨
            (i = k ∧ y = x)) := by
  have hId := SyntacticInterpretation.interprets_id (L := Language.arithmetic) S
  have hCut := FirstOrder.Arithmetic.isDefinableCut_paSeqCutFormula
  rw [SyntacticInterpretation.isDefinableCut_iff] at hCut
  rcases hCut with ⟨_, _, h0s, hsuccs, _, _, hdowns⟩
  have h0 : FirstOrder.Arithmetic.paSeqCutFormula.Realize Empty.elim ![(0 : S)] := by
    obtain ⟨z0, _, hz0, hJz0⟩ :=
      ((SyntacticInterpretation.id Language.arithmetic).realize_atNumeral_iff hId
        FirstOrder.Arithmetic.paSeqCutFormula 0).mp (h0s.realize_sentence S)
    have h0eq : z0 = 0 := by simpa [FirstOrder.Arithmetic.evalNumeral_eq_natCast] using hz0
    exact h0eq ▸ hJz0
  have hsucc : ∀ x : S, FirstOrder.Arithmetic.paSeqCutFormula.Realize Empty.elim ![x] →
      FirstOrder.Arithmetic.paSeqCutFormula.Realize Empty.elim ![x + 1] := fun x hx ↦
    (SyntacticInterpretation.realize_cutClosedSuccSentence_iff hId
      FirstOrder.Arithmetic.paSeqCutFormula).mp
      (hsuccs.realize_sentence S) x (x + 1) (by simp) (by simp) hx
      (by simp [FirstOrder.Arithmetic.funMap_add, FirstOrder.Arithmetic.funMap_one])
  have hdown : ∀ x y : S, FirstOrder.Arithmetic.paSeqCutFormula.Realize Empty.elim ![x] →
      y ≤ x → FirstOrder.Arithmetic.paSeqCutFormula.Realize Empty.elim ![y] := fun x y hx hle ↦
    (SyntacticInterpretation.realize_cutDownwardClosedSentence_iff hId
      FirstOrder.Arithmetic.paSeqCutFormula).mp
      (hdowns.realize_sentence S) x y (by simp) (by simp) hx
      ((FirstOrder.Arithmetic.relMap_le ![y, x]).mpr hle)
  refine ⟨h0, hsucc, hdown, fun w x k hk ↦ ?_⟩
  have hSeq := FirstOrder.Arithmetic.paMinusTheory_isSequentialVia
  let hV := hSeq.1.validIn_of_models S
  let _ : Language.arithmetic.Structure
      (FirstOrder.Arithmetic.paSeqInterp.InterpretedQuotient S hV.equivalence) :=
    hV.quotientStructure
  have hIntSeq := hV.interprets_quotient
  have hdomSeq : ∀ a : S, a ∈ FirstOrder.Arithmetic.paSeqInterp.domSet S ↔
      FirstOrder.Arithmetic.paSeqCutFormula.Realize Empty.elim ![a] := fun a ↦ by
    rw [FirstOrder.Arithmetic.paSeqInterp_def,
      SyntacticInterpretation.mem_domSet_restrictCut_iff]
    simp
  have hleSeq : ∀ {a b : S}, a ∈ FirstOrder.Arithmetic.paSeqInterp.domSet S →
      b ∈ FirstOrder.Arithmetic.paSeqInterp.domSet S →
      (Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![hV.proj a, hV.proj b] ↔
        a ≤ b) := fun {a b} ha hb ↦ by
    have hcomp : ![hV.proj a, hV.proj b] = hV.proj ∘ ![a, b] := by
      ext j; fin_cases j <;> rfl
    rw [hcomp, ← hIntSeq.relFormula_iff leSymb ![a, b] (fun j ↦ by fin_cases j <;> assumption),
      FirstOrder.Arithmetic.paSeqInterp_def, SyntacticInterpretation.restrictCut_relFormula,
      SyntacticInterpretation.id_relFormula]
    have hvec : (fun i : Fin 2 ↦ ![a, b] i) = ![a, b] := by ext j; fin_cases j <;> rfl
    simp [Relations.boundedFormula, BoundedFormula.Realize, hvec]
  have heqSeq : ∀ {a b : S}, a ∈ FirstOrder.Arithmetic.paSeqInterp.domSet S →
      b ∈ FirstOrder.Arithmetic.paSeqInterp.domSet S →
      (hV.proj a = hV.proj b ↔ a = b) := fun {a b} ha hb ↦ by
    rw [← hIntSeq.eqFormula_iff ha hb, FirstOrder.Arithmetic.paSeqInterp_def,
      SyntacticInterpretation.restrictCut_eqFormula, SyntacticInterpretation.id_eqFormula]
    simp [BoundedFormula.realize_bdEqual, fin_cases_two_one]
  have hpud := (realize_pudlakSeqExtensionSentence_iff hIntSeq).mp (hSeq.2.realize_sentence S)
  obtain ⟨w', hw'⟩ := hpud w x k
  refine ⟨w', fun i hi hik y ↦ ?_⟩
  have hk_dom := (hdomSeq k).mpr hk
  have hi_dom := (hdomSeq i).mpr hi
  rw [hw' i y hk_dom hi_dom ((hleSeq hi_dom hk_dom).mpr hik),
    hleSeq hi_dom hk_dom, hleSeq hk_dom hi_dom, heqSeq hi_dom hk_dom, ← lt_iff_le_not_ge]

private theorem treePathArithFormula_refl {S : Type} [CommSemiring S] [LinearOrder S]
    [IsStrictOrderedRing S] [CanonicallyOrderedAdd S]
    [FirstOrder.Arithmetic.CompatibleArithmetic S] [S ⊨ FirstOrder.Arithmetic.paMinusTheory]
    (a : S) : treePathArithFormula.Realize Empty.elim ![a, a] := by
  rcases paSeqCutFormula_properties (S := S) with ⟨h0, _, _, _⟩
  rw [realize_treePathArithFormula_iff]
  have hlt : a < 1 + ((0 : S) + 1) * (a + 1) := by
    rw [zero_add, one_mul]
    have h1 : a < a + 1 := lt_add_of_pos_right a zero_lt_one
    exact h1.trans_le le_add_self
  have hq : a = 0 * (1 + ((0 : S) + 1) * (a + 1)) + a := by simp
  have hβ : FirstOrder.Arithmetic.paMinusBetaFormula.Realize Empty.elim
      ![a, 0, (a + (a + 1)) * (a + (a + 1)) + a] :=
    (FirstOrder.Arithmetic.realize_paMinusBetaFormula_polyPair hlt hq a).mpr rfl
  exact ⟨(a + (a + 1)) * (a + (a + 1)) + a, 0, h0, hβ, hβ,
    fun j hj ↦ absurd hj (not_lt_of_ge zero_le)⟩

private theorem treePathArithFormula_zero_iff {S : Type} [CommSemiring S] [LinearOrder S]
    [IsStrictOrderedRing S] [CanonicallyOrderedAdd S] [SuccAddOrder S]
    [FirstOrder.Arithmetic.CompatibleArithmetic S] [S ⊨ FirstOrder.Arithmetic.paMinusTheory]
    (a : S) : treePathArithFormula.Realize Empty.elim ![a, 0] ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun ha ↦ ha ▸ treePathArithFormula_refl (0 : S)⟩
  rw [realize_treePathArithFormula_iff] at h
  rcases h with ⟨w, ℓ, _, h0w, hℓw, hstep⟩
  rcases eq_or_ne ℓ 0 with rfl | hne
  · exact FirstOrder.Arithmetic.paMinusBetaFormula_unique h0w hℓw
  · have hpos : (0 : S) < ℓ := lt_of_le_of_ne zero_le hne.symm
    have h1le : (1 : S) ≤ ℓ := by simpa only [zero_add] using Order.add_one_le_iff.mpr hpos
    obtain ⟨j, hj_eq⟩ := exists_add_of_le h1le
    have hℓ_eq : ℓ = j + 1 := hj_eq.trans (add_comm 1 j)
    have hj_lt : j < ℓ := by rw [hℓ_eq]; exact lt_add_of_pos_right j zero_lt_one
    obtain ⟨y, g, _, hgy | hyg⟩ := hstep j hj_lt
    · rw [← hℓ_eq] at hgy
      have heq := FirstOrder.Arithmetic.paMinusBetaFormula_unique hgy hℓw
      exact absurd heq (add_pos_of_nonneg_of_pos zero_le zero_lt_one).ne'
    · rw [← hℓ_eq] at hyg
      have heq := FirstOrder.Arithmetic.paMinusBetaFormula_unique hyg hℓw
      exact absurd heq (add_pos_of_nonneg_of_pos zero_le zero_lt_one).ne'

private theorem treePathArithFormula_pair_iff {S : Type} [CommSemiring S] [LinearOrder S]
    [IsStrictOrderedRing S] [CanonicallyOrderedAdd S] [SuccAddOrder S]
    [FirstOrder.Arithmetic.CompatibleArithmetic S] [S ⊨ FirstOrder.Arithmetic.paMinusTheory]
    (hinj : ∀ x₁ y₁ x₂ y₂ : S,
      (x₁ + y₁) * (x₁ + y₁) + x₁ + 1 = (x₂ + y₂) * (x₂ + y₂) + x₂ + 1 → x₁ = x₂ ∧ y₁ = y₂)
    (a b c : S) :
    treePathArithFormula.Realize Empty.elim ![a, (b + c) * (b + c) + b + 1] ↔
      (a = (b + c) * (b + c) + b + 1 ∨
        treePathArithFormula.Realize Empty.elim ![a, b] ∨
        treePathArithFormula.Realize Empty.elim ![a, c]) := by
  rcases paSeqCutFormula_properties (S := S) with ⟨h0, hsucc, hdown, hextend⟩
  set p : S := (b + c) * (b + c) + b + 1
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [realize_treePathArithFormula_iff] at h
    rcases h with ⟨w, ℓ, hℓ, h0w, hℓw, hstep⟩
    rcases eq_or_ne ℓ 0 with rfl | hne
    · exact Or.inl (FirstOrder.Arithmetic.paMinusBetaFormula_unique h0w hℓw)
    · have hpos : (0 : S) < ℓ := lt_of_le_of_ne zero_le hne.symm
      have h1le : (1 : S) ≤ ℓ := by simpa only [zero_add] using Order.add_one_le_iff.mpr hpos
      obtain ⟨j, hj_eq⟩ := exists_add_of_le h1le
      have hℓ_eq : ℓ = j + 1 := hj_eq.trans (add_comm 1 j)
      have hj_lt : j < ℓ := by rw [hℓ_eq]; exact lt_add_of_pos_right j zero_lt_one
      have hj_cut : FirstOrder.Arithmetic.paSeqCutFormula.Realize Empty.elim ![j] :=
        hdown ℓ j hℓ hj_lt.le
      obtain ⟨y, g, hyj, hgy | hyg⟩ := hstep j hj_lt
      · rw [← hℓ_eq] at hgy
        have heq := FirstOrder.Arithmetic.paMinusBetaFormula_unique hgy hℓw
        rcases hinj g y b c heq with ⟨_, hyc⟩
        rw [hyc] at hyj
        exact Or.inr (Or.inr ((realize_treePathArithFormula_iff a c).mpr
          ⟨w, j, hj_cut, h0w, hyj, fun i hi ↦ hstep i (hi.trans hj_lt)⟩))
      · rw [← hℓ_eq] at hyg
        have heq := FirstOrder.Arithmetic.paMinusBetaFormula_unique hyg hℓw
        rcases hinj y g b c heq with ⟨hyb, _⟩
        rw [hyb] at hyj
        exact Or.inr (Or.inl ((realize_treePathArithFormula_iff a b).mpr
          ⟨w, j, hj_cut, h0w, hyj, fun i hi ↦ hstep i (hi.trans hj_lt)⟩))
  · rintro (rfl | hab | hac)
    · exact treePathArithFormula_refl p
    · rw [realize_treePathArithFormula_iff] at hab ⊢
      rcases hab with ⟨w, ℓ, hℓ, h0w, hℓw, hstep⟩
      have hℓ1 : FirstOrder.Arithmetic.paSeqCutFormula.Realize Empty.elim ![ℓ + 1] := hsucc ℓ hℓ
      obtain ⟨w', hw'⟩ := hextend w p (ℓ + 1) hℓ1
      have h0_lt : (0 : S) < ℓ + 1 := add_pos_of_nonneg_of_pos zero_le zero_lt_one
      refine ⟨w', ℓ + 1, hℓ1,
        (hw' 0 h0 h0_lt.le a).mpr (Or.inl ⟨h0_lt, h0w⟩),
        (hw' (ℓ + 1) hℓ1 le_rfl p).mpr (Or.inr ⟨rfl, rfl⟩), fun j hj ↦ ?_⟩
      have hj_le : j ≤ ℓ := Order.lt_add_one_iff.mp hj
      have hj_cut : FirstOrder.Arithmetic.paSeqCutFormula.Realize Empty.elim ![j] :=
        hdown ℓ j hℓ hj_le
      have hj1_cut : FirstOrder.Arithmetic.paSeqCutFormula.Realize Empty.elim ![j + 1] :=
        hsucc j hj_cut
      rcases lt_or_eq_of_le hj_le with hj_lt | hj_eq
      · obtain ⟨y, g, hyw, hg⟩ := hstep j hj_lt
        have hj1_lt : j + 1 < ℓ + 1 := add_lt_add_left hj_lt 1
        refine ⟨y, g, (hw' j hj_cut hj.le y).mpr (Or.inl ⟨hj, hyw⟩), ?_⟩
        rcases hg with hgl | hgr
        · exact Or.inl ((hw' (j + 1) hj1_cut hj1_lt.le _).mpr (Or.inl ⟨hj1_lt, hgl⟩))
        · exact Or.inr ((hw' (j + 1) hj1_cut hj1_lt.le _).mpr (Or.inl ⟨hj1_lt, hgr⟩))
      · subst hj_eq
        refine ⟨b, c, (hw' j hℓ hj.le b).mpr (Or.inl ⟨hj, hℓw⟩), ?_⟩
        exact Or.inr ((hw' (j + 1) hℓ1 le_rfl p).mpr (Or.inr ⟨rfl, rfl⟩))
    · rw [realize_treePathArithFormula_iff] at hac ⊢
      rcases hac with ⟨w, ℓ, hℓ, h0w, hℓw, hstep⟩
      have hℓ1 : FirstOrder.Arithmetic.paSeqCutFormula.Realize Empty.elim ![ℓ + 1] := hsucc ℓ hℓ
      obtain ⟨w', hw'⟩ := hextend w p (ℓ + 1) hℓ1
      have h0_lt : (0 : S) < ℓ + 1 := add_pos_of_nonneg_of_pos zero_le zero_lt_one
      refine ⟨w', ℓ + 1, hℓ1,
        (hw' 0 h0 h0_lt.le a).mpr (Or.inl ⟨h0_lt, h0w⟩),
        (hw' (ℓ + 1) hℓ1 le_rfl p).mpr (Or.inr ⟨rfl, rfl⟩), fun j hj ↦ ?_⟩
      have hj_le : j ≤ ℓ := Order.lt_add_one_iff.mp hj
      have hj_cut : FirstOrder.Arithmetic.paSeqCutFormula.Realize Empty.elim ![j] :=
        hdown ℓ j hℓ hj_le
      have hj1_cut : FirstOrder.Arithmetic.paSeqCutFormula.Realize Empty.elim ![j + 1] :=
        hsucc j hj_cut
      rcases lt_or_eq_of_le hj_le with hj_lt | hj_eq
      · obtain ⟨y, g, hyw, hg⟩ := hstep j hj_lt
        have hj1_lt : j + 1 < ℓ + 1 := add_lt_add_left hj_lt 1
        refine ⟨y, g, (hw' j hj_cut hj.le y).mpr (Or.inl ⟨hj, hyw⟩), ?_⟩
        rcases hg with hgl | hgr
        · exact Or.inl ((hw' (j + 1) hj1_cut hj1_lt.le _).mpr (Or.inl ⟨hj1_lt, hgl⟩))
        · exact Or.inr ((hw' (j + 1) hj1_cut hj1_lt.le _).mpr (Or.inl ⟨hj1_lt, hgr⟩))
      · subst hj_eq
        refine ⟨c, b, (hw' j hℓ hj.le c).mpr (Or.inl ⟨hj, hℓw⟩), ?_⟩
        exact Or.inl ((hw' (j + 1) hℓ1 le_rfl p).mpr (Or.inr ⟨rfl, rfl⟩))

private noncomputable def qTreeSubBoundFormula : robinsonLang.BoundedFormula Empty 2 :=
  (qTreeCutFormula.substBound ![&1]).not ⊔
    (qTreeCutFormula.substBound ![&0] ⊓ qTreeCutFormula.substBound ![&1] ⊓
      paBaseInterp.translateFormula false treePathArithFormula)

/-- Unrelativized direct syntactic interpretation of `treeLang` inside `robinsonLang` translating
$\perp$ as `rZero`, $\langle x, y \rangle$ as `rTreePairTerm x y`, and $u \sqsubseteq v$ by
vacuous truth outside `qTreeCutFormula(v)` and sequence-coded $G$-paths inside `qTreeCutFormula`.
-/
noncomputable def qThetaToTreeInterp : robinsonLang.SyntacticInterpretation treeLang where
  domFormula := ⊤
  eqFormula := Term.var (Sum.inl 0) =' Term.var (Sum.inl 1)
  funFormula {m} f :=
    match m, f with
    | 0, .bot => rZero =' Term.var (Sum.inl (Sum.inr 0))
    | 2, .pair =>
      rTreePairTerm (Term.var (Sum.inl (Sum.inl 0))) (Term.var (Sum.inl (Sum.inl 1))) ='
        Term.var (Sum.inl (Sum.inr 0))
  relFormula {m} R :=
    match m, R with
    | 2, .sub => boundToFree2 qTreeSubBoundFormula

@[simp]
theorem qThetaToTreeInterp_domFormula : qThetaToTreeInterp.domFormula = ⊤ := by rfl

@[simp]
theorem qThetaToTreeInterp_eqFormula :
    qThetaToTreeInterp.eqFormula = (Term.var (Sum.inl 0) =' Term.var (Sum.inl 1)) := by rfl

@[simp]
theorem qThetaToTreeInterp_funFormula_bot :
    qThetaToTreeInterp.funFormula TreeFunc.bot =
      (rZero =' Term.var (Sum.inl (Sum.inr 0))) := by rfl

@[simp]
theorem qThetaToTreeInterp_funFormula_pair :
    qThetaToTreeInterp.funFormula TreeFunc.pair =
      (rTreePairTerm (Term.var (Sum.inl (Sum.inl 0))) (Term.var (Sum.inl (Sum.inl 1))) ='
        Term.var (Sum.inl (Sum.inr 0))) := by rfl

private theorem models_treeTheory_induced (M : Type) [Nonempty M] [robinsonLang.Structure M]
    [M ⊨ qThetaTheory] :
    ∃ instT : treeLang.Structure M,
      @SyntacticInterpretation.Interprets robinsonLang treeLang
        qThetaToTreeInterp M _ M instT _root_.id ∧
      @Theory.Model treeLang M instT treeTheory := by
  have _ : M ⊨ qTheory := models_qTheory_of_models_qThetaTheory
  let relSub : M → M → Prop := fun u v ↦ qTreeSubBoundFormula.Realize Empty.elim ![u, v]
  let instT : treeLang.Structure M := mkTreeStructure (qZero M) (qTreePair M) relSub
  have hInt : @SyntacticInterpretation.Interprets robinsonLang treeLang
      qThetaToTreeInterp M _ M instT _root_.id := by
    let _ : treeLang.Structure M := instT
    rw [SyntacticInterpretation.interprets_iff]
    refine ⟨fun b ↦ ⟨b, by simp [SyntacticInterpretation.mem_domSet_iff], rfl⟩,
      fun _ _ ↦ by simp [BoundedFormula.realize_bdEqual, fin_cases_two_one], ?_, ?_⟩
    · intro m f zs y _ _
      cases f with
      | bot => simp [qThetaToTreeInterp, BoundedFormula.realize_bdEqual]
      | pair => simp [qThetaToTreeInterp, BoundedFormula.realize_bdEqual]
    · intro m R zs _
      cases R
      simpa [qThetaToTreeInterp, relSub] using realize_boundToFree2 qTreeSubBoundFormula zs
  refine ⟨instT, hInt, ?_⟩
  let _ : treeLang.Structure M := instT
  rw [models_treeTheory_iff]
  simp only [treeBot_mkTreeStructure, treePair_mkTreeStructure, treeSub_mkTreeStructure]
  obtain ⟨instS, πS, hIntS, hModS, hπS, h0_op, h1_op, hbin_op⟩ := paBaseCut_models_paMinusTheory M
  let S := {x : M // paBaseCutFormula.Realize Empty.elim ![x]}
  let _ : Language.arithmetic.Structure S := instS
  have _ : S ⊨ FirstOrder.Arithmetic.paMinusTheory := hModS
  let _ : CommSemiring S := FirstOrder.Arithmetic.commSemiringOfPaMinus S
  let _ : LinearOrder S := FirstOrder.Arithmetic.linearOrderOfPaMinus S
  let _ : FirstOrder.Arithmetic.CompatibleArithmetic S :=
    FirstOrder.Arithmetic.compatibleArithmeticOfPaMinus S
  have _ : IsStrictOrderedRing S := FirstOrder.Arithmetic.isStrictOrderedRingOfPaMinus S
  have _ : CanonicallyOrderedAdd S := FirstOrder.Arithmetic.canonicallyOrderedAddOfPaMinus S
  let _ : SuccAddOrder S := FirstOrder.Arithmetic.succAddOrderOfPaMinus S
  rcases cut_closure_in_qTheory isDefinableCut_qTreeCutFormula M with ⟨h0J, _, _, _, _⟩
  have hInc : ∀ {x : M}, qTreeCutFormula.Realize Empty.elim ![x] →
      paBaseCutFormula.Realize Empty.elim ![x] := fun {x} hx ↦
    ((realize_sumClosedPreFormula_iff x).mp (qTreeCut_implies_sumClosed hx)).1
  have hdomS : ∀ x : M, x ∈ paBaseInterp.domSet M ↔
      paBaseCutFormula.Realize Empty.elim ![x] := fun x ↦ by
    rw [paBaseInterp, qToArithmeticInterp.mem_domSet_restrictCut_iff]
    simp [SyntacticInterpretation.mem_domSet_iff]
  have hπ_mk : ∀ (x : M) (hx : paBaseCutFormula.Realize Empty.elim ![x]), πS x = ⟨x, hx⟩ :=
    fun x hx ↦ Subtype.ext (hπS x hx)
  have h0S : (⟨qZero M, hInc h0J⟩ : S) = 0 := Subtype.ext h0_op.symm
  have hPairS : ∀ a b : S,
      ((a + b) * (a + b) + a + 1 : S).1 = qTreePair M a.1 b.1 := fun a b ↦ by
    have hadd_val : ∀ u v : S, (u + v).1 = qAdd M u.1 v.1 := fun u v ↦ (hbin_op u v).1
    have hmul_val : ∀ u v : S, (u * v).1 = qMul M u.1 v.1 := fun u v ↦ (hbin_op u v).2
    have h1_val : (1 : S).1 = qSucc M (qZero M) := h1_op
    rw [hadd_val, hadd_val, hmul_val, hadd_val, h1_val, qAdd_qSucc, qAdd_qZero,
      qTreePair_apply, qPair_apply]
  have hinjS : ∀ x₁ y₁ x₂ y₂ : S,
      (x₁ + y₁) * (x₁ + y₁) + x₁ + 1 = (x₂ + y₂) * (x₂ + y₂) + x₂ + 1 →
        x₁ = x₂ ∧ y₁ = y₂ := by
    intro x₁ y₁ x₂ y₂ heq
    have hval := congrArg Subtype.val heq
    rw [hPairS, hPairS] at hval
    rcases qTreePair_injective M hval with ⟨hx, hy⟩
    exact ⟨Subtype.ext hx, Subtype.ext hy⟩
  have hPathIff : ∀ {u v : M} (hu : paBaseCutFormula.Realize Empty.elim ![u])
      (hv : paBaseCutFormula.Realize Empty.elim ![v]),
      (paBaseInterp.translateFormula false treePathArithFormula).Realize
        Empty.elim ![u, v] ↔
        treePathArithFormula.Realize Empty.elim ![(⟨u, hu⟩ : S), ⟨v, hv⟩] := by
    intro u v hu hv
    have htr := paBaseInterp.realize_translateFormula_iff hIntS treePathArithFormula false
      (v := Empty.elim) (fun e ↦ e.elim) (xs := ![u, v])
      (fun i ↦ by fin_cases i <;> exact (hdomS _).mpr ‹_›)
    have hcomp : πS ∘ ![u, v] = ![(⟨u, hu⟩ : S), ⟨v, hv⟩] :=
      funext fun i ↦ by fin_cases i <;> [exact hπ_mk u hu; exact hπ_mk v hv]
    simpa [Subsingleton.elim (πS ∘ Empty.elim) Empty.elim, hcomp] using htr
  have hRelIff : ∀ u v : M,
      relSub u v ↔
        ¬ qTreeCutFormula.Realize Empty.elim ![v] ∨
          (∃ (hu : qTreeCutFormula.Realize Empty.elim ![u])
             (hv : qTreeCutFormula.Realize Empty.elim ![v]),
             treePathArithFormula.Realize Empty.elim ![(⟨u, hInc hu⟩ : S), ⟨v, hInc hv⟩]) := by
    intro u v
    simp only [relSub, qTreeSubBoundFormula, BoundedFormula.realize_sup,
      BoundedFormula.realize_inf, BoundedFormula.realize_not, realize_subst1,
      Function.comp_apply, Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    refine or_congr_right ⟨fun ⟨⟨hu, hv⟩, hp⟩ ↦ ⟨hu, hv, (hPathIff (hInc hu) (hInc hv)).mp hp⟩,
      fun ⟨hu, hv, hp⟩ ↦ ⟨⟨hu, hv⟩, (hPathIff (hInc hu) (hInc hv)).mpr hp⟩⟩
  refine ⟨qTreePair_ne_qZero M, fun x y z w ↦ qTreePair_injective M, ?_, ?_⟩
  · intro x
    rw [hRelIff]
    simp only [h0J, not_true_eq_false, false_or, exists_true_left]
    refine ⟨fun ⟨hx, hp⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rw [h0S, treePathArithFormula_zero_iff] at hp
      exact congrArg Subtype.val (hp.trans h0S.symm)
    · subst hx
      refine ⟨h0J, ?_⟩
      rw [h0S]
      exact treePathArithFormula_refl (0 : S)
  · intro x y z
    by_cases hyz : qTreeCutFormula.Realize Empty.elim ![y] ∧
        qTreeCutFormula.Realize Empty.elim ![z]
    · rcases hyz with ⟨hy, hz⟩
      have hgyz : qTreeCutFormula.Realize Empty.elim ![qTreePair M y z] :=
        (realize_qTreeCutFormula_qTreePair_iff M y z).mpr ⟨hy, hz⟩
      have hPairEq : (⟨qTreePair M y z, hInc hgyz⟩ : S) =
          (⟨y, hInc hy⟩ + ⟨z, hInc hz⟩) * (⟨y, hInc hy⟩ + ⟨z, hInc hz⟩) + ⟨y, hInc hy⟩ + 1 :=
        Subtype.ext (hPairS ⟨y, hInc hy⟩ ⟨z, hInc hz⟩).symm
      rw [hRelIff x (qTreePair M y z), hRelIff x y, hRelIff x z]
      simp only [hgyz, hy, hz, not_true_eq_false, false_or, exists_true_left]
      refine ⟨fun ⟨hx, hp⟩ ↦ ?_, ?_⟩
      · rw [hPairEq, treePathArithFormula_pair_iff hinjS] at hp
        rcases hp with heq | hpy | hpz
        · exact Or.inl (congrArg Subtype.val (heq.trans hPairEq.symm))
        · exact Or.inr (Or.inl ⟨hx, hpy⟩)
        · exact Or.inr (Or.inr ⟨hx, hpz⟩)
      · rintro (rfl | ⟨hx, hpy⟩ | ⟨hx, hpz⟩)
        · exact ⟨hgyz, treePathArithFormula_refl _⟩
        · refine ⟨hx, ?_⟩
          rw [hPairEq, treePathArithFormula_pair_iff hinjS]
          exact Or.inr (Or.inl hpy)
        · refine ⟨hx, ?_⟩
          rw [hPairEq, treePathArithFormula_pair_iff hinjS]
          exact Or.inr (Or.inr hpz)
    · have hnot_pair : ¬ qTreeCutFormula.Realize Empty.elim ![qTreePair M y z] :=
        fun h ↦ hyz ((realize_qTreeCutFormula_qTreePair_iff M y z).mp h)
      rw [hRelIff x (qTreePair M y z), hRelIff x y, hRelIff x z]
      refine ⟨fun _ ↦ ?_, fun _ ↦ Or.inl hnot_pair⟩
      by_cases hy : qTreeCutFormula.Realize Empty.elim ![y]
      · have hz : ¬ qTreeCutFormula.Realize Empty.elim ![z] := fun hz ↦ hyz ⟨hy, hz⟩
        exact Or.inr (Or.inr (Or.inl hz))
      · exact Or.inr (Or.inl (Or.inl hy))

/-- The theory `qThetaTheory` ($\mathsf{Q} + \Theta$) interprets the tree theory `treeTheory`
($\mathsf{T}$) via `qThetaToTreeInterp`. -/
theorem qThetaTheory_interpretsVia_treeTheory :
    qThetaTheory.InterpretsVia treeTheory qThetaToTreeInterp := by
  rw [Theory.interpretsVia_iff]
  refine ⟨fun σ hσ ↦ Theory.models_sentence_iff.mpr fun M ↦ ?_,
    fun σ hσ ↦ Theory.models_sentence_iff.mpr fun M ↦ ?_⟩
  · obtain ⟨instT, hInt, _⟩ := models_treeTheory_induced M
    let _ : treeLang.Structure M := instT
    exact ((qThetaToTreeInterp.models_validityTheory_iff M).mpr hInt.validIn).realize_of_mem σ hσ
  · obtain ⟨instT, hInt, hMod⟩ := models_treeTheory_induced M
    exact (qThetaToTreeInterp.realize_translateSentence_iff hInt σ).mpr
      (@Theory.realize_sentence_of_mem _ M instT treeTheory hMod σ hσ)

/-- The theory `qThetaTheory` ($\mathsf{Q} + \Theta$) directly interprets `treeTheory`
($\mathsf{T}$) via an unrelativized, identity-equality one-dimensional interpretation. -/
theorem directlyInterpretsTheory_qThetaTheory_treeTheory :
    DirectlyInterpretsTheory qThetaTheory treeTheory :=
  ⟨qThetaToTreeInterp, rfl, rfl, qThetaTheory_interpretsVia_treeTheory⟩

/-- If `treeTheory` directly interprets a set theory `S`, then `qThetaTheory` directly interprets
`S`. -/
theorem directlyInterprets_qThetaTheory_of_treeTheory {S : Language.setTheory.Theory}
    (h : DirectlyInterprets treeTheory S) : DirectlyInterprets qThetaTheory S :=
  directlyInterpretsTheory_qThetaTheory_treeTheory.directlyInterprets_comp h

/-- If `treeTheory` is a Vaught theory, then `qThetaTheory` is a Vaught theory. -/
theorem isVaughtTheory_qThetaTheory_of_treeTheory (h : IsVaughtTheory treeTheory) :
    IsVaughtTheory qThetaTheory :=
  directlyInterpretsTheory_qThetaTheory_treeTheory.isVaughtTheory h

/-- If `qThetaTheory` is not a Vaught theory, then `treeTheory` is not a Vaught theory. -/
theorem not_isVaughtTheory_treeTheory_of_qThetaTheory (h : ¬ IsVaughtTheory qThetaTheory) :
    ¬ IsVaughtTheory treeTheory :=
  directlyInterpretsTheory_qThetaTheory_treeTheory.not_isVaughtTheory h

/-- If `treeTheory` is sequential (via direct interpretability), then `qThetaTheory` is
sequential. -/
theorem isSequentialDirect_qThetaTheory_of_treeTheory (h : IsSequentialDirect treeTheory) :
    IsSequentialDirect qThetaTheory :=
  directlyInterpretsTheory_qThetaTheory_treeTheory.isSequentialDirect h

/-- If `qThetaTheory` is not sequential, then `treeTheory` is not sequential. -/
theorem not_isSequentialDirect_treeTheory_of_qThetaTheory
    (h : ¬ IsSequentialDirect qThetaTheory) : ¬ IsSequentialDirect treeTheory :=
  directlyInterpretsTheory_qThetaTheory_treeTheory.not_isSequentialDirect h

/-! ### Structural obstruction for the unguarded inline cut restriction -/

/-- In any model `M ⊨ qTheory` with non-commutative addition `qAdd M`, no predicate `J : M → Prop`
containing `qZero M`, downward closed under right summands of `qAdd M`, and commutative with
respect to `qAdd M` (in particular, no definable $\mathsf{PA}^-$ cut of `M`) can satisfy
`t4Sentence` when `treePair` is interpreted as `qTreePair M` and `u ⊑ v` entails `J v`. -/
theorem not_models_t4Sentence_of_unguarded_cut_of_add_noncomm {M : Type*}
    [robinsonLang.Structure M] [M ⊨ qTheory]
    (hnoncomm : ∃ a b : M, qAdd M a b ≠ qAdd M b a)
    {J : M → Prop} (hJ0 : J (qZero M))
    (hJdown : ∀ w x : M, J (qAdd M w x) → J x)
    (hJcomm : ∀ a b : M, J a → J b → qAdd M a b = qAdd M b a)
    {R : M → M → Prop} (hRJ : ∀ u v : M, R u v → J v) :
    ¬ @Sentence.Realize treeLang M (mkTreeStructure (qZero M) (qTreePair M) R) t4Sentence := by
  let _ : treeLang.Structure M := mkTreeStructure (qZero M) (qTreePair M) R
  rw [realize_t4Sentence]
  simp only [treePair_mkTreeStructure, treeSub_mkTreeStructure]
  intro ht4
  have hJ_all : ∀ x : M, J x := by
    intro x
    rcases eq_qZero_or_exists_qSucc M x with rfl | ⟨c, rfl⟩
    · exact hJ0
    · have hR : R (qTreePair M c (qZero M)) (qTreePair M c (qZero M)) :=
        (ht4 (qTreePair M c (qZero M)) c (qZero M)).mpr (Or.inl rfl)
      have hJG : J (qTreePair M c (qZero M)) := hRJ _ _ hR
      have hGeq : qTreePair M c (qZero M) = qAdd M (qMul M c c) (qSucc M c) := by
        rw [qTreePair_apply, qPair_apply, qAdd_qZero, qAdd_qSucc]
      rw [hGeq] at hJG
      exact hJdown (qMul M c c) (qSucc M c) hJG
  rcases hnoncomm with ⟨a, b, hab⟩
  exact hab (hJcomm a b (hJ_all a) (hJ_all b))

end Papers.arxiv_2509_15191
