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
public import Mathlib.ModelTheory.Arithmetic.Presburger.Definability
public import Papers.arxiv_2510_02062.Basic
public import Papers.arxiv_2510_02062.Closure
public import Papers.arxiv_2510_02062.Definability

import Mathlib.Data.List.Sublists

/-!
# Effective Semiskolemian Compiler and Decision Procedure for Skolem Arithmetic

Formalizes `definable_iff_isSemiskolemian`, the total computable compiler from `mulLanguage`
formulas to syntactic `Language.presburger` semiskolemian presentations, and the executable
membership and sentence decision procedures in Łukasz Kamiński's *Definable sets in Skolem
arithmetic* (`arXiv:2510.02062v1`, `skolem.tex`, lines 177–220, 432–459). At $d = 0$ (line 458),
`P.eval = topSet0` holds iff all clauses define `Set.univ`, simplifying to `P.clauses = []` under
well-formedness (`skolemPresentation0_eval_eq_topSet0_iff`).

## Main declarations

- `definable_iff_isSemiskolemian`: full equivalence between `∅`-definability in `mulLanguage`
  and `IsSemiskolemian`.
- `presSet`, `isSemilinearSet_presSet`: realization sets of parameter-free `Language.presburger`
  formulas and proof that they are semilinear.
- `SkolemPresentation`, `SemiskolemPresentation`, `SkolemPresentation.IsWellFormed`,
  `SemiskolemPresentation.IsWellFormed`: syntactic Presburger presentations of skolemian and
  semiskolemian sets.
- `compileTermEq`, `interSkolemPresentation`, `interSemiskolemPresentation`,
  `complSkolemPresentation`, `complSemiskolemPresentation`, `projLastSkolemPresentation`,
  `projLastSemiskolemPresentation`, `compileBoundedFormula`, `compileFormula`: syntactic formula
  compiler preserving well-formedness and semantics.
- `decideMemSkolemPresentation`, `decideRealizeBoundedFormula`, `decideRealizeFormula`,
  `decideSentence`, `skolemPresentation0_eval_eq_topSet0_iff`, `decidableRealizeBoundedFormula`,
  `decidableRealizeFormula`, `decidableMemSkolemTheory`: executable membership and sentence
  decision procedures.

## Source correspondence

Corresponds to `skolem.tex` (`arXiv:2510.02062v1`):
- Main characterization and compiler (`\label{thm:main}`, lines 177–220):
  `definable_iff_isSemiskolemian`, `SkolemPresentation`, `SemiskolemPresentation`,
  `compileBoundedFormula`, `isWellFormed_compileBoundedFormula`, `eval_compileBoundedFormula`,
  `compileFormula`, `isWellFormed_compileFormula`, `eval_compileFormula`.
- Decision procedure for formulas and sentences (`\label{thm:dec}`, lines 432–459):
  `decideMemSkolemPresentation`, `decideRealizeBoundedFormula`, `decideRealizeFormula`,
  `skolemPresentation0_eval_eq_topSet0_iff_forall_univ`, `skolemPresentation0_eval_eq_topSet0_iff`,
  `decideSentence`, `decideSentence_eq_true_iff`, `decideSentence_eq_true_iff_mem_skolemTheory`.

## Formalization Notes

- `skolem.tex` (lines 456–458): at $d = 0$, the paper writes that $S = \top$ iff
  $\alpha_1 = \cdots = \alpha_n = \top$; under the well-formedness invariant $\mathbf{0} \notin
  \alpha_i$, no clause can equal $\top$, so $S = \top$ simplifies to `P.clauses = []`
  (`skolemPresentation0_eval_eq_topSet0_iff`, alongside the general characterization
  `skolemPresentation0_eval_eq_topSet0_iff_forall_univ`; see `README.md#formalization-notes`).
-/

public section
namespace Papers.arxiv_2510_02062
open FirstOrder
variable {d : ℕ}

/-! ## Section 1: Main Characterization and Syntactic Presentations -/

/-- $S \subseteq (\mathbb{N}_+)^d$ is `∅`-definable in `mulLanguage` iff $S$ is semiskolemian. -/
theorem definable_iff_isSemiskolemian (S : Set (Fin d → ℕ+)) :
    (∅ : Set ℕ+).Definable mulLanguage S ↔ IsSemiskolemian S :=
  ⟨isSemiskolemian_of_empty_definable, IsSemiskolemian.definable⟩
/-- Realization set $\{v \in \mathbb{N}^d \mid \mathbb{N} \models \varphi(v)\}$ of `φ`. -/
def presSet (φ : Language.presburger.BoundedFormula Empty d) : Set (Fin d → ℕ) :=
  {v | φ.Realize (M := ℕ) Empty.elim v}
lemma presSet_def (φ : Language.presburger.BoundedFormula Empty d) :
    presSet φ = {v | φ.Realize (M := ℕ) Empty.elim v} := by rfl
@[simp, grind =] lemma mem_presSet_iff {φ : Language.presburger.BoundedFormula Empty d}
    {v : Fin d → ℕ} : v ∈ presSet φ ↔ φ.Realize (M := ℕ) Empty.elim v := by rfl
@[simp, grind =] lemma presSet_bot :
    presSet (⊥ : Language.presburger.BoundedFormula Empty d) = ∅ := by ext; simp
@[simp, grind =] lemma presSet_top :
    presSet (⊤ : Language.presburger.BoundedFormula Empty d) = Set.univ := by ext; simp
@[simp, grind =] lemma presSet_not (φ : Language.presburger.BoundedFormula Empty d) :
    presSet φ.not = (presSet φ)ᶜ := by ext; simp
@[simp, grind =] lemma presSet_inf (φ ψ : Language.presburger.BoundedFormula Empty d) :
    presSet (φ ⊓ ψ) = presSet φ ∩ presSet ψ := by ext; simp
@[simp, grind =] lemma presSet_sup (φ ψ : Language.presburger.BoundedFormula Empty d) :
    presSet (φ ⊔ ψ) = presSet φ ∪ presSet ψ := by ext; simp
/-- Existential quantification in `Language.presburger` projects `presSet` along `Fin.last d`. -/
lemma presSet_ex (φ : Language.presburger.BoundedFormula Empty (d + 1)) :
    presSet φ.ex = projSet (Fin.last d) (presSet φ) := by
  ext v; simp only [mem_presSet_iff, Language.BoundedFormula.realize_ex, mem_projSet_iff]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨Fin.snoc v a, ha, by ext i; simp [projVec_apply]⟩, fun ⟨v', hv', hp⟩ ↦ ?_⟩
  have h : projVec (Fin.last d) v' = Fin.init v' := by ext i; simp [projVec_apply, Fin.init]
  exact ⟨v' (Fin.last d), by rwa [← hp, h, Fin.snoc_init_self]⟩
/-- Every parameter-free bounded `Language.presburger` formula defines a semilinear set. -/
theorem isSemilinearSet_presSet (φ : Language.presburger.BoundedFormula Empty d) :
    IsSemilinearSet (presSet φ) := by
  let ψ := (Language.lhomWithConstants Language.presburger (∅ : Set ℕ)).onBoundedFormula φ
  let f : (Empty ⊕ Fin d → ℕ) →+ (Fin d → ℕ) := ⟨⟨(· ∘ Sum.inr), rfl⟩, fun _ _ ↦ rfl⟩
  have himg : f '' {v | ψ.Realize (v ∘ Sum.inl) (v ∘ Sum.inr)} = presSet φ := by
    ext u; simp only [Set.mem_image, Set.mem_ofPred_eq, mem_presSet_iff, ψ,
      Language.LHom.realize_onBoundedFormula, f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    exact ⟨fun ⟨v, hv, hvu⟩ ↦ by rwa [← hvu, Subsingleton.elim Empty.elim (v ∘ Sum.inl)],
      fun hu ↦ ⟨Sum.elim Empty.elim u, hu, rfl⟩⟩
  exact himg ▸ (Language.presburger.isSemilinearSet_boundedFormula_realize ψ).image f
/-- Syntactic presentation $(\alpha_1, \ldots, \alpha_n; \alpha)$ of a skolemian set. -/
@[ext] structure SkolemPresentation (d : ℕ) where
  /-- The Presburger clause formulas $\alpha_1, \ldots, \alpha_n$. -/
  clauses : List (Language.presburger.BoundedFormula Empty d)
  /-- The default Presburger formula $\alpha$. -/
  defaultClause : Language.presburger.BoundedFormula Empty d
/-- Subset $\mathrm{Def}(\alpha_1, \ldots, \alpha_n; \alpha) \subseteq (\mathbb{N}_+)^d$ of `P`. -/
def SkolemPresentation.eval (P : SkolemPresentation d) : Set (Fin d → ℕ+) :=
  skolemDefList (P.clauses.map presSet) (presSet P.defaultClause)
lemma SkolemPresentation.eval_def (P : SkolemPresentation d) :
    P.eval = skolemDefList (P.clauses.map presSet) (presSet P.defaultClause) := by rfl
private lemma skolemPresentation_eval_eq_skolemDef (P : SkolemPresentation d) :
    P.eval = skolemDef (fun i : Fin P.clauses.length ↦ presSet P.clauses[i.1])
      (presSet P.defaultClause) := by
  rw [SkolemPresentation.eval_def, ← skolemDefList_ofFn]
  exact congrArg (skolemDefList · _) (List.ext_getElem (by simp) fun _ _ _ ↦ by simp)
/-- Well-formedness invariant: $\mathbf{0}$ satisfies `defaultClause` and refutes all `clauses`. -/
def SkolemPresentation.IsWellFormed (P : SkolemPresentation d) : Prop :=
  (0 : Fin d → ℕ) ∈ presSet P.defaultClause ∧ ∀ ψ ∈ P.clauses, (0 : Fin d → ℕ) ∉ presSet ψ
@[simp, grind =] lemma SkolemPresentation.isWellFormed_iff {P : SkolemPresentation d} :
    P.IsWellFormed ↔ (0 : Fin d → ℕ) ∈ presSet P.defaultClause ∧
      ∀ ψ ∈ P.clauses, (0 : Fin d → ℕ) ∉ presSet ψ := by rfl
/-- Every well-formed `SkolemPresentation` evaluates to a skolemian set. -/
theorem SkolemPresentation.IsWellFormed.isSkolemian {P : SkolemPresentation d}
    (h : P.IsWellFormed) : IsSkolemian P.eval :=
  IsSkolemian.of_skolemDefList
    (fun _ hβ ↦ let ⟨ψ, _, hEq⟩ := List.mem_map.mp hβ; hEq ▸ isSemilinearSet_presSet ψ)
    (isSemilinearSet_presSet P.defaultClause) h.1
    (fun _ hβ ↦ let ⟨ψ, hψ, hEq⟩ := List.mem_map.mp hβ; hEq ▸ h.2 ψ hψ)
/-- Syntactic presentation of a semiskolemian set as a list of `SkolemPresentation` disjuncts. -/
abbrev SemiskolemPresentation (d : ℕ) : Type := List (SkolemPresentation d)
/-- The union $\bigcup_{P \in S} P.\mathrm{eval} \subseteq (\mathbb{N}_+)^d$. -/
def SemiskolemPresentation.eval (S : SemiskolemPresentation d) : Set (Fin d → ℕ+) := ⋃ P ∈ S, P.eval
lemma SemiskolemPresentation.eval_def (S : SemiskolemPresentation d) :
    SemiskolemPresentation.eval S = ⋃ P ∈ S, P.eval := by rfl
@[simp, grind =] lemma SemiskolemPresentation.mem_eval_iff {S : SemiskolemPresentation d}
    {w : Fin d → ℕ+} : w ∈ SemiskolemPresentation.eval S ↔ ∃ P ∈ S, w ∈ P.eval := by
  simp [SemiskolemPresentation.eval_def]
@[simp, grind =] lemma SemiskolemPresentation.eval_nil :
    SemiskolemPresentation.eval (d := d) [] = ∅ := by simp [SemiskolemPresentation.eval_def]
@[simp, grind =] lemma SemiskolemPresentation.eval_cons (P : SkolemPresentation d)
    (S : SemiskolemPresentation d) :
    SemiskolemPresentation.eval (P :: S) = P.eval ∪ SemiskolemPresentation.eval S := by ext; simp
@[simp, grind =] lemma SemiskolemPresentation.eval_append (S T : SemiskolemPresentation d) :
    SemiskolemPresentation.eval (S ++ T) =
      SemiskolemPresentation.eval S ∪ SemiskolemPresentation.eval T := by
  ext; simp [or_and_right, exists_or]
lemma SemiskolemPresentation.eval_flatMap {α : Type*} (L : List α)
    (f : α → SemiskolemPresentation d) :
    SemiskolemPresentation.eval (L.flatMap f) = ⋃ x ∈ L, SemiskolemPresentation.eval (f x) := by
  ext w; simp only [SemiskolemPresentation.mem_eval_iff, List.mem_flatMap, Set.mem_iUnion]
  exact ⟨fun ⟨P, ⟨a, ha, hP⟩, hw⟩ ↦ ⟨a, ha, P, hP, hw⟩,
    fun ⟨a, ha, P, hP, hw⟩ ↦ ⟨P, ⟨a, ha, hP⟩, hw⟩⟩
/-- Componentwise well-formedness of a `SemiskolemPresentation`. -/
def SemiskolemPresentation.IsWellFormed (S : SemiskolemPresentation d) : Prop :=
  ∀ P ∈ S, P.IsWellFormed
@[simp, grind =] lemma SemiskolemPresentation.isWellFormed_iff {S : SemiskolemPresentation d} :
    SemiskolemPresentation.IsWellFormed S ↔ ∀ P ∈ S, P.IsWellFormed := by rfl
/-- Every well-formed `SemiskolemPresentation` evaluates to a semiskolemian set. -/
theorem SemiskolemPresentation.IsWellFormed.isSemiskolemian {S : SemiskolemPresentation d}
    (h : SemiskolemPresentation.IsWellFormed S) :
    IsSemiskolemian (SemiskolemPresentation.eval S) := by
  induction S with
  | nil => simpa using (IsSemiskolemian.empty (d := d))
  | cons P L ih =>
    exact SemiskolemPresentation.eval_cons P L ▸
      (h P List.mem_cons_self).isSkolemian.isSemiskolemian.union
        (ih fun Q hQ ↦ h Q (List.mem_cons_of_mem P hQ))

/-! ## Section 2: Effective Closure Combinators on Presentations -/

private lemma exists_mem_sublists_toFinset_eq {α : Type*} [DecidableEq α] {U : List α}
    (hall : ∀ x : α, x ∈ U) (S : Finset α) : ∃ L ∈ U.sublists, L.toFinset = S :=
  ⟨U.filter (· ∈ S), List.mem_sublists.mpr List.filter_sublist, by ext x; simp [hall x]⟩
private lemma eval_sublists_filter_map {α : Type*} [DecidableEq α] {U : List α}
    (hall : ∀ x, x ∈ U) {q : List α → Bool} {p : Finset α → Prop}
    (hq : ∀ L ∈ U.sublists, q L = true ↔ p L.toFinset) {g : List α → SkolemPresentation d}
    {F : Finset α → Set (Fin d → ℕ+)} (hg : ∀ L ∈ U.sublists, (g L).eval = F L.toFinset) :
    SemiskolemPresentation.eval ((U.sublists.filter q).map g) =
      ⋃ (S : Finset α) (_ : p S), F S := by
  ext w; simp only [SemiskolemPresentation.mem_eval_iff, List.mem_map, List.mem_filter,
    exists_exists_and_eq_and, Set.mem_iUnion]
  refine ⟨fun ⟨L, ⟨hLs, hqL⟩, hw⟩ ↦ ⟨L.toFinset, (hq L hLs).mp hqL, hg L hLs ▸ hw⟩,
    fun ⟨S, hpS, hw⟩ ↦ ?_⟩
  obtain ⟨L, hLs, hLf⟩ := exists_mem_sublists_toFinset_eq hall S
  exact ⟨L, ⟨hLs, (hq L hLs).mpr (hLf ▸ hpS)⟩, by rw [hg L hLs, hLf]; exact hw⟩
/-- Translates a multiplicative `mulLanguage` term into an additive `Language.presburger` term. -/
def presTermOfMulTerm : mulLanguage.Term (Empty ⊕ Fin d) → Language.presburger.Term (Empty ⊕ Fin d)
  | .var x => .var x
  | @Language.Term.func _ _ l ω ts =>
    match l, ω with | 2, .mul => presTermOfMulTerm (ts 0) + presTermOfMulTerm (ts 1)
@[simp, grind =] lemma presTermOfMulTerm_var (x : Empty ⊕ Fin d) :
    presTermOfMulTerm (.var x) = .var x := by rfl
@[simp, grind =] lemma presTermOfMulTerm_func_two (ω : mulLanguage.Functions 2)
    (ts : Fin 2 → mulLanguage.Term (Empty ⊕ Fin d)) :
    presTermOfMulTerm (.func ω ts) = presTermOfMulTerm (ts 0) + presTermOfMulTerm (ts 1) := by
  cases ω; rfl
/-- Realizing `presTermOfMulTerm t` on $V_p(\mathbf{w})$ computes $V_p(t(\mathbf{w}))$. -/
@[simp, grind =] theorem realize_presTermOfMulTerm_valVec (p : Nat.Primes)
    (t : mulLanguage.Term (Empty ⊕ Fin d)) (w : Fin d → ℕ+) :
    (presTermOfMulTerm t).realize (M := ℕ) (Sum.elim Empty.elim (valVec p w)) =
      valNat p (t.realize (Sum.elim Empty.elim w)) := by
  induction t with
  | var x => cases x with | inl e => exact e.elim | inr _ => simp
  | @func l ω ts ih =>
    obtain ⟨⟨⟩, rfl⟩ : ∃ ω' : MulLanguageFunc l, ω = ω' := ⟨ω, rfl⟩
    change (presTermOfMulTerm (ts 0) + presTermOfMulTerm (ts 1)).realize _ =
      valNat p (Language.Structure.funMap mulLanguageOp
        (fun j ↦ (ts j).realize (Sum.elim Empty.elim w)))
    rw [Language.presburger.realize_add, mulLanguage_funMap_two, valNat_mul, ih 0, ih 1]
/-- Realizing `presTermOfMulTerm t` at $\mathbf{0} \in \mathbb{N}^d$ yields $0$. -/
@[simp, grind =] theorem realize_presTermOfMulTerm_zero (t : mulLanguage.Term (Empty ⊕ Fin d)) :
    (presTermOfMulTerm t).realize (M := ℕ) (Sum.elim Empty.elim 0) = 0 := by
  induction t with
  | var x => cases x with | inl e => exact e.elim | inr _ => rfl
  | @func l ω ts ih =>
    obtain ⟨⟨⟩, rfl⟩ : ∃ ω' : MulLanguageFunc l, ω = ω' := ⟨ω, rfl⟩
    change (presTermOfMulTerm (ts 0) + presTermOfMulTerm (ts 1)).realize _ = 0
    simp [Language.presburger.realize_add, ih 0, ih 1]
/-- Compiles an atomic `mulLanguage` equality $t_1 = t_2$ into a singleton presentation. -/
def compileTermEq (t₁ t₂ : mulLanguage.Term (Empty ⊕ Fin d)) : SemiskolemPresentation d :=
  [⟨[], (presTermOfMulTerm t₁).bdEqual (presTermOfMulTerm t₂)⟩]
lemma compileTermEq_def (t₁ t₂ : mulLanguage.Term (Empty ⊕ Fin d)) :
    compileTermEq t₁ t₂ = [⟨[], (presTermOfMulTerm t₁).bdEqual (presTermOfMulTerm t₂)⟩] := by rfl
/-- `compileTermEq t₁ t₂` is well-formed. -/
theorem isWellFormed_compileTermEq (t₁ t₂ : mulLanguage.Term (Empty ⊕ Fin d)) :
    SemiskolemPresentation.IsWellFormed (compileTermEq t₁ t₂) := by simp [compileTermEq_def]
/-- `compileTermEq t₁ t₂` evaluates to the realization set of `t₁.bdEqual t₂` in `ℕ+`. -/
theorem eval_compileTermEq (t₁ t₂ : mulLanguage.Term (Empty ⊕ Fin d)) :
    SemiskolemPresentation.eval (compileTermEq t₁ t₂) =
      {w : Fin d → ℕ+ | (t₁.bdEqual t₂).Realize Empty.elim w} := by
  have h0 : (0 : Fin d → ℕ) ∈ presSet ((presTermOfMulTerm t₁).bdEqual (presTermOfMulTerm t₂)) := by
    simp
  ext w; simp only [compileTermEq_def, SemiskolemPresentation.eval_cons,
    SemiskolemPresentation.eval_nil, Set.union_empty, SkolemPresentation.eval_def, List.map_nil,
    skolemDefList_nil, mem_skolemDefZero_iff h0, mem_presSet_iff,
    Language.BoundedFormula.realize_bdEqual, realize_presTermOfMulTerm_valVec, Set.mem_ofPred_eq,
    eq_iff_forall_valNat_eq]
/-- Duplicate-free enumeration `none :: (List.finRange k).map some` of `Option (Fin k)`. -/
def optionFinList (k : ℕ) : List (Option (Fin k)) := none :: (List.finRange k).map some
lemma optionFinList_def (k : ℕ) : optionFinList k = none :: (List.finRange k).map some := by rfl
@[simp] lemma mem_optionFinList {k : ℕ} (x : Option (Fin k)) : x ∈ optionFinList k := by
  cases x <;> simp [optionFinList_def]
lemma nodup_optionFinList (k : ℕ) : (optionFinList k).Nodup :=
  List.nodup_cons.mpr ⟨by simp, (List.nodup_finRange k).map (Option.some_injective _)⟩
/-- Executable Boolean test checking whether `L` enumerates a correct index matching. -/
def isCorrectMatchingList (n m : ℕ) (L : List (Option (Fin n) × Option (Fin m))) : Bool :=
  !decide ((none, none) ∈ L) &&
    ((List.finRange n).all fun i ↦ (optionFinList m).any fun j ↦ decide ((some i, j) ∈ L) &&
      (optionFinList m).all fun j' ↦ decide ((some i, j') ∈ L → j' = j)) &&
    ((List.finRange m).all fun j ↦ (optionFinList n).any fun i ↦ decide ((i, some j) ∈ L) &&
      (optionFinList n).all fun i' ↦ decide ((i', some j) ∈ L → i' = i))
lemma isCorrectMatchingList_def (n m : ℕ) (L : List (Option (Fin n) × Option (Fin m))) :
    isCorrectMatchingList n m L = (!decide ((none, none) ∈ L) &&
      ((List.finRange n).all fun i ↦ (optionFinList m).any fun j ↦ decide ((some i, j) ∈ L) &&
        (optionFinList m).all fun j' ↦ decide ((some i, j') ∈ L → j' = j)) &&
      ((List.finRange m).all fun j ↦ (optionFinList n).any fun i ↦ decide ((i, some j) ∈ L) &&
        (optionFinList n).all fun i' ↦ decide ((i', some j) ∈ L → i' = i))) := by rfl
lemma isCorrectMatchingList_eq_true_iff {n m : ℕ} {L : List (Option (Fin n) × Option (Fin m))} :
    isCorrectMatchingList n m L = true ↔ IsCorrectMatching L.toFinset := by
  simp [isCorrectMatchingList_def, ExistsUnique, imp_iff_not_or, and_assoc]
/-- Syntactic intersection of two `SkolemPresentation`s over all correct index matchings. -/
def interSkolemPresentation (P Q : SkolemPresentation d) : SemiskolemPresentation d :=
  (((optionFinList P.clauses.length ×ˢ optionFinList Q.clauses.length).sublists).filter
    (isCorrectMatchingList P.clauses.length Q.clauses.length)).map fun L ↦
      ⟨L.map fun p ↦ (p.1.elim P.defaultClause fun i ↦ P.clauses[i.1]) ⊓
          (p.2.elim Q.defaultClause fun j ↦ Q.clauses[j.1]), P.defaultClause ⊓ Q.defaultClause⟩
lemma interSkolemPresentation_def (P Q : SkolemPresentation d) : interSkolemPresentation P Q =
    (((optionFinList P.clauses.length ×ˢ optionFinList Q.clauses.length).sublists).filter
      (isCorrectMatchingList P.clauses.length Q.clauses.length)).map fun L ↦
        ⟨L.map fun p ↦ (p.1.elim P.defaultClause fun i ↦ P.clauses[i.1]) ⊓
            (p.2.elim Q.defaultClause fun j ↦ Q.clauses[j.1]),
          P.defaultClause ⊓ Q.defaultClause⟩ := by rfl
/-- `interSkolemPresentation` preserves well-formedness. -/
theorem isWellFormed_interSkolemPresentation {P Q : SkolemPresentation d}
    (hP : P.IsWellFormed) (hQ : Q.IsWellFormed) :
    SemiskolemPresentation.IsWellFormed (interSkolemPresentation P Q) := by
  rw [SemiskolemPresentation.isWellFormed_iff]; rintro R hR
  obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hR
  obtain ⟨h00, _, _⟩ :=
    isCorrectMatching_iff.mp (isCorrectMatchingList_eq_true_iff.mp (List.mem_filter.mp hL).2)
  refine ⟨by simp [hP.1, hQ.1], fun ψ hψ ↦ ?_⟩
  obtain ⟨⟨_ | i, _ | j⟩, hab, rfl⟩ := List.mem_map.mp hψ
  · exact False.elim (h00 (List.mem_toFinset.mpr hab))
  · simp [hQ.2 Q.clauses[j.1] (List.getElem_mem j.2)]
  · simp [hP.2 P.clauses[i.1] (List.getElem_mem i.2)]
  · simp [hP.2 P.clauses[i.1] (List.getElem_mem i.2)]
/-- `interSkolemPresentation P Q` evaluates to `P.eval ∩ Q.eval` on well-formed inputs. -/
theorem eval_interSkolemPresentation {P Q : SkolemPresentation d}
    (hP : P.IsWellFormed) (hQ : Q.IsWellFormed) :
    SemiskolemPresentation.eval (interSkolemPresentation P Q) = P.eval ∩ Q.eval := by
  let αs : Fin P.clauses.length → Set (Fin d → ℕ) := fun i ↦ presSet P.clauses[i.1]
  let βs : Fin Q.clauses.length → Set (Fin d → ℕ) := fun j ↦ presSet Q.clauses[j.1]
  have hndU := (nodup_optionFinList P.clauses.length).product (nodup_optionFinList Q.clauses.length)
  have hcl : (presSet ∘ fun p : Option (Fin P.clauses.length) × Option (Fin Q.clauses.length) ↦
        (p.1.elim P.defaultClause fun i ↦ P.clauses[i.1]) ⊓
          (p.2.elim Q.defaultClause fun j ↦ Q.clauses[j.1])) =
      interClause αs (presSet P.defaultClause) βs (presSet Q.defaultClause) := by
    ext ⟨_ | i, _ | j⟩ v <;> simp [interClause_def, αs, βs]
  rw [skolemPresentation_eval_eq_skolemDef P, skolemPresentation_eval_eq_skolemDef Q,
    skolemDef_inter_skolemDef hP.1 hQ.1, interSkolemPresentation_def]
  exact eval_sublists_filter_map
    (fun ⟨a, b⟩ ↦ List.mem_product.mpr ⟨mem_optionFinList a, mem_optionFinList b⟩)
    (fun _ _ ↦ isCorrectMatchingList_eq_true_iff.trans mem_correctMatchings_iff.symm) fun L hL ↦ by
      rw [SkolemPresentation.eval_def, List.map_map, hcl, presSet_inf]
      exact skolemDefList_map_eq_skolemDef_equivFin L.toFinset L
        ((List.mem_sublists.mp hL).nodup hndU) (fun _ ↦ List.mem_toFinset.symm) _ _
/-- Syntactic intersection of two `SemiskolemPresentation`s by distributing over disjuncts. -/
def interSemiskolemPresentation (S T : SemiskolemPresentation d) : SemiskolemPresentation d :=
  S.flatMap fun P ↦ T.flatMap fun Q ↦ interSkolemPresentation P Q
lemma interSemiskolemPresentation_def (S T : SemiskolemPresentation d) :
    interSemiskolemPresentation S T =
      S.flatMap fun P ↦ T.flatMap fun Q ↦ interSkolemPresentation P Q := by rfl
/-- `interSemiskolemPresentation` preserves well-formedness. -/
theorem isWellFormed_interSemiskolemPresentation {S T : SemiskolemPresentation d}
    (hS : SemiskolemPresentation.IsWellFormed S) (hT : SemiskolemPresentation.IsWellFormed T) :
    SemiskolemPresentation.IsWellFormed (interSemiskolemPresentation S T) := by
  rw [SemiskolemPresentation.isWellFormed_iff]; intro R hR
  simp only [interSemiskolemPresentation_def, List.mem_flatMap] at hR
  obtain ⟨P, hP, Q, hQ, hR⟩ := hR
  exact isWellFormed_interSkolemPresentation (hS P hP) (hT Q hQ) R hR
/-- `interSemiskolemPresentation S T` evaluates to the intersection of `S` and `T`. -/
theorem eval_interSemiskolemPresentation {S T : SemiskolemPresentation d}
    (hS : SemiskolemPresentation.IsWellFormed S) (hT : SemiskolemPresentation.IsWellFormed T) :
    SemiskolemPresentation.eval (interSemiskolemPresentation S T) =
      SemiskolemPresentation.eval S ∩ SemiskolemPresentation.eval T := by
  rw [interSemiskolemPresentation_def, SemiskolemPresentation.eval_flatMap]
  ext w; simp only [SemiskolemPresentation.eval_flatMap, Set.mem_iUnion, Set.mem_inter_iff]
  refine ⟨fun ⟨P, hP, Q, hQ, hw⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · rw [eval_interSkolemPresentation (hS P hP) (hT Q hQ)] at hw
    exact ⟨SemiskolemPresentation.mem_eval_iff.mpr ⟨P, hP, hw.1⟩,
      SemiskolemPresentation.mem_eval_iff.mpr ⟨Q, hQ, hw.2⟩⟩
  · obtain ⟨P, hP, hwP⟩ := SemiskolemPresentation.mem_eval_iff.mp h1
    obtain ⟨Q, hQ, hwQ⟩ := SemiskolemPresentation.mem_eval_iff.mp h2
    exact ⟨P, hP, Q, hQ, (eval_interSkolemPresentation (hS P hP) (hT Q hQ)).symm ▸ ⟨hwP, hwQ⟩⟩
/-- Syntactic complement of a `SkolemPresentation` via Hall-marriage witness presentations. -/
def complSkolemPresentation (P : SkolemPresentation d) : SemiskolemPresentation d :=
  let n := P.clauses.length; let subs := (List.finRange n).sublists
  ⟨List.replicate (n + 1) P.defaultClause.not, ⊤⟩ :: (((List.range (n + 1)).flatMap fun k ↦
      (subs.filter fun I ↦ decide (I.length = n - k + 1)).map fun I ↦ ⟨List.replicate k
        (P.defaultClause.not ⊓ (I.map fun i ↦ (P.clauses[i.1]).not).foldr (· ⊓ ·) ⊤), ⊤⟩) ++
    (subs.flatMap fun I ↦ let γ := (I.map fun i ↦ P.clauses[i.1]).foldr (· ⊔ ·) ⊥
      (List.range I.length).map fun k ↦ ⟨List.replicate k γ, γ.not⟩))
lemma complSkolemPresentation_def (P : SkolemPresentation d) :
    complSkolemPresentation P = (let n := P.clauses.length; let subs := (List.finRange n).sublists
      ⟨List.replicate (n + 1) P.defaultClause.not, ⊤⟩ :: (((List.range (n + 1)).flatMap fun k ↦
          (subs.filter fun I ↦ decide (I.length = n - k + 1)).map fun I ↦ ⟨List.replicate k
            (P.defaultClause.not ⊓ (I.map fun i ↦ (P.clauses[i.1]).not).foldr (· ⊓ ·) ⊤), ⊤⟩) ++
        (subs.flatMap fun I ↦ let γ := (I.map fun i ↦ P.clauses[i.1]).foldr (· ⊔ ·) ⊥
          (List.range I.length).map fun k ↦ ⟨List.replicate k γ, γ.not⟩))) := by rfl
private lemma presSet_complBeta (P : SkolemPresentation d) (I : List (Fin P.clauses.length)) :
    presSet (P.defaultClause.not ⊓ (I.map fun i ↦ (P.clauses[i.1]).not).foldr (· ⊓ ·) ⊤) =
      complBeta (fun i : Fin P.clauses.length ↦ presSet P.clauses[i.1])
        (presSet P.defaultClause) I.toFinset := by
  ext v; simp [Language.BoundedFormula.realize_foldr_inf]
private lemma presSet_complGamma (P : SkolemPresentation d) (I : List (Fin P.clauses.length)) :
    presSet ((I.map fun i ↦ P.clauses[i.1]).foldr (· ⊔ ·) ⊥) =
      complGamma (fun i : Fin P.clauses.length ↦ presSet P.clauses[i.1]) I.toFinset := by
  ext v; simp [Language.BoundedFormula.realize_foldr_sup]
/-- `complSkolemPresentation` preserves well-formedness. -/
theorem isWellFormed_complSkolemPresentation {P : SkolemPresentation d}
    (hP : P.IsWellFormed) : SemiskolemPresentation.IsWellFormed (complSkolemPresentation P) := by
  rw [SemiskolemPresentation.isWellFormed_iff]; intro R hR
  simp only [complSkolemPresentation_def, List.mem_cons, List.mem_append, List.mem_flatMap,
    List.mem_map, List.mem_filter, decide_eq_true_eq] at hR
  rcases hR with rfl | ⟨_, _, _, _, rfl⟩ | ⟨I, _, _, _, rfl⟩
  · exact ⟨by simp, fun ψ hψ ↦ by rw [List.eq_of_mem_replicate hψ]; simp [hP.1]⟩
  · exact ⟨by simp, fun ψ hψ ↦ by rw [List.eq_of_mem_replicate hψ]; simp [hP.1]⟩
  · have h0not : (0 : Fin d → ℕ) ∉ presSet ((I.map fun i ↦ P.clauses[i.1]).foldr (· ⊔ ·) ⊥) := by
      rw [presSet_complGamma, mem_complGamma_iff]
      exact fun ⟨i, _, hi⟩ ↦ hP.2 P.clauses[i.1] (List.getElem_mem i.2) hi
    exact ⟨by simpa using h0not, fun ψ hψ ↦ by rwa [List.eq_of_mem_replicate hψ]⟩
/-- `complSkolemPresentation P` evaluates to `(P.eval)ᶜ` on well-formed inputs. -/
theorem eval_complSkolemPresentation {P : SkolemPresentation d} (hP : P.IsWellFormed) :
    SemiskolemPresentation.eval (complSkolemPresentation P) = (P.eval)ᶜ := by
  have hnd := List.nodup_finRange P.clauses.length
  have hlen : ∀ {I}, I ∈ (List.finRange P.clauses.length).sublists → I.toFinset.card = I.length :=
    fun hIs ↦ List.toFinset_card_of_nodup ((List.mem_sublists.mp hIs).nodup hnd)
  rw [skolemPresentation_eval_eq_skolemDef P,
    compl_skolemDef_eq_union hP.1 (fun i ↦ hP.2 _ (List.getElem_mem i.2)),
    complSkolemPresentation_def, SemiskolemPresentation.eval_cons,
    SemiskolemPresentation.eval_append, ← Set.union_assoc]
  congr 1
  · rw [complSetA_def]; congr 1
    · simp [SkolemPresentation.eval_def, List.map_replicate]
    · ext w; simp only [SemiskolemPresentation.eval_flatMap, Set.mem_iUnion, List.mem_range,
        SemiskolemPresentation.mem_eval_iff, List.mem_map, List.mem_filter, decide_eq_true_eq,
        exists_exists_and_eq_and, SkolemPresentation.eval_def, List.map_replicate,
        presSet_complBeta, presSet_top, skolemDefList_replicate, Finset.mem_range,
        Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨k, hk, I, ⟨hIs, hIl⟩, hw⟩ ↦ ⟨k, hk, I.toFinset, (hlen hIs).trans hIl, hw⟩,
        fun ⟨k, hk, J, hJc, hw⟩ ↦ ?_⟩
      obtain ⟨I, hIs, hIf⟩ := exists_mem_sublists_toFinset_eq List.mem_finRange J
      exact ⟨k, hk, I, ⟨hIs, by rw [← hlen hIs, hIf]; exact hJc⟩, hIf.symm ▸ hw⟩
  · rw [complSetB_def]; ext w
    simp only [SemiskolemPresentation.eval_flatMap, Set.mem_iUnion,
      SemiskolemPresentation.mem_eval_iff, List.mem_map, List.mem_range, exists_exists_and_eq_and,
      SkolemPresentation.eval_def, List.map_replicate, presSet_not, presSet_complGamma,
      skolemDefList_replicate, Finset.mem_univ, Finset.mem_range, exists_true_left]
    refine ⟨fun ⟨I, hIs, k, hk, hw⟩ ↦ ⟨I.toFinset, k, by rwa [hlen hIs], hw⟩,
      fun ⟨J, k, hk, hw⟩ ↦ ?_⟩
    obtain ⟨I, hIs, hIf⟩ := exists_mem_sublists_toFinset_eq List.mem_finRange J
    exact ⟨I, hIs, k, by rwa [← hlen hIs, hIf], hIf.symm ▸ hw⟩
/-- Syntactic complement of a `SemiskolemPresentation` via De Morgan intersection. -/
def complSemiskolemPresentation (S : SemiskolemPresentation d) : SemiskolemPresentation d :=
  S.foldr (fun P acc ↦ interSemiskolemPresentation (complSkolemPresentation P) acc) [⟨[], ⊤⟩]
lemma complSemiskolemPresentation_def (S : SemiskolemPresentation d) :
    complSemiskolemPresentation S =
      S.foldr (fun P acc ↦ interSemiskolemPresentation (complSkolemPresentation P) acc)
        [⟨[], ⊤⟩] := by rfl
/-- `complSemiskolemPresentation` preserves well-formedness. -/
theorem isWellFormed_complSemiskolemPresentation {S : SemiskolemPresentation d}
    (hS : SemiskolemPresentation.IsWellFormed S) :
    SemiskolemPresentation.IsWellFormed (complSemiskolemPresentation S) := by
  induction S with
  | nil => simp [complSemiskolemPresentation_def]
  | cons P L ih =>
    rw [complSemiskolemPresentation_def, List.foldr_cons, ← complSemiskolemPresentation_def]
    exact isWellFormed_interSemiskolemPresentation
      (isWellFormed_complSkolemPresentation (hS P List.mem_cons_self))
      (ih fun Q hQ ↦ hS Q (List.mem_cons_of_mem P hQ))
/-- `complSemiskolemPresentation S` evaluates to `(SemiskolemPresentation.eval S)ᶜ`. -/
theorem eval_complSemiskolemPresentation {S : SemiskolemPresentation d}
    (hS : SemiskolemPresentation.IsWellFormed S) :
    SemiskolemPresentation.eval (complSemiskolemPresentation S) =
      (SemiskolemPresentation.eval S)ᶜ := by
  induction S with
  | nil =>
    rw [complSemiskolemPresentation_def, List.foldr_nil, SemiskolemPresentation.eval_cons,
      SemiskolemPresentation.eval_nil, Set.union_empty, Set.compl_empty,
      SkolemPresentation.eval_def]
    ext w; simp [mem_skolemDefZero_iff (Set.mem_univ (0 : Fin d → ℕ))]
  | cons P L ih =>
    have hP := hS P List.mem_cons_self
    have hL : SemiskolemPresentation.IsWellFormed L := fun Q hQ ↦ hS Q (List.mem_cons_of_mem P hQ)
    rw [complSemiskolemPresentation_def, List.foldr_cons, ← complSemiskolemPresentation_def,
      eval_interSemiskolemPresentation (isWellFormed_complSkolemPresentation hP)
        (isWellFormed_complSemiskolemPresentation hL),
      eval_complSkolemPresentation hP, ih hL, SemiskolemPresentation.eval_cons, Set.compl_union]
/-- Bounded `Language.presburger` formula expressing $\bigwedge_{k < d} x_k = 0$. -/
def isZeroVecFormula (d : ℕ) : Language.presburger.BoundedFormula Empty d :=
  ((List.finRange d).map fun k : Fin d ↦
    ((&k : Language.presburger.Term (Empty ⊕ Fin d)).bdEqual 0)).foldr (· ⊓ ·) ⊤
lemma isZeroVecFormula_def (d : ℕ) : isZeroVecFormula d = ((List.finRange d).map fun k : Fin d ↦
    ((&k : Language.presburger.Term (Empty ⊕ Fin d)).bdEqual 0)).foldr (· ⊓ ·) ⊤ := by rfl
/-- `isZeroVecFormula d` defines the singleton $\{\mathbf{0}\} \subseteq \mathbb{N}^d$. -/
@[simp, grind =] theorem presSet_isZeroVecFormula (d : ℕ) : presSet (isZeroVecFormula d) = {0} := by
  ext v; simp [isZeroVecFormula_def, Language.BoundedFormula.realize_foldr_inf, funext_iff]
/-- Syntactic projection of `SkolemPresentation (d + 1)` along `Fin.last d`. -/
def projLastSkolemPresentation (P : SkolemPresentation (d + 1)) : SemiskolemPresentation d :=
  let n := P.clauses.length
  (((List.finRange n).sublists).filter fun J ↦ (List.finRange n).all fun i ↦
      decide (i ∈ J) || Language.presburger.evalBoundedFormula (P.clauses[i.1]).ex 0).map fun J ↦
    ⟨J.map fun j ↦ (P.clauses[j.1]).ex ⊓ (isZeroVecFormula d).not, P.defaultClause.ex⟩
lemma projLastSkolemPresentation_def (P : SkolemPresentation (d + 1)) :
    projLastSkolemPresentation P = (let n := P.clauses.length
      (((List.finRange n).sublists).filter fun J ↦ (List.finRange n).all fun i ↦
        decide (i ∈ J) || Language.presburger.evalBoundedFormula (P.clauses[i.1]).ex 0).map fun J ↦
        ⟨J.map fun j ↦ (P.clauses[j.1]).ex ⊓ (isZeroVecFormula d).not,
          P.defaultClause.ex⟩) := by rfl
/-- `projLastSkolemPresentation` preserves well-formedness. -/
theorem isWellFormed_projLastSkolemPresentation {P : SkolemPresentation (d + 1)}
    (hP : P.IsWellFormed) : SemiskolemPresentation.IsWellFormed (projLastSkolemPresentation P) := by
  rw [SemiskolemPresentation.isWellFormed_iff]; intro R hR; obtain ⟨J, _, rfl⟩ := List.mem_map.mp hR
  rw [SkolemPresentation.isWellFormed_iff, presSet_ex]
  refine ⟨mem_projSet_iff.mpr ⟨0, hP.1, projVec_zero (Fin.last d)⟩, fun ψ hψ ↦ ?_⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hψ; simp
/-- `projLastSkolemPresentation P` evaluates to `projSet (Fin.last d) P.eval` on well-formed `P`. -/
theorem eval_projLastSkolemPresentation {P : SkolemPresentation (d + 1)} (hP : P.IsWellFormed) :
    SemiskolemPresentation.eval (projLastSkolemPresentation P) = projSet (Fin.last d) P.eval := by
  let αs : Fin P.clauses.length → Set (Fin (d + 1) → ℕ) := fun i ↦ presSet P.clauses[i.1]
  let f : Fin P.clauses.length → Set (Fin d → ℕ) := fun j ↦ projSet (Fin.last d) (αs j) \ {0}
  have hnd := List.nodup_finRange P.clauses.length
  rw [skolemPresentation_eval_eq_skolemDef P,
    projSet_skolemDef_eq_biUnion (Fin.last d) hP.1,
    projLastSkolemPresentation_def]
  refine eval_sublists_filter_map List.mem_finRange (fun J _ ↦ ?_) fun J hJ ↦ ?_
  · simp only [List.all_eq_true, List.mem_finRange, Bool.or_eq_true, decide_eq_true_eq,
      Language.presburger.evalBoundedFormula_eq_true_iff, ← mem_presSet_iff, presSet_ex,
      true_implies, mem_validProjSubsets_iff, List.mem_toFinset]
    exact forall_congr' fun _ ↦ Decidable.or_iff_not_imp_left
  · rw [SkolemPresentation.eval_def, List.map_map, show (presSet ∘ fun j : Fin P.clauses.length ↦
          (P.clauses[j.1]).ex ⊓ (isZeroVecFormula d).not) = f from
        funext fun j ↦ by simp [f, αs, presSet_ex, Set.sdiff_eq], presSet_ex,
      skolemDefList_map_eq_skolemDef_equivFin J.toFinset J
        ((List.mem_sublists.mp hJ).nodup hnd) (fun _ ↦ List.mem_toFinset.symm),
      skolemDefList_map_eq_skolemDef_equivFin J.toFinset (J.toFinset.sort (· ≤ ·))
        (J.toFinset.sort_nodup (· ≤ ·)) (fun _ ↦ J.toFinset.mem_sort (· ≤ ·))]
/-- Syntactic projection of a `SemiskolemPresentation (d + 1)` along `Fin.last d`. -/
def projLastSemiskolemPresentation (S : SemiskolemPresentation (d + 1)) :
    SemiskolemPresentation d := S.flatMap projLastSkolemPresentation
lemma projLastSemiskolemPresentation_def (S : SemiskolemPresentation (d + 1)) :
    projLastSemiskolemPresentation S = S.flatMap projLastSkolemPresentation := by rfl
/-- `projLastSemiskolemPresentation` preserves well-formedness. -/
theorem isWellFormed_projLastSemiskolemPresentation {S : SemiskolemPresentation (d + 1)}
    (hS : SemiskolemPresentation.IsWellFormed S) :
    SemiskolemPresentation.IsWellFormed (projLastSemiskolemPresentation S) := by
  rw [SemiskolemPresentation.isWellFormed_iff]; intro R hR
  obtain ⟨P, hP, hR⟩ := List.mem_flatMap.mp hR
  exact isWellFormed_projLastSkolemPresentation (hS P hP) R hR
/-- `projLastSemiskolemPresentation S` evaluates to `projSet (Fin.last d)` of `S`. -/
theorem eval_projLastSemiskolemPresentation {S : SemiskolemPresentation (d + 1)}
    (hS : SemiskolemPresentation.IsWellFormed S) :
    SemiskolemPresentation.eval (projLastSemiskolemPresentation S) =
      projSet (Fin.last d) (SemiskolemPresentation.eval S) := by
  induction S with
  | nil => simp [projLastSemiskolemPresentation_def]
  | cons P L ih =>
    rw [projLastSemiskolemPresentation_def, List.flatMap_cons, ← projLastSemiskolemPresentation_def,
      SemiskolemPresentation.eval_append, SemiskolemPresentation.eval_cons, projSet_union,
      eval_projLastSkolemPresentation (hS P List.mem_cons_self),
      ih fun Q hQ ↦ hS Q (List.mem_cons_of_mem P hQ)]

/-! ## Section 3: Constructive Formula Compiler -/

/-- Effective compiler translating bounded `mulLanguage` formulas into `SemiskolemPresentation`. -/
def compileBoundedFormula : ∀ {k : ℕ}, mulLanguage.BoundedFormula Empty k → SemiskolemPresentation k
  | _, .falsum => []
  | _, .equal t₁ t₂ => compileTermEq t₁ t₂
  | _, .rel R _ => Empty.elim R
  | _, .imp φ₁ φ₂ =>
      complSemiskolemPresentation (compileBoundedFormula φ₁) ++ compileBoundedFormula φ₂
  | _, .all ψ => complSemiskolemPresentation
      (projLastSemiskolemPresentation (complSemiskolemPresentation (compileBoundedFormula ψ)))
@[simp, grind =] lemma compileBoundedFormula_falsum :
    compileBoundedFormula (.falsum : mulLanguage.BoundedFormula Empty d) = [] := by rfl
@[simp, grind =] lemma compileBoundedFormula_equal (t₁ t₂ : mulLanguage.Term (Empty ⊕ Fin d)) :
    compileBoundedFormula (t₁.bdEqual t₂) = compileTermEq t₁ t₂ := by rfl
@[simp, grind =] lemma compileBoundedFormula_imp (φ₁ φ₂ : mulLanguage.BoundedFormula Empty d) :
    compileBoundedFormula (φ₁.imp φ₂) =
      complSemiskolemPresentation (compileBoundedFormula φ₁) ++ compileBoundedFormula φ₂ := by rfl
@[simp, grind =] lemma compileBoundedFormula_all (ψ : mulLanguage.BoundedFormula Empty (d + 1)) :
    compileBoundedFormula ψ.all = complSemiskolemPresentation
      (projLastSemiskolemPresentation (complSemiskolemPresentation (compileBoundedFormula ψ))) := by
  rfl
/-- `compileBoundedFormula φ` is always well-formed. -/
theorem isWellFormed_compileBoundedFormula (φ : mulLanguage.BoundedFormula Empty d) :
    SemiskolemPresentation.IsWellFormed (compileBoundedFormula φ) := by
  induction φ with
  | falsum => simp
  | equal t₁ t₂ => exact isWellFormed_compileTermEq t₁ t₂
  | rel R _ => exact Empty.elim R
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rw [compileBoundedFormula_imp, SemiskolemPresentation.isWellFormed_iff]; intro P hP
    exact (List.mem_append.mp hP).elim (isWellFormed_complSemiskolemPresentation ih₁ P) (ih₂ P)
  | all ψ ih =>
    exact isWellFormed_complSemiskolemPresentation
      (isWellFormed_projLastSemiskolemPresentation (isWellFormed_complSemiskolemPresentation ih))
/-- `compileBoundedFormula φ` evaluates to the exact realization set of `φ` in `ℕ+`. -/
theorem eval_compileBoundedFormula (φ : mulLanguage.BoundedFormula Empty d) :
    SemiskolemPresentation.eval (compileBoundedFormula φ) =
      {w : Fin d → ℕ+ | φ.Realize Empty.elim w} := by
  induction φ with
  | falsum => ext w; simp [Language.BoundedFormula.Realize]
  | equal t₁ t₂ => exact eval_compileTermEq t₁ t₂
  | rel R _ => exact Empty.elim R
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rw [compileBoundedFormula_imp, SemiskolemPresentation.eval_append,
      eval_complSemiskolemPresentation (isWellFormed_compileBoundedFormula φ₁), ih₁, ih₂]
    ext w; simp [imp_iff_not_or]
  | all ψ ih =>
    have hw := isWellFormed_compileBoundedFormula ψ
    rw [compileBoundedFormula_all, eval_complSemiskolemPresentation
        (isWellFormed_projLastSemiskolemPresentation (isWellFormed_complSemiskolemPresentation hw)),
      eval_projLastSemiskolemPresentation (isWellFormed_complSemiskolemPresentation hw),
      eval_complSemiskolemPresentation hw, ih, realize_all_eq_compl_projSet_compl]
/-- Effective compiler translating `mulLanguage.Formula (Fin d)` into `SemiskolemPresentation`. -/
def compileFormula (φ : mulLanguage.Formula (Fin d)) : SemiskolemPresentation d :=
  compileBoundedFormula (Language.BoundedFormula.relabel Sum.inr φ)
lemma compileFormula_def (φ : mulLanguage.Formula (Fin d)) :
    compileFormula φ = compileBoundedFormula (Language.BoundedFormula.relabel Sum.inr φ) := by rfl
/-- `compileFormula φ` is always well-formed. -/
theorem isWellFormed_compileFormula (φ : mulLanguage.Formula (Fin d)) :
    SemiskolemPresentation.IsWellFormed (compileFormula φ) := isWellFormed_compileBoundedFormula _
/-- `compileFormula φ` evaluates to the exact realization set of `φ` in `ℕ+`. -/
theorem eval_compileFormula (φ : mulLanguage.Formula (Fin d)) :
    SemiskolemPresentation.eval (compileFormula φ) = {w : Fin d → ℕ+ | φ.Realize w} := by
  rw [compileFormula_def, eval_compileBoundedFormula]
  ext w; simp only [Set.mem_ofPred_eq, Language.Formula.realize_relabel_sumInr]

/-! ## Section 4: Executable Membership and Sentence Decision Procedure -/

private def primeSupportList (w : Fin d → ℕ+) : List (primeSupport w) :=
  ((List.finRange d).flatMap fun i ↦ (w i : ℕ).primeFactorsList).filterMap fun q ↦
    if hq : q.Prime then let p : Nat.Primes := ⟨q, hq⟩
      if hm : ((List.finRange d).any fun i ↦ decide (valNat p (w i) ≠ 0)) = true then
        some ⟨p, mem_primeSupport_iff.mpr fun h0 ↦ by
          obtain ⟨i, _, hi⟩ := List.any_eq_true.mp hm; have h0i := congrFun h0 i
          rw [valVec_apply, Pi.zero_apply] at h0i; exact of_decide_eq_true hi h0i⟩
      else none
    else none
private lemma mem_primeSupportList {w : Fin d → ℕ+} (s : primeSupport w) :
    s ∈ primeSupportList w := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (mem_primeSupport_iff.mp s.2)
  rw [valVec_apply, Pi.zero_apply] at hi
  have hdvd : (s.1 : ℕ) ∣ (w i : ℕ) := by
    simpa only [pow_one, PNat.dvd_iff, Nat.Primes.coe_pnat_nat] using
      (pow_dvd_iff_le_valNat s.1 (w i) 1).mpr (Nat.pos_of_ne_zero hi)
  have hany : ((List.finRange d).any fun j ↦ decide (valNat s.1 (w j) ≠ 0)) = true :=
    List.any_eq_true.mpr ⟨i, List.mem_finRange i, decide_eq_true hi⟩
  rw [primeSupportList, List.mem_filterMap]
  refine ⟨(s.1 : ℕ), List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
    (Nat.mem_primeFactorsList (w i).ne_zero).mpr ⟨s.1.prop, hdvd⟩⟩, ?_⟩
  have hq := s.1.prop; have hs : (⟨(s.1 : ℕ), hq⟩ : Nat.Primes) = s.1 := Subtype.ext rfl
  simp only [hq, ↓reduceDIte]; simp only [hs, hany, ↓reduceDIte]
/-- Executable Boolean membership test for `w ∈ P.eval` via finite bipartite matchings. -/
def decideMemSkolemPresentation (P : SkolemPresentation d) (w : Fin d → ℕ+) : Bool :=
  let supList := primeSupportList w; let idxList := List.finRange P.clauses.length
  let edges := (supList ×ˢ idxList).filter fun e ↦
    Language.presburger.evalBoundedFormula P.clauses[e.2.1] (valVec e.1.1 w)
  let matchings := edges.sublists.filter fun L ↦ L.all fun e₁ ↦ L.all fun e₂ ↦
    decide ((e₁.1.1 : ℕ) = (e₂.1.1 : ℕ) → e₁.2 = e₂.2) &&
      decide (e₁.2 = e₂.2 → (e₁.1.1 : ℕ) = (e₂.1.1 : ℕ))
  (matchings.any fun L ↦ supList.all fun p ↦
      Language.presburger.evalBoundedFormula P.defaultClause (valVec p.1 w) ||
        L.any fun e ↦ decide ((e.1.1 : ℕ) = (p.1 : ℕ))) &&
    (matchings.any fun L ↦ idxList.all fun i ↦ L.any fun e ↦ decide (e.2 = i))
/-- On well-formed presentations, `decideMemSkolemPresentation P w` decides `w ∈ P.eval`. -/
theorem decideMemSkolemPresentation_eq_true_iff {P : SkolemPresentation d}
    (hP : P.IsWellFormed) (w : Fin d → ℕ+) :
    decideMemSkolemPresentation P w = true ↔ w ∈ P.eval := by
  classical
  let αs : Fin P.clauses.length → Set (Fin d → ℕ) := fun i ↦ presSet P.clauses[i.1]
  let G := valBipartiteGraph αs w
  let edges := (primeSupportList w ×ˢ List.finRange P.clauses.length).filter fun e ↦
    Language.presburger.evalBoundedFormula P.clauses[e.2.1] (valVec e.1.1 w)
  have hmem_edges : ∀ e : primeSupport w × Fin P.clauses.length, e ∈ edges ↔ e ∈ G.edgeSet := by
    rintro ⟨p, i⟩
    simp [edges, G, αs, mem_primeSupportList, BipartiteGraph.mem_edgeSet_iff, valBipartiteGraph_adj]
  let isMatchL : List (primeSupport w × Fin P.clauses.length) → Bool := fun L ↦
    L.all fun e₁ ↦ L.all fun e₂ ↦ decide ((e₁.1.1 : ℕ) = (e₂.1.1 : ℕ) → e₁.2 = e₂.2) &&
      decide (e₁.2 = e₂.2 → (e₁.1.1 : ℕ) = (e₂.1.1 : ℕ))
  have hmatchL : ∀ {L}, L ∈ edges.sublists → (isMatchL L = true ↔ G.IsMatching {e | e ∈ L}) := by
    intro L hLs; have hsub : {e | e ∈ L} ⊆ G.edgeSet := fun e he ↦
      (hmem_edges e).mp ((List.mem_sublists.mp hLs).subset he)
    simp only [isMatchL, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      BipartiteGraph.isMatching_def, hsub, true_and, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨fun _ _ _ h₁ h₂ ↦ (h _ h₁ _ h₂).1 rfl,
        fun _ _ _ h₁ h₂ ↦ Subtype.ext (Subtype.ext ((h _ h₁ _ h₂).2 rfl))⟩,
      fun ⟨hL, hR⟩ ⟨s₁, _⟩ h₁ ⟨s₂, _⟩ h₂ ↦
        ⟨fun hs ↦ hL (by rwa [← (Subtype.ext (Subtype.ext hs) : s₁ = s₂)]) h₂,
          fun ht ↦ congrArg (fun p : primeSupport w ↦ (p.1 : ℕ))
            (hR h₁ (by dsimp at ht; rwa [ht]))⟩⟩
  have hex_matching : ∀ Q : Set (primeSupport w × Fin P.clauses.length) → Prop,
      (∃ L ∈ edges.sublists.filter isMatchL, Q {e | e ∈ L}) ↔ ∃ M, G.IsMatching M ∧ Q M := by
    refine fun Q ↦ ⟨fun ⟨L, hL, hQ⟩ ↦ ⟨{e | e ∈ L},
        (hmatchL (List.mem_filter.mp hL).1).mp (List.mem_filter.mp hL).2, hQ⟩, fun ⟨M, hM, hQ⟩ ↦ ?_⟩
    let L := edges.filter (· ∈ M)
    have hLs : L ∈ edges.sublists := List.mem_sublists.mpr List.filter_sublist
    have hLM : {e | e ∈ L} = M := Set.ext fun e ↦ by
      simpa only [L, Set.mem_ofPred_eq, List.mem_filter, decide_eq_true_eq, hmem_edges] using
        ⟨And.right, fun he ↦ ⟨hM.subset_edgeSet he, he⟩⟩
    exact ⟨L, List.mem_filter.mpr ⟨hLs, (hmatchL hLs).mpr (hLM ▸ hM)⟩, hLM.symm ▸ hQ⟩
  rw [skolemPresentation_eval_eq_skolemDef P,
    mem_skolemDef_iff_matchings hP.1 (fun i ↦ hP.2 _ (List.getElem_mem i.2)),
    decideMemSkolemPresentation]; simp only [Bool.and_eq_true, List.any_eq_true]
  refine and_congr ?_ ?_
  · refine (exists_congr fun L ↦ and_congr_right fun _ ↦ ?_).trans (hex_matching fun M ↦
      BipartiteGraph.CoversTop M (nonDefaultPrimes (presSet P.defaultClause) w))
    simp only [List.all_eq_true, mem_primeSupportList, Bool.or_eq_true,
      Language.presburger.evalBoundedFormula_eq_true_iff, ← mem_presSet_iff, List.any_eq_true,
      decide_eq_true_eq, true_implies, BipartiteGraph.coversTop_def, mem_nonDefaultPrimes_iff,
      Set.mem_ofPred_eq]
    exact forall_congr' fun p ↦ or_iff_not_imp_left.trans (imp_congr_right fun _ ↦
      ⟨fun ⟨⟨p', i⟩, hm, heq⟩ ↦ ⟨i, by rwa [← (Subtype.ext (Subtype.ext heq) : p' = p)]⟩,
        fun ⟨i, hm⟩ ↦ ⟨(p, i), hm, rfl⟩⟩)
  · refine (exists_congr fun L ↦ and_congr_right fun _ ↦ ?_).trans
      (hex_matching fun M ↦ BipartiteGraph.CoversBot M Set.univ)
    simp only [List.all_eq_true, List.mem_finRange, List.any_eq_true, decide_eq_true_eq,
      true_implies, BipartiteGraph.coversBot_def, Set.mem_univ, Set.mem_ofPred_eq]
    exact forall_congr' fun i ↦ ⟨fun ⟨⟨p, j⟩, hm, hj⟩ ↦ ⟨p, by dsimp at hj; rwa [← hj]⟩,
      fun ⟨p, hm⟩ ↦ ⟨(p, i), hm, rfl⟩⟩
/-- Executable Boolean evaluator deciding `ψ.Realize Empty.elim a` in Skolem arithmetic. -/
def decideRealizeBoundedFormula (ψ : mulLanguage.BoundedFormula Empty d) (a : Fin d → ℕ+) : Bool :=
  (compileBoundedFormula ψ).any fun P ↦ decideMemSkolemPresentation P a
lemma decideRealizeBoundedFormula_def (ψ : mulLanguage.BoundedFormula Empty d) (a : Fin d → ℕ+) :
    decideRealizeBoundedFormula ψ a =
      (compileBoundedFormula ψ).any fun P ↦ decideMemSkolemPresentation P a := by rfl
/-- `decideRealizeBoundedFormula ψ a` is `true` iff `ψ.Realize Empty.elim a` holds in `ℕ+`. -/
@[simp, grind =] theorem decideRealizeBoundedFormula_eq_true_iff
    (ψ : mulLanguage.BoundedFormula Empty d) (a : Fin d → ℕ+) :
    decideRealizeBoundedFormula ψ a = true ↔ ψ.Realize Empty.elim a := by
  have hwf := isWellFormed_compileBoundedFormula ψ
  rw [decideRealizeBoundedFormula_def, List.any_eq_true]
  refine (exists_congr fun P ↦ and_congr_right fun hP ↦
    decideMemSkolemPresentation_eq_true_iff (hwf P hP) a).trans ?_
  rw [← SemiskolemPresentation.mem_eval_iff, eval_compileBoundedFormula, Set.mem_ofPred_eq]
/-- Executable Boolean evaluator deciding `ψ.Realize a` in Skolem arithmetic. -/
def decideRealizeFormula (ψ : mulLanguage.Formula (Fin d)) (a : Fin d → ℕ+) : Bool :=
  decideRealizeBoundedFormula (Language.BoundedFormula.relabel Sum.inr ψ) a
lemma decideRealizeFormula_def (ψ : mulLanguage.Formula (Fin d)) (a : Fin d → ℕ+) :
    decideRealizeFormula ψ a =
      decideRealizeBoundedFormula (Language.BoundedFormula.relabel Sum.inr ψ) a := by rfl
/-- `decideRealizeFormula ψ a` is `true` iff `ψ.Realize a` holds in `ℕ+`. -/
@[simp, grind =] theorem decideRealizeFormula_eq_true_iff
    (ψ : mulLanguage.Formula (Fin d)) (a : Fin d → ℕ+) :
    decideRealizeFormula ψ a = true ↔ ψ.Realize a := by
  rw [decideRealizeFormula_def, decideRealizeBoundedFormula_eq_true_iff,
    Language.Formula.realize_relabel_sumInr]
/-- At $d = 0$, `P.eval = topSet0` iff all clauses define `Set.univ`. -/
theorem skolemPresentation0_eval_eq_topSet0_iff_forall_univ (P : SkolemPresentation 0) :
    P.eval = topSet0 ↔ ∀ ψ ∈ P.clauses, presSet ψ = Set.univ := by
  rw [skolemPresentation_eval_eq_skolemDef P, topSet0_eq_univ]
  refine ⟨fun heval ψ hψ ↦ ?_, fun hall ↦ ?_⟩
  · obtain ⟨ps, _, hvs, _⟩ := mem_skolemDef_iff_valVec.mp (heval.symm ▸ Set.mem_univ emptyTuple)
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hψ; ext v; simpa only [Set.mem_univ, iff_true,
      Subsingleton.elim v (valVec (ps ⟨k, hk⟩) emptyTuple)] using hvs ⟨k, hk⟩
  · have : Infinite Nat.Primes := Nat.infinite_setOfPred_prime.to_subtype
    let e := Infinite.natEmbedding Nat.Primes
    ext w; simp only [Set.mem_univ, iff_true, mem_skolemDef_iff_valVec]
    exact ⟨fun i ↦ e i, e.injective.comp Fin.val_injective,
      fun i ↦ by rw [hall P.clauses[i.1] (List.getElem_mem i.2)]; trivial,
      fun q _ hne ↦ False.elim (hne (Subsingleton.elim (valVec q w) 0))⟩
/-- For $d = 0$ and well-formed `P : SkolemPresentation 0`, `P.eval = topSet0 ↔ P.clauses = []`. -/
theorem skolemPresentation0_eval_eq_topSet0_iff {P : SkolemPresentation 0} (hP : P.IsWellFormed) :
    P.eval = topSet0 ↔ P.clauses = [] := by
  rw [skolemPresentation0_eval_eq_topSet0_iff_forall_univ]
  refine ⟨fun hall ↦ ?_, fun hnil ψ hψ ↦ by rw [hnil] at hψ; cases hψ⟩
  cases hcl : P.clauses with
  | nil => rfl
  | cons ψ _ => exact False.elim (hP.2 ψ (hcl ▸ List.mem_cons_self)
      ((hall ψ (hcl ▸ List.mem_cons_self)) ▸ trivial))
/-- Executable sentence decision procedure checking for a clause-free disjunct `P.clauses = []`. -/
def decideSentence (σ : mulLanguage.Sentence) : Bool :=
  (compileBoundedFormula σ).any fun P ↦ P.clauses.isEmpty
lemma decideSentence_def (σ : mulLanguage.Sentence) :
    decideSentence σ = (compileBoundedFormula σ).any fun P ↦ P.clauses.isEmpty := by rfl
/-- `decideSentence σ` evaluates to `true` if and only if `ℕ+ ⊨ σ`. -/
@[simp, grind =] theorem decideSentence_eq_true_iff (σ : mulLanguage.Sentence) :
    decideSentence σ = true ↔ ℕ+ ⊨ σ := by
  have hwf := isWellFormed_compileBoundedFormula σ
  have hreal : (ℕ+ ⊨ σ) ↔ emptyTuple ∈ SemiskolemPresentation.eval (compileBoundedFormula σ) := by
    rw [eval_compileBoundedFormula, Set.mem_ofPred_eq, Language.Sentence.Realize,
      Language.Formula.Realize]; exact iff_of_eq (by congr 1 <;> exact Subsingleton.elim _ _)
  have hempty : ∀ S : Set (Fin 0 → ℕ+), emptyTuple ∈ S ↔ S = topSet0 := fun S ↦
    ⟨fun h ↦ topSet0_eq_univ.symm ▸ Set.eq_univ_iff_forall.mpr fun w ↦
        Subsingleton.elim w emptyTuple ▸ h, fun h ↦ h ▸ mem_topSet0 emptyTuple⟩
  rw [hreal, SemiskolemPresentation.mem_eval_iff, decideSentence_def, List.any_eq_true]
  exact exists_congr fun P ↦ and_congr_right fun hP ↦
    List.isEmpty_iff.trans ((skolemPresentation0_eval_eq_topSet0_iff (hwf P hP)).symm.trans
      (hempty P.eval).symm)
/-- `decideSentence σ` evaluates to `true` if and only if `σ ∈ skolemTheory`. -/
theorem decideSentence_eq_true_iff_mem_skolemTheory (σ : mulLanguage.Sentence) :
    decideSentence σ = true ↔ σ ∈ skolemTheory :=
  (decideSentence_eq_true_iff σ).trans (mem_skolemTheory_iff σ).symm
/-- Constructive decidability of `ψ.Realize Empty.elim a` for bounded `mulLanguage` formulas. -/
@[instance_reducible] def decidableRealizeBoundedFormula
    (ψ : mulLanguage.BoundedFormula Empty d) (a : Fin d → ℕ+) :
    Decidable (ψ.Realize Empty.elim a) :=
  decidable_of_iff _ (decideRealizeBoundedFormula_eq_true_iff ψ a)
/-- Constructive decidability of `ψ.Realize a` for `mulLanguage` formulas on `ℕ+`. -/
@[instance_reducible] def decidableRealizeFormula
    (ψ : mulLanguage.Formula (Fin d)) (a : Fin d → ℕ+) : Decidable (ψ.Realize a) :=
  decidable_of_iff _ (decideRealizeFormula_eq_true_iff ψ a)
/-- Constructive decidability predicate for membership in `skolemTheory`. -/
@[instance_reducible] def decidableMemSkolemTheory : DecidablePred (· ∈ skolemTheory) := fun σ ↦
  decidable_of_iff _ (decideSentence_eq_true_iff_mem_skolemTheory σ)

end Papers.arxiv_2510_02062
