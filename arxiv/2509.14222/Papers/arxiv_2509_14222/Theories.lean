module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juvenal Murwanashyaka,
   "Friedman's $\mathsf{WD}$ is not parameter-free sequential", arXiv:2509.14222,
   https://arxiv.org/abs/2509.14222. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.SequentialTheory.KripkePlatek
public import PaperLib.SetTheory.CumulativeHierarchy.Reflection

import PaperLib.SetTheory.CumulativeHierarchy.Hereditarily

/-!
# Set-Theoretic Axioms, Direct Sequentiality, and the Automorphism Obstruction

This module formalizes the syntactic set-theoretic axiom systems $\mathsf{AS}$, $\mathsf{WD}$,
$\mathsf{EXT}$, $\mathsf{BU}$, and $\mathsf{BI}$ in `FirstOrder.Language.setTheory`, defines
$1$-direct sequentiality (`IsDirectSequential`) and parameter-free sequentiality
(`IsParameterFreeSequential`), proves that $(V_\omega, \in)$ models $\mathsf{AS}$ and is rigid
under automorphisms while every model of $\mathsf{AS}$ preserves hereditarily finite set
realizations, establishes Friedman's parametric sequentiality of $\mathsf{WD}$ via
$R_p(x, y) \equiv (x \in y \leftrightarrow x \notin p)$, and proves the automorphism-homogeneity
obstruction: any theory possessing a nonempty homogeneous model is not parameter-free sequential.

## Main declarations

- `Papers.arxiv_2509_14222.relStructure`: equips a type with an explicit binary relation as a
  `FirstOrder.Language.setTheory.Structure`.
- `Papers.arxiv_2509_14222.as1Sentence`, `as2Sentence`, `asTheory`: adjunctive set theory
  $\mathsf{AS}$.
- `Papers.arxiv_2509_14222.wSentence`, `dSentence`, `wdTheory`, `extSentence`, `buSentence`,
  `biSentence`, `wdExtTheory`, `wdExtBuBiTheory`: Friedman's $\mathsf{WD}$ together with
  extensionality, binary union, and binary intersection.
- `Papers.arxiv_2509_14222.IsDirectSequential`,
  `Papers.arxiv_2509_14222.IsParameterFreeSequential`,
  `Papers.arxiv_2509_14222.isParameterFreeSequential_asTheory`: parametric and parameter-free
  $1$-direct interpretability of $\mathsf{AS}$ together with the non-vacuity witness for
  $\mathsf{AS}$.
- `Papers.arxiv_2509_14222.hereditarilyFinite_models_asTheory`,
  `Papers.arxiv_2509_14222.RealizesHF`, `Papers.arxiv_2509_14222.RealizesHF.map_equiv`,
  `Papers.arxiv_2509_14222.equiv_eq_refl_stageSubstructure_omega0`: $(V_\omega, \in) \models
  \mathsf{AS}$, automorphism invariance of hereditarily finite realizations, and rigidity of
  $V_\omega$.
- `Papers.arxiv_2509_14222.isDirectSequential_wdTheory`,
  `Papers.arxiv_2509_14222.isDirectSequential_wdExtTheory`,
  `Papers.arxiv_2509_14222.isDirectSequential_wdExtBuBiTheory`: $\mathsf{WD}$,
  $\mathsf{WD} + \mathsf{EXT}$, and $\mathsf{WD} + \mathsf{EXT} + \mathsf{BU} + \mathsf{BI}$ are
  parametrically sequential.
- `Papers.arxiv_2509_14222.homogeneous_self_mem_or_not_self_mem`,
  `Papers.arxiv_2509_14222.not_models_asTheory_of_homogeneous`,
  `Papers.arxiv_2509_14222.not_isParameterFreeSequential_of_homogeneous_model`: self-membership
  dichotomy and the homogeneity obstruction to parameter-free sequentiality.
-/

@[expose] public section

namespace Papers.arxiv_2509_14222

open FirstOrder FirstOrder.Language BoundedFormula FirstOrder.SetTheory

section StructureHelpers

/-- Equips a carrier type `α` with a binary relation `r` as a
`FirstOrder.Language.setTheory.Structure`. -/
@[instance_reducible]
def relStructure {α : Type*} (r : α → α → Prop) : Language.setTheory.Structure α where
  funMap f _ := f.elim
  RelMap | .mem, xs => r (xs 0) (xs 1)

theorem relMap_relStructure {α : Type*} (r : α → α → Prop) (xs : Fin 2 → α) :
    @Structure.RelMap Language.setTheory α (relStructure r) 2 Language.setTheory.memSymb xs ↔
      r (xs 0) (xs 1) :=
  Iff.rfl

private lemma fin_snoc_default1 {α : Type*} (a : α) : Fin.snoc (default : Fin 0 → α) a = ![a] := by
  ext i; fin_cases i; rfl

private lemma fin_snoc_single {α : Type*} (a b : α) : Fin.snoc ![a] b = ![a, b] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_pair {α : Type*} (a b c : α) : Fin.snoc ![a, b] c = ![a, b, c] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_triple {α : Type*} (a b c d : α) :
    Fin.snoc ![a, b, c] d = ![a, b, c, d] := by
  ext i; fin_cases i <;> rfl

private lemma realize_bvar {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (xs : Fin k → M) (i : Fin k) :
    (&i : Language.setTheory.Term (Empty ⊕ Fin k)).realize (Sum.elim Empty.elim xs) = xs i := rfl

private lemma equiv_map_rel_pair {M : Type*} [Language.setTheory.Structure M]
    (G : M ≃[Language.setTheory] M) (x y : M) :
    Structure.RelMap Language.setTheory.memSymb ![G x, G y] ↔
      Structure.RelMap Language.setTheory.memSymb ![x, y] := by
  have hcomp : G ∘ ![x, y] = ![G x, G y] := by
    ext i; fin_cases i <;> rfl
  rw [← hcomp]
  exact G.map_rel Language.setTheory.memSymb ![x, y]

end StructureHelpers

section Axioms

/-- First axiom $\mathsf{AS}_1$ of adjunctive set theory: `∃ x, ∀ y, y ∉ x`. -/
def as1Sentence : Language.setTheory.Sentence :=
  ∃' ∀' ∼(memFormula (&1) (&0))

/-- Second axiom $\mathsf{AS}_2$ (and widening axiom $\mathsf{W}$):
`∀ x y, ∃ z, ∀ u, u ∈ z ↔ (u ∈ x ∨ u = y)`. -/
def as2Sentence : Language.setTheory.Sentence :=
  ∀' ∀' ∃' ∀' (memFormula (&3) (&2) ⇔ (memFormula (&3) (&0) ⊔ (&3 =' &1)))

/-- Adjunctive set theory $\mathsf{AS} = \{\mathsf{AS}_1, \mathsf{AS}_2\}$. -/
def asTheory : Language.setTheory.Theory :=
  {as1Sentence, as2Sentence}

/-- Widening axiom $\mathsf{W}$ of Friedman's $\mathsf{WD}$:
`∀ x y, ∃ z, ∀ u, u ∈ z ↔ (u ∈ x ∨ u = y)`. -/
abbrev wSentence : Language.setTheory.Sentence := as2Sentence

/-- Deletion axiom $\mathsf{D}$ of Friedman's $\mathsf{WD}$:
`∀ x y, ∃ z, ∀ u, u ∈ z ↔ (u ∈ x ∧ u ≠ y)`. -/
def dSentence : Language.setTheory.Sentence :=
  ∀' ∀' ∃' ∀' (memFormula (&3) (&2) ⇔ (memFormula (&3) (&0) ⊓ ∼(&3 =' &1)))

/-- Friedman's theory $\mathsf{WD} = \{\mathsf{W}, \mathsf{D}\}$. -/
def wdTheory : Language.setTheory.Theory :=
  {wSentence, dSentence}

/-- Axiom of extensionality $\mathsf{EXT}$: `∀ x y, (∀ u, u ∈ x ↔ u ∈ y) → x = y`. -/
abbrev extSentence : Language.setTheory.Sentence := kpExtensionality

/-- Binary union axiom $\mathsf{BU}$: `∀ x y, ∃ z, ∀ u, u ∈ z ↔ (u ∈ x ∨ u ∈ y)`. -/
def buSentence : Language.setTheory.Sentence :=
  ∀' ∀' ∃' ∀' (memFormula (&3) (&2) ⇔ (memFormula (&3) (&0) ⊔ memFormula (&3) (&1)))

/-- Binary intersection axiom $\mathsf{BI}$: `∀ x y, ∃ z, ∀ u, u ∈ z ↔ (u ∈ x ∧ u ∈ y)`. -/
def biSentence : Language.setTheory.Sentence :=
  ∀' ∀' ∃' ∀' (memFormula (&3) (&2) ⇔ (memFormula (&3) (&0) ⊓ memFormula (&3) (&1)))

/-- The theory $\mathsf{WD} + \mathsf{EXT}$. -/
def wdExtTheory : Language.setTheory.Theory :=
  wdTheory ∪ {extSentence}

/-- The theory $\mathsf{WD} + \mathsf{EXT} + \mathsf{BU} + \mathsf{BI}$. -/
def wdExtBuBiTheory : Language.setTheory.Theory :=
  wdTheory ∪ {extSentence, buSentence, biSentence}

/-- Semantic characterization of `as1Sentence`. -/
theorem realize_as1Sentence_iff (M : Type*) [Language.setTheory.Structure M] :
    (M ⊨ as1Sentence) ↔
      ∃ x : M, ∀ y : M, ¬ Structure.RelMap Language.setTheory.memSymb ![y, x] := by
  simp only [as1Sentence, Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → M) Empty.elim, BoundedFormula.realize_ex,
    BoundedFormula.realize_all, BoundedFormula.realize_not, realize_memFormula,
    fin_snoc_default1, fin_snoc_single, realize_bvar, Matrix.cons_val_zero,
    Matrix.cons_val_one]

/-- Semantic characterization of `as2Sentence` (and `wSentence`). -/
theorem realize_as2Sentence_iff (M : Type*) [Language.setTheory.Structure M] :
    (M ⊨ as2Sentence) ↔
      ∀ x y : M, ∃ z : M, ∀ u : M,
        Structure.RelMap Language.setTheory.memSymb ![u, z] ↔
          Structure.RelMap Language.setTheory.memSymb ![u, x] ∨ u = y := by
  simp only [as2Sentence, Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → M) Empty.elim, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_sup,
    BoundedFormula.realize_bdEqual, realize_memFormula, fin_snoc_default1, fin_snoc_single,
    fin_snoc_pair, fin_snoc_triple, realize_bvar, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

/-- Semantic characterization of `dSentence`. -/
theorem realize_dSentence_iff (M : Type*) [Language.setTheory.Structure M] :
    (M ⊨ dSentence) ↔
      ∀ x y : M, ∃ z : M, ∀ u : M,
        Structure.RelMap Language.setTheory.memSymb ![u, z] ↔
          Structure.RelMap Language.setTheory.memSymb ![u, x] ∧ u ≠ y := by
  simp only [dSentence, Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → M) Empty.elim, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_memFormula,
    fin_snoc_default1, fin_snoc_single, fin_snoc_pair, fin_snoc_triple, realize_bvar,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]

/-- Semantic characterization of `extSentence`. -/
theorem realize_extSentence_iff (M : Type*) [Language.setTheory.Structure M] :
    (M ⊨ extSentence) ↔
      ∀ x y : M,
        (∀ u : M, Structure.RelMap Language.setTheory.memSymb ![u, x] ↔
          Structure.RelMap Language.setTheory.memSymb ![u, y]) → x = y := by
  simp only [extSentence, kpExtensionality_def, Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → M) Empty.elim, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_iff, realize_memFormula,
    BoundedFormula.realize_bdEqual, fin_snoc_default1, fin_snoc_single, fin_snoc_pair,
    realize_bvar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]

/-- Semantic characterization of `buSentence`. -/
theorem realize_buSentence_iff (M : Type*) [Language.setTheory.Structure M] :
    (M ⊨ buSentence) ↔
      ∀ x y : M, ∃ z : M, ∀ u : M,
        Structure.RelMap Language.setTheory.memSymb ![u, z] ↔
          Structure.RelMap Language.setTheory.memSymb ![u, x] ∨
            Structure.RelMap Language.setTheory.memSymb ![u, y] := by
  simp only [buSentence, Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → M) Empty.elim, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_sup,
    realize_memFormula, fin_snoc_default1, fin_snoc_single, fin_snoc_pair, fin_snoc_triple,
    realize_bvar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

/-- Semantic characterization of `biSentence`. -/
theorem realize_biSentence_iff (M : Type*) [Language.setTheory.Structure M] :
    (M ⊨ biSentence) ↔
      ∀ x y : M, ∃ z : M, ∀ u : M,
        Structure.RelMap Language.setTheory.memSymb ![u, z] ↔
          Structure.RelMap Language.setTheory.memSymb ![u, x] ∧
            Structure.RelMap Language.setTheory.memSymb ![u, y] := by
  simp only [biSentence, Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → M) Empty.elim, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_inf,
    realize_memFormula, fin_snoc_default1, fin_snoc_single, fin_snoc_pair, fin_snoc_triple,
    realize_bvar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

/-- Semantic characterization of `asTheory`. -/
theorem model_asTheory_iff (M : Type*) [Language.setTheory.Structure M] :
    (M ⊨ asTheory) ↔ (M ⊨ as1Sentence) ∧ (M ⊨ as2Sentence) := by
  simp [asTheory, Theory.model_iff]

/-- Semantic characterization of `asTheory` on `relStructure r`. -/
theorem model_asTheory_relStructure_iff {α : Type*} (r : α → α → Prop) :
    @Theory.Model Language.setTheory α (relStructure r) asTheory ↔
      (∃ x : α, ∀ y : α, ¬ r y x) ∧
      (∀ x y : α, ∃ z : α, ∀ u : α, r u z ↔ r u x ∨ u = y) := by
  let _ : Language.setTheory.Structure α := relStructure r
  rw [model_asTheory_iff, realize_as1Sentence_iff, realize_as2Sentence_iff]
  simp only [relMap_relStructure, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Semantic characterization of `wdTheory`. -/
theorem model_wdTheory_iff (M : Type*) [Language.setTheory.Structure M] :
    (M ⊨ wdTheory) ↔ (M ⊨ wSentence) ∧ (M ⊨ dSentence) := by
  simp [wdTheory, Theory.model_iff]

/-- Semantic characterization of `wdExtTheory`. -/
theorem model_wdExtTheory_iff (M : Type*) [Language.setTheory.Structure M] :
    (M ⊨ wdExtTheory) ↔ (M ⊨ wdTheory) ∧ (M ⊨ extSentence) := by
  simp only [wdExtTheory, Theory.model_union_iff, Theory.model_singleton_iff]

/-- Semantic characterization of `wdExtBuBiTheory`. -/
theorem model_wdExtBuBiTheory_iff (M : Type*) [Language.setTheory.Structure M] :
    (M ⊨ wdExtBuBiTheory) ↔
      (M ⊨ wSentence) ∧ (M ⊨ dSentence) ∧ (M ⊨ extSentence) ∧
        (M ⊨ buSentence) ∧ (M ⊨ biSentence) := by
  simp only [wdExtBuBiTheory, wdTheory, Theory.model_union_iff, Theory.model_insert_iff,
    Theory.model_singleton_iff]
  tauto

end Axioms

section Sequentiality

universe u v w

/-- A first-order theory `T` in a language `L` is (parametrically) *sequential* (in the sense of
$1$-direct interpretation of $\mathsf{AS}$) if there exist a parameter arity `n + 1` and an
`L`-formula `φ(x, y, z₀, …, zₙ)` such that in every nonempty model `M ⊨ T`, some parameter tuple
`p` defines a membership relation satisfying `asTheory`. -/
def IsDirectSequential {L : Language.{u, v}} (T : L.Theory) : Prop :=
  ∃ (n : ℕ) (φ : L.Formula (Fin 2 ⊕ Fin (n + 1))),
    ∀ (M : Type (max u v)) [Nonempty M] [L.Structure M] [M ⊨ T],
      ∃ p : Fin (n + 1) → M,
        @Theory.Model Language.setTheory M
          (relStructure fun x y : M ↦ φ.Realize (Sum.elim ![x, y] p)) asTheory

/-- A first-order theory `T` in a language `L` is *parameter-free sequential* if there exists a
parameter-free binary formula `R(x, y)` in `L` such that `(M, R^M) ⊨ asTheory` for every nonempty
model `M ⊨ T`. -/
def IsParameterFreeSequential {L : Language.{u, v}} (T : L.Theory) : Prop :=
  ∃ R : L.Formula (Fin 2),
    ∀ (M : Type (max u v)) [Nonempty M] [L.Structure M] [M ⊨ T],
      @Theory.Model Language.setTheory M
        (relStructure fun x y : M ↦ R.Realize ![x, y]) asTheory

/-- Every parameter-free sequential theory is (parametrically) sequential. -/
theorem IsParameterFreeSequential.isDirectSequential {L : Language.{u, v}} {T : L.Theory}
    (h : IsParameterFreeSequential T) : IsDirectSequential T := by
  obtain ⟨R, hR⟩ := h
  refine ⟨0, R.relabel Sum.inl, fun M _ _ _ ↦ ?_⟩
  refine ⟨fun _ ↦ Classical.arbitrary M, ?_⟩
  have hrel : (fun x y : M ↦ (R.relabel Sum.inl).Realize (Sum.elim ![x, y]
      (fun _ : Fin 1 ↦ Classical.arbitrary M))) = fun x y : M ↦ R.Realize ![x, y] := by
    ext x y
    rw [Formula.realize_relabel]
    rfl
  rw [hrel]
  exact hR M

/-- Parameter-free sequentiality is monotone under theory inclusion. -/
theorem IsParameterFreeSequential.mono {L : Language.{u, v}} {T₁ T₂ : L.Theory}
    (h : IsParameterFreeSequential T₁) (hsub : T₁ ⊆ T₂) : IsParameterFreeSequential T₂ := by
  obtain ⟨R, hR⟩ := h
  refine ⟨R, fun M _ _ hM ↦ ?_⟩
  have hM₁ : M ⊨ T₁ := Theory.Model.mono hM hsub
  exact hR M

/-- Parametric $1$-direct sequentiality is monotone under theory inclusion. -/
theorem IsDirectSequential.mono {L : Language.{u, v}} {T₁ T₂ : L.Theory}
    (h : IsDirectSequential T₁) (hsub : T₁ ⊆ T₂) : IsDirectSequential T₂ := by
  obtain ⟨n, φ, hφ⟩ := h
  refine ⟨n, φ, fun M _ _ hM ↦ ?_⟩
  have hM₁ : M ⊨ T₁ := Theory.Model.mono hM hsub
  exact hφ M

/-- Non-vacuity witness: adjunctive set theory $\mathsf{AS}$ is parameter-free sequential,
witnessed directly by the membership formula $R(x, y) \equiv (x \in y)$. -/
theorem isParameterFreeSequential_asTheory : IsParameterFreeSequential asTheory := by
  let R : Language.setTheory.Formula (Fin 2) :=
    Language.setTheory.memSymb.formula₂ (Term.var 0) (Term.var 1)
  refine ⟨R, fun M _ _ hM ↦ ?_⟩
  have hR : ∀ x y : M, R.Realize ![x, y] ↔
      Structure.RelMap Language.setTheory.memSymb ![x, y] := fun x y ↦ by
    simp [R]
  rw [model_asTheory_relStructure_iff]
  have h1 := (realize_as1Sentence_iff M).mp ((model_asTheory_iff M).mp hM).1
  have h2 := (realize_as2Sentence_iff M).mp ((model_asTheory_iff M).mp hM).2
  simpa only [hR] using And.intro h1 h2

/-- `(V_ω, ∈)` (`ZFSet.stageSubstructure Ordinal.omega0`) is a model of `asTheory`. -/
theorem hereditarilyFinite_models_asTheory :
    (ZFSet.stageSubstructure (Ordinal.omega0 : Ordinal.{0})) ⊨ asTheory := by
  let M := ZFSet.stageSubstructure (Ordinal.omega0 : Ordinal.{0})
  have hM_eq : (M : Set ZFSet.{0}) = (ZFSet.hereditarilyLt Cardinal.aleph0 : Set ZFSet.{0}) := by
    change ((ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{0}) : ZFSet.{0}) : Set ZFSet.{0}) = _
    rw [ZFSet.hereditarilyLt_aleph0]
  have mem_M_iff : ∀ z : ZFSet.{0}, z ∈ M ↔ z ∈ ZFSet.hereditarilyLt Cardinal.aleph0 := fun z ↦ by
    change z ∈ (M : Set ZFSet.{0}) ↔ _
    rw [hM_eq]; rfl
  rw [model_asTheory_iff, realize_as1Sentence_iff, realize_as2Sentence_iff]
  refine ⟨⟨⟨∅, (mem_M_iff ∅).2 (ZFSet.empty_mem_hereditarilyLt le_rfl)⟩, fun y hy ↦ ?_⟩,
    fun x y ↦ ?_⟩
  · simp [ZFSet.relMap_substructure_memSymb] at hy
  · refine ⟨⟨insert y.1 x.1, (mem_M_iff _).2 (ZFSet.insert_mem_hereditarilyLt le_rfl
      ((mem_M_iff _).1 y.2) ((mem_M_iff _).1 x.2))⟩, fun u ↦ ?_⟩
    simp only [ZFSet.relMap_substructure_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
      ZFSet.mem_insert_iff, Subtype.ext_iff, or_comm]

/-- Recursive predicate expressing that an element `x : M` realizes the hereditary membership
structure of `a : ZFSet.{0}`: every member of `x` in `M` realizes some member of `a`, and every
member of `a` is realized by some member of `x` in `M`. -/
noncomputable def RealizesHF (M : Type*) [Language.setTheory.Structure M] :
    ZFSet.{0} → M → Prop :=
  ZFSet.mem_wf.fix fun a rec x ↦
    (∀ y : M, Structure.RelMap Language.setTheory.memSymb ![y, x] →
      ∃ b, ∃ hb : b ∈ a, rec b hb y) ∧
    (∀ b, ∀ hb : b ∈ a, ∃ y : M,
      Structure.RelMap Language.setTheory.memSymb ![y, x] ∧ rec b hb y)

/-- Unfolding characterization of `RealizesHF`. -/
theorem realizesHF_iff {M : Type*} [Language.setTheory.Structure M] (a : ZFSet.{0}) (x : M) :
    RealizesHF M a x ↔
      (∀ y : M, Structure.RelMap Language.setTheory.memSymb ![y, x] →
        ∃ b ∈ a, RealizesHF M b y) ∧
      (∀ b ∈ a, ∃ y : M,
        Structure.RelMap Language.setTheory.memSymb ![y, x] ∧ RealizesHF M b y) := by
  rw [RealizesHF, WellFounded.fix_eq]
  simp only [exists_prop]

/-- An element `x : M` can realize at most one set `a : ZFSet.{0}`. -/
theorem RealizesHF.unique {M : Type*} [Language.setTheory.Structure M] {a b : ZFSet.{0}} {x : M}
    (ha : RealizesHF M a x) (hb : RealizesHF M b x) : a = b := by
  induction a using ZFSet.mem_wf.induction generalizing b x with
  | h a ih =>
    rw [realizesHF_iff] at ha hb
    refine ZFSet.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · obtain ⟨y, hyx, hyz⟩ := ha.2 z hz
      obtain ⟨w, hw, hyw⟩ := hb.1 y hyx
      exact (ih z hz hyz hyw) ▸ hw
    · obtain ⟨y, hyx, hyz⟩ := hb.2 z hz
      obtain ⟨w, hw, hyw⟩ := ha.1 y hyx
      exact (ih w hw hyw hyz).symm ▸ hw

/-- Every automorphism of `M` preserves `RealizesHF M a`. -/
theorem RealizesHF.map_equiv {M : Type*} [Language.setTheory.Structure M]
    (G : M ≃[Language.setTheory] M) (a : ZFSet.{0}) (x : M) :
    RealizesHF M a (G x) ↔ RealizesHF M a x := by
  induction a using ZFSet.mem_wf.induction generalizing x with
  | h a ih =>
    rw [realizesHF_iff, realizesHF_iff]
    refine and_congr ?_ ?_
    · refine ⟨fun h y hyx ↦ ?_, fun h y hyx ↦ ?_⟩
      · obtain ⟨b, hb, hby⟩ := h (G y) ((equiv_map_rel_pair G y x).mpr hyx)
        exact ⟨b, hb, (ih b hb y).mp hby⟩
      · have hrel : Structure.RelMap Language.setTheory.memSymb ![G (G.symm y), G x] := by
          simpa using hyx
        obtain ⟨b, hb, hby⟩ := h (G.symm y) ((equiv_map_rel_pair G (G.symm y) x).mp hrel)
        refine ⟨b, hb, ?_⟩
        have hby' : RealizesHF M b (G (G.symm y)) := (ih b hb (G.symm y)).mpr hby
        simpa using hby'
    · refine forall₂_congr fun b hb ↦ ⟨fun ⟨y, hyx, hby⟩ ↦ ?_, fun ⟨y, hyx, hby⟩ ↦ ?_⟩
      · have hrel : Structure.RelMap Language.setTheory.memSymb ![G (G.symm y), G x] := by
          simpa using hyx
        refine ⟨G.symm y, (equiv_map_rel_pair G (G.symm y) x).mp hrel, ?_⟩
        exact (ih b hb (G.symm y)).mp (by simpa using hby)
      · exact ⟨G y, (equiv_map_rel_pair G y x).mpr hyx, (ih b hb y).mpr hby⟩

/-- Consequently, in any model `M`, an automorphism cannot move a witness realizing `a ∈ V_ω` to a
witness realizing `b ∈ V_ω` with `b ≠ a`. -/
theorem RealizesHF.not_map_of_ne {M : Type*} [Language.setTheory.Structure M]
    (G : M ≃[Language.setTheory] M) {a b : ZFSet.{0}} {x : M}
    (ha : RealizesHF M a x) (hne : b ≠ a) : ¬ RealizesHF M b (G x) :=
  fun hb ↦ hne (((RealizesHF.map_equiv G b x).mp hb).unique ha)

/-- In any model of `asTheory`, every hereditarily finite set `a ∈ V_ω` has a realizing element. -/
theorem exists_realizesHF_of_models_asTheory (M : Type*) [Language.setTheory.Structure M]
    [hM : M ⊨ asTheory] {a : ZFSet.{0}}
    (ha : a ∈ ZFSet.stageSubstructure (Ordinal.omega0 : Ordinal.{0})) :
    ∃ x : M, RealizesHF M a x := by
  classical
  have ha_hf : a ∈ ZFSet.hereditarilyLt Cardinal.aleph0 := by
    change a ∈ ((ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{0}) : ZFSet.{0}) : Set ZFSet.{0})
      at ha
    simpa [ZFSet.hereditarilyLt_aleph0] using ha
  have h1 : M ⊨ as1Sentence := ((model_asTheory_iff M).mp hM).1
  have h2 : M ⊨ as2Sentence := ((model_asTheory_iff M).mp hM).2
  rw [realize_as1Sentence_iff] at h1
  rw [realize_as2Sentence_iff] at h2
  induction a using ZFSet.mem_wf.induction with
  | h a ih =>
    have ha_fin : (a : Set ZFSet.{0}).Finite := by
      rw [← Cardinal.lt_aleph0_iff_set_finite]
      change Cardinal.mk (a : Type 1) < Cardinal.aleph0.{1}
      rw [ZFSet.cardinalMk_coe_sort, ← Cardinal.lift_aleph0.{1, 0}, Cardinal.lift_lt]
      exact ZFSet.card_lt_of_mem_hereditarilyLt ha_hf
    have hsub_ex : ∀ F : Finset ZFSet.{0}, (↑F : Set ZFSet.{0}) ⊆ (a : Set ZFSet.{0}) →
        ∃ x : M,
          (∀ y : M, Structure.RelMap Language.setTheory.memSymb ![y, x] →
            ∃ b ∈ F, RealizesHF M b y) ∧
          (∀ b ∈ F, ∃ y : M,
            Structure.RelMap Language.setTheory.memSymb ![y, x] ∧ RealizesHF M b y) := by
      intro F
      induction F using Finset.induction_on with
      | empty =>
        intro _
        obtain ⟨e, he⟩ := h1
        exact ⟨e, fun y hy ↦ (he y hy).elim, fun b hb ↦ by simp at hb⟩
      | @insert c F hc ihF =>
        intro hsub
        have hsub' : (↑F : Set ZFSet.{0}) ⊆ (a : Set ZFSet.{0}) := by
          intro z hz; exact hsub (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hz))
        have hca : c ∈ a := hsub (Finset.mem_coe.mpr (Finset.mem_insert_self c F))
        have hc_hf : c ∈ ZFSet.hereditarilyLt Cardinal.aleph0 :=
          ZFSet.isTransitive_hereditarilyLt Cardinal.aleph0 a ha_hf hca
        have hc_stage : c ∈ ZFSet.stageSubstructure (Ordinal.omega0 : Ordinal.{0}) := by
          change c ∈ ((ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{0}) : ZFSet.{0}) :
            Set ZFSet.{0})
          simpa [ZFSet.hereditarilyLt_aleph0] using hc_hf
        obtain ⟨yc, hyc⟩ := ih c hca hc_stage hc_hf
        obtain ⟨x, hx1, hx2⟩ := ihF hsub'
        obtain ⟨z, hz⟩ := h2 x yc
        refine ⟨z, fun u hu ↦ ?_, fun b hb ↦ ?_⟩
        · rcases (hz u).mp hu with hux | rfl
          · obtain ⟨b, hb, hbu⟩ := hx1 u hux
            exact ⟨b, Finset.mem_insert_of_mem hb, hbu⟩
          · exact ⟨c, Finset.mem_insert_self c F, hyc⟩
        · rcases Finset.mem_insert.mp hb with rfl | hbF
          · exact ⟨yc, (hz yc).mpr (Or.inr rfl), hyc⟩
          · obtain ⟨y, hyx, hby⟩ := hx2 b hbF
            exact ⟨y, (hz y).mpr (Or.inl hyx), hby⟩
    obtain ⟨x, hx1, hx2⟩ := hsub_ex ha_fin.toFinset (by simp)
    refine ⟨x, (realizesHF_iff a x).mpr ⟨fun y hy ↦ ?_, fun b hb ↦ ?_⟩⟩
    · obtain ⟨b, hbF, hby⟩ := hx1 y hy
      exact ⟨b, ha_fin.mem_toFinset.mp hbF, hby⟩
    · exact hx2 b (ha_fin.mem_toFinset.mpr hb)

/-- In `V_ω = ZFSet.stageSubstructure Ordinal.omega0`, `x` realizes `a` iff `x.1 = a`. -/
theorem realizesHF_stageSubstructure_iff (a : ZFSet.{0})
    (x : ZFSet.stageSubstructure (Ordinal.omega0 : Ordinal.{0})) :
    RealizesHF (ZFSet.stageSubstructure (Ordinal.omega0 : Ordinal.{0})) a x ↔ x.1 = a := by
  induction a using ZFSet.mem_wf.induction generalizing x with
  | h a ih =>
    rw [realizesHF_iff]
    refine ⟨fun ⟨h₁, h₂⟩ ↦ ZFSet.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩, ?_⟩
    · have hzM : z ∈ ZFSet.stageSubstructure (Ordinal.omega0 : Ordinal.{0}) :=
        (ZFSet.instIsTransitiveClassVonNeumann (Ordinal.omega0 : Ordinal.{0})).mem_of_mem x.2 hz
      have hrel : Structure.RelMap Language.setTheory.memSymb
          ![(⟨z, hzM⟩ : ZFSet.stageSubstructure (Ordinal.omega0 : Ordinal.{0})), x] := by
        simpa [ZFSet.relMap_substructure_memSymb] using hz
      obtain ⟨b, hba, hbz⟩ := h₁ ⟨z, hzM⟩ hrel
      have heq : z = b := (ih b hba ⟨z, hzM⟩).mp hbz
      exact heq ▸ hba
    · obtain ⟨y, hyx, hyz⟩ := h₂ z hz
      simp only [ZFSet.relMap_substructure_memSymb, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hyx
      have heq : y.1 = z := (ih z hz y).mp hyz
      exact heq ▸ hyx
    · rintro rfl
      refine ⟨fun y hyx ↦ ?_, fun b hb ↦ ?_⟩
      · have hy1 : y.1 ∈ x.1 := by simpa [ZFSet.relMap_substructure_memSymb] using hyx
        exact ⟨y.1, hy1, (ih y.1 hy1 y).mpr rfl⟩
      · have hbM : b ∈ ZFSet.stageSubstructure (Ordinal.omega0 : Ordinal.{0}) :=
          (ZFSet.instIsTransitiveClassVonNeumann (Ordinal.omega0 : Ordinal.{0})).mem_of_mem x.2 hb
        refine ⟨⟨b, hbM⟩, ?_, (ih b hb ⟨b, hbM⟩).mpr rfl⟩
        simpa [ZFSet.relMap_substructure_memSymb] using hb

/-- Every automorphism of `(V_ω, ∈)` is the identity. -/
theorem equiv_eq_refl_stageSubstructure_omega0
    (G : ZFSet.stageSubstructure (Ordinal.omega0 : Ordinal.{0}) ≃[Language.setTheory]
      ZFSet.stageSubstructure (Ordinal.omega0 : Ordinal.{0})) :
    G = FirstOrder.Language.Equiv.refl Language.setTheory _ := by
  refine DFunLike.ext G _ fun x ↦ ?_
  have h1 : RealizesHF (ZFSet.stageSubstructure (Ordinal.omega0 : Ordinal.{0})) x.1 x :=
    (realizesHF_stageSubstructure_iff x.1 x).mpr rfl
  have h2 := (RealizesHF.map_equiv G x.1 x).mpr h1
  exact Subtype.ext ((realizesHF_stageSubstructure_iff x.1 (G x)).mp h2)

/-- Friedman's theorem that $\mathsf{WD}$ is parametrically sequential, witnessed by
$R_p(x, y) \equiv (x \in y \leftrightarrow x \notin p)$. -/
theorem isDirectSequential_wdTheory : IsDirectSequential wdTheory := by
  let φ : Language.setTheory.Formula (Fin 2 ⊕ Fin 1) :=
    (Language.setTheory.memSymb.formula₂ (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1))).iff
      (∼(Language.setTheory.memSymb.formula₂ (Term.var (Sum.inl 0)) (Term.var (Sum.inr 0))))
  refine ⟨0, φ, fun M _ _ hM ↦ ?_⟩
  obtain ⟨p⟩ := ‹Nonempty M›
  refine ⟨fun _ ↦ p, ?_⟩
  have hφ : ∀ x y : M, φ.Realize (Sum.elim ![x, y] fun _ : Fin 1 ↦ p) ↔
      (Structure.RelMap Language.setTheory.memSymb ![x, y] ↔
        ¬ Structure.RelMap Language.setTheory.memSymb ![x, p]) := fun x y ↦ by
    simp [φ]
  have hw := (realize_as2Sentence_iff M).mp (((model_wdTheory_iff M).mp hM).1)
  have hd := (realize_dSentence_iff M).mp (((model_wdTheory_iff M).mp hM).2)
  rw [model_asTheory_relStructure_iff]
  refine ⟨⟨p, fun y hy ↦ iff_not_self ((hφ y p).mp hy)⟩, fun x y ↦ ?_⟩
  by_cases hyp : Structure.RelMap Language.setTheory.memSymb ![y, p]
  · obtain ⟨z, hz⟩ := hd x y
    refine ⟨z, fun u ↦ ?_⟩
    simp only [hφ, hz]
    by_cases huy : u = y
    · subst huy; simp [hyp]
    · simp [huy]
  · obtain ⟨z, hz⟩ := hw x y
    refine ⟨z, fun u ↦ ?_⟩
    simp only [hφ, hz]
    by_cases huy : u = y
    · subst huy; simp [hyp]
    · simp [huy]

/-- $\mathsf{WD} + \mathsf{EXT}$ is parametrically sequential. -/
theorem isDirectSequential_wdExtTheory : IsDirectSequential wdExtTheory :=
  isDirectSequential_wdTheory.mono Set.subset_union_left

/-- $\mathsf{WD} + \mathsf{EXT} + \mathsf{BU} + \mathsf{BI}$ is parametrically sequential. -/
theorem isDirectSequential_wdExtBuBiTheory : IsDirectSequential wdExtBuBiTheory :=
  isDirectSequential_wdTheory.mono Set.subset_union_left

/-- Dichotomy noted in Section 2 (`friedman_wd.tex`, lines 295–298): every homogeneous
$L_\in$-structure satisfies either $\forall x [x \in x]$ or $\forall x [x \notin x]$. -/
theorem homogeneous_self_mem_or_not_self_mem (M : Type w) [Language.setTheory.Structure M]
    (hHom : ∀ a b : M, ∃ F : M ≃[Language.setTheory] M, F a = b) :
    (∀ x : M, Structure.RelMap Language.setTheory.memSymb ![x, x]) ∨
      (∀ x : M, ¬ Structure.RelMap Language.setTheory.memSymb ![x, x]) := by
  by_cases h : ∃ a : M, Structure.RelMap Language.setTheory.memSymb ![a, a]
  · left
    obtain ⟨a, ha⟩ := h
    intro b
    obtain ⟨F, rfl⟩ := hHom a b
    exact (equiv_map_rel_pair F a a).mpr ha
  · right
    push Not at h
    exact h

/-- No homogeneous `L`-structure `M` can carry a parameter-free definable relation
`R(x, y)` modeling `asTheory`. -/
theorem not_models_asTheory_of_homogeneous {L : Language.{u, v}} (M : Type w)
    [L.Structure M] (hHom : ∀ a b : M, ∃ F : M ≃[L] M, F a = b)
    (R : L.Formula (Fin 2)) :
    ¬ @Theory.Model Language.setTheory M (relStructure fun x y : M ↦ R.Realize ![x, y])
        asTheory := by
  intro hAS
  rw [model_asTheory_relStructure_iff] at hAS
  obtain ⟨⟨e, he⟩, h2⟩ := hAS
  obtain ⟨s, hs⟩ := h2 e e
  have hes : R.Realize ![e, s] := (hs e).mpr (Or.inr rfl)
  obtain ⟨F, hFe⟩ := hHom e s
  have hinv : R.Realize ![F.symm e, e] := by
    have hcomp : F ∘ ![F.symm e, e] = ![e, s] := by
      ext i; fin_cases i <;> simp [hFe]
    rw [← StrongHomClass.realize_formula F, hcomp]
    exact hes
  exact he (F.symm e) hinv

/-- If a theory `T` admits a nonempty homogeneous model `M : Type (max u v)`, then `T` is not
parameter-free sequential. -/
theorem not_isParameterFreeSequential_of_homogeneous_model {L : Language.{u, v}} {T : L.Theory}
    (M : Type (max u v)) [Nonempty M] [L.Structure M] [M ⊨ T]
    (hHom : ∀ a b : M, ∃ F : M ≃[L] M, F a = b) :
    ¬ IsParameterFreeSequential T := by
  rintro ⟨R, hR⟩
  exact not_models_asTheory_of_homogeneous M hHom R (hR M)

end Sequentiality

end Papers.arxiv_2509_14222
