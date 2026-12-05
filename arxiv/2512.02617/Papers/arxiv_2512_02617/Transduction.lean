module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rutger Campbell, Noleen Köhler, "The role
   of counting quantifiers in laminar set systems", arXiv:2512.02617,
   https://arxiv.org/abs/2512.02617. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_02617.MSO
import Mathlib.Tactic

/-!
# MSO-Transductions and the Backwards Translation Theorem

This module formalizes the four atomic `MSO`-transductions (`k`-colouring, `k`-copying,
filtering, and `MSO`-interpretation; `main.tex:275-310`), composite `MSO`-transductions,
overlay transductions, and proves the Backwards Translation Theorem
(Courcelle–Engelfriet, Theorem 1.40; `main.tex:153-157`).

## Main definitions

- `ExtStructure.withColors`, `ExtStructure.copy`, `MSOInterpretation`, `MSOInterpretation.apply`:
  concrete actions of colouring, copying, and interpretation on finite extended structures.
- `AtomicTransduction`, `MSOTransduction`, `MSOTransduction.Relates`, `MSOTransduction.IsOverlay`:
  atomic and composite `MSO`-transductions and their input-output relations.

## Main results

- `thm_backwards_translation`: the Backwards Translation Theorem for all composite
  `MSO`-transductions.
- `MSOFormula.uncolor`, `MSOFormula.toUnarySetPred`: converting extra unary colour predicates
  into free set variables.
-/

public section

namespace Papers.arxiv_2512_02617

universe u

/-! ### Atomic MSO-Transductions and Compositions -/

/-- Structure obtained from `A` by adding `k` unary colour predicates `cs`. -/
@[expose] def ExtStructure.withColors {L : ExtVocab} (A : ExtStructure.{u} L) {k : ℕ}
    (cs : Fin k → Set A.Univ) : ExtStructure.{u} (L.addColors k) where
  Univ := A.Univ
  fintypeUniv := A.fintypeUniv
  relMap
    | .old R, xs => A.relMap R xs
    | .col i, xs => xs 0 ∈ cs i
  setPredMap := A.setPredMap

/-- Structure obtained from `A` by taking `k` additional copies of its universe (`k + 1` copies
total, where layer `0` is the original structure and `copy_i(x, y)` asserts that `x` is the `i`-th
copy of original element `y`; `main.tex:300-301`). -/
@[expose] def ExtStructure.copy {L : ExtVocab} (A : ExtStructure.{u} L) (k : ℕ) :
    ExtStructure.{u} (L.addCopies k) where
  Univ := A.Univ × Fin (k + 1)
  fintypeUniv := inferInstance
  relMap
    | .old R, xs => (∀ j, (xs j).2 = 0) ∧ A.relMap R (fun j ↦ (xs j).1)
    | .copy i, xs => (xs 0).2 = i ∧ (xs 1).2 = 0 ∧ (xs 0).1 = (xs 1).1
  setPredMap P Xs :=
    (∀ j, ∀ p ∈ Xs j, p.2 = 0) ∧
    A.setPredMap P (fun j ↦ {a : A.Univ | (a, (0 : Fin (k + 1))) ∈ Xs j})

/-- An `MSO`-interpretation from `L` to `L'` specified by a domain formula `φ(x)`,
relation formulas `ψ_R`, and set predicate formulas `ψ_P` (`main.tex:305-307`). -/
structure MSOInterpretation (L L' : ExtVocab) where
  /-- Domain restriction formula with 1 free element variable. -/
  domain : MSOFormula L 1 0
  /-- Relation interpretation formulas. -/
  relFormula : ∀ {k : ℕ}, L'.Rel k → MSOFormula L k 0
  /-- Set predicate interpretation formulas. -/
  setPredFormula : ∀ {k : ℕ}, L'.SetPred k → MSOFormula L 0 k

/-- Apply an `MSO`-interpretation `I` to an `L`-structure `A`. -/
@[expose] noncomputable def MSOInterpretation.apply {L L' : ExtVocab}
    (I : MSOInterpretation L L') (A : ExtStructure.{u} L) : ExtStructure.{u} L' where
  Univ := {x : A.Univ // I.domain.Realize A ![x] Fin.elim0}
  fintypeUniv := by
    classical
    exact Subtype.fintype _
  relMap R xs := (I.relFormula R).Realize A (fun i ↦ (xs i).1) Fin.elim0
  setPredMap P Xs := (I.setPredFormula P).Realize A Fin.elim0 (fun i ↦ Subtype.val '' Xs i)

/-- The four kinds of atomic `MSO`-transductions (`main.tex:292-308`). -/
inductive AtomicTransduction : ExtVocab → ExtVocab → Type 1
  | colouring (L : ExtVocab) (k : ℕ) : AtomicTransduction L (L.addColors k)
  | copying (L : ExtVocab) (k : ℕ) : AtomicTransduction L (L.addCopies k)
  | filtering {L : ExtVocab} (χ : MSOSentence L) : AtomicTransduction L L
  | interpretation {L L' : ExtVocab} (I : MSOInterpretation L L') : AtomicTransduction L L'

/-- Input-output relation of an atomic `MSO`-transduction (`B ∈ τ(A)`). -/
def AtomicTransduction.Relates {L L' : ExtVocab} :
    AtomicTransduction L L' → ExtStructure.{u} L → ExtStructure.{u} L' → Prop
  | .colouring _ _, A, B => ∃ cs, B = A.withColors cs
  | .copying _ k, A, B => B = A.copy k
  | .filtering χ, A, B => χ.Models A ∧ B = A
  | .interpretation I, A, B => B = I.apply A

@[simp] theorem AtomicTransduction.relates_colouring {L : ExtVocab} (k : ℕ)
    (A : ExtStructure.{u} L) (B : ExtStructure.{u} (L.addColors k)) :
    (AtomicTransduction.colouring L k).Relates A B ↔ ∃ cs, B = A.withColors cs := Iff.rfl

@[simp] theorem AtomicTransduction.relates_copying {L : ExtVocab} (k : ℕ)
    (A : ExtStructure.{u} L) (B : ExtStructure.{u} (L.addCopies k)) :
    (AtomicTransduction.copying L k).Relates A B ↔ B = A.copy k := Iff.rfl

@[simp] theorem AtomicTransduction.relates_filtering {L : ExtVocab} (χ : MSOSentence L)
    (A B : ExtStructure.{u} L) :
    (AtomicTransduction.filtering χ).Relates A B ↔ χ.Models A ∧ B = A := Iff.rfl

@[simp] theorem AtomicTransduction.relates_interpretation {L L' : ExtVocab}
    (I : MSOInterpretation L L') (A : ExtStructure.{u} L) (B : ExtStructure.{u} L') :
    (AtomicTransduction.interpretation I).Relates A B ↔ B = I.apply A := Iff.rfl

/-- A composite `MSO`-transduction obtained by composing a finite sequence of atomic
`MSO`-transductions (`main.tex:288-291`). -/
inductive MSOTransduction : ExtVocab → ExtVocab → Type 1
  | nil (L : ExtVocab) : MSOTransduction L L
  | cons {L₁ L₂ L₃ : ExtVocab}
      (step : AtomicTransduction L₁ L₂) (rest : MSOTransduction L₂ L₃) :
      MSOTransduction L₁ L₃

/-- Single-step `MSO`-transduction. -/
def MSOTransduction.single {L L' : ExtVocab} (step : AtomicTransduction L L') :
    MSOTransduction L L' :=
  .cons step (.nil L')

/-- Sequential composition of `MSO`-transductions (`τ₁` followed by `τ₂`). -/
def MSOTransduction.comp {L₁ L₂ L₃ : ExtVocab} :
    MSOTransduction L₁ L₂ → MSOTransduction L₂ L₃ → MSOTransduction L₁ L₃
  | .nil _, τ₂ => τ₂
  | .cons step rest, τ₂ => .cons step (rest.comp τ₂)

/-- Input-output relation of a composite `MSO`-transduction (`B ∈ τ(A)`). -/
def MSOTransduction.Relates {L L' : ExtVocab} :
    MSOTransduction L L' → ExtStructure.{u} L → ExtStructure.{u} L' → Prop
  | .nil _, A, B => B = A
  | .cons step rest, A, C => ∃ B, step.Relates A B ∧ rest.Relates B C

@[simp] theorem MSOTransduction.relates_nil {L : ExtVocab} (A B : ExtStructure.{u} L) :
    (MSOTransduction.nil L).Relates A B ↔ B = A := Iff.rfl

@[simp] theorem MSOTransduction.relates_cons {L₁ L₂ L₃ : ExtVocab}
    (step : AtomicTransduction L₁ L₂) (rest : MSOTransduction L₂ L₃)
    (A : ExtStructure.{u} L₁) (C : ExtStructure.{u} L₃) :
    (MSOTransduction.cons step rest).Relates A C ↔ ∃ B, step.Relates A B ∧ rest.Relates B C :=
  Iff.rfl

theorem MSOTransduction.relates_single {L L' : ExtVocab} (step : AtomicTransduction L L')
    (A : ExtStructure.{u} L) (B : ExtStructure.{u} L') :
    (MSOTransduction.single step).Relates A B ↔ step.Relates A B := by
  simp [single, Relates]

theorem MSOTransduction.relates_comp {L₁ L₂ L₃ : ExtVocab}
    (τ₁ : MSOTransduction L₁ L₂) (τ₂ : MSOTransduction L₂ L₃)
    (A : ExtStructure.{u} L₁) (C : ExtStructure.{u} L₃) :
    (τ₁.comp τ₂).Relates A C ↔ ∃ B, τ₁.Relates A B ∧ τ₂.Relates B C := by
  induction τ₁ with
  | nil _ => simp [comp, Relates]
  | cons step rest ih =>
    simp only [comp, Relates, ih]
    constructor
    · rintro ⟨B₁, h1, B₂, h2, h3⟩
      exact ⟨B₂, ⟨B₁, h1, h2⟩, h3⟩
    · rintro ⟨B₂, ⟨B₁, h1, h2⟩, h3⟩
      exact ⟨B₁, h1, B₂, h2, h3⟩

/-- An `MSO`-transduction `τ` is an *overlay transduction* (with respect to vocabulary embedding
`ι : VocabHom L L'`) if every output `B ∈ τ(A)` contains `A` as a substructure (`A ⊑ B`,
`main.tex:282-285`). -/
def MSOTransduction.IsOverlay {L L' : ExtVocab} (ι : VocabHom L L')
    (τ : MSOTransduction L L') : Prop :=
  ∀ (A : ExtStructure.{u} L) (B : ExtStructure.{u} L'),
    τ.Relates A B → IsSubstructureOf ι A B

theorem MSOTransduction.isOverlay_iff {L L' : ExtVocab} {ι : VocabHom L L'}
    {τ : MSOTransduction L L'} :
    τ.IsOverlay.{u} ι ↔
      ∀ (A : ExtStructure.{u} L) (B : ExtStructure.{u} L'),
        τ.Relates A B → IsSubstructureOf ι A B := by
  rfl

/-! ### Backwards Translation Theorem -/

/-! #### Step 1: Backwards translation for `k`-colouring -/

/-- Translate a formula over `L.addColors k` to a formula over `L` by representing the `k` colour
predicates as the first `k` free set variables. -/
private def transColorFormula {L : ExtVocab} (k : ℕ) :
    {m n : ℕ} → MSOFormula (L.addColors k) m n → MSOFormula L m (k + n)
  | _, _, .eq x y => .eq x y
  | _, _, .mem x X => .mem x (Fin.natAdd k X)
  | _, _, .rel (.old R) xs => .rel R xs
  | _, _, .rel (.col i) xs => .mem (xs 0) (Fin.castAdd _ i)
  | _, _, .setPred P Xs => .setPred P (Fin.natAdd k ∘ Xs)
  | _, _, .falsum => .falsum
  | _, _, .imp φ ψ => .imp (transColorFormula k φ) (transColorFormula k ψ)
  | _, _, .ex φ => .ex (transColorFormula k φ)
  | _, _, .exSet φ => .exSet (transColorFormula k φ)

private theorem append_snoc_eq {α : Type*} {k n : ℕ}
    (cs : Fin k → α) (V : Fin n → α) (S : α) :
    Fin.append cs (Fin.snoc V S) = Fin.snoc (Fin.append cs V) S := by
  funext j
  by_cases hlt : j.1 < k
  · have hj1 : j = Fin.castAdd (n + 1) ⟨j.1, hlt⟩ := by ext; rfl
    have hj2 : j = (Fin.castAdd n ⟨j.1, hlt⟩).castSucc := by ext; rfl
    conv_lhs => rw [hj1, Fin.append_left]
    conv_rhs => rw [hj2, Fin.snoc_castSucc, Fin.append_left]
  · by_cases hlt2 : j.1 < k + n
    · have hj1 : j = Fin.natAdd k (⟨j.1 - k, by omega⟩ : Fin n).castSucc := by
        ext
        simp only [Fin.val_natAdd, Fin.val_castSucc]
        omega
      have hj2 : j = (Fin.natAdd k (⟨j.1 - k, by omega⟩ : Fin n)).castSucc := by
        ext
        simp only [Fin.val_castSucc, Fin.val_natAdd]
        omega
      conv_lhs => rw [hj1, Fin.append_right, Fin.snoc_castSucc]
      conv_rhs => rw [hj2, Fin.snoc_castSucc, Fin.append_right]
    · have hj1 : j = Fin.natAdd k (Fin.last n) := by
        ext
        simp only [Fin.val_natAdd, Fin.val_last]
        omega
      have hj2 : j = Fin.last (k + n) := by
        ext
        simp only [Fin.val_last]
        omega
      conv_lhs => rw [hj1, Fin.append_right, Fin.snoc_last]
      conv_rhs => rw [hj2]
      exact (Fin.snoc_last (α := fun _ ↦ α) S (Fin.append cs V)).symm

private theorem realize_transColorFormula {L : ExtVocab} (A : ExtStructure.{u} L)
    {k : ℕ} (cs : Fin k → Set A.Univ) {m n : ℕ} (φ : MSOFormula (L.addColors k) m n)
    (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    (transColorFormula k φ).Realize A v (Fin.append cs V) ↔
      φ.Realize (A.withColors cs) v V := by
  induction φ with
  | eq x y => rfl
  | mem x X =>
    change v x ∈ Fin.append cs V (Fin.natAdd k X) ↔ v x ∈ V X
    rw [Fin.append_right]
  | rel R xs =>
    cases R with
    | old R => rfl
    | col i =>
      change v (xs 0) ∈ Fin.append cs V (Fin.castAdd _ i) ↔ v (xs 0) ∈ cs i
      rw [Fin.append_left]
  | setPred P Xs =>
    change A.setPredMap P (Fin.append cs V ∘ (Fin.natAdd k ∘ Xs)) ↔ A.setPredMap P (V ∘ Xs)
    have hcomp : Fin.append cs V ∘ (Fin.natAdd k ∘ Xs) = V ∘ Xs := by
      funext j
      simp
    rw [hcomp]
  | falsum => rfl
  | imp φ ψ ih₁ ih₂ =>
    change ((transColorFormula k φ).Realize A v (Fin.append cs V) →
        (transColorFormula k ψ).Realize A v (Fin.append cs V)) ↔
      (φ.Realize (A.withColors cs) v V → ψ.Realize (A.withColors cs) v V)
    exact imp_congr (ih₁ v V) (ih₂ v V)
  | ex φ ih =>
    change (∃ a, (transColorFormula k φ).Realize A (Fin.snoc v a) (Fin.append cs V)) ↔
      ∃ a, φ.Realize (A.withColors cs) (Fin.snoc v a) V
    exact exists_congr fun a ↦ ih (Fin.snoc v a) V
  | exSet φ ih =>
    change (∃ S, (transColorFormula k φ).Realize A v (Fin.snoc (Fin.append cs V) S)) ↔
      ∃ S, φ.Realize (A.withColors cs) v (Fin.snoc V S)
    refine exists_congr fun S ↦ ?_
    rw [← append_snoc_eq]
    exact ih v (Fin.snoc V S)

/-- Quantify existentially over `k` free set variables (binding from last to first). -/
private def exSets {L : ExtVocab} {m : ℕ} : (k : ℕ) → MSOFormula L m k → MSOFormula L m 0
  | 0, φ => φ
  | k + 1, φ => exSets k (.exSet φ)

private theorem realize_exSets {L : ExtVocab} (A : ExtStructure.{u} L) {m : ℕ}
    (k : ℕ) (φ : MSOFormula L m k) (v : Fin m → A.Univ) :
    (exSets k φ).Realize A v Fin.elim0 ↔ ∃ cs : Fin k → Set A.Univ, φ.Realize A v cs := by
  induction k with
  | zero =>
    simp only [exSets]
    constructor
    · intro h
      exact ⟨Fin.elim0, h⟩
    · rintro ⟨cs, hcs⟩
      have h : cs = Fin.elim0 := by
        funext i
        exact i.elim0
      rwa [h] at hcs
  | succ k ih =>
    simp only [exSets, ih, MSOFormula.realize_exSet]
    constructor
    · rintro ⟨cs, S, h⟩
      exact ⟨Fin.snoc cs S, h⟩
    · rintro ⟨cs, h⟩
      refine ⟨Fin.init cs, cs (Fin.last k), ?_⟩
      simpa [Fin.snoc_init_self] using h

private theorem backwards_colouring {L : ExtVocab} (k : ℕ) (φ : MSOSentence (L.addColors k)) :
    ∃ ψ : MSOSentence L, ∀ (A : ExtStructure.{u} L),
      ψ.Models A ↔ ∃ B, (AtomicTransduction.colouring L k).Relates A B ∧ φ.Models B := by
  refine ⟨exSets k (transColorFormula k φ), fun A ↦ ?_⟩
  rw [MSOFormula.models_iff_realize, realize_exSets]
  constructor
  · rintro ⟨cs, hcs⟩
    refine ⟨A.withColors cs, ⟨cs, rfl⟩, ?_⟩
    have h := (realize_transColorFormula A cs φ Fin.elim0 Fin.elim0).1
    have happ : Fin.append cs (Fin.elim0 : Fin 0 → Set A.Univ) = cs := by
      funext i
      have hi : i = Fin.castAdd 0 i := by ext; rfl
      conv_lhs => rw [hi]
      exact Fin.append_left cs Fin.elim0 i
    rw [happ] at h
    exact h hcs
  · rintro ⟨B, ⟨cs, rfl⟩, hB⟩
    refine ⟨cs, ?_⟩
    have h := (realize_transColorFormula A cs φ Fin.elim0 Fin.elim0).2 hB
    have happ : Fin.append cs (Fin.elim0 : Fin 0 → Set A.Univ) = cs := by
      funext i
      have hi : i = Fin.castAdd 0 i := by ext; rfl
      conv_lhs => rw [hi]
      exact Fin.append_left cs Fin.elim0 i
    rwa [happ] at h

/-! #### Step 2: Backwards translation for `MSO`-interpretation -/

/-- Translate a formula over `L'` backwards along an interpretation `I : MSOInterpretation L L'`. -/
private def transInterpFormula {L L' : ExtVocab} (I : MSOInterpretation L L') :
    {m n : ℕ} → MSOFormula L' m n → MSOFormula L m n
  | _, _, .eq x y => .eq x y
  | _, _, .mem x X => .mem x X
  | _, _, .rel R xs => (I.relFormula R).rename xs Fin.elim0
  | _, _, .setPred P Xs => (I.setPredFormula P).rename Fin.elim0 Xs
  | _, _, .falsum => .falsum
  | _, _, .imp φ ψ => .imp (transInterpFormula I φ) (transInterpFormula I ψ)
  | m, _, .ex φ =>
    .ex (.and (I.domain.rename ![Fin.last m] Fin.elim0) (transInterpFormula I φ))
  | m, n, .exSet φ =>
    .exSet (.and
      (.all (.imp (.mem (Fin.last m) (Fin.last n))
        (I.domain.rename ![Fin.last m] Fin.elim0)))
      (transInterpFormula I φ))

private theorem realize_transInterpFormula {L L' : ExtVocab} (I : MSOInterpretation L L')
    (A : ExtStructure.{u} L) {m n : ℕ} (φ : MSOFormula L' m n)
    (v : Fin m → (I.apply A).Univ) (V : Fin n → Set (I.apply A).Univ) :
    (transInterpFormula I φ).Realize A (fun i ↦ (v i).1) (fun j ↦ Subtype.val '' V j) ↔
      φ.Realize (I.apply A) v V := by
  induction φ with
  | eq x y =>
    exact Subtype.val_inj
  | mem x X =>
    exact Subtype.val_injective.mem_set_image
  | rel R xs =>
    have hcomp : (fun i ↦ (v i).1) ∘ xs = fun i ↦ (v (xs i)).1 := rfl
    have h0 : (fun j ↦ Subtype.val '' V j) ∘ (Fin.elim0 : Fin 0 → Fin _) = Fin.elim0 := by
      funext i
      exact i.elim0
    simp only [transInterpFormula, MSOFormula.realize_rename, hcomp, h0, MSOFormula.realize_rel]
    rfl
  | setPred P Xs =>
    have hcomp : (fun j ↦ Subtype.val '' V j) ∘ Xs = fun j ↦ Subtype.val '' (V (Xs j)) := rfl
    have h0 : (fun i ↦ (v i).1) ∘ (Fin.elim0 : Fin 0 → Fin _) = Fin.elim0 := by
      funext i
      exact i.elim0
    simp only [transInterpFormula, MSOFormula.realize_rename, hcomp, h0,
      MSOFormula.realize_setPred]
    rfl
  | falsum => rfl
  | imp φ ψ ih₁ ih₂ =>
    simp only [transInterpFormula, MSOFormula.realize_imp, ih₁, ih₂]
  | ex φ ih =>
    rename_i m' n'
    simp only [transInterpFormula, MSOFormula.realize_ex, MSOFormula.realize_and,
      MSOFormula.realize_rename]
    constructor
    · rintro ⟨a, ha, hφ⟩
      have ha' : I.domain.Realize A ![a] Fin.elim0 := by
        have h1 : Fin.snoc (fun i ↦ (v i).1) a ∘ ![Fin.last m'] = ![a] := by
          funext i
          fin_cases i
          simp
        have h2 : (fun j ↦ Subtype.val '' V j) ∘ (Fin.elim0 : Fin 0 → Fin n') = Fin.elim0 := by
          funext i
          exact i.elim0
        rwa [h1, h2] at ha
      let x : (I.apply A).Univ := ⟨a, ha'⟩
      let v' : Fin (m' + 1) → (I.apply A).Univ := Fin.snoc v x
      refine ⟨x, ?_⟩
      have hsnoc : (fun i ↦ (v' i).1) = Fin.snoc (fun i ↦ (v i).1) a := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · dsimp only [v']
          rw [Fin.snoc_last, Fin.snoc_last]
        · intro j
          dsimp only [v']
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      rw [← hsnoc] at hφ
      exact (ih v' V).1 hφ
    · rintro ⟨x, hφ⟩
      let v' : Fin (m' + 1) → (I.apply A).Univ := Fin.snoc v x
      refine ⟨x.1, ?_, ?_⟩
      · have h1 : Fin.snoc (fun i ↦ (v i).1) x.1 ∘ ![Fin.last m'] = ![x.1] := by
          funext i
          fin_cases i
          simp
        have h2 : (fun j ↦ Subtype.val '' V j) ∘ (Fin.elim0 : Fin 0 → Fin n') = Fin.elim0 := by
          funext i
          exact i.elim0
        rw [h1, h2]
        exact x.2
      · have hsnoc : (fun i ↦ (v' i).1) = Fin.snoc (fun i ↦ (v i).1) x.1 := by
          funext i
          refine Fin.lastCases ?_ ?_ i
          · simp [v']
          · intro j
            simp [v']
        rw [← hsnoc]
        exact (ih v' V).2 hφ
  | exSet φ ih =>
    rename_i m' n'
    simp only [transInterpFormula, MSOFormula.realize_exSet, MSOFormula.realize_and,
      MSOFormula.realize_all, MSOFormula.realize_imp, MSOFormula.realize_mem,
      MSOFormula.realize_rename]
    constructor
    · rintro ⟨S, hSdom, hφ⟩
      let T : Set (I.apply A).Univ := {x | x.1 ∈ S}
      have hTimg : Subtype.val '' T = S := by
        ext a
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact hx
        · intro ha
          have hdom : I.domain.Realize A ![a] Fin.elim0 := by
            let v1 : Fin (m' + 1) → A.Univ := Fin.snoc (fun i ↦ (v i).1) a
            let V1 : Fin (n' + 1) → Set A.Univ := Fin.snoc (fun j ↦ Subtype.val '' V j) S
            have ha' : v1 (Fin.last m') ∈ V1 (Fin.last n') := by
              simp [v1, V1, ha]
            have hd := hSdom a ha'
            have h1 : v1 ∘ ![Fin.last m'] = ![a] := by
              funext i
              fin_cases i
              simp [v1]
            have h2 : V1 ∘ (Fin.elim0 : Fin 0 → Fin (n' + 1)) = Fin.elim0 := by
              funext i
              exact i.elim0
            rwa [h1, h2] at hd
          exact ⟨⟨a, hdom⟩, ha, rfl⟩
      let V' : Fin (n' + 1) → Set (I.apply A).Univ := Fin.snoc V T
      refine ⟨T, ?_⟩
      have hsnoc : (fun j ↦ Subtype.val '' V' j) =
          Fin.snoc (fun j ↦ Subtype.val '' V j) S := by
        funext j
        refine Fin.lastCases ?_ ?_ j
        · simp [V', hTimg]
        · intro i
          simp [V']
      rw [← hsnoc] at hφ
      exact (ih v V').1 hφ
    · rintro ⟨T, hφ⟩
      let V' : Fin (n' + 1) → Set (I.apply A).Univ := Fin.snoc V T
      refine ⟨Subtype.val '' T, ?_, ?_⟩
      · intro a ha
        have ha' : a ∈ Subtype.val '' T := by simpa using ha
        rcases ha' with ⟨⟨a', ha'dom⟩, _, rfl⟩
        have h1 : Fin.snoc (fun i ↦ (v i).1) a' ∘ ![Fin.last m'] = ![a'] := by
          funext i
          fin_cases i
          simp
        have h2 : Fin.snoc (fun j ↦ Subtype.val '' V j) (Subtype.val '' T) ∘
            (Fin.elim0 : Fin 0 → Fin (n' + 1)) = Fin.elim0 := by
          funext i
          exact i.elim0
        rw [h1, h2]
        exact ha'dom
      · have hsnoc : (fun j ↦ Subtype.val '' V' j) =
            Fin.snoc (fun j ↦ Subtype.val '' V j) (Subtype.val '' T) := by
          funext j
          refine Fin.lastCases ?_ ?_ j
          · simp [V']
          · intro i
            simp [V']
        rw [← hsnoc]
        exact (ih v V').2 hφ

private theorem backwards_interpretation {L L' : ExtVocab} (I : MSOInterpretation L L')
    (φ : MSOSentence L') :
    ∃ ψ : MSOSentence L, ∀ (A : ExtStructure.{u} L),
      ψ.Models A ↔ ∃ B, (AtomicTransduction.interpretation I).Relates A B ∧ φ.Models B := by
  refine ⟨transInterpFormula I φ, fun A ↦ ?_⟩
  have h := realize_transInterpFormula I A φ Fin.elim0 Fin.elim0
  have hv : (fun i : Fin 0 ↦ ((Fin.elim0 i : (I.apply A).Univ)).1) = Fin.elim0 := by
    funext i
    exact i.elim0
  have hV : (fun j : Fin 0 ↦ Subtype.val '' (Fin.elim0 j : Set (I.apply A).Univ)) = Fin.elim0 := by
    funext i
    exact i.elim0
  rw [hv, hV] at h
  simp only [AtomicTransduction.Relates, exists_eq_left]
  exact h

/-! #### Step 3: Backwards translation for `k`-copying -/

/-- Index into the flattened `(k + 1) * n` set variables representing `n` subsets of
`A.Univ × Fin (k + 1)` by their `(k + 1)` slices. Using `(k + 1) * n` makes
`(k + 1) * (n + 1) = (k + 1) * n + (k + 1)` and `(k + 1) * 0 = 0` definitionally equal. -/
private def sliceIdx {k n : ℕ} (X : Fin n) (c : Fin (k + 1)) : Fin ((k + 1) * n) :=
  ⟨(k + 1) * X.1 + c.1, by
    have hX : X.1 + 1 ≤ n := X.2
    have h1 : (k + 1) * (X.1 + 1) ≤ (k + 1) * n := Nat.mul_le_mul_left (k + 1) hX
    have h2 : (k + 1) * X.1 + c.1 < (k + 1) * (X.1 + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.add_lt_add_left c.2 _
    exact lt_of_lt_of_le h2 h1⟩

/-- Slice a tuple of `n` subsets of `A.Univ × Fin (k + 1)` into `(k + 1) * n` subsets of
`A.Univ`. -/
private def flattenSlices {α : Type*} {k n : ℕ} (V : Fin n → Set (α × Fin (k + 1))) :
    Fin ((k + 1) * n) → Set α :=
  fun idx ↦
    let X : Fin n := ⟨idx.1 / (k + 1), Nat.div_lt_of_lt_mul idx.2⟩
    let c : Fin (k + 1) := ⟨idx.1 % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
    {a : α | (a, c) ∈ V X}

private theorem flattenSlices_sliceIdx {α : Type*} {k n : ℕ}
    (V : Fin n → Set (α × Fin (k + 1))) (X : Fin n) (c : Fin (k + 1)) :
    flattenSlices V (sliceIdx X c) = {a : α | (a, c) ∈ V X} := by
  have hk : 0 < k + 1 := Nat.succ_pos k
  have hdiv : ((k + 1) * X.1 + c.1) / (k + 1) = X.1 := by
    rw [Nat.mul_add_div hk, Nat.div_eq_of_lt c.2, Nat.add_zero]
  have hmod : ((k + 1) * X.1 + c.1) % (k + 1) = c.1 := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt c.2]
  have hX : (⟨((k + 1) * X.1 + c.1) / (k + 1),
      Nat.div_lt_of_lt_mul (sliceIdx X c).2⟩ : Fin n) = X := by
    ext
    exact hdiv
  have hc : (⟨((k + 1) * X.1 + c.1) % (k + 1), Nat.mod_lt _ hk⟩ : Fin (k + 1)) = c := by
    ext
    exact hmod
  change {a : α | (a, ⟨((k + 1) * X.1 + c.1) % (k + 1), Nat.mod_lt _ hk⟩) ∈
      V ⟨((k + 1) * X.1 + c.1) / (k + 1), Nat.div_lt_of_lt_mul (sliceIdx X c).2⟩} =
    {a : α | (a, c) ∈ V X}
  rw [hX, hc]

/-- Append `k + 1` slices of a single set `S : Set (α × Fin (k + 1))` to `flattenSlices V`. -/
private theorem flattenSlices_snoc {α : Type*} {k n : ℕ}
    (V : Fin n → Set (α × Fin (k + 1))) (S : Set (α × Fin (k + 1))) :
    flattenSlices (Fin.snoc V S) =
      Fin.append (flattenSlices V) (fun c : Fin (k + 1) ↦ {a : α | (a, c) ∈ S}) := by
  funext idx
  have hk : 0 < k + 1 := Nat.succ_pos k
  by_cases hlt : idx.1 < (k + 1) * n
  · have hq : idx.1 / (k + 1) < n := Nat.div_lt_of_lt_mul hlt
    have heq : idx = Fin.castAdd (k + 1) ⟨idx.1, hlt⟩ := by ext; rfl
    rw [heq, Fin.append_left]
    simp only [flattenSlices, Fin.castAdd_mk]
    have hsnoc : Fin.snoc (α := fun _ ↦ Set (α × Fin (k + 1))) V S
        ⟨idx.1 / (k + 1), Nat.lt_succ_of_lt hq⟩ =
        V ⟨idx.1 / (k + 1), hq⟩ := by
      have hcast : (⟨idx.1 / (k + 1), Nat.lt_succ_of_lt hq⟩ : Fin (n + 1)) =
          (⟨idx.1 / (k + 1), hq⟩ : Fin n).castSucc := rfl
      rw [hcast]
      exact Fin.snoc_castSucc (α := fun _ ↦ Set (α × Fin (k + 1))) S V ⟨idx.1 / (k + 1), hq⟩
    simp [hsnoc]
  · have hge : (k + 1) * n ≤ idx.1 := Nat.le_of_not_lt hlt
    have hdiff : idx.1 - (k + 1) * n < k + 1 := by
      have hlt2 : idx.1 < (k + 1) * n + (k + 1) := idx.2
      omega
    have heq : idx = Fin.natAdd ((k + 1) * n) ⟨idx.1 - (k + 1) * n, hdiff⟩ := by
      ext
      simp only [Fin.val_natAdd]
      omega
    rw [heq, Fin.append_right]
    have hdiv : ((k + 1) * n + (idx.1 - (k + 1) * n)) / (k + 1) = n := by
      rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hdiff, Nat.add_zero]
    have hmod : ((k + 1) * n + (idx.1 - (k + 1) * n)) % (k + 1) = idx.1 - (k + 1) * n := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hdiff]
    simp only [flattenSlices, Fin.natAdd_mk]
    have hlast : (⟨((k + 1) * n + (idx.1 - (k + 1) * n)) / (k + 1),
        Nat.div_lt_of_lt_mul
          (Fin.natAdd ((k + 1) * n) ⟨idx.1 - (k + 1) * n, hdiff⟩).2⟩ : Fin (n + 1)) =
        Fin.last n := by
      ext
      exact hdiv
    have hrem : (⟨((k + 1) * n + (idx.1 - (k + 1) * n)) % (k + 1),
        Nat.mod_lt _ hk⟩ : Fin (k + 1)) = ⟨idx.1 - (k + 1) * n, hdiff⟩ := by
      ext
      exact hmod
    rw [hlast, hrem, Fin.snoc_last]

/-- Existentially quantify `r` trailing set variables (from index `n` up to `n + r - 1`). -/
private def exSetBlock {L : ExtVocab} {m : ℕ} :
    {n : ℕ} → (r : ℕ) → MSOFormula L m (n + r) → MSOFormula L m n
  | _, 0, φ => φ
  | _, r + 1, φ => exSetBlock r (.exSet φ)

private theorem realize_exSetBlock {L : ExtVocab} (A : ExtStructure.{u} L) {m n : ℕ}
    (r : ℕ) (φ : MSOFormula L m (n + r)) (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    (exSetBlock r φ).Realize A v V ↔
      ∃ W : Fin r → Set A.Univ, φ.Realize A v (Fin.append V W) := by
  induction r generalizing n with
  | zero =>
    simp only [exSetBlock]
    constructor
    · intro h
      refine ⟨Fin.elim0, ?_⟩
      have happ : Fin.append V (Fin.elim0 : Fin 0 → Set A.Univ) = V := by
        funext i
        have hi : i = Fin.castAdd 0 i := by ext; rfl
        conv_lhs => rw [hi]
        exact Fin.append_left V Fin.elim0 i
      rwa [happ]
    · rintro ⟨W, hW⟩
      have hW0 : W = Fin.elim0 := by
        funext i
        exact i.elim0
      have happ : Fin.append V (Fin.elim0 : Fin 0 → Set A.Univ) = V := by
        funext i
        have hi : i = Fin.castAdd 0 i := by ext; rfl
        conv_lhs => rw [hi]
        exact Fin.append_left V Fin.elim0 i
      rwa [hW0, happ] at hW
  | succ r ih =>
    simp only [exSetBlock, ih, MSOFormula.realize_exSet]
    constructor
    · rintro ⟨W, S, h⟩
      refine ⟨Fin.snoc W S, ?_⟩
      rwa [append_snoc_eq]
    · rintro ⟨W, h⟩
      refine ⟨Fin.init W, W (Fin.last r), ?_⟩
      rw [← append_snoc_eq]
      simpa [Fin.snoc_init_self] using h

/-- Translate a formula over `L.addCopies k` to a formula over `L`, parameterized by the fixed
copy-layer assignment `ρ : Fin m → Fin (k + 1)` of the free element variables. -/
private def transCopyFormula {L : ExtVocab} (k : ℕ) :
    {m n : ℕ} → (Fin m → Fin (k + 1)) → MSOFormula (L.addCopies k) m n →
      MSOFormula L m ((k + 1) * n)
  | _, _, ρ, .eq x y => if ρ x = ρ y then .eq x y else .falsum
  | _, _, ρ, .mem x X => .mem x (sliceIdx X (ρ x))
  | _, _, ρ, .rel (.old R) xs =>
    if ∀ j, ρ (xs j) = 0 then .rel R xs else .falsum
  | _, _, ρ, .rel (.copy i) xs =>
    if ρ (xs 0) = i ∧ ρ (xs 1) = 0 then .eq (xs 0) (xs 1) else .falsum
  | _, _, _, .setPred P Xs =>
    let zeroCheck : MSOFormula L _ _ :=
      .bigAnd ((List.finRange _).flatMap fun j ↦
        (List.finRange (k + 1)).filterMap fun c ↦
          if c = 0 then none else some (.emptySet (sliceIdx (Xs j) c)))
    .and zeroCheck (.setPred P (fun j ↦ sliceIdx (Xs j) 0))
  | _, _, _, .falsum => .falsum
  | _, _, ρ, .imp φ ψ => .imp (transCopyFormula k ρ φ) (transCopyFormula k ρ ψ)
  | _, _, ρ, .ex φ =>
    .bigOr ((List.finRange (k + 1)).map fun c ↦ .ex (transCopyFormula k (Fin.snoc ρ c) φ))
  | _, _, ρ, .exSet φ =>
    exSetBlock (k + 1) (transCopyFormula k ρ φ)

private theorem realize_transCopyFormula {L : ExtVocab} (A : ExtStructure.{u} L)
    (k : ℕ) {m n : ℕ} (φ : MSOFormula (L.addCopies k) m n)
    (v : Fin m → A.Univ × Fin (k + 1)) (V : Fin n → Set (A.Univ × Fin (k + 1))) :
    (transCopyFormula k (fun i ↦ (v i).2) φ).Realize A (fun i ↦ (v i).1) (flattenSlices V) ↔
      φ.Realize (A.copy k) v V := by
  induction φ with
  | eq x y =>
    change (if (v x).2 = (v y).2 then MSOFormula.eq x y else MSOFormula.falsum).Realize
        A (fun i ↦ (v i).1) (flattenSlices V) ↔ v x = v y
    by_cases h : (v x).2 = (v y).2
    · simp [h, Prod.ext_iff]
    · simp [h, Prod.ext_iff]
  | mem x X =>
    change (v x).1 ∈ flattenSlices V (sliceIdx X (v x).2) ↔ v x ∈ V X
    rw [flattenSlices_sliceIdx]
    rfl
  | rel R xs =>
    cases R with
    | old R =>
      change (if ∀ j, (v (xs j)).2 = 0 then MSOFormula.rel R xs else MSOFormula.falsum).Realize
          A (fun i ↦ (v i).1) (flattenSlices V) ↔
        (∀ j, (v (xs j)).2 = 0) ∧ A.relMap R (fun j ↦ (v (xs j)).1)
      by_cases h : ∀ j, (v (xs j)).2 = 0
      · simp [h, Function.comp_def]
      · simp [h]
    | copy i =>
      change (if (v (xs 0)).2 = i ∧ (v (xs 1)).2 = 0 then MSOFormula.eq (xs 0) (xs 1)
          else MSOFormula.falsum).Realize A (fun i ↦ (v i).1) (flattenSlices V) ↔
        (v (xs 0)).2 = i ∧ (v (xs 1)).2 = 0 ∧ (v (xs 0)).1 = (v (xs 1)).1
      by_cases h : (v (xs 0)).2 = i ∧ (v (xs 1)).2 = 0
      · simp [h]
      · simp only [h, ↓reduceIte, MSOFormula.realize_falsum, false_iff]
        tauto
  | setPred P Xs =>
    simp only [transCopyFormula, MSOFormula.realize_and, MSOFormula.realize_bigAnd]
    change (∀ ψ ∈ _, _) ∧ A.setPredMap P (flattenSlices V ∘ fun j ↦ sliceIdx (Xs j) 0) ↔
      (∀ j, ∀ p ∈ (V ∘ Xs) j, p.2 = 0) ∧
        A.setPredMap P (fun j ↦ {a : A.Univ | (a, (0 : Fin (k + 1))) ∈ (V ∘ Xs) j})
    have hP : A.setPredMap P (flattenSlices V ∘ fun j ↦ sliceIdx (Xs j) 0) ↔
        A.setPredMap P (fun j ↦ {a : A.Univ | (a, (0 : Fin (k + 1))) ∈ (V ∘ Xs) j}) := by
      have hfun : (flattenSlices V ∘ fun j ↦ sliceIdx (Xs j) 0) =
          (fun j ↦ {a : A.Univ | (a, (0 : Fin (k + 1))) ∈ V (Xs j)}) := by
        funext j
        exact flattenSlices_sliceIdx V (Xs j) 0
      rw [hfun]
      rfl
    refine and_congr ?_ hP
    constructor
    · intro h j p hp
      by_contra hne
      have hemp := h (MSOFormula.emptySet (sliceIdx (Xs j) p.2)) (by
        refine List.mem_flatMap.2 ⟨j, List.mem_finRange j, ?_⟩
        refine List.mem_filterMap.2 ⟨p.2, List.mem_finRange p.2, ?_⟩
        simp [hne])
      rw [MSOFormula.realize_emptySet, flattenSlices_sliceIdx] at hemp
      have : p.1 ∈ {a : A.Univ | (a, p.2) ∈ V (Xs j)} := hp
      rw [hemp] at this
      exact this
    · intro h ψ hψ
      rcases List.mem_flatMap.1 hψ with ⟨j, _, hj⟩
      rcases List.mem_filterMap.1 hj with ⟨c, _, hc⟩
      by_cases h0 : c = 0
      · simp [h0] at hc
      · simp only [h0, ↓reduceIte, Option.some.injEq] at hc
        subst hc
        rw [MSOFormula.realize_emptySet, flattenSlices_sliceIdx]
        ext a
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro ha
        exact h0 (h j (a, c) ha)
  | falsum => rfl
  | imp φ ψ ih₁ ih₂ =>
    change ((transCopyFormula k (fun i ↦ (v i).2) φ).Realize A (fun i ↦ (v i).1) (flattenSlices V) →
        (transCopyFormula k (fun i ↦ (v i).2) ψ).Realize A (fun i ↦ (v i).1) (flattenSlices V)) ↔
      (φ.Realize (A.copy k) v V → ψ.Realize (A.copy k) v V)
    exact imp_congr (ih₁ v V) (ih₂ v V)
  | ex φ ih =>
    change (MSOFormula.bigOr _).Realize A (fun i ↦ (v i).1) (flattenSlices V) ↔
      ∃ x : A.Univ × Fin (k + 1), φ.Realize (A.copy k) (Fin.snoc v x) V
    rw [MSOFormula.realize_bigOr]
    constructor
    · rintro ⟨ψ, hψ, hsat⟩
      rcases List.mem_map.1 hψ with ⟨c, _, rfl⟩
      rcases hsat with ⟨a, ha⟩
      let v' : Fin _ → A.Univ × Fin (k + 1) := Fin.snoc v (a, c)
      refine ⟨(a, c), ?_⟩
      have h1 : (fun i ↦ (v' i).2) = Fin.snoc (fun i ↦ (v i).2) c := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [v']
        · intro j
          simp [v']
      have h2 : (fun i ↦ (v' i).1) = Fin.snoc (fun i ↦ (v i).1) a := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [v']
        · intro j
          simp [v']
      rw [← h1, ← h2] at ha
      exact (ih v' V).1 ha
    · rintro ⟨⟨a, c⟩, ha⟩
      let v' : Fin _ → A.Univ × Fin (k + 1) := Fin.snoc v (a, c)
      refine ⟨.ex (transCopyFormula k (Fin.snoc (fun i ↦ (v i).2) c) φ),
        List.mem_map.2 ⟨c, List.mem_finRange c, rfl⟩, a, ?_⟩
      have h1 : (fun i ↦ (v' i).2) = Fin.snoc (fun i ↦ (v i).2) c := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [v']
        · intro j
          simp [v']
      have h2 : (fun i ↦ (v' i).1) = Fin.snoc (fun i ↦ (v i).1) a := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [v']
        · intro j
          simp [v']
      rw [← h1, ← h2]
      exact (ih v' V).2 ha
  | exSet φ ih =>
    change (exSetBlock (k + 1) (transCopyFormula k (fun i ↦ (v i).2) φ)).Realize
        A (fun i ↦ (v i).1) (flattenSlices V) ↔
      ∃ S : Set (A.Univ × Fin (k + 1)), φ.Realize (A.copy k) v (Fin.snoc V S)
    rw [realize_exSetBlock]
    constructor
    · rintro ⟨W, hW⟩
      let S : Set (A.Univ × Fin (k + 1)) := {p | p.1 ∈ W p.2}
      refine ⟨S, ?_⟩
      have hslice : Fin.append (flattenSlices V) W = flattenSlices (Fin.snoc V S) := by
        rw [flattenSlices_snoc]
        rfl
      rw [hslice] at hW
      exact (ih v (Fin.snoc V S)).1 hW
    · rintro ⟨S, hS⟩
      refine ⟨fun c ↦ {a : A.Univ | (a, c) ∈ S}, ?_⟩
      rw [← flattenSlices_snoc]
      exact (ih v (Fin.snoc V S)).2 hS

private theorem backwards_copying {L : ExtVocab} (k : ℕ) (φ : MSOSentence (L.addCopies k)) :
    ∃ ψ : MSOSentence L, ∀ (A : ExtStructure.{u} L),
      ψ.Models A ↔ ∃ B, (AtomicTransduction.copying L k).Relates A B ∧ φ.Models B := by
  refine ⟨transCopyFormula k Fin.elim0 φ, fun A ↦ ?_⟩
  have h := realize_transCopyFormula A k φ Fin.elim0 Fin.elim0
  have hρ : (fun i : Fin 0 ↦ ((Fin.elim0 i : A.Univ × Fin (k + 1))).2) = Fin.elim0 := by
    funext i
    exact i.elim0
  have hv : (fun i : Fin 0 ↦ ((Fin.elim0 i : A.Univ × Fin (k + 1))).1) = Fin.elim0 := by
    funext i
    exact i.elim0
  have hV : flattenSlices (k := k) (Fin.elim0 : Fin 0 → Set (A.Univ × Fin (k + 1))) =
      Fin.elim0 := by
    funext i
    exact i.elim0
  rw [hρ, hv, hV] at h
  simp only [AtomicTransduction.Relates, exists_eq_left]
  exact h

/-! #### Step 4: Backwards translation for filtering and full composition -/

private theorem backwards_filtering {L : ExtVocab} (χ φ : MSOSentence L) :
    ∃ ψ : MSOSentence L, ∀ (A : ExtStructure.{u} L),
      ψ.Models A ↔ ∃ B, (AtomicTransduction.filtering χ).Relates A B ∧ φ.Models B := by
  refine ⟨.and χ φ, fun A ↦ ?_⟩
  simp [AtomicTransduction.Relates]

/-- Constructive backwards translation of a sentence along a single atomic `MSO`-transduction. -/
def AtomicTransduction.backwardsTranslate {L₁ L₂ : ExtVocab} :
    AtomicTransduction L₁ L₂ → MSOSentence L₂ → MSOSentence L₁
  | .colouring _ k, φ => exSets k (transColorFormula k φ)
  | .copying _ k, φ => transCopyFormula k Fin.elim0 φ
  | .filtering χ, φ => .and χ φ
  | .interpretation I, φ => transInterpFormula I φ

/-- Semantic correctness of `AtomicTransduction.backwardsTranslate`. -/
theorem AtomicTransduction.models_backwardsTranslate_iff {L₁ L₂ : ExtVocab}
    (step : AtomicTransduction L₁ L₂) (φ₂ : MSOSentence L₂) (A : ExtStructure.{u} L₁) :
    (step.backwardsTranslate φ₂).Models A ↔ ∃ B, step.Relates A B ∧ φ₂.Models B := by
  cases step with
  | colouring k =>
    change (exSets k (transColorFormula k φ₂)).Models A ↔ _
    rw [MSOFormula.models_iff_realize, realize_exSets]
    constructor
    · rintro ⟨cs, hcs⟩
      refine ⟨A.withColors cs, ⟨cs, rfl⟩, ?_⟩
      have h := (realize_transColorFormula A cs φ₂ Fin.elim0 Fin.elim0).1
      have happ : Fin.append cs (Fin.elim0 : Fin 0 → Set A.Univ) = cs := by
        funext i
        have hi : i = Fin.castAdd 0 i := by ext; rfl
        conv_lhs => rw [hi]
        exact Fin.append_left cs Fin.elim0 i
      rw [happ] at h
      exact h hcs
    · rintro ⟨B, ⟨cs, rfl⟩, hB⟩
      refine ⟨cs, ?_⟩
      have h := (realize_transColorFormula A cs φ₂ Fin.elim0 Fin.elim0).2 hB
      have happ : Fin.append cs (Fin.elim0 : Fin 0 → Set A.Univ) = cs := by
        funext i
        have hi : i = Fin.castAdd 0 i := by ext; rfl
        conv_lhs => rw [hi]
        exact Fin.append_left cs Fin.elim0 i
      rwa [happ] at h
  | copying k =>
    change (transCopyFormula k Fin.elim0 φ₂).Models A ↔ _
    have h := realize_transCopyFormula A k φ₂ Fin.elim0 Fin.elim0
    have hρ : (fun i : Fin 0 ↦ ((Fin.elim0 i : A.Univ × Fin (k + 1))).2) = Fin.elim0 := by
      funext i; exact i.elim0
    have hv : (fun i : Fin 0 ↦ ((Fin.elim0 i : A.Univ × Fin (k + 1))).1) = Fin.elim0 := by
      funext i; exact i.elim0
    have hV : flattenSlices (k := k) (Fin.elim0 : Fin 0 → Set (A.Univ × Fin (k + 1))) =
        Fin.elim0 := by
      funext i; exact i.elim0
    rw [hρ, hv, hV] at h
    simp only [AtomicTransduction.Relates, exists_eq_left]
    exact h
  | filtering χ =>
    simp [AtomicTransduction.backwardsTranslate, AtomicTransduction.Relates]
  | interpretation I =>
    change (transInterpFormula I φ₂).Models A ↔ _
    have h := realize_transInterpFormula I A φ₂ Fin.elim0 Fin.elim0
    have hv : (fun i : Fin 0 ↦ ((Fin.elim0 i : (I.apply A).Univ)).1) = Fin.elim0 := by
      funext i; exact i.elim0
    have hV : (fun j : Fin 0 ↦ Subtype.val '' (Fin.elim0 j : Set (I.apply A).Univ)) =
        Fin.elim0 := by
      funext i; exact i.elim0
    rw [hv, hV] at h
    simp only [AtomicTransduction.Relates, exists_eq_left]
    exact h

/-- Constructive backwards translation of a sentence along a composite `MSO`-transduction. -/
def MSOTransduction.backwardsTranslate {L₁ L₂ : ExtVocab} :
    MSOTransduction L₁ L₂ → MSOSentence L₂ → MSOSentence L₁
  | .nil _, φ => φ
  | .cons step rest, φ => step.backwardsTranslate (rest.backwardsTranslate φ)

/-- Semantic correctness of `MSOTransduction.backwardsTranslate`. -/
theorem MSOTransduction.models_backwardsTranslate_iff {L₁ L₂ : ExtVocab}
    (τ : MSOTransduction L₁ L₂) (φ₂ : MSOSentence L₂) (A : ExtStructure.{u} L₁) :
    (τ.backwardsTranslate φ₂).Models A ↔ ∃ B, τ.Relates A B ∧ φ₂.Models B := by
  induction τ with
  | nil L =>
    simp [MSOTransduction.backwardsTranslate, MSOTransduction.Relates]
  | cons step rest ih =>
    rw [MSOTransduction.backwardsTranslate, step.models_backwardsTranslate_iff]
    simp only [MSOTransduction.Relates]
    constructor
    · rintro ⟨B, hAB, hB⟩
      rcases (ih φ₂ B).1 hB with ⟨C, hBC, hC⟩
      exact ⟨C, ⟨B, hAB, hBC⟩, hC⟩
    · rintro ⟨C, ⟨B, hAB, hBC⟩, hC⟩
      exact ⟨B, hAB, (ih φ₂ B).2 ⟨C, hBC, hC⟩⟩

/-- Backwards translation for a single atomic `MSO`-transduction. -/
theorem backwards_translation_atomic {L₁ L₂ : ExtVocab}
    (step : AtomicTransduction L₁ L₂) (φ₂ : MSOSentence L₂) :
    ∃ φ₁ : MSOSentence L₁, ∀ (A : ExtStructure.{u} L₁),
      φ₁.Models A ↔ ∃ B, step.Relates A B ∧ φ₂.Models B :=
  ⟨step.backwardsTranslate φ₂, step.models_backwardsTranslate_iff φ₂⟩

/-- **Backwards Translation Theorem** (Courcelle–Engelfriet, Theorem 1.40; `main.tex:153-157`):
for every `MSO`-transduction `τ` from `L₁` to `L₂` and every `MSO`-sentence `φ₂` over `L₂`,
there exists an `MSO`-sentence `φ₁` over `L₁` such that an `L₁`-structure `A` satisfies `φ₁`
if and only if `τ(A)` contains an `L₂`-structure satisfying `φ₂`. -/
theorem thm_backwards_translation {L₁ L₂ : ExtVocab}
    (τ : MSOTransduction L₁ L₂) (φ₂ : MSOSentence L₂) :
    ∃ φ₁ : MSOSentence L₁, ∀ (A : ExtStructure.{u} L₁),
      φ₁.Models A ↔ ∃ B, τ.Relates A B ∧ φ₂.Models B :=
  ⟨τ.backwardsTranslate φ₂, τ.models_backwardsTranslate_iff φ₂⟩

/-! ### Converting Extra Unary Colour Predicates to Free Set Variables -/

/-- Replace the `k` colour predicates in a formula over `L.addColors k` with `k` free set
variables. -/
def MSOFormula.uncolor {L : ExtVocab} (k : ℕ) {m n : ℕ}
    (φ : MSOFormula (L.addColors k) m n) : MSOFormula L m (k + n) :=
  transColorFormula k φ

theorem MSOFormula.realize_uncolor {L : ExtVocab} (A : ExtStructure.{u} L)
    {k : ℕ} (cs : Fin k → Set A.Univ) {m n : ℕ} (φ : MSOFormula (L.addColors k) m n)
    (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    (φ.uncolor k).Realize A v (Fin.append cs V) ↔ φ.Realize (A.withColors cs) v V :=
  realize_transColorFormula A cs φ v V

/-- Convert a sentence over `L.addColors 1` into a unary set-predicate formula
`MSOFormula L 0 1` whose single free set variable interprets the extra unary colour. -/
def MSOFormula.toUnarySetPred {L : ExtVocab} (φ : MSOSentence (L.addColors 1)) :
    MSOFormula L 0 1 :=
  φ.uncolor 1

theorem MSOFormula.realize_toUnarySetPred {L : ExtVocab} (A : ExtStructure.{u} L)
    (φ : MSOSentence (L.addColors 1)) (X : Set A.Univ) :
    φ.toUnarySetPred.Realize A Fin.elim0 ![X] ↔ φ.Models (A.withColors ![X]) := by
  have h := realize_uncolor A ![X] φ Fin.elim0 Fin.elim0
  have happ : Fin.append ![X] (Fin.elim0 : Fin 0 → Set A.Univ) = ![X] := by
    funext i
    fin_cases i
    rfl
  rw [happ] at h
  exact h

end Papers.arxiv_2512_02617
end
