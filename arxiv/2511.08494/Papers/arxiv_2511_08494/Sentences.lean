module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Guo, "First-Order Axiom Systems
   $\mathscr{E}_{d}$ and $\mathscr{E}_{da}$ Extending Tarski's $\mathscr{E}_{2}$ with Distance
   and Angle Function Symbols for Quantitative Euclidean Geometry", arXiv:2511.08494 (v1),
   https://arxiv.org/abs/2511.08494v1, DOI: https://doi.org/10.3390/math13213462. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Semantics
public import Papers.arxiv_2511_08494.Axioms

import Mathlib.Tactic.FinCases

/-!
# Tarski's `E_2`, Section 6.1 Syntactical Translation, and Paper Theorem Sentences

This module formalizes Tarski's single-sorted language `L(=, B, D)` and axioms `T1`–`T11`
(Appendix B), the Section 6.1 syntactical translation from `E_2` to `E_d` with its semantic
preservation theorem, and every compiled formal theorem, lemma, and corollary sentence of Sections 2
and 4 (`thm1SssAaaSentence` through `thm13VerticalAnglesEdaSentence`) with `@[simp]` realization
characterizations.

## Main declarations

- `Papers.arxiv_2511_08494.TarskiRel`, `tarskiLang`, `tarskiBetween`, `tarskiCong`,
  `t1Sentence` .. `t11Sentence`, `tarskiTheory`: Tarski's single-sorted plane Euclidean geometry.
- `Papers.arxiv_2511_08494.tarskiStructureOfEd`, `tarskiToEdSentence`,
  `realize_tarskiToEdSentence`: Section 6.1 syntactical translation `E_2 → E_d`.
- `Papers.arxiv_2511_08494.thm1SssAaaSentence` .. `thm13VerticalAnglesEdaSentence`: formal
  sentences of Theorems 1–13, Corollary 1, and Lemma 1.
-/

@[expose] public section

namespace Papers.arxiv_2511_08494

section TarskiE2

open FirstOrder Language

/-- Primitive relation symbols of Tarski's single-sorted language `L(=, B, D)`. -/
inductive TarskiRel : ℕ → Type
  | B : TarskiRel 3
  | D : TarskiRel 4

/-- Tarski's first-order language `L(=, B, D)` with no function symbols. -/
abbrev tarskiLang : Language :=
  ⟨fun _ ↦ Empty, TarskiRel⟩

/-- Semantic betweenness `B(a, b, c)` in a `tarskiLang`-structure. -/
def tarskiBetween {P : Type*} [tarskiLang.Structure P] (a b c : P) : Prop :=
  Structure.RelMap (L := tarskiLang) TarskiRel.B ![a, b, c]

/-- Semantic segment congruence `D(a, b, c, d)` in a `tarskiLang`-structure. -/
def tarskiCong {P : Type*} [tarskiLang.Structure P] (a b c d : P) : Prop :=
  Structure.RelMap (L := tarskiLang) TarskiRel.D ![a, b, c, d]

lemma tarskiBetween_iff {P : Type*} [tarskiLang.Structure P] (a b c : P) :
    tarskiBetween a b c ↔ Structure.RelMap (L := tarskiLang) TarskiRel.B ![a, b, c] := Iff.rfl

lemma tarskiCong_iff {P : Type*} [tarskiLang.Structure P] (a b c d : P) :
    tarskiCong a b c d ↔ Structure.RelMap (L := tarskiLang) TarskiRel.D ![a, b, c, d] := Iff.rfl

/-- Bound variable `i : Fin n` as a `tarskiLang`-term. -/
abbrev tbv {α : Type*} {n : ℕ} (i : Fin n) : tarskiLang.Term (α ⊕ Fin n) :=
  .var (.inr i)

/-- Atomic betweenness formula `B(t₀, t₁, t₂)` in `tarskiLang`. -/
def tbFml {α : Type*} {n : ℕ} (t₀ t₁ t₂ : tarskiLang.Term (α ⊕ Fin n)) :
    tarskiLang.BoundedFormula α n :=
  Language.Relations.boundedFormula (L := tarskiLang) TarskiRel.B ![t₀, t₁, t₂]

/-- Atomic congruence formula `D(t₀, t₁, t₂, t₃)` in `tarskiLang`. -/
def tdFml {α : Type*} {n : ℕ} (t₀ t₁ t₂ t₃ : tarskiLang.Term (α ⊕ Fin n)) :
    tarskiLang.BoundedFormula α n :=
  Language.Relations.boundedFormula (L := tarskiLang) TarskiRel.D ![t₀, t₁, t₂, t₃]

@[simp] lemma realize_tbFml {P : Type*} [tarskiLang.Structure P] {α : Type*} {n : ℕ}
    {v : α → P} {xs : Fin n → P} (t₀ t₁ t₂ : tarskiLang.Term (α ⊕ Fin n)) :
    (tbFml t₀ t₁ t₂).Realize v xs ↔
      tarskiBetween (t₀.realize (Sum.elim v xs)) (t₁.realize (Sum.elim v xs))
        (t₂.realize (Sum.elim v xs)) := by
  rw [tbFml, BoundedFormula.realize_rel, tarskiBetween_iff]
  exact iff_of_eq (congrArg (Structure.RelMap (L := tarskiLang) TarskiRel.B)
    (funext fun i ↦ by fin_cases i <;> rfl))

@[simp] lemma realize_tdFml {P : Type*} [tarskiLang.Structure P] {α : Type*} {n : ℕ}
    {v : α → P} {xs : Fin n → P} (t₀ t₁ t₂ t₃ : tarskiLang.Term (α ⊕ Fin n)) :
    (tdFml t₀ t₁ t₂ t₃).Realize v xs ↔
      tarskiCong (t₀.realize (Sum.elim v xs)) (t₁.realize (Sum.elim v xs))
        (t₂.realize (Sum.elim v xs)) (t₃.realize (Sum.elim v xs)) := by
  rw [tdFml, BoundedFormula.realize_rel, tarskiCong_iff]
  exact iff_of_eq (congrArg (Structure.RelMap (L := tarskiLang) TarskiRel.D)
    (funext fun i ↦ by fin_cases i <;> rfl))

/-- Lifts a bound-variable map `f : Fin m → Fin n` under one quantifier binder. -/
def finLift {m n : ℕ} (f : Fin m → Fin n) : Fin (m + 1) → Fin (n + 1) :=
  Fin.lastCases (Fin.last n) (fun i ↦ (f i).castSucc)

/-- Maps bound-variable indices of a closed-free-variable `tarskiLang`-term. -/
@[simp] def tarskiTermMapBound {m n : ℕ} (f : Fin m → Fin n) :
    tarskiLang.Term (Empty ⊕ Fin m) → tarskiLang.Term (Empty ⊕ Fin n)
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => .var (.inr (f i))
  | .func g _ => Empty.elim g

/-- Maps bound-variable indices of a closed-free-variable `tarskiLang`-formula. -/
@[simp] def tarskiMapBound {m n : ℕ} (f : Fin m → Fin n) :
    tarskiLang.BoundedFormula Empty m → tarskiLang.BoundedFormula Empty n
  | .falsum => .falsum
  | .equal t₁ t₂ => .equal (tarskiTermMapBound f t₁) (tarskiTermMapBound f t₂)
  | .rel R ts => .rel R (fun i ↦ tarskiTermMapBound f (ts i))
  | .imp φ₁ φ₂ => (tarskiMapBound f φ₁).imp (tarskiMapBound f φ₂)
  | .all φ => .all (tarskiMapBound (finLift f) φ)

lemma realize_tarskiTermMapBound {P : Type*} [tarskiLang.Structure P] {m n : ℕ}
    (f : Fin m → Fin n) (xs : Fin n → P) (t : tarskiLang.Term (Empty ⊕ Fin m)) :
    (tarskiTermMapBound f t).realize (Sum.elim Empty.elim xs) =
      t.realize (Sum.elim Empty.elim (xs ∘ f)) := by
  cases t with
  | var x => cases x with | inl e => exact e.elim | inr i => rfl
  | func g => exact g.elim

lemma realize_tarskiMapBound {P : Type*} [tarskiLang.Structure P] :
    ∀ {m n : ℕ} (f : Fin m → Fin n) (xs : Fin n → P) (φ : tarskiLang.BoundedFormula Empty m),
      (tarskiMapBound f φ).Realize Empty.elim xs ↔
        φ.Realize Empty.elim (xs ∘ f)
  | _, _, _, _, .falsum => Iff.rfl
  | _, _, f, xs, .equal t₁ t₂ => by
    simp only [tarskiMapBound, BoundedFormula.Realize, realize_tarskiTermMapBound]
  | _, _, f, xs, .rel R ts => by
    simp only [tarskiMapBound, BoundedFormula.Realize, realize_tarskiTermMapBound]
  | _, _, f, xs, .imp φ₁ φ₂ => by
    simp [tarskiMapBound, realize_tarskiMapBound f xs φ₁, realize_tarskiMapBound f xs φ₂]
  | m, n, f, xs, .all φ => by
    simp only [tarskiMapBound, BoundedFormula.realize_all]
    refine forall_congr' fun a ↦ ?_
    rw [realize_tarskiMapBound (finLift f) (Fin.snoc xs a) φ]
    have hcomp : Fin.snoc xs a ∘ finLift f = Fin.snoc (xs ∘ f) a := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [finLift, Fin.snoc_last]
      · intro j; simp [finLift, Fin.snoc_castSucc]
    rw [hcomp]

/-- `T1`: Symmetry of congruence `∀ p q, D(p, q, q, p)`. -/
def t1Sentence : tarskiLang.Sentence :=
  BoundedFormula.alls (tdFml (tbv (0 : Fin 2)) (tbv 1) (tbv 1) (tbv 0))

/-- `T2`: Transitivity of congruence `∀ p q s t u v, D(p q s t) ∧ D(p q u v) → D(s t u v)`. -/
def t2Sentence : tarskiLang.Sentence :=
  BoundedFormula.alls
    ((tdFml (tbv (0 : Fin 6)) (tbv 1) (tbv 2) (tbv 3) ⊓
      tdFml (tbv 0) (tbv 1) (tbv 4) (tbv 5)).imp
      (tdFml (tbv 2) (tbv 3) (tbv 4) (tbv 5)))

/-- `T3`: Identity of congruence `∀ p q t, D(p, q, t, t) → p = q`. -/
def t3Sentence : tarskiLang.Sentence :=
  BoundedFormula.alls
    ((tdFml (tbv (0 : Fin 3)) (tbv 1) (tbv 2) (tbv 2)).imp (Term.bdEqual (tbv 0) (tbv 1)))

/-- `T4`: Segment extension `∀ p q u v, ∃ a, B(p, q, a) ∧ D(q, a, u, v)`. -/
def t4Sentence : tarskiLang.Sentence :=
  BoundedFormula.alls
    ((tbFml (tbv (0 : Fin 5)) (tbv 1) (tbv 4) ⊓
      tdFml (tbv 1) (tbv 4) (tbv 2) (tbv 3)).ex : tarskiLang.BoundedFormula Empty 4)

/-- `T5`: Axiom of five segments. -/
def t5Sentence : tarskiLang.Sentence :=
  BoundedFormula.alls
    (((.not (Term.bdEqual (tbv (0 : Fin 8)) (tbv 1))) ⊓
      (tbFml (tbv 0) (tbv 1) (tbv 3) ⊓
        (tbFml (tbv 4) (tbv 5) (tbv 7) ⊓
          (tdFml (tbv 0) (tbv 2) (tbv 4) (tbv 6) ⊓
            (tdFml (tbv 0) (tbv 1) (tbv 4) (tbv 5) ⊓
              (tdFml (tbv 1) (tbv 2) (tbv 5) (tbv 6) ⊓
                tdFml (tbv 1) (tbv 3) (tbv 5) (tbv 7))))))).imp
      (tdFml (tbv 2) (tbv 3) (tbv 6) (tbv 7)))

/-- `T6`: Identity of betweenness `∀ p t, B(p, t, p) → p = t`. -/
def t6Sentence : tarskiLang.Sentence :=
  BoundedFormula.alls
    ((tbFml (tbv (0 : Fin 2)) (tbv 1) (tbv 0)).imp (Term.bdEqual (tbv 0) (tbv 1)))

/-- `T7`: Inner Pasch axiom `∀ a b c p q, B(b c p) ∧ B(a q b) → ∃ t, B(p t q) ∧ B(a t c)`. -/
def t7Sentence : tarskiLang.Sentence :=
  BoundedFormula.alls
    ((tbFml (tbv (1 : Fin 5)) (tbv 2) (tbv 3) ⊓
      tbFml (tbv 0) (tbv 4) (tbv 1)).imp
      ((tbFml (tbv (3 : Fin 6)) (tbv 5) (tbv 4) ⊓
        tbFml (tbv 0) (tbv 5) (tbv 2)).ex))

/-- `T8`: Lower dimension bound `∃ a b c, ¬B(a, b, c) ∧ ¬B(b, c, a) ∧ ¬B(c, a, b)`. -/
def t8Sentence : tarskiLang.Sentence :=
  BoundedFormula.exs
    ((.not (tbFml (tbv (0 : Fin 3)) (tbv 1) (tbv 2))) ⊓
      ((.not (tbFml (tbv 1) (tbv 2) (tbv 0))) ⊓
        (.not (tbFml (tbv 2) (tbv 0) (tbv 1)))))

/-- `T9`: Upper dimension bound (at most 2). -/
def t9Sentence : tarskiLang.Sentence :=
  BoundedFormula.alls
    (((.not (Term.bdEqual (tbv (0 : Fin 5)) (tbv 1))) ⊓
      (tdFml (tbv 2) (tbv 0) (tbv 2) (tbv 1) ⊓
        (tdFml (tbv 3) (tbv 0) (tbv 3) (tbv 1) ⊓
          tdFml (tbv 4) (tbv 0) (tbv 4) (tbv 1)))).imp
      (tbFml (tbv 2) (tbv 3) (tbv 4) ⊔
        (tbFml (tbv 3) (tbv 4) (tbv 2) ⊔ tbFml (tbv 4) (tbv 2) (tbv 3))))

/-- `T10`: Axiom of Euclid. -/
def t10Sentence : tarskiLang.Sentence :=
  BoundedFormula.alls
    (((.not (Term.bdEqual (tbv (0 : Fin 5)) (tbv 3))) ⊓
      (tbFml (tbv 1) (tbv 3) (tbv 2) ⊓ tbFml (tbv 0) (tbv 3) (tbv 4))).imp
      ((((tbFml (tbv (5 : Fin 7)) (tbv 4) (tbv 6) ⊓
        (tbFml (tbv 0) (tbv 1) (tbv 5) ⊓ tbFml (tbv 0) (tbv 2) (tbv 6))).ex).ex)))

/-- Index map sending cut variable `k` of `Φ` to `p` (`k + 1`) and preserving `k` parameters. -/
def t11MapPhi (k : ℕ) : Fin (k + 1) → Fin (k + 3) :=
  Fin.lastCases ⟨k + 1, by omega⟩ (fun i ↦ Fin.castAdd 3 i)

/-- Index map sending cut variable `k` of `Ψ` to `q` (`k + 2`) and preserving `k` parameters. -/
def t11MapPsi (k : ℕ) : Fin (k + 1) → Fin (k + 3) :=
  Fin.lastCases ⟨k + 2, by omega⟩ (fun i ↦ Fin.castAdd 3 i)

/-- `T11`: Dedekind continuity schema with `k` parameter variables. -/
def t11Sentence (k : ℕ) (Φ Ψ : tarskiLang.BoundedFormula Empty (k + 1)) :
    tarskiLang.Sentence :=
  let vA : Fin (k + 3) := ⟨k, by omega⟩
  let vP : Fin (k + 3) := ⟨k + 1, by omega⟩
  let vQ : Fin (k + 3) := ⟨k + 2, by omega⟩
  let Φ' := tarskiMapBound (t11MapPhi k) Φ
  let Ψ' := tarskiMapBound (t11MapPsi k) Ψ
  let ant : tarskiLang.BoundedFormula Empty k :=
    ((Φ' ⊓ Ψ').imp (tbFml (tbv vA) (tbv vP) (tbv vQ))).all.all.ex
  let consq : tarskiLang.BoundedFormula Empty k :=
    ((Φ' ⊓ Ψ').imp (tbFml (tbv vP) (tbv vA) (tbv vQ))).all.all.ex
  BoundedFormula.alls (ant.imp consq)

/-- Tarski's first-order theory `E_2` (`T1`–`T11`). -/
def tarskiTheory : tarskiLang.Theory :=
  { t1Sentence, t2Sentence, t3Sentence, t4Sentence, t5Sentence,
    t6Sentence, t7Sentence, t8Sentence, t9Sentence, t10Sentence } ∪
    { φ | ∃ (k : ℕ) (Φ Ψ : tarskiLang.BoundedFormula Empty (k + 1)),
      φ = t11Sentence k Φ Ψ }

@[simp] lemma realize_t1Sentence {P : Type*} [tarskiLang.Structure P] :
    (P ⊨ t1Sentence) ↔ ∀ p q : P, tarskiCong p q q p := by
  rw [Sentence.Realize, t1Sentence, BoundedFormula.realize_alls]
  refine ⟨fun h p q ↦ by simpa using h ![p, q], fun h xs ↦ ?_⟩
  have hxs : xs = ![xs 0, xs 1] := by funext i; fin_cases i <;> rfl
  rw [hxs]; simpa using h (xs 0) (xs 1)

@[simp] lemma realize_t2Sentence {P : Type*} [tarskiLang.Structure P] :
    (P ⊨ t2Sentence) ↔
      ∀ p q s t u v : P, tarskiCong p q s t ∧ tarskiCong p q u v → tarskiCong s t u v := by
  rw [Sentence.Realize, t2Sentence, BoundedFormula.realize_alls]
  refine ⟨fun h p q s t u v ↦ by simpa using h ![p, q, s, t, u, v], fun h xs ↦ ?_⟩
  have hxs : xs = ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5] := by funext i; fin_cases i <;> rfl
  rw [hxs]; simpa using h (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5)

@[simp] lemma realize_t3Sentence {P : Type*} [tarskiLang.Structure P] :
    (P ⊨ t3Sentence) ↔ ∀ p q t : P, tarskiCong p q t t → p = q := by
  rw [Sentence.Realize, t3Sentence, BoundedFormula.realize_alls]
  refine ⟨fun h p q t ↦ by simpa using h ![p, q, t], fun h xs ↦ ?_⟩
  have hxs : xs = ![xs 0, xs 1, xs 2] := by funext i; fin_cases i <;> rfl
  rw [hxs]; simpa using h (xs 0) (xs 1) (xs 2)

@[simp] lemma realize_t4Sentence {P : Type*} [tarskiLang.Structure P] :
    (P ⊨ t4Sentence) ↔
      ∀ p q u v : P, ∃ a : P, tarskiBetween p q a ∧ tarskiCong q a u v := by
  rw [Sentence.Realize, t4Sentence, BoundedFormula.realize_alls]
  refine ⟨fun h p q u v ↦ by simpa using h ![p, q, u, v], fun h xs ↦ ?_⟩
  have hxs : xs = ![xs 0, xs 1, xs 2, xs 3] := by funext i; fin_cases i <;> rfl
  rw [hxs]; simpa using h (xs 0) (xs 1) (xs 2) (xs 3)

@[simp] lemma realize_t5Sentence {P : Type*} [tarskiLang.Structure P] :
    (P ⊨ t5Sentence) ↔
      ∀ a b c d a' b' c' d' : P,
        (a ≠ b ∧ tarskiBetween a b d ∧ tarskiBetween a' b' d' ∧
          tarskiCong a c a' c' ∧ tarskiCong a b a' b' ∧
          tarskiCong b c b' c' ∧ tarskiCong b d b' d') →
        tarskiCong c d c' d' := by
  rw [Sentence.Realize, t5Sentence, BoundedFormula.realize_alls]
  refine ⟨fun h a b c d a' b' c' d' ↦ by simpa using h ![a, b, c, d, a', b', c', d'], fun h xs ↦ ?_⟩
  have hxs : xs = ![xs 0, xs 1, xs 2, xs 3, xs 4, xs 5, xs 6, xs 7] := by
    funext i; fin_cases i <;> rfl
  rw [hxs]; simpa using h (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) (xs 6) (xs 7)

@[simp] lemma realize_t6Sentence {P : Type*} [tarskiLang.Structure P] :
    (P ⊨ t6Sentence) ↔ ∀ p t : P, tarskiBetween p t p → p = t := by
  rw [Sentence.Realize, t6Sentence, BoundedFormula.realize_alls]
  refine ⟨fun h p t ↦ by simpa using h ![p, t], fun h xs ↦ ?_⟩
  have hxs : xs = ![xs 0, xs 1] := by funext i; fin_cases i <;> rfl
  rw [hxs]; simpa using h (xs 0) (xs 1)

@[simp] lemma realize_t7Sentence {P : Type*} [tarskiLang.Structure P] :
    (P ⊨ t7Sentence) ↔
      ∀ a b c p q : P, tarskiBetween b c p ∧ tarskiBetween a q b →
        ∃ t : P, tarskiBetween p t q ∧ tarskiBetween a t c := by
  rw [Sentence.Realize, t7Sentence, BoundedFormula.realize_alls]
  refine ⟨fun h a b c p q ↦ by simpa using h ![a, b, c, p, q], fun h xs ↦ ?_⟩
  have hxs : xs = ![xs 0, xs 1, xs 2, xs 3, xs 4] := by funext i; fin_cases i <;> rfl
  rw [hxs]; simpa using h (xs 0) (xs 1) (xs 2) (xs 3) (xs 4)

@[simp] lemma realize_t8Sentence {P : Type*} [tarskiLang.Structure P] :
    (P ⊨ t8Sentence) ↔
      ∃ a b c : P, ¬ tarskiBetween a b c ∧ ¬ tarskiBetween b c a ∧ ¬ tarskiBetween c a b := by
  rw [Sentence.Realize, t8Sentence, BoundedFormula.realize_exs]
  refine ⟨fun ⟨xs, hxs⟩ ↦ ⟨xs 0, xs 1, xs 2, by simpa using hxs⟩,
    fun ⟨a, b, c, habc⟩ ↦ ⟨![a, b, c], by simpa using habc⟩⟩

@[simp] lemma realize_t9Sentence {P : Type*} [tarskiLang.Structure P] :
    (P ⊨ t9Sentence) ↔
      ∀ p q t u v : P,
        (p ≠ q ∧ tarskiCong t p t q ∧ tarskiCong u p u q ∧ tarskiCong v p v q) →
        tarskiBetween t u v ∨ tarskiBetween u v t ∨ tarskiBetween v t u := by
  rw [Sentence.Realize, t9Sentence, BoundedFormula.realize_alls]
  refine ⟨fun h p q t u v ↦ by simpa using h ![p, q, t, u, v], fun h xs ↦ ?_⟩
  have hxs : xs = ![xs 0, xs 1, xs 2, xs 3, xs 4] := by funext i; fin_cases i <;> rfl
  rw [hxs]; simpa using h (xs 0) (xs 1) (xs 2) (xs 3) (xs 4)

@[simp] lemma realize_t10Sentence {P : Type*} [tarskiLang.Structure P] :
    (P ⊨ t10Sentence) ↔
      ∀ a b c u v : P, (a ≠ u ∧ tarskiBetween b u c ∧ tarskiBetween a u v) →
        ∃ p q : P, tarskiBetween p v q ∧ tarskiBetween a b p ∧ tarskiBetween a c q := by
  rw [Sentence.Realize, t10Sentence, BoundedFormula.realize_alls]
  refine ⟨fun h a b c u v ↦ by simpa using h ![a, b, c, u, v], fun h xs ↦ ?_⟩
  have hxs : xs = ![xs 0, xs 1, xs 2, xs 3, xs 4] := by funext i; fin_cases i <;> rfl
  rw [hxs]; simpa using h (xs 0) (xs 1) (xs 2) (xs 3) (xs 4)

@[simp] lemma realize_t11Sentence {P : Type*} [tarskiLang.Structure P] (k : ℕ)
    (Φ Ψ : tarskiLang.BoundedFormula Empty (k + 1)) :
    (P ⊨ t11Sentence k Φ Ψ) ↔
      ∀ xs : Fin k → P,
        (∃ a : P, ∀ p q : P,
          Φ.Realize Empty.elim (Fin.snoc xs p) →
          Ψ.Realize Empty.elim (Fin.snoc xs q) → tarskiBetween a p q) →
        (∃ b : P, ∀ p q : P,
          Φ.Realize Empty.elim (Fin.snoc xs p) →
          Ψ.Realize Empty.elim (Fin.snoc xs q) → tarskiBetween p b q) := by
  have hdef : (default : Empty → P) = Empty.elim := Subsingleton.elim _ _
  rw [Sentence.Realize, t11Sentence, BoundedFormula.realize_alls, hdef]
  refine forall_congr' fun xs ↦ ?_
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_all,
    BoundedFormula.realize_inf, realize_tarskiMapBound, realize_tbFml,
    Term.realize_var, Sum.elim_inr]
  have hphi : ∀ (z p q : P),
      (Fin.snoc (Fin.snoc (Fin.snoc xs z : Fin (k + 1) → P) p : Fin (k + 2) → P) q ∘
        t11MapPhi k) = Fin.snoc xs p := by
    intro z p q; funext i
    dsimp only [Function.comp_apply, t11MapPhi]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.lastCases_last,
        show (⟨k + 1, by omega⟩ : Fin (k + 3)) = (Fin.last (k + 1)).castSucc from rfl,
        Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last]
    · rw [Fin.lastCases_castSucc,
        show Fin.castAdd 3 j = j.castSucc.castSucc.castSucc from rfl,
        Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
  have hpsi : ∀ (z p q : P),
      (Fin.snoc (Fin.snoc (Fin.snoc xs z : Fin (k + 1) → P) p : Fin (k + 2) → P) q ∘
        t11MapPsi k) = Fin.snoc xs q := by
    intro z p q; funext i
    dsimp only [Function.comp_apply, t11MapPsi]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.lastCases_last,
        show (⟨k + 2, by omega⟩ : Fin (k + 3)) = Fin.last (k + 2) from rfl,
        Fin.snoc_last, Fin.snoc_last]
    · rw [Fin.lastCases_castSucc,
        show Fin.castAdd 3 j = j.castSucc.castSucc.castSucc from rfl,
        Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
  have hva : ∀ (z p q : P),
      (Fin.snoc (Fin.snoc (Fin.snoc xs z : Fin (k + 1) → P) p : Fin (k + 2) → P) q :
        Fin (k + 3) → P) ⟨k, by omega⟩ = z := by
    intro z p q
    rw [show (⟨k, by omega⟩ : Fin (k + 3)) = (Fin.last k).castSucc.castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  have hvp : ∀ (z p q : P),
      (Fin.snoc (Fin.snoc (Fin.snoc xs z : Fin (k + 1) → P) p : Fin (k + 2) → P) q :
        Fin (k + 3) → P) ⟨k + 1, by omega⟩ = p := by
    intro z p q
    rw [show (⟨k + 1, by omega⟩ : Fin (k + 3)) = (Fin.last (k + 1)).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last]
  have hvq : ∀ (z p q : P),
      (Fin.snoc (Fin.snoc (Fin.snoc xs z : Fin (k + 1) → P) p : Fin (k + 2) → P) q :
        Fin (k + 3) → P) ⟨k + 2, by omega⟩ = q := by
    intro z p q
    rw [show (⟨k + 2, by omega⟩ : Fin (k + 3)) = Fin.last (k + 2) from rfl, Fin.snoc_last]
  simp only [hphi, hpsi, hva, hvp, hvq, and_imp]

end TarskiE2

section Translation61

open FirstOrder MSLanguage
open scoped FirstOrder.MSLanguage

/-- Induced `tarskiLang`-structure on points of any `edLang`-structure via Def. 1 and `d = d`. -/
@[instance_reducible]
def tarskiStructureOfEd (M : GeomSort → Type*) [edLang.MSStructure M] :
    tarskiLang.Structure (M .point) where
  funMap f _ := Empty.elim f
  RelMap
    | .B, x => geomBetween (x 0) (x 1) (x 2)
    | .D, x => geomDist (x 0) (x 1) = geomDist (x 2) (x 3)

lemma tarskiBetween_ofEd {M : GeomSort → Type*} [edLang.MSStructure M] (a b c : M .point) :
    @tarskiBetween (M .point) (tarskiStructureOfEd M) a b c ↔ geomBetween a b c := Iff.rfl

lemma tarskiCong_ofEd {M : GeomSort → Type*} [edLang.MSStructure M] (a b c d : M .point) :
    @tarskiCong (M .point) (tarskiStructureOfEd M) a b c d ↔ geomDist a b = geomDist c d := Iff.rfl

/-- Translates a closed-free-variable `tarskiLang`-term to an `edLang`-term of sort `.point`. -/
def tarskiToEdTerm {n : ℕ} :
    tarskiLang.Term (Empty ⊕ Fin n) →
      edLang.MSTerm (fun s ↦ (fun _ ↦ Empty) s ⊕ BVar (List.replicate n .point) s) .point
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => ptTerm i.rev
  | .func f _ => Empty.elim f

/-- Translates a `tarskiLang`-bounded formula into `edLang` via Section 6.1 (eqs. (4)–(5)). -/
def tarskiToEdBoundedFormula :
    ∀ {n : ℕ}, tarskiLang.BoundedFormula Empty n →
      edLang.MSBoundedFormula (fun _ ↦ Empty) (List.replicate n .point)
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (tarskiToEdTerm t₁) (tarskiToEdTerm t₂)
  | _, .rel TarskiRel.B ts =>
      betweenFml (tarskiToEdTerm (ts 0)) (tarskiToEdTerm (ts 1)) (tarskiToEdTerm (ts 2))
  | _, .rel TarskiRel.D ts =>
      .equal (dTerm (tarskiToEdTerm (ts 0)) (tarskiToEdTerm (ts 1)))
        (dTerm (tarskiToEdTerm (ts 2)) (tarskiToEdTerm (ts 3)))
  | _, .imp φ₁ φ₂ => (tarskiToEdBoundedFormula φ₁) ⟹ (tarskiToEdBoundedFormula φ₂)
  | _, .all φ => .all .point (tarskiToEdBoundedFormula φ)

/-- Section 6.1 translation `tarskiToEdSentence : tarskiLang.Sentence → edLang.MSSentence`. -/
def tarskiToEdSentence (φ : tarskiLang.Sentence) : edLang.MSSentence :=
  tarskiToEdBoundedFormula φ

lemma realize_tarskiToEdTerm {M : GeomSort → Type*} [edLang.MSStructure M] {n : ℕ}
    (xs : Fin n → M .point) (t : tarskiLang.Term (Empty ⊕ Fin n)) :
    (tarskiToEdTerm t).realize
        (fun s ↦ Sum.elim (fun e ↦ Empty.elim e) (@pointTupleBVar M n (fun i ↦ xs i.rev) s)) =
      let := tarskiStructureOfEd M
      t.realize (Sum.elim Empty.elim xs) := by
  cases t with
  | var x =>
    cases x with
    | inl e => exact e.elim
    | inr i =>
      change (ptTerm i.rev).realize
        (fun s ↦ Sum.elim (fun e ↦ Empty.elim e) (@pointTupleBVar M n (fun j ↦ xs j.rev) s)) =
        xs i
      rw [realize_ptTerm]
      simp
  | func f => exact f.elim

lemma pointTupleBVar_snoc_rev {M : GeomSort → Type*} {n : ℕ}
    (a : M .point) (xs : Fin n → M .point) :
    BVar.cons a (pointTupleBVar (fun i ↦ xs i.rev)) =
      pointTupleBVar (fun i : Fin (n + 1) ↦ (Fin.snoc xs a : Fin (n + 1) → M .point) i.rev) := by
  rw [BVar.cons_pointTupleBVar]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [Fin.snoc_last]
  · simp [Fin.rev_succ, Fin.snoc_castSucc]

/-- Section 6.1 semantic preservation for arbitrary bounded `E_2` formulas. -/
theorem realize_tarskiToEdBoundedFormula {M : GeomSort → Type*} [edLang.MSStructure M] :
    ∀ {n : ℕ} (φ : tarskiLang.BoundedFormula Empty n) (xs : Fin n → M .point),
      (let := tarskiStructureOfEd M; φ.Realize Empty.elim xs) ↔
        (tarskiToEdBoundedFormula φ).Realize (fun _ ↦ Empty.elim)
          (pointTupleBVar (fun i ↦ xs i.rev))
  | _, .falsum, _ => Iff.rfl
  | _, .equal t₁ t₂, xs => by
    simp only [tarskiToEdBoundedFormula,
      MSBoundedFormula.realize_equal, realize_tarskiToEdTerm]
    rfl
  | _, .rel .B ts, xs => by
    simp only [tarskiToEdBoundedFormula,
      realize_betweenFml, realize_tarskiToEdTerm]
    rfl
  | _, .rel .D ts, xs => by
    simp only [tarskiToEdBoundedFormula,
      MSBoundedFormula.realize_equal, realize_dTerm, realize_tarskiToEdTerm]
    rfl
  | _, .imp φ₁ φ₂, xs => by
    simp only [tarskiToEdBoundedFormula, Language.BoundedFormula.realize_imp,
      MSBoundedFormula.realize_imp]
    exact imp_congr (realize_tarskiToEdBoundedFormula φ₁ xs)
      (realize_tarskiToEdBoundedFormula φ₂ xs)
  | _, .all φ, xs => by
    simp only [tarskiToEdBoundedFormula, Language.BoundedFormula.realize_all,
      MSBoundedFormula.realize_all]
    refine forall_congr' fun a ↦ ?_
    rw [pointTupleBVar_snoc_rev]
    exact realize_tarskiToEdBoundedFormula φ (Fin.snoc xs a)

/-- Section 6.1 semantic equivalence: `M ⊨ tarskiToEdSentence φ` iff
`tarskiStructureOfEd M ⊨ φ`. -/
theorem realize_tarskiToEdSentence {M : GeomSort → Type*} [edLang.MSStructure M]
    (φ : tarskiLang.Sentence) :
    M ⊨ tarskiToEdSentence φ ↔
      @Language.Sentence.Realize _ (M .point) (tarskiStructureOfEd M) φ := by
  rw [MSSentence.realize_iff, tarskiToEdSentence]
  have hnil : BVar.elimNil (M := M) = pointTupleBVar (fun i : Fin 0 ↦ Fin.elim0 i.rev) :=
    (BVar.eq_elimNil _).symm
  rw [hnil, ← realize_tarskiToEdBoundedFormula φ Fin.elim0]
  have hdef : (default : Fin 0 → M .point) = Fin.elim0 := Subsingleton.elim _ _
  have he : (default : Empty → M .point) = Empty.elim := Subsingleton.elim _ _
  simp only [Language.Sentence.Realize, Language.Formula.Realize, hdef, he]

end Translation61

section PaperSentences

open FirstOrder MSLanguage
open scoped FirstOrder.MSLanguage

/-- Theorem 1 (`thm:(SSS-AAA)`, L1033–1042): congruent triangles have congruent angles. -/
def thm1SssAaaSentence : edLang.MSSentence :=
  .all .point (.all .point (.all .point (.all .point (.all .point (.all .point
    (triCongFml bv5 bv4 bv3 bv2 bv1 bv0 ⟹
      (angleCongFml bv5 bv4 bv3 bv2 bv1 bv0 ⊓
        (angleCongFml bv4 bv3 bv5 bv1 bv0 bv2 ⊓ angleCongFml bv3 bv5 bv4 bv0 bv2 bv1))))))))

/-- Theorem 2 (`thm:(SAS)`, L1055–1066): SAS triangle congruence criterion. -/
def thm2SasSentence : edLang.MSSentence :=
  .all .point (.all .point (.all .point (.all .point (.all .point (.all .point
    ((.equal (dTerm bv5 bv4) (dTerm bv2 bv1) ⊓
      (.equal (dTerm bv5 bv3) (dTerm bv2 bv0) ⊓ angleCongFml bv4 bv5 bv3 bv1 bv2 bv0)) ⟹
      triCongFml bv4 bv5 bv3 bv1 bv2 bv0))))))

/-- Theorem 3 (L1120–1131): ASA triangle congruence criterion (false even in `ℝ²`). -/
def thm3AsaSentence : edLang.MSSentence :=
  .all .point (.all .point (.all .point (.all .point (.all .point (.all .point
    ((angleCongFml bv4 bv5 bv3 bv1 bv2 bv0 ⊓
      (angleCongFml bv5 bv4 bv3 bv2 bv1 bv0 ⊓ .equal (dTerm bv5 bv4) (dTerm bv2 bv1))) ⟹
      triCongFml bv3 bv5 bv4 bv0 bv2 bv1))))))

/-- Corollary 1 (`thm:(Isosceles-triangle)`, L1179–1190): equal base angles of isosceles
triangles. -/
def cor1IsoscelesSentence : edLang.MSSentence :=
  .all .point (.all .point (.all .point
    (.equal (dTerm bv0 bv2) (dTerm bv0 bv1) ⟹ angleCongFml bv0 bv2 bv1 bv0 bv1 bv2)))

/-- Theorem 4 (`thm:Similar-triangle-equal-angles`, L1215–1227): similar triangles (`SSS → AAA`). -/
def thm4SimSssAaaSentence : edLang.MSSentence :=
  .all .point (.all .point (.all .point (.all .point (.all .point
    (((∼(.equal bv4 bv3)) ⊓
      (betweenFml bv4 bv1 bv3 ⊓
        (betweenFml bv4 bv0 bv2 ⊓
          .equal (mulTerm (dTerm bv4 bv1) (dTerm bv4 bv2))
            (mulTerm (dTerm bv4 bv0) (dTerm bv4 bv3))))) ⟹
      (angleCongFml bv4 bv1 bv0 bv4 bv3 bv2 ⊓ angleCongFml bv4 bv0 bv1 bv4 bv2 bv3))))))

/-- Theorem 5 (`thm:Triangle-similarity-criterion-AA`, L1252–1262): AA similarity criterion
(false even in `ℝ²`). -/
def thm5SimAaSentence : edLang.MSSentence :=
  .all .point (.all .point (.all .point (.all .point (.all .point
    (((∼(.equal bv4 bv3)) ⊓
      ((∼(.equal bv4 bv1)) ⊓
        (betweenFml bv4 bv1 bv3 ⊓
          (betweenFml bv4 bv0 bv2 ⊓ angleCongFml bv4 bv1 bv0 bv4 bv3 bv2)))) ⟹
      .equal (mulTerm (dTerm bv4 bv1) (dTerm bv4 bv2))
        (mulTerm (dTerm bv4 bv0) (dTerm bv4 bv3)))))))

/-- Theorem 6 (`thm:Interior-angle-sum`, L1288–1298): interior angle sum of a triangle via
midpoints. -/
def thm6InteriorAngleSumSentence : edLang.MSSentence :=
  .all .point (.all .point (.all .point (.all .point (.all .point (.all .point
    ((betweenFml bv5 bv2 bv4 ⊓
      (betweenFml bv4 bv0 bv3 ⊓
        (betweenFml bv5 bv1 bv3 ⊓
          (.equal (dTerm bv5 bv2) (dTerm bv2 bv4) ⊓
            (.equal (dTerm bv4 bv0) (dTerm bv0 bv3) ⊓
              .equal (dTerm bv5 bv1) (dTerm bv1 bv3)))))) ⟹
      (angleCongFml bv3 bv4 bv5 bv3 bv0 bv1 ⊓
        (angleCongFml bv4 bv5 bv3 bv1 bv0 bv2 ⊓ angleCongFml bv5 bv3 bv4 bv2 bv0 bv4))))))))

/-- Theorem 7 (`thm:(Pythagoras)`, L1336–1344): Pythagorean theorem in `edLang`
(false in `(ℝ², ‖·‖_4)`). -/
def thm7PythagorasSentence : edLang.MSSentence :=
  .all .point (.all .point (.all .point
    (rightAngleFml bv1 bv2 bv0 ⟹
      .equal (addTerm (mulTerm (dTerm bv2 bv1) (dTerm bv2 bv1))
        (mulTerm (dTerm bv2 bv0) (dTerm bv2 bv0)))
        (mulTerm (dTerm bv1 bv0) (dTerm bv1 bv0)))))

/-- Theorem 8 (`thm:(Triangle-inequality)`, L1416–1422): triangle inequality. -/
def thm8TriangleInequalitySentence : edLang.MSSentence :=
  .all .point (.all .point (.all .point
    (leFml (dTerm bv2 bv1) (addTerm (dTerm bv2 bv0) (dTerm bv1 bv0)))))

/-- Theorem 9 (`thm:Five-segments`, L1495–1505): Tarski five-segments axiom in `edLang`
(false in `(ℝ², ‖·‖_4)`). -/
def thm9FiveSegmentsSentence : edLang.MSSentence :=
  .all .point (.all .point (.all .point (.all .point
    (.all .point (.all .point (.all .point (.all .point
      (((∼(.equal bv7 bv6)) ⊓
        (betweenFml bv7 bv6 bv4 ⊓
          (betweenFml bv3 bv2 bv0 ⊓
            (.equal (dTerm bv7 bv5) (dTerm bv3 bv1) ⊓
              (.equal (dTerm bv7 bv6) (dTerm bv3 bv2) ⊓
                (.equal (dTerm bv6 bv5) (dTerm bv2 bv1) ⊓
                  .equal (dTerm bv6 bv4) (dTerm bv2 bv0))))))) ⟹
        .equal (dTerm bv5 bv4) (dTerm bv1 bv0)))))))))

/-- Theorem 10 (`thm:Axiom-of-Pasch`, L1571–1576): inner Pasch axiom in `edLang`. -/
def thm10PaschSentence : edLang.MSSentence :=
  .all .point (.all .point (.all .point (.all .point (.all .point
    ((betweenFml bv3 bv2 bv1 ⊓ betweenFml bv4 bv0 bv3) ⟹
      .ex .point (betweenFml bv2 bv0 bv1 ⊓ betweenFml bv5 bv0 bv3))))))

/-- Theorem 11 (Section 4, L1834–1836): symmetry of angle measure `a(p, v, q) = a(q, v, p)`. -/
def thm11AngleSymmSentence : edaLang.MSSentence :=
  .all .point (.all .point (.all .point (.equal (aTerm abv2 abv1 abv0) (aTerm abv0 abv1 abv2))))

/-- Lemma 1 (`lem:Lemma1`, L1845–1847): `a(s, v, s) = 0`. -/
def lem1SelfAngleZeroSentence : edaLang.MSSentence :=
  .all .point (.all .point
    (.equal (aTerm abv0 abv1 abv0)
      (edToEda.onTerm (zeroTerm (α := fun _ ↦ Empty) (Γ := [.point, .point])))))

/-- Theorem 12 (`thm:Angle-same-ray`, L1859–1861): `B(v, p, q) → a(p, v, q) = 0`. -/
def thm12AngleSameRaySentence : edaLang.MSSentence :=
  .all .point (.all .point (.all .point
    (edToEda.onBoundedFormula (betweenFml bv1 bv2 bv0) ⟹
      .equal (aTerm abv2 abv1 abv0)
        (edToEda.onTerm (zeroTerm (α := fun _ ↦ Empty) (Γ := [.point, .point, .point]))))))

/-- Theorem 13 (`thm:Vertical-angles`, L1873–1875): vertical angles in `edLang`. -/
def thm13VerticalAnglesEdSentence : edLang.MSSentence :=
  .all .point (.all .point (.all .point (.all .point (.all .point
    ((betweenFml bv3 bv4 bv1 ⊓ betweenFml bv2 bv4 bv0) ⟹
      angleCongFml bv3 bv4 bv2 bv1 bv4 bv0)))))

/-- Theorem 13 (`thm:Vertical-angles`, L1873–1875) translated into `edaLang`. -/
def thm13VerticalAnglesEdaSentence : edaLang.MSSentence :=
  edToEda.onSentence thm13VerticalAnglesEdSentence

@[simp] lemma realize_thm1SssAaaSentence {M : GeomSort → Type*} [edLang.MSStructure M] :
    (M ⊨ thm1SssAaaSentence) ↔
      ∀ a b c a' b' c' : M .point, geomTriCong a b c a' b' c' →
        geomAngleCong a b c a' b' c' ∧ geomAngleCong b c a b' c' a' ∧
          geomAngleCong c a b c' a' b' := by
  rw [MSSentence.realize_iff]; simp [thm1SssAaaSentence]

@[simp] lemma realize_thm2SasSentence {M : GeomSort → Type*} [edLang.MSStructure M] :
    (M ⊨ thm2SasSentence) ↔
      ∀ a b c a' b' c' : M .point,
        (geomDist a b = geomDist a' b' ∧ geomDist a c = geomDist a' c' ∧
          geomAngleCong b a c b' a' c') →
        geomTriCong b a c b' a' c' := by
  rw [MSSentence.realize_iff]; simp [thm2SasSentence]

@[simp] lemma realize_thm3AsaSentence {M : GeomSort → Type*} [edLang.MSStructure M] :
    (M ⊨ thm3AsaSentence) ↔
      ∀ a b c a' b' c' : M .point,
        (geomAngleCong b a c b' a' c' ∧ geomAngleCong a b c a' b' c' ∧
          geomDist a b = geomDist a' b') →
        geomTriCong c a b c' a' b' := by
  rw [MSSentence.realize_iff]; simp [thm3AsaSentence]

@[simp] lemma realize_cor1IsoscelesSentence {M : GeomSort → Type*} [edLang.MSStructure M] :
    (M ⊨ cor1IsoscelesSentence) ↔
      ∀ a b c : M .point, geomDist c a = geomDist c b → geomAngleCong c a b c b a := by
  rw [MSSentence.realize_iff]; simp [cor1IsoscelesSentence]

@[simp] lemma realize_thm4SimSssAaaSentence {M : GeomSort → Type*} [edLang.MSStructure M] :
    (M ⊨ thm4SimSssAaaSentence) ↔
      ∀ a b c b' c' : M .point,
        (a ≠ b ∧ geomBetween a b' b ∧ geomBetween a c' c ∧
          geomMul (geomDist a b') (geomDist a c) = geomMul (geomDist a c') (geomDist a b)) →
        geomAngleCong a b' c' a b c ∧ geomAngleCong a c' b' a c b := by
  rw [MSSentence.realize_iff]; simp [thm4SimSssAaaSentence]

@[simp] lemma realize_thm5SimAaSentence {M : GeomSort → Type*} [edLang.MSStructure M] :
    (M ⊨ thm5SimAaSentence) ↔
      ∀ a b c b' c' : M .point,
        (a ≠ b ∧ a ≠ b' ∧ geomBetween a b' b ∧ geomBetween a c' c ∧
          geomAngleCong a b' c' a b c) →
        geomMul (geomDist a b') (geomDist a c) = geomMul (geomDist a c') (geomDist a b) := by
  rw [MSSentence.realize_iff]; simp [thm5SimAaSentence]

@[simp] lemma realize_thm6InteriorAngleSumSentence {M : GeomSort → Type*} [edLang.MSStructure M] :
    (M ⊨ thm6InteriorAngleSumSentence) ↔
      ∀ a b c p q v : M .point,
        (geomBetween a p b ∧ geomBetween b v c ∧ geomBetween a q c ∧
          geomDist a p = geomDist p b ∧ geomDist b v = geomDist v c ∧
          geomDist a q = geomDist q c) →
        geomAngleCong c b a c v q ∧ geomAngleCong b a c q v p ∧
          geomAngleCong a c b p v b := by
  rw [MSSentence.realize_iff]; simp [thm6InteriorAngleSumSentence]

@[simp] lemma realize_thm7PythagorasSentence {M : GeomSort → Type*} [edLang.MSStructure M] :
    (M ⊨ thm7PythagorasSentence) ↔
      ∀ a b c : M .point, geomRightAngle b a c →
        geomAdd (geomMul (geomDist a b) (geomDist a b))
          (geomMul (geomDist a c) (geomDist a c)) =
          geomMul (geomDist b c) (geomDist b c) := by
  rw [MSSentence.realize_iff]; simp [thm7PythagorasSentence]

@[simp] lemma realize_thm8TriangleInequalitySentence {M : GeomSort → Type*}
    [edLang.MSStructure M] :
    (M ⊨ thm8TriangleInequalitySentence) ↔
      ∀ a b c : M .point, geomLe (geomDist a b) (geomAdd (geomDist a c) (geomDist b c)) := by
  rw [MSSentence.realize_iff]; simp [thm8TriangleInequalitySentence]

@[simp] lemma realize_thm9FiveSegmentsSentence {M : GeomSort → Type*} [edLang.MSStructure M] :
    (M ⊨ thm9FiveSegmentsSentence) ↔
      ∀ a b c d a' b' c' d' : M .point,
        (a ≠ b ∧ geomBetween a b d ∧ geomBetween a' b' d' ∧
          geomDist a c = geomDist a' c' ∧ geomDist a b = geomDist a' b' ∧
          geomDist b c = geomDist b' c' ∧ geomDist b d = geomDist b' d') →
        geomDist c d = geomDist c' d' := by
  rw [MSSentence.realize_iff]; simp [thm9FiveSegmentsSentence]

@[simp] lemma realize_thm10PaschSentence {M : GeomSort → Type*} [edLang.MSStructure M] :
    (M ⊨ thm10PaschSentence) ↔
      ∀ a b c p q : M .point, (geomBetween b c p ∧ geomBetween a q b) →
        ∃ t : M .point, geomBetween p t q ∧ geomBetween a t c := by
  rw [MSSentence.realize_iff]; simp [thm10PaschSentence]

@[simp] lemma realize_thm11AngleSymmSentence {M : GeomSort → Type*} [edaLang.MSStructure M] :
    (M ⊨ thm11AngleSymmSentence) ↔
      ∀ p v q : M .point, geomAngle p v q = geomAngle q v p := by
  rw [MSSentence.realize_iff]; simp [thm11AngleSymmSentence]

@[simp] lemma realize_lem1SelfAngleZeroSentence {M : GeomSort → Type*} [edaLang.MSStructure M] :
    (M ⊨ lem1SelfAngleZeroSentence) ↔
      let := edToEda.reduct M
      ∀ v s : M .point, geomAngle s v s = geomZero := by
  let := edToEda.reduct M
  have := edToEda.isExpansionOn_reduct M
  rw [MSSentence.realize_iff]; simp [lem1SelfAngleZeroSentence]

@[simp] lemma realize_thm12AngleSameRaySentence {M : GeomSort → Type*} [edaLang.MSStructure M] :
    (M ⊨ thm12AngleSameRaySentence) ↔
      let := edToEda.reduct M
      ∀ p v q : M .point, geomBetween v p q → geomAngle p v q = geomZero := by
  let := edToEda.reduct M
  have := edToEda.isExpansionOn_reduct M
  rw [MSSentence.realize_iff]; simp [thm12AngleSameRaySentence]

@[simp] lemma realize_thm13VerticalAnglesEdSentence {M : GeomSort → Type*} [edLang.MSStructure M] :
    (M ⊨ thm13VerticalAnglesEdSentence) ↔
      ∀ a b c b' c' : M .point, (geomBetween b a b' ∧ geomBetween c a c') →
        geomAngleCong b a c b' a c' := by
  rw [MSSentence.realize_iff]; simp [thm13VerticalAnglesEdSentence]

@[simp] lemma realize_thm13VerticalAnglesEdaSentence {M : GeomSort → Type*}
    [edaLang.MSStructure M] :
    (M ⊨ thm13VerticalAnglesEdaSentence) ↔
      let := edToEda.reduct M
      ∀ a b c b' c' : M .point, (geomBetween b a b' ∧ geomBetween c a c') →
        geomAngleCong b a c b' a c' := by
  let := edToEda.reduct M
  have := edToEda.isExpansionOn_reduct M
  rw [thm13VerticalAnglesEdaSentence, LHom.realize_onSentence,
    realize_thm13VerticalAnglesEdSentence]

end PaperSentences

end Papers.arxiv_2511_08494
