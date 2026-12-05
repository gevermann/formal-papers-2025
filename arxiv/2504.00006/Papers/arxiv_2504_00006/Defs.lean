module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Allen Alexander, "Self-graphing
   equations", arXiv:2504.00006 (v1), https://arxiv.org/abs/2504.00006v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Denumerable
public import Mathlib.Basic.Real.Basic
public import Mathlib.Computability.PartrecCode
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Equiv.List

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Self-Graphing Equations

This module formalizes the foundational definitions from Sections 1–4 of Samuel Allen Alexander,
*Self-graphing equations* (`arXiv:2504.00006v1`):
- notions of equations and glyphed notions of equations over a nonempty finite alphabet `A`;
- horizontal translation `shiftRight` and the extension `glyphString` of character glyphs to
  finite strings `List A`;
- self-graphing equations (`IsSelfGraphing`);
- computability-theoretic preliminaries: partial functions `ℕ →. ℕ`, the canonical enumeration
  `partrecEnum` of partial computable functions via `Nat.Partrec.Code`, total computable
  functions, Gödel numberings `IsGodelNumbering` of `List A`, and self-constrained glyphed
  notions of equations (`IsSelfConstrained`).

## Main declarations

- `NotionOfEquations`: a finite nonempty alphabet `A` together with a graph assignment
  `graph : List A → Set (ℝ × ℝ)`.
- `GlyphedNotionOfEquations`: a notion of equations equipped with character glyphs
  `glyph : A → Set (ℝ × ℝ)`.
- `shiftRight`, `mem_shiftRight_iff`: horizontal right translation of subsets of `ℝ × ℝ`.
- `glyphString`, `glyphString_nil`, `glyphString_singleton`, `glyphString_cons_cons`,
  `mem_glyphString_iff`: extension of character glyphs to strings in `List A`.
- `IsSelfGraphing`: predicate asserting `𝒜.graph σ = glyphString 𝒜.glyph σ`.
- `partrecEnum`, `TotalComputable`: canonical `ℕ`-indexed enumeration of partial computable
  functions `ℕ →. ℕ` and total computable functions `ℕ → ℕ`.
- `IsGodelNumbering`, `isGodelNumbering_of_computable`: computable bijections `List A ≃ ℕ`.
- `IsSelfConstrained`: self-constraint sufficient condition for self-graphing equations.
- `trivial_indicator_graph`: formalization of the introductory observation that unrestricted
  real functions admit trivial self-graphing equations via indicator functions.

## Source correspondence

- `Alexander_ACMS2024.tex` (`arXiv:2504.00006v1`):
  - Section 1 (Introduction, lines 204–219): `trivial_indicator_graph`.
  - Section 2, Definition 1 (lines 241–255): `NotionOfEquations`.
  - Section 2, Definition 2 (lines 269–275): `GlyphedNotionOfEquations`.
  - Section 2, Definition 3 (, lines 287–317): `shiftRight`,
    `glyphString`, `glyphString_nil`, `glyphString_singleton`, `glyphString_cons_cons`,
    `mem_glyphString_iff`.
  - Section 2, Definition 4 (lines 329–334): `IsSelfGraphing`.
  - Section 3, Definition 5 (lines 338–354): `partrecEnum`, `TotalComputable`.
  - Section 4, Definition 6 (lines 373–386): `IsGodelNumbering`.
  - Section 4, Definition 7 (, lines 388–400): `IsSelfConstrained`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_00006

/-! ### Introductory Triviality Observation -/

/-- When unrestricted real-valued functions are permitted in equations, any target plane set
`I : Set (ℝ × ℝ)` is realized as the locus `F x y = 1` of its indicator function. -/
theorem trivial_indicator_graph (I : Set (ℝ × ℝ)) :
    let : DecidablePred (· ∈ I) := Classical.decPred _
    let F : ℝ → ℝ → ℝ := fun x y ↦ if (x, y) ∈ I then 1 else 0
    {p : ℝ × ℝ | F p.1 p.2 = 1} = I := by
  ext ⟨x, y⟩
  simp

/-! ### Notions of Equations and Glyphs -/

/-- A notion of equations over a nonempty finite alphabet `A` consists of a function assigning to
every finite string `σ : List A` its plane graph `graph σ : Set (ℝ × ℝ)`. -/
@[ext]
structure NotionOfEquations (A : Type*) [Fintype A] [Nonempty A] where
  /-- The subset of `ℝ × ℝ` graphed by a string `σ : List A`. -/
  graph : List A → Set (ℝ × ℝ)

/-- A glyphed notion of equations over a nonempty finite alphabet `A` equips a notion of
equations with a character glyph `glyph x : Set (ℝ × ℝ)` for each symbol `x : A`. -/
@[ext]
structure GlyphedNotionOfEquations (A : Type*) [Fintype A] [Nonempty A] extends
    NotionOfEquations A where
  /-- The plane subset representing the visual glyph of a single character `x : A`. -/
  glyph : A → Set (ℝ × ℝ)

/-- Horizontal right translation `S → r = {(x + r, y) | (x, y) ∈ S}` in `ℝ × ℝ`. -/
def shiftRight (S : Set (ℝ × ℝ)) (r : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ x y : ℝ, (x, y) ∈ S ∧ p = (x + r, y)}

/-- Unfolding equation for `shiftRight`. -/
theorem shiftRight_def (S : Set (ℝ × ℝ)) (r : ℝ) :
    shiftRight S r = {p : ℝ × ℝ | ∃ x y : ℝ, (x, y) ∈ S ∧ p = (x + r, y)} := by
  rfl

/-- Membership in `shiftRight S r` is equivalent to `(x - r, y) ∈ S`. -/
@[simp, grind =]
theorem mem_shiftRight_iff (S : Set (ℝ × ℝ)) (r x y : ℝ) :
    (x, y) ∈ shiftRight S r ↔ (x - r, y) ∈ S := by
  constructor
  · rintro ⟨x₀, y₀, hmem, hEq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    simpa [add_sub_cancel_right] using hmem
  · intro hmem
    exact ⟨x - r, y, hmem, by ring_nf⟩

/-- Shifting by `0` leaves a plane subset unchanged. -/
@[simp]
theorem shiftRight_zero (S : Set (ℝ × ℝ)) : shiftRight S 0 = S := by
  ext ⟨x, y⟩
  simp

/-- Extension of a character glyph map `gl : A → Set (ℝ × ℝ)` to finite strings `List A`,
placing the `i`-th character's glyph shifted right by `i` units. -/
def glyphString {A : Type*} (gl : A → Set (ℝ × ℝ)) : List A → Set (ℝ × ℝ)
  | [] => ∅
  | [x] => gl x
  | x₀ :: x₁ :: xs =>
      ⋃ i : Fin (x₀ :: x₁ :: xs).length, shiftRight (gl ((x₀ :: x₁ :: xs)[i])) (i : ℝ)

/-- The string glyph of the empty string is empty. -/
@[simp, grind =]
theorem glyphString_nil {A : Type*} (gl : A → Set (ℝ × ℝ)) :
    glyphString gl [] = ∅ := by
  rfl

/-- The string glyph of a single-character string `[x]` is `gl x`. -/
@[simp, grind =]
theorem glyphString_singleton {A : Type*} (gl : A → Set (ℝ × ℝ)) (x : A) :
    glyphString gl [x] = gl x := by
  rfl

/-- The string glyph of a string of length at least `2` is the indexed union of shifted
character glyphs. -/
@[simp]
theorem glyphString_cons_cons {A : Type*} (gl : A → Set (ℝ × ℝ)) (x₀ x₁ : A) (xs : List A) :
    glyphString gl (x₀ :: x₁ :: xs) =
      ⋃ i : Fin (x₀ :: x₁ :: xs).length, shiftRight (gl ((x₀ :: x₁ :: xs)[i])) (i : ℝ) := by
  rfl

/-- General indexed union characterization of `glyphString` for all strings `σ : List A`. -/
theorem glyphString_eq_iUnion {A : Type*} (gl : A → Set (ℝ × ℝ)) (σ : List A) :
    glyphString gl σ = ⋃ i : Fin σ.length, shiftRight (gl (σ[i])) (i : ℝ) := by
  cases σ with
  | nil =>
      simp [glyphString_nil]
  | cons x₀ xs =>
      cases xs with
      | nil =>
          ext ⟨x, y⟩
          simp [glyphString_singleton]
      | cons x₁ xs =>
          exact glyphString_cons_cons gl x₀ x₁ xs

/-- Pointwise membership characterization of `glyphString gl σ`. -/
@[simp, grind =]
theorem mem_glyphString_iff {A : Type*} (gl : A → Set (ℝ × ℝ)) (σ : List A) (x y : ℝ) :
    (x, y) ∈ glyphString gl σ ↔ ∃ i : Fin σ.length, (x - (i : ℝ), y) ∈ gl (σ[i]) := by
  rw [glyphString_eq_iUnion, Set.mem_iUnion]
  simp only [mem_shiftRight_iff]

/-- A string `σ : List A` is a self-graphing equation in `𝒜` if its graph equals its string
glyph. -/
def IsSelfGraphing {A : Type*} [Fintype A] [Nonempty A]
    (𝒜 : GlyphedNotionOfEquations A) (σ : List A) : Prop :=
  𝒜.graph σ = glyphString 𝒜.glyph σ

/-- Definitional unfolding of `IsSelfGraphing`. -/
theorem isSelfGraphing_def {A : Type*} [Fintype A] [Nonempty A]
    (𝒜 : GlyphedNotionOfEquations A) (σ : List A) :
    IsSelfGraphing 𝒜 σ ↔ 𝒜.graph σ = glyphString 𝒜.glyph σ :=
  Iff.rfl

/-! ### Computability Preliminaries and Self-Constraint -/

/-- Canonical enumeration `φ_n : ℕ →. ℕ` of all partial computable functions via
`Nat.Partrec.Code.ofNatCode`. -/
def partrecEnum (n : ℕ) : ℕ →. ℕ :=
  Nat.Partrec.Code.eval (Nat.Partrec.Code.ofNatCode n)

/-- Definitional unfolding of `partrecEnum`. -/
theorem partrecEnum_def (n : ℕ) :
    partrecEnum n = Nat.Partrec.Code.eval (Nat.Partrec.Code.ofNatCode n) := by
  rfl

/-- A total function `f : ℕ → ℕ` is total computable when `Computable f` holds. -/
def TotalComputable (f : ℕ → ℕ) : Prop :=
  Computable f

/-- Definitional unfolding of `TotalComputable`. -/
theorem totalComputable_def (f : ℕ → ℕ) :
    TotalComputable f ↔ Computable f :=
  Iff.rfl

/-- A bijection `e : List A ≃ ℕ` is a Gödel numbering of `List A` if `e` is computable with
respect to a finite-alphabet encoding `A ≃ Fin (Fintype.card A)`. -/
def IsGodelNumbering {A : Type*} [Fintype A] (e : List A ≃ ℕ) : Prop :=
  ∃ (α : A ≃ Fin (Fintype.card A)),
    let : Primcodable A := Primcodable.ofEquiv (Fin (Fintype.card A)) α
    Computable e

private lemma primrec_fin_fun {A : Type*} [Primcodable A] (m : ℕ) (g : Fin m → A) :
    Primrec g := by
  induction m with
  | zero =>
      have hnat : Nat.Primrec fun n ↦
          Encodable.encode ((@Encodable.decode (Fin 0) _ n).map g) := by
        refine Nat.Primrec.zero.of_eq fun n ↦ ?_
        rcases hdec : @Encodable.decode (Fin 0) _ n with _ | i
        · rfl
        · exact i.elim0
      exact hnat
  | succ m ih =>
      have hfinm : Primrec (fun j : Fin m ↦ g j.succ) := ih (fun j ↦ g j.succ)
      have hstep : Primrec₂ fun (_ : Fin (m + 1)) (k : ℕ) ↦
          if hk : k < m then g ⟨k + 1, Nat.succ_lt_succ hk⟩ else g 0 := by
        have hkprim : Primrec fun p : Fin (m + 1) × ℕ ↦
            if hk : p.2 < m then g ⟨p.2 + 1, Nat.succ_lt_succ hk⟩ else g 0 := by
          have hrec : Primrec fun k : ℕ ↦
              if hk : k < m then g ⟨k + 1, Nat.succ_lt_succ hk⟩ else g 0 := by
            refine (Primrec.option_casesOn
              (Primrec.decode (α := Fin m)) (Primrec.const (g 0))
              (hfinm.comp Primrec.snd).to₂).of_eq fun k ↦ ?_
            rcases hdec : @Encodable.decode (Fin m) _ k with _ | j
            · have hnot : ¬ k < m := by
                intro hk
                have hsome : @Encodable.decode (Fin m) _ k = some ⟨k, hk⟩ :=
                  Encodable.encodek (⟨k, hk⟩ : Fin m)
                rw [hdec] at hsome
                cases hsome
              simp [hnot]
            · have henc : (j : ℕ) = k := by
                have hsub := hdec
                simp only [Encodable.decode, Encodable.decodeSubtype, Option.bind_eq_some_iff,
                  Option.some.injEq] at hsub
                rcases hsub with ⟨⟨a, ha⟩, ⟨w, rfl, h1⟩, h2⟩
                have h1' : k < m ∧ k = a := by simpa using h1
                have h2' : (⟨a, ha⟩ : Fin m) = j := by simpa using h2
                subst h2'
                exact h1'.2.symm
              have hk : k < m := henc ▸ j.isLt
              have hj : j = ⟨k, hk⟩ := Fin.ext henc
              simp [hk, hj]
          exact hrec.comp Primrec.snd
        exact hkprim.to₂
      refine (Primrec.nat_casesOn Primrec.fin_val (Primrec.const (g 0)) hstep).of_eq fun i ↦ ?_
      cases i using Fin.cases with
      | zero => simp
      | succ j =>
          simp only [Fin.val_succ, j.isLt, ↓reduceDIte]
          exact congr_arg g (Fin.ext rfl)

private lemma primrec_list_map_equiv {A : Type*} [Fintype A]
    (inst₁ inst₂ : Primcodable A) :
    @Primrec (List A) (List A) (@Primcodable.list A inst₂) (@Primcodable.list A inst₁)
      (fun σ ↦ List.map (Fintype.equivFin A).symm (List.map (Fintype.equivFin A) σ)) := by
  let α : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  have hαsymm : @Primrec (Fin (Fintype.card A)) A Primcodable.fin inst₁ α.symm :=
    @primrec_fin_fun A inst₁ (Fintype.card A) α.symm
  have hmap : @Primrec (List (Fin (Fintype.card A))) (List A) Primcodable.list
      (@Primcodable.list A inst₁) (List.map α.symm) :=
    @Primrec.list_map (List (Fin (Fintype.card A))) (Fin (Fintype.card A)) A
      Primcodable.list Primcodable.fin inst₁ _ (fun _ ↦ α.symm)
      (@Primrec.id (List (Fin (Fintype.card A))) Primcodable.list)
      (@Primrec.comp (List (Fin (Fintype.card A)) × Fin (Fintype.card A))
        (Fin (Fintype.card A)) A
        (@Primcodable.prod _ _ Primcodable.list Primcodable.fin) Primcodable.fin inst₁
        α.symm (@Prod.snd _ _) hαsymm
        (@Primrec.snd _ _ Primcodable.list Primcodable.fin))
  have hα : @Primrec A (Fin (Fintype.card A)) inst₂ Primcodable.fin α := by
    cases isEmpty_or_nonempty A with
    | inl hEmp =>
        have hnat : Nat.Primrec fun n ↦
            Encodable.encode
              ((@Encodable.decode A (@Primcodable.toEncodable A inst₂) n).map α) := by
          refine Nat.Primrec.zero.of_eq fun n ↦ ?_
          cases hdec : @Encodable.decode A (@Primcodable.toEncodable A inst₂) n with
          | none => rfl
          | some a => exact hEmp.elim a
        exact hnat
    | inr hNE =>
        let d₀ : Fin (Fintype.card A) := α (Classical.arbitrary A)
        have hpred : @PrimrecPred (A × Fin (Fintype.card A) × Fin (Fintype.card A))
            (@Primcodable.prod A _ inst₂ (@Primcodable.prod _ _ Primcodable.fin Primcodable.fin))
            (fun q ↦ @Encodable.encode A (@Primcodable.toEncodable A inst₂) (α.symm q.2.2) =
              @Encodable.encode A (@Primcodable.toEncodable A inst₂) q.1) := by
          have h1 : @Primrec (A × Fin (Fintype.card A) × Fin (Fintype.card A)) ℕ
              (@Primcodable.prod A _ inst₂
                (@Primcodable.prod _ _ Primcodable.fin Primcodable.fin)) _
              (fun q ↦ @Encodable.encode A (@Primcodable.toEncodable A inst₂) (α.symm q.2.2)) :=
            @Primrec.comp (A × Fin (Fintype.card A) × Fin (Fintype.card A))
              (Fin (Fintype.card A)) ℕ
              (@Primcodable.prod A _ inst₂ (@Primcodable.prod _ _ Primcodable.fin Primcodable.fin))
              Primcodable.fin (Primcodable.ofDenumerable ℕ) _ _
              ((@Primrec.encode A inst₂).comp (@primrec_fin_fun A inst₂ (Fintype.card A) α.symm))
              ((@Primrec.snd (Fin (Fintype.card A)) (Fin (Fintype.card A))
                Primcodable.fin Primcodable.fin).comp
                (@Primrec.snd A _ inst₂ (@Primcodable.prod _ _ Primcodable.fin Primcodable.fin)))
          have h2 : @Primrec (A × Fin (Fintype.card A) × Fin (Fintype.card A)) ℕ
              (@Primcodable.prod A _ inst₂
                (@Primcodable.prod _ _ Primcodable.fin Primcodable.fin)) _
              (fun q ↦ @Encodable.encode A (@Primcodable.toEncodable A inst₂) q.1) :=
            @Primrec.comp (A × Fin (Fintype.card A) × Fin (Fintype.card A)) A ℕ
              (@Primcodable.prod A _ inst₂ (@Primcodable.prod _ _ Primcodable.fin Primcodable.fin))
              inst₂ (Primcodable.ofDenumerable ℕ) _ _
              (@Primrec.encode A inst₂)
              (@Primrec.fst A _ inst₂ (@Primcodable.prod _ _ Primcodable.fin Primcodable.fin))
          exact Primrec.eq.comp h1 h2
        have hstep : @Primrec₂ A (Fin (Fintype.card A) × Fin (Fintype.card A))
            (Fin (Fintype.card A)) inst₂
            (@Primcodable.prod _ _ Primcodable.fin Primcodable.fin) Primcodable.fin
            (fun a p ↦ if @Encodable.encode A (@Primcodable.toEncodable A inst₂) (α.symm p.2) =
              @Encodable.encode A (@Primcodable.toEncodable A inst₂) a then p.2 else p.1) :=
          Primrec.ite hpred
            ((@Primrec.snd (Fin (Fintype.card A)) (Fin (Fintype.card A))
              Primcodable.fin Primcodable.fin).comp
              (@Primrec.snd A _ inst₂ (@Primcodable.prod _ _ Primcodable.fin Primcodable.fin)))
            ((@Primrec.fst (Fin (Fintype.card A)) (Fin (Fintype.card A))
              Primcodable.fin Primcodable.fin).comp
              (@Primrec.snd A _ inst₂ (@Primcodable.prod _ _ Primcodable.fin Primcodable.fin)))
        have hfind : @Primrec A (Fin (Fintype.card A)) inst₂ Primcodable.fin
            (fun a ↦ (List.finRange (Fintype.card A)).foldl
              (fun acc i ↦ if @Encodable.encode A (@Primcodable.toEncodable A inst₂) (α.symm i) =
                @Encodable.encode A (@Primcodable.toEncodable A inst₂) a then i else acc) d₀) :=
          @Primrec.list_foldl A (Fin (Fintype.card A)) (Fin (Fintype.card A))
            inst₂ Primcodable.fin Primcodable.fin _ _
            (fun a p ↦ if @Encodable.encode A (@Primcodable.toEncodable A inst₂) (α.symm p.2) =
              @Encodable.encode A (@Primcodable.toEncodable A inst₂) a then p.2 else p.1)
            (Primrec.const (List.finRange (Fintype.card A))) (Primrec.const d₀) hstep
        refine hfind.of_eq fun a ↦ ?_
        have hfold : ∀ (l : List (Fin (Fintype.card A))) (acc : Fin (Fintype.card A)),
            (α a ∈ l ∨ acc = α a) →
              l.foldl
                (fun acc i ↦ if @Encodable.encode A (@Primcodable.toEncodable A inst₂) (α.symm i) =
                  @Encodable.encode A (@Primcodable.toEncodable A inst₂) a then i else acc)
                acc = α a := by
          intro l
          induction l with
          | nil =>
              intro acc h
              rcases h with hmem | rfl
              · simp at hmem
              · rfl
          | cons hd tl ih =>
              intro acc h
              simp only [List.foldl_cons]
              apply ih
              by_cases hhd : hd = α a
              · subst hhd
                right
                simp
              · have hne : @Encodable.encode A (@Primcodable.toEncodable A inst₂) (α.symm hd) ≠
                    @Encodable.encode A (@Primcodable.toEncodable A inst₂) a := by
                  intro heq
                  have hinj : α.symm hd = a :=
                    (@Encodable.encode_injective A (@Primcodable.toEncodable A inst₂)) heq
                  exact hhd (α.symm.injective (hinj.trans (α.symm_apply_apply a).symm))
                simp only [hne, ↓reduceIte]
                rcases h with hmem | rfl
                · rcases List.mem_cons.mp hmem with rfl | hmemtl
                  · exact (hhd rfl).elim
                  · exact Or.inl hmemtl
                · exact Or.inr rfl
        exact hfold (List.finRange (Fintype.card A)) d₀ (Or.inl (List.mem_finRange (α a)))
  have htoFin : @Primrec (List A) (List (Fin (Fintype.card A)))
      (@Primcodable.list A inst₂) Primcodable.list (List.map α) :=
    @Primrec.list_map (List A) A (Fin (Fintype.card A))
      (@Primcodable.list A inst₂) inst₂ Primcodable.fin _ (fun _ ↦ α)
      (@Primrec.id (List A) (@Primcodable.list A inst₂))
      (@Primrec.comp (List A × A) A (Fin (Fintype.card A))
        (@Primcodable.prod (List A) A (@Primcodable.list A inst₂) inst₂) inst₂ Primcodable.fin
        α (@Prod.snd (List A) A) hα
        (@Primrec.snd (List A) A (@Primcodable.list A inst₂) inst₂))
  exact @Primrec.comp (List A) (List (Fin (Fintype.card A))) (List A)
    (@Primcodable.list A inst₂) Primcodable.list (@Primcodable.list A inst₁)
    (List.map α.symm) (List.map α) hmap htoFin

/-- Any computable bijection `e : List A ≃ ℕ` on a finite `[Primcodable A]` alphabet is a Gödel
numbering in the sense of `IsGodelNumbering`. -/
theorem isGodelNumbering_of_computable {A : Type*} [Fintype A] [instOrig : Primcodable A]
    {e : List A ≃ ℕ} (he : Computable e) : IsGodelNumbering e := by
  refine ⟨Fintype.equivFin A, ?_⟩
  let α : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  let instA : Primcodable A := Primcodable.ofEquiv (Fin (Fintype.card A)) α
  have hmapComp : @Computable (List A) (List A) (@Primcodable.list A instA)
      (@Primcodable.list A instOrig) (fun σ ↦ List.map α.symm (List.map α σ)) :=
    @Primrec.to_comp (List A) (List A) (@Primcodable.list A instA)
      (@Primcodable.list A instOrig) _ (primrec_list_map_equiv instOrig instA)
  have hcomp : @Computable (List A) ℕ (@Primcodable.list A instA) (Primcodable.ofDenumerable ℕ)
      (fun σ ↦ e (List.map α.symm (List.map α σ))) :=
    @Computable.comp (List A) (List A) ℕ (@Primcodable.list A instA)
      (@Primcodable.list A instOrig) (Primcodable.ofDenumerable ℕ)
      (fun τ : List A ↦ e τ) (fun σ : List A ↦ List.map α.symm (List.map α σ))
      he hmapComp
  refine (@Computable.of_eq (List A) ℕ (@Primcodable.list A instA)
    (Primcodable.ofDenumerable ℕ) _ e hcomp) fun σ ↦ ?_
  simp

/-- A glyphed notion of equations `𝒜` is self-constrained if there exist a Gödel numbering
`e : List A ≃ ℕ` and a total computable function `f : ℕ → ℕ` such that whenever
`partrecEnum n 0 = Part.some (e τ)`, `f n = e σ` for some `σ` whose graph equals the string
glyph of `τ`. -/
def IsSelfConstrained {A : Type*} [Fintype A] [Nonempty A]
    (𝒜 : GlyphedNotionOfEquations A) : Prop :=
  ∃ (e : List A ≃ ℕ) (f : ℕ → ℕ),
    IsGodelNumbering e ∧ TotalComputable f ∧
      ∀ (n : ℕ) (τ : List A),
        partrecEnum n 0 = Part.some (e τ) →
          ∃ σ : List A, f n = e σ ∧ 𝒜.graph σ = glyphString 𝒜.glyph τ

/-- Definitional unfolding of `IsSelfConstrained`. -/
theorem isSelfConstrained_def {A : Type*} [Fintype A] [Nonempty A]
    (𝒜 : GlyphedNotionOfEquations A) :
    IsSelfConstrained 𝒜 ↔
      ∃ (e : List A ≃ ℕ) (f : ℕ → ℕ),
        IsGodelNumbering e ∧ TotalComputable f ∧
          ∀ (n : ℕ) (τ : List A),
            partrecEnum n 0 = Part.some (e τ) →
              ∃ σ : List A, f n = e σ ∧ 𝒜.graph σ = glyphString 𝒜.glyph τ := by
  rw [IsSelfConstrained]

/-- Characterization of `IsSelfConstrained` for rewriting. -/
theorem isSelfConstrained_iff {A : Type*} [Fintype A] [Nonempty A]
    (𝒜 : GlyphedNotionOfEquations A) :
    IsSelfConstrained 𝒜 ↔
      ∃ (e : List A ≃ ℕ) (f : ℕ → ℕ),
        IsGodelNumbering e ∧ TotalComputable f ∧
          ∀ (n : ℕ) (τ : List A),
            partrecEnum n 0 = Part.some (e τ) →
              ∃ σ : List A, f n = e σ ∧ 𝒜.graph σ = glyphString 𝒜.glyph τ := by
  rw [IsSelfConstrained]

end Papers.arxiv_2504_00006

end
