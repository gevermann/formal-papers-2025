module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, "Ineffectiveness for
   Search and Undecidability of PCSP Meta-Problems", arXiv:2504.04639,
   https://arxiv.org/abs/2504.04639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Computability.Primrec.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Compactness
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Init

/-!
# Relational Structures, Promise CSPs, and Linear/Affine Relaxations

This module formalizes the relational-structure and promise constraint satisfaction (PCSP)
foundations of Larrauri (`arXiv:2504.04639`, Section 2 and Section 5.5):

- Finite relational signatures (`RelSig`), relational structures (`RelStruct`), homomorphisms
  (`RelHom`, `HasHom`), direct powers (`RelStruct.pow`), induced substructures, and disjoint
  unions (`RelStruct.disjointUnion`).
- Finite equivalence (`FinitelyEquivalent`), left-hand-side homomorphism sets (`HomSet`,
  `HomEg`, `HomIo`), and the compactness lemma (`finitelyEquivalent_hom_iff`,
  `le:finitely_equivalent` at `main.tex:956`).
- Finite templates (`FinTemplate`), encoded finite structures (`FinRelStruct`) with canonical
  bitstring and `Primcodable` encodings, and encoded finite templates (`EncodedTemplate`).
- The integer program `IP`, affine integer programming relaxation `AIP`, basic linear
  programming relaxation `BLP`, and combined `BLP + AIP` relaxation (`main.tex:384-404`), together
  with the predicate `AlgSolves` characterizing when `AIP`, `BLP`, or `BLP + AIP` solves
  `PCSP(A, B)`.
-/

public section

namespace Papers.arxiv_2504_04639

open Turing.MultiTapeTM

/-- A finite relational signature: a type of relation symbols equipped with positive arities. -/
structure RelSig where
  /-- The type of relation symbols. -/
  Sym : Type
  /-- The arity of each relation symbol (strictly positive). -/
  ar : Sym → ℕ+
  /-- Finiteness of the set of relation symbols. -/
  [instFinEnum : FinEnum Sym]
  /-- Decidable equality on relation symbols. -/
  [instDecEq : DecidableEq Sym]

instance instFinEnumRelSigSym (sig : RelSig) : FinEnum sig.Sym := sig.instFinEnum

instance instDecidableEqRelSigSym (sig : RelSig) : DecidableEq sig.Sym := sig.instDecEq

/-- A relational `Σ`-structure over an arbitrary universe type. -/
structure RelStruct (sig : RelSig) where
  /-- The universe (domain) of the structure. -/
  Dom : Type*
  /-- Interpretation of each relation symbol as a set of tuples. -/
  Rel : (R : sig.Sym) → Set (Fin (sig.ar R) → Dom)

/-- A relational structure with a finite universe `Fin size` and explicit finite relation lists. -/
structure FinRelStruct (sig : RelSig) where
  /-- The cardinality of the universe `Fin size`. -/
  size : ℕ
  /-- Explicit finite list of tuples in each relation. -/
  rels : (R : sig.Sym) → List (Fin (sig.ar R) → Fin size)

/-- View a `FinRelStruct sig` as a `RelStruct sig` with universe `Fin I.size`. -/
@[expose] def FinRelStruct.toRelStruct {sig : RelSig} (I : FinRelStruct sig) : RelStruct sig where
  Dom := Fin I.size
  Rel R := {t | t ∈ I.rels R}

/-- A homomorphism between two `Σ`-structures preserves every relation symbol. -/
@[ext] structure RelHom {sig : RelSig} (A B : RelStruct sig) where
  /-- The underlying map on universes. -/
  toFun : A.Dom → B.Dom
  /-- Preservation of every relation in the signature. -/
  map_rel : ∀ (R : sig.Sym) (t : Fin (sig.ar R) → A.Dom), t ∈ A.Rel R → (toFun ∘ t) ∈ B.Rel R

instance {sig : RelSig} {A B : RelStruct sig} : FunLike (RelHom A B) A.Dom B.Dom where
  coe := RelHom.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

/-- The identity homomorphism on a `Σ`-structure. -/
@[expose] def RelHom.id {sig : RelSig} (A : RelStruct sig) : RelHom A A where
  toFun := _root_.id
  map_rel _ _ h := h

/-- Composition of relational structure homomorphisms. -/
@[expose] def RelHom.comp {sig : RelSig} {A B C : RelStruct sig}
    (g : RelHom B C) (f : RelHom A B) : RelHom A C where
  toFun := g.toFun ∘ f.toFun
  map_rel R t ht := by
    change g.toFun ∘ (f.toFun ∘ t) ∈ C.Rel R
    exact g.map_rel R (f.toFun ∘ t) (f.map_rel R t ht)

@[simp] theorem RelHom.id_apply {sig : RelSig} (A : RelStruct sig) (x : A.Dom) :
    RelHom.id A x = x := rfl

@[simp] theorem RelHom.comp_apply {sig : RelSig} {A B C : RelStruct sig}
    (g : RelHom B C) (f : RelHom A B) (x : A.Dom) :
    (g.comp f) x = g (f x) := rfl

/-- Existence of a homomorphism `A → B` between two `Σ`-structures. -/
@[expose] def HasHom {sig : RelSig} (A B : RelStruct sig) : Prop := Nonempty (RelHom A B)

theorem hasHom_iff {sig : RelSig} (A B : RelStruct sig) :
    HasHom A B ↔ Nonempty (RelHom A B) := Iff.rfl

theorem HasHom.refl {sig : RelSig} (A : RelStruct sig) : HasHom A A := ⟨RelHom.id A⟩

theorem HasHom.trans {sig : RelSig} {A B C : RelStruct sig}
    (h1 : HasHom A B) (h2 : HasHom B C) : HasHom A C :=
  let ⟨f⟩ := h1; let ⟨g⟩ := h2; ⟨g.comp f⟩

/-- Two `Σ`-structures are homomorphically equivalent if each maps homomorphically to the other. -/
@[expose] def HomEquiv {sig : RelSig} (A B : RelStruct sig) : Prop := HasHom A B ∧ HasHom B A

/-- An isomorphism between two `Σ`-structures. -/
structure RelIso {sig : RelSig} (A B : RelStruct sig) where
  /-- Forward bijection on universes. -/
  toEquiv : A.Dom ≃ B.Dom
  /-- Exact preservation of relations in both directions. -/
  map_rel_iff : ∀ (R : sig.Sym) (t : Fin (sig.ar R) → A.Dom),
    (toEquiv ∘ t) ∈ B.Rel R ↔ t ∈ A.Rel R

/-- Forward homomorphism underlying an isomorphism. -/
def RelIso.toRelHom {sig : RelSig} {A B : RelStruct sig} (e : RelIso A B) : RelHom A B where
  toFun := e.toEquiv
  map_rel R t ht := (e.map_rel_iff R t).mpr ht

/-- Inverse isomorphism. -/
def RelIso.symm {sig : RelSig} {A B : RelStruct sig} (e : RelIso A B) : RelIso B A where
  toEquiv := e.toEquiv.symm
  map_rel_iff R t := by
    have h := e.map_rel_iff R (e.toEquiv.symm ∘ t)
    have hcomp : e.toEquiv ∘ (e.toEquiv.symm ∘ t) = t := by
      funext i; exact e.toEquiv.apply_symm_apply (t i)
    rw [hcomp] at h
    exact h.symm

/-- Isomorphic structures are homomorphically equivalent. -/
theorem RelIso.homEquiv {sig : RelSig} {A B : RelStruct sig} (e : RelIso A B) : HomEquiv A B :=
  ⟨⟨e.toRelHom⟩, ⟨e.symm.toRelHom⟩⟩

/-- The `n`-th direct power `A^n` of a `Σ`-structure `A`. -/
@[expose] def RelStruct.pow {sig : RelSig} (A : RelStruct sig) (n : ℕ+) : RelStruct sig where
  Dom := Fin n → A.Dom
  Rel R := {t | ∀ j : Fin n, (fun i => t i j) ∈ A.Rel R}

/-- The substructure of `A` induced on a subset `S ⊆ A.Dom`. -/
@[expose] def RelStruct.induce {sig : RelSig} (A : RelStruct sig) (S : Set A.Dom) :
    RelStruct sig where
  Dom := S
  Rel R := {t | (Subtype.val ∘ t) ∈ A.Rel R}

/-- Canonical inclusion homomorphism from an induced substructure into `A`. -/
def RelStruct.induceHom {sig : RelSig} (A : RelStruct sig) (S : Set A.Dom) :
    RelHom (A.induce S) A where
  toFun := Subtype.val
  map_rel _ _ ht := ht

/-- Containment of two structures on the same universe: every relation of `A` lies in `B`. -/
def SubRel {sig : RelSig} {α : Type*} (R₁ R₂ : (R : sig.Sym) → Set (Fin (sig.ar R) → α)) : Prop :=
  ∀ R t, t ∈ R₁ R → t ∈ R₂ R

/-- Disjoint union of an indexed family of `Σ`-structures. -/
@[expose] def RelStruct.disjointUnion {sig : RelSig} {ι : Type*} (F : ι → RelStruct sig) :
    RelStruct sig where
  Dom := Σ j : ι, (F j).Dom
  Rel R := {t | ∃ (j : ι) (s : Fin (sig.ar R) → (F j).Dom),
    s ∈ (F j).Rel R ∧ t = fun i => ⟨j, s i⟩}

/-- Canonical injection homomorphism from the `j`-th summand into a disjoint union. -/
def RelStruct.disjointUnionInl {sig : RelSig} {ι : Type*} (F : ι → RelStruct sig) (j : ι) :
    RelHom (F j) (RelStruct.disjointUnion F) where
  toFun x := ⟨j, x⟩
  map_rel _ t ht := ⟨j, t, ht, rfl⟩

/-- Homomorphisms out of a disjoint union correspond to families of homomorphisms. -/
theorem RelStruct.hasHom_disjointUnion_iff {sig : RelSig} {ι : Type*}
    (F : ι → RelStruct sig) (C : RelStruct sig) :
    HasHom (RelStruct.disjointUnion F) C ↔ ∀ j, HasHom (F j) C := by
  constructor
  · rintro ⟨h⟩ j
    exact ⟨h.comp (RelStruct.disjointUnionInl F j)⟩
  · intro h
    let f : ∀ j, RelHom (F j) C := fun j => Classical.choice (h j)
    refine ⟨⟨fun p => f p.1 p.2, ?_⟩⟩
    rintro R t ⟨j, s, hs, rfl⟩
    exact (f j).map_rel R s hs

/-- Two `Σ`-structures are finitely equivalent if they admit homomorphisms from the exact same
finite `Σ`-structures (`main.tex:950`). -/
@[expose] def FinitelyEquivalent {sig : RelSig} (S T : RelStruct sig) : Prop :=
  ∀ I : FinRelStruct sig, HasHom I.toRelStruct S ↔ HasHom I.toRelStruct T

theorem FinitelyEquivalent.refl {sig : RelSig} (S : RelStruct sig) : FinitelyEquivalent S S :=
  fun _ => Iff.rfl

theorem FinitelyEquivalent.symm {sig : RelSig} {S T : RelStruct sig}
    (h : FinitelyEquivalent S T) : FinitelyEquivalent T S :=
  fun I => (h I).symm

theorem FinitelyEquivalent.trans {sig : RelSig} {S T U : RelStruct sig}
    (h1 : FinitelyEquivalent S T) (h2 : FinitelyEquivalent T U) : FinitelyEquivalent S U :=
  fun I => (h1 I).trans (h2 I)

/-- Homomorphically equivalent structures are finitely equivalent. -/
theorem HomEquiv.finitelyEquivalent {sig : RelSig} {S T : RelStruct sig}
    (h : HomEquiv S T) : FinitelyEquivalent S T :=
  fun _ => ⟨fun h1 => h1.trans h.1, fun h1 => h1.trans h.2⟩

/-- Compactness for relational homomorphisms into a finite target: `S → T` holds iff every
finite `Σ`-structure mapping into `S` also maps into `T` (`main.tex:952-954`, Remark 7.13 of
BBKO21). Uses Mathlib's Rado selection lemma (`Finset.rado_selection_subtype`). -/
theorem hasHom_iff_forall_finRelStruct {sig : RelSig} (S : RelStruct sig) (T : FinRelStruct sig) :
    HasHom S T.toRelStruct ↔ ∀ I : FinRelStruct sig, HasHom I.toRelStruct S →
      HasHom I.toRelStruct T.toRelStruct := by
  classical
  constructor
  · intro hST I hIS
    exact hIS.trans hST
  · intro hfin
    by_cases hdom : IsEmpty S.Dom
    · refine ⟨⟨fun x => (hdom.false x).elim, fun R t _ => ?_⟩⟩
      exact (hdom.false (t ⟨0, (sig.ar R).pos⟩)).elim
    · have hfin_sub : ∀ s : Finset S.Dom,
          ∃ f : s → Fin T.size, ∀ (R : sig.Sym) (t : Fin (sig.ar R) → s),
            (Subtype.val ∘ t) ∈ S.Rel R → (f ∘ t) ∈ T.rels R := by
        intro s
        let e : s ≃ Fin s.card := s.equivFin
        let I : FinRelStruct sig :=
          { size := s.card
            rels := fun R =>
              (Finset.univ.filter fun t : Fin (sig.ar R) → Fin s.card =>
                (fun i => (e.symm (t i)).val) ∈ S.Rel R).toList }
        have hIS : HasHom I.toRelStruct S := by
          refine ⟨⟨fun i => (e.symm i).val, ?_⟩⟩
          intro R t ht
          have ht' : t ∈ (Finset.univ.filter fun u : Fin (sig.ar R) → Fin s.card =>
              (fun i => (e.symm (u i)).val) ∈ S.Rel R).toList := ht
          exact (Finset.mem_filter.mp (Finset.mem_toList.mp ht')).2
        obtain ⟨g⟩ := hfin I hIS
        refine ⟨fun x => g (e x), ?_⟩
        intro R t ht
        have hmem : (e ∘ t) ∈ I.toRelStruct.Rel R := by
          change (e ∘ t) ∈ I.rels R
          simp only [I, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
          convert ht using 1
          funext i
          simp
        exact g.map_rel R (e ∘ t) hmem
      choose g hg using hfin_sub
      obtain ⟨f, hf⟩ := Finset.rado_selection_subtype (β := fun _ : S.Dom => Fin T.size) g
      refine ⟨⟨f, ?_⟩⟩
      intro R t ht
      let s0 : Finset S.Dom := Finset.univ.image t
      obtain ⟨s, hs, heq⟩ := hf s0
      let t' : Fin (sig.ar R) → s := fun i =>
        ⟨t i, hs (Finset.mem_image_of_mem t (Finset.mem_univ i))⟩
      have h1 : (Subtype.val ∘ t') ∈ S.Rel R := ht
      have h2 := hg s R t' h1
      have h3 : f ∘ t = g s ∘ t' := by
        funext i
        have hi : t i ∈ s0 := Finset.mem_image_of_mem t (Finset.mem_univ i)
        simpa [t'] using heq ⟨t i, hi⟩
      change f ∘ t ∈ T.rels R
      rw [h3]
      exact h2

/-- **Lemma `le:finitely_equivalent`** (`main.tex:956-961`): Finitely equivalent `Σ`-structures
have the exact same finite homomorphic targets. -/
theorem finitelyEquivalent_hom_iff {sig : RelSig} {S T : RelStruct sig}
    (hST : FinitelyEquivalent S T) (I : FinRelStruct sig) :
    HasHom S I.toRelStruct ↔ HasHom T I.toRelStruct := by
  rw [hasHom_iff_forall_finRelStruct, hasHom_iff_forall_finRelStruct]
  exact forall_congr' fun J => imp_congr_left (hST J)

/-- Left-hand-side homomorphism set `Hom(S, ·)`: finite structures `I` with `S → I`
(`main.tex:943`). -/
@[expose] def HomSet {sig : RelSig} (S : RelStruct sig) : Set (FinRelStruct sig) :=
  {I | HasHom S I.toRelStruct}

/-- Family left-hand-side homomorphism set `Hom(𝔽, ·)`: finite `I` with `S → I` for some `S ∈ 𝔽`
(`main.tex:943`). -/
@[expose] def HomFamily {sig : RelSig} {ι : Type*} (F : ι → RelStruct sig) :
    Set (FinRelStruct sig) :=
  {I | ∃ j, HasHom (F j) I.toRelStruct}

/-- Eventually-globally homomorphism set `Hom_eg(𝔽, ·)` for an indexed sequence
`F : ℕ → RelStruct sig`: finite `I` with `F n → I` for all but finitely many `n`
(`main.tex:944`). -/
@[expose] def HomEg {sig : RelSig} (F : ℕ → RelStruct sig) : Set (FinRelStruct sig) :=
  {I | ∃ N, ∀ n ≥ N, HasHom (F n) I.toRelStruct}

/-- Infinitely-often homomorphism set `Hom_io(𝔽, ·)` for an indexed sequence
`F : ℕ → RelStruct sig`: finite `I` with `F n → I` for infinitely many `n` (`main.tex:945`). -/
@[expose] def HomIo {sig : RelSig} (F : ℕ → RelStruct sig) : Set (FinRelStruct sig) :=
  {I | ∀ N, ∃ n ≥ N, HasHom (F n) I.toRelStruct}

/-! ### Templates, IP / AIP / BLP / BLP+AIP Relaxations -/

/-- A finite PCSP template `(A, B)` over signature `Σ` with `A → B` (`main.tex:377`). -/
structure FinTemplate (sig : RelSig) where
  /-- Left-hand structure `A`. -/
  left : FinRelStruct sig
  /-- Right-hand structure `B`. -/
  right : FinRelStruct sig
  /-- Homomorphism witness `A → B`. -/
  hom : HasHom left.toRelStruct right.toRelStruct

/-- The three relaxation algorithms analyzed in the paper (`main.tex:404`). -/
inductive RelaxAlg where
  /-- Affine integer programming (`AIP`). -/
  | aip
  /-- Basic linear programming (`BLP`). -/
  | blp
  /-- Combined `BLP + AIP`. -/
  | blpAip
  deriving DecidableEq

/-- A solution to the `AIP_A(I)` system of equations over `ℤ` (`main.tex:385-403`). -/
structure AIPSolution {sig : RelSig} (A I : FinRelStruct sig) where
  /-- Vertex variables `x_{v, a} ∈ ℤ`. -/
  xv : Fin I.size → Fin A.size → ℤ
  /-- Constraint variables `x_{r_I, r_A} ∈ ℤ` indexed by `r_I ∈ R^I` and `r_A ∈ R^A`. -/
  xr : (R : sig.Sym) → Fin (I.rels R).length → Fin (A.rels R).length → ℤ
  /-- For each `v ∈ I`, `∑_{a ∈ A} x_{v, a} = 1`. -/
  sum_v : ∀ v : Fin I.size, ∑ a : Fin A.size, xv v a = 1
  /-- For each `R ∈ Σ` and `r_I ∈ R^I`, `∑_{r_A ∈ R^A} x_{r_I, r_A} = 1`. -/
  sum_r : ∀ (R : sig.Sym) (rI : Fin (I.rels R).length),
    ∑ rA : Fin (A.rels R).length, xr R rI rA = 1
  /-- Consistency equation `∑_{r_A(i) = a} x_{r_I, r_A} = x_{r_I(i), a}`. -/
  compat : ∀ (R : sig.Sym) (rI : Fin (I.rels R).length) (i : Fin (sig.ar R)) (a : Fin A.size),
    ∑ rA ∈ Finset.univ.filter (fun rA : Fin (A.rels R).length => (A.rels R)[rA.val] i = a),
      xr R rI rA = xv ((I.rels R)[rI.val] i) a

/-- A solution to the `BLP_A(I)` system of equations over `[0, 1] ⊆ ℚ` (`main.tex:385-403`). -/
structure BLPSolution {sig : RelSig} (A I : FinRelStruct sig) where
  /-- Vertex variables `x_{v, a} ∈ ℚ`. -/
  xv : Fin I.size → Fin A.size → ℚ
  /-- Constraint variables `x_{r_I, r_A} ∈ ℚ`. -/
  xr : (R : sig.Sym) → Fin (I.rels R).length → Fin (A.rels R).length → ℚ
  /-- Nonnegativity of vertex variables (`0 ≤ x_{v, a}`). -/
  xv_nonneg : ∀ v a, 0 ≤ xv v a
  /-- Nonnegativity of constraint variables (`0 ≤ x_{r_I, r_A}`). -/
  xr_nonneg : ∀ R rI rA, 0 ≤ xr R rI rA
  /-- For each `v ∈ I`, `∑_{a ∈ A} x_{v, a} = 1`. -/
  sum_v : ∀ v : Fin I.size, ∑ a : Fin A.size, xv v a = 1
  /-- For each `R ∈ Σ` and `r_I ∈ R^I`, `∑_{r_A ∈ R^A} x_{r_I, r_A} = 1`. -/
  sum_r : ∀ (R : sig.Sym) (rI : Fin (I.rels R).length),
    ∑ rA : Fin (A.rels R).length, xr R rI rA = 1
  /-- Consistency equation `∑_{r_A(i) = a} x_{r_I, r_A} = x_{r_I(i), a}`. -/
  compat : ∀ (R : sig.Sym) (rI : Fin (I.rels R).length) (i : Fin (sig.ar R)) (a : Fin A.size),
    ∑ rA ∈ Finset.univ.filter (fun rA : Fin (A.rels R).length => (A.rels R)[rA.val] i = a),
      xr R rI rA = xv ((I.rels R)[rI.val] i) a

/-- A compatible pair of `BLP_A(I)` and `AIP_A(I)` solutions (`main.tex:404`). -/
structure BLPAIPSolution {sig : RelSig} (A I : FinRelStruct sig) where
  /-- The rational `BLP` solution. -/
  blp : BLPSolution A I
  /-- The integer `AIP` solution. -/
  aip : AIPSolution A I
  /-- Support compatibility on vertex variables: `blp.xv = 0 → aip.xv = 0`. -/
  supp_v : ∀ v a, blp.xv v a = 0 → aip.xv v a = 0
  /-- Support compatibility on constraint variables: `blp.xr = 0 → aip.xr = 0`. -/
  supp_r : ∀ R rI rA, blp.xr R rI rA = 0 → aip.xr R rI rA = 0

/-- Acceptance predicate of relaxation algorithm `Q ∈ {AIP, BLP, BLP+AIP}` on `(A, I)`. -/
@[expose] def AlgAccepts {sig : RelSig} (Q : RelaxAlg) (A I : FinRelStruct sig) : Prop :=
  match Q with
  | .aip => Nonempty (AIPSolution A I)
  | .blp => Nonempty (BLPSolution A I)
  | .blpAip => Nonempty (BLPAIPSolution A I)

/-- `Q ∈ {AIP, BLP, BLP+AIP}` solves `PCSP(A, B)` when every finite instance `I` accepted by `Q`
maps homomorphically to `B` (`main.tex:404`). -/
@[expose] def AlgSolves {sig : RelSig} (Q : RelaxAlg) (T : FinTemplate sig) : Prop :=
  ∀ I : FinRelStruct sig, AlgAccepts Q T.left I → HasHom I.toRelStruct T.right.toRelStruct

/-! ### Encodings of Finite Relational Structures and Arbitrary-Signature Templates -/

/-- Raw representation of a finite `Σ`-structure as `(size, relation lists of Nat tuples)`. -/
def finRelStructToRaw {sig : RelSig} (I : FinRelStruct sig) :
    ℕ × List (List (List ℕ)) :=
  (I.size, (List.finRange (FinEnum.card sig.Sym)).map fun idx =>
    let R := (FinEnum.equiv (α := sig.Sym)).symm idx
    (I.rels R).map fun t => (List.finRange (sig.ar R)).map fun i => (t i).val)

/-- Boolean validity check for raw `(size, relation tables)` encodings of `FinRelStruct sig`. -/
def isValidFinRelStructRaw (sig : RelSig) (raw : ℕ × List (List (List ℕ))) : Bool :=
  let arities : List ℕ :=
    (List.finRange (FinEnum.card sig.Sym)).map fun idx =>
      ((sig.ar ((FinEnum.equiv (α := sig.Sym)).symm idx)) : ℕ)
  decide (raw.2.length = arities.length) &&
    (List.range arities.length).all fun k =>
      (raw.2.getD k []).all fun tup =>
        decide (tup.length = arities.getD k 0) && tup.all fun v => decide (v < raw.1)

private theorem list_getElem?_getD_eq {α : Type*} (l : List α) (k : ℕ) (d : α) (hk : k < l.length) :
    l[k]?.getD d = l[k] := by
  rw [List.getElem?_eq_getElem hk]; rfl

private theorem isValidFinRelStructRaw_iff (sig : RelSig) (raw : ℕ × List (List (List ℕ))) :
    isValidFinRelStructRaw sig raw = true ↔
      ∃ hlen : raw.2.length = FinEnum.card sig.Sym,
        ∀ idx : Fin (FinEnum.card sig.Sym),
          let R := (FinEnum.equiv (α := sig.Sym)).symm idx
          ∀ tup ∈ raw.2[idx.val]'(by omega),
            tup.length = (sig.ar R : ℕ) ∧ ∀ v ∈ tup, v < raw.1 := by
  simp only [isValidFinRelStructRaw, Bool.and_eq_true, decide_eq_true_eq, List.length_map,
    List.length_finRange, List.all_eq_true, List.mem_range, List.getD_eq_getElem?_getD]
  constructor
  · rintro ⟨hlen, hall⟩
    refine ⟨hlen, fun idx tup htup => ?_⟩
    have hlt : idx.val < raw.2.length := by omega
    have h1 := hall idx.val idx.isLt tup (by rw [list_getElem?_getD_eq _ _ _ hlt]; exact htup)
    have har : (((List.finRange (FinEnum.card sig.Sym)).map fun j =>
        ((sig.ar ((FinEnum.equiv (α := sig.Sym)).symm j)) : ℕ))[idx.val]?.getD 0) =
        (sig.ar ((FinEnum.equiv (α := sig.Sym)).symm idx) : ℕ) := by
      rw [list_getElem?_getD_eq _ _ _ (by simp [idx.isLt])]
      simp
    rw [har] at h1
    exact h1
  · rintro ⟨hlen, hall⟩
    refine ⟨hlen, fun k hk tup htup => ?_⟩
    have hlt : k < raw.2.length := by omega
    rw [list_getElem?_getD_eq _ _ _ hlt] at htup
    have h1 := hall ⟨k, hk⟩ tup htup
    have har : (((List.finRange (FinEnum.card sig.Sym)).map fun j =>
        ((sig.ar ((FinEnum.equiv (α := sig.Sym)).symm j)) : ℕ))[k]?.getD 0) =
        (sig.ar ((FinEnum.equiv (α := sig.Sym)).symm ⟨k, hk⟩) : ℕ) := by
      rw [list_getElem?_getD_eq _ _ _ (by simp [hk])]
      simp
    rw [har]
    exact h1

/-- Checking validity of raw finite-structure encodings is primitive recursive. -/
theorem primrec_isValidFinRelStructRaw (sig : RelSig) :
    Primrec (isValidFinRelStructRaw sig) := by
  unfold isValidFinRelStructRaw
  set arities : List ℕ :=
    (List.finRange (FinEnum.card sig.Sym)).map fun idx =>
      ((sig.ar ((FinEnum.equiv (α := sig.Sym)).symm idx)) : ℕ)
  have h1 : Primrec (fun raw : ℕ × List (List (List ℕ)) =>
      decide (raw.2.length = arities.length)) :=
    (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const arities.length)).decide
  have hinner : Primrec₂ (fun (q : (ℕ × List (List (List ℕ))) × ℕ) (tup : List ℕ) =>
      decide (tup.length = arities.getD q.2 0) && tup.all fun v => decide (v < q.1.1)) := by
    have ha : Primrec₂ (fun (q : (ℕ × List (List (List ℕ))) × ℕ) (tup : List ℕ) =>
        decide (tup.length = arities.getD q.2 0)) :=
      (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd)
        ((Primrec.list_getD 0).comp (Primrec.const arities)
          (Primrec.snd.comp Primrec.fst))).decide
    have hlt : Primrec₂ (fun (q : ((ℕ × List (List (List ℕ))) × ℕ) × List ℕ) (v : ℕ) =>
        decide (v < q.1.1.1)) :=
      (Primrec.nat_lt.comp Primrec.snd
        (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).decide
    have hb : Primrec₂ (fun (q : (ℕ × List (List (List ℕ))) × ℕ) (tup : List ℕ) =>
        tup.all fun v => decide (v < q.1.1)) :=
      Primrec.list_all Primrec.snd hlt
    exact Primrec.and.comp ha hb
  have hmid : Primrec₂ (fun (raw : ℕ × List (List (List ℕ))) (k : ℕ) =>
      (raw.2.getD k []).all fun tup =>
        decide (tup.length = arities.getD k 0) && tup.all fun v => decide (v < raw.1)) :=
    Primrec.list_all ((Primrec.list_getD []).comp (Primrec.snd.comp Primrec.fst) Primrec.snd) hinner
  exact Primrec.and.comp h1 (Primrec.list_all (Primrec.const (List.range arities.length)) hmid)

private theorem finRelStructToRaw_valid {sig : RelSig} (I : FinRelStruct sig) :
    isValidFinRelStructRaw sig (finRelStructToRaw I) = true := by
  rw [isValidFinRelStructRaw_iff]
  refine ⟨by simp [finRelStructToRaw], fun idx tup htup => ?_⟩
  simp only [finRelStructToRaw, List.getElem_map, List.mem_map] at htup
  obtain ⟨t, _, rfl⟩ := htup
  refine ⟨by simp, fun v hv => ?_⟩
  simp only [List.mem_map, List.mem_finRange, true_and] at hv
  obtain ⟨i, rfl⟩ := hv
  exact (t i).isLt

private def finRelStructOfValidRaw {sig : RelSig}
    (raw : {r : ℕ × List (List (List ℕ)) // isValidFinRelStructRaw sig r = true}) :
    FinRelStruct sig :=
  have hspec := (isValidFinRelStructRaw_iff sig raw.1).mp raw.2
  { size := raw.1.1
    rels := fun R =>
      let idx := FinEnum.equiv (α := sig.Sym) R
      have hidx : idx.val < raw.1.2.length := by have := hspec.1; omega
      let tbl := raw.1.2[idx.val]'hidx
      tbl.pmap (fun tup htup => fun i : Fin (sig.ar R) =>
        have h1 := hspec.2 idx tup htup
        have hlen : tup.length = (sig.ar R : ℕ) := by simpa [idx] using h1.1
        have hilt : i.val < tup.length := by omega
        ⟨tup[i.val]'hilt, h1.2 _ (List.getElem_mem hilt)⟩)
        (fun _ h => h) }

private theorem rels_getElem_val {sig : RelSig} {size : ℕ}
    (rels : (R : sig.Sym) → List (Fin (sig.ar R) → Fin size)) {R₁ R₂ : sig.Sym} (hR : R₁ = R₂)
    (j : ℕ) (hj1 : j < (rels R₁).length) (hj2 : j < (rels R₂).length)
    (i : Fin (sig.ar R₂)) (hi : i.val < (sig.ar R₁ : ℕ)) :
    (((rels R₁)[j]'hj1) ⟨i.val, hi⟩).val = (((rels R₂)[j]'hj2) i).val := by
  subst hR; rfl

/-- Equivalence between `FinRelStruct sig` and valid raw encodings. -/
def finRelStructEquivValidRaw (sig : RelSig) :
    FinRelStruct sig ≃ {r : ℕ × List (List (List ℕ)) // isValidFinRelStructRaw sig r = true} where
  toFun I := ⟨finRelStructToRaw I, finRelStructToRaw_valid I⟩
  invFun raw := finRelStructOfValidRaw raw
  left_inv I := by
    cases I with
    | mk size rels =>
      dsimp only [finRelStructOfValidRaw]
      congr 1
      funext R
      have hidx : (List.finRange (FinEnum.card sig.Sym))[(FinEnum.equiv (α := sig.Sym) R).val] =
          FinEnum.equiv (α := sig.Sym) R := by simp
      have hR : (FinEnum.equiv (α := sig.Sym)).symm
          (List.finRange (FinEnum.card sig.Sym))[(FinEnum.equiv (α := sig.Sym) R).val] = R := by
        rw [hidx, Equiv.symm_apply_apply]
      refine List.ext_getElem (by
        simp only [finRelStructToRaw, List.length_pmap, List.getElem_map, List.length_map]
        rw [hR]) ?_
      intro j hj1 hj2
      simp only [List.getElem_pmap, finRelStructToRaw, List.getElem_map]
      funext i
      apply Fin.ext
      simp only [List.getElem_finRange]
      exact rels_getElem_val rels hR j _ hj2 i _
  right_inv raw := by
    rcases raw with ⟨⟨size, tables⟩, hval⟩
    have hspec := (isValidFinRelStructRaw_iff sig (size, tables)).mp hval
    have hlen : tables.length = FinEnum.card sig.Sym := hspec.1
    apply Subtype.ext
    dsimp only [finRelStructToRaw, finRelStructOfValidRaw]
    congr 1
    refine List.ext_getElem (by simp [hlen]) ?_
    intro idx h1 h2
    simp only [List.getElem_map, List.getElem_finRange, Equiv.apply_symm_apply]
    have hidx : idx < FinEnum.card sig.Sym := hlen ▸ h2
    refine List.ext_getElem (by simp) ?_
    intro j hj1 hj2
    simp only [List.getElem_map, List.getElem_pmap]
    have h3 := hspec.2 ⟨idx, hidx⟩ ((tables[idx]'h2)[j]'hj2) (List.getElem_mem hj2)
    refine List.ext_getElem ?_ ?_
    · simp only [List.length_map, List.length_finRange, List.getElem_finRange]
      exact h3.1.symm
    · intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]

/-- `Primcodable` instance for `FinRelStruct sig` via its valid raw representation. -/
instance instPrimcodableFinRelStruct (sig : RelSig) : Primcodable (FinRelStruct sig) :=
  let _ : Primcodable {r : ℕ × List (List (List ℕ)) // isValidFinRelStructRaw sig r = true} :=
    Primcodable.subtype (Primrec.eq.comp (primrec_isValidFinRelStructRaw sig) (Primrec.const true))
  Primcodable.ofEquiv _ (finRelStructEquivValidRaw sig)

/-- Reading the raw encoding of a `FinRelStruct sig` is primitive recursive. -/
theorem primrec_finRelStructToRaw (sig : RelSig) :
    Primrec (finRelStructToRaw (sig := sig)) := by
  let _ : Primcodable {r : ℕ × List (List (List ℕ)) // isValidFinRelStructRaw sig r = true} :=
    Primcodable.subtype (Primrec.eq.comp (primrec_isValidFinRelStructRaw sig) (Primrec.const true))
  exact Primrec.subtype_val.comp (Primrec.of_equiv (e := finRelStructEquivValidRaw sig))

/-- Constructing a `FinRelStruct sig` from a primitive-recursive valid raw encoding is
primitive recursive. -/
theorem primrec_finRelStruct_of_raw {α : Type*} [Primcodable α] {sig : RelSig}
    (f : α → FinRelStruct sig) (h : Primrec (fun a => finRelStructToRaw (f a))) :
    Primrec f := by
  let _ : Primcodable {r : ℕ × List (List (List ℕ)) // isValidFinRelStructRaw sig r = true} :=
    Primcodable.subtype (Primrec.eq.comp (primrec_isValidFinRelStructRaw sig) (Primrec.const true))
  have hs : Primrec (fun a => (finRelStructEquivValidRaw sig) (f a)) :=
    Primrec.subtype_mk h
  exact ((Primrec.of_equiv_symm (e := finRelStructEquivValidRaw sig)).comp hs).of_eq
    fun a => (finRelStructEquivValidRaw sig).symm_apply_apply (f a)

/-- Bitstring encoding of a finite `Σ`-structure: universe size in unary (so `I.size ≤ |enc I|`)
paired with the framed list of relation tuple lists with binary vertex indices. -/
def encFinRelStruct (sig : RelSig) : FinRelStruct sig ↪ List Bool :=
  ⟨fun I => encPair encUnary (encList (encList (encList encNat))) (finRelStructToRaw I),
    fun _ _ h => (finRelStructEquivValidRaw sig).injective <| Subtype.ext <|
      (encPair encUnary (encList (encList (encList encNat)))).injective h⟩

/-- Unfolding lemma for `encFinRelStruct`. -/
theorem encFinRelStruct_apply (sig : RelSig) (I : FinRelStruct sig) :
    encFinRelStruct sig I =
      encPair encUnary (encList (encList (encList encNat))) (finRelStructToRaw I) := by rfl

/-- First projection of `finRelStructToRaw I` is `I.size`. -/
theorem finRelStructToRaw_fst {sig : RelSig} (I : FinRelStruct sig) :
    (finRelStructToRaw I).1 = I.size := by rfl

/-- Second projection of `finRelStructToRaw I` lists the relation tables in `FinEnum` order. -/
theorem finRelStructToRaw_snd {sig : RelSig} (I : FinRelStruct sig) :
    (finRelStructToRaw I).2 =
      (List.finRange (FinEnum.card sig.Sym)).map fun idx =>
        let R := (FinEnum.equiv (α := sig.Sym)).symm idx
        (I.rels R).map fun t => (List.finRange (sig.ar R)).map fun i => (t i).val := by rfl

/-! ### Arbitrary-Signature Encoded Finite Templates -/

/-- A concrete finite relational signature indexed by a list of positive arities. -/
@[expose] def listRelSig (arities : List ℕ+) : RelSig where
  Sym := Fin arities.length
  ar i := arities[i.val]
  instFinEnum := inferInstance
  instDecEq := inferInstance

/-- An encoded finite relational structure with an arbitrary finite relational signature,
represented uniformly by its list of positive arities, universe size, and tuple tables. -/
structure EncodedStruct where
  /-- Positive arities of the relation symbols in the signature. -/
  arities : List ℕ+
  /-- Cardinality of the universe `Fin size`. -/
  size : ℕ
  /-- Relation tables: one list of tuples per relation symbol. -/
  rels : (i : Fin arities.length) → List (Fin (arities[i.val]) → Fin size)

/-- View an `EncodedStruct` as a `FinRelStruct` over its signature `listRelSig S.arities`. -/
@[expose] def EncodedStruct.toFinRelStruct (S : EncodedStruct) :
    FinRelStruct (listRelSig S.arities) where
  size := S.size
  rels := S.rels

/-- An encoded finite pair of similar structures `(A, B)` of arbitrary finite signature. -/
structure EncodedTemplate where
  /-- Positive arities of the shared signature. -/
  arities : List ℕ+
  /-- Universe size of `A`. -/
  sizeA : ℕ
  /-- Universe size of `B`. -/
  sizeB : ℕ
  /-- Relations of `A`. -/
  relsA : (i : Fin arities.length) → List (Fin (arities[i.val]) → Fin sizeA)
  /-- Relations of `B`. -/
  relsB : (i : Fin arities.length) → List (Fin (arities[i.val]) → Fin sizeB)

/-- Extract the left structure `A` of an `EncodedTemplate`. -/
@[expose] def EncodedTemplate.leftStruct (T : EncodedTemplate) :
    FinRelStruct (listRelSig T.arities) where
  size := T.sizeA
  rels := T.relsA

/-- Extract the right structure `B` of an `EncodedTemplate`. -/
@[expose] def EncodedTemplate.rightStruct (T : EncodedTemplate) :
    FinRelStruct (listRelSig T.arities) where
  size := T.sizeB
  rels := T.relsB

/-- Whether an `EncodedTemplate` is a valid PCSP template (`A → B`). -/
@[expose] def EncodedTemplate.IsValid (T : EncodedTemplate) : Prop :=
  HasHom T.leftStruct.toRelStruct T.rightStruct.toRelStruct

theorem EncodedTemplate.isValid_iff (T : EncodedTemplate) :
    T.IsValid ↔ HasHom T.leftStruct.toRelStruct T.rightStruct.toRelStruct := Iff.rfl

/-- Convert a `FinTemplate sig` into an `EncodedTemplate`. -/
def FinTemplate.toEncoded {sig : RelSig} (T : FinTemplate sig) : EncodedTemplate where
  arities := (List.finRange (FinEnum.card sig.Sym)).map fun idx =>
    sig.ar ((FinEnum.equiv (α := sig.Sym)).symm idx)
  sizeA := T.left.size
  sizeB := T.right.size
  relsA i := by
    have hi : i.val < FinEnum.card sig.Sym := by simpa using i.isLt
    let R := (FinEnum.equiv (α := sig.Sym)).symm ⟨i.val, hi⟩
    have har : (((List.finRange (FinEnum.card sig.Sym)).map fun idx =>
        sig.ar ((FinEnum.equiv (α := sig.Sym)).symm idx))[i.val]'i.isLt) = sig.ar R := by
      simp [R]
    exact har ▸ T.left.rels R
  relsB i := by
    have hi : i.val < FinEnum.card sig.Sym := by simpa using i.isLt
    let R := (FinEnum.equiv (α := sig.Sym)).symm ⟨i.val, hi⟩
    have har : (((List.finRange (FinEnum.card sig.Sym)).map fun idx =>
        sig.ar ((FinEnum.equiv (α := sig.Sym)).symm idx))[i.val]'i.isLt) = sig.ar R := by
      simp [R]
    exact har ▸ T.right.rels R

/-- Raw representation of an `EncodedTemplate` as
`((arities, (sizeA, sizeB)), (tablesA, tablesB))`. -/
@[expose] def encodedTemplateToRaw (T : EncodedTemplate) :
    (List ℕ × (ℕ × ℕ)) × (List (List (List ℕ)) × List (List (List ℕ))) :=
  ((T.arities.map PNat.val, (T.sizeA, T.sizeB)),
    ((List.finRange T.arities.length).map fun i =>
        (T.relsA i).map fun t => (List.finRange (T.arities[i.val])).map fun j => (t j).val,
      (List.finRange T.arities.length).map fun i =>
        (T.relsB i).map fun t => (List.finRange (T.arities[i.val])).map fun j => (t j).val))

theorem encodedTemplateToRaw_fst (T : EncodedTemplate) :
    (encodedTemplateToRaw T).1 = (T.arities.map PNat.val, (T.sizeA, T.sizeB)) := rfl

theorem encodedTemplateToRaw_snd_fst (T : EncodedTemplate) :
    (encodedTemplateToRaw T).2.1 =
      (List.finRange T.arities.length).map fun i =>
        (T.relsA i).map fun t => (List.finRange (T.arities[i.val])).map fun j => (t j).val := rfl

theorem encodedTemplateToRaw_snd_snd (T : EncodedTemplate) :
    (encodedTemplateToRaw T).2.2 =
      (List.finRange T.arities.length).map fun i =>
        (T.relsB i).map fun t => (List.finRange (T.arities[i.val])).map fun j => (t j).val := rfl

/-- Boolean validity check for raw encodings of `EncodedTemplate`. -/
def isValidEncodedTemplateRaw
    (raw : (List ℕ × (ℕ × ℕ)) × (List (List (List ℕ)) × List (List (List ℕ)))) : Bool :=
  let arities := raw.1.1
  let sizeA := raw.1.2.1
  let sizeB := raw.1.2.2
  let tablesA := raw.2.1
  let tablesB := raw.2.2
  arities.all (fun a => decide (0 < a)) &&
    decide (tablesA.length = arities.length) &&
    decide (tablesB.length = arities.length) &&
    (List.range arities.length).all (fun k =>
      (tablesA.getD k []).all fun tup =>
        decide (tup.length = arities.getD k 0) && tup.all fun v => decide (v < sizeA)) &&
    (List.range arities.length).all (fun k =>
      (tablesB.getD k []).all fun tup =>
        decide (tup.length = arities.getD k 0) && tup.all fun v => decide (v < sizeB))

private theorem isValidEncodedTemplateRaw_iff
    (raw : (List ℕ × (ℕ × ℕ)) × (List (List (List ℕ)) × List (List (List ℕ)))) :
    isValidEncodedTemplateRaw raw = true ↔
      (∀ a ∈ raw.1.1, 0 < a) ∧
      ∃ (hA : raw.2.1.length = raw.1.1.length) (hB : raw.2.2.length = raw.1.1.length),
        (∀ (k : ℕ) (hk : k < raw.1.1.length), ∀ tup ∈ raw.2.1[k]'(by omega),
          tup.length = raw.1.1[k]'hk ∧ ∀ v ∈ tup, v < raw.1.2.1) ∧
        (∀ (k : ℕ) (hk : k < raw.1.1.length), ∀ tup ∈ raw.2.2[k]'(by omega),
          tup.length = raw.1.1[k]'hk ∧ ∀ v ∈ tup, v < raw.1.2.2) := by
  simp only [isValidEncodedTemplateRaw, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, List.getD_eq_getElem?_getD]
  constructor
  · rintro ⟨⟨⟨⟨hpos, hA⟩, hB⟩, htA⟩, htB⟩
    refine ⟨hpos, hA, hB, ?_, ?_⟩
    · intro k hk tup htup
      have h1 := htA k hk tup
        (by rw [list_getElem?_getD_eq _ _ _ (by omega : k < raw.2.1.length)]; exact htup)
      rw [list_getElem?_getD_eq _ _ _ hk] at h1
      exact h1
    · intro k hk tup htup
      have h1 := htB k hk tup
        (by rw [list_getElem?_getD_eq _ _ _ (by omega : k < raw.2.2.length)]; exact htup)
      rw [list_getElem?_getD_eq _ _ _ hk] at h1
      exact h1
  · rintro ⟨hpos, hA, hB, htA, htB⟩
    refine ⟨⟨⟨⟨hpos, hA⟩, hB⟩, ?_⟩, ?_⟩
    · intro k hk tup htup
      rw [list_getElem?_getD_eq _ _ _ (by omega : k < raw.2.1.length)] at htup
      rw [list_getElem?_getD_eq _ _ _ hk]
      exact htA k hk tup htup
    · intro k hk tup htup
      rw [list_getElem?_getD_eq _ _ _ (by omega : k < raw.2.2.length)] at htup
      rw [list_getElem?_getD_eq _ _ _ hk]
      exact htB k hk tup htup

/-- Checking validity of raw `EncodedTemplate` encodings is primitive recursive. -/
theorem primrec_isValidEncodedTemplateRaw : Primrec isValidEncodedTemplateRaw := by
  unfold isValidEncodedTemplateRaw
  let α := (List ℕ × (ℕ × ℕ)) × (List (List (List ℕ)) × List (List (List ℕ)))
  have har : Primrec (fun r : α => r.1.1) := Primrec.fst.comp Primrec.fst
  have hsA : Primrec (fun r : α => r.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hsB : Primrec (fun r : α => r.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have htA : Primrec (fun r : α => r.2.1) := Primrec.fst.comp Primrec.snd
  have htB : Primrec (fun r : α => r.2.2) := Primrec.snd.comp Primrec.snd
  have h1 : Primrec (fun r : α => r.1.1.all fun a => decide (0 < a)) :=
    Primrec.list_all har ((Primrec.nat_lt.comp (Primrec.const 0) Primrec.snd).decide)
  have h2 : Primrec (fun r : α => decide (r.2.1.length = r.1.1.length)) :=
    (Primrec.eq.comp (Primrec.list_length.comp htA) (Primrec.list_length.comp har)).decide
  have h3 : Primrec (fun r : α => decide (r.2.2.length = r.1.1.length)) :=
    (Primrec.eq.comp (Primrec.list_length.comp htB) (Primrec.list_length.comp har)).decide
  have htbl : ∀ (tbl : α → List (List (List ℕ))) (sz : α → ℕ),
      Primrec tbl → Primrec sz →
      Primrec (fun r : α => (List.range r.1.1.length).all fun k =>
        ((tbl r).getD k []).all fun tup =>
          decide (tup.length = r.1.1.getD k 0) && tup.all fun v => decide (v < sz r)) := by
    intro tbl sz htbl hsz
    have hinner : Primrec₂ (fun (q : α × ℕ) (tup : List ℕ) =>
        decide (tup.length = q.1.1.1.getD q.2 0) && tup.all fun v => decide (v < sz q.1)) := by
      have ha : Primrec₂ (fun (q : α × ℕ) (tup : List ℕ) =>
          decide (tup.length = q.1.1.1.getD q.2 0)) :=
        (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd)
          ((Primrec.list_getD 0).comp (har.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.snd.comp Primrec.fst))).decide
      have hlt : Primrec₂ (fun (q : (α × ℕ) × List ℕ) (v : ℕ) => decide (v < sz q.1.1)) :=
        (Primrec.nat_lt.comp Primrec.snd
          (hsz.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).decide
      have hb : Primrec₂ (fun (q : α × ℕ) (tup : List ℕ) =>
          tup.all fun v => decide (v < sz q.1)) :=
        Primrec.list_all Primrec.snd hlt
      exact Primrec.and.comp ha hb
    have hmid : Primrec₂ (fun (r : α) (k : ℕ) =>
        ((tbl r).getD k []).all fun tup =>
          decide (tup.length = r.1.1.getD k 0) && tup.all fun v => decide (v < sz r)) :=
      Primrec.list_all ((Primrec.list_getD []).comp (htbl.comp Primrec.fst) Primrec.snd) hinner
    exact Primrec.list_all (Primrec.list_range.comp (Primrec.list_length.comp har)) hmid
  exact Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp h1 h2) h3) (htbl _ _ htA hsA))
    (htbl _ _ htB hsB)

private theorem encodedTemplateToRaw_valid (T : EncodedTemplate) :
    isValidEncodedTemplateRaw (encodedTemplateToRaw T) = true := by
  rw [isValidEncodedTemplateRaw_iff]
  refine ⟨?_, by simp [encodedTemplateToRaw], by simp [encodedTemplateToRaw], ?_, ?_⟩
  · intro a ha
    simp only [encodedTemplateToRaw, List.mem_map] at ha
    obtain ⟨p, _, rfl⟩ := ha
    exact p.pos
  · intro k hk tup htup
    have hk' : k < T.arities.length := by simpa [encodedTemplateToRaw] using hk
    simp only [encodedTemplateToRaw, List.getElem_map, List.mem_map] at htup ⊢
    obtain ⟨t, _, rfl⟩ := htup
    refine ⟨by simp, fun v hv => ?_⟩
    simp only [List.mem_map, List.mem_finRange, true_and] at hv
    obtain ⟨j, rfl⟩ := hv
    exact (t j).isLt
  · intro k hk tup htup
    have hk' : k < T.arities.length := by simpa [encodedTemplateToRaw] using hk
    simp only [encodedTemplateToRaw, List.getElem_map, List.mem_map] at htup ⊢
    obtain ⟨t, _, rfl⟩ := htup
    refine ⟨by simp, fun v hv => ?_⟩
    simp only [List.mem_map, List.mem_finRange, true_and] at hv
    obtain ⟨j, rfl⟩ := hv
    exact (t j).isLt

private def toPNatList : (l : List ℕ) → (∀ a ∈ l, 0 < a) → List ℕ+
  | [], _ => []
  | a :: as, h =>
    (⟨a, h a List.mem_cons_self⟩ : ℕ+) ::
      toPNatList as fun x hx => h x (List.mem_cons_of_mem a hx)

private theorem toPNatList_length (l : List ℕ) (h : ∀ a ∈ l, 0 < a) :
    (toPNatList l h).length = l.length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [toPNatList, List.length_cons]
    exact congrArg Nat.succ (ih _)

private theorem toPNatList_getElem_val (l : List ℕ) (h : ∀ a ∈ l, 0 < a) (i : ℕ)
    (hi : i < (toPNatList l h).length) :
    ((toPNatList l h)[i]'hi : ℕ) = l[i]'(toPNatList_length l h ▸ hi) := by
  induction l generalizing i with
  | nil => simp [toPNatList] at hi
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih (fun x hx => h x (List.mem_cons_of_mem a hx)) k _

private theorem toPNatList_map_val (l : List ℕ) (h : ∀ a ∈ l, 0 < a) :
    (toPNatList l h).map PNat.val = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [toPNatList]
    exact congrArg (a :: ·) (ih _)

private theorem toPNatList_of_map_val (l : List ℕ+) (h : ∀ a ∈ l.map PNat.val, 0 < a) :
    toPNatList (l.map PNat.val) h = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    change (⟨a.val, _⟩ : ℕ+) :: toPNatList (as.map PNat.val) _ = a :: as
    exact congrArg₂ List.cons (PNat.eq rfl) (ih _)

private theorem encodedTemplate_ext {T₁ T₂ : EncodedTemplate}
    (ha : T₁.arities = T₂.arities) (hsA : T₁.sizeA = T₂.sizeA) (hsB : T₁.sizeB = T₂.sizeB)
    (hrA : ∀ (i : ℕ) (h1 : i < T₁.arities.length) (h2 : i < T₂.arities.length),
      (T₁.relsA ⟨i, h1⟩).map (fun t => (List.finRange (T₁.arities[i])).map fun j => (t j).val) =
      (T₂.relsA ⟨i, h2⟩).map (fun t => (List.finRange (T₂.arities[i])).map fun j => (t j).val))
    (hrB : ∀ (i : ℕ) (h1 : i < T₁.arities.length) (h2 : i < T₂.arities.length),
      (T₁.relsB ⟨i, h1⟩).map (fun t => (List.finRange (T₁.arities[i])).map fun j => (t j).val) =
      (T₂.relsB ⟨i, h2⟩).map (fun t => (List.finRange (T₂.arities[i])).map fun j => (t j).val)) :
    T₁ = T₂ := by
  cases T₁; cases T₂
  dsimp only at ha hsA hsB hrA hrB
  subst ha; subst hsA; subst hsB
  have hrel : ∀ {size : ℕ} {n : ℕ} {l₁ l₂ : List (Fin n → Fin size)},
      l₁.map (fun t => (List.finRange n).map fun j => (t j).val) =
      l₂.map (fun t => (List.finRange n).map fun j => (t j).val) → l₁ = l₂ := by
    intro size n l₁ l₂ h
    have hlen : l₁.length = l₂.length := by simpa using congrArg List.length h
    refine List.ext_getElem hlen fun j hj1 hj2 => ?_
    have hj := (List.ext_getElem_iff.mp h).2 j (by simpa using hj1) (by simpa using hj2)
    simp only [List.getElem_map] at hj
    funext k
    apply Fin.ext
    have hk := (List.ext_getElem_iff.mp hj).2 k.val (by simp [k.isLt]) (by simp [k.isLt])
    simpa using hk
  congr 1
  · funext i; exact hrel (hrA i.val i.isLt i.isLt)
  · funext i; exact hrel (hrB i.val i.isLt i.isLt)

private def encodedTemplateOfValidRaw
    (raw : {r // isValidEncodedTemplateRaw r = true}) : EncodedTemplate :=
  have hspec := (isValidEncodedTemplateRaw_iff raw.1).mp raw.2
  let arities : List ℕ+ := toPNatList raw.1.1.1 hspec.1
  have hlen : arities.length = raw.1.1.1.length := toPNatList_length raw.1.1.1 hspec.1
  { arities := arities
    sizeA := raw.1.1.2.1
    sizeB := raw.1.1.2.2
    relsA := fun i =>
      have hi : i.val < raw.1.1.1.length := hlen ▸ i.isLt
      have hA : raw.1.2.1.length = raw.1.1.1.length := hspec.2.1
      let tbl := raw.1.2.1[i.val]'(by omega)
      tbl.pmap (fun tup htup => fun j : Fin (arities[i.val]) =>
        have h1 := hspec.2.2.2.1 i.val hi tup htup
        have hja : (arities[i.val] : ℕ) = raw.1.1.1[i.val]'hi :=
          toPNatList_getElem_val raw.1.1.1 hspec.1 i.val i.isLt
        have hlt : j.val < tup.length := by omega
        ⟨tup[j.val]'hlt, h1.2 _ (List.getElem_mem hlt)⟩) (fun _ h => h)
    relsB := fun i =>
      have hi : i.val < raw.1.1.1.length := hlen ▸ i.isLt
      have hB : raw.1.2.2.length = raw.1.1.1.length := hspec.2.2.1
      let tbl := raw.1.2.2[i.val]'(by omega)
      tbl.pmap (fun tup htup => fun j : Fin (arities[i.val]) =>
        have h1 := hspec.2.2.2.2 i.val hi tup htup
        have hja : (arities[i.val] : ℕ) = raw.1.1.1[i.val]'hi :=
          toPNatList_getElem_val raw.1.1.1 hspec.1 i.val i.isLt
        have hlt : j.val < tup.length := by omega
        ⟨tup[j.val]'hlt, h1.2 _ (List.getElem_mem hlt)⟩) (fun _ h => h) }

private theorem encodedTemplateToRaw_injective : Function.Injective encodedTemplateToRaw := by
  intro T₁ T₂ h
  have h1 := congrArg (fun x => x.1.1) h
  have hsA : T₁.sizeA = T₂.sizeA := congrArg (fun x => x.1.2.1) h
  have hsB : T₁.sizeB = T₂.sizeB := congrArg (fun x => x.1.2.2) h
  have htA := congrArg (fun x => x.2.1) h
  have htB := congrArg (fun x => x.2.2) h
  have har : T₁.arities = T₂.arities := by
    have hlen : T₁.arities.length = T₂.arities.length := by
      simpa [encodedTemplateToRaw] using congrArg List.length h1
    refine List.ext_getElem hlen fun i hi1 hi2 => ?_
    have hi := (List.ext_getElem_iff.mp h1).2 i (by simpa [encodedTemplateToRaw] using hi1)
      (by simpa [encodedTemplateToRaw] using hi2)
    simp only [encodedTemplateToRaw, List.getElem_map] at hi
    exact PNat.eq hi
  refine encodedTemplate_ext har hsA hsB ?_ ?_
  · intro i h1' h2'
    have hi := (List.ext_getElem_iff.mp htA).2 i (by simpa [encodedTemplateToRaw] using h1')
      (by simpa [encodedTemplateToRaw] using h2')
    simp only [encodedTemplateToRaw, List.getElem_map] at hi
    have hfi₁ : (List.finRange T₁.arities.length)[i]'(by simp [h1']) = ⟨i, h1'⟩ := by simp
    have hfi₂ : (List.finRange T₂.arities.length)[i]'(by simp [h2']) = ⟨i, h2'⟩ := by simp
    revert hi hfi₁ hfi₂
    generalize (List.finRange T₁.arities.length)[i]'(by simp [h1']) = x₁
    generalize (List.finRange T₂.arities.length)[i]'(by simp [h2']) = x₂
    rintro hi rfl rfl
    exact hi
  · intro i h1' h2'
    have hi := (List.ext_getElem_iff.mp htB).2 i (by simpa [encodedTemplateToRaw] using h1')
      (by simpa [encodedTemplateToRaw] using h2')
    simp only [encodedTemplateToRaw, List.getElem_map] at hi
    have hfi₁ : (List.finRange T₁.arities.length)[i]'(by simp [h1']) = ⟨i, h1'⟩ := by simp
    have hfi₂ : (List.finRange T₂.arities.length)[i]'(by simp [h2']) = ⟨i, h2'⟩ := by simp
    revert hi hfi₁ hfi₂
    generalize (List.finRange T₁.arities.length)[i]'(by simp [h1']) = x₁
    generalize (List.finRange T₂.arities.length)[i]'(by simp [h2']) = x₂
    rintro hi rfl rfl
    exact hi

private theorem encodedTemplateToRaw_ofValidRaw
    (raw : {r // isValidEncodedTemplateRaw r = true}) :
    encodedTemplateToRaw (encodedTemplateOfValidRaw raw) = raw.1 := by
  rcases raw with ⟨⟨⟨arities, ⟨sizeA, sizeB⟩⟩, ⟨tablesA, tablesB⟩⟩, hval⟩
  have hspec := (isValidEncodedTemplateRaw_iff _).mp hval
  have hA : tablesA.length = arities.length := hspec.2.1
  have hB : tablesB.length = arities.length := hspec.2.2.1
  dsimp only [encodedTemplateToRaw, encodedTemplateOfValidRaw]
  have har : (toPNatList arities hspec.1).map PNat.val = arities :=
    toPNatList_map_val arities hspec.1
  refine Prod.ext (Prod.ext har rfl) (Prod.ext ?_ ?_)
  · refine List.ext_getElem (by simp [toPNatList_length, hA]) ?_
    intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_finRange]
    refine List.ext_getElem (by simp) ?_
    intro j hj1 hj2
    simp only [List.getElem_map, List.getElem_pmap]
    have hi : i < arities.length := hA ▸ hi2
    have h3 := hspec.2.2.2.1 i hi ((tablesA[i]'hi2)[j]'hj2) (List.getElem_mem hj2)
    refine List.ext_getElem ?_ ?_
    · simp only [List.length_map, List.length_finRange, List.getElem_finRange, Fin.val_cast]
      rw [toPNatList_getElem_val arities hspec.1 i (by rw [toPNatList_length]; exact hi)]
      exact h3.1.symm
    · intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
  · refine List.ext_getElem (by simp [toPNatList_length, hB]) ?_
    intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_finRange]
    refine List.ext_getElem (by simp) ?_
    intro j hj1 hj2
    simp only [List.getElem_map, List.getElem_pmap]
    have hi : i < arities.length := hB ▸ hi2
    have h3 := hspec.2.2.2.2 i hi ((tablesB[i]'hi2)[j]'hj2) (List.getElem_mem hj2)
    refine List.ext_getElem ?_ ?_
    · simp only [List.length_map, List.length_finRange, List.getElem_finRange, Fin.val_cast]
      rw [toPNatList_getElem_val arities hspec.1 i (by rw [toPNatList_length]; exact hi)]
      exact h3.1.symm
    · intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]

/-- Equivalence between `EncodedTemplate` and valid raw encodings. -/
def encodedTemplateEquivValidRaw :
    EncodedTemplate ≃ {r // isValidEncodedTemplateRaw r = true} where
  toFun T := ⟨encodedTemplateToRaw T, encodedTemplateToRaw_valid T⟩
  invFun raw := encodedTemplateOfValidRaw raw
  left_inv _ := encodedTemplateToRaw_injective (encodedTemplateToRaw_ofValidRaw _)
  right_inv raw := Subtype.ext (encodedTemplateToRaw_ofValidRaw raw)

/-- `Primcodable` instance for `EncodedTemplate`. -/
instance instPrimcodableEncodedTemplate : Primcodable EncodedTemplate :=
  let _ : Primcodable {r // isValidEncodedTemplateRaw r = true} :=
    Primcodable.subtype (Primrec.eq.comp primrec_isValidEncodedTemplateRaw (Primrec.const true))
  Primcodable.ofEquiv _ encodedTemplateEquivValidRaw

/-- Constructing an `EncodedTemplate` from a primitive-recursive valid raw encoding is
primitive recursive. -/
theorem primrec_encodedTemplate_of_raw {α : Type*} [Primcodable α]
    (f : α → EncodedTemplate) (h : Primrec (fun a => encodedTemplateToRaw (f a))) :
    Primrec f := by
  let _ : Primcodable {r // isValidEncodedTemplateRaw r = true} :=
    Primcodable.subtype (Primrec.eq.comp primrec_isValidEncodedTemplateRaw (Primrec.const true))
  have hs : Primrec (fun a => encodedTemplateEquivValidRaw (f a)) :=
    Primrec.subtype_mk h
  exact ((Primrec.of_equiv_symm (e := encodedTemplateEquivValidRaw)).comp hs).of_eq
    fun a => encodedTemplateEquivValidRaw.symm_apply_apply (f a)

end Papers.arxiv_2504_04639
