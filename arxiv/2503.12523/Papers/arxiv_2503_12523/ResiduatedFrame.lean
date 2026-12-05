module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chrysafis, Hartonas, "Distribution-Free
   Modal Logics: Sahlqvist -- Van Benthem Correspondence", arXiv:2503.12523 (v1),
   https://arxiv.org/abs/2503.12523v1, DOI: https://doi.org/10.3390/logics3030010. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12523.GaloisPolarity

import Mathlib.Tactic.FinCases

/-!
# Sorted Residuated Frames, Interaction Identities, and Full Complex Algebras

This module formalizes Section 2.2.1, Section 2.2.3, and Section 2.3 of *Distribution-Free Modal
Logics: Sahlqvist -- Van Benthem
Correspondence* (`arXiv:2503.12523v1`).

## Main declarations

- `Papers.arxiv_2503_12523.SortedFrame`, `IsTable2Frame`, `IsExtendedFrame`,
  `SortedFrame.IsQuasiSerial`, `SortedFrame.IsSeparated`, `SortedFrame.IsSmooth`,
  `SortedFrame.IsMonotoneRels`: two-sorted frames, Galois dual and double
  dual relations, smoothness, and frame
  axioms (Table 2 `\label{frames axioms}`).
- `Papers.arxiv_2503_12523.SortedFrame.cBox_eq_boxMinus`,
  `SortedFrame.polarOne_diaVert_polarDual_eq_boxVert`, `SortedFrame.cWN_eq_bnegPow`,
  `SortedFrame.bnegPow_eq_cWN_polarDual`, `SortedFrame.cImp_eq_impPow`,
  `SortedFrame.fodot_subset_iff_subset_cImp`:
  interaction identities (Propositions `\label{Ra long and short}`,
  Corollary `\label{boxvert as restriction}`, Proposition `\label{ltdown and black}`, Table 3
  `\label{interaction identities}`).
- `ComplexAlgebra`: full complex algebra of a sorted frame, `CompleteLattice`, `ModalLattice`
  instance for smooth
  frames (`toModalLattice`), `ComplexAlgebra.bot_extent_eq_empty_iff`, and non-vacuity witness
  `exists_nontrivial_extendedFrame`.

## Source correspondence

- `main.tex`: Definition `\label{frame defn}`, Definition
  `\label{double dual relations}`, Table 2, Equations
  `\label{ldvert}`--`\label{ltright}`, Definition `\label{full complex algebra defn}`,
  Proposition `\label{Ra long and short}`, Proposition `\label{box as restriction}`, Corollary
  `\label{boxvert as restriction}`, Proposition `\label{ltdown and black}`, Table 3, and
  Definition `\label{extended powerset algebra defn}`.

## Formalization Notes

Table 2 omits `(F0)` (quasi-seriality of `I`), without which `∅` need
not be Galois stable or co-stable. Accordingly, `ComplexAlgebra F` has lattice bottom
`closureOne F.I ∅`, which equals `∅` (as written in Definition `\label{full complex algebra defn}`)
iff the left half of `(F0)` holds (`ComplexAlgebra.bot_extent_eq_empty_iff`). Every smooth frame
nevertheless yields a valid `ModalLattice (ComplexAlgebra F)` without `(F0)`.
-/

@[expose] public section

namespace Papers.arxiv_2503_12523

section SortedFrames

universe u

/-- A sorted residuated frame `F = (s, Z, I, R_◇, R_□, R_▽, T)` for DfML. -/
structure SortedFrame : Type (u + 1) where
  /-- Sort-`1` worlds `Z₁`. -/
  Z₁ : Type u
  /-- Sort-`∂` worlds `Z_∂`. -/
  Z₂ : Type u
  /-- Nonemptiness of sort `1`. -/
  nonempty_one : Nonempty Z₁
  /-- Nonemptiness of sort `∂`. -/
  nonempty_dual : Nonempty Z₂
  /-- Incidence relation `I ⊆ Z₁ × Z_∂`. -/
  I : Z₁ → Z₂ → Prop
  /-- Possibility relation `R^{11}_◇ ⊆ Z₁ × Z₁`. -/
  RDia : Z₁ → Z₁ → Prop
  /-- Necessity relation `R^{∂∂}_□ ⊆ Z_∂ × Z_∂`. -/
  RBox : Z₂ → Z₂ → Prop
  /-- Weak negation relation `R^{∂1}_▽ ⊆ Z_∂ × Z₁`. -/
  RNeg : Z₂ → Z₁ → Prop
  /-- Implication relation `T^{∂1∂} ⊆ Z_∂ × Z₁ × Z_∂`. -/
  TImp : Z₂ → Z₁ → Z₂ → Prop

namespace SortedFrame

attribute [instance] nonempty_one nonempty_dual

variable (F : SortedFrame.{u})

/-- Carrier type family `FrameSort → Type u` of a `SortedFrame`. -/
@[reducible, simp] def carrier : FrameSort → Type u
  | .one => F.Z₁
  | .dual => F.Z₂

/-- Galois relation `⫫` of `F` (`¬ F.I x y`). -/
abbrev galoisRel : F.Z₁ → F.Z₂ → Prop := Papers.arxiv_2503_12523.galoisRel F.I

/-- Galois dual `R'_◇ ⊆ Z_∂ × Z₁` of `RDia`. -/
def RDia' (y : F.Z₂) (z : F.Z₁) : Prop :=
  ∀ x : F.Z₁, F.RDia x z → ¬ F.I x y

/-- Double dual `R''_◇ ⊆ Z_∂ × Z_∂` of `RDia`. -/
def RDia'' (y v : F.Z₂) : Prop :=
  ∀ z : F.Z₁, F.RDia' y z → ¬ F.I z v

/-- Galois dual `R'_□ ⊆ Z₁ × Z_∂` of `RBox`. -/
def RBox' (x : F.Z₁) (v : F.Z₂) : Prop :=
  ∀ y : F.Z₂, F.RBox y v → ¬ F.I x y

/-- Double dual `R''_□ ⊆ Z₁ × Z₁` of `RBox`. -/
def RBox'' (x z : F.Z₁) : Prop :=
  ∀ v : F.Z₂, F.RBox' x v → ¬ F.I z v

/-- Galois dual `R'_▽ ⊆ Z₁ × Z₁` of `RNeg`. -/
def RNeg' (x z : F.Z₁) : Prop :=
  ∀ y : F.Z₂, F.RNeg y z → ¬ F.I x y

/-- Double dual `R''_▽ ⊆ Z₁ × Z_∂` of `RNeg`. -/
def RNeg'' (x : F.Z₁) (y : F.Z₂) : Prop :=
  ∀ z : F.Z₁, F.RNeg' x z → ¬ F.I z y

/-- Galois dual `T' ⊆ Z₁ × Z₁ × Z_∂` of `TImp`. -/
def T' (x u : F.Z₁) (y : F.Z₂) : Prop :=
  ∀ w : F.Z₂, F.TImp w u y → ¬ F.I x w

/-- Argument-permuted relation `R^{∂11}` (`v R^{∂11} z x ↔ x T' z v`). -/
def RDual11 (v : F.Z₂) (z x : F.Z₁) : Prop :=
  F.T' x z v

/-- Double dual `R^{111} ⊆ Z₁ × Z₁ × Z₁` of `TImp`. -/
def R111 (u z x : F.Z₁) : Prop :=
  ∀ v : F.Z₂, F.RDual11 v z x → ¬ F.I u v

/-- Axiom `(F0)`: `I` is quasi-serial (`∀ x, ∃ y, x I y` and `∀ y, ∃ x, x I y`). -/
def IsQuasiSerial : Prop :=
  (∀ x : F.Z₁, ∃ y : F.Z₂, F.I x y) ∧ (∀ y : F.Z₂, ∃ x : F.Z₁, F.I x y)

/-- Axiom `(F1)`: `F` is separated. -/
def IsSeparated : Prop := IsSeparatedPolarity F.I

/-- Smoothness of `RDia`: every section `{z | y R'_◇ z}` is Galois stable. -/
def SmoothRDia : Prop :=
  ∀ y : F.Z₂, IsGaloisOne F.I {z : F.Z₁ | F.RDia' y z}

/-- Smoothness of `RBox`: every section `{v | x R'_□ v}` is Galois co-stable. -/
def SmoothRBox : Prop :=
  ∀ x : F.Z₁, IsGaloisDual F.I {v : F.Z₂ | F.RBox' x v}

/-- Smoothness of `RNeg`: every section `{z | x R'_▽ z}` is Galois stable. -/
def SmoothRNeg : Prop :=
  ∀ x : F.Z₁, IsGaloisOne F.I {z : F.Z₁ | F.RNeg' x z}

/-- Smoothness of `TImp`: both input sections `{u | x T' u y}` and `{y | x T' u y}` are Galois. -/
def SmoothTImp : Prop :=
  (∀ (x : F.Z₁) (y : F.Z₂), IsGaloisOne F.I {u : F.Z₁ | F.T' x u y}) ∧
  (∀ (x u : F.Z₁), IsGaloisDual F.I {y : F.Z₂ | F.T' x u y})

/-- Axiom `(F2)`: all four frame relations `RDia`, `RBox`, `RNeg`, `TImp` are smooth. -/
def IsSmooth : Prop :=
  F.SmoothRDia ∧ F.SmoothRBox ∧ F.SmoothRNeg ∧ F.SmoothTImp

/-- Axiom `(F3)`: each frame relation is increasing in its left argument and decreasing in all
other arguments wrt `preceqOne` / `preceqDual`. -/
def IsMonotoneRels : Prop :=
  (∀ x₁ x₂ z₁ z₂, preceqOne F.I x₁ x₂ → preceqOne F.I z₂ z₁ → F.RDia x₁ z₁ → F.RDia x₂ z₂) ∧
  (∀ y₁ y₂ v₁ v₂, preceqDual F.I y₁ y₂ → preceqDual F.I v₂ v₁ → F.RBox y₁ v₁ → F.RBox y₂ v₂) ∧
  (∀ y₁ y₂ z₁ z₂, preceqDual F.I y₁ y₂ → preceqOne F.I z₂ z₁ → F.RNeg y₁ z₁ → F.RNeg y₂ z₂) ∧
  (∀ y₁ y₂ u₁ u₂ v₁ v₂, preceqDual F.I y₁ y₂ → preceqOne F.I u₂ u₁ → preceqDual F.I v₂ v₁ →
    F.TImp y₁ u₁ v₁ → F.TImp y₂ u₂ v₂)

/-- Table 2 frame axioms: separation `(F1)` and smoothness `(F2)`. -/
def IsTable2Frame : Prop := F.IsSeparated ∧ F.IsSmooth

/-- Full frame axioms `(F0)`--`(F3)`: quasi-seriality, separation, smoothness, and monotonicity. -/
def IsExtendedFrame : Prop :=
  F.IsQuasiSerial ∧ F.IsSeparated ∧ F.IsSmooth ∧ F.IsMonotoneRels

/-- View `RDia` as a generic `(1 + 1)`-ary sorted relation on `F.carrier`. -/
def rDiaSorted (w : F.carrier .one) (u : Fin 1 → F.carrier .one) : Prop :=
  F.RDia w (u 0)

/-- View `RBox` as a generic `(1 + 1)`-ary sorted relation on `F.carrier`. -/
def rBoxSorted (w : F.carrier .dual) (u : Fin 1 → F.carrier .dual) : Prop :=
  F.RBox w (u 0)

/-- View `RNeg` as a generic `(1 + 1)`-ary sorted relation on `F.carrier`. -/
def rNegSorted (w : F.carrier .dual) (u : Fin 1 → F.carrier .one) : Prop :=
  F.RNeg w (u 0)

/-- View `TImp` as a generic `(2 + 1)`-ary sorted relation on `F.carrier`. -/
def tImpSorted (w : F.carrier .dual)
    (u : ∀ k : Fin 2, F.carrier (if k = 0 then .one else .dual)) : Prop :=
  F.TImp w (u 0) (u 1)

private lemma eq_set_rDia (w : F.carrier FrameSort.one.flip)
    (u : ∀ _ : Fin 1, F.carrier .one) :
    {v : F.carrier .one | galoisDualRel (Z := F.carrier) F.I F.rDiaSorted w
        (Function.update u 0 v)} =
      {z : F.Z₁ | ∀ x : F.Z₁, F.RDia x z → ¬ F.I x w} := by
  ext v
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hv x hx ↦ hv x ?_, fun hv x hx ↦ hv x ?_⟩
  · simpa [rDiaSorted] using hx
  · simpa [rDiaSorted] using hx

private lemma eq_set_rBox (w : F.carrier FrameSort.dual.flip)
    (u : ∀ _ : Fin 1, F.carrier .dual) :
    {v : F.carrier .dual | galoisDualRel (Z := F.carrier) F.I F.rBoxSorted w
        (Function.update u 0 v)} =
      {v : F.Z₂ | ∀ y : F.Z₂, F.RBox y v → ¬ F.I w y} := by
  ext v
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hv y hy ↦ hv y ?_, fun hv y hy ↦ hv y ?_⟩
  · simpa [rBoxSorted] using hy
  · simpa [rBoxSorted] using hy

private lemma eq_set_rNeg (w : F.carrier FrameSort.dual.flip)
    (u : ∀ _ : Fin 1, F.carrier .one) :
    {v : F.carrier .one | galoisDualRel (Z := F.carrier) F.I F.rNegSorted w
        (Function.update u 0 v)} =
      {z : F.Z₁ | ∀ y : F.Z₂, F.RNeg y z → ¬ F.I w y} := by
  ext v
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hv y hy ↦ hv y ?_, fun hv y hy ↦ hv y ?_⟩
  · simpa [rNegSorted] using hy
  · simpa [rNegSorted] using hy

theorem smoothRDia_iff_isSmoothRel :
    F.SmoothRDia ↔ IsSmoothRel (Z := F.carrier) F.I F.rDiaSorted := by
  refine ⟨fun h k w u ↦ ?_, fun h w ↦ ?_⟩
  · obtain rfl : k = 0 := Fin.eq_zero k
    change IsGaloisOne F.I _
    rw [eq_set_rDia]
    exact h w
  · let w' : F.carrier FrameSort.one.flip := w
    have hk := h 0 w' (fun _ ↦ Classical.choice F.nonempty_one)
    change IsGaloisOne F.I _ at hk
    rw [eq_set_rDia] at hk
    exact hk

theorem smoothRBox_iff_isSmoothRel :
    F.SmoothRBox ↔ IsSmoothRel (Z := F.carrier) F.I F.rBoxSorted := by
  refine ⟨fun h k w u ↦ ?_, fun h w ↦ ?_⟩
  · obtain rfl : k = 0 := Fin.eq_zero k
    change IsGaloisDual F.I _
    rw [eq_set_rBox]
    exact h w
  · let w' : F.carrier FrameSort.dual.flip := w
    have hk := h 0 w' (fun _ ↦ Classical.choice F.nonempty_dual)
    change IsGaloisDual F.I _ at hk
    rw [eq_set_rBox] at hk
    exact hk

theorem smoothRNeg_iff_isSmoothRel :
    F.SmoothRNeg ↔ IsSmoothRel (Z := F.carrier) F.I F.rNegSorted := by
  refine ⟨fun h k w u ↦ ?_, fun h w ↦ ?_⟩
  · obtain rfl : k = 0 := Fin.eq_zero k
    change IsGaloisOne F.I _
    rw [eq_set_rNeg]
    exact h w
  · let w' : F.carrier FrameSort.dual.flip := w
    have hk := h 0 w' (fun _ ↦ Classical.choice F.nonempty_one)
    change IsGaloisOne F.I _ at hk
    rw [eq_set_rNeg] at hk
    exact hk

theorem smoothTImp_iff_isSmoothRel :
    F.SmoothTImp ↔ IsSmoothRel (Z := F.carrier) F.I F.tImpSorted := by
  refine ⟨fun ⟨h₁, h₂⟩ k w u ↦ ?_, fun h ↦ ⟨fun x y ↦ ?_, fun x u ↦ ?_⟩⟩
  · rcases k with ⟨k, hk⟩
    rcases k with _ | _ | k
    · have heq : {z : F.Z₁ | F.T' w z (u 1)} =
          {v : F.carrier .one | galoisDualRel (Z := F.carrier) F.I F.tImpSorted w
            (Function.update u ⟨0, hk⟩ v)} := by
        ext v; simp only [Set.mem_ofPred_eq]
        refine ⟨fun hv y hy ↦ hv y ?_, fun hv y hy ↦ hv y ?_⟩
        · simpa [tImpSorted] using hy
        · simpa [tImpSorted] using hy
      exact (congrArg (IsGaloisOne F.I) heq).mp (h₁ w (u 1))
    · have heq : {y : F.Z₂ | F.T' w (u 0) y} =
          {v : F.carrier .dual | galoisDualRel (Z := F.carrier) F.I F.tImpSorted w
            (Function.update u ⟨1, hk⟩ v)} := by
        ext v; simp only [Set.mem_ofPred_eq]
        refine ⟨fun hv y hy ↦ hv y ?_, fun hv y hy ↦ hv y ?_⟩
        · simpa [tImpSorted] using hy
        · simpa [tImpSorted] using hy
      exact (congrArg (IsGaloisDual F.I) heq).mp (h₂ w (u 0))
    · omega
  · have hk0 := h 0 x (fun | ⟨0, _⟩ => x | ⟨1, _⟩ => y)
    have heq : {v : F.carrier .one | galoisDualRel (Z := F.carrier) F.I F.tImpSorted x
          (Function.update (fun | ⟨0, _⟩ => x | ⟨1, _⟩ => y) 0 v)} =
        {z : F.Z₁ | F.T' x z y} := by
      ext v; simp only [Set.mem_ofPred_eq]
      refine ⟨fun hv z hz ↦ hv z ?_, fun hv z hz ↦ hv z ?_⟩
      · simpa [tImpSorted] using hz
      · simpa [tImpSorted] using hz
    exact (congrArg (IsGaloisOne F.I) heq).mp hk0
  · have hk1 := h 1 x (fun | ⟨0, _⟩ => u | ⟨1, _⟩ => Classical.choice F.nonempty_dual)
    have heq : {v : F.carrier .dual | galoisDualRel (Z := F.carrier) F.I F.tImpSorted x
          (Function.update (fun | ⟨0, _⟩ => u | ⟨1, _⟩ => Classical.choice F.nonempty_dual) 1 v)} =
        {z : F.Z₂ | F.T' x u z} := by
      ext v; simp only [Set.mem_ofPred_eq]
      refine ⟨fun hv z hz ↦ hv z ?_, fun hv z hz ↦ hv z ?_⟩
      · simpa [tImpSorted] using hz
      · simpa [tImpSorted] using hz
    exact (congrArg (IsGaloisDual F.I) heq).mp hk1

/-! ### Powerset and Galois Complex Operators -/

/-- Sorted diamond operator `◇| U` generated by `R^{11}_◇`. -/
def diaVert (U : Set F.Z₁) : Set F.Z₁ := {x : F.Z₁ | ∃ z : F.Z₁, F.RDia x z ∧ z ∈ U}

/-- Sorted diamond operator `◇- V` generated by `R^{∂∂}_□`. -/
def diaMinus (V : Set F.Z₂) : Set F.Z₂ := {y : F.Z₂ | ∃ v : F.Z₂, F.RBox y v ∧ v ∈ V}

/-- Sorted weak negation operator `▽ U` generated by `R^{∂1}_▽`. -/
def tdown (U : Set F.Z₁) : Set F.Z₂ := {y : F.Z₂ | ∃ x : F.Z₁, F.RNeg y x ∧ x ∈ U}

/-- Sorted binary image operator `U ▷ V` generated by `T^{∂1∂}`. -/
def tright (U : Set F.Z₁) (V : Set F.Z₂) : Set F.Z₂ :=
  {y : F.Z₂ | ∃ x : F.Z₁, ∃ v : F.Z₂, x ∈ U ∧ v ∈ V ∧ F.TImp y x v}

/-- Dual box operator `⊟ U` generated by `R''_□`. -/
def boxMinus (U : Set F.Z₁) : Set F.Z₁ := {x : F.Z₁ | ∀ z : F.Z₁, F.RBox'' x z → z ∈ U}

/-- Dual box operator `⊞ V` generated by `R''_◇`. -/
def boxVert (V : Set F.Z₂) : Set F.Z₂ := {y : F.Z₂ | ∀ v : F.Z₂, F.RDia'' y v → v ∈ V}

/-- Sorted box operator `⊠ V` generated by `R''_▽`. -/
def bnegPow (V : Set F.Z₂) : Set F.Z₁ := {x : F.Z₁ | ∀ y : F.Z₂, F.RNeg'' x y → y ∈ V}

/-- Right residual `■₁ U` of `diaVert`. -/
def bboxOne (U : Set F.Z₁) : Set F.Z₁ := {z : F.Z₁ | ∀ x : F.Z₁, F.RDia x z → x ∈ U}

/-- Right residual `■_∂ V` of `diaMinus`. -/
def bboxDual (V : Set F.Z₂) : Set F.Z₂ := {v : F.Z₂ | ∀ y : F.Z₂, F.RBox y v → y ∈ V}

/-- Binary image operator `U ⊙ V` generated by `R^{111}`. -/
def odot (U V : Set F.Z₁) : Set F.Z₁ :=
  {x : F.Z₁ | ∃ u z : F.Z₁, u ∈ U ∧ z ∈ V ∧ F.R111 x u z}

/-- Closure `U ⧆ V = (U ⊙ V)''` restricted to stable sets. -/
def fodot (U V : Set F.Z₁) : Set F.Z₁ := closureOne F.I (F.odot U V)

/-- Powerset right residual `U ⇒_T W` of `⊙`. -/
def impPow (U W : Set F.Z₁) : Set F.Z₁ :=
  {x : F.Z₁ | ∀ z u : F.Z₁, u ∈ U → F.R111 z u x → z ∈ W}

/-- Complex algebra box `■ A = (◇- A')'`. -/
def cBox (A : Set F.Z₁) : Set F.Z₁ := polarDual F.I (F.diaMinus (polarOne F.I A))

/-- Complex algebra diamond `◆ A = (◇| A)''`. -/
def cDia (A : Set F.Z₁) : Set F.Z₁ := closureOne F.I (F.diaVert A)

/-- Complex algebra weak negation `▼ A = (▽ A)'`. -/
def cWN (A : Set F.Z₁) : Set F.Z₁ := polarDual F.I (F.tdown A)

/-- Complex algebra implication `A ⇒ C = (A ▷ C')'`. -/
def cImp (A C : Set F.Z₁) : Set F.Z₁ := polarDual F.I (F.tright A (polarOne F.I C))

variable {F}

@[simp, grind =] lemma mem_diaVert_iff {U : Set F.Z₁} {x : F.Z₁} :
    x ∈ F.diaVert U ↔ ∃ z : F.Z₁, F.RDia x z ∧ z ∈ U := Iff.rfl

@[simp, grind =] lemma mem_diaMinus_iff {V : Set F.Z₂} {y : F.Z₂} :
    y ∈ F.diaMinus V ↔ ∃ v : F.Z₂, F.RBox y v ∧ v ∈ V := Iff.rfl

@[simp, grind =] lemma mem_tdown_iff {U : Set F.Z₁} {y : F.Z₂} :
    y ∈ F.tdown U ↔ ∃ x : F.Z₁, F.RNeg y x ∧ x ∈ U := Iff.rfl

@[simp, grind =] lemma mem_tright_iff {U : Set F.Z₁} {V : Set F.Z₂} {y : F.Z₂} :
    y ∈ F.tright U V ↔ ∃ x : F.Z₁, ∃ v : F.Z₂, x ∈ U ∧ v ∈ V ∧ F.TImp y x v := Iff.rfl

@[simp, grind =] lemma mem_boxMinus_iff {U : Set F.Z₁} {x : F.Z₁} :
    x ∈ F.boxMinus U ↔ ∀ z : F.Z₁, F.RBox'' x z → z ∈ U := Iff.rfl

@[simp, grind =] lemma mem_boxVert_iff {V : Set F.Z₂} {y : F.Z₂} :
    y ∈ F.boxVert V ↔ ∀ v : F.Z₂, F.RDia'' y v → v ∈ V := Iff.rfl

@[simp, grind =] lemma mem_bnegPow_iff {V : Set F.Z₂} {x : F.Z₁} :
    x ∈ F.bnegPow V ↔ ∀ y : F.Z₂, F.RNeg'' x y → y ∈ V := Iff.rfl

@[simp, grind =] lemma mem_bboxOne_iff {U : Set F.Z₁} {z : F.Z₁} :
    z ∈ F.bboxOne U ↔ ∀ x : F.Z₁, F.RDia x z → x ∈ U := Iff.rfl

@[simp, grind =] lemma mem_bboxDual_iff {V : Set F.Z₂} {v : F.Z₂} :
    v ∈ F.bboxDual V ↔ ∀ y : F.Z₂, F.RBox y v → y ∈ V := Iff.rfl

@[simp, grind =] lemma mem_odot_iff {U V : Set F.Z₁} {x : F.Z₁} :
    x ∈ F.odot U V ↔ ∃ u z : F.Z₁, u ∈ U ∧ z ∈ V ∧ F.R111 x u z := Iff.rfl

@[simp, grind =] lemma mem_impPow_iff {U W : Set F.Z₁} {x : F.Z₁} :
    x ∈ F.impPow U W ↔ ∀ z u : F.Z₁, u ∈ U → F.R111 z u x → z ∈ W := Iff.rfl

@[simp] lemma diaVert_empty : F.diaVert ∅ = ∅ := by ext; simp

@[simp] lemma diaVert_union (U₁ U₂ : Set F.Z₁) :
    F.diaVert (U₁ ∪ U₂) = F.diaVert U₁ ∪ F.diaVert U₂ := by
  ext x; simp only [mem_diaVert_iff, Set.mem_union]; exact
    ⟨by rintro ⟨z, hz, h | h⟩; exacts [.inl ⟨z, hz, h⟩, .inr ⟨z, hz, h⟩],
     by rintro (⟨z, hz, h⟩ | ⟨z, hz, h⟩); exacts [⟨z, hz, .inl h⟩, ⟨z, hz, .inr h⟩]⟩

@[simp] lemma diaMinus_empty : F.diaMinus ∅ = ∅ := by ext; simp

@[simp] lemma diaMinus_union (V₁ V₂ : Set F.Z₂) :
    F.diaMinus (V₁ ∪ V₂) = F.diaMinus V₁ ∪ F.diaMinus V₂ := by
  ext y; simp only [mem_diaMinus_iff, Set.mem_union]; exact
    ⟨by rintro ⟨v, hv, h | h⟩; exacts [.inl ⟨v, hv, h⟩, .inr ⟨v, hv, h⟩],
     by rintro (⟨v, hv, h⟩ | ⟨v, hv, h⟩); exacts [⟨v, hv, .inl h⟩, ⟨v, hv, .inr h⟩]⟩

@[simp] lemma tdown_empty : F.tdown ∅ = ∅ := by ext; simp

@[simp] lemma tdown_union (U₁ U₂ : Set F.Z₁) :
    F.tdown (U₁ ∪ U₂) = F.tdown U₁ ∪ F.tdown U₂ := by
  ext y; simp only [mem_tdown_iff, Set.mem_union]; exact
    ⟨by rintro ⟨x, hx, h | h⟩; exacts [.inl ⟨x, hx, h⟩, .inr ⟨x, hx, h⟩],
     by rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩); exacts [⟨x, hx, .inl h⟩, ⟨x, hx, .inr h⟩]⟩

@[simp] lemma tright_empty_left (V : Set F.Z₂) : F.tright ∅ V = ∅ := by ext; simp

@[simp] lemma tright_empty_right (U : Set F.Z₁) : F.tright U ∅ = ∅ := by ext; simp

@[simp] lemma tright_union_left (U₁ U₂ : Set F.Z₁) (V : Set F.Z₂) :
    F.tright (U₁ ∪ U₂) V = F.tright U₁ V ∪ F.tright U₂ V := by
  ext y; simp only [mem_tright_iff, Set.mem_union]
  constructor
  · rintro ⟨x, v, hx | hx, hv, hT⟩
    · exact .inl ⟨x, v, hx, hv, hT⟩
    · exact .inr ⟨x, v, hx, hv, hT⟩
  · rintro (⟨x, v, hx, hv, hT⟩ | ⟨x, v, hx, hv, hT⟩)
    · exact ⟨x, v, .inl hx, hv, hT⟩
    · exact ⟨x, v, .inr hx, hv, hT⟩

@[simp] lemma tright_union_right (U : Set F.Z₁) (V₁ V₂ : Set F.Z₂) :
    F.tright U (V₁ ∪ V₂) = F.tright U V₁ ∪ F.tright U V₂ := by
  ext y; simp only [mem_tright_iff, Set.mem_union]
  constructor
  · rintro ⟨x, v, hx, hv | hv, hT⟩
    · exact .inl ⟨x, v, hx, hv, hT⟩
    · exact .inr ⟨x, v, hx, hv, hT⟩
  · rintro (⟨x, v, hx, hv, hT⟩ | ⟨x, v, hx, hv, hT⟩)
    · exact ⟨x, v, hx, .inl hv, hT⟩
    · exact ⟨x, v, hx, .inr hv, hT⟩

/-! ### Interaction Identities -/

/-- Adjunction `◇| V ⊆ U ↔ V ⊆ ■₁ U`. -/
theorem diaVert_subset_iff_subset_bboxOne (V U : Set F.Z₁) :
    F.diaVert V ⊆ U ↔ V ⊆ F.bboxOne U := by
  constructor
  · intro h z hz x hxz
    exact h ⟨z, hxz, hz⟩
  · rintro h x ⟨z, hxz, hz⟩
    exact h hz x hxz

/-- Adjunction `◇- W ⊆ V ↔ W ⊆ ■_∂ V`. -/
theorem diaMinus_subset_iff_subset_bboxDual (W V : Set F.Z₂) :
    F.diaMinus W ⊆ V ↔ W ⊆ F.bboxDual V := by
  constructor
  · intro h v hv y hyv
    exact h ⟨v, hyv, hv⟩
  · rintro h y ⟨v, hyv, hv⟩
    exact h hv y hyv

/-- Table 3: `◇|(■₁ A) ⊆ A` and `A ⊆ ■₁(◇| A)`. -/
theorem diaVert_bboxOne_subset (A : Set F.Z₁) : F.diaVert (F.bboxOne A) ⊆ A :=
  (diaVert_subset_iff_subset_bboxOne _ _).mpr le_rfl

theorem subset_bboxOne_diaVert (A : Set F.Z₁) : A ⊆ F.bboxOne (F.diaVert A) :=
  (diaVert_subset_iff_subset_bboxOne _ _).mp le_rfl

/-- Table 3: `◇-(■_∂ B) ⊆ B` and `B ⊆ ■_∂(◇- B)`. -/
theorem diaMinus_bboxDual_subset (B : Set F.Z₂) : F.diaMinus (F.bboxDual B) ⊆ B :=
  (diaMinus_subset_iff_subset_bboxDual _ _).mpr le_rfl

theorem subset_bboxDual_diaMinus (B : Set F.Z₂) : B ⊆ F.bboxDual (F.diaMinus B) :=
  (diaMinus_subset_iff_subset_bboxDual _ _).mp le_rfl

/-- Residuation law `U ⊙ V ⊆ W ↔ V ⊆ U ⇒_T W`. -/
theorem odot_subset_iff_subset_impPow (U V W : Set F.Z₁) :
    F.odot U V ⊆ W ↔ V ⊆ F.impPow U W := by
  constructor
  · intro h x hx z u hu hR
    exact h ⟨u, x, hu, hx, hR⟩
  · rintro h z ⟨u, x, hu, hx, hR⟩
    exact h hx z u hu hR

/-- Table 3: `V ⊆ U ⇒_T (U ⊙ V)` and `U ⊙ (U ⇒_T V) ⊆ V`. -/
theorem subset_impPow_odot (U V : Set F.Z₁) : V ⊆ F.impPow U (F.odot U V) :=
  (odot_subset_iff_subset_impPow U V (F.odot U V)).mp le_rfl

theorem odot_impPow_subset (U V : Set F.Z₁) : F.odot U (F.impPow U V) ⊆ V :=
  (odot_subset_iff_subset_impPow U (F.impPow U V) V).mpr le_rfl

/-- Characterization of `x ∈ cImp A C` via `T'` (Remark `\label{alternative sat}`). -/
theorem mem_cImp_iff_T' (A C : Set F.Z₁) (x : F.Z₁) :
    x ∈ F.cImp A C ↔ ∀ u : F.Z₁, ∀ y : F.Z₂, u ∈ A → y ∈ polarOne F.I C → F.T' x u y := by
  simp only [cImp, mem_polarDual_iff, mem_tright_iff, T']
  constructor
  · intro h u y hu hy w hT
    exact h ⟨u, y, hu, hy, hT⟩
  · rintro h w ⟨u, y, hu, hy, hT⟩
    exact h u y hu hy w hT

/-- Proposition `Ra long and short`: under smoothness of `TImp`,
for Galois stable `C`, `A ⇒ C = A ⇒_T C`. -/
theorem cImp_eq_impPow (hT : F.SmoothTImp) (A : Set F.Z₁) {C : Set F.Z₁}
    (hC : IsGaloisOne F.I C) :
    F.cImp A C = F.impPow A C := by
  ext x
  rw [mem_cImp_iff_T' A C, mem_impPow_iff]
  constructor
  · intro h z u hu hR
    rw [← isGaloisOne_iff.mp hC, mem_closureOne_iff]
    intro y hy
    have hTxy : F.T' x u y := h u y hu (fun w hw ↦ hy w hw)
    exact hR y hTxy
  · intro h u y hu hy
    have hsec : IsGaloisDual F.I {v : F.Z₂ | F.RDual11 v u x} := by
      simpa [RDual11] using hT.2 x u
    rw [← isGaloisOne_iff.mp hC] at h
    have hsub : {z : F.Z₁ | F.R111 z u x} ⊆ closureOne F.I C := fun z hz ↦ h z u hu hz
    have hRsub : {z : F.Z₁ | F.R111 z u x} ⊆ polarDual F.I {y} :=
      hsub.trans fun z hz ↦ by
        rw [closureOne_def, mem_polarDual_iff] at hz
        exact fun w hw ↦ by cases hw; exact hz hy
    have hgalR : polarOne F.I {z : F.Z₁ | F.R111 z u x} =
        closureDual F.I {v : F.Z₂ | F.RDual11 v u x} := rfl
    have hy_mem : y ∈ polarOne F.I {z : F.Z₁ | F.R111 z u x} := fun z hz ↦ hRsub hz rfl
    rw [hgalR, isGaloisDual_iff.mp hsec] at hy_mem
    exact hy_mem

theorem fodot_subset_iff_subset_cImp (hT : F.SmoothTImp) {A F' C : Set F.Z₁}
    (hC : IsGaloisOne F.I C) :
    F.fodot A F' ⊆ C ↔ F' ⊆ F.cImp A C := by
  rw [fodot, closureOne_subset_iff hC, odot_subset_iff_subset_impPow, cImp_eq_impPow hT A hC]

theorem subset_cImp_fodot (hT : F.SmoothTImp) (A F' : Set F.Z₁) :
    F' ⊆ F.cImp A (F.fodot A F') :=
  (fodot_subset_iff_subset_cImp hT (isGaloisOne_closureOne _)).mp le_rfl

theorem fodot_cImp_subset (hT : F.SmoothTImp) (A : Set F.Z₁) {C : Set F.Z₁}
    (hC : IsGaloisOne F.I C) :
    F.fodot A (F.cImp A C) ⊆ C :=
  (fodot_subset_iff_subset_cImp hT hC).mpr le_rfl

/-- Characterization of `x ∈ cBox A` via `RBox'`. -/
theorem mem_cBox_iff_RBox' (A : Set F.Z₁) (x : F.Z₁) :
    x ∈ F.cBox A ↔ polarOne F.I A ⊆ {v : F.Z₂ | F.RBox' x v} := by
  simp only [cBox, mem_polarDual_iff, mem_diaMinus_iff, Set.subset_def, Set.mem_ofPred_eq, RBox']
  exact ⟨fun h v hv y hy hI ↦ h ⟨v, hy, hv⟩ hI, fun h y ⟨v, hy, hv⟩ hI ↦ h v hv y hy hI⟩

/-- Proposition `box as restriction`: for smooth `RBox` and Galois
stable `A`, `■ A = ⊟ A`. -/
theorem cBox_eq_boxMinus (hR : F.SmoothRBox) {A : Set F.Z₁} (hA : IsGaloisOne F.I A) :
    F.cBox A = F.boxMinus A := by
  ext x
  rw [mem_cBox_iff_RBox', mem_boxMinus_iff]
  have hdual : {z : F.Z₁ | F.RBox'' x z} = polarDual F.I {v : F.Z₂ | F.RBox' x v} := rfl
  change _ ↔ {z : F.Z₁ | F.RBox'' x z} ⊆ A
  rw [hdual]
  conv_rhs => rw [← isGaloisOne_iff.mp hA, closureOne_def]
  rw [← subset_polarOne_iff, ← closureDual_def, isGaloisDual_iff.mp (hR x)]

/-- Corollary `boxvert as restriction`: for smooth `RDia` and
Galois co-stable `B`, `(◇| B')' = ⊞ B`. -/
theorem polarOne_diaVert_polarDual_eq_boxVert (hR : F.SmoothRDia) {B : Set F.Z₂}
    (hB : IsGaloisDual F.I B) :
    polarOne F.I (F.diaVert (polarDual F.I B)) = F.boxVert B := by
  ext y
  have hc : y ∈ polarOne F.I (F.diaVert (polarDual F.I B)) ↔
      polarDual F.I B ⊆ {z : F.Z₁ | F.RDia' y z} := by
    simp only [mem_polarOne_iff, mem_diaVert_iff, Set.subset_def, Set.mem_ofPred_eq, RDia']
    exact ⟨fun h z hz x hx hI ↦ h ⟨z, hx, hz⟩ hI, fun h x ⟨z, hx, hz⟩ hI ↦ h z hz x hx hI⟩
  rw [hc, mem_boxVert_iff]
  have hdual : {v : F.Z₂ | F.RDia'' y v} = polarOne F.I {z : F.Z₁ | F.RDia' y z} := rfl
  change _ ↔ {v : F.Z₂ | F.RDia'' y v} ⊆ B
  rw [hdual]
  conv_rhs => rw [← isGaloisDual_iff.mp hB, closureDual_def]
  rw [subset_polarOne_iff, ← closureOne_def, isGaloisOne_iff.mp (hR y)]

/-- Pointwise characterization `x ∈ ▼ A ↔ ∀ z ∈ A, x R'_▽ z` (Remark `\label{alternative sat}`). -/
theorem mem_cWN_iff_RNeg' (A : Set F.Z₁) (x : F.Z₁) :
    x ∈ F.cWN A ↔ ∀ z ∈ A, F.RNeg' x z := by
  simp only [cWN, mem_polarDual_iff, mem_tdown_iff, RNeg']
  exact ⟨fun h z hz y hy hI ↦ h ⟨z, hy, hz⟩ hI, fun h y ⟨z, hy, hz⟩ hI ↦ h z hz y hy hI⟩

/-- Proposition `ltdown and black` (`\label{ltdown and black}`, first half): for smooth `RNeg` and
any `A : Set F.Z₁`, `(▽ A)' = ▼ A = ⊠ A'`. -/
theorem cWN_eq_bnegPow (hR : F.SmoothRNeg) (A : Set F.Z₁) :
    F.cWN A = F.bnegPow (polarOne F.I A) := by
  ext x
  rw [mem_cWN_iff_RNeg', mem_bnegPow_iff]
  have hdual : {y : F.Z₂ | F.RNeg'' x y} = polarOne F.I {z : F.Z₁ | F.RNeg' x z} := rfl
  change A ⊆ {z : F.Z₁ | F.RNeg' x z} ↔ {y : F.Z₂ | F.RNeg'' x y} ⊆ polarOne F.I A
  rw [hdual, subset_polarOne_iff, ← closureOne_def, isGaloisOne_iff.mp (hR x)]

/-- Proposition `ltdown and black` (`\label{ltdown and black}`, second half): for smooth `RNeg` and
Galois co-stable `B`, `⊠ B = ▼ B' = (▽ B')'`. -/
theorem bnegPow_eq_cWN_polarDual (hR : F.SmoothRNeg) {B : Set F.Z₂} (hB : IsGaloisDual F.I B) :
    F.bnegPow B = F.cWN (polarDual F.I B) := by
  have h := cWN_eq_bnegPow hR (polarDual F.I B)
  change F.cWN (polarDual F.I B) = F.bnegPow (closureDual F.I B) at h
  rw [isGaloisDual_iff.mp hB] at h
  exact h.symm

/-! ### Closure Absorption from Smoothness -/

private lemma sortedImageOp_rDiaSorted (U : Set F.Z₁) :
    sortedImageOp F.rDiaSorted (fun _ : Fin 1 ↦ U) = F.diaVert U := by
  ext x
  simp only [mem_sortedImageOp_iff, rDiaSorted, mem_diaVert_iff]
  exact ⟨fun ⟨u, hx, hu⟩ ↦ ⟨u 0, hx, hu 0⟩, fun ⟨z, hx, hz⟩ ↦ ⟨fun _ ↦ z, hx, fun _ ↦ hz⟩⟩

private lemma sortedImageOp_rBoxSorted (V : Set F.Z₂) :
    sortedImageOp F.rBoxSorted (fun _ : Fin 1 ↦ V) = F.diaMinus V := by
  ext y
  simp only [mem_sortedImageOp_iff, rBoxSorted, mem_diaMinus_iff]
  exact ⟨fun ⟨u, hy, hu⟩ ↦ ⟨u 0, hy, hu 0⟩, fun ⟨v, hy, hv⟩ ↦ ⟨fun _ ↦ v, hy, fun _ ↦ hv⟩⟩

private lemma sortedImageOp_rNegSorted (U : Set F.Z₁) :
    sortedImageOp F.rNegSorted (fun _ : Fin 1 ↦ U) = F.tdown U := by
  ext y
  simp only [mem_sortedImageOp_iff, rNegSorted, mem_tdown_iff]
  exact ⟨fun ⟨u, hy, hu⟩ ↦ ⟨u 0, hy, hu 0⟩, fun ⟨x, hy, hx⟩ ↦ ⟨fun _ ↦ x, hy, fun _ ↦ hx⟩⟩

theorem cDia_closureOne (hR : F.SmoothRDia) (U : Set F.Z₁) :
    F.cDia (closureOne F.I U) = F.cDia U := by
  have hs := (F.smoothRDia_iff_isSmoothRel).mp hR
  have h := galoisAt_sortedImageOp_update hs 0 (fun _ : Fin 1 ↦ U) U
  have h₁ : Function.update (fun _ : Fin 1 ↦ U) 0 (closureAt (Z := F.carrier) F.I .one U) =
      (fun _ : Fin 1 ↦ closureOne F.I U) := funext fun i ↦ by fin_cases i; rfl
  have h₂ : Function.update (fun _ : Fin 1 ↦ U) 0 U = (fun _ : Fin 1 ↦ U) :=
    funext fun i ↦ by fin_cases i; rfl
  rw [h₁, h₂] at h
  change closureOne F.I (sortedImageOp F.rDiaSorted (fun _ : Fin 1 ↦ closureOne F.I U)) =
    closureOne F.I (sortedImageOp F.rDiaSorted (fun _ : Fin 1 ↦ U)) at h
  rw [sortedImageOp_rDiaSorted, sortedImageOp_rDiaSorted] at h
  exact h

theorem polarDual_diaMinus_closureDual (hR : F.SmoothRBox) (V : Set F.Z₂) :
    polarDual F.I (F.diaMinus (closureDual F.I V)) = polarDual F.I (F.diaMinus V) := by
  have hs := (F.smoothRBox_iff_isSmoothRel).mp hR
  have h := galoisAt_sortedImageOp_update hs 0 (fun _ : Fin 1 ↦ V) V
  have h₁ : Function.update (fun _ : Fin 1 ↦ V) 0 (closureAt (Z := F.carrier) F.I .dual V) =
      (fun _ : Fin 1 ↦ closureDual F.I V) := funext fun i ↦ by fin_cases i; rfl
  have h₂ : Function.update (fun _ : Fin 1 ↦ V) 0 V = (fun _ : Fin 1 ↦ V) :=
    funext fun i ↦ by fin_cases i; rfl
  rw [h₁, h₂] at h
  change closureDual F.I (sortedImageOp F.rBoxSorted (fun _ : Fin 1 ↦ closureDual F.I V)) =
    closureDual F.I (sortedImageOp F.rBoxSorted (fun _ : Fin 1 ↦ V)) at h
  rw [sortedImageOp_rBoxSorted, sortedImageOp_rBoxSorted] at h
  rw [← polarDual_closureDual (F.diaMinus (closureDual F.I V)), h, polarDual_closureDual]

theorem cWN_closureOne (hR : F.SmoothRNeg) (U : Set F.Z₁) :
    F.cWN (closureOne F.I U) = F.cWN U := by
  have hs := (F.smoothRNeg_iff_isSmoothRel).mp hR
  have h := galoisAt_sortedImageOp_update hs 0 (fun _ : Fin 1 ↦ U) U
  have h₁ : Function.update (fun _ : Fin 1 ↦ U) 0 (closureAt (Z := F.carrier) F.I .one U) =
      (fun _ : Fin 1 ↦ closureOne F.I U) := funext fun i ↦ by fin_cases i; rfl
  have h₂ : Function.update (fun _ : Fin 1 ↦ U) 0 U = (fun _ : Fin 1 ↦ U) :=
    funext fun i ↦ by fin_cases i; rfl
  rw [h₁, h₂] at h
  change closureDual F.I (sortedImageOp F.rNegSorted (fun _ : Fin 1 ↦ closureOne F.I U)) =
    closureDual F.I (sortedImageOp F.rNegSorted (fun _ : Fin 1 ↦ U)) at h
  rw [sortedImageOp_rNegSorted, sortedImageOp_rNegSorted] at h
  rw [cWN, cWN, ← polarDual_closureDual (F.tdown (closureOne F.I U)), h, polarDual_closureDual]

private def impPair {F : SortedFrame.{u}} (U : Set F.Z₁) (V : Set F.Z₂) :
    ∀ k : Fin 2, Set (F.carrier (if k = 0 then .one else .dual))
  | ⟨0, _⟩ => U
  | ⟨1, _⟩ => V

private lemma sortedImageOp_tImpSorted (U : Set F.Z₁) (V : Set F.Z₂) :
    sortedImageOp F.tImpSorted (impPair U V) = F.tright U V := by
  ext y
  simp only [mem_sortedImageOp_iff, tImpSorted, mem_tright_iff]
  constructor
  · rintro ⟨u, hy, hu⟩
    exact ⟨u 0, u 1, hu 0, hu 1, hy⟩
  · rintro ⟨x, v, hx, hv, hy⟩
    refine ⟨fun k ↦ match k with | ⟨0, _⟩ => x | ⟨1, _⟩ => v, hy, fun k ↦ ?_⟩
    fin_cases k <;> assumption

theorem polarDual_tright_closureOne (hT : F.SmoothTImp) (U : Set F.Z₁) (V : Set F.Z₂) :
    polarDual F.I (F.tright (closureOne F.I U) V) = polarDual F.I (F.tright U V) := by
  have hs := (F.smoothTImp_iff_isSmoothRel).mp hT
  have h := galoisAt_sortedImageOp_update hs 0 (impPair U V) U
  have h₁ : Function.update (impPair U V) 0 (closureAt (Z := F.carrier) F.I _ U) =
      impPair (closureOne F.I U) V := funext fun k ↦ by fin_cases k <;> rfl
  have h₂ : Function.update (impPair U V) 0 U = impPair U V :=
    funext fun k ↦ by fin_cases k <;> rfl
  rw [h₁, h₂] at h
  change closureDual F.I (sortedImageOp F.tImpSorted (impPair (closureOne F.I U) V)) =
    closureDual F.I (sortedImageOp F.tImpSorted (impPair U V)) at h
  rw [sortedImageOp_tImpSorted, sortedImageOp_tImpSorted] at h
  rw [← polarDual_closureDual (F.tright (closureOne F.I U) V), h, polarDual_closureDual]

theorem polarDual_tright_closureDual (hT : F.SmoothTImp) (U : Set F.Z₁) (V : Set F.Z₂) :
    polarDual F.I (F.tright U (closureDual F.I V)) = polarDual F.I (F.tright U V) := by
  have hs := (F.smoothTImp_iff_isSmoothRel).mp hT
  have h := galoisAt_sortedImageOp_update hs 1 (impPair U V) V
  have h₁ : Function.update (impPair U V) 1 (closureAt (Z := F.carrier) F.I _ V) =
      impPair U (closureDual F.I V) := funext fun k ↦ by fin_cases k <;> rfl
  have h₂ : Function.update (impPair U V) 1 V = impPair U V :=
    funext fun k ↦ by fin_cases k <;> rfl
  rw [h₁, h₂] at h
  change closureDual F.I (sortedImageOp F.tImpSorted (impPair U (closureDual F.I V))) =
    closureDual F.I (sortedImageOp F.tImpSorted (impPair U V)) at h
  rw [sortedImageOp_tImpSorted, sortedImageOp_tImpSorted] at h
  rw [← polarDual_closureDual (F.tright U (closureDual F.I V)), h, polarDual_closureDual]

end SortedFrame

/-! ### Full Complex Algebra -/

/-- The full complex algebra `F⁺` of a sorted frame `F`, whose underlying complete lattice is the
concept lattice `G(Z₁)` of Galois stable sets. -/
@[ext] structure ComplexAlgebra (F : SortedFrame.{u}) : Type u where
  /-- Underlying formal concept in `G(Z₁)`. -/
  toConcept : GaloisOne F.I

namespace ComplexAlgebra

variable {F : SortedFrame.{u}}

/-- Underlying Galois stable extent `A ∈ G(Z₁)` of an element of `ComplexAlgebra F`. -/
def extent (a : ComplexAlgebra F) : Set F.Z₁ := a.toConcept.extent

/-- Underlying Galois co-stable intent `A' ∈ G(Z_∂)` of an element of `ComplexAlgebra F`. -/
def intent (a : ComplexAlgebra F) : Set F.Z₂ := a.toConcept.intent

theorem toConcept_injective : Function.Injective (@toConcept F) := fun a b h ↦ by
  cases a
  cases b
  cases h
  rfl

theorem extent_injective : Function.Injective (@extent F) :=
  Concept.extent_injective.comp toConcept_injective

@[simp] theorem isGaloisOne_extent (a : ComplexAlgebra F) : IsGaloisOne F.I a.extent :=
  a.toConcept.isExtent_extent

@[simp] theorem isGaloisDual_intent (a : ComplexAlgebra F) : IsGaloisDual F.I a.intent :=
  a.toConcept.isIntent_intent

@[simp] theorem polarOne_extent (a : ComplexAlgebra F) : polarOne F.I a.extent = a.intent :=
  a.toConcept.upperPolar_extent

@[simp] theorem polarDual_intent (a : ComplexAlgebra F) : polarDual F.I a.intent = a.extent :=
  a.toConcept.lowerPolar_intent

/-- Construct an element of `ComplexAlgebra F` from any Galois stable set. -/
@[simps] def ofGaloisOne {A : Set F.Z₁} (hA : IsGaloisOne F.I A) : ComplexAlgebra F :=
  ⟨Concept.ofIsExtent (galoisRel F.I) A hA⟩

@[simp] lemma extent_ofGaloisOne {A : Set F.Z₁} (hA : IsGaloisOne F.I A) :
    (ofGaloisOne hA).extent = A := rfl

instance instCompleteLattice : CompleteLattice (ComplexAlgebra F) where
  le a b := a.toConcept ≤ b.toConcept
  lt a b := a.toConcept < b.toConcept
  sup a b := ⟨a.toConcept ⊔ b.toConcept⟩
  inf a b := ⟨a.toConcept ⊓ b.toConcept⟩
  top := ⟨⊤⟩
  bot := ⟨⊥⟩
  sInf S := ⟨sInf (toConcept '' S)⟩
  sSup S := ⟨sSup (toConcept '' S)⟩
  le_refl _ := le_rfl
  le_trans _ _ _ hab hbc := hab.trans hbc
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ hab hba := toConcept_injective (le_antisymm hab hba)
  sup_le _ _ _ ha hb := sup_le ha hb
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  le_inf _ _ _ ha hb := le_inf ha hb
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_top _ := le_top
  bot_le _ := bot_le
  isLUB_sSup S := ⟨fun _ ha ↦ le_sSup (Set.mem_image_of_mem toConcept ha), fun a ha ↦ by
    change sSup (toConcept '' S) ≤ a.toConcept
    exact sSup_le <| by rintro _ ⟨b, hb, rfl⟩; exact ha hb⟩
  isGLB_sInf S := ⟨fun _ ha ↦ sInf_le (Set.mem_image_of_mem toConcept ha), fun a ha ↦ by
    change a.toConcept ≤ sInf (toConcept '' S)
    exact le_sInf <| by rintro _ ⟨b, hb, rfl⟩; exact ha hb⟩

instance instInhabited : Inhabited (ComplexAlgebra F) := ⟨⊥⟩

lemma le_iff_extent {a b : ComplexAlgebra F} : a ≤ b ↔ a.extent ⊆ b.extent :=
  (Concept.extent_subset_extent_iff (c := a.toConcept) (d := b.toConcept)).symm

@[simp] lemma extent_inf (a b : ComplexAlgebra F) : (a ⊓ b).extent = a.extent ∩ b.extent :=
  Concept.extent_inf a.toConcept b.toConcept

@[simp] lemma extent_sup (a b : ComplexAlgebra F) :
    (a ⊔ b).extent = closureOne F.I (a.extent ∪ b.extent) := by
  have h := Concept.extent_max a.toConcept b.toConcept
  change (a ⊔ b).extent = polarDual F.I (a.intent ∩ b.intent) at h
  rw [h, ← a.polarOne_extent, ← b.polarOne_extent, closureOne_union]

@[simp] lemma extent_top : (⊤ : ComplexAlgebra F).extent = Set.univ := rfl

@[simp] lemma extent_bot : (⊥ : ComplexAlgebra F).extent = closureOne F.I ∅ :=
  galoisOne_bot_extent (I := F.I)

/-- The bottom element of `ComplexAlgebra F` equals `∅` iff `I` is left-quasi-serial. -/
theorem bot_extent_eq_empty_iff :
    (⊥ : ComplexAlgebra F).extent = ∅ ↔ ∀ x : F.Z₁, ∃ y : F.Z₂, F.I x y :=
  galoisOne_bot_extent_eq_empty_iff (I := F.I)

/-- Complex necessity operator `■` on `ComplexAlgebra F`. -/
def box (a : ComplexAlgebra F) : ComplexAlgebra F :=
  ofGaloisOne (isGaloisOne_polarDual (F.diaMinus a.intent))

/-- Complex possibility operator `◆` on `ComplexAlgebra F`. -/
def dia (a : ComplexAlgebra F) : ComplexAlgebra F :=
  ofGaloisOne (isGaloisOne_closureOne (F.diaVert a.extent))

/-- Complex weak negation operator `▼` on `ComplexAlgebra F`. -/
def wn (a : ComplexAlgebra F) : ComplexAlgebra F :=
  ofGaloisOne (isGaloisOne_polarDual (F.tdown a.extent))

/-- Complex implication operator `⇒` on `ComplexAlgebra F`. -/
def imp (a c : ComplexAlgebra F) : ComplexAlgebra F :=
  ofGaloisOne (isGaloisOne_polarDual (F.tright a.extent c.intent))

@[simp] lemma extent_box (a : ComplexAlgebra F) : (box a).extent = F.cBox a.extent := by
  simp [box, SortedFrame.cBox, polarOne_extent]

@[simp] lemma extent_dia (a : ComplexAlgebra F) : (dia a).extent = F.cDia a.extent := rfl

@[simp] lemma extent_wn (a : ComplexAlgebra F) : (wn a).extent = F.cWN a.extent := rfl

@[simp] lemma extent_imp (a c : ComplexAlgebra F) :
    (imp a c).extent = F.cImp a.extent c.extent := by
  simp [imp, SortedFrame.cImp, polarOne_extent]

/-- A smooth sorted frame yields a `ModalLattice` structure on `ComplexAlgebra F`. -/
@[instance_reducible] def toModalLattice (hF : F.IsSmooth) : ModalLattice (ComplexAlgebra F) where
  box := box
  dia := dia
  wn := wn
  imp := imp
  box_top := extent_injective <| by
    simp only [extent_box, extent_top, SortedFrame.cBox, polarOne_univ_eq_closureDual_empty,
      SortedFrame.polarDual_diaMinus_closureDual hF.2.1, SortedFrame.diaMinus_empty,
      polarDual_empty]
  box_inf a b := extent_injective <| by
    simp only [extent_box, extent_inf, SortedFrame.cBox,
      polarOne_inter_of_isGaloisOne a.isGaloisOne_extent b.isGaloisOne_extent,
      SortedFrame.polarDual_diaMinus_closureDual hF.2.1, SortedFrame.diaMinus_union,
      polarDual_union]
  dia_bot := extent_injective <| by
    rw [extent_dia, extent_bot, SortedFrame.cDia_closureOne hF.1,
      SortedFrame.cDia, SortedFrame.diaVert_empty]
  dia_sup a b := extent_injective <| by
    rw [extent_dia, extent_sup, SortedFrame.cDia_closureOne hF.1]
    simp only [extent_dia, extent_sup, SortedFrame.cDia, SortedFrame.diaVert_union,
      closureOne_union_closureOne]
  wn_bot := extent_injective <| by
    rw [extent_wn, extent_bot, SortedFrame.cWN_closureOne hF.2.2.1,
      SortedFrame.cWN, SortedFrame.tdown_empty, polarDual_empty, extent_top]
  wn_sup a b := extent_injective <| by
    rw [extent_wn, extent_sup, SortedFrame.cWN_closureOne hF.2.2.1]
    simp only [extent_wn, extent_inf, SortedFrame.cWN, SortedFrame.tdown_union, polarDual_union]
  bot_imp a := extent_injective <| by
    simp only [extent_imp, extent_bot, extent_top, SortedFrame.cImp,
      SortedFrame.polarDual_tright_closureOne hF.2.2.2, SortedFrame.tright_empty_left,
      polarDual_empty]
  imp_top a := extent_injective <| by
    simp only [extent_imp, extent_top, SortedFrame.cImp, polarOne_univ_eq_closureDual_empty,
      SortedFrame.polarDual_tright_closureDual hF.2.2.2, SortedFrame.tright_empty_right,
      polarDual_empty]
  imp_sup_left a b c := extent_injective <| by
    simp only [extent_imp, extent_sup, extent_inf, SortedFrame.cImp,
      SortedFrame.polarDual_tright_closureOne hF.2.2.2, SortedFrame.tright_union_left,
      polarDual_union]
  imp_inf_right a b c := extent_injective <| by
    simp only [extent_imp, extent_inf, SortedFrame.cImp,
      polarOne_inter_of_isGaloisOne b.isGaloisOne_extent c.isGaloisOne_extent,
      SortedFrame.polarDual_tright_closureDual hF.2.2.2, SortedFrame.tright_union_right,
      polarDual_union]

end ComplexAlgebra

/-- Non-vacuity witness: there exists a finite frame with nontrivial carriers satisfying all
axioms `(F0)`--`(F3)` (`IsExtendedFrame`) and having a nontrivial complex modal lattice. -/
theorem exists_nontrivial_extendedFrame :
    ∃ (F : SortedFrame.{0}), Nontrivial F.Z₁ ∧ Nontrivial F.Z₂ ∧
      F.IsExtendedFrame ∧ Nontrivial (ComplexAlgebra F) := by
  let F : SortedFrame.{0} :=
    { Z₁ := Bool
      Z₂ := Bool
      nonempty_one := ⟨false⟩
      nonempty_dual := ⟨false⟩
      I := (· = ·)
      RDia := (· = ·)
      RBox := (· = ·)
      RNeg := (· = ·)
      TImp := fun y x v ↦ y = x ∧ x = v }
  have hF0 : F.IsQuasiSerial := ⟨fun x ↦ ⟨x, rfl⟩, fun y ↦ ⟨y, rfl⟩⟩
  have hpreOne : ∀ {x z : Bool}, preceqOne F.I x z → x = z := fun {x z} h ↦
    (preceqOne_iff_forall.mp h) z rfl
  have hpreDual : ∀ {y w : Bool}, preceqDual F.I y w → y = w := fun {y w} h ↦
    ((preceqDual_iff_forall.mp h) w rfl).symm
  have hF1 : F.IsSeparated := ⟨fun _ _ h _ ↦ hpreOne h, fun _ _ h _ ↦ hpreDual h⟩
  have hclOne : ∀ U : Set Bool, IsGaloisOne F.I U := fun U ↦ isGaloisOne_iff.mpr <| by
    refine Set.Subset.antisymm (fun x hx ↦ ?_) (subset_closureOne U)
    by_contra hxU
    exact (mem_closureOne_iff.mp hx x fun u hu hux ↦ hxU (hux ▸ hu)) rfl
  have hclDual : ∀ V : Set Bool, IsGaloisDual F.I V := fun V ↦ isGaloisDual_iff.mpr <| by
    refine Set.Subset.antisymm (fun y hy ↦ ?_) (subset_closureDual V)
    by_contra hyV
    exact (mem_closureDual_iff.mp hy y fun v hv hvy ↦ hyV (hvy ▸ hv)) rfl
  have hF2 : F.IsSmooth :=
    ⟨fun _ ↦ hclOne _, fun _ ↦ hclDual _, fun _ ↦ hclOne _,
      ⟨fun _ _ ↦ hclOne _, fun _ _ ↦ hclDual _⟩⟩
  have hF3 : F.IsMonotoneRels := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x₁ x₂ z₁ z₂ hx hz h
      cases hpreOne hx; cases hpreOne hz; exact h
    · intro y₁ y₂ v₁ v₂ hy hv h
      cases hpreDual hy; cases hpreDual hv; exact h
    · intro y₁ y₂ z₁ z₂ hy hz h
      cases hpreDual hy; cases hpreOne hz; exact h
    · intro y₁ y₂ u₁ u₂ v₁ v₂ hy hu hv h
      cases hpreDual hy; cases hpreOne hu; cases hpreDual hv; exact h
  refine ⟨F, inferInstance, inferInstance, ⟨hF0, hF1, hF2, hF3⟩, ⟨⊥, ⊤, fun h ↦ ?_⟩⟩
  have hbot : (⊥ : ComplexAlgebra F).extent = ∅ := ComplexAlgebra.bot_extent_eq_empty_iff.mpr hF0.1
  have hmem : true ∈ (⊤ : ComplexAlgebra F).extent := by
    rw [ComplexAlgebra.extent_top]
    trivial
  rw [← h, hbot] at hmem
  exact hmem

end SortedFrames

end Papers.arxiv_2503_12523
