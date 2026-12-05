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

public import Papers.arxiv_2512_02617.RepresentativeSets
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Leader Formulas and Identifying Colourings

This module formalizes Section 3.2 (`lem:leaderFormula`, `main.tex:474-521`) of `arXiv:2512.02617`,
together with the `MSO` axiomatization `isLaminarFormula` of laminar set systems
(`main.tex:266-272`).

## Main definitions

- `isLaminarFormula`: `MSO`-sentence defining laminar set systems (`main.tex:266-272`).
- `setColorVocab`: `{SET}` augmented with 32 unary colour predicates `A^1..A^{16}, B^1..B^{16}`.
- `repSetFormula`, `repSetStarFormula`: `MSO` formulas `REP_{A^k}(R, X)` and `REP*_{A^k}(R, X)`.
- `leaderFormula`: binary `MSO` predicates `leader_i(r, X)` (`i ∈ Fin 17`, `main.tex:489, 518`).
- `IsIdentifyingColouring`: 32-colouring `(A^1, ..., A^{16}, B^1, ..., B^{16})` for a thin
  partition (`main.tex:475-476`).

## Main results

- `models_isLaminarFormula_iff`, `models_isLaminarFormula_of_laminar`: exact semantics of
  `isLaminarFormula`.
- `exists_identifyingColouring`: every laminar set system admits an identifying 32-colouring.
- `lem_leaderFormula` (`\label{lem:leaderFormula}`, `main.tex:483-521`).
- `realize_leaderFormula_zero`, `leaderFormula_mem_set`: unconditional properties of
  `leaderFormula` for arbitrary 32-colourings.
-/

public section

namespace Papers.arxiv_2512_02617

universe u

/-! ### Auxiliary Set-System MSO Formulas over `{SET}` -/

/-- Formula expressing `SET(X)` for set variable `X`. -/
def setMemFormula {m n : ℕ} (X : Fin n) : MSOFormula setVocab m n :=
  .setPred .set ![X]

/-- Formula expressing that `X` is a leaf (singleton in `ℱ`, `main.tex:480`). -/
def leafSetFormula : MSOFormula setVocab 0 1 :=
  .and (setMemFormula 0) (.isSingleton 0)

/-- Formula expressing that `X` is the root (`U ∈ ℱ`, `main.tex:480`). -/
def rootSetFormula : MSOFormula setVocab 0 1 :=
  .and (setMemFormula 0) (.univSet 0)

/-- Formula expressing `desc(X, Y)`: `X, Y ∈ ℱ` and `X ⊆ Y` (`main.tex:481`). -/
def descSetFormula : MSOFormula setVocab 0 2 :=
  .and (.and (setMemFormula 0) (setMemFormula 1)) (.subset 0 1)

/-- Formula expressing `anc(X, Y)`: `X, Y ∈ ℱ` and `Y ⊆ X` (`main.tex:481`). -/
def ancSetFormula : MSOFormula setVocab 0 2 :=
  descSetFormula.rename Fin.elim0 ![1, 0]

/-- Formula expressing `child(X, Y)`: `X` is a child of `Y` in the laminar tree (`main.tex:481`). -/
def childSetFormula : MSOFormula setVocab 0 2 :=
  .and (.and descSetFormula (.not (.eqSet 0 1)))
    (.allSet (.imp
      (.and (descSetFormula.rename Fin.elim0 ![0, 2]) (descSetFormula.rename Fin.elim0 ![2, 1]))
      (.or (.eqSet 2 0) (.eqSet 2 1))))

/-- Formula expressing `parent(X, Y)`: `X` is the parent of `Y` (`main.tex:481`). -/
def parentSetFormula : MSOFormula setVocab 0 2 :=
  childSetFormula.rename Fin.elim0 ![1, 0]

/-- `MSO`-sentence defining laminar set systems (`main.tex:266-272`). -/
def isLaminarFormula : MSOSentence setVocab :=
  .and (.and
    (.and
      (.exSet (.and (.univSet 0) (setMemFormula 0)))
      (.allSet (.imp (setMemFormula 0) (.nonemptySet 0))))
    (.all (.exSet (.and (.isSingletonOf 0 0) (setMemFormula 0)))))
    (.allSet (.allSet (.imp (.and (setMemFormula 0) (setMemFormula 1))
      (.or (.disjointSet 0 1) (.or (.subset 0 1) (.subset 1 0))))))

/-- Exact semantics of `setMemFormula X`. -/
theorem realize_setMem {A : ExtStructure.{u} setVocab} {m n : ℕ} (X : Fin n)
    (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    (setMemFormula X).Realize A v V ↔ A.setPredMap .set ![V X] := by
  change A.setPredMap .set (V ∘ ![X]) ↔ A.setPredMap .set ![V X]
  have h : V ∘ ![X] = ![V X] := by funext i; fin_cases i; rfl
  rw [h]

private theorem realize_vec_iff {L : ExtVocab} {A : ExtStructure.{u} L} {m n : ℕ}
    {φ : MSOFormula L m n} {v₁ v₂ : Fin m → A.Univ} {V₁ V₂ : Fin n → Set A.Univ}
    (hv : v₁ = v₂) (hV : V₁ = V₂) :
    φ.Realize A v₁ V₁ ↔ φ.Realize A v₂ V₂ := by
  subst hv hV; rfl

private theorem coe_leafEmb {U : Type u} [Fintype U] [DecidableEq U]
    (L : LaminarSystem U) (u : U) : ((L.leafEmb u).1 : Set U) = {u} :=
  Finset.coe_singleton u

private theorem snoc_elim0_zero {α : Type*} (x : α) :
    Fin.snoc (α := fun _ ↦ α) Fin.elim0 x 0 = x :=
  Fin.snoc_last (α := fun _ ↦ α) x Fin.elim0

private theorem snoc2_zero {α : Type*} (x y : α) :
    Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) Fin.elim0 x) y 0 = x := by
  change Fin.snoc (α := fun _ ↦ α)
    (Fin.snoc (α := fun _ ↦ α) Fin.elim0 x) y (0 : Fin 1).castSucc = x
  rw [Fin.snoc_castSucc (α := fun _ ↦ α)]
  exact snoc_elim0_zero x

private theorem snoc2_one {α : Type*} (x y : α) :
    Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) Fin.elim0 x) y 1 = y :=
  Fin.snoc_last (α := fun _ ↦ α) y (Fin.snoc (α := fun _ ↦ α) Fin.elim0 x)

/-- Semantic characterization of `isLaminarFormula`: a finite `{SET}`-structure satisfies
`isLaminarFormula` iff it comes from a `LaminarSystem A.Univ`. -/
theorem models_isLaminarFormula_iff (A : ExtStructure.{u} setVocab) :
    isLaminarFormula.Models A ↔
      ∃ (_ : DecidableEq A.Univ) (L : LaminarSystem A.Univ),
        ∀ X : Set A.Univ, A.setPredMap .set ![X] ↔ ∃ F ∈ L.family, (F : Set A.Univ) = X := by
  classical
  simp only [MSOFormula.models_iff_realize, isLaminarFormula, MSOFormula.realize_and,
    MSOFormula.realize_exSet, MSOFormula.realize_allSet, MSOFormula.realize_all,
    MSOFormula.realize_imp, MSOFormula.realize_or, MSOFormula.realize_univSet,
    MSOFormula.realize_nonemptySet, MSOFormula.realize_isSingletonOf,
    MSOFormula.realize_disjointSet, MSOFormula.realize_subset, realize_setMem,
    snoc_elim0_zero, snoc2_zero, snoc2_one]
  constructor
  · rintro ⟨⟨⟨⟨U0, hU0, hU0mem⟩, hne⟩, hsing⟩, hlam⟩
    let ℱ : Finset (Finset A.Univ) :=
      Finset.univ.filter fun F : Finset A.Univ ↦ A.setPredMap .set ![(F : Set A.Univ)]
    have hmem : ∀ F : Finset A.Univ, F ∈ ℱ ↔ A.setPredMap .set ![(F : Set A.Univ)] := by
      intro F; simp [ℱ]
    have hUuniv : A.setPredMap .set ![(Set.univ : Set A.Univ)] := by
      rwa [← hU0]
    let L : LaminarSystem A.Univ :=
      { family := ℱ
        univ_mem := by
          rw [hmem]
          simpa using hUuniv
        nonempty_of_mem := fun F hF ↦ Finset.coe_nonempty.1 (hne (F : Set A.Univ) ((hmem F).1 hF))
        singleton_mem := fun u ↦ by
          rw [hmem]
          obtain ⟨S, hSu, hSmem⟩ := hsing u
          simpa [hSu] using hSmem
        laminar := fun F₁ hF₁ F₂ hF₂ ↦ by
          have hres := hlam (F₁ : Set A.Univ) (F₂ : Set A.Univ) ⟨(hmem F₁).1 hF₁, (hmem F₂).1 hF₂⟩
          rw [Finset.nestedOrDisjoint_def]
          rcases hres with hdisj | hsub | hsup
          · exact Or.inr (Or.inr (Finset.disjoint_coe.1 hdisj))
          · exact Or.inl (Finset.coe_subset.1 hsub)
          · exact Or.inr (Or.inl (Finset.coe_subset.1 hsup)) }
    refine ⟨inferInstance, L, fun X ↦ ?_⟩
    constructor
    · intro hX
      refine ⟨X.toFinset, (hmem X.toFinset).2 ?_, Set.coe_toFinset X⟩
      simpa [Set.coe_toFinset] using hX
    · rintro ⟨F, hF, rfl⟩
      exact (hmem F).1 hF
  · rintro ⟨_, L, hL⟩
    refine ⟨⟨⟨⟨Set.univ, rfl, (hL Set.univ).2 ⟨Finset.univ, L.univ_mem, Finset.coe_univ⟩⟩,
      fun X hX ↦ ?_⟩, fun u ↦ ?_⟩, fun X₁ X₂ ⟨h1, h2⟩ ↦ ?_⟩
    · rcases (hL X).1 hX with ⟨F, hF, rfl⟩
      exact Finset.coe_nonempty.2 (L.nonempty_of_mem F hF)
    · exact ⟨{u}, rfl, (hL {u}).2 ⟨{u}, L.singleton_mem u, Finset.coe_singleton u⟩⟩
    · rcases (hL X₁).1 h1 with ⟨F₁, hF₁, rfl⟩
      rcases (hL X₂).1 h2 with ⟨F₂, hF₂, rfl⟩
      rcases Finset.nestedOrDisjoint_def.1 (L.laminar F₁ hF₁ F₂ hF₂) with hsub | hsup | hdisj
      · exact Or.inr (Or.inl (Finset.coe_subset.2 hsub))
      · exact Or.inr (Or.inr (Finset.coe_subset.2 hsup))
      · exact Or.inl (Finset.disjoint_coe.2 hdisj)

theorem models_isLaminarFormula_of_laminar {U : Type u} [Fintype U] [DecidableEq U]
    (L : LaminarSystem U) :
    isLaminarFormula.Models L.toExtStructure := by
  refine (models_isLaminarFormula_iff L.toExtStructure).2 ⟨‹DecidableEq U›, ?_⟩
  change ∃ L' : LaminarSystem U,
    ∀ X : Set U, (∃ F ∈ L.family, (F : Set U) = X) ↔ ∃ F ∈ L'.family, (F : Set U) = X
  exact ⟨L, fun _ ↦ Iff.rfl⟩

/-! ### Exact Semantics of Auxiliary `{SET}` Formulas on a Laminar System -/

private theorem setPredMap_laminar {U : Type u} [Fintype U] [DecidableEq U]
    (L : LaminarSystem U) (X : Set U) :
    L.toExtStructure.setPredMap .set ![X] ↔ ∃ F : L.Node, (F.1 : Set U) = X :=
  ⟨fun ⟨F, hF, h⟩ ↦ ⟨⟨F, hF⟩, h⟩, fun ⟨F, h⟩ ↦ ⟨F.1, F.2, h⟩⟩

private theorem realize_leafSet_laminar {U : Type u} [Fintype U] [DecidableEq U]
    (L : LaminarSystem U) (X : Set U) :
    leafSetFormula.Realize L.toExtStructure Fin.elim0 ![X] ↔
      ∃ F : L.Node, (F.1 : Set U) = X ∧ L.laminarTree.IsLeaf F := by
  simp only [leafSetFormula, MSOFormula.realize_and, MSOFormula.realize_isSingleton,
    realize_setMem]
  change (L.toExtStructure.setPredMap .set ![X] ∧ ∃ a : U, X = {a}) ↔ _
  rw [setPredMap_laminar]
  constructor
  · rintro ⟨⟨F, rfl⟩, u, hu⟩
    refine ⟨F, rfl, (L.isLeaf_laminarTree_iff F).2 ⟨u, ?_⟩⟩
    exact Subtype.ext (Finset.coe_injective (hu.trans (coe_leafEmb L u).symm))
  · rintro ⟨F, rfl, hleaf⟩
    refine ⟨⟨F, rfl⟩, ?_⟩
    rcases (L.isLeaf_laminarTree_iff F).1 hleaf with ⟨u, rfl⟩
    exact ⟨u, coe_leafEmb L u⟩

private theorem realize_descSet_laminar {U : Type u} [Fintype U] [DecidableEq U]
    (L : LaminarSystem U) (X Y : Set U) :
    descSetFormula.Realize L.toExtStructure Fin.elim0 ![X, Y] ↔
      ∃ F G : L.Node, (F.1 : Set U) = X ∧ (G.1 : Set U) = Y ∧ L.laminarTree.desc F G := by
  simp only [descSetFormula, MSOFormula.realize_and, MSOFormula.realize_subset, realize_setMem]
  change ((L.toExtStructure.setPredMap .set ![X] ∧ L.toExtStructure.setPredMap .set ![Y]) ∧
      X ⊆ Y) ↔ _
  rw [setPredMap_laminar, setPredMap_laminar]
  constructor
  · rintro ⟨⟨⟨F, rfl⟩, ⟨G, rfl⟩⟩, hsub⟩
    exact ⟨F, G, rfl, rfl, Finset.coe_subset.1 hsub⟩
  · rintro ⟨F, G, rfl, rfl, hdesc⟩
    exact ⟨⟨⟨F, rfl⟩, ⟨G, rfl⟩⟩, Finset.coe_subset.2 hdesc⟩

private theorem realize_childSet_laminar {U : Type u} [Fintype U] [DecidableEq U]
    (L : LaminarSystem U) (X Y : Set U) :
    childSetFormula.Realize L.toExtStructure Fin.elim0 ![X, Y] ↔
      ∃ F G : L.Node, (F.1 : Set U) = X ∧ (G.1 : Set U) = Y ∧ L.laminarTree.IsChild F G := by
  simp only [childSetFormula, MSOFormula.realize_and, MSOFormula.realize_not,
    MSOFormula.realize_eqSet, MSOFormula.realize_allSet, MSOFormula.realize_imp,
    MSOFormula.realize_rename, MSOFormula.realize_or]
  change ((descSetFormula.Realize L.toExtStructure Fin.elim0 ![X, Y] ∧ ¬X = Y) ∧
      ∀ Z : Set U,
        descSetFormula.Realize L.toExtStructure Fin.elim0 (Fin.snoc ![X, Y] Z ∘ ![0, 2]) ∧
        descSetFormula.Realize L.toExtStructure Fin.elim0 (Fin.snoc ![X, Y] Z ∘ ![2, 1]) →
        Z = X ∨ Z = Y) ↔ _
  rw [realize_descSet_laminar]
  constructor
  · rintro ⟨⟨⟨F, G, rfl, rfl, hdesc⟩, hne⟩, hbetw⟩
    refine ⟨F, G, rfl, rfl, L.laminarTree.isChild_iff.2 ⟨?_, hdesc, ?_⟩⟩
    · intro hFG; exact hne (congrArg (fun N : L.Node ↦ (N.1 : Set U)) hFG)
    · intro H hFH hHG
      have h1 : descSetFormula.Realize L.toExtStructure Fin.elim0
          (Fin.snoc ![(F.1 : Set U), (G.1 : Set U)] (H.1 : Set U) ∘ ![0, 2]) :=
        (realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).2
          ((realize_descSet_laminar L _ _).2 ⟨F, H, rfl, rfl, hFH⟩)
      have h2 : descSetFormula.Realize L.toExtStructure Fin.elim0
          (Fin.snoc ![(F.1 : Set U), (G.1 : Set U)] (H.1 : Set U) ∘ ![2, 1]) :=
        (realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).2
          ((realize_descSet_laminar L _ _).2 ⟨H, G, rfl, rfl, hHG⟩)
      rcases hbetw (H.1 : Set U) ⟨h1, h2⟩ with hHF | hHG'
      · exact Or.inl (Subtype.ext (Finset.coe_injective hHF))
      · exact Or.inr (Subtype.ext (Finset.coe_injective hHG'))
  · rintro ⟨F, G, rfl, rfl, hchild⟩
    refine ⟨⟨⟨F, G, rfl, rfl, hchild.desc⟩, fun heq ↦ hchild.ne (Subtype.ext
      (Finset.coe_injective heq))⟩, ?_⟩
    intro Z ⟨hFZ, hZG⟩
    have hFZ' := (realize_descSet_laminar L (F.1 : Set U) Z).1
      ((realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).1 hFZ)
    have hZG' := (realize_descSet_laminar L Z (G.1 : Set U)).1
      ((realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).1 hZG)
    rcases hFZ' with ⟨F', H, hF', hH, hFH⟩
    rcases hZG' with ⟨H', G', hH', hG', hHG⟩
    have hF'eq : F' = F := Subtype.ext (Finset.coe_injective hF')
    have hG'eq : G' = G := Subtype.ext (Finset.coe_injective hG')
    have hH'eq : H' = H := Subtype.ext (Finset.coe_injective (hH'.trans hH.symm))
    subst hF'eq hG'eq hH'eq
    rcases hchild.between hFH hHG with rfl | rfl
    · exact Or.inl hH.symm
    · exact Or.inr hH.symm

/-! ### Branching, `repSet`, `repSet*`, and `leader_i` Formulas (`main.tex:483-521`) -/

/-- Formula expressing that `Y` meets set `R`: `∃ y, y ∈ Y ∧ y ∈ R`. -/
def meetsSetFormula {m n : ℕ} (Y R : Fin n) : MSOFormula setVocab m n :=
  .ex (.and (.mem (Fin.last m) Y) (.mem (Fin.last m) R))

/-- Formula expressing `fully_R(X)` (`X` is an inner node of `T` fully-branched by `R`,
with free set variables `0 := R`, `1 := X`; `main.tex:494`). -/
def fullyBySetFormula : MSOFormula setVocab 0 2 :=
  .and (.and (setMemFormula 1) (.not (leafSetFormula.rename Fin.elim0 ![1])))
    (.allSet (.imp (childSetFormula.rename Fin.elim0 ![2, 1]) (meetsSetFormula 2 0)))

/-- Formula expressing `single_R(X)` (`X` is an inner node of `T` single-branched by `R`,
with free set variables `0 := R`, `1 := X`; `main.tex:495-496`). -/
def singleBySetFormula : MSOFormula setVocab 0 2 :=
  .and (.and (setMemFormula 1) (.not (leafSetFormula.rename Fin.elim0 ![1])))
    (.exSet (.and (.and (childSetFormula.rename Fin.elim0 ![2, 1]) (meetsSetFormula 2 0))
      (.allSet (.imp (.and (childSetFormula.rename Fin.elim0 ![3, 1]) (meetsSetFormula 3 0))
        (.eqSet 3 2)))))

/-- Formula expressing `missed_R(X)` (`X` is an inner node of `T` missed by `R`,
with free set variables `0 := R`, `1 := X`; `main.tex:497`). -/
def missedBySetFormula : MSOFormula setVocab 0 2 :=
  .and (.and (setMemFormula 1) (.not (leafSetFormula.rename Fin.elim0 ![1]))) (.disjointSet 1 0)

/-- Formula expressing `leaf_R(X)` (`X` is a leaf of `T` contained in `R`,
with free set variables `0 := R`, `1 := X`; `main.tex:480`). -/
def leafInSetFormula : MSOFormula setVocab 0 2 :=
  .and (leafSetFormula.rename Fin.elim0 ![1]) (.subset 1 0)

/-- Formula expressing that `X` is the tip of `R` (free set variables `0 := R`, `1 := X`;
condition `(ii)` of `lem:uniqueRepSets`, `main.tex:503`). -/
def isTipFormula : MSOFormula setVocab 0 2 :=
  .and (.and (setMemFormula 1) (.nonemptySet 0))
    (.exSet (.and (.and (childSetFormula.rename Fin.elim0 ![2, 1]) (.subset 0 2))
      (.allSet (.imp (.and (descSetFormula.rename Fin.elim0 ![3, 2]) (.subset 0 3))
        (.eqSet 3 2)))))

/-- Formula implementing conditions `(ii)`–`(iv)` of `lem:uniqueRepSets` over `{SET}`
(free set variables `0 := R`, `1 := X`; `main.tex:501-508`). -/
def repCond24Formula : MSOFormula setVocab 0 2 :=
  .and (.and isTipFormula
    (.allSet (.imp
      (.and (descSetFormula.rename Fin.elim0 ![2, 1]) (fullyBySetFormula.rename Fin.elim0 ![0, 2]))
      (.allSet (.imp (childSetFormula.rename Fin.elim0 ![3, 2])
        (.or (leafInSetFormula.rename Fin.elim0 ![0, 3])
          (singleBySetFormula.rename Fin.elim0 ![0, 3])))))))
    (.allSet (.imp
      (.and (descSetFormula.rename Fin.elim0 ![2, 1]) (singleBySetFormula.rename Fin.elim0 ![0, 2]))
      (.exSet (.and
        (.and (childSetFormula.rename Fin.elim0 ![3, 2])
          (.or (leafInSetFormula.rename Fin.elim0 ![0, 3])
            (fullyBySetFormula.rename Fin.elim0 ![0, 3])))
        (.allSet (.imp (.and (childSetFormula.rename Fin.elim0 ![4, 2]) (.not (.eqSet 4 3)))
          (.or (missedBySetFormula.rename Fin.elim0 ![0, 4])
            (.and (leafSetFormula.rename Fin.elim0 ![4])
              (.not (leafInSetFormula.rename Fin.elim0 ![0, 4]))))))))))

/-- Vocabulary `setVocab.addColors 32`: colours `0..15` are `A^1..A^{16}`, colours `16..31` are
`B^1..B^{16}` (`main.tex:475`). -/
abbrev setColorVocab : ExtVocab := setVocab.addColors 32

/-- Lift a `{SET}`-formula into `setColorVocab`. -/
def liftToSetColor {m n : ℕ} (φ : MSOFormula setVocab m n) : MSOFormula setColorVocab m n :=
  φ.mapVocab (VocabHom.toAddColors setVocab 32)

/-- Exact semantics of `liftToSetColor`: adding 32 colours preserves `{SET}`-formulas. -/
theorem realize_liftToSetColor (A : ExtStructure.{u} setVocab) (cs : Fin 32 → Set A.Univ)
    {m n : ℕ} (φ : MSOFormula setVocab m n) (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    (liftToSetColor φ).Realize (A.withColors cs) v V ↔ φ.Realize A v V :=
  realize_mapVocab_toAddColors A cs φ v V

/-- `REP_{A^k}(R, X)` over `setColorVocab` (free set variables `0 := R`, `1 := X`;
conditions `(i)`–`(iv)` of `lem:uniqueRepSets`, `main.tex:501-508`). -/
def repSetFormula (k : Fin 16) : MSOFormula setColorVocab 0 2 :=
  .and
    (.all (.imp (.mem 0 0) (.rel (.col ⟨k.1, by omega⟩) ![0])))
    (liftToSetColor repCond24Formula)

/-- `REP*_{A^k}(R, X)` over `setColorVocab` (free set variables `0 := R`, `1 := X`;
conditions `(i)`–`(v)` of `lem:uniqueRepSets`, `main.tex:511-512`). -/
def repSetStarFormula (k : Fin 16) : MSOFormula setColorVocab 0 2 :=
  .and (repSetFormula k)
    (.not (.exSet (.exSet
      (.and (.and (.subset 0 2) (.not (.eqSet 0 2)))
        ((repSetFormula k).rename Fin.elim0 ![2, 3])))))

/-- Binary predicate `leader_i(r, X)` over `setColorVocab` for `i : Fin 17`
(`0` for leaves, `k + 1` for thin part `k : Fin 16`; free element var `0 := r`,
free set var `0 := X`; `main.tex:489, 518`). -/
def leaderFormula (i : Fin 17) : MSOFormula setColorVocab 1 1 :=
  if h : i.1 = 0 then
    .and ((liftToSetColor leafSetFormula).rename Fin.elim0 _root_.id) (.mem 0 0)
  else
    let k : Fin 16 := ⟨i.1 - 1, by omega⟩
    .and (.rel (.col ⟨16 + k.1, by omega⟩) ![0])
      (.exSet (.and (.mem 0 1) ((repSetStarFormula k).rename Fin.elim0 ![1, 0])))

/-! ### Exact Semantics of `repCond24Formula`, `repSetFormula`, `repSetStarFormula` -/

private theorem realize_fullyBySet_laminar {U : Type u} [Fintype U] [DecidableEq U]
    (L : LaminarSystem U) (R X : Set U) :
    fullyBySetFormula.Realize L.toExtStructure Fin.elim0 ![R, X] ↔
      ∃ F : L.Node, (F.1 : Set U) = X ∧ L.laminarTree.IsFullyBranched (L.leafEmb '' R) F := by
  simp only [fullyBySetFormula, meetsSetFormula, MSOFormula.realize_and, MSOFormula.realize_not,
    MSOFormula.realize_rename, MSOFormula.realize_allSet, MSOFormula.realize_imp,
    MSOFormula.realize_ex, MSOFormula.realize_mem, realize_setMem]
  change ((L.toExtStructure.setPredMap .set ![X] ∧
      ¬leafSetFormula.Realize L.toExtStructure Fin.elim0 (![R, X] ∘ ![1])) ∧
      ∀ Y : Set U,
        childSetFormula.Realize L.toExtStructure Fin.elim0 (Fin.snoc ![R, X] Y ∘ ![2, 1]) →
        ∃ u : U, u ∈ Y ∧ u ∈ R) ↔ _
  rw [setPredMap_laminar]
  have hleaf : leafSetFormula.Realize L.toExtStructure Fin.elim0 (![R, X] ∘ ![1]) ↔
      ∃ F : L.Node, (F.1 : Set U) = X ∧ L.laminarTree.IsLeaf F :=
    (realize_vec_iff rfl (by funext i; fin_cases i; rfl)).trans (realize_leafSet_laminar L X)
  rw [hleaf]
  constructor
  · rintro ⟨⟨⟨F, rfl⟩, hnleaf⟩, hall⟩
    have hFinner : L.laminarTree.IsInner F :=
      L.laminarTree.isInner_iff.2 fun hl ↦ hnleaf ⟨F, rfl, hl⟩
    refine ⟨F, rfl, L.laminarTree.isFullyBranched_iff.2 ⟨hFinner, fun G hGF ↦ ?_⟩⟩
    have hc : childSetFormula.Realize L.toExtStructure Fin.elim0
        (Fin.snoc ![R, (F.1 : Set U)] (G.1 : Set U) ∘ ![2, 1]) :=
      (realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).2
        ((realize_childSet_laminar L _ _).2 ⟨G, F, rfl, rfl, hGF⟩)
    obtain ⟨u, huG, huR⟩ := hall (G.1 : Set U) hc
    exact ⟨L.leafEmb u, ⟨u, huR, rfl⟩, (L.desc_leafEmb_iff u G).2 huG⟩
  · rintro ⟨F, rfl, hfull⟩
    rcases (L.laminarTree.isFullyBranched_iff).1 hfull with ⟨hFinner, hFcov⟩
    refine ⟨⟨⟨F, rfl⟩, ?_⟩, ?_⟩
    · rintro ⟨F', hF'eq, hF'leaf⟩
      have hEq : F' = F := Subtype.ext (Finset.coe_injective hF'eq)
      exact hFinner.not_isLeaf (hEq ▸ hF'leaf)
    · intro Y hY
      have hY' := (realize_childSet_laminar L Y (F.1 : Set U)).1
        ((realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).1 hY)
      rcases hY' with ⟨G, F', rfl, hF'eq, hGF'⟩
      have hEq : F' = F := Subtype.ext (Finset.coe_injective hF'eq)
      subst hEq
      obtain ⟨b, ⟨u, huR, rfl⟩, hubG⟩ := hFcov G hGF'
      exact ⟨u, (L.desc_leafEmb_iff u G).1 hubG, huR⟩

private theorem realize_singleBySet_laminar {U : Type u} [Fintype U] [DecidableEq U]
    (L : LaminarSystem U) (R X : Set U) :
    singleBySetFormula.Realize L.toExtStructure Fin.elim0 ![R, X] ↔
      ∃ F : L.Node, (F.1 : Set U) = X ∧ L.laminarTree.IsSingleBranched (L.leafEmb '' R) F := by
  simp only [singleBySetFormula, meetsSetFormula, MSOFormula.realize_and, MSOFormula.realize_not,
    MSOFormula.realize_rename, MSOFormula.realize_exSet, MSOFormula.realize_allSet,
    MSOFormula.realize_imp, MSOFormula.realize_ex, MSOFormula.realize_mem,
    MSOFormula.realize_eqSet, realize_setMem]
  change ((L.toExtStructure.setPredMap .set ![X] ∧
      ¬leafSetFormula.Realize L.toExtStructure Fin.elim0 (![R, X] ∘ ![1])) ∧
      ∃ Y : Set U, (childSetFormula.Realize L.toExtStructure Fin.elim0
          (Fin.snoc ![R, X] Y ∘ ![2, 1]) ∧
          ∃ u : U, u ∈ Y ∧ u ∈ R) ∧
        ∀ Z : Set U, childSetFormula.Realize L.toExtStructure Fin.elim0
            (Fin.snoc (Fin.snoc ![R, X] Y) Z ∘ ![3, 1]) ∧ (∃ v : U, v ∈ Z ∧ v ∈ R) →
          Z = Y) ↔ _
  rw [setPredMap_laminar]
  have hleaf : leafSetFormula.Realize L.toExtStructure Fin.elim0 (![R, X] ∘ ![1]) ↔
      ∃ F : L.Node, (F.1 : Set U) = X ∧ L.laminarTree.IsLeaf F :=
    (realize_vec_iff rfl (by funext i; fin_cases i; rfl)).trans (realize_leafSet_laminar L X)
  rw [hleaf]
  constructor
  · rintro ⟨⟨⟨F, rfl⟩, hnleaf⟩, Y, ⟨hYF, u, huY, huR⟩, huniq⟩
    have hFinner : L.laminarTree.IsInner F :=
      L.laminarTree.isInner_iff.2 fun hl ↦ hnleaf ⟨F, rfl, hl⟩
    have hYF' := (realize_childSet_laminar L Y (F.1 : Set U)).1
      ((realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).1 hYF)
    rcases hYF' with ⟨G, F', rfl, hF'eq, hGF'⟩
    have hEq : F' = F := Subtype.ext (Finset.coe_injective hF'eq)
    subst F'
    refine ⟨F, rfl, L.laminarTree.isSingleBranched_iff.2 ⟨hFinner, G, ⟨hGF', L.leafEmb u,
      ⟨u, huR, rfl⟩, (L.desc_leafEmb_iff u G).2 huY⟩, ?_⟩⟩
    rintro H ⟨hHF, b, ⟨v, hvR, rfl⟩, hvH⟩
    have hH : childSetFormula.Realize L.toExtStructure Fin.elim0
        (Fin.snoc (Fin.snoc ![R, (F.1 : Set U)] (G.1 : Set U)) (H.1 : Set U) ∘ ![3, 1]) :=
      (realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).2
        ((realize_childSet_laminar L _ _).2 ⟨H, F, rfl, rfl, hHF⟩)
    have heq := huniq (H.1 : Set U) ⟨hH, v, (L.desc_leafEmb_iff v H).1 hvH, hvR⟩
    exact Subtype.ext (Finset.coe_injective heq)
  · rintro ⟨F, rfl, hsing⟩
    rcases (L.laminarTree.isSingleBranched_iff).1 hsing with
      ⟨hFinner, G, ⟨hGF, b, ⟨u, huR, rfl⟩, huG⟩, hGuniq⟩
    refine ⟨⟨⟨F, rfl⟩, ?_⟩, ?_⟩
    · rintro ⟨F', hF'eq, hF'leaf⟩
      exact hFinner.not_isLeaf ((Subtype.ext (Finset.coe_injective hF'eq)) ▸ hF'leaf)
    · refine ⟨(G.1 : Set U), ⟨?_, u, (L.desc_leafEmb_iff u G).1 huG, huR⟩, ?_⟩
      · exact (realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).2
          ((realize_childSet_laminar L _ _).2 ⟨G, F, rfl, rfl, hGF⟩)
      · rintro Z ⟨hZF, v, hvZ, hvR⟩
        have hZF' := (realize_childSet_laminar L Z (F.1 : Set U)).1
          ((realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).1 hZF)
        rcases hZF' with ⟨H, F', rfl, hF'eq, hHF'⟩
        have hEq : F' = F := Subtype.ext (Finset.coe_injective hF'eq)
        subst hEq
        have hHG : H = G := hGuniq H ⟨hHF', L.leafEmb v, ⟨v, hvR, rfl⟩,
          (L.desc_leafEmb_iff v H).2 hvZ⟩
        rw [hHG]

private theorem realize_missedBySet_laminar {U : Type u} [Fintype U] [DecidableEq U]
    (L : LaminarSystem U) (R X : Set U) :
    missedBySetFormula.Realize L.toExtStructure Fin.elim0 ![R, X] ↔
      ∃ F : L.Node, (F.1 : Set U) = X ∧ L.laminarTree.IsMissed (L.leafEmb '' R) F := by
  simp only [missedBySetFormula, MSOFormula.realize_and, MSOFormula.realize_not,
    MSOFormula.realize_rename, MSOFormula.realize_disjointSet, realize_setMem]
  change ((L.toExtStructure.setPredMap .set ![X] ∧
      ¬leafSetFormula.Realize L.toExtStructure Fin.elim0 (![R, X] ∘ ![1])) ∧ Disjoint X R) ↔ _
  rw [setPredMap_laminar]
  have hleaf : leafSetFormula.Realize L.toExtStructure Fin.elim0 (![R, X] ∘ ![1]) ↔
      ∃ F : L.Node, (F.1 : Set U) = X ∧ L.laminarTree.IsLeaf F :=
    (realize_vec_iff rfl (by funext i; fin_cases i; rfl)).trans (realize_leafSet_laminar L X)
  rw [hleaf]
  constructor
  · rintro ⟨⟨⟨F, rfl⟩, hnleaf⟩, hdisj⟩
    refine ⟨F, rfl, L.laminarTree.isMissed_iff.2
      ⟨L.laminarTree.isInner_iff.2 fun hl ↦ hnleaf ⟨F, rfl, hl⟩, ?_⟩⟩
    rintro b ⟨u, huR, rfl⟩ huF
    exact Set.disjoint_left.1 hdisj ((L.desc_leafEmb_iff u F).1 huF) huR
  · rintro ⟨F, rfl, hmiss⟩
    rcases (L.laminarTree.isMissed_iff).1 hmiss with ⟨hFinner, hFmiss⟩
    refine ⟨⟨⟨F, rfl⟩, ?_⟩, ?_⟩
    · rintro ⟨F', hF'eq, hF'leaf⟩
      exact hFinner.not_isLeaf ((Subtype.ext (Finset.coe_injective hF'eq)) ▸ hF'leaf)
    · rw [Set.disjoint_left]
      intro u huF huR
      exact hFmiss (L.leafEmb u) ⟨u, huR, rfl⟩ ((L.desc_leafEmb_iff u F).2 huF)

private theorem realize_leafInSet_laminar {U : Type u} [Fintype U] [DecidableEq U]
    (L : LaminarSystem U) (R X : Set U) :
    leafInSetFormula.Realize L.toExtStructure Fin.elim0 ![R, X] ↔
      ∃ F : L.Node, (F.1 : Set U) = X ∧ L.laminarTree.IsLeaf F ∧ F ∈ L.leafEmb '' R := by
  simp only [leafInSetFormula, MSOFormula.realize_and, MSOFormula.realize_rename,
    MSOFormula.realize_subset]
  change (leafSetFormula.Realize L.toExtStructure Fin.elim0 (![R, X] ∘ ![1]) ∧ X ⊆ R) ↔ _
  have hleaf : leafSetFormula.Realize L.toExtStructure Fin.elim0 (![R, X] ∘ ![1]) ↔
      ∃ F : L.Node, (F.1 : Set U) = X ∧ L.laminarTree.IsLeaf F :=
    (realize_vec_iff rfl (by funext i; fin_cases i; rfl)).trans (realize_leafSet_laminar L X)
  rw [hleaf]
  constructor
  · rintro ⟨⟨F, rfl, hFleaf⟩, hsub⟩
    rcases (L.isLeaf_laminarTree_iff F).1 hFleaf with ⟨u, rfl⟩
    refine ⟨L.leafEmb u, rfl, hFleaf, u, ?_, rfl⟩
    have hu : u ∈ ((L.leafEmb u).1 : Set U) := by rw [coe_leafEmb]; exact Set.mem_singleton u
    exact hsub hu
  · rintro ⟨F, rfl, hFleaf, u, huR, rfl⟩
    refine ⟨⟨L.leafEmb u, rfl, hFleaf⟩, ?_⟩
    intro x hx
    rw [coe_leafEmb] at hx
    rwa [Set.mem_singleton_iff.1 hx]

private theorem realize_isTip_laminar {U : Type u} [Fintype U] [DecidableEq U]
    (L : LaminarSystem U) (R X : Set U) :
    isTipFormula.Realize L.toExtStructure Fin.elim0 ![R, X] ↔
      ∃ F : L.Node, (F.1 : Set U) = X ∧ L.laminarTree.IsTip (L.leafEmb '' R) F := by
  simp only [isTipFormula, MSOFormula.realize_and, MSOFormula.realize_nonemptySet,
    MSOFormula.realize_exSet, MSOFormula.realize_rename, MSOFormula.realize_subset,
    MSOFormula.realize_allSet, MSOFormula.realize_imp, MSOFormula.realize_eqSet, realize_setMem]
  change ((L.toExtStructure.setPredMap .set ![X] ∧ R.Nonempty) ∧
      ∃ Y : Set U, (childSetFormula.Realize L.toExtStructure Fin.elim0
          (Fin.snoc ![R, X] Y ∘ ![2, 1]) ∧ R ⊆ Y) ∧
        ∀ Z : Set U, descSetFormula.Realize L.toExtStructure Fin.elim0
            (Fin.snoc (Fin.snoc ![R, X] Y) Z ∘ ![3, 2]) ∧ R ⊆ Z → Z = Y) ↔ _
  rw [setPredMap_laminar]
  constructor
  · rintro ⟨⟨⟨F, rfl⟩, hRne⟩, Y, ⟨hYF, hRY⟩, hmin⟩
    have hYF' := (realize_childSet_laminar L Y (F.1 : Set U)).1
      ((realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).1 hYF)
    rcases hYF' with ⟨G, F', rfl, hF'eq, hGF'⟩
    have hEq : F' = F := Subtype.ext (Finset.coe_injective hF'eq)
    subst F'
    have hBne : (L.leafEmb '' R).Nonempty := hRne.image L.leafEmb
    have hGlca : L.laminarTree.lca (L.leafEmb '' R) hBne = G := by
      apply L.laminarTree.lca_eq_of_spec hBne
      · rintro _ ⟨u, huR, rfl⟩
        exact (L.desc_leafEmb_iff u G).2 (hRY huR)
      · intro H hH
        obtain ⟨u₀, hu₀R⟩ := hRne
        have hu₀G : L.laminarTree.desc (L.leafEmb u₀) G :=
          (L.desc_leafEmb_iff u₀ G).2 (hRY hu₀R)
        have hu₀H : L.laminarTree.desc (L.leafEmb u₀) H := hH _ ⟨u₀, hu₀R, rfl⟩
        rcases L.laminarTree.anc_total hu₀G hu₀H with hGH | hHG
        · exact hGH
        · have hd : descSetFormula.Realize L.toExtStructure Fin.elim0
              (Fin.snoc (Fin.snoc ![R, (F.1 : Set U)] (G.1 : Set U)) (H.1 : Set U) ∘ ![3, 2]) :=
            (realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).2
              ((realize_descSet_laminar L _ _).2 ⟨H, G, rfl, rfl, hHG⟩)
          have hRH : R ⊆ (H.1 : Set U) := fun u huR ↦
            (L.desc_leafEmb_iff u H).1 (hH _ ⟨u, huR, rfl⟩)
          have heq := hmin (H.1 : Set U) ⟨hd, hRH⟩
          have hHGeq : H = G := Subtype.ext (Finset.coe_injective heq)
          exact hHGeq ▸ L.laminarTree.desc_refl G
    refine ⟨F, rfl, L.laminarTree.isTip_iff.2 ⟨?_, hBne, hGlca.symm ▸ hGF'⟩⟩
    rintro _ ⟨u, _, rfl⟩
    exact L.isLeaf_leafEmb u
  · rintro ⟨F, rfl, htip⟩
    have hBne : (L.leafEmb '' R).Nonempty := htip.nonempty
    have hRne : R.Nonempty := by
      rcases hBne with ⟨_, u, huR, rfl⟩
      exact ⟨u, huR⟩
    let G := L.laminarTree.lca (L.leafEmb '' R) hBne
    have hGF : L.laminarTree.IsChild G F := htip.isChild_lca
    refine ⟨⟨⟨F, rfl⟩, hRne⟩, (G.1 : Set U), ⟨?_, ?_⟩, ?_⟩
    · exact (realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).2
        ((realize_childSet_laminar L _ _).2 ⟨G, F, rfl, rfl, hGF⟩)
    · intro u huR
      exact (L.desc_leafEmb_iff u G).1 (L.laminarTree.desc_lca hBne ⟨u, huR, rfl⟩)
    · rintro Z ⟨hZG, hRZ⟩
      have hZG' := (realize_descSet_laminar L Z (G.1 : Set U)).1
        ((realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).1 hZG)
      rcases hZG' with ⟨H, G', rfl, hG'eq, hHG'⟩
      have hEq : G' = G := Subtype.ext (Finset.coe_injective hG'eq)
      subst hEq
      have hGH : L.laminarTree.desc G H := by
        apply L.laminarTree.lca_le hBne
        rintro _ ⟨u, huR, rfl⟩
        exact (L.desc_leafEmb_iff u H).2 (hRZ huR)
      have hHeq : H = G := L.laminarTree.desc_antisymm hHG' hGH
      rw [hHeq]

private theorem realize_repSet_laminar {U : Type u} [Fintype U] [DecidableEq U]
    (L : LaminarSystem U) (cs : Fin 32 → Set U) (k : Fin 16) (R X : Set U) :
    (repSetFormula k).Realize (L.toExtStructure.withColors cs) Fin.elim0 ![R, X] ↔
      ∃ F : L.Node, (F.1 : Set U) = X ∧
        L.laminarTree.RepCond14 (L.leafEmb '' cs ⟨k.1, by omega⟩) (L.leafEmb '' R) F := by
  simp only [repSetFormula, liftToSetColor, MSOFormula.realize_and, MSOFormula.realize_all,
    MSOFormula.realize_imp, MSOFormula.realize_mem]
  have hlift : (repCond24Formula.mapVocab (VocabHom.toAddColors setVocab 32)).Realize
      (L.toExtStructure.withColors cs) Fin.elim0 ![R, X] ↔
      repCond24Formula.Realize L.toExtStructure Fin.elim0 ![R, X] :=
    realize_mapVocab_toAddColors L.toExtStructure cs repCond24Formula Fin.elim0 ![R, X]
  rw [hlift]
  have hcol : (∀ a : U, a ∈ R → a ∈ cs ⟨k.1, by omega⟩) ↔
      L.leafEmb '' R ⊆ L.leafEmb '' cs ⟨k.1, by omega⟩ := by
    constructor
    · rintro h _ ⟨u, hu, rfl⟩; exact ⟨u, h u hu, rfl⟩
    · intro h u hu; exact L.leafEmb.injective.mem_set_image.1 (h ⟨u, hu, rfl⟩)
  change (∀ a : U, a ∈ R → a ∈ cs ⟨k.1, by omega⟩) ∧
      repCond24Formula.Realize L.toExtStructure Fin.elim0 ![R, X] ↔ _
  rw [hcol]
  simp only [repCond24Formula, MSOFormula.realize_and, MSOFormula.realize_allSet,
    MSOFormula.realize_exSet, MSOFormula.realize_imp, MSOFormula.realize_or,
    MSOFormula.realize_not, MSOFormula.realize_eqSet, MSOFormula.realize_rename]
  change (L.leafEmb '' R ⊆ L.leafEmb '' cs ⟨k.1, by omega⟩ ∧
      ((isTipFormula.Realize L.toExtStructure Fin.elim0 ![R, X] ∧
        ∀ Y : Set U, descSetFormula.Realize L.toExtStructure Fin.elim0
            (Fin.snoc ![R, X] Y ∘ ![2, 1]) ∧
          fullyBySetFormula.Realize L.toExtStructure Fin.elim0 (Fin.snoc ![R, X] Y ∘ ![0, 2]) →
          ∀ Z : Set U, childSetFormula.Realize L.toExtStructure Fin.elim0
              (Fin.snoc (Fin.snoc ![R, X] Y) Z ∘ ![3, 2]) →
            leafInSetFormula.Realize L.toExtStructure Fin.elim0
                (Fin.snoc (Fin.snoc ![R, X] Y) Z ∘ ![0, 3]) ∨
            singleBySetFormula.Realize L.toExtStructure Fin.elim0
                (Fin.snoc (Fin.snoc ![R, X] Y) Z ∘ ![0, 3])) ∧
      ∀ Y : Set U, descSetFormula.Realize L.toExtStructure Fin.elim0
            (Fin.snoc ![R, X] Y ∘ ![2, 1]) ∧
          singleBySetFormula.Realize L.toExtStructure Fin.elim0 (Fin.snoc ![R, X] Y ∘ ![0, 2]) →
        ∃ Z : Set U, (childSetFormula.Realize L.toExtStructure Fin.elim0
            (Fin.snoc (Fin.snoc ![R, X] Y) Z ∘ ![3, 2]) ∧
            (leafInSetFormula.Realize L.toExtStructure Fin.elim0
                (Fin.snoc (Fin.snoc ![R, X] Y) Z ∘ ![0, 3]) ∨
             fullyBySetFormula.Realize L.toExtStructure Fin.elim0
                (Fin.snoc (Fin.snoc ![R, X] Y) Z ∘ ![0, 3]))) ∧
          ∀ Z' : Set U, childSetFormula.Realize L.toExtStructure Fin.elim0
              (Fin.snoc (Fin.snoc (Fin.snoc ![R, X] Y) Z) Z' ∘ ![4, 2]) ∧ ¬Z' = Z →
            missedBySetFormula.Realize L.toExtStructure Fin.elim0
                (Fin.snoc (Fin.snoc (Fin.snoc ![R, X] Y) Z) Z' ∘ ![0, 4]) ∨
            leafSetFormula.Realize L.toExtStructure Fin.elim0
                (Fin.snoc (Fin.snoc (Fin.snoc ![R, X] Y) Z) Z' ∘ ![4]) ∧
            ¬leafInSetFormula.Realize L.toExtStructure Fin.elim0
                (Fin.snoc (Fin.snoc (Fin.snoc ![R, X] Y) Z) Z' ∘ ![0, 4]))) ↔ _
  rw [realize_isTip_laminar]
  constructor
  · rintro ⟨hsub, ⟨⟨⟨F, rfl, htip⟩, h3⟩, h4⟩⟩
    refine ⟨F, rfl, (L.laminarTree.repCond14_iff).2 ⟨hsub, htip, ?_, ?_⟩⟩
    · intro G hGF hGfull H hHG
      have hdesc : descSetFormula.Realize L.toExtStructure Fin.elim0
          (Fin.snoc ![R, (F.1 : Set U)] (G.1 : Set U) ∘ ![2, 1]) :=
        (realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).2
          ((realize_descSet_laminar L _ _).2 ⟨G, F, rfl, rfl, hGF⟩)
      have hfu : fullyBySetFormula.Realize L.toExtStructure Fin.elim0
          (Fin.snoc ![R, (F.1 : Set U)] (G.1 : Set U) ∘ ![0, 2]) :=
        (realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).2
          ((realize_fullyBySet_laminar L _ _).2 ⟨G, rfl, hGfull⟩)
      have hch : childSetFormula.Realize L.toExtStructure Fin.elim0
          (Fin.snoc (Fin.snoc ![R, (F.1 : Set U)] (G.1 : Set U)) (H.1 : Set U) ∘ ![3, 2]) :=
        (realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).2
          ((realize_childSet_laminar L _ _).2 ⟨H, G, rfl, rfl, hHG⟩)
      rcases h3 (G.1 : Set U) ⟨hdesc, hfu⟩ (H.1 : Set U) hch with hleaf | hsing
      · have hleaf' := (realize_leafInSet_laminar L R (H.1 : Set U)).1
          ((realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).1 hleaf)
        rcases hleaf' with ⟨H', hH'eq, hH'l, hH'R⟩
        have heq : H' = H := Subtype.ext (Finset.coe_injective hH'eq)
        exact Or.inr ⟨heq ▸ hH'l, heq ▸ hH'R⟩
      · have hsing' := (realize_singleBySet_laminar L R (H.1 : Set U)).1
          ((realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).1 hsing)
        rcases hsing' with ⟨H', hH'eq, hH's⟩
        have heq : H' = H := Subtype.ext (Finset.coe_injective hH'eq)
        exact Or.inl (heq ▸ hH's)
    · intro G hGF hGsing
      have hdesc : descSetFormula.Realize L.toExtStructure Fin.elim0
          (Fin.snoc ![R, (F.1 : Set U)] (G.1 : Set U) ∘ ![2, 1]) :=
        (realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).2
          ((realize_descSet_laminar L _ _).2 ⟨G, F, rfl, rfl, hGF⟩)
      have hsi : singleBySetFormula.Realize L.toExtStructure Fin.elim0
          (Fin.snoc ![R, (F.1 : Set U)] (G.1 : Set U) ∘ ![0, 2]) :=
        (realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).2
          ((realize_singleBySet_laminar L _ _).2 ⟨G, rfl, hGsing⟩)
      rcases h4 (G.1 : Set U) ⟨hdesc, hsi⟩ with ⟨Z, ⟨hZG, hZfl⟩, hZothers⟩
      have hZG' := (realize_childSet_laminar L Z (G.1 : Set U)).1
        ((realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).1 hZG)
      rcases hZG' with ⟨H, G', rfl, hG'eq, hHG'⟩
      have hGeq : G' = G := Subtype.ext (Finset.coe_injective hG'eq)
      subst G'
      refine ⟨H, hHG', ?_, ?_⟩
      · rcases hZfl with hZleaf | hZfull
        · have h' := (realize_leafInSet_laminar L R (H.1 : Set U)).1
            ((realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).1 hZleaf)
          rcases h' with ⟨H', hH'eq, hH'l, hH'R⟩
          have heq : H' = H := Subtype.ext (Finset.coe_injective hH'eq)
          exact Or.inr ⟨heq ▸ hH'l, heq ▸ hH'R⟩
        · have h' := (realize_fullyBySet_laminar L R (H.1 : Set U)).1
            ((realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).1 hZfull)
          rcases h' with ⟨H', hH'eq, hH'f⟩
          have heq : H' = H := Subtype.ext (Finset.coe_injective hH'eq)
          exact Or.inl (heq ▸ hH'f)
      · intro H' hH'G hne
        have hch' : childSetFormula.Realize L.toExtStructure Fin.elim0
            (Fin.snoc (Fin.snoc (Fin.snoc ![R, (F.1 : Set U)] (G.1 : Set U)) (H.1 : Set U))
              (H'.1 : Set U) ∘ ![4, 2]) :=
          (realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).2
            ((realize_childSet_laminar L _ _).2 ⟨H', G, rfl, rfl, hH'G⟩)
        have hne' : (H'.1 : Set U) ≠ (H.1 : Set U) := fun h ↦
          hne (Subtype.ext (Finset.coe_injective h))
        rcases hZothers (H'.1 : Set U) ⟨hch', hne'⟩ with hmiss | ⟨hl, hnlR⟩
        · have hm' := (realize_missedBySet_laminar L R (H'.1 : Set U)).1
            ((realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).1 hmiss)
          rcases hm' with ⟨H'', hH''eq, hH''m⟩
          exact Or.inl ((Subtype.ext (Finset.coe_injective hH''eq)) ▸ hH''m)
        · have hl' := (realize_leafSet_laminar L (H'.1 : Set U)).1
            ((realize_vec_iff rfl (by funext i; fin_cases i; rfl)).1 hl)
          rcases hl' with ⟨H'', hH''eq, hH''l⟩
          have heq : H'' = H' := Subtype.ext (Finset.coe_injective hH''eq)
          have hH'l : L.laminarTree.IsLeaf H' := heq ▸ hH''l
          refine Or.inr ⟨hH'l, fun hmem ↦ hnlR ?_⟩
          exact (realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).2
            ((realize_leafInSet_laminar L R (H'.1 : Set U)).2 ⟨H', rfl, hH'l, hmem⟩)
  · rintro ⟨F, rfl, hcond⟩
    rcases (L.laminarTree.repCond14_iff).1 hcond with ⟨hsub, htip, h3, h4⟩
    refine ⟨hsub, ⟨⟨⟨F, rfl, htip⟩, ?_⟩, ?_⟩⟩
    · intro Y ⟨hYF, hYfull⟩ Z hZY
      have hYF' := (realize_descSet_laminar L Y (F.1 : Set U)).1
        ((realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).1 hYF)
      have hYfull' := (realize_fullyBySet_laminar L R Y).1
        ((realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).1 hYfull)
      rcases hYF' with ⟨G, F', rfl, hF'eq, hGF'⟩
      have hFeq : F' = F := Subtype.ext (Finset.coe_injective hF'eq)
      subst F'
      rcases hYfull' with ⟨G', hG'eq, hG'full⟩
      have hGeq : G' = G := Subtype.ext (Finset.coe_injective hG'eq)
      subst G'
      have hZY' := (realize_childSet_laminar L Z (G.1 : Set U)).1
        ((realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).1 hZY)
      rcases hZY' with ⟨H, G'', rfl, hG''eq, hHG''⟩
      have hGeq2 : G'' = G := Subtype.ext (Finset.coe_injective hG''eq)
      subst G''
      rcases h3 G hGF' hG'full H hHG'' with hsing | ⟨hl, hmem⟩
      · exact Or.inr ((realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).2
          ((realize_singleBySet_laminar L R (H.1 : Set U)).2 ⟨H, rfl, hsing⟩))
      · exact Or.inl ((realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).2
          ((realize_leafInSet_laminar L R (H.1 : Set U)).2 ⟨H, rfl, hl, hmem⟩))
    · intro Y ⟨hYF, hYsing⟩
      have hYF' := (realize_descSet_laminar L Y (F.1 : Set U)).1
        ((realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).1 hYF)
      have hYsing' := (realize_singleBySet_laminar L R Y).1
        ((realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).1 hYsing)
      rcases hYF' with ⟨G, F', rfl, hF'eq, hGF'⟩
      have hFeq : F' = F := Subtype.ext (Finset.coe_injective hF'eq)
      subst F'
      rcases hYsing' with ⟨G', hG'eq, hG'sing⟩
      have hGeq : G' = G := Subtype.ext (Finset.coe_injective hG'eq)
      subst G'
      rcases h4 G hGF' hG'sing with ⟨H, hHG, hHfl, hHothers⟩
      refine ⟨(H.1 : Set U), ⟨?_, ?_⟩, ?_⟩
      · exact (realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).2
          ((realize_childSet_laminar L _ _).2 ⟨H, G, rfl, rfl, hHG⟩)
      · rcases hHfl with hfull | ⟨hl, hmem⟩
        · exact Or.inr ((realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).2
            ((realize_fullyBySet_laminar L R (H.1 : Set U)).2 ⟨H, rfl, hfull⟩))
        · exact Or.inl ((realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).2
            ((realize_leafInSet_laminar L R (H.1 : Set U)).2 ⟨H, rfl, hl, hmem⟩))
      · intro Z' ⟨hZ'G, hZ'ne⟩
        have hZ'G' := (realize_childSet_laminar L Z' (G.1 : Set U)).1
          ((realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).1 hZ'G)
        rcases hZ'G' with ⟨H', G'', rfl, hG''eq, hH'G''⟩
        have hGeq2 : G'' = G := Subtype.ext (Finset.coe_injective hG''eq)
        subst G''
        have hne : H' ≠ H := fun heq ↦ hZ'ne (congrArg (fun N : L.Node ↦ (N.1 : Set U)) heq)
        rcases hHothers H' hH'G'' hne with hmiss | ⟨hl, hnot⟩
        · exact Or.inl ((realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).2
            ((realize_missedBySet_laminar L R (H'.1 : Set U)).2 ⟨H', rfl, hmiss⟩))
        · refine Or.inr ⟨(realize_vec_iff rfl (by funext i; fin_cases i; rfl)).2
            ((realize_leafSet_laminar L (H'.1 : Set U)).2 ⟨H', rfl, hl⟩), fun hmem ↦ ?_⟩
          have hmem' := (realize_leafInSet_laminar L R (H'.1 : Set U)).1
            ((realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).1 hmem)
          rcases hmem' with ⟨H'', hH''eq, _, hm⟩
          exact hnot ((Subtype.ext (Finset.coe_injective hH''eq)) ▸ hm)

private theorem realize_repSetStar_laminar {U : Type u} [Fintype U] [DecidableEq U]
    (L : LaminarSystem U) (cs : Fin 32 → Set U) (k : Fin 16) (R X : Set U) :
    (repSetStarFormula k).Realize (L.toExtStructure.withColors cs) Fin.elim0 ![R, X] ↔
      ∃ F : L.Node, (F.1 : Set U) = X ∧
        L.laminarTree.RepCond14 (L.leafEmb '' cs ⟨k.1, by omega⟩) (L.leafEmb '' R) F ∧
        L.laminarTree.RepCond5 (L.leafEmb '' cs ⟨k.1, by omega⟩) (L.leafEmb '' R) := by
  simp only [repSetStarFormula, MSOFormula.realize_and, MSOFormula.realize_not,
    MSOFormula.realize_exSet, MSOFormula.realize_subset, MSOFormula.realize_eqSet,
    MSOFormula.realize_rename]
  change ((repSetFormula k).Realize (L.toExtStructure.withColors cs) Fin.elim0 ![R, X] ∧
      ¬∃ R' X' : Set U, (R ⊆ R' ∧ ¬R = R') ∧
        (repSetFormula k).Realize (L.toExtStructure.withColors cs) Fin.elim0
          (Fin.snoc (Fin.snoc ![R, X] R') X' ∘ ![2, 3])) ↔ _
  rw [realize_repSet_laminar]
  constructor
  · rintro ⟨⟨F, rfl, hcond⟩, hmax⟩
    refine ⟨F, rfl, hcond, (L.laminarTree.repCond5_iff).2 ?_⟩
    rintro ⟨B', F', hssub, hcond'⟩
    have hB'leaf : ∀ b ∈ B', L.laminarTree.IsLeaf b :=
      fun b hb ↦ ((L.laminarTree.repCond14_iff).1 hcond').2.1.isLeaf hb
    let R' : Set U := {u : U | L.leafEmb u ∈ B'}
    have hB'eq : L.leafEmb '' R' = B' := by
      ext b
      constructor
      · rintro ⟨u, hu, rfl⟩; exact hu
      · intro hb
        rcases (L.isLeaf_laminarTree_iff b).1 (hB'leaf b hb) with ⟨u, rfl⟩
        exact ⟨u, hb, rfl⟩
    apply hmax
    refine ⟨R', (F'.1 : Set U), ⟨?_, ?_⟩, ?_⟩
    · intro u hu
      have hmem : L.leafEmb u ∈ B' := hssub.1 ⟨u, hu, rfl⟩
      exact hmem
    · intro heq
      exact hssub.2 (by rw [← hB'eq, ← heq])
    · exact (realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).2
        ((realize_repSet_laminar L cs k R' (F'.1 : Set U)).2 ⟨F', rfl, hB'eq.symm ▸ hcond'⟩)
  · rintro ⟨F, rfl, hcond, hmax⟩
    refine ⟨⟨F, rfl, hcond⟩, ?_⟩
    rintro ⟨R', X', ⟨hsub, hne⟩, hrep'⟩
    have hrep'' := (realize_repSet_laminar L cs k R' X').1
      ((realize_vec_iff rfl (by funext i; fin_cases i <;> rfl)).1 hrep')
    rcases hrep'' with ⟨F', rfl, hcond'⟩
    apply (L.laminarTree.repCond5_iff).1 hmax
    refine ⟨L.leafEmb '' R', F', Set.ssubset_iff_subset_ne.2 ⟨Set.image_mono hsub,
      fun heq ↦ hne (L.leafEmb.injective.image_injective heq)⟩, hcond'⟩

/-! ### Identifying 32-Colourings and Lemma `lem:leaderFormula` (`main.tex:474-521`) -/

/-- A 32-colouring `cs : Fin 32 → Set U` (writing `A^k = cs k` and `B^k = cs (16 + k)` for
`k : Fin 16`) is an *identifying colouring* for a thin partition `P : Fin 16 → Set L.Node`
(`main.tex:475-476`). -/
def IsIdentifyingColouring {U : Type u} [Fintype U] [DecidableEq U]
    (L : LaminarSystem U) (P : Fin 16 → Set L.Node) (cs : Fin 32 → Set U) : Prop :=
  L.laminarTree.IsThinPartition P ∧
  ∀ k : Fin 16, ∃ A : L.Node → Set L.Node,
    (∀ s ∈ P k, L.laminarTree.IsRepSet s (A s)) ∧
    (∀ s₁ ∈ P k, ∀ s₂ ∈ P k, s₁ ≠ s₂ →
      Disjoint (L.laminarTree.upTree (A s₁) s₁) (L.laminarTree.upTree (A s₂) s₂)) ∧
    L.leafEmb '' cs ⟨k.1, by omega⟩ = (⋃ s ∈ P k, A s) ∧
    ∀ s ∈ P k, ∃! r : U, r ∈ cs ⟨16 + k.1, by omega⟩ ∧ L.leafEmb r ∈ A s

/-- Every laminar set system admits a thin partition and an identifying 32-colouring
(`main.tex:474-476`). -/
theorem exists_identifyingColouring {U : Type u} [Fintype U] [DecidableEq U]
    (L : LaminarSystem U) :
    ∃ (P : Fin 16 → Set L.Node) (cs : Fin 32 → Set U), IsIdentifyingColouring L P cs := by
  classical
  obtain ⟨P, hP⟩ := lem_partitionThinSets L
  have hPthin := (L.laminarTree.isThinPartition_iff.1 hP).1
  have hrep_all : ∀ k : Fin 16, ∃ A : L.Node → Set L.Node,
      (∀ s ∈ P k, L.laminarTree.IsRepSet s (A s)) ∧
      (∀ s₁ ∈ P k, ∀ s₂ ∈ P k, s₁ ≠ s₂ →
        Disjoint (L.laminarTree.upTree (A s₁) s₁) (L.laminarTree.upTree (A s₂) s₂)) :=
    fun k ↦ lem_disjointRepSets L (hPthin k)
  choose A hArep hAdisj using hrep_all
  have hpick : ∀ (k : Fin 16) (s : L.Node), s ∈ P k → ∃ r : U, L.leafEmb r ∈ A k s := by
    intro k s hs
    have htip := (L.laminarTree.isRepSet_iff.1 (hArep k s hs)).1
    obtain ⟨b, hb⟩ := htip.nonempty
    rcases (L.isLeaf_laminarTree_iff b).1 (htip.isLeaf hb) with ⟨r, rfl⟩
    exact ⟨r, hb⟩
  let cs : Fin 32 → Set U := fun c ↦
    if h : c.1 < 16 then
      let k : Fin 16 := ⟨c.1, h⟩
      {u : U | L.leafEmb u ∈ ⋃ s ∈ P k, A k s}
    else
      let k : Fin 16 := ⟨c.1 - 16, by omega⟩
      {r : U | ∃ (s : L.Node) (hs : s ∈ P k), r = (hpick k s hs).choose}
  refine ⟨P, cs, hP, fun k ↦ ⟨A k, hArep k, hAdisj k, ?_, ?_⟩⟩
  · ext b
    simp only [cs, k.2, ↓reduceDIte]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hu
    · intro hb
      rcases Set.mem_iUnion₂.1 hb with ⟨s, hs, hbs⟩
      have htip := (L.laminarTree.isRepSet_iff.1 (hArep k s hs)).1
      rcases (L.isLeaf_laminarTree_iff b).1 (htip.isLeaf hbs) with ⟨u, rfl⟩
      exact ⟨u, hb, rfl⟩
  · intro s hs
    have hpick_eq : ∀ (k₁ k₂ : Fin 16) (hk' : k₁ = k₂) (h₁ : s ∈ P k₁) (h₂ : s ∈ P k₂),
        (hpick k₁ s h₁).choose = (hpick k₂ s h₂).choose := by
      rintro k₁ _ rfl _ _; rfl
    have hk : (⟨16 + k.1 - 16, by omega⟩ : Fin 16) = k :=
      Fin.ext (Nat.add_sub_cancel_left 16 k.1)
    refine ⟨(hpick k s hs).choose, ⟨?_, (hpick k s hs).choose_spec⟩, ?_⟩
    · simp only [cs, show ¬ (16 + k.1 < 16) by omega, ↓reduceDIte]
      exact ⟨s, hk.symm ▸ hs, hpick_eq k _ hk.symm hs (hk.symm ▸ hs)⟩
    · rintro r ⟨hrB, hrAs⟩
      simp only [cs, show ¬ (16 + k.1 < 16) by omega, ↓reduceDIte] at hrB
      rcases hrB with ⟨s', hs', rfl⟩
      have hss' : s' = s := by
        by_contra hne
        have h1 : L.leafEmb (hpick ⟨16 + k.1 - 16, by omega⟩ s' hs').choose ∈
            L.laminarTree.upTree (A k s') s' := by
          have hspec := (hpick ⟨16 + k.1 - 16, by omega⟩ s' hs').choose_spec
          have hmem : L.leafEmb (hpick ⟨16 + k.1 - 16, by omega⟩ s' hs').choose ∈ A k s' := by
            simpa [hk] using hspec
          have htip' := (L.laminarTree.isRepSet_iff.1 (hArep k s' (by simpa [hk] using hs'))).1
          exact L.laminarTree.subset_upTree htip' hmem
        have h2 : L.leafEmb (hpick ⟨16 + k.1 - 16, by omega⟩ s' hs').choose ∈
            L.laminarTree.upTree (A k s) s :=
          L.laminarTree.subset_upTree (L.laminarTree.isRepSet_iff.1 (hArep k s hs)).1 hrAs
        exact Set.disjoint_left.1 (hAdisj k s' (by simpa [hk] using hs') s hs hne) h1 h2
      subst hss'
      exact hpick_eq _ k hk hs' hs

/-- For any 32-colouring `cs`, `leaderFormula 0` holds for `(r, X)` iff `X = {r}`. -/
theorem realize_leaderFormula_zero {U : Type u} [Fintype U] [DecidableEq U]
    (L : LaminarSystem U) (cs : Fin 32 → Set U) (r : U) (X : Set U) :
    (leaderFormula 0).Realize (L.toExtStructure.withColors cs) ![r] ![X] ↔ X = {r} := by
  simp only [leaderFormula, Fin.val_zero, ↓reduceDIte, liftToSetColor, MSOFormula.realize_and,
    MSOFormula.realize_rename, MSOFormula.realize_mem]
  have h0 : (![r] : Fin 1 → U) ∘ (Fin.elim0 : Fin 0 → Fin 1) = Fin.elim0 := by
    funext i; exact i.elim0
  have hlift : (leafSetFormula.mapVocab (VocabHom.toAddColors setVocab 32)).Realize
      (L.toExtStructure.withColors cs) (![r] ∘ Fin.elim0) ![X] ↔
      leafSetFormula.Realize L.toExtStructure Fin.elim0 ![X] :=
    (realize_vec_iff h0 rfl).trans
      (realize_mapVocab_toAddColors L.toExtStructure cs leafSetFormula Fin.elim0 ![X])
  change ((leafSetFormula.mapVocab (VocabHom.toAddColors setVocab 32)).Realize
      (L.toExtStructure.withColors cs) (![r] ∘ Fin.elim0) ![X] ∧ r ∈ X) ↔ X = {r}
  rw [hlift, realize_leafSet_laminar]
  constructor
  · rintro ⟨⟨F, rfl, hFleaf⟩, hrF⟩
    rcases (L.isLeaf_laminarTree_iff F).1 hFleaf with ⟨u, rfl⟩
    rw [coe_leafEmb] at hrF ⊢
    rw [Set.mem_singleton_iff.1 hrF]
  · rintro rfl
    exact ⟨⟨L.leafEmb r, coe_leafEmb L r, L.isLeaf_leafEmb r⟩, Set.mem_singleton r⟩

/-- **Lemma** (`\label{lem:leaderFormula}`, `main.tex:483-521`):
given a laminar set system `(U, ℱ)`, a thin partition `(S^1, ..., S^{16})`, and an identifying
32-colouring `cs`, the binary predicates `leaderFormula i` (`i ∈ Fin 17`) satisfy:
1. For every `X ∈ ℱ`, there exists a unique `(i, r) : Fin 17 × U` such that `leader_i(r, X)`
   holds (and moreover `r ∈ X`).
2. For every `i : Fin 17`, distinct sets `X, X' ∈ ℱ` have distinct leaders `r ≠ r'`. -/
theorem lem_leaderFormula {U : Type u} [Fintype U] [DecidableEq U]
    (L : LaminarSystem U) {P : Fin 16 → Set L.Node} {cs : Fin 32 → Set U}
    (hid : IsIdentifyingColouring L P cs) :
    (∀ F : L.Node, ∃! p : Fin 17 × U,
      (leaderFormula p.1).Realize (L.toExtStructure.withColors cs) ![p.2] ![(F.1 : Set U)]) ∧
    (∀ (i : Fin 17) (F₁ F₂ : L.Node) (r : U),
      (leaderFormula i).Realize (L.toExtStructure.withColors cs) ![r] ![(F₁.1 : Set U)] →
      (leaderFormula i).Realize (L.toExtStructure.withColors cs) ![r] ![(F₂.1 : Set U)] →
      F₁ = F₂) := by
  have hPpart := (L.laminarTree.isThinPartition_iff).1 hid.1
  have hL0 : ∀ (r : U) (F : L.Node),
      (leaderFormula 0).Realize (L.toExtStructure.withColors cs) ![r] ![(F.1 : Set U)] ↔
        F = L.leafEmb r := by
    intro r F
    rw [realize_leaderFormula_zero]
    constructor
    · intro hEq
      exact Subtype.ext (Finset.coe_injective (hEq.trans (coe_leafEmb L r).symm))
    · rintro rfl
      exact coe_leafEmb L r
  have hLk : ∀ (k : Fin 16) (A : L.Node → Set L.Node),
      (∀ s ∈ P k, L.laminarTree.IsRepSet s (A s)) →
      (∀ s₁ ∈ P k, ∀ s₂ ∈ P k, s₁ ≠ s₂ →
        Disjoint (L.laminarTree.upTree (A s₁) s₁) (L.laminarTree.upTree (A s₂) s₂)) →
      L.leafEmb '' cs ⟨k.1, by omega⟩ = (⋃ s ∈ P k, A s) →
      ∀ (r : U) (F : L.Node),
        (leaderFormula ⟨k.1 + 1, by omega⟩).Realize
            (L.toExtStructure.withColors cs) ![r] ![(F.1 : Set U)] ↔
          F ∈ P k ∧ r ∈ cs ⟨16 + k.1, by omega⟩ ∧ L.leafEmb r ∈ A F := by
    intro k A hArep hAdisj hAeq r F
    simp only [leaderFormula, show (⟨k.1 + 1, by omega⟩ : Fin 17).1 ≠ 0 by simp, ↓reduceDIte,
      Nat.add_sub_cancel, MSOFormula.realize_and, MSOFormula.realize_exSet, MSOFormula.realize_mem,
      MSOFormula.realize_rename]
    have h0 : (![r] : Fin 1 → U) ∘ (Fin.elim0 : Fin 0 → Fin 1) = Fin.elim0 := by
      funext i; exact i.elim0
    change r ∈ cs ⟨16 + k.1, by omega⟩ ∧ (∃ R : Set U, r ∈ R ∧
        (repSetStarFormula k).Realize (L.toExtStructure.withColors cs) (![r] ∘ Fin.elim0)
          (Fin.snoc ![(F.1 : Set U)] R ∘ ![1, 0])) ↔ _
    constructor
    · rintro ⟨hrB, R, hrR, hstar⟩
      have hstar' := (realize_repSetStar_laminar L cs k R (F.1 : Set U)).1
        ((realize_vec_iff h0 (by funext j; fin_cases j <;> rfl)).1 hstar)
      rw [hAeq] at hstar'
      rcases hstar' with ⟨F', hF'eq, h14, h5⟩
      have hFeq : F' = F := Subtype.ext (Finset.coe_injective hF'eq)
      subst F'
      have huniq := (lem_uniqueRepSets L (hPpart.1 k) hArep hAdisj (L.leafEmb '' R) F).2 ⟨h14, h5⟩
      exact ⟨huniq.1, hrB, huniq.2 ▸ ⟨r, hrR, rfl⟩⟩
    · rintro ⟨hFP, hrB, hrAF⟩
      refine ⟨hrB, {u : U | L.leafEmb u ∈ A F}, hrAF, ?_⟩
      refine (realize_vec_iff h0
        (show (Fin.snoc ![(F.1 : Set U)] {u : U | L.leafEmb u ∈ A F} ∘ ![1, 0]) =
            ![{u : U | L.leafEmb u ∈ A F}, (F.1 : Set U)] by funext j; fin_cases j <;> rfl)).2 ?_
      refine (realize_repSetStar_laminar L cs k _ _).2 ?_
      rw [hAeq]
      have himg : L.leafEmb '' {u : U | L.leafEmb u ∈ A F} = A F := by
        ext b
        constructor
        · rintro ⟨u, hu, rfl⟩; exact hu
        · intro hb
          have htip := (L.laminarTree.isRepSet_iff.1 (hArep F hFP)).1
          rcases (L.isLeaf_laminarTree_iff b).1 (htip.isLeaf hb) with ⟨u, rfl⟩
          exact ⟨u, hb, rfl⟩
      rw [himg]
      exact ⟨F, rfl, (lem_uniqueRepSets L (hPpart.1 k) hArep hAdisj (A F) F).1 ⟨hFP, rfl⟩⟩
  constructor
  · intro F
    by_cases hleaf : L.laminarTree.IsLeaf F
    · rcases (L.isLeaf_laminarTree_iff F).1 hleaf with ⟨u, rfl⟩
      refine ⟨(0, u), (hL0 u (L.leafEmb u)).2 rfl, ?_⟩
      rintro ⟨i, r⟩ hlead
      by_cases hi0 : i.1 = 0
      · have hi : i = 0 := Fin.ext hi0
        subst hi
        have hEq := (hL0 r (L.leafEmb u)).1 hlead
        exact Prod.ext rfl (L.leafEmb.injective hEq.symm)
      · let k : Fin 16 := ⟨i.1 - 1, by omega⟩
        have hik : i = ⟨k.1 + 1, by omega⟩ := by ext; simp [k]; omega
        rw [hik] at hlead
        obtain ⟨A, hArep, hAdisj, hAeq, _⟩ := hid.2 k
        have hmem := ((hLk k A hArep hAdisj hAeq r (L.leafEmb u)).1 hlead).1
        have hthin := (L.laminarTree.isThin_iff.1 (hPpart.1 k)).1
        exact (hthin (L.leafEmb u) hmem).not_isLeaf hleaf |>.elim
    · have hinner : L.laminarTree.IsInner F := L.laminarTree.isInner_iff.2 hleaf
      obtain ⟨k, hFk⟩ := (hPpart.2.2 F).1 hinner
      obtain ⟨A, hArep, hAdisj, hAeq, hBuniq⟩ := hid.2 k
      obtain ⟨r₀, ⟨hr₀B, hr₀A⟩, hr₀uniq⟩ := hBuniq F hFk
      refine ⟨(⟨k.1 + 1, by omega⟩, r₀),
        (hLk k A hArep hAdisj hAeq r₀ F).2 ⟨hFk, hr₀B, hr₀A⟩, ?_⟩
      rintro ⟨i, r⟩ hlead
      by_cases hi0 : i.1 = 0
      · have hi : i = 0 := Fin.ext hi0
        subst hi
        have hEq := (hL0 r F).1 hlead
        exact (hleaf (hEq ▸ L.isLeaf_leafEmb r)).elim
      · let k' : Fin 16 := ⟨i.1 - 1, by omega⟩
        have hik' : i = ⟨k'.1 + 1, by omega⟩ := by ext; simp [k']; omega
        rw [hik'] at hlead
        obtain ⟨A', hA'rep, hA'disj, hA'eq, _⟩ := hid.2 k'
        have hmem' := (hLk k' A' hA'rep hA'disj hA'eq r F).1 hlead
        have hkk' : k' = k := by
          by_contra hne
          exact Set.disjoint_left.1 (hPpart.2.1 k' k hne) hmem'.1 hFk
        have hik : i = ⟨k.1 + 1, by omega⟩ := Fin.ext (by simp [hik', hkk'])
        have hlead' := (hLk k A hArep hAdisj hAeq r F).1 (hkk' ▸ hlead)
        have hrr₀ : r = r₀ := hr₀uniq r ⟨hlead'.2.1, hlead'.2.2⟩
        exact Prod.ext hik hrr₀
  · intro i F₁ F₂ r h1 h2
    by_cases hi0 : i.1 = 0
    · have hi : i = 0 := Fin.ext hi0
      subst hi
      exact ((hL0 r F₁).1 h1).trans ((hL0 r F₂).1 h2).symm
    · let k : Fin 16 := ⟨i.1 - 1, by omega⟩
      have hik : i = ⟨k.1 + 1, by omega⟩ := by ext; simp [k]; omega
      rw [hik] at h1 h2
      obtain ⟨A, hArep, hAdisj, hAeq, _⟩ := hid.2 k
      have hm1 := (hLk k A hArep hAdisj hAeq r F₁).1 h1
      have hm2 := (hLk k A hArep hAdisj hAeq r F₂).1 h2
      by_contra hne
      exact Set.disjoint_left.1 (hAdisj F₁ hm1.1 F₂ hm2.1 hne)
        (L.laminarTree.subset_upTree (L.laminarTree.isRepSet_iff.1 (hArep F₁ hm1.1)).1 hm1.2.2)
        (L.laminarTree.subset_upTree (L.laminarTree.isRepSet_iff.1 (hArep F₂ hm2.1)).1 hm2.2.2)

/-! ### Extra Leader Property: Every Leader Lies Inside Its Own Set `X` -/

/-- For any 32-colouring `cs`, if `leaderFormula i (r, X)` holds, then `X ∈ ℱ` and `r ∈ X`. -/
theorem leaderFormula_mem_set {U : Type u} [Fintype U] [DecidableEq U]
    (L : LaminarSystem U) (cs : Fin 32 → Set U) (i : Fin 17) (r : U) (X : Set U)
    (h : (leaderFormula i).Realize (L.toExtStructure.withColors cs) ![r] ![X]) :
    (∃ F : L.Node, (F.1 : Set U) = X) ∧ r ∈ X := by
  by_cases hi0 : i.1 = 0
  · have hi : i = 0 := Fin.ext hi0
    subst hi
    have hEq := (realize_leaderFormula_zero L cs r X).1 h
    subst hEq
    exact ⟨⟨L.leafEmb r, coe_leafEmb L r⟩, Set.mem_singleton r⟩
  · let k : Fin 16 := ⟨i.1 - 1, by omega⟩
    have hik : i = ⟨k.1 + 1, by omega⟩ := by ext; simp [k]; omega
    rw [hik] at h
    simp only [leaderFormula, show (⟨k.1 + 1, by omega⟩ : Fin 17).1 ≠ 0 by simp, ↓reduceDIte,
      Nat.add_sub_cancel, MSOFormula.realize_and, MSOFormula.realize_exSet, MSOFormula.realize_mem,
      MSOFormula.realize_rename] at h
    rcases h with ⟨_, R, hrR, hstar⟩
    have h0 : (![r] : Fin 1 → U) ∘ (Fin.elim0 : Fin 0 → Fin 1) = Fin.elim0 := by
      funext j; exact j.elim0
    have hstar' := (realize_repSetStar_laminar L cs k R X).1
      ((realize_vec_iff h0 (by funext j; fin_cases j <;> rfl)).1 hstar)
    rcases hstar' with ⟨F, rfl, h14, _⟩
    have htip := ((L.laminarTree.repCond14_iff).1 h14).2.1
    have hrdesc : L.laminarTree.desc (L.leafEmb r) F :=
      L.laminarTree.desc_trans (L.laminarTree.desc_lca htip.nonempty ⟨r, hrR, rfl⟩)
        htip.isChild_lca.desc
    exact ⟨⟨F, rfl⟩, (L.desc_leafEmb_iff r F).1 hrdesc⟩


end Papers.arxiv_2512_02617
