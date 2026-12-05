module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Hoyrup, "Local generation of
   languages", arXiv:2511.21226 (v1), https://arxiv.org/abs/2511.21226v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Lattice.Image

/-!
# Core Definitions for Local Generation of Languages

This module establishes the foundational definitions and visibility API for local language
generation on finite vertex and input cell spaces (`arXiv:2511.21226v1`).

## Main declarations

- `Papers.arxiv_2511_21226.Determines`: coordinate determination on an input cell subset.
- `Papers.arxiv_2511_21226.inputWindow`: the smallest determining input window of an output cell.
- `Papers.arxiv_2511_21226.dualWindow`: the dual window of an input cell.
- `Papers.arxiv_2511_21226.jointInputWindow`: input cells visible to all output cells in a set.
- `Papers.arxiv_2511_21226.commComplex`: the communication complex of a procedure.
- `Papers.arxiv_2511_21226.GeneratesFun`, `Papers.arxiv_2511_21226.Generates`:
  language generation by functions and simplicial complexes.
- `Papers.arxiv_2511_21226.mapComplex`: pushforward of a complex along a procedure.
- `Papers.arxiv_2511_21226.restrictComplex`, `Papers.arxiv_2511_21226.projLang`:
  restriction of a complex and coordinate projection of a language.
- `Papers.arxiv_2511_21226.Extends`, `Papers.arxiv_2511_21226.restrictPartial`,
  `Papers.arxiv_2511_21226.Forces`: partial inputs, restrictions, and forcing.

## Source correspondence

- `finite.tex:197-205` (Input windows, ):
  `Determines`, `inputWindow`, `determines_inputWindow`, `inputWindow_subset_of_determines`,
  `mem_inputWindow_iff_exists_diff`.
- `finite.tex:209-214` (Dual windows): `dualWindow`, `mem_dualWindow_iff`.
- `finite.tex:264-270` (Joint visibility): `jointInputWindow`, `mem_jointInputWindow_iff`,
  `subset_dualWindow_iff_mem_jointInputWindow`.
- `finite.tex:287-292` (Communication complex): `commComplex`, `mem_commComplex_iff`.
- `finite.tex:295-297` (Language generation): `GeneratesFun`, `Generates`,
  `Generates.of_finite`, `Generates.mono`.
- `finite.tex:307-322`:
  `mem_commComplex_iff_dualWindow`, `dualWindow_mem_commComplex`, `commComplex_le_iff`.
- `finite.tex:367-373` (Image of a complex): `mapComplex`, `mem_mapComplex_iff`.
- `finite.tex:403` (Projection & complex restriction): `restrictComplex`, `projLang`.
- `finite.tex:723-725`: `Extends`, `restrictPartial`,
  `toPartial`, `Forces`, `Forces.of_restrict_inputWindow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_21226

open Finset Set

section Visibility

variable {I J A B : Type*}

/-- Output cell `i` is determined by input subset `W` under `f : (J → B) → (I → A)` when any
two inputs agreeing on `W` produce the same value at `i`. -/
def Determines (f : (J → B) → (I → A)) (i : I) (W : Set J) : Prop :=
  ∀ x y : J → B, (∀ j ∈ W, x j = y j) → f x i = f y i

theorem determines_iff (f : (J → B) → (I → A)) (i : I) (W : Set J) :
    Determines f i W ↔ ∀ x y : J → B, (∀ j ∈ W, x j = y j) → f x i = f y i := by
  rw [Determines]

@[simp]
theorem determines_univ (f : (J → B) → (I → A)) (i : I) : Determines f i Set.univ := by
  rw [determines_iff]
  intro x y h
  have hxy : x = y := funext fun j => h j (Set.mem_univ j)
  rw [hxy]

theorem Determines.mono {f : (J → B) → (I → A)} {i : I} {W₁ W₂ : Set J}
    (hsub : W₁ ⊆ W₂) (h : Determines f i W₁) : Determines f i W₂ := by
  rw [determines_iff] at h ⊢
  exact fun x y hxy => h x y fun j hj => hxy j (hsub hj)

theorem Determines.inter {f : (J → B) → (I → A)} {i : I} {W₁ W₂ : Set J}
    (h₁ : Determines f i W₁) (h₂ : Determines f i W₂) : Determines f i (W₁ ∩ W₂) := by
  classical
  rw [determines_iff] at h₁ h₂ ⊢
  intro x y hxy
  let z : J → B := fun j => if j ∈ W₁ then x j else y j
  have hxz : f x i = f z i := h₁ x z fun j hj => by simp [z, hj]
  have hzy : f z i = f y i := h₂ z y fun j hj => by
    by_cases hj1 : j ∈ W₁
    · simp [z, hj1, hxy j ⟨hj1, hj⟩]
    · simp [z, hj1]
  exact hxz.trans hzy

private theorem determines_finset_iInter [DecidableEq J] {f : (J → B) → (I → A)} {i : I}
    (S : Finset (Finset J)) (hSne : S.Nonempty)
    (hS : ∀ W ∈ S, Determines f i (W : Set J)) :
    Determines f i ((S.inf' hSne id : Finset J) : Set J) := by
  induction S using Finset.induction_on with
  | empty => simp at hSne
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using hS a (by simp)
    · rw [Finset.inf'_insert, Finset.coe_inter]
      · exact (hS a (by simp)).inter (ih hs fun W hW => hS W (by simp [hW]))
      · exact hs

/-- The input window `W_f(i)` of an output cell `i` is the smallest subset of input cells
determining `f_i`. Equivalently, it consists of the input cells `j` on which `f_i` genuinely
depends. -/
noncomputable def inputWindow [Fintype J] (f : (J → B) → (I → A)) (i : I) : Finset J := by
  classical
  exact Finset.univ.filter fun j =>
    ∃ x y : J → B, (∀ k ≠ j, x k = y k) ∧ f x i ≠ f y i

theorem mem_inputWindow_iff_exists_diff [Fintype J] (f : (J → B) → (I → A)) (i : I) (j : J) :
    j ∈ inputWindow f i ↔ ∃ x y : J → B, (∀ k ≠ j, x k = y k) ∧ f x i ≠ f y i := by
  classical
  simp [inputWindow]

/-- The input window `inputWindow f i` determines `f x i`. -/
theorem determines_inputWindow [Fintype J] (f : (J → B) → (I → A)) (i : I) :
    Determines f i (inputWindow f i : Set J) := by
  classical
  let S : Finset (Finset J) :=
    Finset.univ.filter fun W : Finset J => Determines f i (W : Set J)
  have hSne : S.Nonempty := ⟨Finset.univ, by simp [S]⟩
  let Wmin : Finset J := S.inf' hSne id
  have hWmin : Determines f i (Wmin : Set J) := by
    refine determines_finset_iInter S hSne fun W hW => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hW
    exact hW
  have hsub : Wmin ⊆ inputWindow f i := by
    intro j hj
    rw [mem_inputWindow_iff_exists_diff]
    by_contra hno
    have hW' : Determines f i ((Wmin.erase j : Finset J) : Set J) := by
      rw [determines_iff]
      intro x y hxy
      let z : J → B := Function.update y j (x j)
      have hxz : f x i = f z i := by
        refine (determines_iff f i (Wmin : Set J)).mp hWmin x z fun k hk => ?_
        by_cases hkj : k = j
        · subst hkj; simp [z]
        · dsimp [z]
          rw [Function.update_of_ne hkj]
          exact hxy k (Finset.mem_erase.mpr ⟨hkj, hk⟩)
      have hzy : f z i = f y i := by
        by_contra hne
        exact hno ⟨z, y, fun k hkj => Function.update_of_ne hkj _ _, hne⟩
      exact hxz.trans hzy
    have hW'mem : Wmin.erase j ∈ S := by
      simpa [S] using hW'
    have hle : Wmin ⊆ Wmin.erase j := Finset.inf'_le id hW'mem
    exact (Finset.mem_erase.mp (hle hj)).1 rfl
  exact hWmin.mono (Finset.coe_subset.mpr hsub)

/-- Any determining subset `W` of `J` contains `inputWindow f i`. -/
theorem inputWindow_subset_of_determines [Fintype J] {f : (J → B) → (I → A)} {i : I}
    {W : Finset J} (hW : Determines f i (W : Set J)) :
    inputWindow f i ⊆ W := by
  intro j hj
  rw [mem_inputWindow_iff_exists_diff] at hj
  rcases hj with ⟨x, y, hxy, hne⟩
  by_contra hjW
  exact hne ((determines_iff f i (W : Set J)).mp hW x y
    fun k hk => hxy k (fun hkj => hjW (hkj ▸ hk)))

/-- Characterization of well-definedness of input windows: `inputWindow f i` is the unique
minimum finset determining `f_i`. -/
theorem inputWindow_isLeast [Fintype J] (f : (J → B) → (I → A)) (i : I) :
    IsLeast {W : Finset J | Determines f i (W : Set J)} (inputWindow f i) :=
  ⟨determines_inputWindow f i, fun _ hW => inputWindow_subset_of_determines hW⟩

/-- `inputWindow f i` is empty iff `fun x => f x i` is constant. -/
theorem inputWindow_eq_empty_iff [Fintype J] (f : (J → B) → (I → A)) (i : I) :
    inputWindow f i = ∅ ↔ ∀ x y : J → B, f x i = f y i := by
  constructor
  · intro h x y
    exact (determines_iff f i (inputWindow f i : Set J)).mp (determines_inputWindow f i) x y
      (fun j hj => by simp [h] at hj)
  · intro h
    have h0 : Determines f i ((∅ : Finset J) : Set J) :=
      (determines_iff _ _ _).mpr fun x y _ => h x y
    exact Finset.subset_empty.mp (inputWindow_subset_of_determines h0)

/-- The dual window `W^f(j)` of an input cell `j` is the set of output cells whose input
window contains `j`. -/
noncomputable def dualWindow [Fintype I] [Fintype J]
    (f : (J → B) → (I → A)) (j : J) : Finset I := by
  classical
  exact Finset.univ.filter fun i => j ∈ inputWindow f i

@[simp]
theorem mem_dualWindow_iff [Fintype I] [Fintype J]
    (f : (J → B) → (I → A)) (j : J) (i : I) :
    i ∈ dualWindow f j ↔ j ∈ inputWindow f i := by
  classical
  simp [dualWindow]

/-- The joint input window `W_f(S)` of a set of output cells `S` is the set of input cells
visible by every cell in `S`. -/
noncomputable def jointInputWindow [Fintype J]
    (f : (J → B) → (I → A)) (S : Finset I) : Finset J := by
  classical
  exact Finset.univ.filter fun j => ∀ i ∈ S, j ∈ inputWindow f i

@[simp]
theorem mem_jointInputWindow_iff [Fintype J]
    (f : (J → B) → (I → A)) (S : Finset I) (j : J) :
    j ∈ jointInputWindow f S ↔ ∀ i ∈ S, j ∈ inputWindow f i := by
  classical
  simp [jointInputWindow]

theorem subset_dualWindow_iff_mem_jointInputWindow [Fintype I] [Fintype J]
    (f : (J → B) → (I → A)) (S : Finset I) (j : J) :
    S ⊆ dualWindow f j ↔ j ∈ jointInputWindow f S := by
  simp [Finset.subset_iff]

@[simp]
theorem jointInputWindow_singleton [Fintype J] (f : (J → B) → (I → A)) (i : I) :
    jointInputWindow f {i} = inputWindow f i := by
  ext j
  simp

theorem jointInputWindow_anti [Fintype J] (f : (J → B) → (I → A)) {S T : Finset I}
    (hST : S ⊆ T) : jointInputWindow f T ⊆ jointInputWindow f S := by
  intro j hj
  rw [mem_jointInputWindow_iff] at hj ⊢
  exact fun i hi => hj i (hST hi)

end Visibility

section ComplexAndGeneration

variable {I J A B : Type*}

/-- The communication complex `K_f` of `f : (J → B) → (I → A)` has nonempty faces `S ⊆ I`
whose output cells share at least one common visible input cell. -/
noncomputable def commComplex [Fintype J]
    (f : (J → B) → (I → A)) : PreAbstractSimplicialComplex I where
  faces := {S : Finset I | S.Nonempty ∧ (jointInputWindow f S).Nonempty}
  isRelLowerSet_faces := by
    intro S ⟨hSne, hWne⟩
    refine ⟨hSne, fun {T} hTS hTne => ⟨hTne, ?_⟩⟩
    exact hWne.mono (jointInputWindow_anti f hTS)

@[simp]
theorem mem_commComplex_iff [Fintype J] (f : (J → B) → (I → A)) (S : Finset I) :
    S ∈ commComplex f ↔ S.Nonempty ∧ (jointInputWindow f S).Nonempty :=
  Iff.rfl

/-- Characterization of the communication complex via dual windows: a nonempty set `S` is a face
of `K_f` iff it is contained in `dualWindow f j` for some `j`. -/
theorem mem_commComplex_iff_dualWindow [Fintype I] [Fintype J]
    (f : (J → B) → (I → A)) (S : Finset I) :
    S ∈ commComplex f ↔ S.Nonempty ∧ ∃ j : J, S ⊆ dualWindow f j := by
  simp [mem_commComplex_iff, Finset.Nonempty, subset_dualWindow_iff_mem_jointInputWindow]

/-- Every nonempty dual window belongs to `commComplex f`. -/
theorem dualWindow_mem_commComplex [Fintype I] [Fintype J]
    (f : (J → B) → (I → A)) {j : J} (hne : (dualWindow f j).Nonempty) :
    dualWindow f j ∈ commComplex f :=
  (mem_commComplex_iff_dualWindow f _).mpr ⟨hne, j, Finset.Subset.rfl⟩

/-- `commComplex f ≤ K` holds iff every nonempty dual window belongs to `K`. -/
theorem commComplex_le_iff [Fintype I] [Fintype J]
    (f : (J → B) → (I → A)) (K : PreAbstractSimplicialComplex I) :
    commComplex f ≤ K ↔ ∀ j : J, (dualWindow f j).Nonempty → dualWindow f j ∈ K := by
  constructor
  · intro hle j hne
    exact hle (dualWindow_mem_commComplex f hne)
  · intro h S hS
    rcases (mem_commComplex_iff_dualWindow f S).mp hS with ⟨hSne, j, hsub⟩
    exact (K.isRelLowerSet_faces (h j (hSne.mono hsub))).2 hsub hSne

/-- A function `f : (J → B) → (I → A)` generates `L` when its range equals `L`. -/
def GeneratesFun (f : (J → B) → (I → A)) (L : Set (I → A)) : Prop :=
  Set.range f = L

theorem generatesFun_iff (f : (J → B) → (I → A)) (L : Set (I → A)) :
    GeneratesFun f L ↔ Set.range f = L := by
  rw [GeneratesFun]

/-- A simplicial complex `K` over `I` generates `L ⊆ A^I` if there exist finite sets `B`, `J`
and a function `f : (J → B) → (I → A)` generating `L` with `commComplex f ≤ K`. -/
def Generates (K : PreAbstractSimplicialComplex I) (L : Set (I → A)) : Prop :=
  ∃ (B J : Type) (_ : Fintype B) (_ : Fintype J) (f : (J → B) → (I → A)),
    GeneratesFun f L ∧ commComplex f ≤ K

theorem generates_iff (K : PreAbstractSimplicialComplex I) (L : Set (I → A)) :
    Generates K L ↔
      ∃ (B J : Type) (_ : Fintype B) (_ : Fintype J) (f : (J → B) → (I → A)),
        GeneratesFun f L ∧ commComplex f ≤ K := by
  rw [Generates]

private theorem commComplex_reindex {I A B J B' J' : Type*} [Fintype J] [Fintype J']
    (eB : B ≃ B') (eJ : J ≃ J') (f : (J' → B') → (I → A)) :
    commComplex (fun x : J → B => f (fun j' => eB (x (eJ.symm j')))) = commComplex f := by
  let g : (J → B) → (I → A) := fun x => f (fun j' => eB (x (eJ.symm j')))
  have hwin : ∀ i, inputWindow g i = (inputWindow f i).map eJ.symm.toEmbedding := by
    intro i
    ext j
    simp only [mem_inputWindow_iff_exists_diff, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, y, hxy, hne⟩
      refine ⟨eJ j, ?_, eJ.symm_apply_apply j⟩
      refine ⟨fun j' => eB (x (eJ.symm j')), fun j' => eB (y (eJ.symm j')), ?_, hne⟩
      intro k' hk'
      have hkj : eJ.symm k' ≠ j := fun h => hk' (by simp [← h])
      exact congrArg eB (hxy _ hkj)
    · rintro ⟨j', ⟨x', y', hx'y', hne⟩, rfl⟩
      refine ⟨fun k => eB.symm (x' (eJ k)), fun k => eB.symm (y' (eJ k)), ?_, ?_⟩
      · intro k hkj
        refine congrArg eB.symm (hx'y' (eJ k) fun h => hkj (eJ.injective ?_))
        exact h.trans (eJ.apply_symm_apply j').symm
      · simpa [g] using hne
  refine SetLike.ext fun S => ?_
  rw [mem_commComplex_iff, mem_commComplex_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨eJ j, ?_⟩
    rw [mem_jointInputWindow_iff] at hj ⊢
    intro i hi
    have hmem : j ∈ (inputWindow f i).map eJ.symm.toEmbedding := hwin i ▸ hj i hi
    rcases Finset.mem_map.mp hmem with ⟨j', hj', heq⟩
    have hjeq : eJ j = j' := by rw [← heq, Equiv.coe_toEmbedding, eJ.apply_symm_apply]
    rwa [hjeq]
  · rintro ⟨j', hj'⟩
    refine ⟨eJ.symm j', ?_⟩
    rw [mem_jointInputWindow_iff] at hj' ⊢
    intro i hi
    rw [hwin i, Finset.mem_map]
    exact ⟨j', hj' i hi, rfl⟩

/-- Any generating function `f : (J → B) → (I → A)` over arbitrary-universe finite types with
`commComplex f ≤ K` witnesses `Generates K L`. -/
theorem Generates.of_finite {B : Type*} {J : Type*} [Finite B] [Finite J]
    {K : PreAbstractSimplicialComplex I} {L : Set (I → A)}
    (f : (J → B) → (I → A)) (hgen : GeneratesFun f L)
    (hK : ∀ [Fintype J], commComplex f ≤ K) :
    Generates K L := by
  have : Fintype B := Fintype.ofFinite B
  have : Fintype J := Fintype.ofFinite J
  let nB := Fintype.card B
  let nJ := Fintype.card J
  let eB : Fin nB ≃ B := (Fintype.equivFin B).symm
  let eJ : Fin nJ ≃ J := (Fintype.equivFin J).symm
  let g : (Fin nJ → Fin nB) → (I → A) := fun x => f (fun j => eB (x (eJ.symm j)))
  rw [generates_iff]
  refine ⟨Fin nB, Fin nJ, inferInstance, inferInstance, g, ?_, ?_⟩
  · rw [generatesFun_iff] at hgen ⊢
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact hgen ▸ Set.mem_range_self _
    · intro hy
      rw [← hgen] at hy
      rcases hy with ⟨x, rfl⟩
      refine ⟨fun k => eB.symm (x (eJ k)), ?_⟩
      simp [g]
  · simpa [g, commComplex_reindex eB eJ f] using hK

theorem Generates.mono {K K' : PreAbstractSimplicialComplex I} {L : Set (I → A)}
    (hKK' : K ≤ K') (h : Generates K L) : Generates K' L := by
  rw [generates_iff] at h ⊢
  rcases h with ⟨B, J, hB, hJ, f, hf, hK⟩
  exact ⟨B, J, hB, hJ, f, hf, hK.trans hKK'⟩

/-- Pushforward `f_*(K)` of a simplicial complex `K` over `J` under `f : (J → B) → (I → A)`. -/
noncomputable def mapComplex [DecidableEq I] [Fintype I] [Fintype J]
    (f : (J → B) → (I → A)) (K : PreAbstractSimplicialComplex J) :
    PreAbstractSimplicialComplex I where
  faces := {T : Finset I | T.Nonempty ∧ ∃ S ∈ K, T ⊆ S.biUnion (dualWindow f)}
  isRelLowerSet_faces := by
    intro T ⟨hTne, S, hSK, hsub⟩
    exact ⟨hTne, fun {T'} hT'sub hT'ne => ⟨hT'ne, S, hSK, hT'sub.trans hsub⟩⟩

@[simp]
theorem mem_mapComplex_iff [DecidableEq I] [Fintype I] [Fintype J]
    (f : (J → B) → (I → A)) (K : PreAbstractSimplicialComplex J) (T : Finset I) :
    T ∈ mapComplex f K ↔ T.Nonempty ∧ ∃ S ∈ K, T ⊆ S.biUnion (dualWindow f) :=
  Iff.rfl

theorem mapComplex_mono [DecidableEq I] [Fintype I] [Fintype J]
    (f : (J → B) → (I → A)) {K K' : PreAbstractSimplicialComplex J} (h : K ≤ K') :
    mapComplex f K ≤ mapComplex f K' := by
  intro T hT
  rcases (mem_mapComplex_iff f K T).mp hT with ⟨hTne, S, hSK, hsub⟩
  exact (mem_mapComplex_iff f K' T).mpr ⟨hTne, S, h hSK, hsub⟩

/-- Restriction `K|_J` of a simplicial complex `K` over `I` to a subset `J ⊆ I`, viewed as a
complex over the subtype `↥J`. -/
def restrictComplex (K : PreAbstractSimplicialComplex I) (J : Set I) :
    PreAbstractSimplicialComplex J where
  faces := {σ : Finset J | σ.map (Function.Embedding.subtype (· ∈ J)) ∈ K}
  isRelLowerSet_faces := by
    intro σ hσ
    refine ⟨Finset.map_nonempty.mp (K.isRelLowerSet_faces hσ).1, fun {τ} hτσ hτne => ?_⟩
    exact (K.isRelLowerSet_faces hσ).2
      (Finset.map_subset_map.mpr hτσ) hτne.map

@[simp]
theorem mem_restrictComplex_iff (K : PreAbstractSimplicialComplex I) (J : Set I)
    (σ : Finset J) :
    σ ∈ restrictComplex K J ↔ σ.map (Function.Embedding.subtype (· ∈ J)) ∈ K :=
  Iff.rfl

/-- Projection `π_J(L)` of a language `L ⊆ A^I` onto coordinate subset `J ⊆ I`. -/
def projLang (J : Set I) (L : Set (I → A)) : Set (J → A) :=
  (fun x : I → A => x ∘ Subtype.val) '' L

@[simp]
theorem mem_projLang_iff (J : Set I) (L : Set (I → A)) (y : J → A) :
    y ∈ projLang J L ↔ ∃ x ∈ L, x ∘ Subtype.val = y :=
  Iff.rfl

end ComplexAndGeneration

section PartialInputs

variable {I J A B : Type*}

/-- A total input `x : J → B` extends a partial input `α : J → Option B` when it agrees with
`α` wherever `α` is defined. -/
def Extends (x : J → B) (α : J → Option B) : Prop :=
  ∀ j b, α j = some b → x j = b

theorem extends_iff (x : J → B) (α : J → Option B) :
    Extends x α ↔ ∀ j b, α j = some b → x j = b := by
  rw [Extends]

/-- Restriction of a partial input `α : J → Option B` to a subset `E ⊆ J`. -/
noncomputable def restrictPartial (α : J → Option B) (E : Set J) : J → Option B := by
  classical
  exact fun j => if j ∈ E then α j else none

@[simp]
theorem restrictPartial_apply (α : J → Option B) (E : Set J) (j : J)
    [Decidable (j ∈ E)] :
    restrictPartial α E j = if j ∈ E then α j else none := by
  classical
  simp [restrictPartial]

/-- View a total input `x : J → B` restricted to `E ⊆ J` as a partial input. -/
noncomputable def toPartial (x : J → B) (E : Set J) : J → Option B :=
  restrictPartial (fun j => some (x j)) E

theorem extends_restrictPartial {x : J → B} {α : J → Option B} {E : Set J}
    (h : Extends x α) : Extends x (restrictPartial α E) := by
  classical
  rw [extends_iff] at h ⊢
  intro j b hj
  rw [restrictPartial_apply] at hj
  split_ifs at hj
  · exact h j b hj

theorem extends_toPartial (x : J → B) (E : Set J) : Extends x (toPartial x E) := by
  classical
  rw [extends_iff]
  intro j b hj
  rw [toPartial, restrictPartial_apply] at hj
  split_ifs at hj
  · exact Option.some.inj hj

/-- Partial input `α` forces output cell `i` to take value `a` under `f` when every total
extension `x` of `α` satisfies `f x i = a`. -/
def Forces (f : (J → B) → (I → A)) (α : J → Option B) (i : I) (a : A) : Prop :=
  ∀ x : J → B, Extends x α → f x i = a

theorem forces_iff (f : (J → B) → (I → A)) (α : J → Option B) (i : I) (a : A) :
    Forces f α i a ↔ ∀ x : J → B, Extends x α → f x i = a := by
  rw [Forces]

theorem Forces.mono {f : (J → B) → (I → A)} {α β : J → Option B} {i : I} {a : A}
    (hext : ∀ x : J → B, Extends x β → Extends x α) (h : Forces f α i a) :
    Forces f β i a := by
  rw [forces_iff] at h ⊢
  exact fun x hx => h x (hext x hx)

/-- If `α` forces `f_i = a`, then `α|_{W_f(i)}` already forces `f_i = a`. -/
theorem Forces.of_restrict_inputWindow [Fintype J] {f : (J → B) → (I → A)}
    {α : J → Option B} {i : I} {a : A} (h : Forces f α i a) :
    Forces f (restrictPartial α (inputWindow f i : Set J)) i a := by
  classical
  rw [forces_iff] at h ⊢
  intro x hx
  let y : J → B := fun j => (α j).getD (x j)
  have hyα : Extends y α := by
    rw [extends_iff]
    intro j b hjb
    simp [y, hjb]
  have hyx : ∀ j ∈ (inputWindow f i : Set J), y j = x j := by
    intro j hj
    cases hα : α j with
    | none => simp [y, hα]
    | some b =>
      have hxb : x j = b := (extends_iff _ _).mp hx j b (by simp [hj, hα])
      simp [y, hα, hxb]
  exact ((determines_iff _ _ _).mp (determines_inputWindow f i) x y
    fun j hj => (hyx j hj).symm).trans (h y hyα)

end PartialInputs

end Papers.arxiv_2511_21226
end
