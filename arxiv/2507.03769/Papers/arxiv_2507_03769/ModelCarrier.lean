module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Fuchs, Alexandre Kirillov,
   "Representations of the group of two-diagonal triangular matrices", arXiv:2507.03769,
   https://arxiv.org/abs/2507.03769v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03769.StabilizerAssignment

import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Flock Parameter Bijections, Character Support Equivalence, and Global Model Carrier

This module formalizes the flock parameter bijections, `oddBlockStarts` combinatorics, character
support equivalence, and global model representations of Sections 5.1–5.2 and 5.4–5.5 in Fuchs and
Kirillov's construction of a model for `TD_n(Fq) = G_n` in Lean with standard Lean axioms:

1. **Flock parameter bijections and `oddBlockStarts` combinatorics**: characterizes `y` with
   `yZeroComposition y ∈ Fl.carrier`, proves `yZeroComposition_modelCoeffB_mem_flock_carrier`,
   constructs `modelCoeffEquivOfNeSingletonZero` (`I ≠ {⟨0, hn⟩}`) and
   `modelCoeffEquivSingletonZero` (`I = {⟨0, hn⟩}`), defines `oddBlockStarts P`, and proves
   carrier invariance of `oddBlockStarts`, `oddBlockStarts P ∩ sparsePlus I = activeAlphas hn I`
   (`I ≠ ∅`, `I ≠ {⟨0, hn⟩}`), `orbitHalfDim P + (oddBlockStarts P ∩ sparseMinus I).card =
   (sparseMinus I).card`, and membership in `I` of positive even offsets of odd blocks.
2. **Character support condition via `coadjointXShift`**: proves `stabilizerAdjCondition I B α ↔
   (∀ j ∈ sparseMinus I, α j = 0) ∧ coadjointXShift α B = 0` for valid `(A, B)`, reducing for
   `B = modelCoeffB hn hI u v` and `P = yZeroComposition B` to vanishing on
   `oddBlockStarts P ∩ sparseMinus I` together with `coadjointXShift α B = 0`.
3. **Global model representations on `TwoDiagonalGroup n Fq`**: proves unique sparse-container
   membership `existsUnique_sparse_container_of_conjClassIn`, constructs
   `conjClassesInMSetEquivSigmaParams`, `mClassStabilizerChar`, `mClassIndFDRep`,
   `twoDiagonalModelRep`, `twoDiagonalModelFDRep`, `twoDiagonalModelCocycle`, and
   `twoDiagonalTwistedModelRep`, proves their equivalence and character equality, and establishes
   explicit character formulas for `mClassIndFDRep` and `twoDiagonalModelRep` at `elem α β`.

## Main declarations (in namespace `Papers.arxiv_2507_03769`)

- `yZeroComposition_zero`, `yZeroComposition_eq_ones_iff`,
  `yZeroComposition_mem_flock_carrier_iff`, `yZeroComposition_modelCoeffB_mem_flock_carrier`,
  `modelCoeffEquivOfNeSingletonZero`, `modelCoeffEquivSingletonZero`
- `oddBlockStarts`, `card_oddBlockStarts`, `oddBlockStarts_eq_tail_of_mem_carrier`,
  `oddBlockStarts_eq_head_of_mem_carrier`, `oddBlockStarts_inter_sparsePlus_eq_activeAlphas`,
  `orbitHalfDim_add_card_oddBlockStarts_inter_sparseMinus`,
  `embedding_two_mul_mem_sparse_of_mem_flock_carrier`
- `stabilizerAdjCondition_iff_coadjointXShift_eq_zero`, `stabilizerAdjCondition_modelCoeffB_iff`
- `existsUnique_sparse_container_of_conjClassIn`, `mClassContainerSet`,
  `conjClassesInMSetEquivSigmaParams`, `mClassStabilizerChar`, `mClassIndFDRep`,
  `twoDiagonalModelRep`, `twoDiagonalModelFDRep`, `twoDiagonalModelFDRepEquiv`,
  `twoDiagonalModelCocycle`, `twoDiagonalTwistedModelRep`,
  `character_twoDiagonalTwistedModelRep_eq_modelRep`, `nonempty_equiv_twoDiagonalTwistedModelRep`,
  `character_mClassIndFDRep_elem`, `flockOrbitCharTerm`, `character_twoDiagonalModelRep_elem`,
  `character_twoDiagonalModelFDRep_elem`

## Source correspondence

- `twodiagonal5new.tex` (`arXiv:2507.03769v1`): Sections 5.1–5.2
  (lines 1154–1184), Sections 5.4.1–5.4.2 (lines 1752–1899, eq. (11)), and Sections 5.5.1–5.5.3
  (lines 1900–1935, eqs. (10)–(13)).

## Formalization Notes

None in the material formalized in this module.
-/

public section

open CategoryTheory

namespace Papers.arxiv_2507_03769

/-! ### 1. Flock Parameter Bijections and `oddBlockStarts` Combinatorics -/

private lemma mem_ones_boundaries {n : ℕ} (x : Fin (n + 1)) :
    x ∈ (Composition.ones n).boundaries := by
  rw [mem_boundaries_iff_sizeUpTo]
  exact ⟨x.1, by simp; omega,
    by simp [Composition.sizeUpTo, Nat.min_eq_left (Nat.le_of_lt_succ x.2)]⟩

/-- The zero `y`-coordinate vector yields the all-ones ordered partition `Composition.ones n`. -/
@[simp]
theorem yZeroComposition_zero {n : ℕ} {K : Type*} [CommRing K] :
    yZeroComposition (0 : Fin (n - 1) → K) = Composition.ones n := by
  rw [yZeroComposition_eq_iff]
  exact fun _ ↦ ⟨fun _ ↦ mem_ones_boundaries _, fun _ ↦ rfl⟩

/-- `yZeroComposition y` equals `Composition.ones n` if and only if `y = 0`. -/
@[simp]
theorem yZeroComposition_eq_ones_iff {n : ℕ} {K : Type*} [CommRing K] (y : Fin (n - 1) → K) :
    yZeroComposition y = Composition.ones n ↔ y = 0 := by
  rw [yZeroComposition_eq_iff]
  exact ⟨fun h ↦ funext fun j ↦ (h j).mpr (mem_ones_boundaries _),
    fun hy j ↦ ⟨fun _ ↦ mem_ones_boundaries _, fun _ ↦ by simp [hy]⟩⟩

private lemma compositionRefines_iff_interior {n : ℕ} (P₁ P₂ : Composition n) :
    CompositionRefines P₁ P₂ ↔ ∀ j : Fin (n - 1),
      (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) ∈ P₁.boundaries →
        (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) ∈ P₂.boundaries := by
  rw [compositionRefines_iff_boundaries_subset]
  refine ⟨fun h j hj ↦ h hj, fun h x hx ↦ ?_⟩
  by_cases hx0 : x = 0
  · subst hx0; exact P₂.toCompositionAsSet.zero_mem
  · by_cases hxl : x = Fin.last n
    · subst hxl; exact P₂.toCompositionAsSet.getLast_mem
    · have hx1 : 0 < x.1 := Nat.pos_of_ne_zero fun he ↦ hx0 (Fin.ext he)
      have hxn : x.1 < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ x.2) fun he ↦ hxl (Fin.ext he)
      have hxj : x = ⟨(⟨x.1 - 1, by omega⟩ : Fin (n - 1)).1 + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hxj] at hx ⊢; exact h ⟨x.1 - 1, by omega⟩ hx

/-- Characterization of `y : Fin (n - 1) → K` whose `yZeroComposition y` belongs to the flock
  carrier attached to sparse `I`: `y` is nonzero on `nonUnderlinedBetas hn I` and vanishes outside
  `nonUnderlinedBetas hn I ∪ underlinedBetas hn I`. -/
theorem yZeroComposition_mem_flock_carrier_iff {n : ℕ} {K : Type*} [CommRing K]
    {I : Finset (Fin n)} (hn : 1 ≤ n) (hI : IsSparseSubset n I) (y : Fin (n - 1) → K) :
    yZeroComposition y ∈ ((flockContainerEquiv hn).symm ⟨I, hI⟩).carrier ↔
      (∀ j ∈ nonUnderlinedBetas hn I, y j ≠ 0) ∧
        (∀ j ∉ nonUnderlinedBetas hn I ∪ underlinedBetas hn I, y j = 0) := by
  let Fl := (flockContainerEquiv hn).symm ⟨I, hI⟩
  have hFl : (flockContainerEquiv hn Fl).1 = I :=
    congrArg Subtype.val ((flockContainerEquiv hn).apply_symm_apply ⟨I, hI⟩)
  change yZeroComposition y ∈ Fl.carrier ↔ _
  rw [Flock.mem_carrier_iff, compositionRefines_iff_interior, compositionRefines_iff_interior]
  refine ⟨fun ⟨hH, hT⟩ ↦ ⟨fun j hj hy0 ↦ ?_, fun j hj ↦ ?_⟩,
    fun ⟨hnz, hz⟩ ↦ ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩⟩
  · rw [← hFl, mem_nonUnderlinedBetas_flockContainerEquiv_iff] at hj
    exact hj (hT j ((mem_boundaries_yZeroComposition_iff y j).mpr hy0))
  · rw [← hFl, mem_union_betas_flockContainerEquiv_iff, not_not] at hj
    exact (mem_boundaries_yZeroComposition_iff y j).mp (hH j hj)
  · refine (mem_boundaries_yZeroComposition_iff y j).mpr (hz j ?_)
    rw [← hFl, mem_union_betas_flockContainerEquiv_iff]; exact fun hnot ↦ hnot hj
  · by_contra hnot
    have hj_mem : j ∈ nonUnderlinedBetas hn I := by
      rw [← hFl, mem_nonUnderlinedBetas_flockContainerEquiv_iff]; exact hnot
    exact hnz j hj_mem ((mem_boundaries_yZeroComposition_iff y j).mp hj)

/-- For `1 ≤ n` and any sparse subset `I ⊆ Fin n`, the ordered partition
  `yZeroComposition (modelCoeffB hn hI u v)` belongs to the carrier of the flock corresponding to
  `I`. -/
theorem yZeroComposition_modelCoeffB_mem_flock_carrier {n : ℕ} {Fq : Type*} [Field Fq]
    {I : Finset (Fin n)} (hn : 1 ≤ n) (hI : IsSparseSubset n I) (u : I → Fqˣ)
    (v : Fin (bInvariantCount I) → Fq) :
    yZeroComposition (modelCoeffB hn hI u v) ∈
      ((flockContainerEquiv hn).symm ⟨I, hI⟩).carrier := by
  rw [yZeroComposition_mem_flock_carrier_iff hn hI]
  exact ⟨fun _ hj ↦ modelCoeffB_ne_zero_of_mem_nonUnderlinedBetas hn hI u v hj,
    fun _ hj ↦ modelCoeffB_eq_zero_of_notMem hn hI u v hj⟩

/-- Explicit parameter bijection when `I ≠ {⟨0, hn⟩}` between class invariants
  `(I → Fqˣ) × (Fin (bInvariantCount I) → Fq)` and pairs `(y, w)` with
  `yZeroComposition y ∈ Fl.carrier` and `w : activeAlphas hn I → Fq`. -/
noncomputable def modelCoeffEquivOfNeSingletonZero {n : ℕ} {Fq : Type*} [Field Fq]
    {I : Finset (Fin n)} (hn : 1 ≤ n) (hI : IsSparseSubset n I) (hI_ne : I ≠ {⟨0, hn⟩}) :
    ((I → Fqˣ) × (Fin (bInvariantCount I) → Fq)) ≃
      ({y : Fin (n - 1) → Fq //
          yZeroComposition y ∈ ((flockContainerEquiv hn).symm ⟨I, hI⟩).carrier} ×
        (activeAlphas hn I → Fq)) where
  toFun uv := (⟨modelCoeffB hn hI uv.1 uv.2,
      yZeroComposition_modelCoeffB_mem_flock_carrier hn hI uv.1 uv.2⟩,
    fun i ↦ modelCoeffA hn hI uv.1 uv.2 i.1)
  invFun yw :=
    let eU := nonUnderlinedBetaEquivI hn hI hI_ne
    have hy := (yZeroComposition_mem_flock_carrier_iff hn hI yw.1.1).mp yw.1.2
    (fun i ↦ Units.mk0 (yw.1.1 (eU.symm i).1) (hy.1 _ (eU.symm i).2),
      fun k ↦ match (bInvSplitEquiv hn hI).symm k with
        | Sum.inl j => yw.1.1 j.1
        | Sum.inr i => yw.2 i)
  left_inv := fun ⟨u, v⟩ ↦ by
    refine Prod.ext (funext fun i ↦ Units.ext ?_) (funext fun k ↦ ?_)
    · dsimp only [Units.val_mk0]
      let eU := nonUnderlinedBetaEquivI hn hI hI_ne
      rw [modelCoeffB_of_mem_nonUnderlinedBetas hn hI u v (eU.symm i).2]
      change (u (eU (eU.symm i)) : Fq) = (u i : Fq); rw [eU.apply_symm_apply]
    · dsimp only; rcases hs : (bInvSplitEquiv hn hI).symm k with j | i <;> dsimp only
      · rw [modelCoeffB_of_mem_underlinedBetas hn hI u v j.2,
          ((bInvSplitEquiv hn hI).symm_apply_eq.mp hs).symm]
      · rw [modelCoeffA_of_mem_activeAlphas hn hI u v i.2,
          ((bInvSplitEquiv hn hI).symm_apply_eq.mp hs).symm]
  right_inv := fun ⟨⟨y, hy_mem⟩, w⟩ ↦ by
    have hy := (yZeroComposition_mem_flock_carrier_iff hn hI y).mp hy_mem
    refine Prod.ext (Subtype.ext (funext fun j ↦ ?_)) (funext fun i ↦ ?_)
    · dsimp only
      by_cases hj1 : j ∈ nonUnderlinedBetas hn I
      · rw [modelCoeffB_of_mem_nonUnderlinedBetas hn hI _ _ hj1]; dsimp only [Units.val_mk0]
        let eU := nonUnderlinedBetaEquivI hn hI hI_ne
        change y (eU.symm (eU ⟨j, hj1⟩)).1 = y j; rw [eU.symm_apply_apply]
      · by_cases hj2 : j ∈ underlinedBetas hn I
        · rw [modelCoeffB_of_mem_underlinedBetas hn hI _ _ hj2, Equiv.symm_apply_apply]
        · have hnot : j ∉ nonUnderlinedBetas hn I ∪ underlinedBetas hn I := by simp [hj1, hj2]
          rw [modelCoeffB_eq_zero_of_notMem hn hI _ _ hnot, hy.2 j hnot]
    · dsimp only; rw [modelCoeffA_of_mem_activeAlphas hn hI _ _ i.2, Equiv.symm_apply_apply]

@[simp]
theorem modelCoeffEquivOfNeSingletonZero_fst_coe {n : ℕ} {Fq : Type*} [Field Fq]
    {I : Finset (Fin n)} (hn : 1 ≤ n) (hI : IsSparseSubset n I) (hI_ne : I ≠ {⟨0, hn⟩})
    (uv : (I → Fqˣ) × (Fin (bInvariantCount I) → Fq)) :
    ((modelCoeffEquivOfNeSingletonZero hn hI hI_ne uv).1 : Fin (n - 1) → Fq) =
      modelCoeffB hn hI uv.1 uv.2 := by rfl

@[simp]
theorem modelCoeffEquivOfNeSingletonZero_snd_apply {n : ℕ} {Fq : Type*} [Field Fq]
    {I : Finset (Fin n)} (hn : 1 ≤ n) (hI : IsSparseSubset n I) (hI_ne : I ≠ {⟨0, hn⟩})
    (uv : (I → Fqˣ) × (Fin (bInvariantCount I) → Fq)) (i : activeAlphas hn I) :
    (modelCoeffEquivOfNeSingletonZero hn hI hI_ne uv).2 i =
      modelCoeffA hn hI uv.1 uv.2 i.1 := by rfl

/-- Explicit parameter bijection when `I = {⟨0, hn⟩}` between class invariants
  `({⟨0, hn⟩} → Fqˣ) × (Fin (bInvariantCount {⟨0, hn⟩}) → Fq)` and
  `Fqˣ × (activeAlphas hn {⟨0, hn⟩} → Fq)` (while `modelCoeffB = 0`). -/
noncomputable def modelCoeffEquivSingletonZero {n : ℕ} {Fq : Type*} [Field Fq] (hn : 1 ≤ n) :
    ((({⟨0, hn⟩} : Finset (Fin n)) → Fqˣ) ×
      (Fin (bInvariantCount ({⟨0, hn⟩} : Finset (Fin n))) → Fq)) ≃
      (Fqˣ × (activeAlphas hn ({⟨0, hn⟩} : Finset (Fin n)) → Fq)) where
  toFun uv := (uv.1 ⟨⟨0, hn⟩, Finset.mem_singleton_self _⟩,
    fun i ↦ modelCoeffA hn (isSparseSubset_singleton ⟨0, hn⟩) uv.1 uv.2 i.1)
  invFun uw := (fun _ ↦ uw.1,
    fun k ↦ match (bInvSplitEquiv hn (isSparseSubset_singleton ⟨0, hn⟩)).symm k with
      | Sum.inl j => False.elim (by simpa using j.2)
      | Sum.inr i => uw.2 i)
  left_inv := fun ⟨u, v⟩ ↦ by
    refine Prod.ext (funext fun x ↦ ?_) (funext fun k ↦ ?_)
    · rw [show x = ⟨⟨0, hn⟩, Finset.mem_singleton_self _⟩ from
        Subtype.ext (Finset.mem_singleton.mp x.2)]
    · dsimp only
      rcases hs : (bInvSplitEquiv hn (isSparseSubset_singleton ⟨0, hn⟩)).symm k with j | i
      · exact False.elim (by simpa using j.2)
      · dsimp only
        rw [modelCoeffA_of_mem_activeAlphas hn _ u v i.2,
          ((bInvSplitEquiv hn _).symm_apply_eq.mp hs).symm]
  right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun i ↦ by
    dsimp only; rw [modelCoeffA_of_mem_activeAlphas hn _ _ _ i.2, Equiv.symm_apply_apply])

@[simp]
theorem modelCoeffEquivSingletonZero_fst {n : ℕ} {Fq : Type*} [Field Fq] (hn : 1 ≤ n)
    (uv : (({⟨0, hn⟩} : Finset (Fin n)) → Fqˣ) ×
      (Fin (bInvariantCount ({⟨0, hn⟩} : Finset (Fin n))) → Fq)) :
    (modelCoeffEquivSingletonZero hn uv).1 = uv.1 ⟨⟨0, hn⟩, Finset.mem_singleton_self _⟩ := by rfl

@[simp]
theorem modelCoeffEquivSingletonZero_snd_apply {n : ℕ} {Fq : Type*} [Field Fq] (hn : 1 ≤ n)
    (uv : (({⟨0, hn⟩} : Finset (Fin n)) → Fqˣ) ×
      (Fin (bInvariantCount ({⟨0, hn⟩} : Finset (Fin n))) → Fq))
    (i : activeAlphas hn ({⟨0, hn⟩} : Finset (Fin n))) :
    (modelCoeffEquivSingletonZero hn uv).2 i =
      modelCoeffA hn (isSparseSubset_singleton ⟨0, hn⟩) uv.1 uv.2 i.1 := by rfl

/-- Finset of initial indices `P.embedding r ⟨0, _⟩ : Fin n` of all odd-sized blocks `r` of an
  ordered partition `P : Composition n`. -/
def oddBlockStarts {n : ℕ} (P : Composition n) : Finset (Fin n) :=
  ((Finset.univ : Finset (Fin P.length)).filter (fun r ↦ Odd (P.blocksFun r))).image
    (fun r ↦ P.embedding r ⟨0, P.one_le_blocksFun r⟩)

/-- Unfolding identity for `oddBlockStarts`. -/
theorem oddBlockStarts_def {n : ℕ} (P : Composition n) :
    oddBlockStarts P =
      ((Finset.univ : Finset (Fin P.length)).filter (fun r ↦ Odd (P.blocksFun r))).image
        (fun r ↦ P.embedding r ⟨0, P.one_le_blocksFun r⟩) := by rfl

/-- Membership characterization for `oddBlockStarts P`. -/
@[simp, grind =]
theorem mem_oddBlockStarts_iff {n : ℕ} {P : Composition n} {i : Fin n} :
    i ∈ oddBlockStarts P ↔
      ∃ r : Fin P.length, Odd (P.blocksFun r) ∧ P.embedding r ⟨0, P.one_le_blocksFun r⟩ = i := by
  simp [oddBlockStarts]

private lemma embedding_zero_injective {n : ℕ} (P : Composition n) :
    Function.Injective (fun r : Fin P.length ↦ P.embedding r ⟨0, P.one_le_blocksFun r⟩) := by
  intro r₁ r₂ h
  have heq : P.blocksFinEquiv ⟨r₁, ⟨0, P.one_le_blocksFun r₁⟩⟩ =
      P.blocksFinEquiv ⟨r₂, ⟨0, P.one_le_blocksFun r₂⟩⟩ := h
  exact congrArg Sigma.fst (P.blocksFinEquiv.injective heq)

/-- Block-coordinate membership test for `oddBlockStarts P`. -/
theorem embedding_mem_oddBlockStarts_iff {n : ℕ} (P : Composition n) (r : Fin P.length)
    (k : Fin (P.blocksFun r)) :
    P.embedding r k ∈ oddBlockStarts P ↔ Odd (P.blocksFun r) ∧ k.1 = 0 := by
  rw [mem_oddBlockStarts_iff]
  refine ⟨fun ⟨r', hr', heq⟩ ↦ ?_,
    fun ⟨hr, hk0⟩ ↦ ⟨r, hr, congrArg (P.embedding r) (Fin.ext hk0.symm)⟩⟩
  have hsig : (⟨r', ⟨0, P.one_le_blocksFun r'⟩⟩ : Σ s : Fin P.length, Fin (P.blocksFun s)) =
      ⟨r, k⟩ := P.blocksFinEquiv.injective heq
  cases hsig; exact ⟨hr', rfl⟩

/-- The cardinality of `oddBlockStarts P` equals `oddPartCount P`. -/
@[simp]
theorem card_oddBlockStarts {n : ℕ} (P : Composition n) :
    (oddBlockStarts P).card = oddPartCount P := by
  rw [oddBlockStarts_def, Finset.card_image_of_injective _ (embedding_zero_injective P),
    oddPartCount_def]
  conv_rhs => rw [← P.ofFn_blocksFun, List.countP_ofFn]
  simp only [decide_eq_true_eq]

/-- `(oddBlockStarts P).card` equals `n - 2 * orbitHalfDim P`. -/
theorem card_oddBlockStarts_eq_sub_two_mul_orbitHalfDim {n : ℕ} (P : Composition n) :
    (oddBlockStarts P).card = n - 2 * orbitHalfDim P := by
  rw [card_oddBlockStarts]; have := two_mul_orbitHalfDim P; have := oddPartCount_le P; omega

/-- For `Composition.ones n`, every index in `Fin n` is an odd-block start. -/
@[simp]
theorem oddBlockStarts_ones (n : ℕ) : oddBlockStarts (Composition.ones n) = Finset.univ :=
  Finset.eq_univ_of_card _ (by simp)

private lemma flock_tail_blocks_mem {n : ℕ} (Fl : Flock n) :
    ∀ x ∈ Fl.tail.blocks, x = 1 ∨ x = 2 ∨ x = 3 := by
  rcases Fl with F | F
  · simp only [Flock.tail_inl]
    exact fun x hx ↦ (F.isEvenFlockTail x hx).elim Or.inl (Or.inr ∘ Or.inl)
  · simp only [Flock.tail_inr]; intro x hx
    rcases (isOddFlockTail_iff F.tail).mp F.isOddFlockTail with h1 | ⟨_, a, rest, hblk, hrest⟩
    · rw [congrArg Composition.blocks h1] at hx; exact Or.inl (List.eq_of_mem_replicate hx)
    · rw [hblk, List.mem_append, List.mem_cons] at hx
      rcases hx with ha | rfl | hr
      · exact Or.inl (List.eq_of_mem_replicate ha)
      · exact Or.inr (Or.inr rfl)
      · exact (hrest x hr).elim Or.inl (Or.inr ∘ Or.inl)

private lemma flock_tail_boundary_notMem_head {n : ℕ} (Fl : Flock n) :
    ∀ (q : Fin Fl.tail.length),
      Fl.tail.boundary q.castSucc ∉ Fl.head.boundaries → Fl.tail.blocksFun q = 2 := by
  generalize hT : Fl.tail = T, hH : Fl.head = H
  rcases Fl with F | F
  · rw [Flock.tail_inl] at hT; rw [Flock.head_inl] at hH; subst hT hH; intro q hq
    rw [EvenFlock.head_def, evenToHead_boundary_castSucc_mem_iff F.isEvenFlockTail] at hq
    push Not at hq; exact (F.isEvenFlockTail _ (F.tail.blocksFun_mem_blocks q)).resolve_left hq.1
  · rw [Flock.tail_inr] at hT; rw [Flock.head_inr] at hH; subst hT hH; intro q hq
    rw [F.tail_boundary_castSucc_mem_head_iff] at hq; exact not_not.mp hq

private lemma sizeUpTo_subdivision_take {n : ℕ} {P T : Composition n} {U : List (List ℕ)}
    (hU_sum : U.map List.sum = P.blocks) (hU_flat : U.flatten = T.blocks)
    {k : ℕ} (hk : k ≤ U.length) {j : ℕ} (hj : (U.take k).flatten.length + j ≤ T.length)
    (hjk : (hk' : k < U.length) → j ≤ U[k].length) :
    T.sizeUpTo ((U.take k).flatten.length + j) =
      P.sizeUpTo k + if hk' : k < U.length then (U[k].take j).sum else 0 := by
  by_cases hk' : k < U.length
  · simp only [hk', ↓reduceDIte]
    have htd : U = U.take k ++ U[k] :: U.drop (k + 1) := by
      conv_lhs => rw [← List.take_append_drop k U, List.drop_eq_getElem_cons hk']
    have hsplit : T.blocks = (U.take k).flatten ++ (U[k] ++ (U.drop (k + 1)).flatten) := by
      rw [← hU_flat, congrArg List.flatten htd, List.flatten_append, List.flatten_cons]
    simp only [Composition.sizeUpTo]
    rw [hsplit, List.take_add, List.take_left,
      show ((U.take k).flatten ++ (U[k] ++ (U.drop (k + 1)).flatten)).drop
          (U.take k).flatten.length = U[k] ++ (U.drop (k + 1)).flatten from List.drop_left,
      List.take_append_of_le_length (hjk hk'), List.sum_append, List.sum_flatten,
      List.map_take, hU_sum]
  · have hkeq : k = U.length := by omega
    subst hkeq; simp only [Nat.lt_irrefl, ↓reduceDIte, add_zero]
    have hfl : (U.take U.length).flatten.length = T.length := by rw [List.take_length, hU_flat]
    have hj0 : j = 0 := by omega
    subst hj0
    have hlenP : U.length = P.length := by
      simpa [Composition.length] using congrArg List.length hU_sum
    rw [hfl, add_zero, hlenP, T.sizeUpTo_length, P.sizeUpTo_length]

private lemma exists_flock_subdivision {n : ℕ} {Fl : Flock n} {P : Composition n}
    (hP : P ∈ Fl.carrier) :
    ∃ U : List (List ℕ), U.map List.sum = P.blocks ∧ U.flatten = Fl.tail.blocks ∧
      U.length = P.length ∧ (∀ u ∈ U, u ≠ []) ∧
      (∀ k (hk : k < U.length), ∀ z ∈ U[k].tail, z = 2) := by
  obtain ⟨hHP, hPT⟩ := Flock.mem_carrier_iff.mp hP
  obtain ⟨U, hU_sum, hU_flat⟩ := compositionRefines_iff_exists_blocks_subdivision.mp hPT
  have hU_ne : ∀ u ∈ U, u ≠ [] := fun u hu hnil ↦ by
    subst hnil
    exact absurd (P.blocks_pos (hU_sum ▸ List.mem_map.mpr ⟨[], hu, rfl⟩ : 0 ∈ P.blocks)) (by omega)
  exact ⟨U, hU_sum, hU_flat, by simpa [Composition.length] using congrArg List.length hU_sum,
    hU_ne, fun k hk ↦ subdivision_tail_eq_two (compositionRefines_iff_boundaries_subset.mp hHP)
      hU_ne hU_sum hU_flat (flock_tail_boundary_notMem_head Fl) hk⟩

/-- Every composition `P` in the carrier of a flock `Fl` has the same `oddBlockStarts` as
  `Fl.tail`. -/
theorem oddBlockStarts_eq_tail_of_mem_carrier {n : ℕ} {Fl : Flock n} {P : Composition n}
    (hP : P ∈ Fl.carrier) : oddBlockStarts P = oddBlockStarts Fl.tail := by
  obtain ⟨U, hU_sum, hU_flat, hU_len, hU_ne, hU_tl⟩ := exists_flock_subdivision hP
  ext i; rw [mem_oddBlockStarts_iff, mem_oddBlockStarts_iff]
  constructor
  · rintro ⟨r, hr_odd, rfl⟩
    have hrU : r.1 < U.length := by omega
    have hj0 : 0 < U[r.1].length := List.length_pos_iff.mpr (hU_ne _ (List.getElem_mem hrU))
    let q : Fin Fl.tail.length :=
      ⟨(U.take r.1).flatten.length + 0, subdivision_index_lt hU_flat hrU hj0⟩
    have hget := (subdivision_get_and_boundary hU_ne hU_sum hU_flat hrU hj0).1
    have hu_sum : U[r.1].sum = P.blocksFun r := by
      change U[r.1].sum = P.blocks[r.1]; simp [← hU_sum]
    rcases hu_eq : U[r.1] with _ | ⟨c, cs⟩
    · exact absurd hu_eq (hU_ne _ (List.getElem_mem hrU))
    have hcs : cs = List.replicate cs.length 2 :=
      eq_replicate_two_of_forall_eq_two fun z hz ↦ hU_tl r.1 hrU z (by simp [hu_eq, hz])
    rw [hu_eq, hcs, List.sum_cons, List.sum_replicate, smul_eq_mul] at hu_sum
    have hq_odd : Odd (Fl.tail.blocksFun q) := by
      rw [hget]; simp only [hu_eq, List.getElem_cons_zero]
      rcases hr_odd with ⟨m, hm⟩; exact ⟨m - cs.length, by omega⟩
    refine ⟨q, hq_odd, Fin.ext ?_⟩
    have hsz := sizeUpTo_subdivision_take hU_sum hU_flat (Nat.le_of_lt hrU)
      (Nat.le_of_lt q.2) (fun _ ↦ Nat.zero_le _)
    have hemb1 : (P.embedding r ⟨0, P.one_le_blocksFun r⟩).1 = P.sizeUpTo r.1 := by simp
    have hemb2 : (Fl.tail.embedding q ⟨0, Fl.tail.one_le_blocksFun q⟩).1 =
        Fl.tail.sizeUpTo ((U.take r.1).flatten.length + 0) := by simp [q]
    rw [hemb1, hemb2]; simpa [hrU] using hsz
  · rintro ⟨q, hq_odd, rfl⟩
    obtain ⟨k, hk, j, hj, hq_eq⟩ := exists_subdivision_coords q.1 (by rw [hU_flat]; exact q.2)
    have hq_fin : q = ⟨(U.take k).flatten.length + j, subdivision_index_lt hU_flat hk hj⟩ :=
      Fin.ext hq_eq
    have hget := (subdivision_get_and_boundary hU_ne hU_sum hU_flat hk hj).1
    rw [← hq_fin] at hget
    have hj_zero : j = 0 := by
      by_contra hj_ne
      have h2 : Fl.tail.blocksFun q = 2 := by
        rw [hget]; exact hU_tl k hk _ (getElem_mem_tail hj hj_ne)
      rw [h2] at hq_odd; exact absurd hq_odd (by decide)
    subst hj_zero
    let r : Fin P.length := ⟨k, by omega⟩
    have hu_sum : U[k].sum = P.blocksFun r := by change U[k].sum = P.blocks[k]; simp [← hU_sum]
    rcases hu_eq : U[k] with _ | ⟨c, cs⟩
    · exact absurd hu_eq (hU_ne _ (List.getElem_mem hk))
    have hcs : cs = List.replicate cs.length 2 :=
      eq_replicate_two_of_forall_eq_two fun z hz ↦ hU_tl k hk z (by simp [hu_eq, hz])
    rw [hu_eq, hcs, List.sum_cons, List.sum_replicate, smul_eq_mul] at hu_sum
    have hc_odd : Odd c := by
      have hqc : Fl.tail.blocksFun q = c := by rw [hget]; simp [hu_eq]
      exact hqc ▸ hq_odd
    have hr_odd : Odd (P.blocksFun r) := by
      rcases hc_odd with ⟨m, hm⟩; exact ⟨m + cs.length, by omega⟩
    refine ⟨r, hr_odd, Fin.ext ?_⟩
    have hsz := sizeUpTo_subdivision_take hU_sum hU_flat (Nat.le_of_lt hk)
      (by omega) (fun _ ↦ Nat.zero_le _)
    have hemb1 : (P.embedding r ⟨0, P.one_le_blocksFun r⟩).1 = P.sizeUpTo k := by simp [r]
    have hemb2 : (Fl.tail.embedding q ⟨0, Fl.tail.one_le_blocksFun q⟩).1 =
        Fl.tail.sizeUpTo ((U.take k).flatten.length + 0) := by simp [hq_eq]
    rw [hemb1, hemb2]; simpa [hk] using hsz.symm

private lemma head_mem_flock_carrier {n : ℕ} (Fl : Flock n) : Fl.head ∈ Fl.carrier := by
  rcases Fl with F | F
  · rw [Flock.head_inl, Flock.carrier_inl]; exact F.head_mem_carrier
  · rw [Flock.head_inr, Flock.carrier_inr]; exact F.head_mem_carrier

/-- For every flock `Fl : Flock n`, `oddBlockStarts Fl.head = oddBlockStarts Fl.tail`. -/
@[simp]
theorem oddBlockStarts_flock_head {n : ℕ} (Fl : Flock n) :
    oddBlockStarts Fl.head = oddBlockStarts Fl.tail :=
  oddBlockStarts_eq_tail_of_mem_carrier (head_mem_flock_carrier Fl)

/-- Every composition `P` in `Fl.carrier` has `oddBlockStarts P = oddBlockStarts Fl.head`. -/
theorem oddBlockStarts_eq_head_of_mem_carrier {n : ℕ} {Fl : Flock n} {P : Composition n}
    (hP : P ∈ Fl.carrier) : oddBlockStarts P = oddBlockStarts Fl.head :=
  (oddBlockStarts_eq_tail_of_mem_carrier hP).trans (oddBlockStarts_flock_head Fl).symm

/-- Every composition `P` in `Fl.carrier` has `orbitHalfDim P = orbitHalfDim Fl.tail`. -/
theorem orbitHalfDim_eq_tail_of_mem_carrier {n : ℕ} {Fl : Flock n} {P : Composition n}
    (hP : P ∈ Fl.carrier) : orbitHalfDim P = orbitHalfDim Fl.tail := by
  rcases Fl with F | F
  · simp only [Flock.carrier_inl, Flock.tail_inl] at hP ⊢
    exact EvenFlock.orbitHalfDim_eq_of_mem_carrier hP
  · simp only [Flock.carrier_inr, Flock.tail_inr] at hP ⊢
    exact (OddFlock.orbitHalfDim_eq_of_mem_carrier hP).trans F.orbitHalfDim_tail.symm

/-- Every positive even offset `2 * s` (`1 ≤ s`, `2 * s < P.blocksFun r`) of an odd block `r` of
  `P ∈ Fl.carrier` belongs to the corresponding sparse container subset `I`. -/
theorem embedding_two_mul_mem_sparse_of_mem_flock_carrier {n : ℕ} {I : Finset (Fin n)}
    (hn : 1 ≤ n) (hI : IsSparseSubset n I) {P : Composition n}
    (hP : P ∈ ((flockContainerEquiv hn).symm ⟨I, hI⟩).carrier) {r : Fin P.length}
    (hr : Odd (P.blocksFun r)) {s : ℕ} (hs : 1 ≤ s) (h2s : 2 * s < P.blocksFun r) :
    P.embedding r ⟨2 * s, h2s⟩ ∈ I := by
  let Fl := (flockContainerEquiv hn).symm ⟨I, hI⟩
  have hFl : (flockContainerEquiv hn Fl).1 = I :=
    congrArg Subtype.val ((flockContainerEquiv hn).apply_symm_apply ⟨I, hI⟩)
  change P ∈ Fl.carrier at hP
  obtain ⟨U, hU_sum, hU_flat, hU_len, hU_ne, hU_tl⟩ := exists_flock_subdivision hP
  have hrU : r.1 < U.length := by omega
  have hu_sum : U[r.1].sum = P.blocksFun r := by change U[r.1].sum = P.blocks[r.1]; simp [← hU_sum]
  rcases hu_eq : U[r.1] with _ | ⟨c, cs⟩
  · exact absurd hu_eq (hU_ne _ (List.getElem_mem hrU))
  have hcs : cs = List.replicate cs.length 2 :=
    eq_replicate_two_of_forall_eq_two fun z hz ↦ hU_tl r.1 hrU z (by simp [hu_eq, hz])
  let d := cs.length
  have hP_r : P.blocksFun r = c + 2 * d := by
    rw [← hu_sum, hu_eq, hcs, List.sum_cons, List.sum_replicate, smul_eq_mul]; dsimp [d]; omega
  have hc_mem : c ∈ Fl.tail.blocks := by
    rw [← hU_flat]; exact List.mem_flatten.mpr ⟨U[r.1], List.getElem_mem hrU, by simp [hu_eq]⟩
  have hc_13 : c = 1 ∨ c = 3 := by
    rcases flock_tail_blocks_mem Fl c hc_mem with rfl | rfl | rfl
    · exact Or.inl rfl
    · exfalso; rw [hP_r] at hr; rcases hr with ⟨m, hm⟩; omega
    · exact Or.inr rfl
  let m : ℕ := (P.embedding r ⟨2 * s, h2s⟩).1
  have hm_eq : m = P.sizeUpTo r.1 + 2 * s := by simp [m]
  have hm_lt : m < n := (P.embedding r ⟨2 * s, h2s⟩).2
  have hm_not_bd : (⟨m, by omega⟩ : Fin (n + 1)) ∉ Fl.tail.boundaries := by
    rw [mem_boundaries_iff_sizeUpTo]; rintro ⟨q, hq_le, hq_sz⟩; dsimp only at hq_sz
    have hq_lt : q < Fl.tail.length := by
      by_contra hge; rw [show q = Fl.tail.length by omega, Fl.tail.sizeUpTo_length] at hq_sz; omega
    obtain ⟨k', hk', j', hj', hq_decomp⟩ :=
      exists_subdivision_coords q (by rw [hU_flat]; exact hq_lt)
    have hsz := sizeUpTo_subdivision_take hU_sum hU_flat (Nat.le_of_lt hk')
      (hq_decomp ▸ Nat.le_of_lt hq_lt) (fun _ ↦ Nat.le_of_lt hj')
    rw [← hq_decomp, hq_sz] at hsz; simp only [hk', ↓reduceDIte] at hsz
    have htake_lt : (U[k'].take j').sum < P.blocksFun ⟨k', by omega⟩ := by
      have hu'_sum : U[k'].sum = P.blocksFun ⟨k', by omega⟩ := by
        change U[k'].sum = P.blocks[k']; simp [← hU_sum]
      rcases hd_eq : U[k'].drop j' with _ | ⟨x, xs⟩
      · exact absurd hd_eq (by simp; omega)
      · have hx_pos : 0 < x := Fl.tail.blocks_pos (by
          rw [← hU_flat]; exact List.mem_flatten.mpr
            ⟨U[k'], List.getElem_mem hk', List.mem_of_mem_drop (hd_eq ▸ List.mem_cons_self)⟩)
        have hsp := congrArg List.sum (List.take_append_drop j' U[k'])
        rw [hd_eq, List.sum_append, List.sum_cons, hu'_sum] at hsp; omega
    have hk_eq : k' = r.1 := by
      rcases Nat.lt_trichotomy k' r.1 with hlt | heq | hgt
      · have hm1 := P.monotone_sizeUpTo (show k' + 1 ≤ r.1 by omega)
        rw [P.sizeUpTo_succ' ⟨k', by omega⟩] at hm1; dsimp only at hm1; omega
      · exact heq
      · have hm1 := P.monotone_sizeUpTo (show r.1 + 1 ≤ k' by omega)
        rw [P.sizeUpTo_succ' r] at hm1; omega
    subst hk_eq
    have hj_sum : (U[r.1].take j').sum = 2 * s := by omega
    rw [hu_eq, hcs] at hj_sum
    rcases j' with _ | t
    · simp at hj_sum; omega
    · simp only [List.take_succ_cons, List.take_replicate, List.sum_cons, List.sum_replicate,
        smul_eq_mul] at hj_sum
      rcases hc_13 with rfl | rfl <;> omega
  have hm1_bd : (⟨m + 1, by omega⟩ : Fin (n + 1)) ∈ Fl.tail.boundaries := by
    rw [mem_boundaries_iff_sizeUpTo]
    let j' : ℕ := if c = 1 then s + 1 else s
    have hj'_le : j' ≤ U[r.1].length := by
      rw [hu_eq, List.length_cons]; dsimp only [j']; split_ifs <;> omega
    have hfl_le : (U.take r.1).flatten.length + j' ≤ Fl.tail.length := by
      have htd : U = U.take r.1 ++ U[r.1] :: U.drop (r.1 + 1) := by
        conv_lhs => rw [← List.take_append_drop r.1 U, List.drop_eq_getElem_cons hrU]
      change (U.take r.1).flatten.length + j' ≤ Fl.tail.blocks.length; rw [← hU_flat]
      have hflen := congrArg (fun L ↦ L.flatten.length) htd
      simp only [List.flatten_append, List.flatten_cons, List.length_append] at hflen; omega
    refine ⟨(U.take r.1).flatten.length + j', hfl_le, ?_⟩
    have hsz := sizeUpTo_subdivision_take hU_sum hU_flat (Nat.le_of_lt hrU) hfl_le (fun _ ↦ hj'_le)
    simp only [hrU, ↓reduceDIte] at hsz
    have htake_sum : (U[r.1].take j').sum = 2 * s + 1 := by
      rw [hu_eq, hcs]; dsimp only [j']
      rcases hc_13 with rfl | rfl
      · simp; omega
      · rcases s with _ | s' <;> simp <;> omega
    dsimp only; omega
  let j_beta : Fin (n - 1) := ⟨m - 1, by omega⟩
  have hj_mem : j_beta ∈ nonUnderlinedBetas hn I := by
    rw [← hFl, mem_nonUnderlinedBetas_flockContainerEquiv_iff]
    simpa [j_beta, show m - 1 + 1 = m by omega] using hm_not_bd
  have hfin_eq : (⟨j_beta.1 + 1, by omega⟩ : Fin n) = P.embedding r ⟨2 * s, h2s⟩ :=
    Fin.ext (by dsimp [j_beta, m]; omega)
  by_cases h0 : (⟨0, hn⟩ : Fin n) ∈ I
  · rcases Fl with F | F
    · rw [flockContainerEquiv_inl_coe] at hFl
      exact False.elim (zero_notMem_evenFlockSparse hn F (hFl ▸ h0))
    · rw [flockContainerEquiv_inr_coe] at hFl; rw [Flock.tail_inr] at hm1_bd
      rw [nonUnderlinedBetas_def, ite_eq_left h0, Finset.mem_filter] at hj_mem
      rcases hj_mem.2 with hjJ | ⟨i, hiJ, _, hji⟩
      · rw [← hfin_eq]; exact Finset.mem_of_mem_erase hjJ
      · exfalso
        have hbd_odd := ((mem_oddFlock_tail_boundaries_iff hn F ⟨m + 1, by omega⟩).mp hm1_bd).1
        have hm1_lt : m + 1 < n := by have := i.2; dsimp [j_beta] at hji; omega
        have hi_eq : (⟨m + 1, hm1_lt⟩ : Fin n) = i :=
          Fin.ext (by dsimp [j_beta] at hji; dsimp; omega)
        have hnot := hbd_odd hm1_lt; rw [hi_eq, hFl] at hnot; exact hnot hiJ
  · rw [← hfin_eq]; exact (mem_nonUnderlinedBetas_of_zero_notMem h0).mp hj_mem

/-- Every positive even offset `2 * s` of an odd block of `P ∈ Fl.carrier` belongs to
  `sparsePlus I` and not to `sparseMinus I`. -/
theorem embedding_two_mul_notMem_sparseMinus_of_mem_flock_carrier {n : ℕ} {I : Finset (Fin n)}
    (hn : 1 ≤ n) (hI : IsSparseSubset n I) {P : Composition n}
    (hP : P ∈ ((flockContainerEquiv hn).symm ⟨I, hI⟩).carrier) {r : Fin P.length}
    (hr : Odd (P.blocksFun r)) {s : ℕ} (hs : 1 ≤ s) (h2s : 2 * s < P.blocksFun r) :
    P.embedding r ⟨2 * s, h2s⟩ ∉ sparseMinus I :=
  Finset.disjoint_right.mp (disjoint_sparseMinus_self hI)
    (embedding_two_mul_mem_sparse_of_mem_flock_carrier hn hI hP hr hs h2s)

private lemma mem_oddBlockStarts_evenFlockTail_iff {n : ℕ} (F : EvenFlock n) (i : Fin n) :
    i ∈ oddBlockStarts F.tail ↔
      (⟨i.1, by omega⟩ : Fin (n + 1)) ∈ F.tail.boundaries ∧
        (⟨i.1 + 1, by omega⟩ : Fin (n + 1)) ∈ F.tail.boundaries := by
  let r : Fin F.tail.length := F.tail.index i
  let k : Fin (F.tail.blocksFun r) := F.tail.invEmbedding i
  have hik : F.tail.embedding r k = i := F.tail.embedding_comp_inv i
  have hval : i.1 = F.tail.sizeUpTo r.1 + k.1 := by rw [← hik]; simp
  have hsucc := F.tail.sizeUpTo_succ' r
  rw [← hik, embedding_mem_oddBlockStarts_iff]
  constructor
  · rintro ⟨hr_odd, hk0⟩
    have hr1 : F.tail.blocksFun r = 1 := by
      rcases F.isEvenFlockTail _ (F.tail.blocksFun_mem_blocks r) with h1 | h2
      · exact h1
      · rw [h2] at hr_odd; exact absurd hr_odd (by decide)
    rw [mem_boundaries_iff_sizeUpTo, mem_boundaries_iff_sizeUpTo]
    exact ⟨⟨r.1, Nat.le_of_lt r.2, by dsimp; omega⟩, ⟨r.1 + 1, r.2, by dsimp; omega⟩⟩
  · rintro ⟨hb0, hb1⟩
    rw [mem_boundaries_iff_sizeUpTo] at hb0 hb1
    rcases hb0 with ⟨q₀, hq₀, hsz₀⟩; rcases hb1 with ⟨q₁, hq₁, hsz₁⟩
    dsimp only at hsz₀ hsz₁
    have hk0 : k.1 = 0 := by
      rcases le_or_gt q₀ r.1 with hle | hgt
      · have := F.tail.monotone_sizeUpTo hle; omega
      · have := F.tail.monotone_sizeUpTo (show r.1 + 1 ≤ q₀ by omega); have := k.2; omega
    have hr1 : F.tail.blocksFun r = 1 := by
      rcases le_or_gt q₁ r.1 with hle | hgt
      · have := F.tail.monotone_sizeUpTo hle; omega
      · have := F.tail.monotone_sizeUpTo (show r.1 + 1 ≤ q₁ by omega); omega
    exact ⟨hr1 ▸ odd_one, hk0⟩

private lemma oddBlockStarts_evenFlock_inter_sparsePlus {n : ℕ} (hn : 1 ≤ n) (F : EvenFlock n) :
    oddBlockStarts F.tail ∩ sparsePlus (evenFlockSparse hn F) =
      sparsePlus (evenFlockSparse hn F) \ evenFlockSparse hn F := by
  ext i; simp only [Finset.mem_inter, Finset.mem_sdiff]
  refine ⟨fun ⟨ho, hp⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, hnotI⟩ ↦ ⟨?_, hp⟩⟩
  · exact (mem_evenFlock_tail_boundaries_iff hn F ⟨i.1, by omega⟩).mp
      ((mem_oddBlockStarts_evenFlockTail_iff F i).mp ho).1 i.2
  · rw [mem_oddBlockStarts_evenFlockTail_iff]
    refine ⟨(mem_evenFlock_tail_boundaries_iff hn F _).mpr fun _ ↦ hnotI,
      (mem_evenFlock_tail_boundaries_iff hn F _).mpr fun hlt hm ↦ ?_⟩
    exact mem_sparsePlus_iff.mp hp (mem_sparseMinus_iff.mpr (Or.inr ⟨hlt, hm⟩))

private lemma mem_oddBlockStarts_oddFlockHead_iff {n : ℕ} (F : OddFlock n) (i : Fin n) :
    i ∈ oddBlockStarts F.head ↔ (⟨i.1, by omega⟩ : Fin (n + 1)) ∈ F.head.boundaries := by
  rw [mem_oddBlockStarts_iff, mem_boundaries_iff_sizeUpTo]
  constructor
  · rintro ⟨r, _, rfl⟩; exact ⟨r.1, Nat.le_of_lt r.2, by simp⟩
  · rintro ⟨k, hk_le, hsz⟩; dsimp only at hsz
    have hk_lt : k < F.head.length := by
      by_contra hge; rw [show k = F.head.length by omega, F.head.sizeUpTo_length] at hsz
      exact absurd hsz (Nat.ne_of_gt i.2)
    let r : Fin F.head.length := ⟨k, hk_lt⟩
    have hemb : (F.head.embedding r ⟨0, F.head.one_le_blocksFun r⟩).1 = F.head.sizeUpTo k := by
      simp [r]
    exact ⟨r, F.isOddFlockHead _ (F.head.blocksFun_mem_blocks r), Fin.ext (hemb.trans hsz)⟩

private lemma oddBlockStarts_oddFlock_inter_sparsePlus {n : ℕ} (hn : 1 ≤ n) (F : OddFlock n) :
    oddBlockStarts F.head ∩ sparsePlus (oddFlockSparse hn F) =
      insert ⟨0, hn⟩ (sparsePlus (oddFlockSparse hn F) \ oddFlockSparse hn F) := by
  let I := oddFlockSparse hn F
  have h0I : (⟨0, hn⟩ : Fin n) ∈ I := zero_mem_oddFlockSparse hn F
  have hI : IsSparseSubset n I := isSparseSubset_oddFlockSparse hn F
  ext i; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_sdiff]
  by_cases hi0 : i = ⟨0, hn⟩
  · subst hi0
    exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦
      ⟨(mem_oddBlockStarts_oddFlockHead_iff F ⟨0, hn⟩).mpr F.head.toCompositionAsSet.zero_mem,
        subset_sparsePlus hI h0I⟩⟩
  · simp only [hi0, false_or]
    have hi_pos : 1 ≤ i.1 := Nat.pos_of_ne_zero fun he ↦ hi0 (Fin.ext he)
    let j : Fin (n - 1) := ⟨i.1 - 1, by omega⟩
    have hj_bd : (⟨i.1, by omega⟩ : Fin (n + 1)) ∈ F.head.boundaries ↔
        j ∉ nonUnderlinedBetas hn I ∪ underlinedBetas hn I := by
      have hiff := (mem_union_betas_flockContainerEquiv_iff hn (Sum.inr F) j).not
      rw [not_not, flockContainerEquiv_inr_coe] at hiff
      simpa [j, show i.1 - 1 + 1 = i.1 by omega] using hiff.symm
    rw [mem_oddBlockStarts_oddFlockHead_iff, hj_bd]
    have hj_in_iff : ∀ hp : i ∈ sparsePlus I,
        j ∈ nonUnderlinedBetas hn I ∪ underlinedBetas hn I ↔ i ∈ I := fun hp ↦ by
      rw [Finset.mem_union, nonUnderlinedBetas_def, ite_eq_left h0I, Finset.mem_filter,
        mem_underlinedBetas_iff, show (⟨j.1 + 1, by omega⟩ : Fin n) = i from
          Fin.ext (by dsimp [j]; omega)]
      simp only [Finset.mem_univ, true_and]
      have hno_succ : ∀ x ∈ I.erase ⟨0, hn⟩, j.1 + 2 ≠ x.1 := fun x hx heq ↦ by
        have hlt : i.1 + 1 < n := by have := x.2; dsimp [j] at heq; omega
        have hx_eq : (⟨i.1 + 1, hlt⟩ : Fin n) = x := Fin.ext (by dsimp [j] at heq; dsimp; omega)
        exact mem_sparsePlus_iff.mp hp
          (mem_sparseMinus_iff.mpr (Or.inr ⟨hlt, hx_eq ▸ Finset.mem_of_mem_erase hx⟩))
      refine ⟨?_, fun hiI ↦ Or.inl (Or.inl (Finset.mem_erase.mpr ⟨hi0, hiI⟩))⟩
      rintro ((hiJ | ⟨x, hxJ, _, hzx⟩) | ⟨x, hxJ, _, hzx⟩)
      · exact Finset.mem_of_mem_erase hiJ
      · exact absurd hzx (hno_succ x hxJ)
      · exact absurd hzx (hno_succ x hxJ)
    exact ⟨fun ⟨hnot, hp⟩ ↦ ⟨hp, mt (hj_in_iff hp).mpr hnot⟩,
      fun ⟨hp, hnotI⟩ ↦ ⟨mt (hj_in_iff hp).mp hnotI, hp⟩⟩

/-- For `1 ≤ n`, any sparse subset `I` with `I ≠ ∅` and `I ≠ {⟨0, hn⟩}`, and any
  `P ∈ Fl.carrier`, `oddBlockStarts P ∩ sparsePlus I = activeAlphas hn I`. -/
theorem oddBlockStarts_inter_sparsePlus_eq_activeAlphas {n : ℕ} {I : Finset (Fin n)}
    (hn : 1 ≤ n) (hI : IsSparseSubset n I) (hne : I ≠ ∅) (hI_ne : I ≠ {⟨0, hn⟩})
    {P : Composition n} (hP : P ∈ ((flockContainerEquiv hn).symm ⟨I, hI⟩).carrier) :
    oddBlockStarts P ∩ sparsePlus I = activeAlphas hn I := by
  let Fl := (flockContainerEquiv hn).symm ⟨I, hI⟩
  have hFl : (flockContainerEquiv hn Fl).1 = I :=
    congrArg Subtype.val ((flockContainerEquiv hn).apply_symm_apply ⟨I, hI⟩)
  change P ∈ Fl.carrier at hP
  rcases Fl with F | F
  · rw [flockContainerEquiv_inl_coe] at hFl; subst hFl
    rw [oddBlockStarts_eq_tail_of_mem_carrier hP, Flock.tail_inl,
      oddBlockStarts_evenFlock_inter_sparsePlus hn F,
      activeAlphas_of_zero_notMem_of_ne_empty (zero_notMem_evenFlockSparse hn F) hne]
  · rw [flockContainerEquiv_inr_coe] at hFl; subst hFl
    have h0 : (⟨0, hn⟩ : Fin n) ∈ oddFlockSparse hn F := zero_mem_oddFlockSparse hn F
    have hcard2 : 2 ≤ (oddFlockSparse hn F).card := by
      have hge1 : 1 ≤ (oddFlockSparse hn F).card := Finset.card_pos.mpr ⟨⟨0, hn⟩, h0⟩
      by_contra hlt2
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (show (oddFlockSparse hn F).card = 1 by omega)
      rw [hx] at h0; rw [← Finset.mem_singleton.mp h0] at hx; exact hI_ne hx
    rw [oddBlockStarts_eq_head_of_mem_carrier hP, Flock.head_inr,
      oddBlockStarts_oddFlock_inter_sparsePlus hn F,
      activeAlphas_of_zero_mem_of_two_le_card h0 hcard2]

/-- Dimension-balance identity across all sparse subsets `I` and all `P ∈ Fl.carrier`:
  `orbitHalfDim P + (oddBlockStarts P ∩ sparseMinus I).card = (sparseMinus I).card`. -/
theorem orbitHalfDim_add_card_oddBlockStarts_inter_sparseMinus {n : ℕ} {I : Finset (Fin n)}
    (hn : 1 ≤ n) (hI : IsSparseSubset n I) {P : Composition n}
    (hP : P ∈ ((flockContainerEquiv hn).symm ⟨I, hI⟩).carrier) :
    orbitHalfDim P + (oddBlockStarts P ∩ sparseMinus I).card = (sparseMinus I).card := by
  let Fl := (flockContainerEquiv hn).symm ⟨I, hI⟩
  have hFl : (flockContainerEquiv hn Fl).1 = I :=
    congrArg Subtype.val ((flockContainerEquiv hn).apply_symm_apply ⟨I, hI⟩)
  have hk_eq : orbitHalfDim P = containerHalfDim hn I := by
    rw [← hFl, containerHalfDim_flockContainerEquiv]; exact orbitHalfDim_eq_tail_of_mem_carrier hP
  by_cases hne : I = ∅
  · subst hne
    rw [hk_eq, containerHalfDim_empty, sparseMinus_empty, Finset.inter_empty, Finset.card_empty]
  · by_cases hI_ne : I = {⟨0, hn⟩}
    · subst hI_ne
      let F₁ : OddFlock n := ⟨Composition.ones n, isOddFlockHead_ones n⟩
      have hF1 : Fl = Sum.inr F₁ := (flockContainerEquiv hn).injective (Subtype.ext (by
        rw [hFl, flockContainerEquiv_inr_coe, oddFlockSparse_ones]))
      change P ∈ Fl.carrier at hP
      rw [hF1, Flock.carrier_inr,
        (OddFlock.eq_ones_of_orbitHalfDim_eq_zero F₁ (orbitHalfDim_ones n)).2.2] at hP
      rw [Finset.mem_singleton.mp hP, orbitHalfDim_ones, oddBlockStarts_ones, Finset.univ_inter,
        zero_add]
    · have hpart : oddBlockStarts P =
          (oddBlockStarts P ∩ sparseMinus I) ∪ (oddBlockStarts P ∩ sparsePlus I) := by
        rw [← Finset.inter_union_distrib_left, sparseMinus_union_sparsePlus, Finset.inter_univ]
      have hdisj : Disjoint (oddBlockStarts P ∩ sparseMinus I)
          (oddBlockStarts P ∩ sparsePlus I) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
          (disjoint_sparseMinus_sparsePlus I)
      have hcard_odd := congrArg Finset.card hpart
      rw [Finset.card_union_of_disjoint hdisj,
        oddBlockStarts_inter_sparsePlus_eq_activeAlphas hn hI hne hI_ne hP,
        card_oddBlockStarts_eq_sub_two_mul_orbitHalfDim] at hcard_odd
      have hJ_pos : 0 < containerHalfDim hn I := by
        rw [containerHalfDim_def, Finset.card_pos]
        obtain ⟨y, hyI, hy_ne⟩ := Finset.not_subset.mp fun hsub ↦
          (Finset.subset_singleton_iff.mp hsub).elim hne hI_ne
        exact ⟨y, Finset.mem_erase.mpr ⟨Finset.mem_singleton.not.mp hy_ne, hyI⟩⟩
      have hub := card_underlinedBetas_add_card_activeAlphas_eq_sub_one hn hI
      rw [card_underlinedBetas hn hI] at hub
      have := card_sparseMinus_add_card_sparsePlus I; have := sparsePlus_card_pos hn hI
      have := orbitHalfDim_le_div_two P; omega

/-! ### 2. Character Support Equivalence via `coadjointXShift` -/

/-- For any subset `I ⊆ Fin n` and valid stabilizer character coefficients `(A, B)`,
  `stabilizerAdjCondition I B α` holds if and only if `α` vanishes on `sparseMinus I` and
  `coadjointXShift α B = 0`. -/
theorem stabilizerAdjCondition_iff_coadjointXShift_eq_zero {n : ℕ} {Fq : Type*} [CommRing Fq]
    {I : Finset (Fin n)} {A : Fin n → Fq} {B : Fin (n - 1) → Fq}
    (hAB : IsValidStabilizerCharCoeff I A B) (α : Fin n → Fq) :
    stabilizerAdjCondition I B α ↔
      (∀ j ∈ sparseMinus I, α j = 0) ∧ coadjointXShift α B = 0 := by
  rw [stabilizerAdjCondition_def]
  refine and_congr_right fun hα ↦ ⟨fun hadj ↦ funext fun j ↦ ?_, fun hsh j _ ↦ ?_⟩
  · rw [Pi.zero_apply, coadjointXShift_def]
    by_cases hj : j ∈ sparseMinus I
    · simp only [mul_comm (α _), hadj j hj, sub_self]
    · have hp : j ∈ sparsePlus I := mem_sparsePlus_iff.mpr hj
      have h1 : (if h1 : 0 < j.1 then α ⟨j.1 - 1, by omega⟩ * B ⟨j.1 - 1, by omega⟩ else 0) =
          0 := by
        split_ifs with hpos
        · by_cases hm : (⟨j.1 - 1, by omega⟩ : Fin n) ∈ sparseMinus I
          · rw [hα _ hm, zero_mul]
          · have hsucc : (⟨(⟨j.1 - 1, by omega⟩ : Fin (n - 1)).1 + 1, by omega⟩ : Fin n) = j :=
              Fin.ext (by dsimp; omega)
            rw [hAB.2 ⟨j.1 - 1, by omega⟩ (mem_sparsePlus_iff.mpr hm) (hsucc ▸ hp), mul_zero]
        · rfl
      have h2 : (if h2 : j.1 + 1 < n then α ⟨j.1 + 1, h2⟩ * B ⟨j.1, by omega⟩ else 0) = 0 := by
        split_ifs with hlt
        · by_cases hm : (⟨j.1 + 1, hlt⟩ : Fin n) ∈ sparseMinus I
          · rw [hα _ hm, zero_mul]
          · rw [hAB.2 ⟨j.1, by omega⟩ hp (mem_sparsePlus_iff.mpr hm), mul_zero]
        · rfl
      rw [h1, h2, sub_zero]
  · have hj0 := congrFun hsh j
    rw [Pi.zero_apply, coadjointXShift_def, sub_eq_zero] at hj0
    simpa only [mul_comm (B _)] using hj0

private lemma coadjointXShift_block_slice {n : ℕ} {K : Type*} [CommRing K]
    (y : Fin (n - 1) → K) (α : Fin n → K) (r : Fin (yZeroComposition y).length) :
    let P := yZeroComposition y
    (fun k ↦ coadjointXShift α y (P.embedding r k)) =
      coadjointXShift (fun k ↦ α (P.embedding r k)) (fun j ↦ y (blockBetaIndex P r j)) := by
  intro P
  have hbd : ∀ j : Fin (n - 1),
      (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) ∈ (compositionEquiv n P).boundaries →
        yCoord (dualElem (0 : Fin n → K) y) j = 0 := fun j hj ↦ by
    rw [yCoord_dualElem]; exact (mem_boundaries_yZeroComposition_iff y j).mp hj
  ext k; have hk := congrFun (congrArg xCoord (blockDualSlice_coadjointRep hbd (elem α 0) r)) k
  simpa only [coadjointRep_elem_dualElem, xCoord_dualElem, Pi.zero_apply, zero_sub,
    blockProjHom_apply, alphaCoord_elem, blockDualSlice_def, yCoord_dualElem, neg_inj] using hk

private lemma basic_alpha_odd_eq_zero {m : ℕ} {Fq : Type*} [Field Fq]
    {y : Fin (m - 1) → Fq} (hy : ∀ j, y j ≠ 0) {α : Fin m → Fq}
    (hsh : coadjointXShift α y = 0) :
    ∀ t : ℕ, (ht : 2 * t + 1 < m) → α ⟨2 * t + 1, ht⟩ = 0
  | 0, _ => by
    have h0 := congrFun hsh ⟨0, by omega⟩
    simp only [coadjointXShift_def, Nat.lt_irrefl, show 0 + 1 < m by omega, ↓reduceDIte,
      zero_sub, neg_eq_zero, Pi.zero_apply] at h0
    exact (mul_eq_zero.mp h0).resolve_right (hy ⟨0, by omega⟩)
  | t + 1, _ => by
    have ih := basic_alpha_odd_eq_zero hy hsh t (by omega)
    have h2t := congrFun hsh ⟨2 * (t + 1), by omega⟩
    simp only [coadjointXShift_def, show 0 < 2 * (t + 1) by omega,
      show 2 * (t + 1) + 1 < m by omega, ↓reduceDIte, Pi.zero_apply] at h2t
    rw [show (⟨2 * (t + 1) - 1, by omega⟩ : Fin m) = ⟨2 * t + 1, by omega⟩
        from Fin.ext (by dsimp; omega), ih, zero_mul, zero_sub, neg_eq_zero] at h2t
    exact (mul_eq_zero.mp h2t).resolve_right (hy ⟨2 * (t + 1), by omega⟩)

/-- Support equivalence for the explicit model coefficient `B = modelCoeffB hn hI u v` and
  `P = yZeroComposition B`: `stabilizerAdjCondition I B α` holds if and only if `α` vanishes on
  `oddBlockStarts P ∩ sparseMinus I` and `coadjointXShift α B = 0`. -/
theorem stabilizerAdjCondition_modelCoeffB_iff {n : ℕ} {Fq : Type*} [Field Fq]
    {I : Finset (Fin n)} (hn : 1 ≤ n) (hI : IsSparseSubset n I) (u : I → Fqˣ)
    (v : Fin (bInvariantCount I) → Fq) (α : Fin n → Fq) :
    stabilizerAdjCondition I (modelCoeffB hn hI u v) α ↔
      (∀ i ∈ oddBlockStarts (yZeroComposition (modelCoeffB hn hI u v)) ∩ sparseMinus I, α i = 0) ∧
        coadjointXShift α (modelCoeffB hn hI u v) = 0 := by
  let B := modelCoeffB hn hI u v; let P := yZeroComposition B
  rw [stabilizerAdjCondition_iff_coadjointXShift_eq_zero
    (isValidStabilizerCharCoeff_modelCoeff hn hI u v) α]
  refine ⟨fun ⟨hα, hsh⟩ ↦ ⟨fun i hi ↦ hα i (Finset.mem_of_mem_inter_right hi), hsh⟩,
    fun ⟨hα0, hsh⟩ ↦ ⟨fun j hj ↦ ?_, hsh⟩⟩
  let r : Fin P.length := P.index j; let k : Fin (P.blocksFun r) := P.invEmbedding j
  have hjk : P.embedding r k = j := P.embedding_comp_inv j
  have hy_nz : ∀ j' : Fin (P.blocksFun r - 1), B (blockBetaIndex P r j') ≠ 0 :=
    apply_blockBetaIndex_ne_zero B r
  have hsh_r : coadjointXShift (fun k' ↦ α (P.embedding r k'))
      (fun j' ↦ B (blockBetaIndex P r j')) = 0 := by
    rw [← coadjointXShift_block_slice B α r, hsh]; rfl
  rw [← hjk]
  rcases Nat.even_or_odd (P.blocksFun r) with hev | hodd
  · have hzero_r : (fun k' ↦ α (P.embedding r k')) = 0 :=
      (coadjointXShift_bijective_of_even hev hy_nz).1
        (hsh_r.trans (by ext; simp [coadjointXShift_def]))
    exact congrFun hzero_r k
  · rcases Nat.even_or_odd k.1 with ⟨s, hs⟩ | ⟨t, ht⟩
    · have h2s : 2 * s < P.blocksFun r := by have := k.2; omega
      have hk_eq : k = ⟨2 * s, h2s⟩ := Fin.ext (by dsimp; omega)
      by_cases hs1 : 1 ≤ s
      · exact False.elim (embedding_two_mul_notMem_sparseMinus_of_mem_flock_carrier hn hI
          (yZeroComposition_modelCoeffB_mem_flock_carrier hn hI u v) hodd hs1 h2s
          (hk_eq ▸ hjk ▸ hj))
      · have hj_start : P.embedding r k ∈ oddBlockStarts P := by
          rw [embedding_mem_oddBlockStarts_iff]; exact ⟨hodd, by omega⟩
        exact hα0 (P.embedding r k) (Finset.mem_inter.mpr ⟨hj_start, hjk ▸ hj⟩)
    · have h2t : 2 * t + 1 < P.blocksFun r := by have := k.2; omega
      rw [show k = ⟨2 * t + 1, h2t⟩ from Fin.ext ht]
      exact basic_alpha_odd_eq_zero hy_nz hsh_r t h2t

/-! ### 3. Global Model Representations on `TwoDiagonalGroup n Fq` -/

private lemma alphaCoord_conj_group {n : ℕ} {K : Type*} [CommRing K]
    (u g : TwoDiagonalGroup n K) : alphaCoord (u * g * u⁻¹) = alphaCoord g := by
  rw [← elem_alphaCoord_betaCoord u, ← elem_alphaCoord_betaCoord g, elem_inv, elem_mul_elem,
    elem_mul_elem]; ext i; simp

/-- Every conjugacy class `c : ConjClassesIn (mSet n Fq)` is contained in `container Fq I` for a
  unique sparse subset `I ⊆ Fin n`. -/
theorem existsUnique_sparse_container_of_conjClassIn {n : ℕ} {Fq : Type*} [Field Fq]
    (c : ConjClassesIn (mSet n Fq)) :
    ∃! I : Finset (Fin n), IsSparseSubset n I ∧
      (c.conjClass.carrier : Set (TwoDiagonalGroup n Fq)) ⊆ container Fq I := by
  let γ := conjClassInRep (mSet n Fq) c; let g : TwoDiagonalGroup n Fq := γ.1
  have hg_mem : g ∈ (c.conjClass.carrier : Set (TwoDiagonalGroup n Fq)) :=
    ConjClasses.mem_carrier_iff_mk_eq.mpr (mk_conjClassInRep (mSet n Fq) c)
  have hg_mSet : g ∈ mSet n Fq := γ.2
  rw [mSet_eq_biUnion_container] at hg_mSet
  rcases Set.mem_iUnion₂.mp hg_mSet with ⟨I, hI, hgI⟩
  refine ⟨I, ⟨hI, fun x hx ↦ ?_⟩, fun I' ⟨_, hsub'⟩ ↦ ?_⟩
  · have hmk : ConjClasses.mk x = ConjClasses.mk g :=
      (ConjClasses.mem_carrier_iff_mk_eq.mp hx).trans (mk_conjClassInRep (mSet n Fq) c).symm
    rcases isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hmk.symm) with ⟨u, rfl⟩
    rw [mem_container_iff]; intro i; rw [alphaCoord_conj_group]; exact mem_container_iff.mp hgI i
  · ext i; exact (mem_container_iff.mp (hsub' hg_mem) i).symm.trans (mem_container_iff.mp hgI i)

/-- The unique sparse subset `I ⊆ Fin n` whose container `container Fq I` contains `c`. -/
noncomputable def mClassContainerSet {n : ℕ} {Fq : Type*} [Field Fq]
    (c : ConjClassesIn (mSet n Fq)) : Finset (Fin n) :=
  (existsUnique_sparse_container_of_conjClassIn c).choose

/-- `mClassContainerSet c` is a sparse subset of `Fin n`. -/
theorem isSparseSubset_mClassContainerSet {n : ℕ} {Fq : Type*} [Field Fq]
    (c : ConjClassesIn (mSet n Fq)) : IsSparseSubset n (mClassContainerSet c) :=
  (existsUnique_sparse_container_of_conjClassIn c).choose_spec.1.1

/-- The carrier of `c : ConjClassesIn (mSet n Fq)` is contained in
  `container Fq (mClassContainerSet c)`. -/
theorem subset_container_mClassContainerSet {n : ℕ} {Fq : Type*} [Field Fq]
    (c : ConjClassesIn (mSet n Fq)) :
    (c.conjClass.carrier : Set (TwoDiagonalGroup n Fq)) ⊆ container Fq (mClassContainerSet c) :=
  (existsUnique_sparse_container_of_conjClassIn c).choose_spec.1.2

/-- Uniqueness characterization of `mClassContainerSet`. -/
theorem mClassContainerSet_eq_of_subset {n : ℕ} {Fq : Type*} [Field Fq]
    {c : ConjClassesIn (mSet n Fq)} {I : Finset (Fin n)} (hI : IsSparseSubset n I)
    (hsub : (c.conjClass.carrier : Set (TwoDiagonalGroup n Fq)) ⊆ container Fq I) :
    mClassContainerSet c = I :=
  ((existsUnique_sparse_container_of_conjClassIn c).choose_spec.2 I ⟨hI, hsub⟩).symm

/-- The canonical representative `conjClassInRep (mSet n Fq) c` lies in
  `container Fq (mClassContainerSet c)`. -/
theorem conjClassInRep_mem_container {n : ℕ} {Fq : Type*} [Field Fq]
    (c : ConjClassesIn (mSet n Fq)) :
    (conjClassInRep (mSet n Fq) c).1 ∈ container Fq (mClassContainerSet c) :=
  subset_container_mClassContainerSet c
    (ConjClasses.mem_carrier_iff_mk_eq.mpr (mk_conjClassInRep (mSet n Fq) c))

/-- The centralizer of `conjClassInRep (mSet n Fq) c` equals
  `containerStabilizer Fq (mClassContainerSet c)`. -/
theorem centralizer_conjClassInRep_eq_containerStabilizer {n : ℕ} {Fq : Type*} [Field Fq]
    (c : ConjClassesIn (mSet n Fq)) :
    Subgroup.centralizer {(conjClassInRep (mSet n Fq) c).1} =
      containerStabilizer Fq (mClassContainerSet c) :=
  centralizer_eq_containerStabilizer (isSparseSubset_mClassContainerSet c)
    (conjClassInRep_mem_container c)

private noncomputable def mClassContainerSubtype {n : ℕ} {Fq : Type*} [Field Fq]
    (c : ConjClassesIn (mSet n Fq)) : {I : Finset (Fin n) // IsSparseSubset n I} :=
  ⟨mClassContainerSet c, isSparseSubset_mClassContainerSet c⟩

private noncomputable def mClassFiberEquivContainerClasses {n : ℕ} (Fq : Type*) [Field Fq]
    (I : {I : Finset (Fin n) // IsSparseSubset n I}) :
    {c : ConjClassesIn (mSet n Fq) // mClassContainerSubtype c = I} ≃
      {c : ConjClasses (TwoDiagonalGroup n Fq) // (c.carrier : Set _) ⊆ container Fq I.1} where
  toFun c := ⟨c.1.conjClass, congrArg Subtype.val c.2 ▸ subset_container_mClassContainerSet c.1⟩
  invFun c := ⟨⟨c.1, fun _ hg ↦ by
      rw [mSet_eq_biUnion_container]; exact Set.mem_iUnion₂.mpr ⟨I.1, I.2, c.2 hg⟩⟩,
    Subtype.ext (mClassContainerSet_eq_of_subset I.2 c.2)⟩
  left_inv _ := Subtype.ext (ConjClassesIn.ext rfl)
  right_inv _ := Subtype.ext rfl

/-- Explicit bijection between conjugacy classes `ConjClassesIn (mSet n Fq)` and dependent pairs
  `⟨⟨I, hI⟩, (u, v)⟩` of a sparse subset `I ⊆ Fin n` and container class invariants. -/
noncomputable def conjClassesInMSetEquivSigmaParams (n : ℕ) (Fq : Type*) [Field Fq] :
    ConjClassesIn (mSet n Fq) ≃
      Σ I : {I : Finset (Fin n) // IsSparseSubset n I},
        (I.1 → Fqˣ) × (Fin (bInvariantCount I.1) → Fq) :=
  let _ := Classical.decEq Fq
  (Equiv.sigmaFiberEquiv (mClassContainerSubtype (n := n) (Fq := Fq))).symm.trans
    (Equiv.sigmaCongrRight fun I ↦
      (mClassFiberEquivContainerClasses Fq I).trans (containerClassesEquiv Fq I.1))

@[simp]
theorem conjClassesInMSetEquivSigmaParams_fst {n : ℕ} {Fq : Type*} [Field Fq]
    (c : ConjClassesIn (mSet n Fq)) :
    (conjClassesInMSetEquivSigmaParams n Fq c).1 =
      ⟨mClassContainerSet c, isSparseSubset_mClassContainerSet c⟩ := by rfl

/-- Linear character `Z_{G_n}(γ_c) →* ℂˣ` assigned to `c : ConjClassesIn (mSet n Fq)` (`1 ≤ n`) by
  transporting `stabilizerLinearChar` with `(modelCoeffA, modelCoeffB)`. -/
noncomputable def mClassStabilizerChar {n : ℕ} {Fq : Type*} [Field Fq]
    (hn : 1 ≤ n) (e : AddChar Fq ℂ) (c : ConjClassesIn (mSet n Fq)) :
    Subgroup.centralizer {(conjClassInRep (mSet n Fq) c).1} →* ℂˣ :=
  let p := conjClassesInMSetEquivSigmaParams n Fq c
  have hcent : Subgroup.centralizer {(conjClassInRep (mSet n Fq) c).1} =
      containerStabilizer Fq p.1.1 := by
    rw [conjClassesInMSetEquivSigmaParams_fst]
    exact centralizer_conjClassInRep_eq_containerStabilizer c
  (stabilizerLinearChar e p.1.1 p.1.2 (modelCoeffA hn p.1.2 p.2.1 p.2.2)
    (modelCoeffB hn p.1.2 p.2.1 p.2.2)
    (isValidStabilizerCharCoeff_modelCoeff hn p.1.2 p.2.1 p.2.2).2).comp
    (MulEquiv.subgroupCongr hcent).toMonoidHom

/-- Induced finite-dimensional representation `Ind_{Z_{G_n}(γ_c)}^{G_n} χ_c`. -/
noncomputable def mClassIndFDRep {n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    (hn : 1 ≤ n) (e : AddChar Fq ℂ) (c : ConjClassesIn (mSet n Fq)) :
    FDRep ℂ (TwoDiagonalGroup n Fq) :=
  TauCeti.indFDRep (FDRep.ofLinearCharacter (mClassStabilizerChar hn e c))

/-- Unfolding identity for `mClassIndFDRep`. -/
theorem mClassIndFDRep_def {n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    (hn : 1 ≤ n) (e : AddChar Fq ℂ) (c : ConjClassesIn (mSet n Fq)) :
    mClassIndFDRep hn e c =
      TauCeti.indFDRep (FDRep.ofLinearCharacter (mClassStabilizerChar hn e c)) := by rfl

private lemma finite_twoDiagonalGroup (n : ℕ) (Fq : Type*) [CommRing Fq] [Finite Fq] :
    Finite (TwoDiagonalGroup n Fq) :=
  Finite.of_equiv ((Fin n → Fq) × (Fin (n - 1) → Fq)) (elemEquiv n Fq)

private lemma character_indFDRep_subgroupCongr {k G : Type*} [Field k] [Group G] [Finite G]
    {H₁ H₂ : Subgroup G} (h : H₁ = H₂) (χ : H₂ →* kˣ) :
    (TauCeti.indFDRep
      (FDRep.ofLinearCharacter (χ.comp (MulEquiv.subgroupCongr h).toMonoidHom))).character =
      (TauCeti.indFDRep (FDRep.ofLinearCharacter χ)).character := by
  subst h
  rw [show χ.comp (MulEquiv.subgroupCongr rfl).toMonoidHom = χ from MonoidHom.ext fun _ ↦ rfl]

private lemma finrank_indFDRep_subgroupCongr {k G : Type*} [Field k] [Group G] [Finite G]
    {H₁ H₂ : Subgroup G} (h : H₁ = H₂) (χ : H₂ →* kˣ) :
    Module.finrank k (TauCeti.indFDRep
      (FDRep.ofLinearCharacter (χ.comp (MulEquiv.subgroupCongr h).toMonoidHom))) =
      Module.finrank k (TauCeti.indFDRep (FDRep.ofLinearCharacter χ)) := by
  subst h
  rw [show χ.comp (MulEquiv.subgroupCongr rfl).toMonoidHom = χ from MonoidHom.ext fun _ ↦ rfl]

/-- The character of `mClassIndFDRep hn e c` coincides with the character of `indStabilizerFDRep`
  for the parameter tuple `conjClassesInMSetEquivSigmaParams n Fq c`. -/
theorem character_mClassIndFDRep_eq_indStabilizerFDRep {n : ℕ} {Fq : Type*} [Field Fq]
    [Fintype Fq] (hn : 1 ≤ n) (e : AddChar Fq ℂ) (c : ConjClassesIn (mSet n Fq)) :
    let p := conjClassesInMSetEquivSigmaParams n Fq c
    (mClassIndFDRep hn e c).character =
      (indStabilizerFDRep e p.1.1 p.1.2 (modelCoeffA hn p.1.2 p.2.1 p.2.2)
        (modelCoeffB hn p.1.2 p.2.1 p.2.2)
        (isValidStabilizerCharCoeff_modelCoeff hn p.1.2 p.2.1 p.2.2).2).character := by
  intro p
  have _ := finite_twoDiagonalGroup n Fq
  rw [mClassIndFDRep_def, indStabilizerFDRep_def]
  dsimp only [mClassStabilizerChar]
  exact character_indFDRep_subgroupCongr _ _

/-- Dimension formula `dim_ℂ (mClassIndFDRep hn e c) = |Fq|^{|I⁻|}`. -/
@[simp]
theorem finrank_mClassIndFDRep {n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    (hn : 1 ≤ n) (e : AddChar Fq ℂ) (c : ConjClassesIn (mSet n Fq)) :
    Module.finrank ℂ (mClassIndFDRep hn e c) =
      Fintype.card Fq ^ (sparseMinus (mClassContainerSet c)).card := by
  have _ := finite_twoDiagonalGroup n Fq
  let p := conjClassesInMSetEquivSigmaParams n Fq c
  have hcent : Subgroup.centralizer {(conjClassInRep (mSet n Fq) c).1} =
      containerStabilizer Fq p.1.1 := by
    rw [conjClassesInMSetEquivSigmaParams_fst]
    exact centralizer_conjClassInRep_eq_containerStabilizer c
  have hm : mClassIndFDRep hn e c = TauCeti.indFDRep (FDRep.ofLinearCharacter
      ((stabilizerLinearChar e p.1.1 p.1.2 (modelCoeffA hn p.1.2 p.2.1 p.2.2)
        (modelCoeffB hn p.1.2 p.2.1 p.2.2)
        (isValidStabilizerCharCoeff_modelCoeff hn p.1.2 p.2.1 p.2.2).2).comp
        (MulEquiv.subgroupCongr hcent).toMonoidHom)) := rfl
  rw [hm, finrank_indFDRep_subgroupCongr, ← indStabilizerFDRep_def, finrank_indStabilizerFDRep,
    congrArg Subtype.val (conjClassesInMSetEquivSigmaParams_fst c)]

/-- Direct-sum model representation `⨁_{c ⊆ M} Ind_{Z_{G_n}(γ_c)}^{G_n} χ_c` of
  `TwoDiagonalGroup n Fq` over `ℂ`. -/
noncomputable def twoDiagonalModelRep {n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    (hn : 1 ≤ n) (e : AddChar Fq ℂ) :
    Representation ℂ (TwoDiagonalGroup n Fq)
      (∀ c : ConjClassesIn (mSet n Fq), mClassIndFDRep hn e c) :=
  piRep fun c ↦ (mClassIndFDRep hn e c).ρ

/-- Unfolding identity for `twoDiagonalModelRep`. -/
theorem twoDiagonalModelRep_def {n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    (hn : 1 ≤ n) (e : AddChar Fq ℂ) :
    twoDiagonalModelRep hn e = piRep fun c ↦ (mClassIndFDRep hn e c).ρ := by rfl

/-- Bundled `FDRep` version of `twoDiagonalModelRep`. -/
noncomputable def twoDiagonalModelFDRep {n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    (hn : 1 ≤ n) (e : AddChar Fq ℂ) : FDRep ℂ (TwoDiagonalGroup n Fq) :=
  have _ := finite_twoDiagonalGroup n Fq
  FDRep.ofShrink (twoDiagonalModelRep hn e)

/-- Equivariant linear equivalence between `(twoDiagonalModelFDRep hn e).ρ` and
  `twoDiagonalModelRep hn e`. -/
noncomputable def twoDiagonalModelFDRepEquiv {n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    (hn : 1 ≤ n) (e : AddChar Fq ℂ) :
    Representation.Equiv (twoDiagonalModelFDRep hn e).ρ (twoDiagonalModelRep hn e) :=
  have _ := finite_twoDiagonalGroup n Fq
  FDRep.ofShrinkEquiv (twoDiagonalModelRep hn e)

/-- Character of `twoDiagonalModelFDRep` equals `(twoDiagonalModelRep hn e).character`. -/
@[simp]
theorem character_twoDiagonalModelFDRep {n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    (hn : 1 ≤ n) (e : AddChar Fq ℂ) :
    (twoDiagonalModelFDRep hn e).character = (twoDiagonalModelRep hn e).character := by
  have _ := finite_twoDiagonalGroup n Fq
  ext g; simp [twoDiagonalModelFDRep, FDRep.character_ofShrink]

/-- Equivariant `1`-dimensional line-bundle lifting cocycle on `mSet n Fq` extending the family of
  centralizer characters `mClassStabilizerChar hn e`. -/
noncomputable def twoDiagonalModelCocycle {n : ℕ} {Fq : Type*} [Field Fq]
    (hn : 1 ≤ n) (e : AddChar Fq ℂ) : TwoDiagonalGroup n Fq → mSet n Fq → ℂˣ :=
  extendCentralizerChars (mSet n Fq) (isAdInvariant_mSet n Fq)
    (conjClassInRep (mSet n Fq)) (mk_conjClassInRep (mSet n Fq)) (mClassStabilizerChar hn e)

/-- `twoDiagonalModelCocycle hn e` satisfies the equivariant lifting cocycle condition. -/
theorem isLiftingCocycle_twoDiagonalModelCocycle {n : ℕ} {Fq : Type*} [Field Fq]
    (hn : 1 ≤ n) (e : AddChar Fq ℂ) :
    IsLiftingCocycle (mSet n Fq) (isAdInvariant_mSet n Fq) (twoDiagonalModelCocycle hn e) :=
  isLiftingCocycle_extendCentralizerChars (mSet n Fq) (isAdInvariant_mSet n Fq)
    (conjClassInRep (mSet n Fq)) (mk_conjClassInRep (mSet n Fq)) (mClassStabilizerChar hn e)

/-- Geometric twisted-function model representation of `TwoDiagonalGroup n Fq` on sections
  `mSet n Fq → ℂ` of the equivariant line bundle defined by `twoDiagonalModelCocycle hn e`. -/
noncomputable def twoDiagonalTwistedModelRep {n : ℕ} {Fq : Type*} [Field Fq]
    (hn : 1 ≤ n) (e : AddChar Fq ℂ) :
    Representation ℂ (TwoDiagonalGroup n Fq) (mSet n Fq → ℂ) :=
  twistedFunctionRep (mSet n Fq) (isAdInvariant_mSet n Fq)
    (twoDiagonalModelCocycle hn e) (isLiftingCocycle_twoDiagonalModelCocycle hn e)

/-- `twoDiagonalTwistedModelRep hn e` and `twoDiagonalModelRep hn e` have identical characters. -/
theorem character_twoDiagonalTwistedModelRep_eq_modelRep {n : ℕ} {Fq : Type*} [Field Fq]
    [Fintype Fq] (hn : 1 ≤ n) (e : AddChar Fq ℂ) :
    (twoDiagonalTwistedModelRep hn e).character = (twoDiagonalModelRep hn e).character := by
  let _ := finite_twoDiagonalGroup n Fq
  rw [twoDiagonalTwistedModelRep,
    character_twistedFunctionRep_eq_sum_indFDRep (mSet n Fq) (isAdInvariant_mSet n Fq)
      (twoDiagonalModelCocycle hn e) (isLiftingCocycle_twoDiagonalModelCocycle hn e)
      (conjClassInRep (mSet n Fq)) (mk_conjClassInRep (mSet n Fq)),
    twoDiagonalModelRep_def, character_piRep]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hχ : cocycleCentralizerChar (mSet n Fq) (isAdInvariant_mSet n Fq)
      (twoDiagonalModelCocycle hn e) (isLiftingCocycle_twoDiagonalModelCocycle hn e)
      (conjClassInRep (mSet n Fq) c) = mClassStabilizerChar hn e c :=
    cocycleCentralizerChar_extendCentralizerChars (mSet n Fq) (isAdInvariant_mSet n Fq)
      (conjClassInRep (mSet n Fq)) (mk_conjClassInRep (mSet n Fq)) (mClassStabilizerChar hn e) c
  rw [hχ]; rfl

/-- The geometric twisted-function representation `twoDiagonalTwistedModelRep hn e` is isomorphic
  to the direct-sum model representation `twoDiagonalModelRep hn e`. -/
theorem nonempty_equiv_twoDiagonalTwistedModelRep {n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    (hn : 1 ≤ n) (e : AddChar Fq ℂ) :
    Nonempty ((twoDiagonalTwistedModelRep hn e).Equiv (twoDiagonalModelRep hn e)) := by
  let _ := finite_twoDiagonalGroup n Fq
  let _ : Fintype (mSet n Fq) := Fintype.ofFinite (mSet n Fq)
  refine nonempty_equiv_directSum_of_character_eq_sum (fun c ↦ (mClassIndFDRep hn e c).ρ)
    (twoDiagonalTwistedModelRep hn e) ?_
  rw [character_twoDiagonalTwistedModelRep_eq_modelRep, twoDiagonalModelRep_def, character_piRep]

/-- Closed-form character formula for `mClassIndFDRep hn e c` at `elem α β` (`e ≠ 1`) in terms of
  `conjClassesInMSetEquivSigmaParams n Fq c = ⟨⟨I, hI⟩, (u, v)⟩`. -/
theorem character_mClassIndFDRep_elem {n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] (hn : 1 ≤ n) {e : AddChar Fq ℂ} (he : e ≠ 1)
    (c : ConjClassesIn (mSet n Fq)) (α : Fin n → Fq) (β : Fin (n - 1) → Fq) :
    let p := conjClassesInMSetEquivSigmaParams n Fq c
    let A := modelCoeffA hn p.1.2 p.2.1 p.2.2
    let B := modelCoeffB hn p.1.2 p.2.1 p.2.2
    (mClassIndFDRep hn e c).character (elem α β) =
      if (∀ i ∈ oddBlockStarts (yZeroComposition B) ∩ sparseMinus p.1.1, α i = 0) ∧
          coadjointXShift α B = 0 then
        (Fintype.card Fq : ℂ) ^ (sparseMinus p.1.1).card *
          ((∏ i ∈ sparsePlus p.1.1, e (A i * α i)) * (∏ j : Fin (n - 1), e (B j * β j)))
      else 0 := by
  intro p A B
  rw [character_mClassIndFDRep_eq_indStabilizerFDRep hn e c,
    character_indStabilizerFDRep_elem e he p.1.1 p.1.2 A B
      (isValidStabilizerCharCoeff_modelCoeff hn p.1.2 p.2.1 p.2.2).2 α β]
  exact if_congr (stabilizerAdjCondition_modelCoeffB_iff hn p.1.2 p.2.1 p.2.2 α) rfl rfl

/-- Summed coadjoint-orbit character term attached to `y : Fin (n - 1) → Fq` at `elem α β`. -/
noncomputable def flockOrbitCharTerm {n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    (e : AddChar Fq ℂ) (y : Fin (n - 1) → Fq) (α : Fin n → Fq) (β : Fin (n - 1) → Fq) : ℂ :=
  let _ := Classical.decEq Fq
  if coadjointXShift α y = 0 then
    (Fintype.card Fq : ℂ) ^ orbitHalfDim (yZeroComposition y) *
      (∏ i ∈ oddBlockStarts (yZeroComposition y), ∑ x : Fq, e (x * α i)) *
      (∏ j : Fin (n - 1), e (y j * β j))
  else 0

/-- Unfolding identity for `flockOrbitCharTerm`. -/
theorem flockOrbitCharTerm_def {n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (e : AddChar Fq ℂ) (y : Fin (n - 1) → Fq) (α : Fin n → Fq) (β : Fin (n - 1) → Fq) :
    flockOrbitCharTerm e y α β =
      if coadjointXShift α y = 0 then
        (Fintype.card Fq : ℂ) ^ orbitHalfDim (yZeroComposition y) *
          (∏ i ∈ oddBlockStarts (yZeroComposition y), ∑ x : Fq, e (x * α i)) *
          (∏ j : Fin (n - 1), e (y j * β j))
      else 0 := by
  unfold flockOrbitCharTerm; dsimp only; split_ifs <;> rfl

private lemma prod_sum_addChar_eq_ite {n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {e : AddChar Fq ℂ} (he : e ≠ 1) (S : Finset (Fin n)) (α : Fin n → Fq) :
    (∏ i ∈ S, ∑ x : Fq, e (x * α i)) =
      if ∀ i ∈ S, α i = 0 then (Fintype.card Fq : ℂ) ^ S.card else 0 := by
  have hprim : e.IsPrimitive := AddChar.IsPrimitive.of_ne_one he
  have hterm : ∀ i : Fin n, (∑ x : Fq, e (x * α i)) =
      if α i = 0 then (Fintype.card Fq : ℂ) else 0 := fun i ↦ by
    rw [AddChar.sum_mulShift (α i) hprim, Nat.cast_ite, Nat.cast_zero]
  simp_rw [hterm]
  by_cases hall : ∀ i ∈ S, α i = 0
  · rw [ite_eq_left hall, Finset.prod_eq_pow_card fun i hi ↦ ite_eq_left (hall i hi)]
  · rw [ite_eq_right hall]; push Not at hall
    rcases hall with ⟨i, hi, hne⟩; exact Finset.prod_eq_zero hi (ite_eq_right hne)

private lemma sum_pi_finset_prod_addChar {n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    (e : AddChar Fq ℂ) (S : Finset (Fin n)) (α : Fin n → Fq) :
    (∑ w : S → Fq, ∏ i ∈ S, e ((if hi : i ∈ S then w ⟨i, hi⟩ else 0) * α i)) =
      ∏ i ∈ S, ∑ x : Fq, e (x * α i) := by
  have hprod : ∀ w : S → Fq, (∏ i ∈ S, e ((if hi : i ∈ S then w ⟨i, hi⟩ else 0) * α i)) =
      ∏ i : S, e (w i * α i.1) := fun w ↦ by
    rw [← Finset.prod_attach S]
    exact Finset.prod_congr rfl fun i _ ↦ by simp only [i.2, ↓reduceDIte]
  simp_rw [hprod, ← Fintype.prod_sum fun (i : S) (x : Fq) ↦ e (x * α i.1)]
  exact Finset.prod_attach S fun i ↦ ∑ x : Fq, e (x * α i)

private noncomputable def modelParamChar {n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    (hn : 1 ≤ n) (e : AddChar Fq ℂ) {I : Finset (Fin n)} (hI : IsSparseSubset n I)
    (uv : (I → Fqˣ) × (Fin (bInvariantCount I) → Fq)) : TwoDiagonalGroup n Fq → ℂ :=
  (indStabilizerFDRep e I hI (modelCoeffA hn hI uv.1 uv.2) (modelCoeffB hn hI uv.1 uv.2)
    (isValidStabilizerCharCoeff_modelCoeff hn hI uv.1 uv.2).2).character

private lemma container_char_sum_of_nontrivial {n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] {I : Finset (Fin n)} (hn : 1 ≤ n) (hI : IsSparseSubset n I) (hne : I ≠ ∅)
    (hI_ne : I ≠ {⟨0, hn⟩}) {e : AddChar Fq ℂ} (he : e ≠ 1)
    (α : Fin n → Fq) (β : Fin (n - 1) → Fq) :
    (∑ uv : (I → Fqˣ) × (Fin (bInvariantCount I) → Fq), modelParamChar hn e hI uv (elem α β)) =
      ∑ y : {y : Fin (n - 1) → Fq //
          yZeroComposition y ∈ ((flockContainerEquiv hn).symm ⟨I, hI⟩).carrier},
        flockOrbitCharTerm e y.1 α β := by
  have heqv := Fintype.sum_equiv (modelCoeffEquivOfNeSingletonZero hn hI hI_ne)
    (fun uv ↦ modelParamChar hn e hI uv (elem α β))
    (fun yw ↦ if (∀ i ∈ oddBlockStarts (yZeroComposition yw.1.1) ∩ sparseMinus I, α i = 0) ∧
        coadjointXShift α yw.1.1 = 0 then
      (Fintype.card Fq : ℂ) ^ (sparseMinus I).card *
        ((∏ i ∈ activeAlphas hn I,
            e ((if hi : i ∈ activeAlphas hn I then yw.2 ⟨i, hi⟩ else 0) * α i)) *
          (∏ j : Fin (n - 1), e (yw.1.1 j * β j)))
    else 0)
    fun uv ↦ by
      dsimp only [modelParamChar]; rw [character_indStabilizerFDRep_elem e he I hI _ _ _ α β]
      refine if_congr (stabilizerAdjCondition_modelCoeffB_iff hn hI uv.1 uv.2 α) ?_ rfl
      congr 2; rw [← Finset.prod_subset (activeAlphas_subset_sparsePlus hn hI)]
      · refine Finset.prod_congr rfl fun i hi ↦ ?_; simp only [hi, ↓reduceDIte]; rfl
      · intro i _ hi_not
        have hne0 : ¬ (I = {⟨0, hn⟩} ∧ i = ⟨0, hn⟩) := fun h ↦ hI_ne h.1
        rw [modelCoeffA_def, dite_eq_right hi_not, dite_eq_right hne0, zero_mul, e.map_zero_eq_one]
  rw [heqv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  dsimp only; rw [flockOrbitCharTerm_def]
  by_cases hsh : coadjointXShift α y.1 = 0
  · simp only [hsh, and_true, ↓reduceIte]
    have hact := oddBlockStarts_inter_sparsePlus_eq_activeAlphas hn hI hne hI_ne y.2
    have hdim := orbitHalfDim_add_card_oddBlockStarts_inter_sparseMinus hn hI y.2
    have hpart : oddBlockStarts (yZeroComposition y.1) =
        (oddBlockStarts (yZeroComposition y.1) ∩ sparseMinus I) ∪
          (oddBlockStarts (yZeroComposition y.1) ∩ sparsePlus I) := by
      rw [← Finset.inter_union_distrib_left, sparseMinus_union_sparsePlus, Finset.inter_univ]
    have hdisj : Disjoint (oddBlockStarts (yZeroComposition y.1) ∩ sparseMinus I)
        (oddBlockStarts (yZeroComposition y.1) ∩ sparsePlus I) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
        (disjoint_sparseMinus_sparsePlus I)
    conv_rhs => rw [hpart, Finset.prod_union hdisj, hact,
      prod_sum_addChar_eq_ite he (oddBlockStarts (yZeroComposition y.1) ∩ sparseMinus I) α]
    by_cases hα0 : ∀ i ∈ oddBlockStarts (yZeroComposition y.1) ∩ sparseMinus I, α i = 0
    · simp only [ite_eq_left hα0]
      have hpull : (∑ x : activeAlphas hn I → Fq, (Fintype.card Fq : ℂ) ^ (sparseMinus I).card *
            ((∏ i ∈ activeAlphas hn I,
                e ((if hi : i ∈ activeAlphas hn I then x ⟨i, hi⟩ else 0) * α i)) *
              ∏ j : Fin (n - 1), e (y.1 j * β j))) =
          (Fintype.card Fq : ℂ) ^ (sparseMinus I).card *
            (∑ x : activeAlphas hn I → Fq, ∏ i ∈ activeAlphas hn I,
              e ((if hi : i ∈ activeAlphas hn I then x ⟨i, hi⟩ else 0) * α i)) *
            (∏ j : Fin (n - 1), e (y.1 j * β j)) := by
        rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hpull, sum_pi_finset_prod_addChar, ← hdim, pow_add]; ring
    · simp only [ite_eq_right hα0, Finset.sum_const_zero, mul_zero, zero_mul]
  · simp [hsh]

private lemma container_char_sum_empty_add_singleton_zero {n : ℕ} {Fq : Type*} [Field Fq]
    [Fintype Fq] [DecidableEq Fq] (hn : 1 ≤ n) {e : AddChar Fq ℂ} (he : e ≠ 1)
    (α : Fin n → Fq) (β : Fin (n - 1) → Fq) :
    (∑ uv, modelParamChar hn e (isSparseSubset_empty n) uv (elem α β)) +
      (∑ uv, modelParamChar hn e (isSparseSubset_singleton (⟨0, hn⟩ : Fin n)) uv (elem α β)) =
      flockOrbitCharTerm e 0 α β := by
  have h0_ne : (∅ : Finset (Fin n)) ≠ {⟨0, hn⟩} := by simp
  have hemp : (∑ uv, modelParamChar hn e (isSparseSubset_empty n) uv (elem α β)) =
      ∏ i ∈ Finset.univ.erase ⟨0, hn⟩, ∑ x : Fq, e (x * α i) := by
    have heqv := Fintype.sum_equiv
      (modelCoeffEquivOfNeSingletonZero hn (isSparseSubset_empty n) h0_ne)
      (fun uv ↦ modelParamChar hn e (isSparseSubset_empty n) uv (elem α β))
      (fun yw ↦ ∏ i ∈ activeAlphas hn (∅ : Finset (Fin n)),
        e ((if hi : i ∈ activeAlphas hn (∅ : Finset (Fin n)) then yw.2 ⟨i, hi⟩ else 0) * α i))
      fun uv ↦ by
        dsimp only [modelParamChar]
        rw [character_indStabilizerFDRep_elem e he ∅ (isSparseSubset_empty n) _ _ _ α β]
        simp only [modelCoeffB_empty, stabilizerAdjCondition_def, sparseMinus_empty,
          Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_self, ↓reduceIte,
          Finset.card_empty, pow_zero, Pi.zero_apply, zero_mul, e.map_zero_eq_one,
          Finset.prod_const_one, mul_one, one_mul, sparsePlus_empty]
        rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ ⟨0, hn⟩),
          modelCoeffA_empty_zero, zero_mul, e.map_zero_eq_one, mul_one,
          show Finset.univ.erase (⟨0, hn⟩ : Fin n) = activeAlphas hn ∅ by
            ext; simp [Finset.mem_erase, and_comm]]
        refine Finset.prod_congr rfl fun i hi ↦ ?_; simp only [hi, ↓reduceDIte]; rfl
    rw [heqv, Fintype.sum_prod_type]
    let F₀ : EvenFlock n := ⟨Composition.ones n, isEvenFlockTail_ones n⟩
    have huniq : Fintype.card {y : Fin (n - 1) → Fq //
        yZeroComposition y ∈
          ((flockContainerEquiv hn).symm ⟨∅, isSparseSubset_empty n⟩).carrier} = 1 := by
      have hF0 : (flockContainerEquiv hn).symm ⟨∅, isSparseSubset_empty n⟩ = Sum.inl F₀ :=
        (flockContainerEquiv hn).injective (Subtype.ext (by
          rw [Equiv.apply_symm_apply, flockContainerEquiv_inl_coe, evenFlockSparse_ones]))
      rw [hF0]
      refine Fintype.card_eq_one_iff.mpr ⟨⟨0, ?_⟩, fun ⟨y, hy⟩ ↦ Subtype.ext ?_⟩
      · rw [Flock.carrier_inl, yZeroComposition_zero]; exact F₀.tail_mem_carrier
      · rw [Flock.carrier_inl,
          (EvenFlock.eq_ones_of_orbitHalfDim_eq_zero F₀ (orbitHalfDim_ones n)).2.2,
          Finset.mem_singleton, yZeroComposition_eq_ones_iff] at hy
        exact hy
    simp only [Finset.sum_const, Finset.card_univ, huniq, one_smul, sum_pi_finset_prod_addChar]
    rw [show activeAlphas hn (∅ : Finset (Fin n)) = Finset.univ.erase ⟨0, hn⟩ by
      ext; simp [Finset.mem_erase, and_comm]]
  have hsing :
      (∑ uv, modelParamChar hn e (isSparseSubset_singleton (⟨0, hn⟩ : Fin n)) uv (elem α β)) =
        (∑ u₀ : Fqˣ, e ((u₀ : Fq) * α ⟨0, hn⟩)) *
          (∏ i ∈ Finset.univ.erase ⟨0, hn⟩, ∑ x : Fq, e (x * α i)) := by
    let I₁ : Finset (Fin n) := {⟨0, hn⟩}
    have hI₁ : IsSparseSubset n I₁ := isSparseSubset_singleton ⟨0, hn⟩
    have heqv := Fintype.sum_equiv (modelCoeffEquivSingletonZero hn)
      (fun uv ↦ modelParamChar hn e hI₁ uv (elem α β))
      (fun uw ↦ if ∀ i ∈ sparseMinus I₁, α i = 0 then
        (Fintype.card Fq : ℂ) ^ (sparseMinus I₁).card *
          (e ((uw.1 : Fq) * α ⟨0, hn⟩) *
            ∏ i ∈ activeAlphas hn I₁,
              e ((if hi : i ∈ activeAlphas hn I₁ then uw.2 ⟨i, hi⟩ else 0) * α i))
      else 0)
      fun uv ↦ by
        dsimp only [modelParamChar]; rw [character_indStabilizerFDRep_elem e he I₁ hI₁ _ _ _ α β]
        have hadj_iff : stabilizerAdjCondition I₁ (modelCoeffB hn hI₁ uv.1 uv.2) α ↔
            ∀ i ∈ sparseMinus I₁, α i = 0 := by simp [I₁, stabilizerAdjCondition_def]
        refine if_congr hadj_iff ?_ rfl
        simp only [I₁, modelCoeffB_singleton_zero, Pi.zero_apply, zero_mul, e.map_zero_eq_one,
          Finset.prod_const_one, mul_one]
        congr 1
        have h0p : (⟨0, hn⟩ : Fin n) ∈ sparsePlus {⟨0, hn⟩} :=
          subset_sparsePlus hI₁ (Finset.mem_singleton_self _)
        rw [← Finset.mul_prod_erase (sparsePlus {⟨0, hn⟩}) _ h0p,
          modelCoeffA_singleton_zero_apply_zero]
        congr 1
        rw [show (sparsePlus ({⟨0, hn⟩} : Finset (Fin n))).erase ⟨0, hn⟩ =
          activeAlphas hn {⟨0, hn⟩} by ext; simp [Finset.mem_erase, and_comm]]
        refine Finset.prod_congr rfl fun i hi ↦ ?_; simp only [hi, ↓reduceDIte]; rfl
    rw [heqv, Fintype.sum_prod_type]
    have hpart : Finset.univ.erase (⟨0, hn⟩ : Fin n) = sparseMinus I₁ ∪ activeAlphas hn I₁ := by
      ext i
      simp only [I₁, activeAlphas_singleton_zero, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, mem_sparsePlus_iff]
      exact ⟨fun hne ↦ if hm : i ∈ sparseMinus {⟨0, hn⟩} then Or.inl hm else Or.inr ⟨hm, hne⟩,
        fun | Or.inl hm => fun heq ↦ by
                subst heq; exact mem_sparsePlus_iff.mp
                  (subset_sparsePlus hI₁ (Finset.mem_singleton_self _)) hm
            | Or.inr ⟨_, hne⟩ => hne⟩
    have hdisj : Disjoint (sparseMinus I₁) (activeAlphas hn I₁) :=
      Disjoint.mono_right (activeAlphas_subset_sparsePlus hn hI₁)
        (disjoint_sparseMinus_sparsePlus I₁)
    rw [hpart, Finset.prod_union hdisj, prod_sum_addChar_eq_ite he (sparseMinus I₁) α]
    by_cases hα0 : ∀ i ∈ sparseMinus I₁, α i = 0
    · simp only [ite_eq_left hα0]
      rw [← sum_pi_finset_prod_addChar, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u₀ _ ↦ ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
    · simp only [ite_eq_right hα0, Finset.sum_const_zero, zero_mul, mul_zero]
  rw [hemp, hsing, flockOrbitCharTerm_def]
  have hsh0 : coadjointXShift α (0 : Fin (n - 1) → Fq) = 0 := by ext i; simp [coadjointXShift_def]
  simp only [hsh0, ↓reduceIte, yZeroComposition_zero, orbitHalfDim_ones, pow_zero, one_mul,
    oddBlockStarts_ones, Pi.zero_apply, zero_mul, e.map_zero_eq_one, Finset.prod_const_one,
    mul_one]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hn⟩)]
  have hsum_units : 1 + (∑ u₀ : Fqˣ, e ((u₀ : Fq) * α ⟨0, hn⟩)) = ∑ x : Fq, e (x * α ⟨0, hn⟩) := by
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ (0 : Fq)), zero_mul,
      e.map_zero_eq_one, add_comm]
    congr 1
    exact Finset.sum_bij (fun (u₀ : Fqˣ) _ ↦ (u₀ : Fq))
      (fun u₀ _ ↦ Finset.mem_erase.mpr ⟨u₀.ne_zero, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Units.ext h)
      (fun x hx ↦ ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  linear_combination hsum_units * (∏ i ∈ Finset.univ.erase ⟨0, hn⟩, ∑ x : Fq, e (x * α i))

private lemma notMem_ones_of_nontrivial_sparse {n : ℕ} (hn : 1 ≤ n)
    {S : {I : Finset (Fin n) // IsSparseSubset n I}} (hS_emp : S.1 ≠ ∅)
    (hS_zero : S.1 ≠ {⟨0, hn⟩}) :
    Composition.ones n ∉ ((flockContainerEquiv hn).symm S).carrier := fun hmem ↦ by
  rcases (mem_flock_carrier_ones_iff _).mp hmem with h0 | h1
  · let F₀ : EvenFlock n := ⟨Composition.ones n, isEvenFlockTail_ones n⟩
    have h0' : (flockContainerEquiv hn).symm S = Sum.inl F₀ := h0
    have hS := congrArg (fun F ↦ (flockContainerEquiv hn F).1) h0'
    rw [Equiv.apply_symm_apply, flockContainerEquiv_inl_coe] at hS
    exact hS_emp (hS.trans (evenFlockSparse_ones hn))
  · let F₁ : OddFlock n := ⟨Composition.ones n, isOddFlockHead_ones n⟩
    have h1' : (flockContainerEquiv hn).symm S = Sum.inr F₁ := h1
    have hS := congrArg (fun F ↦ (flockContainerEquiv hn F).1) h1'
    rw [Equiv.apply_symm_apply, flockContainerEquiv_inr_coe] at hS
    exact hS_zero (hS.trans (oddFlockSparse_ones hn))

private noncomputable def nonzeroYFlockSparse {n : ℕ} {Fq : Type*} [Field Fq] (hn : 1 ≤ n)
    (y : {y : Fin (n - 1) → Fq // y ≠ 0}) :
    {S : {I : Finset (Fin n) // IsSparseSubset n I} // S.1 ≠ ∅ ∧ S.1 ≠ {⟨0, hn⟩}} :=
  have hP_ne : yZeroComposition y.1 ≠ Composition.ones n :=
    mt (yZeroComposition_eq_ones_iff y.1).mp y.2
  let Fl := (existsUnique_flock_of_ne_ones hP_ne).choose
  have hFl_mem : yZeroComposition y.1 ∈ Fl.carrier :=
    (existsUnique_flock_of_ne_ones hP_ne).choose_spec.1
  let S := flockContainerEquiv hn Fl
  ⟨S, ⟨fun hemp ↦ by
    let F₀ : EvenFlock n := ⟨Composition.ones n, isEvenFlockTail_ones n⟩
    have hFl0 : Fl = Sum.inl F₀ := (flockContainerEquiv hn).injective (Subtype.ext (by
      change S.1 = _; rw [hemp, flockContainerEquiv_inl_coe, evenFlockSparse_ones]))
    rw [hFl0, Flock.carrier_inl,
      (EvenFlock.eq_ones_of_orbitHalfDim_eq_zero F₀ (orbitHalfDim_ones n)).2.2] at hFl_mem
    exact hP_ne (Finset.mem_singleton.mp hFl_mem),
  fun hsing ↦ by
    let F₁ : OddFlock n := ⟨Composition.ones n, isOddFlockHead_ones n⟩
    have hFl1 : Fl = Sum.inr F₁ := (flockContainerEquiv hn).injective (Subtype.ext (by
      change S.1 = _; rw [hsing, flockContainerEquiv_inr_coe, oddFlockSparse_ones]))
    rw [hFl1, Flock.carrier_inr,
      (OddFlock.eq_ones_of_orbitHalfDim_eq_zero F₁ (orbitHalfDim_ones n)).2.2] at hFl_mem
    exact hP_ne (Finset.mem_singleton.mp hFl_mem)⟩⟩

private lemma nonzeroYFlockSparse_mem {n : ℕ} {Fq : Type*} [Field Fq] (hn : 1 ≤ n)
    (y : {y : Fin (n - 1) → Fq // y ≠ 0}) :
    yZeroComposition y.1 ∈
      ((flockContainerEquiv hn).symm (nonzeroYFlockSparse hn y).1).carrier := by
  dsimp only [nonzeroYFlockSparse]; rw [Equiv.symm_apply_apply]
  exact (existsUnique_flock_of_ne_ones
    (mt (yZeroComposition_eq_ones_iff y.1).mp y.2)).choose_spec.1

private lemma nonzeroYFlockSparse_eq {n : ℕ} {Fq : Type*} [Field Fq] (hn : 1 ≤ n)
    (I : {S : {I : Finset (Fin n) // IsSparseSubset n I} // S.1 ≠ ∅ ∧ S.1 ≠ {⟨0, hn⟩}})
    (y : Fin (n - 1) → Fq)
    (hy_mem : yZeroComposition y ∈ ((flockContainerEquiv hn).symm I.1).carrier) (hy_ne : y ≠ 0) :
    nonzeroYFlockSparse hn ⟨y, hy_ne⟩ = I := by
  apply Subtype.ext; dsimp only [nonzeroYFlockSparse]
  have hP_ne : yZeroComposition y ≠ Composition.ones n :=
    mt (yZeroComposition_eq_ones_iff y).mp hy_ne
  rw [((existsUnique_flock_of_ne_ones hP_ne).choose_spec.2 _ hy_mem).symm, Equiv.apply_symm_apply]

private lemma sigma_subtype_ext {α β : Type*} {P : α → β → Prop}
    {p q : Σ a : α, {b : β // P a b}} (h1 : p.1 = q.1) (h2 : p.2.1 = q.2.1) : p = q := by
  rcases p with ⟨a, b, hb⟩; rcases q with ⟨a', b', hb'⟩; dsimp only at h1 h2; subst h1 h2; rfl

private noncomputable def nonzeroYEquivSigmaFlock {n : ℕ} {Fq : Type*} [Field Fq] (hn : 1 ≤ n) :
    {y : Fin (n - 1) → Fq // y ≠ 0} ≃
      Σ I : {S : {I : Finset (Fin n) // IsSparseSubset n I} // S.1 ≠ ∅ ∧ S.1 ≠ {⟨0, hn⟩}},
        {y : Fin (n - 1) → Fq //
          yZeroComposition y ∈ ((flockContainerEquiv hn).symm I.1).carrier} where
  toFun y := ⟨nonzeroYFlockSparse hn y, ⟨y.1, nonzeroYFlockSparse_mem hn y⟩⟩
  invFun p := ⟨p.2.1, fun hy0 ↦
    notMem_ones_of_nontrivial_sparse hn p.1.2.1 p.1.2.2 (by simpa [hy0] using p.2.2)⟩
  left_inv _ := Subtype.ext rfl
  right_inv := fun ⟨I, ⟨y, hy_mem⟩⟩ ↦
    sigma_subtype_ext (nonzeroYFlockSparse_eq hn I y hy_mem fun hy0 ↦
      notMem_ones_of_nontrivial_sparse hn I.2.1 I.2.2 (by simpa [hy0] using hy_mem)) rfl

/-- Global character expansion of `twoDiagonalModelRep hn e` (`e ≠ 1`) at `elem α β` as the sum of
  `flockOrbitCharTerm e y α β` over all `y : Fin (n - 1) → Fq`. -/
theorem character_twoDiagonalModelRep_elem {n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    (hn : 1 ≤ n) {e : AddChar Fq ℂ} (he : e ≠ 1) (α : Fin n → Fq) (β : Fin (n - 1) → Fq) :
    (twoDiagonalModelRep hn e).character (elem α β) =
      ∑ y : Fin (n - 1) → Fq, flockOrbitCharTerm e y α β := by
  classical
  rw [twoDiagonalModelRep_def, character_piRep_apply]
  have heqv := Fintype.sum_equiv (conjClassesInMSetEquivSigmaParams n Fq)
    (fun c ↦ (mClassIndFDRep hn e c).character (elem α β))
    (fun p ↦ modelParamChar hn e p.1.2 p.2 (elem α β))
    fun c ↦ congrFun (character_mClassIndFDRep_eq_indStabilizerFDRep hn e c) (elem α β)
  change (∑ c, (mClassIndFDRep hn e c).character (elem α β)) = _
  rw [heqv, Fintype.sum_sigma]
  let S₀ : {I : Finset (Fin n) // IsSparseSubset n I} := ⟨∅, isSparseSubset_empty n⟩
  let S₁ : {I : Finset (Fin n) // IsSparseSubset n I} := ⟨{⟨0, hn⟩}, isSparseSubset_singleton _⟩
  have hS01 : S₀ ≠ S₁ := fun h ↦ by have hv := congrArg Subtype.val h; simp [S₀, S₁] at hv
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ S₀),
    ← Finset.add_sum_erase (Finset.univ.erase S₀) _
      (Finset.mem_erase.mpr ⟨hS01.symm, Finset.mem_univ S₁⟩),
    ← add_assoc, container_char_sum_empty_add_singleton_zero hn he α β]
  conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (n - 1) → Fq))]
  congr 1
  have hsub_y : (∑ y ∈ Finset.univ.erase (0 : Fin (n - 1) → Fq), flockOrbitCharTerm e y α β) =
      ∑ y : {y : Fin (n - 1) → Fq // y ≠ 0}, flockOrbitCharTerm e y.1 α β := by
    rw [← Finset.sum_coe_sort]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun y ↦ by simp [Finset.mem_erase])
      _ _ fun _ ↦ rfl
  have heqv_y := Fintype.sum_equiv (nonzeroYEquivSigmaFlock hn)
    (fun y ↦ flockOrbitCharTerm e y.1 α β) (fun p ↦ flockOrbitCharTerm e p.2.1 α β) (fun _ ↦ rfl)
  rw [hsub_y, heqv_y, Fintype.sum_sigma]
  let rem := (Finset.univ.erase S₀).erase S₁
  rw [← Finset.sum_coe_sort rem]
  let eS : {x // x ∈ rem} ≃
      {S : {I : Finset (Fin n) // IsSparseSubset n I} // S.1 ≠ ∅ ∧ S.1 ≠ {⟨0, hn⟩}} :=
    Equiv.subtypeEquivRight fun S ↦ by
      simp only [rem, S₀, S₁, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Subtype.ext_iff]
      exact and_comm
  exact Fintype.sum_equiv eS _ _ fun x ↦
    container_char_sum_of_nontrivial hn x.1.2 (eS x).2.1 (eS x).2.2 he α β

/-- Bundled `FDRep` character expansion of `twoDiagonalModelFDRep hn e` (`e ≠ 1`) at `elem α β`. -/
theorem character_twoDiagonalModelFDRep_elem {n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    (hn : 1 ≤ n) {e : AddChar Fq ℂ} (he : e ≠ 1) (α : Fin n → Fq) (β : Fin (n - 1) → Fq) :
    (twoDiagonalModelFDRep hn e).character (elem α β) =
      ∑ y : Fin (n - 1) → Fq, flockOrbitCharTerm e y α β := by
  rw [character_twoDiagonalModelFDRep, character_twoDiagonalModelRep_elem hn he]

end Papers.arxiv_2507_03769
