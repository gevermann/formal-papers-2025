module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Dawson, Oleg Shuvaev, José Felipe
   Voloch, "Greedy capsets", arXiv:2502.06005, https://arxiv.org/abs/2502.06005v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.CapSet
public import PaperLib.Geometry.Incidence.AffineLinePencil
public import PaperLib.Geometry.Incidence.TernaryHyperplanes
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.AffineSpace.Restrict
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Capsets, Greedy Constructions, and Complete Capsets Over $\mathbb{F}_3$

Core definitions and foundational properties for Dawson–Shuvaev–Voloch (*Greedy capsets*,
`arXiv:2502.06005`):

1. **Capsets**: `IsCapset` (subsets of an affine space over `ZMod 3` containing no affine line),
   with characterisations via pairs of distinct points, third collinear points, zero-sum triples
   `p + q + r = 0` in vector spaces, equivalence with `Finset.IsCapSet` on `Fin d → ZMod 3`,
   affine equivalences, and subspace restriction.
2. **Line pencils in subsets**: `linesThroughIn` and `lineCountIn`, measuring the number of affine
   lines passing through a point and contained in a given subset `S`, together with affine
   invariance and capset characterization.
3. **Greedy constructions and recursive structure**: `IsGreedyStep`, `IsGreedyCapsetFrom`,
   `IsGreedyCapset`, and the recursive hyperplane-removal structure `HasGreedyStructureOfDim` and
   `HasGreedyStructure`, along with explicit sequence equivalence and base cases in dimensions `0`
   and `1`.
4. **Complete capsets and joint non-vacuity witnesses**: `IsCompleteCapset`,
   `IsCompleteFinsetCapset`, and explicit non-vacuity witnesses in `Fin 2 → ZMod 3` and
   `Fin 1 → ZMod 3`.

## Main declarations

* `Papers.arxiv_2502_06005.IsCapset`, `isCapset_def`, `isCapset_iff`,
  `isCapset_iff_not_subset_affineSpan_pair`, `isCapset_iff_third_point_notMem`,
  `isCapset_vec_iff_add_ne_zero`, `isCapset_coe_iff_finsetIsCapSet`,
  `isCapset_image_affineEquiv`, `isCapset_subtype_iff`.
* `Papers.arxiv_2502_06005.linesThroughIn`, `lineCountIn`, `mem_linesThroughIn_iff`,
  `not_isCapset_iff_exists_lineCountIn_pos`, `lineCountIn_image_affineEquiv`.
* `Papers.arxiv_2502_06005.IsGreedyStep`, `IsGreedyCapsetFrom`, `IsGreedyCapset`,
  `isGreedyCapsetFrom_iff_exists_seq`, `isGreedyCapset_iff_exists_seq`,
  `isGreedyCapset_image_affineEquiv`, `isGreedyCapset_of_finrank_eq_zero`,
  `isGreedyCapset_of_finrank_eq_one`.
* `Papers.arxiv_2502_06005.HasGreedyStructureOfDim`,
  `Papers.arxiv_2502_06005.HasGreedyStructure`,
  `hasGreedyStructure_zero_iff`, `hasGreedyStructure_succ_iff`,
  `hasGreedyStructure_succ_iff_pair`.
* `Papers.arxiv_2502_06005.IsCompleteCapset`, `isCompleteCapset_def`, `isCompleteCapset_iff`,
  `isCompleteCapset_iff_not_ssubset`, `IsCompleteFinsetCapset`, `isCompleteFinsetCapset_def`,
  `isCompleteFinsetCapset_iff`, `isCompleteCapset_coe_iff`.
* `Papers.arxiv_2502_06005.finOneZModThree_greedyCapset_witness`,
  `Papers.arxiv_2502_06005.finTwoZModThree_incomplete_capset_witness`.

## Source correspondence

Corresponds to Section 2 and Section 3 (`\label{def:greedy}`, recursive
structure of `\label{thm:main}`, and `\label{def:complete}`) of `arXiv:2502.06005v1`.

## Formalization Notes

None.
-/

public section

open AffineSubspace
open PaperLib.AffineSubspace hiding IsHyperplane
open scoped Affine

abbrev AffineSubspace.IsHyperplane := @PaperLib.AffineSubspace.IsHyperplane

namespace Papers.arxiv_2502_06005

/-! ### 1. Capsets Over `ZMod 3` -/

section Capsets

variable {V P : Type*} [AddCommGroup V] [Module (ZMod 3) V] [AddTorsor V P]

/-- A subset `C` of an affine space `P` over `ZMod 3` is a **capset** if it does not contain any
affine line. -/
def IsCapset (C : Set P) : Prop :=
  ∀ L : AffineSubspace (ZMod 3) P, L.IsLine → ¬ (L : Set P) ⊆ C

/-- Definitional unfolding of `IsCapset`. -/
lemma isCapset_def (C : Set P) :
    IsCapset C = (∀ L : AffineSubspace (ZMod 3) P, L.IsLine → ¬ (L : Set P) ⊆ C) := by
  unfold IsCapset
  rfl

/-- Characterization of `IsCapset`. -/
@[simp, grind =]
lemma isCapset_iff {C : Set P} :
    IsCapset C ↔ ∀ L : AffineSubspace (ZMod 3) P, L.IsLine → ¬ (L : Set P) ⊆ C := by
  unfold IsCapset
  rfl

/-- A subset `C` is a capset if and only if for every two distinct points `p, q ∈ C`, the line
`line[ZMod 3, p, q]` is not contained in `C`. -/
theorem isCapset_iff_not_subset_affineSpan_pair {C : Set P} :
    IsCapset C ↔ ∀ ⦃p q : P⦄, p ∈ C → q ∈ C → p ≠ q → ¬ (line[ZMod 3, p, q] : Set P) ⊆ C := by
  refine ⟨fun hC p q _ _ hpq hsub ↦ hC _ (isLine_affineSpan_pair hpq) hsub, fun h L hL hsub ↦ ?_⟩
  obtain ⟨⟨p, hpL⟩, ⟨q, hqL⟩, hpq⟩ := hL.nontrivial
  have hpq' : p ≠ q := fun heq ↦ hpq (Subtype.ext heq)
  exact h (hsub hpL) (hsub hqL) hpq'
    ((hL.eq_affineSpan_pair hpL hqL hpq').symm ▸ hsub)

/-- A subset `C` is a capset if and only if for every two distinct points `p, q ∈ C`, their third
collinear point `(-1 : ZMod 3) • (q -ᵥ p) +ᵥ p` does not lie in `C`. -/
theorem isCapset_iff_third_point_notMem {C : Set P} :
    IsCapset C ↔
      ∀ ⦃p q : P⦄, p ∈ C → q ∈ C → p ≠ q → (-1 : ZMod 3) • (q -ᵥ p) +ᵥ p ∉ C := by
  rw [isCapset_iff_not_subset_affineSpan_pair]
  refine ⟨fun h p q hp hq hpq hr ↦ h hp hq hpq fun x hx ↦ ?_,
    fun h p q hp hq hpq hsub ↦ h hp hq hpq
      (hsub ((mem_affineSpan_pair_zmod_three_iff p q _).mpr (Or.inr (Or.inr rfl))))⟩
  rcases (mem_affineSpan_pair_zmod_three_iff p q x).mp hx with rfl | rfl | rfl
  · exact hp
  · exact hq
  · exact hr

/-- In a `ZMod 3`-vector space `V`, a subset `C` is a capset if and only if no three distinct
points `p, q, r ∈ C` satisfy `p + q + r = 0`. -/
theorem isCapset_vec_iff_add_ne_zero {C : Set V} :
    IsCapset C ↔
      ∀ ⦃p q r : V⦄, p ∈ C → q ∈ C → r ∈ C → p + q + r = 0 → p = q ∧ q = r := by
  rw [isCapset_iff_not_subset_affineSpan_pair]
  refine ⟨fun h p q r hp hq hr hsum ↦ ?_, fun h p q hp hq hpq hsub ↦ ?_⟩
  · by_cases hpq : p = q
    · subst hpq
      refine ⟨rfl, ?_⟩
      have h111 : (1 : ZMod 3) + 1 + 1 = 0 := by decide
      have h3 : p + p + p = 0 := by
        calc p + p + p = ((1 : ZMod 3) + 1 + 1) • p := by simp [add_smul, one_smul]
          _ = (0 : ZMod 3) • p := by rw [h111]
          _ = 0 := zero_smul (ZMod 3) p
      have hrp : r = p := by
        calc r = r + 0 := (add_zero r).symm
          _ = r + (p + p + p) := by rw [h3]
          _ = (p + p + r) + p := by abel
          _ = 0 + p := by rw [hsum]
          _ = p := zero_add p
      exact hrp.symm
    · have hr_mem : r ∈ line[ZMod 3, p, q] := mem_affineSpan_pair_zmod_three_of_add_eq_zero hsum
      have hsub : (line[ZMod 3, p, q] : Set V) ⊆ C := by
        intro x hx
        rcases (mem_affineSpan_pair_zmod_three_iff_add p q x).mp hx with rfl | rfl | rfl
        · exact hp
        · exact hq
        · have hneg : -p - q = r := by
            calc -p - q = -(p + q + r) + r := by abel
              _ = -0 + r := by rw [hsum]
              _ = r := by simp
          exact hneg ▸ hr
      exact absurd hsub (h hp hq hpq)
  · have hr_mem : (-p - q) ∈ line[ZMod 3, p, q] :=
      (mem_affineSpan_pair_zmod_three_iff_add p q _).mpr (Or.inr (Or.inr rfl))
    have hsum : p + q + (-p - q) = 0 := by abel
    exact hpq (h hp hq (hsub hr_mem) hsum).1

/-- Equivalence between `IsCapset (A : Set (Fin d → ZMod 3))` and `Finset.IsCapSet A`. -/
theorem isCapset_coe_iff_finsetIsCapSet {d : ℕ} (A : Finset (Fin d → ZMod 3)) :
    IsCapset (A : Set (Fin d → ZMod 3)) ↔ A.IsCapSet := by
  rw [isCapset_vec_iff_add_ne_zero, Finset.isCapSet_iff]
  exact ⟨fun h x hx y hy z hz hsum ↦ h hx hy hz hsum,
    fun h p q r hp hq hr hsum ↦ h p hp q hq r hr hsum⟩

/-- Any subset of a capset is a capset. -/
lemma IsCapset.mono {C₁ C₂ : Set P} (hsub : C₁ ⊆ C₂) (hC₂ : IsCapset C₂) : IsCapset C₁ :=
  fun L hL hL₁ ↦ hC₂ L hL (hL₁.trans hsub)

/-- Affine equivalences preserve capsets. -/
theorem isCapset_image_affineEquiv {V' P' : Type*} [AddCommGroup V'] [Module (ZMod 3) V']
    [AddTorsor V' P'] (e : P ≃ᵃ[ZMod 3] P') (C : Set P) :
    IsCapset (e '' C) ↔ IsCapset C := by
  refine ⟨fun he L hL hLC ↦ he (L.map e.toAffineMap) (hL.map e) ?_,
    fun hC L' hL' hL'e ↦ hC (L'.map e.symm.toAffineMap) (hL'.map e.symm) ?_⟩
  · rintro _ ⟨x, hxL, rfl⟩
    exact Set.mem_image_of_mem e (hLC hxL)
  · rintro x ⟨y, hyL', rfl⟩
    obtain ⟨z, hzC, hzy⟩ := hL'e hyL'
    have heq : z = e.symm y := by rw [← hzy, e.symm_apply_apply]
    exact heq ▸ hzC

/-- A subset `C` of a nonempty affine subspace `H` is a capset in `H` if and only if its ambient
image `Subtype.val '' C` is a capset in `P`. -/
theorem isCapset_subtype_iff {H : AffineSubspace (ZMod 3) P} [Nonempty H] (C : Set H) :
    IsCapset C ↔ IsCapset (Subtype.val '' C) := by
  refine ⟨fun hC L' hL' hsub ↦ ?_, fun hC L hL hsub ↦ ?_⟩
  · have hL'H : L' ≤ H := fun x hx ↦ by
      obtain ⟨y, _, rfl⟩ := hsub hx
      exact y.2
    have hEq : (L'.comap H.subtype).map H.subtype = L' := by
      ext x
      simp only [mem_map, mem_comap, subtype_apply, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hL'H hx, hx⟩⟩
    have hLc : (L'.comap H.subtype).IsLine := by
      rw [isLine_subtype_iff, hEq]
      exact hL'
    refine hC (L'.comap H.subtype) hLc fun y hy ↦ ?_
    obtain ⟨z, hzC, hzy⟩ := hsub hy
    exact (Subtype.ext hzy) ▸ hzC
  · refine hC (L.map H.subtype) ((isLine_subtype_iff L).mp hL) ?_
    rintro _ ⟨y, hyL, rfl⟩
    exact Set.mem_image_of_mem Subtype.val (hsub hyL)

end Capsets

/-! ### 2. Line Pencils Contained in a Subset -/

section SubsetLinePencils

variable {V P : Type*} [AddCommGroup V] [Module (ZMod 3) V] [AddTorsor V P]

/-- The finite set of affine lines passing through `p` and contained in `S`. -/
noncomputable def linesThroughIn [Finite P] (S : Set P) (p : P) :
    Finset (AffineSubspace (ZMod 3) P) := by
  classical
  exact (linesThrough (ZMod 3) p).filter fun L ↦ (L : Set P) ⊆ S

/-- Definitional unfolding of `linesThroughIn`. -/
lemma linesThroughIn_def [Finite P] (S : Set P) (p : P) :
    linesThroughIn S p =
      (by classical exact (linesThrough (ZMod 3) p).filter fun L ↦ (L : Set P) ⊆ S) := by
  unfold linesThroughIn
  rfl

/-- Membership characterization for `linesThroughIn`. -/
@[simp, grind =]
lemma mem_linesThroughIn_iff [Finite P] {S : Set P} {p : P} {L : AffineSubspace (ZMod 3) P} :
    L ∈ linesThroughIn S p ↔ L.IsLine ∧ p ∈ L ∧ (L : Set P) ⊆ S := by
  classical
  simp only [linesThroughIn, Finset.mem_filter, mem_linesThrough_iff, and_assoc]

/-- The number of affine lines passing through `p` and contained in `S`. -/
noncomputable def lineCountIn [Finite P] (S : Set P) (p : P) : ℕ :=
  (linesThroughIn S p).card

/-- Definitional unfolding of `lineCountIn`. -/
lemma lineCountIn_def [Finite P] (S : Set P) (p : P) :
    lineCountIn S p = (linesThroughIn S p).card := by
  unfold lineCountIn
  rfl

/-- A subset `S` fails to be a capset if and only if some point `p ∈ S` has
`0 < lineCountIn S p`. -/
theorem not_isCapset_iff_exists_lineCountIn_pos [Finite P] {S : Set P} :
    ¬ IsCapset S ↔ ∃ p ∈ S, 0 < lineCountIn S p := by
  rw [isCapset_iff]
  push Not
  refine ⟨fun ⟨L, hL, hLS⟩ ↦ ?_, fun ⟨p, _, hpos⟩ ↦ ?_⟩
  · obtain ⟨p, hpL⟩ := hL.nonempty
    refine ⟨p, hLS hpL, Finset.card_pos.mpr ⟨L, mem_linesThroughIn_iff.mpr ⟨hL, hpL, hLS⟩⟩⟩
  · obtain ⟨L, hmem⟩ := Finset.card_pos.mp hpos
    rcases mem_linesThroughIn_iff.mp hmem with ⟨hL, _, hLS⟩
    exact ⟨L, hL, hLS⟩

/-- A subset `S` is a capset if and only if every point `p ∈ S` has `lineCountIn S p = 0`. -/
theorem isCapset_iff_forall_lineCountIn_eq_zero [Finite P] {S : Set P} :
    IsCapset S ↔ ∀ p ∈ S, lineCountIn S p = 0 := by
  have hiff := not_congr (not_isCapset_iff_exists_lineCountIn_pos (S := S))
  push Not at hiff
  simpa [Nat.le_zero] using hiff

/-- Affine equivalences preserve `lineCountIn`. -/
theorem lineCountIn_image_affineEquiv {V' P' : Type*} [AddCommGroup V'] [Module (ZMod 3) V']
    [AddTorsor V' P'] [Finite P] [Finite P'] (e : P ≃ᵃ[ZMod 3] P') (S : Set P) (p : P) :
    lineCountIn (e '' S) (e p) = lineCountIn S p := by
  classical
  simp only [lineCountIn_def]
  refine Finset.card_bij (fun L' _ ↦ L'.map e.symm.toAffineMap) ?_ ?_ ?_
  · intro L' hL'
    rcases mem_linesThroughIn_iff.mp hL' with ⟨hL', hepL', hL'S⟩
    refine mem_linesThroughIn_iff.mpr ⟨hL'.map e.symm, mem_map.mpr ⟨e p, hepL', by simp⟩, ?_⟩
    rintro _ ⟨y, hyL', rfl⟩
    obtain ⟨z, hzS, hzy⟩ := hL'S hyL'
    have heq : z = e.symm y := by rw [← hzy, e.symm_apply_apply]
    exact heq ▸ hzS
  · intro L₁ _ L₂ _ h
    ext y
    have := SetLike.ext_iff.mp h (e.symm y)
    simpa [e.symm.injective.eq_iff] using this
  · intro L hL
    rcases mem_linesThroughIn_iff.mp hL with ⟨hL, hpL, hLS⟩
    refine ⟨L.map e.toAffineMap, mem_linesThroughIn_iff.mpr
      ⟨hL.map e, mem_map.mpr ⟨p, hpL, rfl⟩, fun y hy ↦ ?_⟩, ?_⟩
    · obtain ⟨x, hxL, rfl⟩ := mem_map.mp hy
      exact Set.mem_image_of_mem e (hLS hxL)
    · rw [map_map]
      ext x
      simp

end SubsetLinePencils

/-! ### 3. Greedy Constructions and Recursive Structure -/

section GreedyConstructions

variable {V P : Type*} [AddCommGroup V] [Module (ZMod 3) V] [AddTorsor V P]

/-- One step of the greedy capset removal procedure: `S'` is obtained from `S` by removing a point
`p ∈ S` whose contained line count `lineCountIn S p` is positive and maximal on `S`. -/
def IsGreedyStep [Finite P] (S S' : Set P) : Prop :=
  ∃ p ∈ S, 0 < lineCountIn S p ∧ (∀ q ∈ S, lineCountIn S q ≤ lineCountIn S p) ∧ S' = S \ {p}

/-- Definitional unfolding of `IsGreedyStep`. -/
lemma isGreedyStep_def [Finite P] (S S' : Set P) :
    IsGreedyStep S S' =
      (∃ p ∈ S, 0 < lineCountIn S p ∧ (∀ q ∈ S, lineCountIn S q ≤ lineCountIn S p) ∧
        S' = S \ {p}) := by
  unfold IsGreedyStep
  rfl

/-- Characterization of `IsGreedyStep`. -/
@[simp, grind =]
lemma isGreedyStep_iff [Finite P] {S S' : Set P} :
    IsGreedyStep S S' ↔
      ∃ p ∈ S, 0 < lineCountIn S p ∧ (∀ q ∈ S, lineCountIn S q ≤ lineCountIn S p) ∧
        S' = S \ {p} := by
  unfold IsGreedyStep
  rfl

/-- If `IsGreedyStep S S'` holds, then `S` is not a capset. -/
lemma IsGreedyStep.not_isCapset [Finite P] {S S' : Set P} (h : IsGreedyStep S S') :
    ¬ IsCapset S := by
  obtain ⟨p, hpS, hpos, _, _⟩ := isGreedyStep_iff.mp h
  exact not_isCapset_iff_exists_lineCountIn_pos.mpr ⟨p, hpS, hpos⟩

/-- Affine equivalences preserve `IsGreedyStep`. -/
theorem isGreedyStep_image_affineEquiv {V' P' : Type*} [AddCommGroup V'] [Module (ZMod 3) V']
    [AddTorsor V' P'] [Finite P] [Finite P'] (e : P ≃ᵃ[ZMod 3] P') (S S' : Set P) :
    IsGreedyStep (e '' S) (e '' S') ↔ IsGreedyStep S S' := by
  simp only [isGreedyStep_iff]
  refine ⟨fun ⟨p', hp'eS, hpos, hmax, hdiff⟩ ↦ ?_, fun ⟨p, hpS, hpos, hmax, hdiff⟩ ↦ ?_⟩
  · obtain ⟨p, hpS, rfl⟩ := hp'eS
    refine ⟨p, hpS, (lineCountIn_image_affineEquiv e S p).symm ▸ hpos, fun q hqS ↦ ?_, ?_⟩
    · have hle := hmax (e q) (Set.mem_image_of_mem e hqS)
      rwa [lineCountIn_image_affineEquiv, lineCountIn_image_affineEquiv] at hle
    · ext x
      rw [← e.injective.mem_set_image, hdiff]
      simp [e.injective.eq_iff]
  · refine ⟨e p, Set.mem_image_of_mem e hpS,
      (lineCountIn_image_affineEquiv e S p).symm ▸ hpos, fun q' hq'eS ↦ ?_, ?_⟩
    · obtain ⟨q, hqS, rfl⟩ := hq'eS
      rw [lineCountIn_image_affineEquiv, lineCountIn_image_affineEquiv]
      exact hmax q hqS
    · rw [hdiff, Set.image_sdiff e.injective, Set.image_singleton]

/-- `IsGreedyCapsetFrom S C` holds if `C` can be obtained from `S` by a finite sequence of greedy
point removals stopping when a capset is reached. -/
inductive IsGreedyCapsetFrom [Finite P] : Set P → Set P → Prop
  | stop {S : Set P} (hS : IsCapset S) : IsGreedyCapsetFrom S S
  | step {S S' C : Set P} (hstep : IsGreedyStep S S') (hrest : IsGreedyCapsetFrom S' C) :
      IsGreedyCapsetFrom S C

/-- The output of a greedy construction is a capset. -/
lemma IsGreedyCapsetFrom.isCapset [Finite P] {S C : Set P} (h : IsGreedyCapsetFrom S C) :
    IsCapset C := by
  induction h with
  | stop hS => exact hS
  | step _ _ ih => exact ih

/-- Every greedy construction from `S` produces a subset of `S`. -/
lemma IsGreedyCapsetFrom.subset [Finite P] {S C : Set P} (h : IsGreedyCapsetFrom S C) :
    C ⊆ S := by
  induction h with
  | stop => exact Set.Subset.rfl
  | step hstep _ ih =>
    obtain ⟨_, _, _, _, rfl⟩ := isGreedyStep_iff.mp hstep
    exact ih.trans Set.sdiff_subset

/-- Concatenation of greedy step sequences preserves `IsGreedyCapsetFrom`. -/
lemma IsGreedyCapsetFrom.trans [Finite P] {S₁ S₂ C : Set P}
    (h₁ : IsGreedyCapsetFrom S₁ S₂) (h₂ : IsGreedyCapsetFrom S₂ C) :
    IsGreedyCapsetFrom S₁ C := by
  induction h₁ with
  | stop => exact h₂
  | step hstep _ ih => exact IsGreedyCapsetFrom.step hstep (ih h₂)

private lemma exists_seq_imp_isGreedyCapsetFrom [Finite P] :
    ∀ (k : ℕ) (S₀ : Set P) (S : ℕ → Set P) (C : Set P),
      S 0 = S₀ → (∀ i < k, IsGreedyStep (S i) (S (i + 1))) → S k = C → IsCapset C →
        IsGreedyCapsetFrom S₀ C
  | 0, _, S, C, h0, _, hk, hC => by
    subst h0 hk
    exact IsGreedyCapsetFrom.stop hC
  | m + 1, S₀, S, C, h0, hsteps, hk, hC => by
    have hstep0 : IsGreedyStep S₀ (S 1) := h0 ▸ hsteps 0 (Nat.zero_lt_succ m)
    have hrest : IsGreedyCapsetFrom (S 1) C :=
      exists_seq_imp_isGreedyCapsetFrom m (S 1) (fun j ↦ S (j + 1)) C rfl
        (fun i hi ↦ hsteps (i + 1) (Nat.succ_lt_succ hi)) hk hC
    exact IsGreedyCapsetFrom.step hstep0 hrest

/-- `IsGreedyCapsetFrom S₀ C` holds if and only if there is a finite sequence `S 0, ..., S k` with
`S 0 = S₀`, `S k = C`, `IsGreedyStep (S i) (S (i + 1))` for all `i < k`, and `IsCapset C`. -/
theorem isGreedyCapsetFrom_iff_exists_seq [Finite P] {S₀ C : Set P} :
    IsGreedyCapsetFrom S₀ C ↔
      ∃ (k : ℕ) (S : ℕ → Set P),
        S 0 = S₀ ∧ (∀ i < k, IsGreedyStep (S i) (S (i + 1))) ∧ S k = C ∧ IsCapset C := by
  refine ⟨fun h ↦ ?_, fun ⟨k, S, h0, hsteps, hk, hC⟩ ↦
    exists_seq_imp_isGreedyCapsetFrom k S₀ S C h0 hsteps hk hC⟩
  induction h with
  | @stop S hS =>
    exact ⟨0, fun _ ↦ S, rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero i), rfl, hS⟩
  | @step S₁ S₂ C hstep _ ih =>
    obtain ⟨k, S, rfl, hsteps, rfl, hC⟩ := ih
    refine ⟨k + 1, fun i ↦ match i with | 0 => S₁ | j + 1 => S j, rfl, fun i hi ↦ ?_, rfl, hC⟩
    cases i with
    | zero => exact hstep
    | succ j => exact hsteps j (Nat.succ_lt_succ_iff.mp hi)

/-- A subset `C` of a finite affine space `P` over `ZMod 3` is a **greedy capset** if it is
generated by a greedy construction starting from `Set.univ`. -/
def IsGreedyCapset [Finite P] (C : Set P) : Prop :=
  IsGreedyCapsetFrom Set.univ C

/-- Definitional unfolding of `IsGreedyCapset`. -/
lemma isGreedyCapset_def [Finite P] (C : Set P) :
    IsGreedyCapset C = IsGreedyCapsetFrom Set.univ C := by
  unfold IsGreedyCapset
  rfl

/-- Characterization of `IsGreedyCapset`. -/
@[simp, grind =]
lemma isGreedyCapset_iff [Finite P] {C : Set P} :
    IsGreedyCapset C ↔ IsGreedyCapsetFrom Set.univ C := by
  unfold IsGreedyCapset
  rfl

/-- Every greedy capset is a capset. -/
lemma IsGreedyCapset.isCapset [Finite P] {C : Set P} (hC : IsGreedyCapset C) : IsCapset C :=
  IsGreedyCapsetFrom.isCapset (isGreedyCapset_iff.mp hC)

/-- Sequential characterisation of `IsGreedyCapset`: starting from `S 0 = Set.univ`, each step
removes a point of maximal positive line count until `S k = C` is a capset. -/
theorem isGreedyCapset_iff_exists_seq [Finite P] {C : Set P} :
    IsGreedyCapset C ↔
      ∃ (k : ℕ) (S : ℕ → Set P),
        S 0 = Set.univ ∧ (∀ i < k, IsGreedyStep (S i) (S (i + 1))) ∧ S k = C ∧ IsCapset C := by
  rw [isGreedyCapset_iff, isGreedyCapsetFrom_iff_exists_seq]

/-- Affine equivalences preserve greedy capsets. -/
theorem isGreedyCapset_image_affineEquiv {V' P' : Type*} [AddCommGroup V'] [Module (ZMod 3) V']
    [AddTorsor V' P'] [Finite P] [Finite P'] (e : P ≃ᵃ[ZMod 3] P') (C : Set P) :
    IsGreedyCapset (e '' C) ↔ IsGreedyCapset C := by
  rw [isGreedyCapset_iff, isGreedyCapset_iff, isGreedyCapsetFrom_iff_exists_seq,
    isGreedyCapsetFrom_iff_exists_seq]
  refine ⟨fun ⟨k, S, h0, hsteps, hk, hC⟩ ↦ ?_, fun ⟨k, S, h0, hsteps, hk, hC⟩ ↦ ?_⟩
  · have himg : ∀ T : Set P', e '' (e.symm '' T) = T := fun T ↦ by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa using hx
      · intro hy
        exact ⟨e.symm y, by simpa using hy, e.apply_symm_apply y⟩
    refine ⟨k, fun i ↦ e.symm '' S i, ?_, fun i hi ↦ ?_, ?_, ?_⟩
    · dsimp only
      rw [h0]
      ext x
      simp
    · dsimp only
      rw [← isGreedyStep_image_affineEquiv e, himg, himg]
      exact hsteps i hi
    · dsimp only
      rw [hk]
      ext x
      simp [e.injective.mem_set_image]
    · exact (isCapset_image_affineEquiv e C).mp hC
  · refine ⟨k, fun i ↦ e '' S i, ?_, fun i hi ↦ ?_, ?_, ?_⟩
    · dsimp only
      rw [h0]
      ext y
      exact ⟨fun _ ↦ Set.mem_univ y, fun _ ↦ ⟨e.symm y, Set.mem_univ _, e.apply_symm_apply y⟩⟩
    · exact (isGreedyStep_image_affineEquiv e (S i) (S (i + 1))).mpr (hsteps i hi)
    · dsimp only
      rw [hk]
    · exact (isCapset_image_affineEquiv e C).mpr hC

/-- In a `0`-dimensional affine space over `ZMod 3`, the unique greedy capset is `Set.univ`. -/
theorem isGreedyCapset_of_finrank_eq_zero [FiniteDimensional (ZMod 3) V] [Finite P]
    (h0 : Module.finrank (ZMod 3) V = 0) {C : Set P} :
    IsGreedyCapset C ↔ C = Set.univ := by
  have huniv : IsCapset (Set.univ : Set P) := by
    intro L hL _
    obtain ⟨⟨p, _⟩, ⟨q, _⟩, hpq⟩ := hL.nontrivial
    have htop0 : (⊤ : AffineSubspace (ZMod 3) P).direction = ⊥ := by
      rw [← Submodule.finrank_eq_zero, direction_top, finrank_top]
      exact h0
    have hv0 : q -ᵥ p = 0 := by
      rw [← Submodule.mem_bot (ZMod 3), ← htop0]
      exact vsub_mem_direction (mem_top (ZMod 3) V q) (mem_top (ZMod 3) V p)
    exact hpq (Subtype.ext (vsub_eq_zero_iff_eq.mp hv0).symm)
  refine ⟨fun hC ↦ ?_, fun hC ↦ ?_⟩
  · rw [isGreedyCapset_iff] at hC
    cases hC with
    | stop => rfl
    | step hstep => exact absurd huniv hstep.not_isCapset
  · subst hC
    exact isGreedyCapset_iff.mpr (IsGreedyCapsetFrom.stop huniv)

/-- In a `1`-dimensional affine space over `ZMod 3`, a subset `C` is a greedy capset if and only if
`C = Set.univ \ {p}` for some point `p : P`. -/
theorem isGreedyCapset_of_finrank_eq_one [FiniteDimensional (ZMod 3) V] [Finite P]
    (h1 : Module.finrank (ZMod 3) V = 1) {C : Set P} :
    IsGreedyCapset C ↔ ∃ p : P, C = Set.univ \ {p} := by
  have htop : (⊤ : AffineSubspace (ZMod 3) P).IsLine := by
    rw [isLine_iff, direction_top, finrank_top]
    exact h1
  have hdiff_cap : ∀ p : P, IsCapset (Set.univ \ {p}) := by
    intro p L hL hsub
    have hEq : L = ⊤ := by
      have : Module.Finite (ZMod 3) (⊤ : AffineSubspace (ZMod 3) P).direction :=
        htop.finite_direction
      obtain ⟨x, hxL⟩ := hL.nonempty
      have hle : L.direction ≤ (⊤ : AffineSubspace (ZMod 3) P).direction := by
        rw [direction_top]
        exact le_top
      exact ext_of_direction_eq
        (Submodule.eq_of_le_of_finrank_eq hle
          (by rw [hL.finrank_direction, direction_top, finrank_top, h1]))
        ⟨x, hxL, mem_top (ZMod 3) V x⟩
    have hpL : p ∈ L := hEq ▸ mem_top (ZMod 3) V p
    exact (hsub hpL).2 rfl
  refine ⟨fun hC ↦ ?_, fun ⟨p, hpC⟩ ↦ ?_⟩
  · rw [isGreedyCapset_iff] at hC
    cases hC with
    | stop huniv =>
      exfalso
      exact huniv ⊤ htop (fun x _ ↦ Set.mem_univ x)
    | @step _ S₁ _ hstep hrest =>
      obtain ⟨p, _, _, _, rfl⟩ := isGreedyStep_iff.mp hstep
      cases hrest with
      | stop => exact ⟨p, rfl⟩
      | step hstep2 => exact absurd (hdiff_cap p) hstep2.not_isCapset
  · subst hpC
    classical
    have hposp : 0 < lineCountIn (Set.univ : Set P) p := by
      rw [lineCountIn_def]
      exact Finset.card_pos.mpr ⟨⊤, mem_linesThroughIn_iff.mpr
        ⟨htop, mem_top (ZMod 3) V p, fun x _ ↦ Set.mem_univ x⟩⟩
    have hstep : IsGreedyStep (Set.univ : Set P) (Set.univ \ {p}) := by
      refine isGreedyStep_iff.mpr ⟨p, Set.mem_univ p, hposp, fun q _ ↦ ?_, rfl⟩
      have hle1 : lineCountIn (Set.univ : Set P) q ≤ 1 := by
        rw [lineCountIn_def]
        calc (linesThroughIn (Set.univ : Set P) q).card
            ≤ (linesThrough (ZMod 3) q).card := Finset.card_filter_le _ _
          _ = (3 ^ Module.finrank (ZMod 3) V - 1) / 2 := card_linesThrough_zmod_three q
          _ = 1 := by rw [h1]; decide
      omega
    exact isGreedyCapset_iff.mpr
      (IsGreedyCapsetFrom.step hstep (IsGreedyCapsetFrom.stop (hdiff_cap p)))

/-- Recursive hyperplane characterization of greedy capsets in dimension `n`: for `n = 0`,
`C = Set.univ`; for `n + 1`, `C` misses a hyperplane `H₀` and `Subtype.val ⁻¹' C` satisfies the
recursive condition in every hyperplane `H` parallel to `H₀` with `H ≠ H₀`. -/
def HasGreedyStructureOfDim :
    ∀ (n : ℕ) {V P : Type*} [AddCommGroup V] [Module (ZMod 3) V] [AddTorsor V P]
      [FiniteDimensional (ZMod 3) V], Module.finrank (ZMod 3) V = n → Set P → Prop
  | 0, _, _, _, _, _, _, _, C => C = Set.univ
  | n + 1, V, P, _, _, _, _, hn, C =>
    ∃ H₀ : AffineSubspace (ZMod 3) P, H₀.IsHyperplane ∧ Disjoint C H₀ ∧
      ∀ H : AffineSubspace (ZMod 3) P, (hH : H.IsHyperplane) → H₀ ∥ H → H ≠ H₀ →
        let _ : Nonempty H := hH.nonempty.to_subtype
        have : FiniteDimensional (ZMod 3) H.direction :=
          Submodule.finiteDimensional_of_le (le_top : H.direction ≤ ⊤)
        HasGreedyStructureOfDim n
          (by obtain ⟨_, hfin⟩ := (isHyperplane_iff_finrank_direction_add_one_eq H).mp hH; omega)
          (Subtype.val ⁻¹' C : Set H)

private lemma hasGreedyStructureOfDim_congr {m n : ℕ} [FiniteDimensional (ZMod 3) V]
    (hm : Module.finrank (ZMod 3) V = m) (hn : Module.finrank (ZMod 3) V = n)
    (hmn : m = n) (C : Set P) :
    HasGreedyStructureOfDim m hm C ↔ HasGreedyStructureOfDim n hn C := by
  subst hmn
  rfl

/-- Recursive hyperplane structure predicate `HasGreedyStructure` on subsets of a finite-dimensional
affine space over `ZMod 3`. -/
def HasGreedyStructure [FiniteDimensional (ZMod 3) V] (C : Set P) : Prop :=
  HasGreedyStructureOfDim (Module.finrank (ZMod 3) V) rfl C

/-- Unfolding of `HasGreedyStructure` in dimension `0`. -/
lemma hasGreedyStructure_zero_iff [FiniteDimensional (ZMod 3) V]
    (h0 : Module.finrank (ZMod 3) V = 0) {C : Set P} :
    HasGreedyStructure C ↔ C = Set.univ := by
  unfold HasGreedyStructure
  rw [hasGreedyStructureOfDim_congr rfl h0 h0 C]
  simp only [HasGreedyStructureOfDim]

/-- Unfolding of `HasGreedyStructure` in dimension `n + 1`. -/
lemma hasGreedyStructure_succ_iff [FiniteDimensional (ZMod 3) V] {n : ℕ}
    (hn : Module.finrank (ZMod 3) V = n + 1) {C : Set P} :
    HasGreedyStructure C ↔
      ∃ H₀ : AffineSubspace (ZMod 3) P, H₀.IsHyperplane ∧ Disjoint C H₀ ∧
        ∀ H : AffineSubspace (ZMod 3) P, (hH : H.IsHyperplane) → H₀ ∥ H → H ≠ H₀ →
          let _ : Nonempty H := hH.nonempty.to_subtype
          have : FiniteDimensional (ZMod 3) H.direction :=
            Submodule.finiteDimensional_of_le (le_top : H.direction ≤ ⊤)
          HasGreedyStructure (Subtype.val ⁻¹' C : Set H) := by
  unfold HasGreedyStructure
  rw [hasGreedyStructureOfDim_congr rfl hn hn C]
  simp only [HasGreedyStructureOfDim]
  refine exists_congr fun H₀ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun H hH ↦ forall₂_congr fun _ _ ↦ ?_
  let _ : Nonempty H := hH.nonempty.to_subtype
  have : FiniteDimensional (ZMod 3) H.direction :=
    Submodule.finiteDimensional_of_le (le_top : H.direction ≤ ⊤)
  obtain ⟨_, hfin⟩ := (isHyperplane_iff_finrank_direction_add_one_eq H).mp hH
  have hdimH : Module.finrank (ZMod 3) H.direction = n := by omega
  exact (hasGreedyStructureOfDim_congr rfl _ hdimH (Subtype.val ⁻¹' C : Set H)).symm

/-- Explicit parallel hyperplane pair form of `HasGreedyStructure` in dimension `n + 1`. -/
theorem hasGreedyStructure_succ_iff_pair [FiniteDimensional (ZMod 3) V] {n : ℕ}
    (hn : Module.finrank (ZMod 3) V = n + 1) {C : Set P} :
    HasGreedyStructure C ↔
      ∃ (H₀ H₁ H₂ : AffineSubspace (ZMod 3) P)
        (_ : H₀.IsHyperplane) (hH₁ : H₁.IsHyperplane) (hH₂ : H₂.IsHyperplane),
        H₀ ∥ H₁ ∧ H₀ ∥ H₂ ∧ H₀ ≠ H₁ ∧ H₀ ≠ H₂ ∧ H₁ ≠ H₂ ∧
        Disjoint C H₀ ∧
        (let _ : Nonempty H₁ := hH₁.nonempty.to_subtype
         have : FiniteDimensional (ZMod 3) H₁.direction :=
           Submodule.finiteDimensional_of_le (le_top : H₁.direction ≤ ⊤)
         HasGreedyStructure (Subtype.val ⁻¹' C : Set H₁)) ∧
        (let _ : Nonempty H₂ := hH₂.nonempty.to_subtype
         have : FiniteDimensional (ZMod 3) H₂.direction :=
           Submodule.finiteDimensional_of_le (le_top : H₂.direction ≤ ⊤)
         HasGreedyStructure (Subtype.val ⁻¹' C : Set H₂)) := by
  rw [hasGreedyStructure_succ_iff hn]
  refine ⟨fun ⟨H₀, hH₀, hdisj, hforall⟩ ↦ ?_,
    fun ⟨H₀, H₁, H₂, hH₀, hH₁, hH₂, h01, h02, hne01, hne02, hne12, hdisj, hG1, hG2⟩ ↦ ?_⟩
  · obtain ⟨H₁, H₂, hH₁, hH₂, h01, h02, hne01, hne02, hne12, _, _, _, _, _⟩ :=
      exists_parallel_hyperplane_pair hH₀
    exact ⟨H₀, H₁, H₂, hH₀, hH₁, hH₂, h01, h02, hne01, hne02, hne12, hdisj,
      hforall H₁ hH₁ h01 hne01.symm, hforall H₂ hH₂ h02 hne02.symm⟩
  · refine ⟨H₀, hH₀, hdisj, fun H hH h0H hne ↦ ?_⟩
    obtain ⟨K₁, K₂, _, _, _, _, _, _, _, _, _, _, _, huniq⟩ :=
      exists_parallel_hyperplane_pair hH₀
    have hmem : ∀ A : AffineSubspace (ZMod 3) P, A.IsHyperplane → H₀ ∥ A → A ≠ H₀ →
        A = K₁ ∨ A = K₂ := fun A hA h0A hneA ↦ by
      rcases huniq A hA h0A with rfl | rfl | rfl
      · exact absurd rfl hneA
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hmem H₁ hH₁ h01 hne01.symm with rfl | rfl <;>
      rcases hmem H₂ hH₂ h02 hne02.symm with rfl | rfl
    · exact absurd rfl hne12
    · rcases hmem H hH h0H hne with rfl | rfl
      · exact hG1
      · exact hG2
    · rcases hmem H hH h0H hne with rfl | rfl
      · exact hG2
      · exact hG1
    · exact absurd rfl hne12

end GreedyConstructions

/-! ### 4. Complete Capsets and Non-Vacuity Witnesses -/

section CompleteCapsets

variable {V P : Type*} [AddCommGroup V] [Module (ZMod 3) V] [AddTorsor V P]

/-- A capset `C` in `P` is **complete** if it is not strictly contained in any larger capset
of `P`. -/
def IsCompleteCapset (C : Set P) : Prop :=
  IsCapset C ∧ ∀ ⦃C' : Set P⦄, IsCapset C' → C ⊆ C' → C' = C

/-- Definitional unfolding of `IsCompleteCapset`. -/
lemma isCompleteCapset_def (C : Set P) :
    IsCompleteCapset C = (IsCapset C ∧ ∀ ⦃C' : Set P⦄, IsCapset C' → C ⊆ C' → C' = C) := by
  unfold IsCompleteCapset
  rfl

/-- Characterization of `IsCompleteCapset`. -/
@[simp, grind =]
lemma isCompleteCapset_iff {C : Set P} :
    IsCompleteCapset C ↔ IsCapset C ∧ ∀ ⦃C' : Set P⦄, IsCapset C' → C ⊆ C' → C' = C := by
  unfold IsCompleteCapset
  rfl

/-- `C` is a complete capset if and only if `C` is a capset and no capset strictly contains `C`. -/
theorem isCompleteCapset_iff_not_ssubset {C : Set P} :
    IsCompleteCapset C ↔ IsCapset C ∧ ¬ ∃ C' : Set P, IsCapset C' ∧ C ⊂ C' := by
  rw [isCompleteCapset_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ⟨C', hC', hss⟩ ↦ hss.ne (h hC' hss.subset).symm,
    fun h C' hC' hsub ↦ ?_⟩
  by_contra hne
  exact h ⟨C', hC', lt_of_le_of_ne hsub (Ne.symm hne)⟩

/-- A finite capset `A : Finset (Fin d → ZMod 3)` is **complete** if it is not strictly contained
in any larger capset of `Fin d → ZMod 3`. -/
def IsCompleteFinsetCapset {d : ℕ} (A : Finset (Fin d → ZMod 3)) : Prop :=
  A.IsCapSet ∧ ∀ ⦃B : Finset (Fin d → ZMod 3)⦄, B.IsCapSet → A ⊆ B → B = A

/-- Definitional unfolding of `IsCompleteFinsetCapset`. -/
lemma isCompleteFinsetCapset_def {d : ℕ} (A : Finset (Fin d → ZMod 3)) :
    IsCompleteFinsetCapset A =
      (A.IsCapSet ∧ ∀ ⦃B : Finset (Fin d → ZMod 3)⦄, B.IsCapSet → A ⊆ B → B = A) := by
  unfold IsCompleteFinsetCapset
  rfl

/-- Characterization of `IsCompleteFinsetCapset`. -/
@[simp, grind =]
lemma isCompleteFinsetCapset_iff {d : ℕ} {A : Finset (Fin d → ZMod 3)} :
    IsCompleteFinsetCapset A ↔
      A.IsCapSet ∧ ∀ ⦃B : Finset (Fin d → ZMod 3)⦄, B.IsCapSet → A ⊆ B → B = A := by
  unfold IsCompleteFinsetCapset
  rfl

/-- Equivalence between `IsCompleteCapset (A : Set (Fin d → ZMod 3))` and
`IsCompleteFinsetCapset A`. -/
theorem isCompleteCapset_coe_iff {d : ℕ} (A : Finset (Fin d → ZMod 3)) :
    IsCompleteCapset (A : Set (Fin d → ZMod 3)) ↔ IsCompleteFinsetCapset A := by
  classical
  rw [isCompleteCapset_iff, isCompleteFinsetCapset_iff, isCapset_coe_iff_finsetIsCapSet]
  refine and_congr_right fun _ ↦ ⟨fun h B hB hAB ↦ ?_, fun h C' hC' hAC' ↦ ?_⟩
  · have hEq := h ((isCapset_coe_iff_finsetIsCapSet B).mpr hB) (Finset.coe_subset.mpr hAB)
    exact Finset.coe_injective hEq
  · let B : Finset (Fin d → ZMod 3) := Finset.univ.filter (· ∈ C')
    have hBcoe : (B : Set (Fin d → ZMod 3)) = C' := by
      ext x
      simp [B]
    have hB : B.IsCapSet := (isCapset_coe_iff_finsetIsCapSet B).mp (hBcoe ▸ hC')
    have hAB : A ⊆ B := Finset.coe_subset.mp (hBcoe ▸ hAC')
    have hEq : B = A := h hB hAB
    rw [← hBcoe, hEq]

/-- Non-vacuity witness in `Fin 1 → ZMod 3`: `{x | x ≠ fun _ ↦ 2}` is a greedy capset. -/
theorem finOneZModThree_greedyCapset_witness :
    ∃ C : Set (Fin 1 → ZMod 3), IsGreedyCapset C ∧ IsCapset C := by
  refine ⟨Set.univ \ {fun _ ↦ 2}, ?_, ?_⟩
  · exact (isGreedyCapset_of_finrank_eq_one (Module.finrank_fin_fun (ZMod 3) (n := 1))).mpr
      ⟨fun _ ↦ 2, rfl⟩
  · exact ((isGreedyCapset_of_finrank_eq_one (Module.finrank_fin_fun (ZMod 3) (n := 1))).mpr
      ⟨fun _ ↦ 2, rfl⟩).isCapset

/-- Non-vacuity witness for `IsCompleteCapset` and incomplete capsets in `Fin 2 → ZMod 3`. -/
theorem finTwoZModThree_incomplete_capset_witness :
    ∃ C₁ C₂ : Set (Fin 2 → ZMod 3),
      IsCapset C₁ ∧ IsCapset C₂ ∧ C₁ ⊂ C₂ ∧ ¬ IsCompleteCapset C₁ := by
  have hC₂ : IsCapset ({0, fun _ ↦ 1} : Set (Fin 2 → ZMod 3)) := by
    rw [isCapset_vec_iff_add_ne_zero]
    intro p q r hp hq hr hsum
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq hr
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;>
      first
      | exact ⟨rfl, rfl⟩
      | exact absurd (congr_fun hsum 0) (by decide)
  have hss : ({0} : Set (Fin 2 → ZMod 3)) ⊂ {0, fun _ ↦ 1} := by
    refine ⟨Set.singleton_subset_iff.mpr (Or.inl rfl), fun hsub ↦ ?_⟩
    have hmem : (fun _ : Fin 2 ↦ (1 : ZMod 3)) ∈ ({0} : Set (Fin 2 → ZMod 3)) :=
      hsub (Or.inr rfl)
    exact absurd (congr_fun hmem 0) (by decide)
  refine ⟨{0}, {0, fun _ ↦ 1}, ?_, hC₂, hss, ?_⟩
  · rw [isCapset_vec_iff_add_ne_zero]
    rintro p q r rfl rfl rfl _
    exact ⟨rfl, rfl⟩
  · rw [isCompleteCapset_iff_not_ssubset]
    push Not
    intro _
    exact ⟨{0, fun _ ↦ 1}, hC₂, hss⟩

end CompleteCapsets

end Papers.arxiv_2502_06005
