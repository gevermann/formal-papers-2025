module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Izabella Łaba, Mukul Rai Choudhuri, Joshua
   Zahl, "A bound for plany Kakeya sets in $\mathbb{F}_q^4$ using the planebrush method",
   arXiv:2507.09605 (source 2025-07-12-planebrush.tex, pub. 2025-07-13; no vN tag in
   SOURCE_LICENSE.txt), https://arxiv.org/abs/2507.09605, DOI:
   https://doi.org/10.1007/s40687-025-00594-8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.AffineFlat
public import Mathlib.LinearAlgebra.Projectivization.Basic

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Core Definitions and Finite-Field Affine Geometry for Plany Kakeya Sets

This module establishes the foundational definitions and affine-geometric lemmas for lines,
directions, Kakeya sets, plany families of lines, and affine $k$-flat foliations in
$\mathbb{F}_q^n$, built on `AffineSubspace.IsFlatOfDim` and `Projectivization`.

## Main declarations

- `Papers.arxiv_2507_09605.lineDir`: projective direction in $\mathbb{P}\mathbb{F}_q^n$ of a
  $1$-dimensional affine flat.
- `Papers.arxiv_2507_09605.flatPoints`, `Papers.arxiv_2507_09605.lineUnion`: finite point
  subsets of affine subspaces and unions of finite line collections.
- `Papers.arxiv_2507_09605.IsKakeyaSet`: Kakeya sets containing a line in every direction.
- `Papers.arxiv_2507_09605.IsPlanyLines`, `Papers.arxiv_2507_09605.IsPlanyKakeya`: plany
  sets of lines and plany Kakeya sets.
- `Papers.arxiv_2507_09605.isFlatOfDim_affineSpan_insert`,
  `Papers.arxiv_2507_09605.eq_affineSpan_insert_of_isFlatOfDim`,
  `Papers.arxiv_2507_09605.disjoint_sdiff_of_isFlatOfDim_succ`: general $(k+1)$-flat extension
  and foliation lemmas used for $2$-plane and $3$-space foliations.

## Source correspondence

- `2025-07-12-planebrush.tex`:
  - Section 2, Definition of Kakeya set (lines 111–113): `IsKakeyaSet`.
  - Section 2, Definition of plany line set and plany Kakeya set (lines 166–168):
    `IsPlanyLines`, `IsPlanyKakeya`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_09605

open AffineSubspace
open scoped LinearAlgebra.Projectivization

section ProjectiveDirections

variable {F : Type*} [Field F] {n : ℕ}

/-- The projective direction in $\mathbb{P} F^n$ associated to a $1$-dimensional affine
subspace $L \subseteq F^n$. -/
noncomputable def lineDir (L : AffineSubspace F (Fin n → F)) (hL : L.IsFlatOfDim 1) :
    ℙ F (Fin n → F) :=
  Projectivization.mk'' L.direction hL.finrank_direction

/-- Definitional unfolding of `lineDir`. -/
lemma lineDir_def (L : AffineSubspace F (Fin n → F)) (hL : L.IsFlatOfDim 1) :
    lineDir L hL = Projectivization.mk'' L.direction hL.finrank_direction := by
  unfold lineDir
  rfl

/-- The $1$-dimensional linear subspace associated to `lineDir L hL` is `L.direction`. -/
@[simp]
lemma submodule_lineDir (L : AffineSubspace F (Fin n → F)) (hL : L.IsFlatOfDim 1) :
    (lineDir L hL).submodule = L.direction := by
  rw [lineDir_def, Projectivization.submodule_mk'']

/-- Two $1$-flats have the same projective direction iff they have the same direction submodule. -/
lemma lineDir_eq_iff {L₁ L₂ : AffineSubspace F (Fin n → F)}
    (h₁ : L₁.IsFlatOfDim 1) (h₂ : L₂.IsFlatOfDim 1) :
    lineDir L₁ h₁ = lineDir L₂ h₂ ↔ L₁.direction = L₂.direction := by
  constructor
  · intro h
    have := congrArg Projectivization.submodule h
    simpa [submodule_lineDir] using this
  · intro h
    apply Projectivization.submodule_injective
    simpa [submodule_lineDir] using h

/-- Distinct parallel $1$-flats are disjoint. -/
lemma disjoint_of_lineDir_eq_of_ne {L₁ L₂ : AffineSubspace F (Fin n → F)}
    (h₁ : L₁.IsFlatOfDim 1) (h₂ : L₂.IsFlatOfDim 1)
    (hdir : lineDir L₁ h₁ = lineDir L₂ h₂) (hne : L₁ ≠ L₂) :
    Disjoint (L₁ : Set (Fin n → F)) (L₂ : Set (Fin n → F)) := by
  have hd : L₁.direction = L₂.direction := (lineDir_eq_iff h₁ h₂).mp hdir
  exact (eq_or_disjoint_of_direction_eq hd).resolve_left hne

/-- The projective direction of `mk' a (F ∙ v)` with `v ≠ 0` is `Projectivization.mk F v hv`. -/
@[simp]
lemma lineDir_mk'_span_singleton (a : Fin n → F) {v : Fin n → F} (hv : v ≠ 0) :
    lineDir (mk' a (F ∙ v))
      ((isFlatOfDim_mk' a (F ∙ v) 1).mpr (finrank_span_singleton hv)) =
      Projectivization.mk F v hv := by
  apply Projectivization.submodule_injective
  rw [submodule_lineDir, direction_mk', Projectivization.submodule_mk]

/-- The projective direction of `mk' a θ.submodule` is `θ`. -/
@[simp]
lemma lineDir_mk'_submodule (a : Fin n → F) (θ : ℙ F (Fin n → F)) :
    lineDir (mk' a θ.submodule)
      ((isFlatOfDim_mk' a θ.submodule 1).mpr θ.finrank_submodule) = θ := by
  apply Projectivization.submodule_injective
  rw [submodule_lineDir, direction_mk']

/-- Every $1$-flat containing distinct points `p` and `q` has direction
`Projectivization.mk F (q - p) hpq`. -/
lemma lineDir_eq_mk_of_vsub_mem {L : AffineSubspace F (Fin n → F)} (hL : L.IsFlatOfDim 1)
    {p q : Fin n → F} (hp : p ∈ L) (hq : q ∈ L) (hpq : q - p ≠ 0) :
    lineDir L hL = Projectivization.mk F (q - p) hpq := by
  apply Projectivization.submodule_injective
  rw [submodule_lineDir, Projectivization.submodule_mk]
  have : Module.Finite F L.direction :=
    Module.finite_of_finrank_pos (by rw [hL.finrank_direction]; exact one_pos)
  have hle : F ∙ (q - p) ≤ L.direction :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (vsub_mem_direction hq hp)
  exact (Submodule.eq_of_le_of_finrank_eq hle
    ((finrank_span_singleton hpq).trans hL.finrank_direction.symm)).symm

end ProjectiveDirections

section PointSetsAndFlatContainment

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- If a $1$-flat $L$ is not contained in an affine subspace $\Lambda$, then $L \cap \Lambda$
contains at most one point. -/
lemma eq_of_mem_of_not_le_isFlatOfDim_one {L Λ : AffineSubspace F V} (hL : L.IsFlatOfDim 1)
    (hnot : ¬ L ≤ Λ) {p q : V} (hpL : p ∈ L) (hpΛ : p ∈ Λ) (hqL : q ∈ L) (hqΛ : q ∈ Λ) :
    p = q := by
  by_contra hpq
  apply hnot
  have : Module.Finite F L.direction :=
    Module.finite_of_finrank_pos (by rw [hL.finrank_direction]; exact one_pos)
  have hsub : L.direction ≤ Λ.direction := by
    have hqp : q - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hpq)
    have hsp : F ∙ (q - p) = L.direction := Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (vsub_mem_direction hqL hpL))
      ((finrank_span_singleton hqp).trans hL.finrank_direction.symm)
    rw [← hsp, Submodule.span_singleton_le_iff_mem]
    exact vsub_mem_direction hqΛ hpΛ
  intro x hx
  have hxdir : x - p ∈ Λ.direction := hsub (vsub_mem_direction hx hpL)
  simpa [vadd_eq_add, sub_add_cancel] using vadd_mem_of_mem_direction hxdir hpΛ

private lemma eq_of_le_isFlatOfDim {k : ℕ} {Λ₁ Λ₂ : AffineSubspace F V}
    (h₁ : Λ₁.IsFlatOfDim k) (h₂ : Λ₂.IsFlatOfDim k)
    [Module.Finite F Λ₂.direction] (hle : Λ₁ ≤ Λ₂) : Λ₁ = Λ₂ :=
  eq_of_direction_eq_of_nonempty_of_le
    (Submodule.eq_of_le_of_finrank_eq (direction_le hle) (h₁.2.trans h₂.2.symm)) h₁.1 hle

/-- Distinct $1$-flats intersect in at most one point. -/
lemma eq_of_mem_of_ne_isFlatOfDim_one {L₁ L₂ : AffineSubspace F V}
    (h₁ : L₁.IsFlatOfDim 1) (h₂ : L₂.IsFlatOfDim 1) (hne : L₁ ≠ L₂) {p q : V}
    (hp₁ : p ∈ L₁) (hp₂ : p ∈ L₂) (hq₁ : q ∈ L₁) (hq₂ : q ∈ L₂) : p = q := by
  have : Module.Finite F L₂.direction :=
    Module.finite_of_finrank_pos (by rw [h₂.finrank_direction]; exact one_pos)
  have hnot : ¬ L₁ ≤ L₂ := fun hle ↦ hne (eq_of_le_isFlatOfDim h₁ h₂ hle)
  exact eq_of_mem_of_not_le_isFlatOfDim_one h₁ hnot hp₁ hp₂ hq₁ hq₂

/-- Any $1$-flat containing two distinct points $p \ne q$ equals `line[F, p, q]`. -/
lemma isFlatOfDim_one_eq_affineSpan_pair {L : AffineSubspace F V} (hL : L.IsFlatOfDim 1)
    {p q : V} (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    line[F, p, q] = L := by
  have : Module.Finite F L.direction :=
    Module.finite_of_finrank_pos (by rw [hL.finrank_direction]; exact one_pos)
  have hspan : (line[F, p, q]).IsFlatOfDim 1 := by
    rw [isFlatOfDim_iff, direction_affineSpan, vectorSpan_pair]
    exact ⟨⟨p, left_mem_affineSpan_pair F p q⟩, finrank_span_singleton (vsub_ne_zero.mpr hpq)⟩
  exact eq_of_le_isFlatOfDim hspan hL (affineSpan_le.mpr (Set.pair_subset hp hq))

/-- If $p \in \Lambda$, then $\Lambda = \mathrm{mk}'\, p\, \Lambda.\mathrm{direction}$. -/
lemma eq_mk'_of_mem_isFlatOfDim {Λ : AffineSubspace F V} {p : V} (hp : p ∈ Λ) :
    Λ = mk' p Λ.direction :=
  (mk'_eq hp).symm

/-- Adjoining a point $z \notin \Lambda$ to a $k$-flat $\Lambda$ produces a $(k+1)$-flat
containing $\Lambda$ and $z$. -/
lemma isFlatOfDim_affineSpan_insert [FiniteDimensional F V] {k : ℕ}
    {Λ : AffineSubspace F V} (hΛ : Λ.IsFlatOfDim k) {z : V} (hz : z ∉ Λ) :
    (affineSpan F (insert z (Λ : Set V))).IsFlatOfDim (k + 1) := by
  obtain ⟨p, hp⟩ := hΛ.nonempty
  have hz_dir : z - p ∉ Λ.direction := fun hmem ↦ hz <| by
    have : z -ᵥ p ∈ Λ.direction := hmem
    simpa using vadd_mem_of_mem_direction this hp
  have hspan : affineSpan F (insert z (Λ : Set V)) = mk' p (Λ.direction ⊔ F ∙ (z - p)) := by
    refine le_antisymm ?_ ?_
    · rw [affineSpan_le]
      intro x hx
      rw [SetLike.mem_coe, mem_mk']
      rcases Set.mem_insert_iff.mp hx with rfl | hxΛ
      · rw [vsub_eq_sub]
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      · exact Submodule.mem_sup_left (vsub_mem_direction hxΛ hp)
    · intro x hx
      rw [mem_mk', Submodule.mem_sup] at hx
      obtain ⟨u, hu, w, hw, hsub⟩ := hx
      rw [Submodule.mem_span_singleton] at hw
      obtain ⟨c, rfl⟩ := hw
      have hp_span : p ∈ affineSpan F (insert z (Λ : Set V)) :=
        subset_affineSpan F _ (Set.mem_insert_of_mem z hp)
      have hz_span : z ∈ affineSpan F (insert z (Λ : Set V)) :=
        subset_affineSpan F _ (Set.mem_insert z _)
      have hΛ_le : Λ ≤ affineSpan F (insert z (Λ : Set V)) :=
        fun y hy ↦ subset_affineSpan F _ (Set.mem_insert_of_mem z hy)
      have hdir_le : Λ.direction ≤ (affineSpan F (insert z (Λ : Set V))).direction :=
        direction_le hΛ_le
      have hzp_mem : z -ᵥ p ∈ (affineSpan F (insert z (Λ : Set V))).direction :=
        vsub_mem_direction hz_span hp_span
      have hmem_dir : x -ᵥ p ∈ (affineSpan F (insert z (Λ : Set V))).direction := by
        have hsum : x -ᵥ p = u + c • (z -ᵥ p) := by
          rw [vsub_eq_sub] at hsub ⊢
          rw [← hsub]
          rfl
        rw [hsum]
        exact Submodule.add_mem _ (hdir_le hu) (Submodule.smul_mem _ c hzp_mem)
      simpa using vadd_mem_of_mem_direction hmem_dir hp_span
  rw [hspan, isFlatOfDim_mk', Submodule.finrank_sup_span_singleton hz_dir, hΛ.finrank_direction]

/-- Any $(k+1)$-flat $\Lambda'$ containing a $k$-flat $\Lambda$ and a point $z \notin \Lambda$
equals `affineSpan F (insert z (Λ : Set V))`. -/
lemma eq_affineSpan_insert_of_isFlatOfDim [FiniteDimensional F V] {k : ℕ}
    {Λ Λ' : AffineSubspace F V} (hΛ : Λ.IsFlatOfDim k) (hΛ' : Λ'.IsFlatOfDim (k + 1))
    (hle : Λ ≤ Λ') {z : V} (hzΛ' : z ∈ Λ') (hzΛ : z ∉ Λ) :
    Λ' = affineSpan F (insert z (Λ : Set V)) := by
  have hsp := isFlatOfDim_affineSpan_insert hΛ hzΛ
  have hsub : affineSpan F (insert z (Λ : Set V)) ≤ Λ' := by
    rw [affineSpan_le]
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hxΛ
    · exact hzΛ'
    · exact hle hxΛ
  exact (hsp.eq_of_le hΛ' hsub).symm

/-- Distinct $(k+1)$-flats containing a $k$-flat $\Lambda$ are disjoint outside $\Lambda$. -/
lemma disjoint_sdiff_of_isFlatOfDim_succ [FiniteDimensional F V] {k : ℕ}
    {Λ Λ₁ Λ₂ : AffineSubspace F V} (hΛ : Λ.IsFlatOfDim k) (h₁ : Λ₁.IsFlatOfDim (k + 1))
    (h₂ : Λ₂.IsFlatOfDim (k + 1)) (hΛ₁ : Λ ≤ Λ₁) (hΛ₂ : Λ ≤ Λ₂) (hne : Λ₁ ≠ Λ₂) :
    Disjoint ((Λ₁ : Set V) \ (Λ : Set V)) ((Λ₂ : Set V) \ (Λ : Set V)) := by
  rw [Set.disjoint_left]
  rintro z ⟨hz₁, hzΛ⟩ ⟨hz₂, _⟩
  apply hne
  exact (eq_affineSpan_insert_of_isFlatOfDim hΛ h₁ hΛ₁ hz₁ hzΛ).trans
    (eq_affineSpan_insert_of_isFlatOfDim hΛ h₂ hΛ₂ hz₂ hzΛ).symm

section FiniteSpace

variable [Fintype V]

/-- The finite set of points belonging to an affine subspace $\Lambda \subseteq V$. -/
noncomputable def flatPoints (Λ : AffineSubspace F V) : Finset V := by
  classical exact Finset.univ.filter (· ∈ Λ)

/-- Definitional unfolding of `flatPoints`. -/
lemma flatPoints_def (Λ : AffineSubspace F V) [DecidablePred (· ∈ Λ)] :
    flatPoints Λ = Finset.univ.filter (· ∈ Λ) := by
  unfold flatPoints
  ext x
  simp

/-- Membership characterization for `flatPoints`. -/
@[simp]
lemma mem_flatPoints {Λ : AffineSubspace F V} {x : V} : x ∈ flatPoints Λ ↔ x ∈ Λ := by
  classical simp [flatPoints_def]

/-- Coercion of `flatPoints Λ` to `Set V` equals `(Λ : Set V)`. -/
@[simp]
lemma coe_flatPoints (Λ : AffineSubspace F V) : (flatPoints Λ : Set V) = (Λ : Set V) := by
  ext x
  simp

/-- Monotonicity of `flatPoints` under subspace inclusion. -/
lemma flatPoints_mono {Λ₁ Λ₂ : AffineSubspace F V} (h : Λ₁ ≤ Λ₂) :
    flatPoints Λ₁ ⊆ flatPoints Λ₂ :=
  fun _ hx ↦ mem_flatPoints.mpr (h (mem_flatPoints.mp hx))

/-- Every $k$-flat in a finite vector space $V$ over $F$ contains $|F|^k$ points. -/
lemma card_flatPoints_of_isFlatOfDim [Fintype F] {k : ℕ} {Λ : AffineSubspace F V}
    (hΛ : Λ.IsFlatOfDim k) :
    (flatPoints Λ).card = Fintype.card F ^ k := by
  classical
  have h := flatPointCount_univ hΛ
  rw [flatPointCount_def, ← flatPoints_def] at h
  exact h

/-- `flatPointCount S Λ` equals `(flatPoints Λ ∩ S).card`. -/
lemma flatPointCount_eq_card_inter [DecidableEq V] (S : Finset V) (Λ : AffineSubspace F V) :
    flatPointCount S Λ = (flatPoints Λ ∩ S).card := by
  classical
  rw [flatPointCount_def]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_inter, mem_flatPoints]
  exact and_comm

/-- If a $1$-flat $L$ is not contained in $\Lambda$, then `flatPoints L ∩ flatPoints Λ` has
cardinality at most $1$. -/
lemma card_flatPoints_inter_le_one_of_not_le [DecidableEq V] {L Λ : AffineSubspace F V}
    (hL : L.IsFlatOfDim 1) (hnot : ¬ L ≤ Λ) :
    (flatPoints L ∩ flatPoints Λ).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro p hp q hq
  simp only [Finset.mem_inter, mem_flatPoints] at hp hq
  exact eq_of_mem_of_not_le_isFlatOfDim_one hL hnot hp.1 hp.2 hq.1 hq.2

/-- Two distinct $1$-flats intersect in at most one point. -/
lemma card_flatPoints_inter_le_one [DecidableEq V] {L₁ L₂ : AffineSubspace F V}
    (h₁ : L₁.IsFlatOfDim 1) (h₂ : L₂.IsFlatOfDim 1) (hne : L₁ ≠ L₂) :
    (flatPoints L₁ ∩ flatPoints L₂).card ≤ 1 := by
  have : Module.Finite F L₂.direction :=
    Module.finite_of_finrank_pos (by rw [h₂.finrank_direction]; exact one_pos)
  have hnot : ¬ L₁ ≤ L₂ := fun hle ↦ hne (eq_of_le_isFlatOfDim h₁ h₂ hle)
  exact card_flatPoints_inter_le_one_of_not_le h₁ hnot

/-- The finite union of all points lying on a finite collection $\mathcal{L}$ of affine
subspaces. -/
noncomputable def lineUnion (L : Finset (AffineSubspace F V)) : Finset V := by
  classical exact L.biUnion flatPoints

/-- Definitional unfolding of `lineUnion`. -/
lemma lineUnion_def (L : Finset (AffineSubspace F V)) [DecidableEq V] :
    lineUnion L = L.biUnion flatPoints := by
  unfold lineUnion
  ext x
  simp

/-- Membership characterization for `lineUnion`. -/
@[simp]
lemma mem_lineUnion {L : Finset (AffineSubspace F V)} {x : V} :
    x ∈ lineUnion L ↔ ∃ l ∈ L, x ∈ l := by
  classical simp [lineUnion_def]

/-- The empty collection has empty `lineUnion`. -/
@[simp]
lemma lineUnion_empty : lineUnion (∅ : Finset (AffineSubspace F V)) = ∅ := by
  classical simp [lineUnion_def]

/-- Monotonicity of `lineUnion`. -/
lemma lineUnion_mono {L₁ L₂ : Finset (AffineSubspace F V)} (h : L₁ ⊆ L₂) :
    lineUnion L₁ ⊆ lineUnion L₂ :=
  fun _ hx ↦ let ⟨l, hl, hxl⟩ := mem_lineUnion.mp hx; mem_lineUnion.mpr ⟨l, h hl, hxl⟩

/-- Every line in $\mathcal{L}$ is a subset of `lineUnion L`. -/
lemma flatPoints_subset_lineUnion {L : Finset (AffineSubspace F V)} {l : AffineSubspace F V}
    (hl : l ∈ L) : flatPoints l ⊆ lineUnion L :=
  fun _ hx ↦ mem_lineUnion.mpr ⟨l, hl, mem_flatPoints.mp hx⟩

end FiniteSpace

end PointSetsAndFlatContainment

section KakeyaAndPlanyDefs

variable {F : Type*} [Field F]

/-- A subset $K \subseteq \mathbb{F}_q^n$ is a *Kakeya set* if it contains an affine line in
every direction in $\mathbb{P}\mathbb{F}_q^n$. -/
def IsKakeyaSet {n : ℕ} (K : Set (Fin n → F)) : Prop :=
  ∀ θ : ℙ F (Fin n → F), ∃ L : AffineSubspace F (Fin n → F),
    L.IsFlatOfDim 1 ∧ L.direction = θ.submodule ∧ (L : Set (Fin n → F)) ⊆ K

/-- Definitional unfolding of `IsKakeyaSet`. -/
lemma isKakeyaSet_def {n : ℕ} (K : Set (Fin n → F)) :
    IsKakeyaSet K = (∀ θ : ℙ F (Fin n → F), ∃ L : AffineSubspace F (Fin n → F),
      L.IsFlatOfDim 1 ∧ L.direction = θ.submodule ∧ (L : Set (Fin n → F)) ⊆ K) := by
  unfold IsKakeyaSet
  rfl

/-- Characterization of `IsKakeyaSet` in terms of basepoints `a` and projective directions `θ`. -/
lemma isKakeyaSet_iff_exists_mk' {n : ℕ} {K : Set (Fin n → F)} :
    IsKakeyaSet K ↔ ∀ θ : ℙ F (Fin n → F),
      ∃ a : Fin n → F, (mk' a θ.submodule : Set (Fin n → F)) ⊆ K := by
  constructor
  · intro hK θ
    obtain ⟨L, hL, hdir, hLK⟩ := hK θ
    obtain ⟨a, ha⟩ := hL.nonempty
    refine ⟨a, ?_⟩
    rw [← hdir, mk'_eq ha]
    exact hLK
  · intro h θ
    obtain ⟨a, ha⟩ := h θ
    refine ⟨mk' a θ.submodule, ?_, direction_mk' a θ.submodule, ha⟩
    exact (isFlatOfDim_mk' a θ.submodule 1).mpr θ.finrank_submodule

/-- Characterization of `IsKakeyaSet` in terms of direction vectors `v ≠ 0`. -/
lemma isKakeyaSet_iff_exists_line {n : ℕ} {K : Set (Fin n → F)} :
    IsKakeyaSet K ↔ ∀ v : Fin n → F, v ≠ 0 →
      ∃ a : Fin n → F, ∀ t : F, a + t • v ∈ K := by
  rw [isKakeyaSet_iff_exists_mk']
  constructor
  · intro h v hv
    obtain ⟨a, ha⟩ := h (Projectivization.mk F v hv)
    refine ⟨a, fun t ↦ ha ?_⟩
    rw [SetLike.mem_coe, mem_mk', Projectivization.submodule_mk, vsub_eq_sub, add_sub_cancel_left]
    exact Submodule.smul_mem _ t (Submodule.mem_span_singleton_self v)
  · intro h θ
    obtain ⟨a, ha⟩ := h θ.rep θ.rep_ne_zero
    refine ⟨a, fun x hx ↦ ?_⟩
    rw [SetLike.mem_coe, mem_mk', Projectivization.submodule_eq, vsub_eq_sub,
      Submodule.mem_span_singleton] at hx
    obtain ⟨t, ht⟩ := hx
    have hxeq : x = a + t • θ.rep := by
      have := congrArg (· + a) ht
      simpa [sub_add_cancel, add_comm] using this.symm
    exact hxeq ▸ ha t

/-- A finite set of lines $\mathcal{L}$ in $\mathbb{F}_q^n$ is *plany* if for every point
$x \in \bigcup_{l \in \mathcal{L}} l$, there exists a $2$-plane $\Pi_x$ containing all lines
from $\mathcal{L}$ passing through $x$. -/
def IsPlanyLines {n : ℕ} (L : Finset (AffineSubspace F (Fin n → F))) : Prop :=
  ∀ x : Fin n → F, (∃ l ∈ L, x ∈ l) →
    ∃ P : AffineSubspace F (Fin n → F), P.IsFlatOfDim 2 ∧ ∀ l ∈ L, x ∈ l → l ≤ P

/-- Definitional unfolding of `IsPlanyLines`. -/
lemma isPlanyLines_def {n : ℕ} (L : Finset (AffineSubspace F (Fin n → F))) :
    IsPlanyLines L = (∀ x : Fin n → F, (∃ l ∈ L, x ∈ l) →
      ∃ P : AffineSubspace F (Fin n → F), P.IsFlatOfDim 2 ∧ ∀ l ∈ L, x ∈ l → l ≤ P) := by
  unfold IsPlanyLines
  rfl

/-- Characterization of `IsPlanyLines`. -/
@[simp]
lemma isPlanyLines_iff {n : ℕ} {L : Finset (AffineSubspace F (Fin n → F))} :
    IsPlanyLines L ↔ ∀ x : Fin n → F, (∃ l ∈ L, x ∈ l) →
      ∃ P : AffineSubspace F (Fin n → F), P.IsFlatOfDim 2 ∧ ∀ l ∈ L, x ∈ l → l ≤ P := by
  unfold IsPlanyLines
  rfl

/-- Planiness is hereditary for subcollections of lines. -/
lemma IsPlanyLines.subset {n : ℕ} {L₁ L₂ : Finset (AffineSubspace F (Fin n → F))}
    (hsub : L₁ ⊆ L₂) (hL₂ : IsPlanyLines L₂) : IsPlanyLines L₁ := by
  intro x ⟨l, hl, hxl⟩
  obtain ⟨P, hP, hcov⟩ := hL₂ x ⟨l, hsub hl, hxl⟩
  exact ⟨P, hP, fun l' hl' hxl' ↦ hcov l' (hsub hl') hxl'⟩

/-- A subset $K \subseteq \mathbb{F}_q^n$ is a *plany Kakeya set* if
$K = \bigcup_{l \in \mathcal{L}} l$ for a plany set of lines $\mathcal{L}$ containing a line in
every direction. -/
def IsPlanyKakeya {n : ℕ} (K : Set (Fin n → F)) : Prop :=
  ∃ L : Finset (AffineSubspace F (Fin n → F)),
    (∀ l ∈ L, l.IsFlatOfDim 1) ∧
    (∀ θ : ℙ F (Fin n → F), ∃ l ∈ L, l.direction = θ.submodule) ∧
    IsPlanyLines L ∧
    K = ⋃ l ∈ L, (l : Set (Fin n → F))

/-- Definitional unfolding of `IsPlanyKakeya`. -/
lemma isPlanyKakeya_def {n : ℕ} (K : Set (Fin n → F)) :
    IsPlanyKakeya K = (∃ L : Finset (AffineSubspace F (Fin n → F)),
      (∀ l ∈ L, l.IsFlatOfDim 1) ∧
      (∀ θ : ℙ F (Fin n → F), ∃ l ∈ L, l.direction = θ.submodule) ∧
      IsPlanyLines L ∧
      K = ⋃ l ∈ L, (l : Set (Fin n → F))) := by
  unfold IsPlanyKakeya
  rfl

/-- Every plany Kakeya set is a Kakeya set. -/
lemma IsPlanyKakeya.isKakeyaSet {n : ℕ} {K : Set (Fin n → F)} (hK : IsPlanyKakeya K) :
    IsKakeyaSet K := by
  obtain ⟨L, hlines, hdir, -, rfl⟩ := hK
  intro θ
  obtain ⟨l, hlL, hldir⟩ := hdir θ
  exact ⟨l, hlines l hlL, hldir, Set.subset_biUnion_of_mem hlL⟩

end KakeyaAndPlanyDefs

section FiniteFieldCounting

variable {F : Type*} [Field F] [Fintype F] {n : ℕ}

/-- Cardinality of the projective space $\mathbb{P} F^n$ equals $\sum_{i < n} |F|^i$. -/
lemma natCard_projectivization_fin :
    Nat.card (ℙ F (Fin n → F)) = ∑ i ∈ Finset.range n, Fintype.card F ^ i := by
  rw [Projectivization.card_of_finrank F (Fin n → F) (Module.finrank_fin_fun F),
    Nat.card_eq_fintype_card]

/-- Cardinality of `ℙ F (Fin 2 → F)` equals `q + 1`. -/
lemma natCard_projectivization_two :
    Nat.card (ℙ F (Fin 2 → F)) = Fintype.card F + 1 := by
  rw [natCard_projectivization_fin, Finset.sum_range_succ, Finset.sum_range_one]
  ring

/-- Cardinality of `ℙ F (Fin 3 → F)` equals `q^2 + q + 1`. -/
lemma natCard_projectivization_three :
    Nat.card (ℙ F (Fin 3 → F)) = Fintype.card F ^ 2 + Fintype.card F + 1 := by
  rw [natCard_projectivization_fin, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  ring

/-- Cardinality of `ℙ F (Fin 4 → F)` equals `q^3 + q^2 + q + 1`. -/
lemma natCard_projectivization_four :
    Nat.card (ℙ F (Fin 4 → F)) =
      Fintype.card F ^ 3 + Fintype.card F ^ 2 + Fintype.card F + 1 := by
  rw [natCard_projectivization_fin, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  ring

/-- For $n \ge 2$, $\mathbb{P} F^n$ has at least $q + 1$ directions. -/
lemma card_add_one_le_natCard_projectivization (hn : 2 ≤ n) :
    Fintype.card F + 1 ≤ Nat.card (ℙ F (Fin n → F)) := by
  rw [natCard_projectivization_fin]
  have hsub : Finset.range 2 ⊆ Finset.range n := Finset.range_mono hn
  have hle : ∑ i ∈ Finset.range 2, Fintype.card F ^ i ≤
      ∑ i ∈ Finset.range n, Fintype.card F ^ i :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hle
  simp only [pow_zero, pow_one] at hle
  omega

/-- The number of $1$-dimensional submodules contained in a $k$-flat's direction submodule equals
$\sum_{i < k} q^i$. -/
private lemma card_lines_in_flat_directions (Λ : AffineSubspace F (Fin n → F)) {k : ℕ}
    (hΛ : Λ.IsFlatOfDim k) :
    Nat.card (ℙ F Λ.direction) = ∑ i ∈ Finset.range k, Fintype.card F ^ i := by
  rw [Projectivization.card_of_finrank F Λ.direction hΛ.finrank_direction,
    Nat.card_eq_fintype_card]

/-- A finite collection of $1$-flats in $F^n$ with pairwise distinct directions has at most
$\sum_{i < k} |F|^i$ lines contained in any common $k$-flat $\Lambda$. -/
lemma card_filter_le_flat_of_distinct_directions
    (L : Finset (AffineSubspace F (Fin n → F)))
    (hlines : ∀ l ∈ L, l.IsFlatOfDim 1)
    (huniq : ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁.direction = l₂.direction → l₁ = l₂)
    {k : ℕ} {Λ : AffineSubspace F (Fin n → F)} (hΛ : Λ.IsFlatOfDim k)
    [DecidablePred fun l : AffineSubspace F (Fin n → F) ↦ l ≤ Λ] :
    (L.filter (· ≤ Λ)).card ≤ ∑ i ∈ Finset.range k, Fintype.card F ^ i := by
  classical
  let instFin : Fintype (ℙ F Λ.direction) := Fintype.ofFinite _
  have hcardP : Fintype.card (ℙ F Λ.direction) = ∑ i ∈ Finset.range k, Fintype.card F ^ i := by
    rw [← Nat.card_eq_fintype_card, card_lines_in_flat_directions Λ hΛ]
  rw [← hcardP]
  rw [Finset.filter_congr_decidable]
  have hinj : Function.Injective (fun l : {l : AffineSubspace F (Fin n → F) // l ∈ L ∧ l ≤ Λ} ↦
      Projectivization.mk'' (l.1.direction.comap Λ.direction.subtype) (by
        have hmap : Submodule.map Λ.direction.subtype
            (l.1.direction.comap Λ.direction.subtype) = l.1.direction := by
          rw [Submodule.map_comap_eq, Submodule.range_subtype]
          exact inf_of_le_right (direction_le l.2.2)
        have hfin_comap := Submodule.finrank_map_subtype_eq Λ.direction
          (l.1.direction.comap Λ.direction.subtype)
        rw [hmap] at hfin_comap
        exact hfin_comap.symm.trans (hlines l.1 l.2.1).finrank_direction)) := by
    rintro ⟨l₁, hl₁, hle₁⟩ ⟨l₂, hl₂, hle₂⟩ heq
    have hsub := congrArg Projectivization.submodule heq
    simp only [Projectivization.submodule_mk''] at hsub
    have hmap1 : Submodule.map Λ.direction.subtype
        (l₁.direction.comap Λ.direction.subtype) = l₁.direction := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype]
      exact inf_of_le_right (direction_le hle₁)
    have hmap2 : Submodule.map Λ.direction.subtype
        (l₂.direction.comap Λ.direction.subtype) = l₂.direction := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype]
      exact inf_of_le_right (direction_le hle₂)
    have hdir_eq : l₁.direction = l₂.direction := by rw [← hmap1, ← hmap2, hsub]
    exact Subtype.ext (huniq l₁ hl₁ l₂ hl₂ hdir_eq)
  have hle := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_subtype] at hle
  have heq : (Finset.univ.filter fun l ↦ l ∈ L ∧ l ≤ Λ) = L.filter (· ≤ Λ) := by
    ext l
    simp
  rwa [heq] at hle

/-- A collection of $1$-flats in $F^n$ with pairwise distinct directions has at most $2q$ lines in
any common $2$-plane. -/
lemma card_filter_le_two_flat_of_distinct_directions
    (L : Finset (AffineSubspace F (Fin n → F)))
    (hlines : ∀ l ∈ L, l.IsFlatOfDim 1)
    (huniq : ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁.direction = l₂.direction → l₁ = l₂)
    {P : AffineSubspace F (Fin n → F)} (hP : P.IsFlatOfDim 2)
    [DecidablePred fun l : AffineSubspace F (Fin n → F) ↦ l ≤ P] :
    (L.filter (· ≤ P)).card ≤ 2 * Fintype.card F := by
  have hle := card_filter_le_flat_of_distinct_directions L hlines huniq hP
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hle
  simp only [pow_zero, pow_one] at hle
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card.nat_succ_le
  omega

/-- A collection of $1$-flats in $F^n$ with pairwise distinct directions has at most $3q^2$ lines in
any common $3$-plane. -/
lemma card_filter_le_three_flat_of_distinct_directions
    (L : Finset (AffineSubspace F (Fin n → F)))
    (hlines : ∀ l ∈ L, l.IsFlatOfDim 1)
    (huniq : ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁.direction = l₂.direction → l₁ = l₂)
    {V : AffineSubspace F (Fin n → F)} (hV : V.IsFlatOfDim 3)
    [DecidablePred fun l : AffineSubspace F (Fin n → F) ↦ l ≤ V] :
    (L.filter (· ≤ V)).card ≤ 3 * Fintype.card F ^ 2 := by
  have hle := card_filter_le_flat_of_distinct_directions L hlines huniq hV
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hle
  simp only [pow_zero, pow_one] at hle
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card.nat_succ_le
  nlinarith

/-- DecidablePred-free `Set.ncard` bound for lines of `L` with distinct directions in a $k$-flat.
-/
lemma ncard_le_flat_of_distinct_directions
    (L : Finset (AffineSubspace F (Fin n → F)))
    (hlines : ∀ l ∈ L, l.IsFlatOfDim 1)
    (huniq : ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁.direction = l₂.direction → l₁ = l₂)
    {k : ℕ} {Λ : AffineSubspace F (Fin n → F)} (hΛ : Λ.IsFlatOfDim k) :
    ({l ∈ (L : Set (AffineSubspace F (Fin n → F))) | l ≤ Λ}).ncard ≤
      ∑ i ∈ Finset.range k, Fintype.card F ^ i := by
  classical
  have heq : {l ∈ (L : Set (AffineSubspace F (Fin n → F))) | l ≤ Λ} =
      ((L.filter (· ≤ Λ) : Finset (AffineSubspace F (Fin n → F))) :
        Set (AffineSubspace F (Fin n → F))) := by
    ext l
    simp
  rw [heq, Set.ncard_coe_finset]
  exact card_filter_le_flat_of_distinct_directions L hlines huniq hΛ

/-- A collection of $1$-flats in $F^n$ with pairwise distinct directions has at most $2q$ lines
contained in any common $2$-plane. -/
lemma ncard_le_two_flat_of_distinct_directions
    (L : Finset (AffineSubspace F (Fin n → F)))
    (hlines : ∀ l ∈ L, l.IsFlatOfDim 1)
    (huniq : ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁.direction = l₂.direction → l₁ = l₂)
    {P : AffineSubspace F (Fin n → F)} (hP : P.IsFlatOfDim 2) :
    ({l ∈ (L : Set (AffineSubspace F (Fin n → F))) | l ≤ P}).ncard ≤ 2 * Fintype.card F := by
  classical
  have heq : {l ∈ (L : Set (AffineSubspace F (Fin n → F))) | l ≤ P} =
      ((L.filter (· ≤ P) : Finset (AffineSubspace F (Fin n → F))) :
        Set (AffineSubspace F (Fin n → F))) := by
    ext l
    simp
  rw [heq, Set.ncard_coe_finset]
  exact card_filter_le_two_flat_of_distinct_directions L hlines huniq hP

/-- A collection of $1$-flats in $F^n$ with pairwise distinct directions has at most $3q^2$ lines
contained in any common $3$-plane. -/
lemma ncard_le_three_flat_of_distinct_directions
    (L : Finset (AffineSubspace F (Fin n → F)))
    (hlines : ∀ l ∈ L, l.IsFlatOfDim 1)
    (huniq : ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁.direction = l₂.direction → l₁ = l₂)
    {V : AffineSubspace F (Fin n → F)} (hV : V.IsFlatOfDim 3) :
    ({l ∈ (L : Set (AffineSubspace F (Fin n → F))) | l ≤ V}).ncard ≤
      3 * Fintype.card F ^ 2 := by
  classical
  have heq : {l ∈ (L : Set (AffineSubspace F (Fin n → F))) | l ≤ V} =
      ((L.filter (· ≤ V) : Finset (AffineSubspace F (Fin n → F))) :
        Set (AffineSubspace F (Fin n → F))) := by
    ext l
    simp
  rw [heq, Set.ncard_coe_finset]
  exact card_filter_le_three_flat_of_distinct_directions L hlines huniq hV

omit [Fintype F] in
/-- Any collection of $1$-flats with pairwise distinct directions has size at most
`Nat.card (ℙ F (Fin n → F))`. -/
lemma card_le_natCard_projectivization_of_distinct_directions
    [Finite F] (L : Finset (AffineSubspace F (Fin n → F)))
    (hlines : ∀ l ∈ L, l.IsFlatOfDim 1)
    (huniq : ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁.direction = l₂.direction → l₁ = l₂) :
    L.card ≤ Nat.card (ℙ F (Fin n → F)) := by
  classical
  let instFin : Fintype (ℙ F (Fin n → F)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  have hinj : Function.Injective (fun l : L ↦ lineDir l.1 (hlines l.1 l.2)) := by
    rintro ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ heq
    exact Subtype.ext
      (huniq l₁ hl₁ l₂ hl₂ ((lineDir_eq_iff (hlines l₁ hl₁) (hlines l₂ hl₂)).mp heq))
  simpa using Fintype.card_le_of_injective _ hinj

/-- From any Kakeya set $K \subseteq \mathbb{F}_q^n$, one can select a finite set of lines
$\mathcal{L}$ contained in $K$ with one line in each projective direction (so pairwise distinct
directions and $|\mathcal{L}| = |\mathbb{P}\mathbb{F}_q^n|$). -/
lemma exists_kakeya_lines_of_isKakeyaSet {K : Finset (Fin n → F)}
    (hK : IsKakeyaSet (K : Set (Fin n → F))) :
    ∃ L : Finset (AffineSubspace F (Fin n → F)),
      (∀ l ∈ L, l.IsFlatOfDim 1) ∧
      (∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁.direction = l₂.direction → l₁ = l₂) ∧
      L.card = Nat.card (ℙ F (Fin n → F)) ∧
      lineUnion L ⊆ K := by
  classical
  let instFin : Fintype (ℙ F (Fin n → F)) := Fintype.ofFinite _
  choose lineFn hlineFn using hK
  refine ⟨Finset.univ.image lineFn, ?_, ?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨θ, _, rfl⟩ := Finset.mem_image.mp hl
    exact (hlineFn θ).1
  · intro l₁ hl₁ l₂ hl₂ hdir
    obtain ⟨θ₁, _, rfl⟩ := Finset.mem_image.mp hl₁
    obtain ⟨θ₂, _, rfl⟩ := Finset.mem_image.mp hl₂
    have hθ : θ₁ = θ₂ := by
      apply Projectivization.submodule_injective
      rw [← (hlineFn θ₁).2.1, ← (hlineFn θ₂).2.1, hdir]
    rw [hθ]
  · rw [Finset.card_image_of_injective, Finset.card_univ, Nat.card_eq_fintype_card]
    intro θ₁ θ₂ h
    apply Projectivization.submodule_injective
    rw [← (hlineFn θ₁).2.1, ← (hlineFn θ₂).2.1, h]
  · intro x hx
    obtain ⟨l, hl, hxl⟩ := mem_lineUnion.mp hx
    obtain ⟨θ, _, rfl⟩ := Finset.mem_image.mp hl
    exact (hlineFn θ).2.2 hxl

/-- From any plany Kakeya set $K \subseteq \mathbb{F}_q^n$, one can select a plany subcollection
$\mathcal{L}$ with one line in each projective direction covering at most $K$. -/
lemma exists_plany_kakeya_lines_of_isPlanyKakeya {K : Finset (Fin n → F)}
    (hK : IsPlanyKakeya (K : Set (Fin n → F))) :
    ∃ L : Finset (AffineSubspace F (Fin n → F)),
      IsPlanyLines L ∧
      (∀ l ∈ L, l.IsFlatOfDim 1) ∧
      (∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁.direction = l₂.direction → l₁ = l₂) ∧
      L.card = Nat.card (ℙ F (Fin n → F)) ∧
      lineUnion L ⊆ K := by
  classical
  obtain ⟨Lfull, hlines, hdir, hplany, hKeq⟩ := hK
  let instFin : Fintype (ℙ F (Fin n → F)) := Fintype.ofFinite _
  choose lineFn hlineFn using hdir
  refine ⟨Finset.univ.image lineFn, hplany.subset ?_, ?_, ?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨θ, _, rfl⟩ := Finset.mem_image.mp hl
    exact (hlineFn θ).1
  · intro l hl
    obtain ⟨θ, _, rfl⟩ := Finset.mem_image.mp hl
    exact hlines _ (hlineFn θ).1
  · intro l₁ hl₁ l₂ hl₂ hdeq
    obtain ⟨θ₁, _, rfl⟩ := Finset.mem_image.mp hl₁
    obtain ⟨θ₂, _, rfl⟩ := Finset.mem_image.mp hl₂
    have hθ : θ₁ = θ₂ := by
      apply Projectivization.submodule_injective
      rw [← (hlineFn θ₁).2, ← (hlineFn θ₂).2, hdeq]
    rw [hθ]
  · rw [Finset.card_image_of_injective, Finset.card_univ, Nat.card_eq_fintype_card]
    intro θ₁ θ₂ h
    apply Projectivization.submodule_injective
    rw [← (hlineFn θ₁).2, ← (hlineFn θ₂).2, h]
  · intro x hx
    obtain ⟨l, hl, hxl⟩ := mem_lineUnion.mp hx
    obtain ⟨θ, _, rfl⟩ := Finset.mem_image.mp hl
    have hxK : x ∈ (K : Set (Fin n → F)) := by
      rw [hKeq]
      exact Set.mem_biUnion (hlineFn θ).1 hxl
    exact Finset.mem_coe.mp hxK

end FiniteFieldCounting

end Papers.arxiv_2507_09605
