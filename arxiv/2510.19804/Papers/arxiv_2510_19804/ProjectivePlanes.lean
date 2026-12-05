module

/- Source paper attribution (adapted work):
   Adapted from: Boris Alexeev and Dustin G. Mixon, "Forbidden Sidon subsets of perfect
   difference sets, featuring a human-assisted proof", arXiv:2510.19804 (v2, 2026-01-16),
   https://arxiv.org/abs/2510.19804. Copyright (c) 2025-2026 Boris Alexeev and Dustin G. Mixon,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Combinatorics.Configuration.CyclicPlane
public import PaperLib.Combinatorics.Configuration.Polarity
public import PaperLib.Combinatorics.Configuration.Desargues
public import Papers.arxiv_2510_19804.Defs

/-!
# Cyclic Projective Planes, Desarguesianity, Singer's Construction, and Baer Polarities

Formalization of Sections 4 and 5 of Boris Alexeev and Dustin G. Mixon, *Forbidden Sidon subsets
of perfect difference sets, featuring a human-assisted proof* (`arXiv:2510.19804v2`), strictly
inside `namespace Papers.«arxiv-2510.19804»`:

1. Order parameters (`\label{obs:order}`): `exists_order_params`, `exists_order_params_finite`.
2. Residue finsets and cyclic/development projective planes (`\label{projective_plane}`):
   `modFinset`, `IsPerfectDifferenceSetMod.cyclicProjectivePlane`, and
   `IsPerfectDifferenceSetMod.developmentProjectivePlane`.
3. Desarguesian projective planes and the Cyclic Desargues Conjecture
   (`\label{conjecture:desargues}`): `AreTrianglesAxiallyPerspective`,
   `IsDesarguesianProjectivePlane`, `iso_isDesarguesianProjectivePlane_iff`,
   `isDesarguesianProjectivePlane_ofField`, and `CyclicDesarguesConjecture`.
4. Hall–Singer linear recurrence construction and Singer's theorem (`\label{construction}`):
   `exists_singerRecurrence_isPerfectDifferenceSetMod`,
   `exists_isPerfectDifferenceSetMod_of_isPrimePow`.
5. Canonical cyclic polarity and Baer's polarity propositions (`\label{polarity}`,
   `\label{absolute_n+1}`, `\label{absolute1}`, `\label{not_absolute}`, `\label{odd1}`,
   `\label{odd2}`, `\label{even1}`, `\label{even2}`).
-/

namespace Papers.arxiv_2510_19804

public section

open Configuration
open scoped Finset Pointwise LinearAlgebra.Projectivization

/-! ### 1. Finite Projective Plane Order Parameters -/

/-- Every finite projective plane `(P, L)` (`[Fintype P] [Fintype L]`) has order `q ≥ 2` with
`q ^ 2 + q + 1` points and lines, each incident with `q + 1` elements. -/
theorem exists_order_params {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    [ProjectivePlane P L] :
    ∃ q : ℕ, 2 ≤ q ∧ Fintype.card P = q ^ 2 + q + 1 ∧ (∀ p : P, lineCount L p = q + 1) ∧
      Fintype.card L = q ^ 2 + q + 1 ∧ (∀ l : L, pointCount P l = q + 1) :=
  ⟨ProjectivePlane.order P L, ProjectivePlane.one_lt_order P L, ProjectivePlane.card_points P L,
    ProjectivePlane.lineCount_eq L, ProjectivePlane.card_lines P L, ProjectivePlane.pointCount_eq P⟩

/-- `Nat.card` form of `exists_order_params` for `[Finite P] [Finite L]` projective planes. -/
theorem exists_order_params_finite {P L : Type*} [Membership P L] [Finite P] [Finite L]
    [ProjectivePlane P L] :
    ∃ q : ℕ, 2 ≤ q ∧ Nat.card P = q ^ 2 + q + 1 ∧ (∀ p : P, lineCount L p = q + 1) ∧
      Nat.card L = q ^ 2 + q + 1 ∧ (∀ l : L, pointCount P l = q + 1) := by
  cases nonempty_fintype P; cases nonempty_fintype L
  obtain ⟨q, hq, hp, hlc, hl, hpc⟩ := exists_order_params (P := P) (L := L)
  exact ⟨q, hq, Nat.card_eq_fintype_card.trans hp, hlc, Nat.card_eq_fintype_card.trans hl, hpc⟩

/-! ### 2. Modular Residue Finsets and Cyclic Projective Planes -/

/-- Residue-class finset `(B mod v) : Finset (ZMod v)` attached to `B : Set ℤ` for `[NeZero v]`. -/
@[expose] noncomputable def modFinset (v : ℕ) [NeZero v] (B : Set ℤ) : Finset (ZMod v) :=
  (Set.toFinite ((Int.cast : ℤ → ZMod v) '' B)).toFinset
/-- Definitional equality unfolding `modFinset`. -/
theorem modFinset_def (v : ℕ) [NeZero v] (B : Set ℤ) :
    modFinset v B = (Set.toFinite ((Int.cast : ℤ → ZMod v) '' B)).toFinset := rfl
/-- Membership in `modFinset v B` holds iff the residue is represented by an element of `B`. -/
@[simp, grind =] theorem mem_modFinset_iff {v : ℕ} [NeZero v] {B : Set ℤ} {x : ZMod v} :
    x ∈ modFinset v B ↔ ∃ b ∈ B, (b : ZMod v) = x := by simp [modFinset]
/-- Coercing `modFinset v B` to `Set (ZMod v)` recovers `(Int.cast : ℤ → ZMod v) '' B`. -/
@[simp, grind =] theorem coe_modFinset (v : ℕ) [NeZero v] (B : Set ℤ) :
    (modFinset v B : Set (ZMod v)) = (Int.cast : ℤ → ZMod v) '' B := Set.Finite.coe_toFinset _

namespace IsPerfectDifferenceSetMod

section ModFinsetDiffSet
variable {v : ℕ} [NeZero v] {B : Set ℤ}

/-- When `B` represents a perfect difference set mod `v`, `#(modFinset v B) = B.ncard`. -/
theorem card_modFinset_eq_ncard (hB : IsPerfectDifferenceSetMod B v) :
    #(modFinset v B) = B.ncard := by
  rw [← Set.ncard_coe_finset, coe_modFinset]; exact hB.injOn_intCast.ncard_image

/-- When `B` represents a perfect difference set mod `v`, `modFinset v B` is a
`(v, B.ncard, 1)`-difference set. -/
theorem isDifferenceSet_modFinset (hB : IsPerfectDifferenceSetMod B v) :
    (modFinset v B).IsDifferenceSet v B.ncard 1 := by
  refine ⟨ZMod.card v, hB.card_modFinset_eq_ncard, fun d hd ↦ ?_⟩
  obtain ⟨⟨b₁, b₂⟩, ⟨hb₁, hb₂, hne⟩, hsub⟩ := hB.surjOn hd
  have hfilter : ((modFinset v B ×ˢ modFinset v B).filter fun p ↦ p.1 - p.2 = d) =
      {((b₁ : ZMod v), (b₂ : ZMod v))} := by
    ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_product, mem_modFinset_iff,
      Finset.mem_singleton, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨a₁, ha₁, rfl⟩, ⟨a₂, ha₂, rfl⟩⟩, hxy⟩
      have hne' : a₁ ≠ a₂ := fun h ↦ hd (by rw [← hxy, h, sub_self])
      have hp := hB.injOn (x₁ := (a₁, a₂)) (x₂ := (b₁, b₂)) ⟨ha₁, ha₂, hne'⟩ ⟨hb₁, hb₂, hne⟩
        (by dsimp; rw [hxy, ← hsub])
      exact ⟨congrArg Int.cast (Prod.mk.inj hp).1, congrArg Int.cast (Prod.mk.inj hp).2⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨⟨⟨b₁, hb₁, rfl⟩, ⟨b₂, hb₂, rfl⟩⟩, hsub⟩
  rw [hfilter, Finset.card_singleton]
end ModFinsetDiffSet

/-- Parameter uniqueness for `1 ≤ q`: if `v = q ^ 2 + q + 1` and `IsPerfectDifferenceSetMod B v`,
then `B.ncard = q + 1`. -/
theorem ncard_eq_of_eq_sq_add_add_one {q v : ℕ} {B : Set ℤ}
    (hq : 1 ≤ q) (hv : v = q ^ 2 + q + 1) (hB : IsPerfectDifferenceSetMod B v) :
    B.ncard = q + 1 := by
  have : NeZero v := ⟨by rw [hv]; positivity⟩
  have hmul := (hB.isDifferenceSet_modFinset).mul_sub_one_eq
  rw [one_mul, hv] at hmul
  rcases hn : B.ncard with _ | n
  · rw [hn] at hmul; simp at hmul; omega
  · rw [hn] at hmul; simp only [add_tsub_cancel_right] at hmul; nlinarith

section ModFinsetPlanes
variable {q v : ℕ} [NeZero v] {B : Set ℤ}

/-- For `1 ≤ q` and `v = q ^ 2 + q + 1`, `modFinset v B` is a `(v, q + 1, 1)`-difference set. -/
theorem isDifferenceSet_modFinset_of_eq_sq_add_add_one
    (hq : 1 ≤ q) (hv : v = q ^ 2 + q + 1) (hB : IsPerfectDifferenceSetMod B v) :
    (modFinset v B).IsDifferenceSet v (q + 1) 1 :=
  (hB.ncard_eq_of_eq_sq_add_add_one hq hv) ▸ hB.isDifferenceSet_modFinset

/-- Cyclic projective plane `(ZMod v, CyclicLine v (modFinset v B))` for `v = q ^ 2 + q + 1`. -/
@[expose, instance_reducible] noncomputable def cyclicProjectivePlane
    (hq : 2 ≤ q) (hv : v = q ^ 2 + q + 1) (hB : IsPerfectDifferenceSetMod B v) :
    ProjectivePlane (ZMod v) (CyclicLine v (modFinset v B)) :=
  CyclicLine.projectivePlaneOfIsDifferenceSet hq hv
    (hB.isDifferenceSet_modFinset_of_eq_sq_add_add_one (Nat.one_le_of_lt hq) hv)
/-- Definitional unfolding of `IsPerfectDifferenceSetMod.cyclicProjectivePlane`. -/
theorem cyclicProjectivePlane_def
    (hq : 2 ≤ q) (hv : v = q ^ 2 + q + 1) (hB : IsPerfectDifferenceSetMod B v) :
    hB.cyclicProjectivePlane hq hv = CyclicLine.projectivePlaneOfIsDifferenceSet hq hv
      (hB.isDifferenceSet_modFinset_of_eq_sq_add_add_one (Nat.one_le_of_lt hq) hv) := rfl
/-- The cyclic projective plane `hB.cyclicProjectivePlane hq hv` has projective order `q`. -/
theorem order_cyclicProjectivePlane
    (hq : 2 ≤ q) (hv : v = q ^ 2 + q + 1) (hB : IsPerfectDifferenceSetMod B v) :
    @ProjectivePlane.order (ZMod v) (CyclicLine v (modFinset v B)) _
      (hB.cyclicProjectivePlane hq hv) = q :=
  CyclicLine.order_eq_of_isDifferenceSet hq hv
    (hB.isDifferenceSet_modFinset_of_eq_sq_add_add_one (Nat.one_le_of_lt hq) hv)

/-- Translate-development projective plane `(ZMod v, (modFinset v B).differenceSetDevelopment)`. -/
@[expose, instance_reducible] noncomputable def developmentProjectivePlane
    (hq : 2 ≤ q) (hv : v = q ^ 2 + q + 1) (hB : IsPerfectDifferenceSetMod B v) :
    ProjectivePlane (ZMod v) (modFinset v B).differenceSetDevelopment :=
  (hB.isDifferenceSet_modFinset_of_eq_sq_add_add_one (Nat.one_le_of_lt hq)
    hv).projectivePlaneDifferenceSetDevelopment hq hv
/-- Definitional unfolding of `IsPerfectDifferenceSetMod.developmentProjectivePlane`. -/
theorem developmentProjectivePlane_def
    (hq : 2 ≤ q) (hv : v = q ^ 2 + q + 1) (hB : IsPerfectDifferenceSetMod B v) :
    hB.developmentProjectivePlane hq hv = (hB.isDifferenceSet_modFinset_of_eq_sq_add_add_one
      (Nat.one_le_of_lt hq) hv).projectivePlaneDifferenceSetDevelopment hq hv := rfl
/-- Order of the translate-development projective plane `hB.developmentProjectivePlane hq hv`. -/
theorem order_developmentProjectivePlane
    (hq : 2 ≤ q) (hv : v = q ^ 2 + q + 1) (hB : IsPerfectDifferenceSetMod B v) :
    @ProjectivePlane.order (ZMod v) (modFinset v B).differenceSetDevelopment _
      (hB.developmentProjectivePlane hq hv) = q :=
  (hB.isDifferenceSet_modFinset_of_eq_sq_add_add_one (Nat.one_le_of_lt hq)
    hv).order_differenceSetDevelopment_eq hq hv
end ModFinsetPlanes

end IsPerfectDifferenceSetMod

/-! ### 3. Desarguesian Projective Planes and the Cyclic Desargues Conjecture -/

section Desarguesian
variable {P L : Type*} [Membership P L] [ProjectivePlane P L]

/-- Side line joining the first two vertices of a triangle in a projective plane. -/
@[expose] noncomputable def triangleSide₁₂ {a₁ a₂ a₃ : P} (ha : IsTriangle L a₁ a₂ a₃) : L :=
  HasLines.mkLine (L := L) fun h ↦ ha
    (have _ : Nontrivial P := ProjectivePlane.nontrivial_points (L :=
      L); collinearTriple_of_eq_left h)
/-- Side line joining the first and third vertices of a triangle in a projective plane. -/
@[expose] noncomputable def triangleSide₁₃ {a₁ a₂ a₃ : P} (ha : IsTriangle L a₁ a₂ a₃) : L :=
  HasLines.mkLine (L := L) fun h ↦ ha
    (have _ : Nontrivial P := ProjectivePlane.nontrivial_points (L :=
      L); collinearTriple_of_eq_mid h)
/-- Side line joining the second and third vertices of a triangle in a projective plane. -/
@[expose] noncomputable def triangleSide₂₃ {a₁ a₂ a₃ : P} (ha : IsTriangle L a₁ a₂ a₃) : L :=
  HasLines.mkLine (L := L) fun h ↦ ha
    (have _ : Nontrivial P := ProjectivePlane.nontrivial_points (L := L);
      collinearTriple_of_eq_right h)

/-- Two triangles with distinct corresponding side lines are *axially perspective* if the
intersection points of corresponding sides are collinear. -/
@[expose] def AreTrianglesAxiallyPerspective {a₁ a₂ a₃ b₁ b₂ b₃ : P}
    (ha : IsTriangle L a₁ a₂ a₃) (hb : IsTriangle L b₁ b₂ b₃)
    (hs₁ : triangleSide₂₃ ha ≠ triangleSide₂₃ hb) (hs₂ : triangleSide₁₃ ha ≠ triangleSide₁₃ hb)
    (hs₃ : triangleSide₁₂ ha ≠ triangleSide₁₂ hb) : Prop :=
  CollinearTriple L (HasPoints.mkPoint hs₁) (HasPoints.mkPoint hs₂) (HasPoints.mkPoint hs₃)
/-- Definitional equality unfolding `AreTrianglesAxiallyPerspective`. -/
theorem areTrianglesAxiallyPerspective_def {a₁ a₂ a₃ b₁ b₂ b₃ : P}
    (ha : IsTriangle L a₁ a₂ a₃) (hb : IsTriangle L b₁ b₂ b₃)
    (hs₁ : triangleSide₂₃ ha ≠ triangleSide₂₃ hb) (hs₂ : triangleSide₁₃ ha ≠ triangleSide₁₃ hb)
    (hs₃ : triangleSide₁₂ ha ≠ triangleSide₁₂ hb) :
    AreTrianglesAxiallyPerspective ha hb hs₁ hs₂ hs₃ =
      CollinearTriple L (HasPoints.mkPoint hs₁) (HasPoints.mkPoint hs₂)
        (HasPoints.mkPoint hs₃) := rfl
/-- Logical characterization unfolding `AreTrianglesAxiallyPerspective`. -/
@[simp, grind =] theorem areTrianglesAxiallyPerspective_iff {a₁ a₂ a₃ b₁ b₂ b₃ : P}
    {ha : IsTriangle L a₁ a₂ a₃} {hb : IsTriangle L b₁ b₂ b₃}
    {hs₁ : triangleSide₂₃ ha ≠ triangleSide₂₃ hb} {hs₂ : triangleSide₁₃ ha ≠ triangleSide₁₃ hb}
    {hs₃ : triangleSide₁₂ ha ≠ triangleSide₁₂ hb} :
    AreTrianglesAxiallyPerspective ha hb hs₁ hs₂ hs₃ ↔
      CollinearTriple L (HasPoints.mkPoint hs₁) (HasPoints.mkPoint hs₂)
        (HasPoints.mkPoint hs₃) := Iff.rfl

variable (P L) in
/-- A projective plane `(P, L)` is *Desarguesian* if every pair of triangles with distinct
corresponding side lines is axially perspective iff it is centrally perspective. -/
@[expose] def IsDesarguesianProjectivePlane : Prop :=
  ∀ ⦃a₁ a₂ a₃ b₁ b₂ b₃ : P⦄ (ha : IsTriangle L a₁ a₂ a₃) (hb : IsTriangle L b₁ b₂ b₃)
    (hs₁ : triangleSide₂₃ ha ≠ triangleSide₂₃ hb) (hs₂ : triangleSide₁₃ ha ≠ triangleSide₁₃ hb)
    (hs₃ : triangleSide₁₂ ha ≠ triangleSide₁₂ hb),
    AreTrianglesAxiallyPerspective ha hb hs₁ hs₂ hs₃ ↔ InPerspective L a₁ a₂ a₃ b₁ b₂ b₃
variable (P L) in
/-- Definitional equality unfolding `IsDesarguesianProjectivePlane`. -/
theorem isDesarguesianProjectivePlane_def :
    IsDesarguesianProjectivePlane P L =
      (∀ ⦃a₁ a₂ a₃ b₁ b₂ b₃ : P⦄ (ha : IsTriangle L a₁ a₂ a₃) (hb : IsTriangle L b₁ b₂ b₃)
        (hs₁ : triangleSide₂₃ ha ≠ triangleSide₂₃ hb) (hs₂ : triangleSide₁₃ ha ≠ triangleSide₁₃ hb)
        (hs₃ : triangleSide₁₂ ha ≠ triangleSide₁₂ hb),
        AreTrianglesAxiallyPerspective ha hb hs₁ hs₂ hs₃ ↔
          InPerspective L a₁ a₂ a₃ b₁ b₂ b₃) := rfl
/-- Logical characterization unfolding `IsDesarguesianProjectivePlane`. -/
@[simp, grind =] theorem isDesarguesianProjectivePlane_iff :
    IsDesarguesianProjectivePlane P L ↔
      ∀ ⦃a₁ a₂ a₃ b₁ b₂ b₃ : P⦄ (ha : IsTriangle L a₁ a₂ a₃) (hb : IsTriangle L b₁ b₂ b₃)
        (hs₁ : triangleSide₂₃ ha ≠ triangleSide₂₃ hb) (hs₂ : triangleSide₁₃ ha ≠ triangleSide₁₃ hb)
        (hs₃ : triangleSide₁₂ ha ≠ triangleSide₁₂ hb),
        AreTrianglesAxiallyPerspective ha hb hs₁ hs₂ hs₃ ↔
          InPerspective L a₁ a₂ a₃ b₁ b₂ b₃ := Iff.rfl
end Desarguesian

private lemma iso_map_mkLine {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
    [HasLines P₁ L₁] [HasLines P₂ L₂] (e : Iso P₁ L₁ P₂ L₂) {x y : P₁} (hne : x ≠ y) :
    e.lineEquiv (HasLines.mkLine (L := L₁) hne) =
      HasLines.mkLine (L := L₂) (e.pointEquiv.injective.ne hne) := by
  have hax₁ := HasLines.mkLine_ax (L := L₁) hne
  have hax₂ := HasLines.mkLine_ax (L := L₂) (e.pointEquiv.injective.ne hne)
  exact PartialLinear.eq_of_ne_point (e.pointEquiv.injective.ne hne)
    (e.mem_iff.mpr hax₁.1) (e.mem_iff.mpr hax₁.2) hax₂.1 hax₂.2

private lemma iso_map_mkPoint {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
    [HasPoints P₁ L₁] [HasPoints P₂ L₂] (e : Iso P₁ L₁ P₂ L₂) {l₁ l₂ : L₁} (hne : l₁ ≠ l₂) :
    e.pointEquiv (HasPoints.mkPoint (P := P₁) hne) =
      HasPoints.mkPoint (P := P₂) (e.lineEquiv.injective.ne hne) := by
  have hax₁ := HasPoints.mkPoint_ax (P := P₁) hne
  have hax₂ := HasPoints.mkPoint_ax (P := P₂) (e.lineEquiv.injective.ne hne)
  exact PartialLinear.eq_of_ne_line (e.lineEquiv.injective.ne hne)
    (e.mem_iff.mpr hax₁.1) hax₂.1 (e.mem_iff.mpr hax₁.2) hax₂.2

private lemma iso_isDesarguesianProjectivePlane_of {P₁ L₁ P₂ L₂ : Type*}
    [Membership P₁ L₁] [Membership P₂ L₂] [ProjectivePlane P₁ L₁] [ProjectivePlane P₂ L₂]
    (e : Iso P₁ L₁ P₂ L₂) (h : IsDesarguesianProjectivePlane P₂ L₂) :
    IsDesarguesianProjectivePlane P₁ L₁ := by
  intro a₁ a₂ a₃ b₁ b₂ b₃ ha hb hs₁ hs₂ hs₃
  have ha' := e.isTriangle_iff.mpr ha; have hb' := e.isTriangle_iff.mpr hb
  have hs₁' : triangleSide₂₃ ha' ≠ triangleSide₂₃ hb' := fun hEq ↦ hs₁ <|
    e.lineEquiv.injective ((iso_map_mkLine e _).trans (hEq.trans (iso_map_mkLine e _).symm))
  have hs₂' : triangleSide₁₃ ha' ≠ triangleSide₁₃ hb' := fun hEq ↦ hs₂ <|
    e.lineEquiv.injective ((iso_map_mkLine e _).trans (hEq.trans (iso_map_mkLine e _).symm))
  have hs₃' : triangleSide₁₂ ha' ≠ triangleSide₁₂ hb' := fun hEq ↦ hs₃ <|
    e.lineEquiv.injective ((iso_map_mkLine e _).trans (hEq.trans (iso_map_mkLine e _).symm))
  have hp₁ : e.pointEquiv (HasPoints.mkPoint hs₁) = HasPoints.mkPoint hs₁' := by
    rw [iso_map_mkPoint e hs₁]; congr 1; exacts [iso_map_mkLine e _, iso_map_mkLine e _]
  have hp₂ : e.pointEquiv (HasPoints.mkPoint hs₂) = HasPoints.mkPoint hs₂' := by
    rw [iso_map_mkPoint e hs₂]; congr 1; exacts [iso_map_mkLine e _, iso_map_mkLine e _]
  have hp₃ : e.pointEquiv (HasPoints.mkPoint hs₃) = HasPoints.mkPoint hs₃' := by
    rw [iso_map_mkPoint e hs₃]; congr 1; exacts [iso_map_mkLine e _, iso_map_mkLine e _]
  have hax : AreTrianglesAxiallyPerspective ha hb hs₁ hs₂ hs₃ ↔
      AreTrianglesAxiallyPerspective ha' hb' hs₁' hs₂' hs₃' := by
    simp only [areTrianglesAxiallyPerspective_iff, ← hp₁, ← hp₂, ← hp₃, e.collinearTriple_iff]
  exact hax.trans ((h ha' hb' hs₁' hs₂' hs₃').trans e.inPerspective_iff)

/-- Incidence isomorphisms preserve and reflect `IsDesarguesianProjectivePlane`. -/
theorem iso_isDesarguesianProjectivePlane_iff {P₁ L₁ P₂ L₂ : Type*}
    [Membership P₁ L₁] [Membership P₂ L₂] [ProjectivePlane P₁ L₁] [ProjectivePlane P₂ L₂]
    (e : Iso P₁ L₁ P₂ L₂) :
    IsDesarguesianProjectivePlane P₁ L₁ ↔ IsDesarguesianProjectivePlane P₂ L₂ :=
  ⟨iso_isDesarguesianProjectivePlane_of e.symm, iso_isDesarguesianProjectivePlane_of e⟩

private lemma ofField_mem_comm {K : Type*} [Field K] (p l : ℙ K (Fin 3 → K)) : p ∈ l ↔ l ∈ p := by
  induction p using Projectivization.ind with | h u hu =>
  induction l using Projectivization.ind with | h v hv =>
  rw [ofField.mem_iff, ofField.mem_iff, Projectivization.orthogonal_mk,
    Projectivization.orthogonal_mk, dotProduct_comm]

private lemma inPerspective_of_eq_left {P L : Type*} [Membership P L] [ProjectivePlane P L]
    {a₁ a₂ a₃ b₁ b₂ b₃ : P} (heq₁ : a₁ = b₁) : InPerspective L a₁ a₂ a₃ b₁ b₂ b₃ := by
  have _ : Nontrivial P := ProjectivePlane.nontrivial_points (L := L)
  rcases eq_or_ne a₂ b₂ with rfl | h₂
  · exact ⟨b₃, collinearTriple_of_eq_left heq₁, collinearTriple_of_eq_left rfl,
      collinearTriple_of_eq_right rfl⟩
  rcases eq_or_ne a₃ b₃ with rfl | h₃
  · exact ⟨b₂, collinearTriple_of_eq_left heq₁, collinearTriple_of_eq_right rfl,
      collinearTriple_of_eq_left rfl⟩
  let l₂ := HasLines.mkLine (L := L) h₂; let l₃ := HasLines.mkLine (L := L) h₃
  rcases eq_or_ne l₂ l₃ with hl₂₃ | hne
  · exact ⟨b₃, collinearTriple_of_eq_left heq₁,
      ⟨l₂, (HasLines.mkLine_ax h₂).1, (HasLines.mkLine_ax h₂).2,
        hl₂₃ ▸ (HasLines.mkLine_ax h₃).2⟩, collinearTriple_of_eq_right rfl⟩
  · exact ⟨HasPoints.mkPoint (P := P) hne, collinearTriple_of_eq_left heq₁,
      ⟨l₂, (HasLines.mkLine_ax h₂).1, (HasLines.mkLine_ax h₂).2, (HasPoints.mkPoint_ax hne).1⟩,
      ⟨l₃, (HasLines.mkLine_ax h₃).1, (HasLines.mkLine_ax h₃).2, (HasPoints.mkPoint_ax hne).2⟩⟩

private lemma ofField_isTriangle_sideLines {K : Type*} [Field K]
    [ProjectivePlane (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K))]
    {a₁ a₂ a₃ : ℙ K (Fin 3 → K)} (ha : IsTriangle (ℙ K (Fin 3 → K)) a₁ a₂ a₃) :
    IsTriangle (ℙ K (Fin 3 → K)) (triangleSide₂₃ ha) (triangleSide₁₃ ha)
      (triangleSide₁₂ ha) := by
  rintro ⟨p, hp₁, hp₂, hp₃⟩; rw [ofField_mem_comm] at hp₁ hp₂ hp₃
  have hne₂₃ : triangleSide₁₃ ha ≠ triangleSide₁₂ ha := fun hEq ↦ ha ⟨triangleSide₁₂ ha,
    (HasLines.mkLine_ax _).1, (HasLines.mkLine_ax _).2, hEq ▸ (HasLines.mkLine_ax _).2⟩
  have hpa₁ : p = a₁ := PartialLinear.eq_of_ne_line hne₂₃
    hp₂ (HasLines.mkLine_ax _).1 hp₃ (HasLines.mkLine_ax _).1
  exact ha ⟨triangleSide₂₃ ha, hpa₁ ▸ hp₁, (HasLines.mkLine_ax _).1, (HasLines.mkLine_ax _).2⟩

/-- Over any field `K`, `PG₂(K) = (ℙ K (Fin 3 → K), ℙ K (Fin 3 → K))` (with
`Configuration.ofField.projectivePlane K`) is Desarguesian, by `Configuration.ofField.desargues`
and point-line self-duality. -/
theorem isDesarguesianProjectivePlane_ofField (K : Type*) [Field K] :
    let _ := ofField.projectivePlane K
    IsDesarguesianProjectivePlane (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) := by
  classical
  let _ := ofField.projectivePlane K
  intro _ a₁ a₂ a₃ b₁ b₂ b₃ ha hb hs₁ hs₂ hs₃
  refine ⟨fun hax ↦ ?_, fun hpersp ↦ ?_⟩
  · by_cases heq₁ : a₁ = b₁
    · exact inPerspective_of_eq_left (L := ℙ K (Fin 3 → K)) heq₁
    by_cases heq₂ : a₂ = b₂
    · obtain ⟨c, h2, h1, h3⟩ := inPerspective_of_eq_left (L := ℙ K (Fin 3 → K)) (a₃ := a₃)
        (b₃ := b₃) heq₂
      exact ⟨c, h1, h2, h3⟩
    by_cases heq₃ : a₃ = b₃
    · obtain ⟨c, h3, h2, h1⟩ := inPerspective_of_eq_left (L := ℙ K (Fin 3 → K)) (a₂ := a₂)
        (b₂ := b₂) heq₃
      exact ⟨c, h1, h2, h3⟩
    obtain ⟨m, hm₁, hm₂, hm₃⟩ := hax
    have hmem₁ : ∀ {x y : ℙ K (Fin 3 → K)} (h : x ≠ y),
        HasLines.mkLine (L := ℙ K (Fin 3 → K)) h ∈ x :=
      fun h ↦ (ofField_mem_comm _ _).mp (HasLines.mkLine_ax h).1
    have hmem₂ : ∀ {x y : ℙ K (Fin 3 → K)} (h : x ≠ y),
        HasLines.mkLine (L := ℙ K (Fin 3 → K)) h ∈ y :=
      fun h ↦ (ofField_mem_comm _ _).mp (HasLines.mkLine_ax h).2
    have hpersp_dual : InPerspective (ℙ K (Fin 3 → K)) (triangleSide₂₃ ha) (triangleSide₁₃ ha)
        (triangleSide₁₂ ha) (triangleSide₂₃ hb) (triangleSide₁₃ hb) (triangleSide₁₂ hb) :=
      ⟨m, ⟨HasPoints.mkPoint hs₁, (ofField_mem_comm _ _).mp (HasPoints.mkPoint_ax hs₁).1,
          (ofField_mem_comm _ _).mp (HasPoints.mkPoint_ax hs₁).2, (ofField_mem_comm _ _).mp hm₁⟩,
        ⟨HasPoints.mkPoint hs₂, (ofField_mem_comm _ _).mp (HasPoints.mkPoint_ax hs₂).1,
          (ofField_mem_comm _ _).mp (HasPoints.mkPoint_ax hs₂).2, (ofField_mem_comm _ _).mp hm₂⟩,
        ⟨HasPoints.mkPoint hs₃, (ofField_mem_comm _ _).mp (HasPoints.mkPoint_ax hs₃).1,
          (ofField_mem_comm _ _).mp (HasPoints.mkPoint_ax hs₃).2, (ofField_mem_comm _ _).mp hm₃⟩⟩
    obtain ⟨c, hc₃, hc₂, hc₁⟩ := ofField.desargues
      (ofField_isTriangle_sideLines ha) (ofField_isTriangle_sideLines hb) hpersp_dual
      (hmem₂ _) (hmem₂ _) (hmem₁ _) (hmem₂ _) (hmem₁ _) (hmem₁ _)
      (hmem₂ _) (hmem₂ _) (hmem₁ _) (hmem₂ _) (hmem₁ _) (hmem₁ _)
      heq₃ heq₂ heq₁ ⟨hmem₁ _, hmem₂ _⟩ ⟨hmem₁ _, hmem₂ _⟩ ⟨hmem₁ _, hmem₂ _⟩
    exact ⟨c, ⟨HasLines.mkLine heq₁, (HasLines.mkLine_ax heq₁).1, (HasLines.mkLine_ax heq₁).2,
        (ofField_mem_comm _ _).mp hc₁⟩,
      ⟨HasLines.mkLine heq₂, (HasLines.mkLine_ax heq₂).1, (HasLines.mkLine_ax heq₂).2,
        (ofField_mem_comm _ _).mp hc₂⟩,
      ⟨HasLines.mkLine heq₃, (HasLines.mkLine_ax heq₃).1, (HasLines.mkLine_ax heq₃).2,
        (ofField_mem_comm _ _).mp hc₃⟩⟩
  · exact (ofField.desargues_mkPoint ha hb hpersp hs₃ hs₂ hs₁).swap₁₃

/-- **Cyclic Desargues Conjecture**: every finite cyclic projective plane `(ZMod v, CyclicLine v D)`
is Desarguesian. -/
@[expose] def CyclicDesarguesConjecture : Prop :=
  ∀ (v : ℕ) [NeZero v] (D : Finset (ZMod v)) (hP : ProjectivePlane (ZMod v) (CyclicLine v D)),
    @IsDesarguesianProjectivePlane (ZMod v) (CyclicLine v D) _ hP
/-- Definitional equality unfolding `CyclicDesarguesConjecture`. -/
theorem cyclicDesarguesConjecture_def :
    CyclicDesarguesConjecture =
      (∀ (v : ℕ) [NeZero v] (D : Finset (ZMod v)) (hP : ProjectivePlane (ZMod v) (CyclicLine v D)),
        @IsDesarguesianProjectivePlane (ZMod v) (CyclicLine v D) _ hP) := rfl

private lemma isPerfectDifferenceSetMod_image_val {v k : ℕ} [NeZero v] {D : Finset (ZMod v)}
    (hD : D.IsDifferenceSet v k 1) :
    let B : Set ℤ := (fun x : ZMod v ↦ (x.val : ℤ)) '' (D : Set (ZMod v))
    IsPerfectDifferenceSetMod B v ∧ B.ncard = k := by
  intro B; let f : ZMod v → ℤ := fun x ↦ (x.val : ℤ)
  have hf_inj : Function.Injective f := fun x y h ↦ by
    have hc := congrArg (Int.cast : ℤ → ZMod v) h; simpa [f] using hc
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨a, b⟩ ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, hne⟩
    dsimp; push_cast; simp only [ZMod.natCast_zmod_val, sub_ne_zero]
    exact fun hxy ↦ hne (by subst hxy; rfl)
  · rintro ⟨a₁, b₁⟩ ⟨⟨x₁, hx₁, rfl⟩, ⟨y₁, hy₁, rfl⟩, hne₁⟩
      ⟨a₂, b₂⟩ ⟨⟨x₂, hx₂, rfl⟩, ⟨y₂, hy₂, rfl⟩, hne₂⟩ hsub
    dsimp at hsub; push_cast at hsub; simp only [ZMod.natCast_zmod_val] at hsub
    have hcard := hD.card_filter_sub_eq
      (sub_ne_zero_of_ne (fun h : x₁ = y₁ ↦ hne₁ (by subst h; rfl)))
    have hp := Prod.mk.inj (Finset.card_le_one.mp hcard.le (x₁, y₁)
      (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx₁, hy₁⟩, rfl⟩)
      (x₂, y₂) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx₂, hy₂⟩, hsub.symm⟩))
    rw [hp.1, hp.2]
  · intro d hd
    obtain ⟨⟨x, y⟩, hp⟩ := Finset.card_pos.mp (by rw [hD.card_filter_sub_eq hd]; decide)
    rw [Finset.mem_filter, Finset.mem_product] at hp
    refine ⟨(f x, f y), ⟨⟨x, hp.1.1, rfl⟩, ⟨y, hp.1.2, rfl⟩, fun hxy ↦ hd ?_⟩, ?_⟩
    · rw [← hp.2, hf_inj hxy, sub_self]
    · dsimp [f] at hp ⊢; push_cast; simp only [ZMod.natCast_zmod_val]; exact hp.2
  · rw [Set.ncard_image_of_injective _ hf_inj, Set.ncard_coe_finset, hD.card]

/-- Equivalence between `CyclicDesarguesConjecture` and Desarguesianness of
`hB.cyclicProjectivePlane hq hv` for all modular integer perfect difference sets `B`. -/
theorem cyclicDesarguesConjecture_iff_isPerfectDifferenceSetMod :
    CyclicDesarguesConjecture ↔
      ∀ (q v : ℕ) [NeZero v] {B : Set ℤ} (hq : 2 ≤ q) (hv : v = q ^ 2 + q + 1)
        (hB : IsPerfectDifferenceSetMod B v),
        @IsDesarguesianProjectivePlane (ZMod v) (CyclicLine v (modFinset v B)) _
          (hB.cyclicProjectivePlane hq hv) := by
  rw [cyclicDesarguesConjecture_def]
  refine ⟨fun h q v _ B hq hv hB ↦ h v (modFinset v B) (hB.cyclicProjectivePlane hq hv),
    fun h v _ D hP ↦ ?_⟩
  let _ : ProjectivePlane (ZMod v) (CyclicLine v D) := hP
  obtain ⟨hq, hv, -, hD⟩ := CyclicLine.isDifferenceSet_of_projectivePlane D
  let B : Set ℤ := (fun x : ZMod v ↦ (x.val : ℤ)) '' (D : Set (ZMod v))
  have hB : IsPerfectDifferenceSetMod B v := (isPerfectDifferenceSetMod_image_val hD).1
  have hmod : modFinset v B = D := by
    apply Finset.coe_inj.mp; rw [coe_modFinset, ← Set.image_comp]
    have hcomp : ((Int.cast : ℤ → ZMod v) ∘ fun x : ZMod v ↦ (x.val : ℤ)) = id := by ext x; simp
    rw [hcomp, Set.image_id]
  let e : Iso (ZMod v) (CyclicLine v D) (ZMod v) (CyclicLine v (modFinset v B)) :=
    ⟨Equiv.refl _, (CyclicLine.equiv v D).trans (CyclicLine.equiv v (modFinset v B)).symm,
      fun {p l} ↦ by change p - l.shift ∈ modFinset v B ↔ p - l.shift ∈ D; rw [hmod]⟩
  exact (@iso_isDesarguesianProjectivePlane_iff (ZMod v) (CyclicLine v D) (ZMod v)
    (CyclicLine v (modFinset v B)) _ _ hP (hB.cyclicProjectivePlane hq hv) e).mpr (h _ v hq hv hB)

/-! ### 4. Hall–Singer Recurrence Construction and Singer's Theorem -/

/-- **Hall–Singer recurrence construction**: over every finite field `F` of cardinality `q`
(`v = q ^ 2 + q + 1`), there exist `a₁, a₂, a₃ : F` whose `singerRecurrence` zero locus is
`v`-periodic and yields a perfect difference set modulo `v`. -/
theorem exists_singerRecurrence_isPerfectDifferenceSetMod (F : Type*) [Field F] [Fintype F] :
    ∃ a₁ a₂ a₃ : F,
      (∀ k : ℕ, FiniteField.singerRecurrence a₁ a₂ a₃
        (k + (Fintype.card F ^ 2 + Fintype.card F + 1)) = 0 ↔
          FiniteField.singerRecurrence a₁ a₂ a₃ k = 0) ∧
      IsPerfectDifferenceSetMod
        ((Nat.cast : ℕ → ℤ) '' {k : ℕ | k < Fintype.card F ^ 2 + Fintype.card F + 1 ∧
          FiniteField.singerRecurrence a₁ a₂ a₃ k = 0})
        (Fintype.card F ^ 2 + Fintype.card F + 1) := by
  classical
  set v : ℕ := Fintype.card F ^ 2 + Fintype.card F + 1
  obtain ⟨a₁, a₂, a₃, hper, hD⟩ := FiniteField.exists_singerRecurrence_isDifferenceSet F
  let D : Finset (ZMod v) :=
    (Finset.univ : Finset (ZMod v)).filter fun k ↦ FiniteField.singerRecurrence a₁ a₂ a₃ k.val = 0
  have hB : IsPerfectDifferenceSetMod ((fun x : ZMod v ↦ (x.val : ℤ)) '' (D : Set (ZMod v))) v :=
    (isPerfectDifferenceSetMod_image_val hD).1
  have hEq : ((fun x : ZMod v ↦ (x.val : ℤ)) '' (D : Set (ZMod v))) =
      ((Nat.cast : ℕ → ℤ) '' {k : ℕ | k < v ∧ FiniteField.singerRecurrence a₁ a₂ a₃ k = 0}) := by
    ext z; simp only [D, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_ofPred_eq]
    refine ⟨fun ⟨x, hx, hxz⟩ ↦ ⟨x.val, ⟨x.val_lt, hx⟩, hxz⟩, fun ⟨k, ⟨hk_lt, hk0⟩, hkz⟩ ↦ ?_⟩
    exact ⟨(k : ZMod v), by rwa [ZMod.val_natCast_of_lt hk_lt],
      by simpa [ZMod.val_natCast_of_lt hk_lt] using hkz⟩
  exact ⟨a₁, a₂, a₃, hper, hEq ▸ hB⟩

/-- **Singer's theorem**: for every prime power `q`, there exists a finite set `B : Set ℤ` of
cardinality `q + 1` representing a perfect difference set modulo `q ^ 2 + q + 1`. -/
theorem exists_isPerfectDifferenceSetMod_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ B : Set ℤ, B.Finite ∧ B.ncard = q + 1 ∧ IsPerfectDifferenceSetMod B (q ^ 2 + q + 1) := by
  obtain ⟨D, hD⟩ := Finset.exists_isDifferenceSet_planar_of_isPrimePow hq
  have : NeZero (q ^ 2 + q + 1) := ⟨by positivity⟩
  obtain ⟨hB, hcard⟩ := isPerfectDifferenceSetMod_image_val hD
  exact ⟨_, hB.finite (by positivity), hcard, hB⟩

/-! ### 5. Polarities and Baer's Polarity Propositions -/

namespace IsPerfectDifferenceSetMod
/-- The canonical map `x ↦ ⟨-x⟩` (`x ⇌ B - x`) is a polarity of
`(ZMod v, CyclicLine v (modFinset v B))`. -/
theorem isPolarity_cyclicPolarity (v : ℕ) [NeZero v] (B : Set ℤ) :
    IsPolarity (cyclicPolarity v (modFinset v B)) :=
  Configuration.isPolarity_cyclicPolarity v (modFinset v B)
/-- A residue `x : ZMod v` is an absolute point of `cyclicPolarity v (modFinset v B)` iff
`2 * x ∈ modFinset v B`. -/
theorem isAbsolutePoint_cyclicPolarity_iff {v : ℕ} [NeZero v] {B : Set ℤ} {x : ZMod v} :
    IsAbsolutePoint (cyclicPolarity v (modFinset v B)) x ↔ 2 * x ∈ modFinset v B :=
  Configuration.isAbsolutePoint_cyclicPolarity_iff
/-- For `2 ≤ q` and `v = q ^ 2 + q + 1`, `cyclicPolarity v (modFinset v B)` has `q + 1`
absolute points. -/
theorem card_absolutePoints_cyclicPolarity {q v : ℕ} [NeZero v] {B : Set ℤ}
    (hq : 2 ≤ q) (hv : v = q ^ 2 + q + 1) (hB : IsPerfectDifferenceSetMod B v) :
    Nat.card {x : ZMod v // IsAbsolutePoint (cyclicPolarity v (modFinset v B)) x} = q + 1 := by
  have hcard : #(modFinset v B) = q + 1 :=
    hB.card_modFinset_eq_ncard.trans (hB.ncard_eq_of_eq_sq_add_add_one (Nat.one_le_of_lt hq) hv)
  exact card_absolutePoints_cyclicPolarity_of_card_eq hv hcard
end IsPerfectDifferenceSetMod

section BaerPartialLinear
variable {P L : Type*} [Membership P L] [PartialLinear P L] {π : Iso P L (Dual L) (Dual P)}

/-- **Baer (`\label{absolute1}`, uniqueness)**: every absolute line contains a unique absolute
point. -/
theorem existsUnique_absolutePoint_mem_of_isAbsoluteLine
    (hπ : IsPolarity π) {l : L} (hl : IsAbsoluteLine π l) :
    ∃! p : P, p ∈ l ∧ IsAbsolutePoint π p := hπ.existsUnique_absolutePoint_mem hl
/-- **Baer (`\label{absolute1}`, cardinality)**: every absolute line contains `1` absolute
point. -/
theorem card_absolutePoints_on_line_eq_one_of_isAbsoluteLine
    (hπ : IsPolarity π) {l : L} (hl : IsAbsoluteLine π l) :
    Nat.card {p : P // p ∈ l ∧ IsAbsolutePoint π p} = 1 := hπ.card_absolutePoints_on_line_eq_one hl
end BaerPartialLinear

/-- **Baer (`\label{not_absolute}`, `[Finite P]`)**: on any non-absolute line (`[Finite P]`),
the non-absolute point count is even. -/
theorem even_card_nonAbsolutePoints_on_line
    {P L : Type*} [Membership P L] [Finite P] [ProjectivePlane P L]
    {π : Iso P L (Dual L) (Dual P)} (hπ : IsPolarity π) {l : L} (hl : ¬ IsAbsoluteLine π l) :
    Even (Nat.card {p : P // p ∈ l ∧ ¬ IsAbsolutePoint π p}) :=
  hπ.even_card_nonAbsolutePoints_on_line hl

/-- **Baer (`\label{not_absolute}`, general projective plane)**: on any non-absolute line,
`Nat.card` of non-absolute points is even. -/
theorem even_card_nonAbsolutePoints_on_line_of_projectivePlane
    {P L : Type*} [Membership P L] [ProjectivePlane P L]
    {π : Iso P L (Dual L) (Dual P)} (hπ : IsPolarity π) {l : L} (hl : ¬ IsAbsoluteLine π l) :
    Even (Nat.card {p : P // p ∈ l ∧ ¬ IsAbsolutePoint π p}) := by
  by_cases hfin : Finite {p : P // p ∈ l ∧ ¬ IsAbsolutePoint π p}
  · exact (hπ.involutive_nonAbsolutePointsInvolution hl).even_natCard_of_forall_ne
      (hπ.nonAbsolutePointsInvolution_ne_self hl)
  · have _ : Infinite {p : P // p ∈ l ∧ ¬ IsAbsolutePoint π p} := not_finite_iff_infinite.mp hfin
    rw [Nat.card_eq_zero_of_infinite]; exact Even.zero

section BaerFiniteOrder
variable {P L : Type*} [Membership P L] [Finite P] [Finite L] [ProjectivePlane P L]
  {π : Iso P L (Dual L) (Dual P)}

/-- **Baer (`\label{odd1}`, cardinality)**: in odd order, a line is absolute iff it has `1`
absolute point. -/
theorem isAbsoluteLine_iff_card_absolutePoints_eq_one (hπ : IsPolarity π)
    (hodd : Odd (ProjectivePlane.order P L)) {l : L} :
    IsAbsoluteLine π l ↔ Nat.card {p : P // p ∈ l ∧ IsAbsolutePoint π p} = 1 :=
  hπ.isAbsoluteLine_iff_card_absolutePoints_eq_one hodd
/-- **Baer (`\label{odd1}`, `∃!`)**: in odd order, a line is absolute iff there is a unique
absolute point on it. -/
theorem isAbsoluteLine_iff_existsUnique_absolutePoint_mem (hπ : IsPolarity π)
    (hodd : Odd (ProjectivePlane.order P L)) {l : L} :
    IsAbsoluteLine π l ↔ ∃! p : P, p ∈ l ∧ IsAbsolutePoint π p :=
  hπ.isAbsoluteLine_iff_existsUnique_absolutePoint_mem hodd
/-- **Baer (`\label{odd2}`, bound `≤ 2`)**: in odd order `q` with `q + 1` absolute points, every
line has `≤ 2` absolute points. -/
theorem card_absolutePoints_on_line_le_two (hπ : IsPolarity π)
    (hodd : Odd (ProjectivePlane.order P L))
    (hcard : Nat.card {p : P // IsAbsolutePoint π p} = ProjectivePlane.order P L + 1) (l : L) :
    Nat.card {p : P // p ∈ l ∧ IsAbsolutePoint π p} ≤ 2 :=
  hπ.card_absolutePoints_on_line_le_two hodd hcard l
/-- **Baer (`\label{odd2}`, non-collinearity)**: in odd order `q` with `q + 1` absolute points,
no three distinct absolute points are collinear. -/
theorem not_three_collinear_absolutePoints (hπ : IsPolarity π)
    (hodd : Odd (ProjectivePlane.order P L))
    (hcard : Nat.card {p : P // IsAbsolutePoint π p} = ProjectivePlane.order P L + 1)
    {p₁ p₂ p₃ : P} {l : L} (hp₁ : IsAbsolutePoint π p₁) (hp₂ : IsAbsolutePoint π p₂)
    (hp₃ : IsAbsolutePoint π p₃) (hp₁l : p₁ ∈ l) (hp₂l : p₂ ∈ l) (hp₃l : p₃ ∈ l)
    (hne₁₂ : p₁ ≠ p₂) (hne₁₃ : p₁ ≠ p₃) (hne₂₃ : p₂ ≠ p₃) : False :=
  hπ.not_three_collinear_absolutePoints hodd hcard hp₁ hp₂ hp₃ hp₁l hp₂l hp₃l hne₁₂ hne₁₃ hne₂₃
/-- **Baer (`\label{even1}`)**: in even order, every line carries an odd number of absolute
points. -/
theorem odd_card_absolutePoints_on_line (hπ : IsPolarity π)
    (heven : Even (ProjectivePlane.order P L)) (l : L) :
    Odd (Nat.card {p : P // p ∈ l ∧ IsAbsolutePoint π p}) :=
  hπ.odd_card_absolutePoints_on_line heven l
/-- **Baer (`\label{even2}`, existence)**: in even order `q` with `q + 1` absolute points, all
absolute points lie on a common line. -/
theorem exists_line_forall_isAbsolutePoint_imp_mem (hπ : IsPolarity π)
    (heven : Even (ProjectivePlane.order P L))
    (hcard : Nat.card {p : P // IsAbsolutePoint π p} = ProjectivePlane.order P L + 1) :
    ∃ l : L, ∀ p : P, IsAbsolutePoint π p → p ∈ l :=
  hπ.exists_line_forall_isAbsolutePoint_imp_mem heven hcard
/-- **Baer (`\label{even2}`, unique line)**: in even order `q` with `q + 1` absolute points, a
unique line consists of the absolute points. -/
theorem existsUnique_line_isAbsolutePoint_iff_mem (hπ : IsPolarity π)
    (heven : Even (ProjectivePlane.order P L))
    (hcard : Nat.card {p : P // IsAbsolutePoint π p} = ProjectivePlane.order P L + 1) :
    ∃! l : L, ∀ p : P, IsAbsolutePoint π p ↔ p ∈ l :=
  hπ.existsUnique_line_isAbsolutePoint_iff_mem heven hcard
end BaerFiniteOrder

end

end Papers.arxiv_2510_19804
