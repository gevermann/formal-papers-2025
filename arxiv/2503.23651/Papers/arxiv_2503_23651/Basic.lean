module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Lupton, Nicholas A. Scoville, P.
   Christopher Staecker, "The Face Group of a Simplicial Complex", arXiv:2503.23651,
   https://arxiv.org/abs/2503.23651v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gregory Lupton, Nicholas A. Scoville,
and P. Christopher Staecker, "The Face Group of a Simplicial Complex",
arXiv:2503.23651 (v2, 2025-05-21), https://arxiv.org/abs/2503.23651v2.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2503_23651/README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import PaperLib.AlgebraicTopology.SimplicialComplex.ContiguityRealization
public import PaperLib.AlgebraicTopology.SimplicialComplex.MoorePath
public import TauCeti.AlgebraicTopology.SimplicialComplex.Product

/-!
# Simplicial Intervals, Rectangular Products, Boundaries, and Grid Clique Complexes

This module formalizes the foundational domain complexes from Section 2 of Lupton, Scoville, and
Staecker (`arXiv:2503.23651v2`) under standard Lean axioms: simplicial intervals `I_m` and their
boundaries `∂I_m`, the categorical rectangular product `I_m × I_n`, the ordered staircase
triangulation `I_{m, n}`, the rectangular boundary subcomplex `∂(I_m × I_n)`, the canonical
simplicial inclusion `E : I_{m, n} → I_m × I_n`, the `2 × 2` unit-block and unit-triangle
constructors for simplicial maps, and the strong-grid clique-complex characterization
`\mathrm{cl}(G_{m, n}) = I_m × I_n`.

## Main declarations

- `Papers.arxiv_2503_23651.intervalAsc`, `Papers.arxiv_2503_23651.intervalBoundary`:
  the simplicial interval `I_m` as an abstract simplicial complex and its two-point boundary
  subcomplex `{0, m}`.
- `Papers.arxiv_2503_23651.rectComplex`, `Papers.arxiv_2503_23651.rectTriangulation`,
  `Papers.arxiv_2503_23651.rectBoundary`, `Papers.arxiv_2503_23651.rectBridgeMap`:
  the categorical product `I_m × I_n`, the ordered triangulation `I_{m, n}`, the boundary
  `∂(I_m × I_n) = ({0, m} × I_n) ∪ (I_m × {0, n})`, and the inclusion `E : I_{m, n} → I_m × I_n`.
- `Papers.arxiv_2503_23651.rectUnitBlock`, `Papers.arxiv_2503_23651.ofRectBlocks`,
  `Papers.arxiv_2503_23651.rectUpperTriangle`, `Papers.arxiv_2503_23651.rectLowerTriangle`,
  `Papers.arxiv_2503_23651.ofRectTriangles`:
  clamped `2 × 2` blocks generating `I_m × I_n` and upper/lower triangles generating `I_{m, n}`.
- `Papers.arxiv_2503_23651.gridCliqueGraph`,
  `Papers.arxiv_2503_23651.cliqueComplex_gridCliqueGraph_eq_rectComplex`:
  the `ℓ_∞`-grid simple graph `G_{m, n}` and `\mathrm{cl}(G_{m, n}) = I_m × I_n`.

## Source correspondence

- `\label{sec: simplicial basics}` (`main.tex`, lines 152–225):
  `intervalAsc`, `intervalBoundary`, `intervalBoundary_le_intervalComplex`, `rectComplex`,
  `card_le_four_of_mem_rectComplex`, `unitSquare_mem_rectComplex`, `rectTriangulation`,
  `rectTriangulation_le_rectComplex`, `card_le_three_of_mem_rectTriangulation`, `rectBoundary`,
  `rectBoundary_le_rectTriangulation`, `rectBoundary_le_rectComplex`,
  `card_le_two_of_mem_rectBoundary`, `mapsSubcomplex_rectBoundary_ofVertex_iff`, `rectUnitBlock`,
  `ofRectBlocks`, `rectBridgeMap`.
- `\label{rem: I_m x I_n as clique complex}`, `\label{fig: Im x In as clique}`
  (`main.tex`, lines 183–222):
  `gridCliqueGraph`, `cliqueComplex_gridCliqueGraph_eq_rectComplex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_23651

open PreAbstractSimplicialComplex AbstractSimplicialComplex

/-! ### 1. Simplicial Intervals and Interval Boundaries -/

section IntervalBoundary

/-- Every face of the simplicial interval `intervalComplex m` has cardinality at most `2`. -/
theorem card_le_two_of_mem_intervalComplex {m : ℕ} {σ : Finset (Fin (m + 1))}
    (hσ : σ ∈ intervalComplex m) : σ.card ≤ 2 := by
  obtain ⟨hne, hstep⟩ := mem_intervalComplex.mp hσ
  let a : Fin (m + 1) := σ.min' hne
  let a' : Fin (m + 1) := ⟨min (a.val + 1) m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hsub : σ ⊆ {a, a'} := fun x hx ↦ by
    have hle : a ≤ x := σ.min'_le x hx
    have hhi : (x : ℕ) ≤ (a : ℕ) + 1 := (hstep x hx a (σ.min'_mem hne)).1
    have hxm : (x : ℕ) ≤ m := Nat.lt_succ_iff.mp x.isLt
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases (show x.val = a.val ∨ x.val = min (a.val + 1) m by omega) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le a {a'}).trans (by simp))

/-- The boundary precomplex `{0, m}` of the simplicial interval `I_m` on `Fin (m + 1)`, whose
only faces are `{0}` and `{Fin.last m}`. -/
def intervalBoundary (m : ℕ) : PreAbstractSimplicialComplex (Fin (m + 1)) :=
  ofVertex 0 ⊔ ofVertex (Fin.last m)

/-- Definitional equation for `intervalBoundary`. -/
theorem intervalBoundary_def (m : ℕ) :
    intervalBoundary m = ofVertex 0 ⊔ ofVertex (Fin.last m) := by rfl

/-- Membership characterization for `intervalBoundary m`: a finite set `σ` is a face iff
`σ = {0}` or `σ = {Fin.last m}`. -/
@[simp, grind =]
theorem mem_intervalBoundary {m : ℕ} {σ : Finset (Fin (m + 1))} :
    σ ∈ intervalBoundary m ↔ σ = {0} ∨ σ = {Fin.last m} := by
  change σ ∈ (ofVertex 0).faces ∪ (ofVertex (Fin.last m)).faces ↔ _
  rw [Set.mem_union, ofVertex_faces, ofVertex_faces, Set.mem_singleton_iff, Set.mem_singleton_iff]

/-- Active vertex characterization for `intervalBoundary m`. -/
theorem mem_vertices_intervalBoundary {m : ℕ} {i : Fin (m + 1)} :
    i ∈ (intervalBoundary m).vertices ↔ i = 0 ∨ i = Fin.last m := by
  rw [mem_vertices, mem_intervalBoundary, Finset.singleton_inj, Finset.singleton_inj]

/-- The interval boundary `intervalBoundary m` is a subcomplex of `intervalComplex m`. -/
theorem intervalBoundary_le_intervalComplex (m : ℕ) :
    intervalBoundary m ≤ intervalComplex m := by
  intro σ hσ
  rcases mem_intervalBoundary.mp hσ with rfl | rfl <;>
    exact ⟨Finset.singleton_nonempty _, fun a ha b hb ↦ by
      simp only [Finset.mem_singleton] at ha hb; subst ha hb; omega⟩

/-- The simplicial interval `I_m` on `Fin (m + 1)` as an `AbstractSimplicialComplex`. -/
def intervalAsc (m : ℕ) : AbstractSimplicialComplex (Fin (m + 1)) where
  toPreAbstractSimplicialComplex := intervalComplex m
  singleton_mem i := ⟨Finset.singleton_nonempty i, fun a ha b hb ↦ by
    simp only [Finset.mem_singleton] at ha hb; subst ha hb; omega⟩

@[simp]
theorem toPreAbstractSimplicialComplex_intervalAsc (m : ℕ) :
    (intervalAsc m).toPreAbstractSimplicialComplex = intervalComplex m := by rfl

@[simp, grind =]
theorem mem_intervalAsc {m : ℕ} {σ : Finset (Fin (m + 1))} :
    σ ∈ intervalAsc m ↔
      σ.Nonempty ∧ ∀ a ∈ σ, ∀ b ∈ σ, (a : ℕ) ≤ (b : ℕ) + 1 ∧ (b : ℕ) ≤ (a : ℕ) + 1 :=
  mem_intervalComplex

/-- Every simplicial interval `intervalAsc m` has finitely many faces. -/
theorem finite_faces_intervalAsc (m : ℕ) : (intervalAsc m).faces.Finite :=
  isFinite_iff_faces_finite.mp (isFinite_intervalComplex m)

/-- Every face of `intervalAsc m` has cardinality at most `2`. -/
theorem card_le_two_of_mem_intervalAsc {m : ℕ} {σ : Finset (Fin (m + 1))}
    (hσ : σ ∈ intervalAsc m) : σ.card ≤ 2 :=
  card_le_two_of_mem_intervalComplex (mem_intervalComplex.mpr (mem_intervalAsc.mp hσ))

/-- Adjacent vertices `{i.castSucc, i.succ}` form an edge of `intervalAsc m`. -/
theorem step_mem_intervalAsc {m : ℕ} (i : Fin m) :
    ({i.castSucc, i.succ} : Finset (Fin (m + 1))) ∈ intervalAsc m :=
  mem_intervalAsc.mpr (mem_intervalComplex.mp (intervalComplex_step_mem i))

end IntervalBoundary

/-! ### 2. Categorical Rectangle, Ordered Triangulation, Unit Blocks, and Boundary -/

section Rectangles

/-- Clamped successor index `min (i + 1) m` in `Fin (m + 1)`. -/
def clampSucc (m : ℕ) (i : Fin (m + 1)) : Fin (m + 1) :=
  ⟨min (i.val + 1) m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

/-- Definitional equation for `clampSucc`. -/
theorem clampSucc_def (m : ℕ) (i : Fin (m + 1)) :
    clampSucc m i = ⟨min (i.val + 1) m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ := by rfl

@[simp]
theorem val_clampSucc (m : ℕ) (i : Fin (m + 1)) :
    (clampSucc m i : ℕ) = min (i.val + 1) m := by rfl

theorem le_clampSucc (m : ℕ) (i : Fin (m + 1)) : i ≤ clampSucc m i := by
  have him : i.val ≤ m := Nat.lt_succ_iff.mp i.isLt
  exact Fin.le_def.mpr (by simp; omega)

/-- The categorical rectangular product `I_m × I_n` on `Fin (m + 1) × Fin (n + 1)`. -/
def rectComplex (m n : ℕ) : AbstractSimplicialComplex (Fin (m + 1) × Fin (n + 1)) :=
  (intervalAsc m).categoricalProd (intervalAsc n)

/-- Definitional equation for `rectComplex`. -/
theorem rectComplex_def (m n : ℕ) :
    rectComplex m n = (intervalAsc m).categoricalProd (intervalAsc n) := by rfl

@[simp]
theorem toPreAbstractSimplicialComplex_rectComplex (m n : ℕ) :
    (rectComplex m n).toPreAbstractSimplicialComplex =
      (intervalComplex m).categoricalProd (intervalComplex n) := by
  rw [rectComplex_def, AbstractSimplicialComplex.toPreAbstractSimplicialComplex_categoricalProd,
    toPreAbstractSimplicialComplex_intervalAsc, toPreAbstractSimplicialComplex_intervalAsc]

/-- Projection-image characterization of faces of `rectComplex m n`. -/
theorem mem_rectComplex_iff_image {m n : ℕ} {σ : Finset (Fin (m + 1) × Fin (n + 1))} :
    σ ∈ rectComplex m n ↔ σ.image Prod.fst ∈ intervalAsc m ∧ σ.image Prod.snd ∈ intervalAsc n := by
  rw [rectComplex_def, AbstractSimplicialComplex.mem_categoricalProd]

/-- Pointwise coordinate characterization of faces of `rectComplex m n`. -/
@[simp, grind =]
theorem mem_rectComplex {m n : ℕ} {σ : Finset (Fin (m + 1) × Fin (n + 1))} :
    σ ∈ rectComplex m n ↔
      σ.Nonempty ∧ ∀ p ∈ σ, ∀ q ∈ σ,
        ((p.1 : ℕ) ≤ (q.1 : ℕ) + 1 ∧ (q.1 : ℕ) ≤ (p.1 : ℕ) + 1) ∧
        ((p.2 : ℕ) ≤ (q.2 : ℕ) + 1 ∧ (q.2 : ℕ) ≤ (p.2 : ℕ) + 1) := by
  rw [mem_rectComplex_iff_image, mem_intervalAsc, mem_intervalAsc, Finset.image_nonempty,
    Finset.image_nonempty]
  simp only [Finset.forall_mem_image]
  exact ⟨fun ⟨⟨hne, h₁⟩, _, h₂⟩ ↦ ⟨hne, fun p hp q hq ↦ ⟨h₁ hp hq, h₂ hp hq⟩⟩,
    fun ⟨hne, h⟩ ↦ ⟨⟨hne, fun ⦃p⦄ hp ⦃q⦄ hq ↦ (h p hp q hq).1⟩,
      hne, fun ⦃p⦄ hp ⦃q⦄ hq ↦ (h p hp q hq).2⟩⟩

/-- The categorical rectangle `rectComplex m n` has finitely many faces. -/
theorem finite_faces_rectComplex (m n : ℕ) : (rectComplex m n).faces.Finite := by
  rw [show (rectComplex m n).faces = (rectComplex m n).toPreAbstractSimplicialComplex.faces from
    rfl, toPreAbstractSimplicialComplex_rectComplex]
  exact isFinite_iff_faces_finite.mp
    ((isFinite_intervalComplex m).categoricalProd (isFinite_intervalComplex n))

/-- The clamped `2 × 2` unit block `{(i, j), (i', j), (i, j'), (i', j')}` in
`Fin (m + 1) × Fin (n + 1)`, where `i' = clampSucc m i` and `j' = clampSucc n j`. -/
def rectUnitBlock (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    Finset (Fin (m + 1) × Fin (n + 1)) :=
  {(i, j), (clampSucc m i, j), (i, clampSucc n j), (clampSucc m i, clampSucc n j)}

/-- Definitional equation for `rectUnitBlock`. -/
theorem rectUnitBlock_def (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    rectUnitBlock m n i j =
      {(i, j), (clampSucc m i, j), (i, clampSucc n j), (clampSucc m i, clampSucc n j)} := by rfl

@[simp, grind =]
theorem mem_rectUnitBlock {m n : ℕ} {i : Fin (m + 1)} {j : Fin (n + 1)}
    {p : Fin (m + 1) × Fin (n + 1)} :
    p ∈ rectUnitBlock m n i j ↔
      p = (i, j) ∨ p = (clampSucc m i, j) ∨ p = (i, clampSucc n j) ∨
        p = (clampSucc m i, clampSucc n j) := by
  rw [rectUnitBlock_def]
  simp only [Finset.mem_insert, Finset.mem_singleton]

theorem rectUnitBlock_nonempty (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    (rectUnitBlock m n i j).Nonempty := by
  rw [rectUnitBlock_def]
  exact Finset.insert_nonempty _ _

/-- Every clamped `2 × 2` block `rectUnitBlock m n i j` has cardinality at most `4`. -/
theorem card_rectUnitBlock_le_four (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    (rectUnitBlock m n i j).card ≤ 4 := by
  rw [rectUnitBlock_def]
  exact (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
    (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
      (Finset.card_insert_le _ _).trans (by simp)

/-- Every clamped `2 × 2` block `rectUnitBlock m n i j` is a face of `rectComplex m n`. -/
theorem rectUnitBlock_mem_rectComplex (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    rectUnitBlock m n i j ∈ rectComplex m n := by
  rw [mem_rectComplex]
  refine ⟨rectUnitBlock_nonempty m n i j, fun p hp q hq ↦ ?_⟩
  have him : i.val ≤ m := Nat.lt_succ_iff.mp i.isLt
  have hjn : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
  rw [mem_rectUnitBlock] at hp hq
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
    simp only [val_clampSucc] <;> omega

/-- Every face `σ ∈ rectComplex m n` is contained in `rectUnitBlock m n i j` for some `i, j`. -/
theorem exists_subset_rectUnitBlock_of_mem_rectComplex {m n : ℕ}
    {σ : Finset (Fin (m + 1) × Fin (n + 1))} (hσ : σ ∈ rectComplex m n) :
    ∃ (i : Fin (m + 1)) (j : Fin (n + 1)), σ ⊆ rectUnitBlock m n i j := by
  obtain ⟨h₁, h₂⟩ := mem_rectComplex_iff_image.mp hσ
  obtain ⟨hne₁, hstep₁⟩ := mem_intervalAsc.mp h₁
  obtain ⟨hne₂, hstep₂⟩ := mem_intervalAsc.mp h₂
  let i : Fin (m + 1) := (σ.image Prod.fst).min' hne₁
  let j : Fin (n + 1) := (σ.image Prod.snd).min' hne₂
  refine ⟨i, j, fun p hp ↦ ?_⟩
  have hp₁ : p.1 ∈ σ.image Prod.fst := Finset.mem_image_of_mem _ hp
  have hp₂ : p.2 ∈ σ.image Prod.snd := Finset.mem_image_of_mem _ hp
  have hle₁ : i ≤ p.1 := Finset.min'_le _ _ hp₁
  have hhi₁ : (p.1 : ℕ) ≤ (i : ℕ) + 1 := (hstep₁ p.1 hp₁ i (Finset.min'_mem _ _)).1
  have hle₂ : j ≤ p.2 := Finset.min'_le _ _ hp₂
  have hhi₂ : (p.2 : ℕ) ≤ (j : ℕ) + 1 := (hstep₂ p.2 hp₂ j (Finset.min'_mem _ _)).1
  have hpm : p.1.val ≤ m := Nat.lt_succ_iff.mp p.1.isLt
  have hpn : p.2.val ≤ n := Nat.lt_succ_iff.mp p.2.isLt
  have hi_cases : p.1 = i ∨ p.1 = clampSucc m i := by
    rcases (show p.1.val = i.val ∨ p.1.val = min (i.val + 1) m by omega) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  have hj_cases : p.2 = j ∨ p.2 = clampSucc n j := by
    rcases (show p.2.val = j.val ∨ p.2.val = min (j.val + 1) n by omega) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  rw [mem_rectUnitBlock]
  rcases p with ⟨p₁, p₂⟩
  rcases hi_cases with rfl | rfl <;> rcases hj_cases with rfl | rfl <;> simp

/-- Every face of `rectComplex m n` has cardinality at most `4` (dimension at most `3`). -/
theorem card_le_four_of_mem_rectComplex {m n : ℕ} {σ : Finset (Fin (m + 1) × Fin (n + 1))}
    (hσ : σ ∈ rectComplex m n) : σ.card ≤ 4 := by
  obtain ⟨i, j, hsub⟩ := exists_subset_rectUnitBlock_of_mem_rectComplex hσ
  exact (Finset.card_le_card hsub).trans (card_rectUnitBlock_le_four m n i j)

/-- For `1 ≤ m` and `1 ≤ n`, the unit square `{(0, 0), (1, 0), (0, 1), (1, 1)}` is a `3`-simplex
of `rectComplex m n`. -/
theorem unitSquare_mem_rectComplex {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ({((0 : Fin (m + 1)), (0 : Fin (n + 1))),
      (⟨1, Nat.lt_succ_of_le hm⟩, 0),
      (0, ⟨1, Nat.lt_succ_of_le hn⟩),
      (⟨1, Nat.lt_succ_of_le hm⟩, ⟨1, Nat.lt_succ_of_le hn⟩)} :
      Finset (Fin (m + 1) × Fin (n + 1))) ∈ rectComplex m n := by
  have hi : clampSucc m 0 = ⟨1, Nat.lt_succ_of_le hm⟩ := Fin.ext (Nat.min_eq_left hm)
  have hj : clampSucc n 0 = ⟨1, Nat.lt_succ_of_le hn⟩ := Fin.ext (Nat.min_eq_left hn)
  have hblk := rectUnitBlock_mem_rectComplex m n 0 0
  rwa [rectUnitBlock_def, hi, hj] at hblk

/-- Construct a simplicial map `(rectComplex m n).toPreAbstractSimplicialComplex → L` by checking
only that the image of every clamped `2 × 2` block `rectUnitBlock m n i j` is a face of `L`. -/
def ofRectBlocks {m n : ℕ} {ι : Type*} [DecidableEq ι] {L : PreAbstractSimplicialComplex ι}
    (f : Fin (m + 1) × Fin (n + 1) → ι)
    (hf : ∀ (i : Fin (m + 1)) (j : Fin (n + 1)), (rectUnitBlock m n i j).image f ∈ L) :
    SimplicialMap (rectComplex m n).toPreAbstractSimplicialComplex L where
  toFun := f
  map_face' σ hσ := by
    obtain ⟨i, j, hsub⟩ := exists_subset_rectUnitBlock_of_mem_rectComplex hσ
    have hne := ((rectComplex m n).isRelLowerSet_faces hσ).1
    exact (L.isRelLowerSet_faces (hf i j)).2 (Finset.image_subset_image hsub) (hne.image f)

@[simp]
theorem coe_ofRectBlocks {m n : ℕ} {ι : Type*} [DecidableEq ι]
    {L : PreAbstractSimplicialComplex ι} (f : Fin (m + 1) × Fin (n + 1) → ι)
    (hf : ∀ (i : Fin (m + 1)) (j : Fin (n + 1)), (rectUnitBlock m n i j).image f ∈ L) :
    ⇑(ofRectBlocks f hf) = f := by rfl

@[simp, grind =]
theorem ofRectBlocks_apply {m n : ℕ} {ι : Type*} [DecidableEq ι]
    {L : PreAbstractSimplicialComplex ι} (f : Fin (m + 1) × Fin (n + 1) → ι)
    (hf : ∀ (i : Fin (m + 1)) (j : Fin (n + 1)), (rectUnitBlock m n i j).image f ∈ L)
    (p : Fin (m + 1) × Fin (n + 1)) : ofRectBlocks f hf p = f p := by rfl

/-- The ordered (staircase) triangulation `I_{m, n}` of the rectangle on
`Fin (m + 1) × Fin (n + 1)`. -/
def rectTriangulation (m n : ℕ) : AbstractSimplicialComplex (Fin (m + 1) × Fin (n + 1)) :=
  (intervalAsc m).orderedProd (intervalAsc n)

/-- Definitional equation for `rectTriangulation`. -/
theorem rectTriangulation_def (m n : ℕ) :
    rectTriangulation m n = (intervalAsc m).orderedProd (intervalAsc n) := by rfl

@[simp]
theorem toPreAbstractSimplicialComplex_rectTriangulation (m n : ℕ) :
    (rectTriangulation m n).toPreAbstractSimplicialComplex =
      (intervalComplex m).orderedProd (intervalComplex n) := by
  rw [rectTriangulation_def, orderedProd_toPreAbstractSimplicialComplex,
    toPreAbstractSimplicialComplex_intervalAsc, toPreAbstractSimplicialComplex_intervalAsc]

/-- Projection-image and chain characterization of faces of `rectTriangulation m n`. -/
theorem mem_rectTriangulation_iff_image {m n : ℕ} {σ : Finset (Fin (m + 1) × Fin (n + 1))} :
    σ ∈ rectTriangulation m n ↔
      σ.image Prod.fst ∈ intervalAsc m ∧ σ.image Prod.snd ∈ intervalAsc n ∧
        IsChain (· ≤ ·) (σ : Set (Fin (m + 1) × Fin (n + 1))) := by
  rw [rectTriangulation_def, AbstractSimplicialComplex.mem_orderedProd_iff]

/-- Membership characterization for `rectTriangulation m n`. -/
@[simp, grind =]
theorem mem_rectTriangulation {m n : ℕ} {σ : Finset (Fin (m + 1) × Fin (n + 1))} :
    σ ∈ rectTriangulation m n ↔
      (σ.Nonempty ∧ ∀ p ∈ σ, ∀ q ∈ σ,
        ((p.1 : ℕ) ≤ (q.1 : ℕ) + 1 ∧ (q.1 : ℕ) ≤ (p.1 : ℕ) + 1) ∧
        ((p.2 : ℕ) ≤ (q.2 : ℕ) + 1 ∧ (q.2 : ℕ) ≤ (p.2 : ℕ) + 1)) ∧
      IsChain (· ≤ ·) (σ : Set (Fin (m + 1) × Fin (n + 1))) := by
  rw [mem_rectTriangulation_iff_image, ← and_assoc, ← mem_rectComplex_iff_image, mem_rectComplex]

/-- The ordered triangulation `rectTriangulation m n` is a subcomplex of `rectComplex m n`. -/
theorem rectTriangulation_le_rectComplex (m n : ℕ) :
    rectTriangulation m n ≤ rectComplex m n :=
  fun _ hσ ↦ mem_rectComplex_iff_image.mpr
    ⟨(mem_rectTriangulation_iff_image.mp hσ).1, (mem_rectTriangulation_iff_image.mp hσ).2.1⟩

/-- The ordered triangulation `rectTriangulation m n` has finitely many faces. -/
theorem finite_faces_rectTriangulation (m n : ℕ) : (rectTriangulation m n).faces.Finite :=
  (finite_faces_rectComplex m n).subset (rectTriangulation_le_rectComplex m n)

/-- Upper-left clamped triangle `{(i, j), (i, j'), (i', j')}` in `rectTriangulation m n`. -/
def rectUpperTriangle (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    Finset (Fin (m + 1) × Fin (n + 1)) :=
  {(i, j), (i, clampSucc n j), (clampSucc m i, clampSucc n j)}

/-- Definitional equation for `rectUpperTriangle`. -/
theorem rectUpperTriangle_def (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    rectUpperTriangle m n i j =
      {(i, j), (i, clampSucc n j), (clampSucc m i, clampSucc n j)} := by rfl

@[simp, grind =]
theorem mem_rectUpperTriangle {m n : ℕ} {i : Fin (m + 1)} {j : Fin (n + 1)}
    {p : Fin (m + 1) × Fin (n + 1)} :
    p ∈ rectUpperTriangle m n i j ↔
      p = (i, j) ∨ p = (i, clampSucc n j) ∨ p = (clampSucc m i, clampSucc n j) := by
  rw [rectUpperTriangle_def]
  simp only [Finset.mem_insert, Finset.mem_singleton]

/-- Lower-right clamped triangle `{(i, j), (i', j), (i', j')}` in `rectTriangulation m n`. -/
def rectLowerTriangle (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    Finset (Fin (m + 1) × Fin (n + 1)) :=
  {(i, j), (clampSucc m i, j), (clampSucc m i, clampSucc n j)}

/-- Definitional equation for `rectLowerTriangle`. -/
theorem rectLowerTriangle_def (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    rectLowerTriangle m n i j =
      {(i, j), (clampSucc m i, j), (clampSucc m i, clampSucc n j)} := by rfl

@[simp, grind =]
theorem mem_rectLowerTriangle {m n : ℕ} {i : Fin (m + 1)} {j : Fin (n + 1)}
    {p : Fin (m + 1) × Fin (n + 1)} :
    p ∈ rectLowerTriangle m n i j ↔
      p = (i, j) ∨ p = (clampSucc m i, j) ∨ p = (clampSucc m i, clampSucc n j) := by
  rw [rectLowerTriangle_def]
  simp only [Finset.mem_insert, Finset.mem_singleton]

/-- Every upper-left clamped triangle is a face of `rectTriangulation m n`. -/
theorem rectUpperTriangle_mem_rectTriangulation (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    rectUpperTriangle m n i j ∈ rectTriangulation m n := by
  have hsub : rectUpperTriangle m n i j ⊆ rectUnitBlock m n i j := fun p hp ↦ by
    rw [mem_rectUpperTriangle] at hp; rw [mem_rectUnitBlock]; tauto
  have hne : (rectUpperTriangle m n i j).Nonempty := by
    rw [rectUpperTriangle_def]; exact Finset.insert_nonempty _ _
  have hrect : rectUpperTriangle m n i j ∈ rectComplex m n :=
    ((rectComplex m n).isRelLowerSet_faces (rectUnitBlock_mem_rectComplex m n i j)).2 hsub hne
  refine mem_rectTriangulation.mpr ⟨mem_rectComplex.mp hrect, fun p hp q hq _ ↦ ?_⟩
  have hi := le_clampSucc m i
  have hj := le_clampSucc n j
  have hp' := mem_rectUpperTriangle.mp (Finset.mem_coe.mp hp)
  have hq' := mem_rectUpperTriangle.mp (Finset.mem_coe.mp hq)
  rcases hp' with rfl | rfl | rfl <;> rcases hq' with rfl | rfl | rfl
  · exact Or.inl ⟨le_rfl, le_rfl⟩
  · exact Or.inl ⟨le_rfl, hj⟩
  · exact Or.inl ⟨hi, hj⟩
  · exact Or.inr ⟨le_rfl, hj⟩
  · exact Or.inl ⟨le_rfl, le_rfl⟩
  · exact Or.inl ⟨hi, le_rfl⟩
  · exact Or.inr ⟨hi, hj⟩
  · exact Or.inr ⟨hi, le_rfl⟩
  · exact Or.inl ⟨le_rfl, le_rfl⟩

/-- Every lower-right clamped triangle is a face of `rectTriangulation m n`. -/
theorem rectLowerTriangle_mem_rectTriangulation (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    rectLowerTriangle m n i j ∈ rectTriangulation m n := by
  have hsub : rectLowerTriangle m n i j ⊆ rectUnitBlock m n i j := fun p hp ↦ by
    rw [mem_rectLowerTriangle] at hp; rw [mem_rectUnitBlock]; tauto
  have hne : (rectLowerTriangle m n i j).Nonempty := by
    rw [rectLowerTriangle_def]; exact Finset.insert_nonempty _ _
  have hrect : rectLowerTriangle m n i j ∈ rectComplex m n :=
    ((rectComplex m n).isRelLowerSet_faces (rectUnitBlock_mem_rectComplex m n i j)).2 hsub hne
  refine mem_rectTriangulation.mpr ⟨mem_rectComplex.mp hrect, fun p hp q hq _ ↦ ?_⟩
  have hi := le_clampSucc m i
  have hj := le_clampSucc n j
  have hp' := mem_rectLowerTriangle.mp (Finset.mem_coe.mp hp)
  have hq' := mem_rectLowerTriangle.mp (Finset.mem_coe.mp hq)
  rcases hp' with rfl | rfl | rfl <;> rcases hq' with rfl | rfl | rfl
  · exact Or.inl ⟨le_rfl, le_rfl⟩
  · exact Or.inl ⟨hi, le_rfl⟩
  · exact Or.inl ⟨hi, hj⟩
  · exact Or.inr ⟨hi, le_rfl⟩
  · exact Or.inl ⟨le_rfl, le_rfl⟩
  · exact Or.inl ⟨le_rfl, hj⟩
  · exact Or.inr ⟨hi, hj⟩
  · exact Or.inr ⟨le_rfl, hj⟩
  · exact Or.inl ⟨le_rfl, le_rfl⟩

/-- Every face `σ ∈ rectTriangulation m n` is contained in `rectUpperTriangle m n i j` or
`rectLowerTriangle m n i j` for some `i, j`. -/
theorem exists_subset_rectTriangle_of_mem_rectTriangulation {m n : ℕ}
    {σ : Finset (Fin (m + 1) × Fin (n + 1))} (hσ : σ ∈ rectTriangulation m n) :
    ∃ (i : Fin (m + 1)) (j : Fin (n + 1)),
      σ ⊆ rectUpperTriangle m n i j ∨ σ ⊆ rectLowerTriangle m n i j := by
  obtain ⟨hrect_cond, hchain⟩ := mem_rectTriangulation.mp hσ
  obtain ⟨i, j, hsub⟩ :=
    exists_subset_rectUnitBlock_of_mem_rectComplex (mem_rectComplex.mpr hrect_cond)
  refine ⟨i, j, ?_⟩
  by_cases hlow : (clampSucc m i, j) ∈ σ ∧ i ≠ clampSucc m i
  · right
    intro p hp
    rcases mem_rectUnitBlock.mp (hsub hp) with rfl | rfl | rfl | rfl
    · exact mem_rectLowerTriangle.mpr (Or.inl rfl)
    · exact mem_rectLowerTriangle.mpr (Or.inr (Or.inl rfl))
    · by_cases hjj : j = clampSucc n j
      · rw [← hjj]; exact mem_rectLowerTriangle.mpr (Or.inl rfl)
      · have hilt : i < clampSucc m i := lt_of_le_of_ne (le_clampSucc m i) hlow.2
        have hjlt : j < clampSucc n j := lt_of_le_of_ne (le_clampSucc n j) hjj
        have hne : (clampSucc m i, j) ≠ (i, clampSucc n j) :=
          fun h ↦ hlow.2 (congrArg Prod.fst h).symm
        rcases hchain hlow.1 hp hne with hle | hle
        · exact False.elim (not_le_of_gt hilt hle.1)
        · exact False.elim (not_le_of_gt hjlt hle.2)
    · exact mem_rectLowerTriangle.mpr (Or.inr (Or.inr rfl))
  · left
    intro p hp
    rcases mem_rectUnitBlock.mp (hsub hp) with rfl | rfl | rfl | rfl
    · exact mem_rectUpperTriangle.mpr (Or.inl rfl)
    · by_cases hii : i = clampSucc m i
      · rw [← hii]; exact mem_rectUpperTriangle.mpr (Or.inl rfl)
      · exact False.elim (hlow ⟨hp, hii⟩)
    · exact mem_rectUpperTriangle.mpr (Or.inr (Or.inl rfl))
    · exact mem_rectUpperTriangle.mpr (Or.inr (Or.inr rfl))

/-- Every face of `rectTriangulation m n` has cardinality at most `3` (dimension at most `2`). -/
theorem card_le_three_of_mem_rectTriangulation {m n : ℕ}
    {σ : Finset (Fin (m + 1) × Fin (n + 1))} (hσ : σ ∈ rectTriangulation m n) :
    σ.card ≤ 3 := by
  obtain ⟨i, j, hsub | hsub⟩ := exists_subset_rectTriangle_of_mem_rectTriangulation hσ
  · rw [rectUpperTriangle_def] at hsub
    exact (Finset.card_le_card hsub).trans <|
      (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
        (Finset.card_insert_le _ _).trans (by simp)
  · rw [rectLowerTriangle_def] at hsub
    exact (Finset.card_le_card hsub).trans <|
      (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
        (Finset.card_insert_le _ _).trans (by simp)

/-- Construct a simplicial map `(rectTriangulation m n).toPreAbstractSimplicialComplex → L` by
checking only `rectUpperTriangle` and `rectLowerTriangle` for each `(i, j)`. -/
def ofRectTriangles {m n : ℕ} {ι : Type*} [DecidableEq ι] {L : PreAbstractSimplicialComplex ι}
    (f : Fin (m + 1) × Fin (n + 1) → ι)
    (hup : ∀ (i : Fin (m + 1)) (j : Fin (n + 1)), (rectUpperTriangle m n i j).image f ∈ L)
    (hlow : ∀ (i : Fin (m + 1)) (j : Fin (n + 1)), (rectLowerTriangle m n i j).image f ∈ L) :
    SimplicialMap (rectTriangulation m n).toPreAbstractSimplicialComplex L where
  toFun := f
  map_face' σ hσ := by
    have hne := ((rectTriangulation m n).isRelLowerSet_faces hσ).1
    obtain ⟨i, j, hsub | hsub⟩ := exists_subset_rectTriangle_of_mem_rectTriangulation hσ
    · exact (L.isRelLowerSet_faces (hup i j)).2 (Finset.image_subset_image hsub) (hne.image f)
    · exact (L.isRelLowerSet_faces (hlow i j)).2 (Finset.image_subset_image hsub) (hne.image f)

@[simp]
theorem coe_ofRectTriangles {m n : ℕ} {ι : Type*} [DecidableEq ι]
    {L : PreAbstractSimplicialComplex ι} (f : Fin (m + 1) × Fin (n + 1) → ι)
    (hup : ∀ (i : Fin (m + 1)) (j : Fin (n + 1)), (rectUpperTriangle m n i j).image f ∈ L)
    (hlow : ∀ (i : Fin (m + 1)) (j : Fin (n + 1)), (rectLowerTriangle m n i j).image f ∈ L) :
    ⇑(ofRectTriangles f hup hlow) = f := by rfl

@[simp, grind =]
theorem ofRectTriangles_apply {m n : ℕ} {ι : Type*} [DecidableEq ι]
    {L : PreAbstractSimplicialComplex ι} (f : Fin (m + 1) × Fin (n + 1) → ι)
    (hup : ∀ (i : Fin (m + 1)) (j : Fin (n + 1)), (rectUpperTriangle m n i j).image f ∈ L)
    (hlow : ∀ (i : Fin (m + 1)) (j : Fin (n + 1)), (rectLowerTriangle m n i j).image f ∈ L)
    (p : Fin (m + 1) × Fin (n + 1)) : ofRectTriangles f hup hlow p = f p := by rfl

/-- The boundary precomplex `∂(I_m × I_n) = ({0, m} × I_n) ∪ (I_m × {0, n})` on
`Fin (m + 1) × Fin (n + 1)`. -/
def rectBoundary (m n : ℕ) : PreAbstractSimplicialComplex (Fin (m + 1) × Fin (n + 1)) :=
  (intervalBoundary m).categoricalProd (intervalComplex n) ⊔
    (intervalComplex m).categoricalProd (intervalBoundary n)

/-- Definitional equation for `rectBoundary`. -/
theorem rectBoundary_def (m n : ℕ) :
    rectBoundary m n =
      (intervalBoundary m).categoricalProd (intervalComplex n) ⊔
        (intervalComplex m).categoricalProd (intervalBoundary n) := by rfl

/-- Decomposition of membership in `rectBoundary m n` into the vertical and horizontal sides. -/
theorem mem_rectBoundary_iff_sup {m n : ℕ} {σ : Finset (Fin (m + 1) × Fin (n + 1))} :
    σ ∈ rectBoundary m n ↔
      σ ∈ (intervalBoundary m).categoricalProd (intervalComplex n) ∨
        σ ∈ (intervalComplex m).categoricalProd (intervalBoundary n) := by
  rw [rectBoundary_def]
  exact Iff.rfl

private lemma image_eq_singleton_iff {α β : Type*} [DecidableEq β] {σ : Finset α} {f : α → β}
    {b : β} : σ.image f = {b} ↔ σ.Nonempty ∧ ∀ x ∈ σ, f x = b := by
  refine ⟨fun h ↦ ?_, fun ⟨hne, h⟩ ↦ ?_⟩
  · have hne : (σ.image f).Nonempty := h ▸ Finset.singleton_nonempty b
    exact ⟨Finset.image_nonempty.mp hne, fun x hx ↦
      Finset.mem_singleton.mp (h ▸ Finset.mem_image_of_mem f hx)⟩
  · refine Finset.ext fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_singleton.mpr (h x hx)
    · obtain ⟨x, hx⟩ := hne
      rw [Finset.mem_singleton.mp hy, ← h x hx]
      exact Finset.mem_image_of_mem f hx

/-- Pointwise membership characterization for `rectBoundary m n`. -/
@[simp, grind =]
theorem mem_rectBoundary {m n : ℕ} {σ : Finset (Fin (m + 1) × Fin (n + 1))} :
    σ ∈ rectBoundary m n ↔
      σ.Nonempty ∧
        ((((∀ p ∈ σ, p.1 = 0) ∨ (∀ p ∈ σ, p.1 = Fin.last m)) ∧
          ∀ p ∈ σ, ∀ q ∈ σ, (p.2 : ℕ) ≤ (q.2 : ℕ) + 1 ∧ (q.2 : ℕ) ≤ (p.2 : ℕ) + 1) ∨
        ((∀ p ∈ σ, ∀ q ∈ σ, (p.1 : ℕ) ≤ (q.1 : ℕ) + 1 ∧ (q.1 : ℕ) ≤ (p.1 : ℕ) + 1) ∧
          ((∀ p ∈ σ, p.2 = 0) ∨ (∀ p ∈ σ, p.2 = Fin.last n)))) := by
  rw [mem_rectBoundary_iff_sup, PreAbstractSimplicialComplex.mem_categoricalProd,
    PreAbstractSimplicialComplex.mem_categoricalProd, mem_intervalBoundary,
    mem_intervalBoundary, mem_intervalComplex, mem_intervalComplex, Finset.image_nonempty,
    Finset.image_nonempty, image_eq_singleton_iff, image_eq_singleton_iff,
    image_eq_singleton_iff, image_eq_singleton_iff]
  simp only [Finset.forall_mem_image]
  tauto

/-- Active vertex characterization for `rectBoundary m n`: a grid point `p` lies on the boundary iff
`p.1 ∈ {0, m}` or `p.2 ∈ {0, n}`. -/
@[grind =]
theorem mem_vertices_rectBoundary {m n : ℕ} {p : Fin (m + 1) × Fin (n + 1)} :
    p ∈ (rectBoundary m n).vertices ↔
      (p.1 = 0 ∨ p.1 = Fin.last m) ∨ (p.2 = 0 ∨ p.2 = Fin.last n) := by
  rw [mem_vertices, mem_rectBoundary]
  simp

/-- The boundary `rectBoundary m n` is a subcomplex of `rectTriangulation m n`. -/
theorem rectBoundary_le_rectTriangulation (m n : ℕ) :
    rectBoundary m n ≤ (rectTriangulation m n).toPreAbstractSimplicialComplex := by
  intro σ hσ
  change σ ∈ rectTriangulation m n
  rw [mem_rectTriangulation_iff_image]
  rcases mem_rectBoundary_iff_sup.mp hσ with ⟨hb, hi⟩ | ⟨hi, hb⟩
  · refine ⟨mem_intervalAsc.mpr (mem_intervalComplex.mp (intervalBoundary_le_intervalComplex m hb)),
      mem_intervalAsc.mpr (mem_intervalComplex.mp hi), fun p hp q hq _ ↦ ?_⟩
    rcases mem_intervalBoundary.mp hb with h | h <;>
    · have hp1 := (image_eq_singleton_iff.mp h).2 p hp
      have hq1 := (image_eq_singleton_iff.mp h).2 q hq
      exact (le_total p.2 q.2).imp (fun h2 ↦ ⟨(hp1.trans hq1.symm).le, h2⟩)
        (fun h2 ↦ ⟨(hq1.trans hp1.symm).le, h2⟩)
  · refine ⟨mem_intervalAsc.mpr (mem_intervalComplex.mp hi),
      mem_intervalAsc.mpr (mem_intervalComplex.mp (intervalBoundary_le_intervalComplex n hb)),
      fun p hp q hq _ ↦ ?_⟩
    rcases mem_intervalBoundary.mp hb with h | h <;>
    · have hp2 := (image_eq_singleton_iff.mp h).2 p hp
      have hq2 := (image_eq_singleton_iff.mp h).2 q hq
      exact (le_total p.1 q.1).imp (fun h1 ↦ ⟨h1, (hp2.trans hq2.symm).le⟩)
        (fun h1 ↦ ⟨h1, (hq2.trans hp2.symm).le⟩)

/-- The boundary `rectBoundary m n` is a subcomplex of `rectComplex m n`. -/
theorem rectBoundary_le_rectComplex (m n : ℕ) :
    rectBoundary m n ≤ (rectComplex m n).toPreAbstractSimplicialComplex :=
  (rectBoundary_le_rectTriangulation m n).trans (rectTriangulation_le_rectComplex m n)

/-- Every face of `rectBoundary m n` has cardinality at most `2` (dimension at most `1`). -/
theorem card_le_two_of_mem_rectBoundary {m n : ℕ}
    {σ : Finset (Fin (m + 1) × Fin (n + 1))} (hσ : σ ∈ rectBoundary m n) :
    σ.card ≤ 2 := by
  rcases mem_rectBoundary_iff_sup.mp hσ with ⟨hb, hi⟩ | ⟨hi, hb⟩
  · have hinj : Set.InjOn Prod.snd (σ : Set (Fin (m + 1) × Fin (n + 1))) := by
      rcases mem_intervalBoundary.mp hb with h | h <;>
        intro p hp q hq heq <;>
        exact Prod.ext (((image_eq_singleton_iff.mp h).2 p hp).trans
          ((image_eq_singleton_iff.mp h).2 q hq).symm) heq
    rw [← Finset.card_image_of_injOn hinj]
    exact card_le_two_of_mem_intervalComplex hi
  · have hinj : Set.InjOn Prod.fst (σ : Set (Fin (m + 1) × Fin (n + 1))) := by
      rcases mem_intervalBoundary.mp hb with h | h <;>
        intro p hp q hq heq <;>
        exact Prod.ext heq (((image_eq_singleton_iff.mp h).2 p hp).trans
          ((image_eq_singleton_iff.mp h).2 q hq).symm)
    rw [← Finset.card_image_of_injOn hinj]
    exact card_le_two_of_mem_intervalComplex hi

/-- When `m = 0`, every vertex of `Fin 1 × Fin (n + 1)` lies in `(rectBoundary 0 n).vertices`. -/
@[simp]
theorem vertices_rectBoundary_eq_univ_of_zero_left (n : ℕ) :
    (rectBoundary 0 n).vertices = Set.univ := by
  ext ⟨i, j⟩
  rw [mem_vertices_rectBoundary]
  exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inl (Or.inl (Fin.eq_zero i))⟩

/-- When `n = 0`, every vertex of `Fin (m + 1) × Fin 1` lies in `(rectBoundary m 0).vertices`. -/
@[simp]
theorem vertices_rectBoundary_eq_univ_of_zero_right (m : ℕ) :
    (rectBoundary m 0).vertices = Set.univ := by
  ext ⟨i, j⟩
  rw [mem_vertices_rectBoundary]
  exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inr (Or.inl (Fin.eq_zero j))⟩

/-- A simplicial map `f : K → L` maps `rectBoundary m n` into `ofVertex x₀` if and only if every
boundary vertex `p ∈ (rectBoundary m n).vertices` satisfies `f p = x₀`. -/
theorem mapsSubcomplex_rectBoundary_ofVertex_iff {m n : ℕ} {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex (Fin (m + 1) × Fin (n + 1))}
    {L : PreAbstractSimplicialComplex ι} {x₀ : ι} {f : SimplicialMap K L} :
    f.MapsSubcomplex (rectBoundary m n) (ofVertex x₀) ↔
      ∀ p ∈ (rectBoundary m n).vertices, f p = x₀ := by
  rw [SimplicialMap.mapsSubcomplex_iff]
  refine ⟨fun h p hp ↦ ?_, fun h σ hσ ↦ ?_⟩
  · have him := mem_ofVertex_iff.mp (h (mem_vertices.mp hp))
    rw [Finset.image_singleton, Finset.singleton_inj] at him
    exact him
  · rw [mem_ofVertex_iff, image_eq_singleton_iff]
    exact ⟨((rectBoundary m n).isRelLowerSet_faces hσ).1,
      fun p hp ↦ h p (mem_vertices_of_mem hσ hp)⟩

/-- The canonical simplicial inclusion `E : I_{m, n} → I_m × I_n` induced by the identity map on
`Fin (m + 1) × Fin (n + 1)`. -/
def rectBridgeMap (m n : ℕ) :
    SimplicialMap (rectTriangulation m n).toPreAbstractSimplicialComplex
      (rectComplex m n).toPreAbstractSimplicialComplex :=
  SimplicialMap.inclusion (rectTriangulation_le_rectComplex m n)

/-- Definitional equation for `rectBridgeMap`. -/
theorem rectBridgeMap_def (m n : ℕ) :
    rectBridgeMap m n = SimplicialMap.inclusion (rectTriangulation_le_rectComplex m n) := by rfl

@[simp]
theorem coe_rectBridgeMap (m n : ℕ) : ⇑(rectBridgeMap m n) = _root_.id := by
  rw [rectBridgeMap_def, SimplicialMap.coe_inclusion]

@[simp, grind =]
theorem rectBridgeMap_apply (m n : ℕ) (p : Fin (m + 1) × Fin (n + 1)) :
    rectBridgeMap m n p = p := by
  rw [rectBridgeMap_def, SimplicialMap.inclusion_apply]

/-- `rectBridgeMap m n` preserves `rectBoundary m n`. -/
theorem mapsSubcomplex_rectBoundary_rectBridgeMap (m n : ℕ) :
    (rectBridgeMap m n).MapsSubcomplex (rectBoundary m n) (rectBoundary m n) :=
  SimplicialMap.mapsSubcomplex_iff.mpr fun _ hσ ↦ by simpa [coe_rectBridgeMap] using hσ

end Rectangles

/-! ### 3. Grid Clique Complex Characterization -/

section GridCliqueGraph

/-- The strong-grid simple graph `G_{m, n}` on `Fin (m + 1) × Fin (n + 1)` in which distinct
vertices `u, v` are adjacent iff `max |(u.1 : ℤ) - (v.1 : ℤ)| |(u.2 : ℤ) - (v.2 : ℤ)| ≤ 1`. -/
def gridCliqueGraph (m n : ℕ) : SimpleGraph (Fin (m + 1) × Fin (n + 1)) where
  Adj u v := u ≠ v ∧ max |(u.1 : ℤ) - (v.1 : ℤ)| |(u.2 : ℤ) - (v.2 : ℤ)| ≤ 1
  symm := ⟨fun u v ⟨hne, hmax⟩ ↦
    ⟨hne.symm, by rw [abs_sub_comm (v.1 : ℤ), abs_sub_comm (v.2 : ℤ)]; exact hmax⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem gridCliqueGraph_adj {m n : ℕ} {u v : Fin (m + 1) × Fin (n + 1)} :
    (gridCliqueGraph m n).Adj u v ↔
      u ≠ v ∧ max |(u.1 : ℤ) - (v.1 : ℤ)| |(u.2 : ℤ) - (v.2 : ℤ)| ≤ 1 := by rfl

/-- The Whitney clique complex of `gridCliqueGraph m n` equals the categorical rectangle
`rectComplex m n`. -/
theorem cliqueComplex_gridCliqueGraph_eq_rectComplex (m n : ℕ) :
    (gridCliqueGraph m n).cliqueComplex = rectComplex m n := by
  refine SetLike.ext fun σ ↦ ?_
  rw [SimpleGraph.mem_cliqueComplex_iff, mem_rectComplex]
  refine and_congr_right fun _ ↦ ⟨fun hcl p hp q hq ↦ ?_, fun hrect p hp q hq hne ↦ ?_⟩
  · rcases eq_or_ne p q with rfl | hne
    · omega
    · have hmax := (hcl hp hq hne).2
      rw [max_le_iff, abs_le, abs_le] at hmax
      omega
  · have h := hrect p hp q hq
    rw [gridCliqueGraph_adj]
    refine ⟨hne, max_le_iff.mpr ⟨abs_le.mpr ?_, abs_le.mpr ?_⟩⟩ <;> omega

end GridCliqueGraph

end Papers.arxiv_2503_23651
