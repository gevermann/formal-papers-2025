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

public import Papers.arxiv_2503_23651.Basic

/-!
# Face Spheres and Triangulated Spheres

This module formalizes bundled based simplicial maps out of `I_m × I_n` and `I_{m, n}` from
Sections 2, 6, and 7 of Lupton, Scoville, and Staecker (`arXiv:2503.23651v2`) under standard Lean
axioms: face spheres `(I_m × I_n, ∂(I_m × I_n)) → (X, x₀)`, triangulated spheres
`(I_{m, n}, ∂I_{m, n}) → (X, x₀)`, constant spheres, degenerate `m = 0` or `n = 0` collapse,
postcomposition by based simplicial maps, dimension casts, and pullback `E^*(g) = g ∘ E` along
`rectBridgeMap`.

## Main declarations

- `Papers.arxiv_2503_23651.FaceSphere`:
  bundled face spheres `(I_m × I_n, ∂(I_m × I_n)) → (X, x₀)`.
- `Papers.arxiv_2503_23651.TriangulatedSphere`:
  bundled based simplicial maps `(I_{m, n}, ∂I_{m, n}) → (X, x₀)`.
- `Papers.arxiv_2503_23651.FaceSphere.toTriangulatedSphere`:
  precomposition `E^*(g) = g ∘ E` along `E : I_{m, n} → I_m × I_n`.

## Source correspondence

- `\label{sec: simplicial basics}` (`main.tex`, lines 159–225):
  `FaceSphere`, `FaceSphere.ofBlocks`, `FaceSphere.const`, `FaceSphere.comp`.
- `\label{sec: simp approx}`, `\label{sec: Imn vs. ImxIn}`
  (`main.tex`, lines 1121–1125, 1259–1267, 1620–1632):
  `TriangulatedSphere`, `FaceSphere.toTriangulatedSphere`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_23651

open PreAbstractSimplicialComplex AbstractSimplicialComplex

/-! ### 1. Face Spheres `(I_m × I_n, ∂(I_m × I_n)) → (X, x₀)` -/

/-- A **face sphere** `(I_m × I_n, ∂(I_m × I_n)) → (X, x₀)` in a based abstract simplicial complex
`(X, x₀)`: a simplicial map `rectComplex m n → X` sending every boundary vertex in
`rectBoundary m n` to `x₀`. -/
structure FaceSphere {ι : Type*} [DecidableEq ι] (X : AbstractSimplicialComplex ι) (x₀ : ι)
    (m n : ℕ) where
  /-- The underlying simplicial map `(I_m × I_n) → X`. -/
  toSimplicialMap :
    SimplicialMap (rectComplex m n).toPreAbstractSimplicialComplex X.toPreAbstractSimplicialComplex
  /-- Every vertex of `∂(I_m × I_n)` maps to the basepoint `x₀`. -/
  map_boundary :
    ∀ ⦃p : Fin (m + 1) × Fin (n + 1)⦄, p ∈ (rectBoundary m n).vertices → toSimplicialMap p = x₀

namespace FaceSphere

variable {ι κ μ : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
variable {X : AbstractSimplicialComplex ι} {x₀ : ι}
variable {Y : AbstractSimplicialComplex κ} {y₀ : κ}
variable {Z : AbstractSimplicialComplex μ} {z₀ : μ}
variable {m n : ℕ}

/-- View a face sphere as a vertex function `Fin (m + 1) × Fin (n + 1) → ι`. -/
instance instFunLike : FunLike (FaceSphere X x₀ m n) (Fin (m + 1) × Fin (n + 1)) ι where
  coe f := ⇑f.toSimplicialMap
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

@[ext]
theorem ext {f g : FaceSphere X x₀ m n} (h : ∀ p, f p = g p) : f = g :=
  DFunLike.ext f g h

@[simp]
theorem coe_toSimplicialMap (f : FaceSphere X x₀ m n) : ⇑f.toSimplicialMap = ⇑f := by rfl

@[simp, grind =]
theorem toSimplicialMap_apply (f : FaceSphere X x₀ m n) (p : Fin (m + 1) × Fin (n + 1)) :
    f.toSimplicialMap p = f p := by rfl

@[simp]
theorem coe_mk
    (f : SimplicialMap
      (rectComplex m n).toPreAbstractSimplicialComplex X.toPreAbstractSimplicialComplex)
    (hb : ∀ ⦃p : Fin (m + 1) × Fin (n + 1)⦄, p ∈ (rectBoundary m n).vertices → f p = x₀) :
    ⇑(FaceSphere.mk f hb : FaceSphere X x₀ m n) = ⇑f := by rfl

/-- Every face sphere sends faces of `rectComplex m n` to faces of `X`. -/
theorem map_face (f : FaceSphere X x₀ m n) {σ : Finset (Fin (m + 1) × Fin (n + 1))}
    (hσ : σ ∈ rectComplex m n) : σ.image f ∈ X := f.toSimplicialMap.map_face hσ

@[simp, grind =]
theorem apply_zero_left (f : FaceSphere X x₀ m n) (j : Fin (n + 1)) : f (0, j) = x₀ :=
  f.map_boundary (mem_vertices_rectBoundary.mpr (Or.inl (Or.inl rfl)))

@[simp, grind =]
theorem apply_last_left (f : FaceSphere X x₀ m n) (j : Fin (n + 1)) : f (Fin.last m, j) = x₀ :=
  f.map_boundary (mem_vertices_rectBoundary.mpr (Or.inl (Or.inr rfl)))

@[simp, grind =]
theorem apply_zero_right (f : FaceSphere X x₀ m n) (i : Fin (m + 1)) : f (i, 0) = x₀ :=
  f.map_boundary (mem_vertices_rectBoundary.mpr (Or.inr (Or.inl rfl)))

@[simp, grind =]
theorem apply_last_right (f : FaceSphere X x₀ m n) (i : Fin (m + 1)) : f (i, Fin.last n) = x₀ :=
  f.map_boundary (mem_vertices_rectBoundary.mpr (Or.inr (Or.inr rfl)))

/-- The underlying simplicial map of a face sphere sends `rectBoundary m n` into `ofVertex x₀`. -/
theorem mapsSubcomplex_rectBoundary (f : FaceSphere X x₀ m n) :
    f.toSimplicialMap.MapsSubcomplex (rectBoundary m n) (ofVertex x₀) :=
  mapsSubcomplex_rectBoundary_ofVertex_iff.mpr fun _ hp ↦ f.map_boundary hp

/-- Build a face sphere from a simplicial map satisfying `MapsSubcomplex` on `rectBoundary m n`. -/
def ofMapsSubcomplex
    (f : SimplicialMap
      (rectComplex m n).toPreAbstractSimplicialComplex X.toPreAbstractSimplicialComplex)
    (hf : f.MapsSubcomplex (rectBoundary m n) (ofVertex x₀)) :
    FaceSphere X x₀ m n where
  toSimplicialMap := f
  map_boundary := mapsSubcomplex_rectBoundary_ofVertex_iff.mp hf

@[simp]
theorem toSimplicialMap_ofMapsSubcomplex
    (f : SimplicialMap
      (rectComplex m n).toPreAbstractSimplicialComplex X.toPreAbstractSimplicialComplex)
    (hf : f.MapsSubcomplex (rectBoundary m n) (ofVertex x₀)) :
    (ofMapsSubcomplex f hf).toSimplicialMap = f := by rfl

@[simp, grind =]
theorem ofMapsSubcomplex_apply
    (f : SimplicialMap
      (rectComplex m n).toPreAbstractSimplicialComplex X.toPreAbstractSimplicialComplex)
    (hf : f.MapsSubcomplex (rectBoundary m n) (ofVertex x₀))
    (p : Fin (m + 1) × Fin (n + 1)) : ofMapsSubcomplex f hf p = f p := by rfl

/-- Construct a face sphere directly from a vertex array `f : Fin (m + 1) × Fin (n + 1) → ι` by
checking each `2 × 2` block `rectUnitBlock m n i j` and the boundary condition. -/
def ofBlocks (f : Fin (m + 1) × Fin (n + 1) → ι)
    (hf : ∀ (i : Fin (m + 1)) (j : Fin (n + 1)), (rectUnitBlock m n i j).image f ∈ X)
    (hb : ∀ ⦃p : Fin (m + 1) × Fin (n + 1)⦄, p ∈ (rectBoundary m n).vertices → f p = x₀) :
    FaceSphere X x₀ m n where
  toSimplicialMap := ofRectBlocks f hf
  map_boundary _ hp := (ofRectBlocks_apply f hf _).trans (hb hp)

@[simp]
theorem toSimplicialMap_ofBlocks (f : Fin (m + 1) × Fin (n + 1) → ι)
    (hf : ∀ (i : Fin (m + 1)) (j : Fin (n + 1)), (rectUnitBlock m n i j).image f ∈ X)
    (hb : ∀ ⦃p : Fin (m + 1) × Fin (n + 1)⦄, p ∈ (rectBoundary m n).vertices → f p = x₀) :
    (ofBlocks f hf hb).toSimplicialMap = ofRectBlocks f hf := by rfl

@[simp]
theorem coe_ofBlocks (f : Fin (m + 1) × Fin (n + 1) → ι)
    (hf : ∀ (i : Fin (m + 1)) (j : Fin (n + 1)), (rectUnitBlock m n i j).image f ∈ X)
    (hb : ∀ ⦃p : Fin (m + 1) × Fin (n + 1)⦄, p ∈ (rectBoundary m n).vertices → f p = x₀) :
    ⇑(ofBlocks f hf hb) = f := by
  change ⇑(ofRectBlocks f hf) = f
  exact coe_ofRectBlocks f hf

@[simp, grind =]
theorem ofBlocks_apply (f : Fin (m + 1) × Fin (n + 1) → ι)
    (hf : ∀ (i : Fin (m + 1)) (j : Fin (n + 1)), (rectUnitBlock m n i j).image f ∈ X)
    (hb : ∀ ⦃p : Fin (m + 1) × Fin (n + 1)⦄, p ∈ (rectBoundary m n).vertices → f p = x₀)
    (p : Fin (m + 1) × Fin (n + 1)) : ofBlocks f hf hb p = f p :=
  ofRectBlocks_apply f hf p

/-- The constant face sphere sending every vertex of `I_m × I_n` to `x₀`. -/
def const (X : AbstractSimplicialComplex ι) (x₀ : ι) (m n : ℕ) : FaceSphere X x₀ m n where
  toSimplicialMap := SimplicialMap.const
    (rectComplex m n).toPreAbstractSimplicialComplex X.toPreAbstractSimplicialComplex x₀
    (X.singleton_mem x₀)
  map_boundary _ _ := SimplicialMap.const_apply _ _ _ _ _

@[simp]
theorem toSimplicialMap_const (X : AbstractSimplicialComplex ι) (x₀ : ι) (m n : ℕ) :
    (const X x₀ m n).toSimplicialMap =
      SimplicialMap.const
        (rectComplex m n).toPreAbstractSimplicialComplex X.toPreAbstractSimplicialComplex x₀
        (X.singleton_mem x₀) := by rfl

@[simp]
theorem coe_const (X : AbstractSimplicialComplex ι) (x₀ : ι) (m n : ℕ) :
    ⇑(const X x₀ m n) = fun _ ↦ x₀ :=
  SimplicialMap.coe_const _ _ _ (X.singleton_mem x₀)

@[simp, grind =]
theorem const_apply (X : AbstractSimplicialComplex ι) (x₀ : ι) (m n : ℕ)
    (p : Fin (m + 1) × Fin (n + 1)) : const X x₀ m n p = x₀ :=
  SimplicialMap.const_apply _ _ _ (X.singleton_mem x₀) p

/-- Every face sphere on `I_0 × I_n` equals `const X x₀ 0 n`. -/
theorem eq_const_of_zero_left (f : FaceSphere X x₀ 0 n) : f = const X x₀ 0 n := by
  ext p
  rw [const_apply]
  exact f.map_boundary (by rw [vertices_rectBoundary_eq_univ_of_zero_left]; trivial)

/-- Every face sphere on `I_m × I_0` equals `const X x₀ m 0`. -/
theorem eq_const_of_zero_right (f : FaceSphere X x₀ m 0) : f = const X x₀ m 0 := by
  ext p
  rw [const_apply]
  exact f.map_boundary (by rw [vertices_rectBoundary_eq_univ_of_zero_right]; trivial)

/-- Postcomposition of a face sphere `f : FaceSphere X x₀ m n` with a based simplicial map
`φ : (X, x₀) → (Y, y₀)`. -/
def comp (f : FaceSphere X x₀ m n)
    (φ : SimplicialMap X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex)
    (hφ : φ x₀ = y₀) : FaceSphere Y y₀ m n where
  toSimplicialMap := φ.comp f.toSimplicialMap
  map_boundary _ hp := by rw [SimplicialMap.comp_apply, f.map_boundary hp, hφ]

@[simp]
theorem toSimplicialMap_comp (f : FaceSphere X x₀ m n)
    (φ : SimplicialMap X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex)
    (hφ : φ x₀ = y₀) : (f.comp φ hφ).toSimplicialMap = φ.comp f.toSimplicialMap := by rfl

@[simp, grind =]
theorem comp_apply (f : FaceSphere X x₀ m n)
    (φ : SimplicialMap X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex)
    (hφ : φ x₀ = y₀) (p : Fin (m + 1) × Fin (n + 1)) : f.comp φ hφ p = φ (f p) :=
  SimplicialMap.comp_apply φ f.toSimplicialMap p

@[simp]
theorem comp_id (f : FaceSphere X x₀ m n)
    (h : SimplicialMap.id X.toPreAbstractSimplicialComplex x₀ = x₀ :=
      SimplicialMap.id_apply x₀) :
    f.comp (SimplicialMap.id X.toPreAbstractSimplicialComplex) h = f := by
  ext p; simp

/-- Postcomposition of face spheres is associative. -/
theorem comp_comp (f : FaceSphere X x₀ m n)
    (φ : SimplicialMap X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex)
    (hφ : φ x₀ = y₀)
    (ψ : SimplicialMap Y.toPreAbstractSimplicialComplex Z.toPreAbstractSimplicialComplex)
    (hψ : ψ y₀ = z₀) :
    (f.comp φ hφ).comp ψ hψ =
      f.comp (ψ.comp φ)
        ((SimplicialMap.comp_apply ψ φ x₀).trans ((congrArg ψ hφ).trans hψ)) := by
  ext p; simp

/-- Cast the domain dimensions of a face sphere along `m = m'` and `n = n'`. -/
def cast {m' n' : ℕ} (hm : m = m') (hn : n = n') (f : FaceSphere X x₀ m n) :
    FaceSphere X x₀ m' n' :=
  hm ▸ hn ▸ f

@[simp, grind =]
theorem cast_apply {m' n' : ℕ} (hm : m = m') (hn : n = n') (f : FaceSphere X x₀ m n)
    (p : Fin (m' + 1) × Fin (n' + 1)) :
    f.cast hm hn p = f (Fin.cast (congrArg (· + 1) hm.symm) p.1,
      Fin.cast (congrArg (· + 1) hn.symm) p.2) := by
  subst hm; subst hn; rfl

@[simp]
theorem cast_rfl (f : FaceSphere X x₀ m n) : f.cast rfl rfl = f := by rfl

end FaceSphere

/-! ### 2. Triangulated Spheres `(I_{m, n}, ∂I_{m, n}) → (X, x₀)` and Bridge Pullback -/

/-- A based simplicial map `(I_{m, n}, ∂I_{m, n}) → (X, x₀)` out of the ordered staircase
triangulation `rectTriangulation m n` sending every boundary vertex in `rectBoundary m n` to
`x₀`. -/
structure TriangulatedSphere {ι : Type*} [DecidableEq ι] (X : AbstractSimplicialComplex ι)
    (x₀ : ι) (m n : ℕ) where
  /-- The underlying simplicial map `I_{m, n} → X`. -/
  toSimplicialMap :
    SimplicialMap
      (rectTriangulation m n).toPreAbstractSimplicialComplex X.toPreAbstractSimplicialComplex
  /-- Every vertex of `∂I_{m, n}` maps to `x₀`. -/
  map_boundary :
    ∀ ⦃p : Fin (m + 1) × Fin (n + 1)⦄, p ∈ (rectBoundary m n).vertices → toSimplicialMap p = x₀

namespace TriangulatedSphere

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
variable {X : AbstractSimplicialComplex ι} {x₀ : ι}
variable {Y : AbstractSimplicialComplex κ} {y₀ : κ}
variable {m n : ℕ}

/-- View a triangulated sphere as a vertex function `Fin (m + 1) × Fin (n + 1) → ι`. -/
instance instFunLike : FunLike (TriangulatedSphere X x₀ m n) (Fin (m + 1) × Fin (n + 1)) ι where
  coe f := ⇑f.toSimplicialMap
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

@[ext]
theorem ext {f g : TriangulatedSphere X x₀ m n} (h : ∀ p, f p = g p) : f = g :=
  DFunLike.ext f g h

@[simp]
theorem coe_toSimplicialMap (f : TriangulatedSphere X x₀ m n) : ⇑f.toSimplicialMap = ⇑f := by rfl

@[simp, grind =]
theorem toSimplicialMap_apply (f : TriangulatedSphere X x₀ m n) (p : Fin (m + 1) × Fin (n + 1)) :
    f.toSimplicialMap p = f p := by rfl

@[simp]
theorem coe_mk
    (f : SimplicialMap
      (rectTriangulation m n).toPreAbstractSimplicialComplex X.toPreAbstractSimplicialComplex)
    (hb : ∀ ⦃p : Fin (m + 1) × Fin (n + 1)⦄, p ∈ (rectBoundary m n).vertices → f p = x₀) :
    ⇑(TriangulatedSphere.mk f hb : TriangulatedSphere X x₀ m n) = ⇑f := by rfl

/-- Every triangulated sphere sends faces of `rectTriangulation m n` to faces of `X`. -/
theorem map_face (f : TriangulatedSphere X x₀ m n) {σ : Finset (Fin (m + 1) × Fin (n + 1))}
    (hσ : σ ∈ rectTriangulation m n) : σ.image f ∈ X := f.toSimplicialMap.map_face hσ

@[simp, grind =]
theorem apply_zero_left (f : TriangulatedSphere X x₀ m n) (j : Fin (n + 1)) : f (0, j) = x₀ :=
  f.map_boundary (mem_vertices_rectBoundary.mpr (Or.inl (Or.inl rfl)))

@[simp, grind =]
theorem apply_last_left (f : TriangulatedSphere X x₀ m n) (j : Fin (n + 1)) :
    f (Fin.last m, j) = x₀ :=
  f.map_boundary (mem_vertices_rectBoundary.mpr (Or.inl (Or.inr rfl)))

@[simp, grind =]
theorem apply_zero_right (f : TriangulatedSphere X x₀ m n) (i : Fin (m + 1)) : f (i, 0) = x₀ :=
  f.map_boundary (mem_vertices_rectBoundary.mpr (Or.inr (Or.inl rfl)))

@[simp, grind =]
theorem apply_last_right (f : TriangulatedSphere X x₀ m n) (i : Fin (m + 1)) :
    f (i, Fin.last n) = x₀ :=
  f.map_boundary (mem_vertices_rectBoundary.mpr (Or.inr (Or.inr rfl)))

/-- The underlying simplicial map sends `rectBoundary m n` into `ofVertex x₀`. -/
theorem mapsSubcomplex_rectBoundary (f : TriangulatedSphere X x₀ m n) :
    f.toSimplicialMap.MapsSubcomplex (rectBoundary m n) (ofVertex x₀) :=
  mapsSubcomplex_rectBoundary_ofVertex_iff.mpr fun _ hp ↦ f.map_boundary hp

/-- Build a `TriangulatedSphere` from a simplicial map satisfying `MapsSubcomplex` on
`rectBoundary m n`. -/
def ofMapsSubcomplex
    (f : SimplicialMap
      (rectTriangulation m n).toPreAbstractSimplicialComplex X.toPreAbstractSimplicialComplex)
    (hf : f.MapsSubcomplex (rectBoundary m n) (ofVertex x₀)) :
    TriangulatedSphere X x₀ m n where
  toSimplicialMap := f
  map_boundary := mapsSubcomplex_rectBoundary_ofVertex_iff.mp hf

@[simp]
theorem toSimplicialMap_ofMapsSubcomplex
    (f : SimplicialMap
      (rectTriangulation m n).toPreAbstractSimplicialComplex X.toPreAbstractSimplicialComplex)
    (hf : f.MapsSubcomplex (rectBoundary m n) (ofVertex x₀)) :
    (ofMapsSubcomplex f hf).toSimplicialMap = f := by rfl

@[simp, grind =]
theorem ofMapsSubcomplex_apply
    (f : SimplicialMap
      (rectTriangulation m n).toPreAbstractSimplicialComplex X.toPreAbstractSimplicialComplex)
    (hf : f.MapsSubcomplex (rectBoundary m n) (ofVertex x₀))
    (p : Fin (m + 1) × Fin (n + 1)) : ofMapsSubcomplex f hf p = f p := by rfl

/-- Construct a `TriangulatedSphere` from upper and lower unit triangles and the boundary check. -/
def ofTriangles (f : Fin (m + 1) × Fin (n + 1) → ι)
    (hup : ∀ (i : Fin (m + 1)) (j : Fin (n + 1)), (rectUpperTriangle m n i j).image f ∈ X)
    (hlow : ∀ (i : Fin (m + 1)) (j : Fin (n + 1)), (rectLowerTriangle m n i j).image f ∈ X)
    (hb : ∀ ⦃p : Fin (m + 1) × Fin (n + 1)⦄, p ∈ (rectBoundary m n).vertices → f p = x₀) :
    TriangulatedSphere X x₀ m n where
  toSimplicialMap := ofRectTriangles f hup hlow
  map_boundary _ hp := (ofRectTriangles_apply f hup hlow _).trans (hb hp)

@[simp]
theorem toSimplicialMap_ofTriangles (f : Fin (m + 1) × Fin (n + 1) → ι)
    (hup : ∀ (i : Fin (m + 1)) (j : Fin (n + 1)), (rectUpperTriangle m n i j).image f ∈ X)
    (hlow : ∀ (i : Fin (m + 1)) (j : Fin (n + 1)), (rectLowerTriangle m n i j).image f ∈ X)
    (hb : ∀ ⦃p : Fin (m + 1) × Fin (n + 1)⦄, p ∈ (rectBoundary m n).vertices → f p = x₀) :
    (ofTriangles f hup hlow hb).toSimplicialMap = ofRectTriangles f hup hlow := by rfl

@[simp]
theorem coe_ofTriangles (f : Fin (m + 1) × Fin (n + 1) → ι)
    (hup : ∀ (i : Fin (m + 1)) (j : Fin (n + 1)), (rectUpperTriangle m n i j).image f ∈ X)
    (hlow : ∀ (i : Fin (m + 1)) (j : Fin (n + 1)), (rectLowerTriangle m n i j).image f ∈ X)
    (hb : ∀ ⦃p : Fin (m + 1) × Fin (n + 1)⦄, p ∈ (rectBoundary m n).vertices → f p = x₀) :
    ⇑(ofTriangles f hup hlow hb) = f :=
  coe_ofRectTriangles f hup hlow

@[simp, grind =]
theorem ofTriangles_apply (f : Fin (m + 1) × Fin (n + 1) → ι)
    (hup : ∀ (i : Fin (m + 1)) (j : Fin (n + 1)), (rectUpperTriangle m n i j).image f ∈ X)
    (hlow : ∀ (i : Fin (m + 1)) (j : Fin (n + 1)), (rectLowerTriangle m n i j).image f ∈ X)
    (hb : ∀ ⦃p : Fin (m + 1) × Fin (n + 1)⦄, p ∈ (rectBoundary m n).vertices → f p = x₀)
    (p : Fin (m + 1) × Fin (n + 1)) : ofTriangles f hup hlow hb p = f p :=
  ofRectTriangles_apply f hup hlow p

/-- The constant triangulated sphere sending every vertex of `I_{m, n}` to `x₀`. -/
def const (X : AbstractSimplicialComplex ι) (x₀ : ι) (m n : ℕ) :
    TriangulatedSphere X x₀ m n where
  toSimplicialMap := SimplicialMap.const
    (rectTriangulation m n).toPreAbstractSimplicialComplex X.toPreAbstractSimplicialComplex x₀
    (X.singleton_mem x₀)
  map_boundary _ _ := SimplicialMap.const_apply _ _ _ _ _

@[simp]
theorem toSimplicialMap_const (X : AbstractSimplicialComplex ι) (x₀ : ι) (m n : ℕ) :
    (const X x₀ m n).toSimplicialMap =
      SimplicialMap.const
        (rectTriangulation m n).toPreAbstractSimplicialComplex X.toPreAbstractSimplicialComplex x₀
        (X.singleton_mem x₀) := by rfl

@[simp]
theorem coe_const (X : AbstractSimplicialComplex ι) (x₀ : ι) (m n : ℕ) :
    ⇑(const X x₀ m n) = fun _ ↦ x₀ :=
  SimplicialMap.coe_const _ _ _ (X.singleton_mem x₀)

@[simp, grind =]
theorem const_apply (X : AbstractSimplicialComplex ι) (x₀ : ι) (m n : ℕ)
    (p : Fin (m + 1) × Fin (n + 1)) : const X x₀ m n p = x₀ :=
  SimplicialMap.const_apply _ _ _ (X.singleton_mem x₀) p

/-- Every triangulated sphere on `I_{0, n}` equals `const X x₀ 0 n`. -/
theorem eq_const_of_zero_left (f : TriangulatedSphere X x₀ 0 n) : f = const X x₀ 0 n := by
  ext p
  rw [const_apply]
  exact f.map_boundary (by rw [vertices_rectBoundary_eq_univ_of_zero_left]; trivial)

/-- Every triangulated sphere on `I_{m, 0}` equals `const X x₀ m 0`. -/
theorem eq_const_of_zero_right (f : TriangulatedSphere X x₀ m 0) : f = const X x₀ m 0 := by
  ext p
  rw [const_apply]
  exact f.map_boundary (by rw [vertices_rectBoundary_eq_univ_of_zero_right]; trivial)

/-- Postcompose a triangulated sphere with a based simplicial map `φ : (X, x₀) → (Y, y₀)`. -/
def comp (f : TriangulatedSphere X x₀ m n)
    (φ : SimplicialMap X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex)
    (hφ : φ x₀ = y₀) : TriangulatedSphere Y y₀ m n where
  toSimplicialMap := φ.comp f.toSimplicialMap
  map_boundary _ hp := by rw [SimplicialMap.comp_apply, f.map_boundary hp, hφ]

@[simp, grind =]
theorem comp_apply (f : TriangulatedSphere X x₀ m n)
    (φ : SimplicialMap X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex)
    (hφ : φ x₀ = y₀) (p : Fin (m + 1) × Fin (n + 1)) : f.comp φ hφ p = φ (f p) :=
  SimplicialMap.comp_apply φ f.toSimplicialMap p

/-- Cast the domain dimensions of a triangulated sphere along `m = m'` and `n = n'`. -/
def cast {m' n' : ℕ} (hm : m = m') (hn : n = n') (f : TriangulatedSphere X x₀ m n) :
    TriangulatedSphere X x₀ m' n' :=
  hm ▸ hn ▸ f

@[simp, grind =]
theorem cast_apply {m' n' : ℕ} (hm : m = m') (hn : n = n') (f : TriangulatedSphere X x₀ m n)
    (p : Fin (m' + 1) × Fin (n' + 1)) :
    f.cast hm hn p = f (Fin.cast (congrArg (· + 1) hm.symm) p.1,
      Fin.cast (congrArg (· + 1) hn.symm) p.2) := by
  subst hm; subst hn; rfl

end TriangulatedSphere

/-- Pull back a face sphere `g : (I_m × I_n, ∂(I_m × I_n)) → (X, x₀)` along the bridge inclusion
`E : I_{m, n} → I_m × I_n` (`E^*(g) = g ∘ E`). -/
def FaceSphere.toTriangulatedSphere {ι : Type*} [DecidableEq ι] {X : AbstractSimplicialComplex ι}
    {x₀ : ι} {m n : ℕ} (g : FaceSphere X x₀ m n) : TriangulatedSphere X x₀ m n where
  toSimplicialMap := g.toSimplicialMap.comp (rectBridgeMap m n)
  map_boundary p hp := by
    rw [SimplicialMap.comp_apply, rectBridgeMap_apply]
    exact g.map_boundary hp

@[simp]
theorem FaceSphere.toSimplicialMap_toTriangulatedSphere {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ} (g : FaceSphere X x₀ m n) :
    g.toTriangulatedSphere.toSimplicialMap = g.toSimplicialMap.comp (rectBridgeMap m n) := by rfl

@[simp, grind =]
theorem FaceSphere.toTriangulatedSphere_apply {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ} (g : FaceSphere X x₀ m n)
    (p : Fin (m + 1) × Fin (n + 1)) : g.toTriangulatedSphere p = g p := by
  change (g.toSimplicialMap.comp (rectBridgeMap m n)) p = g p
  rw [SimplicialMap.comp_apply, rectBridgeMap_apply, FaceSphere.toSimplicialMap_apply]

@[simp]
theorem FaceSphere.toTriangulatedSphere_const {ι : Type*} [DecidableEq ι]
    (X : AbstractSimplicialComplex ι) (x₀ : ι) (m n : ℕ) :
    (FaceSphere.const X x₀ m n).toTriangulatedSphere = TriangulatedSphere.const X x₀ m n := by
  ext p
  rw [FaceSphere.toTriangulatedSphere_apply, FaceSphere.const_apply, TriangulatedSphere.const_apply]

end Papers.arxiv_2503_23651
