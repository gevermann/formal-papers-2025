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

public import Papers.arxiv_2503_23651.FaceGroup

/-!
# Functoriality and Categorical Products of Face Groups

This module formalizes the second part of Section 4 (lines 959–1036) of Lupton, Scoville, and
Staecker (`arXiv:2503.23651v2`) under standard Lean axioms: the induced group homomorphism
`φ_# : F(X, x₀) → F(Y, y₀)` associated to a based simplicial map `φ : (X, x₀) → (Y, y₀)`,
functoriality with respect to identities and compositions, invariance under based contiguity and
multi-step based contiguity equivalence, and the combinatorial product isomorphism
`F(X × Y, (x₀, y₀)) ≅ F(X, x₀) × F(Y, y₀)` for the categorical product of based simplicial
complexes.

## Main declarations

- `Papers.arxiv_2503_23651.FaceSphere.comp_mul`,
  `Papers.arxiv_2503_23651.FaceSphere.comp_const`,
  `Papers.arxiv_2503_23651.FaceSphere.comp_inv`:
  compatibility of based postcomposition with diagonal multiplication, constant spheres, and
  horizontal reflection.
- `Papers.arxiv_2503_23651.FaceGroup.map`,
  `Papers.arxiv_2503_23651.FaceGroup.map_id`,
  `Papers.arxiv_2503_23651.FaceGroup.map_comp`,
  `Papers.arxiv_2503_23651.FaceGroup.map_eq_of_areContiguous`,
  `Papers.arxiv_2503_23651.FaceGroup.map_eq_of_sameContiguityClassPair`:
  the induced homomorphism `φ_# : F(X, x₀) →* F(Y, y₀)`, functoriality, and based contiguity
  invariance.
- `Papers.arxiv_2503_23651.FaceSphere.prodMk`,
  `Papers.arxiv_2503_23651.FaceSphere.fst`,
  `Papers.arxiv_2503_23651.FaceSphere.snd`,
  `Papers.arxiv_2503_23651.faceGroupProdMulEquiv`:
  paired face spheres into `X.categoricalProd Y`, coordinate projections, and the multiplicative
  group isomorphism `FaceGroup (X.categoricalProd Y) (x₀, y₀) ≃* FaceGroup X x₀ × FaceGroup Y y₀`.

## Source correspondence

- Induced homomorphism `φ_#` (`main.tex`, lines 959–970):
  `FaceSphere.comp_mul`, `FaceSphere.comp_const`, `FaceSphere.comp_inv`, `FaceGroup.map`,
  `FaceGroup.map_mk`.
- Functoriality and contiguity invariance
  (`main.tex`, lines 350–351, 974–985):
  `FaceGroup.map_id`, `FaceGroup.map_comp`, `FaceGroup.map_eq_of_areContiguous`,
  `FaceGroup.map_eq_of_sameContiguityClassPair`.
- `\label{thm: face group product}` (`main.tex`, lines 990–1035):
  `FaceSphere.prodMk`, `FaceSphere.fst`, `FaceSphere.snd`, `FaceSphere.ContiguityEquiv.prodMk`,
  `faceGroupProdMulEquiv`, `faceGroupProdMulEquiv_fst`, `faceGroupProdMulEquiv_snd`,
  `faceGroupProdMulEquiv_mk`, `faceGroupProdMulEquiv_symm_mk_mk`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_23651

open PreAbstractSimplicialComplex AbstractSimplicialComplex

/-! ### 1. Compatibility of `FaceSphere.comp` with Operations -/

namespace FaceSphere

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
variable {X : AbstractSimplicialComplex ι} {x₀ : ι}
variable {Y : AbstractSimplicialComplex κ} {y₀ : κ}

/-- Postcomposing a constant face sphere with a based simplicial map gives the constant face sphere
at the target basepoint. -/
@[simp]
theorem comp_const (X : AbstractSimplicialComplex ι) (x₀ : ι) (m n : ℕ)
    (φ : SimplicialMap X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex)
    (hφ : φ x₀ = y₀) :
    (FaceSphere.const X x₀ m n).comp φ hφ = FaceSphere.const Y y₀ m n := by
  ext p
  rw [comp_apply, const_apply, const_apply, hφ]

/-- Postcomposition with a based simplicial map distributes over diagonal multiplication `f · g` of
face spheres at the level of vertex maps. -/
@[simp]
theorem comp_mul {m n r s : ℕ} (f : FaceSphere X x₀ m n) (g : FaceSphere X x₀ r s)
    (φ : SimplicialMap X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex)
    (hφ : φ x₀ = y₀) :
    (f.mul g).comp φ hφ = (f.comp φ hφ).mul (g.comp φ hφ) := by
  ext p
  rw [comp_apply, mul_apply, mul_apply]
  split_ifs with h₁ h₂
  · rw [comp_apply]
  · rw [comp_apply]
  · exact hφ

/-- Postcomposition with a based simplicial map commutes with horizontal reflection
`FaceSphere.inv`. -/
@[simp]
theorem comp_inv {m n : ℕ} (f : FaceSphere X x₀ m n)
    (φ : SimplicialMap X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex)
    (hφ : φ x₀ = y₀) :
    f.inv.comp φ hφ = (f.comp φ hφ).inv := by
  ext p
  rw [comp_apply, inv_apply, inv_apply, comp_apply]

/-- Contiguous based simplicial maps induce contiguous postcomposed face spheres. -/
theorem areContiguous_comp_of_areContiguous {m n : ℕ} (f : FaceSphere X x₀ m n)
    {φ ψ : SimplicialMap X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex}
    (h : PreAbstractSimplicialComplex.AreContiguous φ ψ)
    (hφ : φ x₀ = y₀) (hψ : ψ x₀ = y₀) :
    (f.comp φ hφ).AreContiguous (f.comp ψ hψ) := by
  rw [areContiguous_def, toSimplicialMap_comp, toSimplicialMap_comp]
  exact PreAbstractSimplicialComplex.AreContiguous.comp_right h f.toSimplicialMap

end FaceSphere

/-! ### 2. Induced Homomorphism `FaceGroup.map` and Functoriality -/

/-- A simplicial map sends the single-vertex subcomplex `ofVertex x₀` into `ofVertex y₀` iff it
sends `x₀` to `y₀`. -/
@[simp]
theorem mapsSubcomplex_ofVertex_iff {ι κ : Type*} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ}
    {x₀ : ι} {y₀ : κ} {θ : SimplicialMap K L} :
    θ.MapsSubcomplex (ofVertex x₀) (ofVertex y₀) ↔ θ x₀ = y₀ := by
  rw [SimplicialMap.mapsSubcomplex_iff]
  refine ⟨fun h ↦ ?_, fun h σ hσ ↦ ?_⟩
  · have him := mem_ofVertex_iff.mp (h (mem_ofVertex_iff.mpr rfl))
    rwa [Finset.image_singleton, Finset.singleton_inj] at him
  · rw [mem_ofVertex_iff.mp hσ, Finset.image_singleton, h]
    exact mem_ofVertex_iff.mpr rfl

namespace FaceGroup

variable {ι κ μ : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
variable {X : AbstractSimplicialComplex ι} {x₀ : ι}
variable {Y : AbstractSimplicialComplex κ} {y₀ : κ}
variable {Z : AbstractSimplicialComplex μ} {z₀ : μ}

/-- The induced homomorphism `φ_# : FaceGroup X x₀ →* FaceGroup Y y₀` sending `[f] ↦ [φ ∘ f]` for a
based simplicial map `φ : (X, x₀) → (Y, y₀)`. -/
def map (φ : SimplicialMap X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex)
    (hφ : φ x₀ = y₀) : FaceGroup X x₀ →* FaceGroup Y y₀ where
  toFun := lift (fun f ↦ mk (f.comp φ hφ)) (fun hab ↦ mk_eq_mk_iff.mpr (hab.comp φ hφ))
  map_one' := by
    rw [one_eq_mk_const, lift_mk, FaceSphere.comp_const, mk_const]
  map_mul' a b := by
    refine ind (fun f ↦ ind (fun g ↦ ?_) b) a
    rw [mk_mul_mk, lift_mk, lift_mk, lift_mk, FaceSphere.comp_mul, mk_mul_mk]

@[simp, grind =]
theorem map_mk
    (φ : SimplicialMap X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex)
    (hφ : φ x₀ = y₀) {m n : ℕ} (f : FaceSphere X x₀ m n) :
    map φ hφ (mk f) = mk (f.comp φ hφ) :=
  lift_mk (fun g ↦ mk (g.comp φ hφ)) (fun hab ↦ mk_eq_mk_iff.mpr (hab.comp φ hφ)) f

/-- The identity simplicial map on `(X, x₀)` induces the identity homomorphism on
`FaceGroup X x₀`. -/
@[simp]
theorem map_id
    (h : SimplicialMap.id X.toPreAbstractSimplicialComplex x₀ = x₀ :=
      SimplicialMap.id_apply x₀) :
    map (SimplicialMap.id X.toPreAbstractSimplicialComplex) h =
      MonoidHom.id (FaceGroup X x₀) := by
  ext x
  refine ind (fun f ↦ ?_) x
  simp

/-- Functoriality of `FaceGroup.map` with respect to composition `(ψ ∘ φ)_# = ψ_# ∘ φ_#` of based
simplicial maps. -/
theorem map_comp
    (φ : SimplicialMap X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex)
    (hφ : φ x₀ = y₀)
    (ψ : SimplicialMap Y.toPreAbstractSimplicialComplex Z.toPreAbstractSimplicialComplex)
    (hψ : ψ y₀ = z₀)
    (hψφ : (ψ.comp φ) x₀ = z₀ := by simp [hφ, hψ]) :
    (map ψ hψ).comp (map φ hφ) = map (ψ.comp φ) hψφ := by
  ext x
  refine ind (fun f ↦ ?_) x
  simp [FaceSphere.comp_comp]

/-- Pointwise evaluation form of `FaceGroup.map_comp`. -/
theorem map_comp_apply
    (φ : SimplicialMap X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex)
    (hφ : φ x₀ = y₀)
    (ψ : SimplicialMap Y.toPreAbstractSimplicialComplex Z.toPreAbstractSimplicialComplex)
    (hψ : ψ y₀ = z₀) (x : FaceGroup X x₀) :
    map ψ hψ (map φ hφ x) = map (ψ.comp φ) (by simp [hφ, hψ]) x :=
  DFunLike.congr_fun (map_comp φ hφ ψ hψ) x

/-- Single-step contiguity invariance: contiguous based simplicial maps `φ, ψ : (X, x₀) → (Y, y₀)`
induce equal homomorphisms `φ_# = ψ_#` on `FaceGroup`. -/
theorem map_eq_of_areContiguous
    {φ ψ : SimplicialMap X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex}
    (h : PreAbstractSimplicialComplex.AreContiguous φ ψ)
    (hφ : φ x₀ = y₀) (hψ : ψ x₀ = y₀) :
    map φ hφ = map ψ hψ := by
  ext x
  refine ind (fun f ↦ ?_) x
  rw [map_mk, map_mk, mk_eq_mk_iff]
  exact ExtContiguityEquiv.of_areContiguous (f.areContiguous_comp_of_areContiguous h hφ hψ)

private theorem map_eq_of_reflTransGen_areContiguousPair
    {φ ψ : SimplicialMap X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex}
    (hrt : Relation.ReflTransGen (AreContiguousPair (ofVertex x₀) (ofVertex y₀)) φ ψ)
    (hφ : φ x₀ = y₀) (hψ : ψ x₀ = y₀) :
    map φ hφ = map ψ hψ := by
  induction hrt with
  | refl => rfl
  | @tail χ ω _ hstep ih =>
    have hχ : χ x₀ = y₀ := mapsSubcomplex_ofVertex_iff.mp hstep.1
    exact (ih hχ).trans (map_eq_of_areContiguous hstep.2.2.1 hχ hψ)

/-- Based contiguity-equivalence invariance: if `φ` and `ψ` are contiguity equivalent as maps of
pairs `(X, {x₀}) → (Y, {y₀})`, then `φ_# = ψ_#` on `FaceGroup`. -/
theorem map_eq_of_sameContiguityClassPair
    {φ ψ : SimplicialMap X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex}
    (h : SameContiguityClassPair (ofVertex x₀) (ofVertex y₀) φ ψ)
    (hφ : φ x₀ = y₀ := mapsSubcomplex_ofVertex_iff.mp h.mapsSubcomplex_left)
    (hψ : ψ x₀ = y₀ := mapsSubcomplex_ofVertex_iff.mp h.mapsSubcomplex_right) :
    map φ hφ = map ψ hψ :=
  map_eq_of_reflTransGen_areContiguousPair (sameContiguityClassPair_def.mp h).2 hφ hψ

end FaceGroup

/-! ### 3. Paired Face Spheres and Categorical Product Isomorphism -/

namespace FaceSphere

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
variable {X : AbstractSimplicialComplex ι} {x₀ : ι}
variable {Y : AbstractSimplicialComplex κ} {y₀ : κ}
variable {m n : ℕ}

/-- Pair two same-sized face spheres `f₁ : FaceSphere X x₀ m n` and `f₂ : FaceSphere Y y₀ m n` into
a face sphere `(f₁, f₂)` in the categorical product `(X.categoricalProd Y, (x₀, y₀))`. -/
def prodMk (f₁ : FaceSphere X x₀ m n) (f₂ : FaceSphere Y y₀ m n) :
    FaceSphere (X.categoricalProd Y) (x₀, y₀) m n where
  toSimplicialMap := SimplicialMap.prodMk f₁.toSimplicialMap f₂.toSimplicialMap
  map_boundary _ hp := Prod.ext (f₁.map_boundary hp) (f₂.map_boundary hp)

@[simp]
theorem toSimplicialMap_prodMk (f₁ : FaceSphere X x₀ m n) (f₂ : FaceSphere Y y₀ m n) :
    (f₁.prodMk f₂).toSimplicialMap =
      SimplicialMap.prodMk f₁.toSimplicialMap f₂.toSimplicialMap := by rfl

@[simp, grind =]
theorem prodMk_apply (f₁ : FaceSphere X x₀ m n) (f₂ : FaceSphere Y y₀ m n)
    (p : Fin (m + 1) × Fin (n + 1)) :
    f₁.prodMk f₂ p = (f₁ p, f₂ p) := by rfl

/-- First coordinate projection `p₁ ∘ f` of a face sphere in `X.categoricalProd Y`. -/
def fst (f : FaceSphere (X.categoricalProd Y) (x₀, y₀) m n) : FaceSphere X x₀ m n :=
  f.comp (SimplicialMap.fst X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex) rfl

theorem fst_def (f : FaceSphere (X.categoricalProd Y) (x₀, y₀) m n) :
    f.fst =
      f.comp (SimplicialMap.fst X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex)
        rfl := by rfl

@[simp]
theorem toSimplicialMap_fst (f : FaceSphere (X.categoricalProd Y) (x₀, y₀) m n) :
    f.fst.toSimplicialMap =
      (SimplicialMap.fst X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex).comp
        f.toSimplicialMap :=
  f.toSimplicialMap_comp _ rfl

@[simp, grind =]
theorem fst_apply (f : FaceSphere (X.categoricalProd Y) (x₀, y₀) m n)
    (p : Fin (m + 1) × Fin (n + 1)) :
    f.fst p = (f p).1 :=
  (f.comp_apply _ rfl p).trans (SimplicialMap.fst_apply _ _ (f p))

/-- Second coordinate projection `p₂ ∘ f` of a face sphere in `X.categoricalProd Y`. -/
def snd (f : FaceSphere (X.categoricalProd Y) (x₀, y₀) m n) : FaceSphere Y y₀ m n :=
  f.comp (SimplicialMap.snd X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex) rfl

theorem snd_def (f : FaceSphere (X.categoricalProd Y) (x₀, y₀) m n) :
    f.snd =
      f.comp (SimplicialMap.snd X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex)
        rfl := by rfl

@[simp]
theorem toSimplicialMap_snd (f : FaceSphere (X.categoricalProd Y) (x₀, y₀) m n) :
    f.snd.toSimplicialMap =
      (SimplicialMap.snd X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex).comp
        f.toSimplicialMap :=
  f.toSimplicialMap_comp _ rfl

@[simp, grind =]
theorem snd_apply (f : FaceSphere (X.categoricalProd Y) (x₀, y₀) m n)
    (p : Fin (m + 1) × Fin (n + 1)) :
    f.snd p = (f p).2 :=
  (f.comp_apply _ rfl p).trans (SimplicialMap.snd_apply _ _ (f p))

@[simp]
theorem fst_prodMk (f₁ : FaceSphere X x₀ m n) (f₂ : FaceSphere Y y₀ m n) :
    (f₁.prodMk f₂).fst = f₁ := by
  ext p; simp

@[simp]
theorem snd_prodMk (f₁ : FaceSphere X x₀ m n) (f₂ : FaceSphere Y y₀ m n) :
    (f₁.prodMk f₂).snd = f₂ := by
  ext p; simp

@[simp]
theorem prodMk_fst_snd (f : FaceSphere (X.categoricalProd Y) (x₀, y₀) m n) :
    f.fst.prodMk f.snd = f := by
  ext p : 1; simp

@[simp]
theorem prodMk_const (X : AbstractSimplicialComplex ι) (x₀ : ι)
    (Y : AbstractSimplicialComplex κ) (y₀ : κ) (m n : ℕ) :
    (FaceSphere.const X x₀ m n).prodMk (FaceSphere.const Y y₀ m n) =
      FaceSphere.const (X.categoricalProd Y) (x₀, y₀) m n := by
  ext p : 1; simp

/-- Pairing face spheres commutes with `FaceSphere.extend`. -/
theorem prodMk_extend (f₁ : FaceSphere X x₀ m n) (f₂ : FaceSphere Y y₀ m n)
    (i : Fin (m + 1)) (r : ℕ) (j : Fin (n + 1)) (s : ℕ) :
    (f₁.extend i r j s).prodMk (f₂.extend i r j s) = (f₁.prodMk f₂).extend i r j s := by
  ext p : 1; simp

/-- Pairing face spheres commutes with `FaceSphere.trivialExt`. -/
theorem prodMk_trivialExt (f₁ : FaceSphere X x₀ m n) (f₂ : FaceSphere Y y₀ m n) (r s : ℕ) :
    (f₁.trivialExt r s).prodMk (f₂.trivialExt r s) = (f₁.prodMk f₂).trivialExt r s := by
  rw [trivialExt_def, trivialExt_def, trivialExt_def]
  exact prodMk_extend f₁ f₂ (Fin.last m) r (Fin.last n) s

/-- Pairing face spheres commutes with diagonal multiplication `FaceSphere.mul`. -/
theorem prodMk_mul {r s : ℕ}
    (f₁ : FaceSphere X x₀ m n) (f₂ : FaceSphere Y y₀ m n)
    (g₁ : FaceSphere X x₀ r s) (g₂ : FaceSphere Y y₀ r s) :
    (f₁.mul g₁).prodMk (f₂.mul g₂) = (f₁.prodMk f₂).mul (g₁.prodMk g₂) := by
  ext p : 1
  rw [prodMk_apply, mul_apply, mul_apply, mul_apply]
  split_ifs <;> rfl

/-- Pairings `(f₁, f₂)` and `(f₁', f₂')` of contiguous face spheres are contiguous. -/
theorem AreContiguous.prodMk {f₁ f₁' : FaceSphere X x₀ m n} {f₂ f₂' : FaceSphere Y y₀ m n}
    (h₁ : f₁.AreContiguous f₁') (h₂ : f₂.AreContiguous f₂') :
    (f₁.prodMk f₂).AreContiguous (f₁'.prodMk f₂') := by
  rw [areContiguous_def, toSimplicialMap_prodMk, toSimplicialMap_prodMk]
  exact areContiguous_prodMk_iff.mpr ⟨areContiguous_def.mp h₁, areContiguous_def.mp h₂⟩

/-- Pairings `(f₁, f₂)` and `(f₁', f₂')` of contiguity-equivalent face spheres are contiguity
equivalent relative to `rectBoundary m n`. -/
theorem ContiguityEquiv.prodMk {f₁ f₁' : FaceSphere X x₀ m n} {f₂ f₂' : FaceSphere Y y₀ m n}
    (h₁ : f₁.ContiguityEquiv f₁') (h₂ : f₂.ContiguityEquiv f₂') :
    (f₁.prodMk f₂).ContiguityEquiv (f₁'.prodMk f₂') := by
  rw [contiguityEquiv_def] at h₁ h₂
  have step₁ : (f₁.prodMk f₂).ContiguityEquiv (f₁'.prodMk f₂) := by
    rw [contiguityEquiv_def]
    exact Relation.ReflTransGen.lift (fun k : FaceSphere X x₀ m n ↦ k.prodMk f₂)
      (fun _ _ hab ↦ AreContiguous.prodMk hab (.refl f₂)) f₁ f₁' h₁
  have step₂ : (f₁'.prodMk f₂).ContiguityEquiv (f₁'.prodMk f₂') := by
    rw [contiguityEquiv_def]
    exact Relation.ReflTransGen.lift (fun k : FaceSphere Y y₀ m n ↦ f₁'.prodMk k)
      (fun _ _ hab ↦ AreContiguous.prodMk (.refl f₁') hab) f₂ f₂' h₂
  exact step₁.trans step₂

/-- The underlying simplicial maps of contiguity-equivalent paired face spheres lie in the same
contiguity class via `sameContiguityClass_prodMk`. -/
theorem ContiguityEquiv.sameContiguityClass_prodMk_toSimplicialMap
    {f₁ f₁' : FaceSphere X x₀ m n} {f₂ f₂' : FaceSphere Y y₀ m n}
    (h₁ : f₁.ContiguityEquiv f₁') (h₂ : f₂.ContiguityEquiv f₂') :
    SameContiguityClass (f₁.prodMk f₂).toSimplicialMap (f₁'.prodMk f₂').toSimplicialMap :=
  sameContiguityClass_prodMk h₁.sameContiguityClass h₂.sameContiguityClass

end FaceSphere

/-- A face sphere `f` is extension-contiguity equivalent to a constant face sphere iff some trivial
extension `f.trivialExt r s` is contiguity equivalent to the constant face sphere of the extended
dimensions. -/
theorem extContiguityEquiv_const_iff {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n m' n' : ℕ}
    {f : FaceSphere X x₀ m n} :
    ExtContiguityEquiv f (FaceSphere.const X x₀ m' n') ↔
      ∃ r s : ℕ, (f.trivialExt r s).ContiguityEquiv (FaceSphere.const X x₀ (m + r) (n + s)) := by
  rw [extContiguityEquiv_def]
  refine ⟨fun ⟨r₁, r₂, s₁, s₂, hm, hn, hcont⟩ ↦ ⟨r₁, s₁, ?_⟩, fun ⟨r, s, hcont⟩ ↦ ?_⟩
  · have hcast := hcont.cast hm.symm hn.symm
    rw [FaceSphere.cast_cast, FaceSphere.cast_rfl, FaceSphere.const_trivialExt] at hcast
    convert hcast using 1
    ext p; simp
  · rw [← extContiguityEquiv_def]
    exact (ExtContiguityEquiv.of_trivialExt f r s).symm.trans
      ((ExtContiguityEquiv.of_contiguityEquiv hcont).trans
        (extContiguityEquiv_const X x₀ (m + r) (n + s) m' n'))

private def prodInlMap {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (X : AbstractSimplicialComplex ι) (Y : AbstractSimplicialComplex κ) (y₀ : κ) :
    SimplicialMap X.toPreAbstractSimplicialComplex
      (X.categoricalProd Y).toPreAbstractSimplicialComplex :=
  SimplicialMap.prodMk
    (SimplicialMap.id X.toPreAbstractSimplicialComplex)
    (SimplicialMap.const X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex y₀
      (Y.singleton_mem y₀))

private theorem prodInlMap_basepoint {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (X : AbstractSimplicialComplex ι) (x₀ : ι)
    (Y : AbstractSimplicialComplex κ) (y₀ : κ) :
    prodInlMap X Y y₀ x₀ = (x₀, y₀) := by
  change (SimplicialMap.id _ x₀, SimplicialMap.const _ _ y₀ _ x₀) = (x₀, y₀)
  rw [SimplicialMap.id_apply, SimplicialMap.const_apply]

private def prodInrMap {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (X : AbstractSimplicialComplex ι) (x₀ : ι) (Y : AbstractSimplicialComplex κ) :
    SimplicialMap Y.toPreAbstractSimplicialComplex
      (X.categoricalProd Y).toPreAbstractSimplicialComplex :=
  SimplicialMap.prodMk
    (SimplicialMap.const Y.toPreAbstractSimplicialComplex X.toPreAbstractSimplicialComplex x₀
      (X.singleton_mem x₀))
    (SimplicialMap.id Y.toPreAbstractSimplicialComplex)

private theorem prodInrMap_basepoint {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (X : AbstractSimplicialComplex ι) (x₀ : ι)
    (Y : AbstractSimplicialComplex κ) (y₀ : κ) :
    prodInrMap X x₀ Y y₀ = (x₀, y₀) := by
  change (SimplicialMap.const _ _ x₀ _ y₀, SimplicialMap.id _ y₀) = (x₀, y₀)
  rw [SimplicialMap.const_apply, SimplicialMap.id_apply]

private theorem comp_prodInlMap {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {X : AbstractSimplicialComplex ι} {x₀ : ι}
    {Y : AbstractSimplicialComplex κ} {y₀ : κ} {m n : ℕ}
    (f₁ : FaceSphere X x₀ m n) :
    f₁.comp (prodInlMap X Y y₀) (prodInlMap_basepoint X x₀ Y y₀) =
      f₁.prodMk (FaceSphere.const Y y₀ m n) := by
  ext p : 1
  rw [FaceSphere.comp_apply, FaceSphere.prodMk_apply, FaceSphere.const_apply]
  change (SimplicialMap.id _ (f₁ p), SimplicialMap.const _ _ y₀ _ (f₁ p)) = (f₁ p, y₀)
  rw [SimplicialMap.id_apply, SimplicialMap.const_apply]

private theorem comp_prodInrMap {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {X : AbstractSimplicialComplex ι} {x₀ : ι}
    {Y : AbstractSimplicialComplex κ} {y₀ : κ} {m n : ℕ}
    (f₂ : FaceSphere Y y₀ m n) :
    f₂.comp (prodInrMap X x₀ Y) (prodInrMap_basepoint X x₀ Y y₀) =
      (FaceSphere.const X x₀ m n).prodMk f₂ := by
  ext p : 1
  rw [FaceSphere.comp_apply, FaceSphere.prodMk_apply, FaceSphere.const_apply]
  change (SimplicialMap.const _ _ x₀ _ (f₂ p), SimplicialMap.id _ (f₂ p)) = (x₀, f₂ p)
  rw [SimplicialMap.const_apply, SimplicialMap.id_apply]

private theorem extContiguityEquiv_const_of_fst_snd {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {X : AbstractSimplicialComplex ι} {x₀ : ι}
    {Y : AbstractSimplicialComplex κ} {y₀ : κ} {m n : ℕ}
    (f : FaceSphere (X.categoricalProd Y) (x₀, y₀) m n)
    (hf₁ : ExtContiguityEquiv f.fst (FaceSphere.const X x₀ 0 0))
    (hf₂ : ExtContiguityEquiv f.snd (FaceSphere.const Y y₀ 0 0)) :
    ExtContiguityEquiv f (FaceSphere.const (X.categoricalProd Y) (x₀, y₀) 0 0) := by
  obtain ⟨r₁, s₁, hc₁⟩ := extContiguityEquiv_const_iff.mp hf₁
  let f₂Bar : FaceSphere Y y₀ (m + r₁) (n + s₁) := f.snd.trivialExt r₁ s₁
  have hstep₁ : (f.trivialExt r₁ s₁).ContiguityEquiv
      ((FaceSphere.const X x₀ (m + r₁) (n + s₁)).prodMk f₂Bar) := by
    have heq : f.trivialExt r₁ s₁ = (f.fst.trivialExt r₁ s₁).prodMk f₂Bar := by
      dsimp only [f₂Bar]
      rw [FaceSphere.prodMk_trivialExt, FaceSphere.prodMk_fst_snd]
    rw [heq]
    exact FaceSphere.ContiguityEquiv.prodMk hc₁ (.refl f₂Bar)
  have hf₂Bar : ExtContiguityEquiv f₂Bar (FaceSphere.const Y y₀ 0 0) :=
    (ExtContiguityEquiv.of_trivialExt f.snd r₁ s₁).trans hf₂
  obtain ⟨r₂, s₂, hc₂⟩ := extContiguityEquiv_const_iff.mp hf₂Bar
  have hstep₂ :
      (((FaceSphere.const X x₀ (m + r₁) (n + s₁)).prodMk f₂Bar).trivialExt r₂ s₂).ContiguityEquiv
        (FaceSphere.const (X.categoricalProd Y) (x₀, y₀) (m + r₁ + r₂) (n + s₁ + s₂)) := by
    rw [← FaceSphere.prodMk_trivialExt, FaceSphere.const_trivialExt, ← FaceSphere.prodMk_const]
    exact FaceSphere.ContiguityEquiv.prodMk (.refl _) hc₂
  exact (ExtContiguityEquiv.of_trivialExt f r₁ s₁).symm.trans <|
    (ExtContiguityEquiv.of_contiguityEquiv hstep₁).trans <|
      (ExtContiguityEquiv.of_trivialExt _ r₂ s₂).symm.trans <|
        (ExtContiguityEquiv.of_contiguityEquiv hstep₂).trans <|
          extContiguityEquiv_const _ _ _ _ 0 0

/-- The face group of a categorical product `(X.categoricalProd Y, (x₀, y₀))` is canonically
isomorphic as a multiplicative group to `FaceGroup X x₀ × FaceGroup Y y₀` via the coordinate
projection homomorphisms `((p₁)_#, (p₂)_#)`. -/
def faceGroupProdMulEquiv {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (X : AbstractSimplicialComplex ι) (x₀ : ι)
    (Y : AbstractSimplicialComplex κ) (y₀ : κ) :
    FaceGroup (X.categoricalProd Y) (x₀, y₀) ≃* FaceGroup X x₀ × FaceGroup Y y₀ :=
  let projHom : FaceGroup (X.categoricalProd Y) (x₀, y₀) →* FaceGroup X x₀ × FaceGroup Y y₀ :=
    (FaceGroup.map (X := X.categoricalProd Y) (x₀ := (x₀, y₀)) (Y := X) (y₀ := x₀)
      (SimplicialMap.fst X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex)
      rfl).prod
    (FaceGroup.map (X := X.categoricalProd Y) (x₀ := (x₀, y₀)) (Y := Y) (y₀ := y₀)
      (SimplicialMap.snd X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex)
      rfl)
  let invHom : FaceGroup X x₀ × FaceGroup Y y₀ →
      FaceGroup (X.categoricalProd Y) (x₀, y₀) :=
    fun p ↦
      FaceGroup.map (prodInlMap X Y y₀) (prodInlMap_basepoint X x₀ Y y₀) p.1 *
        FaceGroup.map (prodInrMap X x₀ Y) (prodInrMap_basepoint X x₀ Y y₀) p.2
  have hfst_mk : ∀ {m n : ℕ} (g : FaceSphere (X.categoricalProd Y) (x₀, y₀) m n),
      FaceGroup.map (X := X.categoricalProd Y) (x₀ := (x₀, y₀)) (Y := X) (y₀ := x₀)
        (SimplicialMap.fst X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex)
        rfl (FaceGroup.mk g) = FaceGroup.mk g.fst :=
    fun g ↦ FaceGroup.map_mk (X := X.categoricalProd Y) (x₀ := (x₀, y₀)) (Y := X) (y₀ := x₀)
      (SimplicialMap.fst X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex) rfl g
  have hsnd_mk : ∀ {m n : ℕ} (g : FaceSphere (X.categoricalProd Y) (x₀, y₀) m n),
      FaceGroup.map (X := X.categoricalProd Y) (x₀ := (x₀, y₀)) (Y := Y) (y₀ := y₀)
        (SimplicialMap.snd X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex)
        rfl (FaceGroup.mk g) = FaceGroup.mk g.snd :=
    fun g ↦ FaceGroup.map_mk (X := X.categoricalProd Y) (x₀ := (x₀, y₀)) (Y := Y) (y₀ := y₀)
      (SimplicialMap.snd X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex) rfl g
  have hright : Function.RightInverse invHom projHom := fun ⟨a, b⟩ ↦ by
    refine FaceGroup.ind (fun f₁ ↦ FaceGroup.ind (fun f₂ ↦ ?_) b) a
    dsimp only [projHom, invHom]
    rw [FaceGroup.map_mk, comp_prodInlMap, FaceGroup.map_mk, comp_prodInrMap,
      map_mul, MonoidHom.prod_apply, MonoidHom.prod_apply,
      hfst_mk, hsnd_mk, hfst_mk, hsnd_mk,
      FaceSphere.fst_prodMk, FaceSphere.snd_prodMk, FaceSphere.fst_prodMk, FaceSphere.snd_prodMk,
      FaceGroup.mk_const, FaceGroup.mk_const, Prod.mk_mul_mk, mul_one, one_mul]
  have hker : ∀ z, projHom z = 1 → z = 1 := by
    refine FaceGroup.ind (fun f hf ↦ ?_)
    have hf₁ : FaceGroup.mk f.fst = 1 := (hfst_mk f).symm.trans (congrArg Prod.fst hf)
    have hf₂ : FaceGroup.mk f.snd = 1 := (hsnd_mk f).symm.trans (congrArg Prod.snd hf)
    rw [FaceGroup.one_eq_mk_const, FaceGroup.mk_eq_mk_iff] at hf₁ hf₂ ⊢
    exact extContiguityEquiv_const_of_fst_snd f hf₁ hf₂
  have hleft : Function.LeftInverse invHom projHom := fun z ↦ by
    have hdiff : projHom (invHom (projHom z) * z⁻¹) = 1 := by
      rw [map_mul, map_inv, hright (projHom z), mul_inv_cancel]
    exact mul_inv_eq_one.mp (hker _ hdiff)
  { toFun := projHom
    invFun := invHom
    left_inv := hleft
    right_inv := hright
    map_mul' := projHom.map_mul }

/-- The underlying `MonoidHom` of `faceGroupProdMulEquiv` is the product of the two coordinate
projection homomorphisms. -/
theorem faceGroupProdMulEquiv_toMonoidHom {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (X : AbstractSimplicialComplex ι) (x₀ : ι)
    (Y : AbstractSimplicialComplex κ) (y₀ : κ) :
    (faceGroupProdMulEquiv X x₀ Y y₀ :
      FaceGroup (X.categoricalProd Y) (x₀, y₀) →* FaceGroup X x₀ × FaceGroup Y y₀) =
      (FaceGroup.map (X := X.categoricalProd Y) (x₀ := (x₀, y₀)) (Y := X) (y₀ := x₀)
        (SimplicialMap.fst X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex)
        rfl).prod
      (FaceGroup.map (X := X.categoricalProd Y) (x₀ := (x₀, y₀)) (Y := Y) (y₀ := y₀)
        (SimplicialMap.snd X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex)
        rfl) := by rfl

@[simp]
theorem faceGroupProdMulEquiv_fst {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (X : AbstractSimplicialComplex ι) (x₀ : ι)
    (Y : AbstractSimplicialComplex κ) (y₀ : κ)
    (z : FaceGroup (X.categoricalProd Y) (x₀, y₀)) :
    (faceGroupProdMulEquiv X x₀ Y y₀ z).1 =
      FaceGroup.map
        (SimplicialMap.fst X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex)
        rfl z := by rfl

@[simp]
theorem faceGroupProdMulEquiv_snd {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (X : AbstractSimplicialComplex ι) (x₀ : ι)
    (Y : AbstractSimplicialComplex κ) (y₀ : κ)
    (z : FaceGroup (X.categoricalProd Y) (x₀, y₀)) :
    (faceGroupProdMulEquiv X x₀ Y y₀ z).2 =
      FaceGroup.map
        (SimplicialMap.snd X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex)
        rfl z := by rfl

@[simp]
theorem faceGroupProdMulEquiv_mk {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (X : AbstractSimplicialComplex ι) (x₀ : ι)
    (Y : AbstractSimplicialComplex κ) (y₀ : κ)
    {m n : ℕ} (f : FaceSphere (X.categoricalProd Y) (x₀, y₀) m n) :
    faceGroupProdMulEquiv X x₀ Y y₀ (FaceGroup.mk f) =
      (FaceGroup.mk f.fst, FaceGroup.mk f.snd) :=
  Prod.ext
    (FaceGroup.map_mk (X := X.categoricalProd Y) (x₀ := (x₀, y₀)) (Y := X) (y₀ := x₀)
      (SimplicialMap.fst X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex) rfl f)
    (FaceGroup.map_mk (X := X.categoricalProd Y) (x₀ := (x₀, y₀)) (Y := Y) (y₀ := y₀)
      (SimplicialMap.snd X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex) rfl f)

@[simp]
theorem faceGroupProdMulEquiv_symm_mk_mk {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (X : AbstractSimplicialComplex ι) (x₀ : ι)
    (Y : AbstractSimplicialComplex κ) (y₀ : κ)
    {m n : ℕ} (f₁ : FaceSphere X x₀ m n) (f₂ : FaceSphere Y y₀ m n) :
    (faceGroupProdMulEquiv X x₀ Y y₀).symm (FaceGroup.mk f₁, FaceGroup.mk f₂) =
      FaceGroup.mk (f₁.prodMk f₂) := by
  apply (faceGroupProdMulEquiv X x₀ Y y₀).symm_apply_eq.mpr
  rw [faceGroupProdMulEquiv_mk, FaceSphere.fst_prodMk, FaceSphere.snd_prodMk]

/-- Explicit inverse formula on face spheres of arbitrary (possibly distinct) dimensions, matching
`[(f₁, c_{y₀})] · [(c_{x₀}, f₂)]`. -/
theorem faceGroupProdMulEquiv_symm_mk_mk_mul {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (X : AbstractSimplicialComplex ι) (x₀ : ι)
    (Y : AbstractSimplicialComplex κ) (y₀ : κ)
    {m₁ n₁ m₂ n₂ : ℕ} (f₁ : FaceSphere X x₀ m₁ n₁) (f₂ : FaceSphere Y y₀ m₂ n₂) :
    (faceGroupProdMulEquiv X x₀ Y y₀).symm (FaceGroup.mk f₁, FaceGroup.mk f₂) =
      FaceGroup.mk (f₁.prodMk (FaceSphere.const Y y₀ m₁ n₁)) *
        FaceGroup.mk ((FaceSphere.const X x₀ m₂ n₂).prodMk f₂) := by
  change FaceGroup.map (prodInlMap X Y y₀) (prodInlMap_basepoint X x₀ Y y₀) (FaceGroup.mk f₁) *
      FaceGroup.map (prodInrMap X x₀ Y) (prodInrMap_basepoint X x₀ Y y₀) (FaceGroup.mk f₂) = _
  rw [FaceGroup.map_mk, comp_prodInlMap, FaceGroup.map_mk, comp_prodInrMap]

end Papers.arxiv_2503_23651
end
