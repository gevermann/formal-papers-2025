module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shreya Arya, Justin Curry, "Kan
   Approximations of the Persistent Homology Transform", arXiv:2507.22816,
   https://arxiv.org/abs/2507.22816. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Papers.arxiv_2507_22816.CappedInterleaving
public import Papers.arxiv_2507_22816.SphereGeometry
public import TauCeti.Topology.Order.Sublevel

/-!
# Persistent Homology Transform, Space-Time Categories, and Lipschitz Kan Extensions

This module formalizes under standard Lean axioms the Persistent Homology Transform (PHT) in
real, bounded-height, and angular coordinates, direct and categorical Lipschitz stability, the
unbounded, capped, and strict metric space-time categories, past and future light cones, empty and
disconnected light-cone behavior, and left, right, and center Kan extensions of the PHT, following
Sections 2.2, 2.4–2.6, Section 3, and Appendix B.1 of Shreya Arya and Justin Curry, *Kan
Approximations of the Persistent Homology Transform* (`arXiv:2507.22816`).

## Main declarations

- `Papers.arxiv_2507_22816.singularHomologyVect`, `heightSublevelFunctor`,
  `sublevelFunctorIsoHeightSublevelFunctor`, `phtReal`, `phtInterval`, `phtUnitHeight`,
  `phtAngular`, `phtAngular_eq_cosFunctor_comp`, `phtUnitHeight_eq_negArccosFunctor_comp`.
- `Papers.arxiv_2507_22816.phtRealDist`, `phtInterleavingDist`, `phtUnitHeightDist`,
  `phtAngularDist`, `phtRealInterleavingOfBound`, `phtUnitHeightInterleaving`,
  `phtAngularInterleaving`.
- `Papers.arxiv_2507_22816.UnboundedSpaceTime`, `unboundedSliceFunctor`,
  `unboundedSpaceTimeIncl`, `IsCoherentRealMap`, `coherentReal_kan_extension`,
  `exists_lipschitz_extension_of_coherentReal`.
- `Papers.arxiv_2507_22816.CappedSpaceTime`, `StrictSpaceTime`, `cappedSliceFunctor`,
  `cappedSpaceTimeIncl`, `IsCoherentCappedMap`, `coherentCapped_interleaving`,
  `coherentCapped_lipschitz`, `phtEuclidSpaceTimeFunctor`, `phtGeodesicSpaceTimeFunctor`,
  `isCoherentCappedMap_phtUnitHeight`, `isCoherentCappedMap_phtAngular`, `cor_pht_lipschitz`.
- `Papers.arxiv_2507_22816.spaceTimeLeftKan`, `spaceTimeRightKan`, `spaceTimeCenterKan`,
  `leftKanSliceExt`, `rightKanSliceExt`, `centerKanSliceExt`, `leftKanPHTUnitHeight`,
  `rightKanPHTUnitHeight`, `centerKanPHTUnitHeight`, `leftKanPHTAngular`, `rightKanPHTAngular`,
  `centerKanPHTAngular`, `pastLightConeSet`, `futureLightConeSet`,
  `costructuredArrowEquivPastLightCone`, `isZero_leftKanSliceExt_of_empty_lightCone`,
  `leftKanSliceExt_iso_biprod_of_two_dir_gap`, `pht_lipschitz_extension_unitHeight`,
  `pht_lipschitz_extension_angular`.

## Source correspondence

- Sections 2.2 & 2.4 (`\label{defn:map version}`, lines 280–370): `phtReal`,
  `phtUnitHeight`, `phtAngular`, `phtAngular_eq_cosFunctor_comp`,
  `phtUnitHeight_eq_negArccosFunctor_comp`, `realInterleavingDist_phtReal_le_of_norm_le`.
- Sections 2.5–2.6 & Appendix B.1 (`\label{def:PHT-distance}`, lines 372–405 & 1077–1096):
  `phtRealDist`,
  `phtInterleavingDist`, `phtUnitHeightInterleaving`, `phtAngularInterleaving`.
- Section 3 (`\label{old deSilva theorem}`, lines 460–465): `UnboundedSpaceTime`,
  `coherentReal_kan_extension`, `exists_lipschitz_extension_of_coherentReal`.
- Section 3.1 (`\label{lem: 1lipschitz category}`, lines 476–556): `CappedSpaceTime`,
  `coherentCapped_lipschitz`,
  `isCoherentCappedMap_phtUnitHeight`, `isCoherentCappedMap_phtAngular`, `cor_pht_lipschitz`.
- Sections 3.2–3.4 (`\label{rem:disconnected-light-cone}`, lines 566–746):
  `costructuredArrowEquivPastLightCone`, `isZero_leftKanSliceExt_of_empty_lightCone`,
  `leftKanSliceExt_iso_biprod_of_two_dir_gap`, `kanSliceExt_lipschitz_extension`,
  `pht_lipschitz_extension_unitHeight`, `pht_lipschitz_extension_angular`.

## Formalization Notes

- Section 3.1 (lines 483–503) & Section 3.3, Examples 3.8–3.9 (`arXiv:2507.22816`): including
  top-cap morphisms `(v, α) ≤ (w, sSup X)` (`CappedSpaceTime`) makes global Lipschitz stability
  hold at `sSup X` while extending right/center Kan barcodes on `𝔻²` to `θ = 0`; omitting them
  (`StrictSpaceTime`) recovers the strict light-cone barcodes printed in Examples 3.8–3.9.
-/

@[expose] public section

open CategoryTheory
open scoped NNReal ENNReal

namespace Papers.arxiv_2507_22816

noncomputable section

universe u

/-! ### Section 1: Sublevel Singular Homology and the Persistent Homology Transform -/

/-- Degree-`n` singular homology functor `TopCat.{0} ⥤ ModuleCat.{u} 𝓀` over a field `𝓀`. -/
def singularHomologyVect (𝓀 : Type u) [Field 𝓀] (n : ℕ) : TopCat.{0} ⥤ ModuleCat.{u} 𝓀 :=
  (AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{u} 𝓀) n).obj (ModuleCat.of 𝓀 𝓀)

lemma singularHomologyVect_def (𝓀 : Type u) [Field 𝓀] (n : ℕ) : singularHomologyVect 𝓀 n =
    (AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{u} 𝓀) n).obj
      (ModuleCat.of 𝓀 𝓀) := rfl
@[simp] lemma singularHomologyVect_obj (𝓀 : Type u) [Field 𝓀] (n : ℕ) (T : TopCat.{0}) :
    (singularHomologyVect 𝓀 n).obj T =
      ((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{u} 𝓀) n).obj
        (ModuleCat.of 𝓀 𝓀)).obj T := rfl
lemma singularHomologyVect_map (𝓀 : Type u) [Field 𝓀] (n : ℕ) {T₁ T₂ : TopCat.{0}} (f : T₁ ⟶ T₂) :
    (singularHomologyVect 𝓀 n).map f =
      ((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{u} 𝓀) n).obj
        (ModuleCat.of 𝓀 𝓀)).map f := rfl

/-- Topological directional sublevel filtration functor `ℝ ⥤ TopCat.{0}` sending `t` to
`TopCat.of ↥(heightSublevel M v t)` and `t₁ ≤ t₂` to subspace inclusion. -/
def heightSublevelFunctor {d : ℕ} (M : Set (Euclid d)) (v : Euclid d) : ℝ ⥤ TopCat.{0} where
  obj t := TopCat.of ↥(heightSublevel M v t)
  map h := TopCat.ofHom (ContinuousMap.inclusion (heightSublevel_mono h.le))
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl

lemma heightSublevelFunctor_def {d : ℕ} (M : Set (Euclid d)) (v : Euclid d) :
    heightSublevelFunctor M v =
      { obj := fun t ↦ TopCat.of ↥(heightSublevel M v t)
        map := fun h ↦ TopCat.ofHom (ContinuousMap.inclusion (heightSublevel_mono h.le))
        map_id := fun _ ↦ by ext x; rfl, map_comp := fun _ _ ↦ by ext x; rfl } := rfl
@[simp, grind =] lemma heightSublevelFunctor_obj {d : ℕ} (M : Set (Euclid d)) (v : Euclid d)
    (t : ℝ) : (heightSublevelFunctor M v).obj t = TopCat.of ↥(heightSublevel M v t) := rfl
@[simp] lemma heightSublevelFunctor_map {d : ℕ} (M : Set (Euclid d)) (v : Euclid d) {t₁ t₂ : ℝ}
    (h : t₁ ⟶ t₂) : (heightSublevelFunctor M v).map h =
      TopCat.ofHom (ContinuousMap.inclusion (heightSublevel_mono h.le)) := rfl

/-- Natural isomorphism between `TauCeti.sublevelFunctor` on `↥M` for the restricted directional
height function and `heightSublevelFunctor M v`, mediated levelwise by `sublevelSubtypeHomeomorph`.
-/
def sublevelFunctorIsoHeightSublevelFunctor {d : ℕ} (M : Set (Euclid d)) (v : Euclid d) :
    TauCeti.sublevelFunctor (fun x : ↥M ↦ heightFun v (x : Euclid d)) ≅ heightSublevelFunctor M v :=
  NatIso.ofComponents (fun t ↦ TopCat.isoOfHomeo (sublevelSubtypeHomeomorph M v t))
    (fun {_ _} _ ↦ by ext x; rfl)
@[simp] lemma sublevelFunctorIsoHeightSublevelFunctor_hom_app {d : ℕ} (M : Set (Euclid d))
    (v : Euclid d) (t : ℝ) : (sublevelFunctorIsoHeightSublevelFunctor M v).hom.app t =
      (TopCat.isoOfHomeo (sublevelSubtypeHomeomorph M v t)).hom := rfl
@[simp] lemma sublevelFunctorIsoHeightSublevelFunctor_inv_app {d : ℕ} (M : Set (Euclid d))
    (v : Euclid d) (t : ℝ) : (sublevelFunctorIsoHeightSublevelFunctor M v).inv.app t =
      (TopCat.isoOfHomeo (sublevelSubtypeHomeomorph M v t)).inv := rfl

/-- Order-inclusion functor `↥X ⥤ ℝ` of a parameter subset `X ⊆ ℝ`. -/
def intervalInclFunctor (X : Set ℝ) : ↥X ⥤ ℝ :=
  { obj := fun x ↦ (x : ℝ), map := fun h ↦ homOfLE (Subtype.coe_le_coe.mpr h.le) }
lemma intervalInclFunctor_def (X : Set ℝ) : intervalInclFunctor X =
    { obj := fun x ↦ (x : ℝ), map := fun h ↦ homOfLE (Subtype.coe_le_coe.mpr h.le) } := rfl
@[simp, grind =] lemma intervalInclFunctor_obj (X : Set ℝ) (x : ↥X) :
    (intervalInclFunctor X).obj x = (x : ℝ) := rfl
@[simp] lemma intervalInclFunctor_map (X : Set ℝ) {x y : ↥X} (h : x ⟶ y) :
    (intervalInclFunctor X).map h = homOfLE (Subtype.coe_le_coe.mpr h.le) := rfl

section PHTDefinitions

variable (𝓀 : Type u) [Field 𝓀] {d : ℕ}

/-- Persistent Homology Transform over `ℝ`: `phtReal 𝓀 M n v` sends `t ↦ H_n(M_{v, t}; 𝓀)`. -/
def phtReal (M : Set (Euclid d)) (n : ℕ) (v : SphereDir d) : PersistenceModule 𝓀 :=
  heightSublevelFunctor M (v : Euclid d) ⋙ singularHomologyVect 𝓀 n
lemma phtReal_def (M : Set (Euclid d)) (n : ℕ) (v : SphereDir d) :
    phtReal 𝓀 M n v = heightSublevelFunctor M (v : Euclid d) ⋙ singularHomologyVect 𝓀 n := rfl
lemma phtReal_obj (M : Set (Euclid d)) (n : ℕ) (v : SphereDir d) (t : ℝ) :
    (phtReal 𝓀 M n v).obj t =
      (singularHomologyVect 𝓀 n).obj (TopCat.of ↥(heightSublevel M (v : Euclid d) t)) := rfl
lemma phtReal_map (M : Set (Euclid d)) (n : ℕ) (v : SphereDir d) {t₁ t₂ : ℝ} (h : t₁ ⟶ t₂) :
    (phtReal 𝓀 M n v).map h = (singularHomologyVect 𝓀 n).map
      (TopCat.ofHom (ContinuousMap.inclusion (heightSublevel_mono h.le))) := rfl

/-- Natural isomorphism between `TauCeti.sublevelFunctor` composed with singular homology and
`phtReal 𝓀 M n v`. -/
def sublevelHomologyIsoPhtReal (M : Set (Euclid d)) (n : ℕ) (v : SphereDir d) :
    TauCeti.sublevelFunctor (fun x : ↥M ↦ heightFun (v : Euclid d) (x : Euclid d)) ⋙
        singularHomologyVect 𝓀 n ≅ phtReal 𝓀 M n v :=
  Functor.isoWhiskerRight (sublevelFunctorIsoHeightSublevelFunctor M (v : Euclid d))
    (singularHomologyVect 𝓀 n)

/-- Interval-restricted Persistent Homology Transform `↥X ⥤ ModuleCat.{u} 𝓀` in direction `v`. -/
def phtInterval (X : Set ℝ) (M : Set (Euclid d)) (n : ℕ) (v : SphereDir d) :
    IntervalPersistenceModule X 𝓀 := intervalInclFunctor X ⋙ phtReal 𝓀 M n v
lemma phtInterval_def (X : Set ℝ) (M : Set (Euclid d)) (n : ℕ) (v : SphereDir d) :
    phtInterval 𝓀 X M n v = intervalInclFunctor X ⋙ phtReal 𝓀 M n v := rfl
lemma phtInterval_obj (X : Set ℝ) (M : Set (Euclid d)) (n : ℕ) (v : SphereDir d) (x : ↥X) :
    (phtInterval 𝓀 X M n v).obj x =
      (singularHomologyVect 𝓀 n).obj (TopCat.of ↥(heightSublevel M (v : Euclid d) (x : ℝ))) := rfl
lemma phtInterval_map (X : Set ℝ) (M : Set (Euclid d)) (n : ℕ) (v : SphereDir d) {x y : ↥X}
    (h : x ⟶ y) : (phtInterval 𝓀 X M n v).map h =
      (singularHomologyVect 𝓀 n).map (TopCat.ofHom (ContinuousMap.inclusion
        (heightSublevel_mono (Subtype.coe_le_coe.mpr h.le)))) := rfl

/-- Euclidean unit-height Persistent Homology Transform on `𝕀 = [-1, 1]`. -/
def phtUnitHeight (M : Set (Euclid d)) (n : ℕ) (v : SphereDir d) :
    IntervalPersistenceModule unitHeightInterval 𝓀 := phtInterval 𝓀 unitHeightInterval M n v
lemma phtUnitHeight_def (M : Set (Euclid d)) (n : ℕ) (v : SphereDir d) :
    phtUnitHeight 𝓀 M n v = phtInterval 𝓀 unitHeightInterval M n v := rfl
lemma phtUnitHeight_obj (M : Set (Euclid d)) (n : ℕ) (v : SphereDir d) (t : ↥unitHeightInterval) :
    (phtUnitHeight 𝓀 M n v).obj t =
      (singularHomologyVect 𝓀 n).obj (TopCat.of ↥(heightSublevel M (v : Euclid d) (t : ℝ))) := rfl
lemma phtUnitHeight_map (M : Set (Euclid d)) (n : ℕ) (v : SphereDir d)
    {t₁ t₂ : ↥unitHeightInterval} (h : t₁ ⟶ t₂) : (phtUnitHeight 𝓀 M n v).map h =
      (singularHomologyVect 𝓀 n).map (TopCat.ofHom (ContinuousMap.inclusion
        (heightSublevel_mono (Subtype.coe_le_coe.mpr h.le)))) := rfl

/-- Angular Persistent Homology Transform on `Θ = [-π, 0]` sending `θ` to `H_n(M_{v, cos θ}; 𝓀)`. -/
def phtAngular (M : Set (Euclid d)) (n : ℕ) (v : SphereDir d) :
    IntervalPersistenceModule angularInterval 𝓀 := cosFunctor ⋙ phtUnitHeight 𝓀 M n v
lemma phtAngular_def (M : Set (Euclid d)) (n : ℕ) (v : SphereDir d) :
    phtAngular 𝓀 M n v = cosFunctor ⋙ phtUnitHeight 𝓀 M n v := rfl
lemma phtAngular_obj (M : Set (Euclid d)) (n : ℕ) (v : SphereDir d) (θ : ↥angularInterval) :
    (phtAngular 𝓀 M n v).obj θ = (singularHomologyVect 𝓀 n).obj
      (TopCat.of ↥(heightSublevel M (v : Euclid d) (Real.cos (θ : ℝ)))) := rfl
lemma phtAngular_map (M : Set (Euclid d)) (n : ℕ) (v : SphereDir d) {θ₁ θ₂ : ↥angularInterval}
    (h : θ₁ ⟶ θ₂) : (phtAngular 𝓀 M n v).map h =
      (singularHomologyVect 𝓀 n).map (TopCat.ofHom (ContinuousMap.inclusion
        (heightSublevel_cos_mono θ₁.2 θ₂.2 (Subtype.coe_le_coe.mpr h.le)))) := rfl

/-- Exact coordinate-change identity `phtAngular = cosFunctor ⋙ phtUnitHeight`. -/
theorem phtAngular_eq_cosFunctor_comp (M : Set (Euclid d)) (n : ℕ) (v : SphereDir d) :
    phtAngular 𝓀 M n v = cosFunctor ⋙ phtUnitHeight 𝓀 M n v := rfl

/-- Exact inverse coordinate-change identity `phtUnitHeight = negArccosFunctor ⋙ phtAngular`. -/
theorem phtUnitHeight_eq_negArccosFunctor_comp (M : Set (Euclid d)) (n : ℕ) (v : SphereDir d) :
    phtUnitHeight 𝓀 M n v = negArccosFunctor ⋙ phtAngular 𝓀 M n v := by
  change phtUnitHeight 𝓀 M n v = (negArccosFunctor ⋙ cosFunctor) ⋙ phtUnitHeight 𝓀 M n v
  rw [negArccosFunctor_comp_cosFunctor]; rfl

/-- Canonical natural isomorphism `phtAngular 𝓀 M n v ≅ cosFunctor ⋙ phtUnitHeight 𝓀 M n v`. -/
def phtAngularIsoCosComp (M : Set (Euclid d)) (n : ℕ) (v : SphereDir d) :
    phtAngular 𝓀 M n v ≅ cosFunctor ⋙ phtUnitHeight 𝓀 M n v :=
  eqToIso (phtAngular_eq_cosFunctor_comp 𝓀 M n v)

/-- Canonical natural isomorphism `phtUnitHeight 𝓀 M n v ≅ negArccosFunctor ⋙ phtAngular 𝓀 M n v`.
-/
def phtUnitHeightIsoNegArccosComp (M : Set (Euclid d)) (n : ℕ) (v : SphereDir d) :
    phtUnitHeight 𝓀 M n v ≅ negArccosFunctor ⋙ phtAngular 𝓀 M n v :=
  eqToIso (phtUnitHeight_eq_negArccosFunctor_comp 𝓀 M n v)

end PHTDefinitions

/-! ### Section 2: PHT Interleaving Distances and Direct Lipschitz Stability -/

section PHTDistances
variable {d : ℕ} {C : Type*} [Category* C]

/-- Supremum interleaving distance across $\mathbb{S}^{d-1}$ between $\mathbb{R}$-indexed
directional persistence families `F₁ F₂ : SphereDir d → (ℝ ⥤ C)`. -/
def phtRealDist (F₁ F₂ : SphereDir d → (ℝ ⥤ C)) : ℝ≥0∞ :=
  ⨆ v : SphereDir d, realInterleavingDist (F₁ v) (F₂ v)
lemma phtRealDist_def (F₁ F₂ : SphereDir d → (ℝ ⥤ C)) :
    phtRealDist F₁ F₂ = ⨆ v : SphereDir d, realInterleavingDist (F₁ v) (F₂ v) := rfl
theorem phtRealDist_le_iff {F₁ F₂ : SphereDir d → (ℝ ⥤ C)} {c : ℝ≥0∞} :
    phtRealDist F₁ F₂ ≤ c ↔ ∀ v : SphereDir d, realInterleavingDist (F₁ v) (F₂ v) ≤ c :=
  iSup_le_iff
theorem le_phtRealDist (F₁ F₂ : SphereDir d → (ℝ ⥤ C)) (v : SphereDir d) :
    realInterleavingDist (F₁ v) (F₂ v) ≤ phtRealDist F₁ F₂ :=
  le_iSup (fun w : SphereDir d ↦ realInterleavingDist (F₁ w) (F₂ w)) v
@[simp] theorem phtRealDist_self (F : SphereDir d → (ℝ ⥤ C)) : phtRealDist F F = 0 := by
  simp [phtRealDist]
theorem phtRealDist_comm (F₁ F₂ : SphereDir d → (ℝ ⥤ C)) : phtRealDist F₁ F₂ = phtRealDist F₂ F₁ :=
  by simp only [phtRealDist, realInterleavingDist_comm]
theorem phtRealDist_triangle (F₁ F₂ F₃ : SphereDir d → (ℝ ⥤ C)) :
    phtRealDist F₁ F₃ ≤ phtRealDist F₁ F₂ + phtRealDist F₂ F₃ :=
  phtRealDist_le_iff.mpr fun v ↦
    (realInterleavingDist_triangle (F₁ v) (F₂ v) (F₃ v)).trans
      (add_le_add (le_phtRealDist F₁ F₂ v) (le_phtRealDist F₂ F₃ v))

/-- Supremum capped interleaving distance across $\mathbb{S}^{d-1}$ between `X`-indexed directional
persistence families `F₁ F₂ : SphereDir d → (↥X ⥤ C)`. -/
def phtInterleavingDist {X : Set ℝ} (hX : IsCappedInterval X)
    (F₁ F₂ : SphereDir d → (↥X ⥤ C)) : ℝ≥0∞ :=
  ⨆ v : SphereDir d, cappedInterleavingDist hX (F₁ v) (F₂ v)
lemma phtInterleavingDist_def {X : Set ℝ} (hX : IsCappedInterval X)
    (F₁ F₂ : SphereDir d → (↥X ⥤ C)) :
    phtInterleavingDist hX F₁ F₂ = ⨆ v : SphereDir d, cappedInterleavingDist hX (F₁ v) (F₂ v) := rfl
theorem phtInterleavingDist_le_iff {X : Set ℝ} {hX : IsCappedInterval X}
    {F₁ F₂ : SphereDir d → (↥X ⥤ C)} {c : ℝ≥0∞} :
    phtInterleavingDist hX F₁ F₂ ≤ c ↔
      ∀ v : SphereDir d, cappedInterleavingDist hX (F₁ v) (F₂ v) ≤ c := iSup_le_iff
theorem le_phtInterleavingDist {X : Set ℝ} (hX : IsCappedInterval X)
    (F₁ F₂ : SphereDir d → (↥X ⥤ C)) (v : SphereDir d) :
    cappedInterleavingDist hX (F₁ v) (F₂ v) ≤ phtInterleavingDist hX F₁ F₂ :=
  le_iSup (fun w : SphereDir d ↦ cappedInterleavingDist hX (F₁ w) (F₂ w)) v
@[simp] theorem phtInterleavingDist_self {X : Set ℝ} (hX : IsCappedInterval X)
    (F : SphereDir d → (↥X ⥤ C)) : phtInterleavingDist hX F F = 0 := by simp [phtInterleavingDist]
theorem phtInterleavingDist_comm {X : Set ℝ} (hX : IsCappedInterval X)
    (F₁ F₂ : SphereDir d → (↥X ⥤ C)) :
    phtInterleavingDist hX F₁ F₂ = phtInterleavingDist hX F₂ F₁ := by
  simp only [phtInterleavingDist, cappedInterleavingDist_comm]
theorem phtInterleavingDist_triangle {X : Set ℝ} (hX : IsCappedInterval X)
    (F₁ F₂ F₃ : SphereDir d → (↥X ⥤ C)) :
    phtInterleavingDist hX F₁ F₃ ≤ phtInterleavingDist hX F₁ F₂ + phtInterleavingDist hX F₂ F₃ :=
  phtInterleavingDist_le_iff.mpr fun v ↦
    (cappedInterleavingDist_triangle hX (F₁ v) (F₂ v) (F₃ v)).trans
      (add_le_add (le_phtInterleavingDist hX F₁ F₂ v) (le_phtInterleavingDist hX F₂ F₃ v))

end PHTDistances

section PHTShapeDistances
variable (𝓀 : Type u) [Field 𝓀] {d : ℕ}

/-- PHT interleaving distance on `𝕀 = [-1, 1]` between shapes `M N : Set (Euclid d)`. -/
def phtUnitHeightDist (M N : Set (Euclid d)) (n : ℕ) : ℝ≥0∞ :=
  phtInterleavingDist isCappedInterval_unitHeightInterval
    (phtUnitHeight 𝓀 M n) (phtUnitHeight 𝓀 N n)
lemma phtUnitHeightDist_def (M N : Set (Euclid d)) (n : ℕ) :
    phtUnitHeightDist 𝓀 M N n = phtInterleavingDist isCappedInterval_unitHeightInterval
      (phtUnitHeight 𝓀 M n) (phtUnitHeight 𝓀 N n) := rfl
@[simp] theorem phtUnitHeightDist_self (M : Set (Euclid d)) (n : ℕ) :
    phtUnitHeightDist 𝓀 M M n = 0 := phtInterleavingDist_self isCappedInterval_unitHeightInterval _
theorem phtUnitHeightDist_comm (M N : Set (Euclid d)) (n : ℕ) :
    phtUnitHeightDist 𝓀 M N n = phtUnitHeightDist 𝓀 N M n :=
  phtInterleavingDist_comm isCappedInterval_unitHeightInterval _ _
theorem phtUnitHeightDist_triangle (L M N : Set (Euclid d)) (n : ℕ) :
    phtUnitHeightDist 𝓀 L N n ≤ phtUnitHeightDist 𝓀 L M n + phtUnitHeightDist 𝓀 M N n :=
  phtInterleavingDist_triangle isCappedInterval_unitHeightInterval _ _ _

/-- Angular PHT interleaving distance on `Θ = [-π, 0]` between shapes `M N : Set (Euclid d)`. -/
def phtAngularDist (M N : Set (Euclid d)) (n : ℕ) : ℝ≥0∞ :=
  phtInterleavingDist isCappedInterval_angularInterval (phtAngular 𝓀 M n) (phtAngular 𝓀 N n)
lemma phtAngularDist_def (M N : Set (Euclid d)) (n : ℕ) :
    phtAngularDist 𝓀 M N n = phtInterleavingDist isCappedInterval_angularInterval
      (phtAngular 𝓀 M n) (phtAngular 𝓀 N n) := rfl
@[simp] theorem phtAngularDist_self (M : Set (Euclid d)) (n : ℕ) : phtAngularDist 𝓀 M M n = 0 :=
  phtInterleavingDist_self isCappedInterval_angularInterval _
theorem phtAngularDist_comm (M N : Set (Euclid d)) (n : ℕ) :
    phtAngularDist 𝓀 M N n = phtAngularDist 𝓀 N M n :=
  phtInterleavingDist_comm isCappedInterval_angularInterval _ _
theorem phtAngularDist_triangle (L M N : Set (Euclid d)) (n : ℕ) :
    phtAngularDist 𝓀 L N n ≤ phtAngularDist 𝓀 L M n + phtAngularDist 𝓀 M N n :=
  phtInterleavingDist_triangle isCappedInterval_angularInterval _ _ _

end PHTShapeDistances

private lemma heightSublevel_subset_of_norm_le {d : ℕ} {M : Set (Euclid d)} {R : ℝ}
    (hM : ∀ x ∈ M, ‖x‖ ≤ R) (v w : SphereDir d) (t : ℝ) :
    heightSublevel M (v : Euclid d) t ⊆
      heightSublevel M (w : Euclid d) (t + R * euclidSphereDist v w) := by
  intro x hx
  have hdiff : heightFun (w : Euclid d) x - heightFun (v : Euclid d) x ≤
      R * euclidSphereDist v w :=
    calc
      heightFun (w : Euclid d) x - heightFun (v : Euclid d) x
        ≤ |heightFun (w : Euclid d) x - heightFun (v : Euclid d) x| := le_abs_self _
      _ ≤ ‖x‖ * ‖(w : Euclid d) - (v : Euclid d)‖ := abs_heightFun_sub_le _ _ _
      _ ≤ R * ‖(w : Euclid d) - (v : Euclid d)‖ :=
          mul_le_mul_of_nonneg_right (hM x hx.1) (norm_nonneg _)
      _ = R * euclidSphereDist v w := by
          rw [← euclidSphereDist_eq_norm_sub, euclidSphereDist_comm]
  exact ⟨hx.1, by linarith [hx.2]⟩

/-- Topological `(R * d_2(v, w))`-interleaving between directional sublevel filtrations of any
bounded shape `M ⊆ ℝ^d` (`∀ x ∈ M, ‖x‖ ≤ R`, `0 ≤ R`). -/
def heightSublevelInterleavingOfBound {d : ℕ} {M : Set (Euclid d)} {R : ℝ} (hR : 0 ≤ R)
    (hM : ∀ x ∈ M, ‖x‖ ≤ R) (v w : SphereDir d) :
    CategoryTheory.Interleaving (heightSublevelFunctor M (v : Euclid d))
      (heightSublevelFunctor M (w : Euclid d)) (mul_nonneg hR (euclidSphereDist_nonneg v w)) where
  φ t := TopCat.ofHom (ContinuousMap.inclusion (by exact heightSublevel_subset_of_norm_le hM v w t))
  ψ t := TopCat.ofHom (ContinuousMap.inclusion (by
    rw [euclidSphereDist_comm v w]; exact heightSublevel_subset_of_norm_le hM w v t))
  naturality_φ _ := by ext x; rfl
  naturality_ψ _ := by ext x; rfl
  φ_ψ _ := by ext x; rfl
  ψ_φ _ := by ext x; rfl

/-- Explicit `(R * d_2(v, w))`-interleaving on `ℝ` between `phtReal 𝓀 M n v` and `phtReal 𝓀 M n w`
for any shape `M ⊆ ℝ^d` bounded in norm by `R ≥ 0`. -/
def phtRealInterleavingOfBound (𝓀 : Type u) [Field 𝓀] {d : ℕ} {M : Set (Euclid d)} {R : ℝ}
    (hR : 0 ≤ R) (hM : ∀ x ∈ M, ‖x‖ ≤ R) (n : ℕ) (v w : SphereDir d) :
    CategoryTheory.Interleaving (phtReal 𝓀 M n v) (phtReal 𝓀 M n w)
      (mul_nonneg hR (euclidSphereDist_nonneg v w)) :=
  (heightSublevelInterleavingOfBound hR hM v w).whiskerRight (singularHomologyVect 𝓀 n)

/-- Unrescaled Lipschitz bound on `phtReal`: if `∀ x ∈ M, ‖x‖ ≤ R` (`0 ≤ R`), then
`realInterleavingDist (phtReal 𝓀 M n v) (phtReal 𝓀 M n w) ≤ ENNReal.ofReal (R * d_2(v, w))`. -/
theorem realInterleavingDist_phtReal_le_of_norm_le (𝓀 : Type u) [Field 𝓀] {d : ℕ}
    {M : Set (Euclid d)} {R : ℝ} (hR : 0 ≤ R) (hM : ∀ x ∈ M, ‖x‖ ≤ R) (n : ℕ) (v w : SphereDir d) :
    realInterleavingDist (phtReal 𝓀 M n v) (phtReal 𝓀 M n w) ≤
      ENNReal.ofReal (R * euclidSphereDist v w) :=
  realInterleavingDist_le_of_interleaving (phtRealInterleavingOfBound 𝓀 hR hM n v w)

private lemma heightSublevel_subset_cappedShift_unitHeight {d : ℕ} {M : Set (Euclid d)}
    (hM : M ⊆ unitClosedBall d) (v w : SphereDir d) {ε : ℝ} (hε : 0 ≤ ε)
    (hdist : euclidSphereDist v w ≤ ε) (t : ↥unitHeightInterval) :
    heightSublevel M (v : Euclid d) (t : ℝ) ⊆
      heightSublevel M (w : Euclid d)
        (((cappedShiftFunctor isCappedInterval_unitHeightInterval ε hε).obj t :
          ↥unitHeightInterval) : ℝ) := by
  simp only [cappedShiftFunctor_obj_coe, sSup_unitHeightInterval]
  rcases le_total ((t : ℝ) + ε) 1 with hcap | hcap
  · rw [min_eq_left hcap]; exact heightSublevel_subset_of_euclidSphereDist hM v w (by linarith)
  · rw [min_eq_right hcap, heightSublevel_one_eq_self hM w]
    exact heightSublevel_subset M (v : Euclid d) (t : ℝ)

/-- Explicit `d_2(v, w)` capped interleaving on `𝕀 = [-1, 1]` between `phtUnitHeight 𝓀 M n v` and
`phtUnitHeight 𝓀 M n w` for any shape `M ⊆ unitClosedBall d`. -/
def phtUnitHeightInterleaving (𝓀 : Type u) [Field 𝓀] {d : ℕ} {M : Set (Euclid d)}
    (hM : M ⊆ unitClosedBall d) (n : ℕ) (v w : SphereDir d) :
    CappedInterleaving isCappedInterval_unitHeightInterval
      (phtUnitHeight 𝓀 M n v) (phtUnitHeight 𝓀 M n w) (euclidSphereDist_nonneg v w) :=
  CappedInterleaving.whiskerRight
    (U := intervalInclFunctor unitHeightInterval ⋙ heightSublevelFunctor M (v : Euclid d))
    (V := intervalInclFunctor unitHeightInterval ⋙ heightSublevelFunctor M (w : Euclid d))
    { φ := fun t ↦ TopCat.ofHom (ContinuousMap.inclusion (by
        exact heightSublevel_subset_cappedShift_unitHeight hM v w (euclidSphereDist_nonneg v w)
          le_rfl t))
      ψ := fun t ↦ TopCat.ofHom (ContinuousMap.inclusion (by
        exact heightSublevel_subset_cappedShift_unitHeight hM w v (euclidSphereDist_nonneg v w)
          (euclidSphereDist_comm w v).le t))
      naturality_φ := fun _ ↦ by ext x; rfl
      naturality_ψ := fun _ ↦ by ext x; rfl
      φ_ψ := fun _ ↦ by ext x; rfl
      ψ_φ := fun _ ↦ by ext x; rfl }
    (singularHomologyVect 𝓀 n)

/-- Direct 1-Lipschitz stability of `phtUnitHeight` with respect to `euclidSphereDist` on
`M ⊆ unitClosedBall d`. -/
theorem cappedInterleavingDist_phtUnitHeight_le (𝓀 : Type u) [Field 𝓀] {d : ℕ}
    {M : Set (Euclid d)} (hM : M ⊆ unitClosedBall d) (n : ℕ) (v w : SphereDir d) :
    cappedInterleavingDist isCappedInterval_unitHeightInterval
        (phtUnitHeight 𝓀 M n v) (phtUnitHeight 𝓀 M n w) ≤
      ENNReal.ofReal (euclidSphereDist v w) :=
  cappedInterleavingDist_le_of_interleaving (phtUnitHeightInterleaving 𝓀 hM n v w)

private lemma heightSublevel_cos_subset_cappedShift_angular {d : ℕ} {M : Set (Euclid d)}
    (hM : M ⊆ unitClosedBall d) (v w : SphereDir d) {ε : ℝ} (hε : 0 ≤ ε)
    (hdist : geodesicSphereDist v w ≤ ε) (θ : ↥angularInterval) :
    heightSublevel M (v : Euclid d) (Real.cos (θ : ℝ)) ⊆
      heightSublevel M (w : Euclid d)
        (Real.cos (((cappedShiftFunctor isCappedInterval_angularInterval ε hε).obj θ :
          ↥angularInterval) : ℝ)) := by
  let θ' : ↥angularInterval := (cappedShiftFunctor isCappedInterval_angularInterval ε hε).obj θ
  change heightSublevel M (v : Euclid d) (Real.cos (θ : ℝ)) ⊆
    heightSublevel M (w : Euclid d) (Real.cos (θ' : ℝ))
  have hθ'_eq : (θ' : ℝ) = min ((θ : ℝ) + ε) 0 := by simp [θ', cappedShiftFunctor_obj_coe]
  rcases le_total ((θ : ℝ) + ε) 0 with hcap | hcap
  · have hval : (θ' : ℝ) = (θ : ℝ) + ε := hθ'_eq.trans (min_eq_left hcap)
    exact heightSublevel_cos_subset_of_geodesicSphereDist hM v w θ.2 θ'.2 (by linarith)
  · have hval : (θ' : ℝ) = 0 := hθ'_eq.trans (min_eq_right hcap)
    rw [hval, heightSublevel_cos_zero_eq_self hM w]
    exact heightSublevel_subset M (v : Euclid d) (Real.cos (θ : ℝ))

/-- Explicit `d_g(v, w)` capped interleaving on `Θ = [-π, 0]` between `phtAngular 𝓀 M n v` and
`phtAngular 𝓀 M n w` for any shape `M ⊆ unitClosedBall d`. -/
def phtAngularInterleaving (𝓀 : Type u) [Field 𝓀] {d : ℕ} {M : Set (Euclid d)}
    (hM : M ⊆ unitClosedBall d) (n : ℕ) (v w : SphereDir d) :
    CappedInterleaving isCappedInterval_angularInterval
      (phtAngular 𝓀 M n v) (phtAngular 𝓀 M n w) (geodesicSphereDist_nonneg v w) :=
  CappedInterleaving.whiskerRight
    (U := cosFunctor ⋙ intervalInclFunctor unitHeightInterval ⋙
      heightSublevelFunctor M (v : Euclid d))
    (V := cosFunctor ⋙ intervalInclFunctor unitHeightInterval ⋙
      heightSublevelFunctor M (w : Euclid d))
    { φ := fun θ ↦ TopCat.ofHom (ContinuousMap.inclusion (by
        exact heightSublevel_cos_subset_cappedShift_angular hM v w (geodesicSphereDist_nonneg v w)
          le_rfl θ))
      ψ := fun θ ↦ TopCat.ofHom (ContinuousMap.inclusion (by
        exact heightSublevel_cos_subset_cappedShift_angular hM w v (geodesicSphereDist_nonneg v w)
          (geodesicSphereDist_comm w v).le θ))
      naturality_φ := fun _ ↦ by ext x; rfl
      naturality_ψ := fun _ ↦ by ext x; rfl
      φ_ψ := fun _ ↦ by ext x; rfl
      ψ_φ := fun _ ↦ by ext x; rfl }
    (singularHomologyVect 𝓀 n)

/-- Direct 1-Lipschitz stability of `phtAngular` with respect to `geodesicSphereDist` on
`M ⊆ unitClosedBall d`. -/
theorem cappedInterleavingDist_phtAngular_le (𝓀 : Type u) [Field 𝓀] {d : ℕ}
    {M : Set (Euclid d)} (hM : M ⊆ unitClosedBall d) (n : ℕ) (v w : SphereDir d) :
    cappedInterleavingDist isCappedInterval_angularInterval
        (phtAngular 𝓀 M n v) (phtAngular 𝓀 M n w) ≤
      ENNReal.ofReal (geodesicSphereDist v w) :=
  cappedInterleavingDist_le_of_interleaving (phtAngularInterleaving 𝓀 hM n v w)

/-! ### Section 3: Unbounded Space-Time Category and Lipschitz Extensions on `ℝ` -/

/-- Unbounded metric space-time category `Z × ℝ` over a pseudometric space `Z`, with causal
relation `(z₁, t₁) ≤ (z₂, t₂) ↔ t₁ + dist z₁ z₂ ≤ t₂`. -/
@[ext] structure UnboundedSpaceTime (Z : Type u) where
  /-- Spatial coordinate in `Z`. -/
  pt : Z
  /-- Real filtration parameter in `ℝ`. -/
  param : ℝ

/-- Canonical bijection between `UnboundedSpaceTime Z` and `Z × ℝ`. -/
def unboundedSpaceTimeEquivProd (Z : Type u) : UnboundedSpaceTime Z ≃ Z × ℝ :=
  { toFun := fun p ↦ (p.pt, p.param), invFun := fun p ↦ ⟨p.1, p.2⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Causal preorder `(z₁, s) ≤ (z₂, t) ↔ s + dist z₁ z₂ ≤ t` on `UnboundedSpaceTime Z`. -/
instance instPreorderUnboundedSpaceTime {Z : Type u} [PseudoMetricSpace Z] :
    Preorder (UnboundedSpaceTime Z) where
  le p q := p.param + dist p.pt q.pt ≤ q.param
  le_refl p := by simp [dist_self]
  le_trans p q r hpq hqr := by linarith [dist_triangle p.pt q.pt r.pt]
@[simp, grind =] lemma UnboundedSpaceTime.le_iff {Z : Type u} [PseudoMetricSpace Z]
    {p q : UnboundedSpaceTime Z} : p ≤ q ↔ p.param + dist p.pt q.pt ≤ q.param := Iff.rfl

/-- Fiber slice functor `ℝ ⥤ UnboundedSpaceTime Z` at `z : Z`, sending `t ↦ ⟨z, t⟩`. -/
def unboundedSliceFunctor {Z : Type u} [PseudoMetricSpace Z] (z : Z) :
    ℝ ⥤ UnboundedSpaceTime Z :=
  { obj := fun t ↦ ⟨z, t⟩, map := fun h ↦ homOfLE (by simpa [dist_self] using h.le) }
@[simp, grind =] lemma unboundedSliceFunctor_obj {Z : Type u} [PseudoMetricSpace Z] (z : Z)
    (t : ℝ) : (unboundedSliceFunctor z).obj t = ⟨z, t⟩ := rfl

/-- Full and faithful inclusion functor `UnboundedSpaceTime ↥A ⥤ UnboundedSpaceTime Z`. -/
def unboundedSpaceTimeIncl {Z : Type u} [PseudoMetricSpace Z] (A : Set Z) :
    UnboundedSpaceTime ↥A ⥤ UnboundedSpaceTime Z :=
  { obj := fun p ↦ ⟨p.pt.1, p.param⟩
    map := fun h ↦ homOfLE (by simpa [Subtype.dist_eq] using h.le) }
@[simp, grind =] lemma unboundedSpaceTimeIncl_obj {Z : Type u} [PseudoMetricSpace Z] (A : Set Z)
    (p : UnboundedSpaceTime ↥A) : (unboundedSpaceTimeIncl A).obj p = ⟨p.pt.1, p.param⟩ := rfl
/-- `unboundedSpaceTimeIncl A` is a full functor. -/
instance instFullUnboundedSpaceTimeIncl {Z : Type u} [PseudoMetricSpace Z] (A : Set Z) :
    (unboundedSpaceTimeIncl A).Full :=
  ⟨fun f ↦ ⟨homOfLE (by simpa [Subtype.dist_eq] using f.le), Subsingleton.elim _ _⟩⟩
/-- `unboundedSpaceTimeIncl A` is a faithful functor. -/
instance instFaithfulUnboundedSpaceTimeIncl {Z : Type u} [PseudoMetricSpace Z] (A : Set Z) :
    (unboundedSpaceTimeIncl A).Faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
@[simp] lemma unboundedSliceFunctor_comp_incl {Z : Type u} [PseudoMetricSpace Z] (A : Set Z)
    (a : ↥A) : unboundedSliceFunctor a ⋙ unboundedSpaceTimeIncl A = unboundedSliceFunctor a.1 := rfl

/-- A map `f : W → (ℝ ⥤ C)` out of a pseudometric space `W` is coherent if it arises by slicing a
single functor `G : UnboundedSpaceTime W ⥤ C`. -/
def IsCoherentRealMap {W : Type*} [PseudoMetricSpace W] {C : Type*} [Category* C]
    (f : W → (ℝ ⥤ C)) : Prop :=
  ∃ G : UnboundedSpaceTime W ⥤ C, ∀ w : W, f w = unboundedSliceFunctor w ⋙ G
lemma isCoherentRealMap_def {W : Type*} [PseudoMetricSpace W] {C : Type*} [Category* C]
    (f : W → (ℝ ⥤ C)) : IsCoherentRealMap f =
      (∃ G : UnboundedSpaceTime W ⥤ C, ∀ w : W, f w = unboundedSliceFunctor w ⋙ G) := rfl
@[simp, grind =] lemma isCoherentRealMap_iff {W : Type*} [PseudoMetricSpace W] {C : Type*}
    [Category* C] {f : W → (ℝ ⥤ C)} : IsCoherentRealMap f ↔
      ∃ G : UnboundedSpaceTime W ⥤ C, ∀ w : W, f w = unboundedSliceFunctor w ⋙ G := Iff.rfl

/-- Explicit `(dist z₁ z₂)`-interleaving on `ℝ` between any two slices of a functor
`H : UnboundedSpaceTime Z ⥤ C`. -/
def unboundedSlice_interleaving {Z : Type u} [PseudoMetricSpace Z] {C : Type*} [Category* C]
    (H : UnboundedSpaceTime Z ⥤ C) (z₁ z₂ : Z) :
    CategoryTheory.Interleaving (unboundedSliceFunctor z₁ ⋙ H) (unboundedSliceFunctor z₂ ⋙ H)
      (dist_nonneg : 0 ≤ dist z₁ z₂) where
  φ t := H.map (homOfLE (le_rfl : t + dist z₁ z₂ ≤ t + dist z₁ z₂))
  ψ t := H.map (homOfLE (by rw [dist_comm] : t + dist z₂ z₁ ≤ t + dist z₁ z₂))
  naturality_φ _ := by simp only [Functor.comp_map, ← H.map_comp]; congr 1
  naturality_ψ _ := by simp only [Functor.comp_map, ← H.map_comp]; congr 1
  φ_ψ _ := by simp only [Functor.comp_map, ← H.map_comp]; congr 1
  ψ_φ _ := by simp only [Functor.comp_map, ← H.map_comp]; congr 1

/-- Slicing any functor `H : UnboundedSpaceTime Z ⥤ C` produces a 1-Lipschitz map into `ℝ ⥤ C`
with respect to `realInterleavingDist`. -/
theorem realInterleavingDist_unboundedSlice_le {Z : Type u} [PseudoMetricSpace Z] {C : Type*}
    [Category* C] (H : UnboundedSpaceTime Z ⥤ C) (z₁ z₂ : Z) :
    realInterleavingDist (unboundedSliceFunctor z₁ ⋙ H) (unboundedSliceFunctor z₂ ⋙ H) ≤
      ENNReal.ofReal (dist z₁ z₂) :=
  realInterleavingDist_le_of_interleaving (unboundedSlice_interleaving H z₁ z₂)

/-- Every coherent map `f : W → (ℝ ⥤ C)` is 1-Lipschitz with respect to `realInterleavingDist`. -/
theorem coherentReal_lipschitz {W : Type u} [PseudoMetricSpace W] {C : Type*} [Category* C]
    {f : W → (ℝ ⥤ C)} (hf : IsCoherentRealMap f) (w₁ w₂ : W) :
    realInterleavingDist (f w₁) (f w₂) ≤ ENNReal.ofReal (dist w₁ w₂) := by
  rcases hf with ⟨G, hG⟩; rw [hG w₁, hG w₂]; exact realInterleavingDist_unboundedSlice_le G w₁ w₂

/-- Categorical Kan-extension form of Lipschitz extension on `ℝ`: for any subset `A ⊆ Z` of a
pseudometric space `Z` and coherent map `f : ↥A → PersistenceModule 𝓀`, the pointwise left, center,
and right Kan extensions along `unboundedSpaceTimeIncl A` restrict up to natural isomorphism to `f`
on `A` and define 1-Lipschitz maps `Z → PersistenceModule 𝓀`. -/
theorem coherentReal_kan_extension {Z : Type u} [PseudoMetricSpace Z] (A : Set Z) (𝓀 : Type u)
    [Field 𝓀] {f : ↥A → PersistenceModule 𝓀} (hf : IsCoherentRealMap f) :
    ∃ f_left f_center f_right : Z → PersistenceModule 𝓀,
      (∀ a : ↥A, Nonempty (f_left a.1 ≅ f a) ∧
        Nonempty (f_center a.1 ≅ f a) ∧ Nonempty (f_right a.1 ≅ f a)) ∧
      (∀ z₁ z₂ : Z,
        realInterleavingDist (f_left z₁) (f_left z₂) ≤ ENNReal.ofReal (dist z₁ z₂) ∧
        realInterleavingDist (f_center z₁) (f_center z₂) ≤ ENNReal.ofReal (dist z₁ z₂) ∧
        realInterleavingDist (f_right z₁) (f_right z₂) ≤ ENNReal.ofReal (dist z₁ z₂)) := by
  rcases hf with ⟨G, hG⟩
  let L := unboundedSpaceTimeIncl A
  let H_left := L.pointwiseLeftKanExtension G
  let H_center := pointwiseCenterKanExtension L G
  let H_right := L.pointwiseRightKanExtension G
  refine ⟨fun z ↦ unboundedSliceFunctor z ⋙ H_left,
    fun z ↦ unboundedSliceFunctor z ⋙ H_center,
    fun z ↦ unboundedSliceFunctor z ⋙ H_right, fun a ↦ ?_, fun z₁ z₂ ↦ ?_⟩
  · exact ⟨⟨Functor.isoWhiskerLeft (unboundedSliceFunctor a)
        (pointwiseLeftKanRestrictionIso L G) ≪≫ eqToIso (hG a).symm⟩,
      ⟨Functor.isoWhiskerLeft (unboundedSliceFunctor a)
        (pointwiseCenterKanRestrictionIso L G) ≪≫ eqToIso (hG a).symm⟩,
      ⟨Functor.isoWhiskerLeft (unboundedSliceFunctor a)
        (pointwiseRightKanRestrictionIso L G) ≪≫ eqToIso (hG a).symm⟩⟩
  · exact ⟨realInterleavingDist_unboundedSlice_le H_left z₁ z₂,
      realInterleavingDist_unboundedSlice_le H_center z₁ z₂,
      realInterleavingDist_unboundedSlice_le H_right z₁ z₂⟩

/-- Strict set-theoretic Lipschitz extension theorem on `ℝ`: any coherent map
`f : ↥A → PersistenceModule 𝓀` from a subspace `A ⊆ Z` of a pseudometric space `Z` extends to a
1-Lipschitz map `f_hat : Z → PersistenceModule 𝓀` satisfying `f_hat a.1 = f a` for all `a : ↥A`. -/
theorem exists_lipschitz_extension_of_coherentReal {Z : Type u} [PseudoMetricSpace Z] (A : Set Z)
    (𝓀 : Type u) [Field 𝓀] {f : ↥A → PersistenceModule 𝓀} (hf : IsCoherentRealMap f) :
    ∃ f_hat : Z → PersistenceModule 𝓀,
      (∀ a : ↥A, f_hat a.1 = f a) ∧
      ∀ z₁ z₂ : Z, realInterleavingDist (f_hat z₁) (f_hat z₂) ≤ ENNReal.ofReal (dist z₁ z₂) := by
  classical
  obtain ⟨f_kan, _, _, h_iso, h_lip⟩ := coherentReal_kan_extension A 𝓀 hf
  let f_hat : Z → PersistenceModule 𝓀 := fun z ↦ if hz : z ∈ A then f ⟨z, hz⟩ else f_kan z
  have h_ext : ∀ a : ↥A, f_hat a.1 = f a := fun a ↦ by
    dsimp only [f_hat]; split_ifs with hz
    · rfl
    · exact False.elim (hz a.2)
  have h_dist_zero : ∀ z : Z, realInterleavingDist (f_hat z) (f_kan z) = 0 := fun z ↦ by
    dsimp only [f_hat]; split_ifs with hz
    · obtain ⟨e⟩ := (h_iso ⟨z, hz⟩).1; exact realInterleavingDist_eq_zero_of_iso e.symm
    · exact realInterleavingDist_self (f_kan z)
  refine ⟨f_hat, h_ext, fun z₁ z₂ ↦ ?_⟩
  calc
    realInterleavingDist (f_hat z₁) (f_hat z₂)
      ≤ realInterleavingDist (f_hat z₁) (f_kan z₁) +
          (realInterleavingDist (f_kan z₁) (f_kan z₂) +
            realInterleavingDist (f_kan z₂) (f_hat z₂)) :=
        (realInterleavingDist_triangle _ _ _).trans
          (add_le_add_right (realInterleavingDist_triangle _ _ _) _)
    _ = realInterleavingDist (f_kan z₁) (f_kan z₂) := by
        rw [h_dist_zero z₁, realInterleavingDist_comm (f_kan z₂) (f_hat z₂), h_dist_zero z₂,
          zero_add, add_zero]
    _ ≤ ENNReal.ofReal (dist z₁ z₂) := (h_lip z₁ z₂).1

/-! ### Section 4: Capped and Strict Space-Time Categories and PHT Coherence -/

/-- Capped metric space-time category `Y × ↥X` over a pseudometric space `Y` and parameter subset
`X ⊆ ℝ`, with causal preorder `(v, α) ≤ (w, β)` iff `α + dist v w ≤ β` or
`(BddAbove X ∧ β = sSup X)`. -/
@[ext] structure CappedSpaceTime (Y : Type u) (X : Set ℝ) where
  /-- Spatial direction/point in `Y`. -/
  dir : Y
  /-- Filtration parameter in `↥X`. -/
  param : ↥X

/-- Canonical bijection between `CappedSpaceTime Y X` and `Y × ↥X`. -/
def cappedSpaceTimeEquivProd (Y : Type u) (X : Set ℝ) : CappedSpaceTime Y X ≃ Y × ↥X :=
  { toFun := fun p ↦ (p.dir, p.param), invFun := fun p ↦ ⟨p.1, p.2⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Capped causal preorder on `CappedSpaceTime Y X` with top-cap morphisms at `sSup X`. -/
instance instPreorderCappedSpaceTime {Y : Type u} [PseudoMetricSpace Y] (X : Set ℝ) :
    Preorder (CappedSpaceTime Y X) where
  le p q := (p.param : ℝ) + dist p.dir q.dir ≤ (q.param : ℝ) ∨
    (BddAbove X ∧ (q.param : ℝ) = sSup X)
  le_refl p := Or.inl (by simp [dist_self])
  le_trans p q r hpq hqr := by
    rcases hqr with hqr | ⟨hbdd, hr⟩
    · rcases hpq with hpq | ⟨hbdd, hq⟩
      · exact Or.inl (by linarith [dist_triangle p.dir q.dir r.dir])
      · have hr_le : (r.param : ℝ) ≤ sSup X := le_csSup hbdd r.param.2
        exact Or.inr ⟨hbdd, by linarith [dist_nonneg (x := q.dir) (y := r.dir)]⟩
    · exact Or.inr ⟨hbdd, hr⟩

lemma CappedSpaceTime.le_def {Y : Type u} [PseudoMetricSpace Y] {X : Set ℝ}
    {p q : CappedSpaceTime Y X} : p ≤ q ↔ (p.param : ℝ) + dist p.dir q.dir ≤ (q.param : ℝ) ∨
      (BddAbove X ∧ (q.param : ℝ) = sSup X) := Iff.rfl
lemma CappedSpaceTime.le_iff_of_isCappedInterval {Y : Type u} [PseudoMetricSpace Y]
    {X : Set ℝ} (hX : IsCappedInterval X) {p q : CappedSpaceTime Y X} :
    p ≤ q ↔ (p.param : ℝ) + dist p.dir q.dir ≤ (q.param : ℝ) ∨ (q.param : ℝ) = sSup X := by
  rw [CappedSpaceTime.le_def]; simp [hX.bddAbove]
lemma CappedSpaceTime.le_top {Y : Type u} [PseudoMetricSpace Y] {X : Set ℝ}
    (hX : IsCappedInterval X) (p : CappedSpaceTime Y X) (w : Y) :
    p ≤ ⟨w, ⟨sSup X, hX.sSup_mem⟩⟩ := Or.inr ⟨hX.bddAbove, rfl⟩

/-- Any two top-level objects `(v, sSup X)` and `(w, sSup X)` in `CappedSpaceTime Y X` are
isomorphic, witnessing that `CappedSpaceTime Y X` is a genuine preorder. -/
def CappedSpaceTime.topIso {Y : Type u} [PseudoMetricSpace Y] {X : Set ℝ}
    (hX : IsCappedInterval X) (v w : Y) :
    (⟨v, ⟨sSup X, hX.sSup_mem⟩⟩ : CappedSpaceTime Y X) ≅ ⟨w, ⟨sSup X, hX.sSup_mem⟩⟩ :=
  { hom := homOfLE (CappedSpaceTime.le_top hX _ w), inv := homOfLE (CappedSpaceTime.le_top hX _ v),
    hom_inv_id := Subsingleton.elim _ _, inv_hom_id := Subsingleton.elim _ _ }

/-- Strict metric light-cone space-time category `Y × ↥X` without top-cap morphisms:
`(v, α) ≤ (w, β) ↔ α + dist v w ≤ β`. -/
@[ext] structure StrictSpaceTime (Y : Type u) (X : Set ℝ) where
  /-- Spatial direction/point in `Y`. -/
  dir : Y
  /-- Filtration parameter in `↥X`. -/
  param : ↥X

/-- Strict metric light-cone preorder on `StrictSpaceTime Y X`. -/
instance instPreorderStrictSpaceTime {Y : Type u} [PseudoMetricSpace Y] (X : Set ℝ) :
    Preorder (StrictSpaceTime Y X) where
  le p q := (p.param : ℝ) + dist p.dir q.dir ≤ (q.param : ℝ)
  le_refl p := by simp [dist_self]
  le_trans p q r hpq hqr := by linarith [dist_triangle p.dir q.dir r.dir]
@[simp, grind =] lemma StrictSpaceTime.le_iff {Y : Type u} [PseudoMetricSpace Y] {X : Set ℝ}
    {p q : StrictSpaceTime Y X} : p ≤ q ↔ (p.param : ℝ) + dist p.dir q.dir ≤ (q.param : ℝ) :=
  Iff.rfl

/-- Canonical identity-on-objects functor `StrictSpaceTime Y X ⥤ CappedSpaceTime Y X`. -/
def strictToCappedFunctor (Y : Type u) [PseudoMetricSpace Y] (X : Set ℝ) :
    StrictSpaceTime Y X ⥤ CappedSpaceTime Y X :=
  { obj := fun p ↦ ⟨p.dir, p.param⟩, map := fun h ↦ homOfLE (Or.inl h.le) }

/-- Fiber slice functor `↥X ⥤ CappedSpaceTime Y X` at `y : Y`, sending `x ↦ ⟨y, x⟩`. -/
def cappedSliceFunctor {Y : Type u} [PseudoMetricSpace Y] {X : Set ℝ} (y : Y) :
    ↥X ⥤ CappedSpaceTime Y X :=
  { obj := fun x ↦ ⟨y, x⟩
    map := fun h ↦ homOfLE (Or.inl (by simpa [dist_self] using Subtype.coe_le_coe.mpr h.le)) }
@[simp, grind =] lemma cappedSliceFunctor_obj {Y : Type u} [PseudoMetricSpace Y] {X : Set ℝ}
    (y : Y) (x : ↥X) : (cappedSliceFunctor y).obj x = ⟨y, x⟩ := rfl

/-- Full and faithful subspace inclusion functor `CappedSpaceTime ↥A X ⥤ CappedSpaceTime Y X`. -/
def cappedSpaceTimeIncl {Y : Type u} [PseudoMetricSpace Y] (A : Set Y) (X : Set ℝ) :
    CappedSpaceTime ↥A X ⥤ CappedSpaceTime Y X where
  obj p := ⟨p.dir.1, p.param⟩
  map h := homOfLE (by
    rcases h.le with hle | hcap
    · exact Or.inl (by simpa [Subtype.dist_eq] using hle)
    · exact Or.inr hcap)
@[simp, grind =] lemma cappedSpaceTimeIncl_obj {Y : Type u} [PseudoMetricSpace Y] (A : Set Y)
    (X : Set ℝ) (p : CappedSpaceTime ↥A X) :
    (cappedSpaceTimeIncl A X).obj p = ⟨p.dir.1, p.param⟩ := rfl
/-- `cappedSpaceTimeIncl A X` is a full functor. -/
instance instFullCappedSpaceTimeIncl {Y : Type u} [PseudoMetricSpace Y] (A : Set Y) (X : Set ℝ) :
    (cappedSpaceTimeIncl A X).Full where
  map_surjective f := ⟨homOfLE (by
    rcases f.le with hle | hcap
    · exact Or.inl (by simpa [Subtype.dist_eq] using hle)
    · exact Or.inr hcap), Subsingleton.elim _ _⟩
/-- `cappedSpaceTimeIncl A X` is a faithful functor. -/
instance instFaithfulCappedSpaceTimeIncl {Y : Type u} [PseudoMetricSpace Y] (A : Set Y)
    (X : Set ℝ) : (cappedSpaceTimeIncl A X).Faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
@[simp] lemma cappedSliceFunctor_comp_incl {Y : Type u} [PseudoMetricSpace Y] (A : Set Y)
    (X : Set ℝ) (a : ↥A) :
    cappedSliceFunctor (X := X) a ⋙ cappedSpaceTimeIncl A X = cappedSliceFunctor a.1 := rfl

/-- Fiber slice functor `↥X ⥤ StrictSpaceTime Y X` at `y : Y`, sending `x ↦ ⟨y, x⟩`. -/
def strictSliceFunctor {Y : Type u} [PseudoMetricSpace Y] {X : Set ℝ} (y : Y) :
    ↥X ⥤ StrictSpaceTime Y X :=
  { obj := fun x ↦ ⟨y, x⟩
    map := fun h ↦ homOfLE (by simpa [dist_self] using Subtype.coe_le_coe.mpr h.le) }
@[simp, grind =] lemma strictSliceFunctor_obj {Y : Type u} [PseudoMetricSpace Y] {X : Set ℝ}
    (y : Y) (x : ↥X) : (strictSliceFunctor y).obj x = ⟨y, x⟩ := rfl

/-- Full and faithful subspace inclusion functor `StrictSpaceTime ↥A X ⥤ StrictSpaceTime Y X`. -/
def strictSpaceTimeIncl {Y : Type u} [PseudoMetricSpace Y] (A : Set Y) (X : Set ℝ) :
    StrictSpaceTime ↥A X ⥤ StrictSpaceTime Y X :=
  { obj := fun p ↦ ⟨p.dir.1, p.param⟩
    map := fun h ↦ homOfLE (by simpa [Subtype.dist_eq] using h.le) }
@[simp, grind =] lemma strictSpaceTimeIncl_obj {Y : Type u} [PseudoMetricSpace Y] (A : Set Y)
    (X : Set ℝ) (p : StrictSpaceTime ↥A X) :
    (strictSpaceTimeIncl A X).obj p = ⟨p.dir.1, p.param⟩ := rfl
/-- `strictSpaceTimeIncl A X` is a full functor. -/
instance instFullStrictSpaceTimeIncl {Y : Type u} [PseudoMetricSpace Y] (A : Set Y) (X : Set ℝ) :
    (strictSpaceTimeIncl A X).Full :=
  ⟨fun f ↦ ⟨homOfLE (by simpa [Subtype.dist_eq] using f.le), Subsingleton.elim _ _⟩⟩
/-- `strictSpaceTimeIncl A X` is a faithful functor. -/
instance instFaithfulStrictSpaceTimeIncl {Y : Type u} [PseudoMetricSpace Y] (A : Set Y)
    (X : Set ℝ) : (strictSpaceTimeIncl A X).Faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
@[simp] lemma strictSliceFunctor_comp_incl {Y : Type u} [PseudoMetricSpace Y] (A : Set Y)
    (X : Set ℝ) (a : ↥A) :
    strictSliceFunctor (X := X) a ⋙ strictSpaceTimeIncl A X = strictSliceFunctor a.1 := rfl

/-- Euclidean space-time category `A × 𝕀` over `A ⊆ SphereDir d`. -/
abbrev EuclidSpaceTime {d : ℕ} (A : Set (SphereDir d)) : Type :=
  CappedSpaceTime ↥A unitHeightInterval
/-- Preimage subset in `GeodesicSphere d` corresponding to `A ⊆ SphereDir d`. -/
def geodesicSpherePreimage {d : ℕ} (A : Set (SphereDir d)) : Set (GeodesicSphere d) :=
  GeodesicSphere.toSphereDir ⁻¹' A
@[simp, grind =] lemma mem_geodesicSpherePreimage_iff {d : ℕ} {A : Set (SphereDir d)}
    {v : GeodesicSphere d} : v ∈ geodesicSpherePreimage A ↔ v.toSphereDir ∈ A := Iff.rfl
/-- Geodesic space-time category `A × Θ` over `A ⊆ SphereDir d`. -/
abbrev GeodesicSpaceTime {d : ℕ} (A : Set (SphereDir d)) : Type :=
  CappedSpaceTime ↥(geodesicSpherePreimage A) angularInterval

/-- A map `f : Y → (↥X ⥤ C)` is coherent if it arises by slicing a single capped space-time
functor `G : CappedSpaceTime Y X ⥤ C`. -/
def IsCoherentCappedMap {Y : Type u} [PseudoMetricSpace Y] {X : Set ℝ} {C : Type*} [Category* C]
    (f : Y → (↥X ⥤ C)) : Prop :=
  ∃ G : CappedSpaceTime Y X ⥤ C, ∀ y : Y, f y = cappedSliceFunctor y ⋙ G
lemma isCoherentCappedMap_def {Y : Type u} [PseudoMetricSpace Y] {X : Set ℝ} {C : Type*}
    [Category* C] (f : Y → (↥X ⥤ C)) : IsCoherentCappedMap f =
      (∃ G : CappedSpaceTime Y X ⥤ C, ∀ y : Y, f y = cappedSliceFunctor y ⋙ G) := rfl
@[simp, grind =] lemma isCoherentCappedMap_iff {Y : Type u} [PseudoMetricSpace Y] {X : Set ℝ}
    {C : Type*} [Category* C] {f : Y → (↥X ⥤ C)} : IsCoherentCappedMap f ↔
      ∃ G : CappedSpaceTime Y X ⥤ C, ∀ y : Y, f y = cappedSliceFunctor y ⋙ G := Iff.rfl

private lemma cappedSpaceTime_le_cappedShift {Y : Type u} [PseudoMetricSpace Y] {X : Set ℝ}
    (hX : IsCappedInterval X) (v w : Y) {ε : ℝ} (hε : 0 ≤ ε) (hdist : dist v w ≤ ε) (α : ↥X) :
    (⟨v, α⟩ : CappedSpaceTime Y X) ≤ ⟨w, (cappedShiftFunctor hX ε hε).obj α⟩ := by
  rw [CappedSpaceTime.le_iff_of_isCappedInterval hX, cappedShiftFunctor_obj_coe]
  rcases le_total ((α : ℝ) + ε) (sSup X) with hcap | hcap
  · exact Or.inl (by rw [min_eq_left hcap]; linarith)
  · exact Or.inr (min_eq_right hcap)

/-- Explicit `(dist v w)` capped interleaving between any two slices `cappedSliceFunctor v ⋙ G`
and `cappedSliceFunctor w ⋙ G` of a space-time functor `G : CappedSpaceTime Y X ⥤ C`. -/
def coherentCapped_interleaving {Y : Type u} [PseudoMetricSpace Y] {X : Set ℝ}
    (hX : IsCappedInterval X) {C : Type*} [Category* C] (G : CappedSpaceTime Y X ⥤ C) (v w : Y) :
    CappedInterleaving hX (cappedSliceFunctor v ⋙ G) (cappedSliceFunctor w ⋙ G)
      (dist_nonneg : 0 ≤ dist v w) where
  φ α := G.map (homOfLE (by exact cappedSpaceTime_le_cappedShift hX v w dist_nonneg le_rfl α))
  ψ α := G.map (homOfLE (by
    exact cappedSpaceTime_le_cappedShift hX w v dist_nonneg (dist_comm w v).le α))
  naturality_φ _ := by simp only [Functor.comp_map, ← G.map_comp]; congr 1
  naturality_ψ _ := by simp only [Functor.comp_map, ← G.map_comp]; congr 1
  φ_ψ _ := by simp only [Functor.comp_map, ← G.map_comp]; congr 1
  ψ_φ _ := by simp only [Functor.comp_map, ← G.map_comp]; congr 1

/-- Every coherent map `f : Y → (↥X ⥤ C)` over a capped interval `X` is 1-Lipschitz with respect
to `cappedInterleavingDist`. -/
theorem coherentCapped_lipschitz {Y : Type u} [PseudoMetricSpace Y] {X : Set ℝ}
    (hX : IsCappedInterval X) {C : Type*} [Category* C] {f : Y → (↥X ⥤ C)}
    (hf : IsCoherentCappedMap f) (v w : Y) :
    cappedInterleavingDist hX (f v) (f w) ≤ ENNReal.ofReal (dist v w) := by
  rcases hf with ⟨G, hG⟩; rw [hG v, hG w]
  exact cappedInterleavingDist_le_of_interleaving (coherentCapped_interleaving hX G v w)

section PHTCoherence

private lemma heightSublevel_subset_of_euclidSpaceTime_le {d : ℕ} {M : Set (Euclid d)}
    (hM : M ⊆ unitClosedBall d) {p q : CappedSpaceTime (SphereDir d) unitHeightInterval}
    (hpq : p ≤ q) : heightSublevel M (p.dir : Euclid d) (p.param : ℝ) ⊆
      heightSublevel M (q.dir : Euclid d) (q.param : ℝ) := by
  rcases (CappedSpaceTime.le_iff_of_isCappedInterval isCappedInterval_unitHeightInterval).mp hpq
    with hle | htop
  · exact heightSublevel_subset_of_euclidSphereDist hM p.dir q.dir hle
  · rw [htop, sSup_unitHeightInterval, heightSublevel_one_eq_self hM q.dir]
    exact heightSublevel_subset M (p.dir : Euclid d) (p.param : ℝ)

/-- Topological directional sublevel functor on `CappedSpaceTime (SphereDir d) unitHeightInterval`
for `M ⊆ unitClosedBall d`. -/
def euclidSpaceTimeSublevelFunctor {d : ℕ} {M : Set (Euclid d)} (hM : M ⊆ unitClosedBall d) :
    CappedSpaceTime (SphereDir d) unitHeightInterval ⥤ TopCat.{0} where
  obj p := TopCat.of ↥(heightSublevel M (p.dir : Euclid d) (p.param : ℝ))
  map h := TopCat.ofHom (ContinuousMap.inclusion (by
    exact heightSublevel_subset_of_euclidSpaceTime_le hM h.le))
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl

private lemma heightSublevel_cos_subset_of_geodesicSpaceTime_le {d : ℕ} {M : Set (Euclid d)}
    (hM : M ⊆ unitClosedBall d) {p q : CappedSpaceTime (GeodesicSphere d) angularInterval}
    (hpq : p ≤ q) : heightSublevel M (p.dir.toSphereDir : Euclid d) (Real.cos (p.param : ℝ)) ⊆
      heightSublevel M (q.dir.toSphereDir : Euclid d) (Real.cos (q.param : ℝ)) := by
  rcases (CappedSpaceTime.le_iff_of_isCappedInterval isCappedInterval_angularInterval).mp hpq
    with hle | htop
  · rw [dist_geodesicSphere] at hle
    exact heightSublevel_cos_subset_of_geodesicSphereDist hM
      p.dir.toSphereDir q.dir.toSphereDir p.param.2 q.param.2 hle
  · rw [htop, sSup_angularInterval, heightSublevel_cos_zero_eq_self hM q.dir.toSphereDir]
    exact heightSublevel_subset M (p.dir.toSphereDir : Euclid d) (Real.cos (p.param : ℝ))

/-- Topological directional sublevel functor on `CappedSpaceTime (GeodesicSphere d) angularInterval`
for `M ⊆ unitClosedBall d`. -/
def geodesicSpaceTimeSublevelFunctor {d : ℕ} {M : Set (Euclid d)} (hM : M ⊆ unitClosedBall d) :
    CappedSpaceTime (GeodesicSphere d) angularInterval ⥤ TopCat.{0} where
  obj p := TopCat.of ↥(heightSublevel M (p.dir.toSphereDir : Euclid d) (Real.cos (p.param : ℝ)))
  map h := TopCat.ofHom (ContinuousMap.inclusion (by
    exact heightSublevel_cos_subset_of_geodesicSpaceTime_le hM h.le))
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl

variable (𝓀 : Type u) [Field 𝓀] {d : ℕ} {M : Set (Euclid d)} (hM : M ⊆ unitClosedBall d) (n : ℕ)

/-- Euclidean space-time PHT functor `CappedSpaceTime (SphereDir d) unitHeightInterval ⥤
ModuleCat.{u} 𝓀` for `M ⊆ unitClosedBall d`. -/
def phtEuclidSpaceTimeFunctor :
    CappedSpaceTime (SphereDir d) unitHeightInterval ⥤ ModuleCat.{u} 𝓀 :=
  euclidSpaceTimeSublevelFunctor hM ⋙ singularHomologyVect 𝓀 n

lemma phtEuclidSpaceTimeFunctor_obj (p : CappedSpaceTime (SphereDir d) unitHeightInterval) :
    (phtEuclidSpaceTimeFunctor 𝓀 hM n).obj p =
      (singularHomologyVect 𝓀 n).obj
        (TopCat.of ↥(heightSublevel M (p.dir : Euclid d) (p.param : ℝ))) := rfl

@[simp] lemma cappedSlice_phtEuclidSpaceTimeFunctor (v : SphereDir d) :
    cappedSliceFunctor v ⋙ phtEuclidSpaceTimeFunctor 𝓀 hM n = phtUnitHeight 𝓀 M n v := rfl

/-- Subspace restriction of `phtEuclidSpaceTimeFunctor` to `A ⊆ SphereDir d`. -/
def phtEuclidSubspaceFunctor (A : Set (SphereDir d)) : EuclidSpaceTime A ⥤ ModuleCat.{u} 𝓀 :=
  cappedSpaceTimeIncl A unitHeightInterval ⋙ phtEuclidSpaceTimeFunctor 𝓀 hM n

@[simp] lemma cappedSlice_phtEuclidSubspaceFunctor (A : Set (SphereDir d)) (a : ↥A) :
    cappedSliceFunctor a ⋙ phtEuclidSubspaceFunctor 𝓀 hM n A = phtUnitHeight 𝓀 M n a.1 := rfl

/-- Geodesic space-time PHT functor `CappedSpaceTime (GeodesicSphere d) angularInterval ⥤
ModuleCat.{u} 𝓀` for `M ⊆ unitClosedBall d`. -/
def phtGeodesicSpaceTimeFunctor :
    CappedSpaceTime (GeodesicSphere d) angularInterval ⥤ ModuleCat.{u} 𝓀 :=
  geodesicSpaceTimeSublevelFunctor hM ⋙ singularHomologyVect 𝓀 n

lemma phtGeodesicSpaceTimeFunctor_obj (p : CappedSpaceTime (GeodesicSphere d) angularInterval) :
    (phtGeodesicSpaceTimeFunctor 𝓀 hM n).obj p =
      (singularHomologyVect 𝓀 n).obj
        (TopCat.of ↥(heightSublevel M (p.dir.toSphereDir : Euclid d)
          (Real.cos (p.param : ℝ)))) := rfl

@[simp] lemma cappedSlice_phtGeodesicSpaceTimeFunctor (v : GeodesicSphere d) :
    cappedSliceFunctor v ⋙ phtGeodesicSpaceTimeFunctor 𝓀 hM n =
      phtAngular 𝓀 M n v.toSphereDir := rfl

/-- Subspace restriction of `phtGeodesicSpaceTimeFunctor` to `A ⊆ SphereDir d`. -/
def phtGeodesicSubspaceFunctor (A : Set (SphereDir d)) : GeodesicSpaceTime A ⥤ ModuleCat.{u} 𝓀 :=
  cappedSpaceTimeIncl (geodesicSpherePreimage A) angularInterval ⋙
    phtGeodesicSpaceTimeFunctor 𝓀 hM n

@[simp] lemma cappedSlice_phtGeodesicSubspaceFunctor (A : Set (SphereDir d))
    (a : ↥(geodesicSpherePreimage A)) :
    cappedSliceFunctor a ⋙ phtGeodesicSubspaceFunctor 𝓀 hM n A =
      phtAngular 𝓀 M n a.1.toSphereDir := rfl

/-- Strict light-cone geodesic space-time PHT functor without top-cap arrows. -/
def phtStrictGeodesicSpaceTimeFunctor :
    StrictSpaceTime (GeodesicSphere d) angularInterval ⥤ ModuleCat.{u} 𝓀 :=
  strictToCappedFunctor (GeodesicSphere d) angularInterval ⋙ phtGeodesicSpaceTimeFunctor 𝓀 hM n

/-- Subspace restriction of `phtStrictGeodesicSpaceTimeFunctor` to `A ⊆ SphereDir d`. -/
def phtStrictGeodesicSubspaceFunctor (A : Set (SphereDir d)) :
    StrictSpaceTime ↥(geodesicSpherePreimage A) angularInterval ⥤ ModuleCat.{u} 𝓀 :=
  strictSpaceTimeIncl (geodesicSpherePreimage A) angularInterval ⋙
    phtStrictGeodesicSpaceTimeFunctor 𝓀 hM n

include hM in
/-- Coherence of `phtUnitHeight` on all of `SphereDir d`. -/
theorem isCoherentCappedMap_phtUnitHeight :
    IsCoherentCappedMap (phtUnitHeight 𝓀 M n) := ⟨phtEuclidSpaceTimeFunctor 𝓀 hM n, fun _ ↦ rfl⟩

include hM in
/-- Coherence of `phtUnitHeight` restricted to `A ⊆ SphereDir d`. -/
theorem isCoherentCappedMap_phtUnitHeight_on (A : Set (SphereDir d)) :
    IsCoherentCappedMap (fun a : ↥A ↦ phtUnitHeight 𝓀 M n a.1) :=
  ⟨phtEuclidSubspaceFunctor 𝓀 hM n A, fun _ ↦ rfl⟩

include hM in
/-- Coherence of `phtAngular` on `GeodesicSphere d`. -/
theorem isCoherentCappedMap_phtAngular :
    IsCoherentCappedMap (fun v : GeodesicSphere d ↦ phtAngular 𝓀 M n v.toSphereDir) :=
  ⟨phtGeodesicSpaceTimeFunctor 𝓀 hM n, fun _ ↦ rfl⟩

include hM in
/-- Coherence of `phtAngular` restricted to `A ⊆ SphereDir d`. -/
theorem isCoherentCappedMap_phtAngular_on (A : Set (SphereDir d)) :
    IsCoherentCappedMap
      (fun a : ↥(geodesicSpherePreimage A) ↦ phtAngular 𝓀 M n a.1.toSphereDir) :=
  ⟨phtGeodesicSubspaceFunctor 𝓀 hM n A, fun _ ↦ rfl⟩

include hM in
/-- Categorical proof of 1-Lipschitz stability for both `phtUnitHeight` (under `euclidSphereDist`)
and `phtAngular` (under `geodesicSphereDist`) via coherence of their space-time functors. -/
theorem cor_pht_lipschitz (v w : SphereDir d) :
    cappedInterleavingDist isCappedInterval_unitHeightInterval
        (phtUnitHeight 𝓀 M n v) (phtUnitHeight 𝓀 M n w) ≤
      ENNReal.ofReal (euclidSphereDist v w) ∧
    cappedInterleavingDist isCappedInterval_angularInterval
        (phtAngular 𝓀 M n v) (phtAngular 𝓀 M n w) ≤
      ENNReal.ofReal (geodesicSphereDist v w) :=
  ⟨coherentCapped_lipschitz isCappedInterval_unitHeightInterval
      (isCoherentCappedMap_phtUnitHeight 𝓀 hM n) v w,
    coherentCapped_lipschitz isCappedInterval_angularInterval
      (isCoherentCappedMap_phtAngular 𝓀 hM n) ⟨v⟩ ⟨w⟩⟩

end PHTCoherence

/-! ### Section 5: Kan Extensions of Space-Time Functors, Light Cones, and Lipschitz Extensions -/

section SpaceTimeKanExtensions

variable {Y : Type} [PseudoMetricSpace Y] {X : Set ℝ} {E : Type*} [Category* E]

/-- Pointwise left Kan extension of `G : CappedSpaceTime ↥A X ⥤ E` along `cappedSpaceTimeIncl A X`.
-/
def spaceTimeLeftKan [Limits.HasColimitsOfSize.{0, 0} E] (A : Set Y)
    (G : CappedSpaceTime ↥A X ⥤ E) : CappedSpaceTime Y X ⥤ E :=
  (cappedSpaceTimeIncl A X).pointwiseLeftKanExtension G
/-- Pointwise right Kan extension of `G : CappedSpaceTime ↥A X ⥤ E` along
`cappedSpaceTimeIncl A X`. -/
def spaceTimeRightKan [Limits.HasLimitsOfSize.{0, 0} E] (A : Set Y)
    (G : CappedSpaceTime ↥A X ⥤ E) : CappedSpaceTime Y X ⥤ E :=
  (cappedSpaceTimeIncl A X).pointwiseRightKanExtension G
/-- Pointwise center Kan extension of `G : CappedSpaceTime ↥A X ⥤ E` along
`cappedSpaceTimeIncl A X`. -/
def spaceTimeCenterKan [Limits.HasColimitsOfSize.{0, 0} E] [Limits.HasLimitsOfSize.{0, 0} E]
    [Limits.HasImages E] [Limits.HasImageMaps E] (A : Set Y)
    (G : CappedSpaceTime ↥A X ⥤ E) : CappedSpaceTime Y X ⥤ E :=
  pointwiseCenterKanExtension (cappedSpaceTimeIncl A X) G

/-- Slice extension `Y → (↥X ⥤ E)` induced by `spaceTimeLeftKan A G`. -/
def leftKanSliceExt [Limits.HasColimitsOfSize.{0, 0} E] (A : Set Y)
    (G : CappedSpaceTime ↥A X ⥤ E) (w : Y) : ↥X ⥤ E :=
  cappedSliceFunctor w ⋙ spaceTimeLeftKan A G
/-- Slice extension `Y → (↥X ⥤ E)` induced by `spaceTimeRightKan A G`. -/
def rightKanSliceExt [Limits.HasLimitsOfSize.{0, 0} E] (A : Set Y)
    (G : CappedSpaceTime ↥A X ⥤ E) (w : Y) : ↥X ⥤ E :=
  cappedSliceFunctor w ⋙ spaceTimeRightKan A G
/-- Slice extension `Y → (↥X ⥤ E)` induced by `spaceTimeCenterKan A G`. -/
def centerKanSliceExt [Limits.HasColimitsOfSize.{0, 0} E] [Limits.HasLimitsOfSize.{0, 0} E]
    [Limits.HasImages E] [Limits.HasImageMaps E] (A : Set Y)
    (G : CappedSpaceTime ↥A X ⥤ E) (w : Y) : ↥X ⥤ E :=
  cappedSliceFunctor w ⋙ spaceTimeCenterKan A G

/-- Pointwise left Kan extension along `strictSpaceTimeIncl A X`. -/
def strictSpaceTimeLeftKan [Limits.HasColimitsOfSize.{0, 0} E] (A : Set Y)
    (G : StrictSpaceTime ↥A X ⥤ E) : StrictSpaceTime Y X ⥤ E :=
  (strictSpaceTimeIncl A X).pointwiseLeftKanExtension G
/-- Pointwise right Kan extension along `strictSpaceTimeIncl A X`. -/
def strictSpaceTimeRightKan [Limits.HasLimitsOfSize.{0, 0} E] (A : Set Y)
    (G : StrictSpaceTime ↥A X ⥤ E) : StrictSpaceTime Y X ⥤ E :=
  (strictSpaceTimeIncl A X).pointwiseRightKanExtension G
/-- Pointwise center Kan extension along `strictSpaceTimeIncl A X`. -/
def strictSpaceTimeCenterKan [Limits.HasColimitsOfSize.{0, 0} E] [Limits.HasLimitsOfSize.{0, 0} E]
    [Limits.HasImages E] [Limits.HasImageMaps E] (A : Set Y)
    (G : StrictSpaceTime ↥A X ⥤ E) : StrictSpaceTime Y X ⥤ E :=
  pointwiseCenterKanExtension (strictSpaceTimeIncl A X) G

/-- Slice extension `Y → (↥X ⥤ E)` induced by `strictSpaceTimeLeftKan A G`. -/
def strictLeftKanSliceExt [Limits.HasColimitsOfSize.{0, 0} E] (A : Set Y)
    (G : StrictSpaceTime ↥A X ⥤ E) (w : Y) : ↥X ⥤ E :=
  strictSliceFunctor w ⋙ strictSpaceTimeLeftKan A G
/-- Slice extension `Y → (↥X ⥤ E)` induced by `strictSpaceTimeRightKan A G`. -/
def strictRightKanSliceExt [Limits.HasLimitsOfSize.{0, 0} E] (A : Set Y)
    (G : StrictSpaceTime ↥A X ⥤ E) (w : Y) : ↥X ⥤ E :=
  strictSliceFunctor w ⋙ strictSpaceTimeRightKan A G
/-- Slice extension `Y → (↥X ⥤ E)` induced by `strictSpaceTimeCenterKan A G`. -/
def strictCenterKanSliceExt [Limits.HasColimitsOfSize.{0, 0} E] [Limits.HasLimitsOfSize.{0, 0} E]
    [Limits.HasImages E] [Limits.HasImageMaps E] (A : Set Y)
    (G : StrictSpaceTime ↥A X ⥤ E) (w : Y) : ↥X ⥤ E :=
  strictSliceFunctor w ⋙ strictSpaceTimeCenterKan A G

/-- Restriction isomorphism `leftKanSliceExt A G a.1 ≅ cappedSliceFunctor a ⋙ G` for `a : ↥A`. -/
def leftKanSliceExtRestrictionIso [Limits.HasColimitsOfSize.{0, 0} E] (A : Set Y)
    (G : CappedSpaceTime ↥A X ⥤ E) (a : ↥A) : leftKanSliceExt A G a.1 ≅ cappedSliceFunctor a ⋙ G :=
  Functor.isoWhiskerLeft (cappedSliceFunctor a)
    (pointwiseLeftKanRestrictionIso (cappedSpaceTimeIncl A X) G)
/-- Restriction isomorphism `rightKanSliceExt A G a.1 ≅ cappedSliceFunctor a ⋙ G` for `a : ↥A`. -/
def rightKanSliceExtRestrictionIso [Limits.HasLimitsOfSize.{0, 0} E] (A : Set Y)
    (G : CappedSpaceTime ↥A X ⥤ E) (a : ↥A) : rightKanSliceExt A G a.1 ≅ cappedSliceFunctor a ⋙ G :=
  Functor.isoWhiskerLeft (cappedSliceFunctor a)
    (pointwiseRightKanRestrictionIso (cappedSpaceTimeIncl A X) G)
/-- Restriction isomorphism `centerKanSliceExt A G a.1 ≅ cappedSliceFunctor a ⋙ G` for `a : ↥A`. -/
def centerKanSliceExtRestrictionIso [Limits.HasColimitsOfSize.{0, 0} E]
    [Limits.HasLimitsOfSize.{0, 0} E] [Limits.HasImages E] [Limits.HasImageMaps E] (A : Set Y)
    (G : CappedSpaceTime ↥A X ⥤ E) (a : ↥A) :
    centerKanSliceExt A G a.1 ≅ cappedSliceFunctor a ⋙ G :=
  Functor.isoWhiskerLeft (cappedSliceFunctor a)
    (pointwiseCenterKanRestrictionIso (cappedSpaceTimeIncl A X) G)

theorem isCoherentCappedMap_leftKanSliceExt [Limits.HasColimitsOfSize.{0, 0} E] (A : Set Y)
    (G : CappedSpaceTime ↥A X ⥤ E) : IsCoherentCappedMap (leftKanSliceExt A G) :=
  ⟨spaceTimeLeftKan A G, fun _ ↦ rfl⟩
theorem isCoherentCappedMap_rightKanSliceExt [Limits.HasLimitsOfSize.{0, 0} E] (A : Set Y)
    (G : CappedSpaceTime ↥A X ⥤ E) : IsCoherentCappedMap (rightKanSliceExt A G) :=
  ⟨spaceTimeRightKan A G, fun _ ↦ rfl⟩
theorem isCoherentCappedMap_centerKanSliceExt [Limits.HasColimitsOfSize.{0, 0} E]
    [Limits.HasLimitsOfSize.{0, 0} E] [Limits.HasImages E] [Limits.HasImageMaps E] (A : Set Y)
    (G : CappedSpaceTime ↥A X ⥤ E) : IsCoherentCappedMap (centerKanSliceExt A G) :=
  ⟨spaceTimeCenterKan A G, fun _ ↦ rfl⟩

/-- General space-time Lipschitz Extension Theorem: over any capped interval `X`, all three Kan
slice extensions (`leftKanSliceExt`, `centerKanSliceExt`, `rightKanSliceExt`) restrict up to
natural isomorphism to `G` on `A` and are 1-Lipschitz across `Y`. -/
theorem kanSliceExt_lipschitz_extension (hX : IsCappedInterval X) (A : Set Y) (𝓀 : Type u)
    [Field 𝓀] (G : CappedSpaceTime ↥A X ⥤ ModuleCat.{u} 𝓀) :
    (∀ a : ↥A,
      Nonempty (leftKanSliceExt A G a.1 ≅ cappedSliceFunctor a ⋙ G) ∧
      Nonempty (centerKanSliceExt A G a.1 ≅ cappedSliceFunctor a ⋙ G) ∧
      Nonempty (rightKanSliceExt A G a.1 ≅ cappedSliceFunctor a ⋙ G)) ∧
    (∀ w₁ w₂ : Y,
      cappedInterleavingDist hX (leftKanSliceExt A G w₁) (leftKanSliceExt A G w₂) ≤
        ENNReal.ofReal (dist w₁ w₂) ∧
      cappedInterleavingDist hX (centerKanSliceExt A G w₁) (centerKanSliceExt A G w₂) ≤
        ENNReal.ofReal (dist w₁ w₂) ∧
      cappedInterleavingDist hX (rightKanSliceExt A G w₁) (rightKanSliceExt A G w₂) ≤
        ENNReal.ofReal (dist w₁ w₂)) :=
  ⟨fun a ↦ ⟨⟨leftKanSliceExtRestrictionIso A G a⟩,
      ⟨centerKanSliceExtRestrictionIso A G a⟩,
      ⟨rightKanSliceExtRestrictionIso A G a⟩⟩,
    fun w₁ w₂ ↦ ⟨coherentCapped_lipschitz hX (isCoherentCappedMap_leftKanSliceExt A G) w₁ w₂,
      coherentCapped_lipschitz hX (isCoherentCappedMap_centerKanSliceExt A G) w₁ w₂,
      coherentCapped_lipschitz hX (isCoherentCappedMap_rightKanSliceExt A G) w₁ w₂⟩⟩

end SpaceTimeKanExtensions

/-! ### Section 6: Past and Future Light Cones and Disconnected Light-Cone Behavior -/

section LightCones
variable {Y : Type u} [PseudoMetricSpace Y]

/-- Past light cone `L^-(w, β) = { (v, α) ∈ A × X | α + dist v w ≤ β }` in `CappedSpaceTime ↥A X`.
-/
def pastLightConeSet (A : Set Y) (X : Set ℝ) (w : Y) (β : ↥X) : Set (CappedSpaceTime ↥A X) :=
  {p | (p.param : ℝ) + dist p.dir.1 w ≤ (β : ℝ)}
@[simp, grind =] lemma mem_pastLightConeSet_iff {A : Set Y} {X : Set ℝ} {w : Y} {β : ↥X}
    {p : CappedSpaceTime ↥A X} :
    p ∈ pastLightConeSet A X w β ↔ (p.param : ℝ) + dist p.dir.1 w ≤ (β : ℝ) := Iff.rfl

/-- Future light cone `L^+(w, β) = { (v, α) ∈ A × X | β + dist v w ≤ α }` in
`CappedSpaceTime ↥A X`. -/
def futureLightConeSet (A : Set Y) (X : Set ℝ) (w : Y) (β : ↥X) : Set (CappedSpaceTime ↥A X) :=
  {p | (β : ℝ) + dist p.dir.1 w ≤ (p.param : ℝ)}
@[simp, grind =] lemma mem_futureLightConeSet_iff {A : Set Y} {X : Set ℝ} {w : Y} {β : ↥X}
    {p : CappedSpaceTime ↥A X} :
    p ∈ futureLightConeSet A X w β ↔ (β : ℝ) + dist p.dir.1 w ≤ (p.param : ℝ) := Iff.rfl

/-- Past light cone in `StrictSpaceTime ↥A X`. -/
def strictPastLightConeSet (A : Set Y) (X : Set ℝ) (w : Y) (β : ↥X) :
    Set (StrictSpaceTime ↥A X) := {p | (p.param : ℝ) + dist p.dir.1 w ≤ (β : ℝ)}

/-- Future light cone in `StrictSpaceTime ↥A X`. -/
def strictFutureLightConeSet (A : Set Y) (X : Set ℝ) (w : Y) (β : ↥X) :
    Set (StrictSpaceTime ↥A X) := {p | (β : ℝ) + dist p.dir.1 w ≤ (p.param : ℝ)}

/-- Subtype order-inclusion functor `↥(pastLightConeSet A X w β) ⥤ CappedSpaceTime ↥A X`. -/
def pastLightConeIncl (A : Set Y) (X : Set ℝ) (w : Y) (β : ↥X) :
    ↥(pastLightConeSet A X w β) ⥤ CappedSpaceTime ↥A X :=
  { obj := fun q ↦ q.1, map := fun h ↦ homOfLE (Subtype.coe_le_coe.mpr h.le) }

/-- Whenever `(β : ℝ) < sSup X` (`hX : IsCappedInterval X`), the under comma category
`CostructuredArrow (cappedSpaceTimeIncl A X) ⟨w, β⟩` is canonically equivalent as a category to the
past light-cone preorder `↥(pastLightConeSet A X w β)`. -/
def costructuredArrowEquivPastLightCone {X : Set ℝ} (hX : IsCappedInterval X) (A : Set Y)
    (w : Y) (β : ↥X) (hβ : (β : ℝ) < sSup X) :
    CostructuredArrow (cappedSpaceTimeIncl A X) ⟨w, β⟩ ≌ ↥(pastLightConeSet A X w β) :=
  let F : CostructuredArrow (cappedSpaceTimeIncl A X) ⟨w, β⟩ ⥤ ↥(pastLightConeSet A X w β) :=
    { obj := fun g ↦ ⟨g.left, ((CappedSpaceTime.le_iff_of_isCappedInterval hX).mp g.hom.le).elim id
        (False.elim ∘ hβ.ne)⟩
      map := fun f ↦ homOfLE (Subtype.coe_le_coe.mp f.left.le) }
  let invF : ↥(pastLightConeSet A X w β) ⥤ CostructuredArrow (cappedSpaceTimeIncl A X) ⟨w, β⟩ :=
    { obj := fun q ↦ CostructuredArrow.mk (Y := q.1) (homOfLE (Or.inl q.2))
      map := fun h ↦ CostructuredArrow.homMk (homOfLE (Subtype.coe_le_coe.mpr h.le))
        (Subsingleton.elim _ _) }
  CategoryTheory.Equivalence.mk F invF
    (NatIso.ofComponents
      (fun g ↦ CostructuredArrow.isoMk (Iso.refl g.left) (Subsingleton.elim _ _))
      (fun _ ↦ CostructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)))
    (NatIso.ofComponents (fun q ↦ Iso.refl q) (fun _ ↦ Subsingleton.elim _ _))

/-- On `StrictSpaceTime`, `CostructuredArrow (strictSpaceTimeIncl A X) ⟨w, β⟩` is canonically
equivalent to `↥(strictPastLightConeSet A X w β)` for every `β : ↥X`. -/
def strictCostructuredArrowEquivPastLightCone (A : Set Y) (X : Set ℝ) (w : Y) (β : ↥X) :
    CostructuredArrow (strictSpaceTimeIncl A X) ⟨w, β⟩ ≌ ↥(strictPastLightConeSet A X w β) :=
  let F : CostructuredArrow (strictSpaceTimeIncl A X) ⟨w, β⟩ ⥤ ↥(strictPastLightConeSet A X w β) :=
    { obj := fun g ↦ ⟨g.left, g.hom.le⟩, map := fun f ↦ homOfLE (Subtype.coe_le_coe.mp f.left.le) }
  let invF : ↥(strictPastLightConeSet A X w β) ⥤
      CostructuredArrow (strictSpaceTimeIncl A X) ⟨w, β⟩ :=
    { obj := fun q ↦ CostructuredArrow.mk (Y := q.1) (homOfLE q.2)
      map := fun h ↦ CostructuredArrow.homMk (homOfLE (Subtype.coe_le_coe.mpr h.le))
        (Subsingleton.elim _ _) }
  CategoryTheory.Equivalence.mk F invF
    (NatIso.ofComponents
      (fun g ↦ CostructuredArrow.isoMk (Iso.refl g.left) (Subsingleton.elim _ _))
      (fun _ ↦ CostructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)))
    (NatIso.ofComponents (fun q ↦ Iso.refl q) (fun _ ↦ Subsingleton.elim _ _))

/-- Dually, on `StrictSpaceTime`, `StructuredArrow ⟨w, β⟩ (strictSpaceTimeIncl A X)` is canonically
equivalent to `↥(strictFutureLightConeSet A X w β)` for every `β : ↥X`. -/
def strictStructuredArrowEquivFutureLightCone (A : Set Y) (X : Set ℝ) (w : Y) (β : ↥X) :
    StructuredArrow ⟨w, β⟩ (strictSpaceTimeIncl A X) ≌ ↥(strictFutureLightConeSet A X w β) :=
  let F : StructuredArrow ⟨w, β⟩ (strictSpaceTimeIncl A X) ⥤ ↥(strictFutureLightConeSet A X w β) :=
    { obj := fun g ↦ ⟨g.right, by
        have h : (β : ℝ) + dist w g.right.dir.1 ≤ (g.right.param : ℝ) := g.hom.le
        change (β : ℝ) + dist g.right.dir.1 w ≤ (g.right.param : ℝ); rwa [dist_comm]⟩
      map := fun f ↦ homOfLE (Subtype.coe_le_coe.mp f.right.le) }
  let invF : ↥(strictFutureLightConeSet A X w β) ⥤
      StructuredArrow ⟨w, β⟩ (strictSpaceTimeIncl A X) :=
    { obj := fun q ↦ StructuredArrow.mk (Y := q.1) (homOfLE (by
        have h : (β : ℝ) + dist q.1.dir.1 w ≤ (q.1.param : ℝ) := q.2
        change (β : ℝ) + dist w q.1.dir.1 ≤ (q.1.param : ℝ); rwa [dist_comm]))
      map := fun h ↦ StructuredArrow.homMk (homOfLE (Subtype.coe_le_coe.mpr h.le))
        (Subsingleton.elim _ _) }
  CategoryTheory.Equivalence.mk F invF
    (NatIso.ofComponents
      (fun g ↦ StructuredArrow.isoMk (Iso.refl g.right) (Subsingleton.elim _ _))
      (fun _ ↦ StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)))
    (NatIso.ofComponents (fun q ↦ Iso.refl q) (fun _ ↦ Subsingleton.elim _ _))

/-- Empty past light-cone criterion: on `X = Set.Icc a b` (`a ≤ b`), if `(β : ℝ) < b` and every
`v : ↥A` satisfies `(β : ℝ) - a < dist v.1 w`, then `CostructuredArrow (cappedSpaceTimeIncl A X)
⟨w, β⟩` is empty. -/
theorem isEmpty_costructuredArrow_of_lt_dist {a b : ℝ} (hab : a ≤ b) (A : Set Y) (w : Y)
    (β : ↥(Set.Icc a b)) (hβ : (β : ℝ) < b) (hemp : ∀ v : ↥A, (β : ℝ) - a < dist v.1 w) :
    IsEmpty (CostructuredArrow (cappedSpaceTimeIncl A (Set.Icc a b)) ⟨w, β⟩) where
  false g := by
    have hX := isCappedInterval_Icc hab
    have hle : (g.left.param : ℝ) + dist g.left.dir.1 w ≤ (β : ℝ) := by
      rcases (CappedSpaceTime.le_iff_of_isCappedInterval hX).mp g.hom.le with h | htop
      · exact h
      · rw [sSup_Icc_of_le hab] at htop; exact False.elim (hβ.ne htop)
    linarith [g.left.param.2.1, hemp g.left.dir]

/-- Disconnected light-cone cross-fiber obstruction: if `(β : ℝ) < b` on `X = Set.Icc a b` and
`(β : ℝ) - a < dist v₁.1 v₂.1 + dist v₂.1 w`, then there is no morphism in
`CostructuredArrow (cappedSpaceTimeIncl A X) ⟨w, β⟩` from the `v₁`-fiber to the `v₂`-fiber. -/
theorem isEmpty_hom_between_fibers_of_gap {a b : ℝ} (hab : a ≤ b) (A : Set Y) (w : Y)
    (β : ↥(Set.Icc a b)) (hβ : (β : ℝ) < b) {v₁ v₂ : ↥A}
    (hgap : (β : ℝ) - a < dist v₁.1 v₂.1 + dist v₂.1 w)
    (g₁ g₂ : CostructuredArrow (cappedSpaceTimeIncl A (Set.Icc a b)) ⟨w, β⟩)
    (hg₁ : g₁.left.dir = v₁) (hg₂ : g₂.left.dir = v₂) :
    IsEmpty (g₁ ⟶ g₂) where
  false f := by
    have hX := isCappedInterval_Icc hab
    have hg₂_le : (g₂.left.param : ℝ) + dist v₂.1 w ≤ (β : ℝ) := by
      rcases (CappedSpaceTime.le_iff_of_isCappedInterval hX).mp g₂.hom.le with h | htop
      · dsimp at h; rwa [hg₂] at h
      · rw [sSup_Icc_of_le hab] at htop; exact False.elim (hβ.ne htop)
    have hg₂_lt : (g₂.left.param : ℝ) < sSup (Set.Icc a b) := by
      rw [sSup_Icc_of_le hab]; linarith [dist_nonneg (x := v₂.1) (y := w)]
    have hf_le : (g₁.left.param : ℝ) + dist v₁.1 v₂.1 ≤ (g₂.left.param : ℝ) := by
      rcases (CappedSpaceTime.le_iff_of_isCappedInterval hX).mp f.left.le with h | htop
      · rwa [Subtype.dist_eq, hg₁, hg₂] at h
      · exact False.elim (hg₂_lt.ne htop)
    linarith [g₁.left.param.2.1]

/-- Maximal parameter `(β : ℝ) - dist v.1 w` in `Set.Icc a b` within the `v`-fiber of the past
light cone at `(w, β)` whenever `dist v.1 w ≤ (β : ℝ) - a`. -/
def maxLightConeParam {a b : ℝ} (A : Set Y) (w : Y) (β : ↥(Set.Icc a b)) (v : ↥A)
    (hv : dist v.1 w ≤ (β : ℝ) - a) : ↥(Set.Icc a b) :=
  ⟨(β : ℝ) - dist v.1 w, ⟨by linarith, by linarith [dist_nonneg (x := v.1) (y := w), β.2.2]⟩⟩
@[simp] lemma maxLightConeParam_coe {a b : ℝ} (A : Set Y) (w : Y) (β : ↥(Set.Icc a b)) (v : ↥A)
    (hv : dist v.1 w ≤ (β : ℝ) - a) :
    (maxLightConeParam A w β v hv : ℝ) = (β : ℝ) - dist v.1 w := rfl
end LightCones

section LightConeColimits
variable {Y : Type} [PseudoMetricSpace Y]

/-- Colimit formula for `(leftKanSliceExt A G w).obj β` over `↥(pastLightConeSet A X w β)` whenever
`(β : ℝ) < sSup X`. -/
def leftKanSliceExtIsoColimitPastLightCone {X : Set ℝ} (hX : IsCappedInterval X)
    {E : Type*} [Category* E] [Limits.HasColimitsOfSize.{0, 0} E] (A : Set Y)
    (G : CappedSpaceTime ↥A X ⥤ E) (w : Y) (β : ↥X) (hβ : (β : ℝ) < sSup X) :
    (leftKanSliceExt A G w).obj β ≅ Limits.colimit (pastLightConeIncl A X w β ⋙ G) := by
  let eqv := costructuredArrowEquivPastLightCone hX A w β hβ
  have : Functor.Final eqv.inverse := inferInstance
  exact (Functor.Final.colimitIso eqv.inverse
      (CostructuredArrow.proj (cappedSpaceTimeIncl A X) ⟨w, β⟩ ⋙ G)).symm ≪≫
    Limits.HasColimit.isoOfNatIso (eqToIso rfl)

/-- When `(β : ℝ) < b` on `X = Set.Icc a b` and `(β : ℝ) - a < dist v.1 w` for every `v : ↥A`, the
left Kan slice extension `(leftKanSliceExt A G w).obj β` is a zero object. -/
theorem isZero_leftKanSliceExt_of_empty_lightCone {a b : ℝ} (hab : a ≤ b)
    {E : Type*} [Category* E] [Limits.HasZeroMorphisms E] [Limits.HasColimitsOfSize.{0, 0} E]
    (A : Set Y) (G : CappedSpaceTime ↥A (Set.Icc a b) ⥤ E) (w : Y) (β : ↥(Set.Icc a b))
    (hβ : (β : ℝ) < b) (hemp : ∀ v : ↥A, (β : ℝ) - a < dist v.1 w) :
    Limits.IsZero ((leftKanSliceExt A G w).obj β) := by
  have hempJ := isEmpty_costructuredArrow_of_lt_dist hab A w β hβ hemp
  have h0 : (𝟙 ((leftKanSliceExt A G w).obj β) :
      (leftKanSliceExt A G w).obj β ⟶ (leftKanSliceExt A G w).obj β) = 0 :=
    Limits.colimit.hom_ext fun j ↦ (hempJ.false j).elim
  exact ⟨fun Z ↦ ⟨⟨⟨0⟩, fun f ↦ by change f = 0; rw [← Category.id_comp f, h0, Limits.zero_comp]⟩⟩,
    fun Z ↦ ⟨⟨⟨0⟩, fun f ↦ by change f = 0; rw [← Category.comp_id f, h0, Limits.comp_zero]⟩⟩⟩

/-- Disconnected two-direction light-cone direct-sum formula: when `v₁ ≠ v₂` in `↥A` are the only
directions satisfying `dist v.1 w ≤ (β : ℝ) - a` at `(β : ℝ) < b`, and `(β : ℝ) - a` lies strictly
below both `dist v₁.1 v₂.1 + dist v₂.1 w` and `dist v₁.1 v₂.1 + dist v₁.1 w`, the left Kan slice
extension `(leftKanSliceExt A G w).obj β` splits as the direct sum
`G(v₁, β - dist v₁ w) ⊞ G(v₂, β - dist v₂ w)`. -/
def leftKanSliceExt_iso_biprod_of_two_dir_gap {a b : ℝ} (hab : a ≤ b)
    {E : Type*} [Category* E] [Limits.HasZeroMorphisms E] [Limits.HasBinaryBiproducts E]
    [Limits.HasColimitsOfSize.{0, 0} E] (A : Set Y) (G : CappedSpaceTime ↥A (Set.Icc a b) ⥤ E)
    (w : Y) (β : ↥(Set.Icc a b)) (hβ : (β : ℝ) < b) {v₁ v₂ : ↥A} (hv_ne : v₁ ≠ v₂)
    (hv₁ : dist v₁.1 w ≤ (β : ℝ) - a) (hv₂ : dist v₂.1 w ≤ (β : ℝ) - a)
    (honly : ∀ v : ↥A, dist v.1 w ≤ (β : ℝ) - a → v = v₁ ∨ v = v₂)
    (hgap₁ : (β : ℝ) - a < dist v₁.1 v₂.1 + dist v₂.1 w)
    (hgap₂ : (β : ℝ) - a < dist v₁.1 v₂.1 + dist v₁.1 w) :
    (leftKanSliceExt A G w).obj β ≅
      G.obj ⟨v₁, maxLightConeParam A w β v₁ hv₁⟩ ⊞
        G.obj ⟨v₂, maxLightConeParam A w β v₂ hv₂⟩ := by
  classical
  let hX := isCappedInterval_Icc hab
  let m₁ : CappedSpaceTime ↥A (Set.Icc a b) := ⟨v₁, maxLightConeParam A w β v₁ hv₁⟩
  let m₂ : CappedSpaceTime ↥A (Set.Icc a b) := ⟨v₂, maxLightConeParam A w β v₂ hv₂⟩
  let J := CostructuredArrow (cappedSpaceTimeIncl A (Set.Icc a b)) ⟨w, β⟩
  let D : J ⥤ E := CostructuredArrow.proj (cappedSpaceTimeIncl A (Set.Icc a b)) ⟨w, β⟩ ⋙ G
  let gm₁ : J := CostructuredArrow.mk (Y := m₁) (homOfLE (Or.inl (by simp [m₁])))
  let gm₂ : J := CostructuredArrow.mk (Y := m₂) (homOfLE (Or.inl (by simp [m₂])))
  have hJ_sub : ∀ {x y : J} (f₁ f₂ : x ⟶ y), f₁ = f₂ := fun _ _ ↦
    CostructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)
  have hcone : ∀ g : J, (g.left.param : ℝ) + dist g.left.dir.1 w ≤ (β : ℝ) := fun g ↦ by
    rcases (CappedSpaceTime.le_iff_of_isCappedInterval hX).mp g.hom.le with h | htop
    · exact h
    · rw [sSup_Icc_of_le hab] at htop; exact False.elim (hβ.ne htop)
  have hdir : ∀ g : J, g.left.dir = v₁ ∨ g.left.dir = v₂ := fun g ↦
    honly g.left.dir (by linarith [hcone g, g.left.param.2.1])
  have hdir₂ : ∀ g : J, ¬ g.left.dir = v₁ → g.left.dir = v₂ := fun g hnot ↦
    (hdir g).resolve_left hnot
  let u₁ : ∀ (g : J), g.left.dir = v₁ → (g ⟶ gm₁) := fun g hg ↦
    CostructuredArrow.homMk (homOfLE (Or.inl (by
      change (g.left.param : ℝ) + dist g.left.dir v₁ ≤ (maxLightConeParam A w β v₁ hv₁ : ℝ)
      have hc := hcone g
      rw [Subtype.dist_eq, hg, dist_self, add_zero, maxLightConeParam_coe]
      rw [hg] at hc; linarith))) (Subsingleton.elim _ _)
  let u₂ : ∀ (g : J), ¬ g.left.dir = v₁ → (g ⟶ gm₂) := fun g hnot ↦
    CostructuredArrow.homMk (homOfLE (Or.inl (by
      have hg₂ := hdir₂ g hnot
      change (g.left.param : ℝ) + dist g.left.dir v₂ ≤ (maxLightConeParam A w β v₂ hv₂ : ℝ)
      have hc := hcone g
      rw [Subtype.dist_eq, hg₂, dist_self, add_zero, maxLightConeParam_coe]
      rw [hg₂] at hc; linarith))) (Subsingleton.elim _ _)
  have hsame : ∀ {g g' : J} (_ : g ⟶ g'), g.left.dir = g'.left.dir := fun {g g'} f ↦ by
    rcases hdir g with hg | hg <;> rcases hdir g' with hg' | hg'
    · exact hg.trans hg'.symm
    · exact False.elim
        ((isEmpty_hom_between_fibers_of_gap hab A w β hβ hgap₁ g g' hg hg').false f)
    · have hgap₂' : (β : ℝ) - a < dist v₂.1 v₁.1 + dist v₁.1 w := by rwa [dist_comm v₂.1 v₁.1]
      exact False.elim
        ((isEmpty_hom_between_fibers_of_gap hab A w β hβ hgap₂' g g' hg hg').false f)
    · exact hg.trans hg'.symm
  let cocone : Limits.Cocone D :=
    { pt := G.obj m₁ ⊞ G.obj m₂
      ι :=
        { app := fun g ↦
            if hg : g.left.dir = v₁ then D.map (u₁ g hg) ≫ Limits.biprod.inl
            else D.map (u₂ g hg) ≫ Limits.biprod.inr
          naturality := fun {g g'} f ↦ by
            dsimp only [Functor.const_obj_obj, Functor.const_obj_map]
            rw [Category.comp_id]
            have hgg' := hsame f
            by_cases hg : g.left.dir = v₁
            · have hg' : g'.left.dir = v₁ := hgg' ▸ hg
              simp only [hg, hg', ↓reduceDIte]
              rw [← Category.assoc, ← D.map_comp, hJ_sub (f ≫ u₁ g' hg') (u₁ g hg)]
            · have hg' : ¬ g'.left.dir = v₁ := hgg' ▸ hg
              simp only [hg, hg', ↓reduceDIte]
              rw [← Category.assoc, ← D.map_comp, hJ_sub (f ≫ u₂ g' hg') (u₂ g hg)] } }
  let isoColim : Limits.colimit D ≅ G.obj m₁ ⊞ G.obj m₂ :=
    { hom := Limits.colimit.desc D cocone
      inv := Limits.biprod.desc (Limits.colimit.ι D gm₁) (Limits.colimit.ι D gm₂)
      hom_inv_id := by
        refine Limits.colimit.hom_ext fun g ↦ ?_
        rw [Category.comp_id, ← Category.assoc, Limits.colimit.ι_desc]; dsimp only [cocone]
        by_cases hg : g.left.dir = v₁
        · simp only [hg, ↓reduceDIte]
          rw [Category.assoc, Limits.biprod.inl_desc, Limits.colimit.w D (u₁ g hg)]
        · simp only [hg, ↓reduceDIte]
          rw [Category.assoc, Limits.biprod.inr_desc, Limits.colimit.w D (u₂ g hg)]
      inv_hom_id := by
        refine Limits.biprod.hom_ext' _ _ ?_ ?_
        · rw [Category.comp_id, ← Category.assoc, Limits.biprod.inl_desc, Limits.colimit.ι_desc]
          have hgm₁ : gm₁.left.dir = v₁ := rfl; dsimp only [cocone]
          simp only [hgm₁, ↓reduceDIte]
          rw [hJ_sub (u₁ gm₁ hgm₁) (𝟙 gm₁), D.map_id, Category.id_comp]
          exact rfl
        · rw [Category.comp_id, ← Category.assoc, Limits.biprod.inr_desc, Limits.colimit.ι_desc]
          have hgm₂ : ¬ gm₂.left.dir = v₁ := hv_ne.symm; dsimp only [cocone]
          simp only [hgm₂, ↓reduceDIte]
          rw [hJ_sub (u₂ gm₂ hgm₂) (𝟙 gm₂), D.map_id, Category.id_comp]
          exact rfl }
  exact isoColim

end LightConeColimits

/-! ### Section 7: PHT Kan Extensions and the Lipschitz Extension Theorem -/

section PHTKanExtensions

variable (𝓀 : Type u) [Field 𝓀] {d : ℕ} {M : Set (Euclid d)} (hM : M ⊆ unitClosedBall d)
  (n : ℕ) (A : Set (SphereDir d))

/-- Left Kan extension of `phtUnitHeight` from `A ⊆ SphereDir d` to all of `SphereDir d`. -/
def leftKanPHTUnitHeight : SphereDir d → IntervalPersistenceModule unitHeightInterval 𝓀 :=
  leftKanSliceExt A (phtEuclidSubspaceFunctor 𝓀 hM n A)
/-- Right Kan extension of `phtUnitHeight` from `A ⊆ SphereDir d` to all of `SphereDir d`. -/
def rightKanPHTUnitHeight : SphereDir d → IntervalPersistenceModule unitHeightInterval 𝓀 :=
  rightKanSliceExt A (phtEuclidSubspaceFunctor 𝓀 hM n A)
/-- Center Kan extension of `phtUnitHeight` from `A ⊆ SphereDir d` to all of `SphereDir d`. -/
def centerKanPHTUnitHeight : SphereDir d → IntervalPersistenceModule unitHeightInterval 𝓀 :=
  centerKanSliceExt A (phtEuclidSubspaceFunctor 𝓀 hM n A)

/-- Left Kan extension of `phtAngular` from `A ⊆ SphereDir d` to all of `SphereDir d`. -/
def leftKanPHTAngular (w : SphereDir d) : IntervalPersistenceModule angularInterval 𝓀 :=
  leftKanSliceExt (geodesicSpherePreimage A) (phtGeodesicSubspaceFunctor 𝓀 hM n A) ⟨w⟩
/-- Right Kan extension of `phtAngular` from `A ⊆ SphereDir d` to all of `SphereDir d`. -/
def rightKanPHTAngular (w : SphereDir d) : IntervalPersistenceModule angularInterval 𝓀 :=
  rightKanSliceExt (geodesicSpherePreimage A) (phtGeodesicSubspaceFunctor 𝓀 hM n A) ⟨w⟩
/-- Center Kan extension of `phtAngular` from `A ⊆ SphereDir d` to all of `SphereDir d`. -/
def centerKanPHTAngular (w : SphereDir d) : IntervalPersistenceModule angularInterval 𝓀 :=
  centerKanSliceExt (geodesicSpherePreimage A) (phtGeodesicSubspaceFunctor 𝓀 hM n A) ⟨w⟩

/-- Strict light-cone left Kan extension of `phtAngular` from `A ⊆ SphereDir d`. -/
def strictLeftKanPHTAngular (w : SphereDir d) : IntervalPersistenceModule angularInterval 𝓀 :=
  strictLeftKanSliceExt (geodesicSpherePreimage A) (phtStrictGeodesicSubspaceFunctor 𝓀 hM n A) ⟨w⟩
/-- Strict light-cone right Kan extension of `phtAngular` from `A ⊆ SphereDir d`. -/
def strictRightKanPHTAngular (w : SphereDir d) : IntervalPersistenceModule angularInterval 𝓀 :=
  strictRightKanSliceExt (geodesicSpherePreimage A) (phtStrictGeodesicSubspaceFunctor 𝓀 hM n A) ⟨w⟩
/-- Strict light-cone center Kan extension of `phtAngular` from `A ⊆ SphereDir d`. -/
def strictCenterKanPHTAngular (w : SphereDir d) : IntervalPersistenceModule angularInterval 𝓀 :=
  strictCenterKanSliceExt (geodesicSpherePreimage A)
    (phtStrictGeodesicSubspaceFunctor 𝓀 hM n A) ⟨w⟩

/-- Restriction isomorphism `leftKanPHTUnitHeight 𝓀 hM n A a.1 ≅ phtUnitHeight 𝓀 M n a.1`. -/
def leftKanPHTUnitHeightRestrictionIso (a : ↥A) :
    leftKanPHTUnitHeight 𝓀 hM n A a.1 ≅ phtUnitHeight 𝓀 M n a.1 :=
  leftKanSliceExtRestrictionIso A (phtEuclidSubspaceFunctor 𝓀 hM n A) a
/-- Restriction isomorphism `rightKanPHTUnitHeight 𝓀 hM n A a.1 ≅ phtUnitHeight 𝓀 M n a.1`. -/
def rightKanPHTUnitHeightRestrictionIso (a : ↥A) :
    rightKanPHTUnitHeight 𝓀 hM n A a.1 ≅ phtUnitHeight 𝓀 M n a.1 :=
  rightKanSliceExtRestrictionIso A (phtEuclidSubspaceFunctor 𝓀 hM n A) a
/-- Restriction isomorphism `centerKanPHTUnitHeight 𝓀 hM n A a.1 ≅ phtUnitHeight 𝓀 M n a.1`. -/
def centerKanPHTUnitHeightRestrictionIso (a : ↥A) :
    centerKanPHTUnitHeight 𝓀 hM n A a.1 ≅ phtUnitHeight 𝓀 M n a.1 :=
  centerKanSliceExtRestrictionIso A (phtEuclidSubspaceFunctor 𝓀 hM n A) a

/-- Restriction isomorphism `leftKanPHTAngular 𝓀 hM n A a.1 ≅ phtAngular 𝓀 M n a.1`. -/
def leftKanPHTAngularRestrictionIso (a : ↥A) :
    leftKanPHTAngular 𝓀 hM n A a.1 ≅ phtAngular 𝓀 M n a.1 :=
  leftKanSliceExtRestrictionIso (geodesicSpherePreimage A)
    (phtGeodesicSubspaceFunctor 𝓀 hM n A) ⟨⟨a.1⟩, a.2⟩
/-- Restriction isomorphism `rightKanPHTAngular 𝓀 hM n A a.1 ≅ phtAngular 𝓀 M n a.1`. -/
def rightKanPHTAngularRestrictionIso (a : ↥A) :
    rightKanPHTAngular 𝓀 hM n A a.1 ≅ phtAngular 𝓀 M n a.1 :=
  rightKanSliceExtRestrictionIso (geodesicSpherePreimage A)
    (phtGeodesicSubspaceFunctor 𝓀 hM n A) ⟨⟨a.1⟩, a.2⟩
/-- Restriction isomorphism `centerKanPHTAngular 𝓀 hM n A a.1 ≅ phtAngular 𝓀 M n a.1`. -/
def centerKanPHTAngularRestrictionIso (a : ↥A) :
    centerKanPHTAngular 𝓀 hM n A a.1 ≅ phtAngular 𝓀 M n a.1 :=
  centerKanSliceExtRestrictionIso (geodesicSpherePreimage A)
    (phtGeodesicSubspaceFunctor 𝓀 hM n A) ⟨⟨a.1⟩, a.2⟩

/-- Restriction isomorphism `strictLeftKanPHTAngular 𝓀 hM n A a.1 ≅ phtAngular 𝓀 M n a.1`. -/
def strictLeftKanPHTAngularRestrictionIso (a : ↥A) :
    strictLeftKanPHTAngular 𝓀 hM n A a.1 ≅ phtAngular 𝓀 M n a.1 :=
  let a' : ↥(geodesicSpherePreimage A) := ⟨⟨a.1⟩, a.2⟩
  Functor.isoWhiskerLeft (strictSliceFunctor (X := angularInterval) a')
    (pointwiseLeftKanRestrictionIso
      (strictSpaceTimeIncl (geodesicSpherePreimage A) angularInterval)
      (phtStrictGeodesicSubspaceFunctor 𝓀 hM n A))
/-- Restriction isomorphism `strictRightKanPHTAngular 𝓀 hM n A a.1 ≅ phtAngular 𝓀 M n a.1`. -/
def strictRightKanPHTAngularRestrictionIso (a : ↥A) :
    strictRightKanPHTAngular 𝓀 hM n A a.1 ≅ phtAngular 𝓀 M n a.1 :=
  let a' : ↥(geodesicSpherePreimage A) := ⟨⟨a.1⟩, a.2⟩
  Functor.isoWhiskerLeft (strictSliceFunctor (X := angularInterval) a')
    (pointwiseRightKanRestrictionIso
      (strictSpaceTimeIncl (geodesicSpherePreimage A) angularInterval)
      (phtStrictGeodesicSubspaceFunctor 𝓀 hM n A))
/-- Restriction isomorphism `strictCenterKanPHTAngular 𝓀 hM n A a.1 ≅ phtAngular 𝓀 M n a.1`. -/
def strictCenterKanPHTAngularRestrictionIso (a : ↥A) :
    strictCenterKanPHTAngular 𝓀 hM n A a.1 ≅ phtAngular 𝓀 M n a.1 :=
  let a' : ↥(geodesicSpherePreimage A) := ⟨⟨a.1⟩, a.2⟩
  Functor.isoWhiskerLeft (strictSliceFunctor (X := angularInterval) a')
    (pointwiseCenterKanRestrictionIso
      (strictSpaceTimeIncl (geodesicSpherePreimage A) angularInterval)
      (phtStrictGeodesicSubspaceFunctor 𝓀 hM n A))

/-- Lipschitz Extension Theorem for `phtUnitHeight`: for any `M ⊆ unitClosedBall d` and any subset
of directions `A ⊆ SphereDir d`, the left, center, and right Kan extensions of `phtUnitHeight`
agree up to natural isomorphism with `phtUnitHeight` on `A` and are 1-Lipschitz on `SphereDir d`
with respect to `euclidSphereDist`. -/
theorem pht_lipschitz_extension_unitHeight :
    (∀ a : ↥A,
      Nonempty (leftKanPHTUnitHeight 𝓀 hM n A a.1 ≅ phtUnitHeight 𝓀 M n a.1) ∧
      Nonempty (centerKanPHTUnitHeight 𝓀 hM n A a.1 ≅ phtUnitHeight 𝓀 M n a.1) ∧
      Nonempty (rightKanPHTUnitHeight 𝓀 hM n A a.1 ≅ phtUnitHeight 𝓀 M n a.1)) ∧
    (∀ w₁ w₂ : SphereDir d,
      cappedInterleavingDist isCappedInterval_unitHeightInterval
          (leftKanPHTUnitHeight 𝓀 hM n A w₁) (leftKanPHTUnitHeight 𝓀 hM n A w₂) ≤
        ENNReal.ofReal (euclidSphereDist w₁ w₂) ∧
      cappedInterleavingDist isCappedInterval_unitHeightInterval
          (centerKanPHTUnitHeight 𝓀 hM n A w₁) (centerKanPHTUnitHeight 𝓀 hM n A w₂) ≤
        ENNReal.ofReal (euclidSphereDist w₁ w₂) ∧
      cappedInterleavingDist isCappedInterval_unitHeightInterval
          (rightKanPHTUnitHeight 𝓀 hM n A w₁) (rightKanPHTUnitHeight 𝓀 hM n A w₂) ≤
        ENNReal.ofReal (euclidSphereDist w₁ w₂)) :=
  kanSliceExt_lipschitz_extension isCappedInterval_unitHeightInterval A 𝓀
    (phtEuclidSubspaceFunctor 𝓀 hM n A)

/-- Lipschitz Extension Theorem for `phtAngular`: for any `M ⊆ unitClosedBall d` and any subset of
directions `A ⊆ SphereDir d`, the left, center, and right Kan extensions of `phtAngular` agree up
to natural isomorphism with `phtAngular` on `A` and are 1-Lipschitz on `SphereDir d` with respect
to `geodesicSphereDist`. -/
theorem pht_lipschitz_extension_angular :
    (∀ a : ↥A,
      Nonempty (leftKanPHTAngular 𝓀 hM n A a.1 ≅ phtAngular 𝓀 M n a.1) ∧
      Nonempty (centerKanPHTAngular 𝓀 hM n A a.1 ≅ phtAngular 𝓀 M n a.1) ∧
      Nonempty (rightKanPHTAngular 𝓀 hM n A a.1 ≅ phtAngular 𝓀 M n a.1)) ∧
    (∀ w₁ w₂ : SphereDir d,
      cappedInterleavingDist isCappedInterval_angularInterval
          (leftKanPHTAngular 𝓀 hM n A w₁) (leftKanPHTAngular 𝓀 hM n A w₂) ≤
        ENNReal.ofReal (geodesicSphereDist w₁ w₂) ∧
      cappedInterleavingDist isCappedInterval_angularInterval
          (centerKanPHTAngular 𝓀 hM n A w₁) (centerKanPHTAngular 𝓀 hM n A w₂) ≤
        ENNReal.ofReal (geodesicSphereDist w₁ w₂) ∧
      cappedInterleavingDist isCappedInterval_angularInterval
          (rightKanPHTAngular 𝓀 hM n A w₁) (rightKanPHTAngular 𝓀 hM n A w₂) ≤
        ENNReal.ofReal (geodesicSphereDist w₁ w₂)) := by
  have h := kanSliceExt_lipschitz_extension isCappedInterval_angularInterval
    (geodesicSpherePreimage A) 𝓀 (phtGeodesicSubspaceFunctor 𝓀 hM n A)
  exact ⟨fun a ↦ h.1 ⟨⟨a.1⟩, a.2⟩, fun w₁ w₂ ↦ h.2 ⟨w₁⟩ ⟨w₂⟩⟩

end PHTKanExtensions

end

end Papers.arxiv_2507_22816
