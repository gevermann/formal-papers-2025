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

public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2507_22816.SpaceTimeKan
public import TauCeti.AlgebraicTopology.Singular.Contractible
public import TauCeti.AlgebraicTopology.Singular.Empty

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.CategoryTheory.IsConnected

/-!
# Disk Benchmarks, Circle Geometry, and Cofinal Light Cones

This module formalizes under standard Lean axioms the convex-sublevel homology tools, unit-circle
metrics, Hausdorff distance calculation, coordinate-proportion comparison, and cofinal light-cone
computations from Section 3.2 and Sections 4.1–4.2 of Shreya Arya and Justin Curry, *Kan
Approximations of the Persistent Homology Transform* (`arXiv:2507.22816`).

We establish:
1. Reusable singular-homology computations for empty and nonempty convex subsets of $\mathbb{R}^d$,
   identifying degree-$0$ homology via the natural augmentation `TopCat.singularHomology₀ε`
   and vanishing in all positive degrees, and deducing the interval-module barcodes of the closed
   unit disk $\mathbb{D}^2$ in both bounded-height ($\mathbb{I} = [-1, 1]$) and angular
   ($\Theta = [-\pi, 0]$) coordinates.
2. Polar unit-circle directions `circleDir`, the six-direction regular sample
   $A_6 = \{v_0, \dots, v_5\} \subseteq \mathbb{S}^1$, exact geodesic and Euclidean chordal
   distances to the north pole $w = e^{i\pi/2}$, the relative interval-proportion comparison
   $\frac{2(\pi / 6)}{\pi} = \frac{1}{3} < \sqrt{2 - \sqrt{3}} = \frac{2\sqrt{2 - \sqrt{3}}}{2}$,
   and the exact geodesic Hausdorff distance $d_H(A_6, \mathbb{S}^1) = \pi / 6$.
3. Explicit four-object and two-object cofinal past light-cone subcategories at
   $(w, -\pi / 6)$ and $(w, -2\pi / 3)$, proving `IsCofinalFunctor` and computing the accurate rank
   $1$ prediction $\Bbbk$ at $-\pi / 6$ alongside the spurious rank $2$ prediction
   $\Bbbk \oplus \Bbbk$ at $-2\pi / 3$.

## Main declarations

- `Papers.arxiv_2507_22816.isZero_singularHomologyVect_of_eq_empty`,
  `convexSingularHomology₀Iso`, `isZero_singularHomologyVect_succ_of_convex`,
  `isoIntervalModuleOfAugmentation`, `phtUnitHeightDisk₀Iso`, `phtAngularDisk₀Iso`.
- `Papers.arxiv_2507_22816.circleDir`, `sixthRootDir`, `sixthRootSample`, `northDir`, `southDir`,
  `euclidSphereDist_sixthRootDir_one_northDir`, `angular_vs_euclid_interval_proportion`,
  `hausdorffDist_sixthRootSample_univ`.
- `Papers.arxiv_2507_22816.fourObjCofinalSet`, `fourObjCofinalIncl`,
  `isCofinalFunctor_fourObjCofinalIncl`, `leftKanPHTAngularDiskNorthNegPiDivSixIso`,
  `twoObjCofinalSet`, `twoObjCofinalIncl`, `isCofinalFunctor_twoObjCofinalIncl`,
  `leftKanPHTAngularDiskNorthNegTwoPiDivThreeIso`,
  `finrank_leftKanPHTAngular_ne_phtAngular_neg_two_pi_div_three`.

## Source correspondence

- Section 3.2, Examples 3.5 & 3.6 (`\label{ex:disk_geod_left}`,
  lines 624–662): `fourObjCofinalSet`, `isCofinalFunctor_fourObjCofinalIncl`,
  `leftKanPHTAngularDiskNorthNegPiDivSixIso`, `twoObjCofinalSet`,
  `isCofinalFunctor_twoObjCofinalIncl`, `leftKanPHTAngularDiskNorthNegTwoPiDivThreeIso`,
  `finrank_leftKanPHTAngular_ne_phtAngular_neg_two_pi_div_three`.
- Section 4.1, Example 4.4 (`\label{ex: disk_eu}`, lines 835–838):
  `euclidSphereDist_sixthRootDir_one_northDir`.
- Section 4.2, Examples 4.8 & 4.9 (`\label{ex:}`,
  lines 877–886): `hausdorffDist_sixthRootSample_univ`, `angular_vs_euclid_interval_proportion`.

## Formalization Notes

None.
-/

@[expose] public section

open CategoryTheory
open scoped NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2507_22816

noncomputable section

universe u

/-! ### Section 1: Singular Homology of Empty and Convex Sublevel Sets and Disk Barcodes -/

/-- Singular homology over a field `𝓀` of an empty subset `S ⊆ ℝ^d` vanishes in every degree `n`. -/
theorem isZero_singularHomologyVect_of_eq_empty (𝓀 : Type u) [Field 𝓀] {d : ℕ}
    {S : Set (Euclid d)} (hS : S = ∅) (n : ℕ) :
    Limits.IsZero ((singularHomologyVect 𝓀 n).obj (TopCat.of ↥S)) := by
  rw [singularHomologyVect_obj]
  have : IsEmpty (TopCat.of ↥S) := ⟨fun x ↦ by subst hS; exact x.2⟩
  cases n with
  | zero =>
    exact TauCeti.isZero_singularHomologyFunctor_zero_of_isEmpty (ModuleCat.of 𝓀 𝓀) (TopCat.of ↥S)
  | succ n =>
    exact (TauCeti.isZero_reducedSingularHomologyFunctor_of_isEmpty (ModuleCat.of 𝓀 𝓀)
      (TopCat.of ↥S) (n + 1)).of_iso
      ((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of 𝓀 𝓀) n).app (TopCat.of ↥S)).symm

/-- Every nonempty convex subset `S ⊆ ℝ^d` forms a path-connected `TopCat` object. -/
theorem pathConnectedSpace_topCat_of_convex {d : ℕ} {S : Set (Euclid d)}
    (hne : S.Nonempty) (hconv : Convex ℝ S) : PathConnectedSpace (TopCat.of ↥S) := by
  change PathConnectedSpace ↥S
  exact isPathConnected_iff_pathConnectedSpace.mp (hconv.isPathConnected hne)

/-- Every nonempty convex subset `S ⊆ ℝ^d` forms a contractible `TopCat` object. -/
theorem contractibleSpace_topCat_of_convex {d : ℕ} {S : Set (Euclid d)}
    (hne : S.Nonempty) (hconv : Convex ℝ S) : ContractibleSpace (TopCat.of ↥S) := by
  change ContractibleSpace ↥S
  exact hconv.contractibleSpace hne

/-- Naturality of the singular degree-`0` augmentation `TopCat.singularHomology₀ε` under subspace
inclusions `h : S₁ ⊆ S₂` in `ℝ^d`. -/
@[reassoc]
theorem singularHomology₀ε_inclusion_naturality (𝓀 : Type u) [Field 𝓀] {d : ℕ}
    {S₁ S₂ : Set (Euclid d)} (h : S₁ ⊆ S₂) :
    (singularHomologyVect 𝓀 0).map (TopCat.ofHom (ContinuousMap.inclusion h)) ≫
        (TopCat.of ↥S₂).singularHomology₀ε (ModuleCat.of 𝓀 𝓀) =
      (TopCat.of ↥S₁).singularHomology₀ε (ModuleCat.of 𝓀 𝓀) := by
  rw [singularHomologyVect_map]
  exact TauCeti.singularHomologyMap_singularHomology₀ε (ModuleCat.of 𝓀 𝓀)
    (TopCat.ofHom (ContinuousMap.inclusion h))

/-- For any nonempty convex subset `S ⊆ ℝ^d`, the degree-`0` singular augmentation map
`(TopCat.of ↥S).singularHomology₀ε (ModuleCat.of 𝓀 𝓀)` is an isomorphism onto `ModuleCat.of 𝓀 𝓀`. -/
def convexSingularHomology₀Iso (𝓀 : Type u) [Field 𝓀] {d : ℕ} {S : Set (Euclid d)}
    (hne : S.Nonempty) (hconv : Convex ℝ S) :
    (singularHomologyVect 𝓀 0).obj (TopCat.of ↥S) ≅ ModuleCat.of 𝓀 𝓀 :=
  have : PathConnectedSpace ↥S :=
    isPathConnected_iff_pathConnectedSpace.mp (hconv.isPathConnected hne)
  have : PathConnectedSpace (TopCat.of ↥S) := this
  let x₀ : TopCat.of ↥S := ⟨hne.some, hne.some_mem⟩
  { hom := (TopCat.of ↥S).singularHomology₀ε (ModuleCat.of 𝓀 𝓀)
    inv := TauCeti.singularHomology₀Section (ModuleCat.of 𝓀 𝓀) x₀
    hom_inv_id := TauCeti.singularHomology₀ε_singularHomology₀Section (ModuleCat.of 𝓀 𝓀) x₀
    inv_hom_id := TauCeti.singularHomology₀Section_singularHomology₀ε (ModuleCat.of 𝓀 𝓀) x₀ }

/-- The forward morphism of `convexSingularHomology₀Iso` is `singularHomology₀ε`. -/
lemma convexSingularHomology₀Iso_hom (𝓀 : Type u) [Field 𝓀] {d : ℕ} {S : Set (Euclid d)}
    (hne : S.Nonempty) (hconv : Convex ℝ S) :
    (convexSingularHomology₀Iso 𝓀 hne hconv).hom =
      (TopCat.of ↥S).singularHomology₀ε (ModuleCat.of 𝓀 𝓀) := rfl

/-- Naturality of `convexSingularHomology₀Iso` with respect to any inclusion `h : S₁ ⊆ S₂` of
nonempty convex subsets in `ℝ^d`. -/
@[reassoc]
theorem convexSingularHomology₀Iso_naturality (𝓀 : Type u) [Field 𝓀] {d : ℕ}
    {S₁ S₂ : Set (Euclid d)} (hne₁ : S₁.Nonempty) (hconv₁ : Convex ℝ S₁)
    (hne₂ : S₂.Nonempty) (hconv₂ : Convex ℝ S₂) (h : S₁ ⊆ S₂) :
    (singularHomologyVect 𝓀 0).map (TopCat.ofHom (ContinuousMap.inclusion h)) ≫
        (convexSingularHomology₀Iso 𝓀 hne₂ hconv₂).hom =
      (convexSingularHomology₀Iso 𝓀 hne₁ hconv₁).hom := by
  rw [convexSingularHomology₀Iso_hom, convexSingularHomology₀Iso_hom]
  exact singularHomology₀ε_inclusion_naturality 𝓀 h

/-- Positive-degree singular homology vanishes on every nonempty convex subset `S ⊆ ℝ^d`. -/
theorem isZero_singularHomologyVect_succ_of_convex (𝓀 : Type u) [Field 𝓀] {d : ℕ}
    {S : Set (Euclid d)} (hne : S.Nonempty) (hconv : Convex ℝ S) (n : ℕ) :
    Limits.IsZero ((singularHomologyVect 𝓀 (n + 1)).obj (TopCat.of ↥S)) := by
  rw [singularHomologyVect_obj]
  have : ContractibleSpace (TopCat.of ↥S) := contractibleSpace_topCat_of_convex hne hconv
  exact TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace
    (ModuleCat.of 𝓀 𝓀) (TopCat.of ↥S) n.succ_ne_zero

/-- The closed unit ball `unitClosedBall d` is convex in `ℝ^d`. -/
theorem convex_unitClosedBall (d : ℕ) : Convex ℝ (unitClosedBall d) := by
  rw [unitClosedBall_def]
  exact convex_closedBall (0 : Euclid d) 1

/-- Every directional height sublevel set `heightSublevel M v t` of a convex set `M ⊆ ℝ^d` is
convex. -/
theorem convex_heightSublevel {d : ℕ} {M : Set (Euclid d)} (hM : Convex ℝ M)
    (v : Euclid d) (t : ℝ) : Convex ℝ (heightSublevel M v t) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hM hx.1 hy.1 ha hb hab, ?_⟩
  rw [heightFun_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  calc
    a * ⟪x, v⟫ + b * ⟪y, v⟫ ≤ a * t + b * t :=
      add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
    _ = t := by rw [← add_mul, hab, one_mul]

/-- For any unit direction `v : SphereDir d` and height `t` with `-1 ≤ t`, the antipodal vector
`-(v : Euclid d)` belongs to `heightSublevel (unitClosedBall d) (v : Euclid d) t`. -/
lemma neg_dir_mem_heightSublevel_unitClosedBall {d : ℕ} (v : SphereDir d) {t : ℝ}
    (ht : -1 ≤ t) : -(v : Euclid d) ∈ heightSublevel (unitClosedBall d) (v : Euclid d) t := by
  refine ⟨neg_mem_unitClosedBall (sphereDir_mem_unitClosedBall v), ?_⟩
  rw [heightFun_apply, inner_neg_left, inner_sphereDir_self]
  exact ht

/-- For `v : SphereDir d` and `-1 ≤ t`, `heightSublevel (unitClosedBall d) (v : Euclid d) t` is
nonempty. -/
theorem nonempty_heightSublevel_unitClosedBall_of_neg_one_le {d : ℕ} (v : SphereDir d) {t : ℝ}
    (ht : -1 ≤ t) : (heightSublevel (unitClosedBall d) (v : Euclid d) t).Nonempty :=
  ⟨-(v : Euclid d), neg_dir_mem_heightSublevel_unitClosedBall v ht⟩

/-- Reusable natural isomorphism `F ≅ CategoryTheory.intervalModule 𝓀 I` from compatible
componentwise isomorphisms `F.obj p ≅ ModuleCat.of 𝓀 𝓀` over `p ∈ I` and vanishing outside `I`. -/
def isoIntervalModuleOfAugmentation {P : Type*} [Preorder P] (𝓀 : Type u) [Field 𝓀]
    (F : P ⥤ ModuleCat.{u} 𝓀) (I : Set P) [I.OrdConnected]
    (hOut : ∀ p, p ∉ I → Limits.IsZero (F.obj p))
    (isoIn : ∀ p ∈ I, F.obj p ≅ ModuleCat.of 𝓀 𝓀)
    (hCoh : ∀ {p q : P} (f : p ⟶ q) (hp : p ∈ I) (hq : q ∈ I),
      F.map f ≫ (isoIn q hq).hom = (isoIn p hp).hom) :
    F ≅ CategoryTheory.intervalModule 𝓀 I := by
  classical
  refine NatIso.ofComponents
    (fun p ↦ if hp : p ∈ I then isoIn p hp ≪≫ (CategoryTheory.intervalModuleObjIso 𝓀 hp).symm
      else (hOut p hp).iso (CategoryTheory.isZero_intervalModule_obj_of_notMem 𝓀 hp))
    (fun {p q} f ↦ ?_)
  by_cases hp : p ∈ I
  · by_cases hq : q ∈ I
    · simp only [hp, hq, ↓reduceDIte, Iso.trans_hom, Iso.symm_hom]
      rw [← Category.assoc, hCoh f hp hq, Category.assoc]
      congr 1
      rw [CategoryTheory.intervalModuleObjIso_inv, CategoryTheory.intervalModuleObjIso_inv]
      refine ModuleCat.hom_ext <| LinearMap.ext fun r ↦ ?_
      exact (CategoryTheory.intervalModule_map_symm_apply 𝓀 f hp hq r).symm
    · exact (CategoryTheory.isZero_intervalModule_obj_of_notMem 𝓀 hq).eq_of_tgt _ _
  · exact (hOut p hp).eq_of_src _ _

/-- Capped interleaving distance is invariant under natural isomorphisms of both arguments. -/
theorem cappedInterleavingDist_congr_iso {X : Set ℝ} (hX : IsCappedInterval X)
    {C : Type*} [Category* C] {U₁ U₂ V₁ V₂ : ↥X ⥤ C} (eU : U₁ ≅ U₂) (eV : V₁ ≅ V₂) :
    cappedInterleavingDist hX U₁ V₁ = cappedInterleavingDist hX U₂ V₂ := by
  refine le_antisymm ?_ ?_
  · calc
      cappedInterleavingDist hX U₁ V₁
        ≤ cappedInterleavingDist hX U₁ U₂ +
            (cappedInterleavingDist hX U₂ V₂ + cappedInterleavingDist hX V₂ V₁) :=
          (cappedInterleavingDist_triangle hX U₁ U₂ V₁).trans
            (add_le_add_right (cappedInterleavingDist_triangle hX U₂ V₂ V₁) _)
      _ = cappedInterleavingDist hX U₂ V₂ := by
          rw [cappedInterleavingDist_eq_zero_of_iso hX eU,
            cappedInterleavingDist_eq_zero_of_iso hX eV.symm, zero_add, add_zero]
  · calc
      cappedInterleavingDist hX U₂ V₂
        ≤ cappedInterleavingDist hX U₂ U₁ +
            (cappedInterleavingDist hX U₁ V₁ + cappedInterleavingDist hX V₁ V₂) :=
          (cappedInterleavingDist_triangle hX U₂ U₁ V₂).trans
            (add_le_add_right (cappedInterleavingDist_triangle hX U₁ V₁ V₂) _)
      _ = cappedInterleavingDist hX U₁ V₁ := by
          rw [cappedInterleavingDist_eq_zero_of_iso hX eU.symm,
            cappedInterleavingDist_eq_zero_of_iso hX eV, zero_add, add_zero]

/-- Degree-`0` Euclidean-height PHT of the closed unit disk `𝔻²` in any direction `v` is naturally
isomorphic to the full interval module on `𝕀 = [-1, 1]`. -/
def phtUnitHeightDisk₀Iso (𝓀 : Type u) [Field 𝓀] (v : SphereDir 2) :
    phtUnitHeight 𝓀 (unitClosedBall 2) 0 v ≅
      CategoryTheory.intervalModule 𝓀 (Set.univ : Set ↥unitHeightInterval) :=
  isoIntervalModuleOfAugmentation 𝓀 (phtUnitHeight 𝓀 (unitClosedBall 2) 0 v) Set.univ
    (fun _ h ↦ (h (Set.mem_univ _)).elim)
    (fun t _ ↦ convexSingularHomology₀Iso 𝓀
      (nonempty_heightSublevel_unitClosedBall_of_neg_one_le v t.2.1)
      (convex_heightSublevel (convex_unitClosedBall 2) (v : Euclid 2) (t : ℝ)))
    (fun _ _ _ ↦ by
      rw [phtUnitHeight_map]
      exact convexSingularHomology₀Iso_naturality 𝓀 _ _ _ _ _)

/-- Degree-`0` angular PHT of the closed unit disk `𝔻²` in any direction `v` is naturally
isomorphic to the full interval module on `Θ = [-π, 0]`. -/
def phtAngularDisk₀Iso (𝓀 : Type u) [Field 𝓀] (v : SphereDir 2) :
    phtAngular 𝓀 (unitClosedBall 2) 0 v ≅
      CategoryTheory.intervalModule 𝓀 (Set.univ : Set ↥angularInterval) :=
  isoIntervalModuleOfAugmentation 𝓀 (phtAngular 𝓀 (unitClosedBall 2) 0 v) Set.univ
    (fun _ h ↦ (h (Set.mem_univ _)).elim)
    (fun θ _ ↦ convexSingularHomology₀Iso 𝓀
      (nonempty_heightSublevel_unitClosedBall_of_neg_one_le v (Real.neg_one_le_cos (θ : ℝ)))
      (convex_heightSublevel (convex_unitClosedBall 2) (v : Euclid 2) (Real.cos (θ : ℝ))))
    (fun _ _ _ ↦ by
      rw [phtAngular_map]
      exact convexSingularHomology₀Iso_naturality 𝓀 _ _ _ _ _)

/-- Positive-degree Euclidean-height PHT of `𝔻²` vanishes identically in every direction `v`. -/
theorem isZero_phtUnitHeightDisk_succ (𝓀 : Type u) [Field 𝓀] (n : ℕ) (v : SphereDir 2) :
    Limits.IsZero (phtUnitHeight 𝓀 (unitClosedBall 2) (n + 1) v) := by
  rw [Functor.isZero_iff]
  intro t
  rw [phtUnitHeight_obj]
  exact isZero_singularHomologyVect_succ_of_convex 𝓀
    (nonempty_heightSublevel_unitClosedBall_of_neg_one_le v t.2.1)
    (convex_heightSublevel (convex_unitClosedBall 2) (v : Euclid 2) (t : ℝ)) n

/-- Positive-degree angular PHT of `𝔻²` vanishes identically in every direction `v`. -/
theorem isZero_phtAngularDisk_succ (𝓀 : Type u) [Field 𝓀] (n : ℕ) (v : SphereDir 2) :
    Limits.IsZero (phtAngular 𝓀 (unitClosedBall 2) (n + 1) v) := by
  rw [Functor.isZero_iff]
  intro θ
  rw [phtAngular_obj]
  exact isZero_singularHomologyVect_succ_of_convex 𝓀
    (nonempty_heightSublevel_unitClosedBall_of_neg_one_le v (Real.neg_one_le_cos (θ : ℝ)))
    (convex_heightSublevel (convex_unitClosedBall 2) (v : Euclid 2) (Real.cos (θ : ℝ))) n

/-! ### Section 2: Unit-Circle Directions, Six-Direction Sample, and Metric/Hausdorff Bounds -/

/-- Polar parameterization `θ ↦ (cos θ, sin θ)` of unit directions on `𝕊¹ = SphereDir 2`. -/
def circleDir (θ : ℝ) : SphereDir 2 :=
  ⟨WithLp.toLp 2 ![Real.cos θ, Real.sin θ], by
    rw [mem_unitSphere_iff, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]⟩

/-- Definitional unfolding of `circleDir`. -/
lemma circleDir_def (θ : ℝ) :
    (circleDir θ : Euclid 2) = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := rfl

/-- Coordinate values of `circleDir θ`. -/
@[simp] lemma circleDir_apply_zero (θ : ℝ) :
    WithLp.ofLp (circleDir θ : Euclid 2) 0 = Real.cos θ := rfl
@[simp] lemma circleDir_apply_one (θ : ℝ) :
    WithLp.ofLp (circleDir θ : Euclid 2) 1 = Real.sin θ := rfl

/-- `2π`-periodicity of `circleDir`. -/
lemma circleDir_add_two_pi (θ : ℝ) : circleDir (θ + 2 * Real.pi) = circleDir θ := by
  ext i
  fin_cases i <;> simp [circleDir, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Subtracting `2π` preserves `circleDir`. -/
lemma circleDir_sub_two_pi (θ : ℝ) : circleDir (θ - 2 * Real.pi) = circleDir θ := by
  have h := (circleDir_add_two_pi (θ - 2 * Real.pi)).symm
  rwa [sub_add_cancel] at h

/-- At angle `0`, `circleDir 0` agrees with `stdSphereDirX = (1, 0)`. -/
lemma circleDir_zero : circleDir 0 = stdSphereDirX := by
  apply Subtype.ext
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, circleDir_apply_zero, Real.cos_zero]
    rfl
  · simp only [Fin.mk_one, Fin.isValue, circleDir_apply_one, Real.sin_zero]
    rfl

/-- Euclidean inner product of two polar unit vectors `circleDir α` and `circleDir β`. -/
@[simp]
theorem inner_circleDir (α β : ℝ) :
    @inner ℝ (Euclid 2) _ (circleDir α : Euclid 2) (circleDir β : Euclid 2) =
      Real.cos (α - β) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [circleDir_apply_zero, circleDir_apply_one, RCLike.inner_apply, conj_trivial]
  rw [Real.cos_sub]
  ring

/-- Geodesic distance between `circleDir α` and `circleDir β` equals `|α - β|` whenever
`|α - β| ≤ π`. -/
theorem geodesicSphereDist_circleDir_of_abs_sub_le_pi {α β : ℝ} (h : |α - β| ≤ Real.pi) :
    geodesicSphereDist (circleDir α) (circleDir β) = |α - β| := by
  rw [geodesicSphereDist_def, inner_circleDir, ← Real.cos_abs (α - β)]
  exact Real.arccos_cos (abs_nonneg _) h

/-- Every unit vector `w ∈ 𝕊¹` lies in the image of `circleDir` on `[0, 2π]`. -/
theorem exists_circleDir_mem_Icc_zero_two_pi (w : SphereDir 2) :
    ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), circleDir θ = w := by
  let x : ℝ := WithLp.ofLp (w : Euclid 2) 0
  let y : ℝ := WithLp.ofLp (w : Euclid 2) 1
  have hsq : x ^ 2 + y ^ 2 = 1 := by
    have hn : ‖(w : Euclid 2)‖ ^ 2 = 1 := by rw [norm_sphereDir, one_pow]
    rwa [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
      Real.norm_eq_abs, sq_abs] at hn
  have hx : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by nlinarith [sq_nonneg y], by nlinarith [sq_nonneg y]⟩
  have hsin_sq : Real.sin (Real.arccos x) ^ 2 = y ^ 2 := by
    rw [Real.sin_arccos, Real.sq_sqrt (by nlinarith)]
    linarith
  have hsin_nonneg : 0 ≤ Real.sin (Real.arccos x) := by
    rw [Real.sin_arccos]
    exact Real.sqrt_nonneg _
  rcases le_or_gt 0 y with hy | hy
  · refine ⟨Real.arccos x, ⟨Real.arccos_nonneg x,
      by linarith [Real.arccos_le_pi x, Real.pi_pos]⟩, ?_⟩
    have hy_eq : Real.sin (Real.arccos x) = y := by nlinarith
    ext i
    fin_cases i
    · change Real.cos (Real.arccos x) = x
      exact Real.cos_arccos hx.1 hx.2
    · exact hy_eq
  · refine ⟨2 * Real.pi - Real.arccos x,
      ⟨by linarith [Real.arccos_le_pi x, Real.pi_pos], by linarith [Real.arccos_nonneg x]⟩, ?_⟩
    have hy_eq : Real.sin (Real.arccos x) = -y := by nlinarith
    ext i
    fin_cases i
    · change Real.cos (2 * Real.pi - Real.arccos x) = x
      rw [show 2 * Real.pi - Real.arccos x = -Real.arccos x + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_neg, Real.cos_arccos hx.1 hx.2]
    · change Real.sin (2 * Real.pi - Real.arccos x) = y
      rw [show 2 * Real.pi - Real.arccos x = -Real.arccos x + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_neg, hy_eq, neg_neg]

/-- The six equidistant sixth-root-of-unity sample directions `v_k = e^{2π i k / 6} ∈ 𝕊¹`. -/
def sixthRootDir (k : Fin 6) : SphereDir 2 := circleDir (2 * Real.pi * (k : ℝ) / 6)

/-- Definitional unfolding of `sixthRootDir`. -/
lemma sixthRootDir_def (k : Fin 6) :
    sixthRootDir k = circleDir (2 * Real.pi * (k : ℝ) / 6) := rfl

/-- The six-direction subset `A_6 = {v_0, ..., v_5} ⊆ SphereDir 2`. -/
def sixthRootSample : Set (SphereDir 2) := Set.range sixthRootDir

/-- Definitional unfolding of `sixthRootSample`. -/
lemma sixthRootSample_def : sixthRootSample = Set.range sixthRootDir := rfl

/-- Membership characterization for `sixthRootSample`. -/
@[simp, grind =] lemma mem_sixthRootSample_iff {v : SphereDir 2} :
    v ∈ sixthRootSample ↔ ∃ k : Fin 6, sixthRootDir k = v := Iff.rfl

/-- North pole query direction `w = (0, 1) = e^{iπ/2} ∈ 𝕊¹`. -/
def northDir : SphereDir 2 := circleDir (Real.pi / 2)

/-- Definitional unfolding of `northDir`. -/
lemma northDir_def : northDir = circleDir (Real.pi / 2) := rfl

/-- `northDir` coincides with `stdSphereDirY = (0, 1)`. -/
lemma northDir_eq_stdSphereDirY : northDir = stdSphereDirY := by
  apply Subtype.ext
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, northDir_def, circleDir_apply_zero, Real.cos_pi_div_two]
    rfl
  · simp only [Fin.mk_one, Fin.isValue, northDir_def, circleDir_apply_one, Real.sin_pi_div_two]
    rfl

/-- South pole query direction `w = (0, -1) = e^{-iπ/2} ∈ 𝕊¹`. -/
def southDir : SphereDir 2 := circleDir (-Real.pi / 2)

/-- Definitional unfolding of `southDir`. -/
lemma southDir_def : southDir = circleDir (-Real.pi / 2) := rfl

/-- As ambient vectors in `ℝ²`, `southDir` is the negation of `northDir`. -/
lemma southDir_coe_eq_neg_northDir : (southDir : Euclid 2) = -(northDir : Euclid 2) := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, southDir_def, northDir_def, PiLp.neg_apply,
      circleDir_apply_zero, show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.cos_neg,
      Real.cos_pi_div_two, neg_zero]
  · simp only [Fin.mk_one, Fin.isValue, southDir_def, northDir_def, PiLp.neg_apply,
      circleDir_apply_one, show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.sin_neg]

/-- Sample element `v_k` viewed in `↥(geodesicSpherePreimage sixthRootSample)`. -/
def sixthRootGeodesicSample (k : Fin 6) : ↥(geodesicSpherePreimage sixthRootSample) :=
  ⟨⟨sixthRootDir k⟩, ⟨k, rfl⟩⟩

@[simp] lemma sixthRootGeodesicSample_coe_toSphereDir (k : Fin 6) :
    (sixthRootGeodesicSample k).1.toSphereDir = sixthRootDir k := rfl

/-- Geodesic distances from each `sixthRootDir k` (`k = 0, ..., 5`) to `northDir`. -/
@[simp] theorem geodesicSphereDist_sixthRootDir_zero_northDir :
    geodesicSphereDist (sixthRootDir 0) northDir = Real.pi / 2 := by
  rw [sixthRootDir_def, northDir_def, Fin.val_zero, Nat.cast_zero, mul_zero, zero_div,
    geodesicSphereDist_circleDir_of_abs_sub_le_pi
      (by rw [zero_sub, abs_neg, abs_of_pos (half_pos Real.pi_pos)]; linarith [Real.pi_pos]),
    zero_sub, abs_neg, abs_of_pos (half_pos Real.pi_pos)]

@[simp] theorem geodesicSphereDist_sixthRootDir_one_northDir :
    geodesicSphereDist (sixthRootDir 1) northDir = Real.pi / 6 := by
  have hpi := Real.pi_pos
  rw [sixthRootDir_def, northDir_def, Fin.val_one, Nat.cast_one,
    geodesicSphereDist_circleDir_of_abs_sub_le_pi
      (by rw [show 2 * Real.pi * 1 / 6 - Real.pi / 2 = -(Real.pi / 6) by ring, abs_neg,
        abs_of_pos (by positivity)]; linarith),
    show 2 * Real.pi * 1 / 6 - Real.pi / 2 = -(Real.pi / 6) by ring, abs_neg,
    abs_of_pos (by positivity)]

@[simp] theorem geodesicSphereDist_sixthRootDir_two_northDir :
    geodesicSphereDist (sixthRootDir 2) northDir = Real.pi / 6 := by
  have hpi := Real.pi_pos
  have hval : ((2 : Fin 6) : ℝ) = 2 := rfl
  rw [sixthRootDir_def, northDir_def, hval,
    geodesicSphereDist_circleDir_of_abs_sub_le_pi
      (by rw [show 2 * Real.pi * 2 / 6 - Real.pi / 2 = Real.pi / 6 by ring,
        abs_of_pos (by positivity)]; linarith),
    show 2 * Real.pi * 2 / 6 - Real.pi / 2 = Real.pi / 6 by ring, abs_of_pos (by positivity)]

@[simp] theorem geodesicSphereDist_sixthRootDir_three_northDir :
    geodesicSphereDist (sixthRootDir 3) northDir = Real.pi / 2 := by
  have hpi := Real.pi_pos
  have hval : ((3 : Fin 6) : ℝ) = 3 := rfl
  rw [sixthRootDir_def, northDir_def, hval,
    geodesicSphereDist_circleDir_of_abs_sub_le_pi
      (by rw [show 2 * Real.pi * 3 / 6 - Real.pi / 2 = Real.pi / 2 by ring,
        abs_of_pos (by positivity)]; linarith),
    show 2 * Real.pi * 3 / 6 - Real.pi / 2 = Real.pi / 2 by ring, abs_of_pos (by positivity)]

@[simp] theorem geodesicSphereDist_sixthRootDir_four_northDir :
    geodesicSphereDist (sixthRootDir 4) northDir = 5 * Real.pi / 6 := by
  have hpi := Real.pi_pos
  have hval : ((4 : Fin 6) : ℝ) = 4 := rfl
  rw [sixthRootDir_def, northDir_def, hval,
    geodesicSphereDist_circleDir_of_abs_sub_le_pi
      (by rw [show 2 * Real.pi * 4 / 6 - Real.pi / 2 = 5 * Real.pi / 6 by ring,
        abs_of_pos (by positivity)]; linarith),
    show 2 * Real.pi * 4 / 6 - Real.pi / 2 = 5 * Real.pi / 6 by ring, abs_of_pos (by positivity)]

@[simp] theorem geodesicSphereDist_sixthRootDir_five_northDir :
    geodesicSphereDist (sixthRootDir 5) northDir = 5 * Real.pi / 6 := by
  have hpi := Real.pi_pos
  have h5 : sixthRootDir 5 = circleDir (-Real.pi / 3) := by
    rw [sixthRootDir_def, show ((5 : Fin 6) : ℝ) = 5 from rfl,
      show 2 * Real.pi * 5 / 6 = -Real.pi / 3 + 2 * Real.pi by ring, circleDir_add_two_pi]
  rw [h5, northDir_def,
    geodesicSphereDist_circleDir_of_abs_sub_le_pi
      (by rw [show -Real.pi / 3 - Real.pi / 2 = -(5 * Real.pi / 6) by ring, abs_neg,
        abs_of_pos (by positivity)]; linarith),
    show -Real.pi / 3 - Real.pi / 2 = -(5 * Real.pi / 6) by ring, abs_neg,
    abs_of_pos (by positivity)]

/-- Consolidated table of geodesic distances from `sixthRootDir k` to `northDir`. -/
theorem geodesicSphereDist_sixthRootDir_northDir :
    geodesicSphereDist (sixthRootDir 0) northDir = Real.pi / 2 ∧
    geodesicSphereDist (sixthRootDir 1) northDir = Real.pi / 6 ∧
    geodesicSphereDist (sixthRootDir 2) northDir = Real.pi / 6 ∧
    geodesicSphereDist (sixthRootDir 3) northDir = Real.pi / 2 ∧
    geodesicSphereDist (sixthRootDir 4) northDir = 5 * Real.pi / 6 ∧
    geodesicSphereDist (sixthRootDir 5) northDir = 5 * Real.pi / 6 :=
  ⟨geodesicSphereDist_sixthRootDir_zero_northDir,
    geodesicSphereDist_sixthRootDir_one_northDir,
    geodesicSphereDist_sixthRootDir_two_northDir,
    geodesicSphereDist_sixthRootDir_three_northDir,
    geodesicSphereDist_sixthRootDir_four_northDir,
    geodesicSphereDist_sixthRootDir_five_northDir⟩

/-- Pairwise geodesic separation `d_g(v_1, v_2) = π / 3`. -/
@[simp] theorem geodesicSphereDist_sixthRootDir_one_two :
    geodesicSphereDist (sixthRootDir 1) (sixthRootDir 2) = Real.pi / 3 := by
  have hpi := Real.pi_pos
  rw [sixthRootDir_def, sixthRootDir_def, Fin.val_one, Nat.cast_one,
    show ((2 : Fin 6) : ℝ) = 2 from rfl,
    geodesicSphereDist_circleDir_of_abs_sub_le_pi
      (by rw [show 2 * Real.pi * 1 / 6 - 2 * Real.pi * 2 / 6 = -(Real.pi / 3) by ring, abs_neg,
        abs_of_pos (by positivity)]; linarith),
    show 2 * Real.pi * 1 / 6 - 2 * Real.pi * 2 / 6 = -(Real.pi / 3) by ring, abs_neg,
    abs_of_pos (by positivity)]

/-- Auxiliary pairwise geodesic distances from `sixthRootDir` elements to `v_1` and `v_2`. -/
theorem geodesicSphereDist_sixthRootDir_zero_one :
    geodesicSphereDist (sixthRootDir 0) (sixthRootDir 1) = Real.pi / 3 := by
  have hpi := Real.pi_pos
  rw [sixthRootDir_def, sixthRootDir_def, Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.cast_one,
    geodesicSphereDist_circleDir_of_abs_sub_le_pi
      (by rw [show 2 * Real.pi * 0 / 6 - 2 * Real.pi * 1 / 6 = -(Real.pi / 3) by ring, abs_neg,
        abs_of_pos (by positivity)]; linarith),
    show 2 * Real.pi * 0 / 6 - 2 * Real.pi * 1 / 6 = -(Real.pi / 3) by ring, abs_neg,
    abs_of_pos (by positivity)]

theorem geodesicSphereDist_sixthRootDir_zero_two :
    geodesicSphereDist (sixthRootDir 0) (sixthRootDir 2) = 2 * Real.pi / 3 := by
  have hpi := Real.pi_pos
  rw [sixthRootDir_def, sixthRootDir_def, Fin.val_zero, Nat.cast_zero,
    show ((2 : Fin 6) : ℝ) = 2 from rfl,
    geodesicSphereDist_circleDir_of_abs_sub_le_pi
      (by rw [show 2 * Real.pi * 0 / 6 - 2 * Real.pi * 2 / 6 = -(2 * Real.pi / 3) by ring,
        abs_neg, abs_of_pos (by positivity)]; linarith),
    show 2 * Real.pi * 0 / 6 - 2 * Real.pi * 2 / 6 = -(2 * Real.pi / 3) by ring, abs_neg,
    abs_of_pos (by positivity)]

theorem geodesicSphereDist_sixthRootDir_three_one :
    geodesicSphereDist (sixthRootDir 3) (sixthRootDir 1) = 2 * Real.pi / 3 := by
  have hpi := Real.pi_pos
  rw [sixthRootDir_def, sixthRootDir_def, show ((3 : Fin 6) : ℝ) = 3 from rfl,
    Fin.val_one, Nat.cast_one,
    geodesicSphereDist_circleDir_of_abs_sub_le_pi
      (by rw [show 2 * Real.pi * 3 / 6 - 2 * Real.pi * 1 / 6 = 2 * Real.pi / 3 by ring,
        abs_of_pos (by positivity)]; linarith),
    show 2 * Real.pi * 3 / 6 - 2 * Real.pi * 1 / 6 = 2 * Real.pi / 3 by ring,
    abs_of_pos (by positivity)]

theorem geodesicSphereDist_sixthRootDir_three_two :
    geodesicSphereDist (sixthRootDir 3) (sixthRootDir 2) = Real.pi / 3 := by
  have hpi := Real.pi_pos
  rw [sixthRootDir_def, sixthRootDir_def, show ((3 : Fin 6) : ℝ) = 3 from rfl,
    show ((2 : Fin 6) : ℝ) = 2 from rfl,
    geodesicSphereDist_circleDir_of_abs_sub_le_pi
      (by rw [show 2 * Real.pi * 3 / 6 - 2 * Real.pi * 2 / 6 = Real.pi / 3 by ring,
        abs_of_pos (by positivity)]; linarith),
    show 2 * Real.pi * 3 / 6 - 2 * Real.pi * 2 / 6 = Real.pi / 3 by ring,
    abs_of_pos (by positivity)]

theorem geodesicSphereDist_sixthRootDir_four_one :
    geodesicSphereDist (sixthRootDir 4) (sixthRootDir 1) = Real.pi := by
  have hpi := Real.pi_pos
  rw [sixthRootDir_def, sixthRootDir_def, show ((4 : Fin 6) : ℝ) = 4 from rfl,
    Fin.val_one, Nat.cast_one,
    geodesicSphereDist_circleDir_of_abs_sub_le_pi
      (by rw [show 2 * Real.pi * 4 / 6 - 2 * Real.pi * 1 / 6 = Real.pi by ring,
        abs_of_pos hpi]),
    show 2 * Real.pi * 4 / 6 - 2 * Real.pi * 1 / 6 = Real.pi by ring, abs_of_pos hpi]

theorem geodesicSphereDist_sixthRootDir_four_two :
    geodesicSphereDist (sixthRootDir 4) (sixthRootDir 2) = 2 * Real.pi / 3 := by
  have hpi := Real.pi_pos
  rw [sixthRootDir_def, sixthRootDir_def, show ((4 : Fin 6) : ℝ) = 4 from rfl,
    show ((2 : Fin 6) : ℝ) = 2 from rfl,
    geodesicSphereDist_circleDir_of_abs_sub_le_pi
      (by rw [show 2 * Real.pi * 4 / 6 - 2 * Real.pi * 2 / 6 = 2 * Real.pi / 3 by ring,
        abs_of_pos (by positivity)]; linarith),
    show 2 * Real.pi * 4 / 6 - 2 * Real.pi * 2 / 6 = 2 * Real.pi / 3 by ring,
    abs_of_pos (by positivity)]

theorem geodesicSphereDist_sixthRootDir_five_one :
    geodesicSphereDist (sixthRootDir 5) (sixthRootDir 1) = 2 * Real.pi / 3 := by
  have hpi := Real.pi_pos
  have h5 : sixthRootDir 5 = circleDir (-Real.pi / 3) := by
    rw [sixthRootDir_def, show ((5 : Fin 6) : ℝ) = 5 from rfl,
      show 2 * Real.pi * 5 / 6 = -Real.pi / 3 + 2 * Real.pi by ring, circleDir_add_two_pi]
  rw [h5, sixthRootDir_def, Fin.val_one, Nat.cast_one,
    geodesicSphereDist_circleDir_of_abs_sub_le_pi
      (by rw [show -Real.pi / 3 - 2 * Real.pi * 1 / 6 = -(2 * Real.pi / 3) by ring, abs_neg,
        abs_of_pos (by positivity)]; linarith),
    show -Real.pi / 3 - 2 * Real.pi * 1 / 6 = -(2 * Real.pi / 3) by ring, abs_neg,
    abs_of_pos (by positivity)]

theorem geodesicSphereDist_sixthRootDir_five_two :
    geodesicSphereDist (sixthRootDir 5) (sixthRootDir 2) = Real.pi := by
  have hpi := Real.pi_pos
  have h5 : sixthRootDir 5 = circleDir (-Real.pi / 3) := by
    rw [sixthRootDir_def, show ((5 : Fin 6) : ℝ) = 5 from rfl,
      show 2 * Real.pi * 5 / 6 = -Real.pi / 3 + 2 * Real.pi by ring, circleDir_add_two_pi]
  rw [h5, sixthRootDir_def, show ((2 : Fin 6) : ℝ) = 2 from rfl,
    geodesicSphereDist_circleDir_of_abs_sub_le_pi
      (by rw [show -Real.pi / 3 - 2 * Real.pi * 2 / 6 = -Real.pi by ring, abs_neg,
        abs_of_pos hpi]),
    show -Real.pi / 3 - 2 * Real.pi * 2 / 6 = -Real.pi by ring, abs_neg, abs_of_pos hpi]

/-- Distinctness of `sixthRootDir 1` and `sixthRootDir 2`. -/
lemma sixthRootDir_one_ne_two : sixthRootDir 1 ≠ sixthRootDir 2 := by
  intro h
  have hd := geodesicSphereDist_sixthRootDir_one_two
  rw [h, geodesicSphereDist_self] at hd
  linarith [Real.pi_pos]

/-- Euclidean chordal distance `d_2(v_1, northDir) = √(2 - √3)` between `v_1 = e^{iπ/3}` and
`w = e^{iπ/2}`. -/
theorem euclidSphereDist_sixthRootDir_one_northDir :
    euclidSphereDist (sixthRootDir 1) northDir = Real.sqrt (2 - Real.sqrt 3) := by
  have hsqrt_le : Real.sqrt 3 ≤ 2 := by
    rw [← Real.sqrt_sq zero_le_two]
    exact Real.sqrt_le_sqrt (by norm_num)
  rw [← sq_eq_sq₀ (euclidSphereDist_nonneg _ _) (Real.sqrt_nonneg _), euclidSphereDist_sq_eq,
    Real.sq_sqrt (by linarith), sixthRootDir_def, northDir_def, inner_circleDir,
    Fin.val_one, Nat.cast_one, show 2 * Real.pi * 1 / 6 - Real.pi / 2 = -(Real.pi / 6) by ring,
    Real.cos_neg, Real.cos_pi_div_six]
  ring

/-- Relative interval-proportion comparison between the angular worst-case shift `2(π / 6)` in
`Θ = [-π, 0]` (length `π`) and the Euclidean worst-case shift `2√(2 - √3)` in `𝕀 = [-1, 1]`
(length `2`). -/
theorem angular_vs_euclid_interval_proportion :
    (2 * (Real.pi / 6)) / Real.pi = 1 / 3 ∧
    (2 * Real.sqrt (2 - Real.sqrt 3)) / 2 = Real.sqrt (2 - Real.sqrt 3) ∧
    (2 * (Real.pi / 6)) / Real.pi < (2 * Real.sqrt (2 - Real.sqrt 3)) / 2 := by
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hp1 : (2 * (Real.pi / 6)) / Real.pi = 1 / 3 := by field_simp; ring
  have hp2 : (2 * Real.sqrt (2 - Real.sqrt 3)) / 2 = Real.sqrt (2 - Real.sqrt 3) := by ring
  refine ⟨hp1, hp2, ?_⟩
  rw [hp1, hp2]
  have hsqrt3_lt : Real.sqrt 3 < 17 / 9 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 9)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)

/-- Every direction `w ∈ 𝕊¹` lies within geodesic distance `π / 6` of at least one sample direction
`sixthRootDir k` (`k ∈ Fin 6`). -/
theorem exists_sixthRootDir_geodesicSphereDist_le_pi_div_six (w : SphereDir 2) :
    ∃ k : Fin 6, geodesicSphereDist (sixthRootDir k) w ≤ Real.pi / 6 := by
  have hpi := Real.pi_pos
  obtain ⟨θ, ⟨hθ0, hθ2⟩, rfl⟩ := exists_circleDir_mem_Icc_zero_two_pi w
  have sector : ∀ (k : Fin 6) (α : ℝ), circleDir α = sixthRootDir k → |α - θ| ≤ Real.pi / 6 →
      geodesicSphereDist (sixthRootDir k) (circleDir θ) ≤ Real.pi / 6 := by
    intro k α hα habs
    rw [← hα, geodesicSphereDist_circleDir_of_abs_sub_le_pi (by linarith)]
    exact habs
  rcases le_total θ (Real.pi / 6) with h1 | h1
  · exact ⟨0, sector 0 0 (by simp [sixthRootDir_def]) (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
  · rcases le_total θ (Real.pi / 2) with h2 | h2
    · exact ⟨1, sector 1 (Real.pi / 3) (by
          rw [sixthRootDir_def, Fin.val_one, Nat.cast_one]; congr 1; ring)
        (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
    · rcases le_total θ (5 * Real.pi / 6) with h3 | h3
      · exact ⟨2, sector 2 (2 * Real.pi / 3) (by
            rw [sixthRootDir_def, show ((2 : Fin 6) : ℝ) = 2 from rfl]; congr 1; ring)
          (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
      · rcases le_total θ (7 * Real.pi / 6) with h4 | h4
        · exact ⟨3, sector 3 Real.pi (by
              rw [sixthRootDir_def, show ((3 : Fin 6) : ℝ) = 3 from rfl]; congr 1; ring)
            (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
        · rcases le_total θ (3 * Real.pi / 2) with h5 | h5
          · exact ⟨4, sector 4 (4 * Real.pi / 3) (by
                rw [sixthRootDir_def, show ((4 : Fin 6) : ℝ) = 4 from rfl]; congr 1; ring)
              (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
          · rcases le_total θ (11 * Real.pi / 6) with h6 | h6
            · exact ⟨5, sector 5 (5 * Real.pi / 3) (by
                  rw [sixthRootDir_def, show ((5 : Fin 6) : ℝ) = 5 from rfl]; congr 1; ring)
                (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
            · exact ⟨0, sector 0 (2 * Real.pi) (by
                  rw [sixthRootDir_def, Fin.val_zero, Nat.cast_zero, mul_zero, zero_div,
                    ← circleDir_add_two_pi 0, zero_add])
                (abs_le.mpr ⟨by linarith, by linarith⟩)⟩

/-- Every sample direction `sixthRootDir k` has geodesic distance at least `π / 6` from `northDir`.
-/
theorem pi_div_six_le_geodesicSphereDist_sixthRootDir_northDir (k : Fin 6) :
    Real.pi / 6 ≤ geodesicSphereDist (sixthRootDir k) northDir := by
  have hpi := Real.pi_pos
  fin_cases k <;> simp <;> linarith

/-- Exact geodesic Hausdorff distance `d_H(A_6, 𝕊¹) = π / 6` between the six-direction sample
`geodesicSpherePreimage sixthRootSample` and `Set.univ` in `GeodesicSphere 2`. -/
theorem hausdorffDist_sixthRootSample_univ :
    Metric.hausdorffDist (geodesicSpherePreimage sixthRootSample)
      (Set.univ : Set (GeodesicSphere 2)) = Real.pi / 6 := by
  have hpi := Real.pi_pos
  let S := geodesicSpherePreimage sixthRootSample
  let U : Set (GeodesicSphere 2) := Set.univ
  have hS_ne : S.Nonempty := ⟨⟨sixthRootDir 0⟩, ⟨0, rfl⟩⟩
  have hU_ne : U.Nonempty := ⟨⟨northDir⟩, Set.mem_univ _⟩
  have hU_bdd : Bornology.IsBounded U := isCompact_univ.isBounded
  have hS_bdd : Bornology.IsBounded S := hU_bdd.subset (Set.subset_univ S)
  refine le_antisymm ?_ ?_
  · refine Metric.hausdorffDist_le_of_mem_dist (by positivity)
      (fun x _ ↦ ⟨x, Set.mem_univ x, by rw [dist_self]; positivity⟩) (fun x _ ↦ ?_)
    obtain ⟨k, hk⟩ := exists_sixthRootDir_geodesicSphereDist_le_pi_div_six x.toSphereDir
    refine ⟨⟨sixthRootDir k⟩, ⟨k, rfl⟩, ?_⟩
    rw [dist_geodesicSphere, geodesicSphereDist_comm]
    exact hk
  · rw [Metric.hausdorffDist_comm]
    have hfin : Metric.hausdorffEDist U S ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hU_ne hS_ne hU_bdd hS_bdd
    refine le_trans ?_ (Metric.infDist_le_hausdorffDist_of_mem (Set.mem_univ ⟨northDir⟩) hfin)
    rw [Metric.le_infDist hS_ne]
    rintro z ⟨k, hk⟩
    rw [dist_geodesicSphere, ← hk, geodesicSphereDist_comm]
    exact pi_div_six_le_geodesicSphereDist_sixthRootDir_northDir k

/-! ### Section 3: Cofinal Past Light-Cone Subcategories at `-π / 6` and `-2π / 3` -/

/-- Benchmark angle `-π ∈ [-π, 0]`. -/
def angNegPi : ↥angularInterval := ⟨-Real.pi, ⟨le_rfl, by linarith [Real.pi_pos]⟩⟩

/-- Benchmark angle `-5π / 6 ∈ [-π, 0]`. -/
def angNegFivePiDivSix : ↥angularInterval :=
  ⟨-5 * Real.pi / 6, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩

/-- Benchmark angle `-2π / 3 ∈ [-π, 0]`. -/
def angNegTwoPiDivThree : ↥angularInterval :=
  ⟨-2 * Real.pi / 3, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩

/-- Benchmark angle `-π / 2 ∈ [-π, 0]`. -/
def angNegPiDivTwo : ↥angularInterval :=
  ⟨-Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩

/-- Benchmark angle `-π / 3 ∈ [-π, 0]`. -/
def angNegPiDivThree : ↥angularInterval :=
  ⟨-Real.pi / 3, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩

/-- Benchmark angle `-π / 6 ∈ [-π, 0]`. -/
def angNegPiDivSix : ↥angularInterval :=
  ⟨-Real.pi / 6, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩

@[simp] lemma angNegPi_coe : (angNegPi : ℝ) = -Real.pi := rfl
@[simp] lemma angNegFivePiDivSix_coe : (angNegFivePiDivSix : ℝ) = -5 * Real.pi / 6 := rfl
@[simp] lemma angNegTwoPiDivThree_coe : (angNegTwoPiDivThree : ℝ) = -2 * Real.pi / 3 := rfl
@[simp] lemma angNegPiDivTwo_coe : (angNegPiDivTwo : ℝ) = -Real.pi / 2 := rfl
@[simp] lemma angNegPiDivThree_coe : (angNegPiDivThree : ℝ) = -Real.pi / 3 := rfl
@[simp] lemma angNegPiDivSix_coe : (angNegPiDivSix : ℝ) = -Real.pi / 6 := rfl

/-- Colimit of a functor naturally isomorphic to `(Functor.const J).obj X` over a connected index
category `J` is canonically isomorphic to `X`. -/
def colimitIsoOfConnectedConst {J : Type*} [SmallCategory J] [IsConnected J]
    {C : Type*} [Category* C] (D : J ⥤ C) [Limits.HasColimit D] (X : C)
    (ε : D ≅ (Functor.const J).obj X) :
    Limits.colimit D ≅ X := by
  let j₀ : J := Classical.arbitrary J
  let c : Limits.Cocone D := { pt := X, ι := ε.hom }
  refine
    { hom := Limits.colimit.desc D c
      inv := ε.inv.app j₀ ≫ Limits.colimit.ι D j₀
      hom_inv_id := by
        refine Limits.colimit.hom_ext fun j ↦ ?_
        rw [Category.comp_id, ← Category.assoc, Limits.colimit.ι_desc]
        change ε.hom.app j ≫ ε.inv.app j₀ ≫ Limits.colimit.ι D j₀ = Limits.colimit.ι D j
        have hconst : ε.inv.app j₀ ≫ Limits.colimit.ι D j₀ =
            ε.inv.app j ≫ Limits.colimit.ι D j := by
          refine constant_of_preserves_morphisms (fun k : J ↦ ε.inv.app k ≫ Limits.colimit.ι D k)
            (fun k₁ k₂ f ↦ ?_) j₀ j
          have hnat := ε.inv.naturality f
          dsimp at hnat
          rw [Category.id_comp] at hnat
          rw [hnat, Category.assoc, Limits.colimit.w D f]
        rw [hconst, ← Category.assoc, ε.hom_inv_id_app, Category.id_comp]
      inv_hom_id := by
        rw [Category.assoc, Limits.colimit.ι_desc]
        exact ε.inv_hom_id_app j₀ }

/-- Limit of a functor naturally isomorphic to `(Functor.const J).obj X` over a connected index
category `J` is canonically isomorphic to `X`. -/
def limitIsoOfConnectedConst {J : Type*} [SmallCategory J] [IsConnected J]
    {C : Type*} [Category* C] (D : J ⥤ C) [Limits.HasLimit D] (X : C)
    (ε : D ≅ (Functor.const J).obj X) :
    Limits.limit D ≅ X := by
  let j₀ : J := Classical.arbitrary J
  let c : Limits.Cone D := { pt := X, π := ε.inv }
  refine
    { hom := Limits.limit.π D j₀ ≫ ε.hom.app j₀
      inv := Limits.limit.lift D c
      hom_inv_id := by
        refine Limits.limit.hom_ext fun j ↦ ?_
        rw [Category.id_comp, Category.assoc, Limits.limit.lift_π]
        change (Limits.limit.π D j₀ ≫ ε.hom.app j₀) ≫ ε.inv.app j = Limits.limit.π D j
        have hconst : Limits.limit.π D j₀ ≫ ε.hom.app j₀ =
            Limits.limit.π D j ≫ ε.hom.app j := by
          refine constant_of_preserves_morphisms (fun k : J ↦ Limits.limit.π D k ≫ ε.hom.app k)
            (fun k₁ k₂ f ↦ ?_) j₀ j
          have hnat := ε.hom.naturality f
          dsimp at hnat
          rw [Category.comp_id] at hnat
          rw [← Limits.limit.w D f, Category.assoc, hnat]
        rw [hconst, Category.assoc, ε.hom_inv_id_app, Category.comp_id]
      inv_hom_id := by
        rw [← Category.assoc, Limits.limit.lift_π]
        exact ε.inv_hom_id_app j₀ }

/-- Natural isomorphism identifying `phtGeodesicSubspaceFunctor` on `𝔻²` in degree `0` with the
constant functor at `ModuleCat.of 𝓀 𝓀`. -/
def phtGeodesicSubspaceDisk₀Iso (𝓀 : Type u) [Field 𝓀] (A : Set (SphereDir 2)) :
    phtGeodesicSubspaceFunctor 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2) 0 A ≅
      (Functor.const (GeodesicSpaceTime A)).obj (ModuleCat.of 𝓀 𝓀) :=
  NatIso.ofComponents
    (fun p ↦ convexSingularHomology₀Iso 𝓀
      (nonempty_heightSublevel_unitClosedBall_of_neg_one_le p.dir.1.toSphereDir
        (Real.neg_one_le_cos (p.param : ℝ)))
      (convex_heightSublevel (convex_unitClosedBall 2) (p.dir.1.toSphereDir : Euclid 2)
        (Real.cos (p.param : ℝ))))
    (fun {p q} f ↦ by
      dsimp only [Functor.const_obj_obj, Functor.const_obj_map]
      rw [Category.comp_id]
      exact convexSingularHomology₀Iso_naturality 𝓀 _ _ _ _ _)

/-- Natural isomorphism identifying `phtStrictGeodesicSubspaceFunctor` on `𝔻²` in degree `0` with
the constant functor at `ModuleCat.of 𝓀 𝓀`. -/
def phtStrictGeodesicSubspaceDisk₀Iso (𝓀 : Type u) [Field 𝓀] (A : Set (SphereDir 2)) :
    phtStrictGeodesicSubspaceFunctor 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2)
        0 A ≅
      (Functor.const (StrictSpaceTime ↥(geodesicSpherePreimage A) angularInterval)).obj
        (ModuleCat.of 𝓀 𝓀) :=
  NatIso.ofComponents
    (fun p ↦ convexSingularHomology₀Iso 𝓀
      (nonempty_heightSublevel_unitClosedBall_of_neg_one_le p.dir.1.toSphereDir
        (Real.neg_one_le_cos (p.param : ℝ)))
      (convex_heightSublevel (convex_unitClosedBall 2) (p.dir.1.toSphereDir : Euclid 2)
        (Real.cos (p.param : ℝ))))
    (fun {p q} f ↦ by
      dsimp only [Functor.const_obj_obj, Functor.const_obj_map]
      rw [Category.comp_id]
      exact convexSingularHomology₀Iso_naturality 𝓀 _ _ _ _ _)

/-- Past light-cone abbreviation at `(northDir, -π / 6)`. -/
abbrev pastLightConeDiskNegPiDivSix : Set (GeodesicSpaceTime sixthRootSample) :=
  pastLightConeSet (geodesicSpherePreimage sixthRootSample) angularInterval ⟨northDir⟩
    angNegPiDivSix

/-- The four generators `(v_1, -2π/3)`, `(v_2, -2π/3)`, `(v_1, -π/3)`, `(v_2, -π/3)` in
`pastLightConeDiskNegPiDivSix`. -/
def fourObjPt₁Low : ↥pastLightConeDiskNegPiDivSix :=
  ⟨⟨sixthRootGeodesicSample 1, angNegTwoPiDivThree⟩, by
    simp only [mem_pastLightConeSet_iff, angNegTwoPiDivThree_coe, angNegPiDivSix_coe,
      dist_geodesicSphere, sixthRootGeodesicSample_coe_toSphereDir,
      geodesicSphereDist_sixthRootDir_one_northDir]
    linarith [Real.pi_pos]⟩

/-- Second lower cofinal object `(v_2, -2π/3)` in the past light cone at `(northDir, -π / 6)`. -/
def fourObjPt₂Low : ↥pastLightConeDiskNegPiDivSix :=
  ⟨⟨sixthRootGeodesicSample 2, angNegTwoPiDivThree⟩, by
    simp only [mem_pastLightConeSet_iff, angNegTwoPiDivThree_coe, angNegPiDivSix_coe,
      dist_geodesicSphere, sixthRootGeodesicSample_coe_toSphereDir,
      geodesicSphereDist_sixthRootDir_two_northDir]
    linarith [Real.pi_pos]⟩

/-- First upper cofinal object `(v_1, -π/3)` in the past light cone at `(northDir, -π / 6)`. -/
def fourObjPt₁High : ↥pastLightConeDiskNegPiDivSix :=
  ⟨⟨sixthRootGeodesicSample 1, angNegPiDivThree⟩, by
    simp only [mem_pastLightConeSet_iff, angNegPiDivThree_coe, angNegPiDivSix_coe,
      dist_geodesicSphere, sixthRootGeodesicSample_coe_toSphereDir,
      geodesicSphereDist_sixthRootDir_one_northDir]
    linarith [Real.pi_pos]⟩

/-- Second upper cofinal object `(v_2, -π/3)` in the past light cone at `(northDir, -π / 6)`. -/
def fourObjPt₂High : ↥pastLightConeDiskNegPiDivSix :=
  ⟨⟨sixthRootGeodesicSample 2, angNegPiDivThree⟩, by
    simp only [mem_pastLightConeSet_iff, angNegPiDivThree_coe, angNegPiDivSix_coe,
      dist_geodesicSphere, sixthRootGeodesicSample_coe_toSphereDir,
      geodesicSphereDist_sixthRootDir_two_northDir]
    linarith [Real.pi_pos]⟩

/-- The four-object cofinal subset `{(v_1, -2π/3), (v_2, -2π/3), (v_1, -π/3), (v_2, -π/3)}` in the
past light cone at `(northDir, -π / 6)`. -/
def fourObjCofinalSet : Set ↥pastLightConeDiskNegPiDivSix :=
  {fourObjPt₁Low, fourObjPt₂Low, fourObjPt₁High, fourObjPt₂High}

/-- Full subcategory inclusion functor of `fourObjCofinalSet` into the past light cone at
`(northDir, -π / 6)`. -/
def fourObjCofinalIncl : ↥fourObjCofinalSet ⥤ ↥pastLightConeDiskNegPiDivSix where
  obj x := x.1
  map h := homOfLE (Subtype.coe_le_coe.mpr h.le)

lemma fourObj_le_iff {p q : ↥pastLightConeDiskNegPiDivSix}
    (hq : (q.1.param : ℝ) < 0) :
    p ≤ q ↔ (p.1.param : ℝ) + geodesicSphereDist p.1.dir.1.toSphereDir q.1.dir.1.toSphereDir ≤
      (q.1.param : ℝ) := by
  change p.1 ≤ q.1 ↔ _
  rw [CappedSpaceTime.le_iff_of_isCappedInterval isCappedInterval_angularInterval,
    sSup_angularInterval]
  simp only [Subtype.dist_eq, dist_geodesicSphere]
  exact ⟨fun h ↦ h.resolve_right hq.ne, Or.inl⟩

lemma fourObj_internal_rels :
    fourObjPt₁Low ≤ fourObjPt₁High ∧
    fourObjPt₁Low ≤ fourObjPt₂High ∧
    fourObjPt₂Low ≤ fourObjPt₁High ∧
    fourObjPt₂Low ≤ fourObjPt₂High := by
  have hpi := Real.pi_pos
  have h1 : (fourObjPt₁High.1.param : ℝ) < 0 := by change -Real.pi / 3 < 0; linarith
  have h2 : (fourObjPt₂High.1.param : ℝ) < 0 := by change -Real.pi / 3 < 0; linarith
  refine ⟨(fourObj_le_iff h1).mpr ?_, (fourObj_le_iff h2).mpr ?_,
    (fourObj_le_iff h1).mpr ?_, (fourObj_le_iff h2).mpr ?_⟩
  · change -2 * Real.pi / 3 + geodesicSphereDist (sixthRootDir 1) (sixthRootDir 1) ≤ -Real.pi / 3
    rw [geodesicSphereDist_self]; linarith
  · change -2 * Real.pi / 3 + geodesicSphereDist (sixthRootDir 1) (sixthRootDir 2) ≤ -Real.pi / 3
    rw [geodesicSphereDist_sixthRootDir_one_two]; linarith
  · change -2 * Real.pi / 3 + geodesicSphereDist (sixthRootDir 2) (sixthRootDir 1) ≤ -Real.pi / 3
    rw [geodesicSphereDist_comm, geodesicSphereDist_sixthRootDir_one_two]; linarith
  · change -2 * Real.pi / 3 + geodesicSphereDist (sixthRootDir 2) (sixthRootDir 2) ≤ -Real.pi / 3
    rw [geodesicSphereDist_self]; linarith

/-- Case split helper for `k : Fin 6`. -/
lemma fin6_eq_cases (k : Fin 6) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

/-- Either `b ≤ fourObjPt₁High` or `b ≤ fourObjPt₂High` for every `b` in the past light cone at
`(northDir, -π / 6)`. -/
lemma fourObj_either_high (b : ↥pastLightConeDiskNegPiDivSix) :
    b ≤ fourObjPt₁High ∨ b ≤ fourObjPt₂High := by
  have hpi := Real.pi_pos
  obtain ⟨k, hk⟩ := b.1.dir.2
  have hb_cone : (b.1.param : ℝ) + geodesicSphereDist (sixthRootDir k) northDir ≤
      -Real.pi / 6 := by
    have h := b.2
    simp only [pastLightConeDiskNegPiDivSix, mem_pastLightConeSet_iff, angNegPiDivSix_coe,
      dist_geodesicSphere, ← hk] at h
    exact h
  have hq1_neg : (fourObjPt₁High.1.param : ℝ) < 0 := by change -Real.pi / 3 < 0; linarith
  have hq2_neg : (fourObjPt₂High.1.param : ℝ) < 0 := by change -Real.pi / 3 < 0; linarith
  rcases fin6_eq_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · left; rw [fourObj_le_iff hq1_neg]
    change (b.1.param : ℝ) + geodesicSphereDist b.1.dir.1.toSphereDir (sixthRootDir 1) ≤
      -Real.pi / 3
    rw [← hk, geodesicSphereDist_sixthRootDir_zero_one]
    rw [geodesicSphereDist_sixthRootDir_zero_northDir] at hb_cone; linarith
  · left; rw [fourObj_le_iff hq1_neg]
    change (b.1.param : ℝ) + geodesicSphereDist b.1.dir.1.toSphereDir (sixthRootDir 1) ≤
      -Real.pi / 3
    rw [← hk, geodesicSphereDist_self]
    rw [geodesicSphereDist_sixthRootDir_one_northDir] at hb_cone; linarith
  · right; rw [fourObj_le_iff hq2_neg]
    change (b.1.param : ℝ) + geodesicSphereDist b.1.dir.1.toSphereDir (sixthRootDir 2) ≤
      -Real.pi / 3
    rw [← hk, geodesicSphereDist_self]
    rw [geodesicSphereDist_sixthRootDir_two_northDir] at hb_cone; linarith
  · right; rw [fourObj_le_iff hq2_neg]
    change (b.1.param : ℝ) + geodesicSphereDist b.1.dir.1.toSphereDir (sixthRootDir 2) ≤
      -Real.pi / 3
    rw [← hk, geodesicSphereDist_sixthRootDir_three_two]
    rw [geodesicSphereDist_sixthRootDir_three_northDir] at hb_cone; linarith
  · right; rw [fourObj_le_iff hq2_neg]
    change (b.1.param : ℝ) + geodesicSphereDist b.1.dir.1.toSphereDir (sixthRootDir 2) ≤
      -Real.pi / 3
    rw [← hk, geodesicSphereDist_sixthRootDir_four_two]
    rw [geodesicSphereDist_sixthRootDir_four_northDir] at hb_cone; linarith
  · left; rw [fourObj_le_iff hq1_neg]
    change (b.1.param : ℝ) + geodesicSphereDist b.1.dir.1.toSphereDir (sixthRootDir 1) ≤
      -Real.pi / 3
    rw [← hk, geodesicSphereDist_sixthRootDir_five_one]
    rw [geodesicSphereDist_sixthRootDir_five_northDir] at hb_cone; linarith

/-- Any `b` lying below both `fourObjPt₁High` and `fourObjPt₂High` must lie below `fourObjPt₁Low`
or `fourObjPt₂Low`. -/
lemma fourObj_bridge_low (b : ↥pastLightConeDiskNegPiDivSix)
    (h1 : b ≤ fourObjPt₁High) (h2 : b ≤ fourObjPt₂High) :
    b ≤ fourObjPt₁Low ∨ b ≤ fourObjPt₂Low := by
  have hpi := Real.pi_pos
  obtain ⟨k, hk⟩ := b.1.dir.2
  have hb_low : -Real.pi ≤ (b.1.param : ℝ) := b.1.param.2.1
  have hq1_neg : (fourObjPt₁High.1.param : ℝ) < 0 := by change -Real.pi / 3 < 0; linarith
  have hq2_neg : (fourObjPt₂High.1.param : ℝ) < 0 := by change -Real.pi / 3 < 0; linarith
  have ql1_neg : (fourObjPt₁Low.1.param : ℝ) < 0 := by change -2 * Real.pi / 3 < 0; linarith
  have ql2_neg : (fourObjPt₂Low.1.param : ℝ) < 0 := by change -2 * Real.pi / 3 < 0; linarith
  rw [fourObj_le_iff hq1_neg] at h1
  rw [fourObj_le_iff hq2_neg] at h2
  change (b.1.param : ℝ) + geodesicSphereDist b.1.dir.1.toSphereDir (sixthRootDir 1) ≤
    -Real.pi / 3 at h1
  change (b.1.param : ℝ) + geodesicSphereDist b.1.dir.1.toSphereDir (sixthRootDir 2) ≤
    -Real.pi / 3 at h2
  rw [← hk] at h1 h2
  rcases fin6_eq_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · left; rw [fourObj_le_iff ql1_neg]
    change (b.1.param : ℝ) + geodesicSphereDist b.1.dir.1.toSphereDir (sixthRootDir 1) ≤
      -2 * Real.pi / 3
    rw [← hk, geodesicSphereDist_sixthRootDir_zero_one]
    rw [geodesicSphereDist_sixthRootDir_zero_two] at h2; linarith
  · left; rw [fourObj_le_iff ql1_neg]
    change (b.1.param : ℝ) + geodesicSphereDist b.1.dir.1.toSphereDir (sixthRootDir 1) ≤
      -2 * Real.pi / 3
    rw [← hk, geodesicSphereDist_self]
    rw [geodesicSphereDist_sixthRootDir_one_two] at h2; linarith
  · right; rw [fourObj_le_iff ql2_neg]
    change (b.1.param : ℝ) + geodesicSphereDist b.1.dir.1.toSphereDir (sixthRootDir 2) ≤
      -2 * Real.pi / 3
    rw [← hk, geodesicSphereDist_self]
    rw [geodesicSphereDist_comm, geodesicSphereDist_sixthRootDir_one_two] at h1; linarith
  · right; rw [fourObj_le_iff ql2_neg]
    change (b.1.param : ℝ) + geodesicSphereDist b.1.dir.1.toSphereDir (sixthRootDir 2) ≤
      -2 * Real.pi / 3
    rw [← hk, geodesicSphereDist_sixthRootDir_three_two]
    rw [geodesicSphereDist_sixthRootDir_three_one] at h1; linarith
  · exfalso; rw [geodesicSphereDist_sixthRootDir_four_one] at h1; linarith
  · exfalso; rw [geodesicSphereDist_sixthRootDir_five_two] at h2; linarith

/-- Helper building a `StructuredArrow` in `fourObjCofinalIncl`. -/
def mkFourObjSA (b : ↥pastLightConeDiskNegPiDivSix)
    (x : ↥pastLightConeDiskNegPiDivSix) (hx : x ∈ fourObjCofinalSet) (hbx : b ≤ x) :
    StructuredArrow b fourObjCofinalIncl where
  left := ⟨⟨⟩⟩
  right := ⟨x, hx⟩
  hom := homOfLE hbx

private lemma structuredArrow_fourObj_eq (b : ↥pastLightConeDiskNegPiDivSix)
    (w : StructuredArrow b fourObjCofinalIncl) (x : ↥pastLightConeDiskNegPiDivSix)
    (hx : x ∈ fourObjCofinalSet) (hbx : b ≤ x) (hw : w.right.1 = x) :
    w = mkFourObjSA b x hx hbx := by
  rcases w with ⟨⟨⟩, ⟨y, hy⟩, f⟩
  dsimp at hw
  subst hw
  rfl

lemma isConnected_structuredArrow_fourObjCofinalIncl (b : ↥pastLightConeDiskNegPiDivSix) :
    IsConnected (StructuredArrow b fourObjCofinalIncl) := by
  have hm₁L : fourObjPt₁Low ∈ fourObjCofinalSet := Or.inl rfl
  have hm₂L : fourObjPt₂Low ∈ fourObjCofinalSet := Or.inr (Or.inl rfl)
  have hm₁H : fourObjPt₁High ∈ fourObjCofinalSet := Or.inr (Or.inr (Or.inl rfl))
  have hm₂H : fourObjPt₂High ∈ fourObjCofinalSet := Or.inr (Or.inr (Or.inr rfl))
  have : Nonempty (StructuredArrow b fourObjCofinalIncl) := by
    rcases fourObj_either_high b with h1 | h2
    · exact ⟨mkFourObjSA b fourObjPt₁High hm₁H h1⟩
    · exact ⟨mkFourObjSA b fourObjPt₂High hm₂H h2⟩
  refine IsConnected.of_constant_of_preserves_morphisms fun {α} F hF u v ↦ ?_
  obtain ⟨r₁₁, r₁₂, r₂₁, r₂₂⟩ := fourObj_internal_rels
  have mkHom : ∀ {u v : StructuredArrow b fourObjCofinalIncl},
      u.right.1 ≤ v.right.1 → (u ⟶ v) := fun {u v} h ↦
    { left := eqToHom (Subsingleton.elim u.left v.left)
      right := homOfLE h
      w := Subsingleton.elim _ _ }
  have to_high : ∀ w : StructuredArrow b fourObjCofinalIncl,
      (∃ h1 : b ≤ fourObjPt₁High, F w = F (mkFourObjSA b fourObjPt₁High hm₁H h1)) ∨
      (∃ h2 : b ≤ fourObjPt₂High, F w = F (mkFourObjSA b fourObjPt₂High hm₂H h2)) := fun w ↦ by
    rcases w.right.2 with hw | hw | hw | hw
    · have hbw : b ≤ fourObjPt₁Low := hw ▸ (w.hom.le : b ≤ w.right.1)
      have h1 : b ≤ fourObjPt₁High := hbw.trans r₁₁
      refine Or.inl ⟨h1, ?_⟩
      exact hF (mkHom (hw.le.trans r₁₁))
    · have hbw : b ≤ fourObjPt₂Low := hw ▸ (w.hom.le : b ≤ w.right.1)
      have h2 : b ≤ fourObjPt₂High := hbw.trans r₂₂
      refine Or.inr ⟨h2, ?_⟩
      exact hF (mkHom (hw.le.trans r₂₂))
    · have h1 : b ≤ fourObjPt₁High := hw ▸ (w.hom.le : b ≤ w.right.1)
      refine Or.inl ⟨h1, ?_⟩
      rw [structuredArrow_fourObj_eq b w fourObjPt₁High hm₁H h1 hw]
    · have h2 : b ≤ fourObjPt₂High := hw ▸ (w.hom.le : b ≤ w.right.1)
      refine Or.inr ⟨h2, ?_⟩
      rw [structuredArrow_fourObj_eq b w fourObjPt₂High hm₂H h2 hw]
  have high_eq : ∀ (h1 : b ≤ fourObjPt₁High) (h2 : b ≤ fourObjPt₂High),
      F (mkFourObjSA b fourObjPt₁High hm₁H h1) =
        F (mkFourObjSA b fourObjPt₂High hm₂H h2) := fun h1 h2 ↦ by
    rcases fourObj_bridge_low b h1 h2 with hL1 | hL2
    · exact (hF (mkHom r₁₁ : mkFourObjSA b fourObjPt₁Low hm₁L hL1 ⟶
          mkFourObjSA b fourObjPt₁High hm₁H h1)).symm.trans
        (hF (mkHom r₁₂ : mkFourObjSA b fourObjPt₁Low hm₁L hL1 ⟶
          mkFourObjSA b fourObjPt₂High hm₂H h2))
    · exact (hF (mkHom r₂₁ : mkFourObjSA b fourObjPt₂Low hm₂L hL2 ⟶
          mkFourObjSA b fourObjPt₁High hm₁H h1)).symm.trans
        (hF (mkHom r₂₂ : mkFourObjSA b fourObjPt₂Low hm₂L hL2 ⟶
          mkFourObjSA b fourObjPt₂High hm₂H h2))
  rcases to_high u with ⟨h1u, hu⟩ | ⟨h2u, hu⟩ <;> rcases to_high v with ⟨h1v, hv⟩ | ⟨h2v, hv⟩
  · exact hu.trans hv.symm
  · exact hu.trans ((high_eq h1u h2v).trans hv.symm)
  · exact hu.trans ((high_eq h1v h2u).symm.trans hv.symm)
  · exact hu.trans hv.symm

/-- The four-object inclusion functor `fourObjCofinalIncl` is cofinal (`IsCofinalFunctor`). -/
theorem isCofinalFunctor_fourObjCofinalIncl : IsCofinalFunctor fourObjCofinalIncl := by
  rw [isCofinalFunctor_iff]
  exact isConnected_structuredArrow_fourObjCofinalIncl

/-- The four-object cofinal subcategory `↥fourObjCofinalSet` is connected. -/
instance isConnected_fourObjCofinalSet : IsConnected ↥fourObjCofinalSet := by
  have hm₁L : fourObjPt₁Low ∈ fourObjCofinalSet := Or.inl rfl
  have hm₂L : fourObjPt₂Low ∈ fourObjCofinalSet := Or.inr (Or.inl rfl)
  have hm₁H : fourObjPt₁High ∈ fourObjCofinalSet := Or.inr (Or.inr (Or.inl rfl))
  have hm₂H : fourObjPt₂High ∈ fourObjCofinalSet := Or.inr (Or.inr (Or.inr rfl))
  have : Nonempty ↥fourObjCofinalSet := ⟨⟨fourObjPt₁Low, hm₁L⟩⟩
  obtain ⟨r₁₁, r₁₂, r₂₁, _⟩ := fourObj_internal_rels
  refine IsConnected.of_constant_of_preserves_morphisms fun {α} F hF u v ↦ ?_
  have eq1 : ∀ x : ↥fourObjCofinalSet, F x = F ⟨fourObjPt₁Low, hm₁L⟩ := fun x ↦ by
    rcases x.2 with hx | hx | hx | hx
    · exact congrArg F (Subtype.ext hx)
    · have hxh : x = ⟨fourObjPt₂Low, hm₂L⟩ := Subtype.ext hx
      rw [hxh]
      have m1 : (⟨fourObjPt₂Low, hm₂L⟩ : ↥fourObjCofinalSet) ⟶ ⟨fourObjPt₁High, hm₁H⟩ :=
        homOfLE (Subtype.coe_le_coe.mp r₂₁)
      have m2 : (⟨fourObjPt₁Low, hm₁L⟩ : ↥fourObjCofinalSet) ⟶ ⟨fourObjPt₁High, hm₁H⟩ :=
        homOfLE (Subtype.coe_le_coe.mp r₁₁)
      exact (hF m1).trans (hF m2).symm
    · have hxh : x = ⟨fourObjPt₁High, hm₁H⟩ := Subtype.ext hx
      rw [hxh]
      exact (hF (homOfLE (Subtype.coe_le_coe.mp r₁₁) :
        (⟨fourObjPt₁Low, hm₁L⟩ : ↥fourObjCofinalSet) ⟶ ⟨fourObjPt₁High, hm₁H⟩)).symm
    · have hxh : x = ⟨fourObjPt₂High, hm₂H⟩ := Subtype.ext hx
      rw [hxh]
      exact (hF (homOfLE (Subtype.coe_le_coe.mp r₁₂) :
        (⟨fourObjPt₁Low, hm₁L⟩ : ↥fourObjCofinalSet) ⟶ ⟨fourObjPt₂High, hm₂H⟩)).symm
  exact (eq1 u).trans (eq1 v).symm

/-- At `(northDir, -π / 6)`, the left Kan extension of `phtAngular` on `𝔻²` from `sixthRootSample`
evaluates to `ModuleCat.of 𝓀 𝓀`, computed via the cofinal subcategory `fourObjCofinalSet`. -/
def leftKanPHTAngularDiskNorthNegPiDivSixIso (𝓀 : Type u) [Field 𝓀] :
    (leftKanPHTAngular 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2) 0
      sixthRootSample northDir).obj angNegPiDivSix ≅ ModuleCat.of 𝓀 𝓀 := by
  have hβ : (angNegPiDivSix : ℝ) < sSup angularInterval := by
    rw [sSup_angularInterval, angNegPiDivSix_coe]; linarith [Real.pi_pos]
  let G := phtGeodesicSubspaceFunctor 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2)
    0 sixthRootSample
  let I := pastLightConeIncl (geodesicSpherePreimage sixthRootSample) angularInterval
    ⟨northDir⟩ angNegPiDivSix ⋙ G
  let iso1 := leftKanSliceExtIsoColimitPastLightCone isCappedInterval_angularInterval
    (geodesicSpherePreimage sixthRootSample) G ⟨northDir⟩ angNegPiDivSix hβ
  have : Functor.Final fourObjCofinalIncl :=
    (isCofinalFunctor_iff_final fourObjCofinalIncl).mp isCofinalFunctor_fourObjCofinalIncl
  let iso2 := (Functor.Final.colimitIso fourObjCofinalIncl I).symm
  let ε : fourObjCofinalIncl ⋙ I ≅
      (Functor.const ↥fourObjCofinalSet).obj (ModuleCat.of 𝓀 𝓀) :=
    Functor.isoWhiskerLeft
      (fourObjCofinalIncl ⋙ pastLightConeIncl (geodesicSpherePreimage sixthRootSample)
        angularInterval ⟨northDir⟩ angNegPiDivSix)
      (phtGeodesicSubspaceDisk₀Iso 𝓀 sixthRootSample)
  exact iso1 ≪≫ iso2 ≪≫ colimitIsoOfConnectedConst (fourObjCofinalIncl ⋙ I) (ModuleCat.of 𝓀 𝓀) ε

/-- At `(northDir, -π / 6)`, the left Kan extension agrees up to isomorphism with the true angular
PHT `(phtAngular 𝓀 (unitClosedBall 2) 0 northDir).obj angNegPiDivSix`. -/
def leftKanPHTAngularDiskNorthNegPiDivSixTrueIso (𝓀 : Type u) [Field 𝓀] :
    (leftKanPHTAngular 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2) 0
      sixthRootSample northDir).obj angNegPiDivSix ≅
    (phtAngular 𝓀 (unitClosedBall 2) 0 northDir).obj angNegPiDivSix :=
  leftKanPHTAngularDiskNorthNegPiDivSixIso 𝓀 ≪≫
    (convexSingularHomology₀Iso 𝓀
      (nonempty_heightSublevel_unitClosedBall_of_neg_one_le northDir
        (Real.neg_one_le_cos (angNegPiDivSix : ℝ)))
      (convex_heightSublevel (convex_unitClosedBall 2) (northDir : Euclid 2)
        (Real.cos (angNegPiDivSix : ℝ)))).symm

/-- Past light-cone abbreviation at `(northDir, -2π / 3)`. -/
abbrev pastLightConeDiskNegTwoPiDivThree : Set (GeodesicSpaceTime sixthRootSample) :=
  pastLightConeSet (geodesicSpherePreimage sixthRootSample) angularInterval ⟨northDir⟩
    angNegTwoPiDivThree

/-- First maximal point `(v_1, -5π/6)` in the disconnected past light cone at
`(northDir, -2π / 3)`. -/
def twoObjPt₁ : ↥pastLightConeDiskNegTwoPiDivThree :=
  ⟨⟨sixthRootGeodesicSample 1, angNegFivePiDivSix⟩, by
    simp only [mem_pastLightConeSet_iff, angNegFivePiDivSix_coe, angNegTwoPiDivThree_coe,
      dist_geodesicSphere, sixthRootGeodesicSample_coe_toSphereDir,
      geodesicSphereDist_sixthRootDir_one_northDir]
    linarith [Real.pi_pos]⟩

/-- Second maximal point `(v_2, -5π/6)` in the disconnected past light cone at
`(northDir, -2π / 3)`. -/
def twoObjPt₂ : ↥pastLightConeDiskNegTwoPiDivThree :=
  ⟨⟨sixthRootGeodesicSample 2, angNegFivePiDivSix⟩, by
    simp only [mem_pastLightConeSet_iff, angNegFivePiDivSix_coe, angNegTwoPiDivThree_coe,
      dist_geodesicSphere, sixthRootGeodesicSample_coe_toSphereDir,
      geodesicSphereDist_sixthRootDir_two_northDir]
    linarith [Real.pi_pos]⟩

/-- The two-object discrete cofinal subset `{(v_1, -5π/6), (v_2, -5π/6)}` in the past light cone at
`(northDir, -2π / 3)`. -/
def twoObjCofinalSet : Set ↥pastLightConeDiskNegTwoPiDivThree := {twoObjPt₁, twoObjPt₂}

/-- Full subcategory inclusion functor of `twoObjCofinalSet` into the past light cone at
`(northDir, -2π / 3)`. -/
def twoObjCofinalIncl : ↥twoObjCofinalSet ⥤ ↥pastLightConeDiskNegTwoPiDivThree where
  obj x := x.1
  map h := homOfLE (Subtype.coe_le_coe.mpr h.le)

lemma twoObj_le_iff {p q : ↥pastLightConeDiskNegTwoPiDivThree} (hq : (q.1.param : ℝ) < 0) :
    p ≤ q ↔ (p.1.param : ℝ) + geodesicSphereDist p.1.dir.1.toSphereDir q.1.dir.1.toSphereDir ≤
      (q.1.param : ℝ) := by
  change p.1 ≤ q.1 ↔ _
  rw [CappedSpaceTime.le_iff_of_isCappedInterval isCappedInterval_angularInterval,
    sSup_angularInterval]
  simp only [Subtype.dist_eq, dist_geodesicSphere]
  exact ⟨fun h ↦ h.resolve_right hq.ne, Or.inl⟩

private lemma structuredArrow_twoObj_eq (b : ↥pastLightConeDiskNegTwoPiDivThree)
    (w : StructuredArrow b twoObjCofinalIncl) (x : ↥pastLightConeDiskNegTwoPiDivThree)
    (hx : x ∈ twoObjCofinalSet) (hbx : b ≤ x) (hw : w.right.1 = x) :
    w = ({ left := ⟨⟨⟩⟩, right := ⟨x, hx⟩, hom := homOfLE hbx } :
      StructuredArrow b twoObjCofinalIncl) := by
  rcases w with ⟨⟨⟩, ⟨y, hy⟩, f⟩
  dsimp at hw
  subst hw
  rfl

lemma isConnected_structuredArrow_twoObjCofinalIncl (b : ↥pastLightConeDiskNegTwoPiDivThree) :
    IsConnected (StructuredArrow b twoObjCofinalIncl) := by
  have hpi := Real.pi_pos
  obtain ⟨k, hk⟩ := b.1.dir.2
  have hb_cone : (b.1.param : ℝ) + geodesicSphereDist (sixthRootDir k) northDir ≤
      -2 * Real.pi / 3 := by
    have h := b.2
    simp only [pastLightConeDiskNegTwoPiDivThree, mem_pastLightConeSet_iff,
      angNegTwoPiDivThree_coe, dist_geodesicSphere, ← hk] at h
    exact h
  have hb_low : -Real.pi ≤ (b.1.param : ℝ) := b.1.param.2.1
  have hneg1 : (twoObjPt₁.1.param : ℝ) < 0 := by change -5 * Real.pi / 6 < 0; linarith
  have hneg2 : (twoObjPt₂.1.param : ℝ) < 0 := by change -5 * Real.pi / 6 < 0; linarith
  rcases fin6_eq_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [geodesicSphereDist_sixthRootDir_zero_northDir] at hb_cone; linarith
  · have hb1 : b ≤ twoObjPt₁ := by
      rw [twoObj_le_iff hneg1]
      change (b.1.param : ℝ) + geodesicSphereDist b.1.dir.1.toSphereDir (sixthRootDir 1) ≤
        -5 * Real.pi / 6
      rw [← hk, geodesicSphereDist_self]
      rw [geodesicSphereDist_sixthRootDir_one_northDir] at hb_cone; linarith
    have hnb2 : ¬ b ≤ twoObjPt₂ := by
      rw [twoObj_le_iff hneg2]
      change ¬ ((b.1.param : ℝ) + geodesicSphereDist b.1.dir.1.toSphereDir (sixthRootDir 2) ≤
        -5 * Real.pi / 6)
      rw [← hk, geodesicSphereDist_sixthRootDir_one_two]; linarith
    let u₀ : StructuredArrow b twoObjCofinalIncl :=
      { left := ⟨⟨⟩⟩, right := ⟨twoObjPt₁, Or.inl rfl⟩, hom := homOfLE hb1 }
    have : Nonempty (StructuredArrow b twoObjCofinalIncl) := ⟨u₀⟩
    refine IsConnected.of_constant_of_preserves_morphisms fun {α} F _ u v ↦ ?_
    have eq_u₀ : ∀ w : StructuredArrow b twoObjCofinalIncl, w = u₀ := fun w ↦ by
      rcases w.right.2 with hw | hw
      · exact structuredArrow_twoObj_eq b w twoObjPt₁ (Or.inl rfl) hb1 hw
      · exact False.elim (hnb2 (hw ▸ (w.hom.le : b ≤ w.right.1)))
    rw [eq_u₀ u, eq_u₀ v]
  · have hb2 : b ≤ twoObjPt₂ := by
      rw [twoObj_le_iff hneg2]
      change (b.1.param : ℝ) + geodesicSphereDist b.1.dir.1.toSphereDir (sixthRootDir 2) ≤
        -5 * Real.pi / 6
      rw [← hk, geodesicSphereDist_self]
      rw [geodesicSphereDist_sixthRootDir_two_northDir] at hb_cone; linarith
    have hnb1 : ¬ b ≤ twoObjPt₁ := by
      rw [twoObj_le_iff hneg1]
      change ¬ ((b.1.param : ℝ) + geodesicSphereDist b.1.dir.1.toSphereDir (sixthRootDir 1) ≤
        -5 * Real.pi / 6)
      rw [← hk, geodesicSphereDist_comm, geodesicSphereDist_sixthRootDir_one_two]; linarith
    let u₀ : StructuredArrow b twoObjCofinalIncl :=
      { left := ⟨⟨⟩⟩, right := ⟨twoObjPt₂, Or.inr rfl⟩, hom := homOfLE hb2 }
    have : Nonempty (StructuredArrow b twoObjCofinalIncl) := ⟨u₀⟩
    refine IsConnected.of_constant_of_preserves_morphisms fun {α} F _ u v ↦ ?_
    have eq_u₀ : ∀ w : StructuredArrow b twoObjCofinalIncl, w = u₀ := fun w ↦ by
      rcases w.right.2 with hw | hw
      · exact False.elim (hnb1 (hw ▸ (w.hom.le : b ≤ w.right.1)))
      · exact structuredArrow_twoObj_eq b w twoObjPt₂ (Or.inr rfl) hb2 hw
    rw [eq_u₀ u, eq_u₀ v]
  · rw [geodesicSphereDist_sixthRootDir_three_northDir] at hb_cone; linarith
  · rw [geodesicSphereDist_sixthRootDir_four_northDir] at hb_cone; linarith
  · rw [geodesicSphereDist_sixthRootDir_five_northDir] at hb_cone; linarith

/-- The two-object discrete inclusion functor `twoObjCofinalIncl` is cofinal (`IsCofinalFunctor`).
-/
theorem isCofinalFunctor_twoObjCofinalIncl : IsCofinalFunctor twoObjCofinalIncl := by
  rw [isCofinalFunctor_iff]
  exact isConnected_structuredArrow_twoObjCofinalIncl

/-- At `(northDir, -2π / 3)`, the disconnected past light cone causes `leftKanPHTAngular` on `𝔻²` to
evaluate to the spurious rank-`2` direct sum `ModuleCat.of 𝓀 𝓀 ⊞ ModuleCat.of 𝓀 𝓀`. -/
def leftKanPHTAngularDiskNorthNegTwoPiDivThreeIso (𝓀 : Type u) [Field 𝓀] :
    (leftKanPHTAngular 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2) 0
      sixthRootSample northDir).obj angNegTwoPiDivThree ≅
    ModuleCat.of 𝓀 𝓀 ⊞ ModuleCat.of 𝓀 𝓀 := by
  have hpi := Real.pi_pos
  have hab : (-Real.pi : ℝ) ≤ 0 := by linarith
  have hβ : (angNegTwoPiDivThree : ℝ) < 0 := by rw [angNegTwoPiDivThree_coe]; linarith
  let v₁ := sixthRootGeodesicSample 1
  let v₂ := sixthRootGeodesicSample 2
  have hv_ne : v₁ ≠ v₂ := fun h ↦
    sixthRootDir_one_ne_two (congrArg (fun z ↦ z.1.toSphereDir) h)
  have hv₁ : dist v₁.1 ⟨northDir⟩ ≤ (angNegTwoPiDivThree : ℝ) - (-Real.pi) := by
    rw [dist_geodesicSphere, sixthRootGeodesicSample_coe_toSphereDir,
      geodesicSphereDist_sixthRootDir_one_northDir, angNegTwoPiDivThree_coe]; linarith
  have hv₂ : dist v₂.1 ⟨northDir⟩ ≤ (angNegTwoPiDivThree : ℝ) - (-Real.pi) := by
    rw [dist_geodesicSphere, sixthRootGeodesicSample_coe_toSphereDir,
      geodesicSphereDist_sixthRootDir_two_northDir, angNegTwoPiDivThree_coe]; linarith
  have honly : ∀ v : ↥(geodesicSpherePreimage sixthRootSample),
      dist v.1 ⟨northDir⟩ ≤ (angNegTwoPiDivThree : ℝ) - (-Real.pi) → v = v₁ ∨ v = v₂ := by
    intro v hv
    obtain ⟨k, hk⟩ := v.2
    rw [dist_geodesicSphere, ← hk, angNegTwoPiDivThree_coe] at hv
    rcases fin6_eq_cases k with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [geodesicSphereDist_sixthRootDir_zero_northDir] at hv; linarith
    · left; exact Subtype.ext (GeodesicSphere.ext hk.symm)
    · right; exact Subtype.ext (GeodesicSphere.ext hk.symm)
    · rw [geodesicSphereDist_sixthRootDir_three_northDir] at hv; linarith
    · rw [geodesicSphereDist_sixthRootDir_four_northDir] at hv; linarith
    · rw [geodesicSphereDist_sixthRootDir_five_northDir] at hv; linarith
  have hgap₁ : (angNegTwoPiDivThree : ℝ) - (-Real.pi) <
      dist v₁.1 v₂.1 + dist v₂.1 ⟨northDir⟩ := by
    rw [dist_geodesicSphere, dist_geodesicSphere, sixthRootGeodesicSample_coe_toSphereDir,
      sixthRootGeodesicSample_coe_toSphereDir, geodesicSphereDist_sixthRootDir_one_two,
      geodesicSphereDist_sixthRootDir_two_northDir, angNegTwoPiDivThree_coe]; linarith
  have hgap₂ : (angNegTwoPiDivThree : ℝ) - (-Real.pi) <
      dist v₁.1 v₂.1 + dist v₁.1 ⟨northDir⟩ := by
    rw [dist_geodesicSphere, dist_geodesicSphere, sixthRootGeodesicSample_coe_toSphereDir,
      sixthRootGeodesicSample_coe_toSphereDir, geodesicSphereDist_sixthRootDir_one_two,
      geodesicSphereDist_sixthRootDir_one_northDir, angNegTwoPiDivThree_coe]; linarith
  let G := phtGeodesicSubspaceFunctor 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2)
    0 sixthRootSample
  let isoSplit := leftKanSliceExt_iso_biprod_of_two_dir_gap hab
    (geodesicSpherePreimage sixthRootSample) G ⟨northDir⟩ angNegTwoPiDivThree
    hβ hv_ne hv₁ hv₂ honly hgap₁ hgap₂
  exact isoSplit ≪≫ Limits.biprod.mapIso
    ((phtGeodesicSubspaceDisk₀Iso 𝓀 sixthRootSample).app _)
    ((phtGeodesicSubspaceDisk₀Iso 𝓀 sixthRootSample).app _)

/-- Vector-space dimension of `(leftKanPHTAngular ... northDir).obj (-2π / 3)` on `𝔻²` equals `2`.
-/
theorem finrank_leftKanPHTAngular_disk_north_neg_two_pi_div_three (𝓀 : Type u) [Field 𝓀] :
    Module.finrank 𝓀 ((leftKanPHTAngular 𝓀
      (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2) 0
      sixthRootSample northDir).obj angNegTwoPiDivThree) = 2 := by
  let e := (leftKanPHTAngularDiskNorthNegTwoPiDivThreeIso 𝓀 ≪≫
    ModuleCat.biprodIsoProd (ModuleCat.of 𝓀 𝓀) (ModuleCat.of 𝓀 𝓀)).toLinearEquiv
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- Vector-space dimension of `(phtAngular 𝓀 (unitClosedBall 2) 0 northDir).obj (-2π / 3)`
equals `1`. -/
theorem finrank_phtAngular_disk_north_neg_two_pi_div_three (𝓀 : Type u) [Field 𝓀] :
    Module.finrank 𝓀
      ((phtAngular 𝓀 (unitClosedBall 2) 0 northDir).obj angNegTwoPiDivThree) = 1 := by
  let e := (convexSingularHomology₀Iso 𝓀
    (nonempty_heightSublevel_unitClosedBall_of_neg_one_le northDir
      (Real.neg_one_le_cos (angNegTwoPiDivThree : ℝ)))
    (convex_heightSublevel (convex_unitClosedBall 2) (northDir : Euclid 2)
      (Real.cos (angNegTwoPiDivThree : ℝ)))).toLinearEquiv
  change Module.finrank 𝓀
    ((singularHomologyVect 𝓀 0).obj
      (TopCat.of ↥(heightSublevel (unitClosedBall 2) (northDir : Euclid 2)
        (Real.cos (angNegTwoPiDivThree : ℝ))))) = 1
  rw [e.finrank_eq]
  exact Module.finrank_self 𝓀

/-- Disagreement in rank (`2 ≠ 1`) between the left Kan extension and the true angular PHT of `𝔻²`
at `(northDir, -2π / 3)`. -/
theorem finrank_leftKanPHTAngular_ne_phtAngular_neg_two_pi_div_three (𝓀 : Type u) [Field 𝓀] :
    Module.finrank 𝓀 ((leftKanPHTAngular 𝓀
      (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2) 0
      sixthRootSample northDir).obj angNegTwoPiDivThree) ≠
    Module.finrank 𝓀 ((phtAngular 𝓀 (unitClosedBall 2) 0 northDir).obj angNegTwoPiDivThree) := by
  rw [finrank_leftKanPHTAngular_disk_north_neg_two_pi_div_three,
    finrank_phtAngular_disk_north_neg_two_pi_div_three]
  decide

end

end Papers.arxiv_2507_22816
