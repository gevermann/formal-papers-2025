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

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2507_22816.DirectionErrorBounds

import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero

/-!
# Global Hausdorff Bounds, Reparameterized Angular Stability, and Tightness Benchmarks

This module formalizes under standard Lean axioms the global `2 * d_H(A, 𝕊^{d-1})` Hausdorff
stability bounds (for `𝕀`, `Θ`, and unbounded `ℝ`), the repaired acute (`2 sin(d_g(v, w))`) and
unconditional clamped (`2 sin(min(d_g(v, w), π/2))`) angular-to-Euclidean coordinate stability
theorems with explicit obtuse and antipodal counterexamples, and the `2 * d_g = π` singleton
tightness benchmark, following Sections 4.1–4.3 and Appendix B.2 of Shreya Arya and Justin Curry,
*Kan Approximations of the Persistent Homology Transform* (`arXiv:2507.22816`).

## Main declarations

- `Papers.arxiv_2507_22816.IsDirNet`, `hausdorffEDist_univ_le_of_isDirNet`,
  `hausdorffDist_univ_le_of_isDirNet`: directional `ε_A`-nets and Hausdorff bounds.
- `Papers.arxiv_2507_22816.phtUnitHeight_kan_le_two_mul_hausdorffEDist`,
  `phtUnitHeight_kan_le_two_mul_hausdorffDist`, `phtAngular_kan_le_two_mul_hausdorffEDist`,
  `phtAngular_kan_le_two_mul_hausdorffDist`, `phtUnitHeight_kan_le_of_isDirNet`,
  `phtAngular_kan_le_of_isDirNet`: global Hausdorff and `ε`-net Kan stability on `𝕀` and `Θ`.
- `Papers.arxiv_2507_22816.realSpaceTimeSublevelFunctor`, `phtRealSpaceTimeFunctor`,
  `leftKanPHTReal`, `unboundedLeftKanSliceExt_interleaving`,
  `phtRealDist_leftKan_le_two_mul_hausdorffEDist`: unbounded `X = ℝ` Hausdorff stability.
- `Papers.arxiv_2507_22816.phtAngular_reparam_leftKan_interleaving`,
  `phtAngular_reparamClamped_leftKan_interleaving`, `cappedInterleavingDist_reparamAngular_kan_le`,
  `cappedInterleavingDist_reparamClamped_kan_le`,
  `two_mul_sin_geodesicSphereDist_le_two_mul_euclidSphereDist`: acute and clamped coordinate
  reparameterization bounds and constant comparisons.
- `Papers.arxiv_2507_22816.westSphereDir`, `southSphereDir`, `northWestSphereDir`,
  `eastSingleton`, `northSingleton`, `southEastSingleton`, `eastDirSample`,
  `cappedInterleavingDist_northSingleton_southDir_eq_pi`,
  `isEmpty_reparamAngular_interleaving_eastSingleton_westDir`,
  `isEmpty_reparamAngular_interleaving_southEastSingleton_northWestDir`:
  sharpness and counterexamples.

## Source correspondence

- Section 4.1, Example 4.5 (tight bound, lines 841–843):
  `northSingleton`, `eastDirSample`, `southSphereDir`,
  `cappedInterleavingDist_northSingleton_southDir_eq_pi`.
- Section 4.2, Theorem 4.6 (`\label{thm:stability_kan_ext}`, lines 845–887): `IsDirNet`,
  `phtUnitHeight_kan_le_two_mul_hausdorffEDist`, `phtAngular_kan_le_two_mul_hausdorffEDist`,
  `phtUnitHeight_kan_le_of_isDirNet`, `phtAngular_kan_le_of_isDirNet`,
  `phtRealDist_leftKan_le_two_mul_hausdorffEDist`.
- Section 4.3, Lemma 4.10 & Remark 4.11, and Appendix B.2
  (`\label{lem:reparam_angular_stability}`, lines 889–916 & 1123–1133):
  `phtAngular_reparam_leftKan_interleaving`, `phtAngular_reparamClamped_leftKan_interleaving`,
  `two_mul_sin_geodesicSphereDist_le_two_mul_euclidSphereDist`,
  `isEmpty_reparamAngular_interleaving_eastSingleton_westDir`,
  `isEmpty_reparamAngular_interleaving_southEastSingleton_northWestDir`.

## Formalization Notes

- Section 4.3, Lemma 4.10 (`\label{lem:reparam_angular_stability}`, `arXiv:2507.22816`) and
  Appendix B.2: applying
  `δ = 2 sin(ε_g / 2)` from Lemma B.2 to `ε_g = 2 d_g(v, w)` requires
  `d_g(v, w) ≤ π / 2`. For `A = {(1, 0)}`, `eastSingleton` at `w = (-1, 0)` (`d_g = π`,
  `2 sin d_g = 0`) and `southEastSingleton` at `w = (-√2/2, √2/2)` (`d_g = 3π/4`,
  `2 sin d_g = √2`) both have exact capped `𝕀`-interleaving distance `2`. We prove
  `2 sin(d_g(v, w))` for `d_g(v, w) ≤ π / 2` and `2 sin(min(d_g(v, w), π / 2))` unconditionally.
-/

public section

open CategoryTheory
open scoped NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2507_22816

noncomputable section

universe u

/-! ### Global Hausdorff Distance Bounds, Direction Nets, and Unbounded `ℝ` Stability -/

/-- A subset `A ⊆ Y` is an `ε_A`-net if `0 ≤ ε_A` and every `w : Y` lies within distance `ε_A` of
some `v ∈ A`. -/
def IsDirNet {Y : Type*} [PseudoMetricSpace Y] (A : Set Y) (ε_A : ℝ) : Prop :=
  0 ≤ ε_A ∧ ∀ w : Y, ∃ v ∈ A, dist v w ≤ ε_A

lemma isDirNet_def {Y : Type*} [PseudoMetricSpace Y] (A : Set Y) (ε_A : ℝ) :
    IsDirNet A ε_A = (0 ≤ ε_A ∧ ∀ w : Y, ∃ v ∈ A, dist v w ≤ ε_A) := by rfl

@[simp, grind =] lemma isDirNet_iff {Y : Type*} [PseudoMetricSpace Y] {A : Set Y} {ε_A : ℝ} :
    IsDirNet A ε_A ↔ 0 ≤ ε_A ∧ ∀ w : Y, ∃ v ∈ A, dist v w ≤ ε_A := by rfl

lemma IsDirNet.nonempty {Y : Type*} [PseudoMetricSpace Y] [Nonempty Y] {A : Set Y} {ε_A : ℝ}
    (hA : IsDirNet A ε_A) : A.Nonempty := by
  obtain ⟨w⟩ := ‹Nonempty Y›; obtain ⟨v, hv, _⟩ := (isDirNet_iff.mp hA).2 w; exact ⟨v, hv⟩

/-- Every `ε_A`-net `A ⊆ Y` has extended Hausdorff distance at most `ofReal ε_A` from `Set.univ`. -/
theorem hausdorffEDist_univ_le_of_isDirNet {Y : Type*} [PseudoMetricSpace Y] {A : Set Y} {ε_A : ℝ}
    (hA : IsDirNet A ε_A) : Metric.hausdorffEDist A Set.univ ≤ ENNReal.ofReal ε_A := by
  refine Metric.hausdorffEDist_le_of_mem_edist (fun x _ ↦ ⟨x, Set.mem_univ x, by simp⟩) fun w _ ↦ ?_
  obtain ⟨v, hv, hdist⟩ := (isDirNet_iff.mp hA).2 w
  exact ⟨v, hv, by rw [edist_dist, dist_comm]; exact ENNReal.ofReal_le_ofReal hdist⟩

/-- Every `ε_A`-net `A ⊆ Y` has real Hausdorff distance at most `ε_A` from `Set.univ`. -/
theorem hausdorffDist_univ_le_of_isDirNet {Y : Type*} [PseudoMetricSpace Y] {A : Set Y} {ε_A : ℝ}
    (hA : IsDirNet A ε_A) : Metric.hausdorffDist A Set.univ ≤ ε_A :=
  ENNReal.toReal_le_of_le_ofReal (isDirNet_iff.mp hA).1 (hausdorffEDist_univ_le_of_isDirNet hA)

private lemma iSup_le_two_mul_hausdorffEDist_of_forall_mem {Y : Type*} [PseudoMetricSpace Y]
    {A : Set Y} {f : Y → ℝ≥0∞}
    (hf : ∀ (v : ↥A) (w : Y), f w ≤ ENNReal.ofReal (2 * dist v.1 w)) :
    (⨆ w : Y, f w) ≤ 2 * Metric.hausdorffEDist A Set.univ := by
  refine iSup_le fun w ↦ ?_
  have hinf : f w ≤ 2 * Metric.infEDist w A := by
    rcases eq_or_ne (Metric.infEDist w A) ⊤ with htop | hne
    · rw [htop, ENNReal.mul_top (by norm_num)]; exact le_top
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hhalf_ne : ((ε / 2 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (half_pos hε).ne'
      obtain ⟨v, hv, hed⟩ := Metric.infEDist_lt_iff.mp (ENNReal.lt_add_right hne hhalf_ne)
      have h2ε : (2 : ℝ≥0∞) * ((ε / 2 : ℝ≥0) : ℝ≥0∞) = (ε : ℝ≥0∞) := by
        norm_cast; exact mul_div_cancel₀ ε two_ne_zero
      calc f w ≤ ENNReal.ofReal (2 * dist v w) := hf ⟨v, hv⟩ w
        _ = 2 * edist w v := by
            rw [dist_comm, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, edist_dist]
        _ ≤ 2 * (Metric.infEDist w A + ((ε / 2 : ℝ≥0) : ℝ≥0∞)) := by gcongr
        _ = 2 * Metric.infEDist w A + (ε : ℝ≥0∞) := by rw [mul_add, h2ε]
  calc f w ≤ 2 * Metric.infEDist w A := hinf
    _ ≤ 2 * Metric.hausdorffEDist Set.univ A := by
        gcongr; exact Metric.infEDist_le_hausdorffEDist_of_mem (Set.mem_univ w)
    _ = 2 * Metric.hausdorffEDist A Set.univ := by rw [Metric.hausdorffEDist_comm]

/-- Finiteness of `Metric.hausdorffEDist A Set.univ` on `SphereDir d` (`d ≠ 0`, `A.Nonempty`). -/
theorem hausdorffEDist_sphereDir_univ_ne_top {d : ℕ} [NeZero d] {A : Set (SphereDir d)}
    (hA : A.Nonempty) : Metric.hausdorffEDist A (Set.univ : Set (SphereDir d)) ≠ ⊤ :=
  Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hA Set.univ_nonempty
    (isCompact_univ.isBounded.subset (Set.subset_univ A)) isCompact_univ.isBounded

/-- Finiteness of `Metric.hausdorffEDist` on `GeodesicSphere d` (`d ≠ 0`, `A.Nonempty`). -/
theorem hausdorffEDist_geodesicSphere_univ_ne_top {d : ℕ} [NeZero d] {A : Set (SphereDir d)}
    (hA : A.Nonempty) :
    Metric.hausdorffEDist (geodesicSpherePreimage A) (Set.univ : Set (GeodesicSphere d)) ≠ ⊤ := by
  obtain ⟨v, hv⟩ := hA
  exact Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨⟨v⟩, hv⟩ Set.univ_nonempty
    (isCompact_univ.isBounded.subset (Set.subset_univ _)) isCompact_univ.isBounded

private lemma two_mul_hausdorffEDist_eq_ofReal {α : Type*} [PseudoMetricSpace α] {s t : Set α}
    (hfin : Metric.hausdorffEDist s t ≠ ⊤) :
    2 * Metric.hausdorffEDist s t = ENNReal.ofReal (2 * Metric.hausdorffDist s t) := by
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, Metric.hausdorffDist,
    ENNReal.ofReal_toReal hfin]

section PHTGlobalBounds
variable (𝓀 : Type u) [Field 𝓀] {d : ℕ} {M : Set (Euclid d)} (hM : M ⊆ unitClosedBall d)
  (n : ℕ) (A : Set (SphereDir d))

/-- Global extended Hausdorff distance stability bound for `phtUnitHeight` on `𝕀 = [-1, 1]`. -/
theorem phtUnitHeight_kan_le_two_mul_hausdorffEDist :
    let dP := phtInterleavingDist isCappedInterval_unitHeightInterval (phtUnitHeight 𝓀 M n)
    let bnd := 2 * Metric.hausdorffEDist A Set.univ
    dP (leftKanPHTUnitHeight 𝓀 hM n A) ≤ bnd ∧ dP (centerKanPHTUnitHeight 𝓀 hM n A) ≤ bnd ∧
      dP (rightKanPHTUnitHeight 𝓀 hM n A) ≤ bnd := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [phtInterleavingDist_def]
  · exact iSup_le_two_mul_hausdorffEDist_of_forall_mem fun v w ↦
      (cappedInterleavingDist_phtUnitHeight_kan_le 𝓀 hM n A v.1 v.2 w).1
  · exact iSup_le_two_mul_hausdorffEDist_of_forall_mem fun v w ↦
      (cappedInterleavingDist_phtUnitHeight_kan_le 𝓀 hM n A v.1 v.2 w).2.1
  · exact iSup_le_two_mul_hausdorffEDist_of_forall_mem fun v w ↦
      (cappedInterleavingDist_phtUnitHeight_kan_le 𝓀 hM n A v.1 v.2 w).2.2

/-- Global real-valued Hausdorff distance stability bound for `phtUnitHeight` (`d ≠ 0`). -/
theorem phtUnitHeight_kan_le_two_mul_hausdorffDist [NeZero d] (hA : A.Nonempty) :
    let dP := phtInterleavingDist isCappedInterval_unitHeightInterval (phtUnitHeight 𝓀 M n)
    let bnd := ENNReal.ofReal (2 * Metric.hausdorffDist A Set.univ)
    dP (leftKanPHTUnitHeight 𝓀 hM n A) ≤ bnd ∧ dP (centerKanPHTUnitHeight 𝓀 hM n A) ≤ bnd ∧
      dP (rightKanPHTUnitHeight 𝓀 hM n A) ≤ bnd := by
  dsimp only; rw [← two_mul_hausdorffEDist_eq_ofReal (hausdorffEDist_sphereDir_univ_ne_top hA)]
  exact phtUnitHeight_kan_le_two_mul_hausdorffEDist 𝓀 hM n A

private lemma iSup_sphereDir_le_geodesic_hausdorffEDist (g : SphereDir d → ℝ≥0∞)
    (hg : ∀ v ∈ A, ∀ w : SphereDir d, g w ≤ ENNReal.ofReal (2 * geodesicSphereDist v w)) :
    (⨆ v : SphereDir d, g v) ≤ 2 * Metric.hausdorffEDist (geodesicSpherePreimage A) Set.univ :=
  (iSup_le fun v ↦ le_iSup (fun w : GeodesicSphere d ↦ g w.toSphereDir) ⟨v⟩).trans
    (iSup_le_two_mul_hausdorffEDist_of_forall_mem fun v w ↦ hg v.1.toSphereDir v.2 w.toSphereDir)

/-- Global extended Hausdorff distance stability bound for `phtAngular` on `Θ = [-π, 0]`. -/
theorem phtAngular_kan_le_two_mul_hausdorffEDist :
    let dP := phtInterleavingDist isCappedInterval_angularInterval (phtAngular 𝓀 M n)
    let bnd := 2 * Metric.hausdorffEDist (geodesicSpherePreimage A) Set.univ
    dP (leftKanPHTAngular 𝓀 hM n A) ≤ bnd ∧ dP (centerKanPHTAngular 𝓀 hM n A) ≤ bnd ∧
      dP (rightKanPHTAngular 𝓀 hM n A) ≤ bnd := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [phtInterleavingDist_def]
  · exact iSup_sphereDir_le_geodesic_hausdorffEDist A _ fun v hv w ↦
      (cappedInterleavingDist_phtAngular_kan_le 𝓀 hM n A v hv w).1
  · exact iSup_sphereDir_le_geodesic_hausdorffEDist A _ fun v hv w ↦
      (cappedInterleavingDist_phtAngular_kan_le 𝓀 hM n A v hv w).2.1
  · exact iSup_sphereDir_le_geodesic_hausdorffEDist A _ fun v hv w ↦
      (cappedInterleavingDist_phtAngular_kan_le 𝓀 hM n A v hv w).2.2

/-- Global real-valued Hausdorff distance stability bound for `phtAngular` (`d ≠ 0`). -/
theorem phtAngular_kan_le_two_mul_hausdorffDist [NeZero d] (hA : A.Nonempty) :
    let dP := phtInterleavingDist isCappedInterval_angularInterval (phtAngular 𝓀 M n)
    let bnd := ENNReal.ofReal (2 * Metric.hausdorffDist (geodesicSpherePreimage A) Set.univ)
    dP (leftKanPHTAngular 𝓀 hM n A) ≤ bnd ∧ dP (centerKanPHTAngular 𝓀 hM n A) ≤ bnd ∧
      dP (rightKanPHTAngular 𝓀 hM n A) ≤ bnd := by
  dsimp only; rw [← two_mul_hausdorffEDist_eq_ofReal (hausdorffEDist_geodesicSphere_univ_ne_top hA)]
  exact phtAngular_kan_le_two_mul_hausdorffEDist 𝓀 hM n A

/-- Euclidean `ε`-net corollary: all three Kan extensions of `phtUnitHeight` lie within `2 * ε`. -/
theorem phtUnitHeight_kan_le_of_isDirNet {ε : ℝ} (hnet : IsDirNet A ε) :
    let dP := phtInterleavingDist isCappedInterval_unitHeightInterval (phtUnitHeight 𝓀 M n)
    let bnd := ENNReal.ofReal (2 * ε)
    dP (leftKanPHTUnitHeight 𝓀 hM n A) ≤ bnd ∧ dP (centerKanPHTUnitHeight 𝓀 hM n A) ≤ bnd ∧
      dP (rightKanPHTUnitHeight 𝓀 hM n A) ≤ bnd := by
  have h2ε : 2 * Metric.hausdorffEDist A Set.univ ≤ ENNReal.ofReal (2 * ε) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    gcongr; exact hausdorffEDist_univ_le_of_isDirNet hnet
  obtain ⟨hL, hC, hR⟩ := phtUnitHeight_kan_le_two_mul_hausdorffEDist 𝓀 hM n A
  exact ⟨hL.trans h2ε, hC.trans h2ε, hR.trans h2ε⟩

/-- Geodesic `ε`-net corollary: all three Kan extensions of `phtAngular` lie within `2 * ε`. -/
theorem phtAngular_kan_le_of_isDirNet {ε : ℝ} (hnet : IsDirNet (geodesicSpherePreimage A) ε) :
    let dP := phtInterleavingDist isCappedInterval_angularInterval (phtAngular 𝓀 M n)
    let bnd := ENNReal.ofReal (2 * ε)
    dP (leftKanPHTAngular 𝓀 hM n A) ≤ bnd ∧ dP (centerKanPHTAngular 𝓀 hM n A) ≤ bnd ∧
      dP (rightKanPHTAngular 𝓀 hM n A) ≤ bnd := by
  have h2ε : 2 * Metric.hausdorffEDist (geodesicSpherePreimage A) Set.univ ≤
      ENNReal.ofReal (2 * ε) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    gcongr; exact hausdorffEDist_univ_le_of_isDirNet hnet
  obtain ⟨hL, hC, hR⟩ := phtAngular_kan_le_two_mul_hausdorffEDist 𝓀 hM n A
  exact ⟨hL.trans h2ε, hC.trans h2ε, hR.trans h2ε⟩
end PHTGlobalBounds

section UnboundedRealBounds
/-- Unbounded Euclidean space-time sublevel functor `UnboundedSpaceTime (SphereDir d) ⥤ TopCat.{0}`
for `M ⊆ unitClosedBall d`. -/
def realSpaceTimeSublevelFunctor {d : ℕ} {M : Set (Euclid d)} (hM : M ⊆ unitClosedBall d) :
    UnboundedSpaceTime (SphereDir d) ⥤ TopCat.{0} :=
  { obj := fun p ↦ TopCat.of ↥(heightSublevel M (p.pt : Euclid d) p.param)
    map := fun h ↦ TopCat.ofHom (ContinuousMap.inclusion
      (heightSublevel_subset_of_euclidSphereDist hM _ _ h.le))
    map_id := fun _ ↦ by ext x; rfl, map_comp := fun _ _ ↦ by ext x; rfl }

/-- Unbounded space-time PHT functor `UnboundedSpaceTime (SphereDir d) ⥤ ModuleCat.{u} 𝓀`. -/
def phtRealSpaceTimeFunctor (𝓀 : Type u) [Field 𝓀] {d : ℕ} {M : Set (Euclid d)}
    (hM : M ⊆ unitClosedBall d) (n : ℕ) : UnboundedSpaceTime (SphereDir d) ⥤ ModuleCat.{u} 𝓀 :=
  realSpaceTimeSublevelFunctor hM ⋙ singularHomologyVect 𝓀 n

@[simp] lemma unboundedSlice_phtRealSpaceTimeFunctor (𝓀 : Type u) [Field 𝓀] {d : ℕ}
    {M : Set (Euclid d)} (hM : M ⊆ unitClosedBall d) (n : ℕ) (v : SphereDir d) :
    unboundedSliceFunctor v ⋙ phtRealSpaceTimeFunctor 𝓀 hM n = phtReal 𝓀 M n v := by rfl

/-- Pointwise left Kan extension of `phtReal` from `A ⊆ SphereDir d`. -/
def leftKanPHTReal (𝓀 : Type u) [Field 𝓀] {d : ℕ} {M : Set (Euclid d)} (hM : M ⊆ unitClosedBall d)
    (n : ℕ) (A : Set (SphereDir d)) (w : SphereDir d) : PersistenceModule 𝓀 :=
  unboundedSliceFunctor w ⋙ (unboundedSpaceTimeIncl A).pointwiseLeftKanExtension
    (unboundedSpaceTimeIncl A ⋙ phtRealSpaceTimeFunctor 𝓀 hM n)

/-- Direction-wise `2 * dist v.1 w` interleaving on `ℝ` between the unbounded left Kan slice
extension and `unboundedSliceFunctor w ⋙ G_full`. -/
def unboundedLeftKanSliceExt_interleaving {Z : Type} [PseudoMetricSpace Z] (A : Set Z)
    {𝓀 : Type u} [Field 𝓀] (G_full : UnboundedSpaceTime Z ⥤ ModuleCat.{u} 𝓀) (v : ↥A) (w : Z) :
    let L := unboundedSpaceTimeIncl A
    CategoryTheory.Interleaving (unboundedSliceFunctor w ⋙ L.pointwiseLeftKanExtension (L ⋙ G_full))
      (unboundedSliceFunctor w ⋙ G_full) (mul_nonneg zero_le_two (dist_nonneg : 0 ≤ dist v.1 w)) :=
  by
  let L := unboundedSpaceTimeIncl A; let G := L ⋙ G_full; let S := unboundedSliceFunctor w
  let δ := dist v.1 w; let ε := 2 * δ; have hε : 0 ≤ ε := mul_nonneg zero_le_two dist_nonneg
  let c_of : ℝ → UnboundedSpaceTime ↥A := fun t ↦ ⟨v, t + δ⟩
  have h_src : ∀ t : ℝ, S.obj t ≤ L.obj (c_of t) := fun t ↦ by
    rw [unboundedSliceFunctor_obj, unboundedSpaceTimeIncl_obj, UnboundedSpaceTime.le_iff, dist_comm]
  have h_tgt : ∀ t : ℝ, L.obj (c_of t) ≤ S.obj (t + ε) := fun t ↦ by
    rw [unboundedSpaceTimeIncl_obj, unboundedSliceFunctor_obj, UnboundedSpaceTime.le_iff]
    dsimp [c_of, ε, δ]; linarith
  have hlaws := preorderLeftKanSlice_laws L S G_full (· + ε)
    (fun _ _ h ↦ add_le_add_left h ε) (fun _ ↦ le_add_of_nonneg_right hε) c_of h_src h_tgt
    (fun t₁ t₂ ↦ (le_total t₁ t₂).imp
      (fun h ↦ by rw [UnboundedSpaceTime.le_iff, dist_self]; dsimp [c_of]; linarith)
      (fun h ↦ by rw [UnboundedSpaceTime.le_iff, dist_self]; dsimp [c_of]; linarith))
    (fun t q φ ↦ by rw [UnboundedSpaceTime.le_iff, Subtype.dist_eq]; dsimp only [c_of]
                    have hφ : q.param + dist q.pt.1 w ≤ t := φ.le
                    linarith [dist_triangle q.pt.1 w v.1, dist_comm w v.1])
  exact
    { φ := fun t ↦ ((L.pointwiseLeftKanExtension G).descOfIsLeftKanExtension
        (L.pointwiseLeftKanExtensionUnit G) G_full (𝟙 G)).app (S.obj t) ≫
        (S ⋙ G_full).map (homOfLE (le_add_of_nonneg_right hε))
      ψ := fun t ↦ leftKanFactorMap L G_full (S.obj t) (S.obj (t + ε)) (c_of t) (h_src t) (h_tgt t)
      naturality_φ := hlaws.1, naturality_ψ := hlaws.2.1,
      φ_ψ := hlaws.2.2.1, ψ_φ := hlaws.2.2.2 }

/-- Unbounded `X = ℝ` global Hausdorff stability bound for `phtReal` and `leftKanPHTReal`. -/
theorem phtRealDist_leftKan_le_two_mul_hausdorffEDist (𝓀 : Type u) [Field 𝓀] {d : ℕ}
    {M : Set (Euclid d)} (hM : M ⊆ unitClosedBall d) (n : ℕ) (A : Set (SphereDir d)) :
    phtRealDist (phtReal 𝓀 M n) (leftKanPHTReal 𝓀 hM n A) ≤
      2 * Metric.hausdorffEDist A Set.univ := by
  rw [phtRealDist_def]; refine iSup_le_two_mul_hausdorffEDist_of_forall_mem fun v w ↦ ?_
  rw [realInterleavingDist_comm]; exact realInterleavingDist_le_of_interleaving
    (unboundedLeftKanSliceExt_interleaving A (phtRealSpaceTimeFunctor 𝓀 hM n) v w)

/-- Real-valued Hausdorff distance stability bound on `X = ℝ` (`d ≠ 0`, `A.Nonempty`). -/
theorem phtRealDist_leftKan_le_two_mul_hausdorffDist (𝓀 : Type u) [Field 𝓀] {d : ℕ} [NeZero d]
    {M : Set (Euclid d)} (hM : M ⊆ unitClosedBall d) (n : ℕ) {A : Set (SphereDir d)}
    (hA : A.Nonempty) : phtRealDist (phtReal 𝓀 M n) (leftKanPHTReal 𝓀 hM n A) ≤
      ENNReal.ofReal (2 * Metric.hausdorffDist A Set.univ) := by
  rw [← two_mul_hausdorffEDist_eq_ofReal (hausdorffEDist_sphereDir_univ_ne_top hA)]
  exact phtRealDist_leftKan_le_two_mul_hausdorffEDist 𝓀 hM n A
end UnboundedRealBounds

/-! ### Reparameterized Angular Stability, Constant Comparison, and Counterexamples -/

section ReparameterizedAngularStability
/-- Nonnegativity of `2 * sin(d_g(v, w))`. -/
lemma two_mul_sin_geodesicSphereDist_nonneg {d : ℕ} (v w : SphereDir d) :
    0 ≤ 2 * Real.sin (geodesicSphereDist v w) :=
  mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi
    (geodesicSphereDist_nonneg v w) (geodesicSphereDist_le_pi v w))

/-- Nonnegativity of `2 * sin(min(d_g(v, w), π / 2))`. -/
lemma two_mul_sin_min_geodesicSphereDist_nonneg {d : ℕ} (v w : SphereDir d) :
    0 ≤ 2 * Real.sin (min (geodesicSphereDist v w) (Real.pi / 2)) :=
  mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi
    (le_min (geodesicSphereDist_nonneg v w) (by positivity))
    ((min_le_right _ _).trans (by linarith [Real.pi_pos])))

private lemma two_mul_sin_half_two_mul_eq {x : ℝ} :
    2 * Real.sin ((2 * x) / 2) = 2 * Real.sin x := by rw [mul_div_cancel_left₀ x two_ne_zero]
private lemma min_two_mul_pi_div_two_eq {x : ℝ} :
    min (2 * x) Real.pi / 2 = min x (Real.pi / 2) := by
  rcases le_total x (Real.pi / 2) with hx | hx
  · rw [min_eq_left (by linarith), min_eq_left hx, mul_div_cancel_left₀ x two_ne_zero]
  · rw [min_eq_right (by linarith), min_eq_right hx]

variable (𝓀 : Type u) [Field 𝓀] {d : ℕ} {M : Set (Euclid d)} (hM : M ⊆ unitClosedBall d)
  (n : ℕ) (A : Set (SphereDir d))

/-- Repaired reparameterized angular stability (`d_g(v, w) ≤ π / 2`) for `leftKanPHTAngular`. -/
def phtAngular_reparam_leftKan_interleaving (v : SphereDir d) (hv : v ∈ A) (w : SphereDir d)
    (hw : geodesicSphereDist v w ≤ Real.pi / 2) :
    CappedInterleaving isCappedInterval_unitHeightInterval
      (negArccosFunctor ⋙ phtAngular 𝓀 M n w) (negArccosFunctor ⋙ leftKanPHTAngular 𝓀 hM n A w)
      (two_mul_sin_geodesicSphereDist_nonneg v w) :=
  ((phtAngular_leftKan_interleaving 𝓀 hM n A v hv w).reparamToUnitHeight
    (mul_nonneg zero_le_two (geodesicSphereDist_nonneg v w)) (by linarith)).mono
    two_mul_sin_half_two_mul_eq.le

/-- Repaired reparameterized angular stability (`d_g(v, w) ≤ π / 2`) for `centerKanPHTAngular`. -/
def phtAngular_reparam_centerKan_interleaving (v : SphereDir d) (hv : v ∈ A) (w : SphereDir d)
    (hw : geodesicSphereDist v w ≤ Real.pi / 2) :
    CappedInterleaving isCappedInterval_unitHeightInterval
      (negArccosFunctor ⋙ phtAngular 𝓀 M n w) (negArccosFunctor ⋙ centerKanPHTAngular 𝓀 hM n A w)
      (two_mul_sin_geodesicSphereDist_nonneg v w) :=
  ((phtAngular_centerKan_interleaving 𝓀 hM n A v hv w).reparamToUnitHeight
    (mul_nonneg zero_le_two (geodesicSphereDist_nonneg v w)) (by linarith)).mono
    two_mul_sin_half_two_mul_eq.le

/-- Repaired reparameterized angular stability (`d_g(v, w) ≤ π / 2`) for `rightKanPHTAngular`. -/
def phtAngular_reparam_rightKan_interleaving (v : SphereDir d) (hv : v ∈ A) (w : SphereDir d)
    (hw : geodesicSphereDist v w ≤ Real.pi / 2) :
    CappedInterleaving isCappedInterval_unitHeightInterval
      (negArccosFunctor ⋙ phtAngular 𝓀 M n w) (negArccosFunctor ⋙ rightKanPHTAngular 𝓀 hM n A w)
      (two_mul_sin_geodesicSphereDist_nonneg v w) :=
  ((phtAngular_rightKan_interleaving 𝓀 hM n A v hv w).reparamToUnitHeight
    (mul_nonneg zero_le_two (geodesicSphereDist_nonneg v w)) (by linarith)).mono
    two_mul_sin_half_two_mul_eq.le

/-- Repaired `2 * sin(d_g(v, w))` interleaving distance bounds on `𝕀` (`d_g(v, w) ≤ π / 2`). -/
theorem cappedInterleavingDist_reparamAngular_kan_le (v : SphereDir d) (hv : v ∈ A)
    (w : SphereDir d) (hw : geodesicSphereDist v w ≤ Real.pi / 2) :
    let U := negArccosFunctor ⋙ phtAngular 𝓀 M n w
    let bnd := ENNReal.ofReal (2 * Real.sin (geodesicSphereDist v w))
    cappedInterleavingDist isCappedInterval_unitHeightInterval U
        (negArccosFunctor ⋙ leftKanPHTAngular 𝓀 hM n A w) ≤ bnd ∧
    cappedInterleavingDist isCappedInterval_unitHeightInterval U
        (negArccosFunctor ⋙ centerKanPHTAngular 𝓀 hM n A w) ≤ bnd ∧
    cappedInterleavingDist isCappedInterval_unitHeightInterval U
        (negArccosFunctor ⋙ rightKanPHTAngular 𝓀 hM n A w) ≤ bnd ∧
    cappedInterleavingDist isCappedInterval_unitHeightInterval (phtUnitHeight 𝓀 M n w)
        (negArccosFunctor ⋙ leftKanPHTAngular 𝓀 hM n A w) ≤ bnd :=
  have hL := cappedInterleavingDist_le_of_interleaving
    (phtAngular_reparam_leftKan_interleaving 𝓀 hM n A v hv w hw)
  ⟨hL, cappedInterleavingDist_le_of_interleaving
      (phtAngular_reparam_centerKan_interleaving 𝓀 hM n A v hv w hw),
    cappedInterleavingDist_le_of_interleaving
      (phtAngular_reparam_rightKan_interleaving 𝓀 hM n A v hv w hw),
    by rwa [phtUnitHeight_eq_negArccosFunctor_comp 𝓀 M n w]⟩

/-- Unconditional clamped `2 * sin(min(d_g(v, w), π / 2))` interleaving for `leftKanPHTAngular`. -/
def phtAngular_reparamClamped_leftKan_interleaving (v : SphereDir d) (hv : v ∈ A)
    (w : SphereDir d) : CappedInterleaving isCappedInterval_unitHeightInterval
      (negArccosFunctor ⋙ phtAngular 𝓀 M n w) (negArccosFunctor ⋙ leftKanPHTAngular 𝓀 hM n A w)
      (two_mul_sin_min_geodesicSphereDist_nonneg v w) :=
  ((phtAngular_leftKan_interleaving 𝓀 hM n A v hv w).reparamToUnitHeightClamped
    (mul_nonneg zero_le_two (geodesicSphereDist_nonneg v w))).mono
    (by rw [min_two_mul_pi_div_two_eq])

/-- Unconditional clamped `2 * sin(min(d_g(v, w), π / 2))` interleaving for `centerKanPHTAngular`.
-/
def phtAngular_reparamClamped_centerKan_interleaving (v : SphereDir d) (hv : v ∈ A)
    (w : SphereDir d) : CappedInterleaving isCappedInterval_unitHeightInterval
      (negArccosFunctor ⋙ phtAngular 𝓀 M n w) (negArccosFunctor ⋙ centerKanPHTAngular 𝓀 hM n A w)
      (two_mul_sin_min_geodesicSphereDist_nonneg v w) :=
  ((phtAngular_centerKan_interleaving 𝓀 hM n A v hv w).reparamToUnitHeightClamped
    (mul_nonneg zero_le_two (geodesicSphereDist_nonneg v w))).mono
    (by rw [min_two_mul_pi_div_two_eq])

/-- Unconditional clamped `2 * sin(min(d_g(v, w), π / 2))` interleaving for `rightKanPHTAngular`.
-/
def phtAngular_reparamClamped_rightKan_interleaving (v : SphereDir d) (hv : v ∈ A)
    (w : SphereDir d) : CappedInterleaving isCappedInterval_unitHeightInterval
      (negArccosFunctor ⋙ phtAngular 𝓀 M n w) (negArccosFunctor ⋙ rightKanPHTAngular 𝓀 hM n A w)
      (two_mul_sin_min_geodesicSphereDist_nonneg v w) :=
  ((phtAngular_rightKan_interleaving 𝓀 hM n A v hv w).reparamToUnitHeightClamped
    (mul_nonneg zero_le_two (geodesicSphereDist_nonneg v w))).mono
    (by rw [min_two_mul_pi_div_two_eq])

/-- Unconditional clamped `2 * sin(min(d_g(v, w), π / 2))` interleaving distance bounds on `𝕀`. -/
theorem cappedInterleavingDist_reparamClamped_kan_le (v : SphereDir d) (hv : v ∈ A)
    (w : SphereDir d) :
    let U := negArccosFunctor ⋙ phtAngular 𝓀 M n w
    let bnd := ENNReal.ofReal (2 * Real.sin (min (geodesicSphereDist v w) (Real.pi / 2)))
    cappedInterleavingDist isCappedInterval_unitHeightInterval U
        (negArccosFunctor ⋙ leftKanPHTAngular 𝓀 hM n A w) ≤ bnd ∧
    cappedInterleavingDist isCappedInterval_unitHeightInterval U
        (negArccosFunctor ⋙ centerKanPHTAngular 𝓀 hM n A w) ≤ bnd ∧
    cappedInterleavingDist isCappedInterval_unitHeightInterval U
        (negArccosFunctor ⋙ rightKanPHTAngular 𝓀 hM n A w) ≤ bnd :=
  ⟨cappedInterleavingDist_le_of_interleaving
      (phtAngular_reparamClamped_leftKan_interleaving 𝓀 hM n A v hv w),
    cappedInterleavingDist_le_of_interleaving
      (phtAngular_reparamClamped_centerKan_interleaving 𝓀 hM n A v hv w),
    cappedInterleavingDist_le_of_interleaving
      (phtAngular_reparamClamped_rightKan_interleaving 𝓀 hM n A v hv w)⟩
end ReparameterizedAngularStability

/-- Stability-constant comparison: `2 * sin(d_g(v, w)) ≤ 2 * d_2(v, w)`, strict for `v ≠ w`, and
`2 < 2 * √2` when `⟪v, w⟫ = 0`. -/
theorem two_mul_sin_geodesicSphereDist_le_two_mul_euclidSphereDist {d : ℕ} (v w : SphereDir d) :
    2 * Real.sin (geodesicSphereDist v w) ≤ 2 * euclidSphereDist v w ∧
      (v ≠ w → 2 * Real.sin (geodesicSphereDist v w) < 2 * euclidSphereDist v w) ∧
      (@inner ℝ (Euclid d) _ (v : Euclid d) (w : Euclid d) = 0 →
        2 * Real.sin (geodesicSphereDist v w) = 2 ∧
          2 * euclidSphereDist v w = 2 * Real.sqrt 2) := by
  refine ⟨by linarith [sin_geodesicSphereDist_le_euclidSphereDist (v := v) (w := w)],
    fun hne ↦ ?_, fun horth ↦ ?_⟩
  · have hpos := (geodesicSphereDist_nonneg v w).lt_of_ne'
      (fun h0 ↦ hne (geodesicSphereDist_eq_zero_iff.mp h0))
    linarith [sin_geodesicSphereDist_lt_euclidSphereDist hpos]
  · exact ⟨by rw [sin_geodesicSphereDist_of_inner_eq_zero horth, mul_one],
      by rw [euclidSphereDist_of_inner_eq_zero horth]⟩

section SingletonHomologyCounterexamples
private lemma isZero_of_id_eq_zero {C : Type*} [Category* C] [Limits.HasZeroMorphisms C] {X : C}
    (h0 : (𝟙 X : X ⟶ X) = 0) : Limits.IsZero X :=
  ⟨fun _ ↦ ⟨⟨⟨0⟩, fun f ↦ by change f = 0; rw [← Category.id_comp f, h0, Limits.zero_comp]⟩⟩,
    fun _ ↦ ⟨⟨⟨0⟩, fun f ↦ by change f = 0; rw [← Category.comp_id f, h0, Limits.comp_zero]⟩⟩⟩

private lemma isZero_singularHomologyVect_zero_of_isEmpty (𝓀 : Type u) [Field 𝓀] (T : TopCat.{0})
    [IsEmpty T] : Limits.IsZero ((singularHomologyVect 𝓀 0).obj T) := by
  have : TotallyDisconnectedSpace T := ⟨fun _ _ _ _ _ _ _ ↦ Subsingleton.elim _ _⟩
  rw [singularHomologyVect_obj]
  let e := AlgebraicTopology.singularHomologyFunctorZeroOfTotallyDisconnectedSpace
    (ModuleCat.{u} 𝓀) (ModuleCat.of 𝓀 𝓀) T
  have h0_coprod : (𝟙 (∐ fun _ : T ↦ ModuleCat.of 𝓀 𝓀) : _ ⟶ _) = 0 :=
    Limits.Sigma.hom_ext _ _ fun x ↦ isEmptyElim x
  refine isZero_of_id_eq_zero ?_
  rw [← e.hom_inv_id, ← Category.id_comp e.inv, h0_coprod, Limits.zero_comp, Limits.comp_zero]

private lemma id_ne_zero_singularHomologyVect_zero_of_unique (𝓀 : Type u) [Field 𝓀] (T : TopCat.{0})
    [Unique T] : (𝟙 ((singularHomologyVect 𝓀 0).obj T) : _ ⟶ _) ≠ 0 := by
  have : TotallyDisconnectedSpace T := ⟨fun _ _ _ _ _ _ _ ↦ Subsingleton.elim _ _⟩
  rw [singularHomologyVect_obj]
  let e := AlgebraicTopology.singularHomologyFunctorZeroOfTotallyDisconnectedSpace
    (ModuleCat.{u} 𝓀) (ModuleCat.of 𝓀 𝓀) T
  intro hid; let descId := Limits.Sigma.desc (fun _ : T ↦ 𝟙 (ModuleCat.of 𝓀 𝓀))
  have hcoprod : (𝟙 (ModuleCat.of 𝓀 𝓀) : ModuleCat.of 𝓀 𝓀 ⟶ ModuleCat.of 𝓀 𝓀) = 0 := by
    calc (𝟙 (ModuleCat.of 𝓀 𝓀) : ModuleCat.of 𝓀 𝓀 ⟶ ModuleCat.of 𝓀 𝓀)
        = Limits.Sigma.ι (fun _ : T ↦ ModuleCat.of 𝓀 𝓀) default ≫ descId :=
          (Limits.Sigma.ι_comp_desc (fun _ : T ↦ 𝟙 (ModuleCat.of 𝓀 𝓀)) default).symm
      _ = Limits.Sigma.ι (fun _ : T ↦ ModuleCat.of 𝓀 𝓀) default ≫
            e.inv ≫ 𝟙 _ ≫ e.hom ≫ descId := by rw [Category.id_comp, e.inv_hom_id_assoc]
      _ = 0 := by rw [hid, Limits.zero_comp, Limits.comp_zero, Limits.comp_zero]
  exact one_ne_zero (by
    change ((𝟙 (ModuleCat.of 𝓀 𝓀) : _ ⟶ _).hom : 𝓀 →ₗ[𝓀] 𝓀) 1 =
      ((0 : ModuleCat.of 𝓀 𝓀 ⟶ ModuleCat.of 𝓀 𝓀).hom : 𝓀 →ₗ[𝓀] 𝓀) 1; rw [hcoprod])

private lemma singleton_sublevel_id_ne_zero_and_isIso (𝓀 : Type u) [Field 𝓀] {d : ℕ}
    (p v : Euclid d) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (hp : heightFun v p ≤ t₁) :
    (𝟙 ((singularHomologyVect 𝓀 0).obj
      (TopCat.of ↥(heightSublevel ({p} : Set (Euclid d)) v t₁))) : _ ⟶ _) ≠ 0 ∧
    IsIso ((singularHomologyVect 𝓀 0).map (TopCat.ofHom (ContinuousMap.inclusion
      (heightSublevel_mono (M := ({p} : Set (Euclid d))) (v := v) ht)))) := by
  let x₀ : ↥(heightSublevel ({p} : Set (Euclid d)) v t₁) :=
    ⟨p, mem_heightSublevel_iff.mpr ⟨Set.mem_singleton p, hp⟩⟩
  have : Unique (TopCat.of ↥(heightSublevel ({p} : Set (Euclid d)) v t₁)) :=
    ⟨⟨x₀⟩, fun ⟨_, hx⟩ ↦ Subtype.ext (mem_heightSublevel_iff.mp hx).1⟩
  have : Subsingleton ↥(heightSublevel ({p} : Set (Euclid d)) v t₂) :=
    ⟨fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ Subtype.ext <|
      ((mem_heightSublevel_iff.mp hx).1).trans ((mem_heightSublevel_iff.mp hy).1).symm⟩
  let inc := TopCat.ofHom (ContinuousMap.inclusion
    (heightSublevel_mono (M := ({p} : Set (Euclid d))) (v := v) ht))
  have : IsIso inc := ⟨⟨TopCat.ofHom ⟨fun _ ↦ x₀, continuous_const⟩,
    by apply ConcreteCategory.hom_ext; intro y; exact Subsingleton.elim _ _,
    by apply ConcreteCategory.hom_ext; intro y; exact Subsingleton.elim _ _⟩⟩
  exact ⟨id_ne_zero_singularHomologyVect_zero_of_unique 𝓀 _, inferInstance⟩

private lemma isEmpty_cappedInterleaving_of_zero_target {X : Set ℝ} {hX : IsCappedInterval X}
    {C : Type*} [Category* C] [Limits.HasZeroMorphisms C] {U V : ↥X ⥤ C} {δ : ℝ} {hδ : 0 ≤ δ}
    (x₀ : ↥X) (hne : (𝟙 (U.obj x₀) : U.obj x₀ ⟶ U.obj x₀) ≠ 0)
    (hiso : IsIso (U.map (homOfLE ((le_cappedShiftFunctor_obj hX hδ x₀).trans
      (le_cappedShiftFunctor_obj hX hδ ((cappedShiftFunctor hX δ hδ).obj x₀))))))
    (hzero : Limits.IsZero (V.obj ((cappedShiftFunctor hX δ hδ).obj x₀))) :
    IsEmpty (CappedInterleaving hX U V hδ) where
  false I := by
    have hcomp := I.φ_ψ x₀; rw [hzero.eq_of_tgt (I.φ x₀) 0, Limits.zero_comp] at hcomp
    let f := U.map (homOfLE ((le_cappedShiftFunctor_obj hX hδ x₀).trans
      (le_cappedShiftFunctor_obj hX hδ ((cappedShiftFunctor hX δ hδ).obj x₀))))
    have : IsIso f := hiso
    have h1 : f ≫ inv f = 0 ≫ inv f := congrArg (· ≫ inv f) hcomp.symm
    rw [IsIso.hom_inv_id, Limits.zero_comp] at h1; exact hne h1

/-- West unit direction `(-1, 0) ∈ 𝕊¹`. -/
def westSphereDir : SphereDir 2 := ⟨-(stdSphereDirX : Euclid 2), by simp [mem_unitSphere_iff]⟩

/-- Ambient vector representation of `westSphereDir` as `-(stdSphereDirX : Euclid 2)`. -/
lemma westSphereDir_coe : (westSphereDir : Euclid 2) = -(stdSphereDirX : Euclid 2) := by rfl

/-- South unit direction `(0, -1) ∈ 𝕊¹`. -/
def southSphereDir : SphereDir 2 := ⟨-(stdSphereDirY : Euclid 2), by simp [mem_unitSphere_iff]⟩

/-- Ambient vector representation of `southSphereDir` as `-(stdSphereDirY : Euclid 2)`. -/
lemma southSphereDir_coe : (southSphereDir : Euclid 2) = -(stdSphereDirY : Euclid 2) := by rfl

/-- North-west unit direction `(-√2 / 2, √2 / 2) ∈ 𝕊¹` at geodesic angle `3π / 4` from `(1, 0)`. -/
def northWestSphereDir : SphereDir 2 :=
  ⟨WithLp.toLp 2 ![-Real.sqrt 2 / 2, Real.sqrt 2 / 2], by
    rw [mem_unitSphere_iff, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    have hsq : (-Real.sqrt 2 / 2) ^ 2 + (Real.sqrt 2 / 2) ^ 2 = 1 := by
      nlinarith [Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)]
    rw [hsq, Real.sqrt_one]⟩

lemma northWestSphereDir_def :
    (northWestSphereDir : Euclid 2) = WithLp.toLp 2 ![-Real.sqrt 2 / 2, Real.sqrt 2 / 2] := by
  rfl
@[simp] lemma northWestSphereDir_apply_zero :
    WithLp.ofLp (northWestSphereDir : Euclid 2) 0 = -Real.sqrt 2 / 2 := by rfl
@[simp] lemma northWestSphereDir_apply_one :
    WithLp.ofLp (northWestSphereDir : Euclid 2) 1 = Real.sqrt 2 / 2 := by rfl

/-- Singleton shape `{(1, 0)} ⊆ ℝ²` at the east pole of `𝔻²`. -/
def eastSingleton : Set (Euclid 2) := {(stdSphereDirX : Euclid 2)}

/-- Singleton shape `{(0, 1)} ⊆ ℝ²` at the north pole of `𝔻²`. -/
def northSingleton : Set (Euclid 2) := {(stdSphereDirY : Euclid 2)}

/-- Singleton shape `{(√2 / 2, -√2 / 2)} ⊆ ℝ²` opposite to `northWestSphereDir` in `𝔻²`. -/
def southEastSingleton : Set (Euclid 2) := {-(northWestSphereDir : Euclid 2)}

/-- Singleton direction sample `{(1, 0)} ⊆ 𝕊¹`. -/
def eastDirSample : Set (SphereDir 2) := {stdSphereDirX}

/-- Constructibility of `eastSingleton`. -/
theorem isConstructible_eastSingleton (D : Real.OMinimalStructure) :
    IsConstructible D eastSingleton := isConstructible_singleton D _

/-- Containment `eastSingleton ⊆ unitClosedBall 2`. -/
theorem eastSingleton_subset_unitClosedBall : eastSingleton ⊆ unitClosedBall 2 :=
  Set.singleton_subset_iff.mpr (sphereDir_mem_unitClosedBall stdSphereDirX)

/-- Constructibility of `northSingleton`. -/
theorem isConstructible_northSingleton (D : Real.OMinimalStructure) :
    IsConstructible D northSingleton := isConstructible_singleton D _

/-- Containment `northSingleton ⊆ unitClosedBall 2`. -/
theorem northSingleton_subset_unitClosedBall : northSingleton ⊆ unitClosedBall 2 :=
  Set.singleton_subset_iff.mpr (sphereDir_mem_unitClosedBall stdSphereDirY)

/-- Constructibility of `southEastSingleton`. -/
theorem isConstructible_southEastSingleton (D : Real.OMinimalStructure) :
    IsConstructible D southEastSingleton := isConstructible_singleton D _

/-- Containment `southEastSingleton ⊆ unitClosedBall 2`. -/
theorem southEastSingleton_subset_unitClosedBall : southEastSingleton ⊆ unitClosedBall 2 :=
  Set.singleton_subset_iff.mpr
    (neg_mem_unitClosedBall (sphereDir_mem_unitClosedBall northWestSphereDir))

/-- Exact geodesic distance `π` and vanishing `2 sin π = 0` between east and west directions. -/
theorem geodesicSphereDist_east_west :
    geodesicSphereDist stdSphereDirX westSphereDir = Real.pi ∧
      2 * Real.sin (geodesicSphereDist stdSphereDirX westSphereDir) = 0 := by
  have hd : geodesicSphereDist stdSphereDirX westSphereDir = Real.pi :=
    geodesicSphereDist_eq_pi_iff.mpr (by rw [westSphereDir_coe, neg_neg])
  exact ⟨hd, by rw [hd, Real.sin_pi, mul_zero]⟩

/-- Exact geodesic distance `π / 2` between east and south directions. -/
theorem geodesicSphereDist_east_south :
    geodesicSphereDist stdSphereDirX southSphereDir = Real.pi / 2 :=
  geodesicSphereDist_of_inner_eq_zero (by
    rw [southSphereDir_coe, inner_neg_right, inner_stdSphereDirX_stdSphereDirY, neg_zero])

/-- Exact geodesic distance `3π / 4` and `2 sin(3π / 4) = √2` between east and north-west. -/
theorem geodesicSphereDist_east_northWest :
    geodesicSphereDist stdSphereDirX northWestSphereDir = 3 * Real.pi / 4 ∧
      2 * Real.sin (geodesicSphereDist stdSphereDirX northWestSphereDir) = Real.sqrt 2 := by
  have hinner : @inner ℝ (Euclid 2) _ (stdSphereDirX : Euclid 2)
      (northWestSphereDir : Euclid 2) = -Real.sqrt 2 / 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
  have hcos : -Real.sqrt 2 / 2 = Real.cos (3 * Real.pi / 4) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_four]; ring
  have hd : geodesicSphereDist stdSphereDirX northWestSphereDir = 3 * Real.pi / 4 := by
    rw [geodesicSphereDist_def, hinner, hcos]
    exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
  exact ⟨hd, by rw [hd, show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_four]; ring⟩

private lemma isZero_leftKanPHTAngular_singleton_of_lt_zero (𝓀 : Type u) [Field 𝓀]
    {p : Euclid 2} (hM : ({p} : Set (Euclid 2)) ⊆ unitClosedBall 2) {w : SphereDir 2}
    (hcase : 0 ≤ heightFun (stdSphereDirX : Euclid 2) p ∨
      geodesicSphereDist stdSphereDirX w = Real.pi)
    (hd_ge : Real.pi / 2 ≤ geodesicSphereDist stdSphereDirX w)
    {β : ↥angularInterval} (hβ : (β : ℝ) < 0) :
    Limits.IsZero ((leftKanPHTAngular 𝓀 hM 0 eastDirSample w).obj β) := by
  let L := cappedSpaceTimeIncl (geodesicSpherePreimage eastDirSample) angularInterval
  let G := phtGeodesicSubspaceFunctor 𝓀 hM 0 eastDirSample
  change Limits.IsZero (Limits.colimit (CostructuredArrow.proj L ⟨⟨w⟩, β⟩ ⋙ G))
  refine isZero_of_id_eq_zero <| Limits.colimit.hom_ext fun g ↦ ?_
  rw [Category.comp_id, Limits.comp_zero]
  suffices h0 : Limits.IsZero ((CostructuredArrow.proj L ⟨⟨w⟩, β⟩ ⋙ G).obj g) from h0.eq_of_src _ _
  have hg_dir : g.left.dir.1.toSphereDir = stdSphereDirX := Set.mem_singleton_iff.mp g.left.dir.2
  have hg_le : (g.left.param : ℝ) + geodesicSphereDist stdSphereDirX w ≤ (β : ℝ) := by
    rcases (CappedSpaceTime.le_iff_of_isCappedInterval isCappedInterval_angularInterval).mp
      g.hom.le with hle | htop
    · change (g.left.param : ℝ) + dist g.left.dir.1 ⟨w⟩ ≤ (β : ℝ) at hle
      rwa [dist_geodesicSphere, hg_dir] at hle
    · rw [sSup_angularInterval] at htop; exact False.elim (hβ.ne htop)
  rcases hcase with hnonneg | hpi
  · have hcos_lt : Real.cos (g.left.param : ℝ) < 0 := by
      rw [← Real.cos_neg (g.left.param : ℝ), ← Real.cos_pi_div_two]
      exact Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨by linarith [g.left.param.2.2], by linarith [g.left.param.2.1]⟩ (by linarith)
    let SubT := TopCat.of ↥(heightSublevel ({p} : Set (Euclid 2))
      (g.left.dir.1.toSphereDir : Euclid 2) (Real.cos (g.left.param : ℝ)))
    have : IsEmpty SubT := ⟨fun ⟨x, hx⟩ ↦ by
      obtain ⟨rfl, hht⟩ := mem_heightSublevel_iff.mp hx; rw [hg_dir] at hht; linarith⟩
    change Limits.IsZero ((singularHomologyVect 𝓀 0).obj SubT)
    exact isZero_singularHomologyVect_zero_of_isEmpty 𝓀 SubT
  · linarith [g.left.param.2.1]

private lemma isEmpty_reparam_singleton_of_lt_two (𝓀 : Type u) [Field 𝓀]
    {p : Euclid 2} (hM : ({p} : Set (Euclid 2)) ⊆ unitClosedBall 2) {w : SphereDir 2}
    (hpw : heightFun (w : Euclid 2) p ≤ -1)
    (hcase : 0 ≤ heightFun (stdSphereDirX : Euclid 2) p ∨
      geodesicSphereDist stdSphereDirX w = Real.pi)
    (hd_ge : Real.pi / 2 ≤ geodesicSphereDist stdSphereDirX w) {δ : ℝ} (hδ : 0 ≤ δ) (hδ2 : δ < 2) :
    IsEmpty (CappedInterleaving isCappedInterval_unitHeightInterval
      (negArccosFunctor ⋙ phtAngular 𝓀 {p} 0 w)
      (negArccosFunctor ⋙ leftKanPHTAngular 𝓀 hM 0 eastDirSample w) hδ) := by
  rw [← phtUnitHeight_eq_negArccosFunctor_comp 𝓀 {p} 0 w]
  let t₀ : ↥unitHeightInterval := ⟨-1, ⟨le_rfl, by norm_num⟩⟩
  let t₁ := (cappedShiftFunctor isCappedInterval_unitHeightInterval δ hδ).obj t₀
  let hstep₂ := (le_cappedShiftFunctor_obj isCappedInterval_unitHeightInterval hδ t₀).trans
    (le_cappedShiftFunctor_obj isCappedInterval_unitHeightInterval hδ t₁)
  obtain ⟨hne, hiso⟩ := singleton_sublevel_id_ne_zero_and_isIso 𝓀 p (w : Euclid 2)
    (Subtype.coe_le_coe.mpr hstep₂) hpw
  have ht₁_lt : (t₁ : ℝ) < 1 := by
    simp only [t₁, t₀, cappedShiftFunctor_obj_coe, sSup_unitHeightInterval]
    exact min_lt_iff.mpr (Or.inl (by linarith))
  have hβ₁_lt : ((negArccosFunctor.obj t₁ : ↥angularInterval) : ℝ) < 0 := by
    rw [negArccosFunctor_obj, cosOrderIso_symm_apply_coe]; linarith [Real.arccos_pos.mpr ht₁_lt]
  exact isEmpty_cappedInterleaving_of_zero_target t₀ (by rwa [phtUnitHeight_obj])
    (by rwa [phtUnitHeight_map])
    (isZero_leftKanPHTAngular_singleton_of_lt_zero 𝓀 hM hcase hd_ge hβ₁_lt)

/-- Tightness of `2 * d_g(v, w)`: on `northSingleton = {(0, 1)} ⊆ 𝔻²` with `A = {(1, 0)}` and
`w = (0, -1)` (`d_g(v, w) = π / 2`), the angular interleaving distance equals `π = 2 * d_g(v, w)`.
-/
theorem cappedInterleavingDist_northSingleton_southDir_eq_pi (𝓀 : Type u) [Field 𝓀] :
    cappedInterleavingDist isCappedInterval_angularInterval
      (phtAngular 𝓀 northSingleton 0 southSphereDir)
      (leftKanPHTAngular 𝓀 northSingleton_subset_unitClosedBall 0 eastDirSample southSphereDir) =
    ENNReal.ofReal Real.pi := by
  have hd := geodesicSphereDist_east_south; refine le_antisymm ?_ ?_
  · have hle := (cappedInterleavingDist_phtAngular_kan_le 𝓀 northSingleton_subset_unitClosedBall
      0 eastDirSample stdSphereDirX (Set.mem_singleton _) southSphereDir).1
    rwa [hd, show 2 * (Real.pi / 2) = Real.pi by ring] at hle
  · rw [cappedInterleavingDist_def, le_sInf_iff]; rintro _ ⟨ε, hε, rfl, ⟨I⟩⟩
    suffices Real.pi ≤ ε by exact ENNReal.ofReal_le_ofReal this
    by_contra! hlt
    let θ₀ : ↥angularInterval := ⟨-Real.pi, ⟨le_rfl, by linarith [Real.pi_pos]⟩⟩
    let θ₁ := (cappedShiftFunctor isCappedInterval_angularInterval ε hε).obj θ₀
    let hstep₂ := (le_cappedShiftFunctor_obj isCappedInterval_angularInterval hε θ₀).trans
      (le_cappedShiftFunctor_obj isCappedInterval_angularInterval hε θ₁)
    have hp : heightFun (southSphereDir : Euclid 2) (stdSphereDirY : Euclid 2) ≤
        Real.cos (θ₀ : ℝ) := by
      rw [heightFun_apply, southSphereDir_coe, inner_neg_right, inner_sphereDir_self,
        Real.cos_neg, Real.cos_pi]
    obtain ⟨hne, hiso⟩ := singleton_sublevel_id_ne_zero_and_isIso 𝓀 (stdSphereDirY : Euclid 2)
      (southSphereDir : Euclid 2) (Subtype.coe_le_coe.mpr ((cosOrderIso.map_rel_iff).mpr hstep₂)) hp
    have hθ₁_lt : (θ₁ : ℝ) < 0 := by
      simp only [θ₁, θ₀, cappedShiftFunctor_obj_coe, sSup_angularInterval]
      exact min_lt_iff.mpr (Or.inl (by linarith))
    have hht0 : 0 ≤ heightFun (stdSphereDirX : Euclid 2) (stdSphereDirY : Euclid 2) := by
      rw [heightFun_apply, real_inner_comm, inner_stdSphereDirX_stdSphereDirY]
    exact (isEmpty_cappedInterleaving_of_zero_target θ₀ (by rwa [phtAngular_obj])
      (by rwa [phtAngular_map])
      (isZero_leftKanPHTAngular_singleton_of_lt_zero 𝓀 northSingleton_subset_unitClosedBall
        (Or.inl hht0) hd.ge hθ₁_lt)).false I

/-- Antipodal counterexample (`d_g = π`, `2 * sin d_g = 0`) on `eastSingleton = {(1, 0)} ⊆ 𝔻²`. -/
theorem isEmpty_reparamAngular_interleaving_eastSingleton_westDir (𝓀 : Type u) [Field 𝓀] :
    let U := negArccosFunctor ⋙ phtAngular 𝓀 eastSingleton 0 westSphereDir
    let V := negArccosFunctor ⋙
      leftKanPHTAngular 𝓀 eastSingleton_subset_unitClosedBall 0 eastDirSample westSphereDir
    (∀ D : Real.OMinimalStructure, IsConstructible D eastSingleton) ∧
    geodesicSphereDist stdSphereDirX westSphereDir = Real.pi ∧
    2 * Real.sin (geodesicSphereDist stdSphereDirX westSphereDir) = 0 ∧
    (∀ {δ : ℝ} (hδ : 0 ≤ δ), δ < 2 →
      IsEmpty (CappedInterleaving isCappedInterval_unitHeightInterval U V hδ)) ∧
    cappedInterleavingDist isCappedInterval_unitHeightInterval U V = 2 := by
  intro U V; obtain ⟨hd, hsin⟩ := geodesicSphereDist_east_west
  have hpw : heightFun (westSphereDir : Euclid 2) (stdSphereDirX : Euclid 2) ≤ -1 := by
    rw [heightFun_apply, westSphereDir_coe, inner_neg_right, inner_sphereDir_self]
  have hisEmpty : ∀ {δ : ℝ} (hδ : 0 ≤ δ), δ < 2 →
      IsEmpty (CappedInterleaving isCappedInterval_unitHeightInterval U V hδ) := fun hδ hδ2 ↦
    isEmpty_reparam_singleton_of_lt_two 𝓀 eastSingleton_subset_unitClosedBall hpw (Or.inr hd)
      (by rw [hd]; linarith [Real.pi_pos]) hδ hδ2
  refine ⟨isConstructible_eastSingleton, hd, hsin, hisEmpty, le_antisymm ?_ ?_⟩
  · have hcl := (cappedInterleavingDist_reparamClamped_kan_le 𝓀 eastSingleton_subset_unitClosedBall
      0 eastDirSample stdSphereDirX (Set.mem_singleton _) westSphereDir).1
    rwa [hd, min_eq_right (by linarith [Real.pi_pos]), Real.sin_pi_div_two, mul_one,
      ENNReal.ofReal_ofNat] at hcl
  · rw [cappedInterleavingDist_def, le_sInf_iff]; rintro _ ⟨ε, hε, rfl, ⟨I⟩⟩
    have h2 : 2 ≤ ε := by by_contra! hlt; exact (hisEmpty hε hlt).false I
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal h2

/-- Non-antipodal obtuse counterexample (`d_g = 3π / 4`, `2 * sin d_g = √2 < 2`) on
`southEastSingleton ⊆ 𝔻²`. -/
theorem isEmpty_reparamAngular_interleaving_southEastSingleton_northWestDir (𝓀 : Type u)
    [Field 𝓀] :
    let U := negArccosFunctor ⋙ phtAngular 𝓀 southEastSingleton 0 northWestSphereDir
    let V := negArccosFunctor ⋙ leftKanPHTAngular 𝓀 southEastSingleton_subset_unitClosedBall 0
      eastDirSample northWestSphereDir
    (∀ D : Real.OMinimalStructure, IsConstructible D southEastSingleton) ∧
    geodesicSphereDist stdSphereDirX northWestSphereDir = 3 * Real.pi / 4 ∧
    2 * Real.sin (geodesicSphereDist stdSphereDirX northWestSphereDir) = Real.sqrt 2 ∧
    (∀ {δ : ℝ} (hδ : 0 ≤ δ), δ < 2 →
      IsEmpty (CappedInterleaving isCappedInterval_unitHeightInterval U V hδ)) ∧
    IsEmpty (CappedInterleaving isCappedInterval_unitHeightInterval U V
      (two_mul_sin_geodesicSphereDist_nonneg stdSphereDirX northWestSphereDir)) ∧
    cappedInterleavingDist isCappedInterval_unitHeightInterval U V = 2 := by
  intro U V; obtain ⟨hd, hsin⟩ := geodesicSphereDist_east_northWest
  have hpw : heightFun (northWestSphereDir : Euclid 2) (-(northWestSphereDir : Euclid 2)) ≤ -1 := by
    rw [heightFun_apply, inner_neg_left, inner_sphereDir_self]
  have hinner_nonneg :
      0 ≤ heightFun (stdSphereDirX : Euclid 2) (-(northWestSphereDir : Euclid 2)) := by
    rw [heightFun_apply, inner_neg_left, PiLp.inner_apply, Fin.sum_univ_two]
    simp; linarith [Real.sqrt_nonneg 2]
  have hisEmpty : ∀ {δ : ℝ} (hδ : 0 ≤ δ), δ < 2 →
      IsEmpty (CappedInterleaving isCappedInterval_unitHeightInterval U V hδ) := fun hδ hδ2 ↦
    isEmpty_reparam_singleton_of_lt_two 𝓀 southEastSingleton_subset_unitClosedBall hpw
      (Or.inl hinner_nonneg) (by rw [hd]; linarith [Real.pi_pos]) hδ hδ2
  have hsin_lt_two : 2 * Real.sin (geodesicSphereDist stdSphereDirX northWestSphereDir) < 2 := by
    rw [hsin]; exact (Real.sqrt_lt' zero_lt_two).mpr (by norm_num)
  refine ⟨isConstructible_southEastSingleton, hd, hsin, hisEmpty,
    hisEmpty (two_mul_sin_geodesicSphereDist_nonneg _ _) hsin_lt_two, le_antisymm ?_ ?_⟩
  · have hcl := (cappedInterleavingDist_reparamClamped_kan_le 𝓀
      southEastSingleton_subset_unitClosedBall 0 eastDirSample
      stdSphereDirX (Set.mem_singleton _) northWestSphereDir).1
    rwa [hd, min_eq_right (by linarith [Real.pi_pos]), Real.sin_pi_div_two, mul_one,
      ENNReal.ofReal_ofNat] at hcl
  · rw [cappedInterleavingDist_def, le_sInf_iff]; rintro _ ⟨ε, hε, rfl, ⟨I⟩⟩
    have h2 : 2 ≤ ε := by by_contra! hlt; exact (hisEmpty hε hlt).false I
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal h2
end SingletonHomologyCounterexamples

end

end Papers.arxiv_2507_22816
