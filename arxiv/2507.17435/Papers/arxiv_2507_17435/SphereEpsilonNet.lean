module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye-Chao Liu, Jannis Halbey, Sebastian
   Pokutta, Sébastien Designolle, "Unified Toolbox for Multipartite Entanglement Certification",
   arXiv:2507.17435 (v3), https://arxiv.org/abs/2507.17435, DOI:
   https://doi.org/10.1103/tfsh-lwdj. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.EdgewiseSubdivision.Basic
public import PaperLib.Geometry.Convex.EdgewiseSubdivision.Volume
public import PaperLib.Geometry.Convex.Jung
public import Mathlib.Analysis.Convex.Strict.Extreme
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2507_17435.RobustWitnessAndSeparableBall

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Sphere `ε`-Nets, Edgewise Subdivision Amplification, and Separable Pure-State Nets

Formalization of Appendix C (`\label{app:net}`, `LHPD25_v3.tex` lines 1212–1309) and Section II
(`Eq. (6)`) of `arXiv:2507.17435v3`, proved under standard Lean axioms.

## Formalization notes

- Appendix C.1 (Observation 9, lines 1240–1242) claims every sphere `ε`-net has homothetic distance
  `η ≥ √(1 - ε²/2)`. On `ℝ²`, `{(±1, 0), (0, ±1)}` is a `(4/5)`-net with
  `homotheticDist ≤ 1 / √2 < √(1 - (4/5)²/2)` (`exists_errata_sphereNet_homotheticDist_lt_sqrt`);
  the sharp forward bound is `η ≥ 1 - ε²/2` for `ε < √2` (`isInnerApprox_of_isSphereNet`).
- Appendix C.3 (Theorem 12, lines 1278–1302) assumes circumcenter-in-simplex
  and `n ≥ 2`; both are dropped via Jung's theorem (`edgewiseProjectedNet_smul_closedBall_subset`).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_17435

open Filter Metric MeasureTheory Module Set
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal
  Pointwise RealInnerProductSpace Topology

/-! ### 1. Homothetic distance, inner approximations, and sphere `ε`-nets -/

section NormedNets
variable {H : Type*} [NormedAddCommGroup H]

/-- `X` is a unit-sphere `ε`-net (`0 < ε`, `X ⊆ sphere 0 1`, covering `sphere 0 1`). -/
def IsSphereNet (X : Set H) (ε : ℝ) : Prop :=
  0 < ε ∧ X ⊆ sphere (0 : H) 1 ∧ ∀ x ∈ sphere (0 : H) 1, ∃ y ∈ X, ‖x - y‖ ≤ ε

/-- Definitional equation for `IsSphereNet`. -/
theorem isSphereNet_def (X : Set H) (ε : ℝ) : IsSphereNet X ε =
    (0 < ε ∧ X ⊆ sphere (0 : H) 1 ∧ ∀ x ∈ sphere (0 : H) 1, ∃ y ∈ X, ‖x - y‖ ≤ ε) := by rfl

/-- Characterization of `IsSphereNet`. -/
@[simp] theorem isSphereNet_iff {X : Set H} {ε : ℝ} : IsSphereNet X ε ↔
    0 < ε ∧ X ⊆ sphere (0 : H) 1 ∧ ∀ x ∈ sphere (0 : H) 1, ∃ y ∈ X, ‖x - y‖ ≤ ε := by rfl

/-- Strict positivity of `ε` in `IsSphereNet X ε`. -/
theorem IsSphereNet.pos {X : Set H} {ε : ℝ} (hX : IsSphereNet X ε) : 0 < ε := hX.1

/-- Every point of a sphere `ε`-net lies on `sphere 0 1`. -/
theorem IsSphereNet.subset_sphere {X : Set H} {ε : ℝ} (hX : IsSphereNet X ε) :
    X ⊆ sphere (0 : H) 1 := hX.2.1

/-- Covering property of a sphere `ε`-net. -/
theorem IsSphereNet.exists_dist_le {X : Set H} {ε : ℝ} (hX : IsSphereNet X ε) {x : H}
    (hx : x ∈ sphere (0 : H) 1) : ∃ y ∈ X, ‖x - y‖ ≤ ε := hX.2.2 x hx
end NormedNets

section HomotheticAndNets
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The homothetic distance (shrinking factor) of `X` with respect to `K`. -/
def homotheticDist (K X : Set H) : ℝ := sSup {η : ℝ | 0 ≤ η ∧ η • K ⊆ convexHull ℝ X}

/-- Definitional equation for `homotheticDist`. -/
theorem homotheticDist_def (K X : Set H) :
    homotheticDist K X = sSup {η : ℝ | 0 ≤ η ∧ η • K ⊆ convexHull ℝ X} := by rfl

/-- `homotheticDist K X` is nonnegative. -/
theorem homotheticDist_nonneg (K X : Set H) : 0 ≤ homotheticDist K X :=
  Real.sSup_nonneg fun _ h ↦ h.1

/-- Boundedness of `{η ≥ 0 | η • K ⊆ convexHull ℝ X}` for bounded `X` and `K \ {0}` nonempty. -/
theorem bddAbove_homotheticDist {K X : Set H} (hX : Bornology.IsBounded X)
    (hK_nz : (K \ {0}).Nonempty) : BddAbove {η : ℝ | 0 ≤ η ∧ η • K ⊆ convexHull ℝ X} := by
  obtain ⟨x, hxK, hx0⟩ := hK_nz
  obtain ⟨R, hR⟩ := (isBounded_convexHull.mpr hX).subset_closedBall (0 : H)
  refine ⟨max R 0 / ‖x‖, fun η ⟨hη, hsub⟩ ↦ (le_div_iff₀ (norm_pos_iff.mpr hx0)).mpr ?_⟩
  simpa [norm_smul, Real.norm_of_nonneg hη] using
    (mem_closedBall_zero_iff.mp (hR (hsub (Set.smul_mem_smul_set hxK)))).trans (le_max_left R 0)

/-- Lower bound on `homotheticDist K X` from `η • K ⊆ convexHull ℝ X`. -/
theorem le_homotheticDist {K X : Set H} (hX : Bornology.IsBounded X)
    (hK_nz : (K \ {0}).Nonempty) {η : ℝ} (hη : 0 ≤ η) (hsub : η • K ⊆ convexHull ℝ X) :
    η ≤ homotheticDist K X := le_csSup (bddAbove_homotheticDist hX hK_nz) ⟨hη, hsub⟩

/-- Attainment of `homotheticDist K X` for bounded `X`, closed `convexHull ℝ X`, `0 ∈ conv X`. -/
theorem isGreatest_homotheticDist {K X : Set H} (hX : Bornology.IsBounded X)
    (hK_nz : (K \ {0}).Nonempty) (hclosed : IsClosed (convexHull ℝ X))
    (h0 : (0 : H) ∈ convexHull ℝ X) :
    IsGreatest {η : ℝ | 0 ≤ η ∧ η • K ⊆ convexHull ℝ X} (homotheticDist K X) := by
  refine ⟨⟨homotheticDist_nonneg K X, fun _ ⟨k, hk, h_eq⟩ ↦ ?_⟩,
    fun _ ↦ le_csSup (bddAbove_homotheticDist hX hK_nz)⟩
  obtain ⟨u, _, hu_t, hu_m⟩ := exists_seq_tendsto_sSup
    (S := {η : ℝ | 0 ≤ η ∧ η • K ⊆ convexHull ℝ X})
    ⟨0, le_rfl, fun _ ⟨_, _, hy⟩ ↦ by simpa [← hy] using h0⟩ (bddAbove_homotheticDist hX hK_nz)
  exact h_eq ▸ hclosed.mem_of_tendsto (hu_t.smul_const k)
    (Filter.Eventually.of_forall fun n ↦ (hu_m n).2 (Set.smul_mem_smul_set hk))

/-- Under closedness and boundedness, `homotheticDist K X • K ⊆ convexHull ℝ X`. -/
theorem homotheticDist_smul_subset {K X : Set H} (hX : Bornology.IsBounded X)
    (hK_nz : (K \ {0}).Nonempty) (hclosed : IsClosed (convexHull ℝ X))
    (h0 : (0 : H) ∈ convexHull ℝ X) : homotheticDist K X • K ⊆ convexHull ℝ X :=
  (isGreatest_homotheticDist hX hK_nz hclosed h0).1.2

/-- `X` is an inner `ε`-approximation of `K` if `0 < ε` and `(1 + ε)⁻¹ • K ⊆ convexHull ℝ X`. -/
def IsInnerApprox (K X : Set H) (ε : ℝ) : Prop := 0 < ε ∧ (1 + ε)⁻¹ • K ⊆ convexHull ℝ X

/-- Definitional equation for `IsInnerApprox`. -/
theorem isInnerApprox_def (K X : Set H) (ε : ℝ) :
    IsInnerApprox K X ε = (0 < ε ∧ (1 + ε)⁻¹ • K ⊆ convexHull ℝ X) := by rfl

/-- Characterization of `IsInnerApprox`. -/
@[simp] theorem isInnerApprox_iff {K X : Set H} {ε : ℝ} :
    IsInnerApprox K X ε ↔ 0 < ε ∧ (1 + ε)⁻¹ • K ⊆ convexHull ℝ X := by rfl

/-- Positivity of `ε` in `IsInnerApprox K X ε`. -/
theorem IsInnerApprox.pos {K X : Set H} {ε : ℝ} (h : IsInnerApprox K X ε) : 0 < ε := h.1

/-- Inclusion `(1 / (1 + ε)) • K ⊆ convexHull ℝ X` from `IsInnerApprox K X ε`. -/
theorem IsInnerApprox.smul_subset {K X : Set H} {ε : ℝ} (h : IsInnerApprox K X ε) :
    (1 / (1 + ε) : ℝ) • K ⊆ convexHull ℝ X := by simpa only [one_div] using h.2

/-- `X` is an `ε`-net of `K.extremePoints ℝ`. -/
def IsExtEpsilonNet (K X : Set H) (ε : ℝ) : Prop :=
  0 < ε ∧ X ⊆ K.extremePoints ℝ ∧ ∀ x ∈ K.extremePoints ℝ, ∃ y ∈ X, ‖x - y‖ ≤ ε

/-- Definitional equation for `IsExtEpsilonNet`. -/
theorem isExtEpsilonNet_def (K X : Set H) (ε : ℝ) : IsExtEpsilonNet K X ε =
    (0 < ε ∧ X ⊆ K.extremePoints ℝ ∧ ∀ x ∈ K.extremePoints ℝ, ∃ y ∈ X, ‖x - y‖ ≤ ε) := by rfl

/-- Characterization of `IsExtEpsilonNet`. -/
@[simp] theorem isExtEpsilonNet_iff {K X : Set H} {ε : ℝ} : IsExtEpsilonNet K X ε ↔
    0 < ε ∧ X ⊆ K.extremePoints ℝ ∧ ∀ x ∈ K.extremePoints ℝ, ∃ y ∈ X, ‖x - y‖ ≤ ε := by rfl

/-- In a nontrivial strictly convex space, an `ε`-net of `extremePoints ℝ (closedBall 0 1)` is a
unit-sphere `ε`-net. -/
theorem isExtEpsilonNet_closedBall_iff_isSphereNet [StrictConvexSpace ℝ H] [Nontrivial H]
    {X : Set H} {ε : ℝ} : IsExtEpsilonNet (closedBall (0 : H) 1) X ε ↔ IsSphereNet X ε := by
  simp only [isExtEpsilonNet_iff, isSphereNet_iff,
    StrictConvexSpace.extremePoints_closedBall_eq_sphere]

private lemma unitSphere_nonempty [Nontrivial H] : (sphere (0 : H) 1).Nonempty :=
  let ⟨v, hv⟩ := exists_ne (0 : H)
  ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hv)⟩

private lemma closedBall_diff_zero_nonempty [Nontrivial H] :
    (closedBall (0 : H) 1 \ {0}).Nonempty :=
  let ⟨u, hu⟩ := unitSphere_nonempty (H := H)
  ⟨u, sphere_subset_closedBall hu, fun h ↦ by simp [Set.mem_singleton_iff.mp h] at hu⟩

/-- Obs. 8: an inner `ε`-approximation `X ⊆ K` gives `1 / (1 + ε) ≤ homotheticDist K X`. -/
theorem one_div_one_add_le_homotheticDist {K X : Set H} {ε : ℝ} (hε : IsInnerApprox K X ε)
    (hXK : X ⊆ K) (hK : Bornology.IsBounded K) (hK_nz : (K \ {0}).Nonempty) :
    1 / (1 + ε) ≤ homotheticDist K X :=
  le_homotheticDist (hK.subset hXK) hK_nz (by have := hε.pos; positivity) hε.smul_subset

/-- Specialization of Observation 8 to `K = closedBall (0 : H) 1`. -/
theorem one_div_one_add_le_homotheticDist_closedBall [Nontrivial H] {X : Set H} {ε : ℝ}
    (hε : IsInnerApprox (closedBall (0 : H) 1) X ε) (hXK : X ⊆ closedBall (0 : H) 1) :
    1 / (1 + ε) ≤ homotheticDist (closedBall (0 : H) 1) X :=
  one_div_one_add_le_homotheticDist hε hXK isBounded_closedBall closedBall_diff_zero_nonempty
end HomotheticAndNets

section InnerProductObs9
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Counterexample to Appendix C.1 Observation 9: in `ℝ²`, `{(±1, 0), (0, ±1)}` is a `(4/5)`-net
of `S¹`, yet `homotheticDist (closedBall 0 1) X ≤ 1 / √2 < √(1 - (4/5)²/2)`. -/
theorem exists_errata_sphereNet_homotheticDist_lt_sqrt :
    ∃ X : Finset (EuclideanSpace ℝ (Fin 2)),
      IsSphereNet (X : Set (EuclideanSpace ℝ (Fin 2))) (4 / 5) ∧
        homotheticDist (closedBall 0 1) (X : Set (EuclideanSpace ℝ (Fin 2))) ≤ 1 / Real.sqrt 2 ∧
        1 / Real.sqrt 2 < Real.sqrt (1 - (4 / 5 : ℝ) ^ 2 / 2) := by
  let v (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]
  let X : Finset (EuclideanSpace ℝ (Fin 2)) := {v 1 0, v (-1) 0, v 0 1, v 0 (-1)}
  let Xs : Set (EuclideanSpace ℝ (Fin 2)) := (X : Set _)
  have hns (z : EuclideanSpace ℝ (Fin 2)) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]
  have hsph : Xs ⊆ sphere 0 1 := fun u hu ↦ mem_sphere_zero_iff_norm.mpr <| by
    have : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      rcases (by simpa [Xs, X] using hu) with rfl | rfl | rfl | rfl <;> simp [v]
    nlinarith [norm_nonneg u, hns u]
  have hcov : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ∃ y ∈ Xs, ‖x - y‖ ≤ 4 / 5 := by
    intro x hx; rw [mem_sphere_zero_iff_norm] at hx
    have hxsq : x 0 ^ 2 + x 1 ^ 2 = 1 := by rw [← hns, hx, one_pow]
    let y := if x 0 ^ 2 ≤ x 1 ^ 2 then v 0 (if 0 ≤ x 1 then 1 else -1)
      else v (if 0 ≤ x 0 then 1 else -1) 0
    have hy : y ∈ Xs := by dsimp [y]; split_ifs <;> simp [Xs, X]
    have hxy : (17 / 25 : ℝ) ≤ ⟪x, y⟫_ℝ := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; dsimp [y]; split_ifs <;> simp [v] <;> nlinarith
    exact ⟨y, hy, by
      nlinarith [norm_nonneg (x - y), norm_sub_sq_real x y, hx,
        mem_sphere_zero_iff_norm.mp (hsph hy)]⟩
  have hL : ∀ z ∈ convexHull ℝ Xs, z 0 + z 1 ≤ 1 := convexHull_min
    (t := {z : EuclideanSpace ℝ (Fin 2) | z 0 + z 1 ≤ 1})
    (fun u hu ↦ by rcases (by simpa [Xs, X] using hu) with rfl | rfl | rfl | rfl <;> simp [v])
    fun _ ha _ hb _ _ _ _ _ ↦ by dsimp at ha hb ⊢; nlinarith
  let p := v (1 / Real.sqrt 2) (1 / Real.sqrt 2)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp_mem : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := mem_closedBall_zero_iff.mpr <|
    by nlinarith [norm_nonneg p, hns p, show p 0 ^ 2 + p 1 ^ 2 = 1 by simp [p, v, h2]; norm_num]
  exact ⟨X, ⟨by norm_num, hsph, hcov⟩, homotheticDist_def (closedBall 0 1) Xs ▸ Real.sSup_le
    (fun η ⟨_, hs⟩ ↦ (le_div_iff₀ (by positivity : 0 < Real.sqrt 2)).mpr (by
      have : Real.sqrt 2 ≠ 0 := by positivity
      simpa [PiLp.smul_apply, smul_eq_mul, ← mul_add, show p 0 + p 1 = Real.sqrt 2 by
        simp only [p, v, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp; linarith] using
        hL (η • p) (hs (Set.smul_mem_smul_set hp_mem)))) (by positivity),
    (Real.lt_sqrt (by positivity)).mpr <| by rw [div_pow, one_pow, h2]; norm_num⟩

/-- Forward sharp repair of Observation 9: `(1 - ε² / 2) • closedBall 0 1 ⊆ convexHull ℝ X` for
every closed-hull sphere `ε`-net with `ε < √2` in a nontrivial complete inner product space. -/
theorem one_sub_sq_div_two_smul_closedBall_subset [CompleteSpace H] [Nontrivial H]
    {X : Set H} {ε : ℝ} (hclosed : IsClosed (convexHull ℝ X)) (hX : IsSphereNet X ε)
    (hε : ε < Real.sqrt 2) : (1 - ε ^ 2 / 2) • closedBall (0 : H) 1 ⊆ convexHull ℝ X := by
  let η : ℝ := 1 - ε ^ 2 / 2
  have hη_pos : 0 < η := by
    dsimp [η]; nlinarith [hX.pos, Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rintro _ ⟨z, hz, rfl⟩; by_contra hnot
  obtain ⟨f, _, hfu_pt, hfu_set⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ X) hclosed hnot
  let v : H := (InnerProductSpace.toDual ℝ H).symm f
  have hf_eq (b : H) : f b = ⟪v, b⟫_ℝ := by simp [v]
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    obtain ⟨x0, hx0, _⟩ := hX.exists_dist_le (unitSphere_nonempty (H := H)).choose_spec
    have := hfu_set x0 (subset_convexHull ℝ X hx0)
    simp only [hf_eq, hv0, inner_zero_left] at hfu_pt this; linarith
  let w : H := -(‖v‖⁻¹ • v)
  have hw_sph : w ∈ sphere (0 : H) 1 :=
    mem_sphere_zero_iff_norm.mpr (by rw [norm_neg]; exact norm_smul_inv_norm hv_ne)
  obtain ⟨x, hxX, hwx⟩ := hX.exists_dist_le hw_sph
  have hinner_ge : η ≤ ⟪w, x⟫_ℝ := by
    dsimp [η]; nlinarith [norm_nonneg (w - x), norm_sub_sq_real w x,
      mem_sphere_zero_iff_norm.mp hw_sph, mem_sphere_zero_iff_norm.mp (hX.subset_sphere hxX)]
  have hinner_lt : ⟪w, x⟫_ℝ < ⟪w, η • z⟫_ℝ := by
    have : ⟪v, η • z⟫_ℝ < ⟪v, x⟫_ℝ := by
      simpa only [← hf_eq, η] using hfu_pt.trans (hfu_set x (subset_convexHull ℝ X hxX))
    simp only [w, inner_neg_left, real_inner_smul_left]
    nlinarith [inv_pos.mpr (norm_pos_iff.mpr hv_ne)]
  have hinner_le : ⟪w, η • z⟫_ℝ ≤ η := (real_inner_le_norm w (η • z)).trans <| by
    rw [mem_sphere_zero_iff_norm.mp hw_sph, one_mul, norm_smul, Real.norm_of_nonneg hη_pos.le]
    exact mul_le_of_le_one_right hη_pos.le (mem_closedBall_zero_iff.mp hz)
  linarith

/-- Forward sharp repair of Observation 9 in `homotheticDist` and `IsInnerApprox` form. -/
theorem isInnerApprox_of_isSphereNet [CompleteSpace H] [Nontrivial H]
    {X : Set H} {ε : ℝ} (hclosed : IsClosed (convexHull ℝ X)) (hX : IsSphereNet X ε)
    (hε : ε < Real.sqrt 2) :
    1 - ε ^ 2 / 2 ≤ homotheticDist (closedBall (0 : H) 1) X ∧
      IsInnerApprox (closedBall (0 : H) 1) X (1 / (1 - ε ^ 2 / 2) - 1) :=
  have hη_pos : 0 < 1 - ε ^ 2 / 2 := by
    nlinarith [hX.pos, Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hsub := one_sub_sq_div_two_smul_closedBall_subset hclosed hX hε
  ⟨le_homotheticDist (isBounded_closedBall.subset (hX.subset_sphere.trans
      sphere_subset_closedBall)) closedBall_diff_zero_nonempty hη_pos.le hsub,
    by rw [sub_pos, one_div, one_lt_inv₀ hη_pos]; linarith [sq_pos_of_pos hX.pos],
    by simpa [add_sub_cancel, one_div, inv_inv] using hsub⟩

/-- Finite-dimensional compact corollary of `isInnerApprox_of_isSphereNet`. -/
theorem isInnerApprox_of_isSphereNet_compact [FiniteDimensional ℝ H] [Nontrivial H]
    {X : Set H} {ε : ℝ} (hcomp : IsCompact X) (hX : IsSphereNet X ε) (hε : ε < Real.sqrt 2) :
    1 - ε ^ 2 / 2 ≤ homotheticDist (closedBall (0 : H) 1) X ∧
      IsInnerApprox (closedBall (0 : H) 1) X (1 / (1 - ε ^ 2 / 2) - 1) :=
  isInnerApprox_of_isSphereNet hcomp.convexHull.isClosed hX hε

/-- Converse of Obs. 9: `η • closedBall 0 1 ⊆ convexHull ℝ X` (`0 ≤ η < 1`, `X ⊆ sphere 0 1`)
implies `IsSphereNet X (√(2 * (1 - η)))` and `IsSphereNet X (√(2 * (1 - η²)))`. -/
theorem isSphereNet_of_homotheticDist_smul {X : Set H} {η : ℝ}
    (hη_nn : 0 ≤ η) (hη_lt : η < 1) (hX : X ⊆ sphere (0 : H) 1)
    (hsub : η • closedBall (0 : H) 1 ⊆ convexHull ℝ X) :
    IsSphereNet X (Real.sqrt (2 * (1 - η))) ∧ IsSphereNet X (Real.sqrt (2 * (1 - η ^ 2))) := by
  have hnet1 : IsSphereNet X (Real.sqrt (2 * (1 - η))) :=
    ⟨Real.sqrt_pos.mpr (by linarith), hX, fun x hx ↦ by
      have hx_n : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
      obtain ⟨κ, _, w, y, hw_nn, hw_sum, hyX, hy_eq⟩ := mem_convexHull_iff_exists_fintype.mp
        (hsub (Set.smul_mem_smul_set (sphere_subset_closedBall hx)))
      have hinner_sum : ∑ i : κ, w i * ⟪x, y i⟫_ℝ = η := by
        simp_rw [← real_inner_smul_right]; rw [← inner_sum Finset.univ _ x, hy_eq,
          real_inner_smul_right, real_inner_self_eq_norm_sq, hx_n, one_pow, mul_one]
      have ⟨i₀, _⟩ : ∃ i : κ, η ≤ ⟪x, y i⟫_ℝ := by
        by_contra! hlt
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
          (by rw [hw_sum]; exact one_ne_zero : ∑ i : κ, w i ≠ 0)
        have hs := Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hlt i).le (hw_nn i))
          ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (hlt i₀) ((hw_nn i₀).lt_of_ne' hi₀)⟩
        rw [← Finset.sum_mul, hw_sum, one_mul] at hs; linarith
      refine ⟨y i₀, hyX i₀, (Real.sqrt_sq (norm_nonneg (x - y i₀))) ▸ Real.sqrt_le_sqrt ?_⟩
      rw [norm_sub_sq_real, hx_n, mem_sphere_zero_iff_norm.mp (hX (hyX i₀)), one_pow]; linarith⟩
  exact ⟨hnet1, Real.sqrt_pos.mpr (by nlinarith), hX, fun x hx ↦
    let ⟨y, hyX, hxy⟩ := hnet1.exists_dist_le hx
    ⟨y, hyX, hxy.trans (Real.sqrt_le_sqrt (by nlinarith))⟩⟩

/-- Inner `ε`-approximation on `sphere 0 1` implies sphere `√(2(1 - (1+ε)⁻¹))`- and
`√(2(1 - (1+ε)⁻²))`-nets. -/
theorem isSphereNet_of_isInnerApprox {X : Set H} {ε : ℝ}
    (hX : X ⊆ sphere (0 : H) 1) (hinner : IsInnerApprox (closedBall (0 : H) 1) X ε) :
    IsSphereNet X (Real.sqrt (2 * (1 - 1 / (1 + ε)))) ∧
      IsSphereNet X (Real.sqrt (2 * (1 - (1 / (1 + ε)) ^ 2))) :=
  have hε := hinner.pos
  isSphereNet_of_homotheticDist_smul (by positivity)
    ((div_lt_one (by linarith)).mpr (by linarith)) hX hinner.smul_subset
end InnerProductObs9

/-! ### 2. Implicit volumetric sphere `ε`-net bound (Proposition 10) -/

/-- Proposition 10: in any `d`-dimensional real normed space `H`, for
every `ε > 0` there exists `X : Finset H` with `IsSphereNet X ε` and `X.card < (1 + 2/ε)^d`. -/
theorem exists_finset_isSphereNet_card_lt {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] {ε : ℝ} (hε : 0 < ε) :
    ∃ X : Finset H, IsSphereNet (X : Set H) ε ∧
      (X.card : ℝ) < (1 + 2 / ε) ^ Module.finrank ℝ H := by
  set d : ℕ := Module.finrank ℝ H
  by_cases hd0 : d = 0
  · refine ⟨∅, ⟨hε, by simp, fun x hx ↦ ?_⟩, by simp [hd0]⟩
    simp [(Module.finrank_zero_iff.mp hd0).elim x 0] at hx
  have hnt : Nontrivial H :=
    not_subsingleton_iff_nontrivial.mp (hd0 <| Module.finrank_zero_iff.mpr ·)
  by_cases hε2 : 2 ≤ ε
  · obtain ⟨x₀, hx₀⟩ := unitSphere_nonempty (H := H)
    refine ⟨{x₀}, ⟨hε, by simpa using hx₀, fun x hx ↦ ⟨x₀, by simp, ?_⟩⟩,
      by simpa using one_lt_pow₀ (lt_add_of_pos_right 1 (by positivity)) hd0⟩
    linarith [norm_sub_le x x₀, mem_sphere_zero_iff_norm.mp hx, mem_sphere_zero_iff_norm.mp hx₀]
  have hε_lt2 : ε < 2 := lt_of_not_ge hε2; borelize H
  let μ : Measure H := Measure.addHaar; let η : ℝ≥0 := ⟨ε, hε.le⟩
  have hball1_pos := measure_ball_pos μ (0 : H) zero_lt_one
  let m : ℝ≥0∞ := ENNReal.ofReal ((ε / 2) ^ d) * μ (ball (0 : H) 1)
  obtain ⟨X, hX_sub, hX_cov, hX_disj, _⟩ :=
    TauCeti.exists_finset_isCover_pairwiseDisjoint_closedBall (A := sphere (0 : H) 1) (ε := η)
      (m := m) (fun x _ ↦ by
        simpa [m, show (η : ℝ) = ε from rfl, d] using (μ.addHaar_closedBall x (by positivity)).ge)
      (mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne' hball1_pos.ne')
      (ne_top_of_le_ne_top (measure_closedBall_lt_top (x := (0 : H)) (r := 1 + ε / 2)).ne <|
        measure_mono <| by
          rw [show (η : ℝ) = ε from rfl, add_comm (1 : ℝ)]
          exact (cthickening_subset_of_subset _ sphere_subset_closedBall).trans
            (cthickening_closedBall (by positivity) zero_le_one (0 : H)).le)
  let U : Set H := ⋃ x ∈ X, closedBall x (ε / 2)
  have hdisj : Disjoint U (ball (0 : H) (1 - ε / 2)) := Set.disjoint_iUnion₂_left.mpr fun x hxX ↦
    closedBall_disjoint_ball (by
      rw [dist_zero_right, mem_sphere_zero_iff_norm.mp (hX_sub hxX)]; linarith)
  have hU_sub : U ⊆ closedBall (0 : H) (1 + ε / 2) := Set.iUnion₂_subset fun x hxX ↦
    closedBall_subset_closedBall' (by
      rw [dist_zero_right, mem_sphere_zero_iff_norm.mp (hX_sub hxX), add_comm])
  have hμ_le : μ U + μ (ball (0 : H) (1 - ε / 2)) ≤ μ (closedBall (0 : H) (1 + ε / 2)) := by
    rw [← measure_union hdisj measurableSet_ball]
    exact measure_mono (Set.union_subset hU_sub
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))))
  rw [measure_biUnion_finset (by simpa only [show (η : ℝ) = ε from rfl] using hX_disj)
      fun _ _ ↦ measurableSet_closedBall,
    Finset.sum_congr rfl fun x _ ↦ μ.addHaar_closedBall x (by positivity), Finset.sum_const,
    nsmul_eq_mul, μ.addHaar_ball (0 : H) (by linarith : 0 ≤ 1 - ε / 2),
    μ.addHaar_closedBall (0 : H) (by positivity), ← mul_assoc, ← add_mul,
    ENNReal.mul_le_mul_iff_left hball1_pos.ne' measure_ball_lt_top.ne, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
      (pow_nonneg (by linarith) d), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hμ_le
  refine ⟨X, ⟨hε, hX_sub, fun x hx ↦ ?_⟩, ?_⟩
  · obtain ⟨y, hyX, hxy⟩ := Set.mem_iUnion₂.mp
      (Metric.isCover_iff_subset_iUnion_closedBall.mp hX_cov hx)
    exact ⟨y, hyX, dist_eq_norm x y ▸ mem_closedBall.mp hxy⟩
  · rw [show (1 + 2 / ε : ℝ) = (1 + ε / 2) / (ε / 2) by field_simp; ring,
      div_pow, lt_div_iff₀ (by positivity)]
    linarith [pow_pos (by linarith : 0 < 1 - ε / 2) d]

/-! ### 3. Edelsbrunner–Grayson simplex subdivision (Proposition 11) -/

/-- Proposition 11: every `d`-simplex `s` admits an `n^d`-piece
edgewise subdivision (`n ≥ 1`) into `d`-simplices with disjoint intrinsic interiors and equal
`d`-dimensional Hausdorff measure `n⁻ᵈ μHE[d](s)`. -/
theorem exists_edgewiseSubdivision {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {d n : ℕ} (s : Affine.Simplex ℝ E d) (hn : 1 ≤ n) :
    ∃ sub : (Fin d → Fin n) → Affine.Simplex ℝ E d,
      Function.Injective (fun χ ↦ (sub χ).closedSimplex) ∧
      (⋃ χ, (sub χ).closedSimplex) = s.closedSimplex ∧
      Pairwise (fun χ₁ χ₂ ↦ Disjoint (intrinsicInterior ℝ (sub χ₁).closedSimplex)
        (intrinsicInterior ℝ (sub χ₂).closedSimplex)) ∧
      ∀ χ, μHE[d] (sub χ).closedSimplex = ((n : ℝ≥0∞) ^ d)⁻¹ * μHE[d] s.closedSimplex :=
  ⟨s.edgewiseSubsimplex hn, s.edgewiseSubsimplex_closedSimplex_injective hn,
    s.iUnion_edgewiseSubsimplex_closedSimplex hn, fun _ _ hχ ↦
    s.disjoint_intrinsicInterior_edgewiseSubsimplex hn hχ,
    s.euclideanHausdorffMeasure_edgewiseSubsimplex hn⟩

/-- Ambient-volume form of Proposition 11 when `Module.finrank ℝ E = d`. -/
theorem exists_edgewiseSubdivision_volume {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {d n : ℕ} (s : Affine.Simplex ℝ E d) (hdim : Module.finrank ℝ E = d) (hn : 1 ≤ n) :
    ∃ sub : (Fin d → Fin n) → Affine.Simplex ℝ E d,
      Function.Injective (fun χ ↦ (sub χ).closedSimplex) ∧
      (⋃ χ, (sub χ).closedSimplex) = s.closedSimplex ∧
      Pairwise (fun χ₁ χ₂ ↦
        Disjoint (interior (sub χ₁).closedSimplex) (interior (sub χ₂).closedSimplex)) ∧
      ∀ χ, volume (sub χ).closedSimplex = ((n : ℝ≥0∞) ^ d)⁻¹ * volume s.closedSimplex :=
  ⟨s.edgewiseSubsimplex hn, s.edgewiseSubsimplex_closedSimplex_injective hn,
    s.iUnion_edgewiseSubsimplex_closedSimplex hn,
    fun _ _ hχ ↦ s.disjoint_interior_closedSimplex_edgewiseSubsimplex hn hχ,
    s.volume_edgewiseSubsimplex hdim hn⟩

/-! ### 4. Homothetic amplification by edgewise subdivision (Theorem 12) -/

section Defs
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Projected vertex set `X_n` obtained by applying edgewise `n`-subdivision to every simplex in
`ℱ` and normalizing all resulting vertices onto `sphere 0 1`. -/
def edgewiseProjectedNet (ℱ : Set (Affine.Simplex ℝ H (Module.finrank ℝ H - 1)))
    {n : ℕ} (hn : 1 ≤ n) : Set H :=
  { u : H | ∃ s ∈ ℱ, ∃ (χ : Fin (Module.finrank ℝ H - 1) → Fin n)
    (k : Fin ((Module.finrank ℝ H - 1) + 1)),
    u = ‖(s.edgewiseSubsimplex hn χ).points k‖⁻¹ • (s.edgewiseSubsimplex hn χ).points k }

/-- Definitional equation for `edgewiseProjectedNet`. -/
theorem edgewiseProjectedNet_def (ℱ : Set (Affine.Simplex ℝ H (Module.finrank ℝ H - 1)))
    {n : ℕ} (hn : 1 ≤ n) : edgewiseProjectedNet ℱ hn = { u : H | ∃ s ∈ ℱ,
      ∃ (χ : Fin (Module.finrank ℝ H - 1) → Fin n) (k : Fin ((Module.finrank ℝ H - 1) + 1)),
      u = ‖(s.edgewiseSubsimplex hn χ).points k‖⁻¹ •
        (s.edgewiseSubsimplex hn χ).points k } := by rfl

/-- Membership characterization for `edgewiseProjectedNet`. -/
@[simp] theorem mem_edgewiseProjectedNet_iff
    {ℱ : Set (Affine.Simplex ℝ H (Module.finrank ℝ H - 1))} {n : ℕ} (hn : 1 ≤ n) {u : H} :
    u ∈ edgewiseProjectedNet ℱ hn ↔ ∃ s ∈ ℱ, ∃ (χ : Fin (Module.finrank ℝ H - 1) → Fin n)
      (k : Fin ((Module.finrank ℝ H - 1) + 1)),
      u = ‖(s.edgewiseSubsimplex hn χ).points k‖⁻¹ •
        (s.edgewiseSubsimplex hn χ).points k := by rfl

/-- If `ℱ` is finite, then `edgewiseProjectedNet ℱ hn` is finite. -/
theorem finite_edgewiseProjectedNet {ℱ : Set (Affine.Simplex ℝ H (Module.finrank ℝ H - 1))}
    (hℱ : ℱ.Finite) {n : ℕ} (hn : 1 ≤ n) : (edgewiseProjectedNet ℱ hn).Finite :=
  (hℱ.biUnion fun s _ ↦ Set.finite_iUnion fun χ : Fin (Module.finrank ℝ H - 1) → Fin n ↦
    Set.finite_range fun k ↦ ‖(s.edgewiseSubsimplex hn χ).points k‖⁻¹ •
      (s.edgewiseSubsimplex hn χ).points k).subset
    fun _ ⟨_, hs, χ, k, h⟩ ↦ h ▸ Set.mem_biUnion hs (Set.mem_iUnion.mpr ⟨χ, ⟨k, rfl⟩⟩)

/-- `edgewiseProjectedNet ℱ hn ⊆ sphere 0 1` whenever `0 ∉ s.closedSimplex` for all `s ∈ ℱ`. -/
theorem edgewiseProjectedNet_subset_sphere
    {ℱ : Set (Affine.Simplex ℝ H (Module.finrank ℝ H - 1))}
    (hℱ_nz : ∀ s ∈ ℱ, (0 : H) ∉ s.closedSimplex) {n : ℕ} (hn : 1 ≤ n) :
    edgewiseProjectedNet ℱ hn ⊆ sphere (0 : H) 1 := fun _ ⟨s, hs, χ, k, h⟩ ↦
  h ▸ mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm fun h0 ↦ hℱ_nz s hs
    (h0 ▸ s.edgewiseSubsimplex_closedSimplex_subset hn χ
      ((s.edgewiseSubsimplex hn χ).point_mem_closedSimplex k)))

/-- Any point on the frontier of an inner `ε`-approximation of `closedBall 0 1` has norm
`≥ (1 + ε)⁻¹`. -/
theorem one_div_one_add_le_norm_of_mem_frontier {X : Set H} {ε : ℝ}
    (hX : IsInnerApprox (closedBall (0 : H) 1) X ε) {z : H}
    (hz : z ∈ frontier (convexHull ℝ X)) : 1 / (1 + ε) ≤ ‖z‖ := by
  have hε := hX.pos; by_contra! hlt
  refine hz.2 (interior_mono (fun y hy ↦ ?_)
    (by rwa [isOpen_ball.interior_eq, mem_ball_zero_iff]))
  have hy' : (1 + ε) • y ∈ closedBall (0 : H) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith)]
    nlinarith [mem_ball_zero_iff.mp hy, mul_one_div_cancel (by linarith : 1 + ε ≠ 0)]
  simpa [smul_smul, inv_mul_cancel₀ (by linarith : 1 + ε ≠ 0)] using
    hX.smul_subset (Set.smul_mem_smul_set hy')

end Defs

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma variance_jung_simplex_bound (hd : 1 ≤ Module.finrank ℝ H)
    (σ : Affine.Simplex ℝ H (Module.finrank ℝ H - 1)) {z : H} (hz : z ∈ σ.closedSimplex)
    {D : ℝ} (hD_nn : 0 ≤ D) (hD : Metric.diam σ.closedSimplex ≤ D) :
    ∃ w : Fin ((Module.finrank ℝ H - 1) + 1) → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧
      ∑ k, w k • σ.points k = z ∧ ∑ k, w k * ‖σ.points k‖ ^ 2 ≤ ‖z‖ ^ 2 +
        ((Module.finrank ℝ H : ℝ) - 1) / (2 * (Module.finrank ℝ H : ℝ)) * D ^ 2 := by
  obtain ⟨w, hw_nn, hw_sum, hz_eq⟩ := σ.mem_closedSimplex_iff.mp hz
  let d := Module.finrank ℝ H; let V := vectorSpan ℝ (Set.range σ.points)
  let pts : Fin ((d - 1) + 1) → V := fun k ↦ ⟨σ.points k - σ.points 0,
    vsub_mem_vectorSpan ℝ (Set.mem_range_self k) (Set.mem_range_self 0)⟩
  let A := Set.range pts; have hA_ne : A.Nonempty := ⟨pts 0, ⟨0, rfl⟩⟩
  have hA_bdd : Bornology.IsBounded A := (Set.finite_range pts).isBounded
  let c' := Metric.circumcenter hA_ne hA_bdd; let R := Metric.circumradius A c'
  have hdiam_le : Metric.diam A ≤ D := Metric.diam_le_of_forall_dist_le hD_nn <| by
    rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩
    rw [dist_eq_norm, show ‖pts j - pts k‖ = dist (σ.points j) (σ.points k) by
      rw [dist_eq_norm]; change ‖(pts j : H) - (pts k : H)‖ = _; congr 1; dsimp [pts]; abel]
    exact (Metric.dist_le_diam_of_mem (isBounded_convexHull.mpr (Set.finite_range _).isBounded)
      (σ.point_mem_closedSimplex j) (σ.point_mem_closedSimplex k)).trans hD
  have hR_sq : R ^ 2 ≤ ((d : ℝ) - 1) / (2 * (d : ℝ)) * D ^ 2 := by
    have hj := Metric.jung_sq_le hA_ne hA_bdd
    have hV : Module.finrank ℝ V = d - 1 := by
      simpa [V, d] using σ.independent.finrank_vectorSpan (Fintype.card_fin _)
    rw [hV, Nat.cast_sub hd, Nat.cast_one, sub_add_cancel] at hj
    rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity : (0 : ℝ) < 2 * d)]
    nlinarith [pow_le_pow_left₀ Metric.diam_nonneg hdiam_le 2,
      (by exact_mod_cast hd : (1 : ℝ) ≤ d)]
  let c : H := (c' : H) + σ.points 0
  have hvar (y : H) : ∑ k, w k * ‖σ.points k - y‖ ^ 2 =
      ‖z - y‖ ^ 2 + ∑ k, w k * ‖σ.points k - z‖ ^ 2 := by
    have hsub : ∑ k, w k • (σ.points k - z) = 0 := by simp_rw [smul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul, hz_eq, sub_self]
    simp_rw [show ∀ k, w k * ‖σ.points k - y‖ ^ 2 = w k * ‖σ.points k - z‖ ^ 2 +
        2 * ⟪w k • (σ.points k - z), z - y⟫_ℝ + w k * ‖z - y‖ ^ 2 from fun k ↦ by
      rw [show σ.points k - y = (σ.points k - z) + (z - y) by abel, norm_add_sq_real,
        real_inner_smul_left]; ring, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner,
      hsub, inner_zero_left, mul_zero, add_zero, ← Finset.sum_mul, hw_sum, one_mul]; ring
  have hsum_c : ∑ k, w k * ‖σ.points k - c‖ ^ 2 ≤ R ^ 2 :=
    (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ((show ‖σ.points k - c‖ =
      dist c' (pts k) by rw [dist_eq_norm, norm_sub_rev]; change ‖c - σ.points k‖ =
        ‖(c' : H) - (pts k : H)‖; congr 1; dsimp [c, pts]; abel) ▸
      pow_le_pow_left₀ dist_nonneg (Metric.dist_le_circumradius hA_bdd ⟨k, rfl⟩ c') 2)
      (hw_nn k)).trans_eq (by rw [← Finset.sum_mul, hw_sum, one_mul])
  exact ⟨w, hw_nn, hw_sum, hz_eq, by
    have hvar0 := hvar 0; simp only [sub_zero] at hvar0; linarith [hvar c, sq_nonneg ‖z - c‖]⟩

/-- Theorem 12 (`\label{thm:main}`, generalized without circumcenter-in-simplex and valid for all
`1 ≤ n` and `1 ≤ d`): edgewise `n`-subdivision + radial projection yields
`(1 / (1 + ε_n)) • closedBall 0 1 ⊆ convexHull ℝ X_n` where
`(1 + ε_n)² = 1 + ((d - 1) / (2 d)) D_n² (1 + ε)²`. -/
theorem edgewiseProjectedNet_smul_closedBall_subset [FiniteDimensional ℝ H]
    {X : Set H} {ε : ℝ} (hd : 1 ≤ Module.finrank ℝ H) (hX_sub : X ⊆ sphere (0 : H) 1)
    (hX_closed : IsClosed (convexHull ℝ X)) (hX_approx : IsInnerApprox (closedBall (0 : H) 1) X ε)
    {ℱ : Set (Affine.Simplex ℝ H (Module.finrank ℝ H - 1))}
    (hℱ_nz : ∀ s ∈ ℱ, (0 : H) ∉ s.closedSimplex)
    (hℱ_cov : frontier (convexHull ℝ X) ⊆ ⋃ s ∈ ℱ, s.closedSimplex)
    {n : ℕ} (hn : 1 ≤ n) {D_n ε_n : ℝ} (hD_nn : 0 ≤ D_n)
    (hD_bound : ∀ s ∈ ℱ, ∀ χ : Fin (Module.finrank ℝ H - 1) → Fin n,
      Metric.diam (s.edgewiseSubsimplex hn χ).closedSimplex ≤ D_n)
    (hε_n_nn : 0 ≤ ε_n)
    (hε_n_eq : (1 + ε_n) ^ 2 = 1 +
      ((Module.finrank ℝ H : ℝ) - 1) / (2 * (Module.finrank ℝ H : ℝ)) * D_n ^ 2 * (1 + ε) ^ 2) :
    (1 / (1 + ε_n) : ℝ) • closedBall (0 : H) 1 ⊆ convexHull ℝ (edgewiseProjectedNet ℱ hn) := by
  let X_n := edgewiseProjectedNet ℱ hn; have hε := hX_approx.pos
  obtain ⟨R, hR⟩ := (isBounded_convexHull.mpr (isBounded_closedBall.subset
    (hX_sub.trans sphere_subset_closedBall))).subset_closedBall (0 : H)
  have hsphere_scale (u : H) (hu : u ∈ sphere (0 : H) 1) :
      ∃ α : ℝ, 1 / (1 + ε_n) ≤ α ∧ α • u ∈ convexHull ℝ X_n := by
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    let T : Set ℝ := { t : ℝ | 0 ≤ t ∧ t • u ∈ convexHull ℝ X }
    have hT_mem : 1 / (1 + ε) ∈ T := ⟨by positivity,
      hX_approx.smul_subset (Set.smul_mem_smul_set (sphere_subset_closedBall hu))⟩
    have hT_bdd : BddAbove T := ⟨max R 0, fun t ⟨ht, htu⟩ ↦ by
      simpa [norm_smul, Real.norm_of_nonneg ht, hu_norm] using
        (mem_closedBall_zero_iff.mp (hR htu)).trans (le_max_left R 0)⟩
    let t₀ := sSup T; have ht₀_ge : 1 / (1 + ε) ≤ t₀ := le_csSup hT_bdd hT_mem
    have ht₀_pos : 0 < t₀ := lt_of_lt_of_le (by positivity) ht₀_ge
    have ht₀_front : t₀ • u ∈ frontier (convexHull ℝ X) := by
      rw [frontier_eq_closure_inter_closure, hX_closed.closure_eq]
      refine ⟨((isClosed_Ici.inter (hX_closed.preimage (continuous_id.smul
          continuous_const))).csSup_mem ⟨_, hT_mem⟩ hT_bdd).2,
        mem_closure_iff_seq_limit.mpr ⟨fun m : ℕ ↦ (t₀ + 1 / (m + 1 : ℝ)) • u, fun m hm ↦
          not_le_of_gt (lt_add_of_pos_right t₀ (by positivity))
            (le_csSup hT_bdd ⟨by positivity, hm⟩), by
          simpa using (tendsto_const_nhds.add
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).smul_const u⟩⟩
    obtain ⟨s, hs, hzs⟩ := Set.mem_iUnion₂.mp (hℱ_cov ht₀_front)
    obtain ⟨χ, hzσ⟩ :=
      Set.mem_iUnion.mp ((s.iUnion_edgewiseSubsimplex_closedSimplex hn).symm ▸ hzs)
    let σ := s.edgewiseSubsimplex hn χ
    obtain ⟨w, hw_nn, hw_sum, hz_eq, hvar⟩ :=
      variance_jung_simplex_bound hd σ hzσ hD_nn (hD_bound s hs χ)
    have hz_norm : ‖t₀ • u‖ = t₀ := by simp [norm_smul, Real.norm_of_nonneg ht₀_pos.le, hu_norm]
    let S_w : ℝ := ∑ k, w k * ‖σ.points k‖
    have hSw_pos : 0 < S_w := lt_of_lt_of_le ht₀_pos <|
      (hz_norm.symm.trans (by rw [hz_eq])).trans_le ((norm_sum_le _ _).trans_eq
        (Finset.sum_congr rfl fun k _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hw_nn k)]))
    have hSw_sq : S_w ^ 2 ≤ ∑ k, w k * ‖σ.points k‖ ^ 2 := by
      simpa only [← mul_assoc, mul_pow, Real.mul_self_sqrt (hw_nn _), Real.sq_sqrt (hw_nn _),
        hw_sum, one_mul] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun k ↦ Real.sqrt (w k)) (fun k ↦ Real.sqrt (w k) * ‖σ.points k‖)
    have hα_ge : 1 / (1 + ε_n) ≤ t₀ / S_w := by
      have hd1 : (1 : ℝ) ≤ Module.finrank ℝ H := by exact_mod_cast hd
      let c := ((Module.finrank ℝ H : ℝ) - 1) / (2 * Module.finrank ℝ H) * D_n ^ 2
      have hc : c ≤ c * (t₀ * (1 + ε)) ^ 2 := le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ ((div_le_iff₀ (by positivity : (0 : ℝ) < 1 + ε)).mp ht₀_ge))
      have hSw_le : S_w ≤ t₀ * (1 + ε_n) := (sq_le_sq₀ hSw_pos.le (by positivity)).mp <| by
        rw [hz_norm] at hvar
        nlinarith [show c * (t₀ * (1 + ε)) ^ 2 = ((1 + ε_n) ^ 2 - 1) * t₀ ^ 2 by
          rw [hε_n_eq]; dsimp [c]; ring]
      exact (div_le_div_iff₀ (by linarith) hSw_pos).mpr (by linarith)
    let lam (k) : ℝ := w k * ‖σ.points k‖ / S_w
    have hcomb : ∑ k, lam k • (‖σ.points k‖⁻¹ • σ.points k) = (t₀ / S_w) • u := by
      have hterm (k) : lam k • (‖σ.points k‖⁻¹ • σ.points k) = (S_w⁻¹ * w k) • σ.points k := by
        have := norm_ne_zero_iff.mpr fun h0 ↦ hℱ_nz s hs (h0 ▸
          s.edgewiseSubsimplex_closedSimplex_subset hn χ (σ.point_mem_closedSimplex k))
        rw [smul_smul]; dsimp [lam]; congr 1; field_simp
      simp_rw [hterm, ← smul_smul, ← Finset.smul_sum, hz_eq, smul_smul, div_eq_inv_mul]
    exact ⟨t₀ / S_w, hα_ge, hcomb ▸ (convex_convexHull ℝ X_n).sum_mem
      (fun k _ ↦ div_nonneg (mul_nonneg (hw_nn k) (norm_nonneg _)) hSw_pos.le)
      (by dsimp [lam]; rw [← Finset.sum_div, div_self hSw_pos.ne'])
      fun k _ ↦ subset_convexHull ℝ X_n ⟨s, hs, χ, k, rfl⟩⟩
  have hnt : Nontrivial H := not_subsingleton_iff_nontrivial.mp fun h ↦ by
    have : Module.finrank ℝ H = 0 := Module.finrank_zero_iff.mpr h; omega
  rintro _ ⟨y, hy, rfl⟩
  classical
  rw [mem_closedBall_zero_iff] at hy
  let u : H := if y = 0 then (unitSphere_nonempty (H := H)).choose else ‖y‖⁻¹ • y
  have hu : u ∈ sphere (0 : H) 1 := by
    dsimp [u]; split_ifs with hy0
    exacts [(unitSphere_nonempty (H := H)).choose_spec,
      mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hy0)]
  obtain ⟨α₁, hα₁, hm₁⟩ := hsphere_scale u hu
  obtain ⟨α₂, hα₂, hm₂⟩ := hsphere_scale (-u) (by simpa using hu)
  let c : ℝ := ‖y‖ / (1 + ε_n); let t : ℝ := (c + α₂) / (α₁ + α₂)
  have hα₁_pos : 0 < α₁ := lt_of_lt_of_le (by positivity) hα₁
  have hα₂_pos : 0 < α₂ := lt_of_lt_of_le (by positivity) hα₂
  have hc_le : c ≤ α₁ := (div_le_div_of_nonneg_right hy (by linarith)).trans hα₁
  have heq : (1 / (1 + ε_n) : ℝ) • y = t • (α₁ • u) + (1 - t) • (α₂ • (-u)) := by
    simp only [smul_smul, smul_neg, ← sub_eq_add_neg, ← sub_smul,
      show t * α₁ - (1 - t) * α₂ = c by dsimp [t]; field_simp; ring]; dsimp [u]
    split_ifs with hy0
    · subst hy0; simp [c]
    · have hyn := (norm_pos_iff.mpr hy0).ne'; rw [smul_smul]; congr 1; dsimp [c]; field_simp
  change (1 / (1 + ε_n) : ℝ) • y ∈ convexHull ℝ X_n
  exact heq ▸ (convex_convexHull ℝ X_n) hm₁ hm₂ (by positivity)
    (sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))) (add_sub_cancel _ _)

/-- Packaged `IsInnerApprox` form of Theorem 12 when `0 < ε_n`. -/
theorem isInnerApprox_edgewiseProjectedNet [FiniteDimensional ℝ H]
    {X : Set H} {ε : ℝ} (hd : 1 ≤ Module.finrank ℝ H) (hX_sub : X ⊆ sphere (0 : H) 1)
    (hX_closed : IsClosed (convexHull ℝ X)) (hX_approx : IsInnerApprox (closedBall (0 : H) 1) X ε)
    {ℱ : Set (Affine.Simplex ℝ H (Module.finrank ℝ H - 1))}
    (hℱ_front : ∀ s ∈ ℱ, s.closedSimplex ⊆ frontier (convexHull ℝ X))
    (hℱ_cov : frontier (convexHull ℝ X) ⊆ ⋃ s ∈ ℱ, s.closedSimplex)
    {n : ℕ} (hn : 1 ≤ n) {D_n ε_n : ℝ} (hD_nn : 0 ≤ D_n)
    (hD_bound : ∀ s ∈ ℱ, ∀ χ : Fin (Module.finrank ℝ H - 1) → Fin n,
      Metric.diam (s.edgewiseSubsimplex hn χ).closedSimplex ≤ D_n)
    (hε_n_pos : 0 < ε_n)
    (hε_n_eq : (1 + ε_n) ^ 2 = 1 +
      ((Module.finrank ℝ H : ℝ) - 1) / (2 * (Module.finrank ℝ H : ℝ)) * D_n ^ 2 * (1 + ε) ^ 2) :
    IsInnerApprox (closedBall (0 : H) 1) (edgewiseProjectedNet ℱ hn) ε_n ∧
      edgewiseProjectedNet ℱ hn ⊆ sphere (0 : H) 1 := by
  have hℱ_nz : ∀ s ∈ ℱ, (0 : H) ∉ s.closedSimplex := fun s hs h0 ↦ by
    linarith [one_div_one_add_le_norm_of_mem_frontier hX_approx (hℱ_front s hs h0),
      norm_zero (E := H), div_pos one_pos (add_pos one_pos hX_approx.pos)]
  exact ⟨⟨hε_n_pos, by
      simpa only [one_div] using edgewiseProjectedNet_smul_closedBall_subset hd hX_sub hX_closed
        hX_approx hℱ_nz hℱ_cov hn hD_nn hD_bound hε_n_pos.le hε_n_eq⟩,
    edgewiseProjectedNet_subset_sphere hℱ_nz hn⟩
end

/-! ### 5. Aubrun–Szarek Lemma 9.2 and explicit separable pure-state `ε`-nets -/

/-- Frobenius norm of a multi-factor Kronecker product equals the product of the factor norms. -/
theorem frobenius_norm_piKronecker {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (M : ∀ i, Matrix (α i) (α i) ℂ) :
    ‖Matrix.piKronecker M‖ = ∏ i, ‖M i‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).mp <| by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq, ← Finset.prod_pow]
    simp_rw [Matrix.piKronecker_apply, Complex.normSq_eq_norm_sq, norm_prod]
    rw [← Fintype.sum_prod_type', Fintype.sum_equiv ⟨fun p i ↦ (p.1 i, p.2 i),
        fun q ↦ (fun i ↦ (q i).1, fun i ↦ (q i).2), fun _ ↦ rfl, fun _ ↦ rfl⟩ _
        (fun q ↦ ∏ i, ‖M i (q i).1 (q i).2‖ ^ 2) fun _ ↦ (Finset.prod_pow _ _ _).symm,
      ← Fintype.prod_sum fun i (p : α i × α i) ↦ ‖M i p.1 p.2‖ ^ 2]
    exact Finset.prod_congr rfl fun i _ ↦ by
      simp_rw [Fintype.sum_prod_type, Matrix.frobenius_norm_sq_eq_sum_normSq,
        Complex.normSq_eq_norm_sq]

/-- Aubrun–Szarek Lemma 9.2: for unit vectors `u, v : m → ℂ`,
`‖pureProjector u - pureProjector v‖ ≤ √2 * √(∑ x, ‖u x - v x‖²)`. -/
theorem norm_pureProjector_sub_le {m : Type*} [Fintype m] {u v : m → ℂ}
    (hu : ∑ x, ‖u x‖ ^ 2 = 1) (hv : ∑ x, ‖v x‖ ^ 2 = 1) :
    ‖pureProjector u - pureProjector v‖ ≤ Real.sqrt 2 * Real.sqrt (∑ x, ‖u x - v x‖ ^ 2) := by
  let z : ℂ := ∑ x, star (u x) * v x
  have hinner_proj : ⟪pureProjector u, pureProjector v⟫_ℂ = ((Complex.normSq z : ℝ) : ℂ) := by
    rw [Matrix.frobenius_inner_eq_sum_conj_mul, ← Complex.mul_conj, ← RCLike.star_def,
      show star z = ∑ y : m, u y * star (v y) by simp [z, mul_comm], Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    simp only [pureProjector_apply, RCLike.star_def, map_mul, starRingEnd_self_apply]; ring
  have hproj_sq : ‖pureProjector u - pureProjector v‖ ^ 2 = 2 * (1 - ‖z‖ ^ 2) := by
    have hsub := @norm_sub_sq ℂ (Matrix m m ℂ) _ _ _ (pureProjector u) (pureProjector v)
    rw [frobenius_norm_pureProjector u, frobenius_norm_pureProjector v, hu, hv, hinner_proj,
      RCLike.re_to_complex, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at hsub; linarith
  have hvec_sq : ∑ x : m, ‖u x - v x‖ ^ 2 = 2 * (1 - z.re) := by
    have hterm (x : m) :
        ‖u x - v x‖ ^ 2 = ‖u x‖ ^ 2 + ‖v x‖ ^ 2 - 2 * (star (u x) * v x).re := by
      simp_rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hu, hv,
      ← Complex.re_sum]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
    rw [mul_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), hproj_sq, hvec_sq]
    nlinarith [Complex.re_le_norm z, norm_nonneg z]

/-- Multi-factor Kronecker product Lipschitz bound in Frobenius norm for contractions. -/
theorem norm_piKronecker_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (A B : ∀ i, Matrix (α i) (α i) ℂ) (hA : ∀ i, ‖A i‖ ≤ 1)
    (hB : ∀ i, ‖B i‖ ≤ 1) :
    ‖Matrix.piKronecker A - Matrix.piKronecker B‖ ≤ ∑ i, ‖A i - B i‖ := by
  let H : Finset ι → ∀ i, Matrix (α i) (α i) ℂ := fun s i ↦ if i ∈ s then A i else B i
  have hind (s : Finset ι) :
      ‖Matrix.piKronecker (H s) - Matrix.piKronecker B‖ ≤ ∑ i ∈ s, ‖A i - B i‖ := by
    induction s using Finset.induction_on with
    | empty => simp [show H ∅ = B from funext fun _ ↦ by simp [H]]
    | @insert i s hi ih =>
      have hdiff : Matrix.piKronecker (H (insert i s)) - Matrix.piKronecker (H s) =
          Matrix.piKronecker (Function.update (H s) i (A i - B i)) := by
        ext σ τ; simp only [Matrix.sub_apply, Matrix.piKronecker_apply]
        rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, Fintype.prod_eq_mul_prod_subtype_ne _ i,
          Fintype.prod_eq_mul_prod_subtype_ne _ i]
        have hprod (f : ∀ k, Matrix (α k) (α k) ℂ) (hf : ∀ j ≠ i, f j = H s j) :
            (∏ j : {x // x ≠ i}, f j.1 (σ j.1) (τ j.1)) =
              ∏ j : {x // x ≠ i}, H s j.1 (σ j.1) (τ j.1) :=
          Fintype.prod_congr _ _ fun j ↦ by rw [hf j.1 j.2]
        rw [hprod _ (fun j hj ↦ by simp [H, hj]),
          hprod (Function.update (H s) i (A i - B i)) (fun j hj ↦ Function.update_of_ne hj _ _),
          show H (insert i s) i = A i by simp [H], show H s i = B i by simp [H, hi],
          Function.update_self, Matrix.sub_apply]; ring
      rw [Finset.sum_insert hi]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (Matrix.piKronecker (H s)) _).trans
        (add_le_add ?_ ih)
      rw [hdiff, frobenius_norm_piKronecker, Fintype.prod_eq_mul_prod_subtype_ne _ i,
        Function.update_self]
      exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
        fun j _ ↦ by
          rw [Function.update_of_ne j.2]; dsimp [H]; split_ifs <;> [exact hA j.1; exact hB j.1])
  simpa only [show H Finset.univ = A from funext fun _ ↦ by simp [H]] using hind Finset.univ

private def blockPiEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → Type*)
    (P : Finpartition (Finset.univ : Finset ι)) :
    (∀ i : ι, α i) ≃ ∀ B : P.parts, ∀ i : B.1, α i :=
  ⟨fun x _ i ↦ x i.1, fun y i ↦ y ⟨P.part i, P.part_mem.mpr (Finset.mem_univ i)⟩
    ⟨i, P.mem_part (Finset.mem_univ i)⟩, fun _ ↦ rfl, fun _ ↦ by
    funext ⟨_, hB⟩ ⟨_, hi⟩; have := P.part_eq_of_mem hB hi; subst this; rfl⟩

private lemma pureProjector_blockProd_eq_reindex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → Type*) (P : Finpartition (Finset.univ : Finset ι))
    (φ : ∀ B : P.parts, (∀ i : B.1, α i) → ℂ) :
    pureProjector (fun x : ∀ i, α i ↦ ∏ B : P.parts, φ B (fun i ↦ x i.1)) =
      Matrix.reindex (blockPiEquiv α P).symm (blockPiEquiv α P).symm
        (Matrix.piKronecker fun B : P.parts ↦ pureProjector (φ B)) := by
  ext x y; simp only [pureProjector_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, Matrix.piKronecker_apply, star_prod, Finset.prod_mul_distrib]; rfl

/-- Assembling a finite separable pure-state `ε`-net from block sphere `δ`-nets. -/
theorem isSeparablePureNet_of_blockSphereNets {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → Type*) [∀ i, Fintype (α i)] {k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (δ : Finpartition (Finset.univ : Finset ι) → ℝ)
    (hδ_bound : ∀ P : Finpartition (Finset.univ : Finset ι),
      k ≤ P.parts.card → (P.parts.card : ℝ) * (Real.sqrt 2 * δ P) ≤ ε)
    (N : ∀ P : Finpartition (Finset.univ : Finset ι),
      ∀ B : P.parts, Finset ((∀ i : B.1, α i) → ℂ))
    (hN_unit : ∀ P : Finpartition (Finset.univ : Finset ι), k ≤ P.parts.card →
      ∀ (B : P.parts), ∀ φ ∈ N P B, ∑ y, ‖φ y‖ ^ 2 = 1)
    (hN_cov : ∀ P : Finpartition (Finset.univ : Finset ι), k ≤ P.parts.card →
      ∀ (B : P.parts) (φ : (∀ i : B.1, α i) → ℂ), (∑ y, ‖φ y‖ ^ 2 = 1) →
        ∃ φ' ∈ N P B, Real.sqrt (∑ y, ‖φ y - φ' y‖ ^ 2) ≤ δ P) :
    ∃ S : Finset (Matrix (∀ i, α i) (∀ i, α i) ℂ),
      IsSeparablePureNet α k ε (S : Set (Matrix (∀ i, α i) (∀ i, α i) ℂ)) := by
  classical
  let blockProds (P : Finpartition (Finset.univ : Finset ι)) :=
    (Fintype.piFinset fun B : P.parts ↦ N P B).image fun φ ↦
      pureProjector fun x : ∀ i, α i ↦ ∏ B : P.parts, φ B (fun i ↦ x i.1)
  refine ⟨(Finset.univ.filter (k ≤ ·.parts.card)).biUnion blockProds,
    isSeparablePureNet_iff.mpr ⟨hε, fun ρ hρ ↦ ?_, fun ρ hρ ↦ ?_⟩⟩
  · simp only [Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion, exists_prop, blockProds,
      Finset.mem_image, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
    obtain ⟨P, hkP, φ, hφ_mem, rfl⟩ := hρ
    exact mem_kSeparablePureStates_iff.mpr (isKSeparablePure_iff.mpr ⟨P, _, hkP,
      isPartitionProductVec_iff.mpr ⟨φ, fun B ↦ hN_unit P hkP B _ (hφ_mem B), fun _ ↦ rfl⟩, rfl⟩)
  · obtain ⟨P, ψ, hkP, hψ, rfl⟩ := isKSeparablePure_iff.mp (mem_kSeparablePureStates_iff.mp hρ)
    obtain ⟨φ, hφ_norm, hφ_eq⟩ := isPartitionProductVec_iff.mp hψ
    choose φ' hφ'_m hφ'_d using fun B : P.parts ↦ hN_cov P hkP B (φ B) (hφ_norm B)
    refine ⟨pureProjector fun x : ∀ i, α i ↦ ∏ B : P.parts, φ' B (fun i ↦ x i.1),
      Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hkP⟩, Finset.mem_image.mpr ⟨φ', Fintype.mem_piFinset.mpr hφ'_m, rfl⟩⟩), ?_⟩
    let e := (blockPiEquiv α P).symm
    have hre (M : Matrix _ _ ℂ) : ‖Matrix.reindex e e M‖ = ‖M‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        simp only [Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.reindex_apply,
          Matrix.submatrix_apply]
        exact Fintype.sum_equiv e.symm _ _ fun _ ↦ Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
    rw [show ψ = fun x ↦ ∏ B : P.parts, φ B (fun i ↦ x i.1) from funext hφ_eq,
      pureProjector_blockProd_eq_reindex, pureProjector_blockProd_eq_reindex,
      show ∀ M₁ M₂ : Matrix _ _ ℂ, Matrix.reindex e e M₁ - Matrix.reindex e e M₂ =
        Matrix.reindex e e (M₁ - M₂) from fun _ _ ↦ rfl, hre]
    exact (norm_piKronecker_sub_le _ _ (fun B ↦ by rw [frobenius_norm_pureProjector, hφ_norm B])
      (fun B ↦ by rw [frobenius_norm_pureProjector, hN_unit P hkP B _ (hφ'_m B)])).trans <|
      (Finset.sum_le_sum fun B _ ↦ (norm_pureProjector_sub_le (hφ_norm B)
        (hN_unit P hkP B _ (hφ'_m B))).trans
        (mul_le_mul_of_nonneg_left (hφ'_d B) (Real.sqrt_nonneg 2))).trans
        (by simpa [Finset.sum_const, nsmul_eq_mul, Fintype.card_coe] using hδ_bound P hkP)

private def complexPiToRealEuclid (β : Type*) :
    (β → ℂ) ≃ EuclideanSpace ℝ (β × Bool) :=
  ⟨fun φ ↦ WithLp.toLp 2 fun p ↦ if p.2 then (φ p.1).im else (φ p.1).re,
    fun v y ↦ ⟨v (y, false), v (y, true)⟩, fun _ ↦ funext fun _ ↦ Complex.ext rfl rfl,
    fun _ ↦ by ext ⟨_, b⟩; cases b <;> rfl⟩

private lemma norm_sq_complexPiToRealEuclid {β : Type*} [Fintype β] (φ : β → ℂ) :
    ‖complexPiToRealEuclid β φ‖ ^ 2 = ∑ y, ‖φ y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Fintype.sum_bool, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    dsimp [complexPiToRealEuclid]; simp [sq_abs]; ring

/-- Existence of a finite `k`-separable pure-state `ε`-net for every `ε > 0` via
Aubrun–Szarek Lemma 9.2 and Proposition 10 sphere `ε`-nets on each block. -/
theorem exists_finset_isSeparablePureNet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → Type*) [∀ i, Fintype (α i)] (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (Matrix (∀ i, α i) (∀ i, α i) ℂ),
      IsSeparablePureNet α k ε (S : Set (Matrix (∀ i, α i) (∀ i, α i) ℂ)) := by
  classical
  let δ (P : Finpartition (Finset.univ : Finset ι)) : ℝ :=
    ε / (Real.sqrt 2 * max 1 (P.parts.card : ℝ))
  have hδ_bound (P : Finpartition (Finset.univ : Finset ι)) (_ : k ≤ P.parts.card) :
      (P.parts.card : ℝ) * (Real.sqrt 2 * δ P) ≤ ε :=
    (show (P.parts.card : ℝ) * (Real.sqrt 2 * δ P) =
        ((P.parts.card : ℝ) / max 1 (P.parts.card : ℝ)) * ε by
      have := Real.sqrt_pos.mpr zero_lt_two; dsimp [δ]; field_simp) ▸
      mul_le_of_le_one_left hε.le ((div_le_one (by positivity)).mpr (le_max_right 1 _))
  choose X hX_net _ using fun (P : Finpartition (Finset.univ : Finset ι)) (B : P.parts) ↦
    exists_finset_isSphereNet_card_lt (H := EuclideanSpace ℝ ((∀ i : B.1, α i) × Bool))
      (show 0 < δ P by dsimp [δ]; positivity)
  refine isSeparablePureNet_of_blockSphereNets α hε δ hδ_bound
    (fun P B ↦ (X P B).image (complexPiToRealEuclid _).symm)
    (fun P _ B φ hφ ↦ let ⟨v, hvX, hv⟩ := Finset.mem_image.mp hφ; hv ▸ by
      rw [← norm_sq_complexPiToRealEuclid, Equiv.apply_symm_apply,
        mem_sphere_zero_iff_norm.mp ((hX_net P B).subset_sphere hvX), one_pow])
    fun P _ B φ hφ ↦ by
      obtain ⟨w, hwX, hdist⟩ := (hX_net P B).exists_dist_le <| mem_sphere_zero_iff_norm.mpr <| by
        nlinarith [norm_nonneg (complexPiToRealEuclid _ φ), norm_sq_complexPiToRealEuclid φ, hφ]
      exact ⟨(complexPiToRealEuclid _).symm w, Finset.mem_image.mpr ⟨w, hwX, rfl⟩, by
        simpa only [← Pi.sub_apply, show φ - (complexPiToRealEuclid _).symm w =
          (complexPiToRealEuclid _).symm (complexPiToRealEuclid _ φ - w) from
          funext fun _ ↦ Complex.ext rfl rfl, ← norm_sq_complexPiToRealEuclid,
          Equiv.apply_symm_apply, Real.sqrt_sq (norm_nonneg _)]⟩
end Papers.arxiv_2507_17435
