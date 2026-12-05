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

public import Papers.arxiv_2507_22816.DiscreteSpaceTimeBounds
public import Papers.arxiv_2507_22816.RightAndCenterKanBarcodes

/-!
# Regular Hexagon Realization and Direction-Wise Disk Benchmarks

This module formalizes under standard Lean axioms:
1. The regular hexagon $\widehat{M} \subseteq \mathbb{D}^2$ with outward normal directions
   $e^{(2k+1)i\pi/6}$ ($k = 0, \dots, 5$), proving its convexity, o-minimal constructibility,
   exact degree-$0$ angular PHT barcode $[-5\pi/6, 0]$ at $w = e^{i\pi/2}$ (with active height
   filtration interval $[-5\pi/6, -\pi/6]$), and natural isomorphism with the center Kan extension
   of $\mathrm{PHT}_0^\Theta(\mathbb{D}^2)$ from $A_6$ (Example 3.9).
2. Exact direction-wise capped interleaving distances $\pi/6 < 2\pi/6$ in angular coordinates
   $\Theta = [-\pi, 0]$ and the $2\sqrt{2 - \sqrt{3}}$ Euclidean-coordinate bound in $\mathbb{I} =
   [-1, 1]$ for $\mathbb{D}^2$ at $w = e^{i\pi/2}$ (Examples 4.3 & 4.4,
   `\label{ex:disc-direction-bound}` & `\label{ex: disk_eu}`).

## Main declarations

- `Papers.arxiv_2507_22816.hexNormal`, `regularHexagon`, `regularHexagon_subset_unitClosedBall`,
  `convex_regularHexagon`, `isConstructible_regularHexagon`, `hexSouthMidpoint`,
  `phtAngularRegularHexagonNorthIso`, `centerKanPHTAngularDiskNorth_iso_regularHexagon`:
  regular hexagon $\widehat{M}$ and its agreement with the center Kan extension on $\mathbb{D}^2$.
- `Papers.arxiv_2507_22816.diskLeftKanBenchmarkInterleaving`,
  `diskCenterKanBenchmarkInterleaving`, `cappedInterleavingDist_phtAngular_disk_north_leftKan_eq`,
  `cappedInterleavingDist_phtAngular_disk_north_centerKan_eq`,
  `cappedInterleavingDist_phtAngular_disk_north_rightKan_eq`,
  `cappedInterleavingDist_phtAngular_disk_north_strictKan_eq_top`: exact angular interleaving
  distances on $\mathbb{D}^2$ at $w = e^{i\pi/2}$.
- `Papers.arxiv_2507_22816.cappedInterleavingDist_phtUnitHeight_disk_north_kan_le`: Euclidean
  height $2\sqrt{2 - \sqrt{3}}$ interleaving bound on $\mathbb{D}^2$ at $w = e^{i\pi/2}$.

## Source correspondence

- Section 3.3, Example 3.9 (`\label{ex:Kan-disc}`, lines 723–728): `hexNormal`,
  `regularHexagon`, `isConstructible_regularHexagon`, `phtAngularRegularHexagonNorthIso`,
  `centerKanPHTAngularDiskNorth_iso_regularHexagon`.
- Section 4.1, Examples 4.3 & 4.4 (`\label{ex:disc-direction-bound}`,
  lines 830–838): `cappedInterleavingDist_phtAngular_disk_north_leftKan_eq`,
  `cappedInterleavingDist_phtAngular_disk_north_centerKan_eq`,
  `cappedInterleavingDist_phtAngular_disk_north_rightKan_eq`,
  `cappedInterleavingDist_phtAngular_disk_north_strictKan_eq_top`,
  `cappedInterleavingDist_phtUnitHeight_disk_north_kan_le`.

## Formalization Notes

- Section 3.3, Example 3.9 and Section 4.1, Example 4.3
  (`\label{ex:disc-direction-bound}`, `arXiv:2507.22816`): in `CappedSpaceTime` with top-cap
  morphisms at $\sup \Theta = 0$, the capped right Kan extension on $\mathbb{D}^2$ equals
  $[-\pi, 0]$ and has exact capped interleaving distance `0` from
  $\mathrm{PHT}_0^\Theta(\mathbb{D}^2)(e^{i\pi/2})$
  (`cappedInterleavingDist_phtAngular_disk_north_rightKan_eq`), whereas the capped left and center
  Kan extensions have exact distance $\pi/6$, and the strict top-uncapped right/center Kan modules
  supported on $[-\pi, -\pi/6]$ have capped interleaving distance `⊤`
  (`cappedInterleavingDist_phtAngular_disk_north_strictKan_eq_top`).
-/

public section

open CategoryTheory
open scoped NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2507_22816

noncomputable section

universe u

/-! ### Section 1: Regular Hexagon $\widehat{M}$ and Center Kan Realization (Example 3.9) -/

/-- Outward unit normal direction `e^{(2k + 1)iπ/6} ∈ 𝕊¹` (`k = 0, ..., 5`) of the regular
hexagon `regularHexagon`. -/
def hexNormal (k : Fin 6) : SphereDir 2 :=
  circleDir ((2 * (k : ℝ) + 1) * Real.pi / 6)

/-- Definitional unfolding of `hexNormal`. -/
lemma hexNormal_def (k : Fin 6) :
    hexNormal k = circleDir ((2 * (k : ℝ) + 1) * Real.pi / 6) := by rfl

/-- Regular hexagon $\widehat{M} \subseteq \mathbb{R}^2$ inscribed in the unit circle with outward
normals `hexNormal k` (`k = 0, ..., 5`) and apothem `cos(π / 6) = √3 / 2`. -/
def regularHexagon : Set (Euclid 2) :=
  {x | ∀ k : Fin 6, heightFun (hexNormal k : Euclid 2) x ≤ Real.cos (Real.pi / 6)}

/-- Definitional unfolding of `regularHexagon`. -/
lemma regularHexagon_def :
    regularHexagon =
      {x | ∀ k : Fin 6, heightFun (hexNormal k : Euclid 2) x ≤ Real.cos (Real.pi / 6)} := by rfl

/-- Membership characterization for `regularHexagon`. -/
@[simp, grind =] lemma mem_regularHexagon_iff {x : Euclid 2} :
    x ∈ regularHexagon ↔
      ∀ k : Fin 6, heightFun (hexNormal k : Euclid 2) x ≤ Real.cos (Real.pi / 6) := by rfl

/-- At `k = 1`, `hexNormal 1` coincides with `northDir = e^{iπ/2}`. -/
lemma hexNormal_one_eq_northDir : hexNormal 1 = northDir := by
  rw [hexNormal_def, northDir_def, Fin.val_one, Nat.cast_one]
  congr 1; ring

/-- At `k = 4`, `hexNormal 4` coincides with `southDir = e^{-iπ/2}`. -/
lemma hexNormal_four_eq_southDir : hexNormal 4 = southDir := by
  rw [hexNormal_def, southDir_def, show ((4 : Fin 6) : ℝ) = 4 from rfl,
    show (2 * 4 + 1) * Real.pi / 6 = -Real.pi / 2 + 2 * Real.pi by ring, circleDir_add_two_pi]

private lemma hexNormal_zero_coords :
    WithLp.ofLp (hexNormal 0 : Euclid 2) 0 = Real.sqrt 3 / 2 ∧
      WithLp.ofLp (hexNormal 0 : Euclid 2) 1 = 1 / 2 := by
  have h0 : hexNormal 0 = circleDir (Real.pi / 6) := by
    rw [hexNormal_def, Fin.val_zero, Nat.cast_zero]; congr 1; ring
  rw [h0]
  exact ⟨by simp [Real.cos_pi_div_six], by simp [Real.sin_pi_div_six]⟩

private lemma hexNormal_two_coords :
    WithLp.ofLp (hexNormal 2 : Euclid 2) 0 = -Real.sqrt 3 / 2 ∧
      WithLp.ofLp (hexNormal 2 : Euclid 2) 1 = 1 / 2 := by
  have h2 : hexNormal 2 = circleDir (Real.pi - Real.pi / 6) := by
    rw [hexNormal_def, show ((2 : Fin 6) : ℝ) = 2 from rfl]; congr 1; ring
  rw [h2]
  refine ⟨?_, ?_⟩
  · simp [Real.cos_pi_sub, Real.cos_pi_div_six]; ring
  · simp [Real.sin_pi_sub, Real.sin_pi_div_six]

private lemma hexNormal_three_coords :
    WithLp.ofLp (hexNormal 3 : Euclid 2) 0 = -Real.sqrt 3 / 2 ∧
      WithLp.ofLp (hexNormal 3 : Euclid 2) 1 = -1 / 2 := by
  have h3 : hexNormal 3 = circleDir (-(Real.pi - Real.pi / 6)) := by
    rw [hexNormal_def, show ((3 : Fin 6) : ℝ) = 3 from rfl,
      show (2 * 3 + 1) * Real.pi / 6 = -(Real.pi - Real.pi / 6) + 2 * Real.pi by ring,
      circleDir_add_two_pi]
  rw [h3]
  refine ⟨?_, ?_⟩
  · simp [Real.cos_pi_div_six]; ring
  · simp [Real.sin_pi_div_six]; ring

private lemma hexNormal_five_coords :
    WithLp.ofLp (hexNormal 5 : Euclid 2) 0 = Real.sqrt 3 / 2 ∧
      WithLp.ofLp (hexNormal 5 : Euclid 2) 1 = -1 / 2 := by
  have h5 : hexNormal 5 = circleDir (-(Real.pi / 6)) := by
    rw [hexNormal_def, show ((5 : Fin 6) : ℝ) = 5 from rfl,
      show (2 * 5 + 1) * Real.pi / 6 = -(Real.pi / 6) + 2 * Real.pi by ring,
      circleDir_add_two_pi]
  rw [h5]
  refine ⟨?_, ?_⟩
  · simp [Real.cos_neg, Real.cos_pi_div_six]
  · simp [Real.sin_neg, Real.sin_pi_div_six]; ring

/-- The regular hexagon $\widehat{M}$ is contained in the closed unit disk $\mathbb{D}^2$. -/
theorem regularHexagon_subset_unitClosedBall : regularHexagon ⊆ unitClosedBall 2 := by
  intro x hx
  rw [mem_unitClosedBall_iff]
  have hsq_le : ‖x‖ ^ 2 ≤ 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    let a : ℝ := WithLp.ofLp x 0
    let b : ℝ := WithLp.ofLp x 1
    change a ^ 2 + b ^ 2 ≤ 1
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
    have h3 := hx 3; have h4 := hx 4; have h5 := hx 5
    rw [heightFun_apply, PiLp.inner_apply, Fin.sum_univ_two] at h0 h1 h2 h3 h4 h5
    simp only [RCLike.inner_apply, conj_trivial, Real.cos_pi_div_six] at h0 h1 h2 h3 h4 h5
    rw [hexNormal_zero_coords.1, hexNormal_zero_coords.2] at h0
    rw [hexNormal_one_eq_northDir, northDir_eq_stdSphereDirY, stdSphereDirY_apply_zero,
      stdSphereDirY_apply_one] at h1
    rw [hexNormal_two_coords.1, hexNormal_two_coords.2] at h2
    rw [hexNormal_three_coords.1, hexNormal_three_coords.2] at h3
    rw [hexNormal_four_eq_southDir, southDir_coe_eq_neg_northDir, northDir_eq_stdSphereDirY,
      PiLp.neg_apply, PiLp.neg_apply, stdSphereDirY_apply_zero, stdSphereDirY_apply_one] at h4
    rw [hexNormal_five_coords.1, hexNormal_five_coords.2] at h5
    have hsqrt : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
  nlinarith [norm_nonneg x]

/-- The regular hexagon $\widehat{M}$ is convex in $\mathbb{R}^2$. -/
theorem convex_regularHexagon : Convex ℝ regularHexagon := by
  intro x hx y hy a b ha hb hab k
  rw [heightFun_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  calc
    a * ⟪x, (hexNormal k : Euclid 2)⟫ + b * ⟪y, (hexNormal k : Euclid 2)⟫
      ≤ a * Real.cos (Real.pi / 6) + b * Real.cos (Real.pi / 6) :=
        add_le_add (mul_le_mul_of_nonneg_left (hx k) ha) (mul_le_mul_of_nonneg_left (hy k) hb)
    _ = Real.cos (Real.pi / 6) := by rw [← add_mul, hab, one_mul]

/-- The regular hexagon $\widehat{M}$ is constructible in every o-minimal structure $D$
(including `Real.semialgebraicOMinimalStructure`). -/
theorem isConstructible_regularHexagon (D : Real.OMinimalStructure) :
    IsConstructible D regularHexagon := by
  have heq : regularHexagon =
      ⋂ k : Fin 6,
        {x : Euclid 2 | heightFun (hexNormal k : Euclid 2) x ≤ Real.cos (Real.pi / 6)} := by
    ext x; simp [mem_regularHexagon_iff]
  refine ⟨?_, ?_⟩
  · have h0 := isDefinableEuclid_heightHalfspace D (hexNormal 0 : Euclid 2) (Real.cos (Real.pi / 6))
    have h1 := isDefinableEuclid_heightHalfspace D (hexNormal 1 : Euclid 2) (Real.cos (Real.pi / 6))
    have h2 := isDefinableEuclid_heightHalfspace D (hexNormal 2 : Euclid 2) (Real.cos (Real.pi / 6))
    have h3 := isDefinableEuclid_heightHalfspace D (hexNormal 3 : Euclid 2) (Real.cos (Real.pi / 6))
    have h4 := isDefinableEuclid_heightHalfspace D (hexNormal 4 : Euclid 2) (Real.cos (Real.pi / 6))
    have h5 := isDefinableEuclid_heightHalfspace D (hexNormal 5 : Euclid 2) (Real.cos (Real.pi / 6))
    have hfin := ((h0.inter h1).inter (h2.inter h3)).inter (h4.inter h5)
    have hset :
        ((({x | heightFun (hexNormal 0 : Euclid 2) x ≤ Real.cos (Real.pi / 6)} ∩
            {x | heightFun (hexNormal 1 : Euclid 2) x ≤ Real.cos (Real.pi / 6)}) ∩
          ({x | heightFun (hexNormal 2 : Euclid 2) x ≤ Real.cos (Real.pi / 6)} ∩
            {x | heightFun (hexNormal 3 : Euclid 2) x ≤ Real.cos (Real.pi / 6)})) ∩
         ({x | heightFun (hexNormal 4 : Euclid 2) x ≤ Real.cos (Real.pi / 6)} ∩
            {x | heightFun (hexNormal 5 : Euclid 2) x ≤ Real.cos (Real.pi / 6)})) =
          regularHexagon := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_regularHexagon_iff, Fin.forall_fin_succ,
        Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.forall_iff, and_true]
      tauto
    rwa [← hset]
  · have hclosed : IsClosed regularHexagon := by
      rw [heq]
      exact isClosed_iInter fun k ↦ isClosed_le (continuous_heightFun _) continuous_const
    exact (isCompact_unitClosedBall 2).of_isClosed_subset hclosed
      regularHexagon_subset_unitClosedBall

/-- Midpoint `(0, -√3 / 2)` of the bottom horizontal edge of `regularHexagon`. -/
def hexSouthMidpoint : Euclid 2 :=
  (-Real.cos (Real.pi / 6)) • (northDir : Euclid 2)

/-- Midpoint `(0, √3 / 2)` of the top horizontal edge of `regularHexagon`. -/
def hexNorthMidpoint : Euclid 2 :=
  (Real.cos (Real.pi / 6)) • (northDir : Euclid 2)

/-- `hexSouthMidpoint` belongs to `regularHexagon`. -/
theorem hexSouthMidpoint_mem_regularHexagon : hexSouthMidpoint ∈ regularHexagon := by
  intro k
  rw [hexSouthMidpoint, heightFun_apply, real_inner_smul_left, hexNormal_def, northDir_def,
    inner_circleDir]
  have hcos_nonneg : 0 ≤ Real.cos (Real.pi / 6) := by
    rw [Real.cos_pi_div_six]; positivity
  nlinarith [Real.neg_one_le_cos (Real.pi / 2 - (2 * (k : ℝ) + 1) * Real.pi / 6)]

/-- `hexNorthMidpoint` belongs to `regularHexagon`. -/
theorem hexNorthMidpoint_mem_regularHexagon : hexNorthMidpoint ∈ regularHexagon := by
  intro k
  rw [hexNorthMidpoint, heightFun_apply, real_inner_smul_left, hexNormal_def, northDir_def,
    inner_circleDir]
  have hcos_nonneg : 0 ≤ Real.cos (Real.pi / 6) := by
    rw [Real.cos_pi_div_six]; positivity
  nlinarith [Real.cos_le_one (Real.pi / 2 - (2 * (k : ℝ) + 1) * Real.pi / 6)]

/-- Height of `hexSouthMidpoint` in direction `northDir` equals `cos(-5π / 6) = -√3 / 2`. -/
theorem heightFun_northDir_hexSouthMidpoint :
    heightFun (northDir : Euclid 2) hexSouthMidpoint = Real.cos (-5 * Real.pi / 6) := by
  rw [hexSouthMidpoint, heightFun_apply, real_inner_smul_left, inner_sphereDir_self, mul_one,
    show -5 * Real.pi / 6 = -(5 * Real.pi / 6) by ring, Real.cos_neg,
    show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub]

/-- Height of `hexNorthMidpoint` in direction `northDir` equals `cos(-π / 6) = √3 / 2`. -/
theorem heightFun_northDir_hexNorthMidpoint :
    heightFun (northDir : Euclid 2) hexNorthMidpoint = Real.cos (-Real.pi / 6) := by
  rw [hexNorthMidpoint, heightFun_apply, real_inner_smul_left, inner_sphereDir_self, mul_one,
    show -Real.pi / 6 = -(Real.pi / 6) by ring, Real.cos_neg]

private lemma strictMonoOn_cos_Icc_neg_pi_zero_bm :
    StrictMonoOn Real.cos (Set.Icc (-Real.pi) 0) := by
  intro φ hφ θ hθ hlt
  simpa only [Real.cos_neg] using Real.strictAntiOn_cos
    ⟨by linarith [hθ.2], by linarith [hθ.1]⟩ ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
    (neg_lt_neg hlt)

private lemma cos_le_cos_iff_of_mem_Icc_neg_pi_zero_bm {φ θ : ℝ}
    (hφ : φ ∈ Set.Icc (-Real.pi) 0) (hθ : θ ∈ Set.Icc (-Real.pi) 0) :
    Real.cos φ ≤ Real.cos θ ↔ φ ≤ θ :=
  strictMonoOn_cos_Icc_neg_pi_zero_bm.le_iff_le hφ hθ

/-- For `θ < -5π / 6` in `Θ = [-π, 0]`, the height sublevel set of `regularHexagon` in direction
`northDir` is empty. -/
theorem heightSublevel_regularHexagon_northDir_eq_empty_of_lt {θ : ↥angularInterval}
    (hθ : (θ : ℝ) < -5 * Real.pi / 6) :
    heightSublevel regularHexagon (northDir : Euclid 2) (Real.cos (θ : ℝ)) = ∅ := by
  ext x
  simp only [mem_heightSublevel_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx hle
  have h4 := hx 4
  rw [hexNormal_four_eq_southDir, heightFun_apply, southDir_coe_eq_neg_northDir,
    inner_neg_right, ← heightFun_apply] at h4
  have h56_mem : (-5 * Real.pi / 6 : ℝ) ∈ Set.Icc (-Real.pi) 0 :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos_lt : Real.cos (θ : ℝ) < Real.cos (-5 * Real.pi / 6) :=
    strictMonoOn_cos_Icc_neg_pi_zero_bm θ.2 h56_mem hθ
  have h56_eq : Real.cos (-5 * Real.pi / 6) = -Real.cos (Real.pi / 6) := by
    rw [show -5 * Real.pi / 6 = -(5 * Real.pi / 6) by ring, Real.cos_neg,
      show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub]
  linarith

/-- For `-π / 6 ≤ θ ≤ 0`, the height sublevel set of `regularHexagon` in direction `northDir`
coincides with all of `regularHexagon` (so the active filtration interval before stabilization is
`[-5π/6, -π/6]`). -/
theorem heightSublevel_regularHexagon_northDir_eq_self_of_ge {θ : ↥angularInterval}
    (hθ : -Real.pi / 6 ≤ (θ : ℝ)) :
    heightSublevel regularHexagon (northDir : Euclid 2) (Real.cos (θ : ℝ)) = regularHexagon := by
  ext x
  simp only [mem_heightSublevel_iff, and_iff_left_iff_imp]
  intro hx
  have h1 := hx 1
  rw [hexNormal_one_eq_northDir] at h1
  have h16_mem : (-Real.pi / 6 : ℝ) ∈ Set.Icc (-Real.pi) 0 :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos_le : Real.cos (-Real.pi / 6) ≤ Real.cos (θ : ℝ) :=
    (cos_le_cos_iff_of_mem_Icc_neg_pi_zero_bm h16_mem θ.2).mpr hθ
  rw [show -Real.pi / 6 = -(Real.pi / 6) by ring, Real.cos_neg] at hcos_le
  exact h1.trans hcos_le

/-- Degree-`0` angular PHT of `regularHexagon` at `northDir` is naturally isomorphic to
`intervalModule 𝓀 [-5π/6, 0]`. -/
def phtAngularRegularHexagonNorthIso (𝓀 : Type u) [Field 𝓀] :
    phtAngular 𝓀 regularHexagon 0 northDir ≅
      CategoryTheory.intervalModule 𝓀 angIccNegFivePiDivSixTop := by
  refine isoIntervalModuleOfAugmentation 𝓀 (phtAngular 𝓀 regularHexagon 0 northDir)
    angIccNegFivePiDivSixTop ?_ ?_ ?_
  · intro θ hθ
    have hlt : (θ : ℝ) < -5 * Real.pi / 6 := by
      simpa [mem_angIccNegFivePiDivSixTop] using hθ
    rw [phtAngular_obj]
    exact isZero_singularHomologyVect_of_eq_empty 𝓀
      (heightSublevel_regularHexagon_northDir_eq_empty_of_lt hlt) 0
  · intro θ hθ
    have h56 : -5 * Real.pi / 6 ≤ (θ : ℝ) := mem_angIccNegFivePiDivSixTop.mp hθ
    have h56_mem : (-5 * Real.pi / 6 : ℝ) ∈ Set.Icc (-Real.pi) 0 :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hcos_le : Real.cos (-5 * Real.pi / 6) ≤ Real.cos (θ : ℝ) :=
      (cos_le_cos_iff_of_mem_Icc_neg_pi_zero_bm h56_mem θ.2).mpr h56
    have hne : (heightSublevel regularHexagon (northDir : Euclid 2) (Real.cos (θ : ℝ))).Nonempty :=
      ⟨hexSouthMidpoint, hexSouthMidpoint_mem_regularHexagon,
        by rw [heightFun_northDir_hexSouthMidpoint]; exact hcos_le⟩
    exact convexSingularHomology₀Iso 𝓀 hne
      (convex_heightSublevel convex_regularHexagon (northDir : Euclid 2) (Real.cos (θ : ℝ)))
  · intro _ _ _ _ _
    rw [phtAngular_map]
    exact convexSingularHomology₀Iso_naturality 𝓀 _ _ _ _ _

/-- Agreement between the capped center Kan extension of `phtAngular` on `𝔻²` from `A_6` at
`northDir` and the true angular PHT of the regular hexagon $\widehat{M}$. -/
def centerKanPHTAngularDiskNorth_iso_regularHexagon (𝓀 : Type u) [Field 𝓀] :
    centerKanPHTAngular 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2)
        0 sixthRootSample northDir ≅
      phtAngular 𝓀 regularHexagon 0 northDir :=
  centerKanPHTAngularDiskNorthIso 𝓀 ≪≫ (phtAngularRegularHexagonNorthIso 𝓀).symm

/-! ### Section 2: Exact Angular and Euclidean Disk Direction Benchmarks -/

private lemma isEmpty_cappedInterleaving_of_zero_target_bm {X : Set ℝ} {hX : IsCappedInterval X}
    {C : Type*} [Category* C] [Limits.HasZeroMorphisms C] {U V : ↥X ⥤ C} {δ : ℝ} {hδ : 0 ≤ δ}
    (x₀ : ↥X) (hne : (𝟙 (U.obj x₀) : U.obj x₀ ⟶ U.obj x₀) ≠ 0)
    (hiso : IsIso (U.map (homOfLE ((le_cappedShiftFunctor_obj hX hδ x₀).trans
      (le_cappedShiftFunctor_obj hX hδ ((cappedShiftFunctor hX δ hδ).obj x₀))))))
    (hzero : Limits.IsZero (V.obj ((cappedShiftFunctor hX δ hδ).obj x₀))) :
    IsEmpty (CappedInterleaving hX U V hδ) where
  false I := by
    have hcomp := I.φ_ψ x₀
    rw [hzero.eq_of_tgt (I.φ x₀) 0, Limits.zero_comp] at hcomp
    let f := U.map (homOfLE ((le_cappedShiftFunctor_obj hX hδ x₀).trans
      (le_cappedShiftFunctor_obj hX hδ ((cappedShiftFunctor hX δ hδ).obj x₀))))
    have : IsIso f := hiso
    have h1 : f ≫ inv f = 0 ≫ inv f := congrArg (· ≫ inv f) hcomp.symm
    rw [IsIso.hom_inv_id, Limits.zero_comp] at h1
    exact hne h1

/-- Explicit `(π / 6)`-interleaving on `Θ = [-π, 0]` between `intervalModule 𝓀 Set.univ` and
`intervalModule 𝓀 [-5π/6, 0] ⊞ intervalModule 𝓀 [-5π/6, -π/2)`. -/
def diskLeftKanBenchmarkInterleaving (𝓀 : Type u) [Field 𝓀] :
    CappedInterleaving isCappedInterval_angularInterval
      (CategoryTheory.intervalModule 𝓀 (Set.univ : Set ↥angularInterval))
      (CategoryTheory.intervalModule 𝓀 angIccNegFivePiDivSixTop ⊞
        CategoryTheory.intervalModule 𝓀 angIcoNegFivePiDivSixNegPiDivTwo)
      (by positivity : (0 : ℝ) ≤ Real.pi / 6) := by
  classical
  let hX := isCappedInterval_angularInterval
  let ε := Real.pi / 6
  let hε : 0 ≤ ε := by positivity
  let Tε := cappedShiftFunctor hX ε hε
  let U := CategoryTheory.intervalModule 𝓀 (Set.univ : Set ↥angularInterval)
  let M₁ := CategoryTheory.intervalModule 𝓀 angIccNegFivePiDivSixTop
  let M₂ := CategoryTheory.intervalModule 𝓀 angIcoNegFivePiDivSixNegPiDivTwo
  have hT₁ : ∀ θ : ↥angularInterval, Tε.obj θ ∈ angIccNegFivePiDivSixTop := fun θ ↦ by
    rw [mem_angIccNegFivePiDivSixTop, cappedShiftFunctor_obj_coe, sSup_angularInterval]
    dsimp [ε]
    exact le_min (by linarith [θ.2.1]) (by linarith [Real.pi_pos])
  have hT₂_not : ∀ θ : ↥angularInterval, θ ∈ angIccNegFivePiDivSixTop →
      Tε.obj (Tε.obj θ) ∉ angIcoNegFivePiDivSixNegPiDivTwo := fun θ hθ ↦ by
    rw [mem_angIcoNegFivePiDivSixNegPiDivTwo, not_and_or, not_lt]
    right
    have h56 := mem_angIccNegFivePiDivSixTop.mp hθ
    simp only [Tε, cappedShiftFunctor_obj_coe, sSup_angularInterval]
    rcases le_total ((θ : ℝ) + ε) 0 with h1 | h1
    · rw [min_eq_left h1]
      exact le_min (by dsimp [ε]; linarith) (by linarith [Real.pi_pos])
    · rw [min_eq_right h1, min_eq_right (by dsimp [ε]; linarith [Real.pi_pos])]
      linarith [Real.pi_pos]
  let mkConst {S : Set ↥angularInterval} [S.OrdConnected] {q : ↥angularInterval} (c : 𝓀) :
      (CategoryTheory.intervalModule 𝓀 S).obj q := fun _ ↦ c
  let φ₀ (θ : ↥angularInterval) : U.obj θ ⟶ M₁.obj (Tε.obj θ) :=
    ModuleCat.ofHom
      { toFun := fun g ↦ mkConst (g ⟨Set.mem_univ θ⟩)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  let ψ₀ (θ : ↥angularInterval) : M₁.obj θ ⟶ U.obj (Tε.obj θ) :=
    ModuleCat.ofHom
      { toFun := fun g ↦
          if hθ : θ ∈ angIccNegFivePiDivSixTop then mkConst (g ⟨hθ⟩) else 0
        map_add' := fun a b ↦ by
          by_cases hθ : θ ∈ angIccNegFivePiDivSixTop
          · simp [hθ, mkConst]; rfl
          · simp [hθ]
        map_smul' := fun r a ↦ by
          by_cases hθ : θ ∈ angIccNegFivePiDivSixTop
          · simp [hθ, mkConst]; rfl
          · simp [hθ] }
  refine
    { φ := fun θ ↦ φ₀ θ ≫ (Limits.biprod.inl : M₁ ⟶ M₁ ⊞ M₂).app (Tε.obj θ)
      ψ := fun θ ↦ (Limits.biprod.fst : M₁ ⊞ M₂ ⟶ M₁).app θ ≫ ψ₀ θ
      naturality_φ := fun {θ₁ θ₂} h ↦ ?_
      naturality_ψ := fun {θ₁ θ₂} h ↦ ?_
      φ_ψ := fun θ ↦ ?_
      ψ_φ := fun θ ↦ ?_ }
  · let fT := Tε.map (homOfLE h)
    rw [Category.assoc, ← (Limits.biprod.inl : M₁ ⟶ M₁ ⊞ M₂).naturality fT, ← Category.assoc,
      ← Category.assoc (φ₀ θ₁)]
    refine congrArg (· ≫ (Limits.biprod.inl : M₁ ⟶ M₁ ⊞ M₂).app (Tε.obj θ₂)) ?_
    refine ModuleCat.hom_ext <| LinearMap.ext fun g ↦ funext fun h₂ ↦ ?_
    let g' : (CategoryTheory.intervalModule 𝓀 angIccNegFivePiDivSixTop).obj (Tε.obj θ₁) :=
      fun _ ↦ g ⟨Set.mem_univ θ₁⟩
    change (CategoryTheory.intervalModule 𝓀 (Set.univ : Set ↥angularInterval)).map
      (homOfLE h) g ⟨Set.mem_univ θ₂⟩ =
      (CategoryTheory.intervalModule 𝓀 angIccNegFivePiDivSixTop).map fT g' h₂
    rw [CategoryTheory.intervalModule_map_apply_of_mem _ _ (hT₁ θ₁),
      CategoryTheory.intervalModule_map_apply_of_mem _ _ (Set.mem_univ θ₁)]
  · let fT := Tε.map (homOfLE h)
    rw [← Category.assoc ((M₁ ⊞ M₂).map (homOfLE h)),
      (Limits.biprod.fst : M₁ ⊞ M₂ ⟶ M₁).naturality (homOfLE h), Category.assoc,
      Category.assoc ((Limits.biprod.fst : M₁ ⊞ M₂ ⟶ M₁).app θ₁)]
    refine congrArg ((Limits.biprod.fst : M₁ ⊞ M₂ ⟶ M₁).app θ₁ ≫ ·) ?_
    by_cases h₁ : θ₁ ∈ angIccNegFivePiDivSixTop
    · have h₂ : θ₂ ∈ angIccNegFivePiDivSixTop := mem_angIccNegFivePiDivSixTop.mpr <|
        (mem_angIccNegFivePiDivSixTop.mp h₁).trans h
      refine ModuleCat.hom_ext <| LinearMap.ext fun g ↦ funext fun hu ↦ ?_
      change (if h' : θ₂ ∈ angIccNegFivePiDivSixTop then mkConst (M₁.map (homOfLE h) g ⟨h'⟩)
        else 0) hu =
        U.map fT (if h' : θ₁ ∈ angIccNegFivePiDivSixTop then mkConst (g ⟨h'⟩) else 0) hu
      rw [dite_eq_left h₂, dite_eq_left h₁,
        CategoryTheory.intervalModule_map_apply_of_mem _ _ h₁,
        CategoryTheory.intervalModule_map_apply_of_mem _ _ (Set.mem_univ _)]
    · have hZero : Limits.IsZero (M₁.obj θ₁) :=
        CategoryTheory.isZero_intervalModule_obj_of_notMem 𝓀 h₁
      exact hZero.eq_of_src _ _
  · let θ₁ := Tε.obj θ
    have hinl_fst : (Limits.biprod.inl : M₁ ⟶ M₁ ⊞ M₂).app θ₁ ≫
        (Limits.biprod.fst : M₁ ⊞ M₂ ⟶ M₁).app θ₁ = 𝟙 (M₁.obj θ₁) :=
      congrArg (fun m : M₁ ⟶ M₁ ↦ m.app θ₁) (Limits.biprod.inl_fst (X := M₁) (Y := M₂))
    rw [Category.assoc, ← Category.assoc ((Limits.biprod.inl : M₁ ⟶ M₁ ⊞ M₂).app (Tε.obj θ)),
      hinl_fst, Category.id_comp]
    refine ModuleCat.hom_ext <| LinearMap.ext fun g ↦ funext fun hu ↦ ?_
    change (if h' : θ₁ ∈ angIccNegFivePiDivSixTop then
        mkConst ((mkConst (g ⟨Set.mem_univ θ⟩) : M₁.obj θ₁) ⟨h'⟩) else 0) hu =
      U.map _ g hu
    rw [dite_eq_left (hT₁ θ), CategoryTheory.intervalModule_map_apply_of_mem _ _ (Set.mem_univ θ)]
  · by_cases hθ : θ ∈ angIccNegFivePiDivSixTop
    · let θ₁ := Tε.obj θ
      let θ₂ := Tε.obj θ₁
      let f₂ := homOfLE ((le_cappedShiftFunctor_obj hX hε θ).trans
        (le_cappedShiftFunctor_obj hX hε θ₁))
      have htot : (Limits.biprod.fst : M₁ ⊞ M₂ ⟶ M₁).app θ ≫
          (Limits.biprod.inl : M₁ ⟶ M₁ ⊞ M₂).app θ +
          (Limits.biprod.snd : M₁ ⊞ M₂ ⟶ M₂).app θ ≫
          (Limits.biprod.inr : M₂ ⟶ M₁ ⊞ M₂).app θ = 𝟙 ((M₁ ⊞ M₂).obj θ) :=
        congrArg (fun m : M₁ ⊞ M₂ ⟶ M₁ ⊞ M₂ ↦ m.app θ) (Limits.biprod.total (X := M₁) (Y := M₂))
      have hmap_inr : (Limits.biprod.inr : M₂ ⟶ M₁ ⊞ M₂).app θ ≫ (M₁ ⊞ M₂).map f₂ = 0 := by
        rw [← (Limits.biprod.inr : M₂ ⟶ M₁ ⊞ M₂).naturality f₂]
        have hM2 : M₂.map f₂ = 0 :=
          (CategoryTheory.isZero_intervalModule_obj_of_notMem 𝓀 (hT₂_not θ hθ)).eq_of_tgt _ _
        rw [hM2, Limits.zero_comp]
      calc
        ((Limits.biprod.fst : M₁ ⊞ M₂ ⟶ M₁).app θ ≫ ψ₀ θ) ≫
            (φ₀ θ₁ ≫ (Limits.biprod.inl : M₁ ⟶ M₁ ⊞ M₂).app θ₂)
          = (Limits.biprod.fst : M₁ ⊞ M₂ ⟶ M₁).app θ ≫
              (M₁.map f₂ ≫ (Limits.biprod.inl : M₁ ⟶ M₁ ⊞ M₂).app θ₂) := by
              rw [Category.assoc]
              congr 1
              rw [← Category.assoc]
              congr 1
              refine ModuleCat.hom_ext <| LinearMap.ext fun g ↦ funext fun h₂ ↦ ?_
              change mkConst ((if h' : θ ∈ angIccNegFivePiDivSixTop then
                  mkConst (g ⟨h'⟩) else 0) ⟨Set.mem_univ θ₁⟩) h₂ = M₁.map f₂ g h₂
              rw [dite_eq_left hθ, CategoryTheory.intervalModule_map_apply_of_mem _ _ hθ]
        _ = ((Limits.biprod.fst : M₁ ⊞ M₂ ⟶ M₁).app θ ≫
              (Limits.biprod.inl : M₁ ⟶ M₁ ⊞ M₂).app θ) ≫ (M₁ ⊞ M₂).map f₂ := by
              rw [(Limits.biprod.inl : M₁ ⟶ M₁ ⊞ M₂).naturality f₂, Category.assoc]
        _ = (M₁ ⊞ M₂).map f₂ := by
              have h1 := congrArg (· ≫ (M₁ ⊞ M₂).map f₂) htot
              simp only [Preadditive.add_comp, Category.assoc, hmap_inr, Limits.comp_zero,
                add_zero, Category.id_comp] at h1
              rw [Category.assoc]
              exact h1
    · have hZero1 : Limits.IsZero (M₁.obj θ) :=
        CategoryTheory.isZero_intervalModule_obj_of_notMem 𝓀 hθ
      have hnot2 : θ ∉ angIcoNegFivePiDivSixNegPiDivTwo := fun h ↦
        hθ (mem_angIccNegFivePiDivSixTop.mpr (mem_angIcoNegFivePiDivSixNegPiDivTwo.mp h).1)
      have hZero2 : Limits.IsZero (M₂.obj θ) :=
        CategoryTheory.isZero_intervalModule_obj_of_notMem 𝓀 hnot2
      have hZeroSum : Limits.IsZero ((M₁ ⊞ M₂).obj θ) := by
        have htot : (Limits.biprod.fst : M₁ ⊞ M₂ ⟶ M₁).app θ ≫
            (Limits.biprod.inl : M₁ ⟶ M₁ ⊞ M₂).app θ +
            (Limits.biprod.snd : M₁ ⊞ M₂ ⟶ M₂).app θ ≫
            (Limits.biprod.inr : M₂ ⟶ M₁ ⊞ M₂).app θ = 𝟙 ((M₁ ⊞ M₂).obj θ) :=
          congrArg (fun m : M₁ ⊞ M₂ ⟶ M₁ ⊞ M₂ ↦ m.app θ) (Limits.biprod.total (X := M₁) (Y := M₂))
        rw [hZero1.eq_of_tgt ((Limits.biprod.fst : M₁ ⊞ M₂ ⟶ M₁).app θ) 0, Limits.zero_comp,
          hZero2.eq_of_tgt ((Limits.biprod.snd : M₁ ⊞ M₂ ⟶ M₂).app θ) 0, Limits.zero_comp,
          add_zero] at htot
        exact
          ⟨fun _ ↦ ⟨⟨⟨0⟩, fun f ↦ by
              change f = 0; rw [← Category.id_comp f, ← htot, Limits.zero_comp]⟩⟩,
           fun _ ↦ ⟨⟨⟨0⟩, fun f ↦ by
              change f = 0; rw [← Category.comp_id f, ← htot, Limits.comp_zero]⟩⟩⟩
      exact hZeroSum.eq_of_src _ _

/-- Explicit `(π / 6)`-interleaving on `Θ = [-π, 0]` between `intervalModule 𝓀 Set.univ` and
`intervalModule 𝓀 [-5π/6, 0]`. -/
def diskCenterKanBenchmarkInterleaving (𝓀 : Type u) [Field 𝓀] :
    CappedInterleaving isCappedInterval_angularInterval
      (CategoryTheory.intervalModule 𝓀 (Set.univ : Set ↥angularInterval))
      (CategoryTheory.intervalModule 𝓀 angIccNegFivePiDivSixTop)
      (by positivity : (0 : ℝ) ≤ Real.pi / 6) := by
  classical
  let hX := isCappedInterval_angularInterval
  let ε := Real.pi / 6
  let hε : 0 ≤ ε := by positivity
  let Tε := cappedShiftFunctor hX ε hε
  let U := CategoryTheory.intervalModule 𝓀 (Set.univ : Set ↥angularInterval)
  let M₁ := CategoryTheory.intervalModule 𝓀 angIccNegFivePiDivSixTop
  have hT₁ : ∀ θ : ↥angularInterval, Tε.obj θ ∈ angIccNegFivePiDivSixTop := fun θ ↦ by
    rw [mem_angIccNegFivePiDivSixTop, cappedShiftFunctor_obj_coe, sSup_angularInterval]
    dsimp [ε]
    exact le_min (by linarith [θ.2.1]) (by linarith [Real.pi_pos])
  let mkConst {S : Set ↥angularInterval} [S.OrdConnected] {q : ↥angularInterval} (c : 𝓀) :
      (CategoryTheory.intervalModule 𝓀 S).obj q := fun _ ↦ c
  refine
    { φ := fun θ ↦ ModuleCat.ofHom
        { toFun := fun g ↦ mkConst (g ⟨Set.mem_univ θ⟩)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      ψ := fun θ ↦ ModuleCat.ofHom
        { toFun := fun g ↦
            if hθ : θ ∈ angIccNegFivePiDivSixTop then mkConst (g ⟨hθ⟩) else 0
          map_add' := fun a b ↦ by
            by_cases hθ : θ ∈ angIccNegFivePiDivSixTop
            · simp [hθ, mkConst]; rfl
            · simp [hθ]
          map_smul' := fun r a ↦ by
            by_cases hθ : θ ∈ angIccNegFivePiDivSixTop
            · simp [hθ, mkConst]; rfl
            · simp [hθ] }
      naturality_φ := fun {θ₁ θ₂} h ↦ by
        refine ModuleCat.hom_ext <| LinearMap.ext fun g ↦ funext fun h₂ ↦ ?_
        change (fun _ ↦ U.map (homOfLE h) g ⟨Set.mem_univ θ₂⟩) h₂ =
          M₁.map (Tε.map (homOfLE h)) (mkConst (g ⟨Set.mem_univ θ₁⟩)) h₂
        rw [CategoryTheory.intervalModule_map_apply_of_mem _ _ (hT₁ θ₁),
          CategoryTheory.intervalModule_map_apply_of_mem _ _ (Set.mem_univ θ₁)]
      naturality_ψ := fun {θ₁ θ₂} h ↦ by
        by_cases h₁ : θ₁ ∈ angIccNegFivePiDivSixTop
        · have h₂ : θ₂ ∈ angIccNegFivePiDivSixTop := mem_angIccNegFivePiDivSixTop.mpr <|
            (mem_angIccNegFivePiDivSixTop.mp h₁).trans h
          refine ModuleCat.hom_ext <| LinearMap.ext fun g ↦ funext fun hu ↦ ?_
          change (if h' : θ₂ ∈ angIccNegFivePiDivSixTop then mkConst (M₁.map (homOfLE h) g ⟨h'⟩)
            else 0) hu =
            U.map (Tε.map (homOfLE h))
              (if h' : θ₁ ∈ angIccNegFivePiDivSixTop then mkConst (g ⟨h'⟩) else 0) hu
          rw [dite_eq_left h₂, dite_eq_left h₁,
            CategoryTheory.intervalModule_map_apply_of_mem _ _ h₁,
            CategoryTheory.intervalModule_map_apply_of_mem _ _ (Set.mem_univ _)]
        · exact (CategoryTheory.isZero_intervalModule_obj_of_notMem 𝓀 h₁).eq_of_src _ _
      φ_ψ := fun θ ↦ by
        refine ModuleCat.hom_ext <| LinearMap.ext fun g ↦ funext fun hu ↦ ?_
        change (if h' : Tε.obj θ ∈ angIccNegFivePiDivSixTop then
            mkConst ((mkConst (g ⟨Set.mem_univ θ⟩) : M₁.obj (Tε.obj θ)) ⟨h'⟩) else 0) hu =
          U.map _ g hu
        rw [dite_eq_left (hT₁ θ),
          CategoryTheory.intervalModule_map_apply_of_mem _ _ (Set.mem_univ θ)]
      ψ_φ := fun θ ↦ by
        by_cases hθ : θ ∈ angIccNegFivePiDivSixTop
        · refine ModuleCat.hom_ext <| LinearMap.ext fun g ↦ funext fun h₂ ↦ ?_
          change mkConst ((if h' : θ ∈ angIccNegFivePiDivSixTop then
              mkConst (g ⟨h'⟩) else 0) ⟨Set.mem_univ (Tε.obj θ)⟩) h₂ = M₁.map _ g h₂
          rw [dite_eq_left hθ, CategoryTheory.intervalModule_map_apply_of_mem _ _ hθ]
        · exact (CategoryTheory.isZero_intervalModule_obj_of_notMem 𝓀 hθ).eq_of_src _ _ }

private lemma isIso_intervalModule_univ_map (𝓀 : Type u) [Field 𝓀]
    {x y : ↥angularInterval} (h : x ≤ y) :
    IsIso ((CategoryTheory.intervalModule 𝓀 (Set.univ : Set ↥angularInterval)).map
      (homOfLE h)) := by
  let U := CategoryTheory.intervalModule 𝓀 (Set.univ : Set ↥angularInterval)
  refine ⟨⟨ModuleCat.ofHom
    { toFun := fun (g : U.obj y) (_ : PLift (x ∈ Set.univ)) ↦ g ⟨Set.mem_univ y⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }, ?_, ?_⟩⟩
  · refine ModuleCat.hom_ext <| LinearMap.ext fun g ↦ funext fun hu ↦ ?_
    change (CategoryTheory.intervalModule 𝓀 (Set.univ : Set ↥angularInterval)).map
      (homOfLE h) g ⟨Set.mem_univ y⟩ = g hu
    rw [CategoryTheory.intervalModule_map_apply_of_mem _ _ (Set.mem_univ x)]
  · refine ModuleCat.hom_ext <| LinearMap.ext fun g ↦ funext fun hu ↦ ?_
    let g' : (CategoryTheory.intervalModule 𝓀 (Set.univ : Set ↥angularInterval)).obj x :=
      fun _ ↦ g ⟨Set.mem_univ y⟩
    change (CategoryTheory.intervalModule 𝓀 (Set.univ : Set ↥angularInterval)).map
      (homOfLE h) g' hu = g hu
    rw [CategoryTheory.intervalModule_map_apply_of_mem _ _ (Set.mem_univ x)]

/-- Exact capped angular interleaving distance `π / 6` between `phtAngular 𝓀 𝔻² 0 northDir` and
`leftKanPHTAngular` from `A_6` at `northDir`. -/
theorem cappedInterleavingDist_phtAngular_disk_north_leftKan_eq (𝓀 : Type u) [Field 𝓀] :
    cappedInterleavingDist isCappedInterval_angularInterval
        (phtAngular 𝓀 (unitClosedBall 2) 0 northDir)
        (leftKanPHTAngular 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2)
          0 sixthRootSample northDir) =
      ENNReal.ofReal (Real.pi / 6) := by
  rw [cappedInterleavingDist_congr_iso isCappedInterval_angularInterval
    (phtAngularDisk₀Iso 𝓀 northDir) (leftKanPHTAngularDiskNorthIso 𝓀)]
  refine le_antisymm
    (cappedInterleavingDist_le_of_interleaving (diskLeftKanBenchmarkInterleaving 𝓀)) ?_
  rw [cappedInterleavingDist_def, le_sInf_iff]
  rintro _ ⟨ε, hε, rfl, ⟨I⟩⟩
  suffices Real.pi / 6 ≤ ε by exact ENNReal.ofReal_le_ofReal this
  by_contra! hlt
  let θ₀ : ↥angularInterval := angNegPi
  let θ₁ := (cappedShiftFunctor isCappedInterval_angularInterval ε hε).obj θ₀
  have hθ₁_lt : (θ₁ : ℝ) < -5 * Real.pi / 6 := by
    simp only [θ₁, θ₀, cappedShiftFunctor_obj_coe, sSup_angularInterval, angNegPi_coe]
    exact min_lt_iff.mpr (Or.inl (by linarith))
  have hnot1 : θ₁ ∉ angIccNegFivePiDivSixTop := by
    rw [mem_angIccNegFivePiDivSixTop]; linarith
  have hnot2 : θ₁ ∉ angIcoNegFivePiDivSixNegPiDivTwo := by
    rw [mem_angIcoNegFivePiDivSixNegPiDivTwo]; intro h; linarith
  let M₁ := CategoryTheory.intervalModule 𝓀 angIccNegFivePiDivSixTop
  let M₂ := CategoryTheory.intervalModule 𝓀 angIcoNegFivePiDivSixNegPiDivTwo
  have hZero1 := CategoryTheory.isZero_intervalModule_obj_of_notMem 𝓀 hnot1
  have hZero2 := CategoryTheory.isZero_intervalModule_obj_of_notMem 𝓀 hnot2
  have hZeroSum : Limits.IsZero ((M₁ ⊞ M₂).obj θ₁) := by
    have htot : (Limits.biprod.fst : M₁ ⊞ M₂ ⟶ M₁).app θ₁ ≫
        (Limits.biprod.inl : M₁ ⟶ M₁ ⊞ M₂).app θ₁ +
        (Limits.biprod.snd : M₁ ⊞ M₂ ⟶ M₂).app θ₁ ≫
        (Limits.biprod.inr : M₂ ⟶ M₁ ⊞ M₂).app θ₁ = 𝟙 ((M₁ ⊞ M₂).obj θ₁) :=
      congrArg (fun m : M₁ ⊞ M₂ ⟶ M₁ ⊞ M₂ ↦ m.app θ₁) (Limits.biprod.total (X := M₁) (Y := M₂))
    rw [hZero1.eq_of_tgt ((Limits.biprod.fst : M₁ ⊞ M₂ ⟶ M₁).app θ₁) 0, Limits.zero_comp,
      hZero2.eq_of_tgt ((Limits.biprod.snd : M₁ ⊞ M₂ ⟶ M₂).app θ₁) 0, Limits.zero_comp,
      add_zero] at htot
    exact
      ⟨fun _ ↦ ⟨⟨⟨0⟩, fun f ↦ by
          change f = 0; rw [← Category.id_comp f, ← htot, Limits.zero_comp]⟩⟩,
       fun _ ↦ ⟨⟨⟨0⟩, fun f ↦ by
          change f = 0; rw [← Category.comp_id f, ← htot, Limits.comp_zero]⟩⟩⟩
  have hne : (𝟙 ((CategoryTheory.intervalModule 𝓀 (Set.univ : Set ↥angularInterval)).obj θ₀) :
      _ ⟶ _) ≠ 0 := by
    intro h0
    have h1 := congrFun (congrArg (fun m ↦ m (fun _ ↦ (1 : 𝓀))) h0) ⟨Set.mem_univ θ₀⟩
    exact one_ne_zero h1
  have hiso := isIso_intervalModule_univ_map 𝓀
    ((le_cappedShiftFunctor_obj isCappedInterval_angularInterval hε θ₀).trans
      (le_cappedShiftFunctor_obj isCappedInterval_angularInterval hε θ₁))
  exact (isEmpty_cappedInterleaving_of_zero_target_bm θ₀ hne hiso hZeroSum).false I

/-- Exact capped angular interleaving distance `π / 6` between `phtAngular 𝓀 𝔻² 0 northDir` and
`centerKanPHTAngular` from `A_6` at `northDir`. -/
theorem cappedInterleavingDist_phtAngular_disk_north_centerKan_eq (𝓀 : Type u) [Field 𝓀] :
    cappedInterleavingDist isCappedInterval_angularInterval
        (phtAngular 𝓀 (unitClosedBall 2) 0 northDir)
        (centerKanPHTAngular 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2)
          0 sixthRootSample northDir) =
      ENNReal.ofReal (Real.pi / 6) := by
  rw [cappedInterleavingDist_congr_iso isCappedInterval_angularInterval
    (phtAngularDisk₀Iso 𝓀 northDir) (centerKanPHTAngularDiskNorthIso 𝓀)]
  refine le_antisymm
    (cappedInterleavingDist_le_of_interleaving (diskCenterKanBenchmarkInterleaving 𝓀)) ?_
  rw [cappedInterleavingDist_def, le_sInf_iff]
  rintro _ ⟨ε, hε, rfl, ⟨I⟩⟩
  suffices Real.pi / 6 ≤ ε by exact ENNReal.ofReal_le_ofReal this
  by_contra! hlt
  let θ₀ : ↥angularInterval := angNegPi
  let θ₁ := (cappedShiftFunctor isCappedInterval_angularInterval ε hε).obj θ₀
  have hθ₁_lt : (θ₁ : ℝ) < -5 * Real.pi / 6 := by
    simp only [θ₁, θ₀, cappedShiftFunctor_obj_coe, sSup_angularInterval, angNegPi_coe]
    exact min_lt_iff.mpr (Or.inl (by linarith))
  have hnot1 : θ₁ ∉ angIccNegFivePiDivSixTop := by
    rw [mem_angIccNegFivePiDivSixTop]; linarith
  have hZero1 := CategoryTheory.isZero_intervalModule_obj_of_notMem 𝓀 hnot1
  have hne : (𝟙 ((CategoryTheory.intervalModule 𝓀 (Set.univ : Set ↥angularInterval)).obj θ₀) :
      _ ⟶ _) ≠ 0 := by
    intro h0
    have h1 := congrFun (congrArg (fun m ↦ m (fun _ ↦ (1 : 𝓀))) h0) ⟨Set.mem_univ θ₀⟩
    exact one_ne_zero h1
  have hiso := isIso_intervalModule_univ_map 𝓀
    ((le_cappedShiftFunctor_obj isCappedInterval_angularInterval hε θ₀).trans
      (le_cappedShiftFunctor_obj isCappedInterval_angularInterval hε θ₁))
  exact (isEmpty_cappedInterleaving_of_zero_target_bm θ₀ hne hiso hZero1).false I

/-- Exact capped angular interleaving distance `0` between `phtAngular 𝓀 𝔻² 0 northDir` and
capped `rightKanPHTAngular` from `A_6` at `northDir` (since the capped right Kan extension is
`[-π, 0]`). -/
theorem cappedInterleavingDist_phtAngular_disk_north_rightKan_eq (𝓀 : Type u) [Field 𝓀] :
    cappedInterleavingDist isCappedInterval_angularInterval
        (phtAngular 𝓀 (unitClosedBall 2) 0 northDir)
        (rightKanPHTAngular 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2)
          0 sixthRootSample northDir) = 0 :=
  cappedInterleavingDist_eq_zero_of_iso isCappedInterval_angularInterval
    (phtAngularDisk₀Iso 𝓀 northDir ≪≫ (rightKanPHTAngularDiskNorthIso 𝓀).symm)

/-- Without the top cap at `0` (`StrictSpaceTime`), both `strictRightKanPHTAngular` and
`strictCenterKanPHTAngular` vanish at `θ = 0` and therefore have capped interleaving distance `⊤`
from `phtAngular 𝓀 𝔻² 0 northDir`. -/
theorem cappedInterleavingDist_phtAngular_disk_north_strictKan_eq_top (𝓀 : Type u) [Field 𝓀] :
    cappedInterleavingDist isCappedInterval_angularInterval
        (phtAngular 𝓀 (unitClosedBall 2) 0 northDir)
        (strictRightKanPHTAngular 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2)
          0 sixthRootSample northDir) = ⊤ ∧
    cappedInterleavingDist isCappedInterval_angularInterval
        (phtAngular 𝓀 (unitClosedBall 2) 0 northDir)
        (strictCenterKanPHTAngular 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2)
          0 sixthRootSample northDir) = ⊤ := by
  have hpi := Real.pi_pos
  have hne : (𝟙 ((CategoryTheory.intervalModule 𝓀 (Set.univ : Set ↥angularInterval)).obj
      angularTop) : _ ⟶ _) ≠ 0 := by
    intro h0
    have h1 := congrFun (congrArg (fun m ↦ m (fun _ ↦ (1 : 𝓀))) h0) ⟨Set.mem_univ angularTop⟩
    exact one_ne_zero h1
  have htop_fix : ∀ (ε : ℝ) (hε : 0 ≤ ε),
      (cappedShiftFunctor isCappedInterval_angularInterval ε hε).obj angularTop = angularTop :=
    fun ε hε ↦ Subtype.ext (by
      simp only [cappedShiftFunctor_obj_coe, sSup_angularInterval, angularTop_coe]
      exact min_eq_right (by linarith))
  refine ⟨?_, ?_⟩
  · rw [cappedInterleavingDist_congr_iso isCappedInterval_angularInterval
      (phtAngularDisk₀Iso 𝓀 northDir) (strictRightKanPHTAngularDiskNorthIso 𝓀),
      cappedInterleavingDist_eq_top_iff]
    intro ε hε
    let M₁ := CategoryTheory.intervalModule 𝓀 angIccNegPiNegPiDivSix
    let M₂ := CategoryTheory.intervalModule 𝓀 angIocNegPiDivTwoNegPiDivSix
    have hnot1 : angularTop ∉ angIccNegPiNegPiDivSix := by
      rw [mem_angIccNegPiNegPiDivSix, angularTop_coe]; linarith
    have hnot2 : angularTop ∉ angIocNegPiDivTwoNegPiDivSix := by
      rw [mem_angIocNegPiDivTwoNegPiDivSix, angularTop_coe]; intro h; linarith
    have hZero1 := CategoryTheory.isZero_intervalModule_obj_of_notMem 𝓀 hnot1
    have hZero2 := CategoryTheory.isZero_intervalModule_obj_of_notMem 𝓀 hnot2
    have hZeroSum : Limits.IsZero ((M₁ ⊞ M₂).obj angularTop) := by
      have htot : (Limits.biprod.fst : M₁ ⊞ M₂ ⟶ M₁).app angularTop ≫
          (Limits.biprod.inl : M₁ ⟶ M₁ ⊞ M₂).app angularTop +
          (Limits.biprod.snd : M₁ ⊞ M₂ ⟶ M₂).app angularTop ≫
          (Limits.biprod.inr : M₂ ⟶ M₁ ⊞ M₂).app angularTop = 𝟙 ((M₁ ⊞ M₂).obj angularTop) :=
        congrArg (fun m : M₁ ⊞ M₂ ⟶ M₁ ⊞ M₂ ↦ m.app angularTop)
          (Limits.biprod.total (X := M₁) (Y := M₂))
      rw [hZero1.eq_of_tgt ((Limits.biprod.fst : M₁ ⊞ M₂ ⟶ M₁).app angularTop) 0,
        Limits.zero_comp,
        hZero2.eq_of_tgt ((Limits.biprod.snd : M₁ ⊞ M₂ ⟶ M₂).app angularTop) 0,
        Limits.zero_comp, add_zero] at htot
      exact
        ⟨fun _ ↦ ⟨⟨⟨0⟩, fun f ↦ by
            change f = 0; rw [← Category.id_comp f, ← htot, Limits.zero_comp]⟩⟩,
         fun _ ↦ ⟨⟨⟨0⟩, fun f ↦ by
            change f = 0; rw [← Category.comp_id f, ← htot, Limits.comp_zero]⟩⟩⟩
    have hZeroShift : Limits.IsZero
        ((M₁ ⊞ M₂).obj ((cappedShiftFunctor isCappedInterval_angularInterval ε hε).obj
          angularTop)) := by
      rw [htop_fix ε hε]; exact hZeroSum
    have hiso := isIso_intervalModule_univ_map 𝓀
      ((le_cappedShiftFunctor_obj isCappedInterval_angularInterval hε angularTop).trans
        (le_cappedShiftFunctor_obj isCappedInterval_angularInterval hε
          ((cappedShiftFunctor isCappedInterval_angularInterval ε hε).obj angularTop)))
    exact isEmpty_cappedInterleaving_of_zero_target_bm angularTop hne hiso hZeroShift
  · rw [cappedInterleavingDist_congr_iso isCappedInterval_angularInterval
      (phtAngularDisk₀Iso 𝓀 northDir) (strictCenterKanPHTAngularDiskNorthIso 𝓀),
      cappedInterleavingDist_eq_top_iff]
    intro ε hε
    have hnot : angularTop ∉ angIccNegFivePiDivSixNegPiDivSix := by
      rw [mem_angIccNegFivePiDivSixNegPiDivSix, angularTop_coe]; intro h; linarith
    have hZero : Limits.IsZero
        ((CategoryTheory.intervalModule 𝓀 angIccNegFivePiDivSixNegPiDivSix).obj
          ((cappedShiftFunctor isCappedInterval_angularInterval ε hε).obj angularTop)) := by
      rw [htop_fix ε hε]
      exact CategoryTheory.isZero_intervalModule_obj_of_notMem 𝓀 hnot
    have hiso := isIso_intervalModule_univ_map 𝓀
      ((le_cappedShiftFunctor_obj isCappedInterval_angularInterval hε angularTop).trans
        (le_cappedShiftFunctor_obj isCappedInterval_angularInterval hε
          ((cappedShiftFunctor isCappedInterval_angularInterval ε hε).obj angularTop)))
    exact isEmpty_cappedInterleaving_of_zero_target_bm angularTop hne hiso hZero

/-- Strict comparison `π / 6 < 2 * (π / 6)` between the exact angular interleaving distance on
`𝔻²` at `northDir` and the worst-case `2 * d_g` bound. -/
theorem pi_div_six_lt_two_mul_pi_div_six :
    ENNReal.ofReal (Real.pi / 6) < ENNReal.ofReal (2 * (Real.pi / 6)) :=
  (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith [Real.pi_pos])

/-- Euclidean-coordinate benchmark on `𝔻²` at `northDir` (`X = 𝕀 = [-1, 1]`): all three Kan
extensions from `A_6` lie within `2 * √(2 - √3)` of `phtUnitHeight 𝓀 𝔻² 0 northDir`. -/
theorem cappedInterleavingDist_phtUnitHeight_disk_north_kan_le (𝓀 : Type u) [Field 𝓀] :
    let dI := cappedInterleavingDist isCappedInterval_unitHeightInterval
      (phtUnitHeight 𝓀 (unitClosedBall 2) 0 northDir)
    let bnd := ENNReal.ofReal (2 * Real.sqrt (2 - Real.sqrt 3))
    dI (leftKanPHTUnitHeight 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2)
      0 sixthRootSample northDir) ≤ bnd ∧
    dI (centerKanPHTUnitHeight 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2)
      0 sixthRootSample northDir) ≤ bnd ∧
    dI (rightKanPHTUnitHeight 𝓀 (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2)
      0 sixthRootSample northDir) ≤ bnd := by
  have h := cappedInterleavingDist_phtUnitHeight_kan_le 𝓀
    (Set.Subset.rfl : unitClosedBall 2 ⊆ unitClosedBall 2) 0 sixthRootSample
    (sixthRootDir 1) ⟨1, rfl⟩ northDir
  rwa [euclidSphereDist_sixthRootDir_one_northDir] at h

end

end Papers.arxiv_2507_22816
