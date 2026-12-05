module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dung The Tran, "Raimi's theorem for
   manifolds with circle symmetry", arXiv:2512.08676, https://arxiv.org/abs/2512.08676.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Group.RaimiPartition
public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2512_08676.CirclePolar
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.MeasureTheory.Group.CircleRaimi
import Papers.arxiv_2512_08676.CircleBundle
import Papers.arxiv_2512_08676.CircleDisintegration

/-!
# Raimi's Theorem on the Unit Sphere $\mathbb{S}^{n-1}$

This module formalizes Section 3 and Theorem 1.2 of Tran's paper on Raimi partitions for the unit
sphere $\mathbb{S}^{n-1} \subset \mathbb{R}^n$ ($n \ge 3$) equipped with its normalized surface
measure $\sigma_{n-1}$ (`TauCeti.Probability.uniformSphereMeasure`) and the planar circle rotation
action `planeRotation`.

## Main declarations

- `Papers.arxiv_2512_08676.spherePlaneRotation`: isometric circle rotation action of
  `AddCircle (1 : ℝ)` on `Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1` (`3 ≤ n`), preserving
  `TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))`.
- `Papers.arxiv_2512_08676.uniformSphereMeasure_eq_normalized_euclideanHausdorffMeasure`:
  identification of `TauCeti.Probability.uniformSphereMeasure` with normalized `(n - 1)`-dimensional
  Euclidean Hausdorff measure `μHE[n - 1]` on the sphere.
- `Papers.arxiv_2512_08676.sphereAxisSet`,
  `Papers.arxiv_2512_08676.uniformSphereMeasure_sphereAxisSet_eq_zero`: the singular axis
  $N = \{x \in \mathbb{S}^{n-1} : x_1 = x_2 = 0\}$, proved to have $\sigma_{n-1}$-measure zero by
  embedding into a closed ball of dimension $n - 2 < n - 1$.
- `Papers.arxiv_2512_08676.sphereTrivialization`,
  `Papers.arxiv_2512_08676.sphereProjection`,
  `Papers.arxiv_2512_08676.sphereBaseMeasure`,
  `Papers.arxiv_2512_08676.integral_sphere_eq_disintegration`: equivariant bimeasurable
  trivialization $\Phi : C \times \mathbf{B}_{n-2} \simeqₜ \mathbb{S}^{n-1} \setminus N$, the
  pushforward base probability measure $\nu$, and product disintegration of $\sigma_{n-1}$.
- `Papers.arxiv_2512_08676.sphere_raimi`: existence of Raimi `r`-partitions (`1 ≤ r`) on
  $\mathbb{S}^{n-1}$ under planar circle rotations, together with the
  2-sphere witness `Papers.arxiv_2512_08676.sphere_fin_three_raimi_two`.

## Source correspondence

- `\label{thm:sphere-Raimi}`, `\label{eq:sphere-disintegration}`
  (`Raimi_s_theorem__1_.tex`, Sections 1 and 3): unit sphere
  $\mathbb{S}^{n-1}$, equivariant cylindrical polar trivialization over $\mathbf{B}_{n-2}$,
  product disintegration, and existence of Raimi partitions.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_08676

open MeasureTheory Metric Set
open scoped ENNReal Real

/-! ### 1. Sphere Rotation Action and Surface Measure Normalization -/

section SphereAction

/-- Restriction of the ambient planar circle rotation `planeRotation` to the unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1` (`3 ≤ n`), as an isometry equivalence. -/
def spherePlaneRotation {n : ℕ} (hn : 3 ≤ n) (θ : AddCircle (1 : ℝ)) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ᵢ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 where
  toFun x := ⟨planeRotation (Nat.le_of_succ_le hn) θ x, by
    rw [mem_sphere_zero_iff_norm, norm_planeRotation, mem_sphere_zero_iff_norm.mp x.2]⟩
  invFun x := ⟨planeRotation (Nat.le_of_succ_le hn) (-θ) x, by
    rw [mem_sphere_zero_iff_norm, norm_planeRotation, mem_sphere_zero_iff_norm.mp x.2]⟩
  left_inv x := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)
  isometry_toFun x y :=
    (isometry_planeRotation (Nat.le_of_succ_le hn) θ).edist_eq
      (x : EuclideanSpace ℝ (Fin n)) y

/-- Coercion of `spherePlaneRotation hn θ x` into `EuclideanSpace ℝ (Fin n)`. -/
@[simp, grind =]
theorem coe_spherePlaneRotation {n : ℕ} (hn : 3 ≤ n) (θ : AddCircle (1 : ℝ))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (spherePlaneRotation hn θ x : EuclideanSpace ℝ (Fin n)) =
      planeRotation (Nat.le_of_succ_le hn) θ x := by
  rfl

/-- `spherePlaneRotation hn 0` is the identity on the unit sphere. -/
@[simp, grind =]
theorem spherePlaneRotation_zero {n : ℕ} (hn : 3 ≤ n)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    spherePlaneRotation hn 0 x = x := by
  apply Subtype.ext
  rw [coe_spherePlaneRotation, planeRotation_zero]
  rfl

/-- Group law for `spherePlaneRotation`: adding angles composes the sphere rotations. -/
@[simp, grind =]
theorem spherePlaneRotation_add {n : ℕ} (hn : 3 ≤ n) (α β : AddCircle (1 : ℝ))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    spherePlaneRotation hn (α + β) x =
      spherePlaneRotation hn α (spherePlaneRotation hn β x) := by
  apply Subtype.ext
  rw [coe_spherePlaneRotation, coe_spherePlaneRotation, coe_spherePlaneRotation,
    planeRotation_planeRotation]

/-- Borel measurability of `spherePlaneRotation hn θ`. -/
@[fun_prop]
theorem measurable_spherePlaneRotation {n : ℕ} (hn : 3 ≤ n) (θ : AddCircle (1 : ℝ)) :
    Measurable (spherePlaneRotation hn θ) :=
  (spherePlaneRotation hn θ).continuous.measurable

/-- `spherePlaneRotation hn θ` preserves the uniform sphere probability measure
`TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))`. -/
theorem measurePreserving_spherePlaneRotation {n : ℕ} (hn : 3 ≤ n) (θ : AddCircle (1 : ℝ)) :
    MeasurePreserving (spherePlaneRotation hn θ)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) where
  measurable := measurable_spherePlaneRotation hn θ
  map_eq := by
    have hmap := (planeRotation (Nat.le_of_succ_le hn) θ).map_uniformSphereMeasure
    have hfun : (spherePlaneRotation hn θ :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
            Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) =
        Subtype.map (planeRotation (Nat.le_of_succ_le hn) θ)
          (fun x hx ↦ by simpa using hx) :=
      rfl
    simpa [hfun] using hmap

/-- `TauCeti.Probability.uniformSphereMeasure` on `EuclideanSpace ℝ (Fin n)` coincides with
normalized `(n - 1)`-dimensional Euclidean Hausdorff measure `μHE[n - 1]` comapped to the unit
sphere. -/
theorem uniformSphereMeasure_eq_normalized_euclideanHausdorffMeasure {n : ℕ} :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      (μHE[n - 1] (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ •
        (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).comap Subtype.val := by
  rw [TauCeti.Probability.uniformSphereMeasure_def,
    TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure,
    finrank_euclideanSpace_fin,
    (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).comap_apply,
    Set.image_univ, Subtype.range_coe]

end SphereAction

/-! ### 2. Singular Axis Set $N$ and Zero-Measure Verification -/

section SingularAxis

/-- The codimension-2 singular axis $N = \{x \in \mathbb{S}^{n-1} : x_1 = x_2 = 0\}$ where the
planar rotation `spherePlaneRotation` fixes every point. -/
def sphereAxisSet {n : ℕ} (hn : 3 ≤ n) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  {x | planeFirstTwo (Nat.le_of_succ_le hn) (x : EuclideanSpace ℝ (Fin n)) = 0}

/-- Definitional characterization of `sphereAxisSet`. -/
theorem sphereAxisSet_def {n : ℕ} (hn : 3 ≤ n) :
    sphereAxisSet hn =
      ({x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        planeFirstTwo (Nat.le_of_succ_le hn) (x : EuclideanSpace ℝ (Fin n)) = 0} :
        Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  rfl

/-- Membership characterization for `sphereAxisSet`. -/
@[simp, grind =]
theorem mem_sphereAxisSet_iff {n : ℕ} (hn : 3 ≤ n)
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} :
    x ∈ sphereAxisSet hn ↔
      planeFirstTwo (Nat.le_of_succ_le hn) (x : EuclideanSpace ℝ (Fin n)) = 0 :=
  Iff.rfl

/-- `sphereAxisSet hn` is closed and hence Borel measurable in the unit sphere. -/
theorem measurableSet_sphereAxisSet {n : ℕ} (hn : 3 ≤ n) :
    MeasurableSet (sphereAxisSet hn) :=
  (isClosed_eq ((continuous_planeFirstTwo _).comp continuous_subtype_val)
    continuous_const).measurableSet

/-- `sphereAxisSet hn` has uniform sphere measure zero because its ambient image lies inside an
isometrically embedded `(n - 2)`-dimensional Euclidean unit closed ball. -/
theorem uniformSphereMeasure_sphereAxisSet_eq_zero {n : ℕ} (hn : 3 ≤ n) :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) (sphereAxisSet hn) =
      0 := by
  let emb : EuclideanSpace ℝ (Fin (n - 2)) → EuclideanSpace ℝ (Fin n) := fun v ↦
    (splitTwoEquiv (Nat.le_of_succ_le hn)).symm (WithLp.toLp 2 (0, v))
  have hemb_iso : Isometry emb := by
    intro v₁ v₂
    dsimp only [emb]
    rw [(splitTwoEquiv (Nat.le_of_succ_le hn)).symm.isometry.edist_eq]
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [WithLp.prod_edist_eq_add h2]
    change (edist (0 : EuclideanSpace ℝ (Fin 2)) 0 ^ (2 : ℝ≥0∞).toReal +
        edist v₁ v₂ ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal) = edist v₁ v₂
    simp only [edist_self, ENNReal.toReal_ofNat,
      ENNReal.zero_rpow_of_pos (show (0 : ℝ) < 2 by norm_num), zero_add]
    rw [← ENNReal.rpow_mul]
    norm_num
  have hsub :
      (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
        EuclideanSpace ℝ (Fin n)) '' sphereAxisSet hn ⊆
      emb '' closedBall (0 : EuclideanSpace ℝ (Fin (n - 2))) 1 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_sphereAxisSet_iff] at hx
    refine ⟨planeTail (Nat.le_of_succ_le hn) (x : EuclideanSpace ℝ (Fin n)), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      have hsq := norm_sq_splitTwoEquiv (Nat.le_of_succ_le hn) (x : EuclideanSpace ℝ (Fin n))
      rw [mem_sphere_zero_iff_norm.mp x.2, hx, norm_zero, one_pow, zero_pow two_ne_zero,
        zero_add] at hsq
      have hnorm_tail :
          ‖planeTail (Nat.le_of_succ_le hn) (x : EuclideanSpace ℝ (Fin n))‖ = 1 :=
        (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq.symm)
      exact hnorm_tail.le
    · apply (splitTwoEquiv (Nat.le_of_succ_le hn)).injective
      dsimp only [emb]
      rw [(splitTwoEquiv (Nat.le_of_succ_le hn)).apply_symm_apply]
      apply WithLp.ofLp_injective 2
      ext i
      · simp [hx]
      · simp
  have hvol_fin :
      μHE[n - 2] (closedBall (0 : EuclideanSpace ℝ (Fin (n - 2))) 1) ≠ ⊤ := by
    have h := InnerProductSpace.euclideanHausdorffMeasure_eq_volume
      (V := EuclideanSpace ℝ (Fin (n - 2)))
    rw [finrank_euclideanSpace_fin] at h
    rw [h]
    exact measure_closedBall_lt_top.ne
  have hfin :
      μHE[n - 2] (emb '' closedBall (0 : EuclideanSpace ℝ (Fin (n - 2))) 1) ≠ ⊤ := by
    rw [hemb_iso.euclideanHausdorffMeasure_image]
    exact hvol_fin
  have hambient :
      μHE[n - 1]
          ((Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
            EuclideanSpace ℝ (Fin n)) '' sphereAxisSet hn) = 0 := by
    refine measure_mono_null hsub ?_
    exact (Measure.euclideanHausdorffMeasure_zero_or_top (by omega : n - 2 < n - 1)
      (emb '' closedBall (0 : EuclideanSpace ℝ (Fin (n - 2))) 1)).resolve_right hfin
  rw [uniformSphereMeasure_eq_normalized_euclideanHausdorffMeasure, _root_.smul_apply, smul_eq_mul,
    (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).comap_apply, hambient,
    mul_zero]

end SingularAxis

/-! ### 3. Equivariant Trivialization $\Phi$, Product Disintegration, and Sphere Raimi Theorem -/

section SphereTrivialization

private lemma one_sub_norm_sq_pos_of_mem_ball {n : ℕ}
    (v : Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 2))) 1) :
    0 < 1 - ‖(v : EuclideanSpace ℝ (Fin (n - 2)))‖ ^ 2 := by
  have hv_lt : ‖(v : EuclideanSpace ℝ (Fin (n - 2)))‖ < 1 := mem_ball_zero_iff.mp v.2
  have hv_sq : ‖(v : EuclideanSpace ℝ (Fin (n - 2)))‖ ^ 2 < 1 := by
    nlinarith [norm_nonneg (v : EuclideanSpace ℝ (Fin (n - 2)))]
  linarith

private lemma polar_mem_ball_of_mem_sphere {n : ℕ} (hn : 3 ≤ n)
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} (hxN : x ∉ sphereAxisSet hn) :
    (((cylindricalPolarHomeomorph (Nat.le_of_succ_le hn)).symm ⟨x, hxN⟩).2.2) ∈
      Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 2))) 1 := by
  set q := (cylindricalPolarHomeomorph (Nat.le_of_succ_le hn)).symm ⟨x, hxN⟩
  have hsq :
      ‖((cylindricalPolarHomeomorph (Nat.le_of_succ_le hn) q : EuclideanSpace ℝ (Fin n)))‖ ^ 2 =
        (q.2.1 : ℝ) ^ 2 + ‖q.2.2‖ ^ 2 :=
    norm_sq_cylindricalPolarHomeomorph (Nat.le_of_succ_le hn) q
  have hqx :
      (cylindricalPolarHomeomorph (Nat.le_of_succ_le hn) q : EuclideanSpace ℝ (Fin n)) =
        (x : EuclideanSpace ℝ (Fin n)) := by
    have heq :=
      (cylindricalPolarHomeomorph (Nat.le_of_succ_le hn)).apply_symm_apply ⟨x, hxN⟩
    exact congrArg Subtype.val heq
  rw [hqx, mem_sphere_zero_iff_norm.mp x.2, one_pow] at hsq
  have hρ_pos : 0 < (q.2.1 : ℝ) := q.2.1.2
  have hv_sq : ‖q.2.2‖ ^ 2 < 1 := by nlinarith [sq_pos_of_pos hρ_pos]
  rw [mem_ball_zero_iff]
  nlinarith [norm_nonneg q.2.2]

private def sphereTrivTo {n : ℕ} (hn : 3 ≤ n)
    (p : AddCircle (1 : ℝ) × Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 2))) 1) :
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 // x ∉ sphereAxisSet hn} :=
  let r := Real.sqrt (1 - ‖(p.2 : EuclideanSpace ℝ (Fin (n - 2)))‖ ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr (one_sub_norm_sq_pos_of_mem_ball p.2)
  let z := cylindricalPolarHomeomorph (Nat.le_of_succ_le hn) (p.1, ⟨r, hr⟩, p.2)
  have hz_sph : (z : EuclideanSpace ℝ (Fin n)) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hsq := norm_sq_cylindricalPolarHomeomorph (Nat.le_of_succ_le hn) (p.1, ⟨r, hr⟩, p.2)
    have hr2 : r ^ 2 = 1 - ‖(p.2 : EuclideanSpace ℝ (Fin (n - 2)))‖ ^ 2 :=
      Real.sq_sqrt (one_sub_norm_sq_pos_of_mem_ball p.2).le
    have h1 : ‖(z : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 1 := by
      dsimp only [z]
      linarith [hsq, hr2]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h1)
  ⟨⟨z, hz_sph⟩, z.2⟩

private def sphereTrivInv {n : ℕ} (hn : 3 ≤ n)
    (u : {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 // x ∉ sphereAxisSet hn}) :
    AddCircle (1 : ℝ) × Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 2))) 1 :=
  let q := (cylindricalPolarHomeomorph (Nat.le_of_succ_le hn)).symm ⟨u.1, u.2⟩
  (q.1, ⟨q.2.2, polar_mem_ball_of_mem_sphere hn u.2⟩)

/-- Canonical equivariant homeomorphism
$\Phi : C \times \mathbf{B}_{n-2} \simeqₜ \mathbb{S}^{n-1} \setminus N$, lifting the cylindrical
polar representation with radial
coordinate $r(v) = \sqrt{1 - |v|^2}$. -/
def sphereTrivialization {n : ℕ} (hn : 3 ≤ n) :
    AddCircle (1 : ℝ) × Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 2))) 1 ≃ₜ
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 // x ∉ sphereAxisSet hn} where
  toFun := sphereTrivTo hn
  invFun := sphereTrivInv hn
  left_inv p := by
    rcases p with ⟨θ, v⟩
    dsimp only [sphereTrivInv, sphereTrivTo]
    set r := Real.sqrt (1 - ‖(v : EuclideanSpace ℝ (Fin (n - 2)))‖ ^ 2)
    set z := cylindricalPolarHomeomorph (Nat.le_of_succ_le hn)
      (θ, ⟨r, Real.sqrt_pos.mpr (one_sub_norm_sq_pos_of_mem_ball v)⟩, v)
    have hz :
        (⟨(z : EuclideanSpace ℝ (Fin n)), z.2⟩ :
            {x : EuclideanSpace ℝ (Fin n) //
              planeFirstTwo (Nat.le_of_succ_le hn) x ≠ 0}) = z :=
      Subtype.ext rfl
    have hid :=
      (cylindricalPolarHomeomorph (Nat.le_of_succ_le hn)).symm_apply_apply
        (θ, ⟨r, Real.sqrt_pos.mpr (one_sub_norm_sq_pos_of_mem_ball v)⟩, v)
    apply Prod.ext
    · exact (congrArg (fun u ↦ ((cylindricalPolarHomeomorph
        (Nat.le_of_succ_le hn)).symm u).1) hz).trans (congrArg Prod.fst hid)
    · apply Subtype.ext
      exact (congrArg (fun u ↦ ((cylindricalPolarHomeomorph
        (Nat.le_of_succ_le hn)).symm u).2.2) hz).trans (congrArg (fun q ↦ q.2.2) hid)
  right_inv u := by
    apply Subtype.ext
    apply Subtype.ext
    dsimp only [sphereTrivTo, sphereTrivInv]
    set q := (cylindricalPolarHomeomorph (Nat.le_of_succ_le hn)).symm ⟨u.1, u.2⟩
    have hqx :
        (cylindricalPolarHomeomorph (Nat.le_of_succ_le hn) q : EuclideanSpace ℝ (Fin n)) =
          (u.1 : EuclideanSpace ℝ (Fin n)) :=
      congrArg Subtype.val
        ((cylindricalPolarHomeomorph (Nat.le_of_succ_le hn)).apply_symm_apply ⟨u.1, u.2⟩)
    have hsq := norm_sq_cylindricalPolarHomeomorph (Nat.le_of_succ_le hn) q
    rw [hqx, mem_sphere_zero_iff_norm.mp u.1.2, one_pow] at hsq
    have hr_eq : Real.sqrt (1 - ‖q.2.2‖ ^ 2) = (q.2.1 : ℝ) := by
      rw [show 1 - ‖q.2.2‖ ^ 2 = (q.2.1 : ℝ) ^ 2 by linarith]
      exact Real.sqrt_sq q.2.1.2.le
    have hρ_sub :
        (⟨Real.sqrt (1 - ‖q.2.2‖ ^ 2),
            Real.sqrt_pos.mpr (one_sub_norm_sq_pos_of_mem_ball
              ⟨q.2.2, polar_mem_ball_of_mem_sphere hn u.2⟩)⟩ : Set.Ioi (0 : ℝ)) = q.2.1 :=
      Subtype.ext hr_eq
    have hq' :
        (q.1, (⟨Real.sqrt (1 - ‖q.2.2‖ ^ 2),
            Real.sqrt_pos.mpr (one_sub_norm_sq_pos_of_mem_ball
              ⟨q.2.2, polar_mem_ball_of_mem_sphere hn u.2⟩)⟩ : Set.Ioi (0 : ℝ)), q.2.2) = q :=
      Prod.ext rfl (Prod.ext hρ_sub rfl)
    exact (congrArg (fun p ↦
      (cylindricalPolarHomeomorph (Nat.le_of_succ_le hn) p : EuclideanSpace ℝ (Fin n))) hq').trans
      hqx
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have hc_r :
        Continuous fun p :
            AddCircle (1 : ℝ) × Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 2))) 1 ↦
          (⟨Real.sqrt (1 - ‖(p.2 : EuclideanSpace ℝ (Fin (n - 2)))‖ ^ 2),
              Real.sqrt_pos.mpr (one_sub_norm_sq_pos_of_mem_ball p.2)⟩ : Set.Ioi (0 : ℝ)) := by
      refine Continuous.subtype_mk ?_ _
      refine Real.continuous_sqrt.comp (continuous_const.sub ?_)
      exact (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)).pow 2
    have hc_arg :
        Continuous fun p :
            AddCircle (1 : ℝ) × Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 2))) 1 ↦
          (p.1,
            (⟨Real.sqrt (1 - ‖(p.2 : EuclideanSpace ℝ (Fin (n - 2)))‖ ^ 2),
                Real.sqrt_pos.mpr (one_sub_norm_sq_pos_of_mem_ball p.2)⟩ : Set.Ioi (0 : ℝ)),
            (p.2 : EuclideanSpace ℝ (Fin (n - 2)))) :=
      continuous_fst.prodMk (hc_r.prodMk (continuous_subtype_val.comp continuous_snd))
    exact continuous_subtype_val.comp
      ((cylindricalPolarHomeomorph (Nat.le_of_succ_le hn)).continuous.comp hc_arg)
  continuous_invFun := by
    have hc_base :
        Continuous fun u :
            {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 // x ∉ sphereAxisSet hn} ↦
          (cylindricalPolarHomeomorph (Nat.le_of_succ_le hn)).symm ⟨u.1, u.2⟩ :=
      (cylindricalPolarHomeomorph (Nat.le_of_succ_le hn)).symm.continuous.comp
        (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)
    exact (continuous_fst.comp hc_base).prodMk
      (Continuous.subtype_mk (continuous_snd.comp (continuous_snd.comp hc_base)) _)

/-- Ambient Euclidean coordinates of `sphereTrivialization hn (θ, v)`. -/
@[simp, grind =]
theorem coe_sphereTrivialization {n : ℕ} (hn : 3 ≤ n)
    (p : AddCircle (1 : ℝ) × Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 2))) 1) :
    ((sphereTrivialization hn p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
        EuclideanSpace ℝ (Fin n)) =
      (splitTwoEquiv (Nat.le_of_succ_le hn)).symm
        (WithLp.toLp 2
          (Real.sqrt (1 - ‖(p.2 : EuclideanSpace ℝ (Fin (n - 2)))‖ ^ 2) •
              (addCircleHomeomorphSphereTwo p.1 : EuclideanSpace ℝ (Fin 2)),
            (p.2 : EuclideanSpace ℝ (Fin (n - 2))))) := by
  change (cylindricalPolarHomeomorph (Nat.le_of_succ_le hn) _ : EuclideanSpace ℝ (Fin n)) = _
  rw [coe_cylindricalPolarHomeomorph]

/-- Equivariance of `sphereTrivialization`: shifting the angle by `α` applies
`spherePlaneRotation hn α`. -/
@[simp, grind =]
theorem coe_sphereTrivialization_add {n : ℕ} (hn : 3 ≤ n) (θ α : AddCircle (1 : ℝ))
    (v : Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 2))) 1) :
    (sphereTrivialization hn (θ + α, v) : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) =
      spherePlaneRotation hn α (sphereTrivialization hn (θ, v)) := by
  apply Subtype.ext
  rw [coe_sphereTrivialization, coe_spherePlaneRotation, coe_sphereTrivialization]
  dsimp only
  rw [planeRotation_splitTwoEquiv_symm, add_comm θ α, coe_addCircleHomeomorphSphereTwo_add,
    LinearIsometryEquiv.map_smul]

/-- Continuous projection $\pi : \mathbb{S}^{n-1} \setminus N \to \mathbf{B}_{n-2}$
extracting the fixed $(x'', x_n)$ coordinates. -/
def sphereProjection {n : ℕ} (hn : 3 ≤ n)
    (u : {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 // x ∉ sphereAxisSet hn}) :
    Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 2))) 1 :=
  ((sphereTrivialization hn).symm u).2

/-- Applying `sphereProjection hn` recovers `planeTail` of the ambient point. -/
@[simp, grind =]
theorem coe_sphereProjection {n : ℕ} (hn : 3 ≤ n)
    (u : {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 // x ∉ sphereAxisSet hn}) :
    (sphereProjection hn u : EuclideanSpace ℝ (Fin (n - 2))) =
      planeTail (Nat.le_of_succ_le hn) (u.1 : EuclideanSpace ℝ (Fin n)) := by
  dsimp only [sphereProjection, sphereTrivialization, sphereTrivInv]
  exact cylindricalPolarHomeomorph_symm_snd_snd (Nat.le_of_succ_le hn) ⟨u.1, u.2⟩

/-- Pushforward base measure $\nu$ on $\mathbf{B}_{n-2}$
induced from $\sigma_{n-1}$ by `sphereProjection hn`. -/
def sphereBaseMeasure {n : ℕ} (hn : 3 ≤ n) :
    Measure (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 2))) 1) :=
  ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).comap Subtype.val).map
    (sphereProjection hn)

/-- Definitional characterization of `sphereBaseMeasure`. -/
theorem sphereBaseMeasure_def {n : ℕ} (hn : 3 ≤ n) :
    sphereBaseMeasure hn =
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).comap
        Subtype.val).map (sphereProjection hn) := by
  rfl

/-- Measurability of `sphereProjection hn`. -/
@[fun_prop]
theorem measurable_sphereProjection {n : ℕ} (hn : 3 ≤ n) : Measurable (sphereProjection hn) :=
  (continuous_snd.comp (sphereTrivialization hn).symm.continuous).measurable

/-- Product disintegration of the normalized surface measure $\sigma_{n-1}$ along
`sphereTrivialization hn`: `sphereBaseMeasure hn` is a
probability measure and every bounded Borel function `f` integrates against
`AddCircle.haarAddCircle` and `sphereBaseMeasure hn`. -/
theorem integral_sphere_eq_disintegration {n : ℕ} (hn : 3 ≤ n) :
    IsProbabilityMeasure (sphereBaseMeasure hn) ∧
      ∀ f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ, Measurable f →
        (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) →
        ∫ x, f x ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) =
          ∫ θ, ∫ v, f (sphereTrivialization hn (θ, v))
            ∂(sphereBaseMeasure hn) ∂(@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) := by
  have h1 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, by simp⟩⟩
  have hcomp :
      Prod.snd ∘ ((sphereTrivialization hn).toMeasurableEquiv.symm) = sphereProjection hn :=
    rfl
  simpa only [sphereBaseMeasure_def, ← hcomp, Homeomorph.toMeasurableEquiv_coe] using
    integral_eq_haarAddCircle_prod_of_equivariant
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
      (fun θ x ↦ spherePlaneRotation hn θ x) (measurePreserving_spherePlaneRotation hn)
      (measurableSet_sphereAxisSet hn) (uniformSphereMeasure_sphereAxisSet_eq_zero hn)
      (sphereTrivialization hn).toMeasurableEquiv (coe_sphereTrivialization_add hn)

/-- **Spheres Raimi Theorem**: for every `n ≥ 3` and every `r ≥ 1`,
the unit sphere $\mathbb{S}^{n-1} \subset \mathbb{R}^n$ equipped with its normalized surface
measure $\sigma_{n-1}$ (`TauCeti.Probability.uniformSphereMeasure`) admits a Raimi `r`-partition
with respect to planar rotation `spherePlaneRotation`. -/
theorem sphere_raimi {n : ℕ} (hn : 3 ≤ n) {r : ℕ} (hr : 1 ≤ r) :
    ∃ E : Fin r → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      IsRaimiPartition (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
        (fun θ x ↦ spherePlaneRotation hn θ x) E := by
  have h1 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  obtain ⟨hprob_ν, h_disint⟩ := integral_sphere_eq_disintegration hn
  have : IsProbabilityMeasure (sphereBaseMeasure hn) := hprob_ν
  exact ⟨circleBundleLiftPartition (sphereAxisSet hn)
      (sphereTrivialization hn).toMeasurableEquiv (PaperLib.MeasureTheory.circleRaimiSet 1 r),
    general_circle_bundle_raimi
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
      (sphereBaseMeasure hn) (fun θ x ↦ spherePlaneRotation hn θ x)
      (spherePlaneRotation_zero hn) (spherePlaneRotation_add hn)
      (measurable_spherePlaneRotation hn) (measurableSet_sphereAxisSet hn)
      (sphereTrivialization hn).toMeasurableEquiv (coe_sphereTrivialization_add hn)
      h_disint (PaperLib.MeasureTheory.isRaimiPartition_circleRaimiSet (T := 1) hr)⟩

/-- Intended-domain witness on $\mathbb{S}^2 \subset \mathbb{R}^3$: there exists a Raimi
`2`-partition of the $2$-sphere under planar rotation. -/
theorem sphere_fin_three_raimi_two :
    ∃ E : Fin 2 → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      IsRaimiPartition (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))
        (fun θ x ↦ spherePlaneRotation (by decide : 3 ≤ 3) θ x) E :=
  sphere_raimi (by decide : 3 ≤ 3) (by decide : 1 ≤ 2)

end SphereTrivialization

end Papers.arxiv_2512_08676

end
