module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lael Edwards-Costa, "Outer length billiards
   on polygons", arXiv:2510.11869, https://arxiv.org/abs/2510.11869. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11869.OnceAroundOrbit
public import Papers.arxiv_2510_11869.CenterAsymptotics

/-!
# Circle-Center Asymptotics for Small Tables

This module formalizes positive scaling covariance for once-around outer length billiard orbits,
the scaled annulus constraint, and the circle-center asymptotics theorem (`thm:centers`,
`fourth_polygons.tex:892-909`) from Lael Edwards-Costa, *Outer length billiards on polygons*
(`arXiv:2510.11869v1`), proved under standard Lean axioms.

- **Main declarations**: `relPolarArg_smul`, `outerLengthBilliard_iterate_smul`,
  `mem_nonsingularDomain_iterate`, `nonsingularDomain_smul_iff`, `wrapsAroundAt_smul_iff`,
  `mem_onceAroundOrbit_smul_iff`, `smul_hull_eq_map_hull`, `annulus_bound_smul`,
  `thm_centers_of_annulus`, `thm_centers`.
- **Source correspondence**: `fourth_polygons.tex` (`arXiv:2510.11869v1`), `thm:centers`.
- **Formalization notes**: In `thm:centers` (`fourth_polygons.tex:898-903`), the annulus width is
  $2 d C_1$ (printed as $2 d C_2$), and the constants $\varepsilon, C_3 > 0$ depend on the fixed
  diameter-1 polygon $K$ uniformly in $d \in (0, \min(1/C_2, \varepsilon)]$.
-/

public section

namespace Papers.arxiv_2510_11869

open Affine EuclideanGeometry Set ConvexBody
open scoped Affine EuclideanGeometry Pointwise Real RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "areaForm" => stdPlaneOrientation.areaForm

/-! ### Positive Scaling Covariance for Orbits and Wrapping -/

private lemma inv_smul_smul_set {d : ℝ} (hd : d ≠ 0) (K : Set Plane) :
    d⁻¹ • (d • K) = K := by
  ext z
  simp only [mem_smul_set]
  refine ⟨?_, fun hz ↦ ⟨d • z, ⟨z, hz, rfl⟩, inv_smul_smul₀ hd z⟩⟩
  rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  rwa [inv_smul_smul₀ hd]

/-- Positive scaling invariance of the relative polar argument `relPolarArg`. -/
theorem relPolarArg_smul {d : ℝ} (hd : 0 < d) (x z : Plane) :
    relPolarArg (d • x) (d • z) = relPolarArg x z := by
  rw [relPolarArg_def, relPolarArg_def]
  have hw : (⟨inner ℝ (d • x) (d • z), areaForm (d • x) (d • z)⟩ : ℂ) =
      ((d * d : ℝ) : ℂ) * ⟨inner ℝ x z, areaForm x z⟩ := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        real_inner_smul_left, real_inner_smul_right]
      ring
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
  dsimp only
  rw [hw, Complex.arg_real_mul _ (mul_pos hd hd)]

/-- Positive scaling covariance for iterates of `outerLengthBilliard` along a forward
non-singular orbit. -/
theorem outerLengthBilliard_iterate_smul {K : Set Plane} (hKc : IsCompact K) (hKv : Convex ℝ K)
    (hKne : K.Nonempty) {d : ℝ} (hd : 0 < d) {x : Plane} (hx : x ∈ nonsingularDomain K)
    (k : ℕ) :
    (outerLengthBilliard (d • K))^[k] (d • x) = d • (outerLengthBilliard K)^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact outerLengthBilliard_smul hd hKc hKv hKne (mem_nonsingularDomain_iff.mp hx k)

/-- Forward invariance of `nonsingularDomain K` under iterates of `outerLengthBilliard K`. -/
theorem mem_nonsingularDomain_iterate {K : Set Plane} {x : Plane}
    (hx : x ∈ nonsingularDomain K) (k : ℕ) :
    (outerLengthBilliard K)^[k] x ∈ nonsingularDomain K := by
  rw [mem_nonsingularDomain_iff] at hx ⊢
  intro j
  rw [← Function.iterate_add_apply]
  exact hx (j + k)

/-- Positive scaling invariance of the forward non-singular domain `nonsingularDomain`. -/
theorem nonsingularDomain_smul_iff {K : Set Plane} (hKc : IsCompact K) (hKv : Convex ℝ K)
    (hKne : K.Nonempty) {d : ℝ} (hd : 0 < d) {x : Plane} :
    d • x ∈ nonsingularDomain (d • K) ↔ x ∈ nonsingularDomain K := by
  refine ⟨fun hdx ↦ ?_, fun hx ↦ ?_⟩
  · rw [mem_nonsingularDomain_iff]
    intro k
    have hKc' : IsCompact (d • K) := hKc.image (continuous_const_smul d)
    have hKv' : Convex ℝ (d • K) := hKv.smul d
    have hKne' : (d • K).Nonempty := hKne.smul_set
    have hiter := outerLengthBilliard_iterate_smul hKc' hKv' hKne' (inv_pos.mpr hd) hdx k
    rw [inv_smul_smul_set hd.ne' K, inv_smul_smul₀ hd.ne' x] at hiter
    have hns := (isOneStepNonsingular_smul_iff (inv_pos.mpr hd)).mpr
      (mem_nonsingularDomain_iff.mp hdx k)
    rwa [inv_smul_smul_set hd.ne' K, ← hiter] at hns
  · rw [mem_nonsingularDomain_iff]
    intro k
    rw [outerLengthBilliard_iterate_smul hKc hKv hKne hd hx k]
    exact (isOneStepNonsingular_smul_iff hd).mpr (mem_nonsingularDomain_iff.mp hx k)

/-- Inverse-scaling characterization of membership in `nonsingularDomain (d • K)`. -/
theorem inv_smul_mem_nonsingularDomain_iff {K : Set Plane} (hKc : IsCompact K)
    (hKv : Convex ℝ K) (hKne : K.Nonempty) {d : ℝ} (hd : 0 < d) {x : Plane} :
    d⁻¹ • x ∈ nonsingularDomain K ↔ x ∈ nonsingularDomain (d • K) := by
  have h := (nonsingularDomain_smul_iff hKc hKv hKne hd (x := d⁻¹ • x)).symm
  rwa [smul_inv_smul₀ hd.ne' x] at h

/-- Positive scaling invariance of `WrapsAroundAt`. -/
theorem wrapsAroundAt_smul_iff {K : Set Plane} (hKc : IsCompact K) (hKv : Convex ℝ K)
    (hKne : K.Nonempty) {d : ℝ} (hd : 0 < d) {x : Plane} (hx : x ∈ nonsingularDomain K)
    (N : ℕ) :
    WrapsAroundAt (d • K) (d • x) N ↔ WrapsAroundAt K x N := by
  rw [wrapsAroundAt_iff, wrapsAroundAt_iff,
    outerLengthBilliard_iterate_smul hKc hKv hKne hd hx (2 * (N - 1)),
    outerLengthBilliard_iterate_smul hKc hKv hKne hd hx (2 * N),
    relPolarArg_smul hd, relPolarArg_smul hd]

/-- Positive scaling covariance for membership in `onceAroundOrbit`. -/
theorem mem_onceAroundOrbit_smul_iff {K : Set Plane} (hKc : IsCompact K) (hKv : Convex ℝ K)
    (hKne : K.Nonempty) {d : ℝ} (hd : 0 < d) {x y : Plane} (hx : x ∈ nonsingularDomain K) :
    y ∈ onceAroundOrbit (d • K) (d • x) ↔ d⁻¹ • y ∈ onceAroundOrbit K x := by
  rw [mem_onceAroundOrbit_iff, mem_onceAroundOrbit_iff]
  refine exists_congr fun k ↦ and_congr ?_ ?_
  · exact forall_congr' fun N ↦ imp_congr_left (wrapsAroundAt_smul_iff hKc hKv hKne hd hx N)
  · rw [outerLengthBilliard_iterate_smul hKc hKv hKne hd hx k]
    exact ⟨fun h ↦ by rw [← h, inv_smul_smul₀ hd.ne'],
      fun h ↦ by rw [h, smul_inv_smul₀ hd.ne']⟩

/-- Inverse-scaling form of `mem_onceAroundOrbit_smul_iff` for `x ∈ nonsingularDomain (d • K)`. -/
theorem mem_onceAroundOrbit_inv_smul_iff {K : Set Plane} (hKc : IsCompact K)
    (hKv : Convex ℝ K) (hKne : K.Nonempty) {d : ℝ} (hd : 0 < d) {x y : Plane}
    (hx : x ∈ nonsingularDomain (d • K)) :
    y ∈ onceAroundOrbit (d • K) x ↔ d⁻¹ • y ∈ onceAroundOrbit K (d⁻¹ • x) := by
  have hx' : d⁻¹ • x ∈ nonsingularDomain K :=
    (inv_smul_mem_nonsingularDomain_iff hKc hKv hKne hd).mpr hx
  have h := mem_onceAroundOrbit_smul_iff hKc hKv hKne hd (y := y) hx'
  rwa [smul_inv_smul₀ hd.ne' x] at h

/-- Scaling the convex hull of a polygon equals taking the convex hull of its homothetic
image. -/
theorem smul_hull_eq_map_hull {n : ℕ} (Q : Polygon Plane n) (d : ℝ) :
    d • Q.hull ℝ = (Q.map (AffineMap.homothety (0 : Plane) d)).hull ℝ := by
  rw [Polygon.hull_map]
  ext z
  simp only [mem_smul_set, mem_image, AffineMap.homothety_apply, vsub_eq_sub, sub_zero,
    vadd_eq_add, add_zero]

/-! ### Annulus Bound for Scaled Tables -/

/-- Scaled annulus constraint on `d • Q.hull ℝ`: given constants `C₁, C₂ > 0` satisfying the
unscaled annulus property on `Q.hull ℝ`, for any `0 < d ≤ 1 / C₂`, any unit-circle forward
non-singular point `x` under `d • Q.hull ℝ`, and any `y ∈ onceAroundOrbit (d • Q.hull ℝ) x`,
we have `|‖y‖ - 1| ≤ d * C₁`. -/
theorem annulus_bound_smul {n : ℕ} {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) {C₁ C₂ : ℝ} (hC₂ : 0 < C₂)
    (hcirc : ∀ x ∈ nonsingularDomain (Q.hull ℝ), C₂ ≤ ‖x‖ →
      ∀ y ∈ onceAroundOrbit (Q.hull ℝ) x, |‖y‖ - ‖x‖| ≤ C₁)
    {d : ℝ} (hd : 0 < d) (hdC₂ : d ≤ 1 / C₂) {x : Plane}
    (hx : x ∈ nonsingularDomain (d • Q.hull ℝ)) (hx_norm : ‖x‖ = 1)
    {y : Plane} (hy : y ∈ onceAroundOrbit (d • Q.hull ℝ) x) :
    |‖y‖ - 1| ≤ d * C₁ := by
  have hKc := Q.isCompact_hull
  have hKv := Q.convex_hull ℝ
  have hKne := hull_nonempty hQ
  have hx' : d⁻¹ • x ∈ nonsingularDomain (Q.hull ℝ) :=
    (inv_smul_mem_nonsingularDomain_iff hKc hKv hKne hd).mpr hx
  have hy' : d⁻¹ • y ∈ onceAroundOrbit (Q.hull ℝ) (d⁻¹ • x) :=
    (mem_onceAroundOrbit_inv_smul_iff hKc hKv hKne hd hx).mp hy
  have hx'_norm : C₂ ≤ ‖d⁻¹ • x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hd).le, hx_norm, mul_one]
    exact (le_inv_comm₀ hC₂ hd).mpr (by simpa [one_div] using hdC₂)
  have hbound := hcirc (d⁻¹ • x) hx' hx'_norm (d⁻¹ • y) hy'
  have h1 : ‖d⁻¹ • y‖ = d⁻¹ * ‖y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hd).le]
  have h2 : ‖d⁻¹ • x‖ = d⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hd).le, hx_norm, mul_one]
  have hscale : |‖y‖ - 1| = d * |‖d⁻¹ • y‖ - ‖d⁻¹ • x‖| := by
    rw [h1, h2]
    calc |‖y‖ - 1| = |d * (d⁻¹ * ‖y‖ - d⁻¹)| := by
          congr 1; field_simp [hd.ne']
      _ = |d| * |d⁻¹ * ‖y‖ - d⁻¹| := abs_mul _ _
      _ = d * |d⁻¹ * ‖y‖ - d⁻¹| := by rw [abs_of_pos hd]
  rw [hscale]
  exact mul_le_mul_of_nonneg_left hbound hd.le

/-- Variant of `annulus_bound_smul` yielding `|‖y‖ - 1| ≤ d * C₂` whenever `C₁ ≤ C₂`. -/
theorem annulus_bound_smul_of_le {n : ℕ} {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) {C₁ C₂ : ℝ} (hC₂ : 0 < C₂)
    (hC₁₂ : C₁ ≤ C₂)
    (hcirc : ∀ x ∈ nonsingularDomain (Q.hull ℝ), C₂ ≤ ‖x‖ →
      ∀ y ∈ onceAroundOrbit (Q.hull ℝ) x, |‖y‖ - ‖x‖| ≤ C₁)
    {d : ℝ} (hd : 0 < d) (hdC₂ : d ≤ 1 / C₂) {x : Plane}
    (hx : x ∈ nonsingularDomain (d • Q.hull ℝ)) (hx_norm : ‖x‖ = 1)
    {y : Plane} (hy : y ∈ onceAroundOrbit (d • Q.hull ℝ) x) :
    |‖y‖ - 1| ≤ d * C₂ :=
  (annulus_bound_smul hQ hC₂ hcirc hd hdC₂ hx hx_norm hy).trans
    (mul_le_mul_of_nonneg_left hC₁₂ hd.le)

/-! ### Main Circle-Center Asymptotics Theorems -/

/-- Parameterized circle-center asymptotics: given constants `C₁, C₂ > 0` satisfying the
once-around annulus property for a diameter-1 strictly positively convex polygon `K` with
`0 ∈ interior (K.hull ℝ)`, there exist uniform `ε, C₃ > 0` depending only on `K` and `C₁` such
that for all `0 < d < 1 / C₂` with `d ≤ ε` and every point `y` on the once-around orbit of a
unit-circle non-singular point `x` under `d • K.hull ℝ`, `|‖y‖ - 1| ≤ d * C₁` and
`circleCenter (d • K.hull ℝ) y` lies within `C₃` of the rotated symplectic polar dual curve at
`polarAngle y`. -/
theorem thm_centers_of_annulus {n : ℕ} (K : Polygon Plane n)
    (hK : K.IsStrictlyPosConvex stdPlaneOrientation)
    (h0 : (0 : Plane) ∈ interior (K.hull ℝ)) (hdiam : Metric.diam (K.hull ℝ) = 1)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hcirc : ∀ x ∈ nonsingularDomain (K.hull ℝ), C₂ ≤ ‖x‖ →
      ∀ y ∈ onceAroundOrbit (K.hull ℝ) x, |‖y‖ - ‖x‖| ≤ C₁) :
    let KBody : ConvexBody Plane :=
      ⟨K.hull ℝ, K.convex_hull ℝ, K.isCompact_hull, hull_nonempty hK⟩
    ∃ ε > (0 : ℝ), ∃ C₃ > (0 : ℝ),
      ∀ (d : ℝ) (hd : 0 < d), d < 1 / C₂ → d ≤ ε →
        ∀ x ∈ nonsingularDomain (d • K.hull ℝ), ‖x‖ = 1 →
          ∀ y ∈ onceAroundOrbit (d • K.hull ℝ) x,
            |‖y‖ - 1| ≤ d * C₁ ∧
              let θ := polarAngle y
              ‖circleCenter (d • K.hull ℝ) y -
                Convex.radialFun
                  (symplecticPolarDual (symmetrizedBody (d • KBody))
                    (zero_mem_interior_symmetrizedBody_smul h0 hd) : Set Plane)
                  (planarUnitVec θ) • !₂[-Real.sin θ, Real.cos θ]‖ ≤ C₃ := by
  intro KBody
  obtain ⟨ε, hε, C₃, hC₃, hbound⟩ :=
    circleCenter_sub_symplecticPolarDual_bound KBody h0 hdiam.le hC₁.le
  refine ⟨ε, hε, C₃, hC₃, fun d hd hdC₂ hdε x hx hx_norm y hy ↦ ?_⟩
  have hann : |‖y‖ - 1| ≤ d * C₁ :=
    annulus_bound_smul hK hC₂ hcirc hd hdC₂.le hx hx_norm hy
  refine ⟨hann, ?_⟩
  intro θ
  obtain ⟨k, -, rfl⟩ := mem_onceAroundOrbit_iff.mp hy
  have hy_ns : IsOneStepNonsingular (d • (KBody : Set Plane))
      ((outerLengthBilliard (d • K.hull ℝ))^[k] x) :=
    mem_nonsingularDomain_iff.mp hx k
  have hcenter := hbound d hd hdε ((outerLengthBilliard (d • K.hull ℝ))^[k] x) θ
    hy_ns hann (eq_norm_smul_planarUnitVec_polarAngle _)
  have htan : planarTangentVec θ = !₂[-Real.sin θ, Real.cos θ] := by
    rw [planarTangentVec_def]; rfl
  change ‖circleCenter (d • (KBody : Set Plane)) ((outerLengthBilliard (d • K.hull ℝ))^[k] x) -
    _ • planarTangentVec θ‖ ≤ C₃ at hcenter
  rwa [htan] at hcenter

/-- Uniform circle-center asymptotics for once-around outer length billiard orbits about small
rescalings `d • K.hull ℝ` of a diameter-1 strictly positively convex polygon `K` with
`0 ∈ interior (K.hull ℝ)`: there exist constants `C₁, C₂, ε, C₃ > 0` depending only on `K` such
that `C₁, C₂` witness the unscaled annulus property on `K`, and for every `0 < d < 1 / C₂` with
`d ≤ ε`, every unit-circle forward non-singular point `x` under `d • K.hull ℝ`, and every point `y`
in its once-around orbit, `y` lies in the annulus `|‖y‖ - 1| ≤ d * C₁` and its auxiliary circle
center `circleCenter (d • K.hull ℝ) y` lies within distance `C₃` of the rotated symplectic polar
dual curve at `polarAngle y`. -/
theorem thm_centers {n : ℕ} (K : Polygon Plane n)
    (hK : K.IsStrictlyPosConvex stdPlaneOrientation)
    (h0 : (0 : Plane) ∈ interior (K.hull ℝ)) (hdiam : Metric.diam (K.hull ℝ) = 1) :
    let KBody : ConvexBody Plane :=
      ⟨K.hull ℝ, K.convex_hull ℝ, K.isCompact_hull, hull_nonempty hK⟩
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ C₃ > (0 : ℝ),
      (∀ x ∈ nonsingularDomain (K.hull ℝ), C₂ ≤ ‖x‖ →
        ∀ y ∈ onceAroundOrbit (K.hull ℝ) x, |‖y‖ - ‖x‖| ≤ C₁) ∧
      ∀ (d : ℝ) (hd : 0 < d), d < 1 / C₂ → d ≤ ε →
        ∀ x ∈ nonsingularDomain (d • K.hull ℝ), ‖x‖ = 1 →
          ∀ y ∈ onceAroundOrbit (d • K.hull ℝ) x,
            |‖y‖ - 1| ≤ d * C₁ ∧
              let θ := polarAngle y
              ‖circleCenter (d • K.hull ℝ) y -
                Convex.radialFun
                  (symplecticPolarDual (symmetrizedBody (d • KBody))
                    (zero_mem_interior_symmetrizedBody_smul h0 hd) : Set Plane)
                  (planarUnitVec θ) • !₂[-Real.sin θ, Real.cos θ]‖ ≤ C₃ := by
  intro KBody
  obtain ⟨C₁, hC₁, C₂, hC₂, hcirc⟩ := thm_circle hK (interior_subset h0)
  obtain ⟨ε, hε, C₃, hC₃, hbound⟩ := thm_centers_of_annulus K hK h0 hdiam hC₁ hC₂ hcirc
  exact ⟨C₁, hC₁, C₂, hC₂, ε, hε, C₃, hC₃, hcirc, hbound⟩

end Papers.arxiv_2510_11869
