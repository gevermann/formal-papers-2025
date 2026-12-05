module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marijan Marković,
   "Lipschitz conditions on bounded harmonic functions on the upper half-space",
   arXiv:2501.15315 (v1), https://arxiv.org/abs/2501.15315v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original authors is implied.
   See README.md. -/
public import Papers.arxiv_2501_15315.SchwarzInterior
public import TauCeti.Analysis.PDE.GreenFunction.HalfSpace

import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Converse
import TauCeti.Analysis.PDE.PoissonIntegral.HalfSpace
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Half-Space Poisson Representation and Boundary-to-Interior Hölder Regularity

This module establishes the Poisson integral representation for bounded harmonic functions on the
Euclidean upper half-space `upperHalfSpace n` that are continuous up to the boundary, differentiates
the half-space Poisson kernel vertically under the integral sign, evaluates and bounds the resulting
radial Japanese-bracket moments via Gamma and Gautschi inequalities, and derives global interior and
closure `α`-Hölder regularity from boundary `α`-Hölder continuity:

1. **Half-space Poisson integral representation (`1 ≤ n`)**: every real-valued bounded harmonic
   function `U` on `ℝⁿ₊` that is continuous on `closure(ℝⁿ₊)` equals the Poisson integral of its
   boundary trace `t ↦ U(t, 0)` over `ℝⁿ⁻¹`, proved unconditionally by combining Dirichlet
   existence on the half-space with Schwarz odd reflection across `(ℝ ∙ eₙ)ᗮ`, the mean-value
   characterization of harmonicity, and Liouville's gradient bound.
2. **Vertical derivative of the Poisson integral (`1 ≤ n`) and radial moment bound (`2 ≤ n`)**:
   the vertical derivative of the half-space Poisson kernel integrates to zero over `ℝⁿ⁻¹`, and
   for boundary `α`-Hölder data (`α ∈ (0, 1)`, `2 ≤ n`), rescaling reduces the vertical derivative
   bound to two radial moments of the Japanese bracket, bounded explicitly by
   `4 * (n - 1) ^ (1 / 2) / (1 - α) * C * xₙ ^ (α - 1)`.
3. **Boundary-to-interior regularity (`2 ≤ n`)**: for `2 ≤ n` (so the boundary hyperplane `ℝⁿ⁻¹`
   is nontrivial, matching the `n = 2` and `n ≥ 3` analysis in the source), combining the vertical
   derivative bound with interior Schwarz gradient decay and the Gehring–Martio inequality yields
   * `|∂_{xₙ} U(x', xₙ)| ≤ 4 * (n - 1) ^ (1 / 2) / (1 - α) * C * xₙ ^ (α - 1)`,
   * `‖∇U(x', xₙ)‖ ≤ 16 * (n + 1) / (1 - α) ^ 2 * C * xₙ ^ (α - 1)`,
   * `U ∈ Λ^α(ℝⁿ₊)` with `|U(x) - U(y)| ≤ 64 * (n + 1) / (α * (1 - α) ^ 2) * C * ‖x - y‖ ^ α` on
     `ℝⁿ₊` and on `closure(ℝⁿ₊)`.

## Main declarations

* `Papers.arxiv_2501_15315.eq_halfSpacePoissonIntegral_of_harmonicOnNhd`: Poisson integral
  representation
  of bounded harmonic functions on `upperHalfSpace n` (`1 ≤ n`) continuous on
  `closure (upperHalfSpace n)`.
* `Papers.arxiv_2501_15315.integral_deriv_halfSpacePoissonKernel_eq_zero`: the vertical
  derivative of the
  half-space Poisson kernel has zero integral over `ℝⁿ⁻¹` (`1 ≤ n`).
* `Papers.arxiv_2501_15315.abs_vertical_deriv_le_of_boundary_holder`: vertical partial
  derivative bound
  from boundary `α`-Hölder continuity (`2 ≤ n`).
* `Papers.arxiv_2501_15315.norm_gradient_le_of_boundary_holder`: full gradient bound from boundary
  `α`-Hölder continuity (`2 ≤ n`).
* `Papers.arxiv_2501_15315.memHolderClass_of_boundary_holder`: membership in
  `MemHolderClass α U (upperHalfSpace n)` from boundary `α`-Hölder continuity (`2 ≤ n`).
* `Papers.arxiv_2501_15315.abs_sub_le_of_boundary_holder`,
  `Papers.arxiv_2501_15315.abs_sub_le_closure_of_boundary_holder`: quantitative global
  `α`-Hölder bounds
  on `upperHalfSpace n` and `closure (upperHalfSpace n)` (`2 ≤ n`).
* `Papers.arxiv_2501_15315.holder_estimates_of_boundary_holder`: combined four-part
  boundary-to-interior
  regularity theorem (`2 ≤ n`).

## Source correspondence

* Section 1 & Section 2 of `arXiv:2501.15315v1`: `\label{TH.MAIN.1}` and its proof via the
  half-space Poisson integral representation, differentiation under the integral sign, polar/radial
  evaluation of `Jₙ`, and the Gautschi inequality for the Gamma function.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2501_15315

/-! ### Half-space Poisson integral representation via Schwarz reflection and Liouville -/

private theorem exists_abs_le_closure_upperHalfSpace {n : ℕ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : ContinuousOn U (closure (upperHalfSpace n)))
    (hbdd : Bornology.IsBounded (U '' upperHalfSpace n)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ closure (upperHalfSpace n), |U z| ≤ M := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  refine ⟨max R 0, le_max_right R 0, fun z hz ↦ ?_⟩
  have h_uhs : ∀ y ∈ upperHalfSpace n, |U y| ≤ max R 0 := fun y hy ↦
    (by simpa [mem_closedBall_zero_iff] using hR ⟨y, hy, rfl⟩ : |U y| ≤ R).trans (le_max_left R 0)
  have _ : (𝓝[upperHalfSpace n] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
  have htend : Tendsto (fun y ↦ |U y|) (𝓝[upperHalfSpace n] z) (𝓝 |U z|) := by
    simpa only [Real.norm_eq_abs] using ((hcont z hz).mono subset_closure).norm.tendsto
  exact le_of_tendsto htend (eventually_of_mem self_mem_nhdsWithin h_uhs)

private theorem lastCoord_reflection_lastBasisVec {n : ℕ} (hn : 1 ≤ n)
    (z : EuclideanSpace ℝ (Fin n)) :
    lastCoord ((ℝ ∙ lastBasisVec n)ᗮ.reflection z) = -lastCoord z := by
  rw [← inner_lastBasisVec_left hn, TauCeti.inner_reflection_orthogonal_singleton,
    inner_lastBasisVec_left hn]

private theorem reflection_lastBasisVec_eq_self_of_lastCoord_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {z : EuclideanSpace ℝ (Fin n)} (hz : lastCoord z = 0) :
    (ℝ ∙ lastBasisVec n)ᗮ.reflection z = z :=
  TauCeti.reflection_orthogonal_singleton_eq_self_of_inner_eq_zero
    (by rwa [inner_lastBasisVec_left hn])

private theorem closedBall_subset_upperHalfSpace_of_lt_half {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : 0 < lastCoord x) {r : ℝ} (hr : r < lastCoord x / 2) :
    closedBall x r ⊆ upperHalfSpace n := fun z hz ↦ by
  have hle := (abs_lastCoord_le_norm (z - x)).trans (by simpa [dist_eq_norm] using hz)
  rw [lastCoord_sub] at hle
  exact mem_upperHalfSpace_iff.mpr (by linarith [(abs_le.mp hle).1])

private theorem eq_zero_of_harmonicOnNhd_upperHalfSpace_of_boundary_zero {n : ℕ} (hn : 1 ≤ n)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} {B : ℝ}
    (hw_harm : HarmonicOnNhd w (upperHalfSpace n))
    (hw_cont : ContinuousOn w (closedUpperHalfSpace n))
    (hw_bdd : ∀ z ∈ closedUpperHalfSpace n, |w z| ≤ B)
    (hw_zero : ∀ z, lastCoord z = 0 → w z = 0) :
    ∀ x ∈ closedUpperHalfSpace n, w x = 0 := by
  let ρ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ℝ ∙ lastBasisVec n)ᗮ.reflection
  have hρ_inv : ∀ z, ρ (ρ z) = z := Submodule.reflection_reflection (ℝ ∙ lastBasisVec n)ᗮ
  have hρ_coord : ∀ z, lastCoord (ρ z) = -lastCoord z := lastCoord_reflection_lastBasisVec hn
  let W : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ if 0 ≤ lastCoord z then w z else -w (ρ z)
  have hW_zero : ∀ z, lastCoord z = 0 → W z = 0 := fun z hz ↦ by simp [W, hz.ge, hw_zero z hz]
  have hW_pos : ∀ z, 0 ≤ lastCoord z → W z = w z := fun z hz ↦ by simp [W, hz]
  have hW_neg : ∀ z, lastCoord z ≤ 0 → W z = -w (ρ z) := fun z hz ↦ by
    rcases hz.lt_or_eq with hlt | heq
    · simp [W, not_le_of_gt hlt]
    · rw [hW_zero z heq, reflection_lastBasisVec_eq_self_of_lastCoord_eq_zero hn heq,
        hw_zero z heq, neg_zero]
  have hW_odd : ∀ z, W (ρ z) = -W z := fun z ↦ by
    rcases le_total 0 (lastCoord z) with hz | hz
    · rw [hW_neg (ρ z) (by rw [hρ_coord]; linarith), hρ_inv, hW_pos z hz]
    · rw [hW_pos (ρ z) (by rw [hρ_coord]; linarith), hW_neg z hz, neg_neg]
  have hW_bdd : ∀ z, |W z| ≤ B := fun z ↦ by
    rcases le_total 0 (lastCoord z) with hz | hz
    · exact hW_pos z hz ▸ hw_bdd z (mem_closedUpperHalfSpace_iff.mpr hz)
    · rw [hW_neg z hz, abs_neg]
      exact hw_bdd (ρ z) (mem_closedUpperHalfSpace_iff.mpr (by rw [hρ_coord]; linarith))
  have hW_cont : Continuous W := by
    have hA : ContinuousOn W (closedUpperHalfSpace n) :=
      hw_cont.congr fun z hz ↦ hW_pos z (mem_closedUpperHalfSpace_iff.mp hz)
    have hB : ContinuousOn W {z | lastCoord z ≤ 0} :=
      ((hw_cont.comp ρ.continuous.continuousOn fun z hz ↦ by
        rw [Set.mem_ofPred_eq] at hz
        exact mem_closedUpperHalfSpace_iff.mpr (by rw [hρ_coord]; linarith)).neg).congr
        fun z hz ↦ hW_neg z hz
    rw [continuous_iff_continuousAt]
    intro z
    rcases lt_trichotomy 0 (lastCoord z) with hpos | heq | hlt
    · exact (hA z (mem_closedUpperHalfSpace_iff.mpr hpos.le)).continuousAt
        (Filter.mem_of_superset ((isOpen_upperHalfSpace n).mem_nhds
          (mem_upperHalfSpace_iff.mpr hpos)) (upperHalfSpace_subset_closedUpperHalfSpace n))
    · have hunion : closedUpperHalfSpace n ∪ {y | lastCoord y ≤ 0} = Set.univ := by
        ext y; simp [le_total 0 (lastCoord y)]
      rw [← continuousWithinAt_univ, ← hunion, continuousWithinAt_union]
      exact ⟨hA z (mem_closedUpperHalfSpace_iff.mpr heq.le), hB z heq.symm.le⟩
    · exact (hB z hlt.le).continuousAt (Filter.mem_of_superset
        ((isOpen_lt continuous_lastCoord continuous_const).mem_nhds hlt)
        fun _ (hy : lastCoord _ < 0) ↦ hy.le)
  have havg_pos : ∀ {x₀ : EuclideanSpace ℝ (Fin n)}, 0 < lastCoord x₀ →
      ∀ {r : ℝ}, r ∈ Ioo 0 (lastCoord x₀ / 2) → ⨍ z in ball x₀ r, W z = W x₀ := by
    intro x₀ hx₀ r hr
    have hsub := closedBall_subset_upperHalfSpace_of_lt_half hx₀ hr.2
    have hcongr : ⨍ z in ball x₀ r, W z = ⨍ z in ball x₀ r, w z :=
      setAverage_congr_fun measurableSet_ball (ae_of_all _ fun z hz ↦
        hW_pos z (mem_upperHalfSpace_iff.mp (hsub (ball_subset_closedBall hz))).le)
    rw [hcongr, (hw_harm.mono hsub).setAverage_ball_eq hr.1, hW_pos x₀ hx₀.le]
  have havg_refl : ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ),
      ⨍ y in ball x₀ r, W y = -⨍ z in ball (ρ x₀) r, W z := fun x₀ r ↦ by
    have hpre : ρ ⁻¹' ball (ρ x₀) r = ball x₀ r := by ext y; simp [mem_ball]
    have hmp := ρ.measurePreserving
    have hvol : volume.real (ball (ρ x₀) r) = volume.real (ball x₀ r) := by
      rw [measureReal_def, measureReal_def,
        ← hmp.measure_preimage_emb ρ.toMeasurableEquiv.measurableEmbedding (ball (ρ x₀) r), hpre]
    have hint : ∫ z in ball (ρ x₀) r, W z = -∫ y in ball x₀ r, W y := by
      rw [← hmp.setIntegral_preimage_emb ρ.toMeasurableEquiv.measurableEmbedding W (ball (ρ x₀) r),
        hpre]
      simp_rw [hW_odd]
      exact integral_neg W
    rw [setAverage_eq, setAverage_eq, hvol, hint, smul_eq_mul, smul_eq_mul]; ring
  have hW_harm : HarmonicOnNhd W Set.univ := by
    refine TauCeti.harmonicOnNhd_of_setAverage_ball_eq (μ := volume) isOpen_univ
      hW_cont.continuousOn fun x₀ _ ↦ ?_
    rcases lt_trichotomy 0 (lastCoord x₀) with hpos | heq | hlt
    · exact (eventually_of_mem (Ioo_mem_nhdsGT (half_pos hpos)) fun r hr ↦
        havg_pos hpos hr).frequently
    · refine (eventually_of_mem self_mem_nhdsWithin fun r (_ : 0 < r) ↦ ?_).frequently
      have hself := havg_refl x₀ r
      rw [reflection_lastBasisVec_eq_self_of_lastCoord_eq_zero hn heq.symm] at hself
      rw [hW_zero x₀ heq.symm]; linarith
    · have hρ_pos : 0 < lastCoord (ρ x₀) := by rw [hρ_coord]; linarith
      refine (eventually_of_mem (Ioo_mem_nhdsGT (half_pos hρ_pos)) fun r hr ↦ ?_).frequently
      rw [havg_refl x₀ r, havg_pos hρ_pos hr, hW_odd x₀, neg_neg]
  have hfd_zero : ∀ z : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ W z‖ ≤ 0 := fun z ↦ by
    rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
    have hR_bound : ∀ R : ℝ, 0 < R →
        ‖gradient W z‖ ≤ (harmonicSchwarzConst n * B) * R⁻¹ := fun R hR ↦
      (norm_gradient_le_of_harmonicOnNhd_ball hn hR (hW_harm.mono (subset_univ _))
        fun y _ ↦ hW_bdd y).trans_eq (by ring)
    have htend : Tendsto (fun R : ℝ ↦ (harmonicSchwarzConst n * B) * R⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul (harmonicSchwarzConst n * B)
    exact ge_of_tendsto htend ((eventually_gt_atTop (0 : ℝ)).mono hR_bound)
  have hdiff_W : ∀ z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))), DifferentiableAt ℝ W z :=
    fun z _ ↦ (hW_harm z trivial).1.differentiableAt (by norm_num)
  intro x hx
  have hsub := convex_univ.norm_image_sub_le_of_norm_fderiv_le hdiff_W
    (fun z _ ↦ hfd_zero z) trivial trivial (x := 0) (y := x)
  rwa [zero_mul, Real.norm_eq_abs, abs_nonpos_iff, sub_eq_zero, hW_zero 0 lastCoord_zero,
    hW_pos x (mem_closedUpperHalfSpace_iff.mp hx)] at hsub

/-- **Half-space Poisson integral representation**: if `U` (`1 ≤ n`) is harmonic on
`upperHalfSpace n`, continuous on `closure (upperHalfSpace n)`, and bounded on `upperHalfSpace n`,
then at every interior point `halfSpacePoint x' xn` (`0 < xn`) it equals the Poisson integral of
its boundary trace `t ↦ U (halfSpacePoint t 0)` over `ℝⁿ⁻¹`. -/
theorem eq_halfSpacePoissonIntegral_of_harmonicOnNhd {n : ℕ} (hn : 1 ≤ n)
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (upperHalfSpace n))
    (hcont : ContinuousOn U (closure (upperHalfSpace n)))
    (hbdd : Bornology.IsBounded (U '' upperHalfSpace n))
    (x' : EuclideanSpace ℝ (Fin (n - 1))) {xn : ℝ} (hxn : 0 < xn) :
    U (halfSpacePoint x' xn) =
      ∫ t : EuclideanSpace ℝ (Fin (n - 1)),
        TauCeti.halfSpacePoissonKernel n ⟨lastBasisVec n, norm_lastBasisVec hn⟩
          (halfSpacePoint x' xn) (halfSpacePoint t 0) * U (halfSpacePoint t 0) := by
  let v : {w : EuclideanSpace ℝ (Fin n) // ‖w‖ = 1} := ⟨lastBasisVec n, norm_lastBasisVec hn⟩
  have hv_uhs : {z : EuclideanSpace ℝ (Fin n) | 0 < ⟪(v : EuclideanSpace ℝ (Fin n)), z⟫} =
      upperHalfSpace n := by ext z; simp [v, inner_lastBasisVec_left hn]
  obtain ⟨M, _, hM⟩ := exists_abs_le_closure_upperHalfSpace hcont hbdd
  rw [closure_upperHalfSpace hn] at hcont hM
  let g : (ℝ ∙ (v : EuclideanSpace ℝ (Fin n)))ᗮ → ℝ := fun y ↦ U y.1
  have hy_coord : ∀ y : (ℝ ∙ (v : EuclideanSpace ℝ (Fin n)))ᗮ, lastCoord y.1 = 0 := fun y ↦ by
    rw [← inner_lastBasisVec_left hn]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2
  have hg_cont : Continuous g :=
    hcont.comp_continuous continuous_subtype_val fun y ↦
      mem_closedUpperHalfSpace_iff.mpr (hy_coord y).ge
  have hg_bdd : ∀ y, |g y| ≤ M := fun y ↦ hM y.1 (mem_closedUpperHalfSpace_iff.mpr (hy_coord y).ge)
  let uP : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun z ↦ if lastCoord z = 0 then U z else TauCeti.halfSpacePoissonIntegral v g z
  have huP_uhs : EqOn uP (TauCeti.halfSpacePoissonIntegral v g) (upperHalfSpace n) :=
    fun _ hz ↦ by simp [uP, (mem_upperHalfSpace_iff.mp hz).ne']
  have hP_harm : HarmonicOnNhd (TauCeti.halfSpacePoissonIntegral v g) (upperHalfSpace n) :=
    hv_uhs ▸ TauCeti.harmonicOnNhd_halfSpacePoissonIntegral v hg_cont.aestronglyMeasurable hg_bdd
  have huP_ev : ∀ z ∈ upperHalfSpace n, uP =ᶠ[𝓝 z] TauCeti.halfSpacePoissonIntegral v g :=
    fun z hz ↦ eventually_of_mem ((isOpen_upperHalfSpace n).mem_nhds hz) huP_uhs
  have huP_harm : HarmonicOnNhd uP (upperHalfSpace n) :=
    fun z hz ↦ (harmonicAt_congr_nhds (huP_ev z hz)).mpr (hP_harm z hz)
  have huP_bdd : ∀ z ∈ closedUpperHalfSpace n, |uP z| ≤ M := fun z hz ↦ by
    rcases (mem_closedUpperHalfSpace_iff.mp hz).eq_or_lt with hz0 | hz_pos
    · rw [show uP z = U z by simp [uP, hz0.symm]]; exact hM z hz
    · rw [huP_uhs (mem_upperHalfSpace_iff.mpr hz_pos), TauCeti.halfSpacePoissonIntegral_def]
      have hzv : 0 < ⟪(v : EuclideanSpace ℝ (Fin n)), z⟫ := by rwa [inner_lastBasisVec_left hn]
      have hKi := TauCeti.integrable_halfSpacePoissonKernel v hzv
      calc
        |∫ y : (ℝ ∙ (v : EuclideanSpace ℝ (Fin n)))ᗮ,
            TauCeti.halfSpacePoissonKernel n v z y * g y|
          ≤ ∫ y : (ℝ ∙ (v : EuclideanSpace ℝ (Fin n)))ᗮ,
              |TauCeti.halfSpacePoissonKernel n v z y * g y| := abs_integral_le_integral_abs
        _ ≤ ∫ y : (ℝ ∙ (v : EuclideanSpace ℝ (Fin n)))ᗮ,
              TauCeti.halfSpacePoissonKernel n v z y * M := by
            refine integral_mono (TauCeti.integrable_halfSpacePoissonKernel_mul v
              hg_cont.aestronglyMeasurable hg_bdd hzv).abs (hKi.mul_const M) fun y ↦ ?_
            have hKpos := TauCeti.halfSpacePoissonKernel_pos_on_hyperplane v hzv y
            rw [abs_mul, abs_of_pos hKpos]; exact mul_le_mul_of_nonneg_left (hg_bdd y) hKpos.le
        _ = M := by rw [integral_mul_const, TauCeti.integral_halfSpacePoissonKernel v hzv, one_mul]
  have huP_cont : ContinuousOn uP (closedUpperHalfSpace n) := by
    have hunion : closedUpperHalfSpace n = upperHalfSpace n ∪ {z | lastCoord z = 0} := by
      ext z; simp [le_iff_lt_or_eq, eq_comm]
    rw [hunion]
    rintro z (hz | hz)
    · exact ((hP_harm z hz).1.continuousAt.congr (huP_ev z hz).symm).continuousWithinAt
    · refine continuousWithinAt_union.mpr ⟨?_, ?_⟩
      · have hz0 : lastCoord z = 0 := hz
        let ξ : (ℝ ∙ (v : EuclideanSpace ℝ (Fin n)))ᗮ := ⟨z, by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_lastBasisVec_left hn]
          exact hz0⟩
        rw [ContinuousWithinAt, show uP z = g ξ by simp [uP, hz0, g, ξ], ← hv_uhs]
        exact (TauCeti.tendsto_halfSpacePoissonIntegral v hg_cont.aestronglyMeasurable hg_bdd
          hg_cont.continuousAt).congr'
          (eventually_of_mem self_mem_nhdsWithin fun y hy ↦ (huP_uhs (hv_uhs ▸ hy)).symm)
      · have hsub_cont : ContinuousOn U {y | lastCoord y = 0} :=
          hcont.mono fun _ (hy : lastCoord _ = 0) ↦ mem_closedUpperHalfSpace_iff.mpr hy.ge
        exact (hsub_cont.congr fun _ hy ↦ by rw [Set.mem_ofPred_eq] at hy; simp [uP, hy]) z hz
  have hw_zero := eq_zero_of_harmonicOnNhd_upperHalfSpace_of_boundary_zero hn
    (B := 2 * M) (hU.sub huP_harm) (hcont.sub huP_cont)
    (fun z hz ↦ (abs_sub _ _).trans (by linarith [hM z hz, huP_bdd z hz]))
    (fun z hz ↦ by simp [uP, hz])
  have h0 := hw_zero (halfSpacePoint x' xn)
    ((halfSpacePoint_mem_closedUpperHalfSpace_iff hn).mpr hxn.le)
  rw [sub_eq_zero.mp h0, huP_uhs ((halfSpacePoint_mem_upperHalfSpace_iff hn).mpr hxn),
    TauCeti.halfSpacePoissonIntegral_def,
    ← (boundaryHyperplaneEquiv hn).measurePreserving.integral_comp
      (boundaryHyperplaneEquiv hn).toMeasurableEquiv.measurableEmbedding
      (fun y : (ℝ ∙ lastBasisVec n)ᗮ ↦
        TauCeti.halfSpacePoissonKernel n v (halfSpacePoint x' xn) y * U y.1)]
  simp only [v, boundaryHyperplaneEquiv_apply_coe hn]

/-! ### Vertical derivative of the half-space Poisson integral and radial moment bound -/

private theorem integral_halfSpacePoissonKernel_halfSpacePoint {n : ℕ} (hn : 1 ≤ n)
    (x' : EuclideanSpace ℝ (Fin (n - 1))) {s : ℝ} (hs : 0 < s) :
    ∫ t : EuclideanSpace ℝ (Fin (n - 1)),
      TauCeti.halfSpacePoissonKernel n ⟨lastBasisVec n, norm_lastBasisVec hn⟩
        (halfSpacePoint x' s) (halfSpacePoint t 0) = 1 := by
  let v : {w : EuclideanSpace ℝ (Fin n) // ‖w‖ = 1} := ⟨lastBasisVec n, norm_lastBasisVec hn⟩
  have hsv : 0 < ⟪(v : EuclideanSpace ℝ (Fin n)), halfSpacePoint x' s⟫ := by
    rwa [inner_lastBasisVec_left hn, lastCoord_halfSpacePoint hn]
  have hpull := (boundaryHyperplaneEquiv hn).measurePreserving.integral_comp
    (boundaryHyperplaneEquiv hn).toMeasurableEquiv.measurableEmbedding
    (fun y : (ℝ ∙ lastBasisVec n)ᗮ ↦ TauCeti.halfSpacePoissonKernel n v (halfSpacePoint x' s) y)
  simpa only [v, boundaryHyperplaneEquiv_apply_coe hn] using
    hpull.trans (TauCeti.integral_halfSpacePoissonKernel v hsv)

private theorem integrable_halfSpacePoissonKernel_halfSpacePoint {n : ℕ} (hn : 1 ≤ n)
    (x' : EuclideanSpace ℝ (Fin (n - 1))) {s : ℝ} (hs : 0 < s) :
    Integrable (fun t : EuclideanSpace ℝ (Fin (n - 1)) ↦
      TauCeti.halfSpacePoissonKernel n ⟨lastBasisVec n, norm_lastBasisVec hn⟩
        (halfSpacePoint x' s) (halfSpacePoint t 0)) := by
  let v : {w : EuclideanSpace ℝ (Fin n) // ‖w‖ = 1} := ⟨lastBasisVec n, norm_lastBasisVec hn⟩
  have hsv : 0 < ⟪(v : EuclideanSpace ℝ (Fin n)), halfSpacePoint x' s⟫ := by
    rwa [inner_lastBasisVec_left hn, lastCoord_halfSpacePoint hn]
  have hint := ((boundaryHyperplaneEquiv hn).measurePreserving.integrable_comp_emb
    (boundaryHyperplaneEquiv hn).toMeasurableEquiv.measurableEmbedding).mpr
    (TauCeti.integrable_halfSpacePoissonKernel v hsv)
  simpa only [v, Function.comp_def, boundaryHyperplaneEquiv_apply_coe hn] using hint

private theorem halfSpacePoissonKernel_halfSpacePoint_eq {n : ℕ} (hn : 1 ≤ n)
    (x' t : EuclideanSpace ℝ (Fin (n - 1))) (s : ℝ) :
    TauCeti.halfSpacePoissonKernel n ⟨lastBasisVec n, norm_lastBasisVec hn⟩
        (halfSpacePoint x' s) (halfSpacePoint t 0) =
      Real.Gamma ((n : ℝ) / 2) / Real.pi ^ ((n : ℝ) / 2) *
        (s * (‖x' - t‖ ^ 2 + s ^ 2) ^ (-(n : ℝ) / 2)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hnorm_sq : ‖halfSpacePoint t 0 - halfSpacePoint x' s‖ ^ 2 = ‖x' - t‖ ^ 2 + s ^ 2 := by
    rw [← halfSpacePoint_sub, norm_sq_halfSpacePoint hn, norm_sub_rev]; ring
  have hconst : 2 * ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ =
      Real.Gamma ((n : ℝ) / 2) / Real.pi ^ ((n : ℝ) / 2) := by
    rw [TauCeti.volume_real_unitBall, finrank_euclideanSpace_fin,
      Real.Gamma_add_one (by positivity : (0 : ℝ) < (n : ℝ) / 2).ne']
    have hg_ne : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hπ_ne : Real.pi ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    field_simp [hn_pos.ne', hg_ne, hπ_ne]
  rw [TauCeti.halfSpacePoissonKernel_def, inner_lastBasisVec_left hn,
    lastCoord_halfSpacePoint hn, ← Real.sq_rpow_div_two (norm_nonneg _), hnorm_sq]
  calc
    2 * s * (((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
        (‖x' - t‖ ^ 2 + s ^ 2) ^ (-(n : ℝ) / 2))
      = 2 * ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
          (s * (‖x' - t‖ ^ 2 + s ^ 2) ^ (-(n : ℝ) / 2)) := by ring
    _ = Real.Gamma ((n : ℝ) / 2) / Real.pi ^ ((n : ℝ) / 2) *
          (s * (‖x' - t‖ ^ 2 + s ^ 2) ^ (-(n : ℝ) / 2)) := by rw [hconst]

private def poissonVerticalDeriv (n : ℕ) (x' t : EuclideanSpace ℝ (Fin (n - 1))) (s : ℝ) : ℝ :=
  Real.Gamma ((n : ℝ) / 2) / Real.pi ^ ((n : ℝ) / 2) *
    ((‖x' - t‖ ^ 2 - ((n : ℝ) - 1) * s ^ 2) / (‖x' - t‖ ^ 2 + s ^ 2) ^ ((n : ℝ) / 2 + 1))

private theorem hasDerivAt_halfSpacePoissonKernel_halfSpacePoint {n : ℕ} (hn : 1 ≤ n)
    (x' t : EuclideanSpace ℝ (Fin (n - 1))) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun u ↦
        TauCeti.halfSpacePoissonKernel n ⟨lastBasisVec n, norm_lastBasisVec hn⟩
          (halfSpacePoint x' u) (halfSpacePoint t 0))
      (poissonVerticalDeriv n x' t s) s := by
  simp_rw [halfSpacePoissonKernel_halfSpacePoint_eq hn x' t]
  set Q : ℝ → ℝ := fun u ↦ ‖x' - t‖ ^ 2 + u ^ 2
  have hQ_pos : 0 < Q s := by dsimp [Q]; positivity
  have hdQ : HasDerivAt Q (2 * s) s := by
    simpa [Q] using (hasDerivAt_pow 2 s).const_add (‖x' - t‖ ^ 2)
  have hdrpow : HasDerivAt (fun u ↦ (Q u) ^ (-(n : ℝ) / 2))
      ((Q s) ^ (-(n : ℝ) / 2 - 1) * (-(n : ℝ) / 2) * (2 * s)) s := by
    convert hdQ.rpow_const (p := -(n : ℝ) / 2) (Or.inl hQ_pos.ne') using 1; ring
  refine (((hasDerivAt_id s).mul hdrpow).const_mul
    (Real.Gamma ((n : ℝ) / 2) / Real.pi ^ ((n : ℝ) / 2))).congr_deriv ?_
  have hsplit : (Q s) ^ (-(n : ℝ) / 2) = (Q s) ^ (-(n : ℝ) / 2 - 1) * Q s := by
    rw [← Real.rpow_add_one hQ_pos.ne', sub_add_cancel]
  have hinv : (Q s) ^ (-(n : ℝ) / 2 - 1) = ((Q s) ^ ((n : ℝ) / 2 + 1))⁻¹ := by
    rw [show -(n : ℝ) / 2 - 1 = -((n : ℝ) / 2 + 1) by ring, Real.rpow_neg hQ_pos.le]
  dsimp [poissonVerticalDeriv, id]
  rw [hsplit, hinv]
  dsimp [Q]
  field_simp [(Real.rpow_pos_of_pos hQ_pos ((n : ℝ) / 2 + 1)).ne']; ring

private theorem abs_poissonVerticalDeriv_le_of_mem_Ioo {n : ℕ} (hn : 1 ≤ n)
    (x' t : EuclideanSpace ℝ (Fin (n - 1))) {xn s : ℝ} (hxn : 0 < xn)
    (hs : s ∈ Ioo (xn / 2) (2 * xn)) :
    |poissonVerticalDeriv n x' t s| ≤
      Real.Gamma ((n : ℝ) / 2) / Real.pi ^ ((n : ℝ) / 2) * (1 + 16 * ((n : ℝ) - 1)) *
        ((xn / 2) ^ 2 + ‖t - x'‖ ^ 2) ^ (-(n : ℝ) / 2) := by
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith [(by exact_mod_cast hn : (1 : ℝ) ≤ n)]
  have hc_pos : 0 < Real.Gamma ((n : ℝ) / 2) / Real.pi ^ ((n : ℝ) / 2) :=
    div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.rpow_pos_of_pos Real.pi_pos _)
  set Q₀ : ℝ := (xn / 2) ^ 2 + ‖t - x'‖ ^ 2
  have hQ₀_pos : 0 < Q₀ := by dsimp [Q₀]; positivity
  have hs_pos : 0 < s := (half_pos hxn).trans hs.1
  set Qs : ℝ := ‖x' - t‖ ^ 2 + s ^ 2
  have hQ_le : Q₀ ≤ Qs := by
    dsimp [Q₀, Qs]; rw [norm_sub_rev]
    linarith [pow_le_pow_left₀ (half_pos hxn).le hs.1.le 2]
  have hQs_pos : 0 < Qs := hQ₀_pos.trans_le hQ_le
  have hnum : |‖x' - t‖ ^ 2 - ((n : ℝ) - 1) * s ^ 2| ≤ (1 + 16 * ((n : ℝ) - 1)) * Q₀ := by
    have htri : |‖x' - t‖ ^ 2 - ((n : ℝ) - 1) * s ^ 2| ≤
        ‖x' - t‖ ^ 2 + ((n : ℝ) - 1) * s ^ 2 :=
      (abs_sub _ _).trans_eq (by
        rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (mul_nonneg hn1 (sq_nonneg _))])
    have hs_sq : s ^ 2 ≤ 16 * (xn / 2) ^ 2 := by
      linarith [pow_le_pow_left₀ hs_pos.le hs.2.le 2]
    refine htri.trans ?_
    dsimp [Q₀]; rw [norm_sub_rev t x']
    nlinarith [sq_nonneg ‖x' - t‖, sq_nonneg (xn / 2), mul_le_mul_of_nonneg_left hs_sq hn1]
  have hden : Q₀ ^ ((n : ℝ) / 2 + 1) ≤ Qs ^ ((n : ℝ) / 2 + 1) :=
    Real.rpow_le_rpow hQ₀_pos.le hQ_le (by positivity)
  have hquot : |‖x' - t‖ ^ 2 - ((n : ℝ) - 1) * s ^ 2| / Qs ^ ((n : ℝ) / 2 + 1) ≤
      (1 + 16 * ((n : ℝ) - 1)) * Q₀ ^ (-(n : ℝ) / 2) :=
    calc
      |‖x' - t‖ ^ 2 - ((n : ℝ) - 1) * s ^ 2| / Qs ^ ((n : ℝ) / 2 + 1)
        ≤ ((1 + 16 * ((n : ℝ) - 1)) * Q₀) / Qs ^ ((n : ℝ) / 2 + 1) :=
          div_le_div_of_nonneg_right hnum (Real.rpow_pos_of_pos hQs_pos _).le
      _ ≤ ((1 + 16 * ((n : ℝ) - 1)) * Q₀) / Q₀ ^ ((n : ℝ) / 2 + 1) :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hQ₀_pos _) hden
      _ = (1 + 16 * ((n : ℝ) - 1)) * (Q₀ / (Q₀ ^ ((n : ℝ) / 2) * Q₀)) := by
          rw [Real.rpow_add_one hQ₀_pos.ne']; ring
      _ = (1 + 16 * ((n : ℝ) - 1)) * Q₀ ^ (-(n : ℝ) / 2) := by
          rw [show -(n : ℝ) / 2 = -((n : ℝ) / 2) by ring, Real.rpow_neg hQ₀_pos.le]
          field_simp [hQ₀_pos.ne', (Real.rpow_pos_of_pos hQ₀_pos ((n : ℝ) / 2)).ne']
  dsimp [poissonVerticalDeriv]
  rw [abs_mul, abs_of_pos hc_pos, abs_div,
    abs_of_pos (Real.rpow_pos_of_pos hQs_pos ((n : ℝ) / 2 + 1)), mul_assoc]
  exact mul_le_mul_of_nonneg_left hquot hc_pos.le

private theorem hasDerivAt_integral_halfSpacePoissonKernel_mul {n : ℕ} (hn : 1 ≤ n)
    {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {M : ℝ}
    (hφ_meas : AEStronglyMeasurable φ) (hφ_bdd : ∀ t, |φ t| ≤ M)
    (x' : EuclideanSpace ℝ (Fin (n - 1))) {xn : ℝ} (hxn : 0 < xn) :
    Integrable (fun t ↦ poissonVerticalDeriv n x' t xn * φ t) ∧
      HasDerivAt (fun s ↦ ∫ t : EuclideanSpace ℝ (Fin (n - 1)),
          TauCeti.halfSpacePoissonKernel n ⟨lastBasisVec n, norm_lastBasisVec hn⟩
            (halfSpacePoint x' s) (halfSpacePoint t 0) * φ t)
        (∫ t : EuclideanSpace ℝ (Fin (n - 1)), poissonVerticalDeriv n x' t xn * φ t) xn := by
  let F : ℝ → EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun s t ↦
    TauCeti.halfSpacePoissonKernel n ⟨lastBasisVec n, norm_lastBasisVec hn⟩
      (halfSpacePoint x' s) (halfSpacePoint t 0) * φ t
  let F' : ℝ → EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun s t ↦
    poissonVerticalDeriv n x' t s * φ t
  let bound : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun t ↦
    Real.Gamma ((n : ℝ) / 2) / Real.pi ^ ((n : ℝ) / 2) * (1 + 16 * ((n : ℝ) - 1)) *
      ((xn / 2) ^ 2 + ‖t - x'‖ ^ 2) ^ (-(n : ℝ) / 2) * M
  have hnhds : Ioo (xn / 2) (2 * xn) ∈ 𝓝 xn := Ioo_mem_nhds (by linarith) (by linarith)
  have hbound_int : Integrable bound := by
    have hfin : (finrank ℝ (EuclideanSpace ℝ (Fin (n - 1))) : ℝ) < n := by
      rw [finrank_euclideanSpace_fin, Nat.cast_sub hn, Nat.cast_one]; linarith
    exact (((TauCeti.integrable_rpow_neg_sq_add_norm_sq volume (half_pos hxn).ne' hfin)
      |>.comp_sub_right x').const_mul _).mul_const M
  have hF_meas : ∀ᶠ s in 𝓝 xn, AEStronglyMeasurable (F s) := by
    filter_upwards [hnhds] with s hs
    exact ((integrable_halfSpacePoissonKernel_halfSpacePoint hn x'
      ((half_pos hxn).trans hs.1)).mul_bdd hφ_meas (ae_of_all _ hφ_bdd)).aestronglyMeasurable
  have hF_int : Integrable (F xn) :=
    (integrable_halfSpacePoissonKernel_halfSpacePoint hn x' hxn).mul_bdd hφ_meas
      (ae_of_all _ hφ_bdd)
  have hF'_meas : AEStronglyMeasurable (F' xn) := by
    have hcont_d : Continuous (fun t ↦ poissonVerticalDeriv n x' t xn) := by
      dsimp [poissonVerticalDeriv]
      refine continuous_const.mul (Continuous.div (by fun_prop) ?_ fun t ↦
        (Real.rpow_pos_of_pos (by positivity : 0 < ‖x' - t‖ ^ 2 + xn ^ 2) _).ne')
      exact (((continuous_const.sub continuous_id).norm.pow 2).add continuous_const).rpow_const
        fun _ ↦ Or.inl (by dsimp; positivity)
    exact hcont_d.aestronglyMeasurable.mul hφ_meas
  have hdom : ∀ᵐ t, ∀ s ∈ Ioo (xn / 2) (2 * xn), ‖F' s t‖ ≤ bound t :=
    ae_of_all _ fun t s hs ↦ by
      simp only [F', bound, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (abs_poissonVerticalDeriv_le_of_mem_Ioo hn x' t hxn hs) (hφ_bdd t)
        (abs_nonneg _) (by
          have h1 : 0 ≤ 1 + 16 * ((n : ℝ) - 1) := by
            linarith [(by exact_mod_cast hn : (1 : ℝ) ≤ n)]
          have hc : 0 ≤ Real.Gamma ((n : ℝ) / 2) / Real.pi ^ ((n : ℝ) / 2) :=
            div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
              (Real.rpow_nonneg Real.pi_pos.le _)
          exact mul_nonneg (mul_nonneg hc h1) (Real.rpow_nonneg (by positivity) _))
  have hderiv : ∀ᵐ t, ∀ s ∈ Ioo (xn / 2) (2 * xn), HasDerivAt (fun u ↦ F u t) (F' s t) s :=
    ae_of_all _ fun t s hs ↦
      (hasDerivAt_halfSpacePoissonKernel_halfSpacePoint hn x' t
        ((half_pos hxn).trans hs.1)).mul_const (φ t)
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le hnhds hF_meas hF_int hF'_meas
    hdom hbound_int hderiv

/-- **Zero-integral property of the vertical derivative of the half-space Poisson kernel**:
for `1 ≤ n`, every `x' ∈ ℝⁿ⁻¹`, and every `0 < xn`, the vertical partial derivative of
`s ↦ halfSpacePoissonKernel n eₙ (x', s) (t, 0)` at `xn` integrates to `0` over `t ∈ ℝⁿ⁻¹`. -/
theorem integral_deriv_halfSpacePoissonKernel_eq_zero {n : ℕ} (hn : 1 ≤ n)
    (x' : EuclideanSpace ℝ (Fin (n - 1))) {xn : ℝ} (hxn : 0 < xn) :
    ∫ t : EuclideanSpace ℝ (Fin (n - 1)),
      deriv (fun s ↦ TauCeti.halfSpacePoissonKernel n ⟨lastBasisVec n, norm_lastBasisVec hn⟩
        (halfSpacePoint x' s) (halfSpacePoint t 0)) xn = 0 := by
  have hd := (hasDerivAt_integral_halfSpacePoissonKernel_mul hn
    (φ := fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const (M := 1) (fun _ ↦ by norm_num) x' hxn).2
  simp only [mul_one] at hd
  have hev : (fun s ↦ ∫ t : EuclideanSpace ℝ (Fin (n - 1)),
      TauCeti.halfSpacePoissonKernel n ⟨lastBasisVec n, norm_lastBasisVec hn⟩
        (halfSpacePoint x' s) (halfSpacePoint t 0)) =ᶠ[𝓝 xn] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hxn] with s hs
    exact integral_halfSpacePoissonKernel_halfSpacePoint hn x' hs
  have hcongr : ∫ t : EuclideanSpace ℝ (Fin (n - 1)),
      deriv (fun s ↦ TauCeti.halfSpacePoissonKernel n ⟨lastBasisVec n, norm_lastBasisVec hn⟩
        (halfSpacePoint x' s) (halfSpacePoint t 0)) xn =
      ∫ t : EuclideanSpace ℝ (Fin (n - 1)), poissonVerticalDeriv n x' t xn :=
    integral_congr_ae (ae_of_all _ fun t ↦
      (hasDerivAt_halfSpacePoissonKernel_halfSpacePoint hn x' t hxn).deriv)
  rw [hcongr]
  exact hd.unique ((hasDerivAt_const xn (1 : ℝ)).congr_of_eventuallyEq hev)

/-! ### Gamma, Gautschi, and radial moment bounds for the Poisson vertical derivative -/

private theorem gamma_le_one_of_mem_Icc {u : ℝ} (hu : u ∈ Icc (1 : ℝ) 2) :
    Real.Gamma u ≤ 1 := by
  have hgu : 0 < Real.Gamma u := Real.Gamma_pos_of_pos (zero_lt_one.trans_le hu.1)
  have hconv := Real.convexOn_log_Gamma.2 (show (1 : ℝ) ∈ Ioi 0 from one_pos)
    (show (2 : ℝ) ∈ Ioi 0 from two_pos) (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hu.1) (by ring)
  simp only [Function.comp_apply, smul_eq_mul,
    show (2 - u) * 1 + (u - 1) * 2 = u by ring, Real.Gamma_one, Real.Gamma_two,
    Real.log_one, mul_zero, add_zero] at hconv
  exact (Real.log_le_log_iff hgu one_pos).mp (by rwa [Real.log_one])

private theorem gamma_one_sub_div_two_div_gamma_half_le {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Real.Gamma ((1 - α) / 2) / Real.Gamma (1 / 2) ≤ 2 / (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have ha_pos : 0 < (1 - α) / 2 := half_pos h1α
  have hg_step : (1 - α) / 2 * Real.Gamma ((1 - α) / 2) ≤ 1 := by
    rw [← Real.Gamma_add_one ha_pos.ne']
    exact gamma_le_one_of_mem_Icc ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hg_le : Real.Gamma ((1 - α) / 2) ≤ 2 / (1 - α) := (le_div_iff₀ h1α).mpr (by linarith)
  have hg_half_ge_one : 1 ≤ Real.Gamma (1 / 2) := by
    rw [Real.Gamma_one_half_eq]; exact Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
  exact (div_le_self (Real.Gamma_pos_of_pos ha_pos).le hg_half_ge_one).trans hg_le

private theorem gamma_div_gamma_halfSpace_le_sqrt {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Real.Gamma ((α + ((n : ℝ) - 1)) / 2) / Real.Gamma (((n : ℝ) - 1) / 2) ≤
      ((n : ℝ) - 1) ^ ((1 : ℝ) / 2) := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · push_cast
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.one_rpow]
    have hg_half_ge_one : 1 ≤ Real.Gamma (1 / 2) := by
      rw [Real.Gamma_one_half_eq]; exact Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
    have hg_half_pos : 0 < Real.Gamma (1 / 2) := zero_lt_one.trans_le hg_half_ge_one
    rw [div_le_one hg_half_pos]
    have hconv := Real.convexOn_log_Gamma.2 (show (1 / 2 : ℝ) ∈ Ioi 0 by norm_num)
      (show (1 : ℝ) ∈ Ioi 0 from one_pos) (sub_nonneg.mpr hα.2.le) hα.1.le (sub_add_cancel 1 α)
    simp only [Function.comp_apply, smul_eq_mul,
      show (1 - α) * (1 / 2) + α * 1 = (α + 1) / 2 by ring,
      Real.Gamma_one, Real.log_one, mul_zero, add_zero] at hconv
    have hlog_le : Real.log (Real.Gamma ((α + 1) / 2)) ≤ Real.log (Real.Gamma (1 / 2)) :=
      hconv.trans (mul_le_of_le_one_left (Real.log_nonneg hg_half_ge_one) (by linarith [hα.1]))
    exact (Real.log_le_log_iff (Real.Gamma_pos_of_pos (by linarith [hα.1])) hg_half_pos).mp hlog_le
  · have hn3_cast : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    set x : ℝ := (α + ((n : ℝ) - 3)) / 2
    set s : ℝ := 1 - α / 2
    have hgaut := gamma_add_one_div_gamma_add_le_add_rpow (show 0 < x by dsimp [x]; linarith [hα.1])
      (show s ∈ Icc (0 : ℝ) 1 from ⟨by dsimp [s]; linarith [hα.2], by dsimp [s]; linarith [hα.1]⟩)
    rw [show x + 1 = (α + ((n : ℝ) - 1)) / 2 by dsimp [x]; ring,
      show x + s = ((n : ℝ) - 1) / 2 by dsimp [x, s]; ring,
      show 1 - s = α / 2 by dsimp [s]; ring] at hgaut
    refine hgaut.trans ?_
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hα.2] : α / 2 ≤ 1 / 2))
      |>.trans (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num))

private theorem unit_scale_poissonDeriv_moment_le {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    let g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun v ↦
      (‖v‖ ^ 2 + ((n : ℝ) - 1)) * ‖v‖ ^ α * (1 + ‖v‖ ^ 2) ^ (-((n : ℝ) + 2) / 2)
    Integrable g ∧
      Real.Gamma ((n : ℝ) / 2) / Real.pi ^ ((n : ℝ) / 2) * ∫ v, g v ≤
        4 * ((n : ℝ) - 1) ^ ((1 : ℝ) / 2) / (1 - α) := by
  intro g
  let V := EuclideanSpace ℝ (Fin (n - 1))
  have hfin_nat : finrank ℝ V = n - 1 := finrank_euclideanSpace_fin
  have _ : Nontrivial V :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hfin_nat]; omega)
  set d : ℝ := (n : ℝ) - 1
  have hd_pos : 0 < d := by have : (2 : ℝ) ≤ n := mod_cast hn; dsimp [d]; linarith
  have hfin : (finrank ℝ V : ℝ) = d := by
    rw [hfin_nat, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  set r : ℝ := (n : ℝ) + 2
  have hp1_lt : (finrank ℝ V : ℝ) + (α + 2) < r := by rw [hfin]; dsimp [d, r]; linarith [hα.2]
  have hp2_lt : (finrank ℝ V : ℝ) + α < r := by rw [hfin]; dsimp [d, r]; linarith [hα.2]
  have hint1 : Integrable (fun v : V ↦ ‖v‖ ^ (α + 2) * (1 + ‖v‖ ^ 2) ^ (-r / 2)) :=
    TauCeti.integrable_norm_rpow_mul_rpow_neg_one_add_norm_sq volume (by linarith [hα.1]) hp1_lt
  have hint2 : Integrable (fun v : V ↦ ‖v‖ ^ α * (1 + ‖v‖ ^ 2) ^ (-r / 2)) :=
    TauCeti.integrable_norm_rpow_mul_rpow_neg_one_add_norm_sq volume hα.1.le hp2_lt
  have hg_split : ∀ v : V, g v = ‖v‖ ^ (α + 2) * (1 + ‖v‖ ^ 2) ^ (-r / 2) +
      d * (‖v‖ ^ α * (1 + ‖v‖ ^ 2) ^ (-r / 2)) := fun v ↦ by
    have hpow : ‖v‖ ^ 2 * ‖v‖ ^ α = ‖v‖ ^ (α + 2) := by
      rcases eq_or_ne ‖v‖ 0 with hv0 | hv_ne
      · rw [hv0, zero_pow two_ne_zero, zero_mul, Real.zero_rpow (by linarith [hα.1])]
      · rw [← Real.rpow_two, ← Real.rpow_add ((norm_nonneg v).lt_of_ne' hv_ne), add_comm]
    dsimp [g, d, r]; rw [add_mul, hpow]; ring
  refine ⟨(hint1.add (hint2.const_mul d)).congr (ae_of_all _ fun v ↦ (hg_split v).symm), ?_⟩
  rw [integral_congr_ae (ae_of_all _ hg_split), integral_add hint1 (hint2.const_mul d),
    integral_const_mul,
    TauCeti.integral_norm_rpow_mul_rpow_neg_one_add_norm_sq volume (by linarith [hα.1]) hp1_lt,
    TauCeti.integral_norm_rpow_mul_rpow_neg_one_add_norm_sq volume hα.1.le hp2_lt, hfin]
  set a : ℝ := (α + d) / 2
  set b : ℝ := (1 - α) / 2
  have ha_pos : 0 < a := by dsimp [a]; linarith [hα.1, hd_pos]
  have hb_pos : 0 < b := by dsimp [b]; linarith [hα.2]
  have hn_pos : (0 : ℝ) < n := by positivity
  have hbeta1 : beta ((d + (α + 2)) / 2) ((r - d - (α + 2)) / 2) =
      (a * Real.Gamma a * Real.Gamma b) / ((n : ℝ) / 2 * Real.Gamma ((n : ℝ) / 2)) := by
    rw [show (d + (α + 2)) / 2 = a + 1 by dsimp [a]; ring,
      show (r - d - (α + 2)) / 2 = b by dsimp [r, d, b]; ring, ProbabilityTheory.beta,
      show a + 1 + b = (n : ℝ) / 2 + 1 by dsimp [a, b, d]; ring,
      Real.Gamma_add_one ha_pos.ne', Real.Gamma_add_one (by positivity)]
  have hbeta2 : beta ((d + α) / 2) ((r - d - α) / 2) =
      (b * Real.Gamma a * Real.Gamma b) / ((n : ℝ) / 2 * Real.Gamma ((n : ℝ) / 2)) := by
    rw [show (d + α) / 2 = a by dsimp [a]; ring,
      show (r - d - α) / 2 = b + 1 by dsimp [r, d, b]; ring, ProbabilityTheory.beta,
      show a + (b + 1) = (n : ℝ) / 2 + 1 by dsimp [a, b, d]; ring,
      Real.Gamma_add_one hb_pos.ne', Real.Gamma_add_one (by positivity)]
    ring
  have hvol_d : d * volume.real (ball (0 : V) 1) =
      2 * Real.pi ^ (d / 2) / Real.Gamma (d / 2) := by
    rw [TauCeti.volume_real_unitBall, hfin, Real.Gamma_add_one (half_pos hd_pos).ne']
    have hgd : Real.Gamma (d / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hd_pos)).ne'
    field_simp [hd_pos.ne', hgd]
  have hπ_split : Real.pi ^ ((n : ℝ) / 2) = Real.pi ^ (d / 2) * Real.Gamma (1 / 2) := by
    rw [Real.Gamma_one_half_eq, Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
    congr 1; dsimp [d]; ring
  rw [hbeta1, hbeta2, hvol_d, hπ_split]
  have hgn : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hgd : Real.Gamma (d / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hd_pos)).ne'
  have hg_half : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hπd : Real.pi ^ (d / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hexact : Real.Gamma ((n : ℝ) / 2) / (Real.pi ^ (d / 2) * Real.Gamma (1 / 2)) *
      (2 * Real.pi ^ (d / 2) / Real.Gamma (d / 2) *
          (a * Real.Gamma a * Real.Gamma b / ((n : ℝ) / 2 * Real.Gamma ((n : ℝ) / 2)) / 2) +
        d * (2 * Real.pi ^ (d / 2) / Real.Gamma (d / 2) *
          (b * Real.Gamma a * Real.Gamma b / ((n : ℝ) / 2 * Real.Gamma ((n : ℝ) / 2)) / 2))) =
      (2 * (a + d * b) / (n : ℝ)) * (Real.Gamma b / Real.Gamma (1 / 2)) *
        (Real.Gamma a / Real.Gamma (d / 2)) := by
    field_simp [hn_pos.ne', hgn, hgd, hg_half, hπd]
  rw [hexact]
  have hcoef_le : 2 * (a + d * b) / (n : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hn_pos, show 2 * (a + d * b) = 2 * ((n : ℝ) - 1) - α * ((n : ℝ) - 2) by
      dsimp [a, b, d]; ring]
    nlinarith [hα.1, (by exact_mod_cast hn : (2 : ℝ) ≤ n)]
  have hb_bound := gamma_one_sub_div_two_div_gamma_half_le hα
  have ha_bound := gamma_div_gamma_halfSpace_le_sqrt hn hα
  calc
    (2 * (a + d * b) / (n : ℝ)) * (Real.Gamma b / Real.Gamma (1 / 2)) *
        (Real.Gamma a / Real.Gamma (d / 2))
      ≤ 2 * (2 / (1 - α)) * d ^ ((1 : ℝ) / 2) :=
          mul_le_mul (mul_le_mul hcoef_le hb_bound
            (div_nonneg (Real.Gamma_pos_of_pos hb_pos).le (Real.Gamma_pos_of_pos (by norm_num)).le)
            zero_le_two) ha_bound
            (div_nonneg (Real.Gamma_pos_of_pos ha_pos).le
              (Real.Gamma_pos_of_pos (half_pos hd_pos)).le)
            (mul_nonneg zero_le_two (div_nonneg zero_le_two (sub_pos.mpr hα.2).le))
    _ = 4 * ((n : ℝ) - 1) ^ ((1 : ℝ) / 2) / (1 - α) := by dsimp [d]; ring

private theorem rescaled_poissonDeriv_moment_le {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {xn : ℝ} (hxn : 0 < xn) :
    let h : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun u ↦
      Real.Gamma ((n : ℝ) / 2) / Real.pi ^ ((n : ℝ) / 2) *
        ((‖u‖ ^ 2 + ((n : ℝ) - 1) * xn ^ 2) / (‖u‖ ^ 2 + xn ^ 2) ^ ((n : ℝ) / 2 + 1)) * ‖u‖ ^ α
    Integrable h ∧
      ∫ u, h u ≤ 4 * ((n : ℝ) - 1) ^ ((1 : ℝ) / 2) / (1 - α) * xn ^ (α - 1) := by
  intro h
  let V := EuclideanSpace ℝ (Fin (n - 1))
  let g : V → ℝ := fun v ↦
    (‖v‖ ^ 2 + ((n : ℝ) - 1)) * ‖v‖ ^ α * (1 + ‖v‖ ^ 2) ^ (-((n : ℝ) + 2) / 2)
  obtain ⟨hg_int, hg_le⟩ := unit_scale_poissonDeriv_moment_le hn hα
  set c : ℝ := Real.Gamma ((n : ℝ) / 2) / Real.pi ^ ((n : ℝ) / 2)
  have hh_eq : ∀ u : V, h u = c * xn ^ (α - (n : ℝ)) * g (xn⁻¹ • u) := fun u ↦ by
    have hnorm : ‖xn⁻¹ • u‖ = xn⁻¹ * ‖u‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le)]
    have h1 : ‖u‖ ^ 2 + ((n : ℝ) - 1) * xn ^ 2 = xn ^ 2 * (‖xn⁻¹ • u‖ ^ 2 + ((n : ℝ) - 1)) := by
      rw [hnorm, mul_pow]; field_simp [hxn.ne']
    have h2 : (‖u‖ ^ 2 + xn ^ 2) ^ ((n : ℝ) / 2 + 1) =
        xn ^ ((n : ℝ) + 2) * (1 + ‖xn⁻¹ • u‖ ^ 2) ^ ((n : ℝ) / 2 + 1) := by
      have hsq : ‖u‖ ^ 2 + xn ^ 2 = xn ^ 2 * (1 + ‖xn⁻¹ • u‖ ^ 2) := by
        rw [hnorm, mul_pow]; field_simp [hxn.ne']; ring
      have hpow_xn : (xn ^ 2) ^ ((n : ℝ) / 2 + 1) = xn ^ ((n : ℝ) + 2) := by
        rw [← Real.rpow_two, ← Real.rpow_mul hxn.le]; congr 1; ring
      rw [hsq, Real.mul_rpow (by positivity) (by positivity), hpow_xn]
    have h3 : ‖u‖ ^ α = xn ^ α * ‖xn⁻¹ • u‖ ^ α := by
      rw [hnorm, Real.mul_rpow (inv_nonneg.mpr hxn.le) (norm_nonneg u), ← mul_assoc,
        Real.inv_rpow hxn.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hxn α).ne', one_mul]
    have h4 : (1 + ‖xn⁻¹ • u‖ ^ 2) ^ (-((n : ℝ) + 2) / 2) =
        1 / (1 + ‖xn⁻¹ • u‖ ^ 2) ^ ((n : ℝ) / 2 + 1) := by
      rw [show -((n : ℝ) + 2) / 2 = -((n : ℝ) / 2 + 1) by ring, Real.rpow_neg (by positivity),
        one_div]
    have hxn_exp : xn ^ (α - (n : ℝ)) = xn ^ 2 / xn ^ ((n : ℝ) + 2) * xn ^ α := by
      rw [← Real.rpow_two, ← Real.rpow_sub hxn, ← Real.rpow_add hxn]; congr 1; ring
    dsimp [h, g, c]
    rw [h1, h2, h3, h4, hxn_exp]
    have hxn_p : xn ^ ((n : ℝ) + 2) ≠ 0 := (Real.rpow_pos_of_pos hxn _).ne'
    have hbr_p : (1 + ‖xn⁻¹ • u‖ ^ 2) ^ ((n : ℝ) / 2 + 1) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hπ_p : Real.pi ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    field_simp [hxn_p, hbr_p, hπ_p]
  refine ⟨((hg_int.comp_smul (inv_ne_zero hxn.ne')).const_mul
    (c * xn ^ (α - (n : ℝ)))).congr (ae_of_all _ fun u ↦ (hh_eq u).symm), ?_⟩
  have hscale : ∫ u : V, g (xn⁻¹ • u) = xn ^ (n - 1) * ∫ v : V, g v := by
    rw [Measure.integral_comp_inv_smul_of_nonneg (μ := volume) g hxn.le,
      finrank_euclideanSpace_fin, smul_eq_mul]
  have hpow_comb : xn ^ (α - (n : ℝ)) * xn ^ (n - 1) = xn ^ (α - 1) := by
    rw [← Real.rpow_natCast xn (n - 1), ← Real.rpow_add hxn,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; congr 1; ring
  calc
    ∫ u : V, h u
      = c * xn ^ (α - (n : ℝ)) * ∫ u : V, g (xn⁻¹ • u) := by
          simp_rw [hh_eq]; exact integral_const_mul _ _
    _ = (c * ∫ v : V, g v) * (xn ^ (α - (n : ℝ)) * xn ^ (n - 1)) := by rw [hscale]; ring
    _ = (c * ∫ v : V, g v) * xn ^ (α - 1) := by rw [hpow_comb]
    _ ≤ 4 * ((n : ℝ) - 1) ^ ((1 : ℝ) / 2) / (1 - α) * xn ^ (α - 1) :=
          mul_le_mul_of_nonneg_right hg_le (Real.rpow_nonneg hxn.le _)

/-! ### Main boundary-to-interior regularity theorems -/

private theorem nonneg_of_boundary_holder {n : ℕ} (hn : 2 ≤ n) {α C : ℝ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hbdy : ∀ x' y' : EuclideanSpace ℝ (Fin (n - 1)),
      |U (halfSpacePoint x' 0) - U (halfSpacePoint y' 0)| ≤ C * ‖x' - y'‖ ^ α) :
    0 ≤ C := by
  let e₀ : EuclideanSpace ℝ (Fin (n - 1)) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have h := hbdy e₀ 0
  rw [show ‖e₀ - 0‖ = 1 by simp [e₀], Real.one_rpow, mul_one] at h
  exact (abs_nonneg _).trans h

/-- **Vertical partial derivative estimate from boundary Hölder continuity**:
for `2 ≤ n` and `α ∈ (0, 1)`, if `U` is a bounded harmonic function on `upperHalfSpace n`,
continuous on `closure (upperHalfSpace n)`, whose boundary trace satisfies
`|U (halfSpacePoint x' 0) - U (halfSpacePoint y' 0)| ≤ C * ‖x' - y'‖ ^ α` for all
`x', y' ∈ ℝⁿ⁻¹`, then
`|deriv (fun s ↦ U (halfSpacePoint x' s)) xn| ≤ 4 * (n - 1) ^ (1 / 2) / (1 - α) * C * xn ^ (α - 1)`
for every `x' ∈ ℝⁿ⁻¹` and `0 < xn`. -/
theorem abs_vertical_deriv_le_of_boundary_holder {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {C : ℝ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (upperHalfSpace n))
    (hcont : ContinuousOn U (closure (upperHalfSpace n)))
    (hbdd : Bornology.IsBounded (U '' upperHalfSpace n))
    (hbdy : ∀ x' y' : EuclideanSpace ℝ (Fin (n - 1)),
      |U (halfSpacePoint x' 0) - U (halfSpacePoint y' 0)| ≤ C * ‖x' - y'‖ ^ α)
    (x' : EuclideanSpace ℝ (Fin (n - 1))) {xn : ℝ} (hxn : 0 < xn) :
    |deriv (fun s ↦ U (halfSpacePoint x' s)) xn| ≤
      4 * ((n : ℝ) - 1) ^ ((1 : ℝ) / 2) / (1 - α) * C * xn ^ (α - 1) := by
  have hn1 : 1 ≤ n := by omega
  have hC : 0 ≤ C := nonneg_of_boundary_holder hn hbdy
  obtain ⟨M, _, hM⟩ := exists_abs_le_closure_upperHalfSpace hcont hbdd
  let φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ :=
    fun t ↦ U (halfSpacePoint t 0) - U (halfSpacePoint x' 0)
  have hbdy_mem : ∀ t : EuclideanSpace ℝ (Fin (n - 1)),
      halfSpacePoint t 0 ∈ closure (upperHalfSpace n) := fun t ↦ by
    rw [closure_upperHalfSpace hn1]
    exact (halfSpacePoint_mem_closedUpperHalfSpace_iff hn1).mpr le_rfl
  have hcont_hsp : Continuous (fun t : EuclideanSpace ℝ (Fin (n - 1)) ↦ halfSpacePoint t 0) :=
    continuous_halfSpacePoint.comp (continuous_id.prodMk continuous_const)
  have hφ_cont : Continuous φ := (hcont.comp_continuous hcont_hsp hbdy_mem).sub continuous_const
  have hφ_bdd : ∀ t, |φ t| ≤ 2 * M := fun t ↦
    (abs_sub _ _).trans (by linarith [hM _ (hbdy_mem t), hM _ (hbdy_mem x')])
  obtain ⟨hint_dφ, hd_int⟩ := hasDerivAt_integral_halfSpacePoissonKernel_mul hn1
    hφ_cont.aestronglyMeasurable hφ_bdd x' hxn
  have hev : (fun s ↦ U (halfSpacePoint x' s) - U (halfSpacePoint x' 0)) =ᶠ[𝓝 xn]
      fun s ↦ ∫ t : EuclideanSpace ℝ (Fin (n - 1)),
        TauCeti.halfSpacePoissonKernel n ⟨lastBasisVec n, norm_lastBasisVec hn1⟩
          (halfSpacePoint x' s) (halfSpacePoint t 0) * φ t := by
    filter_upwards [Ioi_mem_nhds hxn] with s hs
    have hK_int := integrable_halfSpacePoissonKernel_halfSpacePoint hn1 x' hs
    have hU_int : Integrable (fun t : EuclideanSpace ℝ (Fin (n - 1)) ↦
        TauCeti.halfSpacePoissonKernel n ⟨lastBasisVec n, norm_lastBasisVec hn1⟩
          (halfSpacePoint x' s) (halfSpacePoint t 0) * U (halfSpacePoint t 0)) :=
      hK_int.mul_bdd (hcont.comp_continuous hcont_hsp hbdy_mem).aestronglyMeasurable
        (ae_of_all _ fun t ↦ hM _ (hbdy_mem t))
    simp only [φ, mul_sub]
    rw [integral_sub hU_int (hK_int.mul_const _), integral_mul_const,
      integral_halfSpacePoissonKernel_halfSpacePoint hn1 x' hs, one_mul,
      eq_halfSpacePoissonIntegral_of_harmonicOnNhd hn1 hU hcont hbdd x' hs]
  have hdU : DifferentiableAt ℝ U (halfSpacePoint x' xn) :=
    (hU _ ((halfSpacePoint_mem_upperHalfSpace_iff hn1).mpr hxn)).1.differentiableAt (by norm_num)
  have hd_lhs : HasDerivAt (fun s ↦ U (halfSpacePoint x' s) - U (halfSpacePoint x' 0))
      (deriv (fun s ↦ U (halfSpacePoint x' s)) xn) xn := by
    have hd_main : HasDerivAt (fun s ↦ U (halfSpacePoint x' s))
        (fderiv ℝ U (halfSpacePoint x' xn) (lastBasisVec n)) xn :=
      hdU.hasFDerivAt.comp_hasDerivAt xn (hasDerivAt_halfSpacePoint_right hn1 x' xn)
    have hd_sub := hd_main.sub_const (U (halfSpacePoint x' 0))
    rwa [← hd_main.deriv] at hd_sub
  have hderiv_eq : deriv (fun s ↦ U (halfSpacePoint x' s)) xn =
      ∫ t : EuclideanSpace ℝ (Fin (n - 1)), poissonVerticalDeriv n x' t xn * φ t :=
    hd_lhs.unique (hd_int.congr_of_eventuallyEq hev)
  obtain ⟨h_rad_int, h_rad_le⟩ := rescaled_poissonDeriv_moment_le hn hα hxn
  let h : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun u ↦
    Real.Gamma ((n : ℝ) / 2) / Real.pi ^ ((n : ℝ) / 2) *
      ((‖u‖ ^ 2 + ((n : ℝ) - 1) * xn ^ 2) / (‖u‖ ^ 2 + xn ^ 2) ^ ((n : ℝ) / 2 + 1)) * ‖u‖ ^ α
  change Integrable h at h_rad_int
  have hshift_int : Integrable (fun t ↦ C * h (x' - t)) :=
    ((h_rad_int.comp_sub_right x').const_mul C).congr
      (ae_of_all _ fun t ↦ by dsimp [h]; rw [norm_sub_rev x' t])
  have hp_bound : ∀ t : EuclideanSpace ℝ (Fin (n - 1)),
      |poissonVerticalDeriv n x' t xn * φ t| ≤ C * h (x' - t) := fun t ↦ by
    have hn1_nn : (0 : ℝ) ≤ (n : ℝ) - 1 := by have : (2 : ℝ) ≤ n := mod_cast hn; linarith
    have hc_pos : 0 < Real.Gamma ((n : ℝ) / 2) / Real.pi ^ ((n : ℝ) / 2) :=
      div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.rpow_pos_of_pos Real.pi_pos _)
    have hden_pos : 0 < (‖x' - t‖ ^ 2 + xn ^ 2) ^ ((n : ℝ) / 2 + 1) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hker_le : |poissonVerticalDeriv n x' t xn| ≤
        Real.Gamma ((n : ℝ) / 2) / Real.pi ^ ((n : ℝ) / 2) *
          ((‖x' - t‖ ^ 2 + ((n : ℝ) - 1) * xn ^ 2) /
            (‖x' - t‖ ^ 2 + xn ^ 2) ^ ((n : ℝ) / 2 + 1)) := by
      dsimp [poissonVerticalDeriv]
      rw [abs_mul, abs_of_pos hc_pos, abs_div, abs_of_pos hden_pos]
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hden_pos.le) hc_pos.le
      exact (abs_sub _ _).trans_eq (by
        rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (mul_nonneg hn1_nn (sq_nonneg _))])
    have hφ_le : |φ t| ≤ C * ‖x' - t‖ ^ α := by dsimp [φ]; rw [norm_sub_rev x' t]; exact hbdy t x'
    rw [abs_mul]
    exact (mul_le_mul hker_le hφ_le (abs_nonneg _) (by positivity)).trans_eq (by dsimp [h]; ring)
  rw [hderiv_eq]
  calc
    |∫ t, poissonVerticalDeriv n x' t xn * φ t|
      ≤ ∫ t, |poissonVerticalDeriv n x' t xn * φ t| := abs_integral_le_integral_abs
    _ ≤ ∫ t, C * h (x' - t) := integral_mono hint_dφ.abs hshift_int hp_bound
    _ = C * ∫ u, h u := by rw [integral_const_mul, integral_sub_left_eq_self h volume x']
    _ ≤ C * (4 * ((n : ℝ) - 1) ^ ((1 : ℝ) / 2) / (1 - α) * xn ^ (α - 1)) :=
        mul_le_mul_of_nonneg_left h_rad_le hC
    _ = 4 * ((n : ℝ) - 1) ^ ((1 : ℝ) / 2) / (1 - α) * C * xn ^ (α - 1) := by ring

/-- **Full gradient estimate from boundary Hölder continuity**:
for `2 ≤ n` and `α ∈ (0, 1)`, if `U` is a bounded harmonic function on `upperHalfSpace n`,
continuous on `closure (upperHalfSpace n)`, whose boundary trace satisfies
`|U (halfSpacePoint x' 0) - U (halfSpacePoint y' 0)| ≤ C * ‖x' - y'‖ ^ α` for all
`x', y' ∈ ℝⁿ⁻¹`, then
`‖gradient U (halfSpacePoint x' xn)‖ ≤ 16 * (n + 1) / (1 - α) ^ 2 * C * xn ^ (α - 1)`
for every `x' ∈ ℝⁿ⁻¹` and `0 < xn`. -/
theorem norm_gradient_le_of_boundary_holder {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {C : ℝ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (upperHalfSpace n))
    (hcont : ContinuousOn U (closure (upperHalfSpace n)))
    (hbdd : Bornology.IsBounded (U '' upperHalfSpace n))
    (hbdy : ∀ x' y' : EuclideanSpace ℝ (Fin (n - 1)),
      |U (halfSpacePoint x' 0) - U (halfSpacePoint y' 0)| ≤ C * ‖x' - y'‖ ^ α)
    (x' : EuclideanSpace ℝ (Fin (n - 1))) {xn : ℝ} (hxn : 0 < xn) :
    ‖gradient U (halfSpacePoint x' xn)‖ ≤
      16 * ((n : ℝ) + 1) / (1 - α) ^ 2 * C * xn ^ (α - 1) := by
  have hn1 : 1 ≤ n := by omega
  have hC : 0 ≤ C := nonneg_of_boundary_holder hn hbdy
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  refine (norm_gradient_le_of_abs_vertical_deriv_le hn1 hα hU hbdd
    (fun y' t ht ↦ abs_vertical_deriv_le_of_boundary_holder hn hα hU hcont hbdd hbdy y' ht)
    x' hxn).trans ?_
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hsqrt_prod : ((n : ℝ) + 2) ^ ((1 : ℝ) / 2) * ((n : ℝ) - 1) ^ ((1 : ℝ) / 2) ≤
      (n : ℝ) + 1 := by
    rw [← Real.mul_rpow (by linarith) (by linarith), ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  calc
    4 * ((n : ℝ) + 2) ^ ((1 : ℝ) / 2) / (1 - α) *
        (4 * ((n : ℝ) - 1) ^ ((1 : ℝ) / 2) / (1 - α) * C) * xn ^ (α - 1)
      = 16 * (((n : ℝ) + 2) ^ ((1 : ℝ) / 2) * ((n : ℝ) - 1) ^ ((1 : ℝ) / 2)) /
          (1 - α) ^ 2 * C * xn ^ (α - 1) := by field_simp [h1α.ne']; ring
    _ ≤ 16 * ((n : ℝ) + 1) / (1 - α) ^ 2 * C * xn ^ (α - 1) := by
        have hxn_nn : 0 ≤ xn ^ (α - 1) := Real.rpow_nonneg hxn.le _
        gcongr

/-- **Global interior Hölder bound from boundary Hölder continuity**:
for `2 ≤ n` and `α ∈ (0, 1)`, if `U` is a bounded harmonic function on `upperHalfSpace n`,
continuous on `closure (upperHalfSpace n)`, whose boundary trace satisfies
`|U (halfSpacePoint x' 0) - U (halfSpacePoint y' 0)| ≤ C * ‖x' - y'‖ ^ α` for all
`x', y' ∈ ℝⁿ⁻¹`, then
`|U x - U y| ≤ 64 * (n + 1) / (α * (1 - α) ^ 2) * C * ‖x - y‖ ^ α` for all
`x, y ∈ upperHalfSpace n`. -/
theorem abs_sub_le_of_boundary_holder {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {C : ℝ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (upperHalfSpace n))
    (hcont : ContinuousOn U (closure (upperHalfSpace n)))
    (hbdd : Bornology.IsBounded (U '' upperHalfSpace n))
    (hbdy : ∀ x' y' : EuclideanSpace ℝ (Fin (n - 1)),
      |U (halfSpacePoint x' 0) - U (halfSpacePoint y' 0)| ≤ C * ‖x' - y'‖ ^ α)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ upperHalfSpace n)
    (hy : y ∈ upperHalfSpace n) :
    |U x - U y| ≤ 64 * ((n : ℝ) + 1) / (α * (1 - α) ^ 2) * C * ‖x - y‖ ^ α := by
  have hn1 : 1 ≤ n := by omega
  refine (abs_sub_le_of_norm_gradient_le_upperHalfSpace hn1 hα
    (hU.contDiffOn.of_le (by simp))
    (fun z' zn hzn ↦ norm_gradient_le_of_boundary_holder hn hα hU hcont hbdd hbdy z' hzn)
    hx hy).trans_eq ?_
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- **Hölder class membership from boundary Hölder continuity**:
every bounded harmonic function `U` on `upperHalfSpace n` (`2 ≤ n`), continuous on
`closure (upperHalfSpace n)`, whose boundary trace satisfies
`|U (halfSpacePoint x' 0) - U (halfSpacePoint y' 0)| ≤ C * ‖x' - y'‖ ^ α` for all
`x', y' ∈ ℝⁿ⁻¹` with `α ∈ (0, 1)`, belongs to `MemHolderClass α U (upperHalfSpace n)`. -/
theorem memHolderClass_of_boundary_holder {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {C : ℝ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (upperHalfSpace n))
    (hcont : ContinuousOn U (closure (upperHalfSpace n)))
    (hbdd : Bornology.IsBounded (U '' upperHalfSpace n))
    (hbdy : ∀ x' y' : EuclideanSpace ℝ (Fin (n - 1)),
      |U (halfSpacePoint x' 0) - U (halfSpacePoint y' 0)| ≤ C * ‖x' - y'‖ ^ α) :
    MemHolderClass α U (upperHalfSpace n) := by
  rw [memHolderClass_iff]
  refine ⟨64 * ((n : ℝ) + 1) / (α * (1 - α) ^ 2) * C, fun x hx y hy ↦ ?_⟩
  simpa only [Real.norm_eq_abs] using
    abs_sub_le_of_boundary_holder hn hα hU hcont hbdd hbdy hx hy

/-- **Global closure Hölder bound from boundary Hölder continuity**:
for `2 ≤ n` and `α ∈ (0, 1)`, if `U` is a bounded harmonic function on `upperHalfSpace n`,
continuous on `closure (upperHalfSpace n)`, whose boundary trace satisfies
`|U (halfSpacePoint x' 0) - U (halfSpacePoint y' 0)| ≤ C * ‖x' - y'‖ ^ α` for all
`x', y' ∈ ℝⁿ⁻¹`, then
`|U x - U y| ≤ 64 * (n + 1) / (α * (1 - α) ^ 2) * C * ‖x - y‖ ^ α` for all
`x, y ∈ closure (upperHalfSpace n)`. -/
theorem abs_sub_le_closure_of_boundary_holder {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {C : ℝ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (upperHalfSpace n))
    (hcont : ContinuousOn U (closure (upperHalfSpace n)))
    (hbdd : Bornology.IsBounded (U '' upperHalfSpace n))
    (hbdy : ∀ x' y' : EuclideanSpace ℝ (Fin (n - 1)),
      |U (halfSpacePoint x' 0) - U (halfSpacePoint y' 0)| ≤ C * ‖x' - y'‖ ^ α)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure (upperHalfSpace n))
    (hy : y ∈ closure (upperHalfSpace n)) :
    |U x - U y| ≤ 64 * ((n : ℝ) + 1) / (α * (1 - α) ^ 2) * C * ‖x - y‖ ^ α := by
  have hn1 : 1 ≤ n := by omega
  have hshift_uhs : ∀ {z : EuclideanSpace ℝ (Fin n)}, z ∈ closure (upperHalfSpace n) →
      ∀ {t : ℝ}, 0 < t → z + t • lastBasisVec n ∈ upperHalfSpace n := by
    intro z hz t ht
    rw [closure_upperHalfSpace hn1, mem_closedUpperHalfSpace_iff] at hz
    rw [mem_upperHalfSpace_iff, lastCoord_add, lastCoord_smul, lastBasisVec_def,
      lastCoord_halfSpacePoint hn1, mul_one]
    linarith
  have htend_pt : ∀ {z : EuclideanSpace ℝ (Fin n)}, z ∈ closure (upperHalfSpace n) →
      Tendsto (fun t : ℝ ↦ U (z + t • lastBasisVec n)) (𝓝[>] 0) (𝓝 (U z)) := by
    intro z hz
    have hcont_aff : Continuous (fun t : ℝ ↦ z + t • lastBasisVec n) := by fun_prop
    have ht_nhds : Tendsto (fun t : ℝ ↦ z + t • lastBasisVec n) (𝓝[>] 0) (𝓝 z) := by
      simpa using (hcont_aff.tendsto 0).mono_left nhdsWithin_le_nhds
    exact (hcont z hz).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht_nhds,
      Filter.eventually_of_mem self_mem_nhdsWithin fun _ ht ↦ subset_closure (hshift_uhs hz ht)⟩)
  refine le_of_tendsto (((htend_pt hx).sub (htend_pt hy)).abs)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦ ?_)
  have hbound := abs_sub_le_of_boundary_holder hn hα hU hcont hbdd hbdy
    (hshift_uhs hx ht) (hshift_uhs hy ht)
  rwa [add_sub_add_right_eq_sub x y (t • lastBasisVec n)] at hbound

/-- **Boundary-to-interior Hölder regularity on the upper half-space**:
for `2 ≤ n` and `α ∈ (0, 1)`, if `U` is a bounded real-valued harmonic function on
`upperHalfSpace n`, continuous on `closure (upperHalfSpace n)`, whose boundary trace satisfies
`|U (halfSpacePoint x' 0) - U (halfSpacePoint y' 0)| ≤ C * ‖x' - y'‖ ^ α` for all
`x', y' ∈ ℝⁿ⁻¹`, then `U` satisfies the vertical derivative bound with factor
`4 * (n - 1) ^ (1 / 2) / (1 - α)`, the full gradient bound with factor
`16 * (n + 1) / (1 - α) ^ 2`, belongs to `MemHolderClass α U (upperHalfSpace n)`, and satisfies
the global interior `α`-Hölder bound with factor `64 * (n + 1) / (α * (1 - α) ^ 2)`. -/
theorem holder_estimates_of_boundary_holder {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {C : ℝ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (upperHalfSpace n))
    (hcont : ContinuousOn U (closure (upperHalfSpace n)))
    (hbdd : Bornology.IsBounded (U '' upperHalfSpace n))
    (hbdy : ∀ x' y' : EuclideanSpace ℝ (Fin (n - 1)),
      |U (halfSpacePoint x' 0) - U (halfSpacePoint y' 0)| ≤ C * ‖x' - y'‖ ^ α) :
    (∀ (x' : EuclideanSpace ℝ (Fin (n - 1))) {xn : ℝ}, 0 < xn →
      |deriv (fun s ↦ U (halfSpacePoint x' s)) xn| ≤
        4 * ((n : ℝ) - 1) ^ ((1 : ℝ) / 2) / (1 - α) * C * xn ^ (α - 1)) ∧
    (∀ (x' : EuclideanSpace ℝ (Fin (n - 1))) {xn : ℝ}, 0 < xn →
      ‖gradient U (halfSpacePoint x' xn)‖ ≤
        16 * ((n : ℝ) + 1) / (1 - α) ^ 2 * C * xn ^ (α - 1)) ∧
    MemHolderClass α U (upperHalfSpace n) ∧
    (∀ x ∈ upperHalfSpace n, ∀ y ∈ upperHalfSpace n,
      |U x - U y| ≤ 64 * ((n : ℝ) + 1) / (α * (1 - α) ^ 2) * C * ‖x - y‖ ^ α) :=
  ⟨fun x' _ hxn ↦ abs_vertical_deriv_le_of_boundary_holder hn hα hU hcont hbdd hbdy x' hxn,
    fun x' _ hxn ↦ norm_gradient_le_of_boundary_holder hn hα hU hcont hbdd hbdy x' hxn,
    memHolderClass_of_boundary_holder hn hα hU hcont hbdd hbdy,
    fun _ hx _ hy ↦ abs_sub_le_of_boundary_holder hn hα hU hcont hbdd hbdy hx hy⟩

end Papers.arxiv_2501_15315
