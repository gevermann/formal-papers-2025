module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Owen Melia, Daniel Fortunato, Jeremy
   Hoskins, Rebecca Willett, "Hardware Acceleration for HPS Algorithms in Two and Three
   Dimensions", arXiv:2503.17535, https://arxiv.org/abs/2503.17535v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17535.InverseScattering.GreenReciprocity
public import Papers.arxiv_2503_17535.InverseScattering.FundSolGreen
public import Papers.arxiv_2503_17535.InverseScattering.SineBasisAndSensors
public import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.FundSol

import Papers.arxiv_2503_17535.InverseScattering.FundSolSommerfeld
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Point-Source Sensor Adjoint PDE and Green Reciprocity Pairing

Helper submodule for `Papers.arxiv_2503_17535.InverseScattering` providing:
1. Free-space singular sensor adjoint field `sensorAdjointField` along with off-sensor smoothness,
   homogeneous Helmholtz property, and incoming Sommerfeld radiation condition
   (`contDiffAt_sensorAdjointField_of_ne_sensors`,
   `planarScalarLaplacian_sensorAdjointField_of_ne_sensors`,
   `isIncomingSommerfeld_sensorAdjointField`);
2. Repaired (`-k^2`) and literal (`+k^2`) point-source sensor adjoint PDE predicates
   (`HasRepairedSensorAdjointPDE`, `HasLiteralSensorAdjointPDE`), off-sensor PDE verification,
   zero-potential witness, and exterior uniqueness (`hasRepairedSensorAdjointPDE_pde_off_sensors`,
   `hasRepairedSensorAdjointPDE_zero`, `hasRepairedSensorAdjointPDE_unique`);
3. Exact Green reciprocity pairing (`repairedSensorAdjoint_reciprocity_pairing`,
   `repairedSensorAdjoint_reciprocity_pairing_of_continuous`), refutations of the literal `+k^2`
   source sign (`literalSensorAdjoint_reciprocity_neg_pairing`,
   `not_hasLiteralSensorAdjointPDE_pairing`), and a non-degenerate reciprocity witness.

## Source correspondence

- `appendix_inverse_scattering_details.tex` (Appendix D,
  `thm:adjoint`): `sensorAdjointField`, `HasRepairedSensorAdjointPDE`,
  `HasLiteralSensorAdjointPDE`, `repairedSensorAdjoint_reciprocity_pairing`.

## Formalization Notes

In Appendix D (`thm:adjoint`), relative to the forward equation
`Δu + k^2(1 + q)u = -k^2 q e^{ik⟨ŝ, x⟩}`, the point-source adjoint PDE requires `-k^2 f` on the
right-hand side (`HasRepairedSensorAdjointPDE`) rather than `+k^2 f`
(`HasLiteralSensorAdjointPDE`).
-/

public section

namespace Papers.arxiv_2503_17535

open Filter InnerProductSpace MeasureTheory Set
open scoped ContDiff Real RealInnerProductSpace Topology

/-! ### Free-Space Point-Source Sensor Adjoint Field -/

section SensorAdjointField

private lemma planarScalarLaplacian_star_helmholtzFundSol_add_sq_eq_zero {k : ℝ} (hk : 0 < k)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    Elasticity.planarScalarLaplacian (fun z ↦ star (Elasticity.helmholtzFundSol k z y)) x +
      (k ^ 2 : ℂ) * star (Elasticity.helmholtzFundSol k x y) = 0 := by
  rw [planarScalarLaplacian_star]
  simpa using congrArg star
    (Elasticity.planarScalarLaplacian_helmholtzFundSol_add_sq_eq_zero hk hxy)

private lemma radialDerivScalar_const_mul_at (c : ℂ) {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ u x) :
    Elasticity.radialDerivScalar (fun y ↦ c * u y) x = c * Elasticity.radialDerivScalar u x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [Elasticity.radialDerivScalar_of_ne_zero _ hx, Elasticity.radialDerivScalar_of_ne_zero _ hx,
      (hu.hasFDerivAt.const_mul c).fderiv]
    simp [smul_eq_mul]
    ring

private lemma isOutgoingSommerfeld_const_mul_eventually {k : ℝ} (c : ℂ)
    {u : EuclideanSpace ℝ (Fin 2) → ℂ} (hu : IsOutgoingSommerfeld k u)
    (hdiff : ∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin 2)), DifferentiableAt ℝ u x) :
    IsOutgoingSommerfeld k (fun y ↦ c * u y) := by
  rw [isOutgoingSommerfeld_def]
  have hlim : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ‖c‖ * (Real.sqrt ‖x‖ * ‖Elasticity.radialDerivScalar u x - Complex.I * (k : ℂ) * u x‖))
      (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := by
    simpa using hu.const_mul ‖c‖
  refine hlim.congr' ?_
  filter_upwards [hdiff] with x hx
  rw [radialDerivScalar_const_mul_at c hx,
    show c * Elasticity.radialDerivScalar u x - Complex.I * (k : ℂ) * (c * u x) =
      c * (Elasticity.radialDerivScalar u x - Complex.I * (k : ℂ) * u x) by ring,
    norm_mul]
  ring

private lemma radialDerivScalar_finset_sum_at {ι : Type*} (s : Finset ι)
    (g : ι → EuclideanSpace ℝ (Fin 2) → ℂ) {x : EuclideanSpace ℝ (Fin 2)}
    (hg : ∀ i ∈ s, DifferentiableAt ℝ (g i) x) :
    Elasticity.radialDerivScalar (fun y ↦ ∑ i ∈ s, g i y) x =
      ∑ i ∈ s, Elasticity.radialDerivScalar (g i) x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [Elasticity.radialDerivScalar_of_ne_zero _ hx]
    have hfd : HasFDerivAt (fun y ↦ ∑ i ∈ s, g i y)
        (∑ i ∈ s, fderiv ℝ (g i) x) x :=
      HasFDerivAt.fun_sum fun i hi ↦ (hg i hi).hasFDerivAt
    rw [hfd.fderiv, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Elasticity.radialDerivScalar_of_ne_zero _ hx]

private lemma isOutgoingSommerfeld_finset_sum_eventually {ι : Type*} {k : ℝ} (s : Finset ι)
    (g : ι → EuclideanSpace ℝ (Fin 2) → ℂ)
    (hgrad : ∀ i ∈ s, IsOutgoingSommerfeld k (g i))
    (hdiff : ∀ i ∈ s, ∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin 2)), DifferentiableAt ℝ (g i) x) :
    IsOutgoingSommerfeld k (fun y ↦ ∑ i ∈ s, g i y) := by
  classical
  rw [isOutgoingSommerfeld_def]
  have hsum_lim : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ ∑ i ∈ s,
      Real.sqrt ‖x‖ * ‖Elasticity.radialDerivScalar (g i) x - Complex.I * (k : ℂ) * g i x‖)
      (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := by
    clear hdiff
    induction s using Finset.induction with
    | empty => simp
    | @insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [← zero_add (0 : ℝ)]
      exact (hgrad a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hgrad i (Finset.mem_insert_of_mem hi))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hsum_lim
  have hall : ∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin 2)),
      ∀ i ∈ s, DifferentiableAt ℝ (g i) x := by
    clear hgrad hsum_lim
    induction s using Finset.induction with
    | empty => exact Eventually.of_forall fun _ _ hi ↦ (Finset.notMem_empty _ hi).elim
    | @insert a t ha ih =>
      have ha_ev := hdiff a (Finset.mem_insert_self a t)
      have ht_ev := ih (fun i hi ↦ hdiff i (Finset.mem_insert_of_mem hi))
      filter_upwards [ha_ev, ht_ev] with x hax htx i hi
      rcases Finset.mem_insert.mp hi with rfl | hit
      · exact hax
      · exact htx i hit
  filter_upwards [hall] with x hx
  rw [radialDerivScalar_finset_sum_at s g hx, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc Real.sqrt ‖x‖ * ‖∑ i ∈ s,
        (Elasticity.radialDerivScalar (g i) x - Complex.I * (k : ℂ) * g i x)‖
      ≤ Real.sqrt ‖x‖ * ∑ i ∈ s,
          ‖Elasticity.radialDerivScalar (g i) x - Complex.I * (k : ℂ) * g i x‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le s _) (Real.sqrt_nonneg _)
    _ = ∑ i ∈ s, Real.sqrt ‖x‖ *
          ‖Elasticity.radialDerivScalar (g i) x - Complex.I * (k : ℂ) * g i x‖ := by
        rw [Finset.mul_sum]

private lemma isIncomingSommerfeld_add_eventually {k : ℝ} {u v : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu : IsIncomingSommerfeld k u) (hv : IsIncomingSommerfeld k v)
    (hdu : ∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin 2)), DifferentiableAt ℝ u x)
    (hdv : ∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin 2)), DifferentiableAt ℝ v x) :
    IsIncomingSommerfeld k (fun x ↦ u x + v x) := by
  rw [← conj_isIncomingSommerfeld_iff] at hu hv ⊢
  let g : Bool → EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun b x ↦ if b then star (u x) else star (v x)
  have hsum : (fun x ↦ star (u x + v x)) = fun x ↦ ∑ b ∈ (Finset.univ : Finset Bool), g b x := by
    ext x; simp [g]
  rw [hsum]
  refine isOutgoingSommerfeld_finset_sum_eventually Finset.univ g
    (fun b _ ↦ by cases b <;> simpa [g] using ‹_›)
    (fun b _ ↦ by
      cases b
      · filter_upwards [hdv] with x hx; exact Complex.conjCLE.differentiableAt.comp x hx
      · filter_upwards [hdu] with x hx; exact Complex.conjCLE.differentiableAt.comp x hx)

private lemma isIncomingSommerfeld_neg {k : ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu : IsIncomingSommerfeld k u) : IsIncomingSommerfeld k (fun x ↦ -u x) := by
  rw [← conj_isIncomingSommerfeld_iff] at hu ⊢
  have hlim : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.sqrt ‖x‖ * ‖Elasticity.radialDerivScalar (fun y ↦ star (u y)) x -
        Complex.I * (k : ℂ) * star (u x)‖)
      (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := hu
  rw [isOutgoingSommerfeld_def]
  refine hlim.congr fun x ↦ ?_
  have hneg : Elasticity.radialDerivScalar (fun y ↦ star (-u y)) x =
      -Elasticity.radialDerivScalar (fun y ↦ star (u y)) x := by
    by_cases hx : x = 0
    · subst hx; simp
    · rw [Elasticity.radialDerivScalar_of_ne_zero _ hx,
        Elasticity.radialDerivScalar_of_ne_zero _ hx]
      have hfd : fderiv ℝ (fun y ↦ star (-u y)) x = -fderiv ℝ (fun y ↦ star (u y)) x := by
        rw [show (fun y ↦ star (-u y)) = -(fun y ↦ star (u y)) from funext fun y ↦ by simp,
          fderiv_neg]
      rw [hfd]; rfl
  rw [hneg, star_neg]
  congr 1
  rw [show -Elasticity.radialDerivScalar (fun y ↦ star (u y)) x -
        Complex.I * (k : ℂ) * -star (u x) =
      -(Elasticity.radialDerivScalar (fun y ↦ star (u y)) x -
        Complex.I * (k : ℂ) * star (u x)) by ring,
    norm_neg]

/-- Free-space incoming adjoint field generated by discrete sensor weights `f : Fin 100 → ℂ` on the
sensor ring: `w(x) = k^2 ∑_{j=0}^{99} f_j star(γ_k(x, x^{(j)}))`. -/
@[expose] noncomputable def sensorAdjointField (k : ℝ) (f : Fin 100 → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (k ^ 2 : ℂ) * ∑ j : Fin 100, f j * star (Elasticity.helmholtzFundSol k x (sensorRingPt j))

/-- Definitional unfolding of `sensorAdjointField`. -/
lemma sensorAdjointField_def (k : ℝ) (f : Fin 100 → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    sensorAdjointField k f x =
      (k ^ 2 : ℂ) *
        ∑ j : Fin 100, f j * star (Elasticity.helmholtzFundSol k x (sensorRingPt j)) :=
  rfl

/-- Evaluation lemma for `sensorAdjointField`. -/
@[simp, grind =] lemma sensorAdjointField_apply (k : ℝ) (f : Fin 100 → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    sensorAdjointField k f x =
      (k ^ 2 : ℂ) *
        ∑ j : Fin 100, f j * star (Elasticity.helmholtzFundSol k x (sensorRingPt j)) :=
  rfl

/-- At every point `x` distinct from all 100 sensor locations `sensorRingPt j`,
`sensorAdjointField k f` is `C^∞`. -/
theorem contDiffAt_sensorAdjointField_of_ne_sensors {k : ℝ} (hk : 0 < k) (f : Fin 100 → ℂ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ∀ j : Fin 100, x ≠ sensorRingPt j) :
    ContDiffAt ℝ ∞ (sensorAdjointField k f) x := by
  rw [show sensorAdjointField k f = fun z ↦ (k ^ 2 : ℂ) *
      ∑ j : Fin 100, f j * star (Elasticity.helmholtzFundSol k z (sensorRingPt j)) from
    funext (sensorAdjointField_def k f)]
  refine contDiffAt_const.mul (ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul ?_)
  exact Complex.conjCLE.contDiff.contDiffAt.comp x
    (Elasticity.contDiffAt_helmholtzFundSol_left hk (hx j))

/-- At every point `x` distinct from all 100 sensor locations `sensorRingPt j`,
`sensorAdjointField k f` solves the homogeneous Helmholtz equation `Δw + k^2 w = 0`. -/
theorem planarScalarLaplacian_sensorAdjointField_of_ne_sensors {k : ℝ} (hk : 0 < k)
    (f : Fin 100 → ℂ) {x : EuclideanSpace ℝ (Fin 2)} (hx : ∀ j : Fin 100, x ≠ sensorRingPt j) :
    Elasticity.planarScalarLaplacian (sensorAdjointField k f) x +
      (k ^ 2 : ℂ) * sensorAdjointField k f x = 0 := by
  have hterm : ∀ j : Fin 100, ContDiffAt ℝ ∞
      (fun z ↦ f j * star (Elasticity.helmholtzFundSol k z (sensorRingPt j))) x := fun j ↦
    contDiffAt_const.mul (Complex.conjCLE.contDiff.contDiffAt.comp x
      (Elasticity.contDiffAt_helmholtzFundSol_left hk (hx j)))
  have hsum_d (i : Fin 2) : ∀ᶠ z in 𝓝 x,
      Elasticity.planarPartial i
        (fun w ↦ ∑ j : Fin 100, f j * star (Elasticity.helmholtzFundSol k w (sensorRingPt j))) z =
      ∑ j : Fin 100, Elasticity.planarPartial i
        (fun w ↦ f j * star (Elasticity.helmholtzFundSol k w (sensorRingPt j))) z := by
    have hev : ∀ j : Fin 100, ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2
        (fun w ↦ f j * star (Elasticity.helmholtzFundSol k w (sensorRingPt j))) z := fun j ↦
      ((hterm j).of_le (by simp)).eventually (by decide)
    rw [← Filter.eventually_all] at hev
    filter_upwards [hev] with z hz
    exact Elasticity.planarPartial_sum Finset.univ i fun j _ ↦
      (hz j).differentiableAt (by norm_num)
  have hlap_sum : Elasticity.planarScalarLaplacian
      (fun w ↦ ∑ j : Fin 100, f j * star (Elasticity.helmholtzFundSol k w (sensorRingPt j))) x =
      ∑ j : Fin 100, Elasticity.planarScalarLaplacian
        (fun w ↦ f j * star (Elasticity.helmholtzFundSol k w (sensorRingPt j))) x := by
    rw [Elasticity.planarScalarLaplacian_def,
      Elasticity.planarPartial_congr_nhds 0 (hsum_d 0),
      Elasticity.planarPartial_congr_nhds 1 (hsum_d 1),
      Elasticity.planarPartial_sum Finset.univ 0
        (fun j _ ↦ ((hterm j).of_le (by norm_num)).differentiableAt_planarPartial 0),
      Elasticity.planarPartial_sum Finset.univ 1
        (fun j _ ↦ ((hterm j).of_le (by norm_num)).differentiableAt_planarPartial 1),
      ← Finset.sum_add_distrib]
    rfl
  have hconst_lap : Elasticity.planarScalarLaplacian (sensorAdjointField k f) x =
      (k ^ 2 : ℂ) * Elasticity.planarScalarLaplacian
        (fun w ↦ ∑ j : Fin 100,
          f j * star (Elasticity.helmholtzFundSol k w (sensorRingPt j))) x := by
    rw [show sensorAdjointField k f = fun w ↦ (k ^ 2 : ℂ) *
        ∑ j : Fin 100, f j * star (Elasticity.helmholtzFundSol k w (sensorRingPt j)) from
      funext (sensorAdjointField_def k f)]
    have hpart (i : Fin 2) :
        Elasticity.planarPartial i (fun w ↦ (k ^ 2 : ℂ) *
          ∑ j : Fin 100, f j * star (Elasticity.helmholtzFundSol k w (sensorRingPt j))) =
        fun w ↦ (k ^ 2 : ℂ) * Elasticity.planarPartial i
          (fun z ↦ ∑ j : Fin 100,
            f j * star (Elasticity.helmholtzFundSol k z (sensorRingPt j))) w :=
      funext fun w ↦ Elasticity.planarPartial_const_mul i _ _ w
    rw [Elasticity.planarScalarLaplacian_def, hpart 0, hpart 1,
      Elasticity.planarPartial_const_mul, Elasticity.planarPartial_const_mul,
      Elasticity.planarScalarLaplacian_def]
    ring
  have hzero : ∀ j : Fin 100,
      Elasticity.planarScalarLaplacian
        (fun w ↦ f j * star (Elasticity.helmholtzFundSol k w (sensorRingPt j))) x +
      (k ^ 2 : ℂ) * (f j * star (Elasticity.helmholtzFundSol k x (sensorRingPt j))) = 0 := by
    intro j
    have hp (i : Fin 2) :
        Elasticity.planarPartial i
          (fun w ↦ f j * star (Elasticity.helmholtzFundSol k w (sensorRingPt j))) =
        fun w ↦ f j * Elasticity.planarPartial i
          (fun z ↦ star (Elasticity.helmholtzFundSol k z (sensorRingPt j))) w :=
      funext fun w ↦ Elasticity.planarPartial_const_mul i _ _ w
    have hlap_j : Elasticity.planarScalarLaplacian
        (fun w ↦ f j * star (Elasticity.helmholtzFundSol k w (sensorRingPt j))) x =
        f j * Elasticity.planarScalarLaplacian
          (fun z ↦ star (Elasticity.helmholtzFundSol k z (sensorRingPt j))) x := by
      rw [Elasticity.planarScalarLaplacian_def, hp 0, hp 1,
        Elasticity.planarPartial_const_mul, Elasticity.planarPartial_const_mul,
        Elasticity.planarScalarLaplacian_def]
      ring
    rw [hlap_j]
    exact by
      linear_combination
        f j * planarScalarLaplacian_star_helmholtzFundSol_add_sq_eq_zero hk (hx j)
  rw [hconst_lap, hlap_sum, sensorAdjointField_def]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  linear_combination (k ^ 2 : ℂ) * hzero j

/-- `sensorAdjointField k f` satisfies the incoming 2D Sommerfeld radiation condition for all
`k > 0` and all sensor weights `f : Fin 100 → ℂ`. -/
theorem isIncomingSommerfeld_sensorAdjointField {k : ℝ} (hk : 0 < k) (f : Fin 100 → ℂ) :
    IsIncomingSommerfeld k (sensorAdjointField k f) := by
  rw [← conj_isIncomingSommerfeld_iff]
  have hstar_eq : (fun x ↦ star (sensorAdjointField k f x)) =
      fun x ↦ ∑ j : Fin 100,
        ((k ^ 2 : ℂ) * star (f j)) * Elasticity.helmholtzFundSol k x (sensorRingPt j) := by
    ext x
    rw [sensorAdjointField_apply]
    simp only [star_mul, star_sum, star_pow, Complex.star_def, Complex.conj_ofReal,
      starRingEnd_self_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hstar_eq]
  have hdiff_g : ∀ j : Fin 100, ∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin 2)),
      DifferentiableAt ℝ (fun z ↦ Elasticity.helmholtzFundSol k z (sensorRingPt j)) x := fun j ↦ by
    rw [Filter.eventually_iff_exists_mem]
    refine ⟨(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 5)ᶜ,
      Filter.mem_cocompact.mpr ⟨Metric.closedBall 0 5, isCompact_closedBall _ _, Subset.rfl⟩,
      fun x hx ↦ ?_⟩
    simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have hne : x ≠ sensorRingPt j := fun h ↦ by
      have hn := norm_sensorRingPt j; rw [← h] at hn; linarith
    exact (Elasticity.contDiffAt_helmholtzFundSol_left hk hne).differentiableAt (by simp)
  refine isOutgoingSommerfeld_finset_sum_eventually Finset.univ _
    (fun j _ ↦ isOutgoingSommerfeld_const_mul_eventually _
      (isOutgoingSommerfeld_helmholtzFundSol hk (sensorRingPt j)) (hdiff_g j))
    (fun j _ ↦ by
      filter_upwards [hdiff_g j] with x hx
      exact hx.const_mul _)

end SensorAdjointField

/-! ### Repaired Point-Source Sensor Adjoint PDE and Green Reciprocity Pairing -/

section SensorAdjointReciprocity

/-- Repaired point-source sensor adjoint PDE predicate for discrete sensor weights `f : Fin 100 → ℂ`
(`thm:adjoint`, repaired `-k^2` RHS): `w_adj` decomposes as `sensorAdjointField k f + w_scatt`
with globally `C^2` scattered component `w_scatt` solving
`Δw_scatt + k^2(1 + q₀)w_scatt = -k^2 q₀ * sensorAdjointField k f` on `ℝ^2` and satisfying
`IsIncomingSommerfeld k w_scatt`. -/
def HasRepairedSensorAdjointPDE (k : ℝ) (q₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f : Fin 100 → ℂ) (w_adj : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop :=
  ∃ w_scatt : EuclideanSpace ℝ (Fin 2) → ℂ,
    w_adj = sensorAdjointField k f + w_scatt ∧
    ContDiff ℝ 2 w_scatt ∧
    (∀ x, Elasticity.planarScalarLaplacian w_scatt x +
      (k ^ 2 : ℂ) * (1 + (q₀ x : ℂ)) * w_scatt x =
      -(k ^ 2 : ℂ) * (q₀ x : ℂ) * sensorAdjointField k f x) ∧
    IsIncomingSommerfeld k w_scatt

/-- Definitional unfolding of `HasRepairedSensorAdjointPDE`. -/
lemma hasRepairedSensorAdjointPDE_def (k : ℝ) (q₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f : Fin 100 → ℂ) (w_adj : EuclideanSpace ℝ (Fin 2) → ℂ) :
    HasRepairedSensorAdjointPDE k q₀ f w_adj ↔
      ∃ w_scatt : EuclideanSpace ℝ (Fin 2) → ℂ,
        w_adj = sensorAdjointField k f + w_scatt ∧
        ContDiff ℝ 2 w_scatt ∧
        (∀ x, Elasticity.planarScalarLaplacian w_scatt x +
          (k ^ 2 : ℂ) * (1 + (q₀ x : ℂ)) * w_scatt x =
          -(k ^ 2 : ℂ) * (q₀ x : ℂ) * sensorAdjointField k f x) ∧
        IsIncomingSommerfeld k w_scatt :=
  Iff.rfl

/-- Characterization of `HasRepairedSensorAdjointPDE`. -/
@[simp, grind =] lemma hasRepairedSensorAdjointPDE_iff (k : ℝ) (q₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f : Fin 100 → ℂ) (w_adj : EuclideanSpace ℝ (Fin 2) → ℂ) :
    HasRepairedSensorAdjointPDE k q₀ f w_adj ↔
      ∃ w_scatt : EuclideanSpace ℝ (Fin 2) → ℂ,
        w_adj = sensorAdjointField k f + w_scatt ∧
        ContDiff ℝ 2 w_scatt ∧
        (∀ x, Elasticity.planarScalarLaplacian w_scatt x +
          (k ^ 2 : ℂ) * (1 + (q₀ x : ℂ)) * w_scatt x =
          -(k ^ 2 : ℂ) * (q₀ x : ℂ) * sensorAdjointField k f x) ∧
        IsIncomingSommerfeld k w_scatt :=
  Iff.rfl

/-- Literal (sign-erroneous) point-source sensor adjoint PDE predicate with `+k^2` right-hand side
(`Δw + k^2(1 + q₀)w = +k^2 ∑ f_j δ_{x^{(j)}}`): `w_adj` decomposes as
`-sensorAdjointField k f + w_scatt` with globally `C^2` incoming scattered component `w_scatt`
solving `Δw_scatt + k^2(1 + q₀)w_scatt = k^2 q₀ * sensorAdjointField k f`. -/
def HasLiteralSensorAdjointPDE (k : ℝ) (q₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f : Fin 100 → ℂ) (w_adj : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop :=
  ∃ w_scatt : EuclideanSpace ℝ (Fin 2) → ℂ,
    w_adj = -sensorAdjointField k f + w_scatt ∧
    ContDiff ℝ 2 w_scatt ∧
    (∀ x, Elasticity.planarScalarLaplacian w_scatt x +
      (k ^ 2 : ℂ) * (1 + (q₀ x : ℂ)) * w_scatt x =
      (k ^ 2 : ℂ) * (q₀ x : ℂ) * sensorAdjointField k f x) ∧
    IsIncomingSommerfeld k w_scatt

/-- Definitional unfolding of `HasLiteralSensorAdjointPDE`. -/
lemma hasLiteralSensorAdjointPDE_def (k : ℝ) (q₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f : Fin 100 → ℂ) (w_adj : EuclideanSpace ℝ (Fin 2) → ℂ) :
    HasLiteralSensorAdjointPDE k q₀ f w_adj ↔
      ∃ w_scatt : EuclideanSpace ℝ (Fin 2) → ℂ,
        w_adj = -sensorAdjointField k f + w_scatt ∧
        ContDiff ℝ 2 w_scatt ∧
        (∀ x, Elasticity.planarScalarLaplacian w_scatt x +
          (k ^ 2 : ℂ) * (1 + (q₀ x : ℂ)) * w_scatt x =
          (k ^ 2 : ℂ) * (q₀ x : ℂ) * sensorAdjointField k f x) ∧
        IsIncomingSommerfeld k w_scatt :=
  Iff.rfl

/-- Characterization of `HasLiteralSensorAdjointPDE`. -/
@[simp, grind =] lemma hasLiteralSensorAdjointPDE_iff (k : ℝ) (q₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f : Fin 100 → ℂ) (w_adj : EuclideanSpace ℝ (Fin 2) → ℂ) :
    HasLiteralSensorAdjointPDE k q₀ f w_adj ↔
      ∃ w_scatt : EuclideanSpace ℝ (Fin 2) → ℂ,
        w_adj = -sensorAdjointField k f + w_scatt ∧
        ContDiff ℝ 2 w_scatt ∧
        (∀ x, Elasticity.planarScalarLaplacian w_scatt x +
          (k ^ 2 : ℂ) * (1 + (q₀ x : ℂ)) * w_scatt x =
          (k ^ 2 : ℂ) * (q₀ x : ℂ) * sensorAdjointField k f x) ∧
        IsIncomingSommerfeld k w_scatt :=
  Iff.rfl

/-- Any solution of `HasRepairedSensorAdjointPDE k q₀ f w_adj` (`k > 0`) is locally `C^2` and
satisfies `(Δ + k^2(1 + q₀)) w_adj = 0` at every point off the 100 sensors, as well as the
global incoming Sommerfeld radiation condition. -/
theorem hasRepairedSensorAdjointPDE_pde_off_sensors {k : ℝ} (hk : 0 < k)
    {q₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {f : Fin 100 → ℂ}
    {w_adj : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hadj : HasRepairedSensorAdjointPDE k q₀ f w_adj) :
    (∀ x : EuclideanSpace ℝ (Fin 2), (∀ j : Fin 100, x ≠ sensorRingPt j) →
      ContDiffAt ℝ 2 w_adj x ∧
      Elasticity.planarScalarLaplacian w_adj x +
        (k ^ 2 : ℂ) * (1 + (q₀ x : ℂ)) * w_adj x = 0) ∧
    IsIncomingSommerfeld k w_adj := by
  obtain ⟨w_scatt, rfl, hscatt_cd, hscatt_pde, hscatt_rad⟩ := hadj
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · have hs_cd : ContDiffAt ℝ 2 (sensorAdjointField k f) x :=
      (contDiffAt_sensorAdjointField_of_ne_sensors hk f hx).of_le (by simp)
    have hcd : ContDiffAt ℝ 2 (sensorAdjointField k f + w_scatt) x :=
      hs_cd.add hscatt_cd.contDiffAt
    refine ⟨hcd, ?_⟩
    have hnear : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 (sensorAdjointField k f) y :=
      hs_cd.eventually (by decide)
    have hpart_ev (j : Fin 2) :
        Elasticity.planarPartial j (sensorAdjointField k f + w_scatt) =ᶠ[𝓝 x]
          fun y ↦ Elasticity.planarPartial j (sensorAdjointField k f) y +
            Elasticity.planarPartial j w_scatt y := by
      filter_upwards [hnear] with y hy
      rw [Elasticity.planarPartial_def, Elasticity.planarPartial_def, Elasticity.planarPartial_def]
      have hfd := (hy.differentiableAt (by norm_num)).hasFDerivAt.add
        (hscatt_cd.differentiable (by norm_num) y).hasFDerivAt
      rw [hfd.fderiv]
      rfl
    have hlap_add : Elasticity.planarScalarLaplacian (sensorAdjointField k f + w_scatt) x =
        Elasticity.planarScalarLaplacian (sensorAdjointField k f) x +
          Elasticity.planarScalarLaplacian w_scatt x := by
      rw [Elasticity.planarScalarLaplacian_def,
        Elasticity.planarPartial_congr_nhds 0 (hpart_ev 0),
        Elasticity.planarPartial_congr_nhds 1 (hpart_ev 1),
        Elasticity.planarPartial_add 0 (hs_cd.differentiableAt_planarPartial 0)
          (hscatt_cd.contDiffAt.differentiableAt_planarPartial 0),
        Elasticity.planarPartial_add 1 (hs_cd.differentiableAt_planarPartial 1)
          (hscatt_cd.contDiffAt.differentiableAt_planarPartial 1),
        Elasticity.planarScalarLaplacian_def, Elasticity.planarScalarLaplacian_def]
      ring
    rw [hlap_add, Pi.add_apply]
    linear_combination planarScalarLaplacian_sensorAdjointField_of_ne_sensors hk f hx +
      hscatt_pde x
  · have hds : ∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin 2)),
        DifferentiableAt ℝ (sensorAdjointField k f) x := by
      rw [Filter.eventually_iff_exists_mem]
      refine ⟨(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 5)ᶜ,
        Filter.mem_cocompact.mpr ⟨Metric.closedBall 0 5, isCompact_closedBall _ _, Subset.rfl⟩,
        fun x hx ↦ ?_⟩
      simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
      exact (contDiffAt_sensorAdjointField_of_ne_sensors hk f fun j h ↦ by
        have hn := norm_sensorRingPt j; rw [← h] at hn; linarith).differentiableAt (by simp)
    exact isIncomingSommerfeld_add_eventually (isIncomingSommerfeld_sensorAdjointField hk f)
      hscatt_rad hds (Eventually.of_forall fun x ↦ hscatt_cd.differentiable (by norm_num) x)

/-- Non-vacuity witness at `q₀ = 0`: `sensorAdjointField k f` solves
`HasRepairedSensorAdjointPDE k 0 f (sensorAdjointField k f)` for every `k : ℝ` and
`f : Fin 100 → ℂ`. -/
theorem hasRepairedSensorAdjointPDE_zero (k : ℝ) (f : Fin 100 → ℂ) :
    HasRepairedSensorAdjointPDE k 0 f (sensorAdjointField k f) := by
  refine ⟨0, by simp, contDiff_const, fun x ↦ ?_, ?_⟩
  · have hp0 : Elasticity.planarPartial 0 (0 : EuclideanSpace ℝ (Fin 2) → ℂ) = 0 := by
      ext y; simp [Elasticity.planarPartial_def]
    have hp1 : Elasticity.planarPartial 1 (0 : EuclideanSpace ℝ (Fin 2) → ℂ) = 0 := by
      ext y; simp [Elasticity.planarPartial_def]
    simp [Elasticity.planarScalarLaplacian_def, hp0, hp1]
  · rw [isIncomingSommerfeld_def]
    refine tendsto_const_nhds.congr fun x ↦ ?_
    simp [Elasticity.radialDerivScalar_def]

/-- Exterior uniqueness for `HasRepairedSensorAdjointPDE`: if `k > 0`, `R₀ ≥ 0`,
`supp q₀ ⊆ Metric.closedBall 0 R₀`, and both `w₁, w₂` satisfy `HasRepairedSensorAdjointPDE k q₀ f`,
then `w₁` and `w₂` agree identically on `{x | R₀ < ‖x‖}`. -/
theorem hasRepairedSensorAdjointPDE_unique {k R₀ : ℝ} {q₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {f : Fin 100 → ℂ} {w₁ w₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hk : 0 < k) (hR₀ : 0 ≤ R₀) (hsupp : Function.support q₀ ⊆ Metric.closedBall 0 R₀)
    (hw₁ : HasRepairedSensorAdjointPDE k q₀ f w₁)
    (hw₂ : HasRepairedSensorAdjointPDE k q₀ f w₂) :
    ∀ x : EuclideanSpace ℝ (Fin 2), R₀ < ‖x‖ → w₁ x = w₂ x := by
  obtain ⟨u₁, rfl, hu₁_cd, hu₁_pde, hu₁_rad⟩ := hw₁
  obtain ⟨u₂, rfl, hu₂_cd, hu₂_pde, hu₂_rad⟩ := hw₂
  let d : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ star (u₁ x - u₂ x)
  have hd_cd : ContDiff ℝ 2 d := Complex.conjCLE.contDiff.comp (hu₁_cd.sub hu₂_cd)
  have hd_pde : ∀ x, Elasticity.planarScalarLaplacian d x +
      (k ^ 2 : ℂ) * (1 + (q₀ x : ℂ)) * d x = 0 := fun x ↦ by
    have hsub : Elasticity.planarScalarLaplacian (fun y ↦ u₁ y - u₂ y) x +
        (k ^ 2 : ℂ) * (1 + (q₀ x : ℂ)) * (u₁ x - u₂ x) = 0 := by
      rw [planarScalarLaplacian_sub hu₁_cd hu₂_cd]
      linear_combination hu₁_pde x - hu₂_pde x
    have hconj := congrArg star hsub
    rw [star_add, ← planarScalarLaplacian_star] at hconj
    simpa [d] using hconj
  have hd_rad : IsOutgoingSommerfeld k d := by
    change IsOutgoingSommerfeld k (fun x ↦ star (u₁ x - u₂ x))
    rw [conj_isIncomingSommerfeld_iff,
      show (fun x ↦ u₁ x - u₂ x) = fun x ↦ u₁ x + (-u₂ x) from funext fun x ↦ sub_eq_add_neg _ _]
    exact isIncomingSommerfeld_add_eventually hu₁_rad (isIncomingSommerfeld_neg hu₂_rad)
      (Eventually.of_forall fun x ↦ hu₁_cd.differentiable (by norm_num) x)
      (Eventually.of_forall fun x ↦ (hu₂_cd.differentiable (by norm_num) x).neg)
  have hd_zero := (exterior_homogeneous_helmholtz_eq_zero hk hR₀
    (hsupp.trans fun x hx ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
    hd_cd hd_pde hd_rad).2
  intro x hx
  have hdiff0 : u₁ x - u₂ x = 0 := star_eq_zero.mp (hd_zero x hx)
  simp [sub_eq_zero.mp hdiff0]

/-- Equivalence between `HasLiteralSensorAdjointPDE` and `HasRepairedSensorAdjointPDE` upon
negation of the adjoint solution. -/
theorem hasLiteralSensorAdjointPDE_iff_neg (k : ℝ) (q₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f : Fin 100 → ℂ) (w_adj : EuclideanSpace ℝ (Fin 2) → ℂ) :
    HasLiteralSensorAdjointPDE k q₀ f w_adj ↔ HasRepairedSensorAdjointPDE k q₀ f (-w_adj) := by
  have hlap_neg (u : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
      Elasticity.planarScalarLaplacian (fun y ↦ -u y) x =
        -Elasticity.planarScalarLaplacian u x := by
    have hp (j : Fin 2) :
        Elasticity.planarPartial j (fun y ↦ -u y) = fun y ↦ -Elasticity.planarPartial j u y :=
      funext fun y ↦ Elasticity.planarPartial_neg j u y
    rw [Elasticity.planarScalarLaplacian_def, hp 0, hp 1, Elasticity.planarPartial_neg,
      Elasticity.planarPartial_neg, Elasticity.planarScalarLaplacian_def]
    ring
  constructor
  · rintro ⟨w_scatt, rfl, hcd, hpde, hrad⟩
    refine ⟨-w_scatt, by ext x; simp [add_comm], hcd.neg, fun x ↦ ?_,
      isIncomingSommerfeld_neg hrad⟩
    rw [show (-w_scatt : EuclideanSpace ℝ (Fin 2) → ℂ) = fun y ↦ -w_scatt y from rfl,
      hlap_neg]
    linear_combination -(hpde x)
  · rintro ⟨w_scatt, hneg, hcd, hpde, hrad⟩
    refine ⟨-w_scatt, ?_, hcd.neg, fun x ↦ ?_, isIncomingSommerfeld_neg hrad⟩
    · ext x
      have hx := congrArg (fun φ : EuclideanSpace ℝ (Fin 2) → ℂ ↦ -φ x) hneg
      simp only [Pi.neg_apply, neg_neg, Pi.add_apply] at hx
      rw [hx]; simp [add_comm]
    · rw [show (-w_scatt : EuclideanSpace ℝ (Fin 2) → ℂ) = fun y ↦ -w_scatt y from rfl,
        hlap_neg]
      linear_combination -(hpde x)

private lemma integrableOn_finset_sum {ι : Type*} (s : Finset ι)
    (S : Set (EuclideanSpace ℝ (Fin 2))) (F : ι → EuclideanSpace ℝ (Fin 2) → ℂ)
    (hF : ∀ i ∈ s, IntegrableOn (F i) S) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, F i x) S := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_sum {ι : Type*} (s : Finset ι)
    (S : Set (EuclideanSpace ℝ (Fin 2))) (F : ι → EuclideanSpace ℝ (Fin 2) → ℂ)
    (hF : ∀ i ∈ s, IntegrableOn (F i) S) :
    ∫ x in S, (∑ i ∈ s, F i x) = ∑ i ∈ s, ∫ x in S, F i x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    have ha_int := hF a (Finset.mem_insert_self a t)
    have ht_int := integrableOn_finset_sum t S F fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add ha_int ht_int, ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

private lemma setIntegral_closedBall_eq_of_support {R₀ R : ℝ} (hR : R₀ ≤ R)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (h0 : ∀ x : EuclideanSpace ℝ (Fin 2),
      x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R₀ → φ x = 0) :
    ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R, φ x =
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R₀, φ x := by
  rw [← integral_indicator measurableSet_closedBall, ← integral_indicator measurableSet_closedBall]
  congr 1; ext x
  by_cases h1 : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R <;>
    by_cases h2 : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R₀
  · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
  · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2]; exact h0 x h2
  · exact absurd (Metric.closedBall_subset_closedBall hR h2) h1
  · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]

/-- **Point-Source Sensor Adjoint Green Reciprocity Pairing (`thm:adjoint`)**:
For `0 < k`, `0 ≤ R₀ < 5`, compactly supported `q, v` in `Metric.closedBall 0 R₀` with
`IntegrableOn q (closedBall 0 R₀)` and
`IntegrableOn (fun x ↦ v x * (u₀ x + uInc x)) (closedBall 0 R₀)`, if `w_fwd` solves the repaired
linearized forward derivative PDE `(Δ + k^2(1 + q)) w_fwd = -k^2 v (u₀ + uInc)` with outgoing
Sommerfeld radiation and `w_adj` solves `HasRepairedSensorAdjointPDE k q f w_adj`, then
`∑ j : Fin 100, w_fwd (sensorRingPt j) * star (f j)` equals
`∫ x, v x * star (w_adj x * star (u₀ x + uInc x))`. -/
theorem repairedSensorAdjoint_reciprocity_pairing {k R₀ : ℝ}
    {q : EuclideanSpace ℝ (Fin 2) → ℝ}
    {v u₀ uInc w_fwd w_adj : EuclideanSpace ℝ (Fin 2) → ℂ} {f : Fin 100 → ℂ}
    (hk : 0 < k) (hR₀ : 0 ≤ R₀) (hR₀_lt : R₀ < 5)
    (hsupp_q : Function.support q ⊆ Metric.closedBall 0 R₀)
    (hsupp_v : Function.support v ⊆ Metric.closedBall 0 R₀)
    (hq_int : IntegrableOn q (Metric.closedBall 0 R₀))
    (hv_int : IntegrableOn (fun x ↦ v x * (u₀ x + uInc x)) (Metric.closedBall 0 R₀))
    (hw_cd : ContDiff ℝ 2 w_fwd)
    (hw_pde : ∀ x, Elasticity.planarScalarLaplacian w_fwd x +
      (k ^ 2 : ℂ) * (1 + (q x : ℂ)) * w_fwd x = -(k ^ 2 : ℂ) * v x * (u₀ x + uInc x))
    (hw_rad : IsOutgoingSommerfeld k w_fwd)
    (hadj : HasRepairedSensorAdjointPDE k q f w_adj) :
    ∑ j : Fin 100, w_fwd (sensorRingPt j) * star (f j) =
      ∫ x : EuclideanSpace ℝ (Fin 2), v x * star (w_adj x * star (u₀ x + uInc x)) := by
  obtain ⟨w_scatt, rfl, hscatt_cd, hscatt_pde, hscatt_rad⟩ := hadj
  let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 R₀
  have hD_comp : IsCompact D := isCompact_closedBall 0 R₀
  let g_scatt : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ star (w_scatt x)
  have hg_cd : ContDiff ℝ 2 g_scatt := Complex.conjCLE.contDiff.comp hscatt_cd
  have hg_rad : IsOutgoingSommerfeld k g_scatt :=
    (conj_isIncomingSommerfeld_iff k w_scatt).mpr hscatt_rad
  have hhelm_fwd : ∀ x, R₀ < ‖x‖ →
      Elasticity.planarScalarLaplacian w_fwd x + (k ^ 2 : ℂ) * w_fwd x = 0 := fun x hx ↦ by
    have hnot : x ∉ D := by simpa [D, Metric.mem_closedBall, dist_zero_right] using hx.not_ge
    have hq0 : q x = 0 := by_contra fun h ↦ hnot (hsupp_q (Function.mem_support.mpr h))
    have hv0 : v x = 0 := by_contra fun h ↦ hnot (hsupp_v (Function.mem_support.mpr h))
    have h1 := hw_pde x; rw [hq0, hv0] at h1; simpa using h1
  have hhelm_g : ∀ x, R₀ < ‖x‖ →
      Elasticity.planarScalarLaplacian g_scatt x + (k ^ 2 : ℂ) * g_scatt x = 0 := fun x hx ↦ by
    have hnot : x ∉ D := by simpa [D, Metric.mem_closedBall, dist_zero_right] using hx.not_ge
    have hq0 : q x = 0 := by_contra fun h ↦ hnot (hsupp_q (Function.mem_support.mpr h))
    have h1 := congrArg star (hscatt_pde x)
    rw [star_add, ← planarScalarLaplacian_star, hq0] at h1
    simpa [g_scatt] using h1
  have hbnd_scatt := boundary_green_pairing_tendsto_zero hk hR₀ hw_cd hg_cd hhelm_fwd hhelm_g
    hw_rad hg_rad
  have hpiece1_pt : ∀ x : EuclideanSpace ℝ (Fin 2),
      g_scatt x * Elasticity.planarScalarLaplacian w_fwd x -
        w_fwd x * Elasticity.planarScalarLaplacian g_scatt x =
      (k ^ 2 : ℂ) * ((q x : ℂ) * w_fwd x * star (sensorAdjointField k f x) -
        v x * (u₀ x + uInc x) * g_scatt x) := fun x ↦ by
    have h1 := hw_pde x
    have h2 := congrArg star (hscatt_pde x)
    rw [star_add, ← planarScalarLaplacian_star] at h2
    dsimp only [g_scatt]
    simp only [Complex.star_def, map_add, map_mul, map_one, map_neg, map_pow,
      Complex.conj_ofReal] at h1 h2 ⊢
    linear_combination starRingEnd ℂ (w_scatt x) * h1 - w_fwd x * h2
  have hpiece1_tend : Tendsto (fun R' : ℝ ↦ (k ^ 2 : ℂ) * ∫ x in D,
      ((q x : ℂ) * w_fwd x * star (sensorAdjointField k f x) -
        v x * (u₀ x + uInc x) * g_scatt x)) atTop (𝓝 0) := by
    refine hbnd_scatt.congr' ?_
    filter_upwards [eventually_ge_atTop R₀] with R' hR'
    have hgreen := planarGreenSecondIdentityClosedBall (f := w_fwd) (g := g_scatt)
      (le_trans hR₀ hR') hw_cd hg_cd
    rw [← hgreen, setIntegral_congr_fun measurableSet_closedBall fun x _ ↦ hpiece1_pt x,
      integral_const_mul, setIntegral_closedBall_eq_of_support hR']
    intro x hx
    have hq0 : q x = 0 := by_contra fun h ↦ hx (hsupp_q (Function.mem_support.mpr h))
    have hv0 : v x = 0 := by_contra fun h ↦ hx (hsupp_v (Function.mem_support.mpr h))
    simp [hq0, hv0]
  have hk2_ne : (k ^ 2 : ℂ) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hk.ne')
  have hpiece1_diff0 : ∫ x in D,
      ((q x : ℂ) * w_fwd x * star (sensorAdjointField k f x) -
        v x * (u₀ x + uInc x) * g_scatt x) = 0 :=
    (mul_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hpiece1_tend)).resolve_left hk2_ne
  have hs_cont : ContinuousOn (fun x ↦ star (sensorAdjointField k f x)) D := fun x hx ↦ by
    have hx_lt : ∀ j : Fin 100, x ≠ sensorRingPt j := fun j h ↦ by
      have hn := norm_sensorRingPt j
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      rw [← h] at hn; linarith
    exact (Complex.conjCLE.continuous.continuousAt.comp
      ((contDiffAt_sensorAdjointField_of_ne_sensors hk f hx_lt).continuousAt)).continuousWithinAt
  have hq_c_int : IntegrableOn (fun x ↦ (q x : ℂ)) D :=
    Complex.ofRealCLM.integrable_comp hq_int
  have hqw_int : IntegrableOn (fun x ↦ (q x : ℂ) * w_fwd x) D :=
    hq_c_int.mul_continuousOn hw_cd.continuous.continuousOn hD_comp
  have hqs_int : IntegrableOn (fun x ↦ (q x : ℂ) * w_fwd x * star (sensorAdjointField k f x)) D :=
    hqw_int.mul_continuousOn hs_cont hD_comp
  have hvg_int : IntegrableOn (fun x ↦ v x * (u₀ x + uInc x) * g_scatt x) D :=
    hv_int.mul_continuousOn hg_cd.continuous.continuousOn hD_comp
  have hpiece1 : ∫ x in D, (q x : ℂ) * w_fwd x * star (sensorAdjointField k f x) =
      ∫ x in D, v x * (u₀ x + uInc x) * g_scatt x := by
    rw [integral_sub hqs_int hvg_int] at hpiece1_diff0
    exact sub_eq_zero.mp hpiece1_diff0
  let F_fwd : EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun x ↦ (k ^ 2 : ℂ) * ((q x : ℂ) * w_fwd x + v x * (u₀ x + uInc x))
  have hsupp_F : Function.support F_fwd ⊆ D := fun x hx ↦ by
    rw [Function.mem_support] at hx
    by_contra hxD
    have hq0 : q x = 0 := by_contra fun h ↦ hxD (hsupp_q (Function.mem_support.mpr h))
    have hv0 : v x = 0 := by_contra fun h ↦ hxD (hsupp_v (Function.mem_support.mpr h))
    exact hx (by simp [F_fwd, hq0, hv0])
  have hpde_F : ∀ x, Elasticity.planarScalarLaplacian w_fwd x + (k ^ 2 : ℂ) * w_fwd x =
      -F_fwd x := fun x ↦ by
    dsimp only [F_fwd]; linear_combination hw_pde x
  have hgreen_j : ∀ j : Fin 100, w_fwd (sensorRingPt j) =
      ∫ x in D, F_fwd x * Elasticity.helmholtzFundSol k x (sensorRingPt j) := fun j ↦ by
    have hz : R₀ < ‖sensorRingPt j‖ := by rw [norm_sensorRingPt j]; exact hR₀_lt
    rw [closedBall_fundSol_green_pairing hk hR₀ hz hsupp_F hw_cd hpde_F hw_rad]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    have hF0 : F_fwd x = 0 := by_contra fun h ↦ hx (hsupp_F (Function.mem_support.mpr h))
    simp [hF0]
  have hj_cont : ∀ j : Fin 100,
      ContinuousOn (fun x ↦ Elasticity.helmholtzFundSol k x (sensorRingPt j)) D := fun j x hx ↦ by
    have hne : x ≠ sensorRingPt j := fun h ↦ by
      have hn := norm_sensorRingPt j
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      rw [← h] at hn; linarith
    exact (Elasticity.contDiffAt_helmholtzFundSol_left hk hne).continuousAt.continuousWithinAt
  have hF_int : IntegrableOn F_fwd D :=
    (hqw_int.add hv_int).const_mul (k ^ 2 : ℂ)
  have hj_int : ∀ j : Fin 100, IntegrableOn
      (fun x ↦ (F_fwd x * Elasticity.helmholtzFundSol k x (sensorRingPt j)) * star (f j)) D :=
    fun j ↦ ((hF_int.mul_continuousOn (hj_cont j) hD_comp).mul_const (star (f j)))
  have hsum_eq : ∑ j : Fin 100, w_fwd (sensorRingPt j) * star (f j) =
      (∫ x in D, (q x : ℂ) * w_fwd x * star (sensorAdjointField k f x)) +
        (∫ x in D, v x * (u₀ x + uInc x) * star (sensorAdjointField k f x)) := by
    have h1 : ∑ j : Fin 100, w_fwd (sensorRingPt j) * star (f j) =
        ∑ j : Fin 100,
          ∫ x in D, (F_fwd x * Elasticity.helmholtzFundSol k x (sensorRingPt j)) * star (f j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hgreen_j j, ← integral_mul_const]
    rw [h1, ← setIntegral_finset_sum Finset.univ D
      (fun j x ↦ (F_fwd x * Elasticity.helmholtzFundSol k x (sensorRingPt j)) * star (f j))
      fun j _ ↦ hj_int j]
    have hpt_sum : ∀ x : EuclideanSpace ℝ (Fin 2),
        ∑ j : Fin 100, (F_fwd x * Elasticity.helmholtzFundSol k x (sensorRingPt j)) * star (f j) =
        (q x : ℂ) * w_fwd x * star (sensorAdjointField k f x) +
          v x * (u₀ x + uInc x) * star (sensorAdjointField k f x) := fun x ↦ by
      have hstar_s : star (sensorAdjointField k f x) =
          (k ^ 2 : ℂ) * ∑ j : Fin 100,
            star (f j) * Elasticity.helmholtzFundSol k x (sensorRingPt j) := by
        rw [sensorAdjointField_apply]
        simp
      rw [← add_mul, hstar_s, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [F_fwd]; ring
    rw [setIntegral_congr_fun measurableSet_closedBall fun x _ ↦ hpt_sum x,
      integral_add hqs_int (hv_int.mul_continuousOn hs_cont hD_comp)]
  have hvs_int : IntegrableOn (fun x ↦ v x * (u₀ x + uInc x) * star (sensorAdjointField k f x)) D :=
    hv_int.mul_continuousOn hs_cont hD_comp
  rw [hsum_eq, hpiece1, ← integral_add hvg_int hvs_int]
  have hcomb_pt : ∀ x : EuclideanSpace ℝ (Fin 2),
      v x * (u₀ x + uInc x) * g_scatt x + v x * (u₀ x + uInc x) * star (sensorAdjointField k f x) =
      v x * star ((sensorAdjointField k f + w_scatt) x * star (u₀ x + uInc x)) := fun x ↦ by
    dsimp only [g_scatt]
    simp only [Pi.add_apply, star_add, star_mul, star_star]
    ring
  rw [setIntegral_congr_fun measurableSet_closedBall fun x _ ↦ hcomb_pt x]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
  have hv0 : v x = 0 := by_contra fun h ↦ hx (hsupp_v (Function.mem_support.mpr h))
  simp [hv0]

/-- Convenience wrapper for `repairedSensorAdjoint_reciprocity_pairing` when `q, v, u₀, uInc` are
globally continuous. -/
theorem repairedSensorAdjoint_reciprocity_pairing_of_continuous {k R₀ : ℝ}
    {q : EuclideanSpace ℝ (Fin 2) → ℝ}
    {v u₀ uInc w_fwd w_adj : EuclideanSpace ℝ (Fin 2) → ℂ} {f : Fin 100 → ℂ}
    (hk : 0 < k) (hR₀ : 0 ≤ R₀) (hR₀_lt : R₀ < 5)
    (hsupp_q : Function.support q ⊆ Metric.closedBall 0 R₀)
    (hsupp_v : Function.support v ⊆ Metric.closedBall 0 R₀)
    (hq_cont : Continuous q) (hv_cont : Continuous v)
    (hu₀_cont : Continuous u₀) (huInc_cont : Continuous uInc)
    (hw_cd : ContDiff ℝ 2 w_fwd)
    (hw_pde : ∀ x, Elasticity.planarScalarLaplacian w_fwd x +
      (k ^ 2 : ℂ) * (1 + (q x : ℂ)) * w_fwd x = -(k ^ 2 : ℂ) * v x * (u₀ x + uInc x))
    (hw_rad : IsOutgoingSommerfeld k w_fwd)
    (hadj : HasRepairedSensorAdjointPDE k q f w_adj) :
    ∑ j : Fin 100, w_fwd (sensorRingPt j) * star (f j) =
      ∫ x : EuclideanSpace ℝ (Fin 2), v x * star (w_adj x * star (u₀ x + uInc x)) :=
  repairedSensorAdjoint_reciprocity_pairing hk hR₀ hR₀_lt hsupp_q hsupp_v
    (hq_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R₀))
    ((hv_cont.mul (hu₀_cont.add huInc_cont)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R₀))
    hw_cd hw_pde hw_rad hadj

/-- Negated pairing identity for the literal (`+k^2`) point-source sensor adjoint PDE
`HasLiteralSensorAdjointPDE k q f w_lit`. -/
theorem literalSensorAdjoint_reciprocity_neg_pairing {k R₀ : ℝ}
    {q : EuclideanSpace ℝ (Fin 2) → ℝ}
    {v u₀ uInc w_fwd w_lit : EuclideanSpace ℝ (Fin 2) → ℂ} {f : Fin 100 → ℂ}
    (hk : 0 < k) (hR₀ : 0 ≤ R₀) (hR₀_lt : R₀ < 5)
    (hsupp_q : Function.support q ⊆ Metric.closedBall 0 R₀)
    (hsupp_v : Function.support v ⊆ Metric.closedBall 0 R₀)
    (hq_int : IntegrableOn q (Metric.closedBall 0 R₀))
    (hv_int : IntegrableOn (fun x ↦ v x * (u₀ x + uInc x)) (Metric.closedBall 0 R₀))
    (hw_cd : ContDiff ℝ 2 w_fwd)
    (hw_pde : ∀ x, Elasticity.planarScalarLaplacian w_fwd x +
      (k ^ 2 : ℂ) * (1 + (q x : ℂ)) * w_fwd x = -(k ^ 2 : ℂ) * v x * (u₀ x + uInc x))
    (hw_rad : IsOutgoingSommerfeld k w_fwd)
    (hlit : HasLiteralSensorAdjointPDE k q f w_lit) :
    -(∑ j : Fin 100, w_fwd (sensorRingPt j) * star (f j)) =
      ∫ x : EuclideanSpace ℝ (Fin 2), v x * star (w_lit x * star (u₀ x + uInc x)) := by
  have hrep := (hasLiteralSensorAdjointPDE_iff_neg k q f w_lit).mp hlit
  have hpair := repairedSensorAdjoint_reciprocity_pairing hk hR₀ hR₀_lt hsupp_q hsupp_v
    hq_int hv_int hw_cd hw_pde hw_rad hrep
  have hneg_int : ∫ x : EuclideanSpace ℝ (Fin 2),
      v x * star ((-w_lit) x * star (u₀ x + uInc x)) =
      -(∫ x : EuclideanSpace ℝ (Fin 2), v x * star (w_lit x * star (u₀ x + uInc x))) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.neg_apply, neg_mul, star_neg, mul_neg]
  rw [hpair, hneg_int, neg_neg]

/-- Refutation of the positive reciprocity pairing under the literal (`+k^2`) adjoint PDE whenever
`∑ j, w_fwd (sensorRingPt j) * star (f j) ≠ 0`. -/
theorem not_hasLiteralSensorAdjointPDE_pairing {k R₀ : ℝ}
    {q : EuclideanSpace ℝ (Fin 2) → ℝ}
    {v u₀ uInc w_fwd w_lit : EuclideanSpace ℝ (Fin 2) → ℂ} {f : Fin 100 → ℂ}
    (hk : 0 < k) (hR₀ : 0 ≤ R₀) (hR₀_lt : R₀ < 5)
    (hsupp_q : Function.support q ⊆ Metric.closedBall 0 R₀)
    (hsupp_v : Function.support v ⊆ Metric.closedBall 0 R₀)
    (hq_int : IntegrableOn q (Metric.closedBall 0 R₀))
    (hv_int : IntegrableOn (fun x ↦ v x * (u₀ x + uInc x)) (Metric.closedBall 0 R₀))
    (hw_cd : ContDiff ℝ 2 w_fwd)
    (hw_pde : ∀ x, Elasticity.planarScalarLaplacian w_fwd x +
      (k ^ 2 : ℂ) * (1 + (q x : ℂ)) * w_fwd x = -(k ^ 2 : ℂ) * v x * (u₀ x + uInc x))
    (hw_rad : IsOutgoingSommerfeld k w_fwd)
    (hlit : HasLiteralSensorAdjointPDE k q f w_lit)
    (hne : ∑ j : Fin 100, w_fwd (sensorRingPt j) * star (f j) ≠ 0) :
    ∑ j : Fin 100, w_fwd (sensorRingPt j) * star (f j) ≠
      ∫ x : EuclideanSpace ℝ (Fin 2), v x * star (w_lit x * star (u₀ x + uInc x)) := by
  intro hpos
  have hneg := literalSensorAdjoint_reciprocity_neg_pairing hk hR₀ hR₀_lt hsupp_q hsupp_v
    hq_int hv_int hw_cd hw_pde hw_rad hlit
  have h0 : (2 : ℂ) * ∑ j : Fin 100, w_fwd (sensorRingPt j) * star (f j) = 0 := by
    linear_combination hpos - hneg
  exact hne ((mul_eq_zero.mp h0).resolve_left (by norm_num))

private noncomputable def witnessBump : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private noncomputable def witnessFwdField (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (1 - (witnessBump x : ℂ)) * Elasticity.helmholtzFundSol 1 x 0

private lemma witnessFwdField_zero_ball {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) :
    witnessFwdField x = 0 := by
  have h1 : witnessBump x = 1 := witnessBump.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall]; exact (Metric.mem_ball.mp hx).le)
  simp [witnessFwdField, h1]

private lemma witnessFwdField_eq_ext {x : EuclideanSpace ℝ (Fin 2)} (hx : 1 ≤ ‖x‖) :
    witnessFwdField x = Elasticity.helmholtzFundSol 1 x 0 := by
  have h0 : witnessBump x = 0 :=
    witnessBump.zero_of_le_dist (by change (1 : ℝ) ≤ dist x 0; rw [dist_zero_right]; exact hx)
  simp [witnessFwdField, h0]

private lemma contDiff_witnessFwdField : ContDiff ℝ 2 witnessFwdField := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx0 : ‖x‖ < 1 / 2
  · have hx_ball : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := by
      rw [Metric.mem_ball, dist_zero_right]; exact hx0
    have hev : witnessFwdField =ᶠ[𝓝 x] fun _ ↦ (0 : ℂ) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx_ball) fun _ hy ↦
        witnessFwdField_zero_ball hy
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hev
  · have hx_ne : x ≠ 0 := fun h ↦ hx0 (by simp [h])
    have hb_cd : ContDiffAt ℝ 2 (fun y ↦ (1 : ℂ) - (witnessBump y : ℂ)) x :=
      (contDiffAt_const.sub (Complex.ofRealCLM.contDiff.contDiffAt.comp x
        (witnessBump.contDiff (n := (2 : ℕ))).contDiffAt)).of_le (by simp)
    exact hb_cd.mul ((Elasticity.contDiffAt_helmholtzFundSol_left one_pos hx_ne).of_le (by simp))

/-- Non-vacuity witness for the point-source sensor adjoint reciprocity pairing: exhibits explicit
`v, u₀, uInc, w_fwd, f, w_adj` at `k = 1`, `R₀ = 1`, `q = 0` satisfying all hypotheses of
`repairedSensorAdjoint_reciprocity_pairing` jointly with
`∑ j, w_fwd (sensorRingPt j) * star (f j) ≠ 0`
(triggering `not_hasLiteralSensorAdjointPDE_pairing`). -/
theorem exists_nonzero_sensorAdjoint_reciprocity_witness :
    ∃ (v u₀ uInc w_fwd w_adj : EuclideanSpace ℝ (Fin 2) → ℂ) (f : Fin 100 → ℂ),
      Function.support v ⊆ Metric.closedBall 0 1 ∧
      Continuous v ∧ Continuous u₀ ∧ Continuous uInc ∧ ContDiff ℝ 2 w_fwd ∧
      (∀ x, Elasticity.planarScalarLaplacian w_fwd x + (1 ^ 2 : ℂ) * (1 + (0 : ℂ)) * w_fwd x =
        -(1 ^ 2 : ℂ) * v x * (u₀ x + uInc x)) ∧
      IsOutgoingSommerfeld 1 w_fwd ∧
      HasRepairedSensorAdjointPDE 1 0 f w_adj ∧
      ∑ j : Fin 100, w_fwd (sensorRingPt j) * star (f j) ≠ 0 ∧
      ∑ j : Fin 100, w_fwd (sensorRingPt j) * star (f j) =
        ∫ x : EuclideanSpace ℝ (Fin 2), v x * star (w_adj x * star (u₀ x + uInc x)) := by
  let v : EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun x ↦ -(Elasticity.planarScalarLaplacian witnessFwdField x + witnessFwdField x)
  let f : Fin 100 → ℂ := fun j ↦ if j = 0 then 1 else 0
  let w_adj := sensorAdjointField 1 f
  have hev_ext : ∀ x : EuclideanSpace ℝ (Fin 2), 1 < ‖x‖ →
      witnessFwdField =ᶠ[𝓝 x] fun y ↦ Elasticity.helmholtzFundSol 1 y 0 := fun x hx ↦ by
    have ho : IsOpen {y : EuclideanSpace ℝ (Fin 2) | 1 < ‖y‖} :=
      isOpen_lt continuous_const continuous_norm
    filter_upwards [ho.mem_nhds hx] with y hy
    exact witnessFwdField_eq_ext hy.le
  have hv_supp : Function.support v ⊆ Metric.closedBall 0 1 := fun x hx ↦ by
    rw [Function.mem_support] at hx
    by_contra hx_not
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx_not
    have ho : IsOpen {y : EuclideanSpace ℝ (Fin 2) | 1 < ‖y‖} :=
      isOpen_lt continuous_const continuous_norm
    have hpart (j : Fin 2) : Elasticity.planarPartial j witnessFwdField =ᶠ[𝓝 x]
        Elasticity.planarPartial j (fun y ↦ Elasticity.helmholtzFundSol 1 y 0) := by
      filter_upwards [ho.mem_nhds hx_not] with y hy
      rw [Elasticity.planarPartial_def, Elasticity.planarPartial_def,
        (hev_ext y hy).fderiv_eq]
    have hlap : Elasticity.planarScalarLaplacian witnessFwdField x =
        Elasticity.planarScalarLaplacian (fun y ↦ Elasticity.helmholtzFundSol 1 y 0) x := by
      rw [Elasticity.planarScalarLaplacian_def, Elasticity.planarPartial_congr_nhds 0 (hpart 0),
        Elasticity.planarPartial_congr_nhds 1 (hpart 1), Elasticity.planarScalarLaplacian_def]
    have hx_ne : x ≠ 0 := norm_pos_iff.mp (by linarith)
    have h0 := Elasticity.planarScalarLaplacian_helmholtzFundSol_add_sq_eq_zero one_pos hx_ne
    simp only [Complex.ofReal_one, one_pow, one_mul] at h0
    have hw_x := witnessFwdField_eq_ext hx_not.le
    dsimp only [v] at hx
    rw [hlap, hw_x] at hx
    exact hx (by linear_combination -h0)
  have hv_cont : Continuous v :=
    ((continuous_planarScalarLaplacian contDiff_witnessFwdField).add
      contDiff_witnessFwdField.continuous).neg
  have hw_pde : ∀ x, Elasticity.planarScalarLaplacian witnessFwdField x +
      (1 ^ 2 : ℂ) * (1 + (0 : ℂ)) * witnessFwdField x =
      -(1 ^ 2 : ℂ) * v x * ((0 : EuclideanSpace ℝ (Fin 2) → ℂ) x + (fun _ ↦ (1 : ℂ)) x) := by
    intro x; dsimp only [v]; simp
  have hw_rad : IsOutgoingSommerfeld 1 witnessFwdField := by
    rw [isOutgoingSommerfeld_def]
    refine (isOutgoingSommerfeld_helmholtzFundSol_origin one_pos).congr' ?_
    rw [Filter.EventuallyEq, Filter.eventually_iff_exists_mem]
    refine ⟨(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ,
      Filter.mem_cocompact.mpr ⟨Metric.closedBall 0 1, isCompact_closedBall _ _, Subset.rfl⟩,
      fun x hx ↦ ?_⟩
    simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have hx_ne : x ≠ 0 := norm_pos_iff.mp (by linarith)
    have hr : Elasticity.radialDerivScalar witnessFwdField x =
        Elasticity.radialDerivScalar (fun y ↦ Elasticity.helmholtzFundSol 1 y 0) x := by
      rw [Elasticity.radialDerivScalar_of_ne_zero _ hx_ne,
        Elasticity.radialDerivScalar_of_ne_zero _ hx_ne, (hev_ext x hx).fderiv_eq]
    rw [hr, witnessFwdField_eq_ext hx.le]
  have hadj : HasRepairedSensorAdjointPDE 1 0 f w_adj := hasRepairedSensorAdjointPDE_zero 1 f
  have hsum_ne : ∑ j : Fin 100, witnessFwdField (sensorRingPt j) * star (f j) ≠ 0 := by
    have hsum_eq : ∑ j : Fin 100, witnessFwdField (sensorRingPt j) * star (f j) =
        witnessFwdField (sensorRingPt 0) := by
      have hf_eq : ∀ j : Fin 100, witnessFwdField (sensorRingPt j) * star (f j) =
          if j = 0 then witnessFwdField (sensorRingPt 0) else 0 := fun j ↦ by
        by_cases hj : j = 0
        · subst hj; simp [f]
        · simp [f, hj]
      simp_rw [hf_eq]; simp
    rw [hsum_eq, witnessFwdField_eq_ext (by rw [norm_sensorRingPt 0]; norm_num)]
    exact Elasticity.helmholtzFundSol_ne_zero one_pos fun h0 ↦ by
      have hn := norm_sensorRingPt 0; rw [h0, norm_zero] at hn; norm_num at hn
  refine ⟨v, 0, fun _ ↦ 1, witnessFwdField, w_adj, f, hv_supp, hv_cont, continuous_const,
    continuous_const, contDiff_witnessFwdField, hw_pde, hw_rad, hadj, hsum_ne, ?_⟩
  exact repairedSensorAdjoint_reciprocity_pairing_of_continuous one_pos (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num) (by simp) hv_supp continuous_const hv_cont continuous_const continuous_const
    contDiff_witnessFwdField hw_pde hw_rad hadj

end SensorAdjointReciprocity

end Papers.arxiv_2503_17535
