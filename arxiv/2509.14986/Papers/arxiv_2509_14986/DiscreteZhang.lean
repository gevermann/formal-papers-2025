module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Alonso-Gutiérrez, Eduardo Lucas,
   Javier Martín Goñi, "A discrete approach to Zhang's projection inequality",
   arXiv:2509.14986 (v1), https://arxiv.org/abs/2509.14986v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14986.Preliminaries
public import PaperLib.Geometry.Convex.LatticeBrunnMinkowski.DiscreteBerwald
public import PaperLib.Geometry.Convex.StarBody
public import PaperLib.Geometry.IsotropicConvex.Covariogram

import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Discrete Pre-Integration Zhang Inequality and Continuous Limit

Formalization of the Section 1 & Section 4 (`sec:DiscreteZhang`) results from Alonso-Gutiérrez,
Lucas, and Martín Goñi (`arXiv:2509.14986`, v1):

- **Hybrid-measure moment identities (`lem:IdentitiesSum`)**: equivalence between the `(p + 1)`-th
  fiber-length lattice sum, the radial hybrid-measure covariogram integral, and the Steiner
  symmetral moment integral (`inv_add_one_mul_integral_fiberLength_rpow_eq`,
  `mul_integral_rpow_hybridMeasure_inter_eq_steinerSymm`, `identities_sum_finset`).
- **Section 1 remarks & counterexample witness**: projection lattice nonemptiness under maximal
  fiber length at `0` (`zero_mem_projCoord_of_max_fiberLength_at_zero`), disjoint-from-`ℤ^2` ball
  example (`exists_max_fiberLength_at_zero_disjoint_int`), exact `G_{n-1}(P_{e_n^\perp}(K)) = 1`
  identity (`identities_sum_of_proj_latticeCount_eq_one`), and explicit witness
  `remark_single_proj_lattice_factor_counterexample` confirming the missing `(n + 1)⁻¹` factor in
  the second equality of the second remark in Section 1.
- **Discrete pre-integration Zhang inequality (`thm:DiscreteZhangPreIntegration`)**: fiber-length
  diamond-envelope identity (`fiberLength_steinerSymm_add_embeddedOpenCube`) and proof via
  `Convex.discrete_berwald` (`discrete_zhang_pre_integration`).
- **Lattice-point-enumerator corollary (`cor:ZhangPreIntegrationLatticePoint`)**:
  `zhang_pre_integration_latticePointCount`.
- **Discrete-to-continuous recovery (`cor:DiscreteToContinuous`)**: independent proof of
  `thm:ZhangPreIntegration` from `thm:DiscreteZhangPreIntegration` via dilation asymptotics and
  dominated convergence (`tendsto_scaled_integral_latticePointCount_inter`,
  `tendsto_scaled_integral_proj_latticePointCount_inter`, `zhang_pre_integration_of_discrete`).
-/

public section

namespace Papers.arxiv_2509_14986

open Convex Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Pointwise Topology

/-! ### 1. Hybrid-Measure Moment Identities (`lem:IdentitiesSum`) -/

section IdentitiesSum

private theorem integrableOn_Ioi_rpow_mul_max_sub {a p : ℝ} (ha : 0 ≤ a) (hp : 0 < p) :
    IntegrableOn (fun r : ℝ ↦ r ^ (p - 1) * max (a - r) 0) (Ioi 0) volume := by
  have hint_a : IntegrableOn (fun r : ℝ ↦ a * r ^ (p - 1)) (Ioc 0 a) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mp
      (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := a) (r := p - 1)
        (by linarith))).const_mul a
  have hint_p : IntegrableOn (fun r : ℝ ↦ r ^ p) (Ioc 0 a) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mp
      (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := a) (r := p) (by linarith))
  have hint_Ioc : IntegrableOn (fun r : ℝ ↦ r ^ (p - 1) * (a - r)) (Ioc 0 a) volume :=
    (hint_a.sub hint_p).congr_fun (fun r hr ↦ by
      have hrp : r ^ (p - 1) * r = r ^ p := by
        rw [← Real.rpow_add_one (Set.mem_Ioc.mp hr).1.ne' (p - 1), sub_add_cancel]
      simp only [Pi.sub_apply]; linarith [mul_sub (r ^ (p - 1)) a r]) measurableSet_Ioc
  have hind : IntegrableOn
      ((Ioc (0 : ℝ) a).indicator fun r ↦ r ^ (p - 1) * (a - r)) (Ioi 0) volume := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_self_of_subset_left Set.Ioc_subset_Ioi_self]
    exact hint_Ioc
  refine hind.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
  have hr0 : 0 < r := Set.mem_Ioi.mp hr
  by_cases hra : r ≤ a
  · rw [indicator_of_mem (show r ∈ Ioc 0 a from ⟨hr0, hra⟩), max_eq_left (sub_nonneg.mpr hra)]
  · rw [indicator_of_notMem (show r ∉ Ioc 0 a from fun h ↦ hra h.2),
      max_eq_right (sub_nonpos.mpr (le_of_not_ge hra)), mul_zero]

private theorem mul_integral_Ioi_rpow_mul_max_sub {a p : ℝ} (ha : 0 ≤ a) (hp : 0 < p) :
    p * ∫ r in Ioi (0 : ℝ), r ^ (p - 1) * max (a - r) 0 = (p + 1)⁻¹ * a ^ (p + 1) := by
  have heq : ∫ r in Ioi (0 : ℝ), r ^ (p - 1) * max (a - r) 0 =
      ∫ r in Ioc (0 : ℝ) a, (a * r ^ (p - 1) - r ^ p) := by
    have h1 : ∫ r in Ioi (0 : ℝ), r ^ (p - 1) * max (a - r) 0 =
        ∫ r in Ioi (0 : ℝ), (Ioc (0 : ℝ) a).indicator (fun r ↦ r ^ (p - 1) * (a - r)) r := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hr0 : 0 < r := Set.mem_Ioi.mp hr
      by_cases hra : r ≤ a
      · rw [indicator_of_mem (show r ∈ Ioc 0 a from ⟨hr0, hra⟩),
          max_eq_left (sub_nonneg.mpr hra)]
      · rw [indicator_of_notMem (show r ∉ Ioc 0 a from fun h ↦ hra h.2),
          max_eq_right (sub_nonpos.mpr (le_of_not_ge hra)), mul_zero]
    rw [h1, setIntegral_indicator measurableSet_Ioc,
      show Ioi (0 : ℝ) ∩ Ioc (0 : ℝ) a = Ioc (0 : ℝ) a from
        Set.inter_eq_right.mpr (fun _ hr ↦ hr.1)]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    have hrp : r ^ (p - 1) * r = r ^ p := by
      rw [← Real.rpow_add_one (Set.mem_Ioc.mp hr).1.ne' (p - 1), sub_add_cancel]
    linarith [mul_sub (r ^ (p - 1)) a r]
  have hint_a : IntervalIntegrable (fun r : ℝ ↦ a * r ^ (p - 1)) volume 0 a :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1)).const_mul a
  have hint_p : IntervalIntegrable (fun r : ℝ ↦ r ^ p) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p)
  rw [heq, ← intervalIntegral.integral_of_le ha, intervalIntegral.integral_sub hint_a hint_p,
    intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : -1 < p - 1)),
    integral_rpow (Or.inl (by linarith : -1 < p)), sub_add_cancel,
    Real.zero_rpow hp.ne', Real.zero_rpow (by linarith : p + 1 ≠ 0), sub_zero, sub_zero]
  rcases ha.eq_or_lt with rfl | ha'
  · simp [Real.zero_rpow hp.ne', Real.zero_rpow (by linarith : p + 1 ≠ 0)]
  · have hap : a * a ^ p = a ^ (p + 1) := by
      rw [mul_comm, ← Real.rpow_add_one ha'.ne' p]
    have hp1 : p + 1 ≠ 0 := by linarith
    field_simp [hp.ne', hp1]; rw [hap]; ring

private theorem two_rpow_mul_integral_Icc_abs_rpow {a p : ℝ} (ha : 0 ≤ a) (hp : 0 < p) :
    (2 : ℝ) ^ p * ∫ t in Icc (-(a / 2)) (a / 2), |t| ^ p = (p + 1)⁻¹ * a ^ (p + 1) := by
  set b : ℝ := a / 2
  have hb : 0 ≤ b := div_nonneg ha zero_le_two
  have hcont : Continuous (fun t : ℝ ↦ |t| ^ p) :=
    continuous_abs.rpow_const fun _ ↦ Or.inr hp.le
  have hint : ∀ u v : ℝ, IntervalIntegrable (fun t : ℝ ↦ |t| ^ p) volume u v := fun u v ↦
    hcont.intervalIntegrable u v
  have hsplit : ∫ t in Icc (-b) b, |t| ^ p = 2 * ∫ t in (0 : ℝ)..b, t ^ p := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -b ≤ b),
      ← intervalIntegral.integral_add_adjacent_intervals (hint (-b) 0) (hint 0 b)]
    have hneg : ∫ t in (-b)..0, |t| ^ p = ∫ t in (0 : ℝ)..b, |t| ^ p := by
      simpa only [abs_neg, neg_zero] using
        (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := b) (f := fun t : ℝ ↦ |t| ^ p)).symm
    have hpos : ∫ t in (0 : ℝ)..b, |t| ^ p = ∫ t in (0 : ℝ)..b, t ^ p :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hb] at ht; rw [abs_of_nonneg ht.1]
    rw [hneg, hpos]; ring
  rw [hsplit, integral_rpow (Or.inl (by linarith : -1 < p)),
    Real.zero_rpow (by linarith : p + 1 ≠ 0), sub_zero]
  have h2pow : (2 : ℝ) ^ p * 2 = (2 : ℝ) ^ (p + 1) := by
    rw [Real.rpow_add zero_lt_two, Real.rpow_one]
  have hmul : (2 : ℝ) ^ (p + 1) * b ^ (p + 1) = a ^ (p + 1) := by
    rw [← Real.mul_rpow zero_le_two hb, show 2 * b = a by dsimp [b]; ring]
  calc (2 : ℝ) ^ p * (2 * (b ^ (p + 1) / (p + 1)))
      = (p + 1)⁻¹ * ((2 : ℝ) ^ p * 2 * b ^ (p + 1)) := by ring
    _ = (p + 1)⁻¹ * a ^ (p + 1) := by rw [h2pow, hmul]

private lemma integrable_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hfa (integrable_finset_sum_fun s hfs), ih hfs]

variable {n : ℕ} [NeZero n] {K : Set (EuclideanSpace ℝ (Fin n))}

private theorem hybridMeasure_real_inter_vadd_eq_sum (hK : IsConvexBody K) {r : ℝ} (hr : 0 ≤ r) :
    (hybridMeasure n).real (K ∩ (r • lastBasisVec n +ᵥ K)) =
      ∑ z ∈ (finite_preimage_intVecToEuclidean_of_isBounded
          (isBounded_projCoord hK.isBounded)).toFinset,
        max (fiberLength n K (intVecToEuclidean (n - 1) z) - r) 0 := by
  have hfin := finite_preimage_intVecToEuclidean_of_isBounded (isBounded_projCoord hK.isBounded)
  have hconv := hK.convex.inter (hK.convex.vadd (r • lastBasisVec n))
  have hbdd : Bornology.IsBounded (K ∩ (r • lastBasisVec n +ᵥ K)) :=
    hK.isBounded.subset inter_subset_left
  rw [hybridMeasure_real_eq_sum_finset hbdd
      (fun _ ↦ fiberSlice_measurableSet_of_convex hconv _)
      (s := hfin.toFinset)
      (fun _ hz ↦ hfin.mem_toFinset.mpr (preimage_mono (image_mono inter_subset_left) hz))]
  exact Finset.sum_congr rfl fun _ _ ↦
    fiberLength_inter_vadd_lastBasisVec hK.convex hK.isBounded hr _

/-- Integrability of `r ↦ r ^ (p - 1) * μ(K ∩ (r e_n + K))` on `(0, ∞)` for `p > 0`. -/
theorem integrableOn_Ioi_rpow_mul_hybridMeasure_inter (hK : IsConvexBody K) {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun r : ℝ ↦ r ^ (p - 1) *
      (hybridMeasure n).real (K ∩ (r • lastBasisVec n +ᵥ K))) (Ioi 0) volume := by
  set s := (finite_preimage_intVecToEuclidean_of_isBounded
    (isBounded_projCoord hK.isBounded)).toFinset
  have hsum_int : IntegrableOn (fun r : ℝ ↦ ∑ z ∈ s,
      r ^ (p - 1) * max (fiberLength n K (intVecToEuclidean (n - 1) z) - r) 0) (Ioi 0) volume :=
    integrable_finset_sum_fun s fun z _ ↦
      integrableOn_Ioi_rpow_mul_max_sub (fiberLength_nonneg K _) hp
  refine hsum_int.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
  rw [hybridMeasure_real_inter_vadd_eq_sum hK (Set.mem_Ioi.mp hr).le, Finset.mul_sum]

/-- **Lemma `lem:IdentitiesSum` (first equality, integral form)**:
`(p + 1)⁻¹ * ∫_{P(K)} vol_1(K ∩ (y + ⟨e_n⟩))^{p+1} dG_{n-1}(y) =
  p * ∫_0^∞ r^{p-1} μ(K ∩ (r e_n + K)) dr`. -/
theorem inv_add_one_mul_integral_fiberLength_rpow_eq (hK : IsConvexBody K) {p : ℝ} (hp : 0 < p) :
    (p + 1)⁻¹ * ∫ y in projCoord n '' K,
        (fiberLength n K y) ^ (p + 1) ∂(latticeMeasure (n - 1)) =
      p * ∫ r in Ioi (0 : ℝ), r ^ (p - 1) *
        (hybridMeasure n).real (K ∩ (r • lastBasisVec n +ᵥ K)) := by
  have hfin := finite_preimage_intVecToEuclidean_of_isBounded (isBounded_projCoord hK.isBounded)
  set s := hfin.toFinset
  rw [setIntegral_latticeMeasure_eq_sum hfin]
  have hrhs : ∫ r in Ioi (0 : ℝ), r ^ (p - 1) *
        (hybridMeasure n).real (K ∩ (r • lastBasisVec n +ᵥ K)) =
      ∑ z ∈ s, ∫ r in Ioi (0 : ℝ),
        r ^ (p - 1) * max (fiberLength n K (intVecToEuclidean (n - 1) z) - r) 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
        rw [hybridMeasure_real_inter_vadd_eq_sum hK (Set.mem_Ioi.mp hr).le, Finset.mul_sum],
      integral_finset_sum_fun s fun z _ ↦
        integrableOn_Ioi_rpow_mul_max_sub (fiberLength_nonneg K _) hp]
  rw [hrhs, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ ↦
    (mul_integral_Ioi_rpow_mul_max_sub (fiberLength_nonneg K _) hp).symm

/-- **Lemma `lem:IdentitiesSum` (second equality)**:
`p * ∫_0^∞ r^{p-1} μ(K ∩ (r e_n + K)) dr = 2^p * ∫_{S_{e_n}(K)} |⟪x, e_n⟫|^p dμ(x)`. -/
theorem mul_integral_rpow_hybridMeasure_inter_eq_steinerSymm (hK : IsConvexBody K)
    {p : ℝ} (hp : 0 < p) :
    p * ∫ r in Ioi (0 : ℝ), r ^ (p - 1) *
        (hybridMeasure n).real (K ∩ (r • lastBasisVec n +ᵥ K)) =
      (2 : ℝ) ^ p * ∫ x in steinerSymm n K, |⟪x, lastBasisVec n⟫_ℝ| ^ p ∂(hybridMeasure n) := by
  rw [← inv_add_one_mul_integral_fiberLength_rpow_eq hK hp]
  have hfin := finite_preimage_intVecToEuclidean_of_isBounded (isBounded_projCoord hK.isBounded)
  set s := hfin.toFinset
  rw [setIntegral_latticeMeasure_eq_sum hfin]
  have hcont : Continuous (fun t : ℝ ↦ |t| ^ p) :=
    continuous_abs.rpow_const fun _ ↦ Or.inr hp.le
  have hinner : ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ),
      |⟪embedHyperplane n y + t • lastBasisVec n, lastBasisVec n⟫_ℝ| ^ p = |t| ^ p := fun y t ↦ by
    simp [inner_lastBasisVec]
  have hint_st : ∫ x in steinerSymm n K, |⟪x, lastBasisVec n⟫_ℝ| ^ p ∂(hybridMeasure n) =
      ∑ z ∈ s, ∫ t in Icc (-(fiberLength n K (intVecToEuclidean (n - 1) z) / 2))
          (fiberLength n K (intVecToEuclidean (n - 1) z) / 2), |t| ^ p := by
    rw [setIntegral_hybridMeasure_eq_sum
        (fun _ ↦ fiberSlice_measurableSet_of_convex (convex_steinerSymm hK.convex) _)
        (s := s) (fun _ hz ↦ (Set.Finite.mem_toFinset _).mpr
          (by rwa [projCoord_image_steinerSymm] at hz))
        (fun z hz ↦ by
          have hzP : intVecToEuclidean (n - 1) z ∈ projCoord n '' K := hfin.mem_toFinset.mp hz
          rw [fiberSlice_steinerSymm_of_isCompact_convex hK.isCompact hK.convex hzP]
          simp_rw [hinner]
          exact hcont.continuousOn.integrableOn_compact isCompact_Icc)]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hzP : intVecToEuclidean (n - 1) z ∈ projCoord n '' K := hfin.mem_toFinset.mp hz
    rw [fiberSlice_steinerSymm_of_isCompact_convex hK.isCompact hK.convex hzP]
    simp_rw [hinner]
  rw [hint_st, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ ↦
    (two_rpow_mul_integral_Icc_abs_rpow (fiberLength_nonneg K _) hp).symm

/-- **Lemma `lem:IdentitiesSum`** (explicit `Finset.sum` form matching L713–714 verbatim). -/
theorem identities_sum_finset (hK : IsConvexBody K) {p : ℝ} (hp : 0 < p) :
    let s := (finite_preimage_intVecToEuclidean_of_isBounded
      (isBounded_projCoord hK.isBounded)).toFinset
    (p + 1)⁻¹ * ∑ z ∈ s, (fiberLength n K (intVecToEuclidean (n - 1) z)) ^ (p + 1) =
      p * ∫ r in Ioi (0 : ℝ), r ^ (p - 1) *
        (hybridMeasure n).real (K ∩ (r • lastBasisVec n +ᵥ K)) ∧
    p * ∫ r in Ioi (0 : ℝ), r ^ (p - 1) *
        (hybridMeasure n).real (K ∩ (r • lastBasisVec n +ᵥ K)) =
      (2 : ℝ) ^ p * ∫ x in steinerSymm n K, |⟪x, lastBasisVec n⟫_ℝ| ^ p ∂(hybridMeasure n) := by
  intro s
  have hfin := finite_preimage_intVecToEuclidean_of_isBounded (isBounded_projCoord hK.isBounded)
  refine ⟨?_, mul_integral_rpow_hybridMeasure_inter_eq_steinerSymm hK hp⟩
  have h1 := inv_add_one_mul_integral_fiberLength_rpow_eq hK hp
  rw [setIntegral_latticeMeasure_eq_sum hfin] at h1
  exact h1

end IdentitiesSum

/-! ### 2. Section 1 Remarks (L226–238) and Single-Lattice-Point Counterexample -/

section Remarks

variable {n : ℕ} [NeZero n] {K : Set (EuclideanSpace ℝ (Fin n))}

/-- If a convex body attains its maximum fiber length along `e_n` at `0`, that maximum is strictly
positive. -/
theorem fiberLength_zero_pos_of_max_at_zero (hK : IsConvexBody K)
    (hmax : ∀ y, fiberLength n K y ≤ fiberLength n K 0) :
    0 < fiberLength n K 0 := by
  by_contra hle; push Not at hle
  have h0 : ∀ y, fiberLength n K y = 0 := fun y ↦
    le_antisymm ((hmax y).trans hle) (fiberLength_nonneg K y)
  have hpos := hK.volumeReal_pos
  rw [← integral_fiberLength_eq_volumeReal hK.isCompact] at hpos
  simp [h0] at hpos

/-- **Section 1 Remark (L226–230)**: maximizing fiber length at `0` implies `0 ∈ P_{e_n^\perp}(K)`
and hence `G_{n-1}(P_{e_n^\perp}(K)) ≥ 1`. -/
theorem zero_mem_projCoord_of_max_fiberLength_at_zero (hK : IsConvexBody K)
    (hmax : ∀ y, fiberLength n K y ≤ fiberLength n K 0) :
    0 ∈ projCoord n '' K ∧ 1 ≤ latticePointCount (n - 1) (projCoord n '' K) := by
  have hpos := fiberLength_zero_pos_of_max_at_zero hK hmax
  have h0 : (0 : EuclideanSpace ℝ (Fin (n - 1))) ∈ projCoord n '' K := by
    by_contra hnot
    rw [fiberLength_eq_zero_of_notMem_projCoord hnot] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨h0, Nat.succ_le_of_lt ((latticePointCount_pos_iff (isBounded_projCoord hK.isBounded)).mpr
    ⟨0, by simpa using h0⟩)⟩

/-- **Section 1 Remark (L227)**: `K = closedBall (0, 1/2) (1/4) ⊆ ℝ^2` is a convex body attaining
maximum fiber length along `e_2` at `0`, yet disjoint from `ℤ^2`. -/
theorem exists_max_fiberLength_at_zero_disjoint_int :
    ∃ K : Set (EuclideanSpace ℝ (Fin 2)),
      IsConvexBody K ∧ (∀ y, fiberLength 2 K y ≤ fiberLength 2 K 0) ∧
      K ∩ euclideanIntPoints 2 = ∅ := by
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1 / 2]
  let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall c (1 / 4)
  have hK := isConvexBody_closedBall c (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨K, hK, fun y ↦ ?_, ?_⟩
  · refine measureReal_mono (fun t ht ↦ ?_) (fiberSlice_isBounded hK.isBounded 0).measure_lt_top.ne
    have hsq : ‖embedHyperplane 2 y + t • lastBasisVec 2 - c‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by simpa [K, dist_eq_norm] using ht) 2
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
    have hlast1 : lastIdx 2 = (1 : Fin 2) := by
      rw [Fin.ext_iff, lastIdx_val]; rfl
    have h0 : (embedHyperplane 2 y + t • lastBasisVec 2 - c) 0 = y 0 := by
      change embedHyperplane 2 y 0 + t * lastBasisVec 2 0 - c 0 = y 0
      rw [embedHyperplane_apply, lastBasisVec_apply]; simp [hlast1, c]
    have h1 : (embedHyperplane 2 y + t • lastBasisVec 2 - c) 1 = t - 1 / 2 := by
      change embedHyperplane 2 y 1 + t * lastBasisVec 2 1 - c 1 = t - 1 / 2
      rw [embedHyperplane_apply, lastBasisVec_apply]; simp [hlast1, c]
    rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hsq
    change ‖embedHyperplane 2 0 + t • lastBasisVec 2 - c‖ ≤ 1 / 4
    have hsq0 : ‖embedHyperplane 2 0 + t • lastBasisVec 2 - c‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have hz0 : (embedHyperplane 2 0 + t • lastBasisVec 2 - c) 0 = 0 := by
        change embedHyperplane 2 0 0 + t * lastBasisVec 2 0 - c 0 = 0
        rw [embedHyperplane_apply, lastBasisVec_apply]; simp [hlast1, c]
      have hz1 : (embedHyperplane 2 0 + t • lastBasisVec 2 - c) 1 = t - 1 / 2 := by
        change embedHyperplane 2 0 1 + t * lastBasisVec 2 1 - c 1 = t - 1 / 2
        rw [embedHyperplane_apply, lastBasisVec_apply]; simp [hlast1, c]
      rw [hz0, hz1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      nlinarith [sq_nonneg (y 0)]
    nlinarith [norm_nonneg (embedHyperplane 2 0 + t • lastBasisVec 2 - c)]
  · rw [Set.eq_empty_iff_forall_notMem]
    rintro _ ⟨hxK, z, rfl⟩
    have hnorm : |(z 1 : ℝ) - 1 / 2| ≤ 1 / 4 := by
      have hle := (PiLp.norm_apply_le (intVecToEuclidean 2 z - c) 1).trans
        (by simpa [K, dist_eq_norm] using hxK)
      simpa [Real.norm_eq_abs, c] using hle
    have habs := abs_le.mp hnorm
    rcases le_or_gt (z 1) 0 with hz | hz
    · linarith [show (z 1 : ℝ) ≤ 0 by exact_mod_cast hz]
    · linarith [show (1 : ℝ) ≤ (z 1 : ℝ) by exact_mod_cast hz]

/-- **Section 1 Remark (L232–238, exact identity)**: when `G_{n-1}(P_{e_n^\perp}(K)) = 1`,
`n * ∫_0^∞ r^{n-1} μ(K ∩ (r e_n + K)) dr = (n + 1)⁻¹ * μ(S_{e_n}(K))^{n+1} / G_{n-1}(P(K))^n`.
Note the factor `(n + 1)⁻¹`, omitted in the second equality of the displayed equation at L235. -/
theorem identities_sum_of_proj_latticeCount_eq_one (hK : IsConvexBody K)
    (h1 : latticePointCount (n - 1) (projCoord n '' K) = 1) :
    (n : ℝ) * ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1) *
        (hybridMeasure n).real (K ∩ (r • lastBasisVec n +ᵥ K)) =
      ((n : ℝ) + 1)⁻¹ * ((hybridMeasure n).real (steinerSymm n K)) ^ (n + 1) /
        (latticePointCount (n - 1) (projCoord n '' K) : ℝ) ^ n := by
  have hfin := finite_preimage_intVecToEuclidean_of_isBounded (isBounded_projCoord hK.isBounded)
  have hcard : hfin.toFinset.card = 1 := by
    rwa [latticePointCount_def, Set.ncard_eq_toFinset_card _ hfin] at h1
  obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp hcard
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hident := (identities_sum_finset hK hn_pos).1
  rw [← hident, hz₀, Finset.sum_singleton, hybridMeasure_real_steinerSymm hK.convex hK.isBounded,
    hybridMeasure_real_eq_sum_of_convex hK.convex hK.isBounded, hz₀, Finset.sum_singleton,
    h1, Nat.cast_one, one_pow, div_one,
    show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]

/-- **Counterexample witness to the second equality of Remark L235**:
for the convex body `K = [0, 1/2] × [0, 1] ⊆ ℝ^2`, `K` attains its maximum fiber length along
`e_2` at `0`, `G_1(P_{e_2^\perp}(K)) = 1`, `μ(S_{e_2}(K)) = 1`, and
`2 * ∫_0^∞ r * μ(K ∩ (r e_2 + K)) dr = 1/3 ≠ 1 = μ(S_{e_2}(K))^3 / G_1(P_{e_2^\perp}(K))^2`,
confirming the missing `(n + 1)⁻¹` factor in the second equality of L235. -/
theorem remark_single_proj_lattice_factor_counterexample :
    ∃ K : Set (EuclideanSpace ℝ (Fin 2)),
      IsConvexBody K ∧
      (∀ y, fiberLength 2 K y ≤ fiberLength 2 K 0) ∧
      latticePointCount 1 (projCoord 2 '' K) = 1 ∧
      (hybridMeasure 2).real (steinerSymm 2 K) = 1 ∧
      (2 : ℝ) * ∫ r in Ioi (0 : ℝ), r ^ ((2 : ℝ) - 1) *
        (hybridMeasure 2).real (K ∩ (r • lastBasisVec 2 +ᵥ K)) = 1 / 3 ∧
      (2 : ℝ) * ∫ r in Ioi (0 : ℝ), r ^ ((2 : ℝ) - 1) *
        (hybridMeasure 2).real (K ∩ (r • lastBasisVec 2 +ᵥ K)) ≠
        ((hybridMeasure 2).real (steinerSymm 2 K)) ^ (2 + 1) /
          (latticePointCount 1 (projCoord 2 '' K) : ℝ) ^ 2 := by
  let S₁ : Set (EuclideanSpace ℝ (Fin 1)) := {y | y 0 ∈ Icc (0 : ℝ) (1 / 2)}
  let S : Set (EuclideanSpace ℝ (Fin 1) × ℝ) := S₁ ×ˢ Icc (0 : ℝ) 1
  let K : Set (EuclideanSpace ℝ (Fin 2)) := (coordSplitEquiv 2) ⁻¹' S
  have hS₁_conv : Convex ℝ S₁ := fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ by
    change a * y₁ 0 + b * y₂ 0 ∈ Icc (0 : ℝ) (1 / 2)
    exact ⟨by nlinarith [hy₁.1, hy₂.1], by nlinarith [hy₁.2, hy₂.2]⟩
  have hS₁_comp : IsCompact S₁ := by
    have hcl : IsClosed S₁ :=
      isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous
    have hsub : S₁ ⊆ Metric.closedBall 0 (1 / 2) := fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖y‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
        nlinarith [hy.1, hy.2]
      nlinarith [norm_nonneg y]
    exact (isCompact_closedBall 0 (1 / 2)).of_isClosed_subset hcl hsub
  have hKc : Convex ℝ K := (hS₁_conv.prod (convex_Icc 0 1)).linear_preimage
    (coordSplitEquiv 2).toLinearMap
  have hKcomp : IsCompact K := by
    rw [show K = (coordSplitEquiv 2).symm '' S from
      ((coordSplitEquiv 2).toHomeomorph.image_symm_eq_preimage S).symm]
    exact (hS₁_comp.prod isCompact_Icc).image (coordSplitEquiv 2).symm.continuous
  have hKbody : IsConvexBody K := by
    refine ⟨hKc, hKcomp, ⟨(coordSplitEquiv 2).symm (WithLp.toLp 2 ![1 / 4], 1 / 2), ?_⟩⟩
    let U : Set (EuclideanSpace ℝ (Fin 1) × ℝ) :=
      {p | p.1 0 ∈ Ioo (0 : ℝ) (1 / 2) ∧ p.2 ∈ Ioo (0 : ℝ) 1}
    have hUo : IsOpen U :=
      (isOpen_Ioo.preimage ((EuclideanSpace.proj 0).continuous.comp continuous_fst)).inter
        (isOpen_Ioo.preimage continuous_snd)
    have hUS : U ⊆ S := fun p hp ↦ ⟨Set.Ioo_subset_Icc_self hp.1, Set.Ioo_subset_Icc_self hp.2⟩
    refine interior_maximal (preimage_mono hUS) (hUo.preimage (coordSplitEquiv 2).continuous) ?_
    change ((coordSplitEquiv 2) ((coordSplitEquiv 2).symm _)) ∈ U
    rw [(coordSplitEquiv 2).apply_symm_apply]
    simp [U]; norm_num
  have hslice : ∀ y : EuclideanSpace ℝ (Fin 1),
      fiberSlice 2 K y = if y ∈ S₁ then Icc (0 : ℝ) 1 else ∅ := fun y ↦ by
    ext t
    change coordSplitEquiv 2 (embedHyperplane 2 y + t • lastBasisVec 2) ∈ S ↔ _
    rw [show coordSplitEquiv 2 (embedHyperplane 2 y + t • lastBasisVec 2) = (y, t) from
      (coordSplitEquiv 2).apply_symm_apply (y, t)]
    by_cases hy : y ∈ S₁ <;> simp [S, hy]
  have h0S₁ : (0 : EuclideanSpace ℝ (Fin 1)) ∈ S₁ := by simp [S₁]
  have hlen : ∀ y : EuclideanSpace ℝ (Fin 1),
      fiberLength 2 K y = if y ∈ S₁ then 1 else 0 := fun y ↦ by
    rw [fiberLength_def, hslice y]
    split_ifs <;> simp [measureReal_def, Real.volume_Icc]
  have hmax : ∀ y, fiberLength 2 K y ≤ fiberLength 2 K 0 := fun y ↦ by
    rw [hlen y, hlen 0]; simp only [h0S₁, ↓reduceIte]; split_ifs <;> norm_num
  have hproj : projCoord 2 '' K = S₁ := by
    ext y; rw [← fiberSlice_nonempty_iff, hslice y]
    by_cases hy : y ∈ S₁
    · simp only [hy, ↓reduceIte, iff_true]; exact ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
    · simp [hy]
  have hpre : intVecToEuclidean 1 ⁻¹' (projCoord 2 '' K) = {0} := by
    rw [hproj]; ext z
    simp only [mem_preimage, S₁, mem_ofPred_eq, intVecToEuclidean_apply, Set.mem_Icc,
      mem_singleton_iff]
    constructor
    · intro ⟨h0, h1⟩
      have hz0 : 0 ≤ z 0 := by exact_mod_cast h0
      have hz1 : z 0 ≤ 0 := by
        by_contra hgt; push Not at hgt
        linarith [show (1 : ℝ) ≤ (z 0 : ℝ) by exact_mod_cast hgt]
      funext i; fin_cases i; exact le_antisymm hz1 hz0
    · rintro rfl; norm_num
  have hG1 : latticePointCount 1 (projCoord 2 '' K) = 1 := by
    rw [latticePointCount_def, hpre, Set.ncard_singleton]
  have hmu : (hybridMeasure 2).real (steinerSymm 2 K) = 1 := by
    have hfin :=
      finite_preimage_intVecToEuclidean_of_isBounded (isBounded_projCoord hKbody.isBounded)
    have hfs : hfin.toFinset = {0} := by ext z; simp [hpre]
    rw [hybridMeasure_real_steinerSymm hKbody.convex hKbody.isBounded,
      hybridMeasure_real_eq_sum_of_convex hKbody.convex hKbody.isBounded, hfs, Finset.sum_singleton,
      map_zero, hlen 0]; simp [h0S₁]
  have hident := identities_sum_of_proj_latticeCount_eq_one hKbody hG1
  rw [hmu, hG1] at hident
  have hval : (2 : ℝ) * ∫ r in Ioi (0 : ℝ), r ^ ((2 : ℝ) - 1) *
      (hybridMeasure 2).real (K ∩ (r • lastBasisVec 2 +ᵥ K)) = 1 / 3 := by
    simpa [show ((2 : ℕ) : ℝ) = 2 by norm_num] using hident.trans (by norm_num)
  refine ⟨K, hKbody, hmax, hG1, hmu, hval, ?_⟩
  rw [hval, hmu, hG1]; norm_num

end Remarks

/-! ### 3. Diamond-Envelope Identity & `thm:DiscreteZhangPreIntegration` -/

section DiscreteZhangPreIntegration

variable {n : ℕ} [NeZero n] {K : Set (EuclideanSpace ℝ (Fin n))}

private theorem bddAbove_half_fiberLength (hKb : Bornology.IsBounded K) :
    BddAbove ((fun w ↦ fiberLength n K w / 2) '' (projCoord n '' K)) := by
  obtain ⟨R, hRpos, hR⟩ := hKb.exists_pos_norm_lt
  refine ⟨R, ?_⟩
  rintro _ ⟨w, _, rfl⟩
  have hle : fiberLength n K w ≤ 2 * R := by
    refine (measureReal_mono (fun t ht ↦ abs_le.mp <| by
        simpa [Real.norm_eq_abs] using
          (PiLp.norm_apply_le (embedHyperplane n w + t • lastBasisVec n) (lastIdx n)).trans
            (hR _ ht).le) isCompact_Icc.measure_lt_top.ne).trans_eq ?_
    rw [measureReal_def, Real.volume_Icc, show R - -R = 2 * R by ring,
      ENNReal.toReal_ofReal (by positivity)]
  linarith

/-- Key geometric identity (L770–778): for a compact convex set `K`, the fiber length of
`S_{e_n}(K) + C_{n-1}` at every `y ∈ ℝ^{n-1}` equals twice the diamond envelope `f^◇(y)` of
`f(w) = fiberLength n K w / 2` on `P_{e_n^\perp}(K)`. -/
theorem fiberLength_steinerSymm_add_embeddedOpenCube (hKc : IsCompact K) (hKconv : Convex ℝ K)
    (y : EuclideanSpace ℝ (Fin (n - 1))) :
    fiberLength n (steinerSymm n K + embeddedOpenCube n) y =
      2 * diamondEnvelope (projCoord n '' K) (fun w ↦ fiberLength n K w / 2) y := by
  set P := projCoord n '' K
  set f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun w ↦ fiberLength n K w / 2
  set D : ℝ := diamondEnvelope P f y
  have hf0 : ∀ w ∈ P, 0 ≤ f w := fun w _ ↦ div_nonneg (fiberLength_nonneg K w) zero_le_two
  have hf_bdd : BddAbove (f '' P) := bddAbove_half_fiberLength hKc.isBounded
  have hD0 : 0 ≤ D := diamondEnvelope_nonneg hf0 hf_bdd y
  have hslice : fiberSlice n (steinerSymm n K + embeddedOpenCube n) y =
      {t : ℝ | y ∈ {w ∈ P | |t| ≤ f w} + openSymmUnitCube (n - 1)} := by
    ext t
    simp only [mem_fiberSlice_iff, Set.mem_add, mem_ofPred_eq]
    constructor
    · rintro ⟨x, hxS, c, hcC, hxc⟩
      rw [mem_steinerSymm_iff_of_isCompact_convex hKc hKconv] at hxS
      rw [mem_embeddedOpenCube_iff] at hcC
      have hproj : projCoord n x + projCoord n c = y := by
        simpa [map_add] using congrArg (projCoord n) hxc
      have hlast : x (lastIdx n) = t := by
        have h := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v (lastIdx n)) hxc
        simpa [PiLp.add_apply, hcC.2] using h
      exact ⟨projCoord n x, ⟨hxS.1, hlast ▸ hxS.2⟩, projCoord n c, hcC.1, hproj⟩
    · rintro ⟨w, ⟨hwP, htw⟩, u, hu, hwu⟩
      refine ⟨embedHyperplane n w + t • lastBasisVec n,
        (mem_steinerSymm_iff_of_isCompact_convex hKc hKconv).mpr
          ⟨by simpa [P] using hwP, by simpa [f] using htw⟩,
        embedHyperplane n u, ⟨u, hu, rfl⟩, ?_⟩
      rw [← hwu, map_add]; abel
  have hsub_Icc : fiberSlice n (steinerSymm n K + embeddedOpenCube n) y ⊆ Icc (-D) D := by
    intro t ht
    rw [hslice] at ht
    obtain ⟨w, ⟨hwP, htw⟩, u, hu, hwu⟩ := ht
    refine abs_le.mp ?_
    by_contra hlt; push Not at hlt
    let s : ℝ := (D + |t|) / 2
    have hs0 : 0 ≤ s := by dsimp [s]; linarith
    have hst : s < |t| := by dsimp [s]; linarith
    have hmem : y ∈ {v ∈ P | s < f v} + openSymmUnitCube (n - 1) :=
      ⟨w, ⟨hwP, hst.trans_le htw⟩, u, hu, hwu⟩
    have hsD : s < D := (lt_diamondEnvelope_iff_mem_add hf_bdd hs0 y).mpr hmem
    dsimp [s] at hsD; linarith
  have hIoo_sub : Ioo (-D) D ⊆ fiberSlice n (steinerSymm n K + embeddedOpenCube n) y := by
    intro t ht
    rw [hslice]
    have habs : |t| < D := abs_lt.mpr ht
    obtain ⟨w, ⟨hwP, htw⟩, u, hu, hwu⟩ :=
      (lt_diamondEnvelope_iff_mem_add hf_bdd (abs_nonneg t) y).mp habs
    exact ⟨w, ⟨hwP, htw.le⟩, u, hu, hwu⟩
  have hvol : volume (fiberSlice n (steinerSymm n K + embeddedOpenCube n) y) =
      ENNReal.ofReal (2 * D) :=
    le_antisymm ((measure_mono hsub_Icc).trans_eq (by rw [Real.volume_Icc]; congr 1; ring))
      ((by rw [Real.volume_Ioo]; congr 1; ring : ENNReal.ofReal (2 * D) = _).trans_le
        (measure_mono hIoo_sub))
  rw [fiberLength_def, measureReal_def, hvol, ENNReal.toReal_ofReal (by linarith)]

/-- Hybrid-measure identity (L777):
`μ(S_{e_n}(K) + C_{n-1}) = 2 * ∫_{P(K) + C_{n-1}} f^◇ dG_{n-1}`. -/
theorem hybridMeasure_real_steinerSymm_add_embeddedOpenCube (hKc : IsCompact K)
    (hKconv : Convex ℝ K) :
    (hybridMeasure n).real (steinerSymm n K + embeddedOpenCube n) =
      2 * ∫ y in projCoord n '' K + openSymmUnitCube (n - 1),
        diamondEnvelope (projCoord n '' K) (fun w ↦ fiberLength n K w / 2) y
          ∂(latticeMeasure (n - 1)) := by
  have hconv : Convex ℝ (steinerSymm n K + embeddedOpenCube n) :=
    (convex_steinerSymm hKconv).add (convex_embeddedOpenCube n)
  have hbdd : Bornology.IsBounded (steinerSymm n K + embeddedOpenCube n) :=
    (isBounded_steinerSymm hKc.isBounded).add (isBounded_embeddedOpenCube n)
  have hproj : projCoord n '' (steinerSymm n K + embeddedOpenCube n) =
      projCoord n '' K + openSymmUnitCube (n - 1) := by
    rw [projCoord_image_add_embeddedOpenCube, projCoord_image_steinerSymm]
  have hfin := finite_preimage_intVecToEuclidean_of_isBounded (isBounded_projCoord hbdd)
  have hfin' : (intVecToEuclidean (n - 1) ⁻¹'
      (projCoord n '' K + openSymmUnitCube (n - 1))).Finite := hproj ▸ hfin
  rw [hybridMeasure_real_eq_sum_of_convex hconv hbdd,
    setIntegral_latticeMeasure_eq_sum hfin', Finset.mul_sum]
  refine Finset.sum_congr (by ext z; simp [hproj]) fun z _ ↦ ?_
  exact fiberLength_steinerSymm_add_embeddedOpenCube hKc hKconv _

/-- **Theorem `thm:DiscreteZhangPreIntegration` (L219–224, proved L746–783)**:
for a convex body `K ⊆ ℝ^n` attaining its maximum fiber length along `e_n` at `0`,
`(choose(2n, n) / n^n) * n * ∫_0^∞ r^{n-1} μ(K ∩ (r e_n + K)) dr ≤
  μ(S_{e_n}(K) + C_{n-1})^{n+1} / G_{n-1}(P_{e_n^\perp}(K))^n`. -/
theorem discrete_zhang_pre_integration (hK : IsConvexBody K)
    (hmax : ∀ y, fiberLength n K y ≤ fiberLength n K 0) :
    ((Nat.choose (2 * n) n : ℝ) / (n : ℝ) ^ n) *
      ((n : ℝ) * ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1) *
        (hybridMeasure n).real (K ∩ (r • lastBasisVec n +ᵥ K))) ≤
      ((hybridMeasure n).real (steinerSymm n K + embeddedOpenCube n)) ^ (n + 1) /
        (latticePointCount (n - 1) (projCoord n '' K) : ℝ) ^ n := by
  set P := projCoord n '' K
  set f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun w ↦ fiberLength n K w / 2
  have hn1 : 1 ≤ n := NeZero.one_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have ⟨h0P, hG1⟩ := zero_mem_projCoord_of_max_fiberLength_at_zero hK hmax
  have hG_pos : (0 : ℝ) < (latticePointCount (n - 1) P : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hG1)
  have hf_conc : ConcaveOn ℝ P f := by
    refine ⟨(concaveOn_fiberLength hK.convex hK.isBounded).1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h := (concaveOn_fiberLength hK.convex hK.isBounded).2 hx hy ha hb hab
    simp only [smul_eq_mul] at h ⊢; dsimp [f]; linarith
  have hberw := discrete_berwald (isConvexBody_projCoord hK).convex
    (isBounded_projCoord hK.isBounded) h0P
    (fun y _ ↦ div_nonneg (fiberLength_nonneg K y) zero_le_two)
    hf_conc (fun y _ ↦ div_le_div_of_nonneg_right (hmax y) zero_le_two)
    zero_lt_one (by linarith : (1 : ℝ) < (n : ℝ) + 1)
  have hbin1 : realBinom (n - 1) 1 = (n : ℝ) := by
    rw [realBinom_one, Nat.cast_sub hn1, Nat.cast_one, sub_add_cancel]
  have hbinq : realBinom (n - 1) ((n : ℝ) + 1) = (Nat.choose (2 * n) (n - 1) : ℝ) :=
    realBinom_sub_one_add_one hn1
  have hfinP := finite_preimage_intVecToEuclidean_of_isBounded (isBounded_projCoord hK.isBounded)
  have hIq_nn : 0 ≤ ∫ y in P, f y ^ ((n : ℝ) + 1) ∂(latticeMeasure (n - 1)) := by
    rw [setIntegral_latticeMeasure_eq_sum hfinP]
    exact Finset.sum_nonneg fun z _ ↦ Real.rpow_nonneg
      (div_nonneg (fiberLength_nonneg K _) zero_le_two) _
  have hbase_nn : 0 ≤ (Nat.choose (2 * n) (n - 1) : ℝ) * (latticePointCount (n - 1) P : ℝ)⁻¹ *
      ∫ y in P, f y ^ ((n : ℝ) + 1) ∂(latticeMeasure (n - 1)) := by positivity
  have hhalf_int : ∫ y in P, f y ^ ((n : ℝ) + 1) ∂(latticeMeasure (n - 1)) =
      ((2 : ℝ) ^ (n + 1))⁻¹ *
        ∫ y in P, (fiberLength n K y) ^ ((n : ℝ) + 1) ∂(latticeMeasure (n - 1)) := by
    rw [setIntegral_latticeMeasure_eq_sum hfinP, setIntegral_latticeMeasure_eq_sum hfinP,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    dsimp [f]
    rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, Real.rpow_natCast, div_pow, div_eq_inv_mul]
  have hmu_eq : ∫ y in P + openSymmUnitCube (n - 1),
      diamondEnvelope P f y ^ (1 : ℝ) ∂(latticeMeasure (n - 1)) =
      (hybridMeasure n).real (steinerSymm n K + embeddedOpenCube n) / 2 := by
    simp_rw [Real.rpow_one]
    rw [hybridMeasure_real_steinerSymm_add_embeddedOpenCube hK.isCompact hK.convex]; ring
  rw [hbin1, hbinq, inv_one, Real.rpow_one] at hberw
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hbase_nn _) hberw (n + 1)
  rw [← Real.rpow_natCast _ (n + 1), ← Real.rpow_mul hbase_nn,
    show ((n : ℝ) + 1)⁻¹ * ((n + 1 : ℕ) : ℝ) = 1 by push_cast; exact inv_mul_cancel₀ hn1_pos.ne',
    Real.rpow_one] at hpow
  change (Nat.choose (2 * n) (n - 1) : ℝ) * (latticePointCount (n - 1) P : ℝ)⁻¹ *
      ∫ y in P, f y ^ ((n : ℝ) + 1) ∂(latticeMeasure (n - 1)) ≤
    ((n : ℝ) * (latticePointCount (n - 1) P : ℝ)⁻¹ *
      ∫ y in P + openSymmUnitCube (n - 1),
        diamondEnvelope P f y ^ (1 : ℝ) ∂(latticeMeasure (n - 1))) ^ (n + 1) at hpow
  rw [hhalf_int, hmu_eq] at hpow
  have hident := inv_add_one_mul_integral_fiberLength_rpow_eq hK hn_pos
  rw [← hident]
  have hscale := mul_le_mul_of_nonneg_left hpow
    (show (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1) * (latticePointCount (n - 1) P : ℝ) / (n : ℝ) ^ (n + 1) by
      positivity)
  have hbinom := inv_mul_choose_two_mul_sub_one hn1
  have hlhs : (2 : ℝ) ^ (n + 1) * (latticePointCount (n - 1) P : ℝ) / (n : ℝ) ^ (n + 1) *
      ((Nat.choose (2 * n) (n - 1) : ℝ) * (latticePointCount (n - 1) P : ℝ)⁻¹ *
        (((2 : ℝ) ^ (n + 1))⁻¹ *
          ∫ y in P, (fiberLength n K y) ^ ((n : ℝ) + 1) ∂(latticeMeasure (n - 1)))) =
      ((Nat.choose (2 * n) n : ℝ) / (n : ℝ) ^ n) *
        (((n : ℝ) + 1)⁻¹ *
          ∫ y in P, (fiberLength n K y) ^ ((n : ℝ) + 1) ∂(latticeMeasure (n - 1))) := by
    have hcoef : (2 : ℝ) ^ (n + 1) * (latticePointCount (n - 1) P : ℝ) / (n : ℝ) ^ (n + 1) *
        ((Nat.choose (2 * n) (n - 1) : ℝ) * (latticePointCount (n - 1) P : ℝ)⁻¹ *
          ((2 : ℝ) ^ (n + 1))⁻¹) =
        ((Nat.choose (2 * n) n : ℝ) / (n : ℝ) ^ n) * ((n : ℝ) + 1)⁻¹ := by
      have h1 : (2 : ℝ) ^ (n + 1) * (latticePointCount (n - 1) P : ℝ) / (n : ℝ) ^ (n + 1) *
          ((Nat.choose (2 * n) (n - 1) : ℝ) * (latticePointCount (n - 1) P : ℝ)⁻¹ *
            ((2 : ℝ) ^ (n + 1))⁻¹) =
          ((n : ℝ)⁻¹ * (Nat.choose (2 * n) (n - 1) : ℝ)) / (n : ℝ) ^ n := by
        rw [pow_succ (n : ℝ) n]; field_simp [hn_pos.ne', hG_pos.ne']
      rw [h1, hbinom]; ring
    calc _ = ((2 : ℝ) ^ (n + 1) * (latticePointCount (n - 1) P : ℝ) / (n : ℝ) ^ (n + 1) *
              ((Nat.choose (2 * n) (n - 1) : ℝ) * (latticePointCount (n - 1) P : ℝ)⁻¹ *
                ((2 : ℝ) ^ (n + 1))⁻¹)) *
              ∫ y in P, (fiberLength n K y) ^ ((n : ℝ) + 1) ∂(latticeMeasure (n - 1)) := by ring
      _ = _ := by rw [hcoef]; ring
  have hrhs : (2 : ℝ) ^ (n + 1) * (latticePointCount (n - 1) P : ℝ) / (n : ℝ) ^ (n + 1) *
      ((n : ℝ) * (latticePointCount (n - 1) P : ℝ)⁻¹ *
        ((hybridMeasure n).real (steinerSymm n K + embeddedOpenCube n) / 2)) ^ (n + 1) =
      ((hybridMeasure n).real (steinerSymm n K + embeddedOpenCube n)) ^ (n + 1) /
        (latticePointCount (n - 1) P : ℝ) ^ n := by
    rw [mul_pow, mul_pow, div_pow, inv_pow, pow_succ (latticePointCount (n - 1) P : ℝ) n]
    field_simp [hn_pos.ne', hG_pos.ne']
  linarith

end DiscreteZhangPreIntegration

/-! ### 4. Radial Support & Lattice-Point Corollary (`cor:ZhangPreIntegrationLatticePoint`) -/

section LatticePointCorollary

variable {n : ℕ} [NeZero n] {K : Set (EuclideanSpace ℝ (Fin n))}

/-- Difference-body radial support (`eq:RadialFunctionDifferenceBody`, L405):
for a compact set `K` and `u ≠ 0`, `K ∩ (r • u +ᵥ K) = ∅` whenever `r > ρ_{K - K}(u)`. -/
theorem inter_vadd_eq_empty_of_radialFun_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Set E} (hL : IsCompact L) {u : E} (hu : u ≠ 0) {r : ℝ} (hr : radialFun (L - L) u < r) :
    L ∩ (r • u +ᵥ L) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨hxL, hxru⟩
  obtain ⟨y, hyL, hyx⟩ := Set.mem_vadd_set.mp hxru
  rw [vadd_eq_add] at hyx
  have hru : r • u ∈ L - L :=
    ⟨x, hxL, y, hyL, by rw [← hyx]; exact add_sub_cancel_right (r • u) y⟩
  have hcomp : IsCompact (L - L) := by rw [sub_eq_add_neg]; exact hL.add hL.neg
  have hle : r ≤ radialFun (L - L) u :=
    le_csSup (bddAbove_radialSet hcomp hu) ⟨(radialFun_nonneg (L - L) u).trans hr.le, hru⟩
  linarith

/-- Positive set-homogeneity of `Convex.radialFun`: `ρ_{c • L}(u) = c * ρ_L(u)` for `c > 0`. -/
theorem radialFun_smul_set_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Set E) {c : ℝ} (hc : 0 < c) (u : E) :
    radialFun (c • L) u = c * radialFun L u := by
  have hset : {t : ℝ | 0 ≤ t ∧ t • u ∈ c • L} = c • {s : ℝ | 0 ≤ s ∧ s • u ∈ L} := by
    ext t; simp only [mem_ofPred_eq, mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨ht, y, hyL, hcy⟩
      refine ⟨c⁻¹ * t, ⟨mul_nonneg (inv_nonneg.mpr hc.le) ht, ?_⟩, mul_inv_cancel_left₀ hc.ne' t⟩
      rwa [show (c⁻¹ * t) • u = y from smul_right_injective _ hc.ne' (by
        dsimp only; rw [smul_smul, mul_inv_cancel_left₀ hc.ne', hcy])]
    · rintro ⟨s, ⟨hs, hsu⟩, rfl⟩
      exact ⟨mul_nonneg hc.le hs, s • u, hsu, by rw [smul_smul]⟩
  rw [radialFun_def, hset, radialFun_def]
  exact Real.sSup_smul_of_nonneg hc.le _

private theorem radialFun_sub_self_pos (hK : IsConvexBody K) :
    0 < radialFun (K - K) (lastBasisVec n) :=
  radialFun_pos_of_zero_mem_interior hK.differenceBody.isCompact
    (isCenteredSymmetricConvexBody_sub_self hK.isCompact hK.convex
      hK.nonempty_interior).zero_mem_interior (lastBasisVec_ne_zero n)

private theorem measurable_latticePointCount_inter_vadd (hK : IsConvexBody K) :
    Measurable (fun r : ℝ ↦
      (latticePointCount n (K ∩ (r • lastBasisVec n +ᵥ K)) : ℝ)) := by
  classical
  have hfin := finite_preimage_intVecToEuclidean_of_isBounded hK.isBounded
  have hfun : (fun r : ℝ ↦ (latticePointCount n (K ∩ (r • lastBasisVec n +ᵥ K)) : ℝ)) =
      fun r : ℝ ↦ ∑ w ∈ hfin.toFinset,
        if intVecToEuclidean n w ∈ r • lastBasisVec n +ᵥ K then (1 : ℝ) else 0 := by
    funext r
    have hpre : intVecToEuclidean n ⁻¹' (K ∩ (r • lastBasisVec n +ᵥ K)) =
        (hfin.toFinset.filter fun w ↦ intVecToEuclidean n w ∈ r • lastBasisVec n +ᵥ K :
          Finset (Fin n → ℤ)) := by
      ext w; simp
    rw [latticePointCount_def, hpre, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hfun]
  refine Finset.measurable_sum _ fun w _ ↦ ?_
  have hset : MeasurableSet {r : ℝ | intVecToEuclidean n w ∈ r • lastBasisVec n +ᵥ K} := by
    have heq : {r : ℝ | intVecToEuclidean n w ∈ r • lastBasisVec n +ᵥ K} =
        (fun r : ℝ ↦ intVecToEuclidean n w - r • lastBasisVec n) ⁻¹' K := by
      ext r; simp [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, sub_eq_add_neg, add_comm]
    rw [heq]
    exact hK.isClosed.measurableSet.preimage
      (continuous_const.sub (continuous_id.smul continuous_const)).measurable
  exact measurable_const.ite hset measurable_const

private theorem integrableOn_Ioc_rpow_mul_latticePointCount_inter (hK : IsConvexBody K) :
    IntegrableOn (fun r : ℝ ↦ r ^ ((n : ℝ) - 1) *
        (latticePointCount n (K ∩ (r • lastBasisVec n +ᵥ K)) : ℝ))
      (Ioc 0 (radialFun (K - K) (lastBasisVec n))) volume := by
  set ρ := radialFun (K - K) (lastBasisVec n)
  have hρ : 0 < ρ := radialFun_sub_self_pos hK
  have hwt : IntegrableOn (fun r : ℝ ↦ r ^ ((n : ℝ) - 1)) (Ioc 0 ρ) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hρ.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := ρ) (r := (n : ℝ) - 1)
        (by linarith [show (1 : ℝ) ≤ n from by exact_mod_cast NeZero.one_le]))
  have hm : AEStronglyMeasurable (fun r : ℝ ↦ r ^ ((n : ℝ) - 1) *
      (latticePointCount n (K ∩ (r • lastBasisVec n +ᵥ K)) : ℝ))
      (volume.restrict (Ioc 0 ρ)) :=
    ((measurable_id.pow_const _).mul
      (measurable_latticePointCount_inter_vadd hK)).aestronglyMeasurable
  refine (hwt.const_mul (latticePointCount n K : ℝ)).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hrp : 0 ≤ r ^ ((n : ℝ) - 1) := Real.rpow_nonneg hr.1.le _
  rw [Real.norm_of_nonneg (mul_nonneg hrp (Nat.cast_nonneg _)),
    mul_comm (latticePointCount n K : ℝ)]
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (latticePointCount_mono inter_subset_left hK.isBounded)) hrp

private theorem integrableOn_Ioi_rpow_mul_latticePointCount_inter (hK : IsConvexBody K) :
    IntegrableOn (fun r : ℝ ↦ r ^ ((n : ℝ) - 1) *
      (latticePointCount n (K ∩ (r • lastBasisVec n +ᵥ K)) : ℝ)) (Ioi 0) volume := by
  set ρ := radialFun (K - K) (lastBasisVec n)
  have hind : IntegrableOn ((Ioc (0 : ℝ) ρ).indicator fun r : ℝ ↦ r ^ ((n : ℝ) - 1) *
      (latticePointCount n (K ∩ (r • lastBasisVec n +ᵥ K)) : ℝ)) (Ioi 0) volume := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_self_of_subset_left Set.Ioc_subset_Ioi_self]
    exact integrableOn_Ioc_rpow_mul_latticePointCount_inter hK
  refine hind.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
  have hr0 : 0 < r := Set.mem_Ioi.mp hr
  by_cases hrρ : r ≤ ρ
  · rw [indicator_of_mem (show r ∈ Ioc 0 ρ from ⟨hr0, hrρ⟩)]
  · rw [indicator_of_notMem (show r ∉ Ioc 0 ρ from fun h ↦ hrρ h.2),
      inter_vadd_eq_empty_of_radialFun_lt hK.isCompact (lastBasisVec_ne_zero n)
        (lt_of_not_ge hrρ), latticePointCount_empty, Nat.cast_zero, mul_zero]

private theorem integral_Ioi_eq_Ioc_of_eq_zero_of_gt {f : ℝ → ℝ} {ρ : ℝ}
    (h0 : ∀ r, ρ < r → f r = 0) :
    ∫ r in Ioi (0 : ℝ), f r = ∫ r in Ioc (0 : ℝ) ρ, f r := by
  have heq : ∫ r in Ioi (0 : ℝ), f r = ∫ r in Ioi (0 : ℝ), (Ioc (0 : ℝ) ρ).indicator f r := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := Set.mem_Ioi.mp hr
    by_cases hrρ : r ≤ ρ
    · rw [indicator_of_mem (show r ∈ Ioc 0 ρ from ⟨hr0, hrρ⟩)]
    · rw [indicator_of_notMem (show r ∉ Ioc 0 ρ from fun h ↦ hrρ h.2), h0 r (lt_of_not_ge hrρ)]
  rw [heq, setIntegral_indicator measurableSet_Ioc,
    show Ioi (0 : ℝ) ∩ Ioc (0 : ℝ) ρ = Ioc (0 : ℝ) ρ from Set.inter_eq_right.mpr fun _ hr ↦ hr.1]

private theorem integral_Ioc_nat_mul_rpow_sub_one {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (n : ℝ) * ∫ r in Ioc (0 : ℝ) ρ, r ^ ((n : ℝ) - 1) = ρ ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [← intervalIntegral.integral_of_le hρ,
    integral_rpow (Or.inl (by linarith [show (1 : ℝ) ≤ n from by exact_mod_cast NeZero.one_le] :
      -1 < (n : ℝ) - 1)), sub_add_cancel, Real.zero_rpow hn_pos.ne', sub_zero, Real.rpow_natCast]
  field_simp [hn_pos.ne']

/-- **Corollary `cor:ZhangPreIntegrationLatticePoint` (L242–248, proved L795–813)**:
pure lattice-point-enumerator version of `thm:DiscreteZhangPreIntegration`. -/
theorem zhang_pre_integration_latticePointCount (hK : IsConvexBody K)
    (hmax : ∀ y, fiberLength n K y ≤ fiberLength n K 0) :
    ((Nat.choose (2 * n) n : ℝ) / (n : ℝ) ^ n) *
      ((n : ℝ) * ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1) *
        (latticePointCount n (K ∩ (r • lastBasisVec n +ᵥ K)) : ℝ)) ≤
      ((Nat.choose (2 * n) n : ℝ) / (n : ℝ) ^ n) *
        (radialFun (K - K) (lastBasisVec n)) ^ n *
        (latticePointCount (n - 1) (projCoord n '' K) : ℝ) +
      ((latticePointCount n (steinerSymm n K + embeddedOpenCube n) : ℝ) +
        (latticePointCount (n - 1) (projCoord n '' K + openSymmUnitCube (n - 1)) : ℝ)) ^
          (n + 1) /
        (latticePointCount (n - 1) (projCoord n '' K) : ℝ) ^ n := by
  let ρ := radialFun (K - K) (lastBasisVec n)
  let C : ℝ := (Nat.choose (2 * n) n : ℝ) / (n : ℝ) ^ n
  have hρ : 0 < ρ := radialFun_sub_self_pos hK
  have hC : 0 ≤ C := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hmain := discrete_zhang_pre_integration hK hmax
  have hrhs_le : ((hybridMeasure n).real (steinerSymm n K + embeddedOpenCube n)) ^ (n + 1) /
      (latticePointCount (n - 1) (projCoord n '' K) : ℝ) ^ n ≤
      ((latticePointCount n (steinerSymm n K + embeddedOpenCube n) : ℝ) +
        (latticePointCount (n - 1) (projCoord n '' K + openSymmUnitCube (n - 1)) : ℝ)) ^
          (n + 1) /
        (latticePointCount (n - 1) (projCoord n '' K) : ℝ) ^ n := by
    refine div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (hybridMeasure_real_nonneg _) ?_ (n + 1)) (by positivity)
    have hle := hybridMeasure_real_le_latticePointCount_add_proj
      ((convex_steinerSymm hK.convex).add (convex_embeddedOpenCube n))
      ((isBounded_steinerSymm hK.isBounded).add (isBounded_embeddedOpenCube n))
    rwa [projCoord_image_add_embeddedOpenCube, projCoord_image_steinerSymm] at hle
  have hmu_Ioc : ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1) *
        (hybridMeasure n).real (K ∩ (r • lastBasisVec n +ᵥ K)) =
      ∫ r in Ioc (0 : ℝ) ρ, r ^ ((n : ℝ) - 1) *
        (hybridMeasure n).real (K ∩ (r • lastBasisVec n +ᵥ K)) :=
    integral_Ioi_eq_Ioc_of_eq_zero_of_gt fun r hr ↦ by
      rw [inter_vadd_eq_empty_of_radialFun_lt hK.isCompact (lastBasisVec_ne_zero n) hr,
        measureReal_empty, mul_zero]
  have hG_Ioc : ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1) *
        (latticePointCount n (K ∩ (r • lastBasisVec n +ᵥ K)) : ℝ) =
      ∫ r in Ioc (0 : ℝ) ρ, r ^ ((n : ℝ) - 1) *
        (latticePointCount n (K ∩ (r • lastBasisVec n +ᵥ K)) : ℝ) :=
    integral_Ioi_eq_Ioc_of_eq_zero_of_gt fun r hr ↦ by
      rw [inter_vadd_eq_empty_of_radialFun_lt hK.isCompact (lastBasisVec_ne_zero n) hr,
        latticePointCount_empty, Nat.cast_zero, mul_zero]
  have hint_G : IntegrableOn (fun r : ℝ ↦ r ^ ((n : ℝ) - 1) *
      (latticePointCount n (K ∩ (r • lastBasisVec n +ᵥ K)) : ℝ)) (Ioc 0 ρ) volume :=
    integrableOn_Ioc_rpow_mul_latticePointCount_inter hK
  have hint_const : IntegrableOn (fun r : ℝ ↦ r ^ ((n : ℝ) - 1) *
      (latticePointCount (n - 1) (projCoord n '' K) : ℝ)) (Ioc 0 ρ) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hρ.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := ρ) (r := (n : ℝ) - 1)
        (by linarith [show (1 : ℝ) ≤ n from by exact_mod_cast NeZero.one_le]))).mul_const _
  have hint_mu : IntegrableOn (fun r : ℝ ↦ r ^ ((n : ℝ) - 1) *
      (hybridMeasure n).real (K ∩ (r • lastBasisVec n +ᵥ K))) (Ioc 0 ρ) volume :=
    (integrableOn_Ioi_rpow_mul_hybridMeasure_inter hK hn_pos).mono_set (fun _ hr ↦ hr.1)
  have hmono : ∫ r in Ioc (0 : ℝ) ρ, (r ^ ((n : ℝ) - 1) *
        (latticePointCount n (K ∩ (r • lastBasisVec n +ᵥ K)) : ℝ) -
        r ^ ((n : ℝ) - 1) * (latticePointCount (n - 1) (projCoord n '' K) : ℝ)) ≤
      ∫ r in Ioc (0 : ℝ) ρ, r ^ ((n : ℝ) - 1) *
        (hybridMeasure n).real (K ∩ (r • lastBasisVec n +ᵥ K)) := by
    refine setIntegral_mono_on (hint_G.sub hint_const) hint_mu measurableSet_Ioc fun r hr ↦ ?_
    have hrp : 0 ≤ r ^ ((n : ℝ) - 1) := Real.rpow_nonneg hr.1.le _
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ hrp
    have h1 := latticePointCount_sub_proj_le_hybridMeasure_real
      (hK.convex.inter (hK.convex.vadd (r • lastBasisVec n)))
      (hK.isBounded.subset inter_subset_left)
    have h2 : (latticePointCount (n - 1) (projCoord n '' (K ∩ (r • lastBasisVec n +ᵥ K))) : ℝ) ≤
        (latticePointCount (n - 1) (projCoord n '' K) : ℝ) :=
      Nat.cast_le.mpr (latticePointCount_mono (image_mono inter_subset_left)
        (isBounded_projCoord hK.isBounded))
    linarith
  rw [integral_sub hint_G hint_const, integral_mul_const] at hmono
  have hlow : (n : ℝ) * (∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1) *
        (latticePointCount n (K ∩ (r • lastBasisVec n +ᵥ K)) : ℝ)) -
      ρ ^ n * (latticePointCount (n - 1) (projCoord n '' K) : ℝ) ≤
      (n : ℝ) * ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1) *
        (hybridMeasure n).real (K ∩ (r • lastBasisVec n +ᵥ K)) := by
    rw [hG_Ioc, hmu_Ioc]
    have hmul := mul_le_mul_of_nonneg_left hmono hn_pos.le
    rw [mul_sub, ← mul_assoc, integral_Ioc_nat_mul_rpow_sub_one hρ.le] at hmul
    exact hmul
  have hClow := mul_le_mul_of_nonneg_left hlow hC
  rw [mul_sub, ← mul_assoc C] at hClow
  dsimp only [C, ρ] at hClow ⊢
  linarith [hmain.trans hrhs_le]

end LatticePointCorollary

/-! ### 5. Discrete-to-Continuous Recovery (`cor:DiscreteToContinuous`) -/

section DiscreteToContinuous

variable {n : ℕ} [NeZero n] {K : Set (EuclideanSpace ℝ (Fin n))}

private theorem smul_inter_vadd_eq (K : Set (EuclideanSpace ℝ (Fin n))) {lam : ℝ}
    (hlam : 0 < lam) (s : ℝ) :
    (lam • K) ∩ ((lam * s) • lastBasisVec n +ᵥ (lam • K)) =
      lam • (K ∩ (s • lastBasisVec n +ᵥ K)) := by
  ext x
  simp only [mem_inter_iff, mem_smul_set, mem_vadd_set, vadd_eq_add]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hba⟩
    refine ⟨a, ⟨ha, b, hb, smul_right_injective _ hlam.ne' ?_⟩, rfl⟩
    dsimp only; rw [smul_add, smul_smul]; exact hba
  · rintro ⟨a, ⟨ha, b, hb, hba⟩, rfl⟩
    refine ⟨⟨a, ha, rfl⟩, lam • b, ⟨b, hb, rfl⟩, ?_⟩
    rw [← smul_smul, ← smul_add, hba]

private theorem mem_projCoord_inter_vadd_iff (hK : IsConvexBody K) {r : ℝ} (hr : 0 ≤ r)
    (y : EuclideanSpace ℝ (Fin (n - 1))) :
    y ∈ projCoord n '' (K ∩ (r • lastBasisVec n +ᵥ K)) ↔
      y ∈ projCoord n '' K ∧ r ≤ fiberLength n K y := by
  rw [← fiberSlice_nonempty_iff]
  have hslice : fiberSlice n (K ∩ (r • lastBasisVec n +ᵥ K)) y =
      fiberSlice n K y ∩ (r +ᵥ fiberSlice n K y) := by
    ext t; simp only [mem_fiberSlice_iff, mem_inter_iff, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    exact and_congr_right fun _ ↦ by
      rw [show -(r • lastBasisVec n) + (embedHyperplane n y + t • lastBasisVec n) =
        embedHyperplane n y + (-r + t) • lastBasisVec n by rw [add_smul, neg_smul]; abel]
  rw [hslice]
  constructor
  · rintro ⟨t, ht1, ht2⟩
    have hy : y ∈ projCoord n '' K := fiberSlice_nonempty_iff.mp ⟨t, ht1⟩
    have hIb := fiberSlice_isBounded hK.isBounded y
    rcases Set.mem_vadd_set.mp ht2 with ⟨s, hsK, hst⟩
    rw [vadd_eq_add] at hst
    have ht2' : -r + t ∈ fiberSlice n K y := by convert hsK using 1; linarith
    refine ⟨hy, ?_⟩
    rw [fiberLength_eq_sSup_sub_sInf hK.convex hK.isBounded hy]
    linarith [csInf_le hIb.bddBelow ht2', le_csSup hIb.bddAbove ht1]
  · rintro ⟨hy, hrlen⟩
    have hIc := fiberSlice_isCompact hK.isCompact y
    have hne := fiberSlice_nonempty_iff.mpr hy
    set a := sInf (fiberSlice n K y); set b := sSup (fiberSlice n K y)
    have ha : a ∈ fiberSlice n K y := hIc.isClosed.csInf_mem hne hIc.bddBelow
    have hb : b ∈ fiberSlice n K y := hIc.isClosed.csSup_mem hne hIc.bddAbove
    rw [fiberLength_eq_sSup_sub_sInf hK.convex hK.isBounded hy] at hrlen
    refine ⟨a + r,
      (fiberSlice_convex hK.convex y).ordConnected.out ha hb ⟨by linarith, by linarith⟩,
      ⟨a, ha, by simp [vadd_eq_add, add_comm]⟩⟩

private theorem integrableOn_Ioi_rpow_mul_proj_latticePointCount_inter (hK : IsConvexBody K) :
    IntegrableOn (fun r : ℝ ↦ r ^ ((n : ℝ) - 1) *
      (latticePointCount (n - 1)
        (projCoord n '' (K ∩ (r • lastBasisVec n +ᵥ K))) : ℝ)) (Ioi 0) volume := by
  set ρ := radialFun (K - K) (lastBasisVec n)
  have hρ : 0 < ρ := radialFun_sub_self_pos hK
  have hfin := finite_preimage_intVecToEuclidean_of_isBounded (isBounded_projCoord hK.isBounded)
  set s := hfin.toFinset
  have hsum_eq : ∀ r : ℝ, 0 < r →
      (latticePointCount (n - 1) (projCoord n '' (K ∩ (r • lastBasisVec n +ᵥ K))) : ℝ) =
      ∑ z ∈ s, if r ≤ fiberLength n K (intVecToEuclidean (n - 1) z) then (1 : ℝ) else 0 := by
    intro r hr
    have hpre : intVecToEuclidean (n - 1) ⁻¹' (projCoord n '' (K ∩ (r • lastBasisVec n +ᵥ K))) =
        (s.filter fun z ↦ r ≤ fiberLength n K (intVecToEuclidean (n - 1) z) :
          Finset (Fin (n - 1) → ℤ)) := by
      ext z; simp [s, mem_projCoord_inter_vadd_iff hK hr.le]
    rw [latticePointCount_def, hpre, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hm : AEStronglyMeasurable (fun r : ℝ ↦ r ^ ((n : ℝ) - 1) *
      (latticePointCount (n - 1)
        (projCoord n '' (K ∩ (r • lastBasisVec n +ᵥ K))) : ℝ)) (volume.restrict (Ioi 0)) := by
    have hm' : Measurable (fun r : ℝ ↦ r ^ ((n : ℝ) - 1) *
        ∑ z ∈ s, if r ≤ fiberLength n K (intVecToEuclidean (n - 1) z) then (1 : ℝ) else 0) :=
      (measurable_id.pow_const _).mul (Finset.measurable_sum _ fun z _ ↦
        measurable_const.ite (measurableSet_Iic : MeasurableSet (Iic _)) measurable_const)
    exact hm'.aestronglyMeasurable.congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ by
        dsimp only; rw [hsum_eq r (Set.mem_Ioi.mp hr)])
  have hwt : IntegrableOn (fun r : ℝ ↦ r ^ ((n : ℝ) - 1)) (Ioc 0 ρ) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hρ.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := ρ) (r := (n : ℝ) - 1)
        (by linarith [show (1 : ℝ) ≤ n from by exact_mod_cast NeZero.one_le]))
  have hdom : IntegrableOn ((Ioc (0 : ℝ) ρ).indicator fun r : ℝ ↦
      (latticePointCount (n - 1) (projCoord n '' K) : ℝ) * r ^ ((n : ℝ) - 1)) (Ioi 0) volume := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_self_of_subset_left Set.Ioc_subset_Ioi_self]
    exact hwt.const_mul _
  refine hdom.mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 < r := Set.mem_Ioi.mp hr
  have hrp : 0 ≤ r ^ ((n : ℝ) - 1) := Real.rpow_nonneg hr0.le _
  rw [Real.norm_of_nonneg (mul_nonneg hrp (Nat.cast_nonneg _))]
  by_cases hrρ : r ≤ ρ
  · rw [indicator_of_mem (show r ∈ Ioc 0 ρ from ⟨hr0, hrρ⟩),
      mul_comm (latticePointCount (n - 1) (projCoord n '' K) : ℝ)]
    exact mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (latticePointCount_mono (image_mono inter_subset_left)
        (isBounded_projCoord hK.isBounded))) hrp
  · rw [indicator_of_notMem (show r ∉ Ioc 0 ρ from fun h ↦ hrρ h.2),
      inter_vadd_eq_empty_of_radialFun_lt hK.isCompact (lastBasisVec_ne_zero n) (lt_of_not_ge hrρ),
      image_empty, latticePointCount_empty, Nat.cast_zero, mul_zero]

/-- **Claim 1 (`eq:Claim1`, L888–912)**:
`λ^{-2n} * n * ∫_0^∞ r^{n-1} G_n(λ K ∩ (r e_n + λ K)) dr →
  n * ∫_0^∞ r^{n-1} vol_n(K ∩ (r e_n + K)) dr` as `λ → ∞`. -/
theorem tendsto_scaled_integral_latticePointCount_inter (hK : IsConvexBody K) :
    Tendsto (fun lam : ℝ ↦ (lam ^ (2 * n))⁻¹ * ((n : ℝ) *
        ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1) *
          (latticePointCount n ((lam • K) ∩ (r • lastBasisVec n +ᵥ (lam • K))) : ℝ)))
      atTop (𝓝 ((n : ℝ) * ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1) *
        volume.real (K ∩ (r • lastBasisVec n +ᵥ K)))) := by
  set ρ := radialFun (K - K) (lastBasisVec n)
  have hρ : 0 < ρ := radialFun_sub_self_pos hK
  let F : ℝ → ℝ → ℝ := fun lam s ↦ s ^ ((n : ℝ) - 1) *
    ((latticePointCount n (lam • (K ∩ (s • lastBasisVec n +ᵥ K))) : ℝ) / lam ^ n)
  let bound : ℝ → ℝ := fun s ↦ (volume.real K + 1) * s ^ ((n : ℝ) - 1)
  have hbound_int : Integrable bound (volume.restrict (Ioc 0 ρ)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hρ.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := ρ) (r := (n : ℝ) - 1)
        (by linarith [show (1 : ℝ) ≤ n from by exact_mod_cast NeZero.one_le]))).const_mul _
  have hmeas_ev : ∀ᶠ lam in atTop, AEStronglyMeasurable (F lam) (volume.restrict (Ioc 0 ρ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hm : Measurable (F lam) := by
      have heq : F lam = fun s ↦ s ^ ((n : ℝ) - 1) *
          ((latticePointCount n ((lam • K) ∩ ((lam * s) • lastBasisVec n +ᵥ (lam • K))) : ℝ) /
            lam ^ n) := funext fun s ↦ by dsimp [F]; rw [smul_inter_vadd_eq K hlam s]
      rw [heq]
      exact (measurable_id.pow_const _).mul
        (((measurable_latticePointCount_inter_vadd (hK.smul hlam.ne')).comp
          (measurable_const.mul measurable_id)).div_const _)
    exact hm.aestronglyMeasurable
  have hK_lim := tendsto_latticePointCount_smul_div_rpow_of_convex hK.convex hK.isBounded
  have hdom_ev : ∀ᶠ lam in atTop, ∀ᵐ s ∂(volume.restrict (Ioc 0 ρ)), ‖F lam s‖ ≤ bound s := by
    have hev := (hK_lim.eventually (gt_mem_nhds (lt_add_one (volume.real K)))).and
      (eventually_gt_atTop (0 : ℝ))
    filter_upwards [hev] with lam ⟨hKbound, hlam⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hsp : 0 ≤ s ^ ((n : ℝ) - 1) := Real.rpow_nonneg hs.1.le _
    dsimp only [F, bound]
    rw [Real.norm_of_nonneg
        (mul_nonneg hsp (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hlam.le n))),
      mul_comm (volume.real K + 1)]
    refine mul_le_mul_of_nonneg_left ?_ hsp
    have hmono : (latticePointCount n (lam • (K ∩ (s • lastBasisVec n +ᵥ K))) : ℝ) / lam ^ n ≤
        (latticePointCount n (lam • K) : ℝ) / lam ^ n :=
      div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (latticePointCount_mono (smul_set_mono inter_subset_left)
          (hK.isBounded.smul₀ lam))) (pow_nonneg hlam.le n)
    exact hmono.trans hKbound.le
  have hlim_ae : ∀ᵐ s ∂(volume.restrict (Ioc 0 ρ)),
      Tendsto (fun lam ↦ F lam s) atTop
        (𝓝 (s ^ ((n : ℝ) - 1) * volume.real (K ∩ (s • lastBasisVec n +ᵥ K)))) := by
    filter_upwards with s
    exact (tendsto_latticePointCount_smul_div_rpow_of_convex
      (hK.convex.inter (hK.convex.vadd (s • lastBasisVec n)))
      (hK.isBounded.subset inter_subset_left)).const_mul (s ^ ((n : ℝ) - 1))
  have hdct := (tendsto_integral_filter_of_dominated_convergence bound hmeas_ev hdom_ev
    hbound_int hlim_ae).const_mul (n : ℝ)
  have hvol_Ioc : ∫ s in Ioc (0 : ℝ) ρ, s ^ ((n : ℝ) - 1) *
        volume.real (K ∩ (s • lastBasisVec n +ᵥ K)) =
      ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1) * volume.real (K ∩ (r • lastBasisVec n +ᵥ K)) :=
    (integral_Ioi_eq_Ioc_of_eq_zero_of_gt fun r hr ↦ by
      rw [inter_vadd_eq_empty_of_radialFun_lt hK.isCompact (lastBasisVec_ne_zero n) hr,
        measureReal_empty, mul_zero]).symm
  rw [hvol_Ioc] at hdct
  refine hdct.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  dsimp only [F]
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi'
    (fun r : ℝ ↦ r ^ ((n : ℝ) - 1) *
      (latticePointCount n ((lam • K) ∩ (r • lastBasisVec n +ᵥ (lam • K))) : ℝ)) 0 hlam
  simp only [mul_zero, smul_eq_mul] at hcomp
  have hlam_pow : lam * lam ^ ((n : ℝ) - 1) = lam ^ n := by
    rw [mul_comm, ← Real.rpow_add_one hlam.ne' ((n : ℝ) - 1), sub_add_cancel, Real.rpow_natCast]
  have hstep : ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1) *
        (latticePointCount n ((lam • K) ∩ (r • lastBasisVec n +ᵥ (lam • K))) : ℝ) =
      lam ^ n * ∫ s in Ioi (0 : ℝ), s ^ ((n : ℝ) - 1) *
        (latticePointCount n (lam • (K ∩ (s • lastBasisVec n +ᵥ K))) : ℝ) := by
    rw [← hcomp, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs0 : 0 < s := Set.mem_Ioi.mp hs
    rw [Real.mul_rpow hlam.le hs0.le, smul_inter_vadd_eq K hlam s, ← hlam_pow]
    ring
  have hIoc_eq : ∫ s in Ioi (0 : ℝ), s ^ ((n : ℝ) - 1) *
        (latticePointCount n (lam • (K ∩ (s • lastBasisVec n +ᵥ K))) : ℝ) =
      ∫ s in Ioc (0 : ℝ) ρ, s ^ ((n : ℝ) - 1) *
        (latticePointCount n (lam • (K ∩ (s • lastBasisVec n +ᵥ K))) : ℝ) :=
    integral_Ioi_eq_Ioc_of_eq_zero_of_gt fun s hs ↦ by
      rw [inter_vadd_eq_empty_of_radialFun_lt hK.isCompact (lastBasisVec_ne_zero n) hs,
        smul_set_empty, latticePointCount_empty, Nat.cast_zero, mul_zero]
  have hdiv : ∫ s in Ioc (0 : ℝ) ρ, s ^ ((n : ℝ) - 1) *
        ((latticePointCount n (lam • (K ∩ (s • lastBasisVec n +ᵥ K))) : ℝ) / lam ^ n) =
      (lam ^ n)⁻¹ * ∫ s in Ioc (0 : ℝ) ρ, s ^ ((n : ℝ) - 1) *
        (latticePointCount n (lam • (K ∩ (s • lastBasisVec n +ᵥ K))) : ℝ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by ring
  rw [hstep, hIoc_eq, hdiv, show lam ^ (2 * n) = lam ^ n * lam ^ n by rw [two_mul, pow_add]]
  field_simp [hlam.ne']

/-- **Claim 2 (`eq:Claim2`, L914–928)**:
`λ^{-2n} * n * ∫_0^∞ r^{n-1} G_{n-1}(P_{e_n^\perp}(λ K ∩ (r e_n + λ K))) dr → 0` as `λ → ∞`. -/
theorem tendsto_scaled_integral_proj_latticePointCount_inter (hK : IsConvexBody K) :
    Tendsto (fun lam : ℝ ↦ (lam ^ (2 * n))⁻¹ * ((n : ℝ) *
        ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1) *
          (latticePointCount (n - 1)
            (projCoord n '' ((lam • K) ∩ (r • lastBasisVec n +ᵥ (lam • K)))) : ℝ)))
      atTop (𝓝 0) := by
  set P := projCoord n '' K
  set ρ := radialFun (K - K) (lastBasisVec n)
  have hP := isConvexBody_projCoord hK
  have hρ : 0 < ρ := radialFun_sub_self_pos hK
  have hn1 : 1 ≤ n := NeZero.one_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hup_lim : Tendsto (fun lam : ℝ ↦
      lam⁻¹ * ((latticePointCount (n - 1) (lam • P) : ℝ) / lam ^ (n - 1)) * ρ ^ n)
      atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.mul
      (tendsto_latticePointCount_smul_div_rpow_of_convex hP.convex hP.isBounded)).mul_const (ρ ^ n)
    simpa using h
  refine squeeze_zero' ?_ ?_ hup_lim
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    refine mul_nonneg (inv_nonneg.mpr (pow_nonneg hlam.le _))
      (mul_nonneg hn_pos.le (setIntegral_nonneg measurableSet_Ioi fun r hr ↦
        mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hr).le _) (Nat.cast_nonneg _)))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hKlam := hK.smul hlam.ne'
    have hrad : radialFun (lam • K - lam • K) (lastBasisVec n) = lam * ρ := by
      rw [show lam • K - lam • K = lam • (K - K) by
        ext x; simp only [Set.mem_sub, mem_smul_set]
        exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, h⟩ ↦
            ⟨a - b, ⟨a, ha, b, hb, rfl⟩, by rw [smul_sub, h]⟩,
          fun ⟨_, ⟨a, ha, b, hb, rfl⟩, h⟩ ↦
            ⟨lam • a, ⟨a, ha, rfl⟩, lam • b, ⟨b, hb, rfl⟩,
              by rw [← smul_sub, h]⟩⟩,
        radialFun_smul_set_pos _ hlam]
    have hIoc : ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1) *
          (latticePointCount (n - 1)
            (projCoord n '' ((lam • K) ∩ (r • lastBasisVec n +ᵥ (lam • K)))) : ℝ) =
        ∫ r in Ioc (0 : ℝ) (lam * ρ), r ^ ((n : ℝ) - 1) *
          (latticePointCount (n - 1)
            (projCoord n '' ((lam • K) ∩ (r • lastBasisVec n +ᵥ (lam • K)))) : ℝ) :=
      integral_Ioi_eq_Ioc_of_eq_zero_of_gt fun r hr ↦ by
        rw [inter_vadd_eq_empty_of_radialFun_lt hKlam.isCompact (lastBasisVec_ne_zero n)
            (hrad.symm ▸ hr), image_empty, latticePointCount_empty, Nat.cast_zero, mul_zero]
    have hmono : ∫ r in Ioc (0 : ℝ) (lam * ρ), r ^ ((n : ℝ) - 1) *
          (latticePointCount (n - 1)
            (projCoord n '' ((lam • K) ∩ (r • lastBasisVec n +ᵥ (lam • K)))) : ℝ) ≤
        ∫ r in Ioc (0 : ℝ) (lam * ρ), r ^ ((n : ℝ) - 1) *
          (latticePointCount (n - 1) (lam • P) : ℝ) := by
      refine setIntegral_mono_on
        ((integrableOn_Ioi_rpow_mul_proj_latticePointCount_inter hKlam).mono_set (fun _ hr ↦ hr.1))
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le (mul_nonneg hlam.le hρ.le)).mp
          (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := lam * ρ)
            (r := (n : ℝ) - 1)
            (by linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn1]))).mul_const _)
        measurableSet_Ioc fun r hr ↦ ?_
      refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) (Real.rpow_nonneg hr.1.le _)
      rw [← image_smul_set (projCoord n) lam K]
      exact latticePointCount_mono (image_mono inter_subset_left)
        (isBounded_projCoord hKlam.isBounded)
    rw [hIoc]
    have hstep := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono hn_pos.le)
      (inv_nonneg.mpr (pow_nonneg hlam.le (2 * n)))
    rw [integral_mul_const, ← mul_assoc (n : ℝ),
      integral_Ioc_nat_mul_rpow_sub_one (mul_nonneg hlam.le hρ.le), mul_pow] at hstep
    refine hstep.trans_eq ?_
    have hpow2 : lam ^ (2 * n) = lam ^ n * (lam * lam ^ (n - 1)) := by
      rw [two_mul, pow_add]; congr 1
      conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ']
    rw [hpow2]; field_simp [hlam.ne']

private theorem zhang_pre_integration_of_discrete_centered (hK : IsConvexBody K)
    (hmax : ∀ y, fiberLength n K y ≤ fiberLength n K 0) :
    ((Nat.choose (2 * n) n : ℝ) / (n : ℝ) ^ n) *
      ((n : ℝ) * ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1) *
        volume.real (K ∩ (r • lastBasisVec n +ᵥ K))) ≤
      (volume.real K) ^ (n + 1) / (volume.real (projCoord n '' K)) ^ n := by
  set P := projCoord n '' K
  set C : ℝ := (Nat.choose (2 * n) n : ℝ) / (n : ℝ) ^ n
  have hn1 : 1 ≤ n := NeZero.one_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hP := isConvexBody_projCoord hK
  -- Step 2: scaled discrete inequality for every `lam > 0` (L830–859)
  have hineq : ∀ᶠ lam : ℝ in atTop,
      C * ((lam ^ (2 * n))⁻¹ * ((n : ℝ) *
        ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1) *
          (latticePointCount n ((lam • K) ∩ (r • lastBasisVec n +ᵥ (lam • K))) : ℝ)) -
        (lam ^ (2 * n))⁻¹ * ((n : ℝ) *
          ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1) *
            (latticePointCount (n - 1)
              (projCoord n '' ((lam • K) ∩ (r • lastBasisVec n +ᵥ (lam • K)))) : ℝ))) ≤
      ((latticePointCount n (lam • K + embeddedOpenCube n) : ℝ) / lam ^ n +
        (latticePointCount (n - 1) (lam • P + openSymmUnitCube (n - 1)) : ℝ) / lam ^ n) ^
          (n + 1) /
        ((latticePointCount (n - 1) (lam • P) : ℝ) / lam ^ (n - 1)) ^ n := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hKlam := hK.smul hlam.ne'
    have hmax_lam : ∀ y, fiberLength n (lam • K) y ≤ fiberLength n (lam • K) 0 := fun y ↦ by
      have hy : y = lam • (lam⁻¹ • y) := by rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
      conv_lhs => rw [hy]
      rw [show (0 : EuclideanSpace ℝ (Fin (n - 1))) = lam • 0 by simp,
        fiberLength_smul_pos K hlam, fiberLength_smul_pos K hlam]
      exact mul_le_mul_of_nonneg_left (hmax _) hlam.le
    have hdz := discrete_zhang_pre_integration hKlam hmax_lam
    have hmu_st := hybridMeasure_real_steinerSymm_add_cube_le (hK.convex.smul lam)
      (hK.isBounded.smul₀ lam)
    have hmu_up := hybridMeasure_real_le_latticePointCount_add_proj
      ((hK.convex.smul lam).add (convex_embeddedOpenCube n))
      ((hK.isBounded.smul₀ lam).add (isBounded_embeddedOpenCube n))
    rw [projCoord_image_add_embeddedOpenCube, image_smul_set (projCoord n) lam K] at hmu_up
    have hG_pos : (0 : ℝ) < (latticePointCount (n - 1) (lam • P) : ℝ) := by
      have h1 := (zero_mem_projCoord_of_max_fiberLength_at_zero hKlam hmax_lam).2
      rw [image_smul_set (projCoord n) lam K] at h1
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one h1
    have hrhs_le : ((hybridMeasure n).real (steinerSymm n (lam • K) + embeddedOpenCube n)) ^
          (n + 1) / (latticePointCount (n - 1) (projCoord n '' (lam • K)) : ℝ) ^ n ≤
        ((latticePointCount n (lam • K + embeddedOpenCube n) : ℝ) +
          (latticePointCount (n - 1) (lam • P + openSymmUnitCube (n - 1)) : ℝ)) ^ (n + 1) /
          (latticePointCount (n - 1) (lam • P) : ℝ) ^ n := by
      rw [image_smul_set (projCoord n) lam K]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (hybridMeasure_real_nonneg _) (hmu_st.trans hmu_up) (n + 1))
        (by positivity)
    have hint_G := integrableOn_Ioi_rpow_mul_latticePointCount_inter hKlam
    have hint_P := integrableOn_Ioi_rpow_mul_proj_latticePointCount_inter hKlam
    have hint_mu := integrableOn_Ioi_rpow_mul_hybridMeasure_inter hKlam hn_pos
    have hlow : ∫ r in Ioi (0 : ℝ), (r ^ ((n : ℝ) - 1) *
          (latticePointCount n ((lam • K) ∩ (r • lastBasisVec n +ᵥ (lam • K))) : ℝ) -
          r ^ ((n : ℝ) - 1) * (latticePointCount (n - 1)
            (projCoord n '' ((lam • K) ∩ (r • lastBasisVec n +ᵥ (lam • K)))) : ℝ)) ≤
        ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1) *
          (hybridMeasure n).real ((lam • K) ∩ (r • lastBasisVec n +ᵥ (lam • K))) := by
      refine setIntegral_mono_on (hint_G.sub hint_P) hint_mu measurableSet_Ioi fun r hr ↦ ?_
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left
        (latticePointCount_sub_proj_le_hybridMeasure_real
          (hKlam.convex.inter (hKlam.convex.vadd (r • lastBasisVec n)))
          (hKlam.isBounded.subset inter_subset_left))
        (Real.rpow_nonneg hr.le _)
    rw [integral_sub hint_G hint_P] at hlow
    have hcomb : C * ((n : ℝ) * ((∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1) *
            (latticePointCount n ((lam • K) ∩ (r • lastBasisVec n +ᵥ (lam • K))) : ℝ)) -
          ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1) *
            (latticePointCount (n - 1)
              (projCoord n '' ((lam • K) ∩ (r • lastBasisVec n +ᵥ (lam • K)))) : ℝ))) ≤
        ((latticePointCount n (lam • K + embeddedOpenCube n) : ℝ) +
          (latticePointCount (n - 1) (lam • P + openSymmUnitCube (n - 1)) : ℝ)) ^ (n + 1) /
          (latticePointCount (n - 1) (lam • P) : ℝ) ^ n :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlow hn_pos.le)
        (by positivity)).trans (hdz.trans hrhs_le)
    have hdiv := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr (pow_nonneg hlam.le (2 * n)))
    have hrhs_eq : (lam ^ (2 * n))⁻¹ *
        (((latticePointCount n (lam • K + embeddedOpenCube n) : ℝ) +
          (latticePointCount (n - 1) (lam • P + openSymmUnitCube (n - 1)) : ℝ)) ^ (n + 1) /
          (latticePointCount (n - 1) (lam • P) : ℝ) ^ n) =
        ((latticePointCount n (lam • K + embeddedOpenCube n) : ℝ) / lam ^ n +
          (latticePointCount (n - 1) (lam • P + openSymmUnitCube (n - 1)) : ℝ) / lam ^ n) ^
            (n + 1) /
          ((latticePointCount (n - 1) (lam • P) : ℝ) / lam ^ (n - 1)) ^ n := by
      rw [← add_div, div_pow, div_pow, ← pow_mul, ← pow_mul]
      have hexp : n * (n + 1) = 2 * n + (n - 1) * n := by
        have h := Nat.sub_add_cancel hn1
        nlinarith
      rw [hexp, pow_add lam]
      field_simp [hlam.ne', hG_pos.ne']
    rw [hrhs_eq] at hdiv
    refine le_trans ?_ hdiv
    linarith [show C * ((lam ^ (2 * n))⁻¹ * ((n : ℝ) *
        ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1) *
          (latticePointCount n ((lam • K) ∩ (r • lastBasisVec n +ᵥ (lam • K))) : ℝ)) -
        (lam ^ (2 * n))⁻¹ * ((n : ℝ) *
          ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1) *
            (latticePointCount (n - 1)
              (projCoord n '' ((lam • K) ∩ (r • lastBasisVec n +ᵥ (lam • K)))) : ℝ))) =
        (lam ^ (2 * n))⁻¹ * (C * ((n : ℝ) * ((∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1) *
            (latticePointCount n ((lam • K) ∩ (r • lastBasisVec n +ᵥ (lam • K))) : ℝ)) -
          ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1) *
            (latticePointCount (n - 1)
              (projCoord n '' ((lam • K) ∩ (r • lastBasisVec n +ᵥ (lam • K)))) : ℝ)))) by ring]
  -- Step 3: pass to the limit `lam → ∞` using Claims 1 & 2 and dilation asymptotics
  have hlhs_lim : Tendsto (fun lam : ℝ ↦
      C * ((lam ^ (2 * n))⁻¹ * ((n : ℝ) *
        ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1) *
          (latticePointCount n ((lam • K) ∩ (r • lastBasisVec n +ᵥ (lam • K))) : ℝ)) -
        (lam ^ (2 * n))⁻¹ * ((n : ℝ) *
          ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1) *
            (latticePointCount (n - 1)
              (projCoord n '' ((lam • K) ∩ (r • lastBasisVec n +ᵥ (lam • K)))) : ℝ))))
      atTop (𝓝 (C * ((n : ℝ) * ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1) *
        volume.real (K ∩ (r • lastBasisVec n +ᵥ K))))) := by
    simpa [sub_zero] using ((tendsto_scaled_integral_latticePointCount_inter hK).sub
      (tendsto_scaled_integral_proj_latticePointCount_inter hK)).const_mul C
  have hK_cube_lim : Tendsto (fun lam : ℝ ↦
      (latticePointCount n (lam • K + embeddedOpenCube n) : ℝ) / lam ^ n)
      atTop (𝓝 (volume.real K)) :=
    tendsto_latticePointCount_smul_add_div_rpow hK.isBounded (hK.convex.addHaar_frontier volume)
      (isBounded_embeddedOpenCube n) (zero_mem_embeddedOpenCube n)
  have hP_cube_lim : Tendsto (fun lam : ℝ ↦
      (latticePointCount (n - 1) (lam • P + openSymmUnitCube (n - 1)) : ℝ) / lam ^ n)
      atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.mul (tendsto_latticePointCount_smul_add_div_rpow hP.isBounded
      (hP.convex.addHaar_frontier volume) (isBounded_openSymmUnitCube (n - 1))
      (zero_mem_openSymmUnitCube (n - 1)))
    rw [zero_mul] at h
    refine h.congr' (eventually_atTop.mpr ⟨1, fun lam hlam ↦ ?_⟩)
    dsimp only [P]
    rw [show lam ^ n = lam ^ (n - 1) * lam by
      conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ]]
    field_simp [show lam ≠ 0 by linarith]
  have hP_lim : Tendsto (fun lam : ℝ ↦
      (latticePointCount (n - 1) (lam • P) : ℝ) / lam ^ (n - 1))
      atTop (𝓝 (volume.real P)) :=
    tendsto_latticePointCount_smul_div_rpow_of_convex hP.convex hP.isBounded
  have hrhs_lim : Tendsto (fun lam : ℝ ↦
      ((latticePointCount n (lam • K + embeddedOpenCube n) : ℝ) / lam ^ n +
        (latticePointCount (n - 1) (lam • P + openSymmUnitCube (n - 1)) : ℝ) / lam ^ n) ^
          (n + 1) /
        ((latticePointCount (n - 1) (lam • P) : ℝ) / lam ^ (n - 1)) ^ n)
      atTop (𝓝 ((volume.real K) ^ (n + 1) / (volume.real P) ^ n)) := by
    have hnum := (hK_cube_lim.add hP_cube_lim).pow (n + 1)
    rw [add_zero] at hnum
    exact hnum.div (hP_lim.pow n) (pow_ne_zero n hP.volumeReal_pos.ne')
  exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hineq

/-- **Corollary `cor:DiscreteToContinuous` (L818–930)**:
independent derivation of the pre-integration Zhang inequality (`thm:ZhangPreIntegration`) from
`thm:DiscreteZhangPreIntegration` via translation invariance, dilation asymptotics, and dominated
convergence. -/
theorem zhang_pre_integration_of_discrete (hK : IsConvexBody K) :
    ((Nat.choose (2 * n) n : ℝ) / (n : ℝ) ^ n) *
      ((n : ℝ) * ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1) *
        volume.real (K ∩ (r • lastBasisVec n +ᵥ K))) ≤
      (volume.real K) ^ (n + 1) / (volume.real (projCoord n '' K)) ^ n := by
  obtain ⟨v, hmax⟩ := exists_vadd_max_fiberLength_at_zero hK
  have hc := zhang_pre_integration_of_discrete_centered (hK.vadd v) hmax
  have hinter : ∀ r : ℝ,
      volume.real ((v +ᵥ K) ∩ (r • lastBasisVec n +ᵥ (v +ᵥ K))) =
        volume.real (K ∩ (r • lastBasisVec n +ᵥ K)) := fun r ↦ by
    have hset : (v +ᵥ K) ∩ (r • lastBasisVec n +ᵥ (v +ᵥ K)) =
        v +ᵥ (K ∩ (r • lastBasisVec n +ᵥ K)) := by
      ext x; simp only [mem_inter_iff, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
      exact and_congr_right fun _ ↦ by rw [add_left_comm]
    rw [hset, measureReal_def, measure_vadd, ← measureReal_def]
  have hvolK : volume.real (v +ᵥ K) = volume.real K := by
    rw [measureReal_def, measure_vadd, ← measureReal_def]
  have hvolP : volume.real (projCoord n '' (v +ᵥ K)) = volume.real (projCoord n '' K) := by
    have hproj : projCoord n '' (v +ᵥ K) = projCoord n v +ᵥ (projCoord n '' K) := by
      ext y; simp only [mem_image, mem_vadd_set, vadd_eq_add]
      exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨projCoord n x, ⟨x, hx, rfl⟩, by rw [← map_add, hy]⟩,
        fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨v + x, ⟨x, hx, rfl⟩, by rw [map_add, hy]⟩⟩
    rw [hproj, measureReal_def, measure_vadd, ← measureReal_def]
  simpa only [hinter, hvolK, hvolP] using hc

/-- Covariogram spelling of `cor:DiscreteToContinuous`, matching `thm:ZhangPreIntegration`
verbatim. -/
theorem zhang_pre_integration_covariogram_of_discrete (hK : IsConvexBody K) :
    ((Nat.choose (2 * n) n : ℝ) / (n : ℝ) ^ n) *
      ((n : ℝ) * ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1) *
        Convex.covariogram K (r • lastBasisVec n)) ≤
      (volume.real K) ^ (n + 1) / (volume.real (projCoord n '' K)) ^ n :=
  zhang_pre_integration_of_discrete hK

end DiscreteToContinuous

/-! ### 6. Intended-Domain Non-Vacuity Witness -/

section Witnesses

/-- Intended-domain witness on the symmetric unit cube `[-1, 1]^n` (`n ≥ 1`): verifies that
`[-1, 1]^n` attains its maximum fiber length along `e_n` at `0` and jointly inhabits
`discrete_zhang_pre_integration`, `zhang_pre_integration_latticePointCount`, and
`zhang_pre_integration_of_discrete` on a genuine full-dimensional convex body. -/
theorem discreteZhang_symmUnitCube_witness (n : ℕ) [NeZero n] :
    let K := symmUnitCube n
    (∀ y, fiberLength n K y ≤ fiberLength n K 0) ∧
      ((Nat.choose (2 * n) n : ℝ) / (n : ℝ) ^ n) *
        ((n : ℝ) * ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1) *
          (hybridMeasure n).real (K ∩ (r • lastBasisVec n +ᵥ K))) ≤
        ((hybridMeasure n).real (steinerSymm n K + embeddedOpenCube n)) ^ (n + 1) /
          (latticePointCount (n - 1) (projCoord n '' K) : ℝ) ^ n ∧
      ((Nat.choose (2 * n) n : ℝ) / (n : ℝ) ^ n) *
        ((n : ℝ) * ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1) *
          volume.real (K ∩ (r • lastBasisVec n +ᵥ K))) ≤
        ((2 : ℝ) ^ n) ^ (n + 1) / (volume.real (projCoord n '' K)) ^ n := by
  intro K
  have hK := isConvexBody_symmUnitCube n
  have hmax : ∀ y, fiberLength n K y ≤ fiberLength n K 0 := fun y ↦ by
    refine measureReal_mono (fun t ht ↦ ?_) (fiberSlice_isBounded hK.isBounded 0).measure_lt_top.ne
    rw [mem_fiberSlice_iff, mem_symmUnitCube_iff] at ht ⊢
    intro i
    by_cases hi : i = lastIdx n
    · subst hi
      have h := ht (lastIdx n)
      simpa [embedHyperplane_apply_lastIdx, lastBasisVec_apply_lastIdx] using h
    · simp [lastBasisVec_apply, hi]
  refine ⟨hmax, discrete_zhang_pre_integration hK hmax, ?_⟩
  simpa only [volumeReal_symmUnitCube n] using zhang_pre_integration_of_discrete hK

end Witnesses

end Papers.arxiv_2509_14986
