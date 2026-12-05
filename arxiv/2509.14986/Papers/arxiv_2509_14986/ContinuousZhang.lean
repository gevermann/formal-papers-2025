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

public import PaperLib.Geometry.Convex.ProjectionBody
public import PaperLib.Geometry.Convex.StarBody
public import PaperLib.Geometry.IsotropicConvex.BallBody
public import PaperLib.Geometry.IsotropicConvex.Berwald.Basic
public import PaperLib.Geometry.IsotropicConvex.Covariogram
public import Papers.arxiv_2509_14986.Preliminaries

import PaperLib.Geometry.IsotropicConvex.Berwald.Inequality
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuous Proof of Zhang's Projection Inequality

Formalization of Sections 1 and 3 (`sec:NewProof`, lines 123–196, 250–256, and 469–594) of
Alonso-Gutiérrez, Lucas, and Martín Goñi, *A discrete approach to Zhang's projection inequality*
(`arXiv:2509.14986`, v1): integral identities for fiber lengths, covariograms, and Steiner
symmetrization (`lem:IdentitiesIntegral`); the Gardner–Zhang pre-integration inequality
(`thm:ZhangPreIntegration`) via positive-exponent Berwald's inequality and its Steiner form
(`thm:ZhangPreIntegration2`); extended mixed-exponent inequalities (`thm:DifferentInclusion`);
Ball-body inclusion into the polar projection body; and Zhang's projection inequality (`cor:Zhang`).

## Main declarations

- `integral_fiberLength_rpow_eq_integral_covariogram`,
  `integral_covariogram_eq_integral_steinerSymm`, `identities_integral` (`lem:IdentitiesIntegral`)
- `zhang_pre_integration` (`thm:ZhangPreIntegration`),
  `zhang_pre_integration_steiner` (`thm:ZhangPreIntegration2`, `rmk:Equivalence`)
- `radialFun_ballBody_covariogram_rpow` (`\eqref{eq:RadialFunctioNthBallBodyCovariogram}`),
  `different_inclusion_pos`, `different_inclusion_zero_radial`,
  `different_inclusion_zero_integral` (`thm:DifferentInclusion`)
- `radialFun_polarProjectionBody`, `zhang_pre_integration_unit` (`\eqref{inclusion2}`),
  `ballBody_covariogram_subset_polarProjectionBody`,
  `ballBody_finrank_covariogram_subset_polarProjectionBody` (`\eqref{inclusion}`),
  `volume_real_ballBody_covariogram` (`\eqref{eq:VolumeNthBallBodyCovariogram}`),
  `zhang_projection_inequality` (`cor:Zhang`, `\eqref{eq:Zhang}`),
  `continuousZhang_symmUnitCube_witness`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_14986

open Convex Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Pointwise Topology

/-! ### 1. Private Analytic, Binomial, and Dimension-One Helpers -/

section PrivateHelpers

private lemma realBinom_sub_one_add_one_eq {n : ℕ} [NeZero n] {r : ℝ} (hr : -1 < r) :
    Convex.realBinom (n - 1) (r + 1) = (n : ℝ) / (r + 1) * Convex.realBinom n r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel, Convex.realBinom_eq_prod_div_factorial,
    Convex.realBinom_eq_prod_div_factorial, Finset.prod_range_succ', Nat.factorial_succ,
    Nat.cast_mul, show ∏ j ∈ Finset.range m, (r + 1 + ((j + 1 : ℕ) : ℝ)) =
      ∏ j ∈ Finset.range m, ((r + 1) + 1 + (j : ℝ)) from
        Finset.prod_congr rfl fun j _ ↦ by push_cast; ring, Nat.cast_zero, add_zero]
  field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m), (by linarith : r + 1 ≠ 0)]

private lemma integrableOn_rpow_mul_covariogram {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsConvexBody K) {p : ℝ} (hp : 0 < p) {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    IntegrableOn (fun r : ℝ ↦ p * r ^ (p - 1) * Convex.covariogram K (r • u)) (Ioi 0) := by
  obtain ⟨D, hD_pos, hD⟩ := hK.differenceBody.isBounded.exists_pos_norm_le
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set M : ℝ := D / ‖u‖
  have hdom : IntegrableOn
      ((Ioc (0 : ℝ) M).indicator fun r : ℝ ↦ p * r ^ (p - 1) * volume.real K) (Ioi 0) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left Ioc_subset_Ioi_self]
    exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le (div_nonneg hD_pos.le hun.le)).mp
      (intervalIntegral.intervalIntegrable_rpow' (r := p - 1) (by linarith))).const_mul
      p).mul_const (volume.real K)
  refine hdom.mono' (((measurable_const.mul (measurable_id.pow_const _)).mul
    ((Convex.continuous_covariogram hK.nullMeasurableSet hK.volume_ne_top).measurable.comp
      (continuous_id.smul continuous_const).measurable)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hrp : 0 < r := mem_Ioi.mp hr
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hp.le (Real.rpow_nonneg hrp.le _))
    (Convex.covariogram_nonneg K _))]
  by_cases hle : r ≤ M
  · rw [indicator_of_mem (show r ∈ Ioc 0 M from ⟨hrp, hle⟩)]
    exact mul_le_mul_of_nonneg_left (Convex.covariogram_le_zero hK.volume_ne_top _)
      (mul_nonneg hp.le (Real.rpow_nonneg hrp.le _))
  · push Not at hle
    have hnot : r • u ∉ K - K := fun hmem ↦ by
      have h1 := hD (r • u) hmem; rw [norm_smul, Real.norm_of_nonneg hrp.le] at h1
      linarith [(div_lt_iff₀ hun).mp hle]
    rw [indicator_of_notMem (show r ∉ Ioc 0 M from fun h ↦ not_lt_of_ge h.2 hle),
      Convex.covariogram_eq_zero_of_notMem_sub hnot, mul_zero]

private lemma rpow_mul_one_div_cancel {x p : ℝ} (hx : 0 ≤ x) (hp : p ≠ 0) :
    (x ^ p) ^ (1 / p) = x := by rw [← Real.rpow_mul hx, mul_one_div_cancel hp, Real.rpow_one]

private lemma integral_Ioi_mul_max_sub {p L : ℝ} (hp : 0 < p) (hL : 0 ≤ L) :
    ∫ r in Ioi (0 : ℝ), p * r ^ (p - 1) * max (L - r) 0 = (p + 1)⁻¹ * L ^ (p + 1) := by
  rcases hL.eq_or_lt with rfl | hL_pos
  · rw [Real.zero_rpow (by linarith), mul_zero]
    exact setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ by
      rw [max_eq_right (by linarith [mem_Ioi.mp hr]), mul_zero]
  · have hcut : ∫ r in Ioi (0 : ℝ), p * r ^ (p - 1) * max (L - r) 0 =
        ∫ r in Ioc (0 : ℝ) L, p * r ^ (p - 1) * (L - r) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
      by_cases hr0 : 0 < r
      · by_cases hrL : r ≤ L
        · simp [mem_Ioi.mpr hr0, show r ∈ Ioc 0 L from ⟨hr0, hrL⟩, max_eq_left (sub_nonneg.mpr hrL)]
        · push Not at hrL
          simp [mem_Ioi.mpr hr0, show r ∉ Ioc 0 L from fun h ↦ not_lt_of_ge h.2 hrL,
            max_eq_right (sub_nonpos.mpr hrL.le)]
      · simp [show r ∉ Ioi (0 : ℝ) from hr0, show r ∉ Ioc 0 L from fun h ↦ hr0 h.1]
    have hcongr : ∫ r in (0 : ℝ)..L, p * r ^ (p - 1) * (L - r) =
        ∫ r in (0 : ℝ)..L, ((p * L) * r ^ (p - 1) - p * r ^ p) :=
      intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr ↦ by
        have hr' : r ∈ Ioc (0 : ℝ) L := by rwa [uIoc_of_le hL_pos.le] at hr
        have hrp : r ^ (p - 1) * r = r ^ p := by
          rw [← Real.rpow_add_one hr'.1.ne' (p - 1), sub_add_cancel]
        calc p * r ^ (p - 1) * (L - r) = p * L * r ^ (p - 1) - p * (r ^ (p - 1) * r) := by ring
          _ = (p * L) * r ^ (p - 1) - p * r ^ p := by rw [hrp])
    rw [hcut, ← intervalIntegral.integral_of_le hL_pos.le, hcongr,
      intervalIntegral.integral_sub
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _)
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith)), sub_add_cancel,
      Real.zero_rpow hp.ne', Real.zero_rpow (by linarith), sub_zero, sub_zero]
    have hLp : L * L ^ p = L ^ (p + 1) := by rw [mul_comm, ← Real.rpow_add_one hL_pos.ne' p]
    field_simp [hp.ne', (by linarith : p + 1 ≠ 0)]; rw [hLp]; ring

private lemma two_rpow_mul_integral_Icc_abs_rpow {p L : ℝ} (hp : 0 < p) (hL : 0 ≤ L) :
    (2 : ℝ) ^ p * ∫ t in Icc (-(L / 2)) (L / 2), |t| ^ p = (p + 1)⁻¹ * L ^ (p + 1) := by
  have hcont : Continuous fun t : ℝ ↦ |t| ^ p := continuous_abs.rpow_const fun _ ↦ Or.inr hp.le
  have hneg : ∫ t in (-(L / 2))..(0 : ℝ), |t| ^ p = ∫ t in (0 : ℝ)..(L / 2), |t| ^ p := by
    simpa only [abs_neg, neg_zero] using
      (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := L / 2)
        (f := fun t : ℝ ↦ |t| ^ p)).symm
  have hpos : ∫ t in (0 : ℝ)..(L / 2), |t| ^ p = (L / 2) ^ (p + 1) / (p + 1) := by
    rw [intervalIntegral.integral_congr (g := fun t : ℝ ↦ t ^ p) fun t ht ↦ by
        rw [uIcc_of_le (div_nonneg hL zero_le_two)] at ht; rw [abs_of_nonneg ht.1],
      integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero]
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -(L / 2) ≤ L / 2),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
    hneg, hpos, Real.div_rpow hL zero_le_two, Real.rpow_add_one two_ne_zero p]
  field_simp [(by linarith : p + 1 ≠ 0), (Real.rpow_pos_of_pos two_pos p).ne']; ring

private lemma volumeReal_projCoord_one {K : Set (EuclideanSpace ℝ (Fin 1))}
    (hK : Convex.IsConvexBody K) : volume.real (projCoord 1 '' K) = 1 := by
  have huniv : projCoord 1 '' K = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ let ⟨x, hx⟩ := hK.nonempty; ⟨x, hx, by ext i; exact Fin.elim0 i⟩
  rw [huniv, measureReal_def]
  change (volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0)))).toReal = 1
  rw [← Set.preimage_univ (f := WithLp.ofLp),
    (PiLp.volume_preserving_ofLp (Fin 0)).measure_preimage MeasurableSet.univ.nullMeasurableSet,
    show (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ : Fin 0 ↦ Set.univ) by ext; simp,
    volume_pi_pi]; simp

private lemma integral_fiberLength_rpow_one {K : Set (EuclideanSpace ℝ (Fin 1))}
    (hK : Convex.IsConvexBody K) {r : ℝ} :
    ∫ y in projCoord 1 '' K, (fiberLength 1 K y) ^ r = (volume.real K) ^ r := by
  have hconst : ∀ f : EuclideanSpace ℝ (Fin (1 - 1)) → ℝ,
      ∫ y in projCoord 1 '' K, f y = f 0 := fun f ↦ by
    rw [setIntegral_congr_fun (isConvexBody_projCoord hK).measurableSet
        (fun _ _ ↦ congrArg f (by ext i; exact Fin.elim0 i)),
      setIntegral_const, smul_eq_mul, volumeReal_projCoord_one hK, one_mul]
  have hf0 : fiberLength 1 K 0 = volume.real K := by
    rw [← hconst (fiberLength 1 K), integral_fiberLength_eq_volumeReal hK.isCompact]
  rw [hconst (fun y ↦ (fiberLength 1 K y) ^ r), hf0]

private lemma berwald_fiberLength {n : ℕ} [NeZero n] {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsConvexBody K) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (Convex.realBinom (n - 1) b * (volume.real (projCoord n '' K))⁻¹ *
        ∫ y in projCoord n '' K, (fiberLength n K y) ^ b) ^ b⁻¹ ≤
      (Convex.realBinom (n - 1) a * (volume.real (projCoord n '' K))⁻¹ *
        ∫ y in projCoord n '' K, (fiberLength n K y) ^ a) ^ a⁻¹ := by
  by_cases hn1 : n = 1
  · subst hn1; have hb : 0 < b := lt_of_lt_of_le ha hab
    rw [show Convex.realBinom (1 - 1) b = 1 from Convex.realBinom_zero b,
      show Convex.realBinom (1 - 1) a = 1 from Convex.realBinom_zero a,
      volumeReal_projCoord_one hK, inv_one, one_mul, one_mul, one_mul,
      integral_fiberLength_rpow_one hK, integral_fiberLength_rpow_one hK,
      ← Real.rpow_mul hK.volumeReal_pos.le, mul_inv_cancel₀ hb.ne', Real.rpow_one,
      ← Real.rpow_mul hK.volumeReal_pos.le, mul_inv_cancel₀ ha.ne', Real.rpow_one]
  · have hpos : 0 < n - 1 := by have := NeZero.pos n; omega
    have : Nontrivial (EuclideanSpace ℝ (Fin (n - 1))) :=
      ⟨⟨EuclideanSpace.single ⟨0, hpos⟩ (1 : ℝ), 0, fun h ↦ by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (n - 1)) ↦ v ⟨0, hpos⟩) h; simp at h0⟩⟩
    have hPK := isConvexBody_projCoord hK
    simpa only [finrank_euclideanSpace_fin] using Convex.berwald_integral_rpow_le hPK.convex
      hPK.isCompact hPK.volumeReal_pos (measurable_fiberLength hK.measurableSet).aemeasurable
      (fun y _ ↦ fiberLength_nonneg K y) (concaveOn_fiberLength hK.convex hK.isBounded) ha hab

end PrivateHelpers

/-! ### 2. Integral Identities (`lem:IdentitiesIntegral`) -/

section IdentitiesIntegral

variable {n : ℕ} [NeZero n] {K : Set (EuclideanSpace ℝ (Fin n))}

/-- First equality of Lemma `lem:IdentitiesIntegral` (Section 3, L478): for any convex body
`K ⊆ ℝ^n` and `p > 0`, `(p + 1)⁻¹ * ∫_{P_{e_n^\perp}(K)} fiberLength n K y ^ (p + 1) dy`
equals `p * ∫_0^\infty r^(p - 1) g_K(r e_n) dr`. -/
theorem integral_fiberLength_rpow_eq_integral_covariogram (hK : Convex.IsConvexBody K)
    {p : ℝ} (hp : 0 < p) :
    (p + 1)⁻¹ * ∫ y in projCoord n '' K, (fiberLength n K y) ^ (p + 1) =
      p * ∫ r in Ioi (0 : ℝ), r ^ (p - 1) * Convex.covariogram K (r • lastBasisVec n) := by
  set P := projCoord n '' K
  have hP_cpt : IsCompact P := hK.isCompact.image (projCoord n).continuous
  have hP_meas : MeasurableSet P := hP_cpt.isClosed.measurableSet
  obtain ⟨R, hR_pos, hR⟩ := hK.isBounded.exists_pos_norm_lt
  have hfib_le : ∀ y, fiberLength n K y ≤ 2 * R := fun y ↦
    (measureReal_mono (fun t ht ↦ abs_le.mp <| by
        simpa [Real.norm_eq_abs] using
          (PiLp.norm_apply_le (embedHyperplane n y + t • lastBasisVec n) (lastIdx n)).trans
            (hR _ ht).le) isCompact_Icc.measure_lt_top.ne).trans_eq <| by
      rw [measureReal_def, Real.volume_Icc, show R - -R = 2 * R by ring,
        ENNReal.toReal_ofReal (by positivity)]
  have hcov_eq : ∀ r ∈ Ioi (0 : ℝ),
      Convex.covariogram K (r • lastBasisVec n) = ∫ y in P, max (fiberLength n K y - r) 0 :=
    fun r hr ↦ by
      have hKcpt' := hK.isCompact.inter (hK.isCompact.vadd (r • lastBasisVec n))
      rw [Convex.covariogram_def, ← integral_fiberLength_eq_volumeReal_univ hKcpt'.measurableSet
          hKcpt'.isBounded,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := P) fun y hy ↦ by
          rw [fiberLength_inter_vadd_lastBasisVec hK.convex hK.isBounded (mem_Ioi.mp hr).le,
            fiberLength_eq_zero_of_notMem_projCoord hy, zero_sub,
            max_eq_right (neg_nonpos.mpr (mem_Ioi.mp hr).le)]]
      exact setIntegral_congr_fun hP_meas fun y _ ↦
        fiberLength_inter_vadd_lastBasisVec hK.convex hK.isBounded (mem_Ioi.mp hr).le y
  let F : ℝ → EuclideanSpace ℝ (Fin (n - 1)) → ℝ :=
    fun r y ↦ p * r ^ (p - 1) * max (fiberLength n K y - r) 0
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict P)) := by
    have hmeas : Measurable (Function.uncurry F) :=
      (measurable_const.mul (measurable_fst.pow_const (p - 1))).mul
        (((measurable_fiberLength hK.measurableSet).comp measurable_snd).sub measurable_fst
          |>.max measurable_const)
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hmeas.eNorm.aemeasurable]
    have hbd : ∀ r ∈ Ioi (0 : ℝ), ∫⁻ y in P, ‖F r y‖ₑ ≤ volume P *
        (Ioc (0 : ℝ) (2 * R)).indicator
          (fun r ↦ ENNReal.ofReal (p * r ^ (p - 1) * (2 * R))) r := fun r hr ↦ by
      have hrp : 0 < r := mem_Ioi.mp hr
      by_cases hle : r ≤ 2 * R
      · rw [indicator_of_mem (show r ∈ Ioc 0 (2 * R) from ⟨hrp, hle⟩), mul_comm]
        exact (setLIntegral_mono' hP_meas fun y _ ↦ by
          rw [Real.eNorm_eq_ofReal (mul_nonneg (mul_nonneg hp.le (Real.rpow_nonneg hrp.le _))
            (le_max_right _ _))]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (max_le (by linarith [hfib_le y]) (by positivity))
            (mul_nonneg hp.le (Real.rpow_nonneg hrp.le _)))).trans_eq (setLIntegral_const _ _)
      · push Not at hle
        rw [indicator_of_notMem (show r ∉ Ioc 0 (2 * R) from fun h ↦ not_lt_of_ge h.2 hle),
          mul_zero]
        exact (setLIntegral_mono' hP_meas fun y _ ↦ by
            dsimp only [F]
            rw [max_eq_right (by linarith [hfib_le y]), mul_zero, eNorm_zero]).trans_eq
          lintegral_zero
    refine (setLIntegral_mono' measurableSet_Ioi hbd).trans_lt ?_
    rw [lintegral_const_mul' _ _ hP_cpt.measure_lt_top.ne,
      setLIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_left Ioc_subset_Ioi_self]
    have hint : IntegrableOn (fun r : ℝ ↦ p * r ^ (p - 1) * (2 * R)) (Ioc 0 (2 * R)) :=
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp
        (intervalIntegral.intervalIntegrable_rpow' (r := p - 1) (by linarith))).const_mul
        p).mul_const (2 * R)
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ by have := hr.1; positivity)]
    exact ENNReal.mul_lt_top hP_cpt.measure_lt_top ENNReal.ofReal_lt_top
  symm
  calc p * ∫ r in Ioi (0 : ℝ), r ^ (p - 1) * Convex.covariogram K (r • lastBasisVec n)
      = ∫ r in Ioi (0 : ℝ), p * r ^ (p - 1) * Convex.covariogram K (r • lastBasisVec n) := by
          rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by ring
    _ = ∫ r in Ioi (0 : ℝ), ∫ y in P, F r y :=
          setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
            rw [hcov_eq r hr, ← integral_const_mul]
    _ = ∫ y in P, ∫ r in Ioi (0 : ℝ), F r y := integral_integral_swap hF_int
    _ = ∫ y in P, (p + 1)⁻¹ * (fiberLength n K y) ^ (p + 1) :=
          setIntegral_congr_fun hP_meas fun y _ ↦
            integral_Ioi_mul_max_sub hp (fiberLength_nonneg K y)
    _ = (p + 1)⁻¹ * ∫ y in P, (fiberLength n K y) ^ (p + 1) := integral_const_mul _ _

/-- Second equality of Lemma `lem:IdentitiesIntegral` (Section 3, L479): for any convex body
`K ⊆ ℝ^n` and `p > 0`,
`p * ∫_0^\infty r^(p - 1) g_K(r e_n) dr = 2^p * ∫_{S_{e_n}(K)} |⟪x, e_n⟫|^p dx`. -/
theorem integral_covariogram_eq_integral_steinerSymm (hK : Convex.IsConvexBody K)
    {p : ℝ} (hp : 0 < p) :
    p * ∫ r in Ioi (0 : ℝ), r ^ (p - 1) * Convex.covariogram K (r • lastBasisVec n) =
      (2 : ℝ) ^ p * ∫ x in steinerSymm n K, |⟪x, lastBasisVec n⟫_ℝ| ^ p := by
  rw [← integral_fiberLength_rpow_eq_integral_covariogram hK hp]
  set P := projCoord n '' K
  have hP_meas : MeasurableSet P := (isConvexBody_projCoord hK).measurableSet
  have hpre_cpt : IsCompact ((coordSplitEquiv n).symm ⁻¹' steinerSymm n K) :=
    (coordSplitEquiv n).symm.toHomeomorph.isClosedEmbedding.isCompact_preimage
      (isCompact_steinerSymm hK.isCompact hK.convex)
  have hpre_meas : MeasurableSet ((coordSplitEquiv n).symm ⁻¹' steinerSymm n K) :=
    hpre_cpt.isClosed.measurableSet
  have hF_int : Integrable
      (((coordSplitEquiv n).symm ⁻¹' steinerSymm n K).indicator fun q ↦ |q.2| ^ p)
      (volume.prod volume) :=
    (((continuous_abs.comp continuous_snd).rpow_const fun _ ↦
      Or.inr hp.le).continuousOn.integrableOn_compact hpre_cpt).integrable_indicator hpre_meas
  have hchg : ∫ x in steinerSymm n K, |⟪x, lastBasisVec n⟫_ℝ| ^ p =
      ∫ q in (coordSplitEquiv n).symm ⁻¹' steinerSymm n K, |q.2| ^ p ∂(volume.prod volume) := by
    rw [← (measurePreserving_coordSplitEquiv_symm n).setIntegral_preimage_emb
      (coordSplitEquiv n).symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun x ↦ |⟪x, lastBasisVec n⟫_ℝ| ^ p) (steinerSymm n K)]
    exact setIntegral_congr_fun hpre_meas fun ⟨_, _⟩ _ ↦ by simp [coordSplitEquiv_symm_apply]
  have hslice : ∀ y,
      (∫ t, ((coordSplitEquiv n).symm ⁻¹' steinerSymm n K).indicator
          (fun q : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦ |q.2| ^ p) (y, t)) =
        P.indicator (fun y ↦ ∫ t in Icc (-(fiberLength n K y / 2)) (fiberLength n K y / 2),
          |t| ^ p) y := fun y ↦ by
    by_cases hy : y ∈ P
    · rw [indicator_of_mem hy, ← integral_indicator measurableSet_Icc]
      congr 1; ext t
      have hiff : (y, t) ∈ (coordSplitEquiv n).symm ⁻¹' steinerSymm n K ↔
          t ∈ Icc (-(fiberLength n K y / 2)) (fiberLength n K y / 2) := by
        rw [mem_preimage, mem_steinerSymm_iff_of_isCompact_convex hK.isCompact hK.convex,
          Set.mem_Icc, ← abs_le]
        simp only [coordSplitEquiv_symm_apply, map_add, projCoord_embedHyperplane, map_smul,
          projCoord_lastBasisVec, smul_zero, add_zero, PiLp.add_apply, PiLp.smul_apply,
          embedHyperplane_apply_lastIdx, lastBasisVec_apply_lastIdx, smul_eq_mul, mul_one,
          zero_add, show y ∈ projCoord n '' K from hy, true_and]
      by_cases ht : t ∈ Icc (-(fiberLength n K y / 2)) (fiberLength n K y / 2)
      · rw [indicator_of_mem (hiff.mpr ht), indicator_of_mem ht]
      · rw [indicator_of_notMem (mt hiff.mp ht), indicator_of_notMem ht]
    · rw [indicator_of_notMem hy]
      refine integral_eq_zero_of_ae (ae_of_all _ fun t ↦ indicator_of_notMem (fun h ↦ ?_) _)
      rw [mem_preimage, mem_steinerSymm_iff_of_isCompact_convex hK.isCompact hK.convex] at h
      exact hy (show y ∈ projCoord n '' K by simpa [coordSplitEquiv_symm_apply] using h.1)
  rw [hchg, ← integral_indicator hpre_meas, integral_prod _ hF_int]
  simp_rw [hslice]
  rw [integral_indicator hP_meas, ← integral_const_mul, ← integral_const_mul]
  exact setIntegral_congr_fun hP_meas fun y _ ↦
    (two_rpow_mul_integral_Icc_abs_rpow hp (fiberLength_nonneg K y)).symm

/-- **Lemma `lem:IdentitiesIntegral`** (Section 3, L475–500): for any convex body `K ⊆ ℝ^n` and
`p > 0`, the fiber-length `(p + 1)`-moment on `P_{e_n^\perp}(K)`, the radial `p`-moment of the
covariogram along `e_n`, and `2^p` times the `p`-th moment of `|⟪x, e_n⟫|` on the Steiner
symmetrization `S_{e_n}(K)` all coincide. -/
theorem identities_integral (hK : Convex.IsConvexBody K) {p : ℝ} (hp : 0 < p) :
    (p + 1)⁻¹ * ∫ y in projCoord n '' K, (fiberLength n K y) ^ (p + 1) =
        p * ∫ r in Ioi (0 : ℝ), r ^ (p - 1) * Convex.covariogram K (r • lastBasisVec n) ∧
      p * ∫ r in Ioi (0 : ℝ), r ^ (p - 1) * Convex.covariogram K (r • lastBasisVec n) =
        (2 : ℝ) ^ p * ∫ x in steinerSymm n K, |⟪x, lastBasisVec n⟫_ℝ| ^ p :=
  ⟨integral_fiberLength_rpow_eq_integral_covariogram hK hp,
   integral_covariogram_eq_integral_steinerSymm hK hp⟩

end IdentitiesIntegral

/-! ### 3. Pre-Integration Inequalities (`thm:ZhangPreIntegration`, `thm:ZhangPreIntegration2`) -/

section PreIntegration

variable {n : ℕ} [NeZero n] {K : Set (EuclideanSpace ℝ (Fin n))}

/-- **Theorem `thm:ZhangPreIntegration`** (Section 1, L189–194; Section 3, L509–526): for any
convex body `K ⊆ ℝ^n`, `((2n).choose n / n^n) * n * ∫_0^\infty r^(n - 1) g_K(r e_n) dr` is at
most `|K|^(n + 1) / |P_{e_n^\perp}(K)|^n`. -/
theorem zhang_pre_integration (hK : Convex.IsConvexBody K) :
    ((Nat.choose (2 * n) n : ℝ) / (n : ℝ) ^ n) *
        ((n : ℝ) *
          ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1) * Convex.covariogram K (r • lastBasisVec n)) ≤
      (volume.real K) ^ (n + 1) / (volume.real (projCoord n '' K)) ^ n := by
  have hn1 : 1 ≤ n := NeZero.one_le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hP_pos : 0 < volume.real (projCoord n '' K) := (isConvexBody_projCoord hK).volumeReal_pos
  have hber := berwald_fiberLength hK zero_lt_one (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1)
  rw [Convex.realBinom_sub_one_add_one hn1, Convex.realBinom_one, Nat.cast_sub hn1, Nat.cast_one,
    sub_add_cancel, inv_one, Real.rpow_one,
    show ∫ y in projCoord n '' K, (fiberLength n K y) ^ (1 : ℝ) = volume.real K by
      simpa only [Real.rpow_one] using integral_fiberLength_eq_volumeReal hK.isCompact] at hber
  have hnn : 0 ≤ (Nat.choose (2 * n) (n - 1) : ℝ) * (volume.real (projCoord n '' K))⁻¹ *
      ∫ y in projCoord n '' K, (fiberLength n K y) ^ ((n : ℝ) + 1) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr hP_pos.le))
      (setIntegral_nonneg (isConvexBody_projCoord hK).measurableSet
        fun y _ ↦ Real.rpow_nonneg (fiberLength_nonneg K y) _)
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hnn _) hber (n + 1)
  rw [← Real.rpow_natCast _ (n + 1), ← Real.rpow_mul hnn,
    show ((n : ℝ) + 1)⁻¹ * ((n + 1 : ℕ) : ℝ) = 1 by
      push_cast; exact inv_mul_cancel₀ (by positivity), Real.rpow_one] at hpow
  have hchoose : (Nat.choose (2 * n) (n - 1) : ℝ) =
      (n : ℝ) * ((n : ℝ) + 1)⁻¹ * (Nat.choose (2 * n) n : ℝ) := by
    calc (Nat.choose (2 * n) (n - 1) : ℝ)
        = (n : ℝ) * ((n : ℝ)⁻¹ * (Nat.choose (2 * n) (n - 1) : ℝ)) := by field_simp [hn_pos.ne']
      _ = _ := by rw [Convex.inv_mul_choose_two_mul_sub_one hn1]; ring
  have hmul := mul_le_mul_of_nonneg_left hpow
    (mul_nonneg (inv_nonneg.mpr (pow_nonneg hn_pos.le (n + 1))) hP_pos.le)
  rw [← (identities_integral hK hn_pos).1]
  refine le_trans (le_of_eq ?_) (hmul.trans_eq ?_)
  · rw [hchoose, pow_succ]
    field_simp [hn_pos.ne', hP_pos.ne', (by positivity : (n : ℝ) + 1 ≠ 0)]
  · rw [mul_pow, mul_pow, inv_pow, pow_succ (volume.real (projCoord n '' K))]
    field_simp [hn_pos.ne', hP_pos.ne']

/-- **Theorem `thm:ZhangPreIntegration2`** (Section 1, L251–256; Remark `rmk:Equivalence`,
L502–504): Steiner-symmetrization form of `zhang_pre_integration`, bounding
`((2n).choose n / n^n) * 2^n * ∫_{S_{e_n}(K)} |⟪x, e_n⟫|^n dx` by
`|K|^(n + 1) / |P_{e_n^\perp}(K)|^n`. -/
theorem zhang_pre_integration_steiner (hK : Convex.IsConvexBody K) :
    ((Nat.choose (2 * n) n : ℝ) / (n : ℝ) ^ n) * (2 : ℝ) ^ n *
        ∫ x in steinerSymm n K, |⟪x, lastBasisVec n⟫_ℝ| ^ n ≤
      (volume.real K) ^ (n + 1) / (volume.real (projCoord n '' K)) ^ n := by
  have hident := integral_covariogram_eq_integral_steinerSymm hK (Nat.cast_pos.mpr (NeZero.pos n))
  simp only [Real.rpow_natCast] at hident
  rw [mul_assoc, ← hident]
  exact zhang_pre_integration hK

end PreIntegration

/-! ### 4. Radial Functions and Extended Mixed-Exponent Inequalities (`thm:DifferentInclusion`) -/

section DifferentInclusion

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}

/-- Ray radial-function formula (`\eqref{eq:RadialFunctioNthBallBodyCovariogram}`, general `q > 0`):
for any convex body `K ⊆ ℝ^n`, `q > 0`, and `u ≠ 0`,
`ρ_{K_q(g_K)}(u)^q = (q * ∫_0^\infty r^(q - 1) g_K(r u) dr) / |K|`. -/
theorem radialFun_ballBody_covariogram_rpow (hK : Convex.IsConvexBody K)
    {q : ℝ} (hq : 0 < q) {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    Convex.radialFun (Convex.ballBody q (Convex.covariogram K)) u ^ q =
      (q * ∫ r in Ioi (0 : ℝ), r ^ (q - 1) * Convex.covariogram K (r • u)) / volume.real K := by
  have h := Convex.radialFun_ballBody_rpow hq
    (by rw [Convex.covariogram_zero]; exact hK.volumeReal_pos)
    (fun _ _ ↦ Convex.covariogram_nonneg K _) (integrableOn_rpow_mul_covariogram hK hq hu)
  rw [Convex.covariogram_zero] at h
  rw [h, ← integral_const_mul]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by ring

variable [NeZero n]

private lemma berwald_fiberLength_lhs_eq (hK : Convex.IsConvexBody K) {r : ℝ} (hr : 0 < r) :
    (Convex.realBinom (n - 1) (r + 1) * (volume.real (projCoord n '' K))⁻¹ *
        ∫ y in projCoord n '' K, (fiberLength n K y) ^ (r + 1)) ^ (r + 1)⁻¹ =
      ((Convex.realBinom n r) ^ (1 / (r + 1)) * ((n : ℝ) * volume.real K) ^ (1 / (r + 1)) /
          (volume.real (projCoord n '' K)) ^ (1 / (r + 1))) *
        (Convex.radialFun (Convex.ballBody r (Convex.covariogram K)) (lastBasisVec n)) ^
          (r / (r + 1)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hP_pos : 0 < volume.real (projCoord n '' K) := (isConvexBody_projCoord hK).volumeReal_pos
  have hK_pos : 0 < volume.real K := hK.volumeReal_pos
  have hbin_pos : 0 < Convex.realBinom n r := Convex.realBinom_pos n (by linarith)
  have hrad_nn : 0 ≤ Convex.radialFun (Convex.ballBody r (Convex.covariogram K))
      (lastBasisVec n) := Convex.radialFun_nonneg _ _
  have hcov : (r + 1)⁻¹ * ∫ y in projCoord n '' K, (fiberLength n K y) ^ (r + 1) =
      volume.real K *
        (Convex.radialFun (Convex.ballBody r (Convex.covariogram K)) (lastBasisVec n)) ^ r := by
    rw [integral_fiberLength_rpow_eq_integral_covariogram hK hr,
      radialFun_ballBody_covariogram_rpow hK hr (lastBasisVec_ne_zero n),
      mul_div_cancel₀ _ hK_pos.ne']
  have hinner : Convex.realBinom (n - 1) (r + 1) * (volume.real (projCoord n '' K))⁻¹ *
      ∫ y in projCoord n '' K, (fiberLength n K y) ^ (r + 1) =
      (Convex.realBinom n r * ((n : ℝ) * volume.real K) / volume.real (projCoord n '' K)) *
        (Convex.radialFun (Convex.ballBody r (Convex.covariogram K)) (lastBasisVec n)) ^ r := by
    rw [realBinom_sub_one_add_one_eq (by linarith : -1 < r)]
    calc (n : ℝ) / (r + 1) * Convex.realBinom n r * (volume.real (projCoord n '' K))⁻¹ *
          ∫ y in projCoord n '' K, (fiberLength n K y) ^ (r + 1)
        = (Convex.realBinom n r * (n : ℝ) / volume.real (projCoord n '' K)) *
            ((r + 1)⁻¹ * ∫ y in projCoord n '' K, (fiberLength n K y) ^ (r + 1)) := by ring
      _ = _ := by rw [hcov]; ring
  rw [hinner, ← one_div, Real.mul_rpow (by positivity) (Real.rpow_nonneg hrad_nn r),
    Real.div_rpow (by positivity) hP_pos.le, Real.mul_rpow hbin_pos.le (by positivity),
    ← Real.rpow_mul hrad_nn, mul_one_div]

/-- **Theorem `thm:DifferentInclusion` (positive exponents)** (Section 3, L535–540): for any convex
body `K ⊆ ℝ^n` and `0 < p < q`,
`((n + q).choose n * n * |K| / |P_{e_n^\perp}(K)|)^(1/(q + 1)) * ρ_{K_q(g_K)}(e_n)^(q/(q + 1)) ≤`
`((n + p).choose n * n * |K| / |P_{e_n^\perp}(K)|)^(1/(p + 1)) * ρ_{K_p(g_K)}(e_n)^(p/(p + 1))`. -/
theorem different_inclusion_pos (hK : Convex.IsConvexBody K) {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    ((Convex.realBinom n q) ^ (1 / (q + 1)) * ((n : ℝ) * volume.real K) ^ (1 / (q + 1)) /
        (volume.real (projCoord n '' K)) ^ (1 / (q + 1))) *
      (Convex.radialFun (Convex.ballBody q (Convex.covariogram K)) (lastBasisVec n)) ^
        (q / (q + 1)) ≤
    ((Convex.realBinom n p) ^ (1 / (p + 1)) * ((n : ℝ) * volume.real K) ^ (1 / (p + 1)) /
        (volume.real (projCoord n '' K)) ^ (1 / (p + 1))) *
      (Convex.radialFun (Convex.ballBody p (Convex.covariogram K)) (lastBasisVec n)) ^
        (p / (p + 1)) := by
  rw [← berwald_fiberLength_lhs_eq hK (hp.trans hpq), ← berwald_fiberLength_lhs_eq hK hp]
  exact berwald_fiberLength hK (by linarith) (by linarith)

/-- **Theorem `thm:DifferentInclusion` (`p = 0` radial form)** (Section 3, L541–545): for any
convex body `K ⊆ ℝ^n` and `q > 0`,
`((n + q).choose n * n * |K| / |P_{e_n^\perp}(K)|)^(1/(q + 1)) * ρ_{K_q(g_K)}(e_n)^(q/(q + 1)) ≤`
`n * |K| / |P_{e_n^\perp}(K)|`. -/
theorem different_inclusion_zero_radial (hK : Convex.IsConvexBody K) {q : ℝ} (hq : 0 < q) :
    ((Convex.realBinom n q) ^ (1 / (q + 1)) * ((n : ℝ) * volume.real K) ^ (1 / (q + 1)) /
        (volume.real (projCoord n '' K)) ^ (1 / (q + 1))) *
      (Convex.radialFun (Convex.ballBody q (Convex.covariogram K)) (lastBasisVec n)) ^
        (q / (q + 1)) ≤
    (n : ℝ) * volume.real K / volume.real (projCoord n '' K) := by
  have hber := berwald_fiberLength hK zero_lt_one (by linarith : (1 : ℝ) ≤ q + 1)
  rw [berwald_fiberLength_lhs_eq hK hq, Convex.realBinom_one, Nat.cast_sub NeZero.one_le,
    Nat.cast_one, sub_add_cancel, inv_one, Real.rpow_one,
    show ∫ y in projCoord n '' K, (fiberLength n K y) ^ (1 : ℝ) = volume.real K by
      simpa only [Real.rpow_one] using integral_fiberLength_eq_volumeReal hK.isCompact] at hber
  simpa only [div_eq_mul_inv, mul_right_comm] using hber

/-- **Theorem `thm:DifferentInclusion` (`p = 0` integral form)** (Section 3, L546–550): for any
convex body `K ⊆ ℝ^n` and `q > 0`,
`(realBinom n q / n^q) * (q * ∫_0^\infty r^(q - 1) g_K(r e_n) dr) ≤`
`|K|^(q + 1) / |P_{e_n^\perp}(K)|^q`. -/
theorem different_inclusion_zero_integral (hK : Convex.IsConvexBody K) {q : ℝ} (hq : 0 < q) :
    (Convex.realBinom n q / (n : ℝ) ^ q) *
        (q * ∫ r in Ioi (0 : ℝ), r ^ (q - 1) * Convex.covariogram K (r • lastBasisVec n)) ≤
      (volume.real K) ^ (q + 1) / (volume.real (projCoord n '' K)) ^ q := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hP_pos : 0 < volume.real (projCoord n '' K) := (isConvexBody_projCoord hK).volumeReal_pos
  have hK_pos : 0 < volume.real K := hK.volumeReal_pos
  have hber := berwald_fiberLength hK zero_lt_one (by linarith : (1 : ℝ) ≤ q + 1)
  rw [Convex.realBinom_one, Nat.cast_sub NeZero.one_le, Nat.cast_one, sub_add_cancel, inv_one,
    Real.rpow_one, show ∫ y in projCoord n '' K, (fiberLength n K y) ^ (1 : ℝ) = volume.real K by
      simpa only [Real.rpow_one] using integral_fiberLength_eq_volumeReal hK.isCompact] at hber
  have hnn : 0 ≤ Convex.realBinom (n - 1) (q + 1) * (volume.real (projCoord n '' K))⁻¹ *
      ∫ y in projCoord n '' K, (fiberLength n K y) ^ (q + 1) :=
    mul_nonneg (mul_nonneg (Convex.realBinom_nonneg _ (by linarith)) (inv_nonneg.mpr hP_pos.le))
      (setIntegral_nonneg (isConvexBody_projCoord hK).measurableSet
        fun y _ ↦ Real.rpow_nonneg (fiberLength_nonneg K y) _)
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hber (by linarith : 0 ≤ q + 1)
  rw [← Real.rpow_mul hnn, inv_mul_cancel₀ (by linarith : q + 1 ≠ 0), Real.rpow_one,
    realBinom_sub_one_add_one_eq (by linarith : -1 < q)] at hpow
  have hmul := mul_le_mul_of_nonneg_left hpow
    (div_nonneg hP_pos.le (mul_nonneg (Real.rpow_nonneg hn_pos.le q) hn_pos.le))
  rw [← integral_fiberLength_rpow_eq_integral_covariogram hK hq]
  refine le_trans (le_of_eq ?_) (hmul.trans_eq ?_)
  · field_simp [hn_pos.ne', hP_pos.ne', (by linarith : q + 1 ≠ 0),
      (Real.rpow_pos_of_pos hn_pos q).ne']
  · rw [show (n : ℝ) * (volume.real (projCoord n '' K))⁻¹ * volume.real K =
        ((n : ℝ) * volume.real K) / volume.real (projCoord n '' K) by ring,
      Real.div_rpow (by positivity) hP_pos.le, Real.mul_rpow hn_pos.le hK_pos.le,
      Real.rpow_add_one hn_pos.ne' q, Real.rpow_add_one hP_pos.ne' q]
    field_simp [hn_pos.ne', hP_pos.ne', (Real.rpow_pos_of_pos hn_pos q).ne',
      (Real.rpow_pos_of_pos hP_pos q).ne']

end DifferentInclusion

/-! ### 5. Orthogonal Rotation, Polar Projection Inclusion, and Zhang's Inequality (`cor:Zhang`) -/

section ZhangProjectionInequality

section OrthogonalInvariance

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}

private lemma mem_polarProjectionBody_isConvexBody (hK : Convex.IsConvexBody K)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ (hK.toConvexBody.polarProjectionBody hK.nonempty_interior :
        Set (EuclideanSpace ℝ (Fin n))) ↔
      hK.toConvexBody.projArea x ≤ 1 :=
  Set.ext_iff.mp (ConvexBody.coe_polarProjectionBody hK.toConvexBody hK.nonempty_interior) x

private lemma volumeReal_image_linearIsometryEquiv
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) : volume.real (U '' A) = volume.real A := by
  have himg : U '' A = U.symm.toMeasurableEquiv ⁻¹' A := by
    ext y; simp only [mem_image, mem_preimage, LinearIsometryEquiv.coe_toMeasurableEquiv]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rwa [← hxy, U.symm_apply_apply],
      fun hy ↦ ⟨U.symm y, hy, U.apply_symm_apply y⟩⟩
  rw [measureReal_def, measureReal_def, himg,
    U.symm.measurePreserving.measure_preimage_equiv (f := U.symm.toMeasurableEquiv)]

private lemma covariogram_image_linearIsometryEquiv
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n)) :
    Convex.covariogram (U '' A) (U v) = Convex.covariogram A v := by
  have hinter : (U '' A) ∩ (U v +ᵥ (U '' A)) = U '' (A ∩ (v +ᵥ A)) := by
    ext y; obtain ⟨z, rfl⟩ := U.surjective y
    simp only [mem_inter_iff, U.injective.mem_set_image, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    exact ⟨fun ⟨hz, w, hw, hzw⟩ ↦ ⟨hz, (show -v + z = w from
        U.injective (by rw [map_add, map_neg, hzw])) ▸ hw⟩,
      fun ⟨hz, hzv⟩ ↦ ⟨hz, -v + z, hzv, by rw [map_add, map_neg]⟩⟩
  rw [Convex.covariogram_def, hinter, volumeReal_image_linearIsometryEquiv, Convex.covariogram_def]

private lemma projArea_image_linearIsometryEquiv (hK : Convex.IsConvexBody K)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : ‖θ‖ = 1) :
    (hK.image_affineEquiv U.toLinearEquiv.toAffineEquiv).toConvexBody.projArea (U θ) =
      hK.toConvexBody.projArea θ := by
  have hUθ : ‖U θ‖ = 1 := by rw [U.norm_map, hθ]
  let V : (ℝ ∙ θ)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ U θ)ᗮ :=
    { toFun := fun y ↦ ⟨U y.1, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr <| by
        rw [U.inner_map_map]; exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2⟩
      invFun := fun z ↦ ⟨U.symm z.1, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr <| by
        rw [← U.inner_map_map, U.apply_symm_apply]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp z.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add U _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul U _ _)
      left_inv := fun y ↦ Subtype.ext (U.symm_apply_apply y.1)
      right_inv := fun z ↦ Subtype.ext (U.apply_symm_apply z.1)
      norm_map' := fun y ↦ U.norm_map y.1 }
  have hV : ∀ y : (ℝ ∙ θ)ᗮ, (V y : EuclideanSpace ℝ (Fin n)) = U y.1 := fun _ ↦ rfl
  have hstar : ∀ x : EuclideanSpace ℝ (Fin n),
      (ℝ ∙ U θ)ᗮ.starProjection (U x) = U ((ℝ ∙ θ)ᗮ.starProjection x) := fun x ↦ by
    rw [← EuclideanGeometry.orthComplProj_def,
      EuclideanGeometry.orthComplProj_apply_of_norm_eq_one hUθ, U.inner_map_map, ← map_smul,
      ← map_sub, ← EuclideanGeometry.orthComplProj_apply_of_norm_eq_one hθ,
      EuclideanGeometry.orthComplProj_def]
  have hpre : V.toMeasurableEquiv ⁻¹' (Subtype.val ⁻¹' ((ℝ ∙ U θ)ᗮ.starProjection '' (U '' K))) =
      Subtype.val ⁻¹' ((ℝ ∙ θ)ᗮ.starProjection '' K) := by
    ext y; simp only [mem_preimage, mem_image, LinearIsometryEquiv.coe_toMeasurableEquiv, hV]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨x, hx, U.injective (by rwa [← hstar])⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨U x, ⟨x, hx, rfl⟩, by rw [hstar, hxy]⟩⟩
  rw [ConvexBody.projArea_def, ConvexBody.projArea_def, hUθ, hθ, one_mul, one_mul,
    Convex.IsConvexBody.coe_toConvexBody, Convex.IsConvexBody.coe_toConvexBody,
    measureReal_def, measureReal_def]
  change (volume (Subtype.val ⁻¹' ((ℝ ∙ U θ)ᗮ.starProjection '' (U '' K)) : Set (ℝ ∙ U θ)ᗮ)).toReal
    = _
  rw [← V.measurePreserving.measure_preimage_equiv (f := V.toMeasurableEquiv), hpre]

/-- Radial function of the polar projection body (Section 1, L148 & Section 3, L583):
for any convex body `K ⊆ ℝ^n` and `u ≠ 0`, `ρ_{Π*(K)}(u) = (K.projArea u)⁻¹`. -/
theorem radialFun_polarProjectionBody (hK : Convex.IsConvexBody K)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    Convex.radialFun (hK.toConvexBody.polarProjectionBody hK.nonempty_interior :
        Set (EuclideanSpace ℝ (Fin n))) u =
      (hK.toConvexBody.projArea u)⁻¹ := by
  have hpa : 0 < hK.toConvexBody.projArea u :=
    ConvexBody.projArea_pos_of_nonempty_interior hK.nonempty_interior hu
  have hset : {c : ℝ | 0 ≤ c ∧ c • u ∈ (hK.toConvexBody.polarProjectionBody hK.nonempty_interior :
      Set (EuclideanSpace ℝ (Fin n)))} = Icc 0 (hK.toConvexBody.projArea u)⁻¹ := by
    ext c
    simp only [mem_ofPred_eq, Set.mem_Icc, mem_polarProjectionBody_isConvexBody,
      ConvexBody.projArea_smul]
    exact and_congr_right fun hc ↦ by rw [abs_of_nonneg hc, ← one_div, le_div_iff₀ hpa]
  rw [Convex.radialFun_def, hset, csSup_Icc (inv_nonneg.mpr hpa.le)]

end OrthogonalInvariance

variable {n : ℕ} [NeZero n] {K : Set (EuclideanSpace ℝ (Fin n))}

private lemma different_inclusion_zero_integral_unit (hK : Convex.IsConvexBody K)
    {q : ℝ} (hq : 0 < q) {θ : EuclideanSpace ℝ (Fin n)} (hθ : ‖θ‖ = 1) :
    (Convex.realBinom n q / (n : ℝ) ^ q) *
        (q * ∫ r in Ioi (0 : ℝ), r ^ (q - 1) * Convex.covariogram K (r • θ)) ≤
      (volume.real K) ^ (q + 1) / (hK.toConvexBody.projArea θ) ^ q := by
  obtain ⟨U, hU⟩ := Convex.exists_linearIsometryEquiv_apply_eq (hθ.trans (norm_lastBasisVec n).symm)
  have hK' : Convex.IsConvexBody (U '' K) := hK.image_affineEquiv U.toLinearEquiv.toAffineEquiv
  have hproj : volume.real (projCoord n '' (U '' K)) = hK.toConvexBody.projArea θ := by
    rw [← hK'.coe_toConvexBody, ← projArea_lastBasisVec_eq_volumeReal_projCoord n hK'.toConvexBody,
      ← hU]
    exact projArea_image_linearIsometryEquiv hK U hθ
  have hcov : ∀ r : ℝ, Convex.covariogram (U '' K) (r • lastBasisVec n) =
      Convex.covariogram K (r • θ) := fun r ↦ by
    rw [← hU, ← map_smul, covariogram_image_linearIsometryEquiv]
  simpa only [volumeReal_image_linearIsometryEquiv U K, hproj, hcov] using
    different_inclusion_zero_integral hK' hq

/-- **Pre-integration Zhang inequality in every unit direction** (`\eqref{inclusion2}`, Section 1,
L174–176; Section 3, L581): for any convex body `K ⊆ ℝ^n` and `θ ∈ S^{n - 1}`,
`((2n).choose n / n^n) * n * ∫_0^\infty r^(n - 1) g_K(r θ) dr ≤ |K|^(n + 1) / (K.projArea θ)^n`. -/
theorem zhang_pre_integration_unit (hK : Convex.IsConvexBody K)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : ‖θ‖ = 1) :
    ((Nat.choose (2 * n) n : ℝ) / (n : ℝ) ^ n) *
        ((n : ℝ) * ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1) * Convex.covariogram K (r • θ)) ≤
      (volume.real K) ^ (n + 1) / (hK.toConvexBody.projArea θ) ^ n := by
  have h := different_inclusion_zero_integral_unit hK (Nat.cast_pos.mpr (NeZero.pos n)) hθ
  rw [Convex.realBinom_natCast, show n + n = 2 * n by omega, Real.rpow_natCast, Real.rpow_natCast,
    show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at h
  exact h

/-- **Ball-body inclusion into the polar projection body** (Section 3, Remark L553–559): for any
convex body `K ⊆ ℝ^n` and `q > 0`,
`realBinom n q ^ (1 / q) • K_q(g_K) ⊆ (n * |K|) • Π*(K)`. -/
theorem ballBody_covariogram_subset_polarProjectionBody (hK : Convex.IsConvexBody K)
    {q : ℝ} (hq : 0 < q) :
    (Convex.realBinom n q) ^ (1 / q) • Convex.ballBody q (Convex.covariogram K) ⊆
      ((n : ℝ) * volume.real K) •
        (hK.toConvexBody.polarProjectionBody hK.nonempty_interior :
          Set (EuclideanSpace ℝ (Fin n))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hK_pos : 0 < volume.real K := hK.volumeReal_pos
  have hbin_pos : 0 < Convex.realBinom n q := Convex.realBinom_pos n (by linarith)
  set α : ℝ := (Convex.realBinom n q) ^ (1 / q); set β : ℝ := (n : ℝ) * volume.real K
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hbin_pos _
  have hβ_pos : 0 < β := mul_pos hn_pos hK_pos
  intro x hx
  by_cases hx0 : x = 0
  · subst hx0; exact ⟨0, (mem_polarProjectionBody_isConvexBody hK).mpr (by simp), smul_zero _⟩
  · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    set θ : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
    have hθ_norm : ‖θ‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne']
    have hθ_ne : θ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hθ_norm; norm_num at hθ_norm
    have hx_eq : ‖x‖ • θ = x := by rw [smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]
    have hpa_pos : 0 < hK.toConvexBody.projArea θ :=
      ConvexBody.projArea_pos_of_nonempty_interior hK.nonempty_interior hθ_ne
    have hfin := Convex.ballBodyIntegral_lt_top_of_integrableOn hq
      (fun _ _ ↦ Convex.covariogram_nonneg K _) (integrableOn_rpow_mul_covariogram hK hq hθ_ne)
    rw [mem_smul_set_iff_inv_smul_mem₀ hα_pos.ne', ← hx_eq, smul_smul] at hx
    have hnorm_le : ‖x‖ ≤ α * Convex.radialFun (Convex.ballBody q (Convex.covariogram K)) θ :=
      (inv_mul_le_iff₀ hα_pos).mp ((Convex.smul_mem_ballBody_iff_le_radialFun hq
        (by rw [Convex.covariogram_zero]; exact hK_pos) hfin
        (mul_nonneg (inv_nonneg.mpr hα_pos.le) hxn.le)).mp hx)
    have hrad_pow : Convex.realBinom n q *
        Convex.radialFun (Convex.ballBody q (Convex.covariogram K)) θ ^ q ≤
        (β / hK.toConvexBody.projArea θ) ^ q := by
      have hmul := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (different_inclusion_zero_integral_unit hK hq hθ_norm)
          hK_pos.le) (Real.rpow_pos_of_pos hn_pos q).le
      rw [radialFun_ballBody_covariogram_rpow hK hq hθ_ne, Real.div_rpow hβ_pos.le hpa_pos.le,
        Real.mul_rpow hn_pos.le hK_pos.le]
      refine le_trans (le_of_eq ?_) (hmul.trans_eq ?_)
      · field_simp [(Real.rpow_pos_of_pos hn_pos q).ne', hK_pos.ne']
      · rw [Real.rpow_add_one hK_pos.ne' q]
        field_simp [hK_pos.ne', (Real.rpow_pos_of_pos hpa_pos q).ne']
    have hrad_le : α * Convex.radialFun (Convex.ballBody q (Convex.covariogram K)) θ ≤
        β / hK.toConvexBody.projArea θ := by
      have hr := Real.rpow_le_rpow
        (mul_nonneg hbin_pos.le (Real.rpow_nonneg (Convex.radialFun_nonneg _ _) q)) hrad_pow
        (by positivity : (0 : ℝ) ≤ 1 / q)
      rwa [Real.mul_rpow hbin_pos.le (Real.rpow_nonneg (Convex.radialFun_nonneg _ _) q),
        rpow_mul_one_div_cancel (Convex.radialFun_nonneg _ _) hq.ne',
        rpow_mul_one_div_cancel (div_nonneg hβ_pos.le hpa_pos.le) hq.ne'] at hr
    rw [mem_smul_set_iff_inv_smul_mem₀ hβ_pos.ne', mem_polarProjectionBody_isConvexBody hK,
      ← hx_eq, smul_smul, ConvexBody.projArea_smul,
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hβ_pos.le) hxn.le)]
    calc β⁻¹ * ‖x‖ * hK.toConvexBody.projArea θ
        = ‖x‖ * hK.toConvexBody.projArea θ / β := by ring
      _ ≤ 1 := (div_le_one hβ_pos).mpr ((le_div_iff₀ hpa_pos).mp (hnorm_le.trans hrad_le))

/-- **Ball-body inclusion at `q = n`** (`\eqref{inclusion}`, Section 1, L183 & Section 3, L589):
for any convex body `K ⊆ ℝ^n`,
`((2n).choose n)^(1/n) • K_n(g_K) ⊆ (n * |K|) • Π*(K)`. -/
theorem ballBody_finrank_covariogram_subset_polarProjectionBody (hK : Convex.IsConvexBody K) :
    ((Nat.choose (2 * n) n : ℝ) ^ (1 / (n : ℝ))) •
        Convex.ballBody (n : ℝ) (Convex.covariogram K) ⊆
      ((n : ℝ) * volume.real K) •
        (hK.toConvexBody.polarProjectionBody hK.nonempty_interior :
          Set (EuclideanSpace ℝ (Fin n))) := by
  have h := ballBody_covariogram_subset_polarProjectionBody hK (Nat.cast_pos.mpr (NeZero.pos n))
  rwa [Convex.realBinom_natCast, show n + n = 2 * n by omega] at h

/-- **Volume of the `n`-th Ball body of the covariogram**
(`\eqref{eq:VolumeNthBallBodyCovariogram}`, Section 2, L453): `|K_n(g_K)| = |K|`. -/
theorem volume_real_ballBody_covariogram (hK : Convex.IsConvexBody K) :
    volume.real (Convex.ballBody (n : ℝ) (Convex.covariogram K)) = volume.real K := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨lastBasisVec n, 0, lastBasisVec_ne_zero n⟩⟩
  have h := Convex.volume_real_ballBody_finrank (g := Convex.covariogram K)
    (Convex.continuous_covariogram hK.nullMeasurableSet hK.volume_ne_top).measurable
    (Convex.covariogram_nonneg K) (by rw [Convex.covariogram_zero]; exact hK.volumeReal_pos)
    (Convex.integrable_covariogram hK.measurableSet hK.volume_ne_top)
  rw [finrank_euclideanSpace_fin, Convex.covariogram_zero,
    Convex.integral_covariogram hK.measurableSet hK.volume_ne_top, sq,
    inv_mul_cancel_left₀ hK.volumeReal_pos.ne'] at h
  exact h

/-- **Zhang's projection inequality** (`cor:Zhang`, `\eqref{eq:Zhang}`, Section 1, L139 & Section 3,
L563–593): for any convex body `K ⊆ ℝ^n`, `(2n).choose n / n^n ≤ |K|^(n - 1) * |Π*(K)|`. -/
theorem zhang_projection_inequality (hK : Convex.IsConvexBody K) :
    (Nat.choose (2 * n) n : ℝ) / (n : ℝ) ^ n ≤
      (volume.real K) ^ (n - 1) *
        volume.real (hK.toConvexBody.polarProjectionBody hK.nonempty_interior :
          Set (EuclideanSpace ℝ (Fin n))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hK_pos : 0 < volume.real K := hK.volumeReal_pos
  have hfin : volume (((n : ℝ) * volume.real K) •
      (hK.toConvexBody.polarProjectionBody hK.nonempty_interior :
        Set (EuclideanSpace ℝ (Fin n)))) ≠ ∞ :=
    ((hK.toConvexBody.polarProjectionBody hK.nonempty_interior).isCompact.smul _).measure_lt_top.ne
  have hvol := measureReal_mono (ballBody_finrank_covariogram_subset_polarProjectionBody hK) hfin
  have hpow_pred : ∀ x : ℝ, x ^ n = x ^ (n - 1) * x := fun x ↦ by
    conv_lhs => rw [← Nat.sub_add_cancel (NeZero.one_le (n := n)), pow_succ]
  rw [Convex.volumeReal_smul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Convex.volumeReal_smul_nonneg (mul_nonneg hn_pos.le hK_pos.le),
    finrank_euclideanSpace_fin, volume_real_ballBody_covariogram hK,
    ← Real.rpow_natCast ((Nat.choose (2 * n) n : ℝ) ^ (1 / (n : ℝ))) n,
    ← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hn_pos.ne', Real.rpow_one, mul_pow,
    hpow_pred (volume.real K)] at hvol
  have hdiv := div_le_div_of_nonneg_right hvol (mul_pos (pow_pos hn_pos n) hK_pos).le
  refine le_trans (le_of_eq (mul_div_mul_right _ _ hK_pos.ne').symm) (hdiv.trans_eq ?_)
  field_simp [(pow_pos hn_pos n).ne', hK_pos.ne']

end ZhangProjectionInequality

/-! ### 6. Intended-Domain Non-Vacuity Witness -/

section Witnesses

/-- Intended-domain witness on the symmetric unit cube `[-1, 1]^n` (`n ≥ 1`): simultaneously
inhabits the volume identity, Steiner pre-integration inequality, and Zhang's projection inequality
on a genuine full-dimensional convex body. -/
theorem continuousZhang_symmUnitCube_witness (n : ℕ) [NeZero n] :
    let K := Convex.symmUnitCube n
    let hK := Convex.isConvexBody_symmUnitCube n
    volume.real (Convex.ballBody (n : ℝ) (Convex.covariogram K)) = (2 : ℝ) ^ n ∧
      (Nat.choose (2 * n) n : ℝ) / (n : ℝ) ^ n ≤
        ((2 : ℝ) ^ n) ^ (n - 1) *
          volume.real (hK.toConvexBody.polarProjectionBody hK.nonempty_interior :
            Set (EuclideanSpace ℝ (Fin n))) ∧
      ((Nat.choose (2 * n) n : ℝ) / (n : ℝ) ^ n) * (2 : ℝ) ^ n *
          ∫ x in steinerSymm n K, |⟪x, lastBasisVec n⟫_ℝ| ^ n ≤
        ((2 : ℝ) ^ n) ^ (n + 1) / (volume.real (projCoord n '' K)) ^ n := by
  intro K hK
  refine ⟨by rw [volume_real_ballBody_covariogram hK, Convex.volumeReal_symmUnitCube n], ?_, ?_⟩
  · simpa only [Convex.volumeReal_symmUnitCube n] using zhang_projection_inequality hK
  · simpa only [Convex.volumeReal_symmUnitCube n] using zhang_pre_integration_steiner hK

end Witnesses

end Papers.arxiv_2509_14986
