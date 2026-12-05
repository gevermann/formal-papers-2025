module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Offer Kopelevitch, "The Ginibre Ensemble
   Conditioned on an Overcrowding Event", arXiv:2511.12654, https://arxiv.org/abs/2511.12654.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12654.HardWallLimit

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Hard-Wall Edge Intensity, Asymptotic Similarity, Rotational Symmetry, and Errata

This module completes the hard-wall edge formalization of Offer Kopelevitch, *The Ginibre Ensemble
Conditioned on an Overcrowding Event* (`arXiv:2511.12654`), building on `HardWallLimit.lean`:
* Remark 2 intensity bounds in all three regions (`bulk_outer_intensity_bounds`,
  `bulk_inner_intensity_bounds`, `hardWall_intensity_bounds`, `hardWall_intensity_pos`);
* Theorem `conditional distribution summary` Part 3 (`hardWall_asymptoticallySimilar`,
  `hardWall_asymptoticallySimilar_rhp`);
* Remark 4 rotational invariance (`condGinibreSumExp_rot_eq`, `rotational_invariance_hardWall`);
* Formal counterexamples for two minor slips in `GinibreOvercrowdingRMTA2.tex`:
  lines 825–827 / 876–889 (`phase_gauge_correct_invariance`,
  `phase_gauge_erratum_counterexample`) and line 856 (`kappaPaper`, `kappaPaper_def`,
  `e2_kappa_bound_counterexample`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

open Asymptotics Filter MeasureTheory Set
open scoped BigOperators ENNReal Pointwise Real Topology

namespace Papers.arxiv_2511_12654

public section

/-! ### 1. Intensity Estimates (Remark 2) and Theorem 1.2 Part 3 (`AsymptoticallySimilar`) -/

private lemma detSumExpectation_ball_one (K : ℂ → ℂ → ℂ) :
    detSumExpectation MeasureTheory.volume K
        (fun x : Fin 1 → ℂ ↦ if ‖x 0‖ < 1 then (1 : ℂ) else 0) =
      ∫ z in Metric.ball (0 : ℂ) 1, K z z := by
  rw [detSumExpectation_def, ← MeasureTheory.volume_pi]
  have hmp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℂ
  have hfun : (fun x : Fin 1 → ℂ ↦
      (if ‖x 0‖ < 1 then (1 : ℂ) else 0) * detCorrelation K x) =
      fun x : Fin 1 → ℂ ↦
        (Metric.ball (0 : ℂ) 1).indicator (fun z ↦ K z z)
          (MeasurableEquiv.funUnique (Fin 1) ℂ x) := by
    ext x
    rw [MeasurableEquiv.funUnique_apply, detCorrelation_def, detKernelMatrix_def,
      Matrix.det_fin_one, Matrix.of_apply]
    change (if ‖x 0‖ < 1 then (1 : ℂ) else 0) * K (x 0) (x 0) =
      (Metric.ball (0 : ℂ) 1).indicator (fun z ↦ K z z) (x 0)
    split_ifs with hx
    · rw [one_mul,
        Set.indicator_of_mem (by simpa [Metric.mem_ball, dist_zero_right] using hx)]
    · rw [zero_mul,
        Set.indicator_of_notMem (by simpa [Metric.mem_ball, dist_zero_right] using hx)]
  rw [hfun]
  exact (hmp.integral_comp' ((Metric.ball (0 : ℂ) 1).indicator (fun z ↦ K z z))).trans
    (integral_indicator measurableSet_ball)

private lemma sum_range_sum_range_eq (M : ℕ) (a : ℕ → ℝ) :
    (∑ k ∈ Finset.range M, ∑ j ∈ Finset.range (k + 1), a j) =
      ∑ j ∈ Finset.range M, ((M : ℝ) - (j : ℝ)) * a j := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← add_assoc, ← Finset.sum_add_distrib,
      Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; push_cast; ring
    · push_cast; ring

private lemma sum_sub_mul_pow_div_factorial (K : ℕ) (x : ℝ) :
    (∑ j ∈ Finset.range (K + 1), (x - (j : ℝ)) * (x ^ j / (j.factorial : ℝ))) =
      x ^ (K + 1) / (K.factorial : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    have hfac_ne : (K.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K)
    have hk_ne : ((K + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero K)
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; field_simp [hfac_ne, hk_ne]; ring

private lemma integrable_ginibreKernel_diag (N : ℕ) (hN : 0 < N) :
    Integrable (fun z : ℂ ↦ ginibreKernel N z z) := by
  have heq : (fun z : ℂ ↦ ginibreKernel N z z) = fun z : ℂ ↦
      ∑ k ∈ Finset.range N, ginibreBasis N k z * starRingEnd ℂ (ginibreBasis N k z) := by
    ext z; exact ginibreKernel_def N z z
  rw [heq]
  exact integrable_finsetSum _ fun k _ ↦ integrable_ginibreBasis_mul_conj hN k k

private lemma ginibreKernel_diag_re_nonneg (N : ℕ) (z : ℂ) :
    0 ≤ (ginibreKernel N z z).re := by
  rw [ginibreKernel_def, Complex.re_sum]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

private lemma integral_ginibreKernel_diag (N : ℕ) (hN : 0 < N) :
    (∫ z : ℂ, (ginibreKernel N z z).re) = (N : ℝ) := by
  have hc : (∫ z : ℂ, ginibreKernel N z z) = (N : ℂ) := by
    have heq : (fun z : ℂ ↦ ginibreKernel N z z) = fun z : ℂ ↦
        ∑ k ∈ Finset.range N, ginibreBasis N k z * starRingEnd ℂ (ginibreBasis N k z) := by
      ext z; exact ginibreKernel_def N z z
    rw [heq, integral_finsetSum _ fun k _ ↦ integrable_ginibreBasis_mul_conj hN k k]
    simp_rw [integral_ginibreBasis_mul_conj hN _ _]
    simp
  calc (∫ z : ℂ, (ginibreKernel N z z).re)
      = Complex.reCLM (∫ z : ℂ, ginibreKernel N z z) :=
        Complex.reCLM.integral_comp_comm (integrable_ginibreKernel_diag N hN)
    _ = (N : ℝ) := by rw [hc]; simp

/-- Expected number of eigenvalues in the unit disk $D(0, 1)$ for the size-`N` unconditioned
complex Ginibre ensemble $\mathcal{G}_N$ (intensity scale $c_N$ in Theorem 1.2, Part 2 / Remark 2).
-/
noncomputable def outerIntensity (N : ℕ) : ℝ :=
  (detSumExpectation MeasureTheory.volume (ginibreKernel N)
    (fun x : Fin 1 → ℂ ↦ if ‖x 0‖ < 1 then (1 : ℂ) else 0)).re

/-- Unfolding lemma for `outerIntensity`. -/
theorem outerIntensity_def (N : ℕ) :
    outerIntensity N =
      (detSumExpectation MeasureTheory.volume (ginibreKernel N)
        (fun x : Fin 1 → ℂ ↦ if ‖x 0‖ < 1 then (1 : ℂ) else 0)).re := by
  dsimp only [outerIntensity]

private lemma outerIntensity_eq_re_setIntegral {N : ℕ} (hN : 0 < N) :
    outerIntensity N = ∫ z in {z : ℂ | ‖z‖ < 1}, (ginibreKernel N z z).re := by
  rw [outerIntensity_def, detSumExpectation_ball_one]
  have hball : Metric.ball (0 : ℂ) 1 = {z : ℂ | ‖z‖ < 1} := by
    ext z; simp [Metric.mem_ball, dist_zero_right]
  rw [hball, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (integrable_ginibreKernel_diag N hN).integrableOn]
  rfl

/-- Remark 2 (Region 2 intensity order $\Theta(N)$): for all $1 \le N$,
$(1 / 2) N \le \mathrm{outerIntensity}\,N \le N$. -/
theorem bulk_outer_intensity_bounds {N : ℕ} (hN : 1 ≤ N) :
    (1 / 2 : ℝ) * (N : ℝ) ≤ outerIntensity N ∧ outerIntensity N ≤ (N : ℝ) := by
  have hN_pos : 0 < N := hN
  have hN_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have heval : outerIntensity N =
      ∑ k ∈ Finset.range N, (1 - Real.regularizedUpperGamma ((k : ℝ) + 1) (N : ℝ)) := by
    rw [outerIntensity_def, detSumExpectation_ball_one]
    have hball : Metric.ball (0 : ℂ) 1 = {z : ℂ | ‖z‖ < 1} := by
      ext z; simp [Metric.mem_ball, dist_zero_right]
    have hker : (fun z : ℂ ↦ ginibreKernel N z z) = fun z : ℂ ↦
        ∑ k ∈ Finset.range N, ginibreBasis N k z * starRingEnd ℂ (ginibreBasis N k z) := by
      ext z; exact ginibreKernel_def N z z
    rw [hball, hker, integral_finsetSum _ fun k _ ↦
      (integrable_ginibreBasis_mul_conj hN k k).integrableOn]
    simp_rw [integral_ginibreBasis_inner_mul_conj hN _ _ zero_lt_one]
    simp [Complex.re_sum]
  rw [heval]
  refine ⟨?_, ?_⟩
  · have hsum_Q : ∑ k ∈ Finset.range N, Real.regularizedUpperGamma ((k : ℝ) + 1) (N : ℝ) ≤
        (1 / 2 : ℝ) * (N : ℝ) := by
      have hser : ∀ k ∈ Finset.range N,
          Real.regularizedUpperGamma ((k : ℝ) + 1) (N : ℝ) =
            Real.exp (-(N : ℝ)) *
              ∑ j ∈ Finset.range (k + 1), (N : ℝ) ^ j / (j.factorial : ℝ) := fun k _ ↦ by
        rw [show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring]
        exact series_rep_of_incomplete (by omega) hN_r
      rw [Finset.sum_congr rfl hser, ← Finset.mul_sum,
        sum_range_sum_range_eq N (fun j ↦ (N : ℝ) ^ j / (j.factorial : ℝ))]
      obtain ⟨K, hK⟩ := Nat.exists_eq_add_of_le hN
      have hK_eq : K + 1 = N := by omega
      have hfac_eq : ((K.factorial : ℝ)) = Real.Gamma (N : ℝ) := by
        rw [← Real.Gamma_nat_eq_factorial K, ← hK_eq]; push_cast; rfl
      rw [show Finset.range N = Finset.range (K + 1) by rw [hK_eq],
        sum_sub_mul_pow_div_factorial K (N : ℝ), hK_eq, hfac_eq]
      have hS := Real.sqrt_two_pi_mul_rpow_lt_Gamma hN_r
      have hG_pos : 0 < Real.Gamma (N : ℝ) := Real.Gamma_pos_of_pos hN_r
      have hsqrt_2pi : 2 ≤ Real.sqrt (2 * Real.pi) :=
        Real.le_sqrt_of_sq_le (by linarith [Real.two_le_pi])
      have hsqrt_N : 1 ≤ Real.sqrt (N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
      have hrpow_eq : (N : ℝ) ^ N = (N : ℝ) ^ ((N : ℝ) - 1 / 2) * Real.sqrt (N : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN_r, sub_add_cancel, Real.rpow_natCast]
      have hden_ge : 2 * ((N : ℝ) ^ ((N : ℝ) - 1 / 2) * Real.exp (-(N : ℝ))) ≤
          Real.sqrt (2 * Real.pi) * (N : ℝ) ^ ((N : ℝ) - 1 / 2) * Real.exp (-(N : ℝ)) := by
        rw [← mul_assoc]; gcongr
      have hdiv_lt : Real.exp (-(N : ℝ)) * ((N : ℝ) ^ N / Real.Gamma (N : ℝ)) ≤
          Real.sqrt (N : ℝ) / 2 := by
        have h1 : Real.exp (-(N : ℝ)) * ((N : ℝ) ^ ((N : ℝ) - 1 / 2) * Real.sqrt (N : ℝ)) /
            Real.Gamma (N : ℝ) ≤
            Real.exp (-(N : ℝ)) * ((N : ℝ) ^ ((N : ℝ) - 1 / 2) * Real.sqrt (N : ℝ)) /
              (2 * ((N : ℝ) ^ ((N : ℝ) - 1 / 2) * Real.exp (-(N : ℝ)))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (hden_ge.trans hS.le)
        have h2 : Real.exp (-(N : ℝ)) * ((N : ℝ) ^ ((N : ℝ) - 1 / 2) * Real.sqrt (N : ℝ)) /
            (2 * ((N : ℝ) ^ ((N : ℝ) - 1 / 2) * Real.exp (-(N : ℝ)))) = Real.sqrt (N : ℝ) / 2 := by
          field_simp [(Real.exp_pos _).ne', (Real.rpow_pos_of_pos hN_r _).ne']
        have h3 : Real.exp (-(N : ℝ)) * ((N : ℝ) ^ N / Real.Gamma (N : ℝ)) =
            Real.exp (-(N : ℝ)) * ((N : ℝ) ^ ((N : ℝ) - 1 / 2) * Real.sqrt (N : ℝ)) /
              Real.Gamma (N : ℝ) := by
          rw [hrpow_eq]; ring
        exact h3.trans_le (h1.trans_eq h2)
      have hsqrt_le_N : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
        calc Real.sqrt (N : ℝ) = Real.sqrt (N : ℝ) * 1 := (mul_one _).symm
          _ ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
              mul_le_mul_of_nonneg_left hsqrt_N (Real.sqrt_nonneg _)
          _ = (N : ℝ) := Real.mul_self_sqrt hN_r.le
      linarith
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    linarith
  · calc (∑ k ∈ Finset.range N, (1 - Real.regularizedUpperGamma ((k : ℝ) + 1) (N : ℝ)))
        ≤ ∑ _k ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
          linarith [Real.regularizedUpperGamma_nonneg ((k : ℝ) + 1) (N : ℝ)]
      _ = (N : ℝ) := by simp

/-- Expected number of eigenvalues in $D(0, 1)$ for the rescaled size-$(N - N_c)$ Ginibre
ensemble $\sqrt{(N - N_c)/N} \cdot \mathcal{G}_{N - N_c}$ (intensity scale in Theorem 1.2, Part 1 /
Remark 2). -/
noncomputable def innerIntensity (N : ℕ) (c : ℝ) : ℝ :=
  (detSumExpectation MeasureTheory.volume
    (scaledGinibreKernel (N - overcrowdingCount c N)
      (Real.sqrt (((N : ℝ) - (overcrowdingCount c N : ℝ)) / (N : ℝ))))
    (fun x : Fin 1 → ℂ ↦ if ‖x 0‖ < 1 then (1 : ℂ) else 0)).re

/-- Unfolding lemma for `innerIntensity`. -/
theorem innerIntensity_def (N : ℕ) (c : ℝ) :
    innerIntensity N c =
      (detSumExpectation MeasureTheory.volume
        (scaledGinibreKernel (N - overcrowdingCount c N)
          (Real.sqrt (((N : ℝ) - (overcrowdingCount c N : ℝ)) / (N : ℝ))))
        (fun x : Fin 1 → ℂ ↦ if ‖x 0‖ < 1 then (1 : ℂ) else 0)).re := by
  dsimp only [innerIntensity]

/-- Remark 2 (Region 1 intensity order $\Theta(N)$): for $0 \le c < 1$ and $N > 0$ with
$\lfloor c N \rfloor < N$, $((1 - c)/2) N \le \mathrm{innerIntensity}\,N\,c \le N$. -/
theorem bulk_inner_intensity_bounds {N : ℕ} (hN : 0 < N) {c : ℝ} (hc0 : 0 ≤ c) (_hc1 : c < 1)
    (hm : overcrowdingCount c N < N) :
    ((1 - c) / 2) * (N : ℝ) ≤ innerIntensity N c ∧ innerIntensity N c ≤ (N : ℝ) := by
  let m : ℕ := overcrowdingCount c N
  let M : ℕ := N - m
  have hM_pos : 0 < M := Nat.sub_pos_of_lt hm
  have hM_le_N : M ≤ N := Nat.sub_le N m
  have hN_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hM_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  let α : ℝ := Real.sqrt (((N : ℝ) - (m : ℝ)) / (N : ℝ))
  have hα_pos : 0 < α := by
    dsimp [α]; rw [← Nat.cast_sub hm.le]; exact Real.sqrt_pos.mpr (div_pos hM_r hN_r)
  have hα_le1 : α ≤ 1 := by
    dsimp [α]; rw [← Nat.cast_sub hm.le, Real.sqrt_le_one]
    exact (div_le_one hN_r).mpr (Nat.cast_le.mpr hM_le_N)
  have h1_le_inv : 1 ≤ α⁻¹ := one_le_inv₀ hα_pos |>.mpr hα_le1
  let ψ : ℂ ≃ᵐ ℂ := (Homeomorph.smulOfNeZero α⁻¹ (inv_ne_zero hα_pos.ne')).toMeasurableEquiv
  have hmp : MeasurePreserving ψ volume ((ENNReal.ofReal (α ^ 2)) • volume) := by
    refine ⟨ψ.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply ψ.measurable hs, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hpre : ψ ⁻¹' s = α • s := by
      ext z
      simp only [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ hα_pos.ne',
        ψ, Homeomorph.toMeasurableEquiv_coe, Homeomorph.smulOfNeZero_apply]
    rw [hpre, MeasureTheory.Measure.addHaar_smul volume α s, Complex.finrank_real_complex,
      abs_of_pos (sq_pos_of_pos hα_pos)]
  have hscaled : innerIntensity N c = ∫ w in {w : ℂ | ‖w‖ < α⁻¹}, (ginibreKernel M w w).re := by
    rw [innerIntensity_def, detSumExpectation_ball_one]
    have hball : Metric.ball (0 : ℂ) 1 = {z : ℂ | ‖z‖ < 1} := by
      ext z; simp [Metric.mem_ball, dist_zero_right]
    change (∫ z in Metric.ball (0 : ℂ) 1, scaledGinibreKernel M α z z).re = _
    simp_rw [hball, scaledGinibreKernel_def]
    let g : ℂ → ℂ := {w : ℂ | ‖w‖ < α⁻¹}.indicator (fun w ↦ ginibreKernel M w w)
    have hind :
        (∫ z in {z : ℂ | ‖z‖ < 1},
          Complex.ofReal (α ^ 2)⁻¹ *
            ginibreKernel M (Complex.ofReal α⁻¹ * z) (Complex.ofReal α⁻¹ * z)) =
        Complex.ofReal (α ^ 2)⁻¹ * ∫ z : ℂ, g (ψ z) := by
      rw [← integral_indicator (measurableSet_lt continuous_norm.measurable measurable_const),
        ← integral_const_mul]
      congr 1; ext z
      have hψ_eq : ψ z = Complex.ofReal α⁻¹ * z := by
        change α⁻¹ • z = Complex.ofReal α⁻¹ * z; rw [Complex.real_smul]
      have hmem : ‖z‖ < 1 ↔ ψ z ∈ {w : ℂ | ‖w‖ < α⁻¹} := by
        rw [hψ_eq, Set.mem_ofPred_eq, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hα_pos.le)]
        exact ⟨fun h ↦ (mul_lt_mul_of_pos_left h (inv_pos.mpr hα_pos)).trans_eq (mul_one _),
          fun h ↦ lt_of_mul_lt_mul_left (h.trans_eq (mul_one _).symm)
            (inv_nonneg.mpr hα_pos.le)⟩
      dsimp [g]
      by_cases hz : ‖z‖ < 1
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hmem.mp hz), hψ_eq]
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt hmem.mpr hz), mul_zero]
    have hcov : (∫ z : ℂ, g (ψ z)) =
        (α ^ 2 : ℝ) • ∫ w in {w : ℂ | ‖w‖ < α⁻¹}, ginibreKernel M w w := by
      calc (∫ z : ℂ, g (ψ z))
          = ∫ w : ℂ, g w ∂((ENNReal.ofReal (α ^ 2)) • volume) := hmp.integral_comp' g
        _ = (α ^ 2 : ℝ) • ∫ w : ℂ, g w := by
            rw [integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg α)]
        _ = (α ^ 2 : ℝ) • ∫ w in {w : ℂ | ‖w‖ < α⁻¹}, ginibreKernel M w w := by
            rw [integral_indicator (measurableSet_lt continuous_norm.measurable measurable_const)]
    have heq_c :
        (∫ z in {z : ℂ | ‖z‖ < 1},
          Complex.ofReal (α ^ 2)⁻¹ *
            ginibreKernel M (Complex.ofReal α⁻¹ * z) (Complex.ofReal α⁻¹ * z)) =
        ∫ w in {w : ℂ | ‖w‖ < α⁻¹}, ginibreKernel M w w := by
      rw [hind, hcov, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        inv_mul_cancel₀ (pow_ne_zero 2 hα_pos.ne'), Complex.ofReal_one, one_mul]
    rw [heq_c, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (integrable_ginibreKernel_diag M hM_pos).integrableOn]
    rfl
  have hint_re : Integrable (fun w : ℂ ↦ (ginibreKernel M w w).re) :=
    Complex.reCLM.integrable_comp (integrable_ginibreKernel_diag M hM_pos)
  rw [hscaled]
  refine ⟨?_, ?_⟩
  · have hsub : {w : ℂ | ‖w‖ < 1} ⊆ {w : ℂ | ‖w‖ < α⁻¹} := fun w hw ↦
      lt_of_lt_of_le hw h1_le_inv
    have hmono := setIntegral_mono_set hint_re.integrableOn
      (Eventually.of_forall fun w ↦ ginibreKernel_diag_re_nonneg M w) hsub.eventuallySubset
    have hout := (bulk_outer_intensity_bounds hM_pos).1
    rw [outerIntensity_eq_re_setIntegral hM_pos] at hout
    have hm_le_cN : (m : ℝ) ≤ c * (N : ℝ) := by
      dsimp [m]; rw [overcrowdingCount_def]; exact Nat.floor_le (mul_nonneg hc0 hN_r.le)
    have hM_ge_cN : (1 - c) * (N : ℝ) ≤ (M : ℝ) := by
      dsimp [M]; rw [Nat.cast_sub hm.le]; linarith
    nlinarith [hout, hmono, hM_ge_cN]
  · have hmono := setIntegral_mono_set hint_re.integrableOn
      (Eventually.of_forall fun w ↦ ginibreKernel_diag_re_nonneg M w)
      (Set.subset_univ {w : ℂ | ‖w‖ < α⁻¹}).eventuallySubset
    rw [setIntegral_univ, integral_ginibreKernel_diag M hM_pos] at hmono
    exact hmono.trans (Nat.cast_le.mpr hM_le_N)

/-- Intensity of the limiting hard-wall determinantal point process $\mathcal{X}$ on $D(0, 1)$,
$c_{\mathcal{X}} = \mathbb{E}_{\mathcal{X}}[\#(\mathcal{X} \cap D(0, 1))]$ (Theorem 1.2 /
Remark 2). -/
noncomputable def hardWallIntensity : ℝ :=
  (detSumExpectation MeasureTheory.volume hardWallKernel
    (fun x : Fin 1 → ℂ ↦ if ‖x 0‖ < 1 then (1 : ℂ) else 0)).re

/-- Unfolding lemma for `hardWallIntensity`. -/
theorem hardWallIntensity_def :
    hardWallIntensity =
      (detSumExpectation MeasureTheory.volume hardWallKernel
        (fun x : Fin 1 → ℂ ↦ if ‖x 0‖ < 1 then (1 : ℂ) else 0)).re := by
  dsimp only [hardWallIntensity]

/-- Remark 2 (Region 3 intensity order $\Theta(1)$):
$e^{-2} / 32 \le \mathrm{hardWallIntensity} \le 1 / 2$. -/
theorem hardWall_intensity_bounds :
    Real.exp (-2) / 32 ≤ hardWallIntensity ∧ hardWallIntensity ≤ 1 / 2 := by
  have hint_c : IntegrableOn (fun z : ℂ ↦ hardWallKernel z z) (Metric.ball (0 : ℂ) 1) := by
    refine (MeasureTheory.integrableOn_const (C := (2 * Real.pi)⁻¹)
      measure_ball_lt_top.ne).mono' ?_ ?_
    · exact (measurable_hardWallKernel.comp
        (measurable_id.prodMk measurable_id)).aestronglyMeasurable
    · exact ae_restrict_of_forall_mem measurableSet_ball fun z _ ↦ norm_hardWallKernel_le z z
  have hint_re : IntegrableOn (fun z : ℂ ↦ (hardWallKernel z z).re) (Metric.ball (0 : ℂ) 1) :=
    Complex.reCLM.integrable_comp hint_c
  have heq_int : hardWallIntensity = ∫ z in Metric.ball (0 : ℂ) 1, (hardWallKernel z z).re := by
    rw [hardWallIntensity_def, detSumExpectation_ball_one, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm hint_c]
    rfl
  have hdiag_nn : ∀ z : ℂ, 0 ≤ (hardWallKernel z z).re := fun z ↦ by
    by_cases hz : 0 < z.re
    · exact (hardWallKernel_diag_real hz).2
    · rw [hardWallKernel_eq_zero_of_not (fun h ↦ hz h.1), Complex.zero_re]
  rw [heq_int]
  refine ⟨?_, ?_⟩
  · have hsub : Metric.ball ((1 / 2 : ℝ) : ℂ) (1 / 4) ⊆ Metric.ball (0 : ℂ) 1 := fun z hz ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hz; rw [Metric.mem_ball, dist_zero_right]
      have hhalf : ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      calc ‖z‖ = ‖(z - ((1 / 2 : ℝ) : ℂ)) + ((1 / 2 : ℝ) : ℂ)‖ := by ring_nf
        _ ≤ ‖z - ((1 / 2 : ℝ) : ℂ)‖ + ‖((1 / 2 : ℝ) : ℂ)‖ := norm_add_le _ _
        _ < 1 / 4 + 1 / 2 := by linarith
        _ < 1 := by norm_num
    have hmono := setIntegral_mono_set hint_re (Eventually.of_forall hdiag_nn) hsub.eventuallySubset
    have hlb : ∫ _z in Metric.ball ((1 / 2 : ℝ) : ℂ) (1 / 4), Real.exp (-2) / (2 * Real.pi) ≤
        ∫ z in Metric.ball ((1 / 2 : ℝ) : ℂ) (1 / 4), (hardWallKernel z z).re := by
      refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
        (hint_re.mono_set hsub) measurableSet_ball fun z hz ↦ ?_
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hre_abs : |z.re - 1 / 2| < 1 / 4 := by
        have h1 := Complex.abs_re_le_norm (z - ((1 / 2 : ℝ) : ℂ))
        rw [Complex.sub_re, Complex.ofReal_re] at h1; exact h1.trans_lt hz
      obtain ⟨h1, h2⟩ := abs_lt.mp hre_abs
      exact hardWallKernel_diag_ge (by linarith) (by linarith)
    have hvol : (volume : Measure ℂ).real (Metric.ball ((1 / 2 : ℝ) : ℂ) (1 / 4)) =
        Real.pi / 16 := by
      rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4), ENNReal.coe_toReal,
        NNReal.coe_real_pi]
      ring
    rw [setIntegral_const, smul_eq_mul, hvol] at hlb
    have hval : (Real.pi / 16) * (Real.exp (-2) / (2 * Real.pi)) = Real.exp (-2) / 32 := by
      field_simp [Real.pi_ne_zero]; ring
    linarith [hmono, hlb, hval]
  · have hub : ∫ z in Metric.ball (0 : ℂ) 1, (hardWallKernel z z).re ≤
        ∫ _z in Metric.ball (0 : ℂ) 1, (2 * Real.pi)⁻¹ := by
      refine setIntegral_mono_on hint_re (integrableOn_const measure_ball_lt_top.ne)
        measurableSet_ball fun z _ ↦ (Complex.re_le_norm _).trans (norm_hardWallKernel_le z z)
    have hvol : (volume : Measure ℂ).real (Metric.ball (0 : ℂ) 1) = Real.pi := by
      rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal zero_le_one, ENNReal.coe_toReal, NNReal.coe_real_pi]
      ring
    rw [setIntegral_const, smul_eq_mul, hvol] at hub
    exact hub.trans_eq (by field_simp [Real.pi_ne_zero])

/-- Strict positivity of `hardWallIntensity`. -/
theorem hardWall_intensity_pos : 0 < hardWallIntensity :=
  lt_of_lt_of_le (by positivity) hardWall_intensity_bounds.1

private lemma isLittleO_of_norm_le_log_sq_div {g : ℕ → ℂ} {C c : ℝ} (hc : c ≠ 0) (N₀ : ℕ)
    (h : ∀ N ≥ N₀, ‖g N‖ ≤ C * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ))) :
    g =o[atTop] fun _ : ℕ ↦ c := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have htend : Tendsto (fun N : ℕ ↦ C * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ))) atTop (𝓝 0) := by
    have h0 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa [one_mul, add_zero] using h0.const_mul C
  have hc_pos : 0 < ε * ‖c‖ := mul_pos hε (norm_pos_iff.mpr hc)
  filter_upwards [eventually_ge_atTop N₀, htend.eventually (eventually_le_nhds hc_pos)]
    with N hN hle
  exact (h N hN).trans hle

/-- Theorem `conditional distribution summary`, Part 3 (`GinibreOvercrowdingRMTA2.tex`, lines
122–126): near the edge of $D(0, R)$, after zooming around $R$ by $\alpha_N = N(R^2 - 1 + c)/R$
and restricting to the right half-plane $\mathbb{C}_+$, the conditioned process is asymptotically
similar (`AsymptoticallySimilar`) at constant intensity `hardWallIntensity` to the determinantal
point process with kernel `hardWallKernel`. -/
theorem hardWall_asymptoticallySimilar {R c : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hc0 : 1 - R ^ 2 < c) (hc1 : c ≤ 1) :
    AsymptoticallySimilar
      (fun N {_k} f ↦ condGinibreSumExp N (overcrowdingCount c N) _ R
        (fun lam ↦
          let x := fun a ↦ ((edgeRescale N R c : ℝ) : ℂ) * (lam a - (R : ℂ))
          (∏ a, if 0 < (x a).re then (1 : ℂ) else 0) * f x))
      (fun _N {_k} f ↦ detSumExpectation MeasureTheory.volume hardWallKernel f)
      (fun _ ↦ hardWallIntensity) := by
  rw [asymptoticallySimilar_iff]
  intro k f hf_bound hf_lip hf_cs
  obtain ⟨M_f, hf_bd⟩ := hf_bound
  obtain ⟨_, hL⟩ := hf_lip
  let ind : (Fin k → ℂ) → ℂ := fun x ↦ ∏ a : Fin k, if 0 < (x a).re then (1 : ℂ) else 0
  let f_rhp : (Fin k → ℂ) → ℂ := ind * f
  have hf_rhp_meas : Measurable f_rhp := by
    refine (Finset.measurable_prod _ fun a _ ↦ ?_).mul hL.continuous.measurable
    exact Measurable.ite
      (measurableSet_lt measurable_const
        (Complex.continuous_re.measurable.comp (measurable_pi_apply a)))
      measurable_const measurable_const
  have hind_le : ∀ x : Fin k → ℂ, ‖ind x‖ ≤ 1 := fun x ↦ by
    dsimp [ind]; rw [norm_prod]
    calc ∏ a : Fin k, ‖if 0 < (x a).re then (1 : ℂ) else 0‖
        ≤ ∏ _a : Fin k, (1 : ℝ) := by gcongr with a; split_ifs <;> simp
      _ = 1 := Finset.prod_const_one
  have hf_rhp_bound : ∃ M, ∀ x, ‖f_rhp x‖ ≤ M := ⟨M_f, fun x ↦ by
    dsimp [f_rhp]; rw [norm_mul]
    exact (mul_le_mul (hind_le x) (hf_bd x) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)⟩
  have hf_rhp_van : ∀ x : Fin k → ℂ, (∃ a : Fin k, (x a).re ≤ 0) → f_rhp x = 0 := by
    rintro x ⟨a, ha⟩
    dsimp [f_rhp, ind]
    rw [Finset.prod_eq_zero (Finset.mem_univ a) (by simp [not_lt.mpr ha]), zero_mul]
  have hdet_eq : detSumExpectation MeasureTheory.volume hardWallKernel f_rhp =
      detSumExpectation MeasureTheory.volume hardWallKernel f := by
    rw [detSumExpectation_def, detSumExpectation_def]
    congr 1; ext x
    by_cases hx : ∀ a : Fin k, 0 < (x a).re
    · have hind1 : ind x = 1 := Finset.prod_eq_one fun a _ ↦ by simp [hx a]
      simp [f_rhp, hind1]
    · push Not at hx; obtain ⟨a₀, ha₀⟩ := hx
      have hdet0 : detCorrelation hardWallKernel x = 0 := by
        rw [detCorrelation_def, detKernelMatrix_def]
        exact Matrix.det_eq_zero_of_row_eq_zero a₀ fun b ↦
          hardWallKernel_eq_zero_of_not fun h ↦ absurd h.1 (not_lt.mpr ha₀)
      rw [hdet0, mul_zero, mul_zero]
  obtain ⟨C, _, N₀, hlim⟩ :=
    hard_wall_limit_core hR0 hR1 hc0 hc1 k f_rhp hf_rhp_meas hf_rhp_bound hf_cs.mul_left hf_rhp_van
  exact isLittleO_of_norm_le_log_sq_div (pow_ne_zero k hardWall_intensity_pos.ne') N₀ fun N hN ↦
    by simpa [f_rhp, ind, hdet_eq] using hlim N hN

/-- Specialization of Theorem `conditional distribution summary` Part 3 for unmasked test
functions with compact support inside $\mathbb{C}_+^k$. -/
theorem hardWall_asymptoticallySimilar_rhp {R c : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hc0 : 1 - R ^ 2 < c) (hc1 : c ≤ 1) (k : ℕ) (f : (Fin k → ℂ) → ℂ)
    (hf_bound : ∃ M, ∀ x, ‖f x‖ ≤ M) (hf_lip : ∃ L : NNReal, LipschitzWith L f)
    (hf_cs : HasCompactSupport f)
    (hf_supp : tsupport f ⊆ {x : Fin k → ℂ | ∀ a : Fin k, 0 < (x a).re}) :
    (fun N ↦ condGinibreSumExp N (overcrowdingCount c N) k R
        (fun lam ↦ f (fun a ↦ ((edgeRescale N R c : ℝ) : ℂ) * (lam a - (R : ℂ)))) -
      detSumExpectation MeasureTheory.volume hardWallKernel f) =o[atTop]
      fun _ ↦ hardWallIntensity ^ k := by
  obtain ⟨_, _, N₀, hlim⟩ :=
    hard_wall_limit_distribution hR0 hR1 hc0 hc1 k f hf_bound hf_lip hf_cs hf_supp
  exact isLittleO_of_norm_le_log_sq_div (pow_ne_zero k hardWall_intensity_pos.ne') N₀ hlim

/-! ### 2. Rotational Invariance (Remark 4) and Paper Errata Counterexamples -/

private noncomputable def unitRotEquiv (θ : ℝ) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := Complex.exp ((θ : ℂ) * Complex.I) * z
  invFun z := Complex.exp (-(θ : ℂ) * Complex.I) * z
  left_inv z := by
    dsimp only
    rw [← mul_assoc, ← Complex.exp_add, show -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0
      by ring, Complex.exp_zero, one_mul]
  right_inv z := by
    dsimp only
    rw [← mul_assoc, ← Complex.exp_add, show (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0
      by ring, Complex.exp_zero, one_mul]
  map_add' z w := mul_add _ _ _
  map_smul' r z := by simp only [RingHom.id_apply, Complex.real_smul]; ring
  norm_map' z := by
    change ‖Complex.exp ((θ : ℂ) * Complex.I) * z‖ = ‖z‖
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma ginibreDensity_rot_eq (θ : ℝ) (N : ℕ) (lam : Fin N → ℂ) :
    ginibreDensity N (fun i ↦ Complex.exp ((θ : ℂ) * Complex.I) * lam i) =
      ginibreDensity N lam := by
  let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hu : Complex.normSq u = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  rw [ginibreDensity_def, ginibreUnnormDensity_def, ginibreDensity_def, ginibreUnnormDensity_def]
  congr 1; congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← mul_sub, Complex.normSq_mul, hu, one_mul]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Complex.normSq_mul, hu, one_mul]

/-- Exact rotational invariance of conditioned Ginibre `k`-tuple expectations under
$\lambda \mapsto e^{i\theta}\lambda$ (Remark 4 of `arXiv:2511.12654`). -/
theorem condGinibreSumExp_rot_eq (θ : ℝ) {N m k : ℕ} (R : ℝ) (g : (Fin k → ℂ) → ℂ) :
    condGinibreSumExp N m k R
        (fun lam ↦ g (fun a ↦ Complex.exp ((θ : ℂ) * Complex.I) * lam a)) =
      condGinibreSumExp N m k R g := by
  let e : (Fin N → ℂ) ≃ᵐ (Fin N → ℂ) :=
    MeasurableEquiv.piCongrRight fun _ ↦ (unitRotEquiv θ).toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume := by
    rw [MeasureTheory.volume_pi]
    exact MeasureTheory.measurePreserving_pi _ _ fun _ ↦ (unitRotEquiv θ).measurePreserving
  have he_app : ∀ lam i, e lam i = Complex.exp ((θ : ℂ) * Complex.I) * lam i := fun _ _ ↦ rfl
  have he_mem : ∀ lam, e lam ∈ outerCountEvent N R m ↔ lam ∈ outerCountEvent N R m := fun lam ↦ by
    simp only [outerCountEvent_def, Set.mem_ofPred_eq, he_app, norm_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [condGinibreSumExp_def, condGinibreSumExp_def]; congr 1
  rw [setIntegral_ginibreMeasure_eq (measurableSet_outerCountEvent N R m),
    setIntegral_ginibreMeasure_eq (measurableSet_outerCountEvent N R m),
    ← integral_indicator (measurableSet_outerCountEvent N R m),
    ← integral_indicator (measurableSet_outerCountEvent N R m)]
  conv_rhs => rw [← hmp.integral_comp']
  congr 1; ext lam
  by_cases hlam : lam ∈ outerCountEvent N R m
  · rw [Set.indicator_of_mem hlam, Set.indicator_of_mem ((he_mem lam).mpr hlam)]
    have he_fun : e lam = fun i ↦ Complex.exp ((θ : ℂ) * Complex.I) * lam i :=
      funext (he_app lam)
    rw [he_fun, ginibreDensity_rot_eq]
    rfl
  · rw [Set.indicator_of_notMem hlam, Set.indicator_of_notMem (mt (he_mem lam).mp hlam)]

/-- Remark 4 (`GinibreOvercrowdingRMTA2.tex`, line 135): zooming around $R e^{i\theta}$ by
$\alpha_N = N(R^2 - 1 + c)/R$ converges at rate $O((\log^2 N) / N)$ to the hard-wall process
$\mathcal{X}$ rotated by $\theta$ (equivalently, with kernel
$K_{\mathcal{X}}(e^{-i\theta} z, e^{-i\theta} w)$ on $(e^{i\theta}\mathbb{C}_+)^k$). -/
theorem rotational_invariance_hardWall (θ : ℝ) {R c : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hc0 : 1 - R ^ 2 < c) (hc1 : c ≤ 1) (k : ℕ) (f : (Fin k → ℂ) → ℂ)
    (hf_bound : ∃ M_f, ∀ x, ‖f x‖ ≤ M_f) (hf_lip : ∃ L : NNReal, LipschitzWith L f)
    (hf_cs : HasCompactSupport f)
    (hf_supp : tsupport f ⊆
      {w : Fin k → ℂ | ∀ a : Fin k, 0 < (Complex.exp (-(θ : ℂ) * Complex.I) * w a).re}) :
    (detSumExpectation MeasureTheory.volume
        (fun z w ↦ hardWallKernel (Complex.exp (-(θ : ℂ) * Complex.I) * z)
          (Complex.exp (-(θ : ℂ) * Complex.I) * w)) f =
      detSumExpectation MeasureTheory.volume hardWallKernel
        (fun x ↦ f (fun a ↦ Complex.exp ((θ : ℂ) * Complex.I) * x a))) ∧
    ∃ C > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ‖condGinibreSumExp N (overcrowdingCount c N) k R
          (fun lam ↦ f (fun a ↦ ((edgeRescale N R c : ℝ) : ℂ) *
            (lam a - (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) -
        detSumExpectation MeasureTheory.volume
          (fun z w ↦ hardWallKernel (Complex.exp (-(θ : ℂ) * Complex.I) * z)
            (Complex.exp (-(θ : ℂ) * Complex.I) * w)) f‖ ≤
        C * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by
  let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let u_inv : ℂ := Complex.exp (-(θ : ℂ) * Complex.I)
  have hu_inv : u_inv * u = 1 := by
    dsimp [u, u_inv]; rw [← Complex.exp_add, show -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0
      by ring, Complex.exp_zero]
  have hu_mul : u * u_inv = 1 := by rw [mul_comm, hu_inv]
  let f_rot : (Fin k → ℂ) → ℂ := fun x ↦ f (fun a ↦ u * x a)
  let K_rot : ℂ → ℂ → ℂ := fun z w ↦ hardWallKernel (u_inv * z) (u_inv * w)
  have hdet_rot : detSumExpectation MeasureTheory.volume K_rot f =
      detSumExpectation MeasureTheory.volume hardWallKernel f_rot := by
    let e_k : (Fin k → ℂ) ≃ᵐ (Fin k → ℂ) :=
      MeasurableEquiv.piCongrRight fun _ ↦ (unitRotEquiv θ).toHomeomorph.toMeasurableEquiv
    have hmp_k : MeasurePreserving e_k volume volume := by
      rw [MeasureTheory.volume_pi]
      exact MeasureTheory.measurePreserving_pi _ _ fun _ ↦ (unitRotEquiv θ).measurePreserving
    rw [detSumExpectation_def, detSumExpectation_def, ← MeasureTheory.volume_pi,
      ← hmp_k.integral_comp']
    congr 1; ext x
    have hcorr : detCorrelation K_rot (e_k x) = detCorrelation hardWallKernel x := by
      rw [detCorrelation_def, detCorrelation_def, detKernelMatrix_def, detKernelMatrix_def]
      congr 1; ext a b
      change hardWallKernel (u_inv * (u * x a)) (u_inv * (u * x b)) = hardWallKernel (x a) (x b)
      rw [← mul_assoc, ← mul_assoc, hu_inv, one_mul, one_mul]
    rw [hcorr]; rfl
  refine ⟨hdet_rot, ?_⟩
  obtain ⟨M_f, hf_bd⟩ := hf_bound
  obtain ⟨L, hL⟩ := hf_lip
  have hf_rot_lip : ∃ L' : NNReal, LipschitzWith L' f_rot := by
    refine ⟨L, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩
    have hdist : dist (fun a : Fin k ↦ u * x a) (fun a : Fin k ↦ u * y a) ≤ dist x y := by
      rw [dist_pi_le_iff dist_nonneg]
      intro a
      calc dist (u * x a) (u * y a) = dist ((unitRotEquiv θ) (x a)) ((unitRotEquiv θ) (y a)) := rfl
        _ = dist (x a) (y a) := (unitRotEquiv θ).dist_map (x a) (y a)
        _ ≤ dist x y := dist_le_pi_dist x y a
    exact (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hdist L.coe_nonneg)
  have hf_rot_cs : HasCompactSupport f_rot := by
    obtain ⟨B, hB⟩ := hf_cs.isBounded.subset_closedBall_lt 0 (0 : Fin k → ℂ)
    have hsub : Function.support f_rot ⊆ Metric.closedBall (0 : Fin k → ℂ) B := by
      intro x hx
      have hmem : (fun a ↦ u * x a) ∈ Metric.closedBall (0 : Fin k → ℂ) B :=
        hB.2 (subset_tsupport f (Function.mem_support.mpr hx))
      rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
      refine (pi_norm_le_iff_of_nonneg hB.1.le).mpr fun a ↦ ?_
      calc ‖x a‖ = ‖(unitRotEquiv θ) (x a)‖ := ((unitRotEquiv θ).norm_map (x a)).symm
        _ ≤ ‖fun b ↦ u * x b‖ := norm_le_pi_norm (fun b ↦ u * x b) a
        _ ≤ B := hmem
    exact (isCompact_closedBall (0 : Fin k → ℂ) B).of_isClosed_subset (isClosed_tsupport f_rot)
      (closure_minimal hsub Metric.isClosed_closedBall)
  have hf_rot_supp : tsupport f_rot ⊆ {x : Fin k → ℂ | ∀ a : Fin k, 0 < (x a).re} := by
    have hcont : Continuous (fun x : Fin k → ℂ ↦ fun a ↦ u * x a) :=
      continuous_pi fun a ↦ continuous_const.mul (continuous_apply a)
    have hsub : Function.support f_rot ⊆
        (fun x : Fin k → ℂ ↦ fun a ↦ u * x a) ⁻¹' tsupport f :=
      fun _ hx ↦ subset_tsupport f (Function.mem_support.mpr hx)
    refine (closure_minimal hsub ((isClosed_tsupport f).preimage hcont)).trans ?_
    intro x hx a
    have hmem := hf_supp hx a
    dsimp only at hmem
    rwa [← mul_assoc, hu_inv, one_mul] at hmem
  obtain ⟨C, hC, N₀, hlim⟩ := hard_wall_limit_distribution hR0 hR1 hc0 hc1 k f_rot
    ⟨M_f, fun x ↦ hf_bd _⟩ hf_rot_lip hf_rot_cs hf_rot_supp
  refine ⟨C, hC, N₀, fun N hN ↦ ?_⟩
  have heq_cond :
      condGinibreSumExp N (overcrowdingCount c N) k R
          (fun lam ↦ f (fun a ↦ ((edgeRescale N R c : ℝ) : ℂ) *
            (lam a - (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) =
        condGinibreSumExp N (overcrowdingCount c N) k R
          (fun lam ↦ f_rot (fun a ↦ ((edgeRescale N R c : ℝ) : ℂ) * (lam a - (R : ℂ)))) := by
    have hrew : (fun lam : Fin k → ℂ ↦ f (fun a ↦ ((edgeRescale N R c : ℝ) : ℂ) *
        (lam a - (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) =
        fun lam ↦ f_rot (fun a ↦ ((edgeRescale N R c : ℝ) : ℂ) *
          (u_inv * lam a - (R : ℂ))) := by
      ext lam; dsimp [f_rot, u]; congr 1; ext a
      calc ((edgeRescale N R c : ℝ) : ℂ) * (lam a - (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          = (Complex.exp ((θ : ℂ) * Complex.I) * u_inv) *
              (((edgeRescale N R c : ℝ) : ℂ) * lam a) -
            ((edgeRescale N R c : ℝ) : ℂ) * ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
            rw [hu_mul, one_mul]; ring
        _ = Complex.exp ((θ : ℂ) * Complex.I) *
              (((edgeRescale N R c : ℝ) : ℂ) * (u_inv * lam a - (R : ℂ))) := by ring
    have hu_inv_eq : u_inv = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
      dsimp [u_inv]; rw [Complex.ofReal_neg]
    rw [hrew]
    simp_rw [hu_inv_eq]
    exact condGinibreSumExp_rot_eq (-θ) R
      (fun lam ↦ f_rot (fun a ↦ ((edgeRescale N R c : ℝ) : ℂ) * (lam a - (R : ℂ))))
  rw [heq_cond, hdet_rot]
  exact hlim N hN

/-- Gauge invariance of `detCorrelation`: rescaling the ungauged kernel `rescaledYKernel N R J`
by `edgeSlope R c` produces the exact same `k`-point determinantal correlation as
`scaledEdgeKernel N R c J`. -/
theorem phase_gauge_correct_invariance (N : ℕ) (R c : ℝ) (J : Finset (Fin N)) {k : ℕ}
    (x : Fin k → ℂ) :
    detCorrelation
        (fun z w ↦ ((edgeSlope R c ^ 2 : ℝ) : ℂ) *
          rescaledYKernel N R J ((edgeSlope R c : ℂ) * z) ((edgeSlope R c : ℂ) * w)) x =
      detCorrelation (scaledEdgeKernel N R c J) x := by
  have hker : scaledEdgeKernel N R c J = fun z w ↦
      hardWallGaugeFactor R ((edgeSlope R c : ℂ) * z) *
        (((edgeSlope R c ^ 2 : ℝ) : ℂ) *
          rescaledYKernel N R J ((edgeSlope R c : ℂ) * z) ((edgeSlope R c : ℂ) * w)) *
        (hardWallGaugeFactor R ((edgeSlope R c : ℂ) * w))⁻¹ := by
    ext z w; rw [scaledEdgeKernel_def, gaugedYKernel_def]; ring
  rw [hker]
  exact (detCorrelation_conj_gauge (fun z ↦ hardWallGaugeFactor R ((edgeSlope R c : ℂ) * z))
    _ x fun a ↦ hardWallGaugeFactor_ne_zero R _).symm

/-- Erratum counterexample for the stray real exponential factor and omitted cross-phase in
`GinibreOvercrowdingRMTA2.tex`, lines 825–827 and 876–889: at $R = 1/2$, $c = 1$,
(1) at $z = w = 1$, the scaled ungauged kernel converges to $K_{\mathcal{X}}(1, 1) > 0$, remaining
uniformly bounded away from the paper's $e^{-R\cdot\mathrm{Re}(z+w)} K_{\mathcal{X}}(z, w)$, and
(2) at $z = 1 + i, w = 1$, it converges to $e^i K_{\mathcal{X}}(1+i, 1) \ne K_{\mathcal{X}}(1+i, 1)$
because the cross-phase $\exp(i R (\mathrm{Im}(s_0 z) - \mathrm{Im}(s_0 w))) = e^i$ does not
vanish without the unitary gauge conjugation. -/
theorem phase_gauge_erratum_counterexample :
    (∃ δ₁ > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      δ₁ ≤ ‖((edgeSlope (1 / 2) 1 ^ 2 : ℝ) : ℂ) *
          rescaledYKernel N (1 / 2) Finset.univ
            ((edgeSlope (1 / 2) 1 : ℂ) * 1) ((edgeSlope (1 / 2) 1 : ℂ) * 1) -
        ((Real.exp (-(1 / 2 : ℝ) * ((1 : ℂ) + starRingEnd ℂ 1).re) : ℝ) : ℂ) *
          hardWallKernel 1 1‖) ∧
    (∃ δ₂ > 0, ∃ N₁ : ℕ, ∀ N ≥ N₁,
      δ₂ ≤ ‖((edgeSlope (1 / 2) 1 ^ 2 : ℝ) : ℂ) *
          rescaledYKernel N (1 / 2) Finset.univ
            ((edgeSlope (1 / 2) 1 : ℂ) * (1 + Complex.I)) ((edgeSlope (1 / 2) 1 : ℂ) * 1) -
        hardWallKernel (1 + Complex.I) 1‖) := by
  have hR0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hR1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hc0 : 1 - (1 / 2 : ℝ) ^ 2 < 1 := by norm_num
  have hc1 : (1 : ℝ) ≤ 1 := le_rfl
  have hs₀ : edgeSlope (1 / 2) 1 = 2 := by rw [edgeSlope_def]; norm_num
  obtain ⟨C, hC, h_ev⟩ := scaledEdgeKernel_ground_asymp hR0 hR1 hc0 hc1 (B := 2) (by norm_num)
  rw [eventually_atTop] at h_ev
  obtain ⟨N_a, h_a⟩ := h_ev
  have htend : Tendsto (fun N : ℕ ↦ C * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ))) atTop (𝓝 0) := by
    have h0 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa [one_mul, add_zero] using h0.const_mul C
  have h_ground : ∀ N : ℕ, (groundSubset (overcrowdingCount_le_of_le_one hc1 N)).1 = Finset.univ :=
    fun N ↦ Finset.eq_univ_of_card _ (by
      rw [(groundSubset _).2, overcrowdingCount_def, one_mul, Nat.floor_natCast, Fintype.card_fin])
  have hhw1 : Real.exp (-2) / (2 * Real.pi) ≤ ‖hardWallKernel 1 1‖ :=
    (hardWallKernel_diag_ge (z := 1) (by simp) (by simp)).trans (Complex.re_le_norm _)
  have hhw1_pos : 0 < ‖hardWallKernel 1 1‖ := lt_of_lt_of_le (by positivity) hhw1
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  let δ₁ : ℝ := ((1 - Real.exp (-1)) * ‖hardWallKernel 1 1‖) / 2
  have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; exact half_pos (mul_pos (sub_pos.mpr hexp_lt) hhw1_pos)
  obtain ⟨N_b, h_b⟩ := eventually_atTop.mp (htend.eventually (eventually_le_nhds hδ₁_pos))
  have hpart1 : ∃ δ₁ > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      δ₁ ≤ ‖((edgeSlope (1 / 2) 1 ^ 2 : ℝ) : ℂ) *
          rescaledYKernel N (1 / 2) Finset.univ
            ((edgeSlope (1 / 2) 1 : ℂ) * 1) ((edgeSlope (1 / 2) 1 : ℂ) * 1) -
        ((Real.exp (-(1 / 2 : ℝ) * ((1 : ℂ) + starRingEnd ℂ 1).re) : ℝ) : ℂ) *
          hardWallKernel 1 1‖ := by
    refine ⟨δ₁, hδ₁_pos, max N_a N_b, fun N hN ↦ ?_⟩
    have hker_eq : ((edgeSlope (1 / 2) 1 ^ 2 : ℝ) : ℂ) *
        rescaledYKernel N (1 / 2) Finset.univ
          ((edgeSlope (1 / 2) 1 : ℂ) * 1) ((edgeSlope (1 / 2) 1 : ℂ) * 1) =
        scaledEdgeKernel N (1 / 2) 1 Finset.univ 1 1 := by
      rw [scaledEdgeKernel_def, gaugedYKernel_def, hs₀]
      simp [hardWallGaugeFactor_def]
    have hlim := h_a N ((le_max_left _ _).trans hN) (overcrowdingCount_le_of_le_one hc1 N)
      (z := 1) (w := 1) (by simp) (by simp) (by simp) (by simp)
    rw [h_ground N] at hlim
    have hsmall : ‖scaledEdgeKernel N (1 / 2) 1 Finset.univ 1 1 - hardWallKernel 1 1‖ ≤ δ₁ :=
      hlim.trans (h_b N ((le_max_right _ _).trans hN))
    have hexp_re : Real.exp (-(1 / 2 : ℝ) * ((1 : ℂ) + starRingEnd ℂ 1).re) = Real.exp (-1) := by
      congr 1; simp; norm_num
    have hgap : ‖hardWallKernel 1 1 - ((Real.exp (-1) : ℝ) : ℂ) * hardWallKernel 1 1‖ =
        (1 - Real.exp (-1)) * ‖hardWallKernel 1 1‖ := by
      rw [show hardWallKernel 1 1 - ((Real.exp (-1) : ℝ) : ℂ) * hardWallKernel 1 1 =
          (((1 - Real.exp (-1) : ℝ) : ℂ)) * hardWallKernel 1 1 by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hexp_lt.le)]
    have htri := norm_add_le
      (scaledEdgeKernel N (1 / 2) 1 Finset.univ 1 1 -
        ((Real.exp (-1) : ℝ) : ℂ) * hardWallKernel 1 1)
      (hardWallKernel 1 1 - scaledEdgeKernel N (1 / 2) 1 Finset.univ 1 1)
    have hsum : (scaledEdgeKernel N (1 / 2) 1 Finset.univ 1 1 -
          ((Real.exp (-1) : ℝ) : ℂ) * hardWallKernel 1 1) +
          (hardWallKernel 1 1 - scaledEdgeKernel N (1 / 2) 1 Finset.univ 1 1) =
        hardWallKernel 1 1 - ((Real.exp (-1) : ℝ) : ℂ) * hardWallKernel 1 1 := by ring
    rw [hsum, hgap] at htri
    rw [hker_eq, hexp_re]
    have hδ₁_eq : 2 * δ₁ = (1 - Real.exp (-1)) * ‖hardWallKernel 1 1‖ := by
      dsimp [δ₁]; ring
    linarith [norm_sub_rev (scaledEdgeKernel N (1 / 2) 1 Finset.univ 1 1) (hardWallKernel 1 1)]
  refine ⟨hpart1, ?_⟩
  let z₂ : ℂ := 1 + Complex.I
  have hz₂_re : 0 < z₂.re := by simp [z₂]
  have hz₂_norm : ‖z₂‖ ≤ 2 := by
    calc ‖z₂‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.I‖ := norm_add_le _ _
      _ = 2 := by norm_num
  have hhw2_pos : 0 < ‖hardWallKernel z₂ 1‖ := by
    have ha : z₂ + starRingEnd ℂ 1 = 2 + Complex.I := by simp [z₂]; ring
    have ha_ne : (2 : ℂ) + Complex.I ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; norm_num at this
    have hexp_bd : ‖((3 : ℂ) + Complex.I) * Complex.exp (-((2 : ℂ) + Complex.I))‖ < 1 := by
      have h3i : ‖(3 : ℂ) + Complex.I‖ < 4 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4), Complex.norm_def]
        apply Real.sqrt_lt_sqrt (Complex.normSq_nonneg _)
        rw [Complex.normSq_apply]; norm_num
      have hexp2 : 4 ≤ Real.exp 2 := by
        have h1 := Real.add_one_le_exp (1 : ℝ)
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
      have hexp_le : ‖Complex.exp (-((2 : ℂ) + Complex.I))‖ ≤ 1 / 4 := by
        rw [Complex.norm_exp, show (-((2 : ℂ) + Complex.I)).re = -2 by simp, Real.exp_neg,
          ← one_div]
        exact one_div_le_one_div_of_le (by norm_num) hexp2
      rw [norm_mul]
      calc ‖(3 : ℂ) + Complex.I‖ * ‖Complex.exp (-((2 : ℂ) + Complex.I))‖
          ≤ ‖(3 : ℂ) + Complex.I‖ * (1 / 4) := mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
        _ < 4 * (1 / 4) := mul_lt_mul_of_pos_right h3i (by norm_num)
        _ = 1 := by norm_num
    have hnum_ne :
        (1 : ℂ) - ((2 : ℂ) + Complex.I + 1) * Complex.exp (-((2 : ℂ) + Complex.I)) ≠ 0 := by
      intro h0
      have h1 : ‖((3 : ℂ) + Complex.I) * Complex.exp (-((2 : ℂ) + Complex.I))‖ = 1 := by
        rw [show (3 : ℂ) + Complex.I = (2 : ℂ) + Complex.I + 1 by ring,
          ← sub_eq_zero.mp h0, norm_one]
      linarith
    rw [hardWallKernel_def]
    split_ifs with h_pos
    · rw [ha, norm_pos_iff]
      exact div_ne_zero
        (by simpa [show (2 : ℂ) + Complex.I + 1 = (3 : ℂ) + Complex.I by ring] using hnum_ne)
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (pow_ne_zero 2 ha_ne))
    · exact absurd ⟨hz₂_re, by simp⟩ h_pos
  have hei_ne : Complex.exp Complex.I - 1 ≠ 0 := by
    intro h0
    have him : (Complex.exp Complex.I).im = (1 : ℂ).im := congrArg Complex.im (sub_eq_zero.mp h0)
    rw [show Complex.I = ((1 : ℝ) : ℂ) * Complex.I by simp, Complex.exp_ofReal_mul_I_im,
      Complex.one_im] at him
    exact (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])).ne' him
  let δ₂ : ℝ := (‖Complex.exp Complex.I - 1‖ * ‖hardWallKernel z₂ 1‖) / 2
  have hδ₂_pos : 0 < δ₂ := by
    dsimp [δ₂]; exact half_pos (mul_pos (norm_pos_iff.mpr hei_ne) hhw2_pos)
  obtain ⟨N_c, h_c⟩ := eventually_atTop.mp (htend.eventually (eventually_le_nhds hδ₂_pos))
  refine ⟨δ₂, hδ₂_pos, max N_a N_c, fun N hN ↦ ?_⟩
  have hker_eq : ((edgeSlope (1 / 2) 1 ^ 2 : ℝ) : ℂ) *
      rescaledYKernel N (1 / 2) Finset.univ
        ((edgeSlope (1 / 2) 1 : ℂ) * z₂) ((edgeSlope (1 / 2) 1 : ℂ) * 1) =
      Complex.exp Complex.I * scaledEdgeKernel N (1 / 2) 1 Finset.univ z₂ 1 := by
    rw [scaledEdgeKernel_def, gaugedYKernel_def, hs₀, hardWallGaugeFactor_def,
      hardWallGaugeFactor_def]
    have him2 : (((2 : ℝ) : ℂ) * z₂).im = 2 := by simp [z₂]
    have him1 : (((2 : ℝ) : ℂ) * 1).im = 0 := by simp
    rw [him2, him1]
    have hgauge : Complex.exp (-((1 / 2 : ℝ) : ℂ) * (2 : ℂ) * Complex.I) =
        (Complex.exp Complex.I)⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; push_cast; ring
    simp only [Complex.ofReal_ofNat, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      inv_one, mul_one]
    rw [hgauge]
    have hexp_ne : Complex.exp Complex.I ≠ 0 := Complex.exp_ne_zero _
    field_simp [hexp_ne]
  have hlim := h_a N ((le_max_left _ _).trans hN) (overcrowdingCount_le_of_le_one hc1 N)
    (z := z₂) (w := 1) hz₂_re (by simp) hz₂_norm (by simp)
  rw [h_ground N] at hlim
  have hsmall : ‖Complex.exp Complex.I * scaledEdgeKernel N (1 / 2) 1 Finset.univ z₂ 1 -
      Complex.exp Complex.I * hardWallKernel z₂ 1‖ ≤ δ₂ := by
    rw [← mul_sub, norm_mul, show Complex.I = ((1 : ℝ) : ℂ) * Complex.I by simp,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hlim.trans (h_c N ((le_max_right _ _).trans hN))
  have hgap : ‖Complex.exp Complex.I * hardWallKernel z₂ 1 - hardWallKernel z₂ 1‖ =
      ‖Complex.exp Complex.I - 1‖ * ‖hardWallKernel z₂ 1‖ := by
    rw [← sub_one_mul, norm_mul]
  have htri := norm_add_le
    (Complex.exp Complex.I * scaledEdgeKernel N (1 / 2) 1 Finset.univ z₂ 1 - hardWallKernel z₂ 1)
    (Complex.exp Complex.I * hardWallKernel z₂ 1 -
      Complex.exp Complex.I * scaledEdgeKernel N (1 / 2) 1 Finset.univ z₂ 1)
  have hsum : (Complex.exp Complex.I * scaledEdgeKernel N (1 / 2) 1 Finset.univ z₂ 1 -
        hardWallKernel z₂ 1) +
        (Complex.exp Complex.I * hardWallKernel z₂ 1 -
        Complex.exp Complex.I * scaledEdgeKernel N (1 / 2) 1 Finset.univ z₂ 1) =
      Complex.exp Complex.I * hardWallKernel z₂ 1 - hardWallKernel z₂ 1 := by ring
  rw [hsum, hgap] at htri
  rw [hker_eq]
  have hδ₂_eq : 2 * δ₂ = ‖Complex.exp Complex.I - 1‖ * ‖hardWallKernel z₂ 1‖ := by
    dsimp [δ₂]; ring
  linarith [norm_sub_rev (Complex.exp Complex.I * scaledEdgeKernel N (1 / 2) 1 Finset.univ z₂ 1)
    (Complex.exp Complex.I * hardWallKernel z₂ 1)]

/-- The truncation parameter $k_n$ defined in Equation `kappa n definition` (line 837 of
`GinibreOvercrowdingRMTA2.tex`). -/
noncomputable def kappaPaper (N : ℕ) (R : ℝ) (n : ℕ) : ℝ :=
  if (n : ℝ) < (N : ℝ) * R ^ 2 - Real.sqrt ((N : ℝ) * R ^ 2) then
    (N : ℝ) * R ^ 2 / ((N : ℝ) * R ^ 2 - (n : ℝ))
  else
    Real.sqrt ((N : ℝ) * R ^ 2)

/-- Unfolding lemma for `kappaPaper`. -/
theorem kappaPaper_def (N : ℕ) (R : ℝ) (n : ℕ) :
    kappaPaper N R n =
      if (n : ℝ) < (N : ℝ) * R ^ 2 - Real.sqrt ((N : ℝ) * R ^ 2) then
        (N : ℝ) * R ^ 2 / ((N : ℝ) * R ^ 2 - (n : ℝ))
      else
        Real.sqrt ((N : ℝ) * R ^ 2) := by
  dsimp only [kappaPaper]

/-- Counterexample refuting the uniform bound $e^4 / (k_n - 1) \le C / \sqrt{N}$ claimed at
line 856 of `GinibreOvercrowdingRMTA2.tex`: for any $R \in (0, 1)$ and any $C \in \mathbb{R}$, for
all sufficiently large $N$ the left endpoint $n = \lfloor N R^2 - \sqrt{N} \log N \rfloor + 1$ in
the $E_2$ sum satisfies $1 < k_n$ and $C / \sqrt{N} < e^4 / (k_n - 1)$. -/
theorem e2_kappa_bound_counterexample {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (C : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∃ n ∈ Finset.Ico
          (Nat.floor ((N : ℝ) * R ^ 2 - Real.sqrt (N : ℝ) * Real.log (N : ℝ)) + 1)
          (Nat.floor ((N : ℝ) * R ^ 2 + Real.sqrt (N : ℝ) * Real.log (N : ℝ)) + 1),
        1 < kappaPaper N R n ∧ C / Real.sqrt (N : ℝ) < Real.exp 4 / (kappaPaper N R n - 1) := by
  let η : ℝ := min (R ^ 2 / 4) ((1 - R ^ 2) / 4)
  have hη : 0 < η := by
    have : 0 < 1 - R ^ 2 := by nlinarith
    positivity
  let C' : ℝ := max C 1
  have hC'_pos : 0 < C' := by positivity
  have hC_le : C ≤ C' := le_max_left _ _
  let L₀ : ℝ := max 4 (max (4 * R) (4 * C' * R ^ 2 / Real.exp 4 + 1))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (Filter.Eventually.and (eventually_ge_atTop 16)
    (Filter.Eventually.and (eventually_ge_atTop (Nat.ceil (4 / η) + 1))
      (Filter.Eventually.and (eventually_le_log L₀) (eventually_log_div_sqrt_le hη))))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨hN16, hNη, hlogL, hratio⟩ := hN₀ N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqrtN_ge4 : 4 ≤ Real.sqrt (N : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast hN16)
  have hlog_ge4 : 4 ≤ Real.log (N : ℝ) := (le_max_left _ _).trans hlogL
  have hlog_ge4R : 4 * R ≤ Real.log (N : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hlogL
  have hlog_gtC : 4 * C' * R ^ 2 / Real.exp 4 < Real.log (N : ℝ) := by
    have := ((le_max_right _ _).trans (le_max_right _ _)).trans hlogL; linarith
  let δ : ℝ := Real.sqrt (N : ℝ) * Real.log (N : ℝ)
  have hδ_ge16 : 16 ≤ δ := by dsimp [δ]; nlinarith only [hsqrtN_ge4, hlog_ge4]
  have hδ_le_ηN : δ ≤ η * (N : ℝ) := by
    have hδ_eq : δ = (N : ℝ) * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) := by
      rw [eq_comm, mul_div_assoc', div_eq_iff hsqrtN_pos.ne']
      dsimp [δ]; rw [mul_right_comm, Real.mul_self_sqrt hN_pos.le]
    rw [hδ_eq, mul_comm η (N : ℝ)]; exact mul_le_mul_of_nonneg_left hratio hN_pos.le
  have hδ_R2 : δ ≤ (R ^ 2 / 4) * (N : ℝ) :=
    hδ_le_ηN.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hN_pos.le)
  let x : ℝ := (N : ℝ) * R ^ 2
  let n : ℕ := Nat.floor (x - δ) + 1
  have hx_pos : 0 < x := by positivity
  have hn_gt : x - δ < (n : ℝ) := by dsimp [n]; push_cast; exact Nat.lt_floor_add_one _
  have hn_le : (n : ℝ) ≤ x - δ + 1 := by
    dsimp [n]; push_cast; linarith [Nat.floor_le (by dsimp [x]; linarith : 0 ≤ x - δ)]
  have hn_mem : n ∈ Finset.Ico (Nat.floor (x - δ) + 1) (Nat.floor (x + δ) + 1) := by
    rw [Finset.mem_Ico]
    have hlt_r : (n : ℝ) < ((Nat.floor (x + δ) + 1 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.lt_floor_add_one (x + δ)]
    exact ⟨le_rfl, Nat.cast_lt.mp hlt_r⟩
  refine ⟨n, hn_mem, ?_, ?_⟩
  · have hsqrt_x : Real.sqrt x = R * Real.sqrt (N : ℝ) := by
      dsimp [x]; rw [Real.sqrt_mul hN_pos.le, Real.sqrt_sq hR0.le, mul_comm]
    have hR_le : R * Real.sqrt (N : ℝ) ≤ δ / 4 := by
      dsimp [δ]; nlinarith only [hlog_ge4R, hsqrtN_pos]
    have hxn_pos : 0 < x - (n : ℝ) := by linarith
    have hlt_cut : (n : ℝ) < x - Real.sqrt x := by rw [hsqrt_x]; linarith
    have hκ_eq : kappaPaper N R n = x / (x - (n : ℝ)) := by
      rw [kappaPaper_def]
      split_ifs with h
      · rfl
      · exact absurd hlt_cut h
    have hn_pos : 0 < (n : ℝ) := by dsimp [x] at hn_gt hδ_R2; linarith
    rw [hκ_eq, one_lt_div hxn_pos]; linarith
  · have hsqrt_x : Real.sqrt x = R * Real.sqrt (N : ℝ) := by
      dsimp [x]; rw [Real.sqrt_mul hN_pos.le, Real.sqrt_sq hR0.le, mul_comm]
    have hR_le : R * Real.sqrt (N : ℝ) ≤ δ / 4 := by
      dsimp [δ]; nlinarith only [hlog_ge4R, hsqrtN_pos]
    have hxn_pos : 0 < x - (n : ℝ) := by linarith
    have hlt_cut : (n : ℝ) < x - Real.sqrt x := by rw [hsqrt_x]; linarith
    have hκ_eq : kappaPaper N R n = x / (x - (n : ℝ)) := by
      rw [kappaPaper_def]
      split_ifs with h
      · rfl
      · exact absurd hlt_cut h
    have hn_pos : 0 < (n : ℝ) := by dsimp [x] at hn_gt hδ_R2; linarith
    have hκ_sub : kappaPaper N R n - 1 = (n : ℝ) / (x - (n : ℝ)) := by
      rw [hκ_eq]; field_simp [hxn_pos.ne']; ring
    have hκ_sub_lt : kappaPaper N R n - 1 < x / (x - (n : ℝ)) := by
      rw [hκ_sub]; exact div_lt_div_of_pos_right (by linarith) hxn_pos
    have hgap_ge : δ / 2 ≤ x - (n : ℝ) := by linarith
    have hexp_lb : (Real.exp 4 / (2 * R ^ 2)) * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) ≤
        Real.exp 4 * (x - (n : ℝ)) / x := by
      calc (Real.exp 4 / (2 * R ^ 2)) * (Real.log (N : ℝ) / Real.sqrt (N : ℝ))
          = Real.exp 4 * (δ / 2) / x := by
            dsimp [δ, x]; field_simp [hR0.ne', hN_pos.ne', hsqrtN_pos.ne']
            rw [Real.sq_sqrt hN_pos.le]
        _ ≤ Real.exp 4 * (x - (n : ℝ)) / x := by gcongr
    have hC_lt : C / Real.sqrt (N : ℝ) <
        (Real.exp 4 / (2 * R ^ 2)) * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) := by
      have h1 : C' < (Real.exp 4 / (2 * R ^ 2)) * Real.log (N : ℝ) := by
        have h' : 2 * C' * R ^ 2 / Real.exp 4 < Real.log (N : ℝ) := by
          calc 2 * C' * R ^ 2 / Real.exp 4
              ≤ 4 * C' * R ^ 2 / Real.exp 4 := by gcongr; norm_num
            _ < Real.log (N : ℝ) := hlog_gtC
        calc C' = (Real.exp 4 / (2 * R ^ 2)) * (2 * C' * R ^ 2 / Real.exp 4) := by
              field_simp [hR0.ne', (Real.exp_pos 4).ne']
          _ < (Real.exp 4 / (2 * R ^ 2)) * Real.log (N : ℝ) :=
              mul_lt_mul_of_pos_left h' (by positivity)
      calc C / Real.sqrt (N : ℝ) ≤ C' / Real.sqrt (N : ℝ) :=
            div_le_div_of_nonneg_right hC_le hsqrtN_pos.le
        _ < ((Real.exp 4 / (2 * R ^ 2)) * Real.log (N : ℝ)) / Real.sqrt (N : ℝ) :=
            div_lt_div_of_pos_right h1 hsqrtN_pos
        _ = (Real.exp 4 / (2 * R ^ 2)) * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) := by ring
    calc C / Real.sqrt (N : ℝ)
        < Real.exp 4 * (x - (n : ℝ)) / x := hC_lt.trans_le hexp_lb
      _ = Real.exp 4 / (x / (x - (n : ℝ))) := by field_simp [hx_pos.ne', hxn_pos.ne']
      _ < Real.exp 4 / (kappaPaper N R n - 1) :=
          div_lt_div_of_pos_left (Real.exp_pos 4)
            (by rw [hκ_sub]; exact div_pos hn_pos hxn_pos) hκ_sub_lt

end

end Papers.arxiv_2511_12654
