module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinling Wang, Xiaoyu Shen, Fang Fang, "A
   Note on the Conditions for COS Convergence", arXiv:2512.02745 (v1),
   https://arxiv.org/abs/2512.02745. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2512_02745.CosConvergence1D
public import Papers.arxiv_2512_02745.MomentBound1D
public import TauCeti.Probability.Distributions.StudentT.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Counterexamples and Heavy-Tailed Student-$t$ COS-Admissibility in One Dimension

This module formalizes the one-dimensional sharpness counterexamples and heavy-tailed Student-$t$
applications from Section 3 of Wang, Shen, and Fang (`arXiv:2512.02745v1`):

1. **Smooth spike probability density counterexample**: existence of a smooth ($C^\infty$)
   probability density $f : \mathbb{R} \to \mathbb{R}$ with finite first and second absolute
   moments ($\int_{\mathbb{R}} |x| f(x)\,dx < \infty$ and
   $\int_{\mathbb{R}} x^2 f(x)\,dx < \infty$) such that $f \notin L^2(\mathbb{R})$
   ($\int_{\mathbb{R}} f(x)^2\,dx = \infty$), showing that moment bounds on $f$ alone without
   boundedness or square-integrability fail to control $L^2$ Parseval energy.
2. **One-dimensional Student-$t(\nu)$ COS-admissibility and $p = 2$ sharpness**: for every
   $\nu > 0$, the canonical Student-$t(\nu)$ probability density `studentTPDFReal ν` lies in
   $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$, satisfies
   $\int_{\mathbb{R}} |x|^p f_\nu(x)^2\,dx < \infty$ whenever $1 < p < 2\nu + 1$, is
   COS-admissible (`IsCosAdmissible1D`), and has asymptotically convergent truncated COS
   approximations in $L^2(\mathbb{R})$; conversely, for $0 < \nu \le 1/2$, the $p = 2$ moment
   condition $|x| f_\nu \in L^2(\mathbb{R})$ fails.

All proofs rely strictly on standard Lean axioms.

## Main declarations

* `exists_smooth_pdf_finite_first_second_moment_not_memLp_two`: existence of a nonnegative
  $C^\infty(\mathbb{R})$ probability density with finite first and second moments that does not
  belong to $L^2(\mathbb{R})$.
* `studentTPDFReal_le_at_zero`, `memLp_two_studentTPDFReal`: global pointwise upper bound at $0$
  and $L^2(\mathbb{R})$ membership of `studentTPDFReal ν` for $\nu > 0$.
* `integrable_abs_rpow_mul_studentTPDFReal_sq`: finiteness of
  $\int_{\mathbb{R}} |x|^p f_\nu(x)^2\,dx$ for $\nu > 0$ and $1 < p < 2\nu + 1$.
* `isCosAdmissible1D_studentTPDFReal`, `cosTailEnergy1D_studentTPDFReal_isBigO`,
  `cosApproxTrunc_studentTPDFReal_tendsto_L2`,
  `cosApproxTrunc_studentTPDFReal_tendsto_eLpNorm_two`: COS-admissibility, polynomial tail-energy
  rate, and $L^2(\mathbb{R})$ COS convergence for `studentTPDFReal ν` across all $\nu > 0$.
* `not_integrable_sq_mul_studentTPDFReal_sq_of_le_half`,
  `not_memLp_two_mul_studentTPDFReal_of_le_half`: failure of the $p = 2$ weighted $L^2$ moment
  condition for heavy-tailed Student-$t(\nu)$ densities with $0 < \nu \le 1/2$.

## Source correspondence

* `main.tex` (`arXiv:2512.02745v1`, Section 3):
  * Remark 1, first bullet (lines 243–244):
    `exists_smooth_pdf_finite_first_second_moment_not_memLp_two`.
  * Remark 1, second bullet (lines 245–266):
    `studentTPDFReal_le_at_zero`, `memLp_two_studentTPDFReal`,
    `integrable_abs_rpow_mul_studentTPDFReal_sq`, `isCosAdmissible1D_studentTPDFReal`,
    `cosTailEnergy1D_studentTPDFReal_isBigO`, `cosApproxTrunc_studentTPDFReal_tendsto_L2`,
    `cosApproxTrunc_studentTPDFReal_tendsto_eLpNorm_two`,
    `not_integrable_sq_mul_studentTPDFReal_sq_of_le_half`,
    `not_memLp_two_mul_studentTPDFReal_of_le_half`.
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory Metric Set TauCeti.Probability Topology
open scoped ContDiff ENNReal Real

namespace Papers.arxiv_2512_02745

section SmoothSpikeCounterexample

private def spikeCenter (n : ℕ) : ℝ := (n : ℝ) + 2

private def spikeRadius (n : ℕ) : ℝ := (1 / 4 : ℝ) * (((n : ℝ) + 1) ^ 8)⁻¹

private def spikeHeight (n : ℕ) : ℝ := 4 * ((n : ℝ) + 1) ^ 4

private lemma spikeRadius_pos (n : ℕ) : 0 < spikeRadius n := by
  unfold spikeRadius
  positivity

private lemma spikeRadius_le_quarter (n : ℕ) : spikeRadius n ≤ 1 / 4 := by
  unfold spikeRadius
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 8 := one_le_pow₀ (by linarith)
  have hinv : (((n : ℝ) + 1) ^ 8)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  linarith

private lemma spikeHeight_pos (n : ℕ) : 0 < spikeHeight n := by
  unfold spikeHeight
  positivity

private lemma spikeHeight_mul_spikeRadius (n : ℕ) :
    spikeHeight n * spikeRadius n = 1 / ((n + 1 : ℕ) : ℝ) ^ 4 := by
  unfold spikeHeight spikeRadius
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp [hn]

private lemma spikeHeight_sq_mul_spikeRadius (n : ℕ) :
    spikeHeight n ^ 2 * spikeRadius n = 4 := by
  unfold spikeHeight spikeRadius
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn]

private def spikeBump (n : ℕ) : ContDiffBump (spikeCenter n) where
  rIn := spikeRadius n / 2
  rOut := spikeRadius n
  rIn_pos := half_pos (spikeRadius_pos n)
  rIn_lt_rOut := half_lt_self (spikeRadius_pos n)

private def spikeTerm (n : ℕ) (x : ℝ) : ℝ := spikeHeight n * spikeBump n x

private def unnormSpikeDensity (x : ℝ) : ℝ := ∑' n : ℕ, spikeTerm n x

private lemma spikeTerm_nonneg (n : ℕ) (x : ℝ) : 0 ≤ spikeTerm n x :=
  mul_nonneg (spikeHeight_pos n).le (spikeBump n).nonneg

private lemma spikeTerm_le_height (n : ℕ) (x : ℝ) : spikeTerm n x ≤ spikeHeight n := by
  unfold spikeTerm
  exact mul_le_of_le_one_right (spikeHeight_pos n).le (spikeBump n).le_one

private lemma contDiff_spikeTerm (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (spikeTerm n) :=
  contDiff_const.mul (spikeBump n).contDiff

private lemma hasCompactSupport_spikeTerm (n : ℕ) : HasCompactSupport (spikeTerm n) :=
  (spikeBump n).hasCompactSupport.mul_left

private lemma spikeTerm_eq_zero_of_radius_le {n : ℕ} {x : ℝ}
    (hx : spikeRadius n ≤ |x - spikeCenter n|) : spikeTerm n x = 0 := by
  unfold spikeTerm
  have hzero : spikeBump n x = 0 := by
    apply (spikeBump n).zero_of_le_dist
    simpa [spikeBump, Real.dist_eq] using hx
  rw [hzero, mul_zero]

private lemma spikeTerm_eq_zero_of_quarter_le {n : ℕ} {x : ℝ}
    (hx : 1 / 4 ≤ |x - spikeCenter n|) : spikeTerm n x = 0 :=
  spikeTerm_eq_zero_of_radius_le ((spikeRadius_le_quarter n).trans hx)

private lemma spikeCenter_sep {n m : ℕ} (hnm : n ≠ m) :
    spikeCenter n - spikeCenter m ≤ -1 ∨ 1 ≤ spikeCenter n - spikeCenter m := by
  unfold spikeCenter
  rcases lt_trichotomy n m with hlt | rfl | hgt
  · left
    have h1 : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith
  · exact absurd rfl hnm
  · right
    have h1 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    linarith

private lemma atMost_one_spike_in_ball (x : ℝ) {n m : ℕ}
    (hn : ∃ y ∈ ball x (1 / 8), spikeTerm n y ≠ 0)
    (hm : ∃ z ∈ ball x (1 / 8), spikeTerm m z ≠ 0) : n = m := by
  by_contra hne
  rcases hn with ⟨y, hy_ball, hy_nz⟩
  rcases hm with ⟨z, hz_ball, hz_nz⟩
  have hy_dist : |y - x| < 1 / 8 := by simpa [mem_ball, Real.dist_eq] using hy_ball
  have hz_dist : |z - x| < 1 / 8 := by simpa [mem_ball, Real.dist_eq] using hz_ball
  have hy_rad : |y - spikeCenter n| < 1 / 4 := by
    by_contra hge
    exact hy_nz (spikeTerm_eq_zero_of_quarter_le (not_lt.mp hge))
  have hz_rad : |z - spikeCenter m| < 1 / 4 := by
    by_contra hge
    exact hz_nz (spikeTerm_eq_zero_of_quarter_le (not_lt.mp hge))
  rcases abs_lt.mp hy_dist with ⟨hy1, hy2⟩
  rcases abs_lt.mp hz_dist with ⟨hz1, hz2⟩
  rcases abs_lt.mp hy_rad with ⟨hyn1, hyn2⟩
  rcases abs_lt.mp hz_rad with ⟨hzm1, hzm2⟩
  rcases spikeCenter_sep hne with hsep | hsep <;> linarith

private lemma spikeTerm_eq_zero_of_ne {x : ℝ} {n m : ℕ} (hn : spikeTerm n x ≠ 0) (hmn : m ≠ n) :
    spikeTerm m x = 0 := by
  by_contra hm
  have hx_mem : x ∈ ball x (1 / 8 : ℝ) := mem_ball_self (by norm_num)
  exact hmn (atMost_one_spike_in_ball x ⟨x, hx_mem, hm⟩ ⟨x, hx_mem, hn⟩)

private lemma contDiff_unnormSpikeDensity : ContDiff ℝ (⊤ : ℕ∞) unnormSpikeDensity := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : ∃ n : ℕ, ∃ y ∈ ball x (1 / 8), spikeTerm n y ≠ 0
  · rcases h with ⟨n, hn⟩
    refine (contDiff_spikeTerm n).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 8)] with z hz
    unfold unnormSpikeDensity
    refine tsum_eq_single n fun m hmn ↦ ?_
    by_contra hmz
    exact hmn (atMost_one_spike_in_ball x ⟨z, hz, hmz⟩ hn)
  · push Not at h
    refine (contDiff_const (c := (0 : ℝ))).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 8)] with z hz
    unfold unnormSpikeDensity
    simp [h _ z hz]

private lemma unnormSpikeDensity_nonneg (x : ℝ) : 0 ≤ unnormSpikeDensity x :=
  tsum_nonneg fun n ↦ spikeTerm_nonneg n x

private def spikeSupportIcc (n : ℕ) : Set ℝ :=
  Icc (spikeCenter n - spikeRadius n) (spikeCenter n + spikeRadius n)

private def spikeCoreIcc (n : ℕ) : Set ℝ :=
  Icc (spikeCenter n - spikeRadius n / 2) (spikeCenter n + spikeRadius n / 2)

private lemma measurableSet_spikeSupportIcc (n : ℕ) : MeasurableSet (spikeSupportIcc n) :=
  measurableSet_Icc

private lemma measurableSet_spikeCoreIcc (n : ℕ) : MeasurableSet (spikeCoreIcc n) :=
  measurableSet_Icc

private lemma spikeTerm_eq_zero_of_notMem_supportIcc {n : ℕ} {x : ℝ}
    (hx : x ∉ spikeSupportIcc n) : spikeTerm n x = 0 := by
  apply spikeTerm_eq_zero_of_radius_le
  have hr := spikeRadius_pos n
  rw [spikeSupportIcc, mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with hlt | hgt
  · rw [abs_of_neg (by linarith)]
    linarith
  · rw [abs_of_pos (by linarith)]
    linarith

private lemma abs_le_three_mul_succ_of_mem_supportIcc {n : ℕ} {x : ℝ}
    (hx : x ∈ spikeSupportIcc n) : |x| ≤ 3 * ((n : ℝ) + 1) := by
  rcases mem_Icc.mp hx with ⟨hlo, hhi⟩
  have hrad := spikeRadius_le_quarter n
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hx_nn : 0 ≤ x := by
    unfold spikeCenter at hlo
    linarith
  rw [abs_of_nonneg hx_nn]
  unfold spikeCenter at hhi
  linarith

private lemma integral_mul_spikeTerm_le {n : ℕ} {w : ℝ → ℝ} {B : ℝ}
    (hw_cont : Continuous w) (hB_nn : 0 ≤ B)
    (hw_le : ∀ x ∈ spikeSupportIcc n, w x ≤ B) :
    (∫ x : ℝ, w x * spikeTerm n x) ≤ 2 * B * (spikeHeight n * spikeRadius n) := by
  have hsupp : HasCompactSupport (fun x ↦ w x * spikeTerm n x) :=
    (hasCompactSupport_spikeTerm n).mul_left
  have hcont : Continuous (fun x ↦ w x * spikeTerm n x) :=
    hw_cont.mul (contDiff_spikeTerm n).continuous
  have hint : Integrable (fun x ↦ w x * spikeTerm n x) volume :=
    hcont.integrable_of_hasCompactSupport hsupp
  have hind : (spikeSupportIcc n).indicator (fun x ↦ w x * spikeTerm n x) =
      fun x ↦ w x * spikeTerm n x := by
    ext x
    by_cases hx : x ∈ spikeSupportIcc n
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, spikeTerm_eq_zero_of_notMem_supportIcc hx, mul_zero]
  rw [← hind, integral_indicator (measurableSet_spikeSupportIcc n)]
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ B * spikeHeight n) (spikeSupportIcc n) volume := by
    rw [spikeSupportIcc]
    exact integrableOn_const (by simp)
  have hle_set : (∫ x in spikeSupportIcc n, w x * spikeTerm n x) ≤
      ∫ _ in spikeSupportIcc n, B * spikeHeight n := by
    refine setIntegral_mono_on hint.integrableOn hconst_int (measurableSet_spikeSupportIcc n)
      fun x hx ↦ ?_
    exact mul_le_mul (hw_le x hx) (spikeTerm_le_height n x) (spikeTerm_nonneg n x) hB_nn
  have hvol : volume.real (spikeSupportIcc n) = 2 * spikeRadius n := by
    rw [spikeSupportIcc, Real.volume_real_Icc_of_le (by linarith [spikeRadius_pos n])]
    ring
  calc
    (∫ x in spikeSupportIcc n, w x * spikeTerm n x)
      ≤ ∫ _ in spikeSupportIcc n, B * spikeHeight n := hle_set
    _ = volume.real (spikeSupportIcc n) * (B * spikeHeight n) := by
        rw [setIntegral_const, smul_eq_mul]
    _ = 2 * B * (spikeHeight n * spikeRadius n) := by
        rw [hvol]
        ring

private lemma ofReal_tsum_le_tsum_ofReal {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) :
    ENNReal.ofReal (∑' n, u n) ≤ ∑' n, ENNReal.ofReal (u n) := by
  by_cases hs : Summable u
  · exact (ENNReal.ofReal_tsum_of_nonneg hu hs).le
  · rw [tsum_eq_zero_of_not_summable hs, ENNReal.ofReal_zero]
    exact zero_le

private lemma integrable_of_eq_tsum_nonneg {H : ℝ → ℝ} {F : ℕ → ℝ → ℝ}
    (hH_cont : Continuous H) (hH_eq : ∀ x, H x = ∑' n, F n x)
    (hF_nn : ∀ n x, 0 ≤ F n x) (hF_int : ∀ n, Integrable (F n) volume)
    (hsum : Summable fun n ↦ ∫ x, F n x) :
    Integrable H volume := by
  refine ⟨hH_cont.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hpoint : ∀ x, ‖H x‖ₑ ≤ ∑' n, ENNReal.ofReal (F n x) := by
    intro x
    have hH_nn : 0 ≤ H x := by
      rw [hH_eq x]
      exact tsum_nonneg fun n ↦ hF_nn n x
    rw [Real.eNorm_of_nonneg hH_nn, hH_eq x]
    exact ofReal_tsum_le_tsum_ofReal fun n ↦ hF_nn n x
  have hmeas : ∀ n, AEMeasurable (fun x ↦ ENNReal.ofReal (F n x)) volume := fun n ↦
    ENNReal.measurable_ofReal.comp_aemeasurable (hF_int n).1.aemeasurable
  have hl_eq : ∀ n, (∫⁻ x, ENNReal.ofReal (F n x)) = ENNReal.ofReal (∫ x, F n x) := fun n ↦
    (ofReal_integral_eq_lintegral_ofReal (hF_int n)
      (Filter.Eventually.of_forall (hF_nn n))).symm
  calc
    (∫⁻ x, ‖H x‖ₑ)
      ≤ ∫⁻ x, ∑' n, ENNReal.ofReal (F n x) := lintegral_mono hpoint
    _ = ∑' n, ∫⁻ x, ENNReal.ofReal (F n x) := lintegral_tsum hmeas
    _ = ∑' n, ENNReal.ofReal (∫ x, F n x) := by simp_rw [hl_eq]
    _ = ENNReal.ofReal (∑' n, ∫ x, F n x) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ integral_nonneg (hF_nn n)) hsum).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

private lemma summable_inv_succ_sq :
    Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
  (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)

private lemma integrable_unnormSpikeDensity : Integrable unnormSpikeDensity volume := by
  refine integrable_of_eq_tsum_nonneg contDiff_unnormSpikeDensity.continuous (fun _ ↦ rfl)
    spikeTerm_nonneg
    (fun n ↦ (contDiff_spikeTerm n).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_spikeTerm n)) ?_
  refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg (spikeTerm_nonneg n)) (fun n ↦ ?_)
    (summable_inv_succ_sq.mul_left 2)
  have h1 := integral_mul_spikeTerm_le (n := n) (w := fun _ ↦ 1) (B := 1)
    continuous_const zero_le_one (fun _ _ ↦ le_rfl)
  simp only [one_mul] at h1
  rw [spikeHeight_mul_spikeRadius] at h1
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hpow : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 4 :=
    pow_le_pow_right₀ hn1 (by omega)
  have hinv : 1 / ((n + 1 : ℕ) : ℝ) ^ 4 ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) hpow
  linarith

private lemma integrable_abs_mul_unnormSpikeDensity :
    Integrable (fun x ↦ |x| * unnormSpikeDensity x) volume := by
  refine integrable_of_eq_tsum_nonneg (continuous_abs.mul contDiff_unnormSpikeDensity.continuous)
    (fun x ↦ by unfold unnormSpikeDensity; exact tsum_mul_left.symm)
    (fun n x ↦ mul_nonneg (abs_nonneg x) (spikeTerm_nonneg n x))
    (fun n ↦ (continuous_abs.mul
      (contDiff_spikeTerm n).continuous).integrable_of_hasCompactSupport
      ((hasCompactSupport_spikeTerm n).mul_left)) ?_
  refine Summable.of_nonneg_of_le
    (fun n ↦ integral_nonneg fun x ↦ mul_nonneg (abs_nonneg x) (spikeTerm_nonneg n x))
    (fun n ↦ ?_) (summable_inv_succ_sq.mul_left 6)
  have hB : 0 ≤ 3 * ((n : ℝ) + 1) := by positivity
  have h1 := integral_mul_spikeTerm_le (n := n) (w := fun x ↦ |x|) (B := 3 * ((n : ℝ) + 1))
    continuous_abs hB (fun _ hx ↦ abs_le_three_mul_succ_of_mem_supportIcc hx)
  rw [spikeHeight_mul_spikeRadius] at h1
  have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have halg : 2 * (3 * ((n : ℝ) + 1)) * (1 / ((n + 1 : ℕ) : ℝ) ^ 4) =
      6 * (1 / ((n + 1 : ℕ) : ℝ) ^ 3) := by
    push_cast
    field_simp [hn_ne]
    norm_num
  rw [halg] at h1
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hpow : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 3 :=
    pow_le_pow_right₀ hn1 (by omega)
  have hinv : 1 / ((n + 1 : ℕ) : ℝ) ^ 3 ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) hpow
  linarith

private lemma integrable_sq_mul_unnormSpikeDensity :
    Integrable (fun x ↦ x ^ 2 * unnormSpikeDensity x) volume := by
  refine integrable_of_eq_tsum_nonneg
    ((continuous_pow 2).mul contDiff_unnormSpikeDensity.continuous)
    (fun x ↦ by unfold unnormSpikeDensity; exact tsum_mul_left.symm)
    (fun n x ↦ mul_nonneg (sq_nonneg x) (spikeTerm_nonneg n x))
    (fun n ↦ ((continuous_pow 2).mul
      (contDiff_spikeTerm n).continuous).integrable_of_hasCompactSupport
      ((hasCompactSupport_spikeTerm n).mul_left)) ?_
  refine Summable.of_nonneg_of_le
    (fun n ↦ integral_nonneg fun x ↦ mul_nonneg (sq_nonneg x) (spikeTerm_nonneg n x))
    (fun n ↦ ?_) (summable_inv_succ_sq.mul_left 18)
  have hB : 0 ≤ 9 * ((n : ℝ) + 1) ^ 2 := by positivity
  have h1 := integral_mul_spikeTerm_le (n := n) (w := fun x ↦ x ^ 2)
    (B := 9 * ((n : ℝ) + 1) ^ 2) (continuous_pow 2) hB fun x hx ↦ by
      have habs := abs_le_three_mul_succ_of_mem_supportIcc hx
      have hsq : |x| ^ 2 ≤ (3 * ((n : ℝ) + 1)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg x) habs 2
      nlinarith [sq_abs x]
  rw [spikeHeight_mul_spikeRadius] at h1
  have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have halg : 2 * (9 * ((n : ℝ) + 1) ^ 2) * (1 / ((n + 1 : ℕ) : ℝ) ^ 4) =
      18 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    push_cast
    field_simp [hn_ne]
    norm_num
  rw [halg] at h1
  exact h1

private lemma unnormSpikeDensity_eq_height_of_mem_coreIcc {n : ℕ} {x : ℝ}
    (hx : x ∈ spikeCoreIcc n) : unnormSpikeDensity x = spikeHeight n := by
  have hx_ball : x ∈ closedBall (spikeCenter n) (spikeBump n).rIn := by
    rw [Real.closedBall_eq_Icc]
    exact hx
  have hbump : spikeBump n x = 1 := (spikeBump n).one_of_mem_closedBall hx_ball
  have hterm : spikeTerm n x = spikeHeight n := by
    unfold spikeTerm
    rw [hbump, mul_one]
  have hnz : spikeTerm n x ≠ 0 := by
    rw [hterm]
    exact (spikeHeight_pos n).ne'
  unfold unnormSpikeDensity
  rw [tsum_eq_single n fun m hmn ↦ spikeTerm_eq_zero_of_ne hnz hmn, hterm]

private lemma volume_real_spikeCoreIcc (n : ℕ) :
    volume.real (spikeCoreIcc n) = spikeRadius n := by
  rw [spikeCoreIcc, Real.volume_real_Icc_of_le (by linarith [spikeRadius_pos n])]
  ring

private lemma pairwise_disjoint_spikeCoreIcc : Pairwise (Disjoint on spikeCoreIcc) := by
  intro n m hnm
  rw [Function.onFun, Set.disjoint_left]
  intro x hxn hxm
  rcases mem_Icc.mp hxn with ⟨hn1, hn2⟩
  rcases mem_Icc.mp hxm with ⟨hm1, hm2⟩
  have hrn := spikeRadius_le_quarter n
  have hrm := spikeRadius_le_quarter m
  rcases spikeCenter_sep hnm with hsep | hsep <;> linarith

private lemma integral_unnormSpikeDensity_pos : 0 < ∫ x : ℝ, unnormSpikeDensity x := by
  have hcore_le : (∫ x in spikeCoreIcc 0, unnormSpikeDensity x) ≤
      ∫ x : ℝ, unnormSpikeDensity x :=
    setIntegral_le_integral integrable_unnormSpikeDensity
      (Filter.Eventually.of_forall unnormSpikeDensity_nonneg)
  have hcore_eq : (∫ x in spikeCoreIcc 0, unnormSpikeDensity x) =
      spikeHeight 0 * spikeRadius 0 := by
    have hcongr : EqOn unnormSpikeDensity (fun _ ↦ spikeHeight 0) (spikeCoreIcc 0) :=
      fun _ hx ↦ unnormSpikeDensity_eq_height_of_mem_coreIcc hx
    rw [setIntegral_congr_fun (measurableSet_spikeCoreIcc 0) hcongr, setIntegral_const,
      smul_eq_mul, volume_real_spikeCoreIcc, mul_comm]
  rw [spikeHeight_mul_spikeRadius] at hcore_eq
  norm_num at hcore_eq
  linarith

private lemma not_memLp_two_unnormSpikeDensity : ¬ MemLp unnormSpikeDensity 2 volume := by
  intro hL2
  have hsq : Integrable (fun x ↦ unnormSpikeDensity x ^ 2) volume :=
    (memLp_two_iff_integrable_sq integrable_unnormSpikeDensity.aestronglyMeasurable).mp hL2
  obtain ⟨N, hN⟩ := exists_nat_gt (∫ x : ℝ, unnormSpikeDensity x ^ 2)
  let U : Set ℝ := ⋃ n ∈ Finset.range N, spikeCoreIcc n
  have hU_le : (∫ x in U, unnormSpikeDensity x ^ 2) ≤ ∫ x : ℝ, unnormSpikeDensity x ^ 2 :=
    setIntegral_le_integral hsq (Filter.Eventually.of_forall fun x ↦ sq_nonneg _)
  have hU_eq : (∫ x in U, unnormSpikeDensity x ^ 2) = 4 * (N : ℝ) := by
    rw [integral_biUnion_finset (Finset.range N) (fun n _ ↦ measurableSet_spikeCoreIcc n)
      (fun _ _ _ _ hnm ↦ pairwise_disjoint_spikeCoreIcc hnm) (fun _ _ ↦ hsq.integrableOn)]
    have hterm_eq : ∀ n : ℕ, (∫ x in spikeCoreIcc n, unnormSpikeDensity x ^ 2) = 4 := by
      intro n
      have hcongr : EqOn (fun x ↦ unnormSpikeDensity x ^ 2) (fun _ ↦ spikeHeight n ^ 2)
          (spikeCoreIcc n) := fun x hx ↦ by
        simp [unnormSpikeDensity_eq_height_of_mem_coreIcc hx]
      rw [setIntegral_congr_fun (measurableSet_spikeCoreIcc n) hcongr, setIntegral_const,
        smul_eq_mul, volume_real_spikeCoreIcc, mul_comm, spikeHeight_sq_mul_spikeRadius]
    simp [hterm_eq, mul_comm (4 : ℝ)]
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  linarith

/-- There exists a smooth ($C^\infty$) probability density $f : \mathbb{R} \to \mathbb{R}$ with
finite first and second absolute moments that does not belong to $L^2(\mathbb{R})$. -/
theorem exists_smooth_pdf_finite_first_second_moment_not_memLp_two :
    ∃ f : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) f ∧
      (∀ x : ℝ, 0 ≤ f x) ∧
      Integrable f volume ∧
      (∫ x : ℝ, f x) = 1 ∧
      Integrable (fun x : ℝ ↦ |x| * f x) volume ∧
      Integrable (fun x : ℝ ↦ x ^ 2 * f x) volume ∧
      ¬ MemLp f 2 volume := by
  let Z : ℝ := ∫ y : ℝ, unnormSpikeDensity y
  have hZ_pos : 0 < Z := integral_unnormSpikeDensity_pos
  refine ⟨fun x ↦ Z⁻¹ * unnormSpikeDensity x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.mul contDiff_unnormSpikeDensity
  · intro x
    exact mul_nonneg (inv_nonneg.mpr hZ_pos.le) (unnormSpikeDensity_nonneg x)
  · exact integrable_unnormSpikeDensity.const_mul Z⁻¹
  · rw [integral_const_mul, inv_mul_cancel₀ hZ_pos.ne']
  · have heq : (fun x : ℝ ↦ |x| * (Z⁻¹ * unnormSpikeDensity x)) =
        fun x : ℝ ↦ Z⁻¹ * (|x| * unnormSpikeDensity x) := by
      ext x
      ring
    rw [heq]
    exact integrable_abs_mul_unnormSpikeDensity.const_mul Z⁻¹
  · have heq : (fun x : ℝ ↦ x ^ 2 * (Z⁻¹ * unnormSpikeDensity x)) =
        fun x : ℝ ↦ Z⁻¹ * (x ^ 2 * unnormSpikeDensity x) := by
      ext x
      ring
    rw [heq]
    exact integrable_sq_mul_unnormSpikeDensity.const_mul Z⁻¹
  · intro hf_L2
    have hrec : unnormSpikeDensity = fun x ↦ Z * (Z⁻¹ * unnormSpikeDensity x) := by
      ext x
      rw [← mul_assoc, mul_inv_cancel₀ hZ_pos.ne', one_mul]
    apply not_memLp_two_unnormSpikeDensity
    rw [hrec]
    exact hf_L2.const_mul Z

end SmoothSpikeCounterexample

section StudentTExamples

/-- For $\nu > 0$, the Student-$t(\nu)$ probability density attains its global maximum at $0$:
`studentTPDFReal ν x ≤ studentTPDFReal ν 0` for all $x \in \mathbb{R}$. -/
theorem studentTPDFReal_le_at_zero {ν : ℝ} (hν : 0 < ν) (x : ℝ) :
    studentTPDFReal ν x ≤ studentTPDFReal ν 0 := by
  rw [studentTPDFReal_of_pos hν x, studentTPDFReal_of_pos hν 0]
  have h0 : (1 : ℝ) + 0 ^ 2 / ν = 1 := by ring
  rw [h0, Real.one_rpow, mul_one]
  have hbase : (1 : ℝ) ≤ 1 + x ^ 2 / ν := by
    have hsq : 0 ≤ x ^ 2 / ν := div_nonneg (sq_nonneg x) hν.le
    linarith
  have hrpow : (1 + x ^ 2 / ν) ^ (-((ν + 1) / 2)) ≤ 1 := by
    have hexp : -((ν + 1) / 2) ≤ 0 := by linarith
    have h := Real.rpow_le_rpow_of_nonpos zero_lt_one hbase hexp
    rwa [Real.one_rpow] at h
  exact mul_le_of_le_one_right (studentT_const_pos hν).le hrpow

/-- Every one-dimensional Student-$t(\nu)$ probability density with $\nu > 0$ belongs to
$L^2(\mathbb{R})$. -/
theorem memLp_two_studentTPDFReal {ν : ℝ} (hν : 0 < ν) :
    MemLp (studentTPDFReal ν) 2 volume :=
  memLp_two_of_bounded_integrable (integrable_studentTPDFReal ν)
    (studentTPDFReal_nonneg ν) (studentTPDFReal_le_at_zero hν)

/-- For $\nu > 0$ and $1 < p < 2\nu + 1$, the weighted square of the Student-$t(\nu)$ density
satisfies $\int_{\mathbb{R}} |x|^p f_\nu(x)^2\,dx < \infty$. -/
theorem integrable_abs_rpow_mul_studentTPDFReal_sq {ν p : ℝ} (hν : 0 < ν) (hp1 : 1 < p)
    (hp2 : p < 2 * ν + 1) :
    Integrable (fun x : ℝ ↦ |x| ^ p * (studentTPDFReal ν x) ^ 2) volume := by
  let K : ℝ := Real.Gamma ((ν + 1) / 2) / (√(ν * π) * Real.Gamma (ν / 2))
  let M : ℝ := max 1 ν
  have hM1 : 1 ≤ M := le_max_left 1 ν
  have hMν : ν ≤ M := le_max_right 1 ν
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  let C : ℝ := K ^ 2 * ((2 * M)⁻¹) ^ (-(ν + 1))
  have hr : (Module.finrank ℝ ℝ : ℝ) < 2 * ν + 2 - p := by
    rw [Module.finrank_self]
    push_cast
    linarith
  have hdom : Integrable (fun x : ℝ ↦ C * (1 + ‖x‖) ^ (-(2 * ν + 2 - p))) volume :=
    (integrable_one_add_norm hr).const_mul C
  have hmeas_pow : Measurable fun x : ℝ ↦ |x| ^ p :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).measurable
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ |x| ^ p * (studentTPDFReal ν x) ^ 2) volume :=
    hmeas_pow.aestronglyMeasurable.mul
      ((measurable_studentTPDFReal ν).aestronglyMeasurable.pow 2)
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  have hp0 : 0 ≤ p := by linarith
  have hnn : 0 ≤ |x| ^ p * (studentTPDFReal ν x) ^ 2 :=
    mul_nonneg (Real.rpow_nonneg (abs_nonneg x) p) (sq_nonneg _)
  rw [Real.norm_of_nonneg hnn]
  have h1x_pos : 0 < 1 + |x| := by positivity
  have hsq_le : (1 + |x|) ^ 2 ≤ 2 * M * (1 + x ^ 2 / ν) := by
    have hquad : (1 + |x|) ^ 2 ≤ 2 * (1 + x ^ 2) := by
      nlinarith [sq_nonneg (1 - |x|), sq_abs x]
    have hscale : 1 + x ^ 2 ≤ M * (1 + x ^ 2 / ν) := by
      have hx2 : x ^ 2 = ν * (x ^ 2 / ν) := by field_simp [hν.ne']
      have hdiv_nn : 0 ≤ x ^ 2 / ν := div_nonneg (sq_nonneg x) hν.le
      nlinarith
    nlinarith
  have hlow_pos : 0 < (2 * M)⁻¹ * (1 + |x|) ^ 2 := by positivity
  have hlow_le : (2 * M)⁻¹ * (1 + |x|) ^ 2 ≤ 1 + x ^ 2 / ν := by
    have h2M_pos : 0 < 2 * M := by positivity
    exact (inv_mul_le_iff₀ h2M_pos).mpr hsq_le
  have hrpow_le : (1 + x ^ 2 / ν) ^ (-(ν + 1)) ≤
      ((2 * M)⁻¹) ^ (-(ν + 1)) * (1 + |x|) ^ (2 * -(ν + 1)) := by
    calc
      (1 + x ^ 2 / ν) ^ (-(ν + 1))
        ≤ ((2 * M)⁻¹ * (1 + |x|) ^ 2) ^ (-(ν + 1)) :=
          Real.rpow_le_rpow_of_nonpos hlow_pos hlow_le (by linarith)
      _ = ((2 * M)⁻¹) ^ (-(ν + 1)) * ((1 + |x|) ^ 2) ^ (-(ν + 1)) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = ((2 * M)⁻¹) ^ (-(ν + 1)) * (1 + |x|) ^ (2 * -(ν + 1)) := by
          rw [← Real.rpow_two (1 + |x|), ← Real.rpow_mul h1x_pos.le]
  have hpdf_sq : (studentTPDFReal ν x) ^ 2 = K ^ 2 * (1 + x ^ 2 / ν) ^ (-(ν + 1)) := by
    rw [studentTPDFReal_of_pos hν x, mul_pow]
    congr 1
    rw [← Real.rpow_two ((1 + x ^ 2 / ν) ^ (-((ν + 1) / 2))),
      ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  have habs_le : |x| ^ p ≤ (1 + |x|) ^ p :=
    Real.rpow_le_rpow (abs_nonneg x) (by linarith) hp0
  calc
    |x| ^ p * (studentTPDFReal ν x) ^ 2
      = |x| ^ p * (K ^ 2 * (1 + x ^ 2 / ν) ^ (-(ν + 1))) := by rw [hpdf_sq]
    _ ≤ (1 + |x|) ^ p *
          (K ^ 2 * (((2 * M)⁻¹) ^ (-(ν + 1)) * (1 + |x|) ^ (2 * -(ν + 1)))) := by
        refine mul_le_mul habs_le (mul_le_mul_of_nonneg_left hrpow_le (sq_nonneg K))
          (mul_nonneg (sq_nonneg K) (by positivity)) (by positivity)
    _ = C * ((1 + |x|) ^ p * (1 + |x|) ^ (2 * -(ν + 1))) := by
        dsimp [C]
        ring
    _ = C * (1 + |x|) ^ (p + 2 * -(ν + 1)) := by
        rw [← Real.rpow_add h1x_pos]
    _ = C * (1 + ‖x‖) ^ (-(2 * ν + 2 - p)) := by
        rw [Real.norm_eq_abs]
        congr 2
        ring

/-- Every one-dimensional Student-$t(\nu)$ probability density with $\nu > 0$ is
COS-admissible. -/
theorem isCosAdmissible1D_studentTPDFReal {ν : ℝ} (hν : 0 < ν) :
    IsCosAdmissible1D (studentTPDFReal ν) :=
  isCosAdmissible1D_of_moment_bound (p := 1 + ν) (by linarith)
    (integrable_studentTPDFReal ν) (memLp_two_studentTPDFReal hν)
    (integrable_abs_rpow_mul_studentTPDFReal_sq hν (by linarith) (by linarith))

/-- Polynomial tail-energy decay $B(L) = O(L^{-p})$ for the Student-$t(\nu)$ density whenever
$\nu > 0$ and $1 < p < 2\nu + 1$. -/
theorem cosTailEnergy1D_studentTPDFReal_isBigO {ν p : ℝ} (hν : 0 < ν) (hp1 : 1 < p)
    (hp2 : p < 2 * ν + 1) :
    cosTailEnergy1D (studentTPDFReal ν) =O[atTop] fun L : ℝ ↦ L ^ (-p) :=
  cosTailEnergy1D_isBigO_rpow_neg hp1 (integrable_studentTPDFReal ν)
    (memLp_two_studentTPDFReal hν) (integrable_abs_rpow_mul_studentTPDFReal_sq hν hp1 hp2)

/-- Asymptotic $L^2(\mathbb{R})$ convergence of the truncated COS approximation to the
Student-$t(\nu)$ density for every $\nu > 0$. -/
theorem cosApproxTrunc_studentTPDFReal_tendsto_L2 {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun L : ℝ ↦
        Filter.limsup (fun N : ℕ ↦
          Real.sqrt (∫ x : ℝ,
            (studentTPDFReal ν x - cosApproxTrunc (studentTPDFReal ν) (-L) L N x) ^ 2))
          atTop)
      atTop (𝓝 0) :=
  cosApproxTrunc_tendsto_L2_of_isCosAdmissible1D (integrable_studentTPDFReal ν)
    (memLp_two_studentTPDFReal hν) (isCosAdmissible1D_studentTPDFReal hν)

/-- Companion `MeasureTheory.eLpNorm` formulation of asymptotic $L^2(\mathbb{R})$ COS convergence
for the Student-$t(\nu)$ density across all $\nu > 0$. -/
theorem cosApproxTrunc_studentTPDFReal_tendsto_eLpNorm_two {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun L : ℝ ↦
        Filter.limsup (fun N : ℕ ↦
          (eLpNorm (fun x ↦
            studentTPDFReal ν x - cosApproxTrunc (studentTPDFReal ν) (-L) L N x)
            2 volume).toReal) atTop)
      atTop (𝓝 0) :=
  cosApproxTrunc_tendsto_eLpNorm_two_of_isCosAdmissible1D (integrable_studentTPDFReal ν)
    (memLp_two_studentTPDFReal hν) (isCosAdmissible1D_studentTPDFReal hν)

/-- For heavy-tailed Student-$t(\nu)$ densities with $0 < \nu \le 1/2$, the $p = 2$ weighted
square-integrability condition $\int_{\mathbb{R}} |x|^2 f_\nu(x)^2\,dx < \infty$ fails. -/
theorem not_integrable_sq_mul_studentTPDFReal_sq_of_le_half {ν : ℝ} (hν : 0 < ν)
    (hν_le : ν ≤ 1 / 2) :
    ¬ Integrable (fun x : ℝ ↦ |x| ^ (2 : ℝ) * (studentTPDFReal ν x) ^ 2) volume := by
  intro hint
  have hint_s : IntegrableOn (fun x : ℝ ↦ |x| ^ (2 : ℝ) * (studentTPDFReal ν x) ^ 2)
      (Ioi (√ν)) volume := hint.integrableOn
  let K : ℝ := Real.Gamma ((ν + 1) / 2) / (√(ν * π) * Real.Gamma (ν / 2))
  have hK_pos : 0 < K := studentT_const_pos hν
  let c : ℝ := K ^ 2 * (2 / ν) ^ (-(ν + 1))
  have hc_pos : 0 < c := by positivity
  have hsqrt_pos : 0 < √ν := Real.sqrt_pos.mpr hν
  have hmeas_s : AEStronglyMeasurable (fun x : ℝ ↦ x ^ (-2 * ν))
      (volume.restrict (Ioi (√ν))) := by
    refine (ContinuousOn.rpow_const continuousOn_id fun x hx ↦
      Or.inl (ne_of_gt (hsqrt_pos.trans hx))).aestronglyMeasurable measurableSet_Ioi
  have hrpow_int : IntegrableOn (fun x : ℝ ↦ x ^ (-2 * ν)) (Ioi (√ν)) volume := by
    refine (hint_s.const_mul c⁻¹).mono' hmeas_s ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_pos : 0 < x := hsqrt_pos.trans hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
    have hx_sq : ν < x ^ 2 := by
      have hsq := mul_self_lt_mul_self hsqrt_pos.le hx
      rwa [Real.mul_self_sqrt hν.le, ← sq] at hsq
    have h1_lt : 1 < x ^ 2 / ν := (lt_div_iff₀ hν).mpr (by linarith)
    have hup : 1 + x ^ 2 / ν ≤ (2 / ν) * x ^ 2 := by
      have hdiv : 2 * (x ^ 2 / ν) = (2 / ν) * x ^ 2 := by ring
      linarith
    have hrpow_ge : ((2 / ν) * x ^ 2) ^ (-(ν + 1)) ≤ (1 + x ^ 2 / ν) ^ (-(ν + 1)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hup (by linarith)
    have hrpow_eq : ((2 / ν) * x ^ 2) ^ (-(ν + 1)) =
        (2 / ν) ^ (-(ν + 1)) * x ^ (2 * -(ν + 1)) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_two x,
        ← Real.rpow_mul hx_pos.le]
    have hpdf_sq : (studentTPDFReal ν x) ^ 2 = K ^ 2 * (1 + x ^ 2 / ν) ^ (-(ν + 1)) := by
      rw [studentTPDFReal_of_pos hν x, mul_pow]
      congr 1
      rw [← Real.rpow_two ((1 + x ^ 2 / ν) ^ (-((ν + 1) / 2))),
        ← Real.rpow_mul (by positivity)]
      congr 1
      ring
    have hlow : c * x ^ (-2 * ν) ≤ |x| ^ (2 : ℝ) * (studentTPDFReal ν x) ^ 2 := by
      calc
        c * x ^ (-2 * ν)
          = K ^ 2 * (2 / ν) ^ (-(ν + 1)) * (x ^ (2 : ℝ) * x ^ (2 * -(ν + 1))) := by
            dsimp [c]
            rw [← Real.rpow_add hx_pos]
            ring_nf
        _ = x ^ (2 : ℝ) * (K ^ 2 * ((2 / ν) ^ (-(ν + 1)) * x ^ (2 * -(ν + 1)))) := by ring
        _ = |x| ^ (2 : ℝ) * (K ^ 2 * ((2 / ν) * x ^ 2) ^ (-(ν + 1))) := by
            rw [abs_of_pos hx_pos, hrpow_eq]
        _ ≤ |x| ^ (2 : ℝ) * (K ^ 2 * (1 + x ^ 2 / ν) ^ (-(ν + 1))) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hrpow_ge (sq_nonneg K)) (by positivity)
        _ = |x| ^ (2 : ℝ) * (studentTPDFReal ν x) ^ 2 := by rw [hpdf_sq]
    exact (le_inv_mul_iff₀ hc_pos).mpr hlow
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := √ν) (s := -2 * ν) (by linarith) hrpow_int

/-- For heavy-tailed Student-$t(\nu)$ densities with $0 < \nu \le 1/2$, the $p = 2$ weighted $L^2$
condition $|x| f_\nu \in L^2(\mathbb{R})$ fails. -/
theorem not_memLp_two_mul_studentTPDFReal_of_le_half {ν : ℝ} (hν : 0 < ν)
    (hν_le : ν ≤ 1 / 2) :
    ¬ MemLp (fun x : ℝ ↦ |x| * studentTPDFReal ν x) 2 volume := by
  intro hm
  have hsq : Integrable (fun x : ℝ ↦ (|x| * studentTPDFReal ν x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm
  have heq : (fun x : ℝ ↦ (|x| * studentTPDFReal ν x) ^ 2) =
      fun x : ℝ ↦ |x| ^ (2 : ℝ) * (studentTPDFReal ν x) ^ 2 := by
    ext x
    rw [mul_pow, ← Real.rpow_two]
  rw [heq] at hsq
  exact not_integrable_sq_mul_studentTPDFReal_sq_of_le_half hν hν_le hsq

end StudentTExamples

end Papers.arxiv_2512_02745
