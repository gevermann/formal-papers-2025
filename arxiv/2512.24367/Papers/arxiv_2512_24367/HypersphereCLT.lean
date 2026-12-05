module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Alonso-Gutiérrez, Javier Martín
   Goñi, Joscha Prochno, "Limit theorems for the distance between two random points in
   $l_p^n$-balls", arXiv:2512.24367, https://arxiv.org/abs/2512.24367v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2512_24367.HypersphereCDF
public import Papers.arxiv_2512_24367.HypersphereMoments
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2512_24367.Defs
public import Papers.arxiv_2512_24367.GeneralizedGaussian
public import Papers.arxiv_2512_24367.Preliminaries
public import Papers.arxiv_2512_24367.SchechtmanZinn

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.Distributions.Scheffe
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Gamma.Beta
import TauCeti.Probability.Distributions.Gaussian.ChiSquared


/-!
# Hammersley Central Limit Theorem on Euclidean Spheres

Scheffé uniform convergence over Borel sets (`UniformIntegrabTheorem`) and Hammersley uncentered
and standardized central limit theorems (`Thm:CLThypersphere`) for the Euclidean distance between
two independent uniform points on $S^{n+1}$ (`20261026_distance.tex`, Section 3, lines 551–567
and 696–806).

## Main declarations

- `Papers.arxiv_2512_24367.uniform_tendsto_setIntegral_of_tendsto_ae`.
- `Papers.arxiv_2512_24367.clt_hypersphere_uncentered`,
  `Papers.arxiv_2512_24367.clt_hypersphere_standardized`.

## Source correspondence

- `20261026_distance.tex` (`arXiv:2512.24367v2`):
  - Section 3, Theorem `UniformIntegrabTheorem` (lines 696–714):
    `uniform_tendsto_setIntegral_of_tendsto_ae`.
  - Section 3, Theorem `Thm:CLThypersphere` (lines 551–567 and 718–806):
    `clt_hypersphere_uncentered`, `clt_hypersphere_standardized`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2512_24367

/-! ### 4. Scheffé's Uniform Convergence over Borel Sets (`UniformIntegrabTheorem`) -/

/-- Scheffé's theorem on uniform convergence of integrals over all Borel sets
(Theorem `UniformIntegrabTheorem`, `20261026_distance.tex`, lines 696–714): if a sequence of
probability densities $(p_n)$ on $\mathbb{R}$ converges almost everywhere to a probability
density $p_0$, then $\sup_{S \in \mathcal{B}(\mathbb{R})} |\int_S p_n - \int_S p_0| \to 0$. -/
theorem uniform_tendsto_setIntegral_of_tendsto_ae {p : ℕ → ℝ → ℝ} {p₀ : ℝ → ℝ}
    (hp : ∀ n, Integrable (p n) volume) (hp₀ : Integrable p₀ volume)
    (hp_nn : ∀ n, 0 ≤ᵐ[volume] p n) (hp₀_nn : 0 ≤ᵐ[volume] p₀)
    (hp_one : ∀ n, ∫ x, p n x = 1) (hp₀_one : ∫ x, p₀ x = 1)
    (hlim : ∀ᵐ x, Tendsto (fun n ↦ p n x) atTop (nhds (p₀ x))) :
    Tendsto (fun n ↦ sSup (Set.range fun S : Set ℝ ↦
        @ite ℝ (MeasurableSet S) (Classical.propDecidable _)
          |(∫ x in S, p n x) - ∫ x in S, p₀ x| 0))
      atTop (nhds 0) := by
  classical
  have hL1 : Tendsto (fun n ↦ ∫ x, |p n x - p₀ x|) atTop (nhds 0) := by
    refine MeasureTheory.tendsto_integral_abs_sub_of_tendsto_ae hp hp₀ hp_nn hp₀_nn hlim ?_
    simp_rw [hp_one, hp₀_one]
    exact tendsto_const_nhds
  refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) hL1
  · refine le_csSup (⟨∫ x, |p n x - p₀ x|, ?_⟩) ⟨∅, by simp⟩
    rintro _ ⟨S, rfl⟩
    dsimp only
    split_ifs with hS
    · rw [← integral_sub (hp n).integrableOn hp₀.integrableOn]
      exact (norm_integral_le_integral_norm _).trans
        (setIntegral_le_integral ((hp n).sub hp₀).norm (ae_of_all _ fun _ ↦ abs_nonneg _))
    · exact integral_nonneg fun _ ↦ abs_nonneg _
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨S, rfl⟩
    dsimp only
    split_ifs with hS
    · rw [← integral_sub (hp n).integrableOn hp₀.integrableOn]
      exact (norm_integral_le_integral_norm _).trans
        (setIntegral_le_integral ((hp n).sub hp₀).norm (ae_of_all _ fun _ ↦ abs_nonneg _))
    · exact integral_nonneg fun _ ↦ abs_nonneg _

/-! ### 5. Hammersley's Central Limit Theorem on Hyperspheres (`Thm:CLThypersphere`) -/

private lemma tendsto_norm_gamma_ratio_sqrt :
    Tendsto (fun n : ℕ ↦
        (Real.Gamma ((n + 2 : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma ((n + 1 : ℝ) / 2))) /
          Real.sqrt (n + 2 : ℝ))
      atTop (nhds (1 / Real.sqrt (2 * Real.pi))) := by
  let R : ℕ → ℝ := fun n ↦
    (Real.Gamma ((n + 2 : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma ((n + 1 : ℝ) / 2))) /
      Real.sqrt (n + 2 : ℝ)
  have hS0 : Tendsto (fun k : ℕ ↦ Real.log (Stirling.stirlingSeq k / Real.sqrt Real.pi))
      atTop (nhds 0) := by
    have h1 := Stirling.tendsto_stirlingSeq_sqrt_pi.div_const (Real.sqrt Real.pi)
    rw [div_self (Real.sqrt_ne_zero'.mpr Real.pi_pos)] at h1
    have h2 := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    rw [Real.log_one] at h2
    exact h2
  have hlog2 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have _hlog8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]; norm_num
  have hlog_lim : Tendsto (fun n : ℕ ↦ Real.log (R n)) atTop
      (nhds (Real.log (1 / Real.sqrt (2 * Real.pi)))) := by
    have htarget : Real.log (1 / Real.sqrt (2 * Real.pi)) =
        -(1 / 2) * Real.log Real.pi - (1 / 2) * Real.log 2 := by
      rw [one_div, Real.log_inv, Real.log_sqrt (by positivity),
        Real.log_mul two_ne_zero Real.pi_pos.ne']
      ring
    have heven : Tendsto (fun m : ℕ ↦ Real.log (R (2 * m))) atTop
        (nhds (-(1 / 2) * Real.log Real.pi - (1 / 2) * Real.log 2)) := by
      have hlog_eq : ∀ m : ℕ, 1 ≤ m →
          Real.log (R (2 * m)) =
            2 * Real.log (Stirling.stirlingSeq m / Real.sqrt Real.pi) -
            Real.log (Stirling.stirlingSeq (2 * m) / Real.sqrt Real.pi) -
            1 / 2 * Real.log Real.pi + 1 / 2 * Real.log ((m : ℝ) / (2 * (m : ℝ) + 2)) := by
        intro m hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        have hG1 : Real.Gamma ((((2 * m : ℕ) : ℝ) + 2) / 2) = (m.factorial : ℝ) := by
          have harg : (((2 * m : ℕ) : ℝ) + 2) / 2 = (m : ℝ) + 1 := by push_cast; ring
          rw [harg, Real.Gamma_nat_eq_factorial]
        have hG2 : Real.Gamma ((((2 * m : ℕ) : ℝ) + 1) / 2) =
            ((2 * m).factorial : ℝ) * Real.sqrt Real.pi / ((4 : ℝ) ^ m * (m.factorial : ℝ)) := by
          have harg : (((2 * m : ℕ) : ℝ) + 1) / 2 = (m : ℝ) + 1 / 2 := by push_cast; ring
          rw [harg, Real.Gamma_nat_add_half_eq_factorial]
        dsimp only [R]
        rw [hG1, hG2, Real.log_div (by positivity) (by positivity),
          Real.log_div (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_div (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_sqrt Real.pi_pos.le, Real.log_sqrt (by positivity),
          log_factorial_eq_stirling hm, log_factorial_eq_stirling (by omega : 1 ≤ 2 * m),
          Real.log_div hm_pos.ne' (by positivity)]
        have h2m : Real.log (2 * (m : ℝ)) = Real.log 2 + Real.log (m : ℝ) :=
          Real.log_mul two_ne_zero hm_pos.ne'
        have h4m : Real.log (2 * (2 * (m : ℝ))) = 2 * Real.log 2 + Real.log (m : ℝ) := by
          have heq : 2 * (2 * (m : ℝ)) = 4 * (m : ℝ) := by ring
          rw [heq, Real.log_mul (by norm_num) hm_pos.ne', hlog2]
        push_cast
        rw [hlog2, h2m, h4m]
        ring
      have hsub2m : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
        Filter.tendsto_atTop_mono (fun m : ℕ ↦ (by omega : m ≤ 2 * m)) tendsto_id
      have hrat : Tendsto (fun m : ℕ ↦ (m : ℝ) / (2 * (m : ℝ) + 2)) atTop (nhds (1 / 2)) := by
        have heq : ∀ᶠ m : ℕ in atTop,
            (m : ℝ) / (2 * (m : ℝ) + 2) = 1 / (2 + 2 / (m : ℝ)) := by
          filter_upwards [eventually_ge_atTop 1] with m hm
          have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
          field_simp [hm_pos.ne']
        refine Tendsto.congr' (EventuallyEq.symm heq) ?_
        have h0 : Tendsto (fun m : ℕ ↦ (2 : ℝ) / (m : ℝ)) atTop (nhds 0) := by
          simpa [div_eq_mul_inv] using
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop).const_mul
              (2 : ℝ)
        convert tendsto_const_nhds.div ((tendsto_const_nhds (x := (2 : ℝ))).add h0)
          (by norm_num : (2 : ℝ) + 0 ≠ 0) using 2
        norm_num
      have hcomb : ∀ᶠ m : ℕ in atTop,
          Real.log (R (2 * m)) =
            2 * Real.log (Stirling.stirlingSeq m / Real.sqrt Real.pi) -
            Real.log (Stirling.stirlingSeq (2 * m) / Real.sqrt Real.pi) -
            1 / 2 * Real.log Real.pi + 1 / 2 * Real.log ((m : ℝ) / (2 * (m : ℝ) + 2)) :=
        (eventually_ge_atTop 1).mono hlog_eq
      refine Tendsto.congr' (EventuallyEq.symm hcomb) ?_
      have hlim := (((hS0.const_mul 2).sub (hS0.comp hsub2m)).sub_const
        (1 / 2 * Real.log Real.pi)).add
        (((Real.continuousAt_log (by norm_num : (1 / 2 : ℝ) ≠ 0)).tendsto.comp hrat).const_mul
          (1 / 2 : ℝ))
      convert hlim using 2 with m
      · dsimp only [Function.comp_apply]
      · rw [one_div, Real.log_inv]; ring
    have hodd : Tendsto (fun m : ℕ ↦ Real.log (R (2 * m + 1))) atTop
        (nhds (-(1 / 2) * Real.log Real.pi - (1 / 2) * Real.log 2)) := by
      have hlog_eq : ∀ m : ℕ,
          Real.log (R (2 * m + 1)) =
            Real.log (Stirling.stirlingSeq (2 * m + 2) / Real.sqrt Real.pi) -
            2 * Real.log (Stirling.stirlingSeq (m + 1) / Real.sqrt Real.pi) -
            1 / 2 * Real.log Real.pi +
            1 / 2 * Real.log (((m : ℝ) + 1) / (2 * (m : ℝ) + 3)) := by
        intro m
        have hM_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hG1 : Real.Gamma ((((2 * m + 1 : ℕ) : ℝ) + 2) / 2) =
            ((2 * m + 2).factorial : ℝ) * Real.sqrt Real.pi /
              ((4 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ)) := by
          have harg : (((2 * m + 1 : ℕ) : ℝ) + 2) / 2 = ((m + 1 : ℕ) : ℝ) + 1 / 2 := by
            push_cast; ring
          rw [harg, Real.Gamma_nat_add_half_eq_factorial, show 2 * (m + 1) = 2 * m + 2 by omega]
        have hG2 : Real.Gamma ((((2 * m + 1 : ℕ) : ℝ) + 1) / 2) =
            ((m + 1).factorial : ℝ) / ((m : ℝ) + 1) := by
          have harg : (((2 * m + 1 : ℕ) : ℝ) + 1) / 2 = (m : ℝ) + 1 := by push_cast; ring
          rw [harg, Real.Gamma_nat_eq_factorial, Nat.factorial_succ, Nat.cast_mul]
          push_cast
          field_simp [hM_pos.ne']
        dsimp only [R]
        rw [hG1, hG2, Real.log_div (by positivity) (by positivity),
          Real.log_div (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_div (by positivity) (by positivity),
          Real.log_div (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_sqrt Real.pi_pos.le, Real.log_sqrt (by positivity),
          log_factorial_eq_stirling (by omega : 1 ≤ m + 1),
          log_factorial_eq_stirling (by omega : 1 ≤ 2 * m + 2),
          Real.log_div hM_pos.ne' (by positivity)]
        have h2M : Real.log (2 * ((m : ℝ) + 1)) = Real.log 2 + Real.log ((m : ℝ) + 1) :=
          Real.log_mul two_ne_zero hM_pos.ne'
        have h4M : Real.log (2 * (2 * (m : ℝ) + 2)) =
            2 * Real.log 2 + Real.log ((m : ℝ) + 1) := by
          have heq : 2 * (2 * (m : ℝ) + 2) = 4 * ((m : ℝ) + 1) := by ring
          rw [heq, Real.log_mul (by norm_num) hM_pos.ne', hlog2]
        have h2M' : Real.log (2 * (m : ℝ) + 2) = Real.log 2 + Real.log ((m : ℝ) + 1) := by
          have heq : 2 * (m : ℝ) + 2 = 2 * ((m : ℝ) + 1) := by ring
          rw [heq, Real.log_mul two_ne_zero hM_pos.ne']
        push_cast
        rw [hlog2, h2M, h4M, h2M']
        ring
      simp_rw [hlog_eq]
      have hsub1 : Tendsto (fun m : ℕ ↦ 2 * m + 2) atTop atTop :=
        Filter.tendsto_atTop_mono (fun m : ℕ ↦ (by omega : m ≤ 2 * m + 2)) tendsto_id
      have hsub2 : Tendsto (fun m : ℕ ↦ m + 1) atTop atTop :=
        Filter.tendsto_atTop_mono (fun m : ℕ ↦ (by omega : m ≤ m + 1)) tendsto_id
      have hrat : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) / (2 * (m : ℝ) + 3)) atTop (nhds (1 / 2)) := by
        have heq : ∀ m : ℕ, ((m : ℝ) + 1) / (2 * (m : ℝ) + 3) =
            1 / (2 + 1 / ((m : ℝ) + 1)) := by
          intro m; field_simp [(by positivity : (0 : ℝ) < (m : ℝ) + 1).ne']; ring
        simp_rw [heq]
        have h0 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        convert tendsto_const_nhds.div ((tendsto_const_nhds (x := (2 : ℝ))).add h0)
          (by norm_num : (2 : ℝ) + 0 ≠ 0) using 2
        norm_num
      have hlim := (((hS0.comp hsub1).sub ((hS0.comp hsub2).const_mul 2)).sub_const
        (1 / 2 * Real.log Real.pi)).add
        (((Real.continuousAt_log (by norm_num : (1 / 2 : ℝ) ≠ 0)).tendsto.comp hrat).const_mul
          (1 / 2 : ℝ))
      convert hlim using 2 with m
      · dsimp only [Function.comp_apply]
      · rw [one_div, Real.log_inv]; ring
    rw [← htarget] at heven hodd
    rw [Metric.tendsto_atTop] at heven hodd ⊢
    intro ε hε
    obtain ⟨M₁, hM₁⟩ := heven ε hε
    obtain ⟨M₂, hM₂⟩ := hodd ε hε
    refine ⟨2 * max M₁ M₂ + 2, fun n hn ↦ ?_⟩
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show m + m = 2 * m by omega]; exact hM₁ m (by omega)
    · exact hM₂ m (by omega)
  have hexp := Real.continuous_exp.tendsto (Real.log (1 / Real.sqrt (2 * Real.pi))) |>.comp hlog_lim
  rw [Real.exp_log (one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity)))] at hexp
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with n _
  have hR_pos : 0 < R n := by dsimp only [R]; positivity
  rw [Function.comp_apply, Real.exp_log hR_pos]

private noncomputable def sphereNormDensity (n : ℕ) (y : ℝ) : ℝ :=
  let d : ℝ := (n + 2 : ℝ)
  let C : ℝ := Real.Gamma (d / 2) / (Real.sqrt Real.pi * Real.Gamma ((n + 1 : ℝ) / 2))
  Set.indicator (Set.Ioo (-Real.sqrt d) (Real.sqrt d))
    (fun z ↦ (C / Real.sqrt d) * (1 - z ^ 2 / d) ^ ((d - 3) / 2)) y

private lemma sphereNormDensity_nonneg (n : ℕ) (y : ℝ) : 0 ≤ sphereNormDensity n y := by
  dsimp only [sphereNormDensity]
  by_cases hy : y ∈ Set.Ioo (-Real.sqrt (n + 2 : ℝ)) (Real.sqrt (n + 2 : ℝ))
  · rw [Set.indicator_of_mem hy]
    have hd : (0 : ℝ) < (n + 2 : ℝ) := by positivity
    have hy2 : y ^ 2 < (n + 2 : ℝ) := by
      have habs : |y| < Real.sqrt (n + 2 : ℝ) := abs_lt.mpr hy
      calc y ^ 2 = |y| ^ 2 := (sq_abs y).symm
        _ < Real.sqrt (n + 2 : ℝ) ^ 2 := sq_lt_sq.mpr (by simpa [abs_of_pos (Real.sqrt_pos.mpr hd)])
        _ = (n + 2 : ℝ) := Real.sq_sqrt hd.le
    have h1y : 0 ≤ 1 - y ^ 2 / (n + 2 : ℝ) := sub_nonneg.mpr ((div_le_one hd).mpr hy2.le)
    exact mul_nonneg (by positivity) (Real.rpow_nonneg h1y _)
  · rw [Set.indicator_of_notMem hy]

private lemma integrable_and_integral_sphereNormDensity (n : ℕ) :
    Integrable (sphereNormDensity n) volume ∧ ∫ y, sphereNormDensity n y = 1 := by
  let d : ℝ := (n + 2 : ℝ)
  have hd : 0 < d := by positivity
  let s : ℝ := Real.sqrt d
  have hs : 0 < s := Real.sqrt_pos.mpr hd
  let C : ℝ := Real.Gamma (d / 2) / (Real.sqrt Real.pi * Real.Gamma ((n + 1 : ℝ) / 2))
  have hC : 0 < C := by dsimp only [C]; positivity
  let f : ℝ → ℝ := fun z ↦ (C / s) * (1 - z ^ 2 / d) ^ ((d - 3) / 2)
  have himg : (fun x : ℝ ↦ s * x) '' Set.Ioo (-1 : ℝ) 1 = Set.Ioo (-s) s := by
    ext y; simp only [Set.mem_image, Set.mem_Ioo]
    refine ⟨fun ⟨x, ⟨hx1, hx2⟩, hxy⟩ ↦ hxy ▸ ⟨by nlinarith, by nlinarith⟩, fun ⟨_hy1, _hy2⟩ ↦
      ⟨y / s, ⟨(lt_div_iff₀' hs).mpr (by linarith), (div_lt_iff₀' hs).mpr (by linarith)⟩,
        mul_div_cancel₀ y hs.ne'⟩⟩
  have hinj : Set.InjOn (fun x : ℝ ↦ s * x) (Set.Ioo (-1 : ℝ) 1) :=
    fun x _ y _ hxy ↦ mul_left_cancel₀ hs.ne' hxy
  have hderiv : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivWithinAt (fun t : ℝ ↦ s * t) s (Set.Ioo (-1) 1) x :=
    fun x _ ↦ by simpa using ((hasDerivAt_id x).const_mul s).hasDerivWithinAt
  have hbase_int : IntegrableOn (fun x : ℝ ↦ C * (1 - x ^ 2) ^ ((d - 3) / 2))
      (Set.Ioo (-1 : ℝ) 1) :=
    ((integrableOn_Icc_one_sub_sq_rpow n).mono_set Set.Ioo_subset_Icc_self).const_mul C
  have hcongr_fn : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, |s| • f (s * x) = C * (1 - x ^ 2) ^ ((d - 3) / 2) := by
    intro x _
    dsimp only [f]
    have hsq : (s * x) ^ 2 / d = x ^ 2 := by
      rw [mul_pow, show s ^ 2 = d from Real.sq_sqrt hd.le]
      field_simp [hd.ne']
    rw [smul_eq_mul, abs_of_pos hs, hsq]
    field_simp [hs.ne']
  have hf_int : IntegrableOn f (Set.Ioo (-s) s) := by
    rw [← himg]
    exact (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj f).mpr
      (hbase_int.congr_fun (fun x hx ↦ (hcongr_fn x hx).symm) measurableSet_Ioo)
  have hint_all : Integrable (sphereNormDensity n) volume :=
    hf_int.integrable_indicator measurableSet_Ioo
  refine ⟨hint_all, ?_⟩
  change ∫ y, Set.indicator (Set.Ioo (-s) s) f y = 1
  rw [integral_indicator measurableSet_Ioo, ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj f,
    setIntegral_congr_fun measurableSet_Ioo hcongr_fn,
    ← MeasureTheory.integral_Icc_eq_integral_Ioo, integral_const_mul]
  have h1 := sphere_coord_tail_eq_integral n (a := -1) ⟨le_rfl, by norm_num⟩
  have hμ1 : (coneMeasure 2 (n + 2)).real
      {y : EuclideanSpace ℝ (Fin (n + 2)) | (-1 : ℝ) ≤ y 0} = 1 := by
    have : IsProbabilityMeasure (coneMeasure 2 (n + 2)) :=
      isProbabilityMeasure_coneMeasure (by norm_num) (by omega)
    refine le_antisymm measureReal_le_one ?_
    have hfull : (coneMeasure 2 (n + 2))
        {y : EuclideanSpace ℝ (Fin (n + 2)) | (-1 : ℝ) ≤ y 0} = 1 := by
      rw [← measure_univ (μ := coneMeasure 2 (n + 2))]
      refine measure_congr (Filter.eventuallyEqSet_iff.mpr ?_)
      filter_upwards [ae_norm_eq_one_coneMeasure_two n] with y hy
      have h0 : |y 0| ≤ ‖y‖ := by
        simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (p := 2) y (0 : Fin (n + 2)))
      rw [hy] at h0
      simp [(abs_le.mp h0).1]
    simp [Measure.real, hfull]
  rw [hμ1] at h1
  exact h1.symm

private lemma tendsto_sphereNormDensity (y : ℝ) :
    Tendsto (fun n : ℕ ↦ sphereNormDensity n y) atTop (nhds (gaussianPDFReal 0 1 y)) := by
  have hd_top : Tendsto (fun n : ℕ ↦ (n + 2 : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hsqrt_top : Tendsto (fun n : ℕ ↦ Real.sqrt (n + 2 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.comp hd_top |>.congr
      (fun n ↦ (Real.sqrt_eq_rpow _).symm)
  have hev_mem : ∀ᶠ n : ℕ in atTop,
      y ∈ Set.Ioo (-Real.sqrt (n + 2 : ℝ)) (Real.sqrt (n + 2 : ℝ)) ∧
        y ^ 2 / (n + 2 : ℝ) ≤ 1 / 2 := by
    filter_upwards [hsqrt_top.eventually_gt_atTop (|y| + 1),
      hd_top.eventually_ge_atTop (2 * y ^ 2 + 2)] with n hn1 hn2
    have hd : (0 : ℝ) < (n + 2 : ℝ) := by positivity
    refine ⟨abs_lt.mp (by linarith [abs_nonneg y]), ?_⟩
    rw [div_le_div_iff₀ hd (by norm_num)]
    linarith [sq_nonneg y]
  have hexp_lim : Tendsto (fun n : ℕ ↦
      (1 - y ^ 2 / (n + 2 : ℝ)) ^ (((n + 2 : ℝ) - 3) / 2))
      atTop (nhds (Real.exp (-y ^ 2 / 2))) := by
    by_cases hy0 : y = 0
    · subst hy0; simp
    · have _hy2_pos : 0 < y ^ 2 := sq_pos_of_ne_zero hy0
      have harg_lim : Tendsto (fun n : ℕ ↦
          (((n + 2 : ℝ) - 3) / 2) * Real.log (1 - y ^ 2 / (n + 2 : ℝ)))
          atTop (nhds (-y ^ 2 / 2)) := by
        have h_lo : Tendsto (fun n : ℕ ↦
            (((n + 2 : ℝ) - 3) / 2) *
              (-(y ^ 2 / (n + 2 : ℝ)) - (y ^ 2 / (n + 2 : ℝ)) ^ 2 / 2 -
                (y ^ 2 / (n + 2 : ℝ)) ^ 3)) atTop (nhds (-y ^ 2 / 2)) := by
          have heq : ∀ n : ℕ, (((n + 2 : ℝ) - 3) / 2) *
              (-(y ^ 2 / (n + 2 : ℝ)) - (y ^ 2 / (n + 2 : ℝ)) ^ 2 / 2 -
                (y ^ 2 / (n + 2 : ℝ)) ^ 3) =
              (-y ^ 2 / 2) * (1 - 3 / (n + 2 : ℝ)) *
                (1 + y ^ 2 / (2 * (n + 2 : ℝ)) + y ^ 4 / (n + 2 : ℝ) ^ 2) := by
            intro n; have hd : (n + 2 : ℝ) ≠ 0 := by positivity
            field_simp [hd]; ring
          simp_rw [heq]
          have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 2 : ℝ)) atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop hd_top
          have h1 : Tendsto (fun n : ℕ ↦ 1 - 3 / (n + 2 : ℝ)) atTop (nhds 1) := by
            simpa [div_eq_mul_inv] using tendsto_const_nhds.sub (hinv.const_mul 3)
          have h2 : Tendsto (fun n : ℕ ↦ y ^ 2 / (2 * (n + 2 : ℝ))) atTop (nhds 0) := by
            have heq2 : (fun n : ℕ ↦ y ^ 2 / (2 * (n + 2 : ℝ))) =
                fun n : ℕ ↦ (y ^ 2 / 2) * ((1 : ℝ) / (n + 2 : ℝ)) := by ext n; field_simp
            rw [heq2]
            simpa using hinv.const_mul (y ^ 2 / 2)
          have h3 : Tendsto (fun n : ℕ ↦ y ^ 4 / (n + 2 : ℝ) ^ 2) atTop (nhds 0) := by
            simpa [div_eq_mul_inv, sq] using (hinv.mul hinv).const_mul (y ^ 4)
          convert ((h1.const_mul (-y ^ 2 / 2)).mul ((tendsto_const_nhds.add h2).add h3)) using 2
          ring
        have h_hi : Tendsto (fun n : ℕ ↦
            (((n + 2 : ℝ) - 3) / 2) *
              (-(y ^ 2 / (n + 2 : ℝ)) - (y ^ 2 / (n + 2 : ℝ)) ^ 2 / 2))
            atTop (nhds (-y ^ 2 / 2)) := by
          have heq : ∀ n : ℕ, (((n + 2 : ℝ) - 3) / 2) *
              (-(y ^ 2 / (n + 2 : ℝ)) - (y ^ 2 / (n + 2 : ℝ)) ^ 2 / 2) =
              (-y ^ 2 / 2) * (1 - 3 / (n + 2 : ℝ)) * (1 + y ^ 2 / (2 * (n + 2 : ℝ))) := by
            intro n; have hd : (n + 2 : ℝ) ≠ 0 := by positivity
            field_simp [hd]; ring
          simp_rw [heq]
          have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 2 : ℝ)) atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop hd_top
          have h1 : Tendsto (fun n : ℕ ↦ 1 - 3 / (n + 2 : ℝ)) atTop (nhds 1) := by
            simpa [div_eq_mul_inv] using tendsto_const_nhds.sub (hinv.const_mul 3)
          have h2 : Tendsto (fun n : ℕ ↦ y ^ 2 / (2 * (n + 2 : ℝ))) atTop (nhds 0) := by
            have heq2 : (fun n : ℕ ↦ y ^ 2 / (2 * (n + 2 : ℝ))) =
                fun n : ℕ ↦ (y ^ 2 / 2) * ((1 : ℝ) / (n + 2 : ℝ)) := by ext n; field_simp
            rw [heq2]
            simpa using hinv.const_mul (y ^ 2 / 2)
          convert ((h1.const_mul (-y ^ 2 / 2)).mul (tendsto_const_nhds.add h2)) using 2
          ring
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo h_hi ?_ ?_
        · filter_upwards [hev_mem, eventually_ge_atTop 1] with n hn hn1
          have hfac : (0 : ℝ) ≤ ((n + 2 : ℝ) - 3) / 2 := by
            have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
            linarith
          exact mul_le_mul_of_nonneg_left
            (log_one_sub_bounds (by positivity) hn.2).1 hfac
        · filter_upwards [hev_mem, eventually_ge_atTop 1] with n hn hn1
          have hfac : (0 : ℝ) ≤ ((n + 2 : ℝ) - 3) / 2 := by
            have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
            linarith
          exact mul_le_mul_of_nonneg_left
            (log_one_sub_bounds (by positivity) hn.2).2 hfac
      have hexp := Real.continuous_exp.tendsto _ |>.comp harg_lim
      refine hexp.congr' ?_
      filter_upwards [hev_mem] with n hn
      have hpos : 0 < 1 - y ^ 2 / (n + 2 : ℝ) := by linarith [hn.2]
      rw [Function.comp_apply, Real.rpow_def_of_pos hpos, mul_comm]
  have hprod := tendsto_norm_gamma_ratio_sqrt.mul hexp_lim
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero, inv_eq_one_div]
  refine hprod.congr' ?_
  filter_upwards [hev_mem] with n hn
  simp [sphereNormDensity, Set.indicator_of_mem hn.1]

/-- Hammersley's uncentered central limit theorem for the Euclidean distance between two
independent uniform points on $S^{n+1}$ (Theorem `Thm:CLThypersphere`, second claim,
`20261026_distance.tex`, lines 561–567 & 718–788):
$$\sqrt{2(n + 2)}\bigl(\|X^{(n)} - Y^{(n)}\| - \sqrt{2}\bigr)
  \xrightarrow{d} \mathcal{N}(0, 1).$$ -/
theorem clt_hypersphere_uncentered :
    @TendstoInDistribution _ _ _ _ _ _ _ _ _
      (fun n (q : EuclideanSpace ℝ (Fin (n + 2)) × EuclideanSpace ℝ (Fin (n + 2))) ↦
        Real.sqrt (2 * (n + 2 : ℝ)) * (‖q.1 - q.2‖ - Real.sqrt 2))
      atTop id
      (fun n ↦ (coneMeasure 2 (n + 2)).prod (coneMeasure 2 (n + 2)))
      (fun n ↦
        let hp := isProbabilityMeasure_coneMeasure (p := 2) (n := n + 2) (by norm_num) (by omega)
        @Measure.prod.instIsProbabilityMeasure _ _ _ _ _ _ hp hp)
      (gaussianReal 0 1) _ := by
  classical
  let P : (n : ℕ) → Measure (EuclideanSpace ℝ (Fin (n + 2)) × EuclideanSpace ℝ (Fin (n + 2))) :=
    fun n ↦ (coneMeasure 2 (n + 2)).prod (coneMeasure 2 (n + 2))
  have hP_prob : ∀ n, IsProbabilityMeasure (P n) := fun n ↦ by
    have : IsProbabilityMeasure (coneMeasure 2 (n + 2)) :=
      isProbabilityMeasure_coneMeasure (by norm_num) (by omega)
    exact Measure.prod.instIsProbabilityMeasure _ _
  let X : (n : ℕ) → EuclideanSpace ℝ (Fin (n + 2)) × EuclideanSpace ℝ (Fin (n + 2)) → ℝ :=
    fun n q ↦ Real.sqrt (2 * (n + 2 : ℝ)) * (‖q.1 - q.2‖ - Real.sqrt 2)
  have hX_meas : ∀ n, AEMeasurable (X n) (P n) := fun n ↦
    (continuous_const.mul
      ((continuous_fst.sub continuous_snd).norm.sub continuous_const)).aemeasurable
  have : NullSingletonClass ((gaussianReal 0 1).map (id : ℝ → ℝ)) := by
    rw [Measure.map_id]; exact nullSingletonClass_gaussianReal one_ne_zero
  rw [MeasureTheory.tendstoInDistribution_iff_tendsto_kolmogorovCdfDist hX_meas aemeasurable_id]
  have hpt : ∀ t : ℝ, Tendsto (fun n : ℕ ↦ (P n).real {q | X n q ≤ t}) atTop
      (nhds ((gaussianReal 0 1).real (Set.Iic t))) := by
    intro t
    let p₀ : ℝ → ℝ := gaussianPDFReal 0 1
    have hp₀_int : Integrable p₀ volume := ProbabilityTheory.integrable_gaussianPDFReal 0 1
    have hp₀_nn : 0 ≤ᵐ[volume] p₀ := ae_of_all _ fun y ↦ gaussianPDFReal_nonneg 0 1 y
    have hp₀_one : ∫ y, p₀ y = 1 := ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero
    have hscheffe := uniform_tendsto_setIntegral_of_tendsto_ae
      (fun n ↦ (integrable_and_integral_sphereNormDensity n).1) hp₀_int
      (fun n ↦ ae_of_all _ (sphereNormDensity_nonneg n)) hp₀_nn
      (fun n ↦ (integrable_and_integral_sphereNormDensity n).2) hp₀_one
      (ae_of_all _ tendsto_sphereNormDensity)
    have hset_lim : Tendsto (fun n : ℕ ↦ ∫ y in Set.Ioi (-t), sphereNormDensity n y) atTop
        (nhds (∫ y in Set.Ioi (-t), p₀ y)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hscheffe
      rw [Real.norm_eq_abs]
      refine le_csSup ⟨∫ y, |sphereNormDensity n y - p₀ y|, ?_⟩ ⟨Set.Ioi (-t), ?_⟩
      · rintro _ ⟨S, rfl⟩; dsimp only; split_ifs with hS
        · rw [← integral_sub (integrable_and_integral_sphereNormDensity n).1.integrableOn
            hp₀_int.integrableOn]
          exact (norm_integral_le_integral_norm _).trans
            (setIntegral_le_integral
              ((integrable_and_integral_sphereNormDensity n).1.sub hp₀_int).norm
              (ae_of_all _ fun _ ↦ abs_nonneg _))
        · exact integral_nonneg fun _ ↦ abs_nonneg _
      · dsimp only
        exact ite_eq_left_iff.mpr fun h ↦ absurd measurableSet_Ioi h
    have hgauss_symm : (∫ y in Set.Ioi (-t), p₀ y) = (gaussianReal 0 1).real (Set.Iic t) := by
      have h1 : (∫ y in Set.Ioi (-t), p₀ y) = (gaussianReal 0 1).real (Set.Ioi (-t)) := by
        rw [Measure.real, gaussianReal_apply 0 one_ne_zero (Set.Ioi (-t))]
        simp_rw [gaussianPDF_def]
        rw [← ofReal_integral_eq_lintegral_ofReal hp₀_int.integrableOn
            (ae_of_all _ fun y ↦ gaussianPDFReal_nonneg 0 1 y),
          ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun y _ ↦
            gaussianPDFReal_nonneg 0 1 y)]
      have h2 : (gaussianReal 0 1) (Set.Ioi (-t)) = (gaussianReal 0 1) (Set.Iio t) := by
        have hneg : (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
          simpa using gaussianReal_map_neg (μ := 0) (v := 1)
        conv_lhs => rw [← hneg]
        rw [Measure.map_apply measurable_neg measurableSet_Ioi]
        congr 1; ext y; simp
      have h3 : (gaussianReal 0 1) (Set.Iic t) = (gaussianReal 0 1) (Set.Iio t) := by
        have : NullSingletonClass (gaussianReal 0 1) :=
          nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
        have hsing : (gaussianReal 0 1) {t} = 0 := measure_singleton t
        rw [← Set.Iio_union_right]
        exact le_antisymm ((measure_union_le _ _).trans (by simp [hsing]))
          (measure_mono Set.subset_union_left)
      simp only [Measure.real, h1, h2, h3]
    have hd_top : Tendsto (fun n : ℕ ↦ (n + 2 : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h2d_top : Tendsto (fun n : ℕ ↦ Real.sqrt (2 * (n + 2 : ℝ))) atTop atTop :=
      tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.comp
        (hd_top.const_mul_atTop two_pos) |>.congr (fun n ↦ (Real.sqrt_eq_rpow _).symm)
    have ht_div0 : Tendsto (fun n : ℕ ↦ t / Real.sqrt (2 * (n + 2 : ℝ))) atTop (nhds 0) := by
      have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop h2d_top).const_mul t
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using h1
    have hev_r : ∀ᶠ n : ℕ in atTop,
        Real.sqrt 2 + t / Real.sqrt (2 * (n + 2 : ℝ)) ∈ Set.Icc (0 : ℝ) 2 := by
      have h0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
      have h2 : Real.sqrt 2 < 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      filter_upwards [ht_div0.eventually (Metric.ball_mem_nhds 0 (lt_min h0 (sub_pos.mpr h2)))] with
        n hn
      rw [Real.dist_eq, sub_zero, abs_lt] at hn
      have hhi := lt_min_iff.mp hn.2
      have hlo := lt_min_iff.mp (neg_lt.mp hn.1)
      exact ⟨by linarith [hlo.1], by linarith [hhi.2]⟩
    have hstrip_lim : Tendsto (fun n : ℕ ↦
        ∫ y in Set.Ioc (-t - t ^ 2 / (4 * Real.sqrt (n + 2 : ℝ))) (-t), sphereNormDensity n y)
        atTop (nhds 0) := by
      let C : ℕ → ℝ := fun n ↦
        (Real.Gamma ((n + 2 : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma ((n + 1 : ℝ) / 2))) /
          Real.sqrt (n + 2 : ℝ)
      have hlen0 : Tendsto (fun n : ℕ ↦ t ^ 2 / (4 * Real.sqrt (n + 2 : ℝ))) atTop (nhds 0) := by
        have hsqrt_top : Tendsto (fun n : ℕ ↦ Real.sqrt (n + 2 : ℝ)) atTop atTop :=
          tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.comp hd_top |>.congr
            (fun n ↦ (Real.sqrt_eq_rpow _).symm)
        have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (hsqrt_top.const_mul_atTop (by norm_num : (0 : ℝ) < 4))).const_mul (t ^ 2)
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using h1
      refine squeeze_zero' (Eventually.of_forall fun n ↦
          setIntegral_nonneg measurableSet_Ioc fun y _ ↦ sphereNormDensity_nonneg n y)
        ?_ (by simpa using hlen0.mul tendsto_norm_gamma_ratio_sqrt)
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hd_pos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
      have hexp_nn : (0 : ℝ) ≤ ((n + 2 : ℝ) - 3) / 2 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        linarith
      have hle_C : ∀ y : ℝ, sphereNormDensity n y ≤ C n := by
        intro y
        dsimp only [sphereNormDensity, C]
        by_cases hy : y ∈ Set.Ioo (-Real.sqrt (n + 2 : ℝ)) (Real.sqrt (n + 2 : ℝ))
        · rw [Set.indicator_of_mem hy]
          have hy2 : y ^ 2 < (n + 2 : ℝ) := by
            have habs : |y| < Real.sqrt (n + 2 : ℝ) := abs_lt.mpr hy
            calc y ^ 2 = |y| ^ 2 := (sq_abs y).symm
              _ < Real.sqrt (n + 2 : ℝ) ^ 2 :=
                  sq_lt_sq.mpr (by simpa [abs_of_pos (Real.sqrt_pos.mpr hd_pos)])
              _ = (n + 2 : ℝ) := Real.sq_sqrt hd_pos.le
          have h1y_nn : 0 ≤ 1 - y ^ 2 / (n + 2 : ℝ) :=
            sub_nonneg.mpr ((div_le_one hd_pos).mpr hy2.le)
          have h1y_le : 1 - y ^ 2 / (n + 2 : ℝ) ≤ 1 := sub_le_self 1 (by positivity)
          exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one h1y_nn h1y_le hexp_nn)
        · rw [Set.indicator_of_notMem hy]; positivity
      calc (∫ y in Set.Ioc (-t - t ^ 2 / (4 * Real.sqrt (n + 2 : ℝ))) (-t), sphereNormDensity n y)
          ≤ ∫ _ in Set.Ioc (-t - t ^ 2 / (4 * Real.sqrt (n + 2 : ℝ))) (-t), C n :=
            setIntegral_mono_on (integrable_and_integral_sphereNormDensity n).1.integrableOn
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun y _ ↦ hle_C y
        _ = (t ^ 2 / (4 * Real.sqrt (n + 2 : ℝ))) * C n := by
            have hdiff : -t - (-t - t ^ 2 / (4 * Real.sqrt (n + 2 : ℝ))) =
                t ^ 2 / (4 * Real.sqrt (n + 2 : ℝ)) := by ring
            rw [setIntegral_const, Measure.real, Real.volume_Ioc, hdiff,
              ENNReal.toReal_ofReal (by positivity)]
            simp only [smul_eq_mul]
    have hev_eq : ∀ᶠ n : ℕ in atTop,
        (P n).real {q | X n q ≤ t} =
          (∫ y in Set.Ioc (-t - t ^ 2 / (4 * Real.sqrt (n + 2 : ℝ))) (-t), sphereNormDensity n y) +
            ∫ y in Set.Ioi (-t), sphereNormDensity n y := by
      filter_upwards [hev_r] with n hr
      let d : ℝ := (n + 2 : ℝ)
      have hd_pos : 0 < d := by positivity
      let s : ℝ := Real.sqrt d
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hd_pos
      let r : ℝ := Real.sqrt 2 + t / Real.sqrt (2 * d)
      have hset :
          {q : EuclideanSpace ℝ (Fin (n + 2)) × EuclideanSpace ℝ (Fin (n + 2)) | X n q ≤ t} =
          {q | ‖q.1 - q.2‖ ≤ r} := by
        ext q; simp only [Set.mem_ofPred_eq, X, r]
        have h2d : 0 < Real.sqrt (2 * d) := Real.sqrt_pos.mpr (by positivity)
        rw [← le_div_iff₀' h2d, sub_le_iff_le_add']
      rw [hset]
      dsimp only [P]
      rw [sphere_dist_cdf_eq_integral n hr]
      have h1r : 1 - r ^ 2 / 2 = -t / s - t ^ 2 / (4 * d) := by
        dsimp only [r, s]
        rw [add_sq, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity),
          Real.sqrt_mul (by norm_num)]
        field_simp [hs_pos.ne', (by norm_num : Real.sqrt 2 ≠ 0)]
        ring
      rw [h1r]
      let a : ℝ := -t - t ^ 2 / (4 * s)
      have ha_eq : s * (-t / s - t ^ 2 / (4 * d)) = a := by
        dsimp only [a, s]
        have hsd : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd_pos.le
        field_simp [hs_pos.ne']
        nlinarith [hsd]
      have himg : (fun x : ℝ ↦ s * x) '' Set.Ioo (-t / s - t ^ 2 / (4 * d)) 1 = Set.Ioo a s := by
        ext y; simp only [Set.mem_image, Set.mem_Ioo]
        refine ⟨fun ⟨x, ⟨hx1, hx2⟩, hxy⟩ ↦ hxy ▸ ⟨by rw [← ha_eq]; nlinarith, by nlinarith⟩,
          fun ⟨hy1, _hy2⟩ ↦ ⟨y / s, ⟨?_, (div_lt_iff₀' hs_pos).mpr (by linarith)⟩,
            mul_div_cancel₀ y hs_pos.ne'⟩⟩
        rw [lt_div_iff₀' hs_pos, ha_eq]; exact hy1
      let C : ℝ := Real.Gamma (d / 2) / (Real.sqrt Real.pi * Real.Gamma ((n + 1 : ℝ) / 2))
      have hsubst := integral_image_eq_integral_abs_deriv_smul
        (measurableSet_Ioo (a := -t / s - t ^ 2 / (4 * d)) (b := 1))
        (fun x _ ↦ by simpa using ((hasDerivAt_id x).const_mul s).hasDerivWithinAt)
        (fun x _ y _ hxy ↦ mul_left_cancel₀ hs_pos.ne' hxy)
        (fun z : ℝ ↦ (C / s) * (1 - z ^ 2 / d) ^ ((d - 3) / 2))
      rw [himg] at hsubst
      have hcongr : ∀ x ∈ Set.Ioo (-t / s - t ^ 2 / (4 * d)) 1,
          |s| • ((C / s) * (1 - (s * x) ^ 2 / d) ^ ((d - 3) / 2)) =
            C * (1 - x ^ 2) ^ ((d - 3) / 2) := by
        intro x _
        have hsq : (s * x) ^ 2 / d = x ^ 2 := by
          rw [mul_pow, show s ^ 2 = d from Real.sq_sqrt hd_pos.le]; field_simp [hd_pos.ne']
        rw [smul_eq_mul, abs_of_pos hs_pos, hsq]; field_simp [hs_pos.ne']
      have hint_eq : C * ∫ x in Set.Icc (-t / s - t ^ 2 / (4 * d)) 1, (1 - x ^ 2) ^ ((d - 3) / 2) =
          ∫ y in Set.Ioi a, sphereNormDensity n y := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioo, ← integral_const_mul,
          ← setIntegral_congr_fun
            (measurableSet_Ioo (a := -t / s - t ^ 2 / (4 * d)) (b := 1)) hcongr]
        rw [← hsubst]
        change ∫ y in Set.Ioo a s, (C / s) * (1 - y ^ 2 / d) ^ ((d - 3) / 2) =
          ∫ y in Set.Ioi a,
            Set.indicator (Set.Ioo (-s) s) (fun z : ℝ ↦ (C / s) * (1 - z ^ 2 / d) ^ ((d - 3) / 2)) y
        rw [setIntegral_indicator (measurableSet_Ioo (a := -s) (b := s))]
        congr 2
        ext y; simp only [Set.mem_Ioo, Set.mem_inter_iff, Set.mem_Ioi]
        refine ⟨fun ⟨hy1, hy2⟩ ↦ ⟨hy1, ?_, hy2⟩, fun ⟨hy1, _, hy3⟩ ↦ ⟨hy1, hy3⟩⟩
        have hr1 : -1 ≤ 1 - r ^ 2 / 2 := by nlinarith [hr.1, hr.2]
        rw [h1r] at hr1
        have hle : -s ≤ a := by rw [← ha_eq]; nlinarith
        linarith
      rw [hint_eq]
      have ha_le : a ≤ -t := by dsimp only [a]; linarith [show 0 ≤ t ^ 2 / (4 * s) by positivity]
      have hunion : Set.Ioi a = Set.Ioc a (-t) ∪ Set.Ioi (-t) :=
        (Set.Ioc_union_Ioi_eq_Ioi ha_le).symm
      rw [hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (integrable_and_integral_sphereNormDensity n).1.integrableOn
        (integrable_and_integral_sphereNormDensity n).1.integrableOn]
    refine Tendsto.congr' (EventuallyEq.symm hev_eq) ?_
    simpa [hgauss_symm] using hstrip_lim.add hset_lim
  exact ProbabilityTheory.tendsto_kolmogorovCdfDist_of_pointwise
    (Eventually.of_forall fun n ↦ monotone_cdf ((P n).map (X n)))
    (Eventually.of_forall fun n x ↦ (isCdf_cdf ((P n).map (X n))).mem_Icc x)
    (monotone_cdf ((gaussianReal 0 1).map id))
    (Measure.continuous_cdf_of_noAtoms ((gaussianReal 0 1).map id))
    (tendsto_cdf_atBot ((gaussianReal 0 1).map id))
    (tendsto_cdf_atTop ((gaussianReal 0 1).map id))
    fun t ↦ by
      simp_rw [Measure.cdf_map _ _ (hX_meas _) t,
        Measure.cdf_map (gaussianReal 0 1) id aemeasurable_id t]
      exact hpt t

/-- Hammersley's standardized central limit theorem for the Euclidean distance between two
independent uniform points on $S^{n+1}$ (Theorem `Thm:CLThypersphere`, first claim,
`20261026_distance.tex`, lines 551–560 & 718–806):
$$\frac{\|X^{(n)} - Y^{(n)}\| - \mathbb{E}\|X^{(n)} - Y^{(n)}\|}
{\sqrt{\mathrm{Var}(\|X^{(n)} - Y^{(n)}\|)}} \xrightarrow{d} \mathcal{N}(0, 1).$$ -/
theorem clt_hypersphere_standardized :
    @TendstoInDistribution _ _ _ _ _ _ _ _ _
      (fun n (q : EuclideanSpace ℝ (Fin (n + 2)) × EuclideanSpace ℝ (Fin (n + 2))) ↦
        (‖q.1 - q.2‖ -
          ∫ r, ‖r.1 - r.2‖ ∂((coneMeasure 2 (n + 2)).prod (coneMeasure 2 (n + 2)))) /
          Real.sqrt (ProbabilityTheory.variance
            (fun r : EuclideanSpace ℝ (Fin (n + 2)) × EuclideanSpace ℝ (Fin (n + 2)) ↦ ‖r.1 - r.2‖)
            ((coneMeasure 2 (n + 2)).prod (coneMeasure 2 (n + 2)))))
      atTop id
      (fun n ↦ (coneMeasure 2 (n + 2)).prod (coneMeasure 2 (n + 2)))
      (fun n ↦
        let hp := isProbabilityMeasure_coneMeasure (p := 2) (n := n + 2) (by norm_num) (by omega)
        @Measure.prod.instIsProbabilityMeasure _ _ _ _ _ _ hp hp)
      (gaussianReal 0 1) _ := by
  let P : (n : ℕ) →
      Measure (EuclideanSpace ℝ (Fin (n + 2)) × EuclideanSpace ℝ (Fin (n + 2))) :=
    fun n ↦ (coneMeasure 2 (n + 2)).prod (coneMeasure 2 (n + 2))
  have _hP_prob : ∀ n, IsProbabilityMeasure (P n) := fun n ↦ by
    have : IsProbabilityMeasure (coneMeasure 2 (n + 2)) :=
      isProbabilityMeasure_coneMeasure (by norm_num) (by omega)
    exact Measure.prod.instIsProbabilityMeasure _ _
  let μ : ℕ → ℝ := fun n ↦ ∫ r, ‖r.1 - r.2‖ ∂(P n)
  let v : ℕ → ℝ := fun n ↦ ProbabilityTheory.variance (fun r ↦ ‖r.1 - r.2‖) (P n)
  let a : ℕ → ℝ := fun n ↦ 1 / Real.sqrt (2 * (n + 2 : ℝ) * v n)
  let b : ℕ → ℝ := fun n ↦ (Real.sqrt 2 - μ n) / Real.sqrt (v n)
  have hv_lim : Tendsto (fun n : ℕ ↦ 2 * (n + 2 : ℝ) * v n) atTop (nhds 1) := by
    dsimp only [v, P]
    exact tendsto_two_mul_sphere_dist_variance
  have ha_lim : Tendsto a atTop (nhds 1) := by
    have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (2 * (n + 2 : ℝ) * v n)) atTop (nhds 1) := by
      have h1 := (Real.continuous_sqrt.tendsto 1).comp hv_lim
      rw [Real.sqrt_one] at h1
      exact h1
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).div hsqrt one_ne_zero
    rw [div_one] at h1
    exact h1
  have hb_lim : Tendsto b atTop (nhds 0) := by
    have hd_top : Tendsto (fun n : ℕ ↦ (n + 2 : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hsqrt_top : Tendsto (fun n : ℕ ↦ Real.sqrt (n + 2 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.comp hd_top |>.congr
        (fun n ↦ (Real.sqrt_eq_rpow _).symm)
    have hinv_sqrt : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt (n + 2 : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hsqrt_top
    have heq : ∀ᶠ n : ℕ in atTop,
        b n = (-((n + 2 : ℝ) * (μ n - Real.sqrt 2))) *
          (Real.sqrt 2 * a n) * (1 / Real.sqrt (n + 2 : ℝ)) := by
      filter_upwards [hv_lim.eventually (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with n hvn
      have hd_pos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
      have hv_pos : 0 < v n := by nlinarith
      dsimp only [b, a]
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * (n + 2 : ℝ)),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hsd : Real.sqrt (n + 2 : ℝ) ^ 2 = (n + 2 : ℝ) := Real.sq_sqrt hd_pos.le
      field_simp [(Real.sqrt_pos.mpr hv_pos).ne', (Real.sqrt_pos.mpr hd_pos).ne',
        (Real.sqrt_pos.mpr two_pos).ne']
      rw [hsd]; ring
    refine Tendsto.congr' (EventuallyEq.symm heq) ?_
    have hlim := ((sphere_dist_expectation_stirling.neg).mul (ha_lim.const_mul (Real.sqrt 2))).mul
      hinv_sqrt
    dsimp only [μ, P]
    simpa using hlim
  have hab_lim : Tendsto (fun n : ℕ ↦ (a n, b n)) atTop (nhds ((1 : ℝ), (0 : ℝ))) :=
    ha_lim.prodMk_nhds hb_lim
  have hslutsky :=
    MeasureTheory.TendstoInDistribution.continuous_comp_prodMk_of_tendsto_measure_dist_ge
      (hXZ := clt_hypersphere_uncentered)
      (W := fun n _ ↦ (a n, b n)) (c := ((1 : ℝ), (0 : ℝ)))
      (g := fun p : ℝ × (ℝ × ℝ) ↦ p.2.1 * p.1 + p.2.2) (by fun_prop)
      (fun _ ↦ aemeasurable_const)
      (fun ε hε ↦ tendsto_const_nhds.congr' <|
        (hab_lim.eventually (Metric.ball_mem_nhds _ hε)).mono fun n hn ↦ by
          dsimp only
          have hempty : {_ω : EuclideanSpace ℝ (Fin (n + 2)) × EuclideanSpace ℝ (Fin (n + 2)) |
              ε ≤ dist (a n, b n) (1, 0)} = ∅ :=
            Set.eq_empty_of_forall_notMem fun _ hge ↦ not_lt_of_ge hge hn
          rw [hempty, measureReal_empty])
  have hfun_eq : ∀ᶠ n : ℕ in atTop,
      (fun q : EuclideanSpace ℝ (Fin (n + 2)) × EuclideanSpace ℝ (Fin (n + 2)) ↦
        a n * (Real.sqrt (2 * (n + 2 : ℝ)) * (‖q.1 - q.2‖ - Real.sqrt 2)) + b n) =
      fun q ↦ (‖q.1 - q.2‖ - μ n) / Real.sqrt (v n) := by
    filter_upwards [hv_lim.eventually (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with n hvn
    have _hd_pos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
    have hv_pos : 0 < v n := by nlinarith
    ext q
    dsimp only [a, b]
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * (n + 2 : ℝ))]
    field_simp [(Real.sqrt_pos.mpr hv_pos).ne',
      (Real.sqrt_pos.mpr (by positivity : 0 < 2 * (n + 2 : ℝ))).ne']
    ring
  refine ⟨fun n ↦
      ((continuous_fst.sub continuous_snd).norm.sub continuous_const |>.div_const _).aemeasurable,
    aemeasurable_id, ?_⟩
  have hlim_t := hslutsky.tendsto
  simp only [one_mul, add_zero] at hlim_t
  refine hlim_t.congr' ?_
  filter_upwards [hfun_eq] with n hn
  apply Subtype.ext
  exact congrArg (Measure.map · ((coneMeasure 2 (n + 2)).prod (coneMeasure 2 (n + 2)))) hn

end Papers.arxiv_2512_24367
