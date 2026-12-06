module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav V. Kravchenko, "Spectral
   parameter power series for Zakharov-Shabat direct and inverse scattering problems",
   arXiv:2505.02169 (v1), https://arxiv.org/abs/2505.02169, DOI:
   https://doi.org/10.1002/mma.11205. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2505_02169.JostSPPS
public import Papers.arxiv_2505_02169.SolitonExamples

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Topology.Algebra.Monoid

/-!
# Zakharov-Shabat Direct Scattering Problem via SPPS

Formalization of Section 4 of Vladislav V. Kravchenko, *Spectral parameter power series for
Zakharov-Shabat direct and inverse scattering problems* (`arXiv:2505.02169v1`), under standard Lean
axioms, together with Erratum 4 repair and Remarks `Rem choice of N` and `Rem eigenvalues`:

1. Truncated SPPS partial sums `zsScatteringAPartialSum` (with repaired `+` sign on the
   imaginary-product term, `(782)`) and `zsScatteringBPartialSum` (`(791)`), plus parities.
2. Pointwise open upper half-plane expansion `scatteringA_eq_cayley_tsum` (`0 < Im ρ`),
   convergence `tendsto_zsScatteringAPartialSum_of_im_pos`, and `erratum4_counterexample` on
   `qEx1 1` at `ρ = i / 2` (`z = 0`).
3. Real-line convergence of `zsScatteringAPartialSum` and `zsScatteringBPartialSum`: `L¹([-R, R])`
   convergence on every compact interval and global `TendstoInMeasure` on `ℝ`, plus links to
   Section 4 spectral parities `(803)–(811)`.
4. Remark `Rem choice of N` (`(819)–(825)`): `truncationErrLeft`, `truncationErrRight`, and
   convergence to `0`.
5. Remark `Rem eigenvalues` (`(843)`): guarded Cayley series formula
   `normingConstant_eq_cayley_tsum`, parity link, and `rem_eigenvalues_zero_psi1_counterexample`
   on the shifted Pöschl-Teller soliton `t ↦ qEx2 2 (t - log 2 / 2)`.
-/

public section

namespace Papers.arxiv_2505_02169

open MeasureTheory Filter Set Complex Finset
open scoped ENNReal Topology

/-! ### 1. Scattering-coefficient SPPS partial sums and parities -/

/-- `N`-th SPPS partial sum `a_N(ρ)` for `a(ρ)` with the repaired `+` sign on the
imaginary-product term. -/
@[nolint defsWithUnderscore]
noncomputable def zsScatteringAPartialSum (q : ℝ → ℝ) (N : ℕ) (ρ : ℂ) : ℂ :=
  (1 + (Complex.cayleyUpperToDisk ρ + 1) * ∑ n ∈ Finset.range (N + 1),
      (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk ρ) ^ n * ((zsLeftSPPSCoeff q 0 n).re : ℂ)) *
    (1 + (Complex.cayleyUpperToDisk ρ + 1) * ∑ n ∈ Finset.range (N + 1),
      (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk ρ) ^ n * ((zsRightSPPSCoeff q 0 n).re : ℂ)) +
    (Complex.cayleyUpperToDisk ρ + 1) ^ 2 *
      (∑ n ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk ρ) ^ n * ((zsLeftSPPSCoeff q 0 n).im : ℂ)) *
      (∑ n ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk ρ) ^ n * ((zsRightSPPSCoeff q 0 n).im : ℂ))

theorem zsScatteringAPartialSum_def : zsScatteringAPartialSum = fun q N ρ ↦
    (1 + (Complex.cayleyUpperToDisk ρ + 1) * ∑ n ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk ρ) ^ n * ((zsLeftSPPSCoeff q 0 n).re : ℂ)) *
      (1 + (Complex.cayleyUpperToDisk ρ + 1) * ∑ n ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk ρ) ^ n *
          ((zsRightSPPSCoeff q 0 n).re : ℂ)) +
      (Complex.cayleyUpperToDisk ρ + 1) ^ 2 *
        (∑ n ∈ Finset.range (N + 1),
          (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk ρ) ^ n *
            ((zsLeftSPPSCoeff q 0 n).im : ℂ)) *
        (∑ n ∈ Finset.range (N + 1),
          (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk ρ) ^ n *
            ((zsRightSPPSCoeff q 0 n).im : ℂ)) := by
  rfl

@[simp] theorem zsScatteringAPartialSum_apply (q : ℝ → ℝ) (N : ℕ) (ρ : ℂ) :
    zsScatteringAPartialSum q N ρ =
      (1 + (Complex.cayleyUpperToDisk ρ + 1) * ∑ n ∈ Finset.range (N + 1),
          (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk ρ) ^ n *
            ((zsLeftSPPSCoeff q 0 n).re : ℂ)) *
        (1 + (Complex.cayleyUpperToDisk ρ + 1) * ∑ n ∈ Finset.range (N + 1),
          (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk ρ) ^ n *
            ((zsRightSPPSCoeff q 0 n).re : ℂ)) +
        (Complex.cayleyUpperToDisk ρ + 1) ^ 2 *
          (∑ n ∈ Finset.range (N + 1),
            (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk ρ) ^ n *
              ((zsLeftSPPSCoeff q 0 n).im : ℂ)) *
          (∑ n ∈ Finset.range (N + 1),
            (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk ρ) ^ n *
              ((zsRightSPPSCoeff q 0 n).im : ℂ)) := by
  rfl

/-- `N`-th SPPS partial sum `b_N(r)` for the real-axis scattering coefficient `b(r)`. -/
@[nolint defsWithUnderscore]
noncomputable def zsScatteringBPartialSum (q : ℝ → ℝ) (N : ℕ) (r : ℝ) : ℂ :=
  (1 + (star (Complex.cayleyUpperToDisk (r : ℂ)) + 1) * ∑ n ∈ Finset.range (N + 1),
      (-1 : ℂ) ^ n * (star (Complex.cayleyUpperToDisk (r : ℂ))) ^ n *
        ((zsRightSPPSCoeff q 0 n).re : ℂ)) *
    ((Complex.cayleyUpperToDisk (r : ℂ) + 1) * ∑ n ∈ Finset.range (N + 1),
      (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk (r : ℂ)) ^ n *
        ((zsLeftSPPSCoeff q 0 n).im : ℂ)) -
    (star (Complex.cayleyUpperToDisk (r : ℂ)) + 1) *
      (∑ n ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ n * (star (Complex.cayleyUpperToDisk (r : ℂ))) ^ n *
          ((zsRightSPPSCoeff q 0 n).im : ℂ)) *
      (1 + (Complex.cayleyUpperToDisk (r : ℂ) + 1) * ∑ n ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk (r : ℂ)) ^ n *
          ((zsLeftSPPSCoeff q 0 n).re : ℂ))

theorem zsScatteringBPartialSum_def : zsScatteringBPartialSum = fun q N (r : ℝ) ↦
    (1 + (star (Complex.cayleyUpperToDisk (r : ℂ)) + 1) * ∑ n ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ n * (star (Complex.cayleyUpperToDisk (r : ℂ))) ^ n *
          ((zsRightSPPSCoeff q 0 n).re : ℂ)) *
      ((Complex.cayleyUpperToDisk (r : ℂ) + 1) * ∑ n ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk (r : ℂ)) ^ n *
          ((zsLeftSPPSCoeff q 0 n).im : ℂ)) -
      (star (Complex.cayleyUpperToDisk (r : ℂ)) + 1) *
        (∑ n ∈ Finset.range (N + 1),
          (-1 : ℂ) ^ n * (star (Complex.cayleyUpperToDisk (r : ℂ))) ^ n *
            ((zsRightSPPSCoeff q 0 n).im : ℂ)) *
        (1 + (Complex.cayleyUpperToDisk (r : ℂ) + 1) * ∑ n ∈ Finset.range (N + 1),
          (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk (r : ℂ)) ^ n *
            ((zsLeftSPPSCoeff q 0 n).re : ℂ)) := by
  rfl

@[simp] theorem zsScatteringBPartialSum_apply (q : ℝ → ℝ) (N : ℕ) (r : ℝ) :
    zsScatteringBPartialSum q N r =
      (1 + (star (Complex.cayleyUpperToDisk (r : ℂ)) + 1) * ∑ n ∈ Finset.range (N + 1),
          (-1 : ℂ) ^ n * (star (Complex.cayleyUpperToDisk (r : ℂ))) ^ n *
            ((zsRightSPPSCoeff q 0 n).re : ℂ)) *
        ((Complex.cayleyUpperToDisk (r : ℂ) + 1) * ∑ n ∈ Finset.range (N + 1),
          (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk (r : ℂ)) ^ n *
            ((zsLeftSPPSCoeff q 0 n).im : ℂ)) -
        (star (Complex.cayleyUpperToDisk (r : ℂ)) + 1) *
          (∑ n ∈ Finset.range (N + 1),
            (-1 : ℂ) ^ n * (star (Complex.cayleyUpperToDisk (r : ℂ))) ^ n *
              ((zsRightSPPSCoeff q 0 n).im : ℂ)) *
          (1 + (Complex.cayleyUpperToDisk (r : ℂ) + 1) * ∑ n ∈ Finset.range (N + 1),
            (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk (r : ℂ)) ^ n *
              ((zsLeftSPPSCoeff q 0 n).re : ℂ)) := by
  rfl

private lemma zsScatteringAPartialSum_eq_wronskian (q : ℝ → ℝ) (N : ℕ) (ρ : ℂ) :
    zsScatteringAPartialSum q N ρ =
      zsPhi1PartialSum q 0 N ρ * zsPsi2PartialSum q 0 N ρ -
        zsPhi2PartialSum q 0 N ρ * zsPsi1PartialSum q 0 N ρ := by
  simp only [zsScatteringAPartialSum_apply, zsPhi1PartialSum_apply, zsPhi2PartialSum_apply,
    zsPsi1PartialSum_apply, zsPsi2PartialSum_apply, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_mul]
  ring

private lemma zsScatteringBPartialSum_eq_wronskian (q : ℝ → ℝ) (N : ℕ) (r : ℝ) :
    zsScatteringBPartialSum q N r =
      star (zsPsi2PartialSum q 0 N (r : ℂ)) * zsPhi2PartialSum q 0 N (r : ℂ) +
        star (zsPsi1PartialSum q 0 N (r : ℂ)) * zsPhi1PartialSum q 0 N (r : ℂ) := by
  simp only [zsScatteringBPartialSum_apply, zsPhi1PartialSum_apply, zsPhi2PartialSum_apply,
    zsPsi1PartialSum_apply, zsPsi2PartialSum_apply, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_mul, star_add, star_mul, star_neg, star_one, star_sum,
    star_pow, Complex.star_def, Complex.conj_ofReal]
  ring

/-- Conjugation parity for the partial sums `a_N(-conj ρ) = conj a_N(ρ)`. -/
theorem zsScatteringAPartialSum_neg_star (q : ℝ → ℝ) (N : ℕ) (ρ : ℂ) :
    zsScatteringAPartialSum q N (-star ρ) = star (zsScatteringAPartialSum q N ρ) := by
  rw [zsScatteringAPartialSum_apply, zsScatteringAPartialSum_apply,
    ← Complex.star_cayleyUpperToDisk ρ]
  simp only [star_add, star_mul, star_pow, star_sum, Complex.star_def, map_neg, map_one,
    Complex.conj_ofReal]
  ring

/-- Conjugation parity for the real-line partial sums `b_N(-r) = conj b_N(r)`. -/
theorem zsScatteringBPartialSum_neg (q : ℝ → ℝ) (N : ℕ) (r : ℝ) :
    zsScatteringBPartialSum q N (-r) = star (zsScatteringBPartialSum q N r) := by
  rw [zsScatteringBPartialSum_apply, zsScatteringBPartialSum_apply, ofReal_neg,
    ← Complex.star_cayleyUpperToDisk_ofReal r]
  simp only [star_add, star_sub, star_mul, star_pow, star_sum, Complex.star_def,
    Complex.conj_conj, map_neg, map_one, Complex.conj_ofReal]
  ring

/-! ### 2. Open upper half-plane expansion for `a(ρ)` and Erratum 4 -/

/-- Exact Cayley-disk series expansion of `a(ρ)` on `0 < Im ρ`, with the repaired `+` sign on
the imaginary-product term. -/
theorem scatteringA_eq_cayley_tsum {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume)
    {ρ : ℂ} (hρ : 0 < ρ.im) :
    scatteringA q ρ =
      (1 + (Complex.cayleyUpperToDisk ρ + 1) * ∑' n : ℕ,
          (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk ρ) ^ n * ((zsLeftSPPSCoeff q 0 n).re : ℂ)) *
        (1 + (Complex.cayleyUpperToDisk ρ + 1) * ∑' n : ℕ,
          (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk ρ) ^ n * ((zsRightSPPSCoeff q 0 n).re : ℂ)) +
        (Complex.cayleyUpperToDisk ρ + 1) ^ 2 *
          (∑' n : ℕ, (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk ρ) ^ n *
            ((zsLeftSPPSCoeff q 0 n).im : ℂ)) *
          (∑' n : ℕ, (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk ρ) ^ n *
            ((zsRightSPPSCoeff q 0 n).im : ℂ)) := by
  rw [scatteringA_apply, zsWronskian_apply,
    zsJostPhi_fst_eq_cayley_tsum hq_pc1 hsq hqp hρ 0,
    zsJostPhi_snd_eq_cayley_tsum hq_pc1 hsq hqp hρ 0,
    zsJostPsi_fst_eq_cayley_tsum hq_pc1 hsq hqp hρ 0,
    zsJostPsi_snd_eq_cayley_tsum hq_pc1 hsq hqp hρ 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  ring

private lemma tendsto_zero_of_norm_sub_le_tail {f : ℕ → ℂ} {L : ℂ} (c : ℕ → ℂ) (C : ℝ)
    (hle : ∀ N : ℕ, ‖L - f N‖ ≤ Real.sqrt (∑' k : ℕ, ‖c (N + 1 + k)‖ ^ 2) * C) :
    Tendsto f atTop (𝓝 L) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have htail : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, ‖c (N + 1 + k)‖ ^ 2) atTop (𝓝 0) :=
    ((tendsto_sum_nat_add (fun n ↦ ‖c n‖ ^ 2)).comp
      (tendsto_add_atTop_nat 1)).congr fun N ↦ tsum_congr fun k ↦ by rw [Nat.add_comm]
  have hlim : Tendsto (fun N : ℕ ↦ Real.sqrt (∑' k : ℕ, ‖c (N + 1 + k)‖ ^ 2) * C)
      atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, zero_mul] using htail.sqrt.mul_const C
  refine squeeze_zero_norm (fun N ↦ ?_) hlim
  rw [norm_sub_rev]
  exact hle N

/-- Pointwise convergence `a_N(ρ) → a(ρ)` as `N → ∞` on the open upper half-plane `0 < Im ρ`. -/
theorem tendsto_zsScatteringAPartialSum_of_im_pos {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume)
    {ρ : ℂ} (hρ : 0 < ρ.im) :
    Tendsto (fun N : ℕ ↦ zsScatteringAPartialSum q N ρ) atTop (𝓝 (scatteringA q ρ)) := by
  have hφ1 := tendsto_zero_of_norm_sub_le_tail (zsLeftSPPSCoeff q 0) _ fun N ↦ by
    simpa only [zsLeftSPPSTailNorm_apply] using
      norm_zsJostPhi_fst_sub_partialSum_le hq_pc1 hsq hqp hρ 0 N
  have hφ2 := tendsto_zero_of_norm_sub_le_tail (zsLeftSPPSCoeff q 0) _ fun N ↦ by
    simpa only [zsLeftSPPSTailNorm_apply] using
      norm_zsJostPhi_snd_sub_partialSum_le hq_pc1 hsq hqp hρ 0 N
  have hψ1 := tendsto_zero_of_norm_sub_le_tail (zsRightSPPSCoeff q 0) _ fun N ↦ by
    simpa only [zsRightSPPSTailNorm_apply] using
      norm_zsJostPsi_fst_sub_partialSum_le hq_pc1 hsq hqp hρ 0 N
  have hψ2 := tendsto_zero_of_norm_sub_le_tail (zsRightSPPSCoeff q 0) _ fun N ↦ by
    simpa only [zsRightSPPSTailNorm_apply] using
      norm_zsJostPsi_snd_sub_partialSum_le hq_pc1 hsq hqp hρ 0 N
  simp_rw [zsScatteringAPartialSum_eq_wronskian, scatteringA_apply, zsWronskian_apply]
  exact (hφ1.mul hψ2).sub (hφ2.mul hψ1)

/-- **Erratum 4 counterexample**: for the single-soliton potential `qEx1 1` at `ρ = i / 2`
(`z = 0`), `a(i / 2) = 0` and the repaired `+` SPPS series evaluates to `0`, whereas the
misprinted `-` expression evaluates to `1 / 2 ≠ 0`. -/
theorem erratum4_counterexample :
    scatteringA (qEx1 1) (Complex.I / 2) = 0 ∧
      (1 + (Complex.cayleyUpperToDisk (Complex.I / 2) + 1) * ∑' n : ℕ,
          (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk (Complex.I / 2)) ^ n *
            ((zsLeftSPPSCoeff (qEx1 1) 0 n).re : ℂ)) *
        (1 + (Complex.cayleyUpperToDisk (Complex.I / 2) + 1) * ∑' n : ℕ,
          (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk (Complex.I / 2)) ^ n *
            ((zsRightSPPSCoeff (qEx1 1) 0 n).re : ℂ)) +
        (Complex.cayleyUpperToDisk (Complex.I / 2) + 1) ^ 2 *
          (∑' n : ℕ, (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk (Complex.I / 2)) ^ n *
            ((zsLeftSPPSCoeff (qEx1 1) 0 n).im : ℂ)) *
          (∑' n : ℕ, (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk (Complex.I / 2)) ^ n *
            ((zsRightSPPSCoeff (qEx1 1) 0 n).im : ℂ)) = 0 ∧
      (1 + (Complex.cayleyUpperToDisk (Complex.I / 2) + 1) * ∑' n : ℕ,
          (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk (Complex.I / 2)) ^ n *
            ((zsLeftSPPSCoeff (qEx1 1) 0 n).re : ℂ)) *
        (1 + (Complex.cayleyUpperToDisk (Complex.I / 2) + 1) * ∑' n : ℕ,
          (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk (Complex.I / 2)) ^ n *
            ((zsRightSPPSCoeff (qEx1 1) 0 n).re : ℂ)) -
        (Complex.cayleyUpperToDisk (Complex.I / 2) + 1) ^ 2 *
          (∑' n : ℕ, (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk (Complex.I / 2)) ^ n *
            ((zsLeftSPPSCoeff (qEx1 1) 0 n).im : ℂ)) *
          (∑' n : ℕ, (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk (Complex.I / 2)) ^ n *
            ((zsRightSPPSCoeff (qEx1 1) 0 n).im : ℂ)) = 1 / 2 ∧
      (1 / 2 : ℂ) ≠ 0 := by
  have hpc1 := isPiecewiseC1Real_qEx1 1
  have hsq := integrable_moment_sq_qEx1 zero_lt_one
  have hqp := integrable_moment_deriv_qEx1 zero_lt_one
  have ha0 : scatteringA (qEx1 1) (Complex.I / 2) = 0 :=
    (isZSEigenvalue_iff.mp ((isZSEigenvalue_qEx1_iff zero_lt_one (ρ := Complex.I / 2)).mpr
      (by push_cast; ring))).2
  have hb0 := zsJostPhi_half_I_eq_b0 hpc1 hsq hqp 0
  have ha0_pair := zsJostPsi_half_I_eq_a0 hpc1 hsq hqp 0
  have hφ0 : zsJostPhi (qEx1 1) (Complex.I / 2) 0 = ((1 / 2 : ℂ), -(1 / 2 : ℂ)) := by
    rw [zsJostPhi_qEx1_one_half_I]
    simp only [zero_div, Complex.ofReal_zero, Complex.exp_zero, one_smul, Real.tanh_zero,
      Real.cosh_zero, mul_one, sub_zero]
    norm_num
  have hψ0 : zsJostPsi (qEx1 1) (Complex.I / 2) 0 = (-(1 / 2 : ℂ), (1 / 2 : ℂ)) := by
    rw [zsJostPsi_qEx1 zero_lt_one (by simp), neg_zero, hφ0]
  rw [hφ0] at hb0
  rw [hψ0] at ha0_pair
  simp only [Complex.ofReal_zero, zero_div, Complex.exp_zero, neg_zero, one_mul, neg_mul]
    at hb0 ha0_pair
  have hb_re : ((zsLeftSPPSCoeff (qEx1 1) 0 0).re : ℂ) = -(1 / 2 : ℂ) := by
    linear_combination hb0.1.symm
  have hb_im : ((zsLeftSPPSCoeff (qEx1 1) 0 0).im : ℂ) = -(1 / 2 : ℂ) := hb0.2.symm
  have ha_im : ((zsRightSPPSCoeff (qEx1 1) 0 0).im : ℂ) = 1 / 2 := by
    linear_combination -ha0_pair.1.symm
  have ha_re : ((zsRightSPPSCoeff (qEx1 1) 0 0).re : ℂ) = -(1 / 2 : ℂ) := by
    linear_combination ha0_pair.2.symm
  have htsum_eq : ∀ f : ℕ → ℂ, (∑' n : ℕ, (-1 : ℂ) ^ n *
      (Complex.cayleyUpperToDisk (Complex.I / 2)) ^ n * f n) = f 0 := fun f ↦ by
    rw [Complex.cayleyUpperToDisk_I_div_two, tsum_eq_single 0 (fun n hn ↦ by simp [hn])]
    simp
  refine ⟨ha0, ?_, ?_, by norm_num⟩
  · rw [scatteringA_eq_cayley_tsum hpc1 hsq hqp (by simp)] at ha0
    exact ha0
  · simp_rw [htsum_eq, Complex.cayleyUpperToDisk_I_div_two, zero_add, one_mul, one_pow,
      hb_re, ha_re, hb_im, ha_im]
    norm_num

/-! ### 3. Real-line convergence of `a_N(r)` and `b_N(r)` on `ℝ` -/

private lemma continuous_cayley_ofReal :
    Continuous (fun r : ℝ ↦ Complex.cayleyUpperToDisk (r : ℂ)) := by
  simp_rw [Complex.cayleyUpperToDisk_def]
  refine Continuous.div (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))
    (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)) fun r ↦ ?_
  exact Complex.one_div_two_sub_I_mul_ne_zero (by simp)

private lemma continuous_cayley_series (c : ℕ → ℂ) (N : ℕ) :
    Continuous (fun r : ℝ ↦ ∑ n ∈ Finset.range (N + 1),
      (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk (r : ℂ)) ^ n * c n) :=
  continuous_finsetSum _ fun n _ ↦
    (continuous_const.mul (continuous_cayley_ofReal.pow n)).mul continuous_const

private lemma continuous_zsPhi1PartialSum_real (q : ℝ → ℝ) (N : ℕ) :
    Continuous (fun r : ℝ ↦ zsPhi1PartialSum q 0 N (r : ℂ)) := by
  simp_rw [zsPhi1PartialSum_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  exact continuous_const.add ((continuous_cayley_ofReal.add continuous_const).mul
    (continuous_cayley_series _ N))

private lemma continuous_zsPhi2PartialSum_real (q : ℝ → ℝ) (N : ℕ) :
    Continuous (fun r : ℝ ↦ zsPhi2PartialSum q 0 N (r : ℂ)) := by
  simp_rw [zsPhi2PartialSum_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  exact (continuous_cayley_ofReal.add continuous_const).mul (continuous_cayley_series _ N)

private lemma continuous_zsPsi1PartialSum_real (q : ℝ → ℝ) (N : ℕ) :
    Continuous (fun r : ℝ ↦ zsPsi1PartialSum q 0 N (r : ℂ)) := by
  simp_rw [zsPsi1PartialSum_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_mul,
    one_mul]
  exact ((continuous_cayley_ofReal.add continuous_const).mul (continuous_cayley_series _ N)).neg

private lemma continuous_zsPsi2PartialSum_real (q : ℝ → ℝ) (N : ℕ) :
    Continuous (fun r : ℝ ↦ zsPsi2PartialSum q 0 N (r : ℂ)) := by
  simp_rw [zsPsi2PartialSum_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  exact continuous_const.add ((continuous_cayley_ofReal.add continuous_const).mul
    (continuous_cayley_series _ N))

private lemma aestronglyMeasurable_of_sub_continuous {f g : ℝ → ℂ}
    (hdiff : AEStronglyMeasurable (fun r : ℝ ↦ f r - g r) volume) (hg : Continuous g) :
    AEStronglyMeasurable f volume :=
  (hdiff.add hg.aestronglyMeasurable).congr (Filter.Eventually.of_forall fun _ ↦ sub_add_cancel _ _)

private lemma aestronglyMeasurable_zsJost_real {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) :
    AEStronglyMeasurable (fun r : ℝ ↦ (zsJostPhi q (r : ℂ) 0).1) volume ∧
      AEStronglyMeasurable (fun r : ℝ ↦ (zsJostPhi q (r : ℂ) 0).2) volume ∧
      AEStronglyMeasurable (fun r : ℝ ↦ (zsJostPsi q (r : ℂ) 0).1) volume ∧
      AEStronglyMeasurable (fun r : ℝ ↦ (zsJostPsi q (r : ℂ) 0).2) volume :=
  ⟨aestronglyMeasurable_of_sub_continuous
      (aestronglyMeasurable_of_eLpNorm_ne_top
        ((eLpNorm_zsJostPhi_fst_sub_partialSum_le hq_pc1 hsq hqp 0 0).trans_lt
          ENNReal.ofReal_lt_top).ne)
      (continuous_zsPhi1PartialSum_real q 0),
    aestronglyMeasurable_of_sub_continuous
      (aestronglyMeasurable_of_eLpNorm_ne_top
        ((eLpNorm_zsJostPhi_snd_sub_partialSum_le hq_pc1 hsq hqp 0 0).trans_lt
          ENNReal.ofReal_lt_top).ne)
      (continuous_zsPhi2PartialSum_real q 0),
    aestronglyMeasurable_of_sub_continuous
      (aestronglyMeasurable_of_eLpNorm_ne_top
        ((eLpNorm_zsJostPsi_fst_sub_partialSum_le hq_pc1 hsq hqp 0 0).trans_lt
          ENNReal.ofReal_lt_top).ne)
      (continuous_zsPsi1PartialSum_real q 0),
    aestronglyMeasurable_of_sub_continuous
      (aestronglyMeasurable_of_eLpNorm_ne_top
        ((eLpNorm_zsJostPsi_snd_sub_partialSum_le hq_pc1 hsq hqp 0 0).trans_lt
          ENNReal.ofReal_lt_top).ne)
      (continuous_zsPsi2PartialSum_real q 0)⟩

private lemma norm_le_one_of_sq_add_sq {z₁ z₂ : ℂ} (h : ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 = 1) :
    ‖z₁‖ ≤ 1 ∧ ‖z₂‖ ≤ 1 := by
  have h1 : ‖z₁‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖z₂‖]
  have h2 : ‖z₂‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖z₁‖]
  exact ⟨(sq_le_one_iff_abs_le_one _).mp h1 |>.trans_eq' (abs_of_nonneg (norm_nonneg _)),
    (sq_le_one_iff_abs_le_one _).mp h2 |>.trans_eq' (abs_of_nonneg (norm_nonneg _))⟩

private lemma norm_zsJostPhi_le_one {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (r : ℝ) :
    ‖(zsJostPhi q (r : ℂ) 0).1‖ ≤ 1 ∧ ‖(zsJostPhi q (r : ℂ) 0).2‖ ≤ 1 :=
  norm_le_one_of_sq_add_sq (norm_zsJostPhi_sq_add_sq hq_pc1.continuous
    (hq_pc1.integrable_of_sq_and_deriv_moment hsq hqp) r 0)

private lemma norm_zsJostPsi_le_one {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (r : ℝ) :
    ‖(zsJostPsi q (r : ℂ) 0).1‖ ≤ 1 ∧ ‖(zsJostPsi q (r : ℂ) 0).2‖ ≤ 1 :=
  norm_le_one_of_sq_add_sq (norm_zsJostPsi_sq_add_sq hq_pc1.continuous
    (hq_pc1.integrable_of_sq_and_deriv_moment hsq hqp) r 0)

private lemma tendsto_eLpNorm_two_mul_bounded {u : ℝ → ℂ} {δ : ℕ → ℝ → ℂ}
    (hu_meas : AEStronglyMeasurable u volume) (hu_bd : ∀ r : ℝ, ‖u r‖ ≤ 1)
    (hδ_meas : ∀ N : ℕ, AEStronglyMeasurable (δ N) volume)
    (hδ_lim : Tendsto (fun N : ℕ ↦ eLpNorm (δ N) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun r : ℝ ↦ u r * δ N r) 2 volume) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ_lim (fun _ ↦ bot_le)
    fun N ↦ ?_
  refine eLpNorm_mono (hu_meas.mul (hδ_meas N)) fun r ↦ ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hu_bd r)

private lemma tendsto_eLpNorm_two_mul_bounded_right {u : ℝ → ℂ} {δ : ℕ → ℝ → ℂ}
    (hu_meas : AEStronglyMeasurable u volume) (hu_bd : ∀ r : ℝ, ‖u r‖ ≤ 1)
    (hδ_meas : ∀ N : ℕ, AEStronglyMeasurable (δ N) volume)
    (hδ_lim : Tendsto (fun N : ℕ ↦ eLpNorm (δ N) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun r : ℝ ↦ δ N r * u r) 2 volume) atTop (𝓝 0) := by
  simpa only [mul_comm] using tendsto_eLpNorm_two_mul_bounded hu_meas hu_bd hδ_meas hδ_lim

private lemma tendsto_eLpNorm_one_mul {δ₁ δ₂ : ℕ → ℝ → ℂ}
    (h1_meas : ∀ N : ℕ, AEStronglyMeasurable (δ₁ N) volume)
    (h2_meas : ∀ N : ℕ, AEStronglyMeasurable (δ₂ N) volume)
    (h1_lim : Tendsto (fun N : ℕ ↦ eLpNorm (δ₁ N) 2 volume) atTop (𝓝 0))
    (h2_lim : Tendsto (fun N : ℕ ↦ eLpNorm (δ₂ N) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun r : ℝ ↦ δ₁ N r * δ₂ N r) 1 volume) atTop (𝓝 0) := by
  have hht : ENNReal.HolderTriple 2 2 1 := ⟨by
    simpa [one_div] using ENNReal.inv_two_add_inv_two⟩
  have hmul : Tendsto (fun N : ℕ ↦ eLpNorm (δ₁ N) 2 volume * eLpNorm (δ₂ N) 2 volume)
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul h1_lim (Or.inr ENNReal.zero_ne_top) h2_lim
      (Or.inr ENNReal.zero_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul (fun _ ↦ bot_le)
    fun N ↦ ?_
  simpa only [ENNReal.coe_one, one_mul] using
    eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (hpqr := hht) (μ := volume)
      (fun a b : ℂ ↦ a * b) 1 continuous_mul (h1_meas N) (h2_meas N)
      (Filter.Eventually.of_forall fun _ ↦ by simp)

private lemma tendsto_eLpNorm_add {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : ℕ → ℝ → ℂ}
    (hf : Tendsto (fun N : ℕ ↦ eLpNorm (f N) p volume) atTop (𝓝 0))
    (hg : Tendsto (fun N : ℕ ↦ eLpNorm (g N) p volume) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun r : ℝ ↦ f N r + g N r) p volume) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hf.add hg)
    (fun _ ↦ bot_le) fun N ↦ eLpNorm_add_le hp

private lemma tendsto_eLpNorm_sub {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : ℕ → ℝ → ℂ}
    (hf : Tendsto (fun N : ℕ ↦ eLpNorm (f N) p volume) atTop (𝓝 0))
    (hg : Tendsto (fun N : ℕ ↦ eLpNorm (g N) p volume) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun r : ℝ ↦ f N r - g N r) p volume) atTop (𝓝 0) := by
  have heq : ∀ N, (fun r : ℝ ↦ f N r - g N r) = f N + (-g N) := fun N ↦ by
    ext r; exact sub_eq_add_neg _ _
  simp_rw [heq]
  exact tendsto_eLpNorm_add hp hf (hg.congr fun N ↦ (eLpNorm_neg (g N) p volume).symm)

private lemma tendsto_integral_Icc_norm_of_l2_add_l1 {F : ℕ → ℝ → ℂ} {G : ℝ → ℂ}
    {g₂ g₁ : ℕ → ℝ → ℂ} (hsub : ∀ N (r : ℝ), G r - F N r = g₂ N r + g₁ N r)
    (hg₂_meas : ∀ N, AEStronglyMeasurable (g₂ N) volume)
    (hg₂_lim : Tendsto (fun N ↦ eLpNorm (g₂ N) 2 volume) atTop (𝓝 0))
    (hg₁_lim : Tendsto (fun N ↦ eLpNorm (g₁ N) 1 volume) atTop (𝓝 0)) (R : ℝ) :
    Tendsto (fun N : ℕ ↦ ∫ r in Icc (-R) R, ‖G r - F N r‖) atTop (𝓝 0) := by
  set μR : Measure ℝ := volume.restrict (Icc (-R) R)
  have hfin : μR Set.univ < ∞ := by
    simp only [μR, Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top
  have hpow_ne : μR Set.univ ^ (1 / 2 : ℝ) ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne).ne
  have hg₂_le : ∀ N, eLpNorm (g₂ N) 1 μR ≤ eLpNorm (g₂ N) 2 volume * μR Set.univ ^ (1 / 2 : ℝ) :=
    fun N ↦ by
      have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μR) (p := 1) (q := 2) (by norm_num)
        ((hg₂_meas N).mono_measure Measure.restrict_le_self)
      rw [show 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) by norm_num] at h1
      exact h1.trans (mul_le_mul' (eLpNorm_mono_measure _ Measure.restrict_le_self) le_rfl)
  have hg₂_Icc : Tendsto (fun N ↦ eLpNorm (g₂ N) 1 μR) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.mul_const hg₂_lim (Or.inr hpow_ne))
      (fun _ ↦ bot_le) hg₂_le
  have hg₁_Icc : Tendsto (fun N ↦ eLpNorm (g₁ N) 1 μR) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg₁_lim (fun _ ↦ bot_le) fun N ↦
      eLpNorm_mono_measure _ Measure.restrict_le_self
  have hsum_Icc : Tendsto (fun N ↦ eLpNorm (fun r ↦ G r - F N r) 1 μR) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hg₂_Icc.add hg₁_Icc) (fun _ ↦ bot_le) fun N ↦ ?_
    rw [show (fun r ↦ G r - F N r) = g₂ N + g₁ N from funext (hsub N)]
    exact eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 1)
  have hofReal : Tendsto (fun N ↦ ENNReal.ofReal (∫ r in Icc (-R) R, ‖G r - F N r‖))
      atTop (𝓝 0) := by
    refine hsum_Icc.congr' ?_
    filter_upwards [(hg₂_lim.eventually (Iio_mem_nhds ENNReal.zero_lt_top)),
      (hg₁_lim.eventually (Iio_mem_nhds ENNReal.zero_lt_top))] with N hN2 hN1
    have hlt2 : eLpNorm (g₂ N) 1 μR < ∞ :=
      (hg₂_le N).trans_lt (ENNReal.mul_lt_top hN2 hpow_ne.lt_top)
    have hlt1 : eLpNorm (g₁ N) 1 μR < ∞ :=
      (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt hN1
    have hint : Integrable (fun r ↦ G r - F N r) μR := by
      rw [← memLp_one_iff_integrable,
        show (fun r ↦ G r - F N r) = g₂ N + g₁ N from funext (hsub N)]
      exact MemLp.add hlt2 hlt1
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hint]
  have htoReal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hofReal
  simp only [ENNReal.toReal_zero] at htoReal
  exact htoReal.congr fun N ↦ ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)

private lemma tendstoInMeasure_of_sub_eq_l2_add_l1 {F : ℕ → ℝ → ℂ} {G : ℝ → ℂ}
    {g₂ g₁ : ℕ → ℝ → ℂ} (hsub : ∀ N (r : ℝ), G r - F N r = g₂ N r + g₁ N r)
    (hg₂_lim : Tendsto (fun N ↦ eLpNorm (g₂ N) 2 volume) atTop (𝓝 0))
    (hg₁_lim : Tendsto (fun N ↦ eLpNorm (g₁ N) 1 volume) atTop (𝓝 0)) :
    TendstoInMeasure volume F atTop G := by
  have hm₂ : TendstoInMeasure volume g₂ atTop 0 :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) (by simpa using hg₂_lim)
  have hm₁ : TendstoInMeasure volume g₁ atTop 0 :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 1) (by norm_num) (by simpa using hg₁_lim)
  rw [tendstoInMeasure_iff_norm] at hm₂ hm₁ ⊢
  intro ε hε
  have hm2' := hm₂ (ε / 2) (half_pos hε)
  have hm1' := hm₁ (ε / 2) (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hm2'.add hm1') (fun _ ↦ bot_le) fun N ↦ ?_
  have hsub_set : {r : ℝ | ε ≤ ‖F N r - G r‖} ⊆
      {r : ℝ | ε / 2 ≤ ‖g₂ N r‖} ∪ {r : ℝ | ε / 2 ≤ ‖g₁ N r‖} := by
    intro r hr
    simp only [Set.mem_ofPred_eq] at hr ⊢
    rw [norm_sub_rev, hsub N r] at hr
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    linarith [norm_add_le (g₂ N r) (g₁ N r)]
  exact (measure_mono hsub_set).trans (measure_union_le _ _)

private lemma scatteringA_sub_partialSum_decomp {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) :
    ∃ g₂ g₁ : ℕ → ℝ → ℂ,
      (∀ N (r : ℝ),
        scatteringA q (r : ℂ) - zsScatteringAPartialSum q N (r : ℂ) = g₂ N r + g₁ N r) ∧
      (∀ N, AEStronglyMeasurable (g₂ N) volume) ∧
      (∀ N, AEStronglyMeasurable (g₁ N) volume) ∧
      Tendsto (fun N ↦ eLpNorm (g₂ N) 2 volume) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ eLpNorm (g₁ N) 1 volume) atTop (𝓝 0) := by
  let φ₁ : ℝ → ℂ := fun r ↦ (zsJostPhi q (r : ℂ) 0).1
  let φ₂ : ℝ → ℂ := fun r ↦ (zsJostPhi q (r : ℂ) 0).2
  let ψ₁ : ℝ → ℂ := fun r ↦ (zsJostPsi q (r : ℂ) 0).1
  let ψ₂ : ℝ → ℂ := fun r ↦ (zsJostPsi q (r : ℂ) 0).2
  let δφ₁ : ℕ → ℝ → ℂ := fun N r ↦ φ₁ r - zsPhi1PartialSum q 0 N (r : ℂ)
  let δφ₂ : ℕ → ℝ → ℂ := fun N r ↦ φ₂ r - zsPhi2PartialSum q 0 N (r : ℂ)
  let δψ₁ : ℕ → ℝ → ℂ := fun N r ↦ ψ₁ r - zsPsi1PartialSum q 0 N (r : ℂ)
  let δψ₂ : ℕ → ℝ → ℂ := fun N r ↦ ψ₂ r - zsPsi2PartialSum q 0 N (r : ℂ)
  let g₂ : ℕ → ℝ → ℂ := fun N r ↦
    (δφ₁ N r * ψ₂ r + φ₁ r * δψ₂ N r) - (δφ₂ N r * ψ₁ r + φ₂ r * δψ₁ N r)
  let g₁ : ℕ → ℝ → ℂ := fun N r ↦ δφ₂ N r * δψ₁ N r - δφ₁ N r * δψ₂ N r
  obtain ⟨hφ1_m, hφ2_m, hψ1_m, hψ2_m⟩ := aestronglyMeasurable_zsJost_real hq_pc1 hsq hqp
  have hδφ1_m : ∀ N, AEStronglyMeasurable (δφ₁ N) volume := fun N ↦
    hφ1_m.sub (continuous_zsPhi1PartialSum_real q N).aestronglyMeasurable
  have hδφ2_m : ∀ N, AEStronglyMeasurable (δφ₂ N) volume := fun N ↦
    hφ2_m.sub (continuous_zsPhi2PartialSum_real q N).aestronglyMeasurable
  have hδψ1_m : ∀ N, AEStronglyMeasurable (δψ₁ N) volume := fun N ↦
    hψ1_m.sub (continuous_zsPsi1PartialSum_real q N).aestronglyMeasurable
  have hδψ2_m : ∀ N, AEStronglyMeasurable (δψ₂ N) volume := fun N ↦
    hψ2_m.sub (continuous_zsPsi2PartialSum_real q N).aestronglyMeasurable
  have hδφ1_l := tendsto_zsPhi1PartialSum_eLpNorm hq_pc1 hsq hqp 0
  have hδφ2_l := tendsto_zsPhi2PartialSum_eLpNorm hq_pc1 hsq hqp 0
  have hδψ1_l := tendsto_zsPsi1PartialSum_eLpNorm hq_pc1 hsq hqp 0
  have hδψ2_l := tendsto_zsPsi2PartialSum_eLpNorm hq_pc1 hsq hqp 0
  refine ⟨g₂, g₁, fun N r ↦ ?_, fun N ↦ ?_, fun N ↦ ?_, ?_, ?_⟩
  · rw [scatteringA_apply, zsWronskian_apply, zsScatteringAPartialSum_eq_wronskian]
    dsimp only [g₂, g₁, δφ₁, δφ₂, δψ₁, δψ₂, φ₁, φ₂, ψ₁, ψ₂]; ring
  · exact (((hδφ1_m N).mul hψ2_m).add (hφ1_m.mul (hδψ2_m N))).sub
      (((hδφ2_m N).mul hψ1_m).add (hφ2_m.mul (hδψ1_m N)))
  · exact ((hδφ2_m N).mul (hδψ1_m N)).sub ((hδφ1_m N).mul (hδψ2_m N))
  · refine tendsto_eLpNorm_sub (by norm_num)
      (tendsto_eLpNorm_add (by norm_num)
        (tendsto_eLpNorm_two_mul_bounded_right hψ2_m
          (fun r ↦ (norm_zsJostPsi_le_one hq_pc1 hsq hqp r).2) hδφ1_m hδφ1_l)
        (tendsto_eLpNorm_two_mul_bounded hφ1_m
          (fun r ↦ (norm_zsJostPhi_le_one hq_pc1 hsq hqp r).1) hδψ2_m hδψ2_l))
      (tendsto_eLpNorm_add (by norm_num)
        (tendsto_eLpNorm_two_mul_bounded_right hψ1_m
          (fun r ↦ (norm_zsJostPsi_le_one hq_pc1 hsq hqp r).1) hδφ2_m hδφ2_l)
        (tendsto_eLpNorm_two_mul_bounded hφ2_m
          (fun r ↦ (norm_zsJostPhi_le_one hq_pc1 hsq hqp r).2) hδψ1_m hδψ1_l))
  · exact tendsto_eLpNorm_sub (by norm_num)
      (tendsto_eLpNorm_one_mul hδφ2_m hδψ1_m hδφ2_l hδψ1_l)
      (tendsto_eLpNorm_one_mul hδφ1_m hδψ2_m hδφ1_l hδψ2_l)

private lemma scatteringB_sub_partialSum_decomp {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) :
    ∃ g₂ g₁ : ℕ → ℝ → ℂ,
      (∀ N (r : ℝ), scatteringB q r - zsScatteringBPartialSum q N r = g₂ N r + g₁ N r) ∧
      (∀ N, AEStronglyMeasurable (g₂ N) volume) ∧
      (∀ N, AEStronglyMeasurable (g₁ N) volume) ∧
      Tendsto (fun N ↦ eLpNorm (g₂ N) 2 volume) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ eLpNorm (g₁ N) 1 volume) atTop (𝓝 0) := by
  let φ₁ : ℝ → ℂ := fun r ↦ (zsJostPhi q (r : ℂ) 0).1
  let φ₂ : ℝ → ℂ := fun r ↦ (zsJostPhi q (r : ℂ) 0).2
  let ψ₁ : ℝ → ℂ := fun r ↦ (zsJostPsi q (r : ℂ) 0).1
  let ψ₂ : ℝ → ℂ := fun r ↦ (zsJostPsi q (r : ℂ) 0).2
  let δφ₁ : ℕ → ℝ → ℂ := fun N r ↦ φ₁ r - zsPhi1PartialSum q 0 N (r : ℂ)
  let δφ₂ : ℕ → ℝ → ℂ := fun N r ↦ φ₂ r - zsPhi2PartialSum q 0 N (r : ℂ)
  let δψ₁ : ℕ → ℝ → ℂ := fun N r ↦ ψ₁ r - zsPsi1PartialSum q 0 N (r : ℂ)
  let δψ₂ : ℕ → ℝ → ℂ := fun N r ↦ ψ₂ r - zsPsi2PartialSum q 0 N (r : ℂ)
  let sψ₁ : ℝ → ℂ := fun r ↦ star (ψ₁ r)
  let sψ₂ : ℝ → ℂ := fun r ↦ star (ψ₂ r)
  let sδψ₁ : ℕ → ℝ → ℂ := fun N r ↦ star (δψ₁ N r)
  let sδψ₂ : ℕ → ℝ → ℂ := fun N r ↦ star (δψ₂ N r)
  let g₂ : ℕ → ℝ → ℂ := fun N r ↦
    (sδψ₂ N r * φ₂ r + sψ₂ r * δφ₂ N r) + (sδψ₁ N r * φ₁ r + sψ₁ r * δφ₁ N r)
  let g₁ : ℕ → ℝ → ℂ := fun N r ↦ -(sδψ₂ N r * δφ₂ N r + sδψ₁ N r * δφ₁ N r)
  obtain ⟨hφ1_m, hφ2_m, hψ1_m, hψ2_m⟩ := aestronglyMeasurable_zsJost_real hq_pc1 hsq hqp
  have hsψ1_m : AEStronglyMeasurable sψ₁ volume :=
    Complex.continuous_conj.comp_aestronglyMeasurable hψ1_m
  have hsψ2_m : AEStronglyMeasurable sψ₂ volume :=
    Complex.continuous_conj.comp_aestronglyMeasurable hψ2_m
  have hδφ1_m : ∀ N, AEStronglyMeasurable (δφ₁ N) volume := fun N ↦
    hφ1_m.sub (continuous_zsPhi1PartialSum_real q N).aestronglyMeasurable
  have hδφ2_m : ∀ N, AEStronglyMeasurable (δφ₂ N) volume := fun N ↦
    hφ2_m.sub (continuous_zsPhi2PartialSum_real q N).aestronglyMeasurable
  have hδψ1_m : ∀ N, AEStronglyMeasurable (δψ₁ N) volume := fun N ↦
    hψ1_m.sub (continuous_zsPsi1PartialSum_real q N).aestronglyMeasurable
  have hδψ2_m : ∀ N, AEStronglyMeasurable (δψ₂ N) volume := fun N ↦
    hψ2_m.sub (continuous_zsPsi2PartialSum_real q N).aestronglyMeasurable
  have hsδψ1_m : ∀ N, AEStronglyMeasurable (sδψ₁ N) volume := fun N ↦
    Complex.continuous_conj.comp_aestronglyMeasurable (hδψ1_m N)
  have hsδψ2_m : ∀ N, AEStronglyMeasurable (sδψ₂ N) volume := fun N ↦
    Complex.continuous_conj.comp_aestronglyMeasurable (hδψ2_m N)
  have hδφ1_l := tendsto_zsPhi1PartialSum_eLpNorm hq_pc1 hsq hqp 0
  have hδφ2_l := tendsto_zsPhi2PartialSum_eLpNorm hq_pc1 hsq hqp 0
  have hδψ1_l := tendsto_zsPsi1PartialSum_eLpNorm hq_pc1 hsq hqp 0
  have hδψ2_l := tendsto_zsPsi2PartialSum_eLpNorm hq_pc1 hsq hqp 0
  have hsδψ1_l : Tendsto (fun N ↦ eLpNorm (sδψ₁ N) 2 volume) atTop (𝓝 0) :=
    hδψ1_l.congr fun N ↦ (eLpNorm_congr_norm_ae (hsδψ1_m N) (hδψ1_m N)
      (Filter.Eventually.of_forall fun r ↦ norm_star _)).symm
  have hsδψ2_l : Tendsto (fun N ↦ eLpNorm (sδψ₂ N) 2 volume) atTop (𝓝 0) :=
    hδψ2_l.congr fun N ↦ (eLpNorm_congr_norm_ae (hsδψ2_m N) (hδψ2_m N)
      (Filter.Eventually.of_forall fun r ↦ norm_star _)).symm
  refine ⟨g₂, g₁, fun N r ↦ ?_, fun N ↦ ?_, fun N ↦ ?_, ?_, ?_⟩
  · rw [scatteringB_apply, zsWronskian_apply, zsTilde_apply, zsJostPsi_neg_real,
      zsScatteringBPartialSum_eq_wronskian]
    dsimp only [g₂, g₁, sδψ₁, sδψ₂, sψ₁, sψ₂, δφ₁, δφ₂, δψ₁, δψ₂, φ₁, φ₂, ψ₁, ψ₂]
    simp only [star_sub]; ring
  · exact (((hsδψ2_m N).mul hφ2_m).add (hsψ2_m.mul (hδφ2_m N))).add
      (((hsδψ1_m N).mul hφ1_m).add (hsψ1_m.mul (hδφ1_m N)))
  · exact (((hsδψ2_m N).mul (hδφ2_m N)).add ((hsδψ1_m N).mul (hδφ1_m N))).neg
  · refine tendsto_eLpNorm_add (by norm_num)
      (tendsto_eLpNorm_add (by norm_num)
        (tendsto_eLpNorm_two_mul_bounded_right hφ2_m
          (fun r ↦ (norm_zsJostPhi_le_one hq_pc1 hsq hqp r).2) hsδψ2_m hsδψ2_l)
        (tendsto_eLpNorm_two_mul_bounded hsψ2_m
          (fun r ↦ by simpa [sψ₂, ψ₂] using (norm_zsJostPsi_le_one hq_pc1 hsq hqp r).2)
          hδφ2_m hδφ2_l))
      (tendsto_eLpNorm_add (by norm_num)
        (tendsto_eLpNorm_two_mul_bounded_right hφ1_m
          (fun r ↦ (norm_zsJostPhi_le_one hq_pc1 hsq hqp r).1) hsδψ1_m hsδψ1_l)
        (tendsto_eLpNorm_two_mul_bounded hsψ1_m
          (fun r ↦ by simpa [sψ₁, ψ₁] using (norm_zsJostPsi_le_one hq_pc1 hsq hqp r).1)
          hδφ1_m hδφ1_l))
  · exact (tendsto_eLpNorm_add (by norm_num)
      (tendsto_eLpNorm_one_mul hsδψ2_m hδφ2_m hsδψ2_l hδφ2_l)
      (tendsto_eLpNorm_one_mul hsδψ1_m hδφ1_m hsδψ1_l hδφ1_l)).congr
      fun N ↦ (eLpNorm_neg _ 1 volume).symm

/-- Local `L¹([-R, R])` convergence of the SPPS partial sums `a_N(r)` to `a(r)` for every
`R : ℝ`. -/
theorem tendsto_integral_Icc_norm_scatteringA_sub_partialSum {q : ℝ → ℝ}
    (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (R : ℝ) :
    Tendsto (fun N : ℕ ↦
        ∫ r in Icc (-R) R, ‖scatteringA q (r : ℂ) - zsScatteringAPartialSum q N (r : ℂ)‖)
      atTop (𝓝 0) := by
  obtain ⟨g₂, g₁, hsub, hg2m, _, hg2l, hg1l⟩ :=
    scatteringA_sub_partialSum_decomp hq_pc1 hsq hqp
  exact tendsto_integral_Icc_norm_of_l2_add_l1 hsub hg2m hg2l hg1l R

/-- Local `L¹([-R, R])` convergence of the SPPS partial sums `b_N(r)` to `b(r)` for every
`R : ℝ`. -/
theorem tendsto_integral_Icc_norm_scatteringB_sub_partialSum {q : ℝ → ℝ}
    (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (R : ℝ) :
    Tendsto (fun N : ℕ ↦
        ∫ r in Icc (-R) R, ‖scatteringB q r - zsScatteringBPartialSum q N r‖)
      atTop (𝓝 0) := by
  obtain ⟨g₂, g₁, hsub, hg2m, _, hg2l, hg1l⟩ :=
    scatteringB_sub_partialSum_decomp hq_pc1 hsq hqp
  exact tendsto_integral_Icc_norm_of_l2_add_l1 hsub hg2m hg2l hg1l R

/-- Global convergence in Lebesgue measure on `ℝ` of `a_N(r)` to `a(r)`. -/
theorem tendstoInMeasure_zsScatteringAPartialSum {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) :
    TendstoInMeasure volume (fun (N : ℕ) (r : ℝ) ↦ zsScatteringAPartialSum q N (r : ℂ))
      atTop (fun r : ℝ ↦ scatteringA q (r : ℂ)) := by
  obtain ⟨g₂, g₁, hsub, _, _, hg2l, hg1l⟩ :=
    scatteringA_sub_partialSum_decomp hq_pc1 hsq hqp
  exact tendstoInMeasure_of_sub_eq_l2_add_l1 hsub hg2l hg1l

/-- Global convergence in Lebesgue measure on `ℝ` of `b_N(r)` to `b(r)`. -/
theorem tendstoInMeasure_zsScatteringBPartialSum {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) :
    TendstoInMeasure volume (fun (N : ℕ) (r : ℝ) ↦ zsScatteringBPartialSum q N r)
      atTop (scatteringB q) := by
  obtain ⟨g₂, g₁, hsub, _, _, hg2l, hg1l⟩ :=
    scatteringB_sub_partialSum_decomp hq_pc1 hsq hqp
  exact tendstoInMeasure_of_sub_eq_l2_add_l1 hsub hg2l hg1l

/-- Combined Section 4 parity summary for `a`, `b`, and discrete eigenvalues across the imaginary
axis. -/
theorem scattering_parity_summary (q : ℝ → ℝ) (ρ : ℂ) (r : ℝ) :
    scatteringA q (-star ρ) = star (scatteringA q ρ) ∧
      scatteringB q (-r) = star (scatteringB q r) ∧
      (IsZSEigenvalue q (-star ρ) ↔ IsZSEigenvalue q ρ) :=
  ⟨scatteringA_neg_star q ρ, scatteringB_neg q r, isZSEigenvalue_neg_star_iff⟩

/-! ### 4. Remark on truncation parameter choice (`ε_L` and `ε_R`) -/

/-- Left endpoint-summation discrepancy `ε_L(N)` comparing `∑_{n=0}^N b_n(0)` against
`(1 / 2) ∫_{-∞}^0 q₁(t) dt`. -/
@[nolint defsWithUnderscore]
noncomputable def truncationErrLeft (q : ℝ → ℝ) (N : ℕ) : ℝ :=
  ‖(∑ n ∈ Finset.range (N + 1), zsLeftSPPSCoeff q 0 n) -
    (1 / 2 : ℂ) * ∫ t in Iio (0 : ℝ), zsPot1 q t‖

theorem truncationErrLeft_def : truncationErrLeft = fun q N ↦
    ‖(∑ n ∈ Finset.range (N + 1), zsLeftSPPSCoeff q 0 n) -
      (1 / 2 : ℂ) * ∫ t in Iio (0 : ℝ), zsPot1 q t‖ := by
  rfl

@[simp] theorem truncationErrLeft_apply (q : ℝ → ℝ) (N : ℕ) :
    truncationErrLeft q N =
      ‖(∑ n ∈ Finset.range (N + 1), zsLeftSPPSCoeff q 0 n) -
        (1 / 2 : ℂ) * ∫ t in Iio (0 : ℝ), zsPot1 q t‖ := by
  rfl

/-- Right endpoint-summation discrepancy `ε_R(N)` comparing `∑_{n=0}^N a_n(0)` against
`(1 / 2) ∫_0^∞ q₁(t) dt`. -/
@[nolint defsWithUnderscore]
noncomputable def truncationErrRight (q : ℝ → ℝ) (N : ℕ) : ℝ :=
  ‖(∑ n ∈ Finset.range (N + 1), zsRightSPPSCoeff q 0 n) -
    (1 / 2 : ℂ) * ∫ t in Ioi (0 : ℝ), zsPot1 q t‖

theorem truncationErrRight_def : truncationErrRight = fun q N ↦
    ‖(∑ n ∈ Finset.range (N + 1), zsRightSPPSCoeff q 0 n) -
      (1 / 2 : ℂ) * ∫ t in Ioi (0 : ℝ), zsPot1 q t‖ := by
  rfl

@[simp] theorem truncationErrRight_apply (q : ℝ → ℝ) (N : ℕ) :
    truncationErrRight q N =
      ‖(∑ n ∈ Finset.range (N + 1), zsRightSPPSCoeff q 0 n) -
        (1 / 2 : ℂ) * ∫ t in Ioi (0 : ℝ), zsPot1 q t‖ := by
  rfl

/-- Vanishing of the left endpoint truncation error `ε_L(N) → 0` as `N → ∞`. -/
theorem tendsto_truncationErrLeft {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) :
    Tendsto (truncationErrLeft q) atTop (𝓝 0) := by
  have h := tendsto_sum_schrLeftSPPSCoeff (isFaddeevPotential_zsPot1 hq_pc1 hsq hqp) 0
  simp only [← zsLeftSPPSCoeff_apply] at h
  rw [truncationErrLeft_def]
  simpa only [sub_self, norm_zero] using
    (h.sub (tendsto_const_nhds (x := (1 / 2 : ℂ) * ∫ t in Iio (0 : ℝ), zsPot1 q t))).norm

/-- Vanishing of the right endpoint truncation error `ε_R(N) → 0` as `N → ∞`. -/
theorem tendsto_truncationErrRight {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) :
    Tendsto (truncationErrRight q) atTop (𝓝 0) := by
  have h := tendsto_sum_schrRightSPPSCoeff (isFaddeevPotential_zsPot1 hq_pc1 hsq hqp) 0
  simp only [← zsRightSPPSCoeff_apply] at h
  rw [truncationErrRight_def]
  simpa only [sub_self, norm_zero] using
    (h.sub (tendsto_const_nhds (x := (1 / 2 : ℂ) * ∫ t in Ioi (0 : ℝ), zsPot1 q t))).norm

/-! ### 5. Remark on eigenvalues and norming constants -/

/-- Guarded Cayley-series formula for the norming constant `c(ρ)` at an upper half-plane
eigenvalue `ρ` whenever `ψ₁(ρ, 0) ≠ 0`. -/
theorem normingConstant_eq_cayley_tsum {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume)
    {ρ : ℂ} (hρ : IsZSEigenvalue q ρ) (hψ₁ : (zsJostPsi q ρ 0).1 ≠ 0) :
    normingConstant q ρ =
      -(1 + (Complex.cayleyUpperToDisk ρ + 1) * ∑' n : ℕ, (-1 : ℂ) ^ n *
          (Complex.cayleyUpperToDisk ρ) ^ n * ((zsLeftSPPSCoeff q 0 n).re : ℂ)) /
        ((Complex.cayleyUpperToDisk ρ + 1) * ∑' n : ℕ, (-1 : ℂ) ^ n *
          (Complex.cayleyUpperToDisk ρ) ^ n * ((zsRightSPPSCoeff q 0 n).im : ℂ)) := by
  have hρ_pos : 0 < ρ.im := (isZSEigenvalue_iff.mp hρ).1
  rw [normingConstant_eq_fst_div hψ₁,
    zsJostPhi_fst_eq_cayley_tsum hq_pc1 hsq hqp hρ_pos 0,
    zsJostPsi_fst_eq_cayley_tsum hq_pc1 hsq hqp hρ_pos 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, neg_mul,
    div_neg, neg_div]

/-- Eigenvalue and norming-constant parity across the imaginary axis: if `ρ` is a discrete
eigenvalue, then `-conj ρ` is also an eigenvalue with `c(-conj ρ) = conj c(ρ)`. -/
theorem isZSEigenvalue_neg_star_and_normingConstant {q : ℝ → ℝ} {ρ : ℂ}
    (hρ : IsZSEigenvalue q ρ) :
    IsZSEigenvalue q (-star ρ) ∧ normingConstant q (-star ρ) = star (normingConstant q ρ) :=
  ⟨isZSEigenvalue_neg_star_iff.mpr hρ, normingConstant_neg_star q ρ⟩

private lemma exp_log_two_div_two : Real.exp (Real.log 2 / 2) = Real.sqrt 2 := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos zero_lt_two]; congr 1; ring

private lemma cosh_log_two_div_two : Real.cosh (Real.log 2 / 2) = 3 / (2 * Real.sqrt 2) := by
  rw [Real.cosh_eq, Real.exp_neg, exp_log_two_div_two]
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  field_simp [hs]; linarith

private lemma sinh_log_two_div_two : Real.sinh (Real.log 2 / 2) = 1 / (2 * Real.sqrt 2) := by
  rw [Real.sinh_eq, Real.exp_neg, exp_log_two_div_two]
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  field_simp [hs]; linarith

private lemma tanh_log_two_div_two : Real.tanh (Real.log 2 / 2) = 1 / 3 := by
  rw [Real.tanh_eq_sinh_div_cosh, sinh_log_two_div_two, cosh_log_two_div_two]
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  field_simp [hs]

/-- Boundary counterexample showing why the `ψ₁(ρ, 0) ≠ 0` guard is essential in the Cayley
norming-constant formula: for `q_shift(t) = qEx2 2 (t - log 2 / 2)` at `ρ = i / 2`, `ρ` is a
discrete eigenvalue, yet `ψ₁(i / 2, 0) = 0`, so the formal ratio divides by zero (`= 0`) while
the true norming constant is `√2 ≠ 0`. -/
theorem rem_eigenvalues_zero_psi1_counterexample :
    IsZSEigenvalue (fun t : ℝ ↦ qEx2 2 (t - Real.log 2 / 2)) (Complex.I / 2) ∧
      (zsJostPsi (fun t : ℝ ↦ qEx2 2 (t - Real.log 2 / 2)) (Complex.I / 2) 0).1 = 0 ∧
      -(1 + (Complex.cayleyUpperToDisk (Complex.I / 2) + 1) * ∑' n : ℕ, (-1 : ℂ) ^ n *
          (Complex.cayleyUpperToDisk (Complex.I / 2)) ^ n *
            ((zsLeftSPPSCoeff (fun t : ℝ ↦ qEx2 2 (t - Real.log 2 / 2)) 0 n).re : ℂ)) /
        ((Complex.cayleyUpperToDisk (Complex.I / 2) + 1) * ∑' n : ℕ, (-1 : ℂ) ^ n *
          (Complex.cayleyUpperToDisk (Complex.I / 2)) ^ n *
            ((zsRightSPPSCoeff (fun t : ℝ ↦ qEx2 2 (t - Real.log 2 / 2)) 0 n).im : ℂ)) = 0 ∧
      normingConstant (fun t : ℝ ↦ qEx2 2 (t - Real.log 2 / 2)) (Complex.I / 2) =
        (Real.sqrt 2 : ℂ) ∧
      normingConstant (fun t : ℝ ↦ qEx2 2 (t - Real.log 2 / 2)) (Complex.I / 2) ≠ 0 := by
  let c : ℝ := Real.log 2 / 2
  let q_shift : ℝ → ℝ := fun t ↦ qEx2 2 (t - c)
  have hcont2 : Continuous (qEx2 2) := (isPiecewiseC1Real_qEx2 2).continuous
  have hint2 : Integrable (qEx2 2) volume := integrable_qEx2 zero_lt_two
  have hpc1_s : IsPiecewiseC1Real q_shift := by
    rw [show q_shift = fun t ↦ qEx2 2 (t - c) from rfl, isPiecewiseC1Real_iff]
    intro a b
    simpa [sub_eq_add_neg] using
      ((isPiecewiseC1Real_iff.mp (isPiecewiseC1Real_qEx2 2) (a - c) (b - c)).comp_add_const (-c))
  have hsq_s : Integrable (fun x : ℝ ↦ (1 + |x|) * (q_shift x) ^ 2) volume := by
    refine (((integrable_moment_sq_qEx2 zero_lt_two).comp_sub_right c).const_mul
      (1 + |c|)).mono' (((continuous_const.add continuous_abs).mul
        ((hcont2.comp (continuous_id.sub continuous_const)).pow 2)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have htri : 1 + |x| ≤ (1 + |c|) * (1 + |x - c|) := by
      have hab : |x| ≤ |x - c| + |c| := by simpa using abs_add_le (x - c) c
      nlinarith [abs_nonneg x, abs_nonneg c, abs_nonneg (x - c)]
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
    exact (mul_le_mul_of_nonneg_right htri (sq_nonneg _)).trans_eq (by ring)
  have hqp_s : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q_shift x|) volume := by
    have hd_eq : ∀ x : ℝ, deriv q_shift x = deriv (qEx2 2) (x - c) := fun x ↦ by
      have h1 : ContDiff ℝ 1 (qEx2 2) := by
        rw [qEx2_def]
        exact contDiff_const.div Real.contDiff_cosh fun _ ↦ (Real.cosh_pos _).ne'
      have hd := (h1.differentiable (by norm_num) (x - c)).hasDerivAt
      have hcomp : q_shift = qEx2 2 ∘ (fun t : ℝ ↦ t - c) := rfl
      rw [hcomp]
      simpa using (hd.comp x ((hasDerivAt_id x).sub_const c)).deriv
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (1 + |x|) * |deriv q_shift x|) volume :=
      ((continuous_const.add continuous_abs).measurable.mul
        (continuous_abs.measurable.comp (measurable_deriv q_shift))).aestronglyMeasurable
    refine (((integrable_moment_deriv_qEx2 zero_lt_two).comp_sub_right c).const_mul
      (1 + |c|)).mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
    have htri : 1 + |x| ≤ (1 + |c|) * (1 + |x - c|) := by
      have hab : |x| ≤ |x - c| + |c| := by simpa using abs_add_le (x - c) c
      nlinarith [abs_nonneg x, abs_nonneg c, abs_nonneg (x - c)]
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _)), hd_eq x]
    exact (mul_le_mul_of_nonneg_right htri (abs_nonneg _)).trans_eq (by ring)
  have heig : IsZSEigenvalue q_shift (Complex.I / 2) := by
    rw [isZSEigenvalue_iff]
    refine ⟨by simp, ?_⟩
    rw [scatteringA_comp_sub hcont2 hint2 c (by simp), scatteringA_qEx2_two (by simp)]
    simp
  have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hφ_c : zsJostPhi (qEx2 2) (Complex.I / 2) c =
      Complex.exp ((c / 2 : ℝ) : ℂ) • (-(1 / 3 : ℂ), (0 : ℂ)) := by
    rw [zsJostPhi_qEx2_two_half_I c, tanh_log_two_div_two]
    congr 1; ext <;> simp <;> norm_num
  have hφ_neg_c : zsJostPhi (qEx2 2) (Complex.I / 2) (-c) =
      Complex.exp ((-c / 2 : ℝ) : ℂ) • ((0 : ℂ), -(Real.sqrt 2 : ℂ) / 3) := by
    rw [zsJostPhi_qEx2_two_half_I (-c), Real.tanh_neg, Real.cosh_neg, tanh_log_two_div_two,
      cosh_log_two_div_two]
    congr 1; ext
    · simp; norm_num
    · push_cast; field_simp [hs2_ne]; ring
  have hψ_s : zsJostPsi q_shift (Complex.I / 2) 0 = ((0 : ℂ), -(1 / 3 : ℂ)) := by
    rw [zsJostPsi_comp_sub hcont2 hint2 c (by simp) 0, zero_sub,
      zsJostPsi_qEx2 zero_lt_two (by simp), neg_neg, hφ_c]
    have hexp1 : Complex.I * (Complex.I / 2) * (c : ℂ) = ((-c / 2 : ℝ) : ℂ) := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    have hexp2 : Complex.exp ((-c / 2 : ℝ) : ℂ) * Complex.exp ((c / 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.exp_add]; push_cast; ring_nf; simp
    rw [hexp1]
    ext
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero]
    · simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
      rw [← mul_assoc, hexp2, one_mul]
  have hφ_s : zsJostPhi q_shift (Complex.I / 2) 0 = ((0 : ℂ), -(Real.sqrt 2 : ℂ) / 3) := by
    rw [zsJostPhi_comp_sub hcont2 hint2 c (by simp) 0, zero_sub, hφ_neg_c]
    have hexp1 : -Complex.I * (Complex.I / 2) * (c : ℂ) = ((c / 2 : ℝ) : ℂ) := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    have hexp2 : Complex.exp ((c / 2 : ℝ) : ℂ) * Complex.exp ((-c / 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.exp_add]; push_cast; ring_nf; simp
    rw [hexp1, smul_smul, hexp2, one_smul]
  have hψ1_zero : (zsJostPsi q_shift (Complex.I / 2) 0).1 = 0 := by rw [hψ_s]
  have ha0_im : ((zsRightSPPSCoeff q_shift 0 0).im : ℂ) = 0 := by
    have ha := (zsJostPsi_half_I_eq_a0 hpc1_s hsq_s hqp_s 0).1
    rw [hψ1_zero] at ha
    simp only [Complex.ofReal_zero, zero_div, Complex.exp_zero, neg_zero, neg_mul, one_mul] at ha
    linear_combination -ha.symm
  have htsum_eq : ∀ f : ℕ → ℂ, (∑' n : ℕ, (-1 : ℂ) ^ n *
      (Complex.cayleyUpperToDisk (Complex.I / 2)) ^ n * f n) = f 0 := fun f ↦ by
    rw [Complex.cayleyUpperToDisk_I_div_two, tsum_eq_single 0 (fun n hn ↦ by simp [hn])]
    simp
  have hnc : normingConstant q_shift (Complex.I / 2) = (Real.sqrt 2 : ℂ) := by
    rw [normingConstant_apply, ite_eq_right_iff.mpr (fun h ↦ absurd hψ1_zero h), hφ_s, hψ_s]
    dsimp only
    ring
  refine ⟨heig, hψ1_zero, ?_, hnc, ?_⟩
  · simp_rw [htsum_eq]
    rw [Complex.cayleyUpperToDisk_I_div_two, zero_add, one_mul, ha0_im, mul_zero, div_zero]
  · rw [hnc]; exact hs2_ne

end Papers.arxiv_2505_02169
