module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Derrida, Shahar Lutati, Eliya
   Nachmani, "Toward Optimal ANC: Establishing Mutual Information Lower Bound", arXiv:2505.17877
   (v1), https://arxiv.org/abs/2505.17877v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17877.UnifiedBound

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Complex PSD Non-Negativity and General Jointly WSS Support Bounds

This module extends `arXiv:2505.17877v1` in two directions under standard Lean axioms:

1. **Complex Wiener–Khinchin PSD reality and non-negativity** (`IsComplexWSS.complexPSD_im_eq_zero`,
   `IsComplexWSS.complexPSD_re_nonneg`, `IsComplexWSS.complexPSD_eq_ofReal_re`): Hermitian symmetry
   and Bochner–Fejér Cesàro averaging on arbitrary measures `μ`.
2. **Non-zero-mean jointly WSS processes** (`IsJointlyWSS`, `crossCov`, matching
   `neurips_2025_arxiv.tex` line 144): centering `y - E[y(0)]`, affine-shift LTI and mutual
   information invariance (`ae_antiNoiseLTI_sub_mean_right`, `processPower_sub_const_ge`,
   `trajectoryMutualInfo_sub_const_eq`), and generalized Lemma 2 and Theorem 2 bounds
   (`support_based_*_of_jointlyWSS`,
   `unified_nmseDB_lower_bound_trajectory_gaussian_exp_of_jointlyWSS`).
-/

public section

open ComplexConjugate Filter Finset InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ComplexOrder ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2505_17877

/-! ### 1. Complex Wiener–Khinchin PSD Reality and Non-Negativity -/

section ComplexPSDNonneg

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma card_filter_sub_eq_gwss (m : ℕ) (h : ℤ) :
    #{p ∈ Finset.range m ×ˢ Finset.range m | (p.1 : ℤ) - (p.2 : ℤ) = h} = m - h.natAbs := by
  rw [← Finset.card_range (m - h.natAbs)]; symm
  rcases le_or_gt 0 h with hh | hh
  · refine Finset.card_bij (fun k _ ↦ (k + h.natAbs, k))
      (fun _ hk ↦ by simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_product] at hk ⊢
                     omega)
      (fun _ _ _ _ hab ↦ (Prod.mk.inj hab).2)
      (fun p hp ↦ by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
                     exact ⟨p.2, Finset.mem_range.mpr (by omega), Prod.ext (by omega) rfl⟩)
  · refine Finset.card_bij (fun k _ ↦ (k, k + h.natAbs))
      (fun _ hk ↦ by simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_product] at hk ⊢
                     omega)
      (fun _ _ _ _ hab ↦ (Prod.mk.inj hab).1)
      (fun p hp ↦ by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
                     exact ⟨p.1, Finset.mem_range.mpr (by omega), Prod.ext rfl (by omega)⟩)

private lemma bochner_fejer_tsum_nonneg {g : ℤ → ℝ} (hg_sum : Summable (fun τ : ℤ ↦ |g τ|))
    (hquad : ∀ n : ℕ, 0 ≤ ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, g ((a : ℤ) - (b : ℤ))) :
    0 ≤ ∑' τ : ℤ, g τ := by
  let S : ℕ → ℝ := fun n ↦
    (∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, g ((a : ℤ) - (b : ℤ))) / (n : ℝ)
  have hS_eq {n : ℕ} (hn : 0 < n) : S n = ∑ h ∈ Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ),
      (1 - (h.natAbs : ℝ) / (n : ℝ)) * g h := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    dsimp only [S]; rw [← Finset.sum_product']
    have hmaps : ∀ p ∈ Finset.range n ×ˢ Finset.range n,
        (p.1 : ℤ) - (p.2 : ℤ) ∈ Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ) := fun p hp ↦ by
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp ⊢; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_div]
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    have hle : h.natAbs ≤ n := by simp only [Finset.mem_Icc] at hh; omega
    have hfib : ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter
        (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = h), g ((p.1 : ℤ) - (p.2 : ℤ)) =
          ((n - h.natAbs : ℕ) : ℝ) * g h := by
      rw [Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2],
        Finset.sum_const, card_filter_sub_eq_gwss, nsmul_eq_mul]
    rw [hfib, Nat.cast_sub hle, mul_div_right_comm, sub_div, div_self hn0]
  let F : ℕ → ℤ → ℝ := fun n h ↦
    if h.natAbs < n then (1 - (h.natAbs : ℝ) / (n : ℝ)) * g h else 0
  have hdom : Filter.Tendsto (fun n : ℕ ↦ ∑' h : ℤ, F n h) Filter.atTop (nhds (∑' τ : ℤ, g τ)) :=
    tendsto_tsum_of_dominated_convergence hg_sum (fun h ↦
      (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_div_atTop_nhds_zero_nat (h.natAbs : ℝ))).mul_const (g h) :
          Filter.Tendsto (fun n : ℕ ↦ (1 - (h.natAbs : ℝ) / (n : ℝ)) * g h) Filter.atTop
            (nhds (g h))).congr' (by
        filter_upwards [Filter.eventually_gt_atTop h.natAbs] with n hn
        exact (ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hn)).symm))
      (Eventually.of_forall fun n h ↦ by
        dsimp only [F]; split_ifs with hlt
        · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt hlt)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr ((div_le_one hn_pos).mpr
            (Nat.cast_le.mpr hlt.le)))]
          exact mul_le_of_le_one_left (abs_nonneg _)
            (sub_le_self 1 (div_nonneg (Nat.cast_nonneg _) hn_pos.le))
        · simp)
  have hStend : Filter.Tendsto S Filter.atTop (nhds (∑' τ : ℤ, g τ)) := by
    refine hdom.congr' (by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      rw [tsum_eq_sum (s := Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ)) fun h hh ↦
          ite_eq_right_iff.mpr fun _ ↦ by simp only [Finset.mem_Icc] at hh; omega, hS_eq hn]
      exact Finset.sum_congr rfl fun h hh ↦ ite_eq_left_iff.mpr fun _ ↦ by
        simp only [Finset.mem_Icc] at hh; omega)
  exact ge_of_tendsto' hStend fun n ↦ div_nonneg (hquad n) (Nat.cast_nonneg n)

private lemma star_exp_neg_I_mul (ω : ℝ) (τ : ℤ) :
    star (Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ))) =
      Complex.exp (-Complex.I * (ω : ℂ) * ((-τ : ℤ) : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1; simp [map_mul, Complex.conj_I, Complex.conj_ofReal]

private lemma norm_complexLagAutoCorr_mul_exp {v : ℤ → Ω → ℂ} {μ : Measure Ω} (ω : ℝ) (τ : ℤ) :
    ‖complexLagAutoCorr v μ τ * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ))‖ =
      ‖complexLagAutoCorr v μ τ‖ := by
  have heq : -Complex.I * (ω : ℂ) * (τ : ℂ) = (((-(ω * (τ : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [norm_mul, heq, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- **Reality of Complex Power Spectral Density (`IsComplexWSS`).** -/
theorem IsComplexWSS.complexPSD_im_eq_zero {v : ℤ → Ω → ℂ} {μ : Measure Ω}
    (hv : ProbabilityTheory.IsComplexWSS v μ)
    (hsum : Summable (fun τ : ℤ ↦ ‖complexLagAutoCorr v μ τ‖)) (ω : ℝ) :
    (complexPSD v μ ω).im = 0 := by
  let f : ℤ → ℝ := fun τ ↦
    (complexLagAutoCorr v μ τ * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ))).im
  rw [complexPSD_apply, ProbabilityTheory.dtftResponse_apply,
    Complex.im_tsum (ProbabilityTheory.summable_dtftResponse_term hsum ω)]
  have hneg : (∑' τ : ℤ, f τ) = -(∑' τ : ℤ, f τ) := by
    calc (∑' τ : ℤ, f τ) = ∑' τ : ℤ, f (Equiv.neg ℤ τ) := ((Equiv.neg ℤ).tsum_eq f).symm
      _ = ∑' τ : ℤ, -f τ := tsum_congr fun τ ↦ by
          change (complexLagAutoCorr v μ (-τ) *
              Complex.exp (-Complex.I * (ω : ℂ) * ((-τ : ℤ) : ℂ))).im =
            -(complexLagAutoCorr v μ τ * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ))).im
          rw [complexLagAutoCorr_neg_of_isComplexWSS hv τ, ← star_exp_neg_I_mul, ← star_mul,
            mul_comm (Complex.exp _), Complex.star_def, Complex.conj_im]
      _ = -(∑' τ : ℤ, f τ) := tsum_neg
  change (∑' τ : ℤ, f τ) = 0; linarith

/-- **Real representation of `complexPSD` for `IsComplexWSS`.** -/
theorem IsComplexWSS.complexPSD_eq_ofReal_re {v : ℤ → Ω → ℂ} {μ : Measure Ω}
    (hv : ProbabilityTheory.IsComplexWSS v μ)
    (hsum : Summable (fun τ : ℤ ↦ ‖complexLagAutoCorr v μ τ‖)) (ω : ℝ) :
    complexPSD v μ ω = ((complexPSD v μ ω).re : ℂ) :=
  Complex.ext rfl (by rw [IsComplexWSS.complexPSD_im_eq_zero hv hsum ω, Complex.ofReal_im])

private lemma memLp_sum_range {μ : Measure Ω} {g : ℕ → Ω → ℂ} (hg : ∀ a : ℕ, MemLp (g a) 2 μ) :
    ∀ n : ℕ, MemLp (fun ω' ↦ ∑ a ∈ Finset.range n, g a ω') 2 μ
  | 0 => by simp
  | n + 1 => by
    have h : MemLp (fun ω' ↦ (∑ a ∈ Finset.range n, g a ω') + g n ω') 2 μ :=
      (memLp_sum_range hg n).add (hg n)
    simpa only [Finset.sum_range_succ] using h

private lemma integrable_and_integral_sum_range {μ : Measure Ω} {f : ℕ → Ω → ℂ}
    (hf : ∀ a : ℕ, Integrable (f a) μ) :
    ∀ n : ℕ, Integrable (fun ω' ↦ ∑ a ∈ Finset.range n, f a ω') μ ∧
      (∫ ω', ∑ a ∈ Finset.range n, f a ω' ∂μ) = ∑ a ∈ Finset.range n, ∫ ω', f a ω' ∂μ
  | 0 => by simp
  | n + 1 => by
    have ih := integrable_and_integral_sum_range hf n
    simpa only [Finset.sum_range_succ] using
      ⟨ih.1.add (hf n), (integral_add ih.1 (hf n)).trans (by rw [ih.2])⟩

private lemma integral_ofReal_gwss {μ : Measure Ω} (f : Ω → ℝ) (hf : Integrable f μ) :
    ∫ ω, (f ω : ℂ) ∂μ = ((∫ ω, f ω ∂μ : ℝ) : ℂ) := Complex.ofRealCLM.integral_comp_comm hf

private lemma sum_complexLagAutoCorr_mul_exp_eq_integral_norm_sq {v : ℤ → Ω → ℂ} {μ : Measure Ω}
    (hv : ProbabilityTheory.IsComplexWSS v μ) (ω : ℝ) (n : ℕ) :
    ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
        (complexLagAutoCorr v μ ((a : ℤ) - (b : ℤ)) *
          Complex.exp (-Complex.I * (ω : ℂ) * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ))).re =
      ∫ ω', ‖∑ a ∈ Finset.range n,
        Complex.exp (-Complex.I * (ω : ℂ) * (a : ℂ)) * v a ω'‖ ^ 2 ∂μ := by
  let e : ℤ → ℂ := fun a ↦ Complex.exp (-Complex.I * (ω : ℂ) * (a : ℂ))
  let F : Ω → ℂ := fun ω' ↦ ∑ a ∈ Finset.range n, e a * v a ω'
  have hF_mem : MemLp F 2 μ := memLp_sum_range (fun a ↦ (hv.1 (a : ℤ)).const_mul (e (a : ℤ))) n
  have hF_int : Integrable (fun ω' ↦ ‖F ω'‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hF_mem.aestronglyMeasurable).mp hF_mem
  have hexp (a b : ℕ) : e (a : ℤ) * star (e (b : ℤ)) =
      Complex.exp (-Complex.I * (ω : ℂ) * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ)) := by
    dsimp only [e]; rw [star_exp_neg_I_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  have hti (a b : ℕ) :
      Integrable (fun ω' ↦ (e (a : ℤ) * star (e (b : ℤ))) * (v a ω' * star (v b ω'))) μ :=
    ((hv.1 (a : ℤ)).integrable_mul (hv.1 (b : ℤ)).star).const_mul _
  have hC : ((∫ ω', ‖F ω'‖ ^ 2 ∂μ : ℝ) : ℂ) =
      ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
        complexLagAutoCorr v μ ((a : ℤ) - (b : ℤ)) *
          Complex.exp (-Complex.I * (ω : ℂ) * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ)) := by
    calc ((∫ ω', ‖F ω'‖ ^ 2 ∂μ : ℝ) : ℂ)
        = ∫ ω', ((‖F ω'‖ ^ 2 : ℝ) : ℂ) ∂μ := (integral_ofReal_gwss _ hF_int).symm
      _ = ∫ ω', (∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
            (e (a : ℤ) * star (e (b : ℤ))) * (v a ω' * star (v b ω'))) ∂μ :=
          integral_congr_ae (ae_of_all _ fun ω' ↦ by
            have hnorm : ((‖F ω'‖ ^ 2 : ℝ) : ℂ) = F ω' * star (F ω') := by
              rw [Complex.star_def, Complex.mul_conj']; norm_cast
            dsimp only; rw [hnorm]; dsimp only [F]; rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [star_mul']; ring)
      _ = ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
            complexLagAutoCorr v μ ((a : ℤ) - (b : ℤ)) *
              Complex.exp (-Complex.I * (ω : ℂ) * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ)) := by
          rw [(integrable_and_integral_sum_range (fun a ↦
            (integrable_and_integral_sum_range (hti a) n).1) n).2]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [(integrable_and_integral_sum_range (hti a) n).2]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [integral_const_mul, ← ProbabilityTheory.complexAutoCorr_apply,
            hv.2.2 a b, ← complexLagAutoCorr_apply, hexp, mul_comm]
  have hre := congrArg Complex.re hC
  rw [Complex.ofReal_re, Complex.re_sum] at hre
  simp_rw [Complex.re_sum] at hre
  simpa [F, e] using hre.symm

/-- **Non-Negativity of the Complex Power Spectral Density (Bochner–Fejér theorem for
`IsComplexWSS`).** -/
theorem IsComplexWSS.complexPSD_re_nonneg {v : ℤ → Ω → ℂ} {μ : Measure Ω}
    (hv : ProbabilityTheory.IsComplexWSS v μ)
    (hsum : Summable (fun τ : ℤ ↦ ‖complexLagAutoCorr v μ τ‖)) (ω : ℝ) :
    0 ≤ (complexPSD v μ ω).re := by
  let g : ℤ → ℝ := fun τ ↦
    (complexLagAutoCorr v μ τ * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ))).re
  rw [complexPSD_apply, ProbabilityTheory.dtftResponse_apply,
    Complex.re_tsum (ProbabilityTheory.summable_dtftResponse_term hsum ω)]
  have hg_sum : Summable (fun τ : ℤ ↦ |g τ|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun τ ↦ (Complex.abs_re_le_norm _).trans_eq (norm_complexLagAutoCorr_mul_exp ω τ)) hsum
  refine bochner_fejer_tsum_nonneg hg_sum fun n ↦ ?_
  change 0 ≤ ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, g ((a : ℤ) - (b : ℤ))
  rw [sum_complexLagAutoCorr_mul_exp_eq_integral_norm_sq hv ω n]
  exact integral_nonneg fun _ ↦ sq_nonneg _

end ComplexPSDNonneg

/-! ### 2. General Jointly WSS Processes Without Zero-Mean Controller Output -/

section JointlyWSS

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Two discrete-time real processes $x, y : \mathbb{Z} \to \Omega \to \mathbb{R}$ are jointly
wide-sense stationary (`IsJointlyWSS`) w.r.t. $\mu$ if each is weakly stationary and
$\mathrm{Cov}_\mu(x(n), y(m))$ depends only on $m - n$. -/
@[expose] def IsJointlyWSS (x y : ℤ → Ω → ℝ) (μ : Measure Ω) : Prop :=
  ProbabilityTheory.IsWeaklyStationary x μ ∧ ProbabilityTheory.IsWeaklyStationary y μ ∧
    ∀ n m : ℤ, cov[x n, y m; μ] = cov[x 0, y (m - n); μ]

lemma isJointlyWSS_def (x y : ℤ → Ω → ℝ) (μ : Measure Ω) : IsJointlyWSS x y μ =
    (ProbabilityTheory.IsWeaklyStationary x μ ∧ ProbabilityTheory.IsWeaklyStationary y μ ∧
      ∀ n m : ℤ, cov[x n, y m; μ] = cov[x 0, y (m - n); μ]) := rfl

@[simp, grind =]
lemma isJointlyWSS_iff {x y : ℤ → Ω → ℝ} {μ : Measure Ω} : IsJointlyWSS x y μ ↔
    ProbabilityTheory.IsWeaklyStationary x μ ∧ ProbabilityTheory.IsWeaklyStationary y μ ∧
      ∀ n m : ℤ, cov[x n, y m; μ] = cov[x 0, y (m - n); μ] := Iff.rfl

/-- Lag-$\tau$ cross-covariance $C_{xy}(\tau) = \mathrm{Cov}_\mu(x(0), y(-\tau))$. -/
@[expose] noncomputable def crossCov (x y : ℤ → Ω → ℝ) (μ : Measure Ω) (τ : ℤ) : ℝ :=
  cov[x 0, y (-τ); μ]

lemma crossCov_def (x y : ℤ → Ω → ℝ) (μ : Measure Ω) :
    crossCov x y μ = fun τ ↦ cov[x 0, y (-τ); μ] := rfl

@[simp, grind =]
lemma crossCov_apply (x y : ℤ → Ω → ℝ) (μ : Measure Ω) (τ : ℤ) :
    crossCov x y μ τ = cov[x 0, y (-τ); μ] := rfl

/-- Shift-invariance $\mathrm{Cov}_\mu(x(n), y(n - \tau)) = C_{xy}(\tau)$. -/
theorem IsJointlyWSS.cov_sub_eq_crossCov {x y : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hxy : IsJointlyWSS x y μ) (n τ : ℤ) : cov[x n, y (n - τ); μ] = crossCov x y μ τ := by
  rw [hxy.2.2 n (n - τ), crossCov_apply, sub_sub_cancel_left]

/-- Symmetry of general joint wide-sense stationarity. -/
theorem IsJointlyWSS.symm {x y : ℤ → Ω → ℝ} {μ : Measure Ω} (hxy : IsJointlyWSS x y μ) :
    IsJointlyWSS y x μ := by
  refine ⟨hxy.2.1, hxy.1, fun n m ↦ ?_⟩
  rw [covariance_comm (y n) (x m), hxy.2.2 m n, covariance_comm (y 0) (x (m - n)),
    hxy.2.2 (m - n) 0, zero_sub, neg_sub]

/-- Conjugate-lag symmetry $C_{yx}(\tau) = C_{xy}(-\tau)$ for jointly WSS processes. -/
theorem IsJointlyWSS.crossCov_swap {x y : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hxy : IsJointlyWSS x y μ) (τ : ℤ) : crossCov y x μ τ = crossCov x y μ (-τ) := by
  rw [crossCov_apply, covariance_comm (y 0) (x (-τ)), hxy.2.2 (-τ) 0, zero_sub, crossCov_apply]

/-- Every jointly zero-mean WSS pair is jointly WSS. -/
theorem IsJointlyZeroMeanWSS.isJointlyWSS {x y : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hxy : IsJointlyZeroMeanWSS x y μ) : IsJointlyWSS x y μ := by
  refine ⟨hxy.1.isWeaklyStationary, hxy.2.1.isWeaklyStationary, fun n m ↦ ?_⟩
  simp only [ProbabilityTheory.covariance, hxy.1.integral_eq_zero, hxy.2.1.integral_eq_zero,
    sub_zero]
  exact hxy.2.2 n m

/-- For a jointly zero-mean WSS pair, `crossCov` coincides with `crossCorr`. -/
theorem IsJointlyZeroMeanWSS.crossCov_eq_crossCorr {x y : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hxy : IsJointlyZeroMeanWSS x y μ) (τ : ℤ) :
    crossCov x y μ τ = crossCorr x y μ τ := by
  simp only [crossCov_apply, ProbabilityTheory.covariance, hxy.1.integral_eq_zero,
    hxy.2.1.integral_eq_zero, sub_zero, crossCorr_apply]

/-- Centering $y$ of jointly WSS $(d, y)$ yields jointly zero-mean $(d, y - \mathbb{E}[y(0)])$. -/
theorem IsJointlyWSS.sub_mean_right {d y : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hd0 : IsZeroMeanWSS d μ) (hdy : IsJointlyWSS d y μ) :
    IsJointlyZeroMeanWSS d (fun n ω ↦ y n ω - ∫ ω', y 0 ω' ∂μ) μ := by
  refine ⟨hd0, ⟨hdy.2.1.sub_mean, hdy.2.1.integral_sub_mean⟩, fun n m ↦ ?_⟩
  have hcov (k l : ℤ) : ∫ ω, d k ω * (y l ω - ∫ ω', y 0 ω' ∂μ) ∂μ =
      cov[d k, fun ω ↦ y l ω - ∫ ω', y 0 ω' ∂μ; μ] := by
    simp only [ProbabilityTheory.covariance, hd0.integral_eq_zero k,
      hdy.2.1.integral_sub_mean l, sub_zero]
  rw [hcov n m, hcov 0 (m - n),
    ProbabilityTheory.covariance_sub_const_right ((hdy.2.1.memLp m).integrable one_le_two),
    ProbabilityTheory.covariance_sub_const_right ((hdy.2.1.memLp (m - n)).integrable one_le_two),
    hdy.2.2 n m]

/-- `autoCorr` of $y - \mathbb{E}[y(0)]$ equals `ProbabilityTheory.autocovariance y μ τ`. -/
theorem autoCorr_sub_mean_eq_autocovariance {y : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hy : ProbabilityTheory.IsWeaklyStationary y μ) (τ : ℤ) :
    autoCorr (fun n ω ↦ y n ω - ∫ ω', y 0 ω' ∂μ) μ τ =
      ProbabilityTheory.autocovariance y μ τ := by
  rw [autoCorr_apply]
  have hcov : ∫ ω, (y 0 ω - ∫ ω', y 0 ω' ∂μ) * (y (-τ) ω - ∫ ω', y 0 ω' ∂μ) ∂μ =
      cov[y 0, y (-τ); μ] := by rw [ProbabilityTheory.covariance, hy.integral_eq (-τ)]
  rw [hcov, hy.cov_eq 0 (-τ), zero_sub, neg_neg, ProbabilityTheory.autocovariance_apply]

/-- `crossCorr` of zero-mean WSS $d$ and $y - \mathbb{E}[y(0)]$ equals `crossCov d y μ τ`. -/
theorem crossCorr_sub_mean_right_eq_crossCov {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hd0 : IsZeroMeanWSS d μ) (hdy : IsJointlyWSS d y μ) (τ : ℤ) :
    crossCorr d (fun n ω ↦ y n ω - ∫ ω', y 0 ω' ∂μ) μ τ = crossCov d y μ τ := by
  rw [crossCorr_apply, crossCov_apply, ProbabilityTheory.covariance, hd0.integral_eq_zero 0,
    hdy.2.1.integral_eq (-τ)]
  simp only [sub_zero]

/-- Almost everywhere on $\Omega$, `antiNoiseLTI s y n` decomposes as
`antiNoiseLTI s (y - E[y(0)]) n` plus the deterministic offset `(∑' k, s k) * E[y(0)]`. -/
theorem ae_antiNoiseLTI_sub_mean_right {y : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hy : ProbabilityTheory.IsWeaklyStationary y μ) {s : ℤ → ℝ}
    (hs : Summable (fun k : ℤ ↦ |s k|)) (n : ℤ) :
    ∀ᵐ ω ∂μ, antiNoiseLTI s y n ω =
      antiNoiseLTI s (fun m ω' ↦ y m ω' - ∫ ω'', y 0 ω'' ∂μ) n ω +
        (∑' k : ℤ, s k) * ∫ ω', y 0 ω' ∂μ := by
  let m₀ : ℝ := ∫ ω', y 0 ω' ∂μ
  let C : ℝ := (ProbabilityTheory.autocovariance y μ 0 + m₀ ^ 2 + 1) / 2
  have hC (t : ℤ) : ∫ ω, ‖y t ω‖ ∂μ ≤ C := by
    have hv := variance_eq_sub (hy.memLp t)
    rw [← hy.autocovariance_zero_eq_variance t, hy.integral_eq t] at hv
    have hsq : ∫ ω, (y t ω) ^ 2 ∂μ = ProbabilityTheory.autocovariance y μ 0 + m₀ ^ 2 := by
      change ProbabilityTheory.autocovariance y μ 0 = (∫ ω, (y t ω) ^ 2 ∂μ) - m₀ ^ 2 at hv
      linarith
    have hle : ∫ ω, ‖y t ω‖ ∂μ ≤ ∫ ω, ((y t ω) ^ 2 + (1 : ℝ)) / 2 ∂μ :=
      integral_mono ((hy.memLp t).integrable one_le_two).norm
        (((hy.memLp t).integrable_sq.add (integrable_const (1 : ℝ))).div_const 2) fun ω ↦ by
        have h0 := sq_nonneg (|y t ω| - 1)
        rw [sub_sq, sq_abs, one_pow, mul_one] at h0; rw [Real.norm_eq_abs]; linarith
    exact hle.trans_eq (by
      rw [integral_div, integral_add (hy.memLp t).integrable_sq (integrable_const (1 : ℝ)),
        integral_const, probReal_univ, smul_eq_mul, mul_one, hsq])
  let F : ℤ → Ω → ℝ := fun k ω ↦ s k * y (n - k) ω
  have hF_int (k : ℤ) : Integrable (F k) μ :=
    ((hy.memLp (n - k)).integrable one_le_two).const_mul (s k)
  have hF_sum : Summable (fun k : ℤ ↦ ∫ ω, ‖F k ω‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [show (fun ω ↦ ‖F k ω‖) = fun ω ↦ |s k| * ‖y (n - k) ω‖ from
        funext fun ω ↦ by rw [norm_mul, Real.norm_eq_abs], integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hC (n - k)) (abs_nonneg _)) (hs.mul_right C)
  have htop : (∑' k : ℤ, ∫⁻ ω, ‖F k ω‖ₑ ∂μ) ≠ ∞ := by
    simp_rw [fun k ↦ (ofReal_integral_eq_lintegral_ofReal (hF_int k).norm
      (ae_of_all _ fun _ ↦ norm_nonneg _)).symm ▸
      show ∫⁻ ω, ‖F k ω‖ₑ ∂μ = ∫⁻ ω, ENNReal.ofReal ‖F k ω‖ ∂μ from
        lintegral_congr fun ω ↦ ofReal_norm (F k ω) |>.symm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_sum]
    exact ENNReal.ofReal_ne_top
  have hmeas_enorm (k : ℤ) : AEMeasurable (fun ω ↦ ‖F k ω‖ₑ) μ := (hF_int k).1.eNorm
  have hae : ∀ᵐ ω ∂μ, Summable (fun k : ℤ ↦ F k ω) :=
    (ae_lt_top' (AEMeasurable.tsum hmeas_enorm) (by rwa [lintegral_tsum hmeas_enorm])).mono
      fun _ hω ↦ (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hω.ne)).of_norm
  have hconst_sum : Summable (fun k : ℤ ↦ s k * m₀) := hs.of_abs.mul_right m₀
  filter_upwards [hae] with ω hω
  rw [antiNoiseLTI_apply, ltiFilter_apply, antiNoiseLTI_apply, ltiFilter_apply, ← tsum_mul_right,
    ← ((hω.sub hconst_sum).congr fun k ↦ by dsimp only [F]; ring).tsum_add hconst_sum]
  exact tsum_congr fun k ↦ by change _ = s k * (y (n - k) ω - m₀) + s k * m₀; ring

/-- Subtracting $c$ from a zero-mean WSS process $z$ adds $c^2$ to its average power. -/
theorem processPower_sub_const_eq {z : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hz : IsZeroMeanWSS z μ) (c : ℝ) :
    processPower (fun n ω ↦ z n ω - c) μ = processPower z μ + c ^ 2 := by
  have hsq : Integrable (fun ω ↦ (z 0 ω) ^ 2) μ := (hz.memLp 0).integrable_sq
  have hmul : Integrable (fun ω ↦ 2 * c * z 0 ω) μ :=
    ((hz.memLp 0).integrable one_le_two).const_mul (2 * c)
  have hexp : (fun ω ↦ (z 0 ω - c) ^ 2) = fun ω ↦ ((z 0 ω) ^ 2 - 2 * c * z 0 ω) + c ^ 2 := by
    ext ω; ring
  rw [processPower_apply, hexp,
    integral_add (f := fun ω ↦ (z 0 ω) ^ 2 - 2 * c * z 0 ω) (g := fun _ ↦ c ^ 2)
      (hsq.sub hmul) (integrable_const (c ^ 2)),
    integral_sub (f := fun ω ↦ (z 0 ω) ^ 2) (g := fun ω ↦ 2 * c * z 0 ω) hsq hmul,
    integral_const_mul, hz.integral_eq_zero 0, mul_zero, sub_zero, integral_const, probReal_univ,
    smul_eq_mul, one_mul, processPower_apply]

/-- Subtracting $c$ from a zero-mean WSS process $z$ satisfies $\sigma_z^2 \le \sigma_{z - c}^2$. -/
theorem processPower_sub_const_ge {z : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hz : IsZeroMeanWSS z μ) (c : ℝ) :
    processPower z μ ≤ processPower (fun n ω ↦ z n ω - c) μ := by
  rw [processPower_sub_const_eq hz c]; exact le_add_of_nonneg_right (sq_nonneg c)

private lemma processPower_residualErrorLTI_sub_mean_right_le {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hd0 : IsZeroMeanWSS d μ) (hdy : IsJointlyWSS d y μ)
    {s : ℤ → ℝ} (hs : Summable (fun k : ℤ ↦ |s k|)) :
    processPower (residualErrorLTI d (antiNoiseLTI s (fun m ω ↦ y m ω - ∫ ω', y 0 ω' ∂μ))) μ ≤
      processPower (residualErrorLTI d (antiNoiseLTI s y)) μ := by
  let c : ℝ := (∑' k : ℤ, s k) * ∫ ω', y 0 ω' ∂μ
  refine (processPower_sub_const_ge ((hdy.sub_mean_right hd0).residualErrorLTI hs) c).trans_eq ?_
  rw [processPower_apply, processPower_apply]
  refine integral_congr_ae ?_
  filter_upwards [ae_antiNoiseLTI_sub_mean_right hdy.2.1 hs 0] with ω hω
  dsimp only [residualErrorLTI_apply]; rw [hω]; ring

/-- **Generalized Lemma 2 (Error Power)** for jointly WSS `(d, y)` without zero-mean `y`. -/
theorem support_based_error_power_lower_bound_of_jointlyWSS {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hd0 : IsZeroMeanWSS d μ) (hdy : IsJointlyWSS d y μ)
    (hd_sum : Summable (fun τ : ℤ ↦ |autoCorr d μ τ|))
    (hy_sum : Summable (fun τ : ℤ ↦ |ProbabilityTheory.autocovariance y μ τ|))
    (hdy_sum : Summable (fun τ : ℤ ↦ |crossCov d y μ τ|))
    (p : ℤ → ℝ) {s : ℤ → ℝ} (hs : Summable (fun k : ℤ ↦ |s k|)) :
    uncancelablePower p s d μ ≤ processPower (residualErrorLTI d (antiNoiseLTI s y)) μ :=
  (support_based_error_power_lower_bound (hdy.sub_mean_right hd0) hd_sum
    (hy_sum.congr fun τ ↦ by rw [autoCorr_sub_mean_eq_autocovariance hdy.2.1])
    (hdy_sum.congr fun τ ↦ by rw [crossCorr_sub_mean_right_eq_crossCov hd0 hdy]) p hs).trans
    (processPower_residualErrorLTI_sub_mean_right_le hd0 hdy hs)

/-- **Generalized Lemma 2 (Linear NMSE)** for jointly WSS `(d, y)` without zero-mean `y`. -/
theorem support_based_nmse_lower_bound_of_jointlyWSS {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hd0 : IsZeroMeanWSS d μ) (hdy : IsJointlyWSS d y μ)
    (hd_sum : Summable (fun τ : ℤ ↦ |autoCorr d μ τ|))
    (hy_sum : Summable (fun τ : ℤ ↦ |ProbabilityTheory.autocovariance y μ τ|))
    (hdy_sum : Summable (fun τ : ℤ ↦ |crossCov d y μ τ|))
    (p : ℤ → ℝ) {s : ℤ → ℝ} (hs : Summable (fun k : ℤ ↦ |s k|)) (hpow : 0 < processPower d μ) :
    uncancelablePower p s d μ / processPower d μ ≤
      nmse (residualErrorLTI d (antiNoiseLTI s y)) d μ := by
  rw [nmse_apply]
  exact div_le_div_of_nonneg_right
    (support_based_error_power_lower_bound_of_jointlyWSS hd0 hdy hd_sum hy_sum hdy_sum p hs)
    hpow.le

/-- **Generalized Lemma 2 (Decibel NMSE)** for jointly WSS `(d, y)` without zero-mean `y`. -/
theorem support_based_nmseDB_lower_bound_of_jointlyWSS {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hd0 : IsZeroMeanWSS d μ) (hdy : IsJointlyWSS d y μ)
    (hd_sum : Summable (fun τ : ℤ ↦ |autoCorr d μ τ|))
    (hy_sum : Summable (fun τ : ℤ ↦ |ProbabilityTheory.autocovariance y μ τ|))
    (hdy_sum : Summable (fun τ : ℤ ↦ |crossCov d y μ τ|))
    (p : ℤ → ℝ) {s : ℤ → ℝ} (hs : Summable (fun k : ℤ ↦ |s k|))
    (hpos : 0 < uncancelablePower p s d μ) :
    10 * Real.logb 10 ((∫ ω in uncancelableFreqSet p s, realPSD d μ ω) /
        (∫ ω in -Real.pi..Real.pi, realPSD d μ ω)) ≤
      nmseDB (residualErrorLTI d (antiNoiseLTI s y)) d μ := by
  have hd_pos : 0 < processPower d μ :=
    hpos.trans_le (uncancelablePower_le_processPower hd0 hd_sum p s)
  have hrat_eq : (∫ ω in uncancelableFreqSet p s, realPSD d μ ω) /
      (∫ ω in -Real.pi..Real.pi, realPSD d μ ω) = uncancelablePower p s d μ / processPower d μ :=
    (uncancelablePower_div_processPower_eq_ratio_integrals hd0 hd_sum p s).symm
  have hrat_pos : 0 < (∫ ω in uncancelableFreqSet p s, realPSD d μ ω) /
      (∫ ω in -Real.pi..Real.pi, realPSD d μ ω) := by rw [hrat_eq]; exact div_pos hpos hd_pos
  have hlin :=
    support_based_nmse_lower_bound_of_jointlyWSS hd0 hdy hd_sum hy_sum hdy_sum p hs hd_pos
  rw [← hrat_eq] at hlin; rw [nmseDB_apply, ← toDecibels_apply]
  exact toDecibels_mono hrat_pos hlin

/-- Shifting $y$ by a constant $c$ leaves `trajectoryMutualInfo y d μ n` invariant. -/
theorem trajectoryMutualInfo_sub_const_eq {y d : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (c : ℝ) (n : ℤ) :
    trajectoryMutualInfo (fun m ω ↦ y m ω - c) d μ n = trajectoryMutualInfo y d μ n := by
  let shiftDown : (ℤ → ℝ) → (ℤ → ℝ) := fun g k ↦ g k - c
  let shiftUp : (ℤ → ℝ) → (ℤ → ℝ) := fun g k ↦ g k + c
  have hdown : Measurable shiftDown :=
    measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k).sub measurable_const
  have hup : Measurable shiftUp :=
    measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k).add measurable_const
  let p₁ : Ω → (ℤ → ℝ) × ℝ := fun ω ↦ ((fun k ↦ y k ω), d n ω)
  let p₂ : Ω → (ℤ → ℝ) × ℝ := fun ω ↦ ((fun k ↦ y k ω - c), d n ω)
  have hp₁ : p₁ = Prod.map shiftUp id ∘ p₂ :=
    funext fun ω ↦ Prod.ext (funext fun k ↦ by simp [p₁, p₂, shiftUp]) rfl
  by_cases hAEM : AEMeasurable p₁ μ
  · have hy_aem := measurable_fst.comp_aemeasurable hAEM
    have hd_aem := measurable_snd.comp_aemeasurable hAEM
    refine le_antisymm ?_ ?_
    · rw [trajectoryMutualInfo_apply, trajectoryMutualInfo_apply]
      exact InformationTheory.mutualInfoRV_comp_le hy_aem hd_aem hdown measurable_id
    · rw [trajectoryMutualInfo_apply, trajectoryMutualInfo_apply, show
        (fun ω (k : ℤ) ↦ y k ω) = shiftUp ∘ fun ω (k : ℤ) ↦ y k ω - c from
          funext fun ω ↦ funext fun k ↦ by dsimp only [Function.comp_apply, shiftUp]; ring]
      exact InformationTheory.mutualInfoRV_comp_le (hdown.comp_aemeasurable hy_aem)
        hd_aem hup measurable_id
  · have hAEM₂ : ¬AEMeasurable p₂ μ := fun h ↦ by
      rw [hp₁] at hAEM; exact hAEM ((hup.prodMap measurable_id).comp_aemeasurable h)
    classical
    rw [trajectoryMutualInfo_apply, trajectoryMutualInfo_apply,
      InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfoRV_def]
    change InformationTheory.mutualInfo (μ.map p₂) = InformationTheory.mutualInfo (μ.map p₁)
    simp only [Measure.map_def, hAEM, hAEM₂, ↓reduceDIte]

/-- **Generalized Theorem 2 (Gaussian-Exp Trajectory Bound)** without zero-mean `y`. -/
theorem unified_nmseDB_lower_bound_trajectory_gaussian_exp_of_jointlyWSS
    {d y : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hd0 : IsZeroMeanWSS d μ) (hdy : IsJointlyWSS d y μ)
    (hd_sum : Summable (fun τ : ℤ ↦ |autoCorr d μ τ|))
    (hy_sum : Summable (fun τ : ℤ ↦ |ProbabilityTheory.autocovariance y μ τ|))
    (hdy_sum : Summable (fun τ : ℤ ↦ |crossCov d y μ τ|))
    (p : ℤ → ℝ) {s : ℤ → ℝ} (hs : Summable (fun k : ℤ ↦ |s k|))
    {v : ℝ≥0} (hd : Measurable (d 0)) (hy : ∀ k : ℤ, Measurable (y k))
    (hgauss : μ.map (d 0) = gaussianReal 0 v) (hv : v ≠ 0)
    (hI_top : trajectoryMutualInfo y d μ 0 ≠ ⊤) (hpos : 0 < uncancelablePower p s d μ) :
    max (toDecibels (Real.exp (-2 * trajectoryMutualInfoReal y d μ 0)))
      (10 * Real.logb 10 ((∫ ω in uncancelableFreqSet p s, realPSD d μ ω) /
        (∫ ω in -Real.pi..Real.pi, realPSD d μ ω))) ≤
      nmseDB (residualErrorLTI d (antiNoiseLTI s y)) d μ := by
  let m₀ : ℝ := ∫ ω', y 0 ω' ∂μ
  let yTilde : ℤ → Ω → ℝ := fun m ω ↦ y m ω - m₀
  have hdyTilde := hdy.sub_mean_right hd0
  have hyT_sum : Summable (fun τ : ℤ ↦ |autoCorr yTilde μ τ|) :=
    hy_sum.congr fun τ ↦ by dsimp only [yTilde]; rw [autoCorr_sub_mean_eq_autocovariance hdy.2.1]
  have hdyT_sum : Summable (fun τ : ℤ ↦ |crossCorr d yTilde μ τ|) :=
    hdy_sum.congr fun τ ↦ by dsimp only [yTilde]; rw [crossCorr_sub_mean_right_eq_crossCov hd0 hdy]
  have hI_eq : trajectoryMutualInfo yTilde d μ 0 = trajectoryMutualInfo y d μ 0 :=
    trajectoryMutualInfo_sub_const_eq m₀ 0
  have hbase := unified_nmseDB_lower_bound_trajectory_gaussian_exp hdyTilde hd_sum hyT_sum
    hdyT_sum p hs hd (fun k ↦ (hy k).sub_const m₀) hgauss hv (hI_eq ▸ hI_top) hpos
  rw [show trajectoryMutualInfoReal yTilde d μ 0 = trajectoryMutualInfoReal y d μ 0 by
    rw [trajectoryMutualInfoReal_apply, trajectoryMutualInfoReal_apply, hI_eq]] at hbase
  have hd_pos : 0 < processPower d μ := by
    rw [processPower_apply, integral_sq_of_map_eq_gaussianReal hd hgauss]
    exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  refine hbase.trans (toDecibels_mono (by
    rw [nmse_apply]; exact div_pos (hpos.trans_le
      (support_based_error_power_lower_bound hdyTilde hd_sum hyT_sum hdyT_sum p hs)) hd_pos) ?_)
  rw [nmse_apply, nmse_apply]
  exact div_le_div_of_nonneg_right
    (processPower_residualErrorLTI_sub_mean_right_le hd0 hdy hs) hd_pos.le

end JointlyWSS

end Papers.arxiv_2505_17877
