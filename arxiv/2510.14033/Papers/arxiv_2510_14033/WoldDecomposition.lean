module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iryna Dubovets'ka, Mykhailo Moklyachuk,
   "Minimax Estimation Problem for Periodically Correlated Stochastic Processes",
   arXiv:2510.14033, https://arxiv.org/abs/2510.14033. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14033.PeriodicallyCorrelated

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Functional Series Expansion and Wold Orthogonal Decomposition

This module formalizes the Fourier series representation of the period functional
$\int_0^T \varphi(u) X(u) \, du$ and the unique subordinate Wold orthogonal decomposition
$Z_j = Z_j^r + Z_j^s$ into regular and singular $L_2([0, T); H)$-valued sequences from Section 2
of Dubovets'ka and Moklyachuk (`arXiv:2510.14033`).

## Main declarations

- `Papers.arxiv_2510_14033.periodIntegralProd_eq_tsum`: series representation
  $\int_0^T \varphi(u) X(u)\,du = \sum_{n=0}^\infty a_{\sigma(n)}(\varphi) c_n(X)$.
- `Papers.arxiv_2510_14033.exists_wold_seq_decomposition`,
  `Papers.arxiv_2510_14033.existsUnique_wold_seq_decomposition`: existence and uniqueness of the
  subordinate orthogonal Wold decomposition $Z_j = Z_j^r + Z_j^s$ into regular and singular
  sequences.

## Source correspondence

Corresponds to `New-ArXiv-MinimaxEstimation.tex`:
- Section 2, functional series expansion (lines 118–121): `periodIntegralProd_eq_tsum`.
- Section 2, Wold decomposition (lines 135–138): `exists_wold_seq_decomposition`,
  `existsUnique_wold_seq_decomposition`.

## Formalization Notes

- On lines 119–121, $A\zeta$ is written both as
  $\sum_{j=0}^\infty \sum_{k=1}^\infty a_{kj}\zeta_{kj}$ with
  $a_{kj} = \langle a_j, \tilde{e}_k \rangle$ and with $\vec{a}_j$ permuted by
  $(2k \leftrightarrow 2k+1)$; `periodIntegralProd_eq_tsum` proves the exact identity with
  `paperSwap`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate ENNReal NNReal Real Interval
open MeasureTheory Filter Topology

namespace Papers.arxiv_2510_14033

variable {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)

/-- Series expansion of the period inner product $\int_0^T \varphi(u) X(u) \, du$ in $H$
(lines 118–121), incorporating the `paperSwap` conjugation permutation $\sigma(2m+1) = 2m+2$,
$\sigma(2m+2) = 2m+1$. -/
theorem periodIntegralProd_eq_tsum {T : ℝ} (hT : 0 < T) {φ : ℝ → ℂ} (hφ : Continuous φ)
    (X : PeriodL2 ℙ T) :
    (∫ u in (0 : ℝ)..T, φ u • (X : ℝ → ProbL2 ℙ) u) =
      ∑' n : ℕ, scalarComponentFun T φ (paperSwap n) • pcComponentL2 ℙ T X n := by
  have hint_prod : IntervalIntegrable (fun u : ℝ ↦ φ u • (X : ℝ → ProbL2 ℙ) u) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.continuousOn
    have hX : Integrable (X : ℝ → ProbL2 ℙ) (volume.restrict (Set.Ioc 0 T)) :=
      (Lp.memLp X).integrable one_le_two
    have hae : ∀ᵐ u ∂volume.restrict (Set.Ioc 0 T), ‖φ u‖ ≤ C := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact ae_of_all _ fun u hu ↦ hC u (Set.Ioc_subset_Icc_self hu)
    exact hX.bdd_smul C hφ.aestronglyMeasurable.restrict hae
  have hφ_L2 : MemLp φ 2 (volume.restrict (Set.Ioc 0 T)) :=
    continuous_memLp_periodMeasure hφ
  have hscal1 : Summable (fun m : ℤ ↦ ‖fourierCoeffOn hT φ m‖ ^ 2) :=
    (hasSum_sq_fourierCoeffOn hT hφ_L2).summable
  have hscal2 : Summable (fun n : ℕ ↦ ‖scalarComponentFun T φ (paperSwap n)‖ ^ 2) := by
    have hcomp := (paperSwap.trans paperFreq).summable_iff.mpr hscal1
    refine (hcomp.mul_left T).congr fun n ↦ ?_
    simp only [scalarComponentFun_eq_fourierCoeffOn hT, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hT.le _), mul_pow,
      ← Real.rpow_natCast, ← Real.rpow_mul hT.le]
    norm_num
  have hsummable :
      Summable (fun n : ℕ ↦ scalarComponentFun T φ (paperSwap n) • pcComponentL2 ℙ T X n) := by
    refine Summable.of_norm_bounded
      ((hscal2.add (summable_norm_sq_pcComponentL2 ℙ hT X)).div_const 2) fun n ↦ ?_
    rw [norm_smul]
    nlinarith [sq_nonneg (‖scalarComponentFun T φ (paperSwap n)‖ - ‖pcComponentL2 ℙ T X n‖)]
  refine ext_inner_left ℂ fun v ↦ ?_
  have hcomm := (innerSL ℂ v).intervalIntegral_comp_comm hint_prod
  simp only [innerSL_apply_apply] at hcomm
  rw [← hcomm]
  have htsum_comm :
      ⟪v, ∑' n : ℕ, scalarComponentFun T φ (paperSwap n) • pcComponentL2 ℙ T X n⟫_ℂ =
        ∑' n : ℕ, ⟪v, scalarComponentFun T φ (paperSwap n) • pcComponentL2 ℙ T X n⟫_ℂ :=
    ((innerSL ℂ v).hasSum hsummable.hasSum).tsum_eq.symm
  rw [htsum_comm]
  simp only [inner_smul_right]
  let fYv : ℝ → ProbL2 ℙ := fun u : ℝ ↦ star (φ u) • v
  have hfYv : MemLp fYv 2 (periodMeasure T) :=
    continuous_memLp_periodMeasure ((continuous_star.comp hφ).smul continuous_const)
  let Yv : PeriodL2 ℙ T := MemLp.toLp fYv hfYv
  have hYv_inner : ⟪Yv, X⟫_ℂ = ∫ u in (0 : ℝ)..T, φ u * ⟪v, (X : ℝ → ProbL2 ℙ) u⟫_ℂ := by
    rw [MeasureTheory.L2.inner_def, intervalIntegral.integral_of_le hT.le]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hfYv] with u hu
    rw [hu]
    dsimp [fYv]
    rw [inner_smul_left, starRingEnd_self_apply]
  have hcomp_Yv (n : ℕ) :
      pcComponentL2 ℙ T Yv n = star (scalarComponentFun T φ (paperSwap n)) • v := by
    rw [pcComponentL2_def, pcComponentFun_congr_ae ℙ hT (MemLp.coeFn_toLp hfYv),
      pcComponentFun_def, scalarComponentFun_def, star_mul, Complex.star_def, Complex.conj_ofReal]
    have hsmul_assoc (u : ℝ) :
        (starRingEnd ℂ) (fourier (paperFreq n) (u : AddCircle T)) • fYv u =
          (star (fourier (paperFreq n) (u : AddCircle T)) * star (φ u)) • v := by
      dsimp [fYv]
      rw [smul_smul]
    simp_rw [hsmul_assoc]
    rw [intervalIntegral.integral_smul_const, smul_smul, mul_comm]
    congr 2
    have hint_c : IntervalIntegrable (fun u : ℝ ↦
        star (fourier (paperFreq (paperSwap n)) (u : AddCircle T)) * φ u) volume 0 T := by
      refine Continuous.intervalIntegrable ?_ 0 T
      exact (continuous_star.comp ((fourier _).continuous.comp
        (AddCircle.continuous_mk' T))).mul hφ
    have hconj_comm := (Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm hint_c
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hconj_comm
    refine (intervalIntegral.integral_congr fun u _ ↦ ?_).trans hconj_comm
    rw [map_mul, ← Complex.star_def, star_star,
      paperFreq_paperSwap, fourier_neg, RCLike.star_def]
  have hparseval := inner_periodL2_eq_tsum_pcComponentL2 ℙ hT Yv X
  rw [hYv_inner] at hparseval
  rw [hparseval]
  refine tsum_congr fun n ↦ ?_
  rw [hcomp_Yv n, inner_smul_left, ← Complex.star_def, star_star]

lemma summable_fourierModeLp_of_summable_norm_sq {T : ℝ} (hT : 0 < T) (c : ℕ → ProbL2 ℙ)
    (hc : Summable (fun n : ℕ ↦ ‖c n‖ ^ 2)) :
    Summable (fun n : ℕ ↦ fourierModeLp ℙ (T := T) n (c n)) := by
  let f : ℕ → PeriodL2 ℙ T := fun n ↦ fourierModeLp ℙ (T := T) n (c n)
  let S : ℕ → PeriodL2 ℙ T := fun N ↦ ∑ n ∈ Finset.range N, f n
  have hnorm_Ico (M N : ℕ) (hMN : M ≤ N) :
      ‖S N - S M‖ ^ 2 = ∑ n ∈ Finset.Ico M N, ‖c n‖ ^ 2 := by
    have hsub : S N - S M = ∑ n ∈ Finset.Ico M N, f n := by
      dsimp [S]
      rw [← Finset.sum_Ico_eq_sub _ hMN]
    rw [hsub]
    have hre := congrArg Complex.re
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ n ∈ Finset.Ico M N, f n))
    norm_cast at hre
    simp only [Complex.coe_algebraMap, Complex.ofReal_re] at hre
    rw [← hre, sum_inner, Complex.re_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [inner_sum, Finset.sum_eq_single n]
    · rw [inner_fourierModeLp_self ℙ hT, ite_eq_left rfl, inner_self_eq_norm_sq_to_K]
      norm_cast
    · intro m _ hm; rw [inner_fourierModeLp_self ℙ hT, ite_eq_right hm.symm]
    · intro hn'; exact absurd hn hn'
  have hcauchy : CauchySeq S := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hlim : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ‖c n‖ ^ 2)
        atTop (nhds (∑' n : ℕ, ‖c n‖ ^ 2)) :=
      hc.hasSum.tendsto_sum_nat
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim (ε ^ 2 / 2) (by positivity)
    refine ⟨N₀, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hsq_bound (a b : ℕ) (ha : a ≥ N₀) (hb : b ≥ N₀) (hab : a ≤ b) :
        ‖S b - S a‖ ^ 2 < ε ^ 2 := by
      rw [hnorm_Ico a b hab, Finset.sum_Ico_eq_sub (fun k : ℕ ↦ ‖c k‖ ^ 2) hab]
      have ha' := hN₀ a ha
      have hb' := hN₀ b hb
      rw [Real.dist_eq, abs_lt] at ha' hb'
      linarith
    rcases le_total m n with hmn | hnm
    · rw [norm_sub_rev, ← sq_lt_sq₀ (norm_nonneg _) hε.le]
      exact hsq_bound m n hm hn hmn
    · rw [← sq_lt_sq₀ (norm_nonneg _) hε.le]
      exact hsq_bound n m hn hm hnm
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨L, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hL (ε / 2) (by positivity)
  have htail : Tendsto (fun M : ℕ ↦ ∑' n : ℕ, ‖c (n + M)‖ ^ 2) atTop (nhds 0) := by
    have heq (M : ℕ) : (∑' n : ℕ, ‖c (n + M)‖ ^ 2) =
        (∑' n : ℕ, ‖c n‖ ^ 2) - ∑ n ∈ Finset.range M, ‖c n‖ ^ 2 := by
      linarith [hc.sum_add_tsum_nat_add M]
    simp_rw [heq]
    have hsub : Tendsto (fun M : ℕ ↦
        (∑' n : ℕ, ‖c n‖ ^ 2) - ∑ n ∈ Finset.range M, ‖c n‖ ^ 2)
        atTop (nhds ((∑' n : ℕ, ‖c n‖ ^ 2) - (∑' n : ℕ, ‖c n‖ ^ 2))) :=
      tendsto_const_nhds.sub hc.hasSum.tendsto_sum_nat
    rwa [sub_self] at hsub
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp htail ((ε / 2) ^ 2) (by positivity)
  let M := max N₁ N₂
  refine ⟨Finset.range M, fun s hs ↦ ?_⟩
  have hs_diff : (∑ n ∈ s, f n) - S M = ∑ n ∈ s \ Finset.range M, f n := by
    dsimp [S]
    rw [← Finset.sum_sdiff_eq_sub hs]
  have hnorm_sdiff : ‖(∑ n ∈ s, f n) - S M‖ < ε / 2 := by
    rw [hs_diff, ← sq_lt_sq₀ (norm_nonneg _) (by positivity)]
    have hre := congrArg Complex.re
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ n ∈ s \ Finset.range M, f n))
    norm_cast at hre
    simp only [Complex.coe_algebraMap, Complex.ofReal_re] at hre
    rw [← hre, sum_inner, Complex.re_sum]
    have hsum_eq :
        (∑ n ∈ s \ Finset.range M, Complex.re ⟪f n, ∑ m ∈ s \ Finset.range M, f m⟫_ℂ) =
          ∑ n ∈ s \ Finset.range M, ‖c n‖ ^ 2 := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [inner_sum, Finset.sum_eq_single n]
      · rw [inner_fourierModeLp_self ℙ hT, ite_eq_left rfl, inner_self_eq_norm_sq_to_K]
        norm_cast
      · intro m _ hm; rw [inner_fourierModeLp_self ℙ hT, ite_eq_right hm.symm]
      · intro hn'; exact absurd hn hn'
    rw [hsum_eq]
    obtain ⟨K, hK⟩ := Finset.exists_nat_subset_range (s \ Finset.range M)
    have hle1 : (∑ n ∈ s \ Finset.range M, ‖c n‖ ^ 2) ≤
        ∑ n ∈ Finset.Ico M (max M K), ‖c n‖ ^ 2 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ sq_nonneg _)
      intro n hn
      rw [Finset.mem_sdiff, Finset.mem_range, not_lt] at hn
      have hnK := Finset.mem_range.mp (hK (Finset.mem_sdiff.mpr ⟨hn.1, by simp [hn.2]⟩))
      exact Finset.mem_Ico.mpr ⟨hn.2, lt_max_of_lt_right hnK⟩
    have hle2 : (∑ n ∈ Finset.Ico M (max M K), ‖c n‖ ^ 2) ≤ ∑' n : ℕ, ‖c (n + M)‖ ^ 2 := by
      have heq_Ico : (∑ n ∈ Finset.Ico M (max M K), ‖c n‖ ^ 2) =
          ∑ j ∈ Finset.range (max M K - M), ‖c (j + M)‖ ^ 2 := by
        refine Finset.sum_bij (fun n _ ↦ n - M)
          (fun n hn ↦ by
            rw [Finset.mem_Ico] at hn
            exact Finset.mem_range.mpr (by omega))
          (fun n₁ hn₁ n₂ hn₂ h ↦ by
            rw [Finset.mem_Ico] at hn₁ hn₂; omega)
          (fun j hj ↦ ⟨j + M, Finset.mem_Ico.mpr ⟨by omega, by
            have := Finset.mem_range.mp hj; omega⟩, Nat.add_sub_cancel j M⟩)
          (fun n hn ↦ by
            rw [Finset.mem_Ico] at hn; rw [Nat.sub_add_cancel hn.1])
      rw [heq_Ico]
      exact ((summable_nat_add_iff M).mpr hc).sum_le_tsum _ (fun _ _ ↦ sq_nonneg _)
    have hM2 := hN₂ M (le_max_right N₁ N₂)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)] at hM2
    linarith
  have hM1 := hN₁ M (le_max_left N₁ N₂)
  rw [dist_eq_norm] at hM1 ⊢
  calc
    ‖(∑ n ∈ s, f n) - L‖ = ‖((∑ n ∈ s, f n) - S M) + (S M - L)‖ := by congr 1; abel
    _ ≤ ‖(∑ n ∈ s, f n) - S M‖ + ‖S M - L‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hnorm_sdiff hM1
    _ = ε := add_halves ε

lemma pcComponentL2_tsum_fourierModeLp {T : ℝ} (hT : 0 < T) (c : ℕ → ProbL2 ℙ)
    (hc : Summable (fun n : ℕ ↦ ‖c n‖ ^ 2)) (m : ℕ) :
    pcComponentL2 ℙ T (∑' n : ℕ, fourierModeLp ℙ (T := T) n (c n)) m = c m := by
  have hsum := summable_fourierModeLp_of_summable_norm_sq ℙ hT c hc
  refine ext_inner_left ℂ fun v ↦ ?_
  rw [← inner_fourierModeLp_periodL2 ℙ hT m v]
  have hcomm := ((innerSL ℂ (fourierModeLp ℙ (T := T) m v)).hasSum hsum.hasSum).tsum_eq
  simp only [innerSL_apply_apply] at hcomm
  rw [← hcomm, tsum_eq_single m]
  · rw [inner_fourierModeLp_self ℙ hT, ite_eq_left rfl]
  · intro n hn; rw [inner_fourierModeLp_self ℙ hT, ite_eq_right hn.symm]

/-- Existence of a subordinate orthogonal decomposition $Z_j = Z_j^r + Z_j^s$ into a regular
component and a singular component (lines 135–138). -/
theorem exists_wold_seq_decomposition {T : ℝ} (hT : 0 < T) (Z : ℤ → PeriodL2 ℙ T) :
    ∃ Zr Zs : ℤ → PeriodL2 ℙ T,
      (∀ j : ℤ, Z j = Zr j + Zs j) ∧
      (∀ (j l : ℤ), ⟪Zr j, Zs l⟫_ℂ = 0) ∧
      (∀ (j l : ℤ) (n m : ℕ),
        ⟪pcComponentL2 ℙ T (Zr j) n, pcComponentL2 ℙ T (Zs l) m⟫_ℂ = 0) ∧
      (∀ (j : ℤ) (n : ℕ), pcComponentL2 ℙ T (Zr j) n ∈ pastSeqSubspace ℙ T Z j) ∧
      (∀ (j : ℤ) (n : ℕ), pcComponentL2 ℙ T (Zs j) n ∈ pastSeqSubspace ℙ T Z j) ∧
      IsRegularSeq ℙ T Zr ∧
      IsSingularSeq ℙ T Zs := by
  let Hinf : Submodule ℂ (ProbL2 ℙ) := ⨅ n : ℤ, pastSeqSubspace ℙ T Z n
  have hHinf_closed : IsClosed (Hinf : Set (ProbL2 ℙ)) := by
    dsimp [Hinf]
    rw [Submodule.coe_iInf]
    exact isClosed_iInter fun n ↦ Submodule.isClosed_topologicalClosure _
  have : CompleteSpace Hinf := hHinf_closed.completeSpace_coe
  let Pinf : ProbL2 ℙ →L[ℂ] ProbL2 ℙ := Hinf.starProjection
  let Pr : ProbL2 ℙ →L[ℂ] ProbL2 ℙ := ContinuousLinearMap.id ℂ (ProbL2 ℙ) - Pinf
  have hPinf_mem (x : ProbL2 ℙ) : Pinf x ∈ Hinf := Hinf.starProjection_apply_mem x
  have hPinf_self {x : ProbL2 ℙ} (hx : x ∈ Hinf) : Pinf x = x :=
    Hinf.starProjection_eq_self_iff.mpr hx
  have hPinf_symm (x y : ProbL2 ℙ) : ⟪Pinf x, y⟫_ℂ = ⟪x, Pinf y⟫_ℂ :=
    Hinf.inner_starProjection_left_eq_right x y
  have hPr_orth (x : ProbL2 ℙ) : Pr x ∈ Hinfᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    change ⟪y, x - Pinf x⟫_ℂ = 0
    rw [inner_sub_right, ← hPinf_symm, hPinf_self hy, sub_self]
  have hnorm_Pinf (j : ℤ) : Summable (fun n : ℕ ↦ ‖Pinf (pcComponentL2 ℙ T (Z j) n)‖ ^ 2) := by
    refine (summable_norm_sq_pcComponentL2 ℙ hT (Z j)).of_nonneg_of_le
      (fun _ ↦ sq_nonneg _) fun n ↦ ?_
    have hle : ‖Pinf (pcComponentL2 ℙ T (Z j) n)‖ ≤ ‖pcComponentL2 ℙ T (Z j) n‖ :=
      Hinf.norm_starProjection_apply_le _
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)])
  let Zs : ℤ → PeriodL2 ℙ T := fun j ↦
    ∑' n : ℕ, fourierModeLp ℙ (T := T) n (Pinf (pcComponentL2 ℙ T (Z j) n))
  let Zr : ℤ → PeriodL2 ℙ T := fun j ↦ Z j - Zs j
  have hcomp_Zs (j : ℤ) (n : ℕ) :
      pcComponentL2 ℙ T (Zs j) n = Pinf (pcComponentL2 ℙ T (Z j) n) :=
    pcComponentL2_tsum_fourierModeLp ℙ hT _ (hnorm_Pinf j) n
  have hcomp_Zr (j : ℤ) (n : ℕ) :
      pcComponentL2 ℙ T (Zr j) n = Pr (pcComponentL2 ℙ T (Z j) n) := by
    rw [pcComponentL2_def, pcComponentFun_congr_ae ℙ hT (Lp.coeFn_sub _ _), pcComponentFun_def]
    have hintZ := integrableOn_fourier_smul ℙ hT (Z j) (paperFreq n)
    have hintZs := integrableOn_fourier_smul ℙ hT (Zs j) (paperFreq n)
    simp_rw [Pi.sub_apply, smul_sub]
    rw [intervalIntegral.integral_sub hintZ hintZs, smul_sub]
    change pcComponentL2 ℙ T (Z j) n - pcComponentL2 ℙ T (Zs j) n = _
    rw [hcomp_Zs]
    rfl
  refine ⟨Zr, Zs, fun j ↦ (sub_add_cancel (Z j) (Zs j)).symm, fun j l ↦ ?_,
    fun j l n m ↦ ?_, fun j n ↦ ?_, fun j n ↦ ?_, ?_, ?_⟩
  · rw [inner_periodL2_eq_tsum_pcComponentL2 ℙ hT]
    refine (tsum_congr fun n ↦ ?_).trans tsum_zero
    rw [hcomp_Zr, hcomp_Zs]
    exact inner_eq_zero_symm.mp
      ((Submodule.mem_orthogonal Hinf _).mp (hPr_orth _) _ (hPinf_mem _))
  · rw [hcomp_Zr, hcomp_Zs]
    exact inner_eq_zero_symm.mp
      ((Submodule.mem_orthogonal Hinf _).mp (hPr_orth _) _ (hPinf_mem _))
  · rw [hcomp_Zr]
    change pcComponentL2 ℙ T (Z j) n - Pinf (pcComponentL2 ℙ T (Z j) n) ∈ _
    exact Submodule.sub_mem _ (pcComponentL2_mem_pastSeqSubspace ℙ Z le_rfl n)
      ((Submodule.mem_iInf _).mp (hPinf_mem _) j)
  · rw [hcomp_Zs]
    exact (Submodule.mem_iInf _).mp (hPinf_mem _) j
  · rw [IsRegularSeq_def, eq_bot_iff]
    have hle1 : (⨅ m : ℤ, pastSeqSubspace ℙ T Zr m) ≤ Hinf := by
      refine le_iInf fun m ↦ ?_
      refine iInf_le_of_le m ?_
      refine Submodule.topologicalClosure_minimal
        (Submodule.span ℂ
          { x : ProbL2 ℙ | ∃ (k : ℕ) (j : ℤ), j ≤ m ∧ x = pcComponentL2 ℙ T (Zr j) k })
        (Submodule.span_le.mpr fun x hx ↦ ?_)
        (Submodule.isClosed_topologicalClosure _)
      rcases hx with ⟨k, j, hjm, rfl⟩
      rw [hcomp_Zr]
      change pcComponentL2 ℙ T (Z j) k - Pinf (pcComponentL2 ℙ T (Z j) k) ∈ _
      exact Submodule.sub_mem _ (pcComponentL2_mem_pastSeqSubspace ℙ Z hjm k)
        ((Submodule.mem_iInf _).mp (hPinf_mem _) m)
    have hle2 : (⨅ m : ℤ, pastSeqSubspace ℙ T Zr m) ≤ Hinfᗮ := by
      refine iInf_le_of_le 0 ?_
      refine Submodule.topologicalClosure_minimal
        (Submodule.span ℂ
          { x : ProbL2 ℙ | ∃ (k : ℕ) (j : ℤ), j ≤ 0 ∧ x = pcComponentL2 ℙ T (Zr j) k })
        (Submodule.span_le.mpr fun x hx ↦ ?_)
        (Submodule.isClosed_orthogonal Hinf)
      rcases hx with ⟨k, j, _, rfl⟩
      rw [hcomp_Zr]
      exact hPr_orth _
    have hinf : (⨅ m : ℤ, pastSeqSubspace ℙ T Zr m) ≤ Hinf ⊓ Hinfᗮ := le_inf hle1 hle2
    rwa [Submodule.inf_orthogonal_eq_bot] at hinf
  · have hZs_eq (m : ℤ) : pastSeqSubspace ℙ T Zs m = Hinf := by
      apply le_antisymm
      · refine Submodule.topologicalClosure_minimal
          (Submodule.span ℂ
            { x : ProbL2 ℙ | ∃ (k : ℕ) (j : ℤ), j ≤ m ∧ x = pcComponentL2 ℙ T (Zs j) k })
          (Submodule.span_le.mpr fun x hx ↦ ?_) hHinf_closed
        rcases hx with ⟨k, j, _, rfl⟩
        rw [hcomp_Zs]
        exact hPinf_mem _
      · have horth : (pastSeqSubspace ℙ T Zs m)ᗮᗮ = pastSeqSubspace ℙ T Zs m := by
          rw [Submodule.orthogonal_orthogonal_eq_closure]
          exact (Submodule.isClosed_topologicalClosure _).submodule_topologicalClosure_eq
        intro y hy
        rw [← horth, Submodule.mem_orthogonal]
        intro w hw
        have hPw_orth : Pinf w ∈ (pastSeqSubspace ℙ T Z m)ᗮ := by
          have hsub : pastSeqSubspace ℙ T Z m ≤ (ℂ ∙ Pinf w)ᗮ := by
            refine Submodule.topologicalClosure_minimal
              (Submodule.span ℂ
                { x : ProbL2 ℙ | ∃ (k : ℕ) (j : ℤ), j ≤ m ∧ x = pcComponentL2 ℙ T (Z j) k })
              (Submodule.span_le.mpr fun x hx ↦ ?_)
              (Submodule.isClosed_orthogonal _)
            rcases hx with ⟨k, j, hjm, rfl⟩
            rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left,
              ← hPinf_symm, ← hcomp_Zs]
            exact (Submodule.mem_orthogonal (pastSeqSubspace ℙ T Zs m) w).mp hw _
              (pcComponentL2_mem_pastSeqSubspace ℙ Zs hjm k)
          rw [Submodule.mem_orthogonal]
          intro u hu
          have hu' := hsub hu
          rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hu'
          exact hu'
        have hy_m : y ∈ pastSeqSubspace ℙ T Z m := (Submodule.mem_iInf _).mp hy m
        have h1 := (Submodule.mem_orthogonal (pastSeqSubspace ℙ T Z m) (Pinf w)).mp hPw_orth y hy_m
        rw [← hPinf_symm, hPinf_self hy] at h1
        exact inner_eq_zero_symm.mp h1
    rw [IsSingularSeq_def, totalSeqSubspace_def]
    simp_rw [hZs_eq]
    rw [ciInf_const, ciSup_const]

private lemma singular_totalSeqSubspace_eq_zero {T : ℝ} {Zs : ℤ → PeriodL2 ℙ T}
    (hsing : IsSingularSeq ℙ T Zs) :
    totalSeqSubspace ℙ T Zs = pastSeqSubspace ℙ T Zs 0 := by
  apply le_antisymm
  · refine iSup_le fun r ↦ ?_
    have hle : pastSeqSubspace ℙ T Zs r ≤ totalSeqSubspace ℙ T Zs := le_iSup _ r
    rw [← hsing] at hle
    exact hle.trans (iInf_le _ 0)
  · exact le_iSup _ 0

private lemma hinf_le_totalSeqSubspace_singular {T : ℝ} (hT : 0 < T) {Z Zr Zs : ℤ → PeriodL2 ℙ T}
    (hsum : ∀ j : ℤ, Z j = Zr j + Zs j)
    (horth : ∀ (j l : ℤ) (n m : ℕ),
      ⟪pcComponentL2 ℙ T (Zr j) n, pcComponentL2 ℙ T (Zs l) m⟫_ℂ = 0)
    (hreg : IsRegularSeq ℙ T Zr) (hsing : IsSingularSeq ℙ T Zs) :
    (⨅ n : ℤ, pastSeqSubspace ℙ T Z n) ≤ totalSeqSubspace ℙ T Zs := by
  let S := totalSeqSubspace ℙ T Zs
  have hS_eq : S = pastSeqSubspace ℙ T Zs 0 := singular_totalSeqSubspace_eq_zero ℙ hsing
  have hS_closed : IsClosed (S : Set (ProbL2 ℙ)) := by
    rw [hS_eq]; exact Submodule.isClosed_topologicalClosure _
  have : CompleteSpace S := hS_closed.completeSpace_coe
  let PS : ProbL2 ℙ →L[ℂ] ProbL2 ℙ := S.starProjection
  let Pr : ProbL2 ℙ →L[ℂ] ProbL2 ℙ := ContinuousLinearMap.id ℂ (ProbL2 ℙ) - PS
  have hZr_orth (m : ℤ) : pastSeqSubspace ℙ T Zr m ≤ Sᗮ := by
    refine Submodule.topologicalClosure_minimal
      (Submodule.span ℂ
        { x : ProbL2 ℙ | ∃ (k : ℕ) (i : ℤ), i ≤ m ∧ x = pcComponentL2 ℙ T (Zr i) k })
      (Submodule.span_le.mpr fun x hx ↦ ?_)
      (Submodule.isClosed_orthogonal _)
    rcases hx with ⟨k, i, _, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal]
    intro u hu
    rw [hS_eq] at hu
    have hsub_orth : pastSeqSubspace ℙ T Zs 0 ≤ (ℂ ∙ pcComponentL2 ℙ T (Zr i) k)ᗮ := by
      refine Submodule.topologicalClosure_minimal
        (Submodule.span ℂ
          { y : ProbL2 ℙ | ∃ (a : ℕ) (b : ℤ), b ≤ 0 ∧ y = pcComponentL2 ℙ T (Zs b) a })
        (Submodule.span_le.mpr fun y hy ↦ ?_)
        (Submodule.isClosed_orthogonal _)
      rcases hy with ⟨a, b, _, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
      exact inner_eq_zero_symm.mp (horth i b k a)
    have hu' := hsub_orth hu
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hu'
    exact hu'
  have hZ_preimage (m : ℤ) :
      pastSeqSubspace ℙ T Z m ≤ (pastSeqSubspace ℙ T Zr m).comap Pr.toLinearMap := by
    refine Submodule.topologicalClosure_minimal
      (Submodule.span ℂ
        { x : ProbL2 ℙ | ∃ (k : ℕ) (i : ℤ), i ≤ m ∧ x = pcComponentL2 ℙ T (Z i) k })
      (Submodule.span_le.mpr fun x hx ↦ ?_)
      ((Submodule.isClosed_topologicalClosure _).preimage Pr.continuous)
    rcases hx with ⟨k, i, him, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, ContinuousLinearMap.coe_coe]
    have hadd : pcComponentL2 ℙ T (Zr i + Zs i) k =
        pcComponentL2 ℙ T (Zr i) k + pcComponentL2 ℙ T (Zs i) k := by
      rw [pcComponentL2_def, pcComponentFun_congr_ae ℙ hT (Lp.coeFn_add _ _), pcComponentFun_def]
      have hint1 := integrableOn_fourier_smul ℙ hT (Zr i) (paperFreq k)
      have hint2 := integrableOn_fourier_smul ℙ hT (Zs i) (paperFreq k)
      simp_rw [Pi.add_apply, smul_add]
      rw [intervalIntegral.integral_add hint1 hint2, smul_add]
      rfl
    rw [hsum i, hadd, map_add]
    have hPSr : PS (pcComponentL2 ℙ T (Zr i) k) = 0 := by
      refine ext_inner_left ℂ fun y ↦ ?_
      rw [← S.inner_starProjection_left_eq_right, inner_zero_right]
      exact (Submodule.mem_orthogonal S _).mp
        (hZr_orth m (pcComponentL2_mem_pastSeqSubspace ℙ Zr him k)) _
        (S.starProjection_apply_mem y)
    have hPSs : PS (pcComponentL2 ℙ T (Zs i) k) = pcComponentL2 ℙ T (Zs i) k :=
      S.starProjection_eq_self_iff.mpr
        (Submodule.mem_iSup_of_mem i (pcComponentL2_mem_pastSeqSubspace ℙ Zs le_rfl k))
    have hPrr : Pr (pcComponentL2 ℙ T (Zr i) k) = pcComponentL2 ℙ T (Zr i) k := by
      change pcComponentL2 ℙ T (Zr i) k - PS (pcComponentL2 ℙ T (Zr i) k) = _
      rw [hPSr, sub_zero]
    have hPrs : Pr (pcComponentL2 ℙ T (Zs i) k) = 0 := by
      change pcComponentL2 ℙ T (Zs i) k - PS (pcComponentL2 ℙ T (Zs i) k) = 0
      rw [hPSs, sub_self]
    rw [hPrr, hPrs, add_zero]
    exact pcComponentL2_mem_pastSeqSubspace ℙ Zr him k
  intro y hy
  have hPr_bot : Pr y ∈ (⨅ m : ℤ, pastSeqSubspace ℙ T Zr m) :=
    (Submodule.mem_iInf _).mpr fun m ↦ hZ_preimage m ((Submodule.mem_iInf _).mp hy m)
  rw [hreg, Submodule.mem_bot] at hPr_bot
  have hy_eq : y = PS y := sub_eq_zero.mp hPr_bot
  rw [hy_eq]
  exact S.starProjection_apply_mem y

/-- Uniqueness of the subordinate orthogonal Wold decomposition $Z_j = Z_j^r + Z_j^s$ into a
regular sequence and a singular sequence (lines 135–138). -/
theorem existsUnique_wold_seq_decomposition {T : ℝ} (hT : 0 < T) (Z : ℤ → PeriodL2 ℙ T) :
    ∃! p : (ℤ → PeriodL2 ℙ T) × (ℤ → PeriodL2 ℙ T),
      (∀ j : ℤ, Z j = p.1 j + p.2 j) ∧
      (∀ (j l : ℤ) (n m : ℕ),
        ⟪pcComponentL2 ℙ T (p.1 j) n, pcComponentL2 ℙ T (p.2 l) m⟫_ℂ = 0) ∧
      (∀ (j : ℤ) (n : ℕ), pcComponentL2 ℙ T (p.1 j) n ∈ pastSeqSubspace ℙ T Z j) ∧
      (∀ (j : ℤ) (n : ℕ), pcComponentL2 ℙ T (p.2 j) n ∈ pastSeqSubspace ℙ T Z j) ∧
      IsRegularSeq ℙ T p.1 ∧
      IsSingularSeq ℙ T p.2 := by
  obtain ⟨Zr, Zs, hsum, _, horth_comp, hsub_r, hsub_s, hreg, hsing⟩ :=
    exists_wold_seq_decomposition ℙ hT Z
  refine ⟨⟨Zr, Zs⟩, ⟨hsum, horth_comp, hsub_r, hsub_s, hreg, hsing⟩, ?_⟩
  rintro ⟨Zr', Zs'⟩ ⟨hsum', horth', hsub_r', hsub_s', hreg', hsing'⟩
  let Hinf : Submodule ℂ (ProbL2 ℙ) := ⨅ n : ℤ, pastSeqSubspace ℙ T Z n
  have hcomp_add (X Y : PeriodL2 ℙ T) (n : ℕ) :
      pcComponentL2 ℙ T (X + Y) n = pcComponentL2 ℙ T X n + pcComponentL2 ℙ T Y n := by
    rw [pcComponentL2_def, pcComponentFun_congr_ae ℙ hT (Lp.coeFn_add _ _), pcComponentFun_def]
    have hintX := integrableOn_fourier_smul ℙ hT X (paperFreq n)
    have hintY := integrableOn_fourier_smul ℙ hT Y (paperFreq n)
    simp_rw [Pi.add_apply, smul_add]
    rw [intervalIntegral.integral_add hintX hintY, smul_add]
    rfl
  have hcomp_eq (X Y : PeriodL2 ℙ T) (h : ∀ n : ℕ, pcComponentL2 ℙ T X n = pcComponentL2 ℙ T Y n) :
      X = Y := by
    apply sub_eq_zero.mp
    rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_sq_periodL2_eq_tsum_pcComponentL2 ℙ hT]
    refine (tsum_congr fun n ↦ ?_).trans tsum_zero
    have hdiff : pcComponentL2 ℙ T (X - Y) n = pcComponentL2 ℙ T X n - pcComponentL2 ℙ T Y n := by
      rw [pcComponentL2_def, pcComponentFun_congr_ae ℙ hT (Lp.coeFn_sub _ _), pcComponentFun_def]
      have hintX := integrableOn_fourier_smul ℙ hT X (paperFreq n)
      have hintY := integrableOn_fourier_smul ℙ hT Y (paperFreq n)
      simp_rw [Pi.sub_apply, smul_sub]
      rw [intervalIntegral.integral_sub hintX hintY, smul_sub]
      rfl
    rw [hdiff, h n, sub_self, norm_zero, sq, mul_zero]
  have h_in_Hinf {W : ℤ → PeriodL2 ℙ T} (hsW : IsSingularSeq ℙ T W)
      (hsubW : ∀ (j : ℤ) (n : ℕ), pcComponentL2 ℙ T (W j) n ∈ pastSeqSubspace ℙ T Z j)
      (j : ℤ) (n : ℕ) : pcComponentL2 ℙ T (W j) n ∈ Hinf := by
    rw [Submodule.mem_iInf]
    intro r
    have hmem1 : pcComponentL2 ℙ T (W j) n ∈ totalSeqSubspace ℙ T W :=
      Submodule.mem_iSup_of_mem j (pcComponentL2_mem_pastSeqSubspace ℙ W le_rfl n)
    rw [← hsW] at hmem1
    have hsub_r : pastSeqSubspace ℙ T W r ≤ pastSeqSubspace ℙ T Z r := by
      dsimp [pastSeqSubspace_def]
      refine Submodule.topologicalClosure_minimal _
        (Submodule.span_le.mpr fun x hx ↦ ?_)
        (Submodule.isClosed_topologicalClosure _)
      rcases hx with ⟨k, i, hir, rfl⟩
      exact pastSeqSubspace_mono ℙ Z hir (hsubW i k)
    exact hsub_r ((Submodule.mem_iInf _).mp hmem1 r)
  have h_orth_Hinf {U W : ℤ → PeriodL2 ℙ T}
      (horthUW : ∀ (j l : ℤ) (n m : ℕ),
        ⟪pcComponentL2 ℙ T (U j) n, pcComponentL2 ℙ T (W l) m⟫_ℂ = 0)
      (hsW : IsSingularSeq ℙ T W) (hle : Hinf ≤ totalSeqSubspace ℙ T W)
      (j : ℤ) (n : ℕ) : pcComponentL2 ℙ T (U j) n ∈ Hinfᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    have hyW := hle hy
    rw [singular_totalSeqSubspace_eq_zero ℙ hsW] at hyW
    have hsub_orth : pastSeqSubspace ℙ T W 0 ≤ (ℂ ∙ pcComponentL2 ℙ T (U j) n)ᗮ := by
      dsimp [pastSeqSubspace_def]
      refine Submodule.topologicalClosure_minimal _
        (Submodule.span_le.mpr fun z hz ↦ ?_)
        (Submodule.isClosed_orthogonal _)
      rcases hz with ⟨a, b, _, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
      exact inner_eq_zero_symm.mp (horthUW j b n a)
    have hy' := hsub_orth hyW
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hy'
    exact hy'
  have hZs_Hinf := h_in_Hinf hsing hsub_s
  have hZs'_Hinf := h_in_Hinf hsing' hsub_s'
  have hZr_orth := h_orth_Hinf horth_comp hsing
    (hinf_le_totalSeqSubspace_singular ℙ hT hsum horth_comp hreg hsing)
  have hZr'_orth := h_orth_Hinf horth' hsing'
    (hinf_le_totalSeqSubspace_singular ℙ hT hsum' horth' hreg' hsing')
  have hZr_eq : Zr' = Zr := by
    refine funext fun j ↦ hcomp_eq (Zr' j) (Zr j) fun n ↦ ?_
    have heq_sum : pcComponentL2 ℙ T (Zr' j) n + pcComponentL2 ℙ T (Zs' j) n =
        pcComponentL2 ℙ T (Zr j) n + pcComponentL2 ℙ T (Zs j) n := by
      rw [← hcomp_add, ← hcomp_add, ← hsum' j, ← hsum j]
    have hdiff_eq : pcComponentL2 ℙ T (Zr' j) n - pcComponentL2 ℙ T (Zr j) n =
        pcComponentL2 ℙ T (Zs j) n - pcComponentL2 ℙ T (Zs' j) n := by
      exact sub_eq_sub_iff_add_eq_add.mpr (by
        calc
          pcComponentL2 ℙ T (Zr' j) n + pcComponentL2 ℙ T (Zs' j) n
            = pcComponentL2 ℙ T (Zr j) n + pcComponentL2 ℙ T (Zs j) n := heq_sum
          _ = pcComponentL2 ℙ T (Zs j) n + pcComponentL2 ℙ T (Zr j) n := add_comm _ _)
    have hmem_inf : pcComponentL2 ℙ T (Zr' j) n - pcComponentL2 ℙ T (Zr j) n ∈ Hinf ⊓ Hinfᗮ := by
      refine ⟨?_, Submodule.sub_mem _ (hZr'_orth j n) (hZr_orth j n)⟩
      rw [hdiff_eq]
      exact Submodule.sub_mem _ (hZs_Hinf j n) (hZs'_Hinf j n)
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem_inf
    exact sub_eq_zero.mp hmem_inf
  have hZs_eq : Zs' = Zs := by
    refine funext fun j ↦ ?_
    have h1 : Zr' j + Zs' j = Zr j + Zs j := (hsum' j).symm.trans (hsum j)
    rw [hZr_eq] at h1
    exact add_left_cancel h1
  exact Prod.ext hZr_eq hZs_eq

end Papers.arxiv_2510_14033
