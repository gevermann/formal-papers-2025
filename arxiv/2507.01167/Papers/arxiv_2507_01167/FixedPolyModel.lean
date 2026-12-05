/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Inoue, Òscar JordÃ, Guido M.
   Kuersteiner, "Uniform Validity of the Subset Anderson-Rubin Test under Heteroskedasticity and
   Nonlinearity", arXiv:2507.01167 (v1), https://arxiv.org/abs/2507.01167. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01167.FixedPolyMoments
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Moments.Covariance
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Stationary Fixed-Moment Subsequential Limits and Uniform Model (`arXiv:2507.01167v1`)

Establishes `IsSubseqLimitPoint` (`fixedPoly_isSubseqLimitPoint`) and `IsUniformSubsetARModel`
(`fixedPoly_isUniformSubsetARModel`) for the single fixed polynomial moment `fixedPolyMoment`
evaluated on stationary tight Gaussian double arrays `doubleArrayEval` over `GaussSeqSpace`,
uniformly across bounded mean-Jacobian regimes `|m| ≤ 2`.

## Source correspondence

* `AR_CUE_Uniform_July_01_2025_Final.tex` (`arXiv:2507.01167v1`):
  * Section 3, `assu:Asy_Tightness`–`assu:CLT` (L429–661), `thm:AsySz` (L689–697).
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Kronecker Matrix.Norms.L2Operator MatrixOrder NNReal

namespace Papers.arxiv_2507_01167

section FixedPolyModel

/-- Any sequence `m_seq : ℕ → ℝ` bounded by `2` converging along `subseq` to `mLim` satisfies
`IsSubseqLimitPoint` for `fixedPolyMoment` with limiting covariance `1` and limiting Jacobian
`meanJacMatrix mLim`. -/
theorem fixedPoly_isSubseqLimitPoint (m_seq : ℕ → ℝ) (hbnd : ∀ n, |m_seq n| ≤ 2) (mLim : ℝ)
    (subseq : ℕ → ℕ) (hsub : StrictMono subseq)
    (hm_tend : Tendsto (fun k ↦ m_seq (subseq k)) atTop (𝓝 mLim)) :
    IsSubseqLimitPoint (fun n ↦ gaussSeqMeasure (m_seq n)) rankZeroTheta truncatedKernel
      (fun _ ↦ 1) (fun _ t β γ ω ↦ fixedPolyMoment (ω t) β γ)
      (fun _ t β γ ω ↦ fixedPolyMomentJac (ω t) β γ) (fun _ ↦ 0) (fun _ ↦ 0) subseq 0 0
      (fun _ _ ↦ 1) (meanJacMatrix mLim) 0 (fun _ ↦ 1) 1 := by
  let P_d : ℕ → Measure GaussSeqSpace := fun n ↦ gaussSeqMeasure (m_seq n)
  let g_d : ℕ → ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → GaussSeqSpace → Fin 2 → ℝ :=
    fun _ t β γ ω ↦ fixedPolyMoment (ω t) β γ
  let gJac_d : ℕ → ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → GaussSeqSpace → Matrix (Fin 2) (Fin 1) ℝ :=
    fun _ t β γ ω ↦ fixedPolyMomentJac (ω t) β γ
  obtain ⟨C₂, hC₂_pos, hC₂_bound⟩ := sampleSecondMom_chebyshev_bound
  have hsub_nat : Tendsto (fun k : ℕ ↦ ((subseq k : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hsub.tendsto_atTop
  have hM₂_zero : ∀ δ : ℝ, 0 < δ → Tendsto (fun k ↦ (P_d (subseq k)).real
      {ω | δ ≤ ‖sampleSecondMom (m_seq (subseq k)) (subseq k) ω - 1‖}) atTop (𝓝 0) :=
    fun δ hδ ↦ by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
        ((Filter.eventually_ge_atTop 1).mono fun k hk ↦
          hC₂_bound (m_seq (subseq k)) (hk.trans (hsub.id_le k)) hδ) ?_
      have ht : Tendsto (fun k : ℕ ↦ (C₂ / δ ^ 2) * ((subseq k : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp hsub_nat).const_mul (C₂ / δ ^ 2)
      refine ht.congr fun k ↦ by ring
  have hz_zero : ∀ δ : ℝ, 0 < δ → Tendsto (fun k ↦ (P_d (subseq k)).real
      {ω | δ ≤ ‖zBar (m_seq (subseq k)) (subseq k) ω‖}) atTop (𝓝 0) := fun δ hδ ↦ by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      ((Filter.eventually_ge_atTop 1).mono fun k hk ↦
        zBar_chebyshev_bound (m_seq (subseq k)) (hk.trans (hsub.id_le k)) hδ) ?_
    have ht : Tendsto (fun k : ℕ ↦ (4 / δ ^ 2) * ((subseq k : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hsub_nat).const_mul (4 / δ ^ 2)
    refine ht.congr fun k ↦ by ring
  let proj0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0
  have hnull : HoldsNullMomentCond P_d rankZeroTheta g_d gJac_d (fun _ ↦ 0) (fun _ ↦ 0)
      subseq 0 0 := by
    refine ⟨rankZeroTheta_isCompact, fun n t ω β ↦ contDiff_pi.mpr fun i ↦ ?_,
      fun n t ω β γ i j ↦ ?_, fun _ ↦ zero_mem_interior_rankZeroTheta, fun n _ i ↦ ?_,
      hsub, tendsto_const_nhds, zero_mem_interior_rankZeroTheta⟩
    · fin_cases i
      · exact ((contDiff_const.add (proj0.contDiff.mul contDiff_const)).add
          (proj0.contDiff.pow 2))
      · exact contDiff_const.add (proj0.contDiff.mul contDiff_const)
    · rw [Subsingleton.elim j 0]
      fin_cases i
      · change fderiv ℝ (fun γ' ↦ g_d n t β γ' ω 0) γ (Pi.single 0 1) = gJac_d n t β γ ω 0 0
        have hfun : (fun γ' : Fin 1 → ℝ ↦ g_d n t β γ' ω 0) =
            fun γ' ↦ (ω t 0 - β 0) + ω t 2 * proj0 γ' + (proj0 γ') ^ 2 := by
          ext γ'; simp [g_d, fixedPolyMoment_def, proj0]; ring
        have hfd : HasFDerivAt (fun γ' : Fin 1 → ℝ ↦ g_d n t β γ' ω 0)
            ((ω t 2 + 2 * γ 0) • proj0) γ := by
          rw [hfun]
          have h1 : HasFDerivAt (fun γ' : Fin 1 → ℝ ↦ (ω t 0 - β 0) + ω t 2 * proj0 γ')
              (ω t 2 • proj0) γ :=
            ((proj0.hasFDerivAt (x := γ)).const_mul (ω t 2)).const_add (ω t 0 - β 0)
          convert h1.add ((proj0.hasFDerivAt (x := γ)).pow 2) using 1
          ext v; simp [proj0]; ring
        rw [hfd.fderiv]; simp [proj0, gJac_d, fixedPolyMomentJac_zero]
      · change fderiv ℝ (fun γ' ↦ g_d n t β γ' ω 1) γ (Pi.single 0 1) = gJac_d n t β γ ω 1 0
        have hfun : (fun γ' : Fin 1 → ℝ ↦ g_d n t β γ' ω 1) =
            fun γ' ↦ ω t 1 + ω t 3 * proj0 γ' := by
          ext γ'; simp [g_d, fixedPolyMoment_def, proj0]; ring
        have hfd : HasFDerivAt (fun γ' : Fin 1 → ℝ ↦ g_d n t β γ' ω 1) (ω t 3 • proj0) γ := by
          rw [hfun]
          exact ((proj0.hasFDerivAt (x := γ)).const_mul (ω t 3)).const_add (ω t 1)
        rw [hfd.fderiv]; simp [proj0, gJac_d, fixedPolyMomentJac_one]
    · fin_cases i
      · change (n : ℝ) ^ (-(1 / 2 : ℝ)) *
          ∑ t ∈ Finset.Icc 1 n, (∫ ω : GaussSeqSpace, g_d n t 0 0 ω 0 ∂P_d n) = 0
        have hint : ∀ t : ℕ, (∫ ω : GaussSeqSpace, g_d n t 0 0 ω 0 ∂P_d n) = 0 := fun t ↦ by
          have hfun : (fun ω : GaussSeqSpace ↦ g_d n t 0 0 ω 0) = fun ω ↦ ω t 0 := by
            ext ω; simp [g_d, fixedPolyMoment_zero]
          change ∫ ω : GaussSeqSpace, g_d n t 0 0 ω 0 ∂gaussSeqMeasure (m_seq n) = 0
          rw [hfun, integral_eval_gaussSeq, gaussMean_zero]
        simp_rw [hint, Finset.sum_const_zero, mul_zero]
      · change (n : ℝ) ^ (-(1 / 2 : ℝ)) *
          ∑ t ∈ Finset.Icc 1 n, (∫ ω : GaussSeqSpace, g_d n t 0 0 ω 1 ∂P_d n) = 0
        have hint : ∀ t : ℕ, (∫ ω : GaussSeqSpace, g_d n t 0 0 ω 1 ∂P_d n) = 0 := fun t ↦ by
          have hfun : (fun ω : GaussSeqSpace ↦ g_d n t 0 0 ω 1) = fun ω ↦ ω t 1 := by
            ext ω; simp [g_d, fixedPolyMoment_one]
          change ∫ ω : GaussSeqSpace, g_d n t 0 0 ω 1 ∂gaussSeqMeasure (m_seq n) = 0
          rw [hfun, integral_eval_gaussSeq, gaussMean_one]
        simp_rw [hint, Finset.sum_const_zero, mul_zero]
  have hhat : ∀ (βHat γHat : ℕ → GaussSeqSpace → Fin 1 → ℝ),
      (∀ δ : ℝ, 0 < δ → Tendsto (fun k ↦ (P_d (subseq k)).real {ω | δ ≤
        ‖(βHat (subseq k) ω, γHat (subseq k) ω) - (0, 0)‖}) atTop (𝓝 0)) →
      ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ (P_d (subseq k)).real {ω | ε ≤
        ‖hacLongRunVar truncatedKernel (fun _ ↦ 1) g_d (subseq k)
          (βHat (subseq k) ω) (γHat (subseq k) ω) ω - 1‖}) atTop (𝓝 0) := by
    intro βHat γHat hβγ ε hε
    let δ : ℝ := min 1 (ε / 140)
    have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
    have hsub_set : ∀ᶠ k in atTop,
        {ω : GaussSeqSpace | ε ≤ ‖hacLongRunVar truncatedKernel (fun _ ↦ 1) g_d (subseq k)
          (βHat (subseq k) ω) (γHat (subseq k) ω) ω - 1‖} ⊆
          {ω | δ ≤ ‖(βHat (subseq k) ω, γHat (subseq k) ω) - (0, 0)‖} ∪
            ({ω | ε / 16 ≤ ‖sampleSecondMom (m_seq (subseq k)) (subseq k) ω - 1‖} ∪
             {ω | 1 ≤ ‖zBar (m_seq (subseq k)) (subseq k) ω‖}) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk ω hω
      have hn1 : 1 ≤ subseq k := hk.trans (hsub.id_le k)
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      have hβ_le : |βHat (subseq k) ω 0| ≤ δ := by
        have h1 : |βHat (subseq k) ω 0| ≤ ‖βHat (subseq k) ω‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (βHat (subseq k) ω) 0
        have h2 : ‖βHat (subseq k) ω‖ ≤ ‖(βHat (subseq k) ω, γHat (subseq k) ω) - (0, 0)‖ := by
          simp [Prod.sub_def]
        exact h1.trans (h2.trans hnot.1.le)
      have hγ_le : |γHat (subseq k) ω 0| ≤ δ := by
        have h1 : |γHat (subseq k) ω 0| ≤ ‖γHat (subseq k) ω‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (γHat (subseq k) ω) 0
        have h2 : ‖γHat (subseq k) ω‖ ≤ ‖(βHat (subseq k) ω, γHat (subseq k) ω) - (0, 0)‖ := by
          simp [Prod.sub_def]
        exact h1.trans (h2.trans hnot.1.le)
      have hδ1 : δ ≤ 1 := min_le_left _ _
      have hδe : δ ≤ ε / 140 := min_le_right _ _
      have hnorm := hacLongRunVar_fixedPoly_sub_one_norm_le (hbnd (subseq k)) hn1
        (βHat (subseq k) ω) (hγ_le.trans hδ1) ω
      have hγ2 : (γHat (subseq k) ω 0) ^ 2 ≤ δ := by
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hγ_le 2).trans (by nlinarith)
      have hsum_le : |βHat (subseq k) ω 0| + 3 * |γHat (subseq k) ω 0| ≤ 4 * δ := by linarith
      have hsum_sq : (|βHat (subseq k) ω 0| + 3 * |γHat (subseq k) ω 0|) ^ 2 ≤ 16 * δ := by
        have h1 := pow_le_pow_left₀ (by positivity) hsum_le 2
        nlinarith [hδ_pos]
      have hrem : ‖hacLongRunVar truncatedKernel (fun _ ↦ 1) g_d (subseq k)
          (βHat (subseq k) ω) (γHat (subseq k) ω) ω - 1‖ < ε := by
        have hnz : 8 * ‖zBar (m_seq (subseq k)) (subseq k) ω‖ *
            (|βHat (subseq k) ω 0| + 3 * |γHat (subseq k) ω 0|) ≤ 32 * δ := by
          have h8z : 8 * ‖zBar (m_seq (subseq k)) (subseq k) ω‖ ≤ 8 := by linarith [hnot.2.2]
          exact (mul_le_mul h8z hsum_le (by positivity) (by positivity)).trans_eq (by ring)
        have h8 : 8 * ‖sampleSecondMom (m_seq (subseq k)) (subseq k) ω - 1‖ < ε / 2 := by
          linarith [hnot.2.1]
        have hpoly : 2 * (γHat (subseq k) ω 0) ^ 2 +
            8 * ‖zBar (m_seq (subseq k)) (subseq k) ω‖ *
              (|βHat (subseq k) ω 0| + 3 * |γHat (subseq k) ω 0|) +
            2 * (|βHat (subseq k) ω 0| + 3 * |γHat (subseq k) ω 0|) ^ 2 ≤ 66 * δ := by linarith
        have h66 : 66 * δ < ε / 2 := by linarith
        linarith
      exact not_lt.mpr hω hrem
    have hzero : Tendsto (fun k ↦ (P_d (subseq k)).real
        {ω | δ ≤ ‖(βHat (subseq k) ω, γHat (subseq k) ω) - (0, 0)‖} +
        ((P_d (subseq k)).real
            {ω | ε / 16 ≤ ‖sampleSecondMom (m_seq (subseq k)) (subseq k) ω - 1‖} +
         (P_d (subseq k)).real {ω | 1 ≤ ‖zBar (m_seq (subseq k)) (subseq k) ω‖}))
        atTop (𝓝 0) := by
      simpa using (hβγ δ hδ_pos).add
        ((hM₂_zero (ε / 16) (by positivity)).add (hz_zero 1 zero_lt_one))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hzero
    refine hsub_set.mono fun k hm ↦ (measureReal_mono hm (measure_ne_top _ _)).trans ?_
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _))
  have hOmega : HoldsOmegaConv P_d rankZeroTheta truncatedKernel (fun _ ↦ 1) g_d
      (fun _ ↦ 0) (fun _ ↦ 0) subseq 0 0 (fun _ _ ↦ 1) := by
    refine ⟨1, zero_lt_one, continuous_const,
      fun _ _ ↦ ⟨Matrix.isHermitian_one, by rw [Matrix.IsHermitian.minEigenvalue_one]⟩,
      ?_, hhat (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun δ hδ ↦ ?_), hhat⟩
    · refine tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop 1).mono fun k hk ↦ ?_)
      have hn1 : 1 ≤ subseq k := hk.trans (hsub.id_le k)
      have hn_pos : (0 : ℝ) < (subseq k : ℝ) := Nat.cast_pos.mpr hn1
      have hcard : (Finset.Icc 1 (subseq k)).card = subseq k := by simp
      ext i j
      dsimp only
      rw [popLongRunVar_apply]
      have hint_pair : ∀ t s : ℕ, (∫ ω : GaussSeqSpace, g_d (subseq k) t 0 0 ω i *
          g_d (subseq k) s 0 0 ω j ∂P_d (subseq k)) = if t = s ∧ i = j then 1 else 0 :=
        fun t s ↦ by
          let fi : Fin 4 := Fin.castLE (by decide) i
          let fj : Fin 4 := Fin.castLE (by decide) j
          have hfun : (fun ω : GaussSeqSpace ↦ g_d (subseq k) t 0 0 ω i *
              g_d (subseq k) s 0 0 ω j) =
              fun ω ↦ (ω t fi - gaussMean (m_seq (subseq k)) fi) *
                (ω s fj - gaussMean (m_seq (subseq k)) fj) := by
            ext ω
            fin_cases i <;> fin_cases j <;> simp [g_d, fixedPolyMoment_def, fi, fj]
          change ∫ ω : GaussSeqSpace, (fun ω' ↦ g_d (subseq k) t 0 0 ω' i *
              g_d (subseq k) s 0 0 ω' j) ω ∂gaussSeqMeasure (m_seq (subseq k)) = _
          rw [hfun, integral_mul_centered_eval_gaussSeq]
          have hij : (fi = fj) ↔ (i = j) := by fin_cases i <;> fin_cases j <;> decide
          simp [hij]
      simp_rw [hint_pair]
      have hinner : ∀ t ∈ Finset.Icc 1 (subseq k),
          (∑ s ∈ Finset.Icc 1 (subseq k), if t = s ∧ i = j then (1 : ℝ) else 0) =
            if i = j then 1 else 0 := fun t ht ↦ by
        rw [Finset.sum_eq_single t]
        · simp
        · intro s _ hst; simp [hst.symm]
        · intro hnot; exact absurd ht hnot
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, hcard, nsmul_eq_mul,
        inv_mul_cancel_left₀ hn_pos.ne']
      simp [Matrix.one_apply]
    · exact tendsto_const_nhds.congr fun _ ↦ by simp [not_le.mpr hδ]
  have hjac : HoldsJacConv P_d gJac_d (fun _ ↦ 0) (fun _ ↦ 0) subseq (meanJacMatrix mLim) := by
    have hpi_tend : Tendsto (fun k ↦ piGamma (P_d (subseq k)) gJac_d (fun _ ↦ 0) (fun _ ↦ 0)
        (subseq k)) atTop (𝓝 (meanJacMatrix mLim)) := by
      have hcont : Continuous meanJacMatrix := continuous_matrix fun i j ↦ by
        rw [Subsingleton.elim j 0]
        fin_cases i
        · exact continuous_id
        · exact continuous_const
      refine ((hcont.tendsto mLim).comp hm_tend).congr'
        ((Filter.eventually_ge_atTop 1).mono fun k hk ↦ ?_)
      exact (piGamma_fixedPoly_eq (m_seq (subseq k)) (hk.trans (hsub.id_le k))).symm
    have hjac_unif : ∀ (γCheck : ℕ → GaussSeqSpace → Fin 1 → ℝ),
        (∀ δ : ℝ, 0 < δ → Tendsto (fun k ↦ (P_d (subseq k)).real {ω | δ ≤
          ‖γCheck (subseq k) ω - 0‖}) atTop (𝓝 0)) →
        ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ (P_d (subseq k)).real {ω | ε ≤
          ‖empiricalMomentJac gJac_d (fun _ ↦ 0) (subseq k) (γCheck (subseq k) ω) ω -
            piGamma (P_d (subseq k)) gJac_d (fun _ ↦ 0) (fun _ ↦ 0) (subseq k)‖}) atTop
          (𝓝 0) := by
      intro γCheck hγCheck ε hε
      have hsub_ev : ∀ᶠ k in atTop,
          {ω : GaussSeqSpace | ε ≤ ‖empiricalMomentJac gJac_d (fun _ ↦ 0) (subseq k)
              (γCheck (subseq k) ω) ω -
            piGamma (P_d (subseq k)) gJac_d (fun _ ↦ 0) (fun _ ↦ 0) (subseq k)‖} ⊆
            {ω | ε / 4 ≤ ‖zBar (m_seq (subseq k)) (subseq k) ω‖} ∪
              {ω | ε / 8 ≤ ‖γCheck (subseq k) ω - 0‖} := by
        filter_upwards [Filter.eventually_ge_atTop 1] with k hk ω hω
        have hn1 : 1 ≤ subseq k := hk.trans (hsub.id_le k)
        have hn_pos : (0 : ℝ) < (subseq k : ℝ) := Nat.cast_pos.mpr hn1
        have hcard : (Finset.Icc 1 (subseq k)).card = subseq k := by simp
        have hb_nn : 0 ≤ ‖zBar (m_seq (subseq k)) (subseq k) ω‖ +
            2 * ‖γCheck (subseq k) ω - 0‖ := by positivity
        have hrect := rect_opNorm_le_of_entry_le_rz (A := empiricalMomentJac gJac_d (fun _ ↦ 0)
            (subseq k) (γCheck (subseq k) ω) ω -
            piGamma (P_d (subseq k)) gJac_d (fun _ ↦ 0) (fun _ ↦ 0) (subseq k)) hb_nn
          fun i j ↦ by
            rw [Subsingleton.elim j 0, Matrix.sub_apply, piGamma_fixedPoly_eq _ hn1,
              empiricalMomentJac_apply, Real.norm_eq_abs]
            have hγc : |γCheck (subseq k) ω 0| ≤ ‖γCheck (subseq k) ω - 0‖ := by
              simpa [Real.norm_eq_abs, sub_zero] using norm_le_pi_norm (γCheck (subseq k) ω) 0
            fin_cases i
            · change |((subseq k : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 (subseq k),
                  gJac_d (subseq k) t 0 (γCheck (subseq k) ω) ω 0 0) -
                  meanJacMatrix (m_seq (subseq k)) 0 0| ≤ _
              have hdiff : (subseq k : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 (subseq k),
                  gJac_d (subseq k) t 0 (γCheck (subseq k) ω) ω 0 0 -
                  meanJacMatrix (m_seq (subseq k)) 0 0 =
                  zBar (m_seq (subseq k)) (subseq k) ω 2 + 2 * γCheck (subseq k) ω 0 := by
                simp only [gJac_d, fixedPolyMomentJac_zero, meanJacMatrix_def, Matrix.of_apply,
                  Matrix.cons_val_zero, zBar_def, gaussMean_two, Finset.sum_add_distrib,
                  Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul, mul_add, mul_sub]
                field_simp [hn_pos.ne']; ring
              have hz2 : |zBar (m_seq (subseq k)) (subseq k) ω 2| ≤
                  ‖zBar (m_seq (subseq k)) (subseq k) ω‖ := by
                simpa [Real.norm_eq_abs] using norm_le_pi_norm (zBar _ _ ω) 2
              rw [hdiff]
              exact (abs_add_le _ _).trans
                (by rw [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]; linarith)
            · change |((subseq k : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 (subseq k),
                  gJac_d (subseq k) t 0 (γCheck (subseq k) ω) ω 1 0) -
                  meanJacMatrix (m_seq (subseq k)) 1 0| ≤ _
              have hdiff : (subseq k : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 (subseq k),
                  gJac_d (subseq k) t 0 (γCheck (subseq k) ω) ω 1 0 -
                  meanJacMatrix (m_seq (subseq k)) 1 0 =
                  zBar (m_seq (subseq k)) (subseq k) ω 3 := by
                simp [gJac_d, meanJacMatrix_def, zBar_def]
              have hz3 : |zBar (m_seq (subseq k)) (subseq k) ω 3| ≤
                  ‖zBar (m_seq (subseq k)) (subseq k) ω‖ := by
                simpa [Real.norm_eq_abs] using norm_le_pi_norm (zBar _ _ ω) 3
              rw [hdiff]; linarith [norm_nonneg (γCheck (subseq k) ω - 0)]
        have hsqrt2 : Real.sqrt (Fintype.card (Fin 2)) ≤ 2 := by
          simp only [Fintype.card_fin, Nat.cast_two, Real.sqrt_le_iff]; norm_num
        simp only [Fintype.card_fin, Nat.cast_one, Real.sqrt_one, mul_one] at hrect
        have hle := hrect.trans (mul_le_mul_of_nonneg_right hsqrt2 hb_nn)
        by_contra hnot
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
        have hω' : ε ≤ ‖empiricalMomentJac gJac_d (fun _ ↦ 0) (subseq k)
            (γCheck (subseq k) ω) ω -
          piGamma (P_d (subseq k)) gJac_d (fun _ ↦ 0) (fun _ ↦ 0) (subseq k)‖ := hω
        linarith
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
        (hsub_ev.mono fun k hm ↦ (measureReal_mono hm (measure_ne_top _ _)).trans
          (measureReal_union_le _ _)) ?_
      simpa using (hz_zero (ε / 4) (by positivity)).add (hγCheck (ε / 8) (by positivity))
    refine ⟨hpi_tend, hjac_unif (fun _ _ ↦ 0) (fun δ hδ ↦ ?_), fun γCheck hO ↦ ?_⟩
    · exact tendsto_const_nhds.congr fun _ ↦ by simp [not_le.mpr hδ]
    · refine hjac_unif γCheck fun δ hδ ↦ Metric.tendsto_nhds.mpr fun η hη ↦ ?_
      obtain ⟨M, hM, hev⟩ := hO (η / 2) (half_pos hη)
      have hevN : ∀ᶠ k in atTop, M / δ ≤ ((subseq k : ℕ) : ℝ) ^ (1 / 2 : ℝ) :=
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hsub_nat).eventually
          (Filter.eventually_ge_atTop (M / δ))
      filter_upwards [hev, hevN, Filter.eventually_ge_atTop 1] with k hkM hkN hk1
      have hn1 : 1 ≤ subseq k := hk1.trans (hsub.id_le k)
      have hn_pos : (0 : ℝ) < (subseq k : ℝ) := Nat.cast_pos.mpr hn1
      have hsub_s : {ω : GaussSeqSpace | δ ≤ ‖γCheck (subseq k) ω - 0‖} ⊆
          {ω | M ≤ ((subseq k : ℝ) ^ (1 / 2 : ℝ)) * ‖γCheck (subseq k) ω - 0‖} := fun ω hω ↦ by
        have hM_le : M ≤ ((subseq k : ℝ) ^ (1 / 2 : ℝ)) * δ := (div_le_iff₀ hδ).mp hkN
        exact hM_le.trans (mul_le_mul_of_nonneg_left hω (Real.rpow_nonneg hn_pos.le _))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
      exact (measureReal_mono hsub_s (measure_ne_top _ _)).trans_lt (hkM.trans_lt (by linarith))
  have hLambda : HoldsLambdaConv P_d truncatedKernel (fun _ ↦ 1) g_d gJac_d (fun _ ↦ 0)
      (fun _ ↦ 0) subseq 0 := by
    have hcard4 : Real.sqrt (Fintype.card (Fin 2 × Fin 2)) = 2 := by
      simp [show (4 : ℝ) = 2 ^ 2 by norm_num]
    refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_, ?_⟩
    · have hsub_ev : ∀ᶠ k in atTop,
          {ω : GaussSeqSpace | ε ≤ ‖lambdaHatZ truncatedKernel (fun _ ↦ 1) g_d
            (fun _ ↦ 0) (fun _ ↦ 0) (subseq k) ω‖} ⊆
            {ω | ε / 4 ≤ ‖zBar (m_seq (subseq k)) (subseq k) ω‖} := by
        filter_upwards [Filter.eventually_ge_atTop 1] with k hk ω hω
        have hrect := rect_opNorm_le_of_entry_le_rz (A := lambdaHatZ truncatedKernel (fun _ ↦ 1)
            g_d (fun _ ↦ 0) (fun _ ↦ 0) (subseq k) ω) (norm_nonneg _) fun ⟨p, q⟩ j ↦ by
          let fq : Fin 4 := Fin.castLE (by decide) q
          have happly : lambdaHatZ truncatedKernel (fun _ ↦ 1) g_d (fun _ ↦ 0) (fun _ ↦ 0)
              (subseq k) ω (p, q) j =
              (1 : Matrix (Fin 2) (Fin 2) ℝ) p j * zBar (m_seq (subseq k)) (subseq k) ω fq := by
            simp only [lambdaHatZ_def, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply,
              smul_eq_mul, pseudoResidual_def]
            rw [sum_truncatedKernel_diag_rz (F := fun t _ ↦
              (1 : Matrix (Fin 2) (Fin 2) ℝ) p j * g_d (subseq k) t 0 0 ω q)]
            have hterm : ∀ t, g_d (subseq k) t 0 0 ω q =
                ω t fq - gaussMean (m_seq (subseq k)) fq := fun t ↦ by
              fin_cases q <;> simp [g_d, fixedPolyMoment_def, fq]
            simp_rw [hterm, ← Finset.mul_sum, zBar_def]; ring
          rw [happly, Real.norm_eq_abs, abs_mul]
          have h1 : |(1 : Matrix (Fin 2) (Fin 2) ℝ) p j| ≤ 1 := by
            fin_cases p <;> fin_cases j <;> simp
          have hz := (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (zBar _ _ ω) fq :
            |zBar (m_seq (subseq k)) (subseq k) ω fq| ≤ ‖zBar (m_seq (subseq k)) (subseq k) ω‖)
          exact (mul_le_mul h1 hz (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have hsqrt2 : Real.sqrt (Fintype.card (Fin 2)) ≤ 2 := by
          simp only [Fintype.card_fin, Nat.cast_two, Real.sqrt_le_iff]; norm_num
        rw [hcard4] at hrect
        have hω' : ε ≤ ‖lambdaHatZ truncatedKernel (fun _ ↦ 1) g_d
            (fun _ ↦ 0) (fun _ ↦ 0) (subseq k) ω‖ := hω
        change ε / 4 ≤ ‖zBar (m_seq (subseq k)) (subseq k) ω‖
        nlinarith [hrect, hsqrt2, norm_nonneg (zBar (m_seq (subseq k)) (subseq k) ω)]
      exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
        (hsub_ev.mono fun k hm ↦ measureReal_mono hm (measure_ne_top _ _))
        (hz_zero (ε / 4) (by positivity))
    · have hsub_ev : ∀ᶠ k in atTop,
          {ω : GaussSeqSpace | ε ≤ ‖lambdaHatV (P_d (subseq k)) truncatedKernel (fun _ ↦ 1) g_d
            gJac_d (fun _ ↦ 0) (fun _ ↦ 0) (subseq k) ω - 0‖} ⊆
            {ω | ε / 2 ≤ ‖sampleSecondMom (m_seq (subseq k)) (subseq k) ω - 1‖} := by
        filter_upwards [Filter.eventually_ge_atTop 1] with k hk ω hω
        have hn1 : 1 ≤ subseq k := hk.trans (hsub.id_le k)
        have hrect := rect_opNorm_le_of_entry_le_rz (A := lambdaHatV (P_d (subseq k))
            truncatedKernel (fun _ ↦ 1) g_d gJac_d (fun _ ↦ 0) (fun _ ↦ 0) (subseq k) ω)
            (norm_nonneg _) fun ⟨p, q⟩ j ↦ by
          rw [Subsingleton.elim j 0]
          have happly : lambdaHatV (P_d (subseq k)) truncatedKernel (fun _ ↦ 1) g_d gJac_d
              (fun _ ↦ 0) (fun _ ↦ 0) (subseq k) ω (p, q) 0 =
              (sampleSecondMom (m_seq (subseq k)) (subseq k) ω - 1) ⟨p.1 + 2, by omega⟩
                ⟨q.1, by omega⟩ := by
            rw [lambdaHatV_def, Matrix.of_apply]
            simp_rw [mul_assoc, sum_truncatedKernel_diag_rz]
            have hterm : ∀ t : ℕ, jacResidual (P_d (subseq k)) gJac_d (fun _ ↦ 0) (fun _ ↦ 0)
                (subseq k) t ω p 0 * pseudoResidual g_d (fun _ ↦ 0) (fun _ ↦ 0)
                (subseq k) t ω q =
                (ω t ⟨p.1 + 2, by omega⟩ - gaussMean (m_seq (subseq k)) ⟨p.1 + 2, by omega⟩) *
                  (ω t ⟨q.1, by omega⟩ - gaussMean (m_seq (subseq k)) ⟨q.1, by omega⟩) :=
                fun t ↦ by
                  dsimp only [P_d, gJac_d, g_d]
                  simp only [jacResidual_def, piGamma_fixedPoly_eq _ hn1, Matrix.sub_apply,
                    pseudoResidual_def]
                  fin_cases p <;> fin_cases q <;>
                  · simp [meanJacMatrix_def]
            simp_rw [hterm, sampleSecondMom_def, Matrix.sub_apply, Matrix.of_apply,
              Matrix.one_apply]
            have hne : (⟨p.1 + 2, by omega⟩ : Fin 4) ≠ ⟨q.1, by omega⟩ := by
              intro h; simp only [Fin.ext_iff] at h; omega
            simp [hne]
          rw [happly, Real.norm_eq_abs]
          exact abs_entry_le_l2_opNorm_rz _ _ _
        simp only [hcard4, Fintype.card_fin, Nat.cast_one, Real.sqrt_one, mul_one] at hrect
        have hω' : ε ≤ ‖lambdaHatV (P_d (subseq k)) truncatedKernel (fun _ ↦ 1) g_d gJac_d
            (fun _ ↦ 0) (fun _ ↦ 0) (subseq k) ω‖ := by
          simpa only [Set.mem_ofPred_eq, sub_zero] using hω
        change ε / 2 ≤ ‖sampleSecondMom (m_seq (subseq k)) (subseq k) ω - 1‖; linarith
      exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
        (hsub_ev.mono fun k hm ↦ measureReal_mono hm (measure_ne_top _ _))
        (hM₂_zero (ε / 2) (by positivity))
    · refine tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop 1).mono fun k hk ↦ ?_)
      have hn1 : 1 ≤ subseq k := hk.trans (hsub.id_le k)
      ext ⟨p, q⟩ j
      rw [Subsingleton.elim j 0]
      have hint0 : ∀ t s : ℕ, (∫ ω : GaussSeqSpace,
          jacResidual (P_d (subseq k)) gJac_d (fun _ ↦ 0) (fun _ ↦ 0) (subseq k) s ω p 0 *
            pseudoResidual g_d (fun _ ↦ 0) (fun _ ↦ 0) (subseq k) t ω q ∂P_d (subseq k)) = 0 :=
        fun t s ↦ by
          have hfun : (fun ω : GaussSeqSpace ↦ jacResidual (P_d (subseq k)) gJac_d (fun _ ↦ 0)
              (fun _ ↦ 0) (subseq k) s ω p 0 * pseudoResidual g_d (fun _ ↦ 0) (fun _ ↦ 0)
              (subseq k) t ω q) = fun ω ↦
              (ω s ⟨p.1 + 2, by omega⟩ - gaussMean (m_seq (subseq k)) ⟨p.1 + 2, by omega⟩) *
                (ω t ⟨q.1, by omega⟩ - gaussMean (m_seq (subseq k)) ⟨q.1, by omega⟩) := by
            ext ω
            dsimp only [P_d, gJac_d, g_d]
            simp only [jacResidual_def, piGamma_fixedPoly_eq _ hn1, Matrix.sub_apply,
              pseudoResidual_def]
            fin_cases p <;> fin_cases q <;>
            · simp [meanJacMatrix_def]
          change ∫ ω : GaussSeqSpace, (fun ω' ↦
              jacResidual (P_d (subseq k)) gJac_d (fun _ ↦ 0) (fun _ ↦ 0) (subseq k) s ω' p 0 *
                pseudoResidual g_d (fun _ ↦ 0) (fun _ ↦ 0) (subseq k) t ω' q) ω ∂
              gaussSeqMeasure (m_seq (subseq k)) = 0
          rw [hfun, integral_mul_centered_eval_gaussSeq]
          have hne : (⟨p.1 + 2, by omega⟩ : Fin 4) ≠ ⟨q.1, by omega⟩ := by
            intro h; simp only [Fin.ext_iff] at h; omega
          simp [hne]
      simp [hint0]
  have hclt : HoldsJointCLT P_d g_d gJac_d (fun _ ↦ 0) (fun _ ↦ 0) subseq (fun _ ↦ 1) 1 := by
    let E := EuclideanSpace ℝ (Fin 2 ⊕ (Fin 1 × Fin 2))
    let Y : ℕ → GaussSeqSpace → E := fun k ω ↦
      (CFC.sqrt (1 : Matrix (Fin 2 ⊕ (Fin 1 × Fin 2)) (Fin 2 ⊕ (Fin 1 × Fin 2)) ℝ))⁻¹
        |>.toEuclideanLin
        (stackedScoreSum P_d g_d gJac_d (fun _ ↦ 0) (fun _ ↦ 0) (subseq k) ω)
    have hY_eq : ∀ {n : ℕ}, 1 ≤ n →
        (fun ω ↦ (CFC.sqrt (1 : Matrix (Fin 2 ⊕ (Fin 1 × Fin 2)) _ ℝ))⁻¹.toEuclideanLin
          (stackedScoreSum P_d g_d gJac_d (fun _ ↦ 0) (fun _ ↦ 0) n ω)) =
          stackedScoreSum P_d g_d gJac_d (fun _ ↦ 0) (fun _ ↦ 0) n := fun _ ↦ by
      ext ω idx; simp
    have hY_aem : ∀ k : ℕ, AEMeasurable (Y k) (P_d (subseq k)) := fun k ↦ by
      rcases Nat.eq_zero_or_pos (subseq k) with h0 | hpos
      · have hs0 : stackedScoreSum P_d g_d gJac_d (fun _ ↦ 0) (fun _ ↦ 0) (subseq k) =
            fun _ ↦ 0 := by ext ω idx; rw [h0]; simp [stackedScoreSum_def]
        have hY0 : Y k = fun _ ↦ 0 := by ext ω idx; simp [Y, hs0]
        rw [hY0]; exact aemeasurable_const
      · change AEMeasurable (fun ω ↦ (CFC.sqrt (1 : Matrix _ _ ℝ))⁻¹.toEuclideanLin
          (stackedScoreSum P_d g_d gJac_d (fun _ ↦ 0) (fun _ ↦ 0) (subseq k) ω)) (P_d (subseq k))
        rw [hY_eq hpos]
        exact (hasLaw_stackedScoreSum_fixedPoly m_seq hpos).aemeasurable
    refine ⟨1, zero_lt_one, fun n hn ↦ ⟨Matrix.isHermitian_one,
        by rw [Matrix.IsHermitian.minEigenvalue_one], fun idx₁ idx₂ ↦ ?_⟩,
      Matrix.PosDef.one, tendsto_const_nhds, ?_⟩
    · have hlaw := hasLaw_stackedScoreSum_fixedPoly m_seq hn
      have hm : Measurable (fun z : E ↦ z idx₁ * z idx₂) :=
        ((EuclideanSpace.proj idx₁).continuous.mul (EuclideanSpace.proj idx₂).continuous).measurable
      change (1 : Matrix _ _ ℝ) idx₁ idx₂ = ∫ ω,
          stackedScoreSum P_d g_d gJac_d (fun _ ↦ 0) (fun _ ↦ 0) n ω idx₁ *
          stackedScoreSum P_d g_d gJac_d (fun _ ↦ 0) (fun _ ↦ 0) n ω idx₂ ∂P_d n
      rw [← integral_mul_coord_stdGaussian_fixed idx₁ idx₂, ← hlaw.map_eq,
        integral_map hlaw.aemeasurable hm.aestronglyMeasurable]
    · rw [MeasureTheory.tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hY_aem
        aemeasurable_id]
      intro f
      refine tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop 1).mono fun k hk ↦ ?_)
      have hn1 : 1 ≤ subseq k := hk.trans (hsub.id_le k)
      have hlaw := hasLaw_stackedScoreSum_fixedPoly m_seq hn1
      have hYk : Y k = stackedScoreSum P_d g_d gJac_d (fun _ ↦ 0) (fun _ ↦ 0) (subseq k) :=
        hY_eq hn1
      change ∫ z : E, f z ∂stdGaussian E = ∫ ω : GaussSeqSpace, f (Y k ω) ∂P_d (subseq k)
      rw [hYk, ← hlaw.map_eq,
        integral_map hlaw.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  exact ⟨hnull, hOmega, hjac, hLambda, hclt⟩

theorem fixedPoly_isUniformSubsetARModel {m : ℝ} (hm : |m| ≤ 2) :
    IsUniformSubsetARModel (fun (_ : Unit) (_ : ℕ) ↦ gaussSeqMeasure m) rankZeroTheta
      truncatedKernel (fun _ ↦ 1) (fun _ ↦ doubleArrayEval) fixedPolyMoment fixedPolyMomentJac
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  refine ⟨fun _ ↦ ⟨fun _ ↦ measurable_id,
      (MeasureTheory.isTightMeasureSet_singleton (μ := gaussSeqMeasure m)).subset ?_⟩,
    fun _ n t _ _ ↦ (fixedPoly_measurable_and_memLp m n t).1,
    fun _ n t _ _ ↦ (fixedPoly_measurable_and_memLp m n t).2,
    fun _ n γ' ω _ _ ↦ cueCriterion_nonneg_of_posSemidef
      (hacLongRunVar_fixedPoly_posSemidef n 0 γ' ω),
    fun _ ns hns ↦ ?_⟩
  · rintro ν ⟨n, hn⟩
    simp [doubleArrayEval_def, ← hn]
  · exact ⟨id, 0, 0, fun _ _ ↦ 1, meanJacMatrix m, 0, fun _ ↦ 1, 1, strictMono_id,
      fixedPoly_isSubseqLimitPoint (fun _ ↦ m) (fun _ ↦ hm) m ns hns tendsto_const_nhds⟩

end FixedPolyModel

end Papers.arxiv_2507_01167
