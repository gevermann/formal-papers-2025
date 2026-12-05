/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Inoue, Òscar Jordà, Guido M.
   Kuersteiner, "Uniform Validity of the Subset Anderson-Rubin Test under Heteroskedasticity and
   Nonlinearity", arXiv:2507.01167 (v1), https://arxiv.org/abs/2507.01167. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01167.ErrataRankZero
public import Papers.arxiv_2507_01167.UniformWitness
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Nat.Nth
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Refutations of Rank-Unrestricted `lem:gamma-conv`(iii), `lem:LemA1`(ii), and `thm:AsySz`

Provides standalone, standard-Lean-axioms disproof theorems for the three literal claims in
`arXiv:2507.01167v1` (`AR_CUE_Uniform_July_01_2025_Final.tex`)
that fail in the unidentified (`r = 0 < d_γ = 1`) regime using the **single fixed** quadratic
polynomial moment `fixedPolyMoment` evaluated on stationary i.i.d. tight Gaussian double arrays
`doubleArrayEval` over `GaussSeqSpace := ℕ → Fin 4 → ℝ`:

1. `not_colSpaceProj_sub_tsvd_o_p_without_full_rank`: literal `lem:gamma-conv`(iii) (`L876–880`)
   fails at `m = 0` (`r = 0 < d_γ = 1`): on the high-probability good box event `rzGoodEvent n`
   (`(gaussSeqMeasure 0).real (rzGoodEvent n) ≥ rzBoxProb / 2 > 0`), `tsvdGram Γhat 1 = 0` while
   `‖colSpaceProj Ahat‖ = 1` for all large `n = m + 1`.
2. `not_remainder_o_p_without_full_rank`: literal `lem:LemA1`(ii) (`L1594`) fails at `m = 0`:
   `ϖ_n` is bounded below by `1 / 96` on `rzGoodEvent n` for all large `n = m + 1`.
3. `not_asymptoticSize_eq_alpha_with_ident_without_full_rank`: literal `thm:AsySz` (`L689–697`)
   fails on a fixed moment function `g₀ = fixedPolyMoment` and double array `χ = doubleArrayEval`
   even when `∃ χ_id γHat, hident` holds alongside `IsStandardHACKernel`, `IsUniformSubsetARModel`,
   and `d_γ < d`, on `ι := Bool` (`false ↦ gaussSeqMeasure 0`, `true ↦ gaussSeqMeasure 2`).

## Source correspondence

* `AR_CUE_Uniform_July_01_2025_Final.tex` (`arXiv:2507.01167v1`):
  * Section 3, `thm:AsySz` (L689–697), `lem:gamma-conv`(iii) (L876–880).
  * Appendix B.2, `lem:LemA1`(ii) (L1594).

-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Kronecker Matrix.Norms.L2Operator MatrixOrder NNReal

namespace Papers.arxiv_2507_01167

section RankZeroRefutations

private def scaledSumU (n : ℕ) (ω : GaussSeqSpace) (i : Fin 4) : ℝ :=
  (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ t ∈ Finset.Icc 1 n, ω t i

private lemma scaledSumU_eq_rpow_zBar0 {n : ℕ} (hn : 1 ≤ n) (ω : GaussSeqSpace) (i : Fin 4) :
    scaledSumU n ω i = (n : ℝ) ^ (1 / 2 : ℝ) * zBar 0 n ω i := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpow : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ)⁻¹ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]; norm_num
  simp only [scaledSumU, zBar_def, gaussMean_def, Fin.isValue]
  split_ifs <;> rw [← mul_assoc, hpow] <;> simp

private def rzBoxStep : Set (Fin 4 → ℝ) :=
  {x : Fin 4 → ℝ |
    x 0 ∈ Set.Ioo (1 : ℝ) 2 ∧
    x 1 ∈ Set.Ioo (0 : ℝ) (1 / 4) ∧
    x 2 ∈ Set.Ioo (1 : ℝ) 2 ∧
    x 3 ∈ Set.Ioo (0 : ℝ) (1 / 4)}

private def rzBoxU (n : ℕ) : Set GaussSeqSpace :=
  scaledSumU n ⁻¹' rzBoxStep

private def rzGoodEvent (n : ℕ) : Set GaussSeqSpace :=
  rzBoxU n ∩ {ω : GaussSeqSpace | ‖sampleSecondMom 0 n ω - 1‖ < 1 / 256}

private def rzBoxProb : ℝ :=
  (gaussStepMeasure 0).real rzBoxStep

private lemma measurableSet_rzBoxStep : MeasurableSet rzBoxStep :=
  ((measurable_pi_apply (0 : Fin 4) measurableSet_Ioo).inter
    ((measurable_pi_apply (1 : Fin 4) measurableSet_Ioo).inter
      ((measurable_pi_apply (2 : Fin 4) measurableSet_Ioo).inter
        (measurable_pi_apply (3 : Fin 4) measurableSet_Ioo))))

private lemma rzBoxProb_pos : 0 < rzBoxProb := by
  let μ₁ : Measure ℝ := gaussianReal 0 1
  have hν_eq : gaussStepMeasure 0 = Measure.pi fun _ : Fin 4 ↦ μ₁ := by
    rw [gaussStepMeasure_def]; dsimp only [μ₁]; congr 1; funext i; simp [gaussMean_def]
  let f : Fin 4 → Set ℝ := fun i ↦
    if i = 0 then Set.Ioo (1 : ℝ) 2 else
    if i = 1 then Set.Ioo (0 : ℝ) (1 / 4) else
    if i = 2 then Set.Ioo (1 : ℝ) 2 else Set.Ioo (0 : ℝ) (1 / 4)
  let S : Set (Fin 4 → ℝ) := Set.univ.pi f
  have heq : rzBoxStep = S := by
    ext x; simp only [rzBoxStep, Set.mem_ofPred_eq, S, Set.mem_pi, Set.mem_univ,
      forall_true_left]
    constructor
    · intro h i
      fin_cases i
      · simpa [f] using h.1
      · simpa [f] using h.2.1
      · simpa [f] using h.2.2.1
      · simpa [f] using h.2.2.2
    · intro h
      exact ⟨by simpa [f] using h 0, by simpa [f] using h 1,
        by simpa [f] using h 2, by simpa [f] using h 3⟩
  have hIoo_pos : ∀ {a b : ℝ}, a < b → 0 < μ₁ (Set.Ioo a b) := fun {a b} hab ↦ by
    rw [gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Ioo a b), ENNReal.ofReal_pos]
    refine (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun _ ↦ (gaussianPDFReal_pos _ _ _ one_ne_zero).le)
      (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn).mpr ?_
    have hsub : Set.Ioo a b ⊆ Function.support (gaussianPDFReal 0 1) ∩ Set.Ioo a b :=
      fun x hx ↦ ⟨(gaussianPDFReal_pos _ _ _ one_ne_zero).ne', hx⟩
    have hvol : 0 < volume (Set.Ioo a b) := by simpa [Real.volume_Ioo] using sub_pos.mpr hab
    exact hvol.trans_le (measure_mono hsub)
  have h12 : μ₁ (Set.Ioo (1 : ℝ) 2) ≠ 0 := (hIoo_pos (by norm_num)).ne'
  have h04 : μ₁ (Set.Ioo (0 : ℝ) (1 / 4)) ≠ 0 := (hIoo_pos (by norm_num)).ne'
  have hS_ne : (Measure.pi fun _ : Fin 4 ↦ μ₁) S ≠ 0 := by
    dsimp only [S]; rw [Measure.pi_pi, Fin.prod_univ_four]
    have h0 : f 0 = Set.Ioo 1 2 := rfl
    have h1 : f 1 = Set.Ioo 0 (1 / 4) := rfl
    have h2 : f 2 = Set.Ioo 1 2 := rfl
    have h3 : f 3 = Set.Ioo 0 (1 / 4) := rfl
    rw [h0, h1, h2, h3]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h12 h04) h12) h04
  rw [rzBoxProb, measureReal_def, hν_eq, heq]
  exact ENNReal.toReal_pos hS_ne (measure_ne_top _ S)

private lemma rzBoxU_prob_eq {n : ℕ} (hn : 1 ≤ n) :
    (gaussSeqMeasure 0).real (rzBoxU n) = rzBoxProb := by
  have hmeas_U : Measurable (scaledSumU n) := measurable_pi_iff.mpr fun i ↦ measurable_const.mul
    (Finset.measurable_sum _ fun t _ ↦ (measurable_pi_apply i).comp (measurable_pi_apply t))
  have hlaw : HasLaw (scaledSumU n) (gaussStepMeasure 0) (gaussSeqMeasure 0) :=
    hasLaw_scaledSum_stdSeq hn
  rw [rzBoxProb, ← hlaw.map_eq, measureReal_def, measureReal_def,
    Measure.map_apply hmeas_U measurableSet_rzBoxStep]
  rfl

private lemma rzGoodEvent_prob_ge :
    ∀ᶠ n : ℕ in atTop, rzBoxProb / 2 ≤ (gaussSeqMeasure 0).real (rzGoodEvent n) := by
  obtain ⟨C₂, _, hC₂_bound⟩ := sampleSecondMom_chebyshev_bound
  have ht : Tendsto (fun n : ℕ ↦ C₂ / ((n : ℝ) * (1 / 256 : ℝ) ^ 2)) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ ↦ (C₂ / (1 / 256 : ℝ) ^ 2) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
      have h0 := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
        (C₂ / (1 / 256 : ℝ) ^ 2)
      rwa [mul_zero] at h0
    exact h.congr fun n ↦ by ring
  have hev : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ C₂ / ((n : ℝ) * (1 / 256 : ℝ) ^ 2) ≤ rzBoxProb / 2 :=
    (Filter.eventually_ge_atTop 1).and
      (ht.eventually (ge_mem_nhds (half_pos rzBoxProb_pos)))
  refine hev.mono fun n ⟨hn1, htail⟩ ↦ ?_
  have hcov : rzBoxU n ⊆
      rzGoodEvent n ∪ {ω : GaussSeqSpace | 1 / 256 ≤ ‖sampleSecondMom 0 n ω - 1‖} := by
    intro ω hω
    by_cases hlt : ‖sampleSecondMom 0 n ω - 1‖ < 1 / 256
    · exact Or.inl ⟨hω, hlt⟩
    · exact Or.inr (not_lt.mp hlt)
  have hm := (measureReal_mono (μ := gaussSeqMeasure 0) hcov (measure_ne_top _ _)).trans
    (measureReal_union_le (μ := gaussSeqMeasure 0) _ _)
  have hbd := (hC₂_bound 0 hn1 (by norm_num : (0 : ℝ) < 1 / 256)).trans htail
  rw [rzBoxU_prob_eq hn1] at hm
  linarith

private lemma abs_entry_col_le_l2_opNorm (E : Matrix (Fin 2) (Fin 1) ℝ) (i : Fin 2) :
    |E i 0| ≤ ‖E‖ := by
  let e1 : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm ![1]
  have hev : (E *ᵥ e1.ofLp) i = E i 0 := by simp [e1, Matrix.mulVec, dotProduct]
  have h1 : |E i 0| ≤ ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (E *ᵥ e1.ofLp)‖ := by
    simpa [hev, Real.norm_eq_abs] using
      PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin 2) ℝ).symm (E *ᵥ e1.ofLp)) i
  have h2 : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (E *ᵥ e1.ofLp)‖ ≤ ‖E‖ * ‖e1‖ :=
    E.l2_opNorm_mulVec e1
  have h3 : ‖e1‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e1]
  exact h1.trans (h2.trans_eq (by rw [h3, mul_one]))

private lemma rzGoodEvent_om0_bounds {n : ℕ} (hn : 1 ≤ n) {ω : GaussSeqSpace}
    (hω : ω ∈ rzGoodEvent n) :
    let g_d : ℕ → ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → GaussSeqSpace → Fin 2 → ℝ :=
      fun _ t β γ ω' ↦ fixedPolyMoment (ω' t) β γ
    let om0 := hacLongRunVar truncatedKernel (fun _ ↦ 1) g_d n 0 0 ω
    om0.PosDef ∧ ‖om0⁻¹‖ ≤ 2 ∧ ‖(CFC.sqrt om0)⁻¹ - 1‖ ≤ 1 / 16 := by
  intro g_d om0
  have hdiff_le : ‖om0 - 1‖ ≤ 1 / 32 := by
    have h1 := hacLongRunVar_fixedPoly_sub_one_norm_le (m := 0) (by norm_num) hn 0 (γ := 0)
      (by norm_num) ω
    simp only [Pi.zero_apply, abs_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero] at h1
    change ‖om0 - 1‖ ≤ 8 * ‖sampleSecondMom 0 n ω - 1‖ at h1
    have hM : ‖sampleSecondMom 0 n ω - 1‖ < 1 / 256 := hω.2
    linarith
  have h32 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - om0‖ ≤ (1 / 2 : ℝ) *
      (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).isHermitian.minEigenvalue := by
    rw [norm_sub_rev, Matrix.IsHermitian.minEigenvalue_one (n := Fin 2) (𝕜 := ℝ), mul_one]
    linarith
  have hom_herm : om0.IsHermitian :=
    hacLongRunVar_isHermitian_of_even truncatedKernel_isStandardHACKernel.2.2.1 _ _ _ _ _ _
  have hom_pd : om0.PosDef :=
    Matrix.PosDef.posDef_of_l2_opNorm_sub_le Matrix.PosDef.one hom_herm (by norm_num) h32
  have hom_inv_diff : ‖om0⁻¹ - 1‖ ≤ 1 / 16 := by
    have hinv_le := Matrix.PosDef.l2_opNorm_inv_sub_inv_le (A := (1 : Matrix (Fin 2) (Fin 2) ℝ))
      Matrix.PosDef.one hom_herm (b := (1 / 2 : ℝ)) (by norm_num) h32
    have hinv_eq : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 := inv_one
    have hrev : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - om0‖ = ‖om0 - 1‖ := norm_sub_rev _ _
    rw [hinv_eq, Matrix.IsHermitian.minEigenvalue_one (n := Fin 2) (𝕜 := ℝ), one_pow, mul_one,
      hrev, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hinv_le
    linarith
  have hom_inv : ‖om0⁻¹‖ ≤ 2 := by
    have h1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ)]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
    have h2 := norm_add_le (om0⁻¹ - 1) (1 : Matrix (Fin 2) (Fin 2) ℝ)
    rw [sub_add_cancel] at h2
    linarith
  have hsqrt_inv : ‖(CFC.sqrt om0)⁻¹ - 1‖ ≤ 1 / 16 := by
    let S := CFC.sqrt om0
    have hS_pd : S.PosDef := posDef_cfc_sqrt hom_pd
    let H : Matrix (Fin 2) (Fin 2) ℝ := S⁻¹ - 1
    have hH : H.IsHermitian := hS_pd.inv.isHermitian.sub isHermitian_one
    have heig : ∀ i : Fin 2, |hH.eigenvalues i| ≤ 1 / 16 := fun i ↦ by
      let ν : ℝ := hH.eigenvalues i
      let yLp : EuclideanSpace ℝ (Fin 2) := hH.eigenvectorBasis i
      let y : Fin 2 → ℝ := yLp.ofLp
      have hy_norm : ‖yLp‖ = 1 := hH.eigenvectorBasis.norm_eq_one i
      have hy_ne : y ≠ 0 := fun h0 ↦ by
        have hyLp0 : yLp = 0 := WithLp.ofLp_injective 2 h0
        rw [hyLp0, norm_zero] at hy_norm; exact zero_ne_one hy_norm
      have hy_dot : y ⬝ᵥ y = 1 := by
        calc y ⬝ᵥ y = ∑ k : Fin 2, ‖yLp k‖ ^ 2 := by
              simp [dotProduct, y, Real.norm_eq_abs, sq]
          _ = ‖yLp‖ ^ 2 := (EuclideanSpace.norm_sq_eq yLp).symm
          _ = 1 := by rw [hy_norm, one_pow]
      have hHy : H *ᵥ y = ν • y := hH.mulVec_eigenvectorBasis i
      have hSinv_y : S⁻¹ *ᵥ y = (ν + 1) • y := by
        calc S⁻¹ *ᵥ y = (H + 1) *ᵥ y := by simp [H]
          _ = H *ᵥ y + 1 *ᵥ y := Matrix.add_mulVec _ _ _
          _ = ν • y + y := by rw [hHy, Matrix.one_mulVec]
          _ = (ν + 1) • y := by rw [add_smul, one_smul]
      have hnu_pos : 0 < ν + 1 := by
        have hp : 0 < star y ⬝ᵥ (S⁻¹ *ᵥ y) := hS_pd.inv.dotProduct_mulVec_pos hy_ne
        simpa [star_trivial, hSinv_y, dotProduct_smul, smul_eq_mul, hy_dot] using hp
      have hSy : S *ᵥ y = (ν + 1)⁻¹ • y := by
        have hSSinv : S * S⁻¹ = 1 :=
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hS_pd.det_pos.ne')
        have hmul : S *ᵥ (S⁻¹ *ᵥ y) = (ν + 1) • (S *ᵥ y) := by
          rw [hSinv_y, Matrix.mulVec_smul]
        rw [Matrix.mulVec_mulVec, hSSinv, Matrix.one_mulVec] at hmul
        calc S *ᵥ y = (ν + 1)⁻¹ • ((ν + 1) • (S *ᵥ y)) := by
              rw [smul_smul, inv_mul_cancel₀ hnu_pos.ne', one_smul]
          _ = (ν + 1)⁻¹ • y := by rw [← hmul]
      have hom_y : om0 *ᵥ y = ((ν + 1)⁻¹) ^ 2 • y := by
        have hSS : S * S = om0 := CFC.sqrt_mul_sqrt_self om0 hom_pd.posSemidef.nonneg
        calc om0 *ᵥ y = (S * S) *ᵥ y := by rw [hSS]
          _ = S *ᵥ (S *ᵥ y) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = S *ᵥ ((ν + 1)⁻¹ • y) := by rw [hSy]
          _ = (ν + 1)⁻¹ • (S *ᵥ y) := Matrix.mulVec_smul _ _ _
          _ = (ν + 1)⁻¹ • ((ν + 1)⁻¹ • y) := by rw [hSy]
          _ = ((ν + 1)⁻¹) ^ 2 • y := by rw [smul_smul, ← sq]
      have hquad_om : y ⬝ᵥ (om0 *ᵥ y) = ((ν + 1)⁻¹) ^ 2 := by
        rw [hom_y, dotProduct_smul, smul_eq_mul, hy_dot, mul_one]
      have hquad_diff : |y ⬝ᵥ ((om0 - 1) *ᵥ y)| ≤ 1 / 32 := by
        let zLp : EuclideanSpace ℝ (Fin 2) :=
          (EuclideanSpace.equiv (Fin 2) ℝ).symm ((om0 - 1) *ᵥ y)
        have hinner : y ⬝ᵥ ((om0 - 1) *ᵥ y) = ⟪yLp, zLp⟫_ℝ := by
          rw [PiLp.inner_apply]; simp [y, zLp, dotProduct, mul_comm]
        have hcs : |⟪yLp, zLp⟫_ℝ| ≤ ‖yLp‖ * ‖zLp‖ := abs_real_inner_le_norm yLp zLp
        have hz : ‖zLp‖ ≤ ‖om0 - 1‖ * ‖yLp‖ := (om0 - 1).l2_opNorm_mulVec yLp
        rw [hinner]
        rw [hy_norm, one_mul] at hcs
        rw [hy_norm, mul_one] at hz
        exact hcs.trans (hz.trans hdiff_le)
      have hsub1 : y ⬝ᵥ ((om0 - 1) *ᵥ y) = ((ν + 1)⁻¹) ^ 2 - 1 := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hquad_om, hy_dot]
      rw [hsub1] at hquad_diff
      have hlo : 31 / 32 ≤ ((ν + 1)⁻¹) ^ 2 := by linarith [(abs_le.mp hquad_diff).1]
      have hhi : ((ν + 1)⁻¹) ^ 2 ≤ 33 / 32 := by linarith [(abs_le.mp hquad_diff).2]
      have hnu_ub : ν ≤ 1 / 16 := by
        by_contra! hgt
        have h1 : (17 / 16 : ℝ) < ν + 1 := by linarith
        have h2 : (ν + 1)⁻¹ < 16 / 17 :=
          (inv_lt_inv₀ (by positivity) (by positivity)).mpr h1 |>.trans_eq (by norm_num)
        have h3 : ((ν + 1)⁻¹) ^ 2 < (16 / 17 : ℝ) ^ 2 :=
          pow_lt_pow_left₀ h2 (inv_nonneg.mpr hnu_pos.le) two_ne_zero
        have h4 : (16 / 17 : ℝ) ^ 2 < 31 / 32 := by norm_num
        linarith
      have hnu_lb : -(1 / 16 : ℝ) ≤ ν := by
        by_contra! hlt
        have h1 : ν + 1 < 15 / 16 := by linarith
        have h2 : (16 / 15 : ℝ) < (ν + 1)⁻¹ :=
          ((inv_lt_inv₀ (by positivity : (0 : ℝ) < 15 / 16) hnu_pos).mpr h1).trans_eq'
            (by norm_num)
        have h3 : (16 / 15 : ℝ) ^ 2 < ((ν + 1)⁻¹) ^ 2 :=
          pow_lt_pow_left₀ h2 (by positivity) two_ne_zero
        have h4 : 33 / 32 < (16 / 15 : ℝ) ^ 2 := by norm_num
        linarith
      exact abs_le.mpr ⟨hnu_lb, hnu_ub⟩
    rw [hH.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue]
    obtain ⟨i_min, hi_min⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
    obtain ⟨i_max, hi_max⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue.1
    exact max_le (hi_min ▸ heig i_min) (hi_max ▸ heig i_max)
  exact ⟨hom_pd, hom_inv, hsqrt_inv⟩

private lemma rzGoodEvent_orthJacMatrix_bounds {n : ℕ} (hn : 10000 ≤ n) {ω : GaussSeqSpace}
    (hω : ω ∈ rzGoodEvent n) :
    let g_d : ℕ → ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → GaussSeqSpace → Fin 2 → ℝ :=
      fun _ t β γ ω' ↦ fixedPolyMoment (ω' t) β γ
    let gJac_d : ℕ → ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → GaussSeqSpace → Matrix (Fin 2) (Fin 1) ℝ :=
      fun _ t β γ ω' ↦ fixedPolyMomentJac (ω' t) β γ
    let om0 := hacLongRunVar truncatedKernel (fun _ ↦ 1) g_d n 0 0 ω
    let Ahat := orthJacMatrix truncatedKernel (fun _ ↦ 1) g_d gJac_d (fun _ ↦ 0) (fun _ ↦ 0) n ω
    let Γhat :=
      (empiricalMomentJac gJac_d (fun _ ↦ 0) n 0 ω)ᵀ * om0⁻¹ *
        empiricalMomentJac gJac_d (fun _ ↦ 0) n 0 ω
    let W0 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i (_ : Fin 1) ↦
      scaledSumU n ω ⟨i.1 + 2, by omega⟩
    ‖Γhat‖ < 1 ∧
      tsvdGram Γhat 1 = 0 ∧
      ‖(n : ℝ) ^ (1 / 2 : ℝ) • Ahat - W0‖ ≤ 5 / 16 ∧
      ‖colSpaceProj Ahat - Ahat * (tsvdGram Γhat 1).hermitianPseudoInverse * Ahatᵀ‖ = 1 := by
  intro g_d gJac_d om0 Ahat Γhat W0
  let g0 := empiricalMoment g_d n 0 0 ω
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_ge : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr_pos : 0 < (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hn_pos _
  have hsqrt_half : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
  obtain ⟨hom_pd, hom_inv_norm, hsqrt_inv⟩ := rzGoodEvent_om0_bounds hn1 hω
  have hx : scaledSumU n ω 0 ∈ Set.Ioo (1 : ℝ) 2 ∧
      scaledSumU n ω 1 ∈ Set.Ioo (0 : ℝ) (1 / 4) ∧
      scaledSumU n ω 2 ∈ Set.Ioo (1 : ℝ) 2 ∧
      scaledSumU n ω 3 ∈ Set.Ioo (0 : ℝ) (1 / 4) := hω.1
  have hU_le : ∀ i : Fin 4, |scaledSumU n ω i| ≤ 2 := fun i ↦ by
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      rw [abs_le] <;> constructor <;>
      linarith [hx.1.1, hx.1.2, hx.2.1.1, hx.2.1.2, hx.2.2.1.1, hx.2.2.1.2, hx.2.2.2.1, hx.2.2.2.2]
  have hg0_eq : g0 = fun i : Fin 2 ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * scaledSumU n ω ⟨i.1, by omega⟩ := by
    ext i
    simp only [g0, g_d, empiricalMoment_apply, scaledSumU, ← mul_assoc, rpow_neg_half_sq_rz hn1]
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · simp [fixedPolyMoment_zero]
    · simp [fixedPolyMoment_one]
  have hg0_norm : ‖g0‖ ≤ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
      rw [hg0_eq, Real.norm_eq_abs, abs_mul, abs_of_pos hr_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right (hU_le _) hr_pos.le
  let J := empiricalMomentJac gJac_d (fun _ ↦ 0) n 0 ω
  have hJ_eq : J = Matrix.of fun i (_ : Fin 1) ↦
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * scaledSumU n ω ⟨i.1 + 2, by omega⟩ := by
    ext i j; rw [Subsingleton.elim j 0]
    simp only [J, empiricalMomentJac_apply, gJac_d, Matrix.of_apply, scaledSumU, ← mul_assoc,
      rpow_neg_half_sq_rz hn1]
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · simp [fixedPolyMomentJac_zero]
    · simp [fixedPolyMomentJac_one]
  have hJ_norm : ‖J‖ ≤ 2 * Real.sqrt 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [hJ_eq]
    have hrect := rect_opNorm_le_of_entry_le_rz
      (A := Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦
        (n : ℝ) ^ (-(1 / 2 : ℝ)) * scaledSumU n ω ⟨i.1 + 2, by omega⟩)
      (by positivity : 0 ≤ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ))) fun i _ ↦ by
        rw [Matrix.of_apply, Real.norm_eq_abs, abs_mul, abs_of_pos hr_pos, mul_comm]
        exact mul_le_mul_of_nonneg_right (hU_le _) hr_pos.le
    simp only [Fintype.card_fin, Nat.cast_two, Nat.cast_one, Real.sqrt_one, mul_one] at hrect
    exact hrect.trans_eq (by ring)
  have hJ_norm_sq : ‖J‖ ^ 2 ≤ 8 * (n : ℝ)⁻¹ := by
    have h1 := pow_le_pow_left₀ (norm_nonneg J) hJ_norm 2
    rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two] at h1
    have hsq : ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (n : ℝ)⁻¹ := by
      rw [sq]; exact rpow_neg_half_sq_rz hn1
    rw [hsq] at h1
    exact h1.trans (by norm_num)
  have hΓ_norm : ‖Γhat‖ < 1 := by
    have hJT : ‖Jᵀ‖ = ‖J‖ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.l2_opNorm_conjTranspose J
    calc ‖Γhat‖ ≤ ‖Jᵀ * om0⁻¹‖ * ‖J‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Jᵀ‖ * ‖om0⁻¹‖) * ‖J‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ = ‖om0⁻¹‖ * ‖J‖ ^ 2 := by rw [hJT]; ring
      _ ≤ 2 * (8 * (n : ℝ)⁻¹) := mul_le_mul hom_inv_norm hJ_norm_sq (sq_nonneg _) (by norm_num)
      _ = 16 * (n : ℝ)⁻¹ := by ring
      _ < 1 := by rw [show (16 : ℝ) * (n : ℝ)⁻¹ = 16 / (n : ℝ) by ring, div_lt_one hn_pos]; linarith
  have htsvd : tsvdGram Γhat 1 = 0 := tsvdGram_eq_zero_of_norm_le Γhat hΓ_norm.le
  let L2 := lambdaHatTwo truncatedKernel (fun _ ↦ 1) g_d gJac_d (fun _ ↦ 0) n 0 ω
  have hL2_norm : ‖L2‖ ≤ 1 / 128 := by
    have hentry : ∀ (pq : Fin 2 × Fin 2) (j : Fin 1), ‖L2 pq j‖ ≤ 1 / 256 := fun ⟨p, q⟩ j ↦ by
      rw [Subsingleton.elim j 0]
      have happly : L2 (p, q) 0 =
          (sampleSecondMom 0 n ω - 1) ⟨p.1 + 2, by omega⟩ ⟨q.1, by omega⟩ := by
        dsimp only [L2]; rw [lambdaHatTwo_def, Matrix.of_apply]
        simp_rw [mul_assoc, sum_truncatedKernel_diag_rz]
        have hterm : ∀ t : ℕ, gJac_d n t 0 0 ω p 0 * g_d n t 0 0 ω q =
            (ω t ⟨p.1 + 2, by omega⟩ - gaussMean 0 ⟨p.1 + 2, by omega⟩) *
              (ω t ⟨q.1, by omega⟩ - gaussMean 0 ⟨q.1, by omega⟩) := fun t ↦ by
          fin_cases p <;> fin_cases q <;>
            simp [gJac_d, g_d, fixedPolyMomentJac_def, fixedPolyMoment_def]
        simp_rw [hterm, sampleSecondMom_def, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply]
        have hne : (⟨p.1 + 2, by omega⟩ : Fin 4) ≠ ⟨q.1, by omega⟩ := by
          intro h; simp only [Fin.ext_iff] at h; omega
        simp [hne]
      rw [happly, Real.norm_eq_abs]
      exact (abs_entry_le_l2_opNorm_rz _ _ _).trans hω.2.le
    have hrect := rect_opNorm_le_of_entry_le_rz (A := L2) (by norm_num) hentry
    have hcard4 : Real.sqrt (Fintype.card (Fin 2 × Fin 2)) = 2 := by
      simp [show (4 : ℝ) = 2 ^ 2 by norm_num]
    simp only [hcard4, Fintype.card_fin, Nat.cast_one, Real.sqrt_one, mul_one] at hrect
    exact hrect.trans_eq (by norm_num)
  let K := kronRowContract (om0⁻¹ *ᵥ g0) L2
  have hK_norm : ‖K‖ ≤ 1 / 16 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hu_norm : ‖om0⁻¹ *ᵥ g0‖ ≤ 4 * Real.sqrt 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      calc ‖om0⁻¹ *ᵥ g0‖ ≤ Real.sqrt 2 * ‖om0⁻¹‖ * ‖g0‖ := norm_mulVec_fin_le _ _
        _ ≤ Real.sqrt 2 * 2 * (2 * (n : ℝ) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hom_inv_norm (Real.sqrt_nonneg _)) hg0_norm
              (norm_nonneg _) (by positivity)
        _ = 4 * Real.sqrt 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
    calc ‖K‖ ≤ Real.sqrt 2 * ‖om0⁻¹ *ᵥ g0‖ * ‖L2‖ := norm_kronRowContract_le _ _
      _ ≤ Real.sqrt 2 * (4 * Real.sqrt 2 * (n : ℝ) ^ (-(1 / 2 : ℝ))) * (1 / 128) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hu_norm (Real.sqrt_nonneg _)) hL2_norm
            (norm_nonneg _) (by positivity)
      _ = 4 * (Real.sqrt 2 * Real.sqrt 2) * (1 / 128) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
      _ = 1 / 16 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [Real.mul_self_sqrt zero_le_two]; ring
  let D : Matrix (Fin 2) (Fin 1) ℝ := J - K
  have hD_scale : ‖(n : ℝ) ^ (1 / 2 : ℝ) • D - W0‖ ≤ 1 / 16 := by
    have hJ_scale : (n : ℝ) ^ (1 / 2 : ℝ) • J = W0 := by
      ext i j; rw [Subsingleton.elim j 0]
      simp only [Matrix.smul_apply, smul_eq_mul, hJ_eq, Matrix.of_apply, ← mul_assoc, hsqrt_half,
        one_mul, W0]
    rw [show (n : ℝ) ^ (1 / 2 : ℝ) • D - W0 = -((n : ℝ) ^ (1 / 2 : ℝ) • K) by
        simp only [D, smul_sub, hJ_scale]; abel,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hn_pos _)]
    calc (n : ℝ) ^ (1 / 2 : ℝ) * ‖K‖
        ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (1 / 16 * (n : ℝ) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hK_norm (Real.rpow_nonneg hn_pos.le _)
      _ = 1 / 16 * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
      _ = 1 / 16 := by rw [hsqrt_half, mul_one]
  have hD_norm : ‖(n : ℝ) ^ (1 / 2 : ℝ) • D‖ ≤ 49 / 16 := by
    have hW0 : ‖W0‖ ≤ 2 * Real.sqrt 2 := by
      have hrect := rect_opNorm_le_of_entry_le_rz (A := W0) zero_le_two fun i _ ↦ by
        dsimp only [W0]; rw [Matrix.of_apply, Real.norm_eq_abs]; exact hU_le _
      simp only [Fintype.card_fin, Nat.cast_two, Nat.cast_one, Real.sqrt_one, mul_one] at hrect
      exact hrect.trans_eq (mul_comm _ _)
    have hrt2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_iff]; norm_num
    have htri := norm_add_le ((n : ℝ) ^ (1 / 2 : ℝ) • D - W0) W0
    rw [sub_add_cancel] at htri
    linarith
  have hA_scale_diff : ‖(n : ℝ) ^ (1 / 2 : ℝ) • Ahat - W0‖ ≤ 5 / 16 := by
    have hid : (n : ℝ) ^ (1 / 2 : ℝ) • Ahat =
        ((CFC.sqrt om0)⁻¹ - 1) * ((n : ℝ) ^ (1 / 2 : ℝ) • D) + (n : ℝ) ^ (1 / 2 : ℝ) • D := by
      change (n : ℝ) ^ (1 / 2 : ℝ) • ((CFC.sqrt om0)⁻¹ * D) = _
      rw [Matrix.sub_mul, Matrix.one_mul, sub_add_cancel, Matrix.mul_smul]
    rw [show (n : ℝ) ^ (1 / 2 : ℝ) • Ahat - W0 =
      ((CFC.sqrt om0)⁻¹ - 1) * ((n : ℝ) ^ (1 / 2 : ℝ) • D) +
        ((n : ℝ) ^ (1 / 2 : ℝ) • D - W0) by rw [hid]; abel]
    calc ‖((CFC.sqrt om0)⁻¹ - 1) * ((n : ℝ) ^ (1 / 2 : ℝ) • D) +
          ((n : ℝ) ^ (1 / 2 : ℝ) • D - W0)‖
        ≤ ‖((CFC.sqrt om0)⁻¹ - 1) * ((n : ℝ) ^ (1 / 2 : ℝ) • D)‖ +
          ‖(n : ℝ) ^ (1 / 2 : ℝ) • D - W0‖ := norm_add_le _ _
      _ ≤ ‖(CFC.sqrt om0)⁻¹ - 1‖ * ‖(n : ℝ) ^ (1 / 2 : ℝ) • D‖ + 1 / 16 :=
          add_le_add (Matrix.l2_opNorm_mul _ _) hD_scale
      _ ≤ (1 / 16) * (49 / 16) + 1 / 16 :=
          add_le_add (mul_le_mul hsqrt_inv hD_norm (norm_nonneg _) (by norm_num)) le_rfl
      _ ≤ 5 / 16 := by norm_num
  have hentry0 : 11 / 16 ≤ ((n : ℝ) ^ (1 / 2 : ℝ) • Ahat) 0 0 := by
    have hmat_abs : |((n : ℝ) ^ (1 / 2 : ℝ) • Ahat) 0 0 - scaledSumU n ω 2| ≤
        ‖(n : ℝ) ^ (1 / 2 : ℝ) • Ahat - W0‖ := by
      simpa [W0, Matrix.sub_apply, Matrix.of_apply] using
        abs_entry_col_le_l2_opNorm ((n : ℝ) ^ (1 / 2 : ℝ) • Ahat - W0) 0
    have hge1 : (1 : ℝ) < scaledSumU n ω 2 := hω.1.2.2.1.1
    linarith [(abs_le.mp (hmat_abs.trans hA_scale_diff)).1]
  have hP_norm : ‖colSpaceProj Ahat‖ = 1 := by
    let u : Fin 2 → ℝ := fun i ↦ Ahat i 0
    have hu_ne : u ≠ 0 := by
      intro hu0
      have h00 : Ahat 0 0 = 0 := congrFun hu0 0
      have hs0 : ((n : ℝ) ^ (1 / 2 : ℝ) • Ahat) 0 0 = 0 := by simp [h00]
      linarith
    have hproj_herm := colSpaceProj_isHermitian Ahat
    have hproj_idem := colSpaceProj_idempotent Ahat
    have hproj_mul : colSpaceProj Ahat *ᵥ u = u := by
      have hm : (colSpaceProj Ahat * Ahat) *ᵥ ![1] = Ahat *ᵥ ![1] := by
        rw [colSpaceProj_mul_self]
      have hAu : Ahat *ᵥ ![1] = u := by ext i; simp [Matrix.mulVec, dotProduct, u]
      rw [← Matrix.mulVec_mulVec, hAu] at hm
      exact hm
    have hproj_le : ‖colSpaceProj Ahat‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ)]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [one_mul, Matrix.toEuclideanCLM_apply]
      have hx_eq : (colSpaceProj Ahat).toEuclideanLin x +
          (1 - colSpaceProj Ahat).toEuclideanLin x = x := by simp [sub_eq_add_neg]
      have horth : ⟪(colSpaceProj Ahat).toEuclideanLin x,
          (1 - colSpaceProj Ahat).toEuclideanLin x⟫_ℝ = 0 := by
        have hzero : (colSpaceProj Ahat)ᴴ * (1 - colSpaceProj Ahat) = 0 := by
          rw [hproj_herm.eq, mul_sub, mul_one, hproj_idem, sub_self]
        have hadj := ContinuousLinearMap.adjoint_inner_right
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (colSpaceProj Ahat)) x
          ((1 - colSpaceProj Ahat).toEuclideanLin x)
        rw [Matrix.adjoint_toEuclideanCLM, Matrix.toEuclideanCLM_apply,
          Matrix.toEuclideanCLM_apply, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
          hzero, map_zero, LinearMap.zero_apply, inner_zero_right] at hadj
        exact hadj.symm
      have hpyth := norm_add_sq_real ((colSpaceProj Ahat).toEuclideanLin x)
        ((1 - colSpaceProj Ahat).toEuclideanLin x)
      rw [hx_eq, horth, mul_zero, add_zero] at hpyth
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (by linarith [sq_nonneg ‖(1 - colSpaceProj Ahat).toEuclideanLin x‖])
    have hproj_ge : 1 ≤ ‖colSpaceProj Ahat‖ := by
      let uLp : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm u
      have huLp_ne : uLp ≠ 0 := fun h0 ↦ hu_ne (congrArg WithLp.ofLp h0)
      have hmul := (colSpaceProj Ahat).l2_opNorm_mulVec uLp
      have hveq : (EuclideanSpace.equiv (Fin 2) ℝ).symm (colSpaceProj Ahat *ᵥ uLp.ofLp) = uLp := by
        ext i; exact congrFun hproj_mul i
      rw [hveq] at hmul
      exact le_of_mul_le_mul_right (by simpa [one_mul] using hmul) (norm_pos_iff.mpr huLp_ne)
    exact le_antisymm hproj_le hproj_ge
  refine ⟨hΓ_norm, htsvd, hA_scale_diff, ?_⟩
  rw [htsvd, Matrix.hermitianPseudoInverse_zero, Matrix.mul_zero, Matrix.zero_mul, sub_zero,
    hP_norm]

/-- Disproof of literal Lemma 1(iii) (`lem:gamma-conv`(iii), L876–880) in the rank-zero
(`r = 0 < d_γ = 1`) regime for the fixed polynomial moment `fixedPolyMoment` evaluated on
stationary tight Gaussian double arrays `doubleArrayEval` over `GaussSeqSpace` (`m = 0`): under
all standing assumptions and `ε = 1`, `P_{Â_n} - Â_n Γ̊_n^+ Â_n'` is not `o_p(1)`. -/
theorem not_colSpaceProj_sub_tsvd_o_p_without_full_rank :
    let P : ℕ → Measure GaussSeqSpace := fun _ ↦ gaussSeqMeasure 0
    let χ : Unit → ℕ → ℕ → GaussSeqSpace → Fin 4 → ℝ := fun _ ↦ doubleArrayEval
    let g_d : ℕ → ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → GaussSeqSpace → Fin 2 → ℝ :=
      fun n t β γ ω ↦ fixedPolyMoment (χ () n t ω) β γ
    let gJac_d : ℕ → ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → GaussSeqSpace → Matrix (Fin 2) (Fin 1) ℝ :=
      fun n t β γ ω ↦ fixedPolyMomentJac (χ () n t ω) β γ
    let β₀ : ℕ → Fin 1 → ℝ := fun _ ↦ 0
    let γ₀ : ℕ → Fin 1 → ℝ := fun _ ↦ 0
    let subseq : ℕ → ℕ := fun m ↦ m + 1
    let ΩLim : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1
    IsStandardHACKernel truncatedKernel ∧
      IsUniformSubsetARModel (fun _ : Unit ↦ P) rankZeroTheta truncatedKernel (fun _ ↦ 1)
        χ fixedPolyMoment fixedPolyMomentJac (fun _ ↦ β₀) (fun _ ↦ γ₀) ∧
      IsSubseqLimitPoint P rankZeroTheta truncatedKernel (fun _ ↦ 1) g_d
        gJac_d β₀ γ₀ subseq 0 0 ΩLim 0 0 (fun _ ↦ 1) 1 ∧
      spectrum ℝ ((0 : Matrix (Fin 2) (Fin 1) ℝ)ᵀ * (ΩLim 0 0)⁻¹ * (0 : Matrix (Fin 2) (Fin 1) ℝ)) ⊆
        {0} ∪ Set.Ici (2 * (1 : ℝ)) ∧
      ¬ IsLittleOInProb (fun m ↦ P (subseq m))
          (fun m ω ↦ colSpaceProj (orthJacMatrix truncatedKernel (fun _ ↦ 1) g_d
            gJac_d β₀ γ₀ (subseq m) ω) -
            orthJacMatrix truncatedKernel (fun _ ↦ 1) g_d gJac_d
              β₀ γ₀ (subseq m) ω *
              (tsvdGram ((empiricalMomentJac gJac_d β₀ (subseq m)
                (γ₀ (subseq m)) ω)ᵀ *
                (hacLongRunVar truncatedKernel (fun _ ↦ 1) g_d (subseq m)
                  (β₀ (subseq m)) (γ₀ (subseq m)) ω)⁻¹ *
                empiricalMomentJac gJac_d β₀ (subseq m) (γ₀ (subseq m)) ω)
                (1 : ℝ)).hermitianPseudoInverse *
              (orthJacMatrix truncatedKernel (fun _ ↦ 1) g_d gJac_d
                β₀ γ₀ (subseq m) ω)ᵀ) 1 := by
  intro P χ g_d gJac_d β₀ γ₀ subseq ΩLim
  have hsub_mono : StrictMono subseq := fun a b h ↦ by dsimp [subseq]; omega
  have hspec : spectrum ℝ ((0 : Matrix (Fin 2) (Fin 1) ℝ)ᵀ * (ΩLim 0 0)⁻¹ *
      (0 : Matrix (Fin 2) (Fin 1) ℝ)) ⊆ {0} ∪ Set.Ici (2 * (1 : ℝ)) := by
    intro x hx; simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.transpose_zero] at hx
    left; exact (spectrum.zero_eq (𝕜 := ℝ) (A := Matrix (Fin 1) (Fin 1) ℝ) ▸ hx)
  have hlim0 := fixedPoly_isSubseqLimitPoint (fun _ ↦ 0) (fun _ ↦ by norm_num) 0 subseq
    hsub_mono tendsto_const_nhds
  have hmean0 : meanJacMatrix 0 = 0 := by
    ext i j; rw [Subsingleton.elim j 0]; fin_cases i <;> simp [meanJacMatrix_def]
  rw [hmean0] at hlim0
  refine ⟨truncatedKernel_isStandardHACKernel, fixedPoly_isUniformSubsetARModel (by norm_num),
    hlim0, hspec, fun ho ↦ ?_⟩
  have hgood_ev : ∀ᶠ m : ℕ in atTop,
      rzBoxProb / 2 ≤ (gaussSeqMeasure 0).real (rzGoodEvent (subseq m)) :=
    hsub_mono.tendsto_atTop.eventually rzGoodEvent_prob_ge
  have hbox_le : ∀ᶠ m : ℕ in atTop,
      rzBoxProb / 2 ≤
        (P (subseq m)).real {ω | 1 / 2 ≤ ‖colSpaceProj (orthJacMatrix truncatedKernel (fun _ ↦ 1)
          g_d gJac_d β₀ γ₀ (subseq m) ω) -
          orthJacMatrix truncatedKernel (fun _ ↦ 1) g_d gJac_d
            β₀ γ₀ (subseq m) ω *
            (tsvdGram ((empiricalMomentJac gJac_d β₀ (subseq m)
              (γ₀ (subseq m)) ω)ᵀ *
              (hacLongRunVar truncatedKernel (fun _ ↦ 1) g_d (subseq m)
                (β₀ (subseq m)) (γ₀ (subseq m)) ω)⁻¹ *
              empiricalMomentJac gJac_d β₀ (subseq m) (γ₀ (subseq m)) ω)
              (1 : ℝ)).hermitianPseudoInverse *
            (orthJacMatrix truncatedKernel (fun _ ↦ 1) g_d gJac_d
              β₀ γ₀ (subseq m) ω)ᵀ‖} := by
    filter_upwards [Filter.eventually_ge_atTop 10000, hgood_ev] with m hm hprob
    refine hprob.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _))
    have hnorm : ‖colSpaceProj (orthJacMatrix truncatedKernel (fun _ ↦ 1) g_d gJac_d β₀ γ₀
        (subseq m) ω) -
        orthJacMatrix truncatedKernel (fun _ ↦ 1) g_d gJac_d β₀ γ₀ (subseq m) ω *
        (tsvdGram ((empiricalMomentJac gJac_d β₀ (subseq m) (γ₀ (subseq m)) ω)ᵀ *
          (hacLongRunVar truncatedKernel (fun _ ↦ 1) g_d (subseq m)
            (β₀ (subseq m)) (γ₀ (subseq m)) ω)⁻¹ *
          empiricalMomentJac gJac_d β₀ (subseq m) (γ₀ (subseq m)) ω)
          (1 : ℝ)).hermitianPseudoInverse *
        (orthJacMatrix truncatedKernel (fun _ ↦ 1) g_d gJac_d
          β₀ γ₀ (subseq m) ω)ᵀ‖ = 1 :=
      (rzGoodEvent_orthJacMatrix_bounds (by dsimp [subseq]; omega) hω).2.2.2
    change (1 / 2 : ℝ) ≤ _
    rw [hnorm]; norm_num
  exact absurd (le_of_tendsto_of_tendsto tendsto_const_nhds
    ((isLittleOInProb_one_iff _ _).mp ho (1 / 2) (by norm_num)) hbox_le)
    (not_le.mpr (half_pos rzBoxProb_pos))

private lemma two_dim_proj_sq_ge {b₀ b₁ x₀ x₁ : ℝ}
    (hb0 : 11 / 16 ≤ b₀) (hb0' : b₀ ≤ 37 / 16) (hb1 : |b₁| ≤ 9 / 16)
    (hx0 : 13 / 16 ≤ x₀) (hx1 : |x₁| ≤ 7 / 16) :
    (1 / 96 : ℝ) * (b₀ ^ 2 + b₁ ^ 2) ≤ (b₀ * x₀ + b₁ * x₁) ^ 2 ∧
      0 < b₀ ^ 2 + b₁ ^ 2 := by
  have hb1x1 : -(63 / 256 : ℝ) ≤ b₁ * x₁ := by
    have habs : |b₁ * x₁| ≤ (9 / 16) * (7 / 16) := by
      rw [abs_mul]; exact mul_le_mul hb1 hx1 (abs_nonneg _) (by norm_num)
    linarith [(abs_le.mp habs).1]
  have hbx : 5 / 16 ≤ b₀ * x₀ + b₁ * x₁ := by nlinarith
  have hbb_pos : 1 / 4 ≤ b₀ ^ 2 + b₁ ^ 2 := by nlinarith [sq_nonneg b₁]
  have hbb_le : b₀ ^ 2 + b₁ ^ 2 ≤ 6 := by
    have hb0_abs : |b₀| ≤ 37 / 16 := abs_le.mpr ⟨by linarith, hb0'⟩
    nlinarith [sq_abs b₀, sq_abs b₁, abs_nonneg b₀, abs_nonneg b₁]
  exact ⟨by nlinarith, by linarith⟩

private lemma rzGoodEvent_remainder_ge {n : ℕ} (hn : 10000 ≤ n) {ω : GaussSeqSpace}
    (hω : ω ∈ rzGoodEvent n) :
    let g_d : ℕ → ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → GaussSeqSpace → Fin 2 → ℝ :=
      fun _ t β γ ω' ↦ fixedPolyMoment (ω' t) β γ
    let gJac_d : ℕ → ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → GaussSeqSpace → Matrix (Fin 2) (Fin 1) ℝ :=
      fun _ t β γ ω' ↦ fixedPolyMomentJac (ω' t) β γ
    let Ahat := orthJacMatrix truncatedKernel (fun _ ↦ 1) g_d gJac_d (fun _ ↦ 0) (fun _ ↦ 0) n ω
    let γTilde := perturbedGamma truncatedKernel (fun _ ↦ 1) g_d gJac_d
      (fun _ ↦ 0) (fun _ ↦ 0) 1 n ω
    let gTilde := empiricalMoment g_d n 0 γTilde ω
    let omTildeHalfInv :=
      (CFC.sqrt (hacLongRunVar truncatedKernel (fun _ ↦ 1) g_d n 0 γTilde ω))⁻¹
    (1 / 96 : ℝ) ≤ (n : ℝ) *
      (gTilde ⬝ᵥ (omTildeHalfInv *ᵥ (colSpaceProj Ahat *ᵥ (omTildeHalfInv *ᵥ gTilde)))) := by
  intro g_d gJac_d Ahat γTilde gTilde omTildeHalfInv
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hhalf_sq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
  obtain ⟨hom_pd, _, hsqrt_inv⟩ := rzGoodEvent_om0_bounds hn1 hω
  obtain ⟨_, htsvd, hA_scale_diff, _⟩ := rzGoodEvent_orthJacMatrix_bounds hn hω
  have hγT : γTilde = 0 := by
    dsimp only [γTilde]; rw [perturbedGamma_def]
    have htsvd' : tsvdGram
        ((empiricalMomentJac gJac_d (fun _ ↦ 0) n 0 ω)ᵀ *
          (hacLongRunVar truncatedKernel (fun _ ↦ 1) g_d n 0 0 ω)⁻¹ *
          empiricalMomentJac gJac_d (fun _ ↦ 0) n 0 ω) 1 = 0 := htsvd
    rw [htsvd', Matrix.hermitianPseudoInverse_zero, Matrix.zero_mulVec, sub_zero]
  let om0 := hacLongRunVar truncatedKernel (fun _ ↦ 1) g_d n 0 0 ω
  let g0 := empiricalMoment g_d n 0 0 ω
  have hquad : (n : ℝ) *
      (g0 ⬝ᵥ ((CFC.sqrt om0)⁻¹ *ᵥ (colSpaceProj Ahat *ᵥ ((CFC.sqrt om0)⁻¹ *ᵥ g0)))) =
      ((colSpaceProj Ahat) *ᵥ ((n : ℝ) ^ (1 / 2 : ℝ) • ((CFC.sqrt om0)⁻¹ *ᵥ g0))) ⬝ᵥ
        ((colSpaceProj Ahat) *ᵥ ((n : ℝ) ^ (1 / 2 : ℝ) • ((CFC.sqrt om0)⁻¹ *ᵥ g0))) := by
    have hom_pd' : om0.PosDef := hom_pd
    rw [quadForm_posDef_cfc_proj hom_pd' (colSpaceProj_isHermitian Ahat)
      (colSpaceProj_idempotent Ahat)]
    have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, hsq]
  let w0 : Fin 2 → ℝ := fun i ↦ scaledSumU n ω ⟨i.1, by omega⟩
  let x : Fin 2 → ℝ := (n : ℝ) ^ (1 / 2 : ℝ) • ((CFC.sqrt om0)⁻¹ *ᵥ g0)
  have hx_eq : x = (CFC.sqrt om0)⁻¹ *ᵥ w0 := by
    have hg_scale : (n : ℝ) ^ (1 / 2 : ℝ) • g0 = w0 := by
      ext i
      rw [Pi.smul_apply, smul_eq_mul]
      simp only [g0, g_d, empiricalMoment_apply, w0, scaledSumU]
      have hpow : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ)⁻¹ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]; norm_num
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
      · simp only [fixedPolyMoment_zero, Pi.zero_apply, sub_zero, zero_mul, add_zero, zero_pow,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]
        rw [← mul_assoc, hpow]; rfl
      · simp only [fixedPolyMoment_one, Pi.zero_apply, zero_mul, add_zero]
        rw [← mul_assoc, hpow]; rfl
    rw [← hg_scale, Matrix.mulVec_smul]
  have hx_box : scaledSumU n ω 0 ∈ Set.Ioo (1 : ℝ) 2 ∧
      scaledSumU n ω 1 ∈ Set.Ioo (0 : ℝ) (1 / 4) ∧
      scaledSumU n ω 2 ∈ Set.Ioo (1 : ℝ) 2 ∧
      scaledSumU n ω 3 ∈ Set.Ioo (0 : ℝ) (1 / 4) := hω.1
  have hw0_norm : ‖w0‖ ≤ 2 := (pi_norm_le_iff_of_nonneg zero_le_two).mpr fun i ↦ by
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
      rw [Real.norm_eq_abs, abs_le] <;> constructor
    · change -2 ≤ scaledSumU n ω 0; linarith [hx_box.1.1]
    · change scaledSumU n ω 0 ≤ 2; linarith [hx_box.1.2]
    · change -2 ≤ scaledSumU n ω 1; linarith [hx_box.2.1.1]
    · change scaledSumU n ω 1 ≤ 2; linarith [hx_box.2.1.2]
  have hx_diff : ‖x - w0‖ ≤ 3 / 16 := by
    have hrt2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_iff]; norm_num
    rw [hx_eq, show (CFC.sqrt om0)⁻¹ *ᵥ w0 - w0 = ((CFC.sqrt om0)⁻¹ - 1) *ᵥ w0 by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]]
    calc ‖((CFC.sqrt om0)⁻¹ - 1) *ᵥ w0‖
        ≤ Real.sqrt 2 * ‖(CFC.sqrt om0)⁻¹ - 1‖ * ‖w0‖ := norm_mulVec_fin_le _ _
      _ ≤ (3 / 2) * (1 / 16) * 2 :=
          mul_le_mul (mul_le_mul hrt2 hsqrt_inv (norm_nonneg _) (by norm_num))
            hw0_norm (norm_nonneg _) (by norm_num)
      _ = 3 / 16 := by ring
  let b : Fin 2 → ℝ := fun i ↦ ((n : ℝ) ^ (1 / 2 : ℝ) • Ahat) i 0
  let w1 : Fin 2 → ℝ := fun i ↦ scaledSumU n ω ⟨i.1 + 2, by omega⟩
  let W0 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i (_ : Fin 1) ↦ w1 i
  have hb_diff : ∀ i : Fin 2, |b i - w1 i| ≤ 5 / 16 := fun i ↦ by
    have hpi : |b i - w1 i| ≤ ‖(n : ℝ) ^ (1 / 2 : ℝ) • Ahat - W0‖ := by
      simpa [Matrix.sub_apply, Matrix.of_apply, b, W0, w1] using
        abs_entry_col_le_l2_opNorm ((n : ℝ) ^ (1 / 2 : ℝ) • Ahat - W0) i
    exact hpi.trans hA_scale_diff
  have hx_diff_i : ∀ i : Fin 2, |x i - w0 i| ≤ 3 / 16 := fun i ↦
    (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - w0) i :
      |x i - w0 i| ≤ ‖x - w0‖).trans hx_diff
  have hb0_w : |b 0 - scaledSumU n ω 2| ≤ 5 / 16 := hb_diff 0
  have hb1_w : |b 1 - scaledSumU n ω 3| ≤ 5 / 16 := hb_diff 1
  have hx0_w : |x 0 - scaledSumU n ω 0| ≤ 3 / 16 := hx_diff_i 0
  have hx1_w : |x 1 - scaledSumU n ω 1| ≤ 3 / 16 := hx_diff_i 1
  have hb_ge0 : 11 / 16 ≤ b 0 := by linarith [(abs_le.mp hb0_w).1, hx_box.2.2.1.1]
  have hb_le0 : b 0 ≤ 37 / 16 := by linarith [(abs_le.mp hb0_w).2, hx_box.2.2.1.2]
  have hb_abs1 : |b 1| ≤ 9 / 16 := abs_le.mpr
    ⟨by linarith [(abs_le.mp hb1_w).1, hx_box.2.2.2.1],
     by linarith [(abs_le.mp hb1_w).2, hx_box.2.2.2.2]⟩
  have hx_ge0 : 13 / 16 ≤ x 0 := by linarith [(abs_le.mp hx0_w).1, hx_box.1.1]
  have hx_abs1 : |x 1| ≤ 7 / 16 := abs_le.mpr
    ⟨by linarith [(abs_le.mp hx1_w).1, hx_box.2.1.1],
     by linarith [(abs_le.mp hx1_w).2, hx_box.2.1.2]⟩
  obtain ⟨hproj_sq, hbb_arith_pos⟩ := two_dim_proj_sq_ge hb_ge0 hb_le0 hb_abs1 hx_ge0 hx_abs1
  have hbb_eq : b ⬝ᵥ b = b 0 ^ 2 + b 1 ^ 2 := by
    simp [dotProduct, Fin.sum_univ_two, sq]
  have hbx_eq : b ⬝ᵥ x = b 0 * x 0 + b 1 * x 1 := by
    simp [dotProduct, Fin.sum_univ_two]
  have hb_norm_pos : 0 < b ⬝ᵥ b := hbb_eq ▸ hbb_arith_pos
  have hPx_eq : colSpaceProj Ahat *ᵥ x = ((b ⬝ᵥ x) / (b ⬝ᵥ b)) • b := by
    have hA_scale : colSpaceProj Ahat = colSpaceProj ((n : ℝ) ^ (1 / 2 : ℝ) • Ahat) :=
      (colSpaceProj_smul_of_ne_zero (A := Ahat) (Real.rpow_pos_of_pos hn_pos _).ne').symm
    have hgram : ((n : ℝ) ^ (1 / 2 : ℝ) • Ahat)ᵀ * ((n : ℝ) ^ (1 / 2 : ℝ) • Ahat) =
        Matrix.of fun _ _ ↦ b ⬝ᵥ b := by
      ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp [Matrix.mul_apply, dotProduct, Fin.sum_univ_two, b]
    have hgram_pd : (((n : ℝ) ^ (1 / 2 : ℝ) • Ahat)ᵀ *
        ((n : ℝ) ^ (1 / 2 : ℝ) • Ahat)).PosDef := by
      rw [hgram]
      refine Matrix.PosDef.of_dotProduct_mulVec_pos
        (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; ext i j; simp)
        fun y hy ↦ ?_
      have hy0 : y 0 ≠ 0 := fun h0 ↦ hy (funext fun i ↦ by rw [Subsingleton.elim i 0, h0]; rfl)
      have hsq : y ⬝ᵥ ((Matrix.of fun _ _ ↦ b ⬝ᵥ b) *ᵥ y) = (b ⬝ᵥ b) * (y 0) ^ 2 := by
        simp [dotProduct, Matrix.mulVec]; ring
      simpa only [star_trivial, hsq] using mul_pos hb_norm_pos (sq_pos_of_ne_zero hy0)
    rw [hA_scale, colSpaceProj_def, Matrix.hermitianPseudoInverse_of_posDef hgram_pd, hgram]
    have hinv_eq : (Matrix.of fun (_ _ : Fin 1) ↦ b ⬝ᵥ b)⁻¹ =
        Matrix.of fun _ _ ↦ (b ⬝ᵥ b)⁻¹ := by
      apply Matrix.inv_eq_right_inv
      ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      have hne : b 0 * b 0 + b 1 * b 1 ≠ 0 := by
        simpa only [dotProduct, Fin.sum_univ_two] using hb_norm_pos.ne'
      simp [Matrix.mul_apply, mul_inv_cancel₀ hne]
    rw [hinv_eq]
    ext i; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, b]; ring
  have hPx_dot : (colSpaceProj Ahat *ᵥ x) ⬝ᵥ (colSpaceProj Ahat *ᵥ x) =
      (b ⬝ᵥ x) ^ 2 / (b ⬝ᵥ b) := by
    have hbb_ne : b ⬝ᵥ b ≠ 0 := hb_norm_pos.ne'
    set c : ℝ := (b ⬝ᵥ x) / (b ⬝ᵥ b)
    rw [hPx_eq]
    change (c • b) ⬝ᵥ (c • b) = (b ⬝ᵥ x) ^ 2 / (b ⬝ᵥ b)
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    dsimp only [c]
    calc ((b ⬝ᵥ x) / (b ⬝ᵥ b)) * (((b ⬝ᵥ x) / (b ⬝ᵥ b)) * (b ⬝ᵥ b))
        = ((b ⬝ᵥ x) * (b ⬝ᵥ x)) * ((b ⬝ᵥ b) / (b ⬝ᵥ b)) / (b ⬝ᵥ b) := by ring
      _ = (b ⬝ᵥ x) ^ 2 / (b ⬝ᵥ b) := by rw [div_self hbb_ne, mul_one, ← sq]
  have hrem_ge : 1 / 96 ≤ (n : ℝ) *
      (g0 ⬝ᵥ ((CFC.sqrt om0)⁻¹ *ᵥ (colSpaceProj Ahat *ᵥ ((CFC.sqrt om0)⁻¹ *ᵥ g0)))) := by
    rw [hquad, hPx_dot, le_div_iff₀ hb_norm_pos, hbb_eq, hbx_eq]
    exact hproj_sq
  change (1 / 96 : ℝ) ≤ (n : ℝ) * (empiricalMoment g_d n 0 γTilde ω ⬝ᵥ
    ((CFC.sqrt (hacLongRunVar truncatedKernel (fun _ ↦ 1) g_d n 0 γTilde ω))⁻¹ *ᵥ
      (colSpaceProj Ahat *ᵥ
        ((CFC.sqrt (hacLongRunVar truncatedKernel (fun _ ↦ 1) g_d n 0 γTilde ω))⁻¹ *ᵥ
          empiricalMoment g_d n 0 γTilde ω))))
  rw [hγT]
  exact hrem_ge

/-- Disproof of literal Lemma 2(ii) (`lem:LemA1`(ii), `eq:Lemma2_Res1`, L1594) in the
rank-zero (`r = 0 < d_γ = 1`) regime for `fixedPolyMoment` on `GaussSeqSpace` (`m = 0`): under all
standing assumptions and `ε = 1`, the remainder `ϖ_{n_k} = n_k g̃' Ω̃^{-1/2} P_{Â} Ω̃^{-1/2} g̃`
stays bounded below by `1 / 96` on the event `rzGoodEvent (m + 1)` and is not `o_p(1)`. -/
theorem not_remainder_o_p_without_full_rank :
    let P : ℕ → Measure GaussSeqSpace := fun _ ↦ gaussSeqMeasure 0
    let χ : Unit → ℕ → ℕ → GaussSeqSpace → Fin 4 → ℝ := fun _ ↦ doubleArrayEval
    let g_d : ℕ → ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → GaussSeqSpace → Fin 2 → ℝ :=
      fun n t β γ ω ↦ fixedPolyMoment (χ () n t ω) β γ
    let gJac_d : ℕ → ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → GaussSeqSpace → Matrix (Fin 2) (Fin 1) ℝ :=
      fun n t β γ ω ↦ fixedPolyMomentJac (χ () n t ω) β γ
    let β₀ : ℕ → Fin 1 → ℝ := fun _ ↦ 0
    let γ₀ : ℕ → Fin 1 → ℝ := fun _ ↦ 0
    let subseq : ℕ → ℕ := fun m ↦ m + 1
    let ΩLim : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1
    IsStandardHACKernel truncatedKernel ∧
      IsUniformSubsetARModel (fun _ : Unit ↦ P) rankZeroTheta truncatedKernel (fun _ ↦ 1)
        χ fixedPolyMoment fixedPolyMomentJac (fun _ ↦ β₀) (fun _ ↦ γ₀) ∧
      IsSubseqLimitPoint P rankZeroTheta truncatedKernel (fun _ ↦ 1) g_d
        gJac_d β₀ γ₀ subseq 0 0 ΩLim 0 0 (fun _ ↦ 1) 1 ∧
      spectrum ℝ ((0 : Matrix (Fin 2) (Fin 1) ℝ)ᵀ * (ΩLim 0 0)⁻¹ * (0 : Matrix (Fin 2) (Fin 1) ℝ)) ⊆
        {0} ∪ Set.Ici (2 * (1 : ℝ)) ∧
      ¬ IsLittleOInProb (fun m ↦ P (subseq m))
          (fun m ω ↦
            let Ahat := orthJacMatrix truncatedKernel (fun _ ↦ 1) g_d gJac_d β₀ γ₀ (subseq m) ω
            let γTilde := perturbedGamma truncatedKernel (fun _ ↦ 1) g_d gJac_d β₀ γ₀
              (1 : ℝ) (subseq m) ω
            let gTilde := empiricalMoment g_d (subseq m) (β₀ (subseq m)) γTilde ω
            let omTildeHalfInv := (CFC.sqrt (hacLongRunVar truncatedKernel (fun _ ↦ 1)
              g_d (subseq m) (β₀ (subseq m)) γTilde ω))⁻¹
            (subseq m : ℝ) *
              (gTilde ⬝ᵥ
                (omTildeHalfInv *ᵥ (colSpaceProj Ahat *ᵥ (omTildeHalfInv *ᵥ gTilde))))) 1 := by
  intro P χ g_d gJac_d β₀ γ₀ subseq ΩLim
  have hsub_mono : StrictMono subseq := fun a b h ↦ by dsimp [subseq]; omega
  have hspec : spectrum ℝ ((0 : Matrix (Fin 2) (Fin 1) ℝ)ᵀ * (ΩLim 0 0)⁻¹ *
      (0 : Matrix (Fin 2) (Fin 1) ℝ)) ⊆ {0} ∪ Set.Ici (2 * (1 : ℝ)) := by
    intro x hx; simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.transpose_zero] at hx
    left; exact (spectrum.zero_eq (𝕜 := ℝ) (A := Matrix (Fin 1) (Fin 1) ℝ) ▸ hx)
  have hlim0 := fixedPoly_isSubseqLimitPoint (fun _ ↦ 0) (fun _ ↦ by norm_num) 0 subseq
    hsub_mono tendsto_const_nhds
  have hmean0 : meanJacMatrix 0 = 0 := by
    ext i j; rw [Subsingleton.elim j 0]; fin_cases i <;> simp [meanJacMatrix_def]
  rw [hmean0] at hlim0
  refine ⟨truncatedKernel_isStandardHACKernel, fixedPoly_isUniformSubsetARModel (by norm_num),
    hlim0, hspec, fun ho ↦ ?_⟩
  have hgood_ev : ∀ᶠ m : ℕ in atTop,
      rzBoxProb / 2 ≤ (gaussSeqMeasure 0).real (rzGoodEvent (subseq m)) :=
    hsub_mono.tendsto_atTop.eventually rzGoodEvent_prob_ge
  have hbox_le : ∀ᶠ m : ℕ in atTop,
      rzBoxProb / 2 ≤
        (P (subseq m)).real {ω | 1 / 96 ≤ ‖((fun ω' ↦
          let Ahat := orthJacMatrix truncatedKernel (fun _ ↦ 1) g_d gJac_d β₀ γ₀ (subseq m) ω'
          let γTilde := perturbedGamma truncatedKernel (fun _ ↦ 1) g_d gJac_d β₀ γ₀
            (1 : ℝ) (subseq m) ω'
          let gTilde := empiricalMoment g_d (subseq m) (β₀ (subseq m)) γTilde ω'
          let omTildeHalfInv := (CFC.sqrt (hacLongRunVar truncatedKernel (fun _ ↦ 1)
            g_d (subseq m) (β₀ (subseq m)) γTilde ω'))⁻¹
          (subseq m : ℝ) *
            (gTilde ⬝ᵥ (omTildeHalfInv *ᵥ (colSpaceProj Ahat *ᵥ (omTildeHalfInv *ᵥ gTilde)))))
          ω)‖} := by
    filter_upwards [Filter.eventually_ge_atTop 10000, hgood_ev] with m hm hprob
    refine hprob.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _))
    have hge : (1 / 96 : ℝ) ≤ (subseq m : ℝ) *
        (empiricalMoment g_d (subseq m) (β₀ (subseq m))
          (perturbedGamma truncatedKernel (fun _ ↦ 1) g_d gJac_d β₀ γ₀ 1 (subseq m) ω) ω ⬝ᵥ
          ((CFC.sqrt (hacLongRunVar truncatedKernel (fun _ ↦ 1) g_d (subseq m) (β₀ (subseq m))
            (perturbedGamma truncatedKernel (fun _ ↦ 1) g_d gJac_d β₀ γ₀ 1 (subseq m) ω) ω))⁻¹ *ᵥ
            (colSpaceProj (orthJacMatrix truncatedKernel (fun _ ↦ 1) g_d gJac_d β₀ γ₀
              (subseq m) ω) *ᵥ
              ((CFC.sqrt (hacLongRunVar truncatedKernel (fun _ ↦ 1) g_d (subseq m) (β₀ (subseq m))
                (perturbedGamma truncatedKernel (fun _ ↦ 1) g_d gJac_d β₀ γ₀ 1 (subseq m) ω)
                ω))⁻¹ *ᵥ
                empiricalMoment g_d (subseq m) (β₀ (subseq m))
                  (perturbedGamma truncatedKernel (fun _ ↦ 1) g_d gJac_d β₀ γ₀ 1
                    (subseq m) ω) ω)))) :=
      rzGoodEvent_remainder_ge (by dsimp [subseq]; omega) hω
    change (1 / 96 : ℝ) ≤ ‖(subseq m : ℝ) * _‖
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hge])]
    exact hge
  exact absurd (le_of_tendsto_of_tendsto tendsto_const_nhds
    ((isLittleOInProb_one_iff _ _).mp ho (1 / 96) (by norm_num)) hbox_le)
    (not_le.mpr (half_pos rzBoxProb_pos))

private lemma frequently_exists_strictMono_subseq {P : ℕ → Prop} (hf : ∃ᶠ k in atTop, P k) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ m, P (ψ m) := by
  let S : Set ℕ := {k : ℕ | P k}
  have hS_inf : S.Infinite := Set.infinite_of_forall_exists_gt fun a ↦ by
    obtain ⟨b, _, hbP⟩ := Filter.frequently_atTop.mp hf (a + 1)
    exact ⟨b, hbP, by omega⟩
  refine ⟨Nat.nth (· ∈ S), Nat.nth_strictMono hS_inf, fun m ↦ Nat.nth_mem_of_infinite hS_inf m⟩

/-- Disproof of literal Theorem 1 (`thm:AsySz`, L689–697) in the absence of a uniform full
column rank hypothesis on subsequential limit Jacobians: even for a **single fixed** quadratic
polynomial moment function `g₀ = fixedPolyMoment` evaluated on stationary i.i.d. tight Gaussian
double arrays `χ = doubleArrayEval` over `GaussSeqSpace`, where `IsStandardHACKernel`,
`IsUniformSubsetARModel` (including Assumption 1 `IsAsympTightSequence` in `\mathbb{R}^\infty`),
`d_γ < d`, **and** a strongly identified parameter value `χ_id = true` with a `\sqrt{n}`-
consistent CUE minimizer (`hident`) all hold simultaneously, the rank-zero index `false : Bool`
forces `asymptoticSize > α` for every `\alpha \in (0, 1)`. -/
theorem not_asymptoticSize_eq_alpha_with_ident_without_full_rank :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ι : Type) (_ : Nonempty ι)
      (P : ι → ℕ → Measure Ω) (_ : ∀ id_ n, IsProbabilityMeasure (P id_ n))
      (Θ : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ))) (k : ℝ → ℝ) (a : ℕ → ℝ)
      (χ : ι → ℕ → ℕ → Ω → Fin 4 → ℝ)
      (g₀ : (Fin 4 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ)
      (gJac₀ : (Fin 4 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → Matrix (Fin 2) (Fin 1) ℝ)
      (β₀ : ι → ℕ → Fin 1 → ℝ) (γ₀ : ι → ℕ → Fin 1 → ℝ),
      (1 : ℕ) < 2 ∧
      IsStandardHACKernel k ∧
      IsUniformSubsetARModel P Θ k a χ g₀ gJac₀ β₀ γ₀ ∧
      (∃ (χ_id : ι) (γHat : ℕ → Ω → Fin 1 → ℝ),
        (∀ n : ℕ, 1 ≤ n → AEMeasurable
          (subsetARStat Θ k a (fun n t β γ ω ↦ g₀ (χ χ_id n t ω) β γ) n (β₀ χ_id n))
          (P χ_id n)) ∧
        Tendsto (fun n ↦ (P χ_id n).real {ω |
          ¬ ((β₀ χ_id n, γHat n ω) ∈ Θ ∧
            ∀ γ' : Fin 1 → ℝ, (β₀ χ_id n, γ') ∈ Θ →
              cueCriterion k a (fun n t β γ ω ↦ g₀ (χ χ_id n t ω) β γ) n
                (β₀ χ_id n) (γHat n ω) ω ≤
              cueCriterion k a (fun n t β γ ω ↦ g₀ (χ χ_id n t ω) β γ) n
                (β₀ χ_id n) γ' ω)}) atTop (𝓝 0) ∧
        IsBigOInProb (P χ_id) (fun n ω ↦ γHat n ω - γ₀ χ_id n)
          (fun n ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)))) ∧
      ∀ α ∈ Set.Ioo (0 : ℝ) 1,
        asymptoticSize P Θ k a (fun id_ n t β γ ω ↦ g₀ (χ id_ n t ω) β γ) β₀ α ≠ α := by
  let P : Bool → ℕ → Measure GaussSeqSpace := fun b _ ↦ gaussSeqMeasure (if b then 2 else 0)
  let a : ℕ → ℝ := fun _ ↦ 1
  let χ : Bool → ℕ → ℕ → GaussSeqSpace → Fin 4 → ℝ := fun _ ↦ doubleArrayEval
  let β₀ : Bool → ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
  let γ₀ : Bool → ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
  have hreg : IsUniformSubsetARModel P rankZeroTheta truncatedKernel a χ
      fixedPolyMoment fixedPolyMomentJac β₀ γ₀ := by
    refine ⟨fun seq ↦ gaussSeqMeasure_tight (fun n ↦ P (seq n) n) fun n ↦ ?_,
      fun b n t _ _ ↦ (fixedPoly_measurable_and_memLp (if b then 2 else 0) n t).1,
      fun b n t _ _ ↦ (fixedPoly_measurable_and_memLp (if b then 2 else 0) n t).2,
      fun _ n γ' ω _ _ ↦ cueCriterion_nonneg_of_posSemidef
        (hacLongRunVar_fixedPoly_posSemidef n 0 γ' ω),
      fun seq ns hns ↦ ?_⟩
    · cases seq n <;> simp [P]
    · let m_seq : ℕ → ℝ := fun n ↦ if seq n then 2 else 0
      have hbnd : ∀ n, |m_seq n| ≤ 2 := fun n ↦ by
        dsimp only [m_seq]; split_ifs <;> norm_num
      have hinf : (∃ᶠ k in atTop, seq (ns k) = true) ∨ (∃ᶠ k in atTop, seq (ns k) = false) := by
        rw [← Filter.frequently_or_distrib]
        exact (Filter.Eventually.of_forall fun k ↦ by cases seq (ns k) <;> simp).frequently
      rcases hinf with htrue | hfalse
      · obtain ⟨ψ, hψ_mono, hψ_true⟩ := frequently_exists_strictMono_subseq htrue
        have hsub : StrictMono (fun m ↦ ns (ψ m)) := hns.comp hψ_mono
        have hm_tend : Tendsto (fun m ↦ m_seq (ns (ψ m))) atTop (𝓝 2) :=
          tendsto_const_nhds.congr fun m ↦ by simp [m_seq, hψ_true m]
        exact ⟨ψ, 0, 0, fun _ _ ↦ 1, meanJacMatrix 2, 0, fun _ ↦ 1, 1, hψ_mono,
          fixedPoly_isSubseqLimitPoint m_seq hbnd 2 _ hsub hm_tend⟩
      · obtain ⟨ψ, hψ_mono, hψ_false⟩ := frequently_exists_strictMono_subseq hfalse
        have hsub : StrictMono (fun m ↦ ns (ψ m)) := hns.comp hψ_mono
        have hm_tend : Tendsto (fun m ↦ m_seq (ns (ψ m))) atTop (𝓝 0) :=
          tendsto_const_nhds.congr fun m ↦ by simp [m_seq, hψ_false m]
        exact ⟨ψ, 0, 0, fun _ _ ↦ 1, meanJacMatrix 0, 0, fun _ ↦ 1, 1, hψ_mono,
          fixedPoly_isSubseqLimitPoint m_seq hbnd 0 _ hsub hm_tend⟩
  obtain ⟨hStat_aem, hmin_wpa, hγHat_O⟩ := witness_hident_data
  have hident : ∃ (χ_id : Bool) (γHat : ℕ → GaussSeqSpace → Fin 1 → ℝ),
      (∀ n : ℕ, 1 ≤ n → AEMeasurable
        (subsetARStat rankZeroTheta truncatedKernel a
          (fun n t β γ ω ↦ fixedPolyMoment (χ χ_id n t ω) β γ) n (β₀ χ_id n))
        (P χ_id n)) ∧
      Tendsto (fun n ↦ (P χ_id n).real {ω |
        ¬ ((β₀ χ_id n, γHat n ω) ∈ rankZeroTheta ∧
          ∀ γ' : Fin 1 → ℝ, (β₀ χ_id n, γ') ∈ rankZeroTheta →
            cueCriterion truncatedKernel a
              (fun n t β γ ω ↦ fixedPolyMoment (χ χ_id n t ω) β γ) n
              (β₀ χ_id n) (γHat n ω) ω ≤
            cueCriterion truncatedKernel a
              (fun n t β γ ω ↦ fixedPolyMoment (χ χ_id n t ω) β γ) n
              (β₀ χ_id n) γ' ω)}) atTop (𝓝 0) ∧
      IsBigOInProb (P χ_id) (fun n ω ↦ γHat n ω - γ₀ χ_id n)
        (fun n ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) :=
    ⟨true, witnessGammaHat, hStat_aem, hmin_wpa, hγHat_O⟩
  refine ⟨GaussSeqSpace, inferInstance, Bool, ⟨false⟩, P, fun _ _ ↦ inferInstance,
    rankZeroTheta, truncatedKernel, a, χ, fixedPolyMoment, fixedPolyMomentJac, β₀, γ₀,
    one_lt_two, truncatedKernel_isStandardHACKernel, hreg, hident, fun α hα ↦ ne_of_gt ?_⟩
  refine (rankZero_asymptoticSize_gt hα).trans_le ?_
  rw [asymptoticSize_def, asymptoticSize_def]
  let c : ℝ := (TauCeti.Probability.chiSquaredMeasure (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ))).quantile
    (1 - α)
  let u₁ : ℕ → ℝ := fun n ↦ ⨆ _ : Unit, (gaussSeqMeasure 0).real
    {ω | c < subsetARStat rankZeroTheta truncatedKernel (fun _ ↦ 1)
      (fun _ t β γ ω' ↦ fixedPolyMoment (ω' t) β γ) n 0 ω}
  let u₂ : ℕ → ℝ := fun n ↦ ⨆ b : Bool, (P b n).real
    {ω | c < subsetARStat rankZeroTheta truncatedKernel a
      (fun _ t β γ ω' ↦ fixedPolyMoment (χ b n t ω') β γ) n (β₀ b n) ω}
  have hle_u : ∀ n, u₁ n ≤ u₂ n := fun n ↦ by
    dsimp only [u₁, u₂]
    rw [ciSup_unique]
    refine le_ciSup_of_le ⟨1, by rintro _ ⟨b, rfl⟩; exact measureReal_le_one⟩ false ?_
    simp [P, a, χ, doubleArrayEval_def, β₀]
  have hlim_eq : limsup u₁ atTop ≤ limsup u₂ atTop := by
    refine Filter.limsup_le_limsup (Filter.Eventually.of_forall hle_u) ?_ ?_
    · refine IsCoboundedUnder.of_frequently_ge (a := 0)
        ((Filter.Eventually.of_forall (f := atTop) fun n ↦ ?_).frequently)
      dsimp only [u₁]; rw [ciSup_unique]; exact measureReal_nonneg
    · refine ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall (f := atTop) fun n ↦ ?_)⟩
      exact ciSup_le fun _ ↦ measureReal_le_one
  exact hlim_eq

end RankZeroRefutations

end Papers.arxiv_2507_01167
