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

public import Papers.arxiv_2507_01167.FixedPolyModel
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Joint Intended-Domain Non-Vacuity Witness (`exists_uniform_subsetAR_nonvacuity_witness`)

Constructs a strongly identified (`r = 1 = d_γ`, `m = 2`) stationary i.i.d. tight Gaussian
witness on `GaussSeqSpace := ℕ → Fin 4 → ℝ` using the **single fixed** polynomial moment
`fixedPolyMoment` and double array `doubleArrayEval`, with compact parameter space
`rankZeroTheta = [-1, 1] × [-1, 1]` and Bartlett kernel `truncatedKernel`, establishing all
joint hypotheses of `asymptoticSize_eq_alpha_of_full_rank` and `asymptoticSize = α`.

## Source correspondence

* `AR_CUE_Uniform_July_01_2025_Final.tex` (`arXiv:2507.01167v1`):
  * Section 3, `assu:Asy_Tightness`–`assu:CLT` (L429–661), `thm:AsySz` (L689–697).
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Kronecker Matrix.Norms.L2Operator MatrixOrder NNReal

namespace Papers.arxiv_2507_01167

section NonVacuityWitness

private def fixedOmAt (n : ℕ) (t : ℝ) (ω : GaussSeqSpace) : Matrix (Fin 2) (Fin 2) ℝ :=
  hacLongRunVar truncatedKernel (fun _ ↦ 1) (fun _ s β γ ω' ↦ fixedPolyMoment (ω' s) β γ)
    n 0 (fun _ ↦ t) ω

private def fixedCueAt (n : ℕ) (t : ℝ) (ω : GaussSeqSpace) : ℝ :=
  cueCriterion truncatedKernel (fun _ ↦ 1) (fun _ s β γ ω' ↦ fixedPolyMoment (ω' s) β γ)
    n 0 (fun _ ↦ t) ω

private lemma fixedOmAt_posSemidef (n : ℕ) (t : ℝ) (ω : GaussSeqSpace) :
    (fixedOmAt n t ω).PosSemidef :=
  hacLongRunVar_fixedPoly_posSemidef n 0 (fun _ ↦ t) ω

private lemma fixedCueAt_nonneg (n : ℕ) (t : ℝ) (ω : GaussSeqSpace) : 0 ≤ fixedCueAt n t ω :=
  cueCriterion_nonneg_of_posSemidef (fixedOmAt_posSemidef n t ω)

private lemma fixedCueAt_eq_zero_of_det_eq_zero {n : ℕ} {t : ℝ} {ω : GaussSeqSpace}
    (hdet : (fixedOmAt n t ω).det = 0) : fixedCueAt n t ω = 0 := by
  have hinv : (fixedOmAt n t ω)⁻¹ = 0 := by simp [Matrix.inv_def, hdet]
  dsimp [fixedCueAt]
  rw [cueCriterion_def]
  change (n : ℝ) * (_ ⬝ᵥ ((fixedOmAt n t ω)⁻¹ *ᵥ _)) = 0
  rw [hinv, Matrix.zero_mulVec, dotProduct_zero, mul_zero]

private lemma fixedOmAt_continuous (n : ℕ) (ω : GaussSeqSpace) :
    Continuous (fun t : ℝ ↦ fixedOmAt n t ω) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [fixedOmAt, hacLongRunVar_apply]
  refine continuous_const.mul (continuous_finsetSum _ fun s _ ↦
    continuous_finsetSum _ fun s' _ ↦ (continuous_const.mul ?_).mul ?_)
  · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · simp only [fixedPolyMoment_zero, Pi.zero_apply]; fun_prop
    · simp only [fixedPolyMoment_one]; fun_prop
  · rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
    · simp only [fixedPolyMoment_zero, Pi.zero_apply]; fun_prop
    · simp only [fixedPolyMoment_one]; fun_prop

private lemma fixedCueAt_continuousOn (n : ℕ) (ω : GaussSeqSpace)
    (hdet : ∀ t ∈ Set.Icc (-1 : ℝ) 1, (fixedOmAt n t ω).det ≠ 0) :
    ContinuousOn (fun t : ℝ ↦ fixedCueAt n t ω) (Set.Icc (-1 : ℝ) 1) := by
  have hg : Continuous fun t : ℝ ↦
      empiricalMoment (fun _ s β γ ω' ↦ fixedPolyMoment (ω' s) β γ) n 0 (fun _ ↦ t) ω := by
    refine continuous_pi fun i ↦ by
      simp only [empiricalMoment_apply]
      refine continuous_const.mul (continuous_finsetSum _ fun s _ ↦ ?_)
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
      · simp only [fixedPolyMoment_zero, Pi.zero_apply]; fun_prop
      · simp only [fixedPolyMoment_one]; fun_prop
  have hom_inv : ContinuousOn (fun t : ℝ ↦ (fixedOmAt n t ω)⁻¹) (Set.Icc (-1 : ℝ) 1) := by
    have heq : (fun t : ℝ ↦ (fixedOmAt n t ω)⁻¹) =
        fun t ↦ ((fixedOmAt n t ω).det)⁻¹ • (fixedOmAt n t ω).adjugate := funext fun t ↦ by
      ext i j; simp [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [heq]
    exact (((fixedOmAt_continuous n ω).matrix_det.continuousOn).inv₀ hdet).smul
      (fixedOmAt_continuous n ω).matrix_adjugate.continuousOn
  have hmv : ContinuousOn (fun t : ℝ ↦
      (fixedOmAt n t ω)⁻¹ *ᵥ
        empiricalMoment (fun _ s β γ ω' ↦ fixedPolyMoment (ω' s) β γ) n 0 (fun _ ↦ t) ω)
      (Set.Icc (-1 : ℝ) 1) := by
    refine continuousOn_pi.mpr fun i ↦ by
      simp only [Matrix.mulVec, dotProduct]
      refine continuousOn_finsetSum _ fun j _ ↦ ?_
      have hi : ContinuousOn (fun t : ℝ ↦ (fixedOmAt n t ω)⁻¹ i) (Set.Icc (-1 : ℝ) 1) :=
        (continuous_apply i).continuousOn.comp hom_inv (Set.mapsTo_univ _ _)
      have hij : ContinuousOn (fun t : ℝ ↦ (fixedOmAt n t ω)⁻¹ i j) (Set.Icc (-1 : ℝ) 1) :=
        (continuous_apply j).continuousOn.comp hi (Set.mapsTo_univ _ _)
      exact hij.mul ((continuous_apply j).comp hg).continuousOn
  simp only [fixedCueAt, cueCriterion_def, dotProduct]
  refine continuousOn_const.mul (continuousOn_finsetSum _ fun i _ ↦ ?_)
  exact ((continuous_apply i).comp hg).continuousOn.mul
    ((continuous_apply i).continuousOn.comp hmv (Set.mapsTo_univ _ _))

private lemma exists_rat_Icc_near {t₀ δ : ℝ} (ht₀ : t₀ ∈ Set.Icc (-1 : ℝ) 1) (hδ : 0 < δ) :
    ∃ q : ℚ, (-1 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 ∧ dist (q : ℝ) t₀ < δ := by
  have hlt : max (-1 : ℝ) (t₀ - δ) < min (1 : ℝ) (t₀ + δ) := by
    simp only [lt_min_iff, max_lt_iff]
    exact ⟨⟨by norm_num, by linarith [ht₀.2]⟩,
      ⟨by linarith [ht₀.1], by linarith⟩⟩
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
  have hmax := lt_of_le_of_lt (le_max_left _ _) hq1
  have hmin := lt_of_lt_of_le hq2 (min_le_left _ _)
  have hsub := lt_of_le_of_lt (le_max_right _ _) hq1
  have hadd := lt_of_lt_of_le hq2 (min_le_right _ _)
  exact ⟨q, hmax.le, hmin.le, by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩⟩

private lemma subsetARStat_eq_sInf_Icc (n : ℕ) (ω : GaussSeqSpace) :
    subsetARStat rankZeroTheta truncatedKernel (fun _ ↦ 1)
        (fun _ s β γ ω' ↦ fixedPolyMoment (ω' s) β γ) n 0 ω =
      sInf ((fun t : ℝ ↦ fixedCueAt n t ω) '' Set.Icc (-1 : ℝ) 1) := by
  rw [subsetARStat_def]
  congr 1; ext y; constructor
  · rintro ⟨γ, hγ, rfl⟩
    refine ⟨γ 0, hγ.2 0 (Set.mem_univ 0), ?_⟩
    have hfun : (fun _ : Fin 1 ↦ γ 0) = γ := funext fun i ↦ by rw [Subsingleton.elim i 0]
    dsimp [fixedCueAt]; rw [hfun]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨fun _ ↦ t, ⟨fun _ _ ↦ by norm_num, fun _ _ ↦ ht⟩, rfl⟩

private abbrev fixedRatGrid : Type := {q : ℚ // (-1 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1}

private def fixedMinDet (n : ℕ) (ω : GaussSeqSpace) : ℝ≥0∞ :=
  ⨅ q : fixedRatGrid, ENNReal.ofReal ((fixedOmAt n (q.1 : ℝ) ω).det)

private def fixedInfCue (n : ℕ) (ω : GaussSeqSpace) : ℝ≥0∞ :=
  ⨅ q : fixedRatGrid, ENNReal.ofReal (fixedCueAt n (q.1 : ℝ) ω)

private lemma subsetARStat_eq_fixedInfCue (n : ℕ) (ω : GaussSeqSpace) :
    subsetARStat rankZeroTheta truncatedKernel (fun _ ↦ 1)
        (fun _ s β γ ω' ↦ fixedPolyMoment (ω' s) β γ) n 0 ω =
      if fixedMinDet n ω = 0 then 0 else (fixedInfCue n ω).toReal := by
  rw [subsetARStat_eq_sInf_Icc]
  have hIcc_ne : (Set.Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num, by norm_num⟩
  by_cases hD0 : fixedMinDet n ω = 0
  · simp only [hD0, ↓reduceIte]
    have hdet_cont : ContinuousOn (fun t : ℝ ↦ (fixedOmAt n t ω).det) (Set.Icc (-1 : ℝ) 1) :=
      ((fixedOmAt_continuous n ω).matrix_det).continuousOn
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hdet_cont
    have hdet0 : (fixedOmAt n t₀ ω).det = 0 := by
      have hnn : 0 ≤ (fixedOmAt n t₀ ω).det := (fixedOmAt_posSemidef n t₀ ω).det_nonneg
      by_contra hne
      have hpos : 0 < (fixedOmAt n t₀ ω).det := lt_of_le_of_ne hnn (Ne.symm hne)
      have hle : ENNReal.ofReal ((fixedOmAt n t₀ ω).det) ≤ fixedMinDet n ω := le_iInf fun q ↦
        ENNReal.ofReal_le_ofReal (hmin ⟨q.2.1, q.2.2⟩)
      rw [hD0] at hle
      exact hpos.not_ge (ENNReal.ofReal_eq_zero.mp (le_antisymm hle bot_le))
    have hcue0 : fixedCueAt n t₀ ω = 0 := fixedCueAt_eq_zero_of_det_eq_zero hdet0
    refine le_antisymm ?_ (le_csInf ⟨_, t₀, ht₀, rfl⟩ ?_)
    · exact hcue0 ▸ csInf_le ⟨0, by rintro _ ⟨t, _, rfl⟩; exact fixedCueAt_nonneg n t ω⟩
        ⟨t₀, ht₀, rfl⟩
    · rintro _ ⟨t, _, rfl⟩; exact fixedCueAt_nonneg n t ω
  · simp only [hD0, ↓reduceIte]
    have hdet_ne : ∀ t ∈ Set.Icc (-1 : ℝ) 1, (fixedOmAt n t ω).det ≠ 0 := by
      intro t ht hdet0
      have hle_zero : fixedMinDet n ω = 0 := by
        refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) bot_le
        obtain ⟨ε_r, hε_r_pos, hε_r_le⟩ : ∃ ε_r : ℝ, 0 < ε_r ∧ ENNReal.ofReal ε_r ≤ ε := by
          rcases eq_or_ne ε ⊤ with rfl | htop
          · exact ⟨1, zero_lt_one, le_top⟩
          · exact ⟨min 1 ε.toReal, lt_min zero_lt_one (ENNReal.toReal_pos hε.ne' htop),
              (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans ENNReal.ofReal_toReal_le⟩
        have hcont_at : ContinuousAt (fun s : ℝ ↦ (fixedOmAt n s ω).det) t :=
          (fixedOmAt_continuous n ω).matrix_det.continuousAt
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_at ε_r hε_r_pos
        obtain ⟨q, hq1, hq2, hq_dist⟩ := exists_rat_Icc_near ht hδ_pos
        have hlt : (fixedOmAt n (q : ℝ) ω).det < ε_r := by
          have hd := hδ hq_dist
          rw [hdet0, Real.dist_eq, sub_zero,
            abs_of_nonneg (fixedOmAt_posSemidef n _ ω).det_nonneg] at hd
          exact hd
        exact (iInf_le _ (⟨q, hq1, hq2⟩ : fixedRatGrid)).trans
          ((ENNReal.ofReal_le_ofReal hlt.le).trans (hε_r_le.trans (by simp)))
      exact hD0 hle_zero
    obtain ⟨t₁, ht₁, hmin_q⟩ := isCompact_Icc.exists_isMinOn hIcc_ne
      (fixedCueAt_continuousOn n ω hdet_ne)
    have hsInf_eq : sInf ((fun t : ℝ ↦ fixedCueAt n t ω) '' Set.Icc (-1 : ℝ) 1) =
        fixedCueAt n t₁ ω :=
      le_antisymm (csInf_le ⟨0, by rintro _ ⟨t, _, rfl⟩; exact fixedCueAt_nonneg n t ω⟩
        ⟨t₁, ht₁, rfl⟩) (le_csInf ⟨_, t₁, ht₁, rfl⟩ fun _ ⟨t, ht, h⟩ ↦ h ▸ hmin_q ht)
    have hQ_eq : fixedInfCue n ω = ENNReal.ofReal (fixedCueAt n t₁ ω) := by
      refine le_antisymm ?_ (le_iInf fun q ↦ ENNReal.ofReal_le_ofReal (hmin_q ⟨q.2.1, q.2.2⟩))
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨ε_r, hε_r_pos, hε_r_le⟩ : ∃ ε_r : ℝ, 0 < ε_r ∧ ENNReal.ofReal ε_r ≤ ε := by
        rcases eq_or_ne ε ⊤ with rfl | htop
        · exact ⟨1, zero_lt_one, le_top⟩
        · exact ⟨min 1 ε.toReal, lt_min zero_lt_one (ENNReal.toReal_pos hε.ne' htop),
            (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans ENNReal.ofReal_toReal_le⟩
      have hcont_within : ContinuousWithinAt (fun t : ℝ ↦ fixedCueAt n t ω)
          (Set.Icc (-1 : ℝ) 1) t₁ := (fixedCueAt_continuousOn n ω hdet_ne) t₁ ht₁
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hcont_within ε_r hε_r_pos
      obtain ⟨q, hq1, hq2, hq_dist⟩ := exists_rat_Icc_near ht₁ hδ_pos
      have hlt : fixedCueAt n (q : ℝ) ω < fixedCueAt n t₁ ω + ε_r := by
        have hd := hδ ⟨hq1, hq2⟩ hq_dist
        rw [Real.dist_eq] at hd
        linarith [(abs_lt.mp hd).2]
      calc fixedInfCue n ω ≤ ENNReal.ofReal (fixedCueAt n (q : ℝ) ω) :=
            iInf_le _ (⟨q, hq1, hq2⟩ : fixedRatGrid)
        _ ≤ ENNReal.ofReal (fixedCueAt n t₁ ω + ε_r) := ENNReal.ofReal_le_ofReal hlt.le
        _ ≤ ENNReal.ofReal (fixedCueAt n t₁ ω) + ENNReal.ofReal ε_r := ENNReal.ofReal_add_le
        _ ≤ ENNReal.ofReal (fixedCueAt n t₁ ω) + ε := add_le_add le_rfl hε_r_le
    rw [hsInf_eq, hQ_eq, ENNReal.toReal_ofReal (fixedCueAt_nonneg n t₁ ω)]

/-- Measurability of `subsetARStat` for `fixedPolyMoment` on `GaussSeqSpace` for all `n`. -/
theorem subsetARStat_fixedPoly_measurable (n : ℕ) :
    Measurable (subsetARStat rankZeroTheta truncatedKernel (fun _ ↦ 1)
      (fun _ t β γ (ω' : GaussSeqSpace) ↦ fixedPolyMoment (ω' t) β γ) n 0) := by
  have hcoord : ∀ s (k : Fin 4), Measurable (fun ω : GaussSeqSpace ↦ ω s k) := fun s k ↦
    (measurable_pi_apply k).comp (measurable_pi_apply s)
  have hm_om : ∀ t : ℝ, Measurable (fun ω : GaussSeqSpace ↦ fixedOmAt n t ω) := fun t ↦ by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    simp only [fixedOmAt, hacLongRunVar_apply]
    refine measurable_const.mul (Finset.measurable_sum _ fun s _ ↦
      Finset.measurable_sum _ fun s' _ ↦ (measurable_const.mul ?_).mul ?_)
    · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
      · simp only [fixedPolyMoment_zero, Pi.zero_apply]
        exact (((hcoord s 0).sub measurable_const).add ((hcoord s 2).const_mul _)).add
          measurable_const
      · simp only [fixedPolyMoment_one]
        exact (hcoord s 1).add ((hcoord s 3).const_mul _)
    · rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
      · simp only [fixedPolyMoment_zero, Pi.zero_apply]
        exact (((hcoord s' 0).sub measurable_const).add ((hcoord s' 2).const_mul _)).add
          measurable_const
      · simp only [fixedPolyMoment_one]
        exact (hcoord s' 1).add ((hcoord s' 3).const_mul _)
  have hm_cue : ∀ t : ℝ, Measurable (fun ω : GaussSeqSpace ↦ fixedCueAt n t ω) := fun t ↦ by
    have hm_g : Measurable (fun ω : GaussSeqSpace ↦
        empiricalMoment (fun _ s β γ ω' ↦ fixedPolyMoment (ω' s) β γ) n 0 (fun _ ↦ t) ω) := by
      refine measurable_pi_iff.mpr fun i ↦ by
        simp only [empiricalMoment_apply]
        refine measurable_const.mul (Finset.measurable_sum _ fun s _ ↦ ?_)
        rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
        · simp only [fixedPolyMoment_zero, Pi.zero_apply]
          exact (((hcoord s 0).sub measurable_const).add ((hcoord s 2).const_mul _)).add
            measurable_const
        · simp only [fixedPolyMoment_one]
          exact (hcoord s 1).add ((hcoord s 3).const_mul _)
    have hm_inv : Measurable (fun ω : GaussSeqSpace ↦ (fixedOmAt n t ω)⁻¹) := by
      have heq : (fun ω : GaussSeqSpace ↦ (fixedOmAt n t ω)⁻¹) =
          fun ω ↦ ((fixedOmAt n t ω).det)⁻¹ • (fixedOmAt n t ω).adjugate := funext fun ω ↦ by
        ext i j; simp [Matrix.inv_def, Ring.inverse_eq_inv']
      rw [heq]
      exact (continuous_id.matrix_det.measurable.comp (hm_om t)).inv.smul
        (continuous_id.matrix_adjugate.measurable.comp (hm_om t))
    have hm_mv : Measurable (fun ω : GaussSeqSpace ↦
        (fixedOmAt n t ω)⁻¹ *ᵥ
          empiricalMoment (fun _ s β γ ω' ↦ fixedPolyMoment (ω' s) β γ) n 0 (fun _ ↦ t) ω) := by
      refine measurable_pi_iff.mpr fun i ↦ by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.measurable_sum _ fun j _ ↦ ?_
        exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hm_inv)).mul
          ((measurable_pi_apply j).comp hm_g)
    simp only [fixedCueAt, cueCriterion_def, dotProduct]
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      ((measurable_pi_apply i).comp hm_g).mul ((measurable_pi_apply i).comp hm_mv))
  have hD_meas : Measurable (fixedMinDet n) :=
    Measurable.iInf fun q ↦ (continuous_id.matrix_det.measurable.comp (hm_om q.1)).ennreal_ofReal
  have hQ_meas : Measurable (fixedInfCue n) :=
    Measurable.iInf fun q ↦ (hm_cue q.1).ennreal_ofReal
  have heq : subsetARStat rankZeroTheta truncatedKernel (fun _ ↦ 1)
      (fun _ s β γ ω' ↦ fixedPolyMoment (ω' s) β γ) n 0 =
      fun ω ↦ if fixedMinDet n ω = 0 then 0 else (fixedInfCue n ω).toReal :=
    funext fun ω ↦ subsetARStat_eq_fixedInfCue n ω
  rw [heq]
  exact Measurable.ite (measurableSet_eq_fun hD_meas measurable_const) measurable_const
    hQ_meas.ennreal_toReal

private lemma exists_fixedCueAt_min (n : ℕ) (ω : GaussSeqSpace) :
    ∃ t₀ ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (-1 : ℝ) 1, fixedCueAt n t₀ ω ≤ fixedCueAt n t ω := by
  by_cases hdet : ∀ t ∈ Set.Icc (-1 : ℝ) 1, (fixedOmAt n t ω).det ≠ 0
  · obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, by norm_num, by norm_num⟩
      (fixedCueAt_continuousOn n ω hdet)
    exact ⟨t₀, ht₀, fun t ht ↦ hmin ht⟩
  · push Not at hdet
    obtain ⟨t₀, ht₀, hdet0⟩ := hdet
    exact ⟨t₀, ht₀, fun t _ ↦ (fixedCueAt_eq_zero_of_det_eq_zero hdet0).symm ▸
      fixedCueAt_nonneg n t ω⟩

/-- Exact CUE slice minimizer on `rankZeroTheta` for `fixedPolyMoment`. -/
def witnessGammaHat (n : ℕ) (ω : GaussSeqSpace) : Fin 1 → ℝ :=
  fun _ ↦ (exists_fixedCueAt_min n ω).choose

private lemma witnessGammaHat_minimizes (n : ℕ) (ω : GaussSeqSpace) :
    ((0 : Fin 1 → ℝ), witnessGammaHat n ω) ∈ rankZeroTheta ∧
    ∀ γ' : Fin 1 → ℝ, ((0 : Fin 1 → ℝ), γ') ∈ rankZeroTheta →
      cueCriterion truncatedKernel (fun _ ↦ 1) (fun _ s β γ ω' ↦ fixedPolyMoment (ω' s) β γ)
          n 0 (witnessGammaHat n ω) ω ≤
        cueCriterion truncatedKernel (fun _ ↦ 1) (fun _ s β γ ω' ↦ fixedPolyMoment (ω' s) β γ)
          n 0 γ' ω := by
  have hmem0 : witnessGammaHat n ω 0 ∈ Set.Icc (-1 : ℝ) 1 :=
    (exists_fixedCueAt_min n ω).choose_spec.1
  refine ⟨⟨fun _ _ ↦ by norm_num, fun i _ ↦ by rw [Subsingleton.elim i 0]; exact hmem0⟩,
    fun γ' hγ' ↦ ?_⟩
  have hγ'eq : (fun _ : Fin 1 ↦ γ' 0) = γ' := funext fun i ↦ by rw [Subsingleton.elim i 0]
  have hmin := (exists_fixedCueAt_min n ω).choose_spec.2 (γ' 0) (hγ'.2 0 (Set.mem_univ 0))
  dsimp [fixedCueAt] at hmin
  rwa [hγ'eq] at hmin

private lemma witnessGammaHat_bigO :
    IsBigOInProb (fun _ : ℕ ↦ gaussSeqMeasure 2)
      (fun n ω ↦ witnessGammaHat n ω - 0) (fun n ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hbound : ∀ {n : ℕ}, 1 ≤ n → ∀ {ω : GaussSeqSpace},
      ‖sampleSecondMom 2 n ω - 1‖ ≤ 1 / 4 → ‖zBar 2 n ω‖ ≤ 1 / 4 →
      ‖witnessGammaHat n ω - 0‖ ≤ 15 * ‖zBar 2 n ω‖ := by
    intro n hn ω hM hz
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let g_d : ℕ → ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → GaussSeqSpace → Fin 2 → ℝ :=
      fun _ s β γ ω' ↦ fixedPolyMoment (ω' s) β γ
    let γ := witnessGammaHat n ω
    have hγ_mem : ((0 : Fin 1 → ℝ), γ) ∈ rankZeroTheta := (witnessGammaHat_minimizes n ω).1
    have hγ_le : |γ 0| ≤ 1 := abs_le.mpr (hγ_mem.2 0 (Set.mem_univ 0))
    have hmin_0 : cueCriterion truncatedKernel (fun _ ↦ 1) g_d n 0 γ ω ≤
        cueCriterion truncatedKernel (fun _ ↦ 1) g_d n 0 0 ω :=
      (witnessGammaHat_minimizes n ω).2 0 ⟨fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num⟩
    have hom0_pd := hacLongRunVar_fixedPoly_posDef 2 hn 0 0 hM hz
    have homγ_pd := hacLongRunVar_fixedPoly_posDef 2 hn 0 γ hM hz
    let g0 := empiricalMoment g_d n 0 0 ω
    let om0 := hacLongRunVar truncatedKernel (fun _ ↦ 1) g_d n 0 0 ω
    have hq0_le : g0 ⬝ᵥ (om0⁻¹ *ᵥ g0) ≤ 2 * (g0 ⬝ᵥ g0) := by
      let S := CFC.sqrt om0
      have hS_pd : S.PosDef := posDef_cfc_sqrt hom0_pd
      let u : Fin 2 → ℝ := S⁻¹ *ᵥ g0
      have hSu : S *ᵥ u = g0 := by
        dsimp [u]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hS_pd.det_pos.ne'.isUnit,
          Matrix.one_mulVec]
      have hu_dot : u ⬝ᵥ u = g0 ⬝ᵥ (om0⁻¹ *ᵥ g0) := by
        have hsym : (S⁻¹)ᵀ = S⁻¹ := by
          simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
            hS_pd.inv.isHermitian
        calc u ⬝ᵥ u = ((S⁻¹ *ᵥ g0) ᵥ* S⁻¹) ⬝ᵥ g0 := by
              rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]
          _ = g0 ⬝ᵥ ((S⁻¹)ᵀ *ᵥ (S⁻¹ *ᵥ g0)) := by rw [← Matrix.mulVec_transpose, dotProduct_comm]
          _ = g0 ⬝ᵥ (om0⁻¹ *ᵥ g0) := by
              rw [hsym, Matrix.mulVec_mulVec, inv_cfc_sqrt_mul_self_real hom0_pd]
      have hgg : g0 ⬝ᵥ g0 = u ⬝ᵥ (om0 *ᵥ u) := by
        have hSS : S * S = om0 := CFC.sqrt_mul_sqrt_self om0 hom0_pd.posSemidef.nonneg
        have hST : Sᵀ = S := by
          simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
            hS_pd.isHermitian
        calc g0 ⬝ᵥ g0 = (S *ᵥ u) ⬝ᵥ (S *ᵥ u) := by rw [hSu]
          _ = ((S *ᵥ u) ᵥ* S) ⬝ᵥ u := Matrix.dotProduct_mulVec (S *ᵥ u) S u
          _ = u ⬝ᵥ (Sᵀ *ᵥ (S *ᵥ u)) := by rw [← Matrix.mulVec_transpose, dotProduct_comm]
          _ = u ⬝ᵥ (om0 *ᵥ u) := by rw [hST, Matrix.mulVec_mulVec, hSS]
      have hge := hacLongRunVar_fixedPoly_quadForm_ge 2 hn 0 0 hM hz u
      change 1 / 2 * (u ⬝ᵥ u) ≤ u ⬝ᵥ (om0 *ᵥ u) at hge
      linarith
    have hg0_dot : g0 ⬝ᵥ g0 ≤ 2 * ‖zBar 2 n ω‖ ^ 2 := by
      have hg0_eq : g0 0 = zBar 2 n ω 0 ∧ g0 1 = zBar 2 n ω 1 := by
        constructor <;>
        · dsimp only [g0, g_d]
          rw [empiricalMoment_fixedPoly_eq 2 hn]
          simp [dotProduct, fixedPolyMat_def, fixedPolyOffset_def, Fin.sum_univ_four]
      have hz0 : |zBar 2 n ω 0| ≤ ‖zBar 2 n ω‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (zBar 2 n ω) 0
      have hz1 : |zBar 2 n ω 1| ≤ ‖zBar 2 n ω‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (zBar 2 n ω) 1
      have hs0 : (zBar 2 n ω 0) ^ 2 ≤ ‖zBar 2 n ω‖ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz0 2
      have hs1 : (zBar 2 n ω 1) ^ 2 ≤ ‖zBar 2 n ω‖ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz1 2
      simp only [dotProduct, Fin.sum_univ_two, hg0_eq.1, hg0_eq.2, ← sq]; linarith
    have hQ0_le : cueCriterion truncatedKernel (fun _ ↦ 1) g_d n 0 0 ω ≤
        4 * (n : ℝ) * ‖zBar 2 n ω‖ ^ 2 := by
      rw [cueCriterion_def]
      change (n : ℝ) * (g0 ⬝ᵥ (om0⁻¹ *ᵥ g0)) ≤ _
      nlinarith
    have hom00_le : hacLongRunVar truncatedKernel (fun _ ↦ 1) g_d n 0 γ ω 0 0 ≤ 23 := by
      have hq := hacLongRunVar_fixedPoly_quadForm_le 2 (β := 0) hn hM hγ_le ![1, 0]
      have he0 : ![1, 0] ⬝ᵥ (hacLongRunVar truncatedKernel (fun _ ↦ 1) g_d n 0 γ ω *ᵥ ![1, 0]) =
          hacLongRunVar truncatedKernel (fun _ ↦ 1) g_d n 0 γ ω 0 0 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      have hdot1 : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ ![1, 0] = 1 := by simp [dotProduct, Fin.sum_univ_two]
      have hw0 : (fixedPolyOffset 2 0 γ 0) ^ 2 ≤ 9 := by
        simp only [fixedPolyOffset_zero, Pi.zero_apply, neg_zero, zero_add]
        have h1 : |2 * γ 0 + (γ 0) ^ 2| ≤ 3 := by
          have h2 : (γ 0) ^ 2 ≤ 1 := by
            rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hγ_le 2).trans (by norm_num)
          exact (abs_add_le _ _).trans (by rw [abs_mul, abs_two, abs_sq]; linarith)
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans (by norm_num)
      rw [he0, hdot1, mul_one] at hq
      linarith
    obtain ⟨h00_pos, hquad_ge⟩ := quadForm_fin_two_ge_first_sq_div homγ_pd
      (empiricalMoment g_d n 0 γ ω)
    have hgγ0_sq : (empiricalMoment g_d n 0 γ ω 0) ^ 2 ≤ 100 * ‖zBar 2 n ω‖ ^ 2 := by
      have hcue_ge : (n : ℝ) * ((empiricalMoment g_d n 0 γ ω 0) ^ 2 / 23) ≤
          cueCriterion truncatedKernel (fun _ ↦ 1) g_d n 0 γ ω := by
        rw [cueCriterion_def]
        refine mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_left (sq_nonneg _) h00_pos
          hom00_le).trans hquad_ge) hn_pos.le
      have h1 : (n : ℝ) * ((empiricalMoment g_d n 0 γ ω 0) ^ 2 / 23) ≤
          4 * (n : ℝ) * ‖zBar 2 n ω‖ ^ 2 := hcue_ge.trans (hmin_0.trans hQ0_le)
      have h2 : (empiricalMoment g_d n 0 γ ω 0) ^ 2 / 23 ≤ 4 * ‖zBar 2 n ω‖ ^ 2 :=
        (mul_le_mul_iff_right₀ hn_pos).mp (by linarith)
      nlinarith [sq_nonneg ‖zBar 2 n ω‖]
    have hgγ0_abs : |empiricalMoment g_d n 0 γ ω 0| ≤ 10 * ‖zBar 2 n ω‖ := by
      have hsq : |empiricalMoment g_d n 0 γ ω 0| ^ 2 ≤ (10 * ‖zBar 2 n ω‖) ^ 2 := by
        rw [sq_abs]; linarith
      exact le_of_sq_le_sq hsq (by positivity)
    have hgγ0_eq : empiricalMoment g_d n 0 γ ω 0 =
        zBar 2 n ω 0 + γ 0 * (2 + zBar 2 n ω 2 + γ 0) := by
      dsimp only [g_d]
      rw [empiricalMoment_fixedPoly_eq 2 hn]
      simp [dotProduct, fixedPolyMat_def, fixedPolyOffset_def, Fin.sum_univ_four]
      ring
    have hfac_ge : 3 / 4 ≤ |2 + zBar 2 n ω 2 + γ 0| := by
      have hz2 : |zBar 2 n ω 2| ≤ 1 / 4 :=
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (zBar 2 n ω) 2 :
          |zBar 2 n ω 2| ≤ ‖zBar 2 n ω‖).trans hz
      have hlow : 3 / 4 ≤ 2 + zBar 2 n ω 2 + γ 0 := by
        linarith [(abs_le.mp hz2).1, (abs_le.mp hγ_le).1]
      exact hlow.trans (le_abs_self _)
    have hz0_abs : |zBar 2 n ω 0| ≤ ‖zBar 2 n ω‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (zBar 2 n ω) 0
    have hprod_le : |γ 0| * (3 / 4) ≤ 11 * ‖zBar 2 n ω‖ := by
      calc |γ 0| * (3 / 4) ≤ |γ 0| * |2 + zBar 2 n ω 2 + γ 0| :=
            mul_le_mul_of_nonneg_left hfac_ge (abs_nonneg _)
        _ = |empiricalMoment g_d n 0 γ ω 0 - zBar 2 n ω 0| := by
            rw [hgγ0_eq, add_sub_cancel_left, abs_mul]
        _ ≤ |empiricalMoment g_d n 0 γ ω 0| + |zBar 2 n ω 0| := abs_sub _ _
        _ ≤ 10 * ‖zBar 2 n ω‖ + ‖zBar 2 n ω‖ := add_le_add hgγ0_abs hz0_abs
        _ = 11 * ‖zBar 2 n ω‖ := by ring
    have hγ0_le : |γ 0| ≤ 15 * ‖zBar 2 n ω‖ := by linarith [norm_nonneg (zBar 2 n ω)]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    rw [Subsingleton.elim i 0, Pi.sub_apply, Pi.zero_apply, sub_zero, Real.norm_eq_abs]
    exact hγ0_le
  obtain ⟨C₂, hC₂_pos, hC₂_bound⟩ := sampleSecondMom_chebyshev_bound
  intro η hη
  let M : ℝ := Real.sqrt (2000 / η) + 1
  have hM_pos : 0 < M := by positivity
  have hM_bound : 4 / ((M / 15) ^ 2) ≤ η / 2 := by
    have hM_sq : 2000 / η ≤ M ^ 2 := by
      have h1 : Real.sqrt (2000 / η) ≤ M := by dsimp [M]; linarith
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at h2
    have h1 : 4 / ((M / 15) ^ 2) = 900 / M ^ 2 := by ring
    rw [h1, div_le_div_iff₀ (sq_pos_of_pos hM_pos) two_pos]
    have h2 : 2000 ≤ M ^ 2 * η := (div_le_iff₀ hη).mp hM_sq
    linarith
  have hev_N : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ C₂ / ((n : ℝ) * (1 / 4 : ℝ) ^ 2) ≤ η / 4 ∧
      4 / ((n : ℝ) * (1 / 4 : ℝ) ^ 2) ≤ η / 4 := by
    have ht1 : Tendsto (fun n : ℕ ↦ C₂ / ((n : ℝ) * (1 / 4 : ℝ) ^ 2)) atTop (𝓝 0) := by
      have h := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (16 * C₂)
      rw [mul_zero] at h
      exact h.congr fun n ↦ by dsimp [Function.comp_def]; ring
    have ht2 : Tendsto (fun n : ℕ ↦ 4 / ((n : ℝ) * (1 / 4 : ℝ) ^ 2)) atTop (𝓝 0) := by
      have h := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (64 : ℝ)
      rw [mul_zero] at h
      exact h.congr fun n ↦ by dsimp [Function.comp_def]; ring
    exact (Filter.eventually_ge_atTop 1).and
      ((ht1.eventually (ge_mem_nhds (by positivity : 0 < η / 4))).and
        (ht2.eventually (ge_mem_nhds (by positivity : 0 < η / 4))))
  refine ⟨M, hM_pos, hev_N.mono fun n ⟨hn1, hM2, hZ2⟩ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hr_pos : 0 < (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hn_pos _
  have hsub : {ω : GaussSeqSpace | M * |(n : ℝ) ^ (-(1 / 2 : ℝ))| ≤ ‖witnessGammaHat n ω - 0‖} ⊆
      {ω | 1 / 4 ≤ ‖sampleSecondMom 2 n ω - 1‖} ∪
      ({ω | 1 / 4 ≤ ‖zBar 2 n ω‖} ∪
       {ω | (M / 15) * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖zBar 2 n ω‖}) := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have hle := hbound hn1 hnot.1.le hnot.2.1.le
    rw [abs_of_pos hr_pos] at hω
    change M * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖witnessGammaHat n ω - 0‖ at hω
    have hlt : 15 * ‖zBar 2 n ω‖ < M * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      calc 15 * ‖zBar 2 n ω‖ < 15 * ((M / 15) * (n : ℝ) ^ (-(1 / 2 : ℝ))) :=
            mul_lt_mul_of_pos_left hnot.2.2 (by norm_num)
        _ = M * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
    linarith
  have hZ_tail : (gaussSeqMeasure 2).real
      {ω | (M / 15) * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖zBar 2 n ω‖} ≤ η / 2 := by
    have hb := zBar_chebyshev_bound 2 hn1 (mul_pos (div_pos hM_pos (by norm_num : (0 : ℝ) < 15))
      hr_pos)
    have hsq : ((M / 15) * (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (M / 15) ^ 2 * (n : ℝ)⁻¹ := by
      rw [mul_pow, sq ((n : ℝ) ^ _), rpow_neg_half_sq_rz hn1]
    rw [hsq, show (n : ℝ) * ((M / 15) ^ 2 * (n : ℝ)⁻¹) = (M / 15) ^ 2 by
      field_simp [hn_pos.ne']] at hb
    exact hb.trans hM_bound
  have hm1 := (measureReal_mono hsub (measure_ne_top (gaussSeqMeasure 2) _)).trans
    (measureReal_union_le _ _)
  have hm2 := measureReal_union_le (μ := gaussSeqMeasure 2)
    {ω | 1 / 4 ≤ ‖zBar 2 n ω‖} {ω | (M / 15) * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖zBar 2 n ω‖}
  have h1 := (hC₂_bound 2 hn1 (by norm_num : (0 : ℝ) < 1 / 4)).trans hM2
  have h2 := (zBar_chebyshev_bound 2 hn1 (by norm_num : (0 : ℝ) < 1 / 4)).trans hZ2
  linarith

/-- Standalone strong-identification data (`hident`) for `fixedPolyMoment` at `m = 2`. -/
theorem witness_hident_data :
    let P : Unit → ℕ → Measure GaussSeqSpace := fun _ _ ↦ gaussSeqMeasure 2
    let β₀ : Unit → ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
    let χ : Unit → ℕ → ℕ → GaussSeqSpace → Fin 4 → ℝ := fun _ ↦ doubleArrayEval
    (∀ n : ℕ, 1 ≤ n → AEMeasurable (subsetARStat rankZeroTheta truncatedKernel (fun _ ↦ 1)
      (fun n t β γ ω ↦ fixedPolyMoment (χ () n t ω) β γ) n (β₀ () n)) (P () n)) ∧
    Tendsto (fun n ↦ (P () n).real {ω |
      ¬ ((β₀ () n, witnessGammaHat n ω) ∈ rankZeroTheta ∧
        ∀ γ' : Fin 1 → ℝ, (β₀ () n, γ') ∈ rankZeroTheta →
          cueCriterion truncatedKernel (fun _ ↦ 1)
              (fun n t β γ ω ↦ fixedPolyMoment (χ () n t ω) β γ) n
              (β₀ () n) (witnessGammaHat n ω) ω ≤
            cueCriterion truncatedKernel (fun _ ↦ 1)
              (fun n t β γ ω ↦ fixedPolyMoment (χ () n t ω) β γ) n
              (β₀ () n) γ' ω)}) atTop (𝓝 0) ∧
    IsBigOInProb (P ()) (fun n ω ↦ witnessGammaHat n ω - 0) (fun n ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  intro P β₀ χ
  refine ⟨fun n _ ↦ (subsetARStat_fixedPoly_measurable n).aemeasurable, ?_, witnessGammaHat_bigO⟩
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp only [P, β₀, χ]
  simp only [doubleArrayEval_def]
  have hemp : {ω : GaussSeqSpace |
      ¬ (((0 : Fin 1 → ℝ), witnessGammaHat n ω) ∈ rankZeroTheta ∧
        ∀ γ' : Fin 1 → ℝ, ((0 : Fin 1 → ℝ), γ') ∈ rankZeroTheta →
          cueCriterion truncatedKernel (fun _ ↦ 1)
              (fun _ s β γ ω' ↦ fixedPolyMoment (ω' s) β γ) n 0 (witnessGammaHat n ω) ω ≤
            cueCriterion truncatedKernel (fun _ ↦ 1)
              (fun _ s β γ ω' ↦ fixedPolyMoment (ω' s) β γ) n 0 γ' ω)} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    exact witnessGammaHat_minimizes n ω
  rw [hemp, measureReal_empty]

/-- Joint intended-domain non-vacuity witness for repaired Theorem 1 (`thm:AsySz`, L689–697):
exhibits a non-degenerate `d = 2, d_β = 1, d_γ = 1` stationary i.i.d. tight Gaussian model on
`GaussSeqSpace := ℕ → Fin 4 → ℝ` with double array `doubleArrayEval`, single fixed polynomial moment
`fixedPolyMoment`, compact `rankZeroTheta = [-1, 1] × [-1, 1]`, and Bartlett kernel
`truncatedKernel`, satisfying `IsStandardHACKernel`, `IsUniformSubsetARModel`, full column rank
`Function.Injective gGammaLim.mulVec` (`r = 1 = d_γ`), and `\mathrm{AsySz}_\alpha = \alpha` for
every `\alpha \in (0, 1)`. -/
theorem exists_uniform_subsetAR_nonvacuity_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Unit → ℕ → Measure Ω)
      (_ : ∀ χ n, IsProbabilityMeasure (P χ n))
      (Θ : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ))) (k : ℝ → ℝ) (a : ℕ → ℝ)
      (χ : Unit → ℕ → ℕ → Ω → Fin 4 → ℝ)
      (g₀ : (Fin 4 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ)
      (gJac₀ : (Fin 4 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → Matrix (Fin 2) (Fin 1) ℝ)
      (β₀ : Unit → ℕ → Fin 1 → ℝ) (γ₀ : Unit → ℕ → Fin 1 → ℝ),
      IsStandardHACKernel k ∧
      IsUniformSubsetARModel P Θ k a χ g₀ gJac₀ β₀ γ₀ ∧
      (∀ (seq : ℕ → Unit) (ns : ℕ → ℕ) (φ : ℕ → ℕ) (βLim : Fin 1 → ℝ) (γLim : Fin 1 → ℝ)
        (ΩLim : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
        (gGammaLim : Matrix (Fin 2) (Fin 1) ℝ)
        (ΛVLim : Matrix (Fin 2 × Fin 2) (Fin 1) ℝ)
        (SigmaSeq : ℕ → Matrix (Fin 2 ⊕ (Fin 1 × Fin 2)) (Fin 2 ⊕ (Fin 1 × Fin 2)) ℝ)
        (SigmaLim : Matrix (Fin 2 ⊕ (Fin 1 × Fin 2)) (Fin 2 ⊕ (Fin 1 × Fin 2)) ℝ),
        StrictMono ns → StrictMono φ →
          IsSubseqLimitPoint (fun n ↦ P (seq n) n) Θ k a
            (fun n t β γ ω ↦ g₀ (χ (seq n) n t ω) β γ)
            (fun n t β γ ω ↦ gJac₀ (χ (seq n) n t ω) β γ)
            (fun n ↦ β₀ (seq n) n) (fun n ↦ γ₀ (seq n) n)
            (fun m ↦ ns (φ m)) βLim γLim ΩLim gGammaLim ΛVLim SigmaSeq SigmaLim →
          Function.Injective gGammaLim.mulVec) ∧
      ∀ α ∈ Set.Ioo (0 : ℝ) 1,
        asymptoticSize P Θ k a (fun id_ n t β γ ω ↦ g₀ (χ id_ n t ω) β γ) β₀ α = α := by
  let P : Unit → ℕ → Measure GaussSeqSpace := fun _ _ ↦ gaussSeqMeasure 2
  let a : ℕ → ℝ := fun _ ↦ 1
  let χ : Unit → ℕ → ℕ → GaussSeqSpace → Fin 4 → ℝ := fun _ ↦ doubleArrayEval
  let β₀ : Unit → ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
  let γ₀ : Unit → ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
  have hreg : IsUniformSubsetARModel P rankZeroTheta truncatedKernel a χ
      fixedPolyMoment fixedPolyMomentJac β₀ γ₀ :=
    fixedPoly_isUniformSubsetARModel (m := 2) (by norm_num)
  have hfull : ∀ (seq : ℕ → Unit) (ns : ℕ → ℕ) (φ : ℕ → ℕ) (βLim : Fin 1 → ℝ) (γLim : Fin 1 → ℝ)
      (ΩLim : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
      (gGammaLim : Matrix (Fin 2) (Fin 1) ℝ)
      (ΛVLim : Matrix (Fin 2 × Fin 2) (Fin 1) ℝ)
      (SigmaSeq : ℕ → Matrix (Fin 2 ⊕ (Fin 1 × Fin 2)) (Fin 2 ⊕ (Fin 1 × Fin 2)) ℝ)
      (SigmaLim : Matrix (Fin 2 ⊕ (Fin 1 × Fin 2)) (Fin 2 ⊕ (Fin 1 × Fin 2)) ℝ),
      StrictMono ns → StrictMono φ →
        IsSubseqLimitPoint (fun n ↦ P (seq n) n) rankZeroTheta truncatedKernel a
          (fun n t β γ ω ↦ fixedPolyMoment (χ (seq n) n t ω) β γ)
          (fun n t β γ ω ↦ fixedPolyMomentJac (χ (seq n) n t ω) β γ)
          (fun n ↦ β₀ (seq n) n) (fun n ↦ γ₀ (seq n) n)
          (fun m ↦ ns (φ m)) βLim γLim ΩLim gGammaLim ΛVLim SigmaSeq SigmaLim →
        Function.Injective gGammaLim.mulVec := by
    intro seq ns φ βLim γLim ΩLim gGammaLim ΛVLim SigmaSeq SigmaLim hns hφ ⟨_, _, hJ, _, _⟩
    have hsub := hns.comp hφ
    have hpi_tend : Tendsto (fun m ↦ piGamma (P (seq (ns (φ m))) (ns (φ m)))
        (fun n t β γ ω ↦ fixedPolyMomentJac (χ (seq n) n t ω) β γ)
        (fun n ↦ β₀ (seq n) n) (fun n ↦ γ₀ (seq n) n) (ns (φ m)))
        atTop (𝓝 (meanJacMatrix 2)) :=
      tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop 1).mono fun m hm ↦
        (piGamma_fixedPoly_eq 2 (hm.trans (hsub.id_le m))).symm)
    have hlim_eq : gGammaLim = meanJacMatrix 2 := tendsto_nhds_unique hJ.1 hpi_tend
    rw [hlim_eq]
    intro x y hxy
    ext i; rw [Subsingleton.elim i 0]
    have h0 := congrFun hxy 0
    simp only [meanJacMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero] at h0
    linarith
  obtain ⟨hStat_aem, hmin_wpa, hγHat_O⟩ := witness_hident_data
  refine ⟨GaussSeqSpace, inferInstance, P, fun _ _ ↦ inferInstance, rankZeroTheta,
    truncatedKernel, a, χ, fixedPolyMoment, fixedPolyMomentJac, β₀, γ₀,
    truncatedKernel_isStandardHACKernel, hreg, hfull, fun α hα ↦ ?_⟩
  exact asymptoticSize_eq_alpha_of_full_rank P rankZeroTheta truncatedKernel_isStandardHACKernel
    a χ fixedPolyMoment fixedPolyMomentJac β₀ γ₀ (by norm_num) hα hreg hfull
    ⟨(), witnessGammaHat, hStat_aem, hmin_wpa, hγHat_O⟩

end NonVacuityWitness

end Papers.arxiv_2507_01167
