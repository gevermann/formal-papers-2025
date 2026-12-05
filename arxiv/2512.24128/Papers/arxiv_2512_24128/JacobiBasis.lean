module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Ebner, Daniel Hlubinka, "A
   goodness-of-fit test for the Zeta distribution with unknown parameter", arXiv:2512.24128,
   https://arxiv.org/abs/2512.24128. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiHilbertBasis
public import PaperLib.Analysis.OrthogonalPolynomials.ShiftedJacobi

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Normalized Shifted Jacobi Orthonormal Basis (`arXiv:2512.24128v1`)

Formalizes the normalized shifted Jacobi polynomials `φ_{n, β}` and the orthonormal Hilbert basis
of `L²([0, 1], (1 - t)^β dt)` discussed in Section 4 (`main.tex:938–950`) of Bruno Ebner and
Daniel Hlubinka, *A goodness-of-fit test for the Zeta distribution with unknown parameter*,
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_24128.normShiftedJacobiPoly`,
  `Papers.arxiv_2512_24128.normShiftedJacobiPoly_def`,
  `Papers.arxiv_2512_24128.normShiftedJacobiPoly_eval_eq`: normalized shifted Jacobi polynomials
  `φ_{n, β}(t) = √(2n + β + 1) P_n^{(β, 0)}(2t - 1)` and their explicit Bernstein/Jacobi
  evaluation formula.
* `Papers.arxiv_2512_24128.integral_Icc_normShiftedJacobiPoly_mul`: orthonormality on `[0, 1]`
  against the Beta weight `(1 - t)^β` for `-1 < β`.
* `Papers.arxiv_2512_24128.betaWeightMeasure`,
  `Papers.arxiv_2512_24128.betaWeightMeasure_def`: weighted measure `(1 - t)^β dt` on `[0, 1]`.
* `Papers.arxiv_2512_24128.shiftedJacobiHilbertBasis`,
  `Papers.arxiv_2512_24128.coeFn_shiftedJacobiHilbertBasis`: orthonormal Hilbert basis of
  `L²([0, 1], (1 - t)^β dt)` and its almost-everywhere polynomial representation.

## Source correspondence

* `main.tex`, Section 4 (`main.tex:941–945`).
-/

public section

noncomputable section

open MeasureTheory Polynomial Set
open scoped ENNReal Nat

namespace Papers.arxiv_2512_24128

section NormalizedShiftedJacobi

/-- Normalized shifted Jacobi polynomial
`φ_{n, β}(X) = √(2n + β + 1) * P_n^{(β, 0)}(2X - 1)` on `[0, 1]`. -/
def normShiftedJacobiPoly (n : ℕ) (β : ℝ) : ℝ[X] :=
  Polynomial.C (Real.sqrt (2 * (n : ℝ) + β + 1)) * Polynomial.shiftedJacobiPoly ℝ 1 (β + 1) n

/-- Definitional formula for `normShiftedJacobiPoly`. -/
theorem normShiftedJacobiPoly_def (n : ℕ) (β : ℝ) :
    normShiftedJacobiPoly n β =
      Polynomial.C (Real.sqrt (2 * (n : ℝ) + β + 1)) *
        Polynomial.shiftedJacobiPoly ℝ 1 (β + 1) n := (rfl)

/-- Explicit Bernstein/Jacobi evaluation formula for `normShiftedJacobiPoly n β`. -/
theorem normShiftedJacobiPoly_eval_eq (n : ℕ) (β t : ℝ) :
    (normShiftedJacobiPoly n β).eval t =
      Real.sqrt (2 * (n : ℝ) + β + 1) *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * Ring.choose ((n : ℝ) + β) (n - k) * (n.choose k : ℝ) *
            (1 - t) ^ k * t ^ (n - k) := by
  rw [normShiftedJacobiPoly_def, shiftedJacobiPoly_def, eval_mul, eval_C]
  congr 1
  rw [show (β + 1 - 1 : ℝ) = β by ring, show (1 - 1 : ℝ) = 0 by ring,
    jacobiPoly_comp_two_mul_X_sub_one ℝ β 0 n, eval_finsetSum,
    ← Finset.sum_range_reflect _ (n + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hnk_pos : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  rw [show n + 1 - 1 - k = n - k by omega,
    bernsteinPolynomial, eval_mul, eval_mul, eval_C, eval_mul, eval_natCast, eval_pow, eval_X,
    eval_pow, eval_sub, eval_one, eval_X, Nat.sub_sub_self hkn, zero_add, Ring.choose_natCast,
    Nat.choose_symm hkn, mul_div_cancel_right₀ _ hnk_pos,
    show β + (n : ℝ) = (n : ℝ) + β by ring]
  ring

private lemma shiftedJacobiNormSq_one_add_one {β : ℝ} (hβ : -1 < β) (n : ℕ) :
    shiftedJacobiNormSq 1 (β + 1) n = (2 * (n : ℝ) + β + 1)⁻¹ := by
  have hr : 0 < (n : ℝ) + β + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1 : (n ! : ℝ) * Ring.multichoose ((n : ℝ) + β + 1) n =
      (ascPochhammer ℕ n).smeval ((n : ℝ) + β + 1) := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer ((n : ℝ) + β + 1) n
  rw [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval,
    show (n : ℝ) + β + 1 + n - 1 = 2 * n + β by ring] at h1
  have hpoch : (ascPochhammer ℝ n).eval ((n : ℝ) + β + 1) =
      Real.Gamma (2 * n + β + 1) / Real.Gamma (n + β + 1) := by
    rw [show (2 : ℝ) * n + β + 1 = ((n : ℝ) + β + 1) + n by ring]
    exact (Real.Gamma_add_nat_div_Gamma_eq ((n : ℝ) + β + 1)
      (fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])).symm
  have hch : Ring.choose (2 * (n : ℝ) + β) n =
      Real.Gamma (2 * n + β + 1) / ((n ! : ℝ) * Real.Gamma (n + β + 1)) := by
    rw [hpoch] at h1
    field_simp [(Real.Gamma_pos_of_pos hr).ne'] at h1 ⊢
    linear_combination h1
  have h2pos : 0 < 2 * (n : ℝ) + β + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hgam : Real.Gamma (1 + (β + 1) + 2 * (n : ℝ)) =
      (2 * n + β + 1) * Real.Gamma (2 * n + β + 1) := by
    rw [show 1 + (β + 1) + 2 * (n : ℝ) = (2 * n + β + 1) + 1 by ring]
    exact Real.Gamma_add_one h2pos.ne'
  rw [shiftedJacobiNormSq_def, show (1 : ℝ) + (β + 1) + 2 * n - 2 = 2 * n + β by ring,
    hch, hgam, Real.Gamma_nat_eq_factorial, ← add_assoc]
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [hfac, (Real.Gamma_pos_of_pos hr).ne',
    (Real.Gamma_pos_of_pos h2pos).ne', h2pos.ne']

/-- Orthonormality of `normShiftedJacobiPoly` on `[0, 1]` against `(1 - t) ^ β` for `-1 < β`. -/
theorem integral_Icc_normShiftedJacobiPoly_mul {β : ℝ} (hβ : -1 < β) (m n : ℕ) :
    ∫ t in Set.Icc (0 : ℝ) 1,
      (normShiftedJacobiPoly m β).eval t * (normShiftedJacobiPoly n β).eval t * (1 - t) ^ β =
      if m = n then 1 else 0 := by
  have hm_pos : 0 < 2 * (m : ℝ) + β + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hrew : (fun t : ℝ ↦ (normShiftedJacobiPoly m β).eval t *
        (normShiftedJacobiPoly n β).eval t * (1 - t) ^ β) =
      fun t : ℝ ↦ (Real.sqrt (2 * (m : ℝ) + β + 1) * Real.sqrt (2 * (n : ℝ) + β + 1)) *
        (t ^ ((1 : ℝ) - 1) * (1 - t) ^ ((β + 1) - 1) *
          (shiftedJacobiPoly ℝ 1 (β + 1) m).eval t *
          (shiftedJacobiPoly ℝ 1 (β + 1) n).eval t) := by
    ext t
    simp only [normShiftedJacobiPoly_def, eval_mul, eval_C, sub_self, Real.rpow_zero,
      add_sub_cancel_right, one_mul]
    ring
  rw [hrew, integral_const_mul]
  split_ifs with hmn
  · subst hmn
    have hsq := integral_Icc_shiftedJacobiPoly_sq one_pos (by linarith : 0 < β + 1) m
    simp_rw [mul_assoc] at hsq
    simp_rw [mul_assoc, ← sq]
    rw [hsq, shiftedJacobiNormSq_one_add_one hβ m, ← mul_assoc, Real.mul_self_sqrt hm_pos.le,
      mul_inv_cancel₀ hm_pos.ne']
  · rw [integral_Icc_shiftedJacobiPoly_mul_eq_zero one_pos (by linarith : 0 < β + 1) hmn,
      mul_zero]

/-- Beta weight measure `(1 - t) ^ β dt` restricted to `[0, 1]`. -/
def betaWeightMeasure (β : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity (fun t ↦ ENNReal.ofReal ((1 - t) ^ β))

/-- Definitional formula for `betaWeightMeasure`. -/
theorem betaWeightMeasure_def (β : ℝ) :
    betaWeightMeasure β =
      (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity (fun t ↦ ENNReal.ofReal ((1 - t) ^ β)) :=
  (rfl)

private lemma measurable_one_sub_rpow (β : ℝ) : Measurable (fun t : ℝ ↦ (1 - t) ^ β) :=
  (continuous_const.sub continuous_id).measurable.pow_const β

private lemma isFiniteMeasure_betaWeightMeasure {β : ℝ} (hβ : -1 < β) :
    IsFiniteMeasure (betaWeightMeasure β) := by
  rw [betaWeightMeasure_def]
  have hint := integrableOn_Icc_betaWeight_mul (a := 1) (b := β + 1) one_pos (by linarith)
    (f := fun _ ↦ (1 : ℝ)) continuousOn_const
  have hfun : (fun t : ℝ ↦ t ^ ((1 : ℝ) - 1) * (1 - t) ^ ((β + 1) - 1) * 1) =
      fun t : ℝ ↦ (1 - t) ^ β := by ext t; simp
  rw [hfun] at hint
  exact isFiniteMeasure_withDensity_ofReal hint.hasFiniteIntegral

private lemma ae_mem_Icc_betaWeightMeasure (β : ℝ) :
    ∀ᵐ t ∂(betaWeightMeasure β), t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_iff, show {a : ℝ | ¬ a ∈ Set.Icc (0 : ℝ) 1} = (Set.Icc (0 : ℝ) 1)ᶜ from rfl,
    betaWeightMeasure_def, withDensity_apply _ measurableSet_Icc.compl]
  refine setLIntegral_measure_zero _ _ ?_
  rw [Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self, measure_empty]

private lemma memLp_normShiftedJacobiPoly_withDensity {β : ℝ} (hβ : -1 < β) (n : ℕ) :
    MemLp (fun t : ℝ ↦ algebraMap ℝ ℝ ((normShiftedJacobiPoly n β).eval t / Real.sqrt 1))
      2 ((volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
        (fun t ↦ ENNReal.ofReal ((1 - t) ^ β))) := by
  have _ : IsFiniteMeasure (betaWeightMeasure β) := isFiniteMeasure_betaWeightMeasure hβ
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (normShiftedJacobiPoly n β).continuous.continuousOn
  rw [← betaWeightMeasure_def β]
  refine MemLp.of_bound
    (((normShiftedJacobiPoly n β).continuous.div_const (Real.sqrt 1)).aestronglyMeasurable) C ?_
  filter_upwards [ae_mem_Icc_betaWeightMeasure β] with t ht
  simpa using hC t ht

private lemma memLp_half_add_one_jacobiMeasure {β : ℝ} {g₀ : ℝ → ℝ}
    (hg₀_meas : StronglyMeasurable g₀)
    (hg₀_mem : MemLp g₀ 2
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
        (fun t ↦ ENNReal.ofReal ((1 - t) ^ β)))) :
    MemLp (fun x : ℝ ↦ g₀ ((x + 1) / 2)) 2 (jacobiMeasure β 0) := by
  have hg₀_sq : Integrable (fun t ↦ g₀ t ^ 2)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
        (fun t ↦ ((Real.toNNReal ((1 - t) ^ β) : NNReal) : ENNReal))) :=
    (memLp_two_iff_integrable_sq hg₀_meas.aestronglyMeasurable).mp hg₀_mem
  rw [integrable_withDensity_iff_integrable_smul₀
      (measurable_one_sub_rpow β).real_toNNReal.aemeasurable] at hg₀_sq
  have hint_Icc : IntegrableOn (fun t ↦ (1 - t) ^ β * g₀ t ^ 2) (Set.Icc (0 : ℝ) 1) volume := by
    refine hg₀_sq.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simp [NNReal.smul_def, Real.coe_toNNReal _ (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)]
  have hint_ii : IntervalIntegrable (fun t ↦ (1 - t) ^ β * g₀ t ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (hint_Icc.mono_set Ioc_subset_Icc_self)
  have hint_sub : IntervalIntegrable
      (fun x ↦ (1 - (x / 2 + 1 / 2)) ^ β * g₀ (x / 2 + 1 / 2) ^ 2) volume (-1) 1 := by
    have h2 := (hint_ii.comp_add_right (1 / 2 : ℝ)).comp_mul_left (c := (1 / 2 : ℝ)) (by norm_num)
    rw [show (0 - 1 / 2 : ℝ) / (1 / 2) = -1 by norm_num,
      show (1 - 1 / 2 : ℝ) / (1 / 2) = 1 by norm_num] at h2
    simpa [div_eq_mul_inv, mul_comm] using h2
  have hf_meas : AEStronglyMeasurable (fun x : ℝ ↦ g₀ ((x + 1) / 2))
      (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    (hg₀_meas.measurable.comp ((measurable_id.add_const 1).div_const 2)).aestronglyMeasurable
  refine (memLp_two_jacobiMeasure_iff β 0 hf_meas).mpr ?_
  have hIoc := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
    hint_sub
  refine ((hIoc.mono_set Ioo_subset_Ioc_self).const_mul ((2 : ℝ) ^ β)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hinv : (2 : ℝ)⁻¹ ^ β = (2 : ℝ) ^ (-β) := by
    rw [Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le]
  have h2 : (2 : ℝ) ^ β * (2 : ℝ) ^ (-β) = 1 := by
    rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
  rw [show x / 2 + 1 / 2 = (x + 1) / 2 by ring,
    show 1 - (x + 1) / 2 = 2⁻¹ * (1 - x) by ring,
    Real.mul_rpow (by norm_num) hx1.le, jacobiWeight_def, Real.rpow_zero, mul_one, hinv]
  linear_combination (g₀ ((x + 1) / 2) ^ 2 * (1 - x) ^ β) * h2

private lemma ae_zero_Ioo_of_half_add_one {g₀ : ℝ → ℝ} (hg₀_meas : StronglyMeasurable g₀)
    (hf_Ioo : (fun x : ℝ ↦ g₀ ((x + 1) / 2)) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] 0) :
    g₀ =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
  let S : Set ℝ := Ioo (0 : ℝ) 1 ∩ {t | g₀ t ≠ 0}
  have hS_meas : MeasurableSet S :=
    measurableSet_Ioo.inter (hg₀_meas.measurable (measurableSet_singleton 0).compl)
  have hpre : (fun x : ℝ ↦ (2 : ℝ)⁻¹ * (x + 1)) ⁻¹' S =
      Ioo (-1 : ℝ) 1 ∩ {x | g₀ ((x + 1) / 2) ≠ 0} := by
    ext x
    simp only [S, Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h0, h1⟩, hne⟩
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rwa [show (x + 1) / 2 = (2 : ℝ)⁻¹ * (x + 1) by ring]
    · rintro ⟨⟨h0, h1⟩, hne⟩
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rwa [show (2 : ℝ)⁻¹ * (x + 1) = (x + 1) / 2 by ring]
  have hvol0 : volume ((fun x : ℝ ↦ (2 : ℝ)⁻¹ * (x + 1)) ⁻¹' S) = 0 := by
    rw [hpre]
    have hf_ae0 := (ae_restrict_iff' measurableSet_Ioo).mp hf_Ioo
    rw [ae_iff] at hf_ae0
    convert hf_ae0 using 2; ext x; simp [Set.mem_Ioo, and_assoc]
  have hmap : Measure.map (fun x : ℝ ↦ (2 : ℝ)⁻¹ * (x + 1)) volume = (2 : ℝ≥0∞) • volume := by
    have hcomp : (fun x : ℝ ↦ (2 : ℝ)⁻¹ * (x + 1)) =
        (fun y : ℝ ↦ (2 : ℝ)⁻¹ * y) ∘ (fun x : ℝ ↦ x + 1) := rfl
    rw [hcomp, ← Measure.map_map (measurable_const_mul _) (measurable_add_const 1),
      (measurePreserving_add_right volume 1).map_eq,
      Real.map_volume_mul_left (by norm_num : (2 : ℝ)⁻¹ ≠ 0)]
    norm_num
  have hmul : (2 : ℝ≥0∞) * volume S = 0 := by
    rw [← smul_eq_mul, ← smul_apply, ← hmap,
      Measure.map_apply ((measurable_add_const 1).const_mul (2 : ℝ)⁻¹) hS_meas]
    exact hvol0
  have hS0 : volume S = 0 := (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  have hvol_zero : volume {t : ℝ | ¬ (t ∈ Ioo (0 : ℝ) 1 → g₀ t = 0)} = 0 := by
    convert hS0 using 2; ext t; simp [S, Set.mem_Ioo, and_assoc]
  change ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), g₀ t = 0
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [ae_iff.mpr hvol_zero] with t ht hIoo
  exact ht hIoo

private lemma normShiftedJacobi_orthogonal_span_eq_bot {β : ℝ} (hβ : -1 < β) :
    (Submodule.span ℝ (Set.range (TauCeti.bareNormalizedLp (𝕜 := ℝ)
      (fun n t ↦ (normShiftedJacobiPoly n β).eval t) (fun t ↦ (1 - t) ^ β) (fun _ ↦ 1)
      (memLp_normShiftedJacobiPoly_withDensity hβ))))ᗮ = ⊥ := by
  let μ : Measure ℝ := (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
    (fun t ↦ ENNReal.ofReal ((1 - t) ^ β))
  rw [Submodule.eq_bot_iff]
  intro G hG
  let g₀ : ℝ → ℝ := (Lp.aestronglyMeasurable G).mk G
  have hg₀_meas : StronglyMeasurable g₀ := (Lp.aestronglyMeasurable G).stronglyMeasurable_mk
  have hg₀_ae : (⇑G : ℝ → ℝ) =ᵐ[μ] g₀ := (Lp.aestronglyMeasurable G).ae_eq_mk
  have hf_mem : MemLp (fun x : ℝ ↦ g₀ ((x + 1) / 2)) 2 (jacobiMeasure β 0) :=
    memLp_half_add_one_jacobiMeasure hg₀_meas ((Lp.memLp G).ae_eq hg₀_ae)
  have hzero : ∀ n : ℕ, ∫ x in (-1 : ℝ)..1,
      g₀ ((x + 1) / 2) * (jacobiPoly ℝ β 0 n).eval x * jacobiWeight β 0 x = 0 := by
    intro n
    have hn_pos : 0 < Real.sqrt (2 * (n : ℝ) + β + 1) :=
      Real.sqrt_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have horth := (Submodule.mem_orthogonal _ _).mp hG _ (Submodule.subset_span ⟨n, rfl⟩)
    rw [MeasureTheory.L2.inner_def] at horth
    have hbn : ∫ t, (normShiftedJacobiPoly n β).eval t * g₀ t ∂μ = 0 := by
      rw [← horth]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.coeFn_bareNormalizedLp (𝕜 := ℝ)
        (fun n t ↦ (normShiftedJacobiPoly n β).eval t) (fun t ↦ (1 - t) ^ β) (fun _ ↦ 1)
        (memLp_normShiftedJacobiPoly_withDensity hβ) n, hg₀_ae] with t hbt hg
      rw [hbt, hg, RCLike.inner_apply, RCLike.conj_to_real, Algebra.algebraMap_self,
        RingHom.id_apply, Real.sqrt_one, div_one, mul_comm]
    dsimp only [μ] at hbn
    rw [integral_withDensity_eq_integral_toReal_smul₀
        (measurable_one_sub_rpow β).ennreal_ofReal.aemeasurable
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hbn
    have hIcc0 : ∫ t in Set.Icc (0 : ℝ) 1,
        (1 - t) ^ β * ((normShiftedJacobiPoly n β).eval t * g₀ t) = 0 :=
      calc ∫ t in Set.Icc (0 : ℝ) 1,
          (1 - t) ^ β * ((normShiftedJacobiPoly n β).eval t * g₀ t)
          = ∫ t in Set.Icc (0 : ℝ) 1,
            (ENNReal.ofReal ((1 - t) ^ β)).toReal •
              ((normShiftedJacobiPoly n β).eval t * g₀ t) := by
            refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
            rw [smul_eq_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)]
        _ = 0 := hbn
    have hIcc1 : ∫ t in Set.Icc (0 : ℝ) 1,
        (1 - t) ^ β * (jacobiPoly ℝ β 0 n).eval (2 * t - 1) * g₀ t = 0 := by
      have hcon : (fun t : ℝ ↦ (1 - t) ^ β * ((normShiftedJacobiPoly n β).eval t * g₀ t)) =
          fun t : ℝ ↦ Real.sqrt (2 * (n : ℝ) + β + 1) *
            ((1 - t) ^ β * (jacobiPoly ℝ β 0 n).eval (2 * t - 1) * g₀ t) := by
        ext t
        rw [normShiftedJacobiPoly_def, shiftedJacobiPoly_def,
          show (β + 1 - 1 : ℝ) = β by ring, show (1 - 1 : ℝ) = 0 by ring,
          eval_mul, eval_C, eval_comp, eval_sub, eval_mul, eval_C, eval_X, eval_one]
        ring
      rw [hcon, integral_const_mul] at hIcc0
      exact (mul_eq_zero.mp hIcc0).resolve_left hn_pos.ne'
    have hsub := intervalIntegral.smul_integral_comp_mul_sub (a := (0 : ℝ)) (b := 1)
      (f := fun x ↦ g₀ ((x + 1) / 2) * (jacobiPoly ℝ β 0 n).eval x * jacobiWeight β 0 x) 2 1
    rw [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, smul_eq_mul] at hsub
    rw [← hsub, intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := volume)).symm]
    have hcon2 : ∫ t in Ioo (0 : ℝ) 1, g₀ ((2 * t - 1 + 1) / 2) *
          (jacobiPoly ℝ β 0 n).eval (2 * t - 1) * jacobiWeight β 0 (2 * t - 1) =
        (2 : ℝ) ^ β * ∫ t in Set.Icc (0 : ℝ) 1,
          (1 - t) ^ β * (jacobiPoly ℝ β 0 n).eval (2 * t - 1) * g₀ t := by
      rw [setIntegral_congr_set (Ioo_ae_eq_Icc (μ := volume)).symm, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [jacobiWeight_def, Real.rpow_zero, mul_one,
        show 1 - (2 * t - 1) = 2 * (1 - t) by ring,
        Real.mul_rpow two_pos.le (sub_pos.mpr ht.2).le, show (2 * t - 1 + 1) / 2 = t by ring]
      ring
    rw [hcon2, hIcc1, mul_zero, mul_zero]
  have hf_Ioo : (fun x : ℝ ↦ g₀ ((x + 1) / 2)) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] 0 :=
    (ae_jacobiMeasure_iff_ae_Ioo β 0).mp
      (ae_eq_zero_of_forall_intervalIntegral_jacobiPoly_mul_eq_zero hβ (by norm_num) hf_mem hzero)
  have hIcc_eq : volume.restrict (Ioo (0 : ℝ) 1) = volume.restrict (Set.Icc (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  have hg₀_Icc : g₀ =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] 0 :=
    hIcc_eq ▸ ae_zero_Ioo_of_half_add_one hg₀_meas hf_Ioo
  exact (Lp.eq_zero_iff_ae_eq_zero).mpr
    (hg₀_ae.trans ((withDensity_absolutelyContinuous _ _).ae_eq hg₀_Icc))

private noncomputable def shiftedJacobiHilbertBasisAux {β : ℝ} (hβ : -1 < β) :
    HilbertBasis ℕ ℝ
      (Lp ℝ 2 ((volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
        (fun t ↦ ENNReal.ofReal ((1 - t) ^ β)))) :=
  TauCeti.hilbertBasisOfWeightedMeasure (𝕜 := ℝ)
    (fun n t ↦ (normShiftedJacobiPoly n β).eval t)
    (fun t ↦ (1 - t) ^ β) (fun _ ↦ 1)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)
    (measurable_one_sub_rpow β).aemeasurable
    (fun _ ↦ one_pos)
    (integral_Icc_normShiftedJacobiPoly_mul hβ)
    (memLp_normShiftedJacobiPoly_withDensity hβ)
    (normShiftedJacobi_orthogonal_span_eq_bot hβ)

/-- **Normalized shifted Jacobi Hilbert basis** of `L²([0, 1], (1 - t)^β dt)` for `-1 < β`. -/
noncomputable def shiftedJacobiHilbertBasis (β : ℝ) (hβ : -1 < β) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (betaWeightMeasure β)) :=
  (betaWeightMeasure_def β).symm ▸ shiftedJacobiHilbertBasisAux hβ

private theorem coeFn_shiftedJacobiHilbertBasisAux {β : ℝ} (hβ : -1 < β) {μ : Measure ℝ}
    (hμ : μ = (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
      (fun t ↦ ENNReal.ofReal ((1 - t) ^ β))) (n : ℕ) :
    ⇑((hμ.symm ▸ shiftedJacobiHilbertBasisAux hβ : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) n) =ᵐ[μ]
      fun t ↦ (normShiftedJacobiPoly n β).eval t := by
  subst hμ
  have hcoe : ⇑(shiftedJacobiHilbertBasisAux hβ) =
      TauCeti.bareNormalizedLp (𝕜 := ℝ)
        (fun n t ↦ (normShiftedJacobiPoly n β).eval t)
        (fun t ↦ (1 - t) ^ β) (fun _ ↦ 1)
        (memLp_normShiftedJacobiPoly_withDensity hβ) :=
    TauCeti.coe_hilbertBasisOfWeightedMeasure _ _ _ _ _ _ _ _ _
  rw [hcoe]
  filter_upwards [TauCeti.coeFn_bareNormalizedLp (𝕜 := ℝ)
    (fun n t ↦ (normShiftedJacobiPoly n β).eval t)
    (fun t ↦ (1 - t) ^ β) (fun _ ↦ 1)
    (memLp_normShiftedJacobiPoly_withDensity hβ) n] with t ht
  simpa [Real.sqrt_one, div_one] using ht

/-- **Element-level characterization of `shiftedJacobiHilbertBasis`**: the `n`-th basis vector is
represented `betaWeightMeasure β`-almost everywhere by `t ↦ (normShiftedJacobiPoly n β).eval t`. -/
theorem coeFn_shiftedJacobiHilbertBasis (β : ℝ) (hβ : -1 < β) (n : ℕ) :
    ⇑(shiftedJacobiHilbertBasis β hβ n) =ᵐ[betaWeightMeasure β]
      fun t ↦ (normShiftedJacobiPoly n β).eval t :=
  coeFn_shiftedJacobiHilbertBasisAux hβ (betaWeightMeasure_def β) n

end NormalizedShiftedJacobi

end Papers.arxiv_2512_24128
