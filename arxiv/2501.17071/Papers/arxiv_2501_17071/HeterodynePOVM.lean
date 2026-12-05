module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beatriz Dias, Robert Koenig, "On the
   sampling complexity of coherent superpositions", arXiv:2501.17071,
   https://arxiv.org/abs/2501.17071. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17071.GaussianStates

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Fourier.LpSpace

/-!
# The `N`-Mode Heterodyne POVM and Pure Gaussian Outcome Law

This module constructs the coherent-state heterodyne POVM
`M^{het}(X) = (2π)^{-N} ∫_X |q, p⟩⟨q, p| dq dp` on `BosonicSpace N = L²(ℝ^N)` over
`(PhaseSpace N, volume)` (`main.tex:170-179, 372`), proving resolution of the identity
unconditionally via Plancherel (`TauCeti.Analysis.Fourier.LpSpace.eLpNorm_fourier_two_eq`) and
Tonelli, and proving that measuring any pure Gaussian state `gaussianPureState Γ d` yields the
exact multivariate Gaussian law `ProbabilityTheory.multivariateGaussian d ((Γ.mat + 1) / 2)`.

## Main definitions

* `Papers.arxiv_2501_17071.heterodyneDensity`: rank-one operator density
  `Q^{het}(m) = (2π)^{-N} |m⟩⟨m|`.
* `Papers.arxiv_2501_17071.heterodynePOVM`: the `N`-mode heterodyne `DecomposablePOVM` on
  `BosonicSpace N`.

## Main results

* `Papers.arxiv_2501_17071.heterodyne_resolution_of_identity`:
  `∫ m, (2π)^{-N} ‖⟪coherentState N m, φ⟫_ℂ‖^2 = ‖φ‖^2` for all `φ ∈ L²(ℝ^N)`.
* `Papers.arxiv_2501_17071.heterodynePOVM_outcomeDensity_gaussianPureState`: exact equality of
  `(heterodynePOVM N).outcomeDensity (gaussianPureState Γ d) m` with
  `TauCeti.Probability.multivariateGaussianPDFReal d ((Γ.mat + 1) / 2) m`.
* `Papers.arxiv_2501_17071.heterodynePOVM_outcomeMeasure_gaussianPureState`: exact equality
  `(heterodynePOVM N).toPOVM.outcomeMeasure (gaussianPureState Γ d) =
   ProbabilityTheory.multivariateGaussian d ((Γ.mat + 1) / 2)`.
-/

public section

namespace Papers.arxiv_2501_17071

open MeasureTheory ProbabilityTheory Matrix
open scoped InnerProductSpace ENNReal FourierTransform

private lemma continuous_sum {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] {ι : Type*} (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section HeterodynePOVM

variable (N : ℕ)

/-- Rank-one heterodyne operator density `Q^{het}(q, p) = (2π)^{-N} |q, p⟩⟨q, p|` on `L²(ℝ^N)`. -/
noncomputable def heterodyneDensity (m : PhaseSpace N) :
    BosonicSpace N →L[ℂ] BosonicSpace N :=
  (((2 * Real.pi)⁻¹ ^ N : ℝ) : ℂ) •
    (InnerProductSpace.toDual ℂ (BosonicSpace N) (coherentState N m)).smulRight (coherentState N m)

lemma inner_heterodyneDensity (m : PhaseSpace N) (ψ φ : BosonicSpace N) :
    ⟪ψ, heterodyneDensity N m φ⟫_ℂ =
      (((2 * Real.pi)⁻¹ ^ N : ℝ) : ℂ) *
        (⟪coherentState N m, φ⟫_ℂ * ⟪ψ, coherentState N m⟫_ℂ) := by
  simp only [heterodyneDensity, smul_apply, ContinuousLinearMap.smulRight_apply,
    InnerProductSpace.toDual_apply_apply, inner_smul_right]

lemma re_inner_heterodyneDensity_self (m : PhaseSpace N) (φ : BosonicSpace N) :
    (⟪φ, heterodyneDensity N m φ⟫_ℂ).re =
      (2 * Real.pi)⁻¹ ^ N * ‖⟪coherentState N m, φ⟫_ℂ‖ ^ 2 := by
  rw [inner_heterodyneDensity, ← inner_conj_symm (coherentState N m) φ, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.ofReal_re, RCLike.norm_conj]

lemma heterodyneDensity_isPositive (m : PhaseSpace N) :
    (heterodyneDensity N m).IsPositive := by
  have hnn : 0 ≤ (2 * Real.pi)⁻¹ ^ N :=
    pow_nonneg (inv_nonneg.mpr (mul_pos two_pos Real.pi_pos).le) N
  have hsym_all : ∀ u v : BosonicSpace N,
      ⟪heterodyneDensity N m u, v⟫_ℂ = ⟪u, heterodyneDensity N m v⟫_ℂ := by
    intro u v
    rw [← inner_conj_symm, inner_heterodyneDensity, inner_heterodyneDensity, map_mul, map_mul,
      Complex.conj_ofReal, inner_conj_symm, inner_conj_symm, mul_comm (⟪u, coherentState N m⟫_ℂ)]
  refine ⟨fun u v ↦ hsym_all u v, fun ψ ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply]
  change 0 ≤ (⟪heterodyneDensity N m ψ, ψ⟫_ℂ).re
  rw [hsym_all ψ ψ, re_inner_heterodyneDensity_self]
  exact mul_nonneg hnn (sq_nonneg _)

/-- Continuity of `m ↦ ⟪coherentState N m, φ⟫_ℂ` on `PhaseSpace N`. -/
lemma continuous_inner_coherentState (φ : BosonicSpace N) :
    Continuous (fun m : PhaseSpace N ↦ ⟪coherentState N m, φ⟫_ℂ) := by
  have hcoh_cont : Continuous (coherentState N) := by
    rw [Metric.continuous_iff]
    intro m ε hε
    have hinner_eq : ∀ m' : PhaseSpace N,
        ‖coherentState N m' - coherentState N m‖ ^ 2 =
          2 - 2 * (⟪coherentState N m, coherentState N m'⟫_ℂ).re := by
      intro m'
      have hsq : ‖coherentState N m' - coherentState N m‖ ^ 2 =
          ‖coherentState N m'‖ ^ 2 - 2 * (⟪coherentState N m', coherentState N m⟫_ℂ).re +
            ‖coherentState N m‖ ^ 2 := by
        simpa [RCLike.re_to_complex] using
          @norm_sub_sq ℂ (BosonicSpace N) _ _ _ (coherentState N m') (coherentState N m)
      rw [hsq, norm_coherentState, norm_coherentState, ← inner_conj_symm (coherentState N m),
        Complex.conj_re]
      ring
    have hcont_ov : Continuous fun m' : PhaseSpace N ↦ ⟪coherentState N m,
      coherentState N m'⟫_ℂ := by
      have hformula : (fun m' : PhaseSpace N ↦ ⟪coherentState N m, coherentState N m'⟫_ℂ) =
          fun m' ↦
            Complex.exp (-(1 / 4 : ℂ) * (((‖m' - m‖ ^ 2 : ℝ) : ℂ)) +
              (Complex.I / 2) *
                (((fun i ↦ m.ofLp (Sum.inr i)) ⬝ᵥ
                    (fun i ↦ m.ofLp (Sum.inl i) - m'.ofLp (Sum.inl i)) +
                  (fun i ↦ m'.ofLp (Sum.inr i)) ⬝ᵥ
                    (fun i ↦ m.ofLp (Sum.inl i) - m'.ofLp (Sum.inl i)) : ℝ) : ℂ)) := by
        ext m'
        rw [coherentState_eq_toLp, coherentState_eq_toLp, L2.inner_def]
        have hae : (fun x ↦ ⟪(memLp_gaussianWavefunctionUnphased (.vacuum N) m).toLp
            (gaussianWavefunctionUnphased (.vacuum N) m) x,
            (memLp_gaussianWavefunctionUnphased (.vacuum N) m').toLp
            (gaussianWavefunctionUnphased (.vacuum N) m') x⟫_ℂ) =ᵐ[volume]
            fun x ↦ starRingEnd ℂ (gaussianWavefunctionUnphased (.vacuum N) m x) *
              gaussianWavefunctionUnphased (.vacuum N) m' x := by
          filter_upwards [(memLp_gaussianWavefunctionUnphased (.vacuum N) m).coeFn_toLp,
            (memLp_gaussianWavefunctionUnphased (.vacuum N) m').coeFn_toLp] with x hx1 hx2
          rw [hx1, hx2, RCLike.inner_apply']
        rw [integral_congr_ae hae]
        set q' : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun i ↦ m'.ofLp (Sum.inl i)
        set δq : Fin N → ℝ := fun i ↦ m.ofLp (Sum.inl i) - m'.ofLp (Sum.inl i)
        set δp : Fin N → ℝ := fun i ↦ m.ofLp (Sum.inr i) - m'.ofLp (Sum.inr i)
        rw [← MeasureTheory.integral_add_right_eq_self _ q']
        have hstep :
            (fun y : EuclideanSpace ℝ (Fin N) ↦
              starRingEnd ℂ (gaussianWavefunctionUnphased (.vacuum N) m (y + q')) *
                gaussianWavefunctionUnphased (.vacuum N) m' (y + q')) =
            fun y ↦
              (((1 / Real.pi ^ N) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
                Complex.exp (-(1 / 2 : ℂ) * ((δq ⬝ᵥ δq : ℝ) : ℂ) +
                  Complex.I * ((fun i ↦ m.ofLp (Sum.inr i)) ⬝ᵥ δq : ℝ)) *
                Complex.exp (-(1 : ℂ) * ∑ i : Fin N, (y.ofLp i : ℂ) ^ 2 +
                  ∑ i : Fin N, ((δq i : ℂ) - Complex.I * (δp i : ℂ)) * (y.ofLp i : ℂ)) := by
          ext y
          have hpow : (((1 / Real.pi ^ N) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) *
              (((1 / Real.pi ^ N) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) =
              (((1 / Real.pi ^ N) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, ← Real.rpow_add (div_pos one_pos (pow_pos Real.pi_pos N))]
            norm_num
          rw [gaussianWavefunctionUnphased_vacuum, gaussianWavefunctionUnphased_vacuum, map_mul,
            Complex.conj_ofReal, ← Complex.exp_conj]
          have hreord : ∀ a e1 e2 e3 e4 : ℂ,
              e1 + e2 = e3 + e4 →
              (a * Complex.exp e1) * (a * Complex.exp e2) =
                (a * a * Complex.exp e3) * Complex.exp e4 := by
            intro a e1 e2 e3 e4 he
            calc (a * Complex.exp e1) * (a * Complex.exp e2)
                = a * a * (Complex.exp e1 * Complex.exp e2) := by ring
              _ = a * a * Complex.exp (e1 + e2) := by rw [← Complex.exp_add]
              _ = a * a * Complex.exp (e3 + e4) := by rw [he]
              _ = (a * a * Complex.exp e3) * Complex.exp e4 := by rw [Complex.exp_add]; ring
          rw [← hpow]
          apply hreord
          have hy1 : ∀ i, (y + q').ofLp i - m'.ofLp (Sum.inl i) = y.ofLp i := fun i ↦ by simp [q']
          have hy2 : ∀ i, (y + q').ofLp i - m.ofLp (Sum.inl i) = y.ofLp i - δq i := fun i ↦ by
            simp [q', δq]; ring
          simp_rw [hy1, hy2]
          simp only [map_add, map_sub, map_mul, map_neg, map_div₀, map_one, map_ofNat,
            Complex.conj_I, dotProduct, map_sum, Complex.conj_ofReal, Complex.ofReal_sum,
            Complex.ofReal_mul, Complex.ofReal_sub, δq, δp, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hstep, integral_const_mul]
        have hint_pi :
            ∫ y : EuclideanSpace ℝ (Fin N),
              Complex.exp (-(1 : ℂ) * ∑ i : Fin N, (y.ofLp i : ℂ) ^ 2 +
                ∑ i : Fin N, ((δq i : ℂ) - Complex.I * (δp i : ℂ)) * (y.ofLp i : ℂ)) =
            (Real.pi : ℂ) ^ ((N : ℂ) / 2) *
              Complex.exp ((∑ i : Fin N, ((δq i : ℂ) - Complex.I * (δp i : ℂ)) ^ 2) / 4) := by
          have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin N)).symm
          have heq_int := hmp.integral_comp' (g := fun y : EuclideanSpace ℝ (Fin N) ↦
            Complex.exp (-(1 : ℂ) * ∑ i : Fin N, (y.ofLp i : ℂ) ^ 2 +
              ∑ i : Fin N, ((δq i : ℂ) - Complex.I * (δp i : ℂ)) * (y.ofLp i : ℂ)))
          rw [← heq_int]
          simpa [Fintype.card_fin] using
            GaussianFourier.integral_cexp_neg_mul_sum_add (ι := Fin N) (b := (1 : ℂ))
              (by simp) (fun i ↦ (δq i : ℂ) - Complex.I * (δp i : ℂ))
        rw [hint_pi, mul_assoc, mul_left_comm (Complex.exp _), ← mul_assoc]
        have hpi_cancel : (((1 / Real.pi ^ N) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
            (Real.pi : ℂ) ^ ((N : ℂ) / 2) = 1 := by
          have hpi_c : ((Real.pi : ℝ) : ℂ) ^ ((N : ℂ) / 2) =
              ((Real.pi ^ ((N : ℝ) / 2) : ℝ) : ℂ) := by
            rw [show (N : ℂ) / 2 = (((N : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
              ← Complex.ofReal_cpow Real.pi_pos.le]
          rw [hpi_c, ← Complex.ofReal_mul]
          norm_cast
          rw [one_div, Real.inv_rpow (pow_pos Real.pi_pos N).le, ← Real.rpow_natCast,
            ← Real.rpow_mul Real.pi_pos.le, mul_one_div, inv_mul_cancel₀
              (Real.rpow_pos_of_pos Real.pi_pos _).ne']
        rw [hpi_cancel, one_mul, ← Complex.exp_add]
        congr 1
        have hnorm_sum : ‖m' - m‖ ^ 2 = (δq ⬝ᵥ δq) + (δp ⬝ᵥ δp) := by
          rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
          simp only [Real.norm_eq_abs, sq_abs, dotProduct, δq, δp]
          congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by
            simp [PiLp.sub_apply]; ring
        rw [hnorm_sum]
        simp only [dotProduct, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul,
          Complex.ofReal_sub, δq, δp, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring_nf
        rw [Complex.I_sq]
        ring
      rw [hformula]
      refine Complex.continuous_exp.comp (Continuous.add ?_ ?_)
      · exact continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_id.sub continuous_const).norm.pow 2))
      · refine continuous_const.mul (Complex.continuous_ofReal.comp (Continuous.add ?_ ?_))
        · simp only [dotProduct]
          exact continuous_sum _ fun i _ ↦ continuous_const.mul
            (continuous_const.sub (PiLp.continuous_apply 2 _ (Sum.inl i)))
        · simp only [dotProduct]
          exact continuous_sum _ fun i _ ↦
            (PiLp.continuous_apply 2 _ (Sum.inr i)).mul
              (continuous_const.sub (PiLp.continuous_apply 2 _ (Sum.inl i)))
    have hcont_re : Continuous fun m' : PhaseSpace N ↦
        (⟪coherentState N m, coherentState N m'⟫_ℂ).re :=
      Complex.continuous_re.comp hcont_ov
    have hval_m : (⟪coherentState N m, coherentState N m⟫_ℂ).re = 1 := by
      have h : (⟪coherentState N m, coherentState N m⟫_ℂ).re = ‖coherentState N m‖ ^ 2 := by
        simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (coherentState N m)
      rw [h, norm_coherentState, one_pow]
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_re.continuousAt (ε ^ 2 / 2)
      (by positivity)
    refine ⟨δ, hδ_pos, fun m' hm' ↦ ?_⟩
    have hclose := hδ hm'
    rw [Real.dist_eq, hval_m] at hclose
    have hdist_sq : dist (coherentState N m') (coherentState N m) ^ 2 < ε ^ 2 := by
      rw [dist_eq_norm, hinner_eq m']
      have := (abs_lt.mp hclose).1
      linarith
    nlinarith [dist_nonneg (x := coherentState N m') (y := coherentState N m)]
  exact hcoh_cont.inner continuous_const

/-- **Resolution of the identity for the `N`-mode heterodyne POVM**, proved unconditionally via
Plancherel (`TauCeti.Analysis.Fourier.LpSpace.eLpNorm_fourier_two_eq`) and Tonelli. -/
theorem heterodyne_resolution_of_identity (φ : BosonicSpace N) :
    Integrable (fun m : PhaseSpace N ↦ (2 * Real.pi)⁻¹ ^ N * ‖⟪coherentState N m, φ⟫_ℂ‖ ^ 2)
      volume ∧
    ∫ m : PhaseSpace N, (2 * Real.pi)⁻¹ ^ N * ‖⟪coherentState N m, φ⟫_ℂ‖ ^ 2 = ‖φ‖ ^ 2 := by
  have hmeas_int : Measurable fun m : PhaseSpace N ↦
      (2 * Real.pi)⁻¹ ^ N * ‖⟪coherentState N m, φ⟫_ℂ‖ ^ 2 :=
    ((continuous_const.mul ((continuous_inner_coherentState N φ).norm.pow 2))).measurable
  have hlint : ∫⁻ m : PhaseSpace N,
      ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ N * ‖⟪coherentState N m, φ⟫_ℂ‖ ^ 2) =
      ENNReal.ofReal (‖φ‖ ^ 2) := by
    have hmp := measurePreserving_phaseSpacePairMap N
    rw [← hmp.lintegral_comp (f := fun m ↦
      ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ N * ‖⟪coherentState N m, φ⟫_ℂ‖ ^ 2))
      (ENNReal.measurable_ofReal.comp hmeas_int)]
    rw [lintegral_prod
      (f := fun a : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
        ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ N *
          ‖⟪coherentState N (phaseSpacePairMap N a), φ⟫_ℂ‖ ^ 2))
      (ENNReal.measurable_ofReal.comp (hmeas_int.comp hmp.measurable)).aemeasurable]
    have hinner_p : ∀ q : EuclideanSpace ℝ (Fin N),
        ∫⁻ p : EuclideanSpace ℝ (Fin N),
          ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ N *
            ‖⟪coherentState N (phaseSpacePairMap N (q, p)), φ⟫_ℂ‖ ^ 2) =
        ∫⁻ x : EuclideanSpace ℝ (Fin N),
          ENNReal.ofReal (Real.pi ^ (-(N : ℝ) / 2) * Real.exp (-‖x - q‖ ^ 2) * ‖φ x‖ ^ 2) := by
      intro q
      let g : EuclideanSpace ℝ (Fin N) → ℂ := fun x ↦
        ((Real.pi ^ (-(N : ℝ) / 4) * Real.exp (-(1 / 2 : ℝ) * ‖x - q‖ ^ 2) : ℝ) : ℂ) * φ x
      have hgauss_memLp : MemLp
          (fun x : EuclideanSpace ℝ (Fin N) ↦
            ((Real.pi ^ (-(N : ℝ) / 4) * Real.exp (-(1 / 2 : ℝ) * ‖x - q‖ ^ 2) : ℝ) : ℂ))
          2 volume := by
        have hcont : Continuous fun x : EuclideanSpace ℝ (Fin N) ↦
            ((Real.pi ^ (-(N : ℝ) / 4) * Real.exp (-(1 / 2 : ℝ) * ‖x - q‖ ^ 2) : ℝ) : ℂ) :=
          Complex.continuous_ofReal.comp (continuous_const.mul
            (Real.continuous_exp.comp
              (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))))
        rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
        have hsq : (fun x : EuclideanSpace ℝ (Fin N) ↦
            ‖((Real.pi ^ (-(N : ℝ) / 4) * Real.exp (-(1 / 2 : ℝ) * ‖x - q‖ ^ 2) : ℝ) : ℂ)‖ ^ 2) =
            fun x ↦ Real.pi ^ (-(N : ℝ) / 2) * Real.exp (-(1 : ℝ) * ‖x - q‖ ^ 2) := by
          ext x
          rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _)
            (Real.exp_pos _).le), mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le,
            ← Real.exp_nat_mul]
          congr 1
          · congr 1; ring
          · congr 1; push_cast; ring
        rw [hsq]
        have hint1 : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
            Real.exp (-(1 : ℝ) * ‖x‖ ^ 2)) volume := by
          have hq := (integral_rexp_neg_quad (N := N) Matrix.PosDef.one).1
          refine hq.congr (ae_of_all _ fun x ↦ ?_)
          dsimp only
          congr 1
          rw [EuclideanSpace.norm_sq_eq, Matrix.one_mulVec]
          simp [dotProduct, sq]
        exact (hint1.comp_sub_right q).const_mul _
      have hg_int : Integrable g volume :=
        hgauss_memLp.integrable_mul (Lp.memLp φ)
      have hg_memLp2 : MemLp g 2 volume := by
        have hbound : ∀ x : EuclideanSpace ℝ (Fin N), ‖g x‖ ≤ Real.pi ^ (-(N : ℝ) / 4) * ‖φ x‖ := by
          intro x
          simp only [g, norm_mul, Complex.norm_real, Real.norm_of_nonneg
            (mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _) (Real.exp_pos _).le)]
          have hexp_le : Real.exp (-(1 / 2 : ℝ) * ‖x - q‖ ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x - q‖])
          exact mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right (Real.rpow_nonneg Real.pi_pos.le _) hexp_le) (norm_nonneg _)
        exact ((Lp.memLp φ).norm.const_mul (Real.pi ^ (-(N : ℝ) / 4))).mono'
          hg_int.aestronglyMeasurable (ae_of_all _ hbound)
      have hfourier_eq : ∀ p : EuclideanSpace ℝ (Fin N),
          ‖⟪coherentState N (phaseSpacePairMap N (q, p)), φ⟫_ℂ‖ =
            ‖𝓕 g ((2 * Real.pi)⁻¹ • p)‖ := by
        intro p
        rw [coherentState_eq_toLp, L2.inner_def]
        have hae : (fun x ↦ ⟪(memLp_gaussianWavefunctionUnphased (.vacuum N)
            (phaseSpacePairMap N (q, p))).toLp _ x, φ x⟫_ℂ) =ᵐ[volume]
            fun x ↦ Complex.exp (Complex.I * ((p.ofLp ⬝ᵥ q.ofLp : ℝ) : ℂ)) *
              (Real.fourierChar (-⟪x, (2 * Real.pi)⁻¹ • p⟫_ℝ) • g x) := by
          filter_upwards [(memLp_gaussianWavefunctionUnphased (.vacuum N)
            (phaseSpacePairMap N (q, p))).coeFn_toLp] with x hx
          rw [hx, RCLike.inner_apply', gaussianWavefunctionUnphased_vacuum, phaseSpacePairMap_apply]
          simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, g, Real.fourierChar_apply,
            Circle.smul_def, smul_eq_mul, Sum.elim_inl, Sum.elim_inr]
          have hpref : ((1 / Real.pi ^ N) ^ ((1 : ℝ) / 4) : ℝ) = Real.pi ^ (-(N : ℝ) / 4) := by
            rw [one_div, Real.inv_rpow (pow_pos Real.pi_pos N).le, ← Real.rpow_natCast,
              ← Real.rpow_mul Real.pi_pos.le, ← Real.rpow_neg Real.pi_pos.le]
            congr 1; ring
          rw [hpref]
          have hxq_sq : ((fun i ↦ ((x.ofLp i - q.ofLp i : ℝ) : ℂ)) ⬝ᵥ
              fun i ↦ ((x.ofLp i - q.ofLp i : ℝ) : ℂ)) = ((‖x - q‖ ^ 2 : ℝ) : ℂ) := by
            rw [EuclideanSpace.norm_sq_eq]
            simp only [dotProduct, Real.norm_eq_abs, Complex.ofReal_sum, sq]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Complex.ofReal_mul, PiLp.sub_apply, abs_mul_abs_self]
          have hp_dot : ((fun i ↦ (p.ofLp i : ℂ)) ⬝ᵥ
              fun i ↦ ((x.ofLp i - q.ofLp i : ℝ) : ℂ)) =
              ((⟪x, p⟫_ℝ - p.ofLp ⬝ᵥ q.ofLp : ℝ) : ℂ) := by
            rw [EuclideanSpace.inner_eq_star_dotProduct]
            simp only [star_trivial, dotProduct, Complex.ofReal_sub, Complex.ofReal_sum,
              Complex.ofReal_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
          have hinner_smul : ⟪x, (2 * Real.pi)⁻¹ • p⟫_ℝ = (2 * Real.pi)⁻¹ * ⟪x, p⟫_ℝ := by
            rw [inner_smul_right]
          rw [hxq_sq, hp_dot, hinner_smul]
          simp only [map_add, map_mul, map_neg, map_div₀, map_one, map_ofNat, Complex.conj_I,
            Complex.conj_ofReal, Complex.ofReal_mul]
          rw [show (Real.exp (-(1 / 2 : ℝ) * ‖x - q‖ ^ 2) : ℂ) =
              Complex.exp (-(1 / 2 : ℂ) * ((‖x - q‖ ^ 2 : ℝ) : ℂ)) by
                rw [Complex.ofReal_exp]; push_cast; rfl]
          have hreord : ∀ a b e1 e2 e3 e4 : ℂ, e1 = e2 + e3 + e4 →
              a * Complex.exp e1 * b =
                Complex.exp e2 * (Complex.exp e3 * (a * Complex.exp e4 * b)) := by
            intro a b e1 e2 e3 e4 he
            calc a * Complex.exp e1 * b
                = a * (Complex.exp e2 * Complex.exp e3 * Complex.exp e4) * b := by
                    rw [he, Complex.exp_add, Complex.exp_add]
              _ = Complex.exp e2 * (Complex.exp e3 * (a * Complex.exp e4 * b)) := by ring
          apply hreord
          push_cast
          field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
          ring
        rw [integral_congr_ae hae, integral_const_mul, norm_mul]
        have hunit : ‖Complex.exp (Complex.I * ((p.ofLp ⬝ᵥ q.ofLp : ℝ) : ℂ))‖ = 1 := by
          rw [Complex.norm_exp]; simp
        rw [hunit, one_mul]
        rfl
      simp_rw [hfourier_eq]
      have hscale :
          ∫⁻ p : EuclideanSpace ℝ (Fin N),
            ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ N * ‖𝓕 g ((2 * Real.pi)⁻¹ • p)‖ ^ 2) =
          ∫⁻ ξ : EuclideanSpace ℝ (Fin N), ENNReal.ofReal (‖𝓕 g ξ‖ ^ 2) := by
        have h2pi_pos : 0 < (2 * Real.pi)⁻¹ := inv_pos.mpr (mul_pos two_pos Real.pi_pos)
        have hmap_smul : Measure.map ((2 * Real.pi)⁻¹ • ·)
            (volume : Measure (EuclideanSpace ℝ (Fin N))) =
            ENNReal.ofReal ((2 * Real.pi) ^ N) • (volume : Measure (EuclideanSpace ℝ (Fin N))) := by
          have h := Measure.map_addHaar_smul (μ := (volume : Measure (EuclideanSpace ℝ (Fin N))))
            h2pi_pos.ne'
          rw [finrank_euclideanSpace_fin, inv_pow, inv_inv,
            abs_of_pos (pow_pos (mul_pos two_pos Real.pi_pos) N)] at h
          exact h
        have hmeas_fg : Measurable fun ξ : EuclideanSpace ℝ (Fin N) ↦
            ENNReal.ofReal (‖𝓕 g ξ‖ ^ 2) :=
          ENNReal.measurable_ofReal.comp
            ((hg_int.continuous_fourier).norm.pow 2).measurable
        have h1 : ∫⁻ p : EuclideanSpace ℝ (Fin N),
            ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ N * ‖𝓕 g ((2 * Real.pi)⁻¹ • p)‖ ^ 2) =
            ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ N) *
              ∫⁻ p : EuclideanSpace ℝ (Fin N),
                ENNReal.ofReal (‖𝓕 g ((2 * Real.pi)⁻¹ • p)‖ ^ 2) := by
          simp_rw [ENNReal.ofReal_mul (pow_nonneg h2pi_pos.le N)]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        rw [h1, ← lintegral_map hmeas_fg (measurable_const_smul _), hmap_smul,
          lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
          ← ENNReal.ofReal_mul (pow_nonneg h2pi_pos.le N)]
        have hc : (2 * Real.pi)⁻¹ ^ N * (2 * Real.pi) ^ N = 1 := by
          rw [inv_pow, inv_mul_cancel₀ (pow_pos (mul_pos two_pos Real.pi_pos) N).ne']
        rw [hc, ENNReal.ofReal_one, one_mul]
      rw [hscale]
      have hplanch := hg_int.eLpNorm_fourier_two_eq hg_memLp2
      have hsq_l : ∫⁻ ξ : EuclideanSpace ℝ (Fin N), ENNReal.ofReal (‖𝓕 g ξ‖ ^ 2) =
          (eLpNorm (𝓕 g) 2 volume) ^ (2 : ℝ) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          hg_int.continuous_fourier.aestronglyMeasurable]
        simp only [ENNReal.toReal_ofNat, one_div]
        rw [← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
        refine lintegral_congr fun ξ ↦ ?_
        rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
      have hsq_r : ∫⁻ x : EuclideanSpace ℝ (Fin N), ENNReal.ofReal (‖g x‖ ^ 2) =
          (eLpNorm g 2 volume) ^ (2 : ℝ) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          hg_int.aestronglyMeasurable]
        simp only [ENNReal.toReal_ofNat, one_div]
        rw [← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
        refine lintegral_congr fun x ↦ ?_
        rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
      rw [hsq_l, hplanch, ← hsq_r]
      refine lintegral_congr fun x ↦ ?_
      congr 1
      simp only [g, norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _) (Real.exp_pos _).le), mul_pow]
      have hpi : (Real.pi ^ (-(N : ℝ) / 4)) ^ 2 = Real.pi ^ (-(N : ℝ) / 2) := by
        rw [← Real.rpow_two, ← Real.rpow_mul Real.pi_pos.le]; congr 1; ring
      have hexp : Real.exp (-(1 / 2 : ℝ) * ‖x - q‖ ^ 2) ^ 2 = Real.exp (-‖x - q‖ ^ 2) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [hpi, hexp]
    simp_rw [hinner_p]
    have hmeas_qx : Measurable fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
        ENNReal.ofReal (Real.pi ^ (-(N : ℝ) / 2) * Real.exp (-‖p.2 - p.1‖ ^ 2) * ‖φ p.2‖ ^ 2) := by
      refine ENNReal.measurable_ofReal.comp ?_
      have h1 : Measurable fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
          Real.pi ^ (-(N : ℝ) / 2) * Real.exp (-‖p.2 - p.1‖ ^ 2) :=
        (continuous_const.mul (Real.continuous_exp.comp
          (((continuous_snd.sub continuous_fst).norm.pow 2).neg))).measurable
      have h2 : Measurable fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
          ‖φ p.2‖ ^ 2 :=
        ((Lp.stronglyMeasurable φ).measurable.norm.pow_const 2).comp measurable_snd
      exact h1.mul h2
    rw [lintegral_lintegral_swap hmeas_qx.aemeasurable]
    have hq_one : ∀ x : EuclideanSpace ℝ (Fin N),
        ∫⁻ q : EuclideanSpace ℝ (Fin N),
          ENNReal.ofReal (Real.pi ^ (-(N : ℝ) / 2) * Real.exp (-‖x - q‖ ^ 2) * ‖φ x‖ ^ 2) =
        ENNReal.ofReal (‖φ x‖ ^ 2) := by
      intro x
      have hmul : ∀ q : EuclideanSpace ℝ (Fin N),
          ENNReal.ofReal (Real.pi ^ (-(N : ℝ) / 2) * Real.exp (-‖x - q‖ ^ 2) * ‖φ x‖ ^ 2) =
            ENNReal.ofReal (‖φ x‖ ^ 2) *
              ENNReal.ofReal (Real.pi ^ (-(N : ℝ) / 2) * Real.exp (-‖q - x‖ ^ 2)) := fun q ↦ by
        rw [norm_sub_rev, ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
      simp_rw [hmul]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hint_q : Integrable (fun q : EuclideanSpace ℝ (Fin N) ↦
          Real.pi ^ (-(N : ℝ) / 2) * Real.exp (-‖q - x‖ ^ 2)) volume := by
        have h1 : Integrable (fun q : EuclideanSpace ℝ (Fin N) ↦ Real.exp (-‖q‖ ^ 2))
            volume := by
          refine (integral_rexp_neg_quad (N := N) Matrix.PosDef.one).1.congr
            (ae_of_all _ fun q ↦ ?_)
          dsimp only
          congr 1
          rw [EuclideanSpace.norm_sq_eq, Matrix.one_mulVec]
          simp [dotProduct, sq]
        exact (h1.comp_sub_right x).const_mul (Real.pi ^ (-(N : ℝ) / 2))
      have hval_q : ∫ q : EuclideanSpace ℝ (Fin N),
          Real.pi ^ (-(N : ℝ) / 2) * Real.exp (-‖q - x‖ ^ 2) = 1 := by
        rw [integral_const_mul, MeasureTheory.integral_sub_right_eq_self
          (fun q : EuclideanSpace ℝ (Fin N) ↦ Real.exp (-‖q‖ ^ 2)) x]
        have hgi := GaussianFourier.integral_rexp_neg_mul_sq_norm
          (V := EuclideanSpace ℝ (Fin N)) (b := (1 : ℝ)) one_pos
        simp only [neg_mul, one_mul, div_one, finrank_euclideanSpace_fin] at hgi
        rw [hgi, ← Real.rpow_add Real.pi_pos, show -(N : ℝ) / 2 + (N : ℝ) / 2 = 0 by ring,
          Real.rpow_zero]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_q
        (ae_of_all _ fun _ ↦ mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _) (Real.exp_pos _).le),
        hval_q, ENNReal.ofReal_one, mul_one]
    simp_rw [hq_one]
    have hphi_sq_int : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖φ x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable φ)).mp (Lp.memLp φ)
    have hphi_norm_sq : ∫ x : EuclideanSpace ℝ (Fin N), ‖φ x‖ ^ 2 = ‖φ‖ ^ 2 := by
      have hinner : ⟪φ, φ⟫_ℂ = ((‖φ‖ ^ 2 : ℝ) : ℂ) := by simp
      have hre : ‖φ‖ ^ 2 = (⟪φ, φ⟫_ℂ).re := by rw [hinner, Complex.ofReal_re]
      rw [hre, L2.inner_def]
      have hfn : (fun x ↦ ⟪φ x, φ x⟫_ℂ) = fun x ↦ Complex.ofRealCLM (‖φ x‖ ^ 2) := by
        ext x; simp
      rw [hfn, Complex.ofRealCLM.integral_comp_comm hphi_sq_int, Complex.ofRealCLM_apply,
        Complex.ofReal_re]
    rw [← ofReal_integral_eq_lintegral_ofReal hphi_sq_int
      (ae_of_all _ fun _ ↦ sq_nonneg _), hphi_norm_sq]
  have hnn : ∀ m : PhaseSpace N, 0 ≤ (2 * Real.pi)⁻¹ ^ N * ‖⟪coherentState N m, φ⟫_ℂ‖ ^ 2 :=
    fun m ↦ mul_nonneg (pow_nonneg (inv_nonneg.mpr (mul_pos two_pos Real.pi_pos).le) N)
      (sq_nonneg _)
  have hint : Integrable (fun m : PhaseSpace N ↦
      (2 * Real.pi)⁻¹ ^ N * ‖⟪coherentState N m, φ⟫_ℂ‖ ^ 2) volume := by
    refine ⟨hmeas_int.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn), hlint]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hof : ENNReal.ofReal (∫ m : PhaseSpace N,
      (2 * Real.pi)⁻¹ ^ N * ‖⟪coherentState N m, φ⟫_ℂ‖ ^ 2) = ENNReal.ofReal (‖φ‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn), hlint]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn) (sq_nonneg _)).mp hof

lemma integrable_inner_heterodyneDensity (ψ φ : BosonicSpace N) :
    Integrable (fun m : PhaseSpace N ↦ ⟪ψ, heterodyneDensity N m φ⟫_ℂ) volume := by
  have hcont : Continuous fun m : PhaseSpace N ↦ ⟪ψ, heterodyneDensity N m φ⟫_ℂ := by
    have heq : (fun m : PhaseSpace N ↦ ⟪ψ, heterodyneDensity N m φ⟫_ℂ) =
        fun m ↦ (((2 * Real.pi)⁻¹ ^ N : ℝ) : ℂ) *
          (⟪coherentState N m, φ⟫_ℂ * starRingEnd ℂ ⟪coherentState N m, ψ⟫_ℂ) := by
      ext m; rw [inner_heterodyneDensity, inner_conj_symm]
    rw [heq]
    exact continuous_const.mul ((continuous_inner_coherentState N φ).mul
      (Complex.continuous_conj.comp (continuous_inner_coherentState N ψ)))
  have hdom : Integrable (fun m : PhaseSpace N ↦
      ((2 * Real.pi)⁻¹ ^ N * ‖⟪coherentState N m, ψ⟫_ℂ‖ ^ 2 +
       (2 * Real.pi)⁻¹ ^ N * ‖⟪coherentState N m, φ⟫_ℂ‖ ^ 2) / 2) volume :=
    ((heterodyne_resolution_of_identity N ψ).1.add
      (heterodyne_resolution_of_identity N φ).1).div_const 2
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun m ↦ ?_)
  rw [inner_heterodyneDensity, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr (mul_pos two_pos Real.pi_pos).le) N),
    norm_inner_symm ψ (coherentState N m)]
  have ham : ‖⟪coherentState N m, φ⟫_ℂ‖ * ‖⟪coherentState N m, ψ⟫_ℂ‖ ≤
      (‖⟪coherentState N m, ψ⟫_ℂ‖ ^ 2 + ‖⟪coherentState N m, φ⟫_ℂ‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖⟪coherentState N m, ψ⟫_ℂ‖ - ‖⟪coherentState N m, φ⟫_ℂ‖)]
  have hc : 0 ≤ (2 * Real.pi)⁻¹ ^ N :=
    pow_nonneg (inv_nonneg.mpr (mul_pos two_pos Real.pi_pos).le) N
  nlinarith

private lemma norm_integral_heterodyneDensity_le (X : Set (PhaseSpace N))
    (ψ φ : BosonicSpace N) :
    ‖∫ m in X, ⟪ψ, heterodyneDensity N m φ⟫_ℂ‖ ≤ ‖ψ‖ * ‖φ‖ := by
  have hint_pos : ∀ u : BosonicSpace N,
      ∫ m in X, (2 * Real.pi)⁻¹ ^ N * ‖⟪coherentState N m, u⟫_ℂ‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    intro u
    calc ∫ m in X, (2 * Real.pi)⁻¹ ^ N * ‖⟪coherentState N m, u⟫_ℂ‖ ^ 2
        ≤ ∫ m : PhaseSpace N, (2 * Real.pi)⁻¹ ^ N * ‖⟪coherentState N m, u⟫_ℂ‖ ^ 2 :=
          setIntegral_le_integral (heterodyne_resolution_of_identity N u).1
            (ae_of_all _ fun m ↦ mul_nonneg
              (pow_nonneg (inv_nonneg.mpr (mul_pos two_pos Real.pi_pos).le) N) (sq_nonneg _))
      _ = ‖u‖ ^ 2 := (heterodyne_resolution_of_identity N u).2
  by_cases hψ : ‖ψ‖ = 0
  · rw [norm_eq_zero.mp hψ]; simp
  by_cases hφ : ‖φ‖ = 0
  · rw [norm_eq_zero.mp hφ]; simp
  have hψ_pos : 0 < ‖ψ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hψ)
  have hφ_pos : 0 < ‖φ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hφ)
  have hpoint : ∀ m : PhaseSpace N,
      ‖⟪ψ, heterodyneDensity N m φ⟫_ℂ‖ ≤
        (‖φ‖ / (2 * ‖ψ‖)) * ((2 * Real.pi)⁻¹ ^ N * ‖⟪coherentState N m, ψ⟫_ℂ‖ ^ 2) +
        (‖ψ‖ / (2 * ‖φ‖)) * ((2 * Real.pi)⁻¹ ^ N * ‖⟪coherentState N m, φ⟫_ℂ‖ ^ 2) := by
    intro m
    rw [inner_heterodyneDensity, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr (mul_pos two_pos Real.pi_pos).le) N),
      norm_inner_symm ψ (coherentState N m)]
    have hsq := sq_nonneg
      (Real.sqrt (‖φ‖ / ‖ψ‖) * ‖⟪coherentState N m, ψ⟫_ℂ‖ -
       Real.sqrt (‖ψ‖ / ‖φ‖) * ‖⟪coherentState N m, φ⟫_ℂ‖)
    have hprod : Real.sqrt (‖φ‖ / ‖ψ‖) * Real.sqrt (‖ψ‖ / ‖φ‖) = 1 := by
      rw [← Real.sqrt_mul (div_nonneg hφ_pos.le hψ_pos.le)]
      have h1 : ‖φ‖ / ‖ψ‖ * (‖ψ‖ / ‖φ‖) = 1 := by field_simp [hψ_pos.ne', hφ_pos.ne']
      rw [h1, Real.sqrt_one]
    have h1 : Real.sqrt (‖φ‖ / ‖ψ‖) ^ 2 = ‖φ‖ / ‖ψ‖ :=
      Real.sq_sqrt (div_nonneg hφ_pos.le hψ_pos.le)
    have h2 : Real.sqrt (‖ψ‖ / ‖φ‖) ^ 2 = ‖ψ‖ / ‖φ‖ :=
      Real.sq_sqrt (div_nonneg hψ_pos.le hφ_pos.le)
    have hexp : (Real.sqrt (‖φ‖ / ‖ψ‖) * ‖⟪coherentState N m, ψ⟫_ℂ‖ -
        Real.sqrt (‖ψ‖ / ‖φ‖) * ‖⟪coherentState N m, φ⟫_ℂ‖) ^ 2 =
        (‖φ‖ / ‖ψ‖) * ‖⟪coherentState N m, ψ⟫_ℂ‖ ^ 2 +
        (‖ψ‖ / ‖φ‖) * ‖⟪coherentState N m, φ⟫_ℂ‖ ^ 2 -
        2 * (‖⟪coherentState N m, φ⟫_ℂ‖ * ‖⟪coherentState N m, ψ⟫_ℂ‖) := by
      calc _ = Real.sqrt (‖φ‖ / ‖ψ‖) ^ 2 * ‖⟪coherentState N m, ψ⟫_ℂ‖ ^ 2 +
            Real.sqrt (‖ψ‖ / ‖φ‖) ^ 2 * ‖⟪coherentState N m, φ⟫_ℂ‖ ^ 2 -
            2 * (Real.sqrt (‖φ‖ / ‖ψ‖) * Real.sqrt (‖ψ‖ / ‖φ‖)) *
              (‖⟪coherentState N m, φ⟫_ℂ‖ * ‖⟪coherentState N m, ψ⟫_ℂ‖) := by ring
        _ = _ := by rw [h1, h2, hprod]; ring
    have ham : ‖⟪coherentState N m, φ⟫_ℂ‖ * ‖⟪coherentState N m, ψ⟫_ℂ‖ ≤
        (‖φ‖ / (2 * ‖ψ‖)) * ‖⟪coherentState N m, ψ⟫_ℂ‖ ^ 2 +
        (‖ψ‖ / (2 * ‖φ‖)) * ‖⟪coherentState N m, φ⟫_ℂ‖ ^ 2 := by
      have hdiv1 : ‖φ‖ / (2 * ‖ψ‖) = (‖φ‖ / ‖ψ‖) / 2 := by ring
      have hdiv2 : ‖ψ‖ / (2 * ‖φ‖) = (‖ψ‖ / ‖φ‖) / 2 := by ring
      rw [hdiv1, hdiv2]
      linarith
    have hc : 0 ≤ (2 * Real.pi)⁻¹ ^ N :=
      pow_nonneg (inv_nonneg.mpr (mul_pos two_pos Real.pi_pos).le) N
    nlinarith
  have hint_rhs : IntegrableOn (fun m : PhaseSpace N ↦
      (‖φ‖ / (2 * ‖ψ‖)) * ((2 * Real.pi)⁻¹ ^ N * ‖⟪coherentState N m, ψ⟫_ℂ‖ ^ 2) +
      (‖ψ‖ / (2 * ‖φ‖)) * ((2 * Real.pi)⁻¹ ^ N * ‖⟪coherentState N m, φ⟫_ℂ‖ ^ 2)) X volume :=
    ((heterodyne_resolution_of_identity N ψ).1.integrableOn.const_mul _).add
      ((heterodyne_resolution_of_identity N φ).1.integrableOn.const_mul _)
  calc ‖∫ m in X, ⟪ψ, heterodyneDensity N m φ⟫_ℂ‖
      ≤ ∫ m in X, ‖⟪ψ, heterodyneDensity N m φ⟫_ℂ‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ m in X,
          ((‖φ‖ / (2 * ‖ψ‖)) * ((2 * Real.pi)⁻¹ ^ N * ‖⟪coherentState N m, ψ⟫_ℂ‖ ^ 2) +
           (‖ψ‖ / (2 * ‖φ‖)) * ((2 * Real.pi)⁻¹ ^ N * ‖⟪coherentState N m, φ⟫_ℂ‖ ^ 2)) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hint_rhs (ae_of_all _ hpoint)
    _ = (‖φ‖ / (2 * ‖ψ‖)) * (∫ m in X, (2 * Real.pi)⁻¹ ^ N * ‖⟪coherentState N m, ψ⟫_ℂ‖ ^ 2) +
        (‖ψ‖ / (2 * ‖φ‖)) * (∫ m in X, (2 * Real.pi)⁻¹ ^ N * ‖⟪coherentState N m, φ⟫_ℂ‖ ^ 2) := by
        rw [integral_add ((heterodyne_resolution_of_identity N ψ).1.integrableOn.const_mul _)
          ((heterodyne_resolution_of_identity N φ).1.integrableOn.const_mul _)]
        congr 1 <;> exact integral_const_mul _ _
    _ ≤ (‖φ‖ / (2 * ‖ψ‖)) * ‖ψ‖ ^ 2 + (‖ψ‖ / (2 * ‖φ‖)) * ‖φ‖ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left (hint_pos ψ) (by positivity))
          (mul_le_mul_of_nonneg_left (hint_pos φ) (by positivity))
    _ = ‖ψ‖ * ‖φ‖ := by field_simp [hψ_pos.ne', hφ_pos.ne']; ring

/-- Heterodyne POVM effect operator `M^{het}(X) = (2π)^{-N} ∫_X |m⟩⟨m| dm` via Riesz
representation on `BosonicSpace N`. -/
noncomputable def heterodyneEffect (X : Set (PhaseSpace N)) :
    BosonicSpace N →L[ℂ] BosonicSpace N :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦
        (InnerProductSpace.toDual ℂ (BosonicSpace N)).symm
          (LinearMap.mkContinuous
            { toFun := fun ψ ↦ ∫ m in X, ⟪φ, heterodyneDensity N m ψ⟫_ℂ
              map_add' := fun ψ₁ ψ₂ ↦ by
                have h1 := (integrable_inner_heterodyneDensity N φ ψ₁).integrableOn (s := X)
                have h2 := (integrable_inner_heterodyneDensity N φ ψ₂).integrableOn (s := X)
                simp_rw [map_add, inner_add_right]
                exact integral_add h1 h2
              map_smul' := fun c ψ ↦ by
                simp_rw [map_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul]
                exact integral_const_mul c _ }
            ‖φ‖ fun ψ ↦ norm_integral_heterodyneDensity_le N X φ ψ)
      map_add' := fun φ₁ φ₂ ↦ by
        apply (InnerProductSpace.toDual ℂ (BosonicSpace N)).injective
        ext ψ
        simp only [LinearIsometryEquiv.apply_symm_apply, map_add, add_apply,
          LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
        have h1 := (integrable_inner_heterodyneDensity N φ₁ ψ).integrableOn (s := X)
        have h2 := (integrable_inner_heterodyneDensity N φ₂ ψ).integrableOn (s := X)
        simp_rw [inner_add_left]
        exact integral_add h1 h2
      map_smul' := fun c φ ↦ by
        apply (InnerProductSpace.toDual ℂ (BosonicSpace N)).injective
        ext ψ
        simp only [LinearIsometryEquiv.apply_symm_apply, LinearMap.mkContinuous_apply,
          LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply]
        change ∫ m in X, ⟪c • φ, heterodyneDensity N m ψ⟫_ℂ =
          ⟪c • (InnerProductSpace.toDual ℂ (BosonicSpace N)).symm _, ψ⟫_ℂ
        rw [inner_smul_left]
        simp_rw [inner_smul_left]
        rw [integral_const_mul]
        congr 1
        change _ = InnerProductSpace.toDual ℂ (BosonicSpace N)
          ((InnerProductSpace.toDual ℂ (BosonicSpace N)).symm _) ψ
        rw [LinearIsometryEquiv.apply_symm_apply]
        rfl }
    1 fun φ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearIsometryEquiv.norm_map, one_mul]
      exact LinearMap.mkContinuous_norm_le _ (norm_nonneg φ) _

lemma inner_heterodyneEffect (X : Set (PhaseSpace N)) (ψ φ : BosonicSpace N) :
    ⟪ψ, heterodyneEffect N X φ⟫_ℂ = ∫ m in X, ⟪ψ, heterodyneDensity N m φ⟫_ℂ := by
  have h1 : ⟪heterodyneEffect N X φ, ψ⟫_ℂ = ∫ m in X, ⟪φ, heterodyneDensity N m ψ⟫_ℂ := by
    simp only [heterodyneEffect, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    change InnerProductSpace.toDual ℂ (BosonicSpace N)
      ((InnerProductSpace.toDual ℂ (BosonicSpace N)).symm _) ψ = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [← inner_conj_symm, h1]
  have hconj := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
    ((integrable_inner_heterodyneDensity N φ ψ).integrableOn (s := X))
  change (Complex.conjCLE : ℂ →L[ℝ] ℂ) (∫ m in X, ⟪φ, heterodyneDensity N m ψ⟫_ℂ) = _
  rw [← hconj]
  refine integral_congr_ae (ae_of_all _ fun m ↦ ?_)
  have hsym := (heterodyneDensity_isPositive N m).inner_left_eq_inner_right φ ψ
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, ← hsym, inner_conj_symm]

/-- **The `N`-mode heterodyne measurement POVM** (`main.tex:170-179, 372`): a genuine
`DecomposablePOVM` on `BosonicSpace N = L²(ℝ^N)` over `(PhaseSpace N, volume)` with rank-one
coherent-state density `Q^{het}(m) = (2π)^{-N} |m⟩⟨m|`. -/
noncomputable def heterodynePOVM :
    DecomposablePOVM (BosonicSpace N) (PhaseSpace N) volume where
  effect := heterodyneEffect N
  effect_isPositive X _ := by
    have hsym : (heterodyneEffect N X).IsSymmetric := by
      intro ψ φ
      change ⟪heterodyneEffect N X ψ, φ⟫_ℂ = ⟪ψ, heterodyneEffect N X φ⟫_ℂ
      rw [← inner_conj_symm, inner_heterodyneEffect, inner_heterodyneEffect]
      have hconj := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
        ((integrable_inner_heterodyneDensity N φ ψ).integrableOn (s := X))
      change (Complex.conjCLE : ℂ →L[ℝ] ℂ) (∫ m in X, ⟪φ, heterodyneDensity N m ψ⟫_ℂ) = _
      rw [← hconj]
      refine integral_congr_ae (ae_of_all _ fun m ↦ ?_)
      have hs := (heterodyneDensity_isPositive N m).inner_left_eq_inner_right φ ψ
      simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, ← hs, inner_conj_symm]
    refine ⟨hsym, fun ψ ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply]
    have hs : ⟪heterodyneEffect N X ψ, ψ⟫_ℂ = ⟪ψ, heterodyneEffect N X ψ⟫_ℂ := hsym ψ ψ
    rw [hs, inner_heterodyneEffect]
    have hre := Complex.reCLM.integral_comp_comm
      ((integrable_inner_heterodyneDensity N ψ ψ).integrableOn (s := X))
    change 0 ≤ Complex.reCLM (∫ m in X, ⟪ψ, heterodyneDensity N m ψ⟫_ℂ)
    rw [← hre]
    exact integral_nonneg fun m ↦ (heterodyneDensity_isPositive N m).re_inner_nonneg_right ψ
  effect_empty := by
    apply ContinuousLinearMap.ext
    intro φ
    apply ext_inner_left ℂ
    intro ψ
    rw [inner_heterodyneEffect]
    simp
  effect_univ := by
    have hdiag : ∀ ψ : BosonicSpace N, ⟪ψ, heterodyneEffect N Set.univ ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
      intro ψ
      rw [inner_heterodyneEffect, Measure.restrict_univ]
      have him : ∀ m : PhaseSpace N,
          ((⟪ψ, heterodyneDensity N m ψ⟫_ℂ).re : ℂ) = ⟪ψ, heterodyneDensity N m ψ⟫_ℂ := fun m ↦ by
        have hpos := heterodyneDensity_isPositive N m
        have hconj : starRingEnd ℂ ⟪ψ, heterodyneDensity N m ψ⟫_ℂ =
            ⟪ψ, heterodyneDensity N m ψ⟫_ℂ := by
          rw [inner_conj_symm, hpos.inner_left_eq_inner_right]
        exact Complex.conj_eq_iff_re.mp hconj
      have hre_int : Integrable (fun m : PhaseSpace N ↦ (⟪ψ, heterodyneDensity N m ψ⟫_ℂ).re)
          volume := by
        simpa [re_inner_heterodyneDensity_self] using (heterodyne_resolution_of_identity N ψ).1
      have hof := Complex.ofRealCLM.integral_comp_comm hre_int
      have hval : ∫ m : PhaseSpace N, (⟪ψ, heterodyneDensity N m ψ⟫_ℂ).re = ‖ψ‖ ^ 2 := by
        simp_rw [re_inner_heterodyneDensity_self]
        exact (heterodyne_resolution_of_identity N ψ).2
      have hc : ∫ m : PhaseSpace N, ⟪ψ, heterodyneDensity N m ψ⟫_ℂ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
        simpa [him, hval] using hof
      rw [hc]
      simp
    apply ContinuousLinearMap.ext
    intro φ
    apply ext_inner_left ℂ
    intro ψ
    simp only [one_apply_eq_self]
    have hpol := inner_map_polarization' (heterodyneEffect N Set.univ - 1).toLinearMap ψ φ
    have hzero : ∀ u : BosonicSpace N,
        ⟪(heterodyneEffect N Set.univ - 1) u, u⟫_ℂ = 0 := fun u ↦ by
      rw [sub_apply, one_apply_eq_self, inner_sub_left,
        ← inner_conj_symm (heterodyneEffect N Set.univ u) u, hdiag u, inner_conj_symm, sub_self]
    have hsym_sub : ⟪(heterodyneEffect N Set.univ - 1) ψ, φ⟫_ℂ =
        ⟪ψ, (heterodyneEffect N Set.univ - 1) φ⟫_ℂ := by
      have hsym1 : ⟪heterodyneEffect N Set.univ ψ, φ⟫_ℂ =
          ⟪ψ, heterodyneEffect N Set.univ φ⟫_ℂ := by
        rw [← inner_conj_symm, inner_heterodyneEffect, inner_heterodyneEffect]
        have hconj := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
          ((integrable_inner_heterodyneDensity N φ ψ).integrableOn (s := Set.univ))
        change (Complex.conjCLE : ℂ →L[ℝ] ℂ)
          (∫ m in Set.univ, ⟪φ, heterodyneDensity N m ψ⟫_ℂ) = _
        rw [← hconj]
        refine integral_congr_ae (ae_of_all _ fun m ↦ ?_)
        have hs := (heterodyneDensity_isPositive N m).inner_left_eq_inner_right φ ψ
        simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, ← hs, inner_conj_symm]
      simp only [sub_apply, one_apply_eq_self, inner_sub_left, inner_sub_right, hsym1]
    simp only [ContinuousLinearMap.coe_coe, hzero] at hpol
    have hsub0 : ⟪ψ, (heterodyneEffect N Set.univ - 1) φ⟫_ℂ = 0 := by
      rw [← hsym_sub, hpol]; ring
    rw [sub_apply, one_apply_eq_self, inner_sub_right] at hsub0
    exact sub_eq_zero.mp hsub0
  effect_iUnion f hf hdisj ψ φ := by
    simp_rw [inner_heterodyneEffect]
    exact hasSum_integral_iUnion hf hdisj
      (integrable_inner_heterodyneDensity N ψ φ).integrableOn
  density := heterodyneDensity N
  density_isPositive := heterodyneDensity_isPositive N
  density_weaklyMeasurable ψ φ := by
    have hcont : Continuous fun m : PhaseSpace N ↦ ⟪ψ, heterodyneDensity N m φ⟫_ℂ := by
      have heq : (fun m : PhaseSpace N ↦ ⟪ψ, heterodyneDensity N m φ⟫_ℂ) =
          fun m ↦ (((2 * Real.pi)⁻¹ ^ N : ℝ) : ℂ) *
            (⟪coherentState N m, φ⟫_ℂ * starRingEnd ℂ ⟪coherentState N m, ψ⟫_ℂ) := by
        ext m; rw [inner_heterodyneDensity, inner_conj_symm]
      rw [heq]
      exact continuous_const.mul ((continuous_inner_coherentState N φ).mul
        (Complex.continuous_conj.comp (continuous_inner_coherentState N ψ)))
    exact hcont.measurable
  effect_eq_integral X _ ψ φ :=
    ⟨(integrable_inner_heterodyneDensity N ψ φ).integrableOn, inner_heterodyneEffect N X ψ φ⟩

/-- Exact heterodyne outcome density of `|ψ_{Γ, d}⟩`:
`f^{het}_{ψ_{Γ,d}}(m) = multivariateGaussianPDFReal d ((1 / 2) • (Γ + I)) m` (`main.tex:178`). -/
theorem heterodynePOVM_outcomeDensity_gaussianPureState {N : ℕ}
    (Γ : PureGaussianCovariance N) (d m : PhaseSpace N) :
    (heterodynePOVM N).outcomeDensity (gaussianPureState Γ d) m =
      TauCeti.Probability.multivariateGaussianPDFReal d ((1 / 2 : ℝ) • (Γ.mat + 1)) m := by
  rw [DecomposablePOVM.outcomeDensity_eq]
  change (⟪gaussianPureState Γ d, heterodyneDensity N m (gaussianPureState Γ d)⟫_ℂ).re = _
  rw [re_inner_heterodyneDensity_self, norm_inner_coherentState_gaussianPureState]
  exact (overlap_coherent_unphasedGaussian Γ d m).2

/-- Exact heterodyne outcome distribution of `|ψ_{Γ, d}⟩` (`main.tex:178`):
`(heterodynePOVM N).toPOVM.outcomeMeasure (gaussianPureState Γ d) =
 ProbabilityTheory.multivariateGaussian d ((1 / 2) • (Γ.mat + 1))`. -/
theorem heterodynePOVM_outcomeMeasure_gaussianPureState {N : ℕ}
    (Γ : PureGaussianCovariance N) (d : PhaseSpace N) :
    (heterodynePOVM N).toPOVM.outcomeMeasure (gaussianPureState Γ d) =
      ProbabilityTheory.multivariateGaussian d ((1 / 2 : ℝ) • (Γ.mat + 1)) := by
  have hS : ((1 / 2 : ℝ) • (Γ.mat + 1)).PosDef := Γ.half_mat_add_one_posDef
  rw [(heterodynePOVM N).outcomeMeasure_eq_withDensity,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS d,
    TauCeti.Probability.multivariateGaussianPDF_def]
  congr 1
  ext m
  rw [heterodynePOVM_outcomeDensity_gaussianPureState]

end HeterodynePOVM

end Papers.arxiv_2501_17071
