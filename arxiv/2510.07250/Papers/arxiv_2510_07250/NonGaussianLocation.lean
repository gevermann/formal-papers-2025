module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengqi Lou, Guy Bresler, Ashwin Pananjady,
   "Efficient reductions from a Gaussian source with applications to statistical-computational
   tradeoffs", arXiv:2510.07250, https://arxiv.org/abs/2510.07250. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07250.LocationBounds
public import Papers.arxiv_2510_07250.LocationHermite
public import Papers.arxiv_2510_07250.LocationTailBounds
public import Papers.arxiv_2510_07250.OptimalKernel

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Papers.arxiv_2510_07250.FaaDiBruno

/-!
# Non-Gaussian Location Target Reduction (`arXiv:2510.07250`, Section 2.2)

Formalization of Theorem 1 and its supporting Jordan-mass and
rejection-sampling bounds for general smooth location models
$v(y; \theta) = \tau^{-1} \exp(-\psi((y - \theta)/\tau))$.

## Main declarations

- `jordanMass_locationTarget_bound`, `aux_pf_thm1_part1_b`, `aux_pf_thm1_part1`.
- `thm_non_gaussian_part1` (`\label{thm:non-gaussian}`(a)).
- `locationTarget_envelope_bound`, `probTvDist_rejKernel_locationTarget_le_of_bound`,
  `thm_non_gaussian_part2_of_bound`, `probTvDist_rejKernel_locationTarget_le`,
  `thm_non_gaussian_part2` (`\label{thm:non-gaussian}`(b)).

## Source correspondence

- `concrete-reduction.tex`
- `proofs/proof-thm-1.tex`

## Implementation notes

None. (In `proof-thm-1.tex:106`, the intermediate estimate double-counts $e^{-x^2/2}$; we
formalize the sharper $L^1$ bound in `LocationHermite.lean`, yielding the same `constCB`
prefactor in Theorem 1.)
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2510_07250

private lemma tsk_eq (N : ℕ) (σ : ℝ) (v : ℝ → ℝ → ℝ) (y x : ℝ) :
    truncSignedKernel N σ v y x = ∑ k ∈ Finset.range (N + 1),
      ((-1 : ℝ) ^ k * σ ^ (2 * k) / (((2 * k)‼ : ℕ) : ℝ)) *
        iteratedDeriv (2 * k) (fun t ↦ v y t) x := rfl

private lemma tmk_eq (N : ℕ) (σ : ℝ) (v : ℝ → ℝ → ℝ) :
    truncMarkovKernel N σ v = safeNormalizedPosKernel (truncSignedKernel N σ v) := rfl

private lemma jPos_eq (S : ℝ → ℝ → ℝ) (x : ℝ) :
    jordanPosMass S x = ∫ y : ℝ, max (S y x) 0 := rfl

private lemma jNeg_eq (S : ℝ → ℝ → ℝ) (x : ℝ) :
    jordanNegMass S x = ∫ y : ℝ, max (-S y x) 0 := rfl

/-! ### Jordan-mass bounds, `lemma:aux-pf-thm1-part1`, and Theorem 1(a) -/

/-- Pointwise integrability, unit total mass, and Jordan-mass tail bounds for
`truncSignedKernel N σ (locationTargetDensity ψ τ)`. -/
theorem jordanMass_locationTarget_bound {ψ : ℝ → ℝ} {cPsi : ℕ} {cTildePsi σ τ lam : ℝ}
    (hLog : LogDensityAssumptions ψ cPsi cTildePsi) (hσ : 0 < σ) (hτ : 0 < τ)
    (hlam : 0 < lam) {N : ℕ} (hτ_ge : 8 * Real.exp 1 * lam * σ * (N : ℝ) ≤ τ) (x : ℝ) :
    let S := truncSignedKernel N σ (locationTargetDensity ψ τ)
    Integrable (fun y : ℝ ↦ S y x) volume ∧
    (∫ y : ℝ, S y x) = 1 ∧
    1 ≤ jordanPosMass S x ∧
    jordanNegMass S x ≤ 2 * truncErr ψ (2 * N) lam ∧
    |jordanPosMass S x - 1| + jordanNegMass S x ≤ 4 * truncErr ψ (2 * N) lam := by
  intro S
  have haux := aux_px_qx_nongaussian hLog hσ hτ hlam N
  have hterm_prop : ∀ k ∈ Finset.range (N + 1),
      Integrable (fun y : ℝ ↦ ((-1 : ℝ) ^ k * σ ^ (2 * k) / (((2 * k)‼ : ℕ) : ℝ)) *
        iteratedDeriv (2 * k) (fun t ↦ locationTargetDensity ψ τ y t) x) volume ∧
      (∫ y : ℝ, ((-1 : ℝ) ^ k * σ ^ (2 * k) / (((2 * k)‼ : ℕ) : ℝ)) *
        iteratedDeriv (2 * k) (fun t ↦ locationTargetDensity ψ τ y t) x) =
        if k = 0 then 1 else 0 := fun k _ ↦ by
    cases k with
    | zero =>
      have h0d : ((0‼ : ℕ) : ℝ) = 1 := by exact_mod_cast (rfl : 0‼ = 1)
      simp only [pow_zero, one_mul, Nat.mul_zero, iteratedDeriv_zero, h0d, div_one, ↓reduceIte]
      exact ⟨integrable_locationTargetDensity hτ hLog.integrableExp x,
        integral_locationTargetDensity hτ hLog.integralExpEqOne x⟩
    | succ m =>
      have heq_deriv : ∀ y : ℝ, iteratedDeriv (2 * (m + 1))
          (fun t ↦ locationTargetDensity ψ τ y t) x =
          τ⁻¹ * (-τ⁻¹) ^ (2 * (m + 1)) *
            iteratedDeriv (2 * (m + 1)) (fun u ↦ Real.exp (-ψ u)) ((y - x) / τ) := fun y ↦ by
        have hfn : (fun t ↦ locationTargetDensity ψ τ y t) =
            fun t ↦ τ⁻¹ * Real.exp (-ψ ((-τ⁻¹) * t + y / τ)) := funext fun t ↦ by
          rw [locationTargetDensity_eq, show (-τ⁻¹) * t + y / τ = (y - t) / τ by ring]
        rw [hfn, iteratedDeriv_const_mul_field,
          iteratedDeriv_comp_affine hLog.smooth.neg.exp (2 * (m + 1)) (-τ⁻¹) (y / τ) x,
          show (-τ⁻¹) * x + y / τ = (y - x) / τ by ring]
        ring
      obtain ⟨h_int_u, h_int_0⟩ := haux.2.1 (2 * (m + 1)) (by omega)
      have h_int_y : Integrable (fun y : ℝ ↦
          iteratedDeriv (2 * (m + 1)) (fun t ↦ locationTargetDensity ψ τ y t) x) volume := by
        simp_rw [heq_deriv]
        exact ((((integrable_comp_div_iff _ hτ.ne').mpr h_int_u).comp_sub_right x).const_mul _)
      have h_zero_y : (∫ y : ℝ,
          iteratedDeriv (2 * (m + 1)) (fun t ↦ locationTargetDensity ψ τ y t) x) = 0 := by
        simp_rw [heq_deriv, integral_const_mul]
        rw [integral_sub_right_eq_self (fun u ↦ iteratedDeriv (2 * (m + 1))
            (fun z ↦ Real.exp (-ψ z)) (u / τ)) x,
          Measure.integral_comp_div _ τ, h_int_0, smul_zero, mul_zero]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      exact ⟨h_int_y.const_mul _, by rw [integral_const_mul, h_zero_y, mul_zero]⟩
  have hS_int : Integrable (fun y : ℝ ↦ S y x) volume := by
    change Integrable (fun y : ℝ ↦ ∑ k ∈ Finset.range (N + 1), _) volume
    exact integrable_finsetSum _ fun k hk ↦ (hterm_prop k hk).1
  have hS_one : (∫ y : ℝ, S y x) = 1 := by
    change (∫ y : ℝ, ∑ k ∈ Finset.range (N + 1), _) = 1
    rw [integral_finsetSum _ fun k hk ↦ (hterm_prop k hk).1]
    simp_rw [Finset.sum_congr rfl fun k hk ↦ (hterm_prop k hk).2]
    simp
  have hpos_neg : jordanPosMass S x - jordanNegMass S x = 1 := by
    have hip : Integrable (fun y : ℝ ↦ max (S y x) 0) volume := hS_int.sup (integrable_zero _ _ _)
    have hin : Integrable (fun y : ℝ ↦ max (-S y x) 0) volume :=
      hS_int.neg.sup (integrable_zero _ _ _)
    rw [jPos_eq, jNeg_eq, ← integral_sub hip hin, ← hS_one]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by
      rcases le_total (S y x) 0 with hy | hy <;> simp [hy])
  have hneg_nonneg : 0 ≤ jordanNegMass S x := jNeg_eq S x ▸ integral_nonneg fun _ ↦ le_max_right _ 0
  have hpos_ge : 1 ≤ jordanPosMass S x := by linarith
  let B : Set ℝ := {y : ℝ | (y - x) / τ ∈ (goodSet ψ (2 * N) lam)ᶜ}
  have hB : MeasurableSet B :=
    (measurableSet_goodSet hLog.smooth (2 * N) lam).compl.preimage
      ((measurable_id.sub_const x).div_const τ)
  have h_abs_B : ∫ y in B, |S y x| ≤ 2 * truncErr ψ (2 * N) lam := by
    have h0d : ((0‼ : ℕ) : ℝ) = 1 := by exact_mod_cast (rfl : 0‼ = 1)
    have hpt_B : ∀ y : ℝ, |S y x| ≤ locationTargetDensity ψ τ y x +
        ∑ k ∈ Finset.Icc 1 N, (σ ^ (2 * k) / (((2 * k)‼ : ℕ) : ℝ)) *
          |iteratedDeriv (2 * k) (fun t ↦ locationTargetDensity ψ τ y t) x| := fun y ↦ by
      rw [show S y x = locationTargetDensity ψ τ y x + ∑ k ∈ Finset.Icc 1 N,
          ((-1 : ℝ) ^ k * σ ^ (2 * k) / (((2 * k)‼ : ℕ) : ℝ)) *
            iteratedDeriv (2 * k) (fun t ↦ locationTargetDensity ψ τ y t) x by
        dsimp only [S]; rw [tsk_eq, Finset.sum_range_succ']
        simp only [pow_zero, one_mul, Nat.mul_zero, iteratedDeriv_zero, h0d, div_one]
        rw [add_comm]; congr 1
        exact Finset.sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos k,
          by rw [Finset.mem_range] at hk; omega⟩) (fun _ _ _ _ h ↦ by omega) (fun k hk ↦
          ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
            by rw [Finset.mem_Icc] at hk; omega⟩) (fun _ _ ↦ by ring)]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (locationTargetDensity_nonneg hτ y x)]
      gcongr
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (pow_nonneg hσ.le _), abs_of_nonneg (Nat.cast_nonneg _)]
    have hterm_abs_int : ∀ k ∈ Finset.Icc 1 N, IntegrableOn (fun y : ℝ ↦
        (σ ^ (2 * k) / (((2 * k)‼ : ℕ) : ℝ)) *
          |iteratedDeriv (2 * k) (fun t ↦ locationTargetDensity ψ τ y t) x|) B volume := by
      intro k hk
      have hmem : k ∈ Finset.range (N + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
      exact ((hterm_prop k hmem).1.abs.congr (ae_of_all _ fun y ↦ by
        dsimp only
        rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (pow_nonneg hσ.le _), abs_of_nonneg (Nat.cast_nonneg _)])).integrableOn
    have hsum_int_B : IntegrableOn (fun y : ℝ ↦ locationTargetDensity ψ τ y x +
        ∑ k ∈ Finset.Icc 1 N, (σ ^ (2 * k) / (((2 * k)‼ : ℕ) : ℝ)) *
          |iteratedDeriv (2 * k) (fun t ↦ locationTargetDensity ψ τ y t) x|) B volume :=
      (integrable_locationTargetDensity hτ hLog.integrableExp x).integrableOn.add
        (integrable_finsetSum _ hterm_abs_int)
    have h0_le : ∫ y in B, locationTargetDensity ψ τ y x ≤ truncErr ψ (2 * N) lam :=
      integral_compl_goodSet_locationTarget hLog.smooth hτ hlam.le N x
    have hk_le : ∀ k ∈ Finset.Icc 1 N, (σ ^ (2 * k) / (((2 * k)‼ : ℕ) : ℝ)) *
        (∫ y in B, |iteratedDeriv (2 * k) (fun t ↦ locationTargetDensity ψ τ y t) x|) ≤
        (1 / 4 : ℝ) ^ k * truncErr ψ (2 * N) lam := fun k hk ↦ by
      obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
      have hbd := haux.2.2 (2 * k) (by omega) (by omega) x
      rw [show Real.exp ((2 * k : ℕ) : ℝ) = (Real.exp 1) ^ (2 * k) by
        rw [← Real.exp_nat_mul, mul_one]] at hbd
      have hfac : ((2 * k)! : ℝ) / (((2 * k)‼ : ℕ) : ℝ) ≤ (2 * (N : ℝ)) ^ (2 * k) :=
        (factorial_div_doubleFactorial_le k).trans
          ((pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ 2 * k)) (by omega)).trans
            (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : 2 * k ≤ 2 * N)) _))
      have hrat : (2 * (N : ℝ) * Real.exp 1 * lam * σ / τ) ^ (2 * k) ≤ (1 / 4 : ℝ) ^ k :=
        (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hτ).mpr (by linarith)) (2 * k)).trans
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
      have hte := truncErr_nonneg ψ (2 * N) hlam.le
      calc (σ ^ (2 * k) / (((2 * k)‼ : ℕ) : ℝ)) *
            (∫ y in B, |iteratedDeriv (2 * k) (fun t ↦ locationTargetDensity ψ τ y t) x|)
          ≤ (σ ^ (2 * k) / (((2 * k)‼ : ℕ) : ℝ)) *
              (((2 * k)! : ℝ) * lam ^ (2 * k) * (Real.exp 1) ^ (2 * k) / τ ^ (2 * k) *
                truncErr ψ (2 * N) lam) := mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = ((((2 * k)! : ℝ) / (((2 * k)‼ : ℕ) : ℝ)) * (σ * lam * Real.exp 1 / τ) ^ (2 * k)) *
              truncErr ψ (2 * N) lam := by
            rw [div_pow, mul_pow, mul_pow]; ring
        _ ≤ ((2 * (N : ℝ)) ^ (2 * k) * (σ * lam * Real.exp 1 / τ) ^ (2 * k)) *
              truncErr ψ (2 * N) lam := by gcongr
        _ = (2 * (N : ℝ) * Real.exp 1 * lam * σ / τ) ^ (2 * k) * truncErr ψ (2 * N) lam := by
            rw [← mul_pow]; ring_nf
        _ ≤ (1 / 4 : ℝ) ^ k * truncErr ψ (2 * N) lam := mul_le_mul_of_nonneg_right hrat hte
    have hte := truncErr_nonneg ψ (2 * N) hlam.le
    calc ∫ y in B, |S y x|
        ≤ ∫ y in B, (locationTargetDensity ψ τ y x + ∑ k ∈ Finset.Icc 1 N,
            (σ ^ (2 * k) / (((2 * k)‼ : ℕ) : ℝ)) *
              |iteratedDeriv (2 * k) (fun t ↦ locationTargetDensity ψ τ y t) x|) :=
          setIntegral_mono_on hS_int.abs.integrableOn hsum_int_B hB fun y _ ↦ hpt_B y
      _ = (∫ y in B, locationTargetDensity ψ τ y x) + ∑ k ∈ Finset.Icc 1 N,
            (σ ^ (2 * k) / (((2 * k)‼ : ℕ) : ℝ)) *
              (∫ y in B, |iteratedDeriv (2 * k) (fun t ↦ locationTargetDensity ψ τ y t) x|) := by
          rw [integral_add (integrable_locationTargetDensity hτ hLog.integrableExp x).integrableOn
            (integrable_finsetSum _ hterm_abs_int), integral_finsetSum _ hterm_abs_int]
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
      _ ≤ truncErr ψ (2 * N) lam + ∑ k ∈ Finset.Icc 1 N, (1 / 4 : ℝ) ^ k * truncErr ψ (2 * N) lam :=
          add_le_add h0_le (Finset.sum_le_sum hk_le)
      _ = truncErr ψ (2 * N) lam +
            (∑ k ∈ Finset.Icc 1 N, (1 / 4 : ℝ) ^ k) * truncErr ψ (2 * N) lam := by
          rw [← Finset.sum_mul]
      _ ≤ truncErr ψ (2 * N) lam + 1 * truncErr ψ (2 * N) lam := by
          gcongr; exact geom_Icc_four_le_one N
      _ = 2 * truncErr ψ (2 * N) lam := by ring
  have hneg_le : jordanNegMass S x ≤ 2 * truncErr ψ (2 * N) lam := by
    have hpt_ind : ∀ y : ℝ, max (-S y x) 0 ≤ B.indicator (fun y ↦ |S y x|) y := fun y ↦ by
      by_cases hy : y ∈ B
      · rw [Set.indicator_of_mem hy]
        rcases le_total (S y x) 0 with h | h <;> simp [h, abs_of_nonpos, abs_of_nonneg]
      · have hy' : (y - x) / τ ∈ goodSet ψ (2 * N) lam := by simpa [B] using hy
        rw [Set.indicator_of_notMem hy, max_eq_right (neg_nonpos.mpr (haux.1 hτ_ge x y hy'))]
    rw [jNeg_eq]
    calc ∫ y : ℝ, max (-S y x) 0
        ≤ ∫ y : ℝ, B.indicator (fun y ↦ |S y x|) y :=
          integral_mono (hS_int.neg.sup (integrable_zero _ _ _)) (hS_int.abs.indicator hB) hpt_ind
      _ = ∫ y in B, |S y x| := integral_indicator hB
      _ ≤ 2 * truncErr ψ (2 * N) lam := h_abs_B
  have hsum_le : |jordanPosMass S x - 1| + jordanNegMass S x ≤ 4 * truncErr ψ (2 * N) lam := by
    rw [show jordanPosMass S x - 1 = jordanNegMass S x by linarith, abs_of_nonneg hneg_nonneg]
    linarith
  exact ⟨hS_int, hS_one, hpos_ge, hneg_le, hsum_le⟩

/-- Lemma `aux-pf-thm1-part1`(b): Jordan normalization TV-gap bound for `locationTargetDensity`. -/
theorem aux_pf_thm1_part1_b {ψ : ℝ → ℝ} {cPsi : ℕ} {cTildePsi σ τ lam : ℝ}
    (hLog : LogDensityAssumptions ψ cPsi cTildePsi) (hσ : 0 < σ) (hτ : 0 < τ)
    (hlam : 0 < lam) {N : ℕ} (hτ_ge : 8 * Real.exp 1 * lam * σ * (N : ℝ) ≤ τ) :
    (1 / 2 : ℝ) * sSup ((fun θ : ℝ ↦ ∫ x : ℝ,
      (|jordanPosMass (truncSignedKernel N σ (locationTargetDensity ψ τ)) x - 1| +
        jordanNegMass (truncSignedKernel N σ (locationTargetDensity ψ τ)) x) *
        gaussianSourceDensity σ θ x) '' Set.univ) ≤ 4 * truncErr ψ (2 * N) lam := by
  let S := truncSignedKernel N σ (locationTargetDensity ψ τ)
  have hte := truncErr_nonneg ψ (2 * N) hlam.le
  have hsup_le : sSup ((fun θ : ℝ ↦ ∫ x : ℝ,
      (|jordanPosMass S x - 1| + jordanNegMass S x) * gaussianSourceDensity σ θ x) ''
        Set.univ) ≤ 2 * (4 * truncErr ψ (2 * N) lam) := by
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨θ, _, rfl⟩
    have hpt : ∀ x : ℝ, (|jordanPosMass S x - 1| + jordanNegMass S x) *
        gaussianSourceDensity σ θ x ≤
        (4 * truncErr ψ (2 * N) lam) * gaussianSourceDensity σ θ x := fun x ↦
      mul_le_mul_of_nonneg_right (jordanMass_locationTarget_bound hLog hσ hτ hlam hτ_ge x).2.2.2.2
        (gaussianSourceDensity_nonneg σ θ x)
    have hmeas_S := measurable_uncurry_truncSignedKernel N σ
      (measurable_uncurry_locationTargetDensity hLog.smooth.continuous.measurable τ)
      (targetRegularity_locationTarget hLog hσ hτ).smooth
    have hm_mass : Measurable fun x : ℝ ↦
        (|jordanPosMass S x - 1| + jordanNegMass S x) * gaussianSourceDensity σ θ x := by
      have hm1 : Measurable (jordanPosMass S) :=
        ((hmeas_S.comp measurable_swap).max
          measurable_const).stronglyMeasurable.integral_prod_right.measurable
      have hm2 : Measurable (jordanNegMass S) :=
        ((hmeas_S.comp measurable_swap).neg.max
          measurable_const).stronglyMeasurable.integral_prod_right.measurable
      exact ((continuous_abs.measurable.comp (hm1.sub_const 1)).add hm2).mul
        (measurable_gaussianPDFReal _ _)
    have hint_lhs : Integrable (fun x : ℝ ↦
        (|jordanPosMass S x - 1| + jordanNegMass S x) * gaussianSourceDensity σ θ x) volume :=
      ((integrable_gaussianPDFReal _ _).const_mul (4 * truncErr ψ (2 * N) lam)).mono'
        hm_mass.aestronglyMeasurable (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (add_nonneg (abs_nonneg _)
            (jNeg_eq S x ▸ integral_nonneg fun _ ↦ le_max_right _ 0))
            (gaussianSourceDensity_nonneg σ θ x))]
          exact hpt x)
    calc ∫ x : ℝ, (|jordanPosMass S x - 1| + jordanNegMass S x) * gaussianSourceDensity σ θ x
        ≤ ∫ x : ℝ, (4 * truncErr ψ (2 * N) lam) * gaussianSourceDensity σ θ x :=
          integral_mono hint_lhs ((integrable_gaussianPDFReal _ _).const_mul _) hpt
      _ = 4 * truncErr ψ (2 * N) lam := by
          rw [integral_const_mul, show (∫ x : ℝ, gaussianSourceDensity σ θ x) = 1 from
            integral_gaussianPDFReal_eq_one θ (Real.toNNReal_pos.mpr (pow_pos hσ 2)).ne',
            mul_one]
      _ ≤ 2 * (4 * truncErr ψ (2 * N) lam) := by linarith
  exact (mul_le_mul_of_nonneg_left hsup_le (by norm_num)).trans_eq (by ring)

/-- Combined Lemma `aux-pf-thm1-part1` (parts (a) and (b)). -/
theorem aux_pf_thm1_part1 {ψ : ℝ → ℝ} {cPsi : ℕ} {cTildePsi σ τ lam : ℝ}
    (hLog : LogDensityAssumptions ψ cPsi cTildePsi) (hσ : 0 < σ) (hlam : 0 < lam) {N : ℕ}
    (hN_ge : constCB cPsi ≤ 2 * (N : ℝ) + 1)
    (hτ_ge : 8 * Real.exp 1 * σ * max cTildePsi (lam * (N : ℝ)) ≤ τ) :
    signedDeficiency Set.univ σ (truncSignedKernel N σ (locationTargetDensity ψ τ))
        (locationTargetDensity ψ τ) ≤
      constCB cPsi *
        Real.exp (-(2 * Real.exp 1)⁻¹ * (2 * (N : ℝ) + 1) ^ ((2 * (1 + (cPsi : ℝ)))⁻¹)) ∧
    (1 / 2 : ℝ) * sSup ((fun θ : ℝ ↦ ∫ x : ℝ,
      (|jordanPosMass (truncSignedKernel N σ (locationTargetDensity ψ τ)) x - 1| +
        jordanNegMass (truncSignedKernel N σ (locationTargetDensity ψ τ)) x) *
        gaussianSourceDensity σ θ x) '' Set.univ) ≤ 4 * truncErr ψ (2 * N) lam := by
  have hτ_pos : 0 < τ := lt_of_lt_of_le (mul_pos (by positivity)
    (lt_of_lt_of_le hLog.cTildePos (le_max_left _ _))) hτ_ge
  have hτ_cT : 4 * Real.sqrt 2 * Real.exp 1 * σ * cTildePsi ≤ τ := by
    have h4 : 4 * Real.sqrt 2 ≤ 8 := by
      nlinarith [(Real.sqrt_lt' zero_lt_two).mpr (by norm_num : (2 : ℝ) < 2 ^ 2)]
    calc 4 * Real.sqrt 2 * Real.exp 1 * σ * cTildePsi
        ≤ 8 * Real.exp 1 * σ * cTildePsi := by gcongr; exact hLog.cTildePos.le
      _ ≤ 8 * Real.exp 1 * σ * max cTildePsi (lam * (N : ℝ)) := by gcongr; exact le_max_left _ _
      _ ≤ τ := hτ_ge
  have hτ_lam : 8 * Real.exp 1 * lam * σ * (N : ℝ) ≤ τ := by
    rw [show 8 * Real.exp 1 * lam * σ * (N : ℝ) = 8 * Real.exp 1 * σ * (lam * (N : ℝ)) by ring]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)).trans hτ_ge
  exact ⟨aux_pf_thm1_part1_a hLog hσ hτ_pos hτ_cT hN_ge,
    aux_pf_thm1_part1_b hLog hσ hτ_pos hlam hτ_lam⟩

/-- Theorem 1, Part (a): uniform TV deficiency bound for
`truncMarkovKernel N σ (locationTargetDensity ψ τ)` against `locationTargetMeasure ψ τ`. -/
theorem thm_non_gaussian_part1 {ψ : ℝ → ℝ} {cPsi : ℕ} {cTildePsi σ τ lam : ℝ}
    (hLog : LogDensityAssumptions ψ cPsi cTildePsi) (hσ : 0 < σ) (hlam : 0 < lam) {N : ℕ}
    (hN_ge : constCB cPsi ≤ 2 * (N : ℝ) + 1)
    (hτ_ge : 8 * Real.exp 1 * σ * max cTildePsi (lam * (N : ℝ)) ≤ τ) :
    markovDeficiency Set.univ σ (truncMarkovKernel N σ (locationTargetDensity ψ τ))
        (locationTargetMeasure ψ τ) ≤
      constCB cPsi *
          Real.exp (-(2 * Real.exp 1)⁻¹ * (2 * (N : ℝ) + 1) ^ ((2 * (1 + (cPsi : ℝ)))⁻¹)) +
        4 * truncErr ψ (2 * N) lam := by
  have hτ_pos : 0 < τ := lt_of_lt_of_le (mul_pos (by positivity)
    (lt_of_lt_of_le hLog.cTildePos (le_max_left _ _))) hτ_ge
  have hτ_cT : 4 * Real.sqrt 2 * Real.exp 1 * σ * cTildePsi ≤ τ := by
    have h4 : 4 * Real.sqrt 2 ≤ 8 := by
      nlinarith [(Real.sqrt_lt' zero_lt_two).mpr (by norm_num : (2 : ℝ) < 2 ^ 2)]
    calc 4 * Real.sqrt 2 * Real.exp 1 * σ * cTildePsi
        ≤ 8 * Real.exp 1 * σ * cTildePsi := by gcongr; exact hLog.cTildePos.le
      _ ≤ 8 * Real.exp 1 * σ * max cTildePsi (lam * (N : ℝ)) := by gcongr; exact le_max_left _ _
      _ ≤ τ := hτ_ge
  have hτ_lam : 8 * Real.exp 1 * lam * σ * (N : ℝ) ≤ τ := by
    rw [show 8 * Real.exp 1 * lam * σ * (N : ℝ) = 8 * Real.exp 1 * σ * (lam * (N : ℝ)) by ring]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)).trans hτ_ge
  have hreg := targetRegularity_locationTarget hLog hσ hτ_pos
  have hv_meas := measurable_uncurry_locationTargetDensity hLog.smooth.continuous.measurable τ
  have hS_meas := measurable_uncurry_truncSignedKernel N σ hv_meas hreg.smooth
  let S := truncSignedKernel N σ (locationTargetDensity ψ τ)
  have hm_mass : ∀ θ : ℝ, Measurable fun x : ℝ ↦
      (|jordanPosMass S x - 1| + jordanNegMass S x) * gaussianSourceDensity σ θ x := fun θ ↦ by
    have hm1 : Measurable (jordanPosMass S) :=
      ((hS_meas.comp measurable_swap).max
        measurable_const).stronglyMeasurable.integral_prod_right.measurable
    have hm2 : Measurable (jordanNegMass S) :=
      ((hS_meas.comp measurable_swap).neg.max
        measurable_const).stronglyMeasurable.integral_prod_right.measurable
    exact ((continuous_abs.measurable.comp (hm1.sub_const 1)).add hm2).mul
      (measurable_gaussianPDFReal _ _)
  have hmass_int : ∀ θ ∈ Set.univ, Integrable (fun x : ℝ ↦
      (|jordanPosMass S x - 1| + jordanNegMass S x) * gaussianSourceDensity σ θ x) volume :=
    fun θ _ ↦ ((integrable_gaussianPDFReal _ _).const_mul (4 * truncErr ψ (2 * N) lam)).mono'
      (hm_mass θ).aestronglyMeasurable (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (add_nonneg (abs_nonneg _)
          (jNeg_eq S x ▸ integral_nonneg fun _ ↦ le_max_right _ 0))
          (gaussianSourceDensity_nonneg σ θ x))]
        exact mul_le_mul_of_nonneg_right
          (jordanMass_locationTarget_bound hLog hσ hτ_pos hlam hτ_lam x).2.2.2.2
          (gaussianSourceDensity_nonneg σ θ x))
  have hser := fun θ : ℝ ↦ hermite_series_locationTarget_prop hLog hσ hτ_pos hτ_cT hN_ge θ
  have hbdd_S : BddAbove ((fun θ : ℝ ↦ signedDeficiencyAt σ S
      (locationTargetDensity ψ τ) θ) '' Set.univ) :=
    ⟨constCB cPsi * Real.exp (-(2 * Real.exp 1)⁻¹ *
      (2 * (N : ℝ) + 1) ^ ((2 * (1 + (cPsi : ℝ)))⁻¹)), by
      rintro _ ⟨θ, _, rfl⟩
      exact (signedDeficiencyAt_trunc_le hσ hreg hv_meas (Set.mem_univ θ) N (hser θ).1
        (hser θ).2.1).trans (hser θ).2.2⟩
  have hbdd_mass : BddAbove ((fun θ : ℝ ↦ ∫ x : ℝ,
      (|jordanPosMass S x - 1| + jordanNegMass S x) * gaussianSourceDensity σ θ x) '' Set.univ) :=
    ⟨4 * truncErr ψ (2 * N) lam, by
      rintro _ ⟨θ, _, rfl⟩
      calc ∫ x : ℝ, (|jordanPosMass S x - 1| + jordanNegMass S x) * gaussianSourceDensity σ θ x
          ≤ ∫ x : ℝ, (4 * truncErr ψ (2 * N) lam) * gaussianSourceDensity σ θ x :=
            integral_mono (hmass_int θ (Set.mem_univ θ))
              ((integrable_gaussianPDFReal _ _).const_mul _) fun x ↦
                mul_le_mul_of_nonneg_right
                  (jordanMass_locationTarget_bound hLog hσ hτ_pos hlam hτ_lam x).2.2.2.2
                  (gaussianSourceDensity_nonneg σ θ x)
        _ = 4 * truncErr ψ (2 * N) lam := by
            rw [integral_const_mul, show (∫ x : ℝ, gaussianSourceDensity σ θ x) = 1 from
              integral_gaussianPDFReal_eq_one θ (Real.toNNReal_pos.mpr (pow_pos hσ 2)).ne',
              mul_one]⟩
  have hmk := markov_deficiency_le hσ hv_meas hreg.smooth N
    (fun θ _ ↦ locationTargetMeasure_eq_withDensity ψ τ θ)
    (fun _ _ y ↦ locationTargetDensity_nonneg hτ_pos y _)
    (fun θ _ ↦ integrable_locationTargetDensity hτ_pos hLog.integrableExp θ)
    (fun θ _ ↦ integral_locationTargetDensity hτ_pos hLog.integralExpEqOne θ)
    (fun x ↦ (jordanMass_locationTarget_bound hLog hσ hτ_pos hlam hτ_lam x).1)
    hmass_int hbdd_S hbdd_mass
  obtain ⟨ha, hb⟩ := aux_pf_thm1_part1 hLog hσ hlam hN_ge hτ_ge
  exact hmk.trans (add_le_add ha hb)

/-! ### Envelope domination and Theorem 1(b) (finite-horizon rejection sampling) -/

/-- Pointwise envelope domination `max (S y x) 0 ≤ 4 * M₀ * locationTargetDensity ψ (2 * τ) y x`
from any uniform bound `M₀ > 0` on `envBound ψ (2 * N) lam`. -/
theorem locationTarget_envelope_bound {ψ : ℝ → ℝ} {cPsi : ℕ} {cTildePsi σ τ lam M₀ : ℝ}
    (hLog : LogDensityAssumptions ψ cPsi cTildePsi) (hσ : 0 < σ) (hτ : 0 < τ)
    (hlam : 0 < lam) {N : ℕ} (hN : 1 ≤ N)
    (hτ_ge : 8 * Real.exp 1 * lam * σ * (N : ℝ) ≤ τ) (hM₀ : 0 < M₀)
    (henv : ∀ k ∈ Set.Icc 1 (2 * N), ∀ t : ℝ, Real.exp (-ψ t + ψ (t / 2)) *
      (1 + (∑ j ∈ Finset.Icc 1 (2 * N),
        |iteratedDeriv j ψ t| / (lam ^ j * (j ! : ℝ))) ^ k) ≤ M₀)
    (x y : ℝ) :
    max (truncSignedKernel N σ (locationTargetDensity ψ τ) y x) 0 ≤
      (4 * M₀) * locationTargetDensity ψ (2 * τ) y x := by
  let t : ℝ := (y - x) / τ
  have hd_pos : 0 < locationTargetDensity ψ (2 * τ) y x := by
    rw [locationTargetDensity_eq]; positivity
  have hlink : locationTargetDensity ψ τ y x =
      2 * Real.exp (-ψ t + ψ (t / 2)) * locationTargetDensity ψ (2 * τ) y x := by
    rw [locationTargetDensity_eq, locationTargetDensity_eq, Real.exp_add]
    have hdiv : (y - x) / (2 * τ) = t / 2 := by dsimp [t]; ring
    rw [hdiv, show τ⁻¹ * Real.exp (-ψ t) = 2 * (Real.exp (-ψ t) * Real.exp (ψ (t / 2))) *
        ((2 * τ)⁻¹ * Real.exp (-ψ (t / 2))) by
      rw [show 2 * (Real.exp (-ψ t) * Real.exp (ψ (t / 2))) *
          ((2 * τ)⁻¹ * Real.exp (-ψ (t / 2))) =
          (2 * (2 * τ)⁻¹) * Real.exp (-ψ t) *
            (Real.exp (ψ (t / 2)) * Real.exp (-ψ (t / 2))) by ring,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      field_simp [hτ.ne']]
  have h1_mem : (1 : ℕ) ∈ Set.Icc 1 (2 * N) := ⟨le_rfl, by omega⟩
  have h0_bd : Real.exp (-ψ t + ψ (t / 2)) ≤ M₀ := by
    have h1 := henv 1 h1_mem t
    have hnn : 0 ≤ ∑ j ∈ Finset.Icc 1 (2 * N),
        |iteratedDeriv j ψ t| / (lam ^ j * (j ! : ℝ)) :=
      Finset.sum_nonneg fun _ _ ↦ div_nonneg (abs_nonneg _) (by positivity)
    calc Real.exp (-ψ t + ψ (t / 2))
        ≤ Real.exp (-ψ t + ψ (t / 2)) * (1 + (∑ j ∈ Finset.Icc 1 (2 * N),
            |iteratedDeriv j ψ t| / (lam ^ j * (j ! : ℝ))) ^ 1) :=
          le_mul_of_one_le_right (Real.exp_pos _).le (by rw [pow_one]; linarith)
      _ ≤ M₀ := h1
  have hk_bd : ∀ k ∈ Finset.Icc 1 N, (σ ^ (2 * k) / (((2 * k)‼ : ℕ) : ℝ)) *
      |iteratedDeriv (2 * k) (fun s ↦ locationTargetDensity ψ τ y s) x| ≤
      2 * (1 / 4 : ℝ) ^ k * M₀ * locationTargetDensity ψ (2 * τ) y x := fun k hk ↦ by
    obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
    have hder := abs_iteratedDeriv_locationTarget_le hLog.smooth hτ hlam (by omega : 1 ≤ 2 * k) y x
    have hsum_le : ∑ j ∈ Finset.Icc 1 (2 * k),
        |iteratedDeriv j ψ t| / (lam ^ j * (j ! : ℝ)) ≤
        ∑ j ∈ Finset.Icc 1 (2 * N), |iteratedDeriv j ψ t| / (lam ^ j * (j ! : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
        fun _ _ _ ↦ div_nonneg (abs_nonneg _) (by positivity)
    have hinner : Real.exp (-ψ t + ψ (t / 2)) * ∑ m ∈ Finset.Icc 1 (2 * k), (1 / (m ! : ℝ)) *
        (∑ j ∈ Finset.Icc 1 (2 * k), |iteratedDeriv j ψ t| / (lam ^ j * (j ! : ℝ))) ^ m ≤
        Real.exp 1 * M₀ := by
      rw [Finset.mul_sum]
      calc ∑ m ∈ Finset.Icc 1 (2 * k), Real.exp (-ψ t + ψ (t / 2)) * ((1 / (m ! : ℝ)) *
            (∑ j ∈ Finset.Icc 1 (2 * k), |iteratedDeriv j ψ t| / (lam ^ j * (j ! : ℝ))) ^ m)
          ≤ ∑ m ∈ Finset.Icc 1 (2 * k), (1 / (m ! : ℝ)) * M₀ := Finset.sum_le_sum fun m hm ↦ by
            obtain ⟨hm1, hmk⟩ := Finset.mem_Icc.mp hm
            have hm_le := henv m ⟨hm1, hmk.trans (by omega)⟩ t
            have hpow : (∑ j ∈ Finset.Icc 1 (2 * k),
                |iteratedDeriv j ψ t| / (lam ^ j * (j ! : ℝ))) ^ m ≤
                1 + (∑ j ∈ Finset.Icc 1 (2 * N),
                  |iteratedDeriv j ψ t| / (lam ^ j * (j ! : ℝ))) ^ m :=
              (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ div_nonneg (abs_nonneg _)
                (by positivity)) hsum_le m).trans (by linarith)
            calc Real.exp (-ψ t + ψ (t / 2)) * ((1 / (m ! : ℝ)) *
                  (∑ j ∈ Finset.Icc 1 (2 * k), |iteratedDeriv j ψ t| / (lam ^ j * (j ! : ℝ))) ^ m)
                = (1 / (m ! : ℝ)) * (Real.exp (-ψ t + ψ (t / 2)) *
                    (∑ j ∈ Finset.Icc 1 (2 * k),
                      |iteratedDeriv j ψ t| / (lam ^ j * (j ! : ℝ))) ^ m) := by ring
              _ ≤ (1 / (m ! : ℝ)) * M₀ := mul_le_mul_of_nonneg_left
                  ((mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le).trans hm_le)
                  (by positivity)
        _ = (∑ m ∈ Finset.Icc 1 (2 * k), (1 / (m ! : ℝ))) * M₀ := (Finset.sum_mul _ _ _).symm
        _ ≤ Real.exp 1 * M₀ := mul_le_mul_of_nonneg_right (sum_Icc_inv_factorial_le_exp _) hM₀.le
    have hfac : ((2 * k)! : ℝ) / (((2 * k)‼ : ℕ) : ℝ) ≤ (2 * (N : ℝ)) ^ (2 * k) :=
      (factorial_div_doubleFactorial_le k).trans
        ((pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ 2 * k)) (by omega)).trans
          (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : 2 * k ≤ 2 * N)) _))
    have he1 : Real.exp 1 ≤ (Real.exp 1) ^ (2 * k) :=
      le_self_pow₀ (by linarith [Real.add_one_le_exp (1 : ℝ)]) (by omega)
    have hinner' : Real.exp (-ψ t + ψ (t / 2)) * ∑ m ∈ Finset.Icc 1 (2 * k), (1 / (m ! : ℝ)) *
        (∑ j ∈ Finset.Icc 1 (2 * k), |iteratedDeriv j ψ t| / (lam ^ j * (j ! : ℝ))) ^ m ≤
        (Real.exp 1) ^ (2 * k) * M₀ :=
      hinner.trans (mul_le_mul_of_nonneg_right he1 hM₀.le)
    have hrat : (2 * (N : ℝ) * Real.exp 1 * lam * σ / τ) ^ (2 * k) ≤ (1 / 4 : ℝ) ^ k :=
      (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hτ).mpr (by linarith)) (2 * k)).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    calc (σ ^ (2 * k) / (((2 * k)‼ : ℕ) : ℝ)) *
          |iteratedDeriv (2 * k) (fun s ↦ locationTargetDensity ψ τ y s) x|
        ≤ (σ ^ (2 * k) / (((2 * k)‼ : ℕ) : ℝ)) * (((2 * k)! : ℝ) *
            (τ⁻¹ * Real.exp (-ψ t)) * (lam / τ) ^ (2 * k) *
            ∑ m ∈ Finset.Icc 1 (2 * k), (1 / (m ! : ℝ)) *
              (∑ j ∈ Finset.Icc 1 (2 * k),
                |iteratedDeriv j ψ t| / (lam ^ j * (j ! : ℝ))) ^ m) :=
          mul_le_mul_of_nonneg_left hder (by positivity)
      _ = 2 * (σ ^ (2 * k) * (((2 * k)! : ℝ) / (((2 * k)‼ : ℕ) : ℝ)) * (lam / τ) ^ (2 * k)) *
            (Real.exp (-ψ t + ψ (t / 2)) * ∑ m ∈ Finset.Icc 1 (2 * k), (1 / (m ! : ℝ)) *
              (∑ j ∈ Finset.Icc 1 (2 * k), |iteratedDeriv j ψ t| / (lam ^ j * (j ! : ℝ))) ^ m) *
            locationTargetDensity ψ (2 * τ) y x := by
          rw [show τ⁻¹ * Real.exp (-ψ t) = 2 * Real.exp (-ψ t + ψ (t / 2)) *
              locationTargetDensity ψ (2 * τ) y x by rw [← locationTargetDensity_eq, hlink]]
          ring
      _ ≤ 2 * (σ ^ (2 * k) * (2 * (N : ℝ)) ^ (2 * k) * (lam / τ) ^ (2 * k)) *
            ((Real.exp 1) ^ (2 * k) * M₀) * locationTargetDensity ψ (2 * τ) y x := by gcongr
      _ = 2 * (2 * (N : ℝ) * Real.exp 1 * lam * σ / τ) ^ (2 * k) * M₀ *
            locationTargetDensity ψ (2 * τ) y x := by
          field_simp [hτ.ne']; ring
      _ ≤ 2 * (1 / 4 : ℝ) ^ k * M₀ * locationTargetDensity ψ (2 * τ) y x := by gcongr
  have h0d : ((0‼ : ℕ) : ℝ) = 1 := by exact_mod_cast (rfl : 0‼ = 1)
  have hS_le : truncSignedKernel N σ (locationTargetDensity ψ τ) y x ≤
      (4 * M₀) * locationTargetDensity ψ (2 * τ) y x := by
    rw [tsk_eq, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.mul_zero, iteratedDeriv_zero, h0d, div_one]
    have hshift : ∑ k ∈ Finset.range N, ((-1 : ℝ) ^ (k + 1) * σ ^ (2 * (k + 1)) /
          (((2 * (k + 1))‼ : ℕ) : ℝ)) *
          iteratedDeriv (2 * (k + 1)) (fun s ↦ locationTargetDensity ψ τ y s) x ≤
        ∑ k ∈ Finset.Icc 1 N, (σ ^ (2 * k) / (((2 * k)‼ : ℕ) : ℝ)) *
          |iteratedDeriv (2 * k) (fun s ↦ locationTargetDensity ψ τ y s) x| := by
      have heq_sum : ∑ k ∈ Finset.range N, ((-1 : ℝ) ^ (k + 1) * σ ^ (2 * (k + 1)) /
            (((2 * (k + 1))‼ : ℕ) : ℝ)) *
            iteratedDeriv (2 * (k + 1)) (fun s ↦ locationTargetDensity ψ τ y s) x =
          ∑ k ∈ Finset.Icc 1 N, ((-1 : ℝ) ^ k * σ ^ (2 * k) / (((2 * k)‼ : ℕ) : ℝ)) *
            iteratedDeriv (2 * k) (fun s ↦ locationTargetDensity ψ τ y s) x :=
        Finset.sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos k,
          by rw [Finset.mem_range] at hk; omega⟩) (fun _ _ _ _ h ↦ by omega) (fun k hk ↦
          ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
            by rw [Finset.mem_Icc] at hk; omega⟩) (fun _ _ ↦ rfl)
      rw [heq_sum]
      refine Finset.sum_le_sum fun k _ ↦ (le_abs_self _).trans_eq ?_
      rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (pow_nonneg hσ.le _), abs_of_nonneg (Nat.cast_nonneg _)]
    have hsum_tail : ∑ k ∈ Finset.Icc 1 N, (σ ^ (2 * k) / (((2 * k)‼ : ℕ) : ℝ)) *
          |iteratedDeriv (2 * k) (fun s ↦ locationTargetDensity ψ τ y s) x| ≤
        2 * M₀ * locationTargetDensity ψ (2 * τ) y x := by
      refine (Finset.sum_le_sum hk_bd).trans ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      calc 2 * (∑ k ∈ Finset.Icc 1 N, (1 / 4 : ℝ) ^ k) * M₀ * locationTargetDensity ψ (2 * τ) y x
          ≤ 2 * 1 * M₀ * locationTargetDensity ψ (2 * τ) y x := by
            gcongr; exact geom_Icc_four_le_one N
        _ = 2 * M₀ * locationTargetDensity ψ (2 * τ) y x := by ring
    have hlead : locationTargetDensity ψ τ y x ≤ 2 * M₀ * locationTargetDensity ψ (2 * τ) y x := by
      rw [hlink]; gcongr
    linarith
  exact max_le hS_le (by positivity)

/-- Pointwise TV guarantee for `rejKernel` from an explicit envelope bound `M₀ > 0`. -/
theorem probTvDist_rejKernel_locationTarget_le_of_bound {ψ : ℝ → ℝ} {cPsi : ℕ}
    {cTildePsi σ τ lam ε M₀ : ℝ} (hLog : LogDensityAssumptions ψ cPsi cTildePsi)
    (hσ : 0 < σ) (hlam : 0 < lam) (hε0 : 0 < ε) (hε1 : ε < 1) {N : ℕ}
    (hN_ge : constCB cPsi ≤ 2 * (N : ℝ) + 1)
    (hN_eps : (2 * Real.exp 1 * Real.log (3 * constCB cPsi / ε)) ^ (2 * (1 + cPsi)) ≤
      2 * (N : ℝ) + 1)
    (hτ_ge : 8 * Real.exp 1 * σ * max cTildePsi (lam * (N : ℝ)) ≤ τ)
    (hM₀ : 0 < M₀)
    (henv : ∀ k ∈ Set.Icc 1 (2 * N), ∀ t : ℝ, Real.exp (-ψ t + ψ (t / 2)) *
      (1 + (∑ j ∈ Finset.Icc 1 (2 * N),
        |iteratedDeriv j ψ t| / (lam ^ j * (j ! : ℝ))) ^ k) ≤ M₀)
    (y₀ : ℝ) (Titer : ℕ) (θ : ℝ) :
    probTvDist
        ((gaussianSourceMeasure σ θ).bind
          (rejKernel (locationProposalKernel ψ τ) (locationTargetDensity ψ (2 * τ))
            (truncSignedKernel N σ (locationTargetDensity ψ τ)) (4 * M₀) y₀ Titer))
        (locationTargetMeasure ψ τ θ) ≤
      Real.exp (-(Titer : ℝ) / (4 * M₀)) + ε / 3 + 4 * truncErr ψ (2 * N) lam := by
  have hτ_pos : 0 < τ := lt_of_lt_of_le (mul_pos (by positivity)
    (lt_of_lt_of_le hLog.cTildePos (le_max_left _ _))) hτ_ge
  have hτ_lam : 8 * Real.exp 1 * lam * σ * (N : ℝ) ≤ τ := by
    rw [show 8 * Real.exp 1 * lam * σ * (N : ℝ) = 8 * Real.exp 1 * σ * (lam * (N : ℝ)) by ring]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)).trans hτ_ge
  have hN1 : 1 ≤ N := by
    have h3 := three_lt_constCB cPsi
    have h1 : (1 : ℝ) < (N : ℝ) := by linarith
    exact Nat.le_of_lt (by exact_mod_cast h1)
  let S := truncSignedKernel N σ (locationTargetDensity ψ τ)
  let D := locationProposalKernel ψ τ
  let d := locationTargetDensity ψ (2 * τ)
  let ν := (gaussianSourceMeasure σ θ).bind (truncMarkovKernel N σ (locationTargetDensity ψ τ))
  have hν_prob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_bind
      (truncMarkovKernel N σ (locationTargetDensity ψ τ)).measurable.aemeasurable
      (ae_of_all _ fun _ ↦ IsMarkovKernel.isProbabilityMeasure _)
  have hltm_prob : IsProbabilityMeasure (locationTargetMeasure ψ τ θ) :=
    isProbabilityMeasure_locationTargetMeasure hτ_pos hLog.integrableExp hLog.integralExpEqOne θ
  have htri := probTvDist_triangle
    ((gaussianSourceMeasure σ θ).bind (rejKernel D d S (4 * M₀) y₀ Titer))
    ν (locationTargetMeasure ψ τ θ)
  have hhd_meas : Measurable (Function.uncurry d) :=
    measurable_uncurry_locationTargetDensity hLog.smooth.continuous.measurable (2 * τ)
  have hS_meas : Measurable (Function.uncurry S) := measurable_uncurry_truncSignedKernel N σ
    (measurable_uncurry_locationTargetDensity hLog.smooth.continuous.measurable τ)
    (targetRegularity_locationTarget hLog hσ hτ_pos).smooth
  have hrej_le : probTvDist
      ((gaussianSourceMeasure σ θ).bind (rejKernel D d S (4 * M₀) y₀ Titer)) ν ≤
      Real.exp (-(Titer : ℝ) / (4 * M₀)) := by
    have h1 := probTvDist_bind_rejKernel_le_exp D hhd_meas hS_meas
      (fun x ↦ locationProposalKernel_apply hτ_pos hLog.smooth.continuous.measurable
        hLog.integrableExp hLog.integralExpEqOne x)
      (fun x y ↦ locationTargetDensity_nonneg (by positivity) y x)
      (fun x ↦ integrable_locationTargetDensity (by positivity) hLog.integrableExp x)
      (fun x ↦ integral_locationTargetDensity (by positivity) hLog.integralExpEqOne x)
      (M := 4 * M₀) (c := 1) (by positivity) zero_le_one
      (locationTarget_envelope_bound hLog hσ hτ_pos hlam hN1 hτ_lam hM₀ henv)
      (fun x ↦ (jordanMass_locationTarget_bound hLog hσ hτ_pos hlam hτ_lam x).2.2.1)
      hσ θ y₀ Titer
    simpa [ν, tmk_eq, mul_one] using h1
  have hprob_Q : ∀ θ' : ℝ, IsProbabilityMeasure (locationTargetMeasure ψ τ θ') := fun θ' ↦
    isProbabilityMeasure_locationTargetMeasure hτ_pos hLog.integrableExp hLog.integralExpEqOne θ'
  have hbdd_m : BddAbove ((fun θ' : ℝ ↦ markovDeficiencyAt σ
      (truncMarkovKernel N σ (locationTargetDensity ψ τ))
      (locationTargetMeasure ψ τ) θ') '' Set.univ) := ⟨1, by
    rintro _ ⟨θ', _, rfl⟩
    have : IsProbabilityMeasure (locationTargetMeasure ψ τ θ') := hprob_Q θ'
    have : IsProbabilityMeasure ((gaussianSourceMeasure σ θ').bind
        (truncMarkovKernel N σ (locationTargetDensity ψ τ))) :=
      isProbabilityMeasure_bind
        (truncMarkovKernel N σ (locationTargetDensity ψ τ)).measurable.aemeasurable
        (ae_of_all _ fun _ ↦ IsMarkovKernel.isProbabilityMeasure _)
    exact probTvDist_le_one _ _⟩
  have hpart1 : probTvDist ν (locationTargetMeasure ψ τ θ) ≤
      constCB cPsi *
          Real.exp (-(2 * Real.exp 1)⁻¹ * (2 * (N : ℝ) + 1) ^ ((2 * (1 + (cPsi : ℝ)))⁻¹)) +
        4 * truncErr ψ (2 * N) lam :=
    (le_csSup hbdd_m ⟨θ, Set.mem_univ θ, rfl⟩).trans
      (thm_non_gaussian_part1 hLog hσ hlam hN_ge hτ_ge)
  have hlog_pos : 0 < Real.log (3 * constCB cPsi / ε) := Real.log_pos (by
    have h3 := three_lt_constCB cPsi
    rw [one_lt_div hε0]; linarith)
  have hpow_le : 2 * Real.exp 1 * Real.log (3 * constCB cPsi / ε) ≤
      (2 * (N : ℝ) + 1) ^ ((2 * (1 + (cPsi : ℝ)))⁻¹) := by
    have hr := Real.rpow_le_rpow (by positivity) hN_eps
      (by positivity : (0 : ℝ) ≤ (2 * (1 + (cPsi : ℝ)))⁻¹)
    have hpw := Real.pow_rpow_inv_natCast (by positivity : 0 ≤ 2 * Real.exp 1 *
      Real.log (3 * constCB cPsi / ε)) (by omega : 2 * (1 + cPsi) ≠ 0)
    push_cast at hpw
    rwa [hpw] at hr
  have heps_le : constCB cPsi *
      Real.exp (-(2 * Real.exp 1)⁻¹ * (2 * (N : ℝ) + 1) ^ ((2 * (1 + (cPsi : ℝ)))⁻¹)) ≤ ε / 3 := by
    have hneg : -(2 * Real.exp 1)⁻¹ * (2 * (N : ℝ) + 1) ^ ((2 * (1 + (cPsi : ℝ)))⁻¹) ≤
        -Real.log (3 * constCB cPsi / ε) := by
      have hm := mul_le_mul_of_nonneg_left hpow_le (by positivity : 0 ≤ (2 * Real.exp 1)⁻¹)
      rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at hm
      linarith
    calc constCB cPsi *
          Real.exp (-(2 * Real.exp 1)⁻¹ * (2 * (N : ℝ) + 1) ^ ((2 * (1 + (cPsi : ℝ)))⁻¹))
        ≤ constCB cPsi * Real.exp (-Real.log (3 * constCB cPsi / ε)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg) (constCB_pos cPsi).le
      _ = constCB cPsi * (3 * constCB cPsi / ε)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log (div_pos (mul_pos (by norm_num) (constCB_pos cPsi)) hε0)]
      _ = ε / 3 := by field_simp [(constCB_pos cPsi).ne', hε0.ne']
  linarith [htri, hrej_le, hpart1, heps_le]

/-- Theorem 1, Part (b) (explicit envelope parameter `M₀ > 0`):
uniform TV guarantee over `θ ∈ ℝ` for the finite-horizon rejection-sampling kernel. -/
theorem thm_non_gaussian_part2_of_bound {ψ : ℝ → ℝ} {cPsi : ℕ} {cTildePsi σ τ lam ε M₀ : ℝ}
    (hLog : LogDensityAssumptions ψ cPsi cTildePsi) (hσ : 0 < σ) (hlam : 0 < lam)
    (hε0 : 0 < ε) (hε1 : ε < 1) {N : ℕ} (hN_ge : constCB cPsi ≤ 2 * (N : ℝ) + 1)
    (hN_eps : (2 * Real.exp 1 * Real.log (3 * constCB cPsi / ε)) ^ (2 * (1 + cPsi)) ≤
      2 * (N : ℝ) + 1)
    (hτ_ge : 8 * Real.exp 1 * σ * max cTildePsi (lam * (N : ℝ)) ≤ τ) (hM₀ : 0 < M₀)
    (henv : ∀ k ∈ Set.Icc 1 (2 * N), ∀ t : ℝ, Real.exp (-ψ t + ψ (t / 2)) *
      (1 + (∑ j ∈ Finset.Icc 1 (2 * N),
        |iteratedDeriv j ψ t| / (lam ^ j * (j ! : ℝ))) ^ k) ≤ M₀)
    (y₀ : ℝ) (Titer : ℕ) :
    sSup ((fun θ : ℝ ↦ probTvDist
        ((gaussianSourceMeasure σ θ).bind
          (rejKernel (locationProposalKernel ψ τ) (locationTargetDensity ψ (2 * τ))
            (truncSignedKernel N σ (locationTargetDensity ψ τ)) (4 * M₀) y₀ Titer))
        (locationTargetMeasure ψ τ θ)) '' Set.univ) ≤
      Real.exp (-(Titer : ℝ) / (4 * M₀)) + ε / 3 + 4 * truncErr ψ (2 * N) lam := by
  have hnn : 0 ≤ Real.exp (-(Titer : ℝ) / (4 * M₀)) + ε / 3 + 4 * truncErr ψ (2 * N) lam := by
    have := truncErr_nonneg ψ (2 * N) hlam.le; positivity
  refine Real.sSup_le ?_ hnn
  rintro _ ⟨θ, _, rfl⟩
  exact probTvDist_rejKernel_locationTarget_le_of_bound hLog hσ hlam hε0 hε1 hN_ge hN_eps hτ_ge
    hM₀ henv y₀ Titer θ

/-- Pointwise TV guarantee for `rejKernel` with canonical `envBound ψ (2 * N) lam`,
assuming boundedness of the defining supremum. -/
theorem probTvDist_rejKernel_locationTarget_le {ψ : ℝ → ℝ} {cPsi : ℕ} {cTildePsi σ τ lam ε : ℝ}
    (hLog : LogDensityAssumptions ψ cPsi cTildePsi) (hσ : 0 < σ) (hlam : 0 < lam)
    (hε0 : 0 < ε) (hε1 : ε < 1) {N : ℕ} (hN_ge : constCB cPsi ≤ 2 * (N : ℝ) + 1)
    (hN_eps : (2 * Real.exp 1 * Real.log (3 * constCB cPsi / ε)) ^ (2 * (1 + cPsi)) ≤
      2 * (N : ℝ) + 1)
    (hτ_ge : 8 * Real.exp 1 * σ * max cTildePsi (lam * (N : ℝ)) ≤ τ)
    (hbdd : BddAbove ((fun p : ℕ × ℝ ↦ Real.exp (-ψ p.2 + ψ (p.2 / 2)) *
      (1 + (∑ j ∈ Finset.Icc 1 (2 * N),
        |iteratedDeriv j ψ p.2| / (lam ^ j * (j ! : ℝ))) ^ p.1)) ''
      (Set.Icc 1 (2 * N) ×ˢ Set.univ)))
    (y₀ : ℝ) (Titer : ℕ) (θ : ℝ) :
    probTvDist
        ((gaussianSourceMeasure σ θ).bind
          (rejKernel (locationProposalKernel ψ τ) (locationTargetDensity ψ (2 * τ))
            (truncSignedKernel N σ (locationTargetDensity ψ τ))
            (4 * envBound ψ (2 * N) lam) y₀ Titer))
        (locationTargetMeasure ψ τ θ) ≤
      Real.exp (-(Titer : ℝ) / (4 * envBound ψ (2 * N) lam)) + ε / 3 +
        4 * truncErr ψ (2 * N) lam := by
  have h2N : 1 ≤ 2 * N := by
    have h3 := three_lt_constCB cPsi
    have h1 : (1 : ℝ) < (N : ℝ) := by linarith
    have hN1 : 1 ≤ N := Nat.le_of_lt (by exact_mod_cast h1)
    omega
  have hM1 : 1 ≤ envBound ψ (2 * N) lam := one_le_envBound h2N hlam.le hbdd
  exact probTvDist_rejKernel_locationTarget_le_of_bound hLog hσ hlam hε0 hε1 hN_ge hN_eps hτ_ge
    (lt_of_lt_of_le zero_lt_one hM1) (fun k hk t ↦ le_envBound hbdd hk t) y₀ Titer θ

/-- Theorem 1, Part (b): uniform TV guarantee over `θ ∈ ℝ` for the
finite-horizon rejection-sampling reduction using `envBound ψ (2 * N) lam` (assuming finiteness of
the envelope supremum). -/
theorem thm_non_gaussian_part2 {ψ : ℝ → ℝ} {cPsi : ℕ} {cTildePsi σ τ lam ε : ℝ}
    (hLog : LogDensityAssumptions ψ cPsi cTildePsi) (hσ : 0 < σ) (hlam : 0 < lam)
    (hε0 : 0 < ε) (hε1 : ε < 1) {N : ℕ} (hN_ge : constCB cPsi ≤ 2 * (N : ℝ) + 1)
    (hN_eps : (2 * Real.exp 1 * Real.log (3 * constCB cPsi / ε)) ^ (2 * (1 + cPsi)) ≤
      2 * (N : ℝ) + 1)
    (hτ_ge : 8 * Real.exp 1 * σ * max cTildePsi (lam * (N : ℝ)) ≤ τ)
    (hbdd : BddAbove ((fun p : ℕ × ℝ ↦ Real.exp (-ψ p.2 + ψ (p.2 / 2)) *
      (1 + (∑ j ∈ Finset.Icc 1 (2 * N),
        |iteratedDeriv j ψ p.2| / (lam ^ j * (j ! : ℝ))) ^ p.1)) ''
      (Set.Icc 1 (2 * N) ×ˢ Set.univ)))
    (y₀ : ℝ) (Titer : ℕ) :
    sSup ((fun θ : ℝ ↦ probTvDist
        ((gaussianSourceMeasure σ θ).bind
          (rejKernel (locationProposalKernel ψ τ) (locationTargetDensity ψ (2 * τ))
            (truncSignedKernel N σ (locationTargetDensity ψ τ))
            (4 * envBound ψ (2 * N) lam) y₀ Titer))
        (locationTargetMeasure ψ τ θ)) '' Set.univ) ≤
      Real.exp (-(Titer : ℝ) / (4 * envBound ψ (2 * N) lam)) + ε / 3 +
        4 * truncErr ψ (2 * N) lam := by
  have h2N : 1 ≤ 2 * N := by
    have h3 := three_lt_constCB cPsi
    have h1 : (1 : ℝ) < (N : ℝ) := by linarith
    have hN1 : 1 ≤ N := Nat.le_of_lt (by exact_mod_cast h1)
    omega
  have hM1 : 1 ≤ envBound ψ (2 * N) lam := one_le_envBound h2N hlam.le hbdd
  exact thm_non_gaussian_part2_of_bound hLog hσ hlam hε0 hε1 hN_ge hN_eps hτ_ge
    (lt_of_lt_of_le zero_lt_one hM1) (fun k hk t ↦ le_envBound hbdd hk t) y₀ Titer

end Papers.arxiv_2510_07250
