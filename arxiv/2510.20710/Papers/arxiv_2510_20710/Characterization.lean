module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Şahsene Altınkaya, Sibel Yalçın,
   "On the inclusion properties for harmonic error functions", arXiv:2510.20710,
   https://arxiv.org/abs/2510.20710. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20710.Sufficiency

import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Necessary and Sufficient Coefficient Characterization (Theorem 2)

This module formalizes Theorem 2 from Section 2 of Altınkaya and Yalçın, *On the inclusion
properties for harmonic error functions* (`arXiv:2510.20710`): a function $f$ having the
alternating-sign form `(x)` belongs to $\mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$
if and only if it satisfies the coefficient inequality `(2'1)`.

## Main declarations

* `Papers.arxiv_2510_20710.isInClassESHBar_iff_coeffSumLeTwo`: Theorem 2, showing
  `IsInClassESHBar k lam γ f ↔ CoeffSumLeTwo k lam γ f` for $0 \le \gamma < 1$ and any $f$
  satisfying `HasAlternatingForm f`.

## Source correspondence

Corresponds to Theorem 2 of `SA_SY_2023_Harmonik.tex`
(`arXiv:2510.20710`).

## Formalization Notes

None for the statement of Theorem 2, which holds in full generality for all
$k, \lambda \in \mathbb{N}_0$ and $0 \le \gamma < 1$. The proof rigorously establishes positivity
of the real-axis denominator $D(r)$ on $[0, 1)$ via the comparison $N(r) \le (1-\gamma) D(r)$
before passing to the radial limit $r \to 1^-$.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_20710

open Filter Metric Set Topology
open scoped ComplexConjugate ENNReal Nat NNReal

section Theorem2

private lemma summable_erOpWeight_mul_pow {k lam : ℕ} {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (p : ℕ) :
    Summable (fun m : ℕ ↦
      ((m + 1 : ℕ) : ℝ) ^ p * erOpWeight k lam (m + 1) *
        ‖Complex.taylorCoeffZero h (m + 1)‖ * ρ ^ m) := by
  have hρ_ball : ((ρ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hρ0]
    exact hρ1
  have hprod := Complex.differentiableOn_hadamardProd hh
    differentiable_normErrorFunc.differentiableOn
  by_cases hρz : ρ = 0
  · subst hρz
    refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
    have hm0 : m ≠ 0 := Finset.notMem_singleton.mp hm
    simp [zero_pow hm0]
  · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hρz)
    have hs := (summable_norm_alShaqsiDarusAnalytic (k + p) lam hprod hρ_ball).comp_injective
      (add_left_injective 1)
    refine (hs.mul_left ρ⁻¹).of_nonneg_of_le (fun m ↦ ?_) fun m ↦ ?_
    · have hw := erOpWeight_nonneg k lam (m + 1)
      positivity
    · have hcoeff :
          Complex.taylorCoeffZero (Complex.hadamardProd h normErrorFunc) (m + 1) =
            Complex.taylorCoeffZero h (m + 1) * normErrorCoeff (m + 1) := by
        rw [Complex.taylorCoeffZero_hadamardProd hh
          differentiable_normErrorFunc.differentiableOn (m + 1), taylorCoeffZero_normErrorFunc]
      have hfac : ‖alShaqsiDarusFactor (k + p) lam (m + 1) *
          Complex.taylorCoeffZero (Complex.hadamardProd h normErrorFunc) (m + 1) *
          ((ρ : ℝ) : ℂ) ^ (m + 1)‖ =
          ((m + 1 : ℕ) : ℝ) ^ p * erOpWeight k lam (m + 1) *
            ‖Complex.taylorCoeffZero h (m + 1)‖ * (ρ ^ m * ρ) := by
        rw [hcoeff]
        have hmul : alShaqsiDarusFactor (k + p) lam (m + 1) *
            (Complex.taylorCoeffZero h (m + 1) * normErrorCoeff (m + 1)) * ((ρ : ℝ) : ℂ) ^ (m + 1) =
            (((m + 1 : ℕ) : ℂ) ^ p) *
              (alShaqsiDarusFactor k lam (m + 1) * normErrorCoeff (m + 1)) *
              Complex.taylorCoeffZero h (m + 1) * ((ρ : ℝ) : ℂ) ^ (m + 1) := by
          rw [alShaqsiDarusFactor_succ, alShaqsiDarusFactor_succ, pow_add]
          ring
        rw [hmul, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast,
          norm_alShaqsiDarusFactor_mul_normErrorCoeff, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hρ0, pow_succ]
      change _ ≤ ρ⁻¹ * ‖alShaqsiDarusFactor (k + p) lam (m + 1) *
        Complex.taylorCoeffZero (Complex.hadamardProd h normErrorFunc) (m + 1) *
        ((ρ : ℝ) : ℂ) ^ (m + 1)‖
      rw [hfac]
      have hcancel : ρ⁻¹ * (((m + 1 : ℕ) : ℝ) ^ p * erOpWeight k lam (m + 1) *
          ‖Complex.taylorCoeffZero h (m + 1)‖ * (ρ ^ m * ρ)) =
          ((m + 1 : ℕ) : ℝ) ^ p * erOpWeight k lam (m + 1) *
            ‖Complex.taylorCoeffZero h (m + 1)‖ * ρ ^ m := by
        field_simp [hρ_pos.ne']
      exact hcancel.ge

/-- Theorem 2: a function $f$ of alternating form `(x)` belongs to
$\mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$ if and only if condition `(2'1)`
holds. -/
theorem isInClassESHBar_iff_coeffSumLeTwo {k lam : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {f : ℂ → ℂ} (halt : HasAlternatingForm f) :
    IsInClassESHBar k lam γ f ↔ CoeffSumLeTwo k lam γ f := by
  have hf : IsInClassH f := halt.1
  constructor
  · intro hbar
    have hesh : IsInClassESH k lam γ f := hbar.2
    have hA_alt : ∀ m : ℕ, harmonicCoeffA f (m + 2) =
        (((-1 : ℝ) ^ (m + 2) * ‖harmonicCoeffA f (m + 2)‖ : ℝ) : ℂ) := halt.2.1
    have hB_alt : ∀ m : ℕ, harmonicCoeffB f (m + 1) =
        (((-1 : ℝ) ^ m * ‖harmonicCoeffB f (m + 1)‖ : ℝ) : ℂ) := halt.2.2
    have hh_diff := hf.isNormalizedAnalytic_analyticPart.differentiableOn
    have hg_diff := hf.differentiableOn_coanalyticPart
    let uA : ℕ → ℝ → ℝ := fun m r ↦
      erOpWeight k lam (m + 2) * ‖harmonicCoeffA f (m + 2)‖ * r ^ (m + 1)
    let uB : ℕ → ℝ → ℝ := fun m r ↦
      erOpWeight k lam (m + 1) * ‖harmonicCoeffB f (m + 1)‖ * r ^ m
    let vA : ℕ → ℝ → ℝ := fun m r ↦
      erOpWeight k lam (m + 2) * (((m + 2 : ℕ) : ℝ) - γ) *
        ‖harmonicCoeffA f (m + 2)‖ * r ^ (m + 1)
    let vB : ℕ → ℝ → ℝ := fun m r ↦
      erOpWeight k lam (m + 1) * (((m + 1 : ℕ) : ℝ) + γ) *
        ‖harmonicCoeffB f (m + 1)‖ * r ^ m
    let D : ℝ → ℝ := fun r ↦ 1 - (∑' m, uA m r) + ∑' m, uB m r
    let N : ℝ → ℝ := fun r ↦ (1 - γ) - (∑' m, vA m r) - ∑' m, vB m r
    have hsumm_uA : ∀ {r : ℝ}, 0 ≤ r → r < 1 → Summable (fun m ↦ uA m r) := by
      intro r hr0 hr1
      have hs := (summable_nat_add_iff 1).mpr (summable_erOpWeight_mul_pow (k := k) (lam := lam)
        hh_diff hr0 hr1 0)
      refine hs.congr fun m ↦ ?_
      simp [uA, harmonicCoeffA_def, Nat.add_assoc]
    have hsumm_uB : ∀ {r : ℝ}, 0 ≤ r → r < 1 → Summable (fun m ↦ uB m r) := by
      intro r hr0 hr1
      have hs := summable_erOpWeight_mul_pow (k := k) (lam := lam) hg_diff hr0 hr1 0
      refine hs.congr fun m ↦ ?_
      simp [uB, harmonicCoeffB_def]
    have hsumm_vA : ∀ {r : ℝ}, 0 ≤ r → r < 1 → Summable (fun m ↦ vA m r) := by
      intro r hr0 hr1
      have hs1 := (summable_nat_add_iff 1).mpr (summable_erOpWeight_mul_pow (k := k) (lam := lam)
        hh_diff hr0 hr1 1)
      refine hs1.of_nonneg_of_le (fun m ↦ ?_) fun m ↦ ?_
      · dsimp only [vA]
        have hpos : 0 ≤ ((m + 2 : ℕ) : ℝ) - γ := by push_cast; linarith
        have hw := erOpWeight_nonneg k lam (m + 2)
        positivity
      · dsimp only [vA]
        simp only [pow_one, harmonicCoeffA_def]
        have hle' : ((m + 2 : ℕ) : ℝ) - γ ≤ ((m + 2 : ℕ) : ℝ) := by linarith
        have hw := erOpWeight_nonneg k lam (m + 2)
        have hpow := pow_nonneg hr0 (m + 1)
        have h1 : erOpWeight k lam (m + 2) * (((m + 2 : ℕ) : ℝ) - γ) *
            ‖Complex.taylorCoeffZero (analyticPart f) (m + 2)‖ * r ^ (m + 1) ≤
            erOpWeight k lam (m + 2) * ((m + 2 : ℕ) : ℝ) *
            ‖Complex.taylorCoeffZero (analyticPart f) (m + 2)‖ * r ^ (m + 1) := by gcongr
        simpa [Nat.add_assoc, mul_comm, mul_left_comm, mul_assoc] using h1
    have hsumm_vB : ∀ {r : ℝ}, 0 ≤ r → r < 1 → Summable (fun m ↦ vB m r) := by
      intro r hr0 hr1
      have hs1 := summable_erOpWeight_mul_pow (k := k) (lam := lam) hg_diff hr0 hr1 1
      refine (hs1.mul_left 2).of_nonneg_of_le (fun m ↦ ?_) fun m ↦ ?_
      · dsimp only [vB]
        have hpos : 0 ≤ ((m + 1 : ℕ) : ℝ) + γ := by push_cast; linarith
        have hw := erOpWeight_nonneg k lam (m + 1)
        positivity
      · dsimp only [vB]
        simp only [pow_one, harmonicCoeffB_def]
        have hle' : ((m + 1 : ℕ) : ℝ) + γ ≤ 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hw := erOpWeight_nonneg k lam (m + 1)
        have hpow := pow_nonneg hr0 m
        have h1 : erOpWeight k lam (m + 1) * (((m + 1 : ℕ) : ℝ) + γ) *
            ‖Complex.taylorCoeffZero (coanalyticPart f) (m + 1)‖ * r ^ m ≤
            erOpWeight k lam (m + 1) * (2 * ((m + 1 : ℕ) : ℝ)) *
            ‖Complex.taylorCoeffZero (coanalyticPart f) (m + 1)‖ * r ^ m := by gcongr
        simpa [mul_comm, mul_left_comm, mul_assoc] using h1
    have hcont_D : ∀ {ρ : ℝ}, 0 ≤ ρ → ρ < 1 → ContinuousOn D (Set.Icc 0 ρ) := by
      intro ρ hρ0 hρ1
      have hcuA : ContinuousOn (fun r ↦ ∑' m, uA m r) (Set.Icc 0 ρ) := by
        refine continuousOn_tsum
          (fun m ↦ (continuous_const.mul (continuous_pow (m + 1))).continuousOn)
          (hsumm_uA hρ0 hρ1) fun m r hr ↦ ?_
        rw [Real.norm_of_nonneg (by
          dsimp only [uA]; exact mul_nonneg (mul_nonneg (erOpWeight_nonneg _ _ _) (norm_nonneg _))
            (pow_nonneg hr.1 _))]
        dsimp only [uA]
        gcongr
        · exact mul_nonneg (erOpWeight_nonneg _ _ _) (norm_nonneg _)
        · exact hr.1
        · exact hr.2
      have hcuB : ContinuousOn (fun r ↦ ∑' m, uB m r) (Set.Icc 0 ρ) := by
        refine continuousOn_tsum (fun m ↦ (continuous_const.mul (continuous_pow m)).continuousOn)
          (hsumm_uB hρ0 hρ1) fun m r hr ↦ ?_
        rw [Real.norm_of_nonneg (by
          dsimp only [uB]; exact mul_nonneg (mul_nonneg (erOpWeight_nonneg _ _ _) (norm_nonneg _))
            (pow_nonneg hr.1 _))]
        dsimp only [uB]
        gcongr
        · exact mul_nonneg (erOpWeight_nonneg _ _ _) (norm_nonneg _)
        · exact hr.1
        · exact hr.2
      exact (continuousOn_const.sub hcuA).add hcuB
    have hcont_N : ∀ {ρ : ℝ}, 0 ≤ ρ → ρ < 1 → ContinuousOn N (Set.Icc 0 ρ) := by
      intro ρ hρ0 hρ1
      have hcvA : ContinuousOn (fun r ↦ ∑' m, vA m r) (Set.Icc 0 ρ) := by
        refine continuousOn_tsum
          (fun m ↦ (continuous_const.mul (continuous_pow (m + 1))).continuousOn)
          (hsumm_vA hρ0 hρ1) fun m r hr ↦ ?_
        have hpos : 0 ≤ ((m + 2 : ℕ) : ℝ) - γ := by push_cast; linarith
        rw [Real.norm_of_nonneg (by
          dsimp only [vA]
          have hw := erOpWeight_nonneg k lam (m + 2)
          have hr1 := hr.1
          positivity)]
        dsimp only [vA]
        have hw := erOpWeight_nonneg k lam (m + 2)
        gcongr
        · exact hr.1
        · exact hr.2
      have hcvB : ContinuousOn (fun r ↦ ∑' m, vB m r) (Set.Icc 0 ρ) := by
        refine continuousOn_tsum (fun m ↦ (continuous_const.mul (continuous_pow m)).continuousOn)
          (hsumm_vB hρ0 hρ1) fun m r hr ↦ ?_
        have hpos : 0 ≤ ((m + 1 : ℕ) : ℝ) + γ := by push_cast; linarith
        rw [Real.norm_of_nonneg (by
          dsimp only [vB]
          have hw := erOpWeight_nonneg k lam (m + 1)
          have hr1 := hr.1
          positivity)]
        dsimp only [vB]
        have hw := erOpWeight_nonneg k lam (m + 1)
        gcongr
        · exact hr.1
        · exact hr.2
      exact (continuousOn_const.sub hcvA).sub hcvB
    -- Evaluation of `alShaqsiDarusErF` and `harmonicStarlikeRatio` on `(0, 1)`
    have hreal_eval : ∀ {r : ℝ}, 0 < r → r < 1 →
        alShaqsiDarusErF k lam f (r : ℂ) = ((r * D r : ℝ) : ℂ) ∧
        ((r : ℂ) * Complex.planarWirtingerDeriv (alShaqsiDarusErF k lam f) (r : ℂ) -
          starRingEnd ℂ (r : ℂ) *
            Complex.planarWirtingerDerivBar (alShaqsiDarusErF k lam f) (r : ℂ) -
          (γ : ℂ) * alShaqsiDarusErF k lam f (r : ℂ)) = ((r * N r : ℝ) : ℂ) := by
      intro r hr0 hr1
      have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        exact hr1
      have hSh := hasSum_alShaqsiDarusErAnalytic k lam hh_diff hr_ball
      have hSg := hasSum_alShaqsiDarusErAnalytic k lam hg_diff hr_ball
      have hDh := (hasSum_deriv_alShaqsiDarusErAnalytic k lam hh_diff hr_ball).mul_left (r : ℂ)
      have hDg := (hasSum_deriv_alShaqsiDarusErAnalytic k lam hg_diff hr_ball).mul_left (r : ℂ)
      have hSh_eq : alShaqsiDarusErAnalytic k lam (analyticPart f) (r : ℂ) =
          (((r : ℝ) * (1 - ∑' m, uA m r) : ℝ) : ℂ) := by
        have hshift := (hasSum_nat_add_iff' (f := fun m ↦
          alShaqsiDarusFactor k lam (m + 1) * normErrorCoeff (m + 1) *
            Complex.taylorCoeffZero (analyticPart f) (m + 1) * (r : ℂ) ^ (m + 1)) 1).mpr hSh
        rw [Finset.sum_range_one] at hshift
        have h0 : alShaqsiDarusFactor k lam 1 * normErrorCoeff 1 *
            Complex.taylorCoeffZero (analyticPart f) 1 * (r : ℂ) ^ 1 = (r : ℂ) := by
          rw [← harmonicCoeffA_def, alShaqsiDarusFactor_one, normErrorCoeff_one,
            hf.harmonicCoeffA_one]
          simp
        rw [h0] at hshift
        have hterm : ∀ m : ℕ,
            ((-(r * uA m r) : ℝ) : ℂ) =
              alShaqsiDarusFactor k lam (m + 2) * normErrorCoeff (m + 2) *
                Complex.taylorCoeffZero (analyticPart f) (m + 2) * (r : ℂ) ^ (m + 2) := by
          intro m
          rw [← harmonicCoeffA_def, show m + 2 = (m + 1) + 1 from rfl,
            alShaqsiDarusFactor_mul_normErrorCoeff, show (m + 1) + 1 = m + 2 from rfl, hA_alt m]
          dsimp only [uA]
          have hsign : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 2) = -1 := by
            rw [← pow_add, show (m + 1) + (m + 2) = 2 * (m + 1) + 1 by omega, pow_succ, pow_mul]
            norm_num
          have hreal : -(r * (erOpWeight k lam (m + 2) * ‖harmonicCoeffA f (m + 2)‖ *
              r ^ (m + 1))) =
              ((-1 : ℝ) ^ (m + 1) * erOpWeight k lam (m + 2)) *
                ((-1 : ℝ) ^ (m + 2) * ‖harmonicCoeffA f (m + 2)‖) * r ^ (m + 2) := by
            rw [pow_succ' r (m + 1)]
            calc
              -(r * (erOpWeight k lam (m + 2) * ‖harmonicCoeffA f (m + 2)‖ * r ^ (m + 1)))
                  = (-1 : ℝ) * (erOpWeight k lam (m + 2) * ‖harmonicCoeffA f (m + 2)‖ *
                      (r * r ^ (m + 1))) := by ring
              _ = ((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 2)) *
                    (erOpWeight k lam (m + 2) * ‖harmonicCoeffA f (m + 2)‖ *
                      (r * r ^ (m + 1))) := by rw [hsign]
              _ = ((-1 : ℝ) ^ (m + 1) * erOpWeight k lam (m + 2)) *
                    ((-1 : ℝ) ^ (m + 2) * ‖harmonicCoeffA f (m + 2)‖) *
                    (r * r ^ (m + 1)) := by ring
          exact_mod_cast hreal
        have hsum_neg : HasSum (fun m ↦ ((-(r * uA m r) : ℝ) : ℂ))
            (((-(r * ∑' m, uA m r) : ℝ) : ℂ)) :=
          ((hsumm_uA hr0.le hr1).hasSum.mul_left r).neg.map
            Complex.ofRealHom.toAddMonoidHom Complex.continuous_ofReal
        have huniq := (hshift.congr_fun hterm).unique hsum_neg
        have hEq : alShaqsiDarusErAnalytic k lam (analyticPart f) (r : ℂ) =
            (r : ℂ) + (((-(r * ∑' m, uA m r) : ℝ) : ℂ)) := eq_add_of_sub_eq' huniq
        rw [hEq]
        push_cast
        ring
      have hSg_eq : alShaqsiDarusErAnalytic k lam (coanalyticPart f) (r : ℂ) =
          (((r : ℝ) * (∑' m, uB m r) : ℝ) : ℂ) := by
        have hterm : ∀ m : ℕ,
            (((r * uB m r) : ℝ) : ℂ) =
              alShaqsiDarusFactor k lam (m + 1) * normErrorCoeff (m + 1) *
                Complex.taylorCoeffZero (coanalyticPart f) (m + 1) * (r : ℂ) ^ (m + 1) := by
          intro m
          rw [← harmonicCoeffB_def, alShaqsiDarusFactor_mul_normErrorCoeff, hB_alt m]
          dsimp only [uB]
          have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
            rw [← pow_add, show m + m = 2 * m by omega, pow_mul]
            norm_num
          have hreal : r * (erOpWeight k lam (m + 1) * ‖harmonicCoeffB f (m + 1)‖ * r ^ m) =
              ((-1 : ℝ) ^ m * erOpWeight k lam (m + 1)) *
                ((-1 : ℝ) ^ m * ‖harmonicCoeffB f (m + 1)‖) * r ^ (m + 1) := by
            rw [pow_succ']
            calc
              r * (erOpWeight k lam (m + 1) * ‖harmonicCoeffB f (m + 1)‖ * r ^ m)
                  = (1 : ℝ) * (erOpWeight k lam (m + 1) * ‖harmonicCoeffB f (m + 1)‖ *
                      (r * r ^ m)) := by ring
              _ = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) *
                    (erOpWeight k lam (m + 1) * ‖harmonicCoeffB f (m + 1)‖ *
                      (r * r ^ m)) := by rw [hsign]
              _ = ((-1 : ℝ) ^ m * erOpWeight k lam (m + 1)) *
                    ((-1 : ℝ) ^ m * ‖harmonicCoeffB f (m + 1)‖) * (r * r ^ m) := by ring
          exact_mod_cast hreal
        have hsum_pos : HasSum (fun m ↦ (((r * uB m r) : ℝ) : ℂ))
            ((((r * ∑' m, uB m r) : ℝ) : ℂ)) :=
          ((hsumm_uB hr0.le hr1).hasSum.mul_left r).map
            Complex.ofRealHom.toAddMonoidHom Complex.continuous_ofReal
        exact (hSg.congr_fun hterm).unique hsum_pos
      have hF_real : alShaqsiDarusErF k lam f (r : ℂ) = ((r * D r : ℝ) : ℂ) := by
        rw [alShaqsiDarusErF_apply, hSh_eq, hSg_eq, Complex.conj_ofReal]
        dsimp only [D]
        push_cast
        ring
      refine ⟨hF_real, ?_⟩
      have hDh_eq : (r : ℂ) * deriv (alShaqsiDarusErAnalytic k lam (analyticPart f)) (r : ℂ) -
          (γ : ℂ) * alShaqsiDarusErAnalytic k lam (analyticPart f) (r : ℂ) =
          (((r * ((1 - γ) - ∑' m, vA m r) : ℝ) : ℂ)) := by
        have hcomb := hDh.sub (hSh.mul_left (γ : ℂ))
        have hshift := (hasSum_nat_add_iff' 1).mpr hcomb
        rw [Finset.sum_range_one] at hshift
        have h0 : (r : ℂ) * (alShaqsiDarusFactor k lam 1 * normErrorCoeff 1 *
            Complex.taylorCoeffZero (analyticPart f) 1 * ((0 + 1 : ℕ) : ℂ) * (r : ℂ) ^ 0) -
            (γ : ℂ) * (alShaqsiDarusFactor k lam 1 * normErrorCoeff 1 *
              Complex.taylorCoeffZero (analyticPart f) 1 * (r : ℂ) ^ 1) =
            (((r * (1 - γ) : ℝ) : ℂ)) := by
          rw [← harmonicCoeffA_def, alShaqsiDarusFactor_one, normErrorCoeff_one,
            hf.harmonicCoeffA_one]
          push_cast
          ring
        rw [h0] at hshift
        have hterm : ∀ m : ℕ,
            ((-(r * vA m r) : ℝ) : ℂ) =
              ((r : ℂ) * (alShaqsiDarusFactor k lam (m + 2) * normErrorCoeff (m + 2) *
                Complex.taylorCoeffZero (analyticPart f) (m + 2) * ((m + 2 : ℕ) : ℂ) *
                  (r : ℂ) ^ (m + 1)) -
              (γ : ℂ) * (alShaqsiDarusFactor k lam (m + 2) * normErrorCoeff (m + 2) *
                Complex.taylorCoeffZero (analyticPart f) (m + 2) * (r : ℂ) ^ (m + 2))) := by
          intro m
          rw [← harmonicCoeffA_def, show m + 2 = (m + 1) + 1 from rfl,
            alShaqsiDarusFactor_mul_normErrorCoeff, show (m + 1) + 1 = m + 2 from rfl, hA_alt m]
          dsimp only [vA]
          have hsign : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 2) = -1 := by
            rw [← pow_add, show (m + 1) + (m + 2) = 2 * (m + 1) + 1 by omega, pow_succ, pow_mul]
            norm_num
          have hreal : -(r * (erOpWeight k lam (m + 2) * (((m + 2 : ℕ) : ℝ) - γ) *
              ‖harmonicCoeffA f (m + 2)‖ * r ^ (m + 1))) =
              r * (((-1 : ℝ) ^ (m + 1) * erOpWeight k lam (m + 2)) *
                ((-1 : ℝ) ^ (m + 2) * ‖harmonicCoeffA f (m + 2)‖) *
                ((m + 2 : ℕ) : ℝ) * r ^ (m + 1)) -
              γ * (((-1 : ℝ) ^ (m + 1) * erOpWeight k lam (m + 2)) *
                ((-1 : ℝ) ^ (m + 2) * ‖harmonicCoeffA f (m + 2)‖) * r ^ (m + 2)) := by
            rw [pow_succ' r (m + 1)]
            calc
              -(r * (erOpWeight k lam (m + 2) * (((m + 2 : ℕ) : ℝ) - γ) *
                  ‖harmonicCoeffA f (m + 2)‖ * r ^ (m + 1)))
                  = (-1 : ℝ) * (r * (erOpWeight k lam (m + 2) * (((m + 2 : ℕ) : ℝ) - γ) *
                      ‖harmonicCoeffA f (m + 2)‖ * r ^ (m + 1))) := by ring
              _ = ((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 2)) *
                    (r * (erOpWeight k lam (m + 2) * (((m + 2 : ℕ) : ℝ) - γ) *
                      ‖harmonicCoeffA f (m + 2)‖ * r ^ (m + 1))) := by rw [hsign]
              _ = r * (((-1 : ℝ) ^ (m + 1) * erOpWeight k lam (m + 2)) *
                    ((-1 : ℝ) ^ (m + 2) * ‖harmonicCoeffA f (m + 2)‖) *
                    ((m + 2 : ℕ) : ℝ) * r ^ (m + 1)) -
                  γ * (((-1 : ℝ) ^ (m + 1) * erOpWeight k lam (m + 2)) *
                    ((-1 : ℝ) ^ (m + 2) * ‖harmonicCoeffA f (m + 2)‖) *
                    (r * r ^ (m + 1))) := by ring
          exact_mod_cast hreal
        have hsum_neg : HasSum (fun m ↦ ((-(r * vA m r) : ℝ) : ℂ))
            (((-(r * ∑' m, vA m r) : ℝ) : ℂ)) :=
          ((hsumm_vA hr0.le hr1).hasSum.mul_left r).neg.map
            Complex.ofRealHom.toAddMonoidHom Complex.continuous_ofReal
        have huniq := (hshift.congr_fun hterm).unique hsum_neg
        have hEq := eq_add_of_sub_eq' huniq
        rw [hEq]
        push_cast
        ring
      have hDg_eq : (r : ℂ) * deriv (alShaqsiDarusErAnalytic k lam (coanalyticPart f)) (r : ℂ) +
          (γ : ℂ) * alShaqsiDarusErAnalytic k lam (coanalyticPart f) (r : ℂ) =
          (((r * (∑' m, vB m r) : ℝ) : ℂ)) := by
        have hcomb := hDg.add (hSg.mul_left (γ : ℂ))
        have hterm : ∀ m : ℕ,
            (((r * vB m r) : ℝ) : ℂ) =
              ((r : ℂ) * (alShaqsiDarusFactor k lam (m + 1) * normErrorCoeff (m + 1) *
                Complex.taylorCoeffZero (coanalyticPart f) (m + 1) * ((m + 1 : ℕ) : ℂ) *
                  (r : ℂ) ^ m) +
              (γ : ℂ) * (alShaqsiDarusFactor k lam (m + 1) * normErrorCoeff (m + 1) *
                Complex.taylorCoeffZero (coanalyticPart f) (m + 1) * (r : ℂ) ^ (m + 1))) := by
          intro m
          rw [← harmonicCoeffB_def, alShaqsiDarusFactor_mul_normErrorCoeff, hB_alt m]
          dsimp only [vB]
          have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
            rw [← pow_add, show m + m = 2 * m by omega, pow_mul]
            norm_num
          have hreal : r * (erOpWeight k lam (m + 1) * (((m + 1 : ℕ) : ℝ) + γ) *
              ‖harmonicCoeffB f (m + 1)‖ * r ^ m) =
              r * (((-1 : ℝ) ^ m * erOpWeight k lam (m + 1)) *
                ((-1 : ℝ) ^ m * ‖harmonicCoeffB f (m + 1)‖) * ((m + 1 : ℕ) : ℝ) * r ^ m) +
              γ * (((-1 : ℝ) ^ m * erOpWeight k lam (m + 1)) *
                ((-1 : ℝ) ^ m * ‖harmonicCoeffB f (m + 1)‖) * r ^ (m + 1)) := by
            rw [pow_succ' r m]
            calc
              r * (erOpWeight k lam (m + 1) * (((m + 1 : ℕ) : ℝ) + γ) *
                  ‖harmonicCoeffB f (m + 1)‖ * r ^ m)
                  = (1 : ℝ) * (r * (erOpWeight k lam (m + 1) * (((m + 1 : ℕ) : ℝ) + γ) *
                      ‖harmonicCoeffB f (m + 1)‖ * r ^ m)) := by ring
              _ = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) *
                    (r * (erOpWeight k lam (m + 1) * (((m + 1 : ℕ) : ℝ) + γ) *
                      ‖harmonicCoeffB f (m + 1)‖ * r ^ m)) := by rw [hsign]
              _ = r * (((-1 : ℝ) ^ m * erOpWeight k lam (m + 1)) *
                    ((-1 : ℝ) ^ m * ‖harmonicCoeffB f (m + 1)‖) * ((m + 1 : ℕ) : ℝ) * r ^ m) +
                  γ * (((-1 : ℝ) ^ m * erOpWeight k lam (m + 1)) *
                    ((-1 : ℝ) ^ m * ‖harmonicCoeffB f (m + 1)‖) * (r * r ^ m)) := by ring
          exact_mod_cast hreal
        have hsum_pos : HasSum (fun m ↦ (((r * vB m r) : ℝ) : ℂ))
            ((((r * ∑' m, vB m r) : ℝ) : ℂ)) :=
          ((hsumm_vB hr0.le hr1).hasSum.mul_left r).map
            Complex.ofRealHom.toAddMonoidHom Complex.continuous_ofReal
        exact (hcomb.congr_fun hterm).unique hsum_pos
      rw [hf.planarWirtingerDeriv_alShaqsiDarusErF k lam hr_ball,
        hf.planarWirtingerDerivBar_alShaqsiDarusErF k lam hr_ball,
        alShaqsiDarusErF_apply, Complex.conj_ofReal]
      have hconj_eq :
          starRingEnd ℂ ((r : ℂ) *
              deriv (alShaqsiDarusErAnalytic k lam (coanalyticPart f)) (r : ℂ) +
            (γ : ℂ) * alShaqsiDarusErAnalytic k lam (coanalyticPart f) (r : ℂ)) =
          (((r * (∑' m, vB m r) : ℝ) : ℂ)) := by
        rw [hDg_eq, Complex.conj_ofReal]
      simp only [map_add, map_mul, Complex.conj_ofReal] at hconj_eq
      dsimp only [N]
      calc
        (r : ℂ) * deriv (alShaqsiDarusErAnalytic k lam (analyticPart f)) (r : ℂ) -
            (r : ℂ) *
              starRingEnd ℂ (deriv (alShaqsiDarusErAnalytic k lam (coanalyticPart f)) (r : ℂ)) -
            (γ : ℂ) * (alShaqsiDarusErAnalytic k lam (analyticPart f) (r : ℂ) +
              starRingEnd ℂ (alShaqsiDarusErAnalytic k lam (coanalyticPart f) (r : ℂ)))
            = ((r : ℂ) * deriv (alShaqsiDarusErAnalytic k lam (analyticPart f)) (r : ℂ) -
                (γ : ℂ) * alShaqsiDarusErAnalytic k lam (analyticPart f) (r : ℂ)) -
              ((r : ℂ) *
                starRingEnd ℂ (deriv (alShaqsiDarusErAnalytic k lam (coanalyticPart f)) (r : ℂ)) +
                (γ : ℂ) *
                  starRingEnd ℂ (alShaqsiDarusErAnalytic k lam (coanalyticPart f) (r : ℂ))) := by
                ring
        _ = (((r * ((1 - γ) - ∑' m, vA m r) : ℝ) : ℂ)) -
              (((r * (∑' m, vB m r) : ℝ) : ℂ)) := by rw [hDh_eq, hconj_eq]
        _ = (((r * ((1 - γ) - (∑' m, vA m r) - ∑' m, vB m r) : ℝ) : ℂ)) := by push_cast; ring
    have hN_nonneg_of_D_pos : ∀ {r : ℝ}, 0 < r → r < 1 → 0 < D r → 0 ≤ N r := by
      intro r hr0 hr1 hDr
      obtain ⟨hF_eq, hN_eq⟩ := hreal_eval hr0 hr1
      have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        exact hr1
      have hrD_pos : 0 < r * D r := mul_pos hr0 hDr
      have hFz_ne : alShaqsiDarusErF k lam f (r : ℂ) ≠ 0 := by
        rw [hF_eq]
        exact_mod_cast hrD_pos.ne'
      have hge := hesh.2 (r : ℂ) hr_ball hFz_ne
      have hquot :
          harmonicStarlikeRatio (alShaqsiDarusErF k lam f) (r : ℂ) - (γ : ℂ) =
            ((N r / D r : ℝ) : ℂ) := by
        rw [harmonicStarlikeRatio_def, div_sub' hFz_ne, mul_comm _ (γ : ℂ), hN_eq, hF_eq]
        push_cast
        field_simp [hr0.ne', hDr.ne']
      have hre : (harmonicStarlikeRatio (alShaqsiDarusErF k lam f) (r : ℂ)).re - γ = N r / D r := by
        have h := congrArg Complex.re hquot
        simpa using h
      have hdiv_nn : 0 ≤ N r / D r := by linarith
      exact (div_nonneg_iff.mp hdiv_nn).elim (fun h ↦ h.1) (fun h ↦ False.elim (by linarith))
    have hD_pos : ∀ {r : ℝ}, 0 ≤ r → r < 1 → 0 < D r := by
      intro r hr0 hr1
      by_contra hle
      push Not at hle
      let S : Set ℝ := {t ∈ Set.Icc 0 r | D t ≤ 0}
      have hS_ne : S.Nonempty := ⟨r, ⟨hr0, le_refl r⟩, hle⟩
      have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
      have hS_closed : IsClosed S := by
        have hIcc : IsClosed (Set.Icc (0 : ℝ) r) := isClosed_Icc
        have hpre := (hcont_D hr0 hr1).preimage_isClosed_of_isClosed hIcc
          (isClosed_Iic (a := (0 : ℝ)))
        convert hpre using 1
        ext t
        rfl
      let r₀ : ℝ := sInf S
      have hr₀_mem : r₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
      have hr₀_ge : 0 ≤ r₀ := hr₀_mem.1.1
      have hr₀_le : r₀ ≤ r := hr₀_mem.1.2
      have hr₀_lt1 : r₀ < 1 := lt_of_le_of_lt hr₀_le hr1
      have hD0 : 1 ≤ D 0 := by
        dsimp only [D]
        have huA0 : (∑' m, uA m 0) = 0 := by
          simp [uA, zero_pow (Nat.succ_ne_zero _)]
        have huB0 : 0 ≤ ∑' m, uB m 0 := tsum_nonneg fun m ↦ by
          dsimp only [uB]
          have hw := erOpWeight_nonneg k lam (m + 1)
          positivity
        linarith
      have hr₀_pos : 0 < r₀ := by
        refine lt_of_le_of_ne hr₀_ge ?_
        intro heq
        have hle0 := hr₀_mem.2
        rw [← heq] at hle0
        linarith
      have hD_pos_lt : ∀ t ∈ Set.Ico 0 r₀, 0 < D t := by
        intro t ht
        by_contra ht_le
        push Not at ht_le
        have htS : t ∈ S := ⟨⟨ht.1, ht.2.le.trans hr₀_le⟩, ht_le⟩
        exact absurd (csInf_le hS_bdd htS) (not_le_of_gt ht.2)
      have hNr₀_neg : N r₀ < 0 := by
        have hDr₀_le : D r₀ ≤ 0 := hr₀_mem.2
        have hsumA_ge : 1 + ∑' m, uB m r₀ ≤ ∑' m, uA m r₀ := by
          dsimp only [D] at hDr₀_le
          linarith
        have hdiffA : (1 - γ) * (∑' m, uA m r₀) + (∑' m, uA m r₀) ≤ ∑' m, vA m r₀ := by
          rw [← tsum_mul_left, ← ((hsumm_uA hr₀_ge hr₀_lt1).mul_left (1 - γ)).tsum_add
            (hsumm_uA hr₀_ge hr₀_lt1)]
          refine (((hsumm_uA hr₀_ge hr₀_lt1).mul_left (1 - γ)).add
            (hsumm_uA hr₀_ge hr₀_lt1)).tsum_le_tsum (fun m ↦ ?_) (hsumm_vA hr₀_ge hr₀_lt1)
          dsimp only [uA, vA]
          have hw := erOpWeight_nonneg k lam (m + 2)
          have hpow := pow_nonneg hr₀_ge (m + 1)
          have hlin : (1 - γ) + 1 ≤ ((m + 2 : ℕ) : ℝ) - γ := by push_cast; linarith
          nlinarith [mul_nonneg (mul_nonneg hw (norm_nonneg (harmonicCoeffA f (m + 2)))) hpow]
        have hvB_nn : 0 ≤ ∑' m, vB m r₀ := tsum_nonneg fun m ↦ by
          dsimp only [vB]
          have hpos : 0 ≤ ((m + 1 : ℕ) : ℝ) + γ := by push_cast; linarith
          have hw := erOpWeight_nonneg k lam (m + 1)
          positivity
        have huB_nn : 0 ≤ ∑' m, uB m r₀ := tsum_nonneg fun m ↦ by
          dsimp only [uB]
          have hw := erOpWeight_nonneg k lam (m + 1)
          positivity
        dsimp only [N]
        have h1γ : 0 < 1 - γ := by linarith
        nlinarith
      have hcont_at : ContinuousWithinAt N (Set.Icc 0 r) r₀ :=
        hcont_N hr0 hr1 r₀ ⟨hr₀_ge, hr₀_le⟩
      have hev : ∀ᶠ t in 𝓝[Set.Icc 0 r] r₀, N t < 0 :=
        hcont_at.eventually (isOpen_Iio.mem_nhds hNr₀_neg)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ_pos, hδ⟩ := hev
      let t : ℝ := max (r₀ / 2) (r₀ - δ / 2)
      have ht_pos : 0 < t := lt_of_lt_of_le (half_pos hr₀_pos) (le_max_left _ _)
      have ht_lt : t < r₀ := max_lt (half_lt_self hr₀_pos) (by linarith)
      have ht_mem : t ∈ Set.Icc 0 r := ⟨ht_pos.le, ht_lt.le.trans hr₀_le⟩
      have ht_dist : dist t r₀ < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt)]
        have h1 : r₀ - δ / 2 ≤ t := le_max_right _ _
        linarith
      have hNt_neg : N t < 0 := hδ ht_dist ht_mem
      have hDt_pos : 0 < D t := hD_pos_lt t ⟨ht_pos.le, ht_lt⟩
      have hNt_nn : 0 ≤ N t := hN_nonneg_of_D_pos ht_pos (ht_lt.trans hr₀_lt1) hDt_pos
      linarith
    have hpartial : ∀ K : ℕ,
        (∑ m ∈ Finset.range K,
            erOpWeight k lam (m + 2) * (((m + 2 : ℕ) : ℝ) - γ) * ‖harmonicCoeffA f (m + 2)‖) +
          (∑ m ∈ Finset.range K,
            erOpWeight k lam (m + 1) * (((m + 1 : ℕ) : ℝ) + γ) * ‖harmonicCoeffB f (m + 1)‖) ≤
          1 - γ := by
      intro K
      let P : ℝ → ℝ := fun r ↦
        (∑ m ∈ Finset.range K, vA m r) + ∑ m ∈ Finset.range K, vB m r
      have hP_cont : Continuous P := by
        dsimp only [P, vA, vB]
        fun_prop
      have hP_le : ∀ r ∈ Set.Ioo (0 : ℝ) 1, P r ≤ 1 - γ := by
        intro r hr
        have hNr : 0 ≤ N r := hN_nonneg_of_D_pos hr.1 hr.2 (hD_pos hr.1.le hr.2)
        have h1 : ∑ m ∈ Finset.range K, vA m r ≤ ∑' m, vA m r :=
          (hsumm_vA hr.1.le hr.2).sum_le_tsum (Finset.range K) fun m _ ↦ by
            dsimp only [vA]
            have hpos : 0 ≤ ((m + 2 : ℕ) : ℝ) - γ := by push_cast; linarith
            have hw := erOpWeight_nonneg k lam (m + 2)
            have hr1 := hr.1.le
            positivity
        have h2 : ∑ m ∈ Finset.range K, vB m r ≤ ∑' m, vB m r :=
          (hsumm_vB hr.1.le hr.2).sum_le_tsum (Finset.range K) fun m _ ↦ by
            dsimp only [vB]
            have hpos : 0 ≤ ((m + 1 : ℕ) : ℝ) + γ := by push_cast; linarith
            have hw := erOpWeight_nonneg k lam (m + 1)
            have hr1 := hr.1.le
            positivity
        dsimp only [P, N] at hNr ⊢
        linarith
      have htend : Tendsto P (𝓝[<] 1) (𝓝 (P 1)) :=
        hP_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), P r ≤ 1 - γ := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        exact hP_le r hr
      have hlim : P 1 ≤ 1 - γ := le_of_tendsto htend hev
      simpa [P, vA, vB] using hlim
    have h1γ : 0 < 1 - γ := by linarith
    have hpartial_div : ∀ K : ℕ,
        (∑ m ∈ Finset.range K, coeffWeightA k lam γ (m + 2) * ‖harmonicCoeffA f (m + 2)‖) +
          (∑ m ∈ Finset.range K, coeffWeightB k lam γ (m + 1) * ‖harmonicCoeffB f (m + 1)‖) ≤
          1 := by
      intro K
      have h := div_le_div_of_nonneg_right (hpartial K) h1γ.le
      rw [div_self h1γ.ne', add_div, Finset.sum_div, Finset.sum_div] at h
      convert h using 2
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [coeffWeightA_succ, show (m + 1 + 1 : ℕ) = m + 2 from rfl]
        ring
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [coeffWeightB_succ]
        ring
    have hsa :
        Summable (fun m : ℕ ↦ coeffWeightA k lam γ (m + 2) * ‖harmonicCoeffA f (m + 2)‖) := by
      refine summable_of_sum_range_le (c := 1)
        (fun m ↦ mul_nonneg (coeffWeightA_nonneg k lam hγ1 (m + 2)) (norm_nonneg _)) fun K ↦ ?_
      have hb_nn : 0 ≤ ∑ m ∈ Finset.range K,
          coeffWeightB k lam γ (m + 1) * ‖harmonicCoeffB f (m + 1)‖ :=
        Finset.sum_nonneg fun m _ ↦
          mul_nonneg (coeffWeightB_nonneg k lam hγ0 hγ1 (m + 1)) (norm_nonneg _)
      linarith [hpartial_div K]
    have hsb :
        Summable (fun m : ℕ ↦ coeffWeightB k lam γ (m + 1) * ‖harmonicCoeffB f (m + 1)‖) := by
      refine summable_of_sum_range_le (c := 1)
        (fun m ↦ mul_nonneg (coeffWeightB_nonneg k lam hγ0 hγ1 (m + 1)) (norm_nonneg _)) fun K ↦ ?_
      have ha_nn : 0 ≤ ∑ m ∈ Finset.range K,
          coeffWeightA k lam γ (m + 2) * ‖harmonicCoeffA f (m + 2)‖ :=
        Finset.sum_nonneg fun m _ ↦
          mul_nonneg (coeffWeightA_nonneg k lam hγ1 (m + 2)) (norm_nonneg _)
      linarith [hpartial_div K]
    have hsum_le :
        (∑' m : ℕ, coeffWeightA k lam γ (m + 2) * ‖harmonicCoeffA f (m + 2)‖) +
          (∑' m : ℕ, coeffWeightB k lam γ (m + 1) * ‖harmonicCoeffB f (m + 1)‖) ≤ 1 := by
      rw [← hsa.tsum_add hsb]
      refine le_of_tendsto (hsa.add hsb).hasSum.tendsto_sum_nat
        (Filter.Eventually.of_forall fun K ↦ ?_)
      rw [Finset.sum_add_distrib]
      exact hpartial_div K
    exact (coeffSumLeTwo_iff_tail hγ0 hγ1 hf).mpr ⟨hsa, hsb, hsum_le⟩
  · intro hc
    exact ⟨halt, isInClassESH_of_coeffSumLeTwo hγ0 hγ1 hf hc⟩

end Theorem2

end Papers.arxiv_2510_20710
