module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, Giovanni Brigati, Paolo
   Giudici, Giuseppe Toscani, "From Kinetic Theory to AI: a Rediscovery of High-Dimensional
   Divergences and Their Properties", arXiv:2507.11387 (v1), https://arxiv.org/abs/2507.11387v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11387.Desiderata
public import Papers.arxiv_2507_11387.Divergences
public import Papers.arxiv_2507_11387.KernelSchwinger

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Positive and Higher-Order Energy–Fourier Representation

Formalization of Section 7.1 (excluding the negative-index subsection) of Auricchio, Brigati,
Giudici, and Toscani, `"From Kinetic Theory to AI: a Rediscovery of High-Dimensional Divergences
and Their Properties"` (`arXiv:2507.11387v1`), under standard Lean axioms.

## Main declarations

- Normalization constants: `energyFourierConst`, `energyFourierConst_pos`,
  `energyFourierConst_lt_two`, `energyFourierConst_one`, `invEnergyFourierConst`,
  `invEnergyFourierConst_one`.
- Moment cancellation & cosine remainder: `integral_inner_sub_even_pow_quadForm_eq_zero`,
  `integral_cosTaylorRem_quadForm_eq`.
- Energy–Fourier identities: `fourierSqEDist_add_lt_top`, `rawEnergyQuadForm_eq_fourierSqEDist`,
  `higherEnergyFourier_eq`, `posEnergyFourier_eq`, `energySq_one_eq_fourier`.
- Metric & sub-additivity: `energyMomentFiber`, `isDivMetricOn_energyDiv_momentFiber`,
  `isDivMetricOn_energyDiv_pos`, `rawEnergyQuadForm_two_nat_eq_zero_of_equalMomentsUpTo_half`,
  `conv_le_add`, `isConvSubadditiveOn_energyDiv_momentFiber`, `isConvSubadditiveOn_energyDiv_pos`,
  `energyDiv_convexConv_le`, `isConvexConvSubadditiveOn_energyDiv_momentFiber`.
- Stochastic gradients & complexity: `rawEnergyQuadForm_unbiasedGradient`,
  `energySq_unbiasedGradient`, `energyCrossIntegral_empiricalMeasureN`,
  `rawEnergyQuadForm_empiricalMeasureN`, `hasPolyComplexity_two_empiricalEnergy`.

## Source correspondence

- `thm:positive_energy`, `eq:energy_fourier_generalintro`, `eq:F=ED` (`arXiv:2507.11387v1`,
  Section 7.1): proved in `posEnergyFourier_eq`, `higherEnergyFourier_eq`, and
  `energySq_one_eq_fourier` for all `n : ℕ` under `HasRealMoment α` (generalizing the source's
  `n > 1` and finite second-moment assumptions).
- Convolution & convex-convolution sub-additivity (`L2207`, `L2237`, `L2254`, `L2282`):
  proved in `conv_le_add`, `isConvSubadditiveOn_energyDiv_momentFiber` (for all `α ≥ 0`), and
  `isConvexConvSubadditiveOn_energyDiv_momentFiber` (for all `α ≥ 2`, generalizing `α ≥ 4`).
- Unbiased gradient & `O(N^2)` complexity (`L2294–2312`): proved in
  `rawEnergyQuadForm_unbiasedGradient`, `energySq_unbiasedGradient`,
  `rawEnergyQuadForm_empiricalMeasureN`, and `hasPolyComplexity_two_empiricalEnergy`.

## Formalization notes

Repaired statements are formalized here; genuine-carrier counterexamples to the unguarded source
formulas and moment thresholds (`L2179–2181`, `L2207`, `L2237`) live in `Counterexamples.lean`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology BigOperators ComplexConjugate

namespace Papers.arxiv_2507_11387

/-! ### Normalization Constants -/

section Constants

/-- Normalization constant `C_{n, α} = π^{n/2} |Γ(-α/2)| / (2^α Γ((n + α)/2))` relating
the `α`-energy distance to the `(n + α)`-Fourier metric. -/
def energyFourierConst (n : ℕ) (α : ℝ) : ℝ :=
  (Real.pi ^ ((n : ℝ) / 2) * |Real.Gamma (-(α / 2))|) /
    ((2 : ℝ) ^ α * Real.Gamma (((n : ℝ) + α) / 2))

/-- Unfolding identity for `energyFourierConst n α`. -/
theorem energyFourierConst_def (n : ℕ) (α : ℝ) :
    energyFourierConst n α =
      (Real.pi ^ ((n : ℝ) / 2) * |Real.Gamma (-(α / 2))|) /
        ((2 : ℝ) ^ α * Real.Gamma (((n : ℝ) + α) / 2)) := by rfl

/-- Positivity of `energyFourierConst n α` whenever `α > 0` and `α ∉ 2ℕ`. -/
theorem energyFourierConst_pos_of_ne_two_mul {n : ℕ} {α : ℝ} (hα : 0 < α)
    (hne : ∀ m : ℕ, α ≠ 2 * (m : ℝ)) : 0 < energyFourierConst n α := by
  have hgam_ne : Real.Gamma (-(α / 2)) ≠ 0 := by
    refine Real.Gamma_ne_zero fun m hm ↦ ?_
    exact hne m (by linarith)
  have hgam_den : 0 < Real.Gamma (((n : ℝ) + α) / 2) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hnum : 0 < Real.pi ^ ((n : ℝ) / 2) * |Real.Gamma (-(α / 2))| :=
    mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (abs_pos.mpr hgam_ne)
  have hden : 0 < (2 : ℝ) ^ α * Real.Gamma (((n : ℝ) + α) / 2) :=
    mul_pos (Real.rpow_pos_of_pos zero_lt_two _) hgam_den
  rw [energyFourierConst_def]; exact div_pos hnum hden

/-- Positivity of `energyFourierConst n α` on each open strip `(2k, 2k + 2)`. -/
theorem energyFourierConst_pos {n k : ℕ} {α : ℝ} (hk : 2 * (k : ℝ) < α)
    (hk' : α < 2 * (k : ℝ) + 2) : 0 < energyFourierConst n α := by
  have hα : 0 < α := lt_of_le_of_lt (by positivity) hk
  refine energyFourierConst_pos_of_ne_two_mul hα fun m hm ↦ ?_
  have hlt1 : (k : ℝ) < (m : ℝ) := by linarith
  have hlt2 : (m : ℝ) < (k : ℝ) + 1 := by linarith
  have hk1 : k < m := Nat.cast_lt.mp hlt1
  have hk2 : m < k + 1 := by exact_mod_cast hlt2
  omega

/-- Simplified formula for `energyFourierConst n α` on `0 < α < 2`. -/
theorem energyFourierConst_lt_two {n : ℕ} {α : ℝ} (h0 : 0 < α) (h2 : α < 2) :
    energyFourierConst n α =
      (Real.pi ^ ((n : ℝ) / 2) * Real.Gamma (1 - α / 2)) /
        (α * (2 : ℝ) ^ (α - 1) * Real.Gamma (((n : ℝ) + α) / 2)) := by
  have hgam_add := Real.Gamma_add_one (s := -(α / 2)) (by linarith)
  rw [show -(α / 2) + 1 = 1 - α / 2 by ring] at hgam_add
  have hpos1 : 0 < Real.Gamma (1 - α / 2) := Real.Gamma_pos_of_pos (by linarith)
  have habs : |Real.Gamma (-(α / 2))| = (α / 2)⁻¹ * Real.Gamma (1 - α / 2) := by
    have h1 : Real.Gamma (1 - α / 2) = (α / 2) * |Real.Gamma (-(α / 2))| := by
      calc Real.Gamma (1 - α / 2) = |Real.Gamma (1 - α / 2)| := (abs_of_pos hpos1).symm
        _ = |-(α / 2) * Real.Gamma (-(α / 2))| := by rw [hgam_add]
        _ = (α / 2) * |Real.Gamma (-(α / 2))| := by
            rw [abs_mul, abs_neg, abs_of_pos (half_pos h0)]
    rw [h1, inv_mul_cancel_left₀ (half_pos h0).ne']
  have hpow2 : (2 : ℝ) ^ α = 2 * (2 : ℝ) ^ (α - 1) := by
    conv_lhs => rw [show α = 1 + (α - 1) by ring]
    rw [Real.rpow_add zero_lt_two, Real.rpow_one]
  have hαne : α ≠ 0 := h0.ne'
  have h2ne : (2 : ℝ) ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  have hgamne : Real.Gamma (((n : ℝ) + α) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [energyFourierConst_def, habs, hpow2]
  field_simp

/-- Explicit value of `energyFourierConst n 1 = π^{(n+1)/2} / Γ((n+1)/2)`. -/
theorem energyFourierConst_one (n : ℕ) :
    energyFourierConst n 1 =
      Real.pi ^ (((n : ℝ) + 1) / 2) / Real.Gamma (((n : ℝ) + 1) / 2) := by
  rw [energyFourierConst_lt_two zero_lt_one one_lt_two]
  norm_num
  rw [Real.Gamma_one_half_eq, Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
  congr 2; ring

/-- Reciprocal normalization constant `C_{n, α}⁻¹` appearing in `ℰ_α² = C_{n, α}⁻¹ ℱ_{n + α}²`. -/
def invEnergyFourierConst (n : ℕ) (α : ℝ) : ℝ := (energyFourierConst n α)⁻¹

/-- Unfolding identity for `invEnergyFourierConst n α`. -/
theorem invEnergyFourierConst_def (n : ℕ) (α : ℝ) :
    invEnergyFourierConst n α = (energyFourierConst n α)⁻¹ := by rfl

/-- Positivity of `invEnergyFourierConst n α` for `2k < α < 2k + 2`. -/
theorem invEnergyFourierConst_pos {n k : ℕ} {α : ℝ} (hk : 2 * (k : ℝ) < α)
    (hk' : α < 2 * (k : ℝ) + 2) : 0 < invEnergyFourierConst n α := by
  rw [invEnergyFourierConst_def]; exact inv_pos.mpr (energyFourierConst_pos hk hk')

/-- Explicit value `invEnergyFourierConst n 1 = Γ((n+1)/2) / π^{(n+1)/2}`. -/
theorem invEnergyFourierConst_one (n : ℕ) :
    invEnergyFourierConst n 1 =
      Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) := by
  rw [invEnergyFourierConst_def, energyFourierConst_one, inv_div]

end Constants

/-! ### Moment Cancellation and Pointwise Cosine Remainder Identity -/

section MomentCancellation

private lemma integrable_inner_pow_of_moment {n m : ℕ} {μ : ProbMeasure n}
    (hμ : HasRealMoment (m : ℝ) μ) (ξ : EuclidVec n) :
    Integrable (fun x : EuclidVec n ↦ ⟪x, ξ⟫ ^ m) (μ : Measure (EuclidVec n)) := by
  refine ((hasRealMoment_iff.mp hμ).const_mul (‖ξ‖ ^ m)).mono' (by fun_prop)
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow, Real.rpow_natCast, ← mul_pow, mul_comm ‖ξ‖ ‖x‖]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x ξ) m

private lemma inner_sub_pow_eq {n m : ℕ} (x y ξ : EuclidVec n) :
    ⟪x - y, ξ⟫ ^ m = ∑ r ∈ Finset.range (m + 1),
      ((Nat.choose m r : ℝ) * (-1 : ℝ) ^ (m - r)) * (⟪x, ξ⟫ ^ r * ⟪y, ξ⟫ ^ (m - r)) := by
  rw [inner_sub_left, sub_eq_add_neg, add_pow]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [neg_eq_neg_one_mul, mul_pow]; ring

private lemma integrable_inner_sub_term {n m r : ℕ} (hr : r ∈ Finset.range (m + 1))
    {ρ η : ProbMeasure n} (hρ : HasRealMoment (m : ℝ) ρ) (hη : HasRealMoment (m : ℝ) η)
    (ξ : EuclidVec n) :
    Integrable (fun p : EuclidVec n × EuclidVec n ↦
      ((Nat.choose m r : ℝ) * (-1 : ℝ) ^ (m - r)) * (⟪p.1, ξ⟫ ^ r * ⟪p.2, ξ⟫ ^ (m - r)))
      ((ρ : Measure (EuclidVec n)).prod (η : Measure (EuclidVec n))) := by
  have hrle : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  exact ((integrable_inner_pow_of_moment
      (hρ.mono (Nat.cast_nonneg r) (Nat.cast_le.mpr hrle)) ξ).mul_prod
    (integrable_inner_pow_of_moment
      (hη.mono (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le m r))) ξ)).const_mul _

private lemma integrable_inner_sub_pow {n m : ℕ} {ρ η : ProbMeasure n}
    (hρ : HasRealMoment (m : ℝ) ρ) (hη : HasRealMoment (m : ℝ) η) (ξ : EuclidVec n) :
    Integrable (fun p : EuclidVec n × EuclidVec n ↦ ⟪p.1 - p.2, ξ⟫ ^ m)
      ((ρ : Measure (EuclidVec n)).prod (η : Measure (EuclidVec n))) := by
  simp_rw [inner_sub_pow_eq]
  exact integrable_finsetSum _ fun r hr ↦ integrable_inner_sub_term hr hρ hη ξ

private lemma integral_inner_sub_pow {n m : ℕ} {ρ η : ProbMeasure n}
    (hρ : HasRealMoment (m : ℝ) ρ) (hη : HasRealMoment (m : ℝ) η) (ξ : EuclidVec n) :
    ∫ p : EuclidVec n × EuclidVec n, ⟪p.1 - p.2, ξ⟫ ^ m
        ∂((ρ : Measure (EuclidVec n)).prod (η : Measure (EuclidVec n))) =
      ∑ r ∈ Finset.range (m + 1), (Nat.choose m r : ℝ) * (-1 : ℝ) ^ (m - r) *
        (∫ x, ⟪x, ξ⟫ ^ r ∂(ρ : Measure (EuclidVec n))) *
        (∫ y, ⟪y, ξ⟫ ^ (m - r) ∂(η : Measure (EuclidVec n))) := by
  simp_rw [inner_sub_pow_eq]
  rw [integral_finsetSum _ fun r hr ↦ integrable_inner_sub_term hr hρ hη ξ]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_const_mul, integral_prod_mul
    (f := fun x : EuclidVec n ↦ ⟪x, ξ⟫ ^ r) (g := fun y : EuclidVec n ↦ ⟪y, ξ⟫ ^ (m - r))]
  ring

/-- Binomial moment-cancellation lemma: for `j ≤ k`, matching multilinear moments up to order
`k` annihilates the signed quadratic form of `(x, y) ↦ ⟪x - y, ξ⟫ ^ (2 * j)`. -/
theorem integral_inner_sub_even_pow_quadForm_eq_zero {n j k : ℕ} (hjk : j ≤ k)
    {μ ν : ProbMeasure n} (heq : EqualMomentsUpTo k μ ν)
    (hμ : HasRealMoment (2 * k : ℝ) μ) (hν : HasRealMoment (2 * k : ℝ) ν)
    (ξ : EuclidVec n) :
    2 * (∫ p : EuclidVec n × EuclidVec n, ⟪p.1 - p.2, ξ⟫ ^ (2 * j)
        ∂((μ : Measure (EuclidVec n)).prod (ν : Measure (EuclidVec n)))) -
      (∫ p : EuclidVec n × EuclidVec n, ⟪p.1 - p.2, ξ⟫ ^ (2 * j)
        ∂((μ : Measure (EuclidVec n)).prod (μ : Measure (EuclidVec n)))) -
      (∫ p : EuclidVec n × EuclidVec n, ⟪p.1 - p.2, ξ⟫ ^ (2 * j)
        ∂((ν : Measure (EuclidVec n)).prod (ν : Measure (EuclidVec n)))) = 0 := by
  have hle : ((2 * j : ℕ) : ℝ) ≤ (2 * k : ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 hjk
  have hμ2j : HasRealMoment ((2 * j : ℕ) : ℝ) μ := hμ.mono (Nat.cast_nonneg _) hle
  have hν2j : HasRealMoment ((2 * j : ℕ) : ℝ) ν := hν.mono (Nat.cast_nonneg _) hle
  have hsymm :
      ∫ p : EuclidVec n × EuclidVec n, ⟪p.1 - p.2, ξ⟫ ^ (2 * j)
          ∂((μ : Measure (EuclidVec n)).prod (ν : Measure (EuclidVec n))) =
        ∫ p : EuclidVec n × EuclidVec n, ⟪p.1 - p.2, ξ⟫ ^ (2 * j)
          ∂((ν : Measure (EuclidVec n)).prod (μ : Measure (EuclidVec n))) := by
    rw [← integral_prod_swap]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only [Prod.swap]
    rw [show ⟪p.2 - p.1, ξ⟫ = -⟪p.1 - p.2, ξ⟫ by rw [inner_sub_left, inner_sub_left]; ring,
      pow_mul (-⟪p.1 - p.2, ξ⟫), neg_sq, ← pow_mul]
  rw [two_mul]
  nth_rw 2 [hsymm]
  conv_lhs =>
    lhs; lhs; lhs
    rw [integral_inner_sub_pow hμ2j hν2j ξ]
  rw [integral_inner_sub_pow hν2j hμ2j ξ, integral_inner_sub_pow hμ2j hμ2j ξ,
    integral_inner_sub_pow hν2j hν2j ξ]
  simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  have hrle : r ≤ 2 * j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  let M : ProbMeasure n → ℕ → ℝ :=
    fun ρ d ↦ ∫ x, ⟪x, ξ⟫ ^ d ∂(ρ : Measure (EuclidVec n))
  have hm_eq : ∀ d ≤ k, M μ d = M ν d := fun d hd ↦ by
    have hprod : ∀ x : EuclidVec n, ⟪x, ξ⟫ ^ d = ∏ _ : Fin d, ⟪x, ξ⟫ := fun x ↦ by simp
    simp_rw [M, hprod]
    exact (equalMomentsUpTo_iff.mp heq).2.2 d hd (fun _ ↦ ξ)
  change (Nat.choose (2 * j) r : ℝ) * (-1 : ℝ) ^ (2 * j - r) * M μ r * M ν (2 * j - r) +
      (Nat.choose (2 * j) r : ℝ) * (-1 : ℝ) ^ (2 * j - r) * M ν r * M μ (2 * j - r) -
      (Nat.choose (2 * j) r : ℝ) * (-1 : ℝ) ^ (2 * j - r) * M μ r * M μ (2 * j - r) -
      (Nat.choose (2 * j) r : ℝ) * (-1 : ℝ) ^ (2 * j - r) * M ν r * M ν (2 * j - r) = 0
  rw [show ∀ a₁ a₂ b₁ b₂ c : ℝ,
      c * a₁ * b₂ + c * a₂ * b₁ - c * a₁ * b₁ - c * a₂ * b₂ =
        c * (-(a₁ - a₂) * (b₁ - b₂)) by intros; ring]
  rcases le_or_gt r j with h1 | h2
  · rw [hm_eq r (h1.trans hjk), sub_self, neg_zero, zero_mul, mul_zero]
  · have hsub : 2 * j - r ≤ k := by omega
    rw [hm_eq (2 * j - r) hsub, sub_self, mul_zero, mul_zero]

private lemma integral_cos_inner_sub {n : ℕ} (ρ η : ProbMeasure n) (ξ : EuclidVec n) :
    ∫ p : EuclidVec n × EuclidVec n, Real.cos ⟪p.1 - p.2, ξ⟫
        ∂((ρ : Measure (EuclidVec n)).prod (η : Measure (EuclidVec n))) =
      (charFunNeg ρ ξ * conj (charFunNeg η ξ)).re := by
  let f : EuclidVec n → ℂ := fun x ↦ Complex.exp (-((⟪x, ξ⟫ : ℂ) * Complex.I))
  have hf (ζ : ProbMeasure n) : Integrable f (ζ : Measure (EuclidVec n)) :=
    .of_bound (by fun_prop) 1 (.of_forall fun x ↦ by
      dsimp only [f]
      rw [show -((⟪x, ξ⟫ : ℂ) * Complex.I) = (-⟪x, ξ⟫ : ℝ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I])
  have hf_conj : Integrable (fun y ↦ conj (f y)) (η : Measure (EuclidVec n)) :=
    .of_bound (by fun_prop) 1 (.of_forall fun y ↦ by
      dsimp only [f]
      rw [RCLike.norm_conj,
        show -((⟪y, ξ⟫ : ℂ) * Complex.I) = (-⟪y, ξ⟫ : ℝ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I])
  have hcf (ζ : ProbMeasure n) : charFunNeg ζ ξ = ∫ x, f x ∂(ζ : Measure (EuclidVec n)) :=
    charFunNeg_apply ζ ξ
  have hconj : conj (charFunNeg η ξ) = ∫ y, conj (f y) ∂(η : Measure (EuclidVec n)) := by
    rw [hcf η]
    exact (Complex.conjCLE.integral_comp_comm f).symm
  have hprod : charFunNeg ρ ξ * conj (charFunNeg η ξ) =
      ∫ p : EuclidVec n × EuclidVec n, f p.1 * conj (f p.2)
        ∂((ρ : Measure (EuclidVec n)).prod (η : Measure (EuclidVec n))) := by
    rw [hcf ρ, hconj, ← integral_prod_mul]
  have hmul : ∀ p : EuclidVec n × EuclidVec n,
      f p.1 * conj (f p.2) = Complex.exp (-((⟪p.1 - p.2, ξ⟫ : ℂ) * Complex.I)) := fun p ↦ by
    simp only [f, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_add]
    congr 1
    rw [inner_sub_left]
    push_cast
    ring
  have hint_prod : Integrable (fun p : EuclidVec n × EuclidVec n ↦ f p.1 * conj (f p.2))
      ((ρ : Measure (EuclidVec n)).prod (η : Measure (EuclidVec n))) :=
    (hf ρ).mul_prod hf_conj
  have hre := congrArg Complex.re hprod
  change (charFunNeg ρ ξ * conj (charFunNeg η ξ)).re = Complex.reCLM _ at hre
  rw [← Complex.reCLM.integral_comp_comm hint_prod] at hre
  rw [hre]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only [Complex.reCLM_apply]
  rw [hmul p, show -((⟪p.1 - p.2, ξ⟫ : ℂ) * Complex.I) = ((-⟪p.1 - p.2, ξ⟫ : ℝ) : ℂ) * Complex.I
    by push_cast; ring, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

/-- Pointwise Fourier-remainder identity: under matching multilinear moments up to order `k`,
the signed quadratic form of `cosTaylorRem k ⟪x - y, ξ⟫` equals `(-1)^k ‖μ̂(ξ) - ν̂(ξ)‖²`. -/
theorem integral_cosTaylorRem_quadForm_eq {n k : ℕ} {μ ν : ProbMeasure n}
    (heq : EqualMomentsUpTo k μ ν)
    (hμ : HasRealMoment (2 * k : ℝ) μ) (hν : HasRealMoment (2 * k : ℝ) ν)
    (ξ : EuclidVec n) :
    2 * (∫ p : EuclidVec n × EuclidVec n, cosTaylorRem k ⟪p.1 - p.2, ξ⟫
        ∂((μ : Measure (EuclidVec n)).prod (ν : Measure (EuclidVec n)))) -
      (∫ p : EuclidVec n × EuclidVec n, cosTaylorRem k ⟪p.1 - p.2, ξ⟫
        ∂((μ : Measure (EuclidVec n)).prod (μ : Measure (EuclidVec n)))) -
      (∫ p : EuclidVec n × EuclidVec n, cosTaylorRem k ⟪p.1 - p.2, ξ⟫
        ∂((ν : Measure (EuclidVec n)).prod (ν : Measure (EuclidVec n)))) =
      (-1 : ℝ) ^ k * ‖charFunNeg μ ξ - charFunNeg ν ξ‖ ^ 2 := by
  let S (ρ η : ProbMeasure n) : ℝ :=
    ∑ j ∈ Finset.range (k + 1), ((-1 : ℝ) ^ j / ((2 * j).factorial : ℝ)) *
      ∫ p : EuclidVec n × EuclidVec n, ⟪p.1 - p.2, ξ⟫ ^ (2 * j)
        ∂((ρ : Measure (EuclidVec n)).prod (η : Measure (EuclidVec n)))
  have hint_cos (ρ η : ProbMeasure n) :
      Integrable (fun p : EuclidVec n × EuclidVec n ↦ Real.cos ⟪p.1 - p.2, ξ⟫)
        ((ρ : Measure (EuclidVec n)).prod (η : Measure (EuclidVec n))) :=
    .of_bound (by fun_prop) 1 (.of_forall fun p ↦ by
      simpa using Real.abs_cos_le_one ⟪p.1 - p.2, ξ⟫)
  have hsplit (ρ η : ProbMeasure n) (hρ : HasRealMoment (2 * k : ℝ) ρ)
      (hη : HasRealMoment (2 * k : ℝ) η) :
      ∫ p : EuclidVec n × EuclidVec n, cosTaylorRem k ⟪p.1 - p.2, ξ⟫
          ∂((ρ : Measure (EuclidVec n)).prod (η : Measure (EuclidVec n))) =
        (-1 : ℝ) ^ (k + 1) * ((charFunNeg ρ ξ * conj (charFunNeg η ξ)).re - S ρ η) := by
    have hrew : (fun p : EuclidVec n × EuclidVec n ↦ cosTaylorRem k ⟪p.1 - p.2, ξ⟫) =
        fun p ↦ (-1 : ℝ) ^ (k + 1) * (Real.cos ⟪p.1 - p.2, ξ⟫ - ∑ j ∈ Finset.range (k + 1),
          ((-1 : ℝ) ^ j / ((2 * j).factorial : ℝ)) * ⟪p.1 - p.2, ξ⟫ ^ (2 * j)) := by
      ext p; rw [cosTaylorRem_def]
      congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    have hterm_int (j : ℕ) (hj : j ∈ Finset.range (k + 1)) :
        Integrable (fun p : EuclidVec n × EuclidVec n ↦
          ((-1 : ℝ) ^ j / ((2 * j).factorial : ℝ)) * ⟪p.1 - p.2, ξ⟫ ^ (2 * j))
          ((ρ : Measure (EuclidVec n)).prod (η : Measure (EuclidVec n))) := by
      have hjle : ((2 * j : ℕ) : ℝ) ≤ (2 * k : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_left 2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      exact (integrable_inner_sub_pow (hρ.mono (Nat.cast_nonneg _) hjle)
        (hη.mono (Nat.cast_nonneg _) hjle) ξ).const_mul _
    rw [hrew, integral_const_mul,
      integral_sub (hint_cos ρ η) (integrable_finsetSum _ hterm_int),
      integral_finsetSum _ hterm_int, integral_cos_inner_sub]
    dsimp only [S]
    simp_rw [integral_const_mul]
  have hS : 2 * S μ ν - S μ μ - S ν ν = 0 := by
    dsimp only [S]
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have h0 := integral_inner_sub_even_pow_quadForm_eq_zero
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) heq hμ hν ξ
    rw [show ∀ c a b d : ℝ, 2 * (c * a) - c * b - c * d = c * (2 * a - b - d) by intros; ring,
      h0, mul_zero]
  have hnorm : 2 * (charFunNeg μ ξ * conj (charFunNeg ν ξ)).re -
        (charFunNeg μ ξ * conj (charFunNeg μ ξ)).re -
        (charFunNeg ν ξ * conj (charFunNeg ν ξ)).re =
      -‖charFunNeg μ ξ - charFunNeg ν ξ‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im]
    ring
  rw [hsplit μ ν hμ hν, hsplit μ μ hμ hμ, hsplit ν ν hν hν]
  calc 2 * ((-1 : ℝ) ^ (k + 1) * ((charFunNeg μ ξ * conj (charFunNeg ν ξ)).re - S μ ν)) -
        (-1 : ℝ) ^ (k + 1) * ((charFunNeg μ ξ * conj (charFunNeg μ ξ)).re - S μ μ) -
        (-1 : ℝ) ^ (k + 1) * ((charFunNeg ν ξ * conj (charFunNeg ν ξ)).re - S ν ν)
      = (-1 : ℝ) ^ (k + 1) * ((2 * (charFunNeg μ ξ * conj (charFunNeg ν ξ)).re -
          (charFunNeg μ ξ * conj (charFunNeg μ ξ)).re -
          (charFunNeg ν ξ * conj (charFunNeg ν ξ)).re) - (2 * S μ ν - S μ μ - S ν ν)) := by ring
    _ = (-1 : ℝ) ^ (k + 1) * (-‖charFunNeg μ ξ - charFunNeg ν ξ‖ ^ 2) := by
        rw [hS, sub_zero, hnorm]
    _ = (-1 : ℝ) ^ k * ‖charFunNeg μ ξ - charFunNeg ν ξ‖ ^ 2 := by
        rw [pow_succ]; ring

end MomentCancellation

/-! ### Unified Positive & Higher-Order Energy–Fourier Representation -/

section EnergyFourierRep

private lemma tonelli_cosTaylorRem_prod {n k : ℕ} {α : ℝ}
    (hk : 2 * (k : ℝ) < α) (hk' : α < 2 * (k : ℝ) + 2)
    {ρ η : ProbMeasure n} (hρ : HasRealMoment α ρ) (hη : HasRealMoment α η) :
    Integrable (fun ξ : EuclidVec n ↦
        (‖ξ‖ ^ ((n : ℝ) + α))⁻¹ *
          ∫ p : EuclidVec n × EuclidVec n, cosTaylorRem k ⟪p.1 - p.2, ξ⟫
            ∂((ρ : Measure (EuclidVec n)).prod (η : Measure (EuclidVec n)))) ∧
      ∫ ξ : EuclidVec n, (‖ξ‖ ^ ((n : ℝ) + α))⁻¹ *
          ∫ p : EuclidVec n × EuclidVec n, cosTaylorRem k ⟪p.1 - p.2, ξ⟫
            ∂((ρ : Measure (EuclidVec n)).prod (η : Measure (EuclidVec n))) =
        energyFourierConst n α * energyCrossIntegral α ρ η := by
  have hα0 : 0 < α := lt_of_le_of_lt (by positivity) hk
  by_cases hn : n = 0
  · subst hn
    have hsub : ∀ x y : EuclidVec 0, x - y = 0 := fun _ _ ↦ Subsingleton.elim _ _
    have hinner (ξ : EuclidVec 0) :
        ∫ p : EuclidVec 0 × EuclidVec 0, cosTaylorRem k ⟪p.1 - p.2, ξ⟫
          ∂((ρ : Measure (EuclidVec 0)).prod (η : Measure (EuclidVec 0))) = 0 := by
      rw [show (fun p : EuclidVec 0 × EuclidVec 0 ↦ cosTaylorRem k ⟪p.1 - p.2, ξ⟫) =
          fun _ ↦ 0 from funext fun p ↦ by rw [hsub, inner_zero_left, cosTaylorRem_at_zero],
        integral_zero]
    have hcross0 : energyCrossIntegral α ρ η = 0 := by
      rw [energyCrossIntegral_def, show (fun p : EuclidVec 0 × EuclidVec 0 ↦ ‖p.1 - p.2‖ ^ α) =
          fun _ ↦ 0 from funext fun p ↦ by rw [hsub, norm_zero, Real.zero_rpow hα0.ne'],
        integral_zero]
    simp_rw [hinner, mul_zero]; rw [hcross0, mul_zero]
    exact ⟨integrable_zero _ _ _, integral_zero _ _⟩
  have : NeZero n := ⟨hn⟩
  let P : Measure (EuclidVec n × EuclidVec n) :=
    (ρ : Measure (EuclidVec n)).prod (η : Measure (EuclidVec n))
  let G : (EuclidVec n × EuclidVec n) → EuclidVec n → ℝ :=
    fun p ξ ↦ cosTaylorRem k ⟪p.1 - p.2, ξ⟫ / ‖ξ‖ ^ ((n : ℝ) + α)
  have hG_nn : ∀ p ξ, 0 ≤ G p ξ := fun p ξ ↦
    div_nonneg (cosTaylorRem_nonneg k _) (Real.rpow_nonneg (norm_nonneg ξ) _)
  have hG_meas : Measurable (Function.uncurry G) := by
    refine ((continuous_cosTaylorRem k).comp ?_).measurable.div
      ((continuous_norm.comp continuous_snd).measurable.pow_const _)
    exact ((continuous_fst.sub continuous_snd).comp continuous_fst).inner continuous_snd
  have hcross_int : Integrable (fun p : EuclidVec n × EuclidVec n ↦ ‖p.1 - p.2‖ ^ α) P :=
    integrable_norm_sub_rpow_of_hasRealMoment hα0.le hρ hη
  have hC_nn : 0 ≤ energyFourierConst n α := (energyFourierConst_pos hk hk').le
  have hlin_fin :
      ∫⁻ z : (EuclidVec n × EuclidVec n) × EuclidVec n, ‖G z.1 z.2‖ₑ ∂(P.prod volume) =
        ENNReal.ofReal (energyFourierConst n α * energyCrossIntegral α ρ η) := by
    have hnorm_eq :
        (fun z : (EuclidVec n × EuclidVec n) × EuclidVec n ↦ ‖G z.1 z.2‖ₑ) =
          fun z ↦ ENNReal.ofReal (G z.1 z.2) := by
      ext z
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hG_nn z.1 z.2)]
    rw [hnorm_eq,
      lintegral_prod (fun z ↦ ENNReal.ofReal (G z.1 z.2))
        (ENNReal.measurable_ofReal.comp hG_meas).aemeasurable]
    have hinner : (fun p : EuclidVec n × EuclidVec n ↦
          ∫⁻ ξ : EuclidVec n, ENNReal.ofReal (G p ξ)) =
        fun p ↦ ENNReal.ofReal (energyFourierConst n α * ‖p.1 - p.2‖ ^ α) := by
      ext p
      simpa only [G, energyFourierConst_def] using
        lintegral_cosTaylorRem_div_norm_rpow k hk hk' (p.1 - p.2)
    rw [hinner]
    simp_rw [ENNReal.ofReal_mul hC_nn]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal hcross_int
        (ae_of_all _ fun p ↦ Real.rpow_nonneg (norm_nonneg _) _),
      energyCrossIntegral_def]
  have hG_int : Integrable (Function.uncurry G) (P.prod volume) :=
    ⟨hG_meas.aestronglyMeasurable,
      show ∫⁻ z, ‖Function.uncurry G z‖ₑ ∂(P.prod volume) < ⊤ from by
        change ∫⁻ z, ‖G z.1 z.2‖ₑ ∂(P.prod volume) < ⊤
        rw [hlin_fin]
        exact ENNReal.ofReal_lt_top⟩
  have hG_int' : Integrable (fun z : (EuclidVec n × EuclidVec n) × EuclidVec n ↦ G z.1 z.2)
      (P.prod volume) := hG_int
  have houter_int := hG_int'.integral_prod_right
  have hval : ∫ ξ : EuclidVec n, (∫ p, G p ξ ∂P) =
      energyFourierConst n α * energyCrossIntegral α ρ η := by
    rw [← integral_prod_symm _ hG_int', integral_prod _ hG_int']
    have hinner_real (p : EuclidVec n × EuclidVec n) :
        ∫ ξ : EuclidVec n, G p ξ = energyFourierConst n α * ‖p.1 - p.2‖ ^ α := by
      simpa only [G, energyFourierConst_def] using
        integral_cosTaylorRem_div_norm_rpow k hk hk' (p.1 - p.2)
    simp_rw [hinner_real, integral_const_mul]
    dsimp only [P]
    rw [energyCrossIntegral_def]
  have hrew : (fun ξ : EuclidVec n ↦ ∫ p, G p ξ ∂P) = fun ξ ↦
      (‖ξ‖ ^ ((n : ℝ) + α))⁻¹ * ∫ p, cosTaylorRem k ⟪p.1 - p.2, ξ⟫ ∂P := by
    ext ξ
    simp only [G, div_eq_inv_mul, integral_const_mul]
  rw [← hrew]
  exact ⟨houter_int, hval⟩

private lemma fourier_integrand_eq_ofReal {n : ℕ} (s : ℝ) (μ ν : ProbMeasure n)
    (ξ : EuclidVec n) :
    ‖charFunNeg μ ξ - charFunNeg ν ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (-s) =
      ENNReal.ofReal (‖charFunNeg μ ξ - charFunNeg ν ξ‖ ^ 2 * ‖ξ‖ ^ (-s)) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  rw [← ofReal_norm, ← ofReal_norm ξ, ← ENNReal.ofReal_pow (norm_nonneg _),
    ENNReal.ofReal_rpow_of_pos hξpos, ← ENNReal.ofReal_mul (sq_nonneg _)]

private lemma energySign_eq_neg_one_pow {k : ℕ} {α : ℝ}
    (hk : 2 * (k : ℝ) ≤ α) (hk' : α < 2 * (k : ℝ) + 2) :
    energySign α = (-1 : ℝ) ^ k := by
  have hα0 : 0 ≤ α := le_trans (by positivity) hk
  have hfl : Int.floor (α / 2) = (k : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [energySign_def, ite_eq_left_iff.mpr (fun h ↦ absurd hα0 h), hfl, zpow_natCast]

/-- Unified Energy–Fourier representation (`2k < α < 2k + 2`): matching `k` moments and
`HasRealMoment α` imply finiteness of `ℱ_{n+α}²` and `rawEnergyQuadForm α μ ν = C_{n,α}⁻¹ ℱ²`. -/
theorem rawEnergyQuadForm_eq_fourierSqEDist {n k : ℕ} {α : ℝ}
    (hk : 2 * (k : ℝ) < α) (hk' : α < 2 * (k : ℝ) + 2)
    {μ ν : ProbMeasure n} (hμ : HasRealMoment α μ) (hν : HasRealMoment α ν)
    (heq : EqualMomentsUpTo k μ ν) :
    fourierSqEDist ((n : ℝ) + α) μ ν < ⊤ ∧
      rawEnergyQuadForm α μ ν =
        invEnergyFourierConst n α * (fourierSqEDist ((n : ℝ) + α) μ ν).toReal := by
  have hμ2k : HasRealMoment (2 * k : ℝ) μ := hμ.mono (by positivity) hk.le
  have hν2k : HasRealMoment (2 * k : ℝ) ν := hν.mono (by positivity) hk.le
  obtain ⟨hint_μν, hval_μν⟩ := tonelli_cosTaylorRem_prod hk hk' hμ hν
  obtain ⟨hint_μμ, hval_μμ⟩ := tonelli_cosTaylorRem_prod hk hk' hμ hμ
  obtain ⟨hint_νν, hval_νν⟩ := tonelli_cosTaylorRem_prod hk hk' hν hν
  let J (ρ η : ProbMeasure n) (ξ : EuclidVec n) : ℝ :=
    (‖ξ‖ ^ ((n : ℝ) + α))⁻¹ * ∫ p : EuclidVec n × EuclidVec n, cosTaylorRem k ⟪p.1 - p.2, ξ⟫
      ∂((ρ : Measure (EuclidVec n)).prod (η : Measure (EuclidVec n)))
  have hpt : ∀ ξ : EuclidVec n,
      ‖charFunNeg μ ξ - charFunNeg ν ξ‖ ^ 2 * ‖ξ‖ ^ (-((n : ℝ) + α)) =
        (-1 : ℝ) ^ k * (2 * J μ ν ξ - J μ μ ξ - J ν ν ξ) := fun ξ ↦ by
    have hq := integral_cosTaylorRem_quadForm_eq heq hμ2k hν2k ξ
    have hsq1 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← pow_add, ← two_mul]; simp
    dsimp only [J]
    rw [Real.rpow_neg (norm_nonneg ξ)]
    calc ‖charFunNeg μ ξ - charFunNeg ν ξ‖ ^ 2 * (‖ξ‖ ^ ((n : ℝ) + α))⁻¹
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
            (‖charFunNeg μ ξ - charFunNeg ν ξ‖ ^ 2 * (‖ξ‖ ^ ((n : ℝ) + α))⁻¹) := by
          rw [hsq1, one_mul]
      _ = (-1 : ℝ) ^ k * ((‖ξ‖ ^ ((n : ℝ) + α))⁻¹ *
            ((-1 : ℝ) ^ k * ‖charFunNeg μ ξ - charFunNeg ν ξ‖ ^ 2)) := by ring
      _ = (-1 : ℝ) ^ k * ((‖ξ‖ ^ ((n : ℝ) + α))⁻¹ * (2 * _ - _ - _)) := by rw [← hq]
      _ = _ := by ring
  have hcomb_int : Integrable (fun ξ : EuclidVec n ↦
      ‖charFunNeg μ ξ - charFunNeg ν ξ‖ ^ 2 * ‖ξ‖ ^ (-((n : ℝ) + α))) := by
    rw [show (fun ξ : EuclidVec n ↦
        ‖charFunNeg μ ξ - charFunNeg ν ξ‖ ^ 2 * ‖ξ‖ ^ (-((n : ℝ) + α))) =
        fun ξ ↦ (-1 : ℝ) ^ k * (2 * J μ ν ξ - J μ μ ξ - J ν ν ξ) from funext hpt]
    exact (((hint_μν.const_mul 2).sub hint_μμ).sub hint_νν).const_mul _
  have hnn : 0 ≤ᵐ[(volume : Measure (EuclidVec n))] fun ξ : EuclidVec n ↦
      ‖charFunNeg μ ξ - charFunNeg ν ξ‖ ^ 2 * ‖ξ‖ ^ (-((n : ℝ) + α)) :=
    ae_of_all _ fun ξ ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg ξ) _)
  have hlin_eq : fourierSqEDist ((n : ℝ) + α) μ ν = ENNReal.ofReal
      (∫ ξ : EuclidVec n, ‖charFunNeg μ ξ - charFunNeg ν ξ‖ ^ 2 * ‖ξ‖ ^ (-((n : ℝ) + α))) := by
    rw [ofReal_integral_eq_lintegral_ofReal hcomb_int hnn, fourierSqEDist_def]
    exact lintegral_congr fun ξ ↦ fourier_integrand_eq_ofReal ((n : ℝ) + α) μ ν ξ
  have hfin : fourierSqEDist ((n : ℝ) + α) μ ν < ⊤ := hlin_eq ▸ ENNReal.ofReal_lt_top
  have htoReal : (fourierSqEDist ((n : ℝ) + α) μ ν).toReal =
      ∫ ξ : EuclidVec n, ‖charFunNeg μ ξ - charFunNeg ν ξ‖ ^ 2 * ‖ξ‖ ^ (-((n : ℝ) + α)) := by
    rw [hlin_eq, ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]
  have hquad_eq : energyFourierConst n α * rawEnergyQuadForm α μ ν =
      (fourierSqEDist ((n : ℝ) + α) μ ν).toReal := by
    have hsign : energySign α = (-1 : ℝ) ^ k := energySign_eq_neg_one_pow hk.le hk'
    calc energyFourierConst n α * rawEnergyQuadForm α μ ν
        = (-1 : ℝ) ^ k * (2 * (energyFourierConst n α * energyCrossIntegral α μ ν) -
            energyFourierConst n α * energyCrossIntegral α μ μ -
            energyFourierConst n α * energyCrossIntegral α ν ν) := by
          rw [rawEnergyQuadForm_def, hsign]; ring
      _ = (-1 : ℝ) ^ k * (2 * (∫ ξ, J μ ν ξ) - (∫ ξ, J μ μ ξ) - (∫ ξ, J ν ν ξ)) := by
          rw [hval_μν, hval_μμ, hval_νν]
      _ = ∫ ξ : EuclidVec n, (-1 : ℝ) ^ k * (2 * J μ ν ξ - J μ μ ξ - J ν ν ξ) := by
          have hint1 : Integrable (fun ξ ↦ 2 * J μ ν ξ) := hint_μν.const_mul 2
          have hint2 : Integrable (fun ξ ↦ 2 * J μ ν ξ - J μ μ ξ) := hint1.sub hint_μμ
          dsimp only [J] at hint1 hint2 ⊢
          symm
          rw [integral_const_mul, integral_sub hint2 hint_νν, integral_sub hint1 hint_μμ,
            integral_const_mul]
      _ = (fourierSqEDist ((n : ℝ) + α) μ ν).toReal := by
          rw [htoReal]; exact integral_congr_ae (.of_forall fun ξ ↦ (hpt ξ).symm)
  have hCpos : energyFourierConst n α ≠ 0 := (energyFourierConst_pos hk hk').ne'
  refine ⟨hfin, ?_⟩
  rw [invEnergyFourierConst_def, ← hquad_eq, inv_mul_cancel_left₀ hCpos]

/-- Finiteness of `fourierSqEDist (n + α) μ ν` for `2k < α < 2k + 2` under `HasRealMoment α`
and `EqualMomentsUpTo k`. -/
theorem fourierSqEDist_add_lt_top {n k : ℕ} {α : ℝ}
    (hk : 2 * (k : ℝ) < α) (hk' : α < 2 * (k : ℝ) + 2)
    {μ ν : ProbMeasure n} (hμ : HasRealMoment α μ) (hν : HasRealMoment α ν)
    (heq : EqualMomentsUpTo k μ ν) : fourierSqEDist ((n : ℝ) + α) μ ν < ⊤ :=
  (rawEnergyQuadForm_eq_fourierSqEDist hk hk' hμ hν heq).1

/-- Nonnegativity of `rawEnergyQuadForm α μ ν` for `2k < α < 2k + 2` under `HasRealMoment α`
and `EqualMomentsUpTo k`. -/
theorem rawEnergyQuadForm_nonneg_of_equalMomentsUpTo {n k : ℕ} {α : ℝ}
    (hk : 2 * (k : ℝ) < α) (hk' : α < 2 * (k : ℝ) + 2)
    {μ ν : ProbMeasure n} (hμ : HasRealMoment α μ) (hν : HasRealMoment α ν)
    (heq : EqualMomentsUpTo k μ ν) : 0 ≤ rawEnergyQuadForm α μ ν := by
  rw [(rawEnergyQuadForm_eq_fourierSqEDist hk hk' hμ hν heq).2]
  exact mul_nonneg (invEnergyFourierConst_pos hk hk').le ENNReal.toReal_nonneg

/-- On matching `k` moments for `2k < α < 2k + 2`, `energySq α μ ν = rawEnergyQuadForm α μ ν`. -/
theorem energySq_eq_rawEnergyQuadForm_of_equalMomentsUpTo {n k : ℕ} {α : ℝ}
    (hk : 2 * (k : ℝ) < α) (hk' : α < 2 * (k : ℝ) + 2)
    {μ ν : ProbMeasure n} (hμ : HasRealMoment α μ) (hν : HasRealMoment α ν)
    (heq : EqualMomentsUpTo k μ ν) : energySq α μ ν = rawEnergyQuadForm α μ ν := by
  rw [energySq_def, max_eq_left (rawEnergyQuadForm_nonneg_of_equalMomentsUpTo hk hk' hμ hν heq)]

/-- Higher-order Energy–Fourier identity (`2k < α < 2k + 2`): for all `n : ℕ`,
`ℰ_α(μ, ν) = √(C_{n, α}⁻¹) ℱ_{n + α}(μ, ν)` under `HasRealMoment α` and `EqualMomentsUpTo k`. -/
theorem higherEnergyFourier_eq {n k : ℕ} {α : ℝ}
    (hk : 2 * (k : ℝ) < α) (hk' : α < 2 * (k : ℝ) + 2)
    {μ ν : ProbMeasure n} (hμ : HasRealMoment α μ) (hν : HasRealMoment α ν)
    (heq : EqualMomentsUpTo k μ ν) :
    energyDiv α μ ν =
      √((energyFourierConst n α)⁻¹) * fourierDiv ((n : ℝ) + α) μ ν := by
  have hinv_nn : 0 ≤ (energyFourierConst n α)⁻¹ := (invEnergyFourierConst_pos hk hk').le
  rw [energyDiv_def, energySq_eq_rawEnergyQuadForm_of_equalMomentsUpTo hk hk' hμ hν heq,
    (rawEnergyQuadForm_eq_fourierSqEDist hk hk' hμ hν heq).2, invEnergyFourierConst_def,
    Real.sqrt_mul hinv_nn, fourierDiv_def, fourierDivEDist_def]
  simp_rw [Real.sqrt_eq_rpow]; rw [ENNReal.toReal_rpow]

/-- Positive Energy–Fourier identity (`0 < α < 2`): for all `n : ℕ` and `HasRealMoment α`,
`ℰ_α(μ, ν) = √(C_{n, α}⁻¹) ℱ_{n + α}(μ, ν)`. -/
theorem posEnergyFourier_eq {n : ℕ} {α : ℝ} (h0 : 0 < α) (h2 : α < 2)
    {μ ν : ProbMeasure n} (hμ : HasRealMoment α μ) (hν : HasRealMoment α ν) :
    energyDiv α μ ν =
      √((energyFourierConst n α)⁻¹) * fourierDiv ((n : ℝ) + α) μ ν :=
  higherEnergyFourier_eq (k := 0) (by simpa using h0) (by simpa using h2) hμ hν
    (equalMomentsUpTo_zero μ ν)

/-- Unclamped equality `energySq α μ ν = rawEnergyQuadForm α μ ν` for `0 < α < 2`. -/
theorem energySq_eq_rawEnergyQuadForm_pos {n : ℕ} {α : ℝ} (h0 : 0 < α) (h2 : α < 2)
    {μ ν : ProbMeasure n} (hμ : HasRealMoment α μ) (hν : HasRealMoment α ν) :
    energySq α μ ν = rawEnergyQuadForm α μ ν :=
  energySq_eq_rawEnergyQuadForm_of_equalMomentsUpTo (k := 0)
    (by simpa using h0) (by simpa using h2) hμ hν (equalMomentsUpTo_zero μ ν)

/-- Special `α = 1` Energy–Fourier identity:
`ℰ_1²(μ, ν) = (Γ((n+1)/2) / π^{(n+1)/2}) ℱ_{n+1}²(μ, ν)`. -/
theorem energySq_one_eq_fourier {n : ℕ} {μ ν : ProbMeasure n}
    (hμ : HasRealMoment 1 μ) (hν : HasRealMoment 1 ν) :
    energySq 1 μ ν =
      (Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2)) *
        (fourierSqEDist ((n : ℝ) + 1) μ ν).toReal := by
  rw [energySq_eq_rawEnergyQuadForm_pos zero_lt_one one_lt_two hμ hν,
    (rawEnergyQuadForm_eq_fourierSqEDist (k := 0) (by norm_num) (by norm_num) hμ hν
      (equalMomentsUpTo_zero μ ν)).2,
    invEnergyFourierConst_one]

end EnergyFourierRep

/-! ### Moment Fibers, Metric Property, and Convolution Sub-additivity -/

section MetricAndSubadditivity

/-- Moment fiber `{μ ∈ 𝒫_α(ℝⁿ) | EqualMomentsUpTo ⌊α / 2⌋ μ μ₀}` on which `ℰ_α` acts as a
metric (for `α ∉ 2ℕ`) and satisfies convolution and convex-convolution sub-additivity. -/
@[expose] def energyMomentFiber (n : ℕ) (α : ℝ) (μ₀ : ProbMeasure n) : Set (ProbMeasure n) :=
  {μ | HasRealMoment α μ ∧ EqualMomentsUpTo (Int.toNat (Int.floor (α / 2))) μ μ₀}

/-- Unfolding identity for `energyMomentFiber n α μ₀`. -/
theorem energyMomentFiber_def (n : ℕ) (α : ℝ) (μ₀ : ProbMeasure n) :
    energyMomentFiber n α μ₀ =
      {μ | HasRealMoment α μ ∧ EqualMomentsUpTo (Int.toNat (Int.floor (α / 2))) μ μ₀} := rfl

/-- Membership characterization for `energyMomentFiber n α μ₀`. -/
@[grind =]
theorem mem_energyMomentFiber_iff {n : ℕ} {α : ℝ} {μ₀ μ : ProbMeasure n} :
    μ ∈ energyMomentFiber n α μ₀ ↔
      HasRealMoment α μ ∧ EqualMomentsUpTo (Int.toNat (Int.floor (α / 2))) μ μ₀ := Iff.rfl

/-- On `[2k, 2k + 2)`, `Int.toNat (Int.floor (α / 2))` equals `k`. -/
theorem floor_half_toNat_eq {k : ℕ} {α : ℝ} (hk : 2 * (k : ℝ) ≤ α)
    (hk' : α < 2 * (k : ℝ) + 2) : Int.toNat (Int.floor (α / 2)) = k := by
  have hfl : Int.floor (α / 2) = (k : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [hfl, Int.toNat_natCast]

/-- On `0 ≤ α < 2`, `energyMomentFiber n α μ₀` coincides with `{μ | HasRealMoment α μ}`. -/
theorem energyMomentFiber_of_lt_two {n : ℕ} {α : ℝ} (h0 : 0 ≤ α) (h2 : α < 2)
    (μ₀ : ProbMeasure n) : energyMomentFiber n α μ₀ = {μ | HasRealMoment α μ} := by
  ext μ
  rw [mem_energyMomentFiber_iff, Set.mem_ofPred_eq,
    floor_half_toNat_eq (k := 0) (by simpa using h0) (by simpa using h2)]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, equalMomentsUpTo_zero μ μ₀⟩⟩

/-- Metric property on moment fibers (`2k < α < 2k + 2`). -/
theorem isDivMetricOn_energyDiv_momentFiber {n k : ℕ} {α : ℝ}
    (hk : 2 * (k : ℝ) < α) (hk' : α < 2 * (k : ℝ) + 2) (μ₀ : ProbMeasure n) :
    IsDivMetricOn (energyDiv α) (energyMomentFiber n α μ₀) := by
  have hk_idx : Int.toNat (Int.floor (α / 2)) = k := floor_half_toNat_eq hk.le hk'
  have hc_pos : 0 < √((energyFourierConst n α)⁻¹) :=
    Real.sqrt_pos.mpr (invEnergyFourierConst_pos hk hk')
  have heq_of_mem {μ ν : ProbMeasure n} (hμ : μ ∈ energyMomentFiber n α μ₀)
      (hν : ν ∈ energyMomentFiber n α μ₀) : EqualMomentsUpTo k μ ν := by
    rw [mem_energyMomentFiber_iff, hk_idx] at hμ hν
    exact hμ.2.trans hν.2.symm
  have hfin {μ ν : ProbMeasure n} (hμ : μ ∈ energyMomentFiber n α μ₀)
      (hν : ν ∈ energyMomentFiber n α μ₀) :
      fourierDivEDist ((n : ℝ) + α) μ ν ≠ ⊤ := by
    rw [fourierDivEDist_def]
    exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (fourierSqEDist_add_lt_top hk hk' hμ.1 hν.1 (heq_of_mem hμ hν)).ne).ne
  refine
    { nonneg := fun μ _ ν _ ↦ energyDiv_nonneg α μ ν
      eq_zero_iff := fun μ hμ ν hν ↦ ?_
      symm := fun μ _ ν _ ↦ energyDiv_symm α μ ν
      triangle := fun μ hμ ν hν ζ hζ ↦ ?_ }
  · rw [higherEnergyFourier_eq hk hk' hμ.1 hν.1 (heq_of_mem hμ hν),
      mul_eq_zero, or_iff_right hc_pos.ne', fourierDiv_def, ENNReal.toReal_eq_zero_iff,
      or_iff_left (hfin hμ hν), fourierDivEDist_eq_zero_iff]
  · rw [higherEnergyFourier_eq hk hk' hμ.1 hν.1 (heq_of_mem hμ hν),
      higherEnergyFourier_eq hk hk' hμ.1 hζ.1 (heq_of_mem hμ hζ),
      higherEnergyFourier_eq hk hk' hζ.1 hν.1 (heq_of_mem hζ hν),
      ← mul_add, fourierDiv_def, fourierDiv_def, fourierDiv_def,
      ← ENNReal.toReal_add (hfin hμ hζ) (hfin hζ hν)]
    exact mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin hμ hζ, hfin hζ hν⟩)
        (fourierDivEDist_triangle ((n : ℝ) + α) μ ν ζ)) hc_pos.le

/-- Metric property of `energyDiv α` on `{μ | HasRealMoment α μ}` for `0 < α < 2`. -/
theorem isDivMetricOn_energyDiv_pos {n : ℕ} {α : ℝ} (h0 : 0 < α) (h2 : α < 2) :
    IsDivMetricOn (energyDiv α) {μ : ProbMeasure n | HasRealMoment α μ} := by
  rw [← energyMomentFiber_of_lt_two h0.le h2 (probDirac 0)]
  exact isDivMetricOn_energyDiv_momentFiber (k := 0) (by simpa using h0) (by simpa using h2)
    (probDirac 0)

private def energyPolyFactorA {n : ℕ} : Fin n × Fin 3 → EuclidVec n → ℝ
  | (i, 0), x => x i ^ 2 | (i, 1), x => (-2) * x i | (_, 2), _ => 1
private def energyPolyFactorB {n : ℕ} : Fin n × Fin 3 → EuclidVec n → ℝ
  | (_, 0), _ => 1 | (i, 1), y => y i | (i, 2), y => y i ^ 2
private def energyPolyDegA {n : ℕ} (p : Fin n × Fin 3) : ℕ :=
  match p.2 with | 0 => 2 | 1 => 1 | 2 => 0
private def energyPolyDegB {n : ℕ} (p : Fin n × Fin 3) : ℕ := 2 - energyPolyDegA p

private abbrev IsMultilinearMonom {n : ℕ} (d : ℕ) (f : EuclidVec n → ℝ) : Prop :=
  ∃ (c : ℝ) (v : Fin d → EuclidVec n), ∀ x : EuclidVec n, f x = c * ∏ m : Fin d, ⟪x, v m⟫

private lemma isMultilinearMonom_prod {n : ℕ} (F : Fin n × Fin 3 → EuclidVec n → ℝ)
    (deg : Fin n × Fin 3 → ℕ) (hF : ∀ p, IsMultilinearMonom (deg p) (F p))
    (k : ℕ) (σ : Fin k → Fin n × Fin 3) :
    IsMultilinearMonom (∑ j : Fin k, deg (σ j)) (fun x ↦ ∏ j : Fin k, F (σ j) x) := by
  induction k with
  | zero => exact ⟨1, Fin.elim0, fun _ ↦ by simp⟩
  | succ k ih =>
    obtain ⟨c, v, hv⟩ := ih (fun j ↦ σ j.succ)
    obtain ⟨c₀, v₀, hv₀⟩ := hF (σ 0)
    have hcard : ∑ j : Fin (k + 1), deg (σ j) =
        deg (σ 0) + ∑ j : Fin k, deg (σ j.succ) := Fin.sum_univ_succ (fun j ↦ deg (σ j))
    let e := finCongr hcard
    refine ⟨c₀ * c, fun m ↦ Fin.append v₀ v (e m), fun x ↦ ?_⟩
    have hvx : (∏ i : Fin k, F (σ i.succ) x) = c * ∏ m, ⟪x, v m⟫ := hv x
    dsimp only
    rw [Fin.prod_univ_succ, hv₀ x, hvx,
      Fintype.prod_equiv e (fun m ↦ ⟪x, Fin.append v₀ v (e m)⟫)
        (fun m ↦ ⟪x, Fin.append v₀ v m⟫) (fun _ ↦ rfl),
      Fin.prod_univ_add]
    simp_rw [Fin.append_left, Fin.append_right]; ring

private lemma energyPolyFactorA_monom {n : ℕ} (p : Fin n × Fin 3) :
    IsMultilinearMonom (energyPolyDegA p) (energyPolyFactorA p) := by
  rcases p with ⟨i, c3⟩; fin_cases c3
  · refine ⟨1, fun _ ↦ EuclideanSpace.single i 1, fun x ↦ ?_⟩
    change energyPolyFactorA (i, 0) x = 1 * ∏ _ : Fin 2, ⟪x, EuclideanSpace.single i 1⟫
    rw [Fin.prod_univ_two]; simp [energyPolyFactorA, EuclideanSpace.inner_single_right, sq]
  · refine ⟨-2, fun _ ↦ EuclideanSpace.single i 1, fun x ↦ ?_⟩
    change energyPolyFactorA (i, 1) x = (-2) * ∏ _ : Fin 1, ⟪x, EuclideanSpace.single i 1⟫
    rw [Fin.prod_univ_one]; simp [energyPolyFactorA, EuclideanSpace.inner_single_right]
  · refine ⟨1, Fin.elim0, fun x ↦ ?_⟩
    change energyPolyFactorA (i, 2) x = 1 * ∏ m : Fin 0, ⟪x, m.elim0⟫
    rw [Fin.prod_univ_zero]; simp [energyPolyFactorA]

private lemma energyPolyFactorB_monom {n : ℕ} (p : Fin n × Fin 3) :
    IsMultilinearMonom (energyPolyDegB p) (energyPolyFactorB p) := by
  rcases p with ⟨i, c3⟩; fin_cases c3
  · refine ⟨1, Fin.elim0, fun y ↦ ?_⟩
    change energyPolyFactorB (i, 0) y = 1 * ∏ m : Fin 0, ⟪y, m.elim0⟫
    rw [Fin.prod_univ_zero]; simp [energyPolyFactorB]
  · refine ⟨1, fun _ ↦ EuclideanSpace.single i 1, fun y ↦ ?_⟩
    change energyPolyFactorB (i, 1) y = 1 * ∏ _ : Fin 1, ⟪y, EuclideanSpace.single i 1⟫
    rw [Fin.prod_univ_one]; simp [energyPolyFactorB, EuclideanSpace.inner_single_right]
  · refine ⟨1, fun _ ↦ EuclideanSpace.single i 1, fun y ↦ ?_⟩
    change energyPolyFactorB (i, 2) y = 1 * ∏ _ : Fin 2, ⟪y, EuclideanSpace.single i 1⟫
    rw [Fin.prod_univ_two]; simp [energyPolyFactorB, EuclideanSpace.inner_single_right, sq]

private lemma energyPolyDegA_add_degB {n : ℕ} (p : Fin n × Fin 3) :
    energyPolyDegA p + energyPolyDegB p = 2 := by
  rcases p with ⟨i, c3⟩; fin_cases c3 <;> rfl

private lemma integrable_of_isMultilinearMonom {n d k : ℕ} {f : EuclidVec n → ℝ}
    (hdk : d ≤ 2 * k) (hf : IsMultilinearMonom d f) {μ : ProbMeasure n}
    (hμ : HasRealMoment (2 * k : ℝ) μ) :
    Integrable f (μ : Measure (EuclidVec n)) := by
  obtain ⟨c, v, hv⟩ := hf
  have hμd := hasRealMoment_iff.mp (hμ.mono (Nat.cast_nonneg d) (by exact_mod_cast hdk))
  refine (((hμd.const_mul (∏ m : Fin d, ‖v m‖)).mono' (by fun_prop)
      (.of_forall fun x ↦ ?_)).const_mul c).congr (.of_forall fun x ↦ (hv x).symm)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  calc ∏ m : Fin d, |⟪x, v m⟫| ≤ ∏ m : Fin d, ‖x‖ * ‖v m‖ := Finset.prod_le_prod₀
        (fun _ _ ↦ abs_nonneg _) fun m _ ↦ abs_real_inner_le_norm x (v m)
    _ = (∏ m : Fin d, ‖v m‖) * ‖x‖ ^ (d : ℝ) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, mul_comm,
          Real.rpow_natCast]

/-- Matching moments up to order `k` already suffice to annihilate `rawEnergyQuadForm (2 * k)`. -/
theorem rawEnergyQuadForm_two_nat_eq_zero_of_equalMomentsUpTo_half {n : ℕ} (k : ℕ)
    {μ ν : ProbMeasure n} (heq : EqualMomentsUpTo k μ ν)
    (hμ : HasRealMoment (2 * k : ℝ) μ) (hν : HasRealMoment (2 * k : ℝ) ν) :
    rawEnergyQuadForm (2 * k : ℝ) μ ν = 0 := by
  have hsq (x y : EuclidVec n) :
      ‖x - y‖ ^ 2 = ∑ p : Fin n × Fin 3, energyPolyFactorA p x * energyPolyFactorB p y := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_three]
    simp only [energyPolyFactorA, energyPolyFactorB, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    ring
  have hdeg_sum (σ : Fin k → Fin n × Fin 3) :
      (∑ j : Fin k, energyPolyDegA (σ j)) + (∑ j : Fin k, energyPolyDegB (σ j)) = 2 * k := by
    rw [← Finset.sum_add_distrib]
    simp_rw [energyPolyDegA_add_degB, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_comm]
  have hcross (ρ η : ProbMeasure n) (hρ : HasRealMoment (2 * k : ℝ) ρ)
      (hη : HasRealMoment (2 * k : ℝ) η) : energyCrossIntegral (2 * k : ℝ) ρ η =
        ∑ σ : Fin k → Fin n × Fin 3,
          (∫ x, ∏ j : Fin k, energyPolyFactorA (σ j) x ∂(ρ : Measure (EuclidVec n))) *
          (∫ y, ∏ j : Fin k, energyPolyFactorB (σ j) y ∂(η : Measure (EuclidVec n))) := by
    rw [energyCrossIntegral_def, show (fun p : EuclidVec n × EuclidVec n ↦
          ‖p.1 - p.2‖ ^ (2 * (k : ℝ))) = fun p ↦ ∑ σ : Fin k → Fin n × Fin 3,
          (∏ j : Fin k, energyPolyFactorA (σ j) p.1) *
            (∏ j : Fin k, energyPolyFactorB (σ j) p.2) from
        funext fun p ↦ by
          rw [show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
            pow_mul, hsq, Fintype.sum_pow]
          exact Finset.sum_congr rfl fun σ _ ↦ Finset.prod_mul_distrib,
      integral_finsetSum _ fun σ _ ↦
        (integrable_of_isMultilinearMonom (by have := hdeg_sum σ; omega)
          (isMultilinearMonom_prod energyPolyFactorA energyPolyDegA energyPolyFactorA_monom k σ)
          hρ).mul_prod
        (integrable_of_isMultilinearMonom (by have := hdeg_sum σ; omega)
          (isMultilinearMonom_prod energyPolyFactorB energyPolyDegB energyPolyFactorB_monom k σ)
          hη)]
    exact Finset.sum_congr rfl fun σ _ ↦ integral_prod_mul
      (f := fun x ↦ ∏ j : Fin k, energyPolyFactorA (σ j) x)
      (g := fun y ↦ ∏ j : Fin k, energyPolyFactorB (σ j) y)
  have hsymm : energyCrossIntegral (2 * k : ℝ) μ ν = energyCrossIntegral (2 * k : ℝ) ν μ :=
    energyCrossIntegral_symm (2 * k : ℝ) μ ν
  have h2e : 2 * energyCrossIntegral (2 * k : ℝ) μ ν =
      energyCrossIntegral (2 * k : ℝ) μ ν + energyCrossIntegral (2 * k : ℝ) ν μ := by
    rw [two_mul, hsymm]
  rw [rawEnergyQuadForm_def, h2e, hcross μ ν hμ hν, hcross ν μ hν hμ,
    hcross μ μ hμ hμ, hcross ν ν hν hν,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hsum0 : Finset.sum Finset.univ (fun σ : Fin k → Fin n × Fin 3 ↦
      (∫ x, ∏ j : Fin k, energyPolyFactorA (σ j) x ∂(μ : Measure (EuclidVec n))) *
        (∫ y, ∏ j : Fin k, energyPolyFactorB (σ j) y ∂(ν : Measure (EuclidVec n))) +
      (∫ x, ∏ j : Fin k, energyPolyFactorA (σ j) x ∂(ν : Measure (EuclidVec n))) *
        (∫ y, ∏ j : Fin k, energyPolyFactorB (σ j) y ∂(μ : Measure (EuclidVec n))) -
      (∫ x, ∏ j : Fin k, energyPolyFactorA (σ j) x ∂(μ : Measure (EuclidVec n))) *
        (∫ y, ∏ j : Fin k, energyPolyFactorB (σ j) y ∂(μ : Measure (EuclidVec n))) -
      (∫ x, ∏ j : Fin k, energyPolyFactorA (σ j) x ∂(ν : Measure (EuclidVec n))) *
        (∫ y, ∏ j : Fin k, energyPolyFactorB (σ j) y ∂(ν : Measure (EuclidVec n)))) = 0 := by
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    let A (ρ : ProbMeasure n) : ℝ :=
      ∫ x, ∏ j : Fin k, energyPolyFactorA (σ j) x ∂(ρ : Measure (EuclidVec n))
    let B (ρ : ProbMeasure n) : ℝ :=
      ∫ y, ∏ j : Fin k, energyPolyFactorB (σ j) y ∂(ρ : Measure (EuclidVec n))
    change A μ * B ν + A ν * B μ - A μ * B μ - A ν * B ν = 0
    rw [show A μ * B ν + A ν * B μ - A μ * B μ - A ν * B ν =
      -(A μ - A ν) * (B μ - B ν) by ring]
    rcases Nat.le_or_le (∑ j : Fin k, energyPolyDegA (σ j)) k with hA | hB
    · obtain ⟨c, v, hv⟩ :=
        isMultilinearMonom_prod energyPolyFactorA energyPolyDegA energyPolyFactorA_monom k σ
      have hAeq : A μ = A ν := by simp_rw [A, hv, integral_const_mul, heq.2.2 _ hA v]
      rw [hAeq, sub_self, neg_zero, zero_mul]
    · have hBle : ∑ j : Fin k, energyPolyDegB (σ j) ≤ k := by have := hdeg_sum σ; omega
      obtain ⟨c, v, hv⟩ :=
        isMultilinearMonom_prod energyPolyFactorB energyPolyDegB energyPolyFactorB_monom k σ
      have hBeq : B μ = B ν := by simp_rw [B, hv, integral_const_mul, heq.2.2 _ hBle v]
      rw [hBeq, sub_self, mul_zero]
  rw [hsum0, mul_zero]

/-- Vanishing of `energyDiv (2 * k)` under matching moments up to order `k`. -/
theorem energyDiv_two_nat_eq_zero_of_equalMomentsUpTo_half {n : ℕ} (k : ℕ)
    {μ ν : ProbMeasure n} (heq : EqualMomentsUpTo k μ ν)
    (hμ : HasRealMoment (2 * k : ℝ) μ) (hν : HasRealMoment (2 * k : ℝ) ν) :
    energyDiv (2 * k : ℝ) μ ν = 0 := by
  rw [energyDiv_def, energySq_def,
    rawEnergyQuadForm_two_nat_eq_zero_of_equalMomentsUpTo_half k heq hμ hν]
  simp

/-- Convolution sub-additivity of `fourierDivEDist s` for any `s : ℝ`. -/
theorem fourierDivEDist_probConv_le {n : ℕ} (s : ℝ) (μ₁ ν₁ μ₂ ν₂ : ProbMeasure n) :
    fourierDivEDist s (probConv μ₁ μ₂) (probConv ν₁ ν₂) ≤
      fourierDivEDist s μ₁ ν₁ + fourierDivEDist s μ₂ ν₂ := by
  let f₁ : EuclidVec n → ℂ := fun ξ ↦ (charFunNeg μ₁ ξ - charFunNeg ν₁ ξ) * charFunNeg μ₂ ξ
  let f₂ : EuclidVec n → ℂ := fun ξ ↦ charFunNeg ν₁ ξ * (charFunNeg μ₂ ξ - charFunNeg ν₂ ξ)
  have hdecomp : (fun ξ : EuclidVec n ↦
        charFunNeg (probConv μ₁ μ₂) ξ - charFunNeg (probConv ν₁ ν₂) ξ) = f₁ + f₂ := by
    ext ξ; simp only [f₁, f₂, Pi.add_apply, charFunNeg_probConv]; ring
  have hf₁_m : AEStronglyMeasurable f₁ (fourierMeasure s) :=
    (((continuous_charFunNeg μ₁).sub (continuous_charFunNeg ν₁)).mul
      (continuous_charFunNeg μ₂)).aestronglyMeasurable
  have hf₂_m : AEStronglyMeasurable f₂ (fourierMeasure s) :=
    ((continuous_charFunNeg ν₁).mul
      ((continuous_charFunNeg μ₂).sub (continuous_charFunNeg ν₂))).aestronglyMeasurable
  have hf₁ : eLpNorm f₁ 2 (fourierMeasure s) ≤ fourierDivEDist s μ₁ ν₁ := by
    rw [fourierDivEDist_eq_eLpNorm]
    refine eLpNorm_mono_eNorm hf₁_m fun ξ ↦ ?_
    dsimp only [f₁]
    rw [eNorm_mul]
    have hbd : ‖charFunNeg μ₂ ξ‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ENNReal.ofReal_le_one]; exact norm_charFunNeg_le_one μ₂ ξ
    calc ‖charFunNeg μ₁ ξ - charFunNeg ν₁ ξ‖ₑ * ‖charFunNeg μ₂ ξ‖ₑ
        ≤ ‖charFunNeg μ₁ ξ - charFunNeg ν₁ ξ‖ₑ * 1 := mul_le_mul_right hbd _
      _ = ‖charFunNeg μ₁ ξ - charFunNeg ν₁ ξ‖ₑ := mul_one _
  have hf₂ : eLpNorm f₂ 2 (fourierMeasure s) ≤ fourierDivEDist s μ₂ ν₂ := by
    rw [fourierDivEDist_eq_eLpNorm]
    refine eLpNorm_mono_eNorm hf₂_m fun ξ ↦ ?_
    dsimp only [f₂]
    rw [eNorm_mul]
    have hbd : ‖charFunNeg ν₁ ξ‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ENNReal.ofReal_le_one]; exact norm_charFunNeg_le_one ν₁ ξ
    calc ‖charFunNeg ν₁ ξ‖ₑ * ‖charFunNeg μ₂ ξ - charFunNeg ν₂ ξ‖ₑ
        ≤ 1 * ‖charFunNeg μ₂ ξ - charFunNeg ν₂ ξ‖ₑ := mul_le_mul_left hbd _
      _ = ‖charFunNeg μ₂ ξ - charFunNeg ν₂ ξ‖ₑ := one_mul _
  rw [fourierDivEDist_eq_eLpNorm, hdecomp]
  exact (eLpNorm_add_le one_le_two).trans (add_le_add hf₁ hf₂)

/-- Pairwise convolution sub-additivity of `energyDiv α` for all `α ≥ 0` (covering both
`2k < α < 2k + 2` and `α = 2k`). -/
theorem conv_le_add {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {μ₁ ν₁ μ₂ ν₂ : ProbMeasure n}
    (hμ₁ : HasRealMoment α μ₁) (hν₁ : HasRealMoment α ν₁)
    (hμ₂ : HasRealMoment α μ₂) (hν₂ : HasRealMoment α ν₂)
    (heq₁ : EqualMomentsUpTo (Int.toNat (Int.floor (α / 2))) μ₁ ν₁)
    (heq₂ : EqualMomentsUpTo (Int.toNat (Int.floor (α / 2))) μ₂ ν₂) :
    energyDiv α (probConv μ₁ μ₂) (probConv ν₁ ν₂) ≤
      energyDiv α μ₁ ν₁ + energyDiv α μ₂ ν₂ := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · simp [energyDiv_zero]
  let k : ℕ := Int.toNat (Int.floor (α / 2))
  have hk_nonneg : 0 ≤ Int.floor (α / 2) := Int.floor_nonneg.mpr (half_pos hα_pos).le
  have hk_cast : (k : ℝ) = (Int.floor (α / 2) : ℝ) := by
    simp only [k]; exact_mod_cast Int.toNat_of_nonneg hk_nonneg
  have h2k_le : 2 * (k : ℝ) ≤ α := by
    rw [hk_cast]; linarith [Int.floor_le (α / 2)]
  have h_lt_2k2 : α < 2 * (k : ℝ) + 2 := by
    rw [hk_cast]; linarith [Int.lt_floor_add_one (α / 2)]
  have heq_conv : EqualMomentsUpTo k (probConv μ₁ μ₂) (probConv ν₁ ν₂) :=
    EqualMomentsUpTo.conv heq₁ heq₂
  have hμc : HasRealMoment α (probConv μ₁ μ₂) := hμ₁.conv hα hμ₂
  have hνc : HasRealMoment α (probConv ν₁ ν₂) := hν₁.conv hα hν₂
  rcases eq_or_lt_of_le h2k_le with h2k_eq | h2k_lt
  · have hα_eq : α = (2 * k : ℝ) := by linarith
    rw [hα_eq] at hμc hνc ⊢
    rw [energyDiv_two_nat_eq_zero_of_equalMomentsUpTo_half k heq_conv hμc hνc]
    exact add_nonneg (energyDiv_nonneg _ _ _) (energyDiv_nonneg _ _ _)
  · have hc_nn : 0 ≤ √((energyFourierConst n α)⁻¹) := Real.sqrt_nonneg _
    have hfin1 : fourierDivEDist ((n : ℝ) + α) μ₁ ν₁ ≠ ⊤ := by
      rw [fourierDivEDist_def]
      exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
        (fourierSqEDist_add_lt_top h2k_lt h_lt_2k2 hμ₁ hν₁ heq₁).ne).ne
    have hfin2 : fourierDivEDist ((n : ℝ) + α) μ₂ ν₂ ≠ ⊤ := by
      rw [fourierDivEDist_def]
      exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
        (fourierSqEDist_add_lt_top h2k_lt h_lt_2k2 hμ₂ hν₂ heq₂).ne).ne
    rw [higherEnergyFourier_eq h2k_lt h_lt_2k2 hμc hνc heq_conv,
      higherEnergyFourier_eq h2k_lt h_lt_2k2 hμ₁ hν₁ heq₁,
      higherEnergyFourier_eq h2k_lt h_lt_2k2 hμ₂ hν₂ heq₂,
      ← mul_add, fourierDiv_def, fourierDiv_def, fourierDiv_def,
      ← ENNReal.toReal_add hfin1 hfin2]
    exact mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩)
        (fourierDivEDist_probConv_le ((n : ℝ) + α) μ₁ ν₁ μ₂ ν₂)) hc_nn

/-- Convolution sub-additivity of `energyDiv α` on `energyMomentFiber n α μ₀` for all `α ≥ 0`. -/
theorem isConvSubadditiveOn_energyDiv_momentFiber {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (μ₀ : ProbMeasure n) :
    IsConvSubadditiveOn (energyDiv α) (energyMomentFiber n α μ₀) := by
  intro μ hμ ν hν ρ hρ η hη
  rw [mem_energyMomentFiber_iff] at hμ hν hρ hη
  exact conv_le_add hα hμ.1 hν.1 hρ.1 hη.1 (hμ.2.trans hν.2.symm) (hρ.2.trans hη.2.symm)

/-- Convolution sub-additivity of `energyDiv α` on `{μ | HasRealMoment α μ}` for `0 < α < 2`. -/
theorem isConvSubadditiveOn_energyDiv_pos {n : ℕ} {α : ℝ} (h0 : 0 < α) (h2 : α < 2) :
    IsConvSubadditiveOn (energyDiv α) {μ : ProbMeasure n | HasRealMoment α μ} := by
  rw [← energyMomentFiber_of_lt_two h0.le h2 (probDirac 0)]
  exact isConvSubadditiveOn_energyDiv_momentFiber h0.le (probDirac 0)

/-- Pairwise convex-convolution sub-additivity of `energyDiv α` for `α ≥ 2` (generalizing the
source's `α ≥ 4` range). -/
theorem energyDiv_convexConv_le {n : ℕ} {α : ℝ} (hα : 2 ≤ α) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) {μ ν ρ η : ProbMeasure n}
    (hμ : HasRealMoment α μ) (hν : HasRealMoment α ν)
    (hρ : HasRealMoment α ρ) (hη : HasRealMoment α η)
    (heq₁ : EqualMomentsUpTo (Int.toNat (Int.floor (α / 2))) μ ν)
    (heq₂ : EqualMomentsUpTo (Int.toNat (Int.floor (α / 2))) ρ η) :
    energyDiv α (probConv (probScale (√lam) μ) (probScale (√(1 - lam)) ρ))
        (probConv (probScale (√lam) ν) (probScale (√(1 - lam)) η)) ≤
      √lam * energyDiv α μ ν + √(1 - lam) * energyDiv α ρ η := by
  have hα0 : 0 ≤ α := by linarith
  have hα_pos : 0 < α := by linarith
  have h1 : 0 < √lam := Real.sqrt_pos.mpr hlam.1
  have h2 : 0 < √(1 - lam) := Real.sqrt_pos.mpr (sub_pos.mpr hlam.2)
  have h1le : √lam ≤ 1 := Real.sqrt_le_one.mpr hlam.2.le
  have h2le : √(1 - lam) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [hlam.1])
  have hconv := conv_le_add hα0
    (hμ.probScale hα0 (√lam)) (hν.probScale hα0 (√lam))
    (hρ.probScale hα0 (√(1 - lam))) (hη.probScale hα0 (√(1 - lam)))
    (heq₁.probScale (√lam)) (heq₂.probScale (√(1 - lam)))
  rw [energyDiv_probScale_ne_zero hα_pos h1.ne' hμ hν,
    energyDiv_probScale_ne_zero hα_pos h2.ne' hρ hη, abs_of_pos h1, abs_of_pos h2] at hconv
  have hp1 := Real.rpow_le_rpow_of_exponent_ge h1 h1le (by linarith : 1 ≤ α / 2)
  have hp2 := Real.rpow_le_rpow_of_exponent_ge h2 h2le (by linarith : 1 ≤ α / 2)
  rw [Real.rpow_one] at hp1 hp2
  calc energyDiv α (probConv (probScale (√lam) μ) (probScale (√(1 - lam)) ρ))
          (probConv (probScale (√lam) ν) (probScale (√(1 - lam)) η))
      ≤ (√lam) ^ (α / 2) * energyDiv α μ ν + (√(1 - lam)) ^ (α / 2) * energyDiv α ρ η := hconv
    _ ≤ √lam * energyDiv α μ ν + √(1 - lam) * energyDiv α ρ η := by
        gcongr
        · exact energyDiv_nonneg α μ ν
        · exact energyDiv_nonneg α ρ η

/-- Convex-convolution sub-additivity of `energyDiv α` on `energyMomentFiber n α μ₀` for
all `α ≥ 2`. -/
theorem isConvexConvSubadditiveOn_energyDiv_momentFiber {n : ℕ} {α : ℝ} (hα : 2 ≤ α)
    (μ₀ : ProbMeasure n) :
    IsConvexConvSubadditiveOn (energyDiv α) (energyMomentFiber n α μ₀) := by
  intro lam hlam μ hμ ν hν ρ hρ η hη
  rw [mem_energyMomentFiber_iff] at hμ hν hρ hη
  exact energyDiv_convexConv_le hα hlam hμ.1 hν.1 hρ.1 hη.1
    (hμ.2.trans hν.2.symm) (hρ.2.trans hη.2.symm)

end MetricAndSubadditivity

/-! ### Unbiased Stochastic Gradients and Empirical `O(N²)` Complexity -/

section GradientAndComplexity

private lemma hasDerivWithinAt_integral_of_dominated_loc_of_deriv_le
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F F' : ℝ → α → ℝ} {bound : α → ℝ} {I s : Set ℝ} {θ : ℝ}
    (hs_mem : s ∈ 𝓝[I] θ) (hs_conv : Convex ℝ s) (hθs : θ ∈ s)
    (hF_meas : ∀ᶠ t in 𝓝[I] θ, AEStronglyMeasurable (F t) μ)
    (hF_int : Integrable (F θ) μ)
    (hF'_meas : AEStronglyMeasurable (F' θ) μ)
    (h_bound : ∀ᵐ a ∂μ, ∀ t ∈ s, ‖F' t a‖ ≤ bound a)
    (bound_integrable : Integrable bound μ)
    (h_diff : ∀ᵐ a ∂μ, ∀ t ∈ s, HasDerivWithinAt (F · a) (F' t a) s t) :
    Integrable (F' θ) μ ∧
      HasDerivWithinAt (fun t ↦ ∫ a, F t a ∂μ) (∫ a, F' θ a ∂μ) I θ := by
  have hF'_int : Integrable (F' θ) μ :=
    bound_integrable.mono' hF'_meas (h_bound.mono fun a ha ↦ ha θ hθs)
  have hlip : ∀ᵐ a ∂μ, LipschitzOnWith (Real.nnabs (bound a)) (fun t ↦ F t a) s := by
    refine (h_diff.and h_bound).mono fun a ⟨had, hab⟩ ↦ ?_
    refine hs_conv.lipschitzOnWith_of_nnNorm_hasDerivWithin_le had fun t ht ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_nnabs]
    exact (hab t ht).trans (le_abs_self _)
  have hF_int_ev : ∀ᶠ t in 𝓝[I] θ, Integrable (F t) μ := by
    filter_upwards [hs_mem, hF_meas] with t ht_s ht_m
    have hdiff_int : Integrable (fun a ↦ F t a - F θ a) μ := by
      refine (bound_integrable.norm.const_mul (dist t θ)).mono'
        (ht_m.sub hF_int.aestronglyMeasurable) ?_
      filter_upwards [hlip] with a ha
      have hdist := lipschitzOnWith_iff_dist_le_mul.mp ha t ht_s θ hθs
      rw [Real.dist_eq, Real.coe_nnabs] at hdist
      simpa [Real.norm_eq_abs, mul_comm (dist t θ)] using hdist
    exact (hF_int.add hdiff_int).congr (.of_forall fun a ↦ by simp)
  refine ⟨hF'_int, ?_⟩
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hs_diff : s ∈ 𝓝[I \ {θ}] θ := nhdsWithin_mono θ Set.sdiff_subset hs_mem
  have hF_int_diff : ∀ᶠ t in 𝓝[I \ {θ}] θ, Integrable (F t) μ :=
    (nhdsWithin_mono θ Set.sdiff_subset) hF_int_ev
  have htend_int :
      Tendsto (fun t ↦ ∫ a, slope (F · a) θ t ∂μ) (𝓝[I \ {θ}] θ) (𝓝 (∫ a, F' θ a ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun a ↦ |bound a|) ?_ ?_
      bound_integrable.norm ?_
    · filter_upwards [hF_int_diff] with t ht
      exact ((ht.sub hF_int).const_mul (t - θ)⁻¹).aestronglyMeasurable
    · filter_upwards [hs_diff, self_mem_nhdsWithin] with t hts ht_diff
      have hne : t ≠ θ := ht_diff.2
      filter_upwards [hlip] with a ha
      rw [slope_def_field, norm_div, Real.norm_eq_abs, Real.norm_eq_abs]
      have hdist := lipschitzOnWith_iff_dist_le_mul.mp ha t hts θ hθs
      rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs] at hdist
      calc |F t a - F θ a| / |t - θ|
          ≤ (|bound a| * |t - θ|) / |t - θ| :=
            div_le_div_of_nonneg_right hdist (abs_nonneg _)
        _ = |bound a| := mul_div_cancel_right₀ _ (abs_ne_zero.mpr (sub_ne_zero.mpr hne))
    · filter_upwards [h_diff] with a ha
      have hsub : 𝓝[I \ {θ}] θ ≤ 𝓝[s \ {θ}] θ := by
        rw [Filter.le_def]; intro u hu; rw [mem_nhdsWithin] at hu ⊢
        rcases hu with ⟨v, hv_open, hθv, hv⟩
        rw [mem_nhdsWithin] at hs_mem
        rcases hs_mem with ⟨w, hw_open, hθw, hw⟩
        refine ⟨v ∩ w, hv_open.inter hw_open, ⟨hθv, hθw⟩, fun y ⟨⟨hyv, hyw⟩, hyI⟩ ↦ ?_⟩
        exact hv ⟨hyv, ⟨hw ⟨hyw, hyI.1⟩, hyI.2⟩⟩
      exact ((hasDerivWithinAt_iff_tendsto_slope).mp (ha θ hθs)).mono_left hsub
  refine htend_int.congr' ?_
  filter_upwards [hF_int_diff] with t ht
  simp only [slope_def_field]; rw [← integral_sub ht hF_int, ← integral_div]

/-- Cross-integral against a Dirac mass simplifies to the marginal integral when `0 ≤ α`. -/
theorem energyCrossIntegral_probDirac_left {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {η : ProbMeasure n} (hη : HasRealMoment α η) (u : EuclidVec n) :
    energyCrossIntegral α (probDirac u) η =
      ∫ y, ‖u - y‖ ^ α ∂(η : Measure (EuclidVec n)) := by
  have hint : Integrable (fun p : EuclidVec n × EuclidVec n ↦ ‖p.1 - p.2‖ ^ α)
      ((probDirac u : Measure (EuclidVec n)).prod (η : Measure (EuclidVec n))) := by
    refine integrable_norm_sub_rpow_of_hasRealMoment hα ?_ hη
    rw [hasRealMoment_iff, probDirac_toMeasure]
    exact integrable_dirac eNorm_lt_top
  rw [energyCrossIntegral_def, integral_prod _ hint, probDirac_toMeasure, integral_dirac]

/-- Empirical cross-integral decomposes as the average of point-mass cross-integrals. -/
theorem energyCrossIntegral_empiricalMeasureN_left {N n : ℕ} [NeZero N] {α : ℝ} (hα : 0 ≤ α)
    {η : ProbMeasure n} (hη : HasRealMoment α η) (x : Fin N → EuclidVec n) :
    energyCrossIntegral α (empiricalMeasureN x) η =
      (N : ℝ)⁻¹ * ∑ i : Fin N, energyCrossIntegral α (probDirac (x i)) η := by
  have hint : Integrable (fun p : EuclidVec n × EuclidVec n ↦ ‖p.1 - p.2‖ ^ α)
      ((empiricalMeasureN x : Measure (EuclidVec n)).prod (η : Measure (EuclidVec n))) :=
    integrable_norm_sub_rpow_of_hasRealMoment hα (hasRealMoment_empiricalMeasureN α hα x) hη
  have hmeas : StronglyMeasurable (fun u : EuclidVec n ↦
      ∫ y, ‖u - y‖ ^ α ∂(η : Measure (EuclidVec n))) :=
    ((continuous_norm.comp
      continuous_sub).measurable.pow_const α).stronglyMeasurable.integral_prod_right'
  rw [energyCrossIntegral_def, integral_prod _ hint, integral_empiricalMeasureN x hmeas,
    smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ (energyCrossIntegral_probDirac_left hα hη (x i)).symm

/-- Cross-integral against `μ` is the `μ`-expectation of the point-mass cross-integral. -/
theorem energyCrossIntegral_eq_integral_probDirac {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {μ η : ProbMeasure n} (hμ : HasRealMoment α μ) (hη : HasRealMoment α η) :
    energyCrossIntegral α μ η =
      ∫ u, energyCrossIntegral α (probDirac u) η ∂(μ : Measure (EuclidVec n)) := by
  have hint : Integrable (fun p : EuclidVec n × EuclidVec n ↦ ‖p.1 - p.2‖ ^ α)
      ((μ : Measure (EuclidVec n)).prod (η : Measure (EuclidVec n))) :=
    integrable_norm_sub_rpow_of_hasRealMoment hα hμ hη
  rw [energyCrossIntegral_def, integral_prod _ hint]
  exact integral_congr_ae (.of_forall fun u ↦ (energyCrossIntegral_probDirac_left hα hη u).symm)

/-- Dominated differentiation of `t ↦ energyCrossIntegral α μ (ν t)` within `I` at `θ`. -/
theorem hasDerivWithinAt_energyCrossIntegral_left {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {μ : ProbMeasure n} (hμ : HasRealMoment α μ)
    {ν : ℝ → ProbMeasure n} {F' : ℝ → EuclidVec n → ℝ} {bound : EuclidVec n → ℝ}
    {I s : Set ℝ} {θ : ℝ}
    (hs_mem : s ∈ 𝓝[I] θ) (hs_conv : Convex ℝ s) (hθs : θ ∈ s)
    (hν : ∀ t ∈ s, HasRealMoment α (ν t))
    (hF_diff : ∀ᵐ u ∂(μ : Measure (EuclidVec n)), ∀ t ∈ s,
      HasDerivWithinAt (fun r ↦ energyCrossIntegral α (probDirac u) (ν r)) (F' t u) s t)
    (hF'_meas : AEStronglyMeasurable (F' θ) (μ : Measure (EuclidVec n)))
    (h_bound : ∀ᵐ u ∂(μ : Measure (EuclidVec n)), ∀ t ∈ s, ‖F' t u‖ ≤ bound u)
    (hbound_int : Integrable bound (μ : Measure (EuclidVec n))) :
    Integrable (F' θ) (μ : Measure (EuclidVec n)) ∧
      HasDerivWithinAt (fun t ↦ energyCrossIntegral α μ (ν t))
        (∫ u, F' θ u ∂(μ : Measure (EuclidVec n))) I θ := by
  let F : ℝ → EuclidVec n → ℝ := fun t u ↦ energyCrossIntegral α (probDirac u) (ν t)
  have hF_meas : ∀ᶠ t in 𝓝[I] θ, AEStronglyMeasurable (F t) (μ : Measure (EuclidVec n)) := by
    filter_upwards [hs_mem] with t ht
    have hsm : StronglyMeasurable
        (fun u : EuclidVec n ↦ ∫ y, ‖u - y‖ ^ α ∂(ν t : Measure (EuclidVec n))) :=
      ((continuous_norm.comp
        continuous_sub).measurable.pow_const α).stronglyMeasurable.integral_prod_right'
    have hcongr : F t = fun u ↦ ∫ y, ‖u - y‖ ^ α ∂(ν t : Measure (EuclidVec n)) :=
      funext fun u ↦ energyCrossIntegral_probDirac_left hα (hν t ht) u
    rw [hcongr]
    exact hsm.aestronglyMeasurable
  have hF_int : Integrable (F θ) (μ : Measure (EuclidVec n)) := by
    have hint := (integrable_norm_sub_rpow_of_hasRealMoment hα hμ (hν θ hθs)).integral_prod_left
    have hcongr : F θ = fun u ↦ ∫ y, ‖u - y‖ ^ α ∂(ν θ : Measure (EuclidVec n)) :=
      funext fun u ↦ energyCrossIntegral_probDirac_left hα (hν θ hθs) u
    rwa [hcongr]
  obtain ⟨hF'_int, hd⟩ :=
    hasDerivWithinAt_integral_of_dominated_loc_of_deriv_le hs_mem hs_conv hθs
      hF_meas hF_int hF'_meas h_bound hbound_int hF_diff
  refine ⟨hF'_int, hd.congr_of_eventuallyEq ?_ ?_⟩
  · filter_upwards [hs_mem] with t ht
    exact energyCrossIntegral_eq_integral_probDirac hα hμ (hν t ht)
  · exact energyCrossIntegral_eq_integral_probDirac hα hμ (hν θ hθs)

/-- Unbiased stochastic gradient theorem for `rawEnergyQuadForm α` (`α ≥ 0`) along dominated
differentiable parametric families `ν : ℝ → 𝒫_α(ℝⁿ)`. -/
theorem rawEnergyQuadForm_unbiasedGradient {n N : ℕ} [NeZero N] {α : ℝ} (hα : 0 ≤ α)
    {μ : ProbMeasure n} (hμ : HasRealMoment α μ)
    {ν : ℝ → ProbMeasure n} {F' : ℝ → EuclidVec n → ℝ} {bound : EuclidVec n → ℝ}
    {I s : Set ℝ} {θ : ℝ}
    (hs_mem : s ∈ 𝓝[I] θ) (hs_conv : Convex ℝ s) (hθs : θ ∈ s)
    (hν : ∀ t ∈ s, HasRealMoment α (ν t))
    (hF_diff : ∀ᵐ u ∂(μ : Measure (EuclidVec n)), ∀ t ∈ s,
      HasDerivWithinAt (fun r ↦ energyCrossIntegral α (probDirac u) (ν r)) (F' t u) s t)
    (hF'_meas : AEStronglyMeasurable (F' θ) (μ : Measure (EuclidVec n)))
    (h_bound : ∀ᵐ u ∂(μ : Measure (EuclidVec n)), ∀ t ∈ s, ‖F' t u‖ ≤ bound u)
    (hbound_int : Integrable bound (μ : Measure (EuclidVec n)))
    (hself_diff : DifferentiableWithinAt ℝ (fun t ↦ energyCrossIntegral α (ν t) (ν t)) I θ) :
    ∫ x : Fin N → EuclidVec n,
        derivWithin (fun t ↦ rawEnergyQuadForm α (empiricalMeasureN x) (ν t)) I θ
      ∂(Measure.pi fun _ : Fin N ↦ (μ : Measure (EuclidVec n))) =
      derivWithin (fun t ↦ rawEnergyQuadForm α μ (ν t)) I θ := by
  by_cases hu : UniqueDiffWithinAt ℝ I θ
  · let Ppi := Measure.pi fun _ : Fin N ↦ (μ : Measure (EuclidVec n))
    let dself : ℝ := derivWithin (fun t ↦ energyCrossIntegral α (ν t) (ν t)) I θ
    obtain ⟨hF'_int, hcross_deriv⟩ := hasDerivWithinAt_energyCrossIntegral_left hα hμ hs_mem
      hs_conv hθs hν hF_diff hF'_meas h_bound hbound_int
    have hself_hasDeriv :
        HasDerivWithinAt (fun t ↦ energyCrossIntegral α (ν t) (ν t)) dself I θ :=
      hself_diff.hasDerivWithinAt
    have hRHS_hasDeriv :
        HasDerivWithinAt (fun t ↦ rawEnergyQuadForm α μ (ν t))
          (energySign α * (2 * (∫ u, F' θ u ∂(μ : Measure (EuclidVec n))) - dself)) I θ := by
      have hd := (((hcross_deriv.const_mul 2).sub
        (hasDerivWithinAt_const θ I (energyCrossIntegral α μ μ))).sub
        hself_hasDeriv).const_mul (energySign α)
      refine (hd.congr_of_eventuallyEq (.of_forall fun t ↦ ?_) ?_).congr_deriv (by ring)
      · simp only [Pi.sub_apply, rawEnergyQuadForm_def]
      · simp only [Pi.sub_apply, rawEnergyQuadForm_def]
    have hRHS : derivWithin (fun t ↦ rawEnergyQuadForm α μ (ν t)) I θ =
        energySign α * (2 * (∫ u, F' θ u ∂(μ : Measure (EuclidVec n))) - dself) :=
      hRHS_hasDeriv.derivWithin hu
    have hae_x : ∀ᵐ x ∂Ppi,
        derivWithin (fun t ↦ rawEnergyQuadForm α (empiricalMeasureN x) (ν t)) I θ =
          energySign α * (2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, F' θ (x i)) - dself) := by
      have hae_all : ∀ᵐ x ∂Ppi, ∀ i : Fin N, ∀ t ∈ s,
          HasDerivWithinAt (fun r ↦ energyCrossIntegral α (probDirac (x i)) (ν r))
            (F' t (x i)) s t :=
        ae_all_iff.mpr fun i ↦
          (measurePreserving_eval (μ := fun _ : Fin N ↦ (μ : Measure (EuclidVec n)))
            i).quasiMeasurePreserving.ae hF_diff
      filter_upwards [hae_all] with x hx
      have hsum_deriv : HasDerivWithinAt
          (fun t ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, energyCrossIntegral α (probDirac (x i)) (ν t))
          ((N : ℝ)⁻¹ * ∑ i : Fin N, F' θ (x i)) I θ := by
        have hterm (i : Fin N) :
            HasDerivWithinAt (fun t ↦ energyCrossIntegral α (probDirac (x i)) (ν t))
              (F' θ (x i)) I θ :=
          (hx i θ hθs).mono_of_mem_nhdsWithin hs_mem
        simpa using (HasDerivWithinAt.fun_sum fun i _ ↦ hterm i).const_mul (N : ℝ)⁻¹
      have hcross_emp : HasDerivWithinAt
          (fun t ↦ energyCrossIntegral α (empiricalMeasureN x) (ν t))
          ((N : ℝ)⁻¹ * ∑ i : Fin N, F' θ (x i)) I θ := by
        refine hsum_deriv.congr_of_eventuallyEq ?_
          (energyCrossIntegral_empiricalMeasureN_left hα (hν θ hθs) x)
        filter_upwards [hs_mem] with t ht
        exact energyCrossIntegral_empiricalMeasureN_left hα (hν t ht) x
      have hquad_emp : HasDerivWithinAt
          (fun t ↦ rawEnergyQuadForm α (empiricalMeasureN x) (ν t))
          (energySign α * (2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, F' θ (x i)) - dself)) I θ := by
        have hd := (((hcross_emp.const_mul 2).sub (hasDerivWithinAt_const θ I
            (energyCrossIntegral α (empiricalMeasureN x) (empiricalMeasureN x)))).sub
          hself_hasDeriv).const_mul (energySign α)
        refine (hd.congr_of_eventuallyEq (.of_forall fun t ↦ ?_) ?_).congr_deriv (by ring)
        · simp only [Pi.sub_apply, rawEnergyQuadForm_def]
        · simp only [Pi.sub_apply, rawEnergyQuadForm_def]
      exact hquad_emp.derivWithin hu
    have hint_coord (i : Fin N) : Integrable (fun x : Fin N → EuclidVec n ↦ F' θ (x i)) Ppi :=
      integrable_comp_eval hF'_int
    have hmean_coord (i : Fin N) :
        ∫ x : Fin N → EuclidVec n, F' θ (x i) ∂Ppi =
          ∫ u, F' θ u ∂(μ : Measure (EuclidVec n)) :=
      integral_comp_eval hF'_meas
    have hmean_sum :
        ∫ x : Fin N → EuclidVec n, (N : ℝ)⁻¹ * ∑ i : Fin N, F' θ (x i) ∂Ppi =
          ∫ u, F' θ u ∂(μ : Measure (EuclidVec n)) := by
      rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_coord i]
      simp_rw [hmean_coord, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr (NeZero.ne N)), one_mul]
    have hint_sum : Integrable
        (fun x : Fin N → EuclidVec n ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, F' θ (x i)) Ppi :=
      (integrable_finsetSum Finset.univ fun i _ ↦ hint_coord i).const_mul _
    rw [integral_congr_ae hae_x, hRHS, integral_const_mul,
      integral_sub (hint_sum.const_mul 2) (integrable_const dself), integral_const_mul,
      hmean_sum, integral_const, probReal_univ, one_smul]
  · simp [derivWithin_zero_of_not_uniqueDiffWithinAt hu]

/-- Unbiased stochastic gradient theorem for `energySq α` (`0 < α < 2`) along dominated
differentiable parametric families `ν : ℝ → 𝒫_α(ℝⁿ)`. -/
theorem energySq_unbiasedGradient {n N : ℕ} [NeZero N] {α : ℝ} (h0 : 0 < α) (h2 : α < 2)
    {μ : ProbMeasure n} (hμ : HasRealMoment α μ)
    {ν : ℝ → ProbMeasure n} {F' : ℝ → EuclidVec n → ℝ} {bound : EuclidVec n → ℝ}
    {I s : Set ℝ} {θ : ℝ}
    (hs_mem : s ∈ 𝓝[I] θ) (hs_conv : Convex ℝ s) (hθs : θ ∈ s)
    (hν : ∀ t ∈ s, HasRealMoment α (ν t))
    (hF_diff : ∀ᵐ u ∂(μ : Measure (EuclidVec n)), ∀ t ∈ s,
      HasDerivWithinAt (fun r ↦ energyCrossIntegral α (probDirac u) (ν r)) (F' t u) s t)
    (hF'_meas : AEStronglyMeasurable (F' θ) (μ : Measure (EuclidVec n)))
    (h_bound : ∀ᵐ u ∂(μ : Measure (EuclidVec n)), ∀ t ∈ s, ‖F' t u‖ ≤ bound u)
    (hbound_int : Integrable bound (μ : Measure (EuclidVec n)))
    (hself_diff : DifferentiableWithinAt ℝ (fun t ↦ energyCrossIntegral α (ν t) (ν t)) I θ) :
    ∫ x : Fin N → EuclidVec n,
        derivWithin (fun t ↦ energySq α (empiricalMeasureN x) (ν t)) I θ
      ∂(Measure.pi fun _ : Fin N ↦ (μ : Measure (EuclidVec n))) =
      derivWithin (fun t ↦ energySq α μ (ν t)) I θ := by
  have hL : ∀ x : Fin N → EuclidVec n,
      derivWithin (fun t ↦ energySq α (empiricalMeasureN x) (ν t)) I θ =
        derivWithin (fun t ↦ rawEnergyQuadForm α (empiricalMeasureN x) (ν t)) I θ := fun x ↦ by
    refine Filter.EventuallyEq.derivWithin_eq ?_
      (energySq_eq_rawEnergyQuadForm_pos h0 h2
        (hasRealMoment_empiricalMeasureN α h0.le x) (hν θ hθs))
    filter_upwards [hs_mem] with t ht
    exact energySq_eq_rawEnergyQuadForm_pos h0 h2
      (hasRealMoment_empiricalMeasureN α h0.le x) (hν t ht)
  have hR : derivWithin (fun t ↦ energySq α μ (ν t)) I θ =
      derivWithin (fun t ↦ rawEnergyQuadForm α μ (ν t)) I θ := by
    refine Filter.EventuallyEq.derivWithin_eq ?_
      (energySq_eq_rawEnergyQuadForm_pos h0 h2 hμ (hν θ hθs))
    filter_upwards [hs_mem] with t ht
    exact energySq_eq_rawEnergyQuadForm_pos h0 h2 hμ (hν t ht)
  simp_rw [hL, hR]
  exact rawEnergyQuadForm_unbiasedGradient h0.le hμ hs_mem hs_conv hθs hν hF_diff hF'_meas
    h_bound hbound_int hself_diff

/-- Exact finite-sum evaluation of `energyCrossIntegral α` between two empirical measures
(`α > 0`). -/
theorem energyCrossIntegral_empiricalMeasureN {N M n : ℕ} [NeZero N] [NeZero M] {α : ℝ}
    (hα : 0 < α) (x : Fin N → EuclidVec n) (y : Fin M → EuclidVec n) :
    energyCrossIntegral α (empiricalMeasureN x) (empiricalMeasureN y) =
      ((N : ℝ) * (M : ℝ))⁻¹ * ∑ i : Fin N, ∑ j : Fin M, ‖x i - y j‖ ^ α := by
  have hcont : Continuous (fun p : EuclidVec n × EuclidVec n ↦ ‖p.1 - p.2‖ ^ α) :=
    Continuous.rpow (continuous_norm.comp continuous_sub) continuous_const (fun _ ↦ Or.inr hα)
  have hint_y (u : EuclidVec n) :
      Integrable (fun v : EuclidVec n ↦ ‖u - v‖ ^ α)
        (empiricalMeasureN y : Measure (EuclidVec n)) := by
    rw [empiricalMeasureN_toMeasure]
    refine (integrable_finsetSum_measure.mpr fun j _ ↦ integrable_dirac eNorm_lt_top).smul_measure
      (by simp [NeZero.ne M])
  have hint_prod :
      Integrable (fun p : EuclidVec n × EuclidVec n ↦ ‖p.1 - p.2‖ ^ α)
        ((empiricalMeasureN x : Measure (EuclidVec n)).prod
          (empiricalMeasureN y : Measure (EuclidVec n))) := by
    have hmeas_prod : AEStronglyMeasurable (fun p : EuclidVec n × EuclidVec n ↦ ‖p.1 - p.2‖ ^ α)
        ((empiricalMeasureN x : Measure (EuclidVec n)).prod
          (empiricalMeasureN y : Measure (EuclidVec n))) :=
      hcont.aestronglyMeasurable
    rw [integrable_prod_iff hmeas_prod]
    refine ⟨ae_of_all _ hint_y, ?_⟩
    rw [empiricalMeasureN_toMeasure x]
    apply Integrable.smul_measure
    · rw [integrable_finsetSum_measure]; exact fun i _ ↦ integrable_dirac eNorm_lt_top
    · exact ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have hsm : StronglyMeasurable (fun u : EuclidVec n ↦
      ∫ v, ‖u - v‖ ^ α ∂(empiricalMeasureN y : Measure (EuclidVec n))) :=
    ((continuous_norm.comp continuous_sub).measurable.pow_const
      α).stronglyMeasurable.integral_prod_right'
  have hsm_u (u : EuclidVec n) : StronglyMeasurable (fun v : EuclidVec n ↦ ‖u - v‖ ^ α) :=
    ((continuous_norm.comp (continuous_const.sub continuous_id)).measurable.pow_const
      α).stronglyMeasurable
  rw [energyCrossIntegral_def, integral_prod _ hint_prod, integral_empiricalMeasureN x hsm]
  simp_rw [integral_empiricalMeasureN y (hsm_u _), smul_eq_mul, ← Finset.mul_sum, ← mul_assoc,
    mul_inv_rev, mul_comm (M : ℝ)⁻¹ (N : ℝ)⁻¹]

/-- Exact `O(N²)` empirical evaluation formula for `rawEnergyQuadForm α` (`α > 0`) on `N`-point
samples. -/
theorem rawEnergyQuadForm_empiricalMeasureN {N n : ℕ} [NeZero N] {α : ℝ} (hα : 0 < α)
    (x y : Fin N → EuclidVec n) :
    rawEnergyQuadForm α (empiricalMeasureN x) (empiricalMeasureN y) =
      energySign α * ((N : ℝ) ^ 2)⁻¹ *
        (2 * (∑ i : Fin N, ∑ j : Fin N, ‖x i - y j‖ ^ α) -
          (∑ i : Fin N, ∑ j : Fin N, ‖x i - x j‖ ^ α) -
          (∑ i : Fin N, ∑ j : Fin N, ‖y i - y j‖ ^ α)) := by
  simp_rw [rawEnergyQuadForm_def, energyCrossIntegral_empiricalMeasureN hα]; rw [← sq]; ring

/-- Quadratic complexity `O(N²)` of evaluating the empirical energy quadratic form over `N`
samples (with constant per-pair cost `c₁ ≥ 0` and `O(1)` overhead `c₀`). -/
theorem hasPolyComplexity_two_empiricalEnergy (c₁ c₀ : ℝ) :
    HasPolyComplexity 2
      (fun N : ℕ ↦ c₁ * (3 * ((Finset.univ : Finset (Fin N × Fin N)).card : ℝ)) + c₀) := by
  have hbase : HasPolyComplexity 2
      (fun N : ℕ ↦ c₁ * (3 * ((Finset.univ : Finset (Fin N × Fin N)).card : ℝ))) := by
    refine ⟨max (3 * c₁) 0, le_max_right _ _, fun N _ ↦ ?_⟩
    dsimp only
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← sq, Nat.cast_pow, Real.rpow_two,
      show c₁ * (3 * (N : ℝ) ^ 2) = (3 * c₁) * (N : ℝ) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  exact hbase.add_const (by norm_num) c₀

end GradientAndComplexity

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity of `energyMomentFiber` and `higherEnergyFourier_eq` for `0 ≤ α < 4` (in
particular `0 < α < 4`) in positive dimension `n ≥ 1`. -/
theorem exists_distinct_mem_energyMomentFiber {n : ℕ} [NeZero n] {α : ℝ} (h0 : 0 ≤ α)
    (h4 : α < 4) :
    ∃ μ ν : ProbMeasure n, ν ∈ energyMomentFiber n α μ ∧ μ ≠ ν := by
  let e0 : EuclidVec n := EuclideanSpace.single 0 1
  let μ : ProbMeasure n := empiricalMeasureN ![e0, -e0]
  let ν : ProbMeasure n := empiricalMeasureN ![(2 : ℝ) • e0, (-2 : ℝ) • e0]
  have heq1 : EqualMomentsUpTo 1 μ ν := by
    refine equalMomentsUpTo_iff.mpr
      ⟨hasRealMoment_empiricalMeasureN _ (Nat.cast_nonneg 1) ![e0, -e0],
        hasRealMoment_empiricalMeasureN _ (Nat.cast_nonneg 1) ![(2 : ℝ) • e0, (-2 : ℝ) • e0],
        fun m hm v ↦ ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
    · simp
    · have hsm : StronglyMeasurable (fun y : EuclidVec n ↦ ∏ _ : Fin 1, ⟪y, v 0⟫) := by fun_prop
      change ∫ y, ∏ _ : Fin 1, ⟪y, v 0⟫ ∂(μ : Measure (EuclidVec n)) =
          ∫ y, ∏ _ : Fin 1, ⟪y, v 0⟫ ∂(ν : Measure (EuclidVec n))
      rw [integral_empiricalMeasureN ![e0, -e0] hsm,
        integral_empiricalMeasureN ![(2 : ℝ) • e0, (-2 : ℝ) • e0] hsm]
      simp [Fin.sum_univ_two, inner_smul_left]
  have hfl : Int.toNat (Int.floor (α / 2)) ≤ 1 := by
    have hlt : Int.floor (α / 2) < 2 := Int.floor_lt.mpr (by norm_num; linarith)
    omega
  have hmem : ν ∈ energyMomentFiber n α μ :=
    mem_energyMomentFiber_iff.mpr ⟨hasRealMoment_empiricalMeasureN α h0 _, heq1.symm.mono hfl⟩
  refine ⟨μ, ν, hmem, fun heq ↦ ?_⟩
  have h2 := congrArg (fun ρ : ProbMeasure n ↦ ∫ y, ‖y‖ ^ 2 ∂(ρ : Measure (EuclidVec n))) heq
  have hsm2 : StronglyMeasurable (fun y : EuclidVec n ↦ ‖y‖ ^ 2) := by fun_prop
  dsimp only [μ, ν] at h2
  rw [integral_empiricalMeasureN ![e0, -e0] hsm2,
    integral_empiricalMeasureN ![(2 : ℝ) • e0, (-2 : ℝ) • e0] hsm2] at h2
  have he0 : ‖e0‖ = 1 := by simp [e0]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg, norm_smul,
    he0, Real.norm_eq_abs] at h2; norm_num at h2

/-- Non-vacuity witness for `energySq_unbiasedGradient` at `α = 1` on non-Dirac empirical
distribution `μ = (1/2)(δ_0 + δ_{e₀})` and moving Dirac family `ν(t) = δ_{t e₀}`. -/
theorem exists_nondegenerate_unbiasedGradient_witness {n : ℕ} [NeZero n] :
    let e0 : EuclidVec n := EuclideanSpace.single 0 1
    let μ : ProbMeasure n := empiricalMeasureN ![0, e0]
    let ν : ℝ → ProbMeasure n := fun t ↦ probDirac (t • e0)
    let I : Set ℝ := Set.Ioo (3 / 2 : ℝ) (5 / 2)
    ∫ x : Fin 2 → EuclidVec n,
        derivWithin (fun t ↦ energySq 1 (empiricalMeasureN x) (ν t)) I 2
      ∂(Measure.pi fun _ : Fin 2 ↦ (μ : Measure (EuclidVec n))) =
      derivWithin (fun t ↦ energySq 1 μ (ν t)) I 2 ∧
      derivWithin (fun t ↦ energySq 1 μ (ν t)) I 2 = 2 := by
  let e0 : EuclidVec n := EuclideanSpace.single 0 1
  let μ : ProbMeasure n := empiricalMeasureN ![0, e0]
  let ν : ℝ → ProbMeasure n := fun t ↦ probDirac (t • e0)
  let I : Set ℝ := Set.Ioo (3 / 2 : ℝ) (5 / 2)
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hνm : ∀ t : ℝ, HasRealMoment 1 (ν t) := fun t ↦ by
    rw [hasRealMoment_iff, probDirac_toMeasure]; exact integrable_dirac eNorm_lt_top
  have hF_eval (u : EuclidVec n) (t : ℝ) :
      energyCrossIntegral 1 (probDirac u) (ν t) = ‖u - t • e0‖ := by
    rw [energyCrossIntegral_probDirac_left zero_le_one (hνm t), probDirac_toMeasure,
      integral_dirac]; simp
  have hsupp : ∀ᵐ u ∂(μ : Measure (EuclidVec n)), u = 0 ∨ u = e0 := by
    rw [ae_iff, empiricalMeasureN_toMeasure, Fin.sum_univ_two, smul_apply, add_apply]; simp
  have hF_diff : ∀ᵐ u ∂(μ : Measure (EuclidVec n)), ∀ t ∈ I,
      HasDerivWithinAt (fun r ↦ energyCrossIntegral 1 (probDirac u) (ν r)) 1 I t := by
    filter_upwards [hsupp] with u hu t ht
    have heq : Set.EqOn (fun r ↦ energyCrossIntegral 1 (probDirac u) (ν r))
        (fun r ↦ if u = 0 then r else r - 1) I := by
      intro r hr
      have hr0 : 0 < r := by linarith [hr.1]
      dsimp only
      rw [hF_eval]
      rcases hu with rfl | rfl
      · simp [norm_smul, he0, abs_of_pos hr0]
      · have hne : e0 ≠ 0 := fun h ↦ by simp [h] at he0
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne,
          show e0 - r • e0 = (1 - r) • e0 by rw [sub_smul, one_smul],
          norm_smul, he0, mul_one, Real.norm_eq_abs, abs_of_neg (by linarith [hr.1])]
        ring
    have hd : HasDerivWithinAt (fun r : ℝ ↦ if u = 0 then r else r - 1) 1 I t := by
      split_ifs
      · exact (hasDerivAt_id t).hasDerivWithinAt
      · exact ((hasDerivAt_id t).sub_const (1 : ℝ)).hasDerivWithinAt
    exact hd.congr heq (heq ht)
  have hself : DifferentiableWithinAt ℝ (fun t ↦ energyCrossIntegral 1 (ν t) (ν t)) I 2 := by
    have hconst : ∀ t : ℝ, energyCrossIntegral 1 (ν t) (ν t) = 0 := fun t ↦ by
      rw [energyCrossIntegral_probDirac_left zero_le_one (hνm t), probDirac_toMeasure,
        integral_dirac]; simp
    exact (differentiableWithinAt_const (0 : ℝ)).congr (fun t _ ↦ hconst t) (hconst 2)
  have hub := energySq_unbiasedGradient (N := 2) zero_lt_one one_lt_two
    (hasRealMoment_empiricalMeasureN 1 zero_le_one ![0, e0])
    (I := I) (s := I) (θ := 2) self_mem_nhdsWithin (convex_Ioo _ _) (by norm_num [I])
    (fun t _ ↦ hνm t) hF_diff aestronglyMeasurable_const
    (ae_of_all _ fun _ _ _ ↦ by norm_num) (integrable_const (1 : ℝ)) hself
  refine ⟨hub, ?_⟩
  have hRHS_eq : Set.EqOn (fun t ↦ energySq 1 μ (ν t))
      (fun t ↦ 2 * t - 1 - energyCrossIntegral 1 μ μ) I := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    dsimp only [μ]
    rw [energySq_eq_rawEnergyQuadForm_pos zero_lt_one one_lt_two
        (hasRealMoment_empiricalMeasureN 1 zero_le_one ![0, e0]) (hνm t),
      rawEnergyQuadForm_def, energySign_one, one_mul,
      energyCrossIntegral_empiricalMeasureN_left zero_le_one (hνm t) ![0, e0],
      energyCrossIntegral_probDirac_left zero_le_one (hνm t) (t • e0)]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hF_eval, zero_sub,
      norm_neg, norm_smul, he0, mul_one, Real.norm_eq_abs, abs_of_pos ht0]
    have hnorm2 : ‖e0 - t • e0‖ = t - 1 := by
      rw [show e0 - t • e0 = (1 - t) • e0 by rw [sub_smul, one_smul],
        norm_smul, he0, mul_one, Real.norm_eq_abs, abs_of_neg (by linarith [ht.1])]
      ring
    have hself0 :
        ∫ y : EuclidVec n, ‖t • e0 - y‖ ^ (1 : ℝ) ∂(ν t : Measure (EuclidVec n)) = 0 := by
      rw [probDirac_toMeasure, integral_dirac]; simp
    rw [hnorm2, hself0]; norm_num; ring
  have hdiff : HasDerivWithinAt (fun t : ℝ ↦ 2 * t - 1 - energyCrossIntegral 1 μ μ) 2 I 2 := by
    simpa using (((hasDerivAt_id (2 : ℝ)).const_mul 2).sub_const 1).sub_const
      (energyCrossIntegral 1 μ μ) |>.hasDerivWithinAt
  have hu : UniqueDiffWithinAt ℝ I (2 : ℝ) := isOpen_Ioo.uniqueDiffOn (2 : ℝ) (by norm_num [I])
  exact (hdiff.congr hRHS_eq (hRHS_eq (by norm_num [I]))).derivWithin hu

end Witnesses

end Papers.arxiv_2507_11387
