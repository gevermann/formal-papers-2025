module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Penghui Yao, Mingnan Zhao, "A Pseudorandom
   Generator for Functions of Low-Degree Polynomial Threshold Functions", arXiv:2504.10904,
   https://arxiv.org/abs/2504.10904. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_10904.HermitePolynomials
import CslibFrontier.Foundations.Probability.Gaussian.Borell
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Foundations.RingTheory.Polynomial.Hermite
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Derivative Growth Control for Low-Degree Polynomials (`lem:good_event`)

Formalizes **Lemma 2.9** (`lem:good_event`, Lemma 6 of [KM22], `preliminary.tex:129-136`) of
`arXiv:2504.10904` unconditionally under standard Lean axioms:

* Trigonometric polynomial root-arc bound (`measure_trigonometric_deriv_ratio_le`): for a
  trigonometric polynomial `h(θ) = p(y cos θ + g sin θ)` of degree `≤ d`, the fraction of
  `θ ∈ [0, 2π)` where `|h(θ)| < η |h'(θ)|` is at most `16 d² η`.
* Rotational invariance of paired standard Gaussians and first-order derivative ratio bound
  (`prob_grad_gt_mul_abs_le`): `Pr_y[‖∇p(y)‖ > (2 / η) |p(y)|] ≤ 32 d² η`.
* Higher-order Gaussian projection with Paley–Zygmund anti-concentration (`lem_good_event`):
  `Pr_y[∃ t ∈ [1, d], ‖∇^t p(y)‖ > (6144 / ε) ‖∇^{t-1} p(y)‖] ≤ ε d³`.
-/

public section

open MeasureTheory ProbabilityTheory MvPolynomial Polynomial Finset Real Complex Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2504_10904

private theorem continuous_finset_sum' {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Trigonometric Polynomial Representation and Arc-Measure Bound -/

/-- Complex polynomial `Q ∈ ℂ[X]` of degree `≤ 2d` satisfying
`exp(i d θ) · p(y cos θ + g sin θ) = Q(exp(i θ))`. -/
private noncomputable def trigLiftPoly {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (y g : Fin n → ℝ) : ℂ[X] :=
  ∑ s ∈ p.support,
    Polynomial.C (p.coeff s : ℂ) *
      Polynomial.X ^ (d - s.sum fun _ e ↦ e) *
      ∏ i : Fin n,
        (Polynomial.C (((y i : ℂ) - Complex.I * (g i : ℂ)) / 2) * Polynomial.X ^ 2 +
          Polynomial.C (((y i : ℂ) + Complex.I * (g i : ℂ)) / 2)) ^ (s i)

private theorem natDegree_trigLiftPoly_le {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.totalDegree ≤ d) (y g : Fin n → ℝ) :
    (trigLiftPoly d p y g).natDegree ≤ 2 * d := by
  unfold trigLiftPoly
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  have hsle : (s.sum fun _ e ↦ e) ≤ d := (MvPolynomial.le_totalDegree hs).trans hp
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h1 : (Polynomial.C (p.coeff s : ℂ) *
      Polynomial.X ^ (d - s.sum fun _ e ↦ e)).natDegree ≤ d - s.sum fun _ e ↦ e := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    simp
  have h2 : (∏ i : Fin n,
      (Polynomial.C (((y i : ℂ) - Complex.I * (g i : ℂ)) / 2) * Polynomial.X ^ 2 +
        Polynomial.C (((y i : ℂ) + Complex.I * (g i : ℂ)) / 2)) ^ (s i)).natDegree ≤
      2 * (s.sum fun _ e ↦ e) := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ i : Fin n,
            ((Polynomial.C (((y i : ℂ) - Complex.I * (g i : ℂ)) / 2) * Polynomial.X ^ 2 +
              Polynomial.C (((y i : ℂ) + Complex.I * (g i : ℂ)) / 2)) ^ (s i)).natDegree
        ≤ ∑ i : Fin n, s i * 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          refine (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left (s i) ?_)
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
          exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      _ = 2 * ∑ i : Fin n, s i := by rw [← Finset.sum_mul, mul_comm]
      _ = 2 * (s.sum fun _ e ↦ e) := by rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  omega

private theorem eval_trigLiftPoly {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.totalDegree ≤ d) (y g : Fin n → ℝ) (θ : ℝ) :
    (trigLiftPoly d p y g).eval (Complex.exp (θ * Complex.I)) =
      (Complex.exp (θ * Complex.I)) ^ d *
        ((MvPolynomial.eval (fun i ↦ y i * Real.cos θ + g i * Real.sin θ) p : ℝ) : ℂ) := by
  set z : ℂ := Complex.exp (θ * Complex.I)
  have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
  have hcoord : ∀ a b : ℝ,
      (((a : ℂ) - Complex.I * (b : ℂ)) / 2) * z ^ 2 + (((a : ℂ) + Complex.I * (b : ℂ)) / 2) =
        z * ((a * Real.cos θ + b * Real.sin θ : ℝ) : ℂ) := by
    intro a b
    have hcos : ((Real.cos θ : ℝ) : ℂ) = (z + z⁻¹) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos, neg_mul, Complex.exp_neg]
    have hsin : ((Real.sin θ : ℝ) : ℂ) = (z - z⁻¹) / (2 * Complex.I) := by
      rw [Complex.ofReal_sin, Complex.sin, neg_mul, Complex.exp_neg]
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      change (z⁻¹ - z) * Complex.I / 2 = (z - z⁻¹) / (2 * Complex.I)
      field_simp [hI]; rw [Complex.I_sq]; ring
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul, hcos, hsin]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hz_ne, hI]; ring_nf; simp [Complex.I_sq]; ring
  unfold trigLiftPoly
  rw [MvPolynomial.eval_eq', Complex.ofReal_sum, Finset.mul_sum]
  change (Polynomial.evalRingHom z) _ = _
  simp only [map_sum, map_mul, map_pow, map_prod, map_add, Polynomial.coe_evalRingHom,
    Polynomial.eval_C, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsle : (s.sum fun _ e ↦ e) ≤ d := (MvPolynomial.le_totalDegree hs).trans hp
  have hsum : ∑ i : Fin n, s i = s.sum fun _ e ↦ e := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  simp_rw [hcoord, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hsum, Complex.ofReal_mul, Complex.ofReal_prod]
  simp_rw [Complex.ofReal_pow]
  have hpow : z ^ (d - s.sum fun _ e ↦ e) * z ^ (s.sum fun _ e ↦ e) = z ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hsle]
  rw [show (p.coeff s : ℂ) * z ^ (d - s.sum fun _ e ↦ e) * (z ^ (s.sum fun _ e ↦ e) *
      ∏ i : Fin n, ((y i * Real.cos θ + g i * Real.sin θ : ℝ) : ℂ) ^ s i) =
    (z ^ (d - s.sum fun _ e ↦ e) * z ^ (s.sum fun _ e ↦ e)) * ((p.coeff s : ℂ) *
      ∏ i : Fin n, ((y i * Real.cos θ + g i * Real.sin θ : ℝ) : ℂ) ^ s i) by ring, hpow]

/-- Measure of the set of angles `θ ∈ [0, 2π)` where `e^{iθ}` lies within distance `δ` of a
fixed complex number `r`. -/
private theorem volume_circle_ball_le (r : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    volume {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | ‖Complex.exp (θ * Complex.I) - r‖ < δ} ≤
      ENNReal.ofReal (4 * Real.pi * δ) := by
  by_cases hbig : (1 : ℝ) / 2 ≤ δ
  · refine (measure_mono (Set.sep_subset _ _)).trans ?_
    rw [Real.volume_Ico, sub_zero]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.pi_pos])
  · have hδ_lt : δ < 1 / 2 := not_le.mp hbig
    by_cases hr : ‖r‖ ≤ 1 / 2
    · have hempty : {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
          ‖Complex.exp (θ * Complex.I) - r‖ < δ} = ∅ := by
        ext θ
        simp only [Set.mem_sep_iff, mem_empty_iff_false, iff_false, not_and, not_lt]
        intro _
        have hnorm : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
        have htri := norm_sub_norm_le (Complex.exp (θ * Complex.I)) r
        linarith
      rw [hempty, measure_empty]
      exact bot_le
    · have hr_gt : 1 / 2 < ‖r‖ := not_le.mp hr
      set φ : ℝ := Complex.arg r
      have hr_polar : r = (‖r‖ : ℂ) * Complex.exp (φ * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I r).symm
      have hsub : {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
          ‖Complex.exp (θ * Complex.I) - r‖ < δ} ⊆
          Set.Ioo (φ - Real.pi * δ) (φ + Real.pi * δ) ∪
          Set.Ioo (φ + 2 * Real.pi - Real.pi * δ) (φ + 2 * Real.pi + Real.pi * δ) := by
        intro θ ⟨hθ, hdist⟩
        have hsin_lt : |Real.sin ((θ - φ) / 2)| < δ := by
          have hrot : ‖Complex.exp (θ * Complex.I) - r‖ =
              ‖Complex.exp (((θ - φ : ℝ) : ℂ) * Complex.I) - (‖r‖ : ℂ)‖ := by
            conv_lhs => rw [hr_polar]
            rw [show (θ : ℂ) * Complex.I = ((θ - φ : ℝ) : ℂ) * Complex.I +
              (φ : ℂ) * Complex.I by push_cast; ring, Complex.exp_add, ← sub_mul,
              norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
          have hsq : 2 * Real.sin ((θ - φ) / 2) ^ 2 ≤
              ‖Complex.exp (((θ - φ : ℝ) : ℂ) * Complex.I) - (‖r‖ : ℂ)‖ ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            have hre : (Complex.exp (((θ - φ : ℝ) : ℂ) * Complex.I) - (‖r‖ : ℂ)).re =
                Real.cos (θ - φ) - ‖r‖ := by
              rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re]
            have him : (Complex.exp (((θ - φ : ℝ) : ℂ) * Complex.I) - (‖r‖ : ℂ)).im =
                Real.sin (θ - φ) := by
              rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.ofReal_im, sub_zero]
            rw [hre, him]
            have htrig : Real.cos (θ - φ) ^ 2 + Real.sin (θ - φ) ^ 2 = 1 :=
              Real.cos_sq_add_sin_sq _
            have hhalf : 1 - Real.cos (θ - φ) = 2 * Real.sin ((θ - φ) / 2) ^ 2 := by
              have := Real.cos_two_mul' ((θ - φ) / 2)
              rw [show 2 * ((θ - φ) / 2) = θ - φ by ring, Real.cos_sq'] at this
              linarith
            nlinarith [sq_nonneg (1 - ‖r‖), sq_nonneg (Real.sin ((θ - φ) / 2))]
          rw [hrot] at hdist
          have hdist2 : ‖Complex.exp (((θ - φ : ℝ) : ℂ) * Complex.I) - (‖r‖ : ℂ)‖ ^ 2 < δ ^ 2 :=
            pow_lt_pow_left₀ hdist (norm_nonneg _) two_ne_zero
          have : Real.sin ((θ - φ) / 2) ^ 2 < δ ^ 2 := by
            nlinarith [hsq, hdist2, sq_nonneg (Real.sin ((θ - φ) / 2))]
          have habs : |Real.sin ((θ - φ) / 2)| ^ 2 < δ ^ 2 := by rwa [sq_abs]
          nlinarith [abs_nonneg (Real.sin ((θ - φ) / 2))]
        have hφ1 : -Real.pi < φ := Complex.neg_pi_lt_arg r
        have hφ2 : φ ≤ Real.pi := Complex.arg_le_pi r
        have hdiff_lo : -Real.pi ≤ θ - φ := by linarith [hθ.1]
        have hdiff_hi : θ - φ < 3 * Real.pi := by linarith [hθ.2]
        have hsin_bound : ∀ u : ℝ, |u| ≤ Real.pi → |Real.sin (u / 2)| < δ →
            |u| < Real.pi * δ := by
          intro u hu hsu
          have hhalf_le : |u| / 2 ≤ Real.pi / 2 := by linarith
          have h1 : (2 / Real.pi) * (|u| / 2) ≤ Real.sin (|u| / 2) :=
            Real.mul_le_sin (by positivity) hhalf_le
          have h2 : Real.sin (|u| / 2) = |Real.sin (u / 2)| := by
            rcases le_or_gt 0 u with hu0 | hu0
            · rw [abs_of_nonneg hu0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
                (by positivity) (by linarith [abs_of_nonneg hu0 ▸ hu]))]
            · have hpos_s : 0 ≤ Real.sin (-u / 2) :=
                Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
                  (by linarith [abs_of_neg hu0 ▸ hu])
              rw [abs_of_neg hu0, ← abs_of_nonneg hpos_s, neg_div, Real.sin_neg, abs_neg]
          rw [h2] at h1
          have hpi : 0 < Real.pi := Real.pi_pos
          have : |u| / Real.pi < δ := by
            have heq : (2 / Real.pi) * (|u| / 2) = |u| / Real.pi := by
              field_simp [ne_of_gt hpi]
            linarith
          exact ((div_lt_iff₀ hpi).mp this).trans_eq (mul_comm _ _)
        by_cases hcase1 : θ - φ ≤ Real.pi
        · left
          have habs := hsin_bound (θ - φ) (abs_le.mpr ⟨hdiff_lo, hcase1⟩) hsin_lt
          rcases abs_lt.mp habs with ⟨hl, hr'⟩
          exact ⟨by linarith, by linarith⟩
        · right
          have h2 : |θ - φ - 2 * Real.pi| ≤ Real.pi :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          have hsin2 : |Real.sin ((θ - φ - 2 * Real.pi) / 2)| < δ := by
            rw [show (θ - φ - 2 * Real.pi) / 2 = (θ - φ) / 2 - Real.pi by ring,
              Real.sin_sub_pi, abs_neg]
            exact hsin_lt
          have habs := hsin_bound (θ - φ - 2 * Real.pi) h2 hsin2
          rcases abs_lt.mp habs with ⟨hl, hr'⟩
          exact ⟨by linarith, by linarith⟩
      calc volume {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
              ‖Complex.exp (θ * Complex.I) - r‖ < δ}
          ≤ volume (Set.Ioo (φ - Real.pi * δ) (φ + Real.pi * δ) ∪
              Set.Ioo (φ + 2 * Real.pi - Real.pi * δ) (φ + 2 * Real.pi + Real.pi * δ)) :=
            measure_mono hsub
        _ ≤ volume (Set.Ioo (φ - Real.pi * δ) (φ + Real.pi * δ)) +
            volume (Set.Ioo (φ + 2 * Real.pi - Real.pi * δ) (φ + 2 * Real.pi + Real.pi * δ)) :=
            measure_union_le _ _
        _ = ENNReal.ofReal (4 * Real.pi * δ) := by
            rw [Real.volume_Ioo, Real.volume_Ioo,
              ← ENNReal.ofReal_add (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])]
            congr 1; ring

/-- Coordinate derivative of a multivariate polynomial along `θ ↦ y cos θ + g sin θ`. -/
private theorem hasDerivAt_eval_rot {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (y g : Fin n → ℝ)
    (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ MvPolynomial.eval (fun i ↦ y i * Real.cos t + g i * Real.sin t) p)
      (∑ i : Fin n,
        MvPolynomial.eval (fun j ↦ y j * Real.cos θ + g j * Real.sin θ) (MvPolynomial.pderiv i p) *
          (-y i * Real.sin θ + g i * Real.cos θ)) θ := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa using hasDerivAt_const θ a
  | add p q hp hq =>
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    exact hp.fun_add hq
  | mul_X p j hp =>
    have hX : HasDerivAt (fun t : ℝ ↦ y j * Real.cos t + g j * Real.sin t)
        (-y j * Real.sin θ + g j * Real.cos θ) θ := by
      have h1 := (Real.hasDerivAt_cos θ).const_mul (y j)
      have h2 := (Real.hasDerivAt_sin θ).const_mul (g j)
      convert h1.fun_add h2 using 1
      ring
    have hmul := hp.fun_mul hX
    convert hmul using 1
    · ext t; simp
    · simp only [MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.eval_X, add_mul,
        Finset.sum_add_distrib]
      have h1 : (∑ i : Fin n,
          MvPolynomial.eval (fun k ↦ y k * Real.cos θ + g k * Real.sin θ) p *
            MvPolynomial.eval (fun k ↦ y k * Real.cos θ + g k * Real.sin θ)
              (MvPolynomial.pderiv i (MvPolynomial.X j)) *
            (-y i * Real.sin θ + g i * Real.cos θ)) =
          MvPolynomial.eval (fun k ↦ y k * Real.cos θ + g k * Real.sin θ) p *
            (-y j * Real.sin θ + g j * Real.cos θ) := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [MvPolynomial.pderiv_X_of_ne hij.symm]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [h1]
      have h2 : (∑ i : Fin n,
          MvPolynomial.eval (fun k ↦ y k * Real.cos θ + g k * Real.sin θ)
            (MvPolynomial.pderiv i p) *
            (y j * Real.cos θ + g j * Real.sin θ) *
            (-y i * Real.sin θ + g i * Real.cos θ)) =
          (∑ i : Fin n,
            MvPolynomial.eval (fun k ↦ y k * Real.cos θ + g k * Real.sin θ)
              (MvPolynomial.pderiv i p) *
              (-y i * Real.sin θ + g i * Real.cos θ)) *
            (y j * Real.cos θ + g j * Real.sin θ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h2, add_comm]

/-- For fixed `y, g : Fin n → ℝ`, the fraction of angles `θ ∈ [0, 2π)` where
`|h(θ)| < η |h'(θ)|` (with `h(θ) = p(y cos θ + g sin θ)`) is at most `16 d² η`. -/
private theorem measure_trigonometric_deriv_ratio_le {n d : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : p.totalDegree ≤ d) (y g : Fin n → ℝ) {η : ℝ} (hη : 0 < η) :
    (volume.real
      {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
        |MvPolynomial.eval (fun i ↦ y i * Real.cos θ + g i * Real.sin θ) p| <
          η * |∑ i : Fin n,
            MvPolynomial.eval (fun j ↦ y j * Real.cos θ + g j * Real.sin θ)
              (MvPolynomial.pderiv i p) *
            (-y i * Real.sin θ + g i * Real.cos θ)|}) / (2 * Real.pi) ≤
      16 * (d : ℝ) ^ 2 * η := by
  let h : ℝ → ℝ := fun θ ↦ MvPolynomial.eval (fun i ↦ y i * Real.cos θ + g i * Real.sin θ) p
  let h' : ℝ → ℝ := fun θ ↦
    ∑ i : Fin n,
      MvPolynomial.eval (fun j ↦ y j * Real.cos θ + g j * Real.sin θ) (MvPolynomial.pderiv i p) *
        (-y i * Real.sin θ + g i * Real.cos θ)
  let S : Set ℝ := {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | |h θ| < η * |h' θ|}
  by_cases hd0 : d = 0
  · subst hd0
    have hconst : ∀ θ, h' θ = 0 := by
      intro θ
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hp0 : MvPolynomial.pderiv i p = 0 := by
        have hlt : p.totalDegree < multiNorm (Function.update (0 : Fin n → ℕ) i 1) := by
          rw [multiNorm_eq_sum]
          rw [Finset.sum_eq_single i]
          · simp; omega
          · intro j _ hji; simp [Function.update_of_ne hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        have hzero := mvPolyPDeriv_eq_zero_of_totalDegree_lt hlt
        rw [show (1 : ℕ) = (0 : Fin n → ℕ) i + 1 by simp] at hzero
        rwa [← mvPolyPDeriv_pderiv 0 i p, mvPolyPDeriv_zero] at hzero
      simp [hp0]
    have hempty : S = ∅ := by
      ext θ
      simp only [S, Set.mem_sep_iff, mem_empty_iff_false, iff_false, not_and, not_lt]
      intro _
      rw [hconst θ, abs_zero, mul_zero]
      exact abs_nonneg _
    have h0 : volume.real S / (2 * Real.pi) = 0 := by simp [hempty]
    change volume.real S / (2 * Real.pi) ≤ _
    rw [h0]; positivity
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd0
  by_cases hbig : (1 : ℝ) / (2 * (d : ℝ)) ≤ η
  · have h1 : volume.real S / (2 * Real.pi) ≤ 1 := by
      have hsub : S ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) := fun _ hθ ↦ hθ.1
      have hle : volume.real S ≤ volume.real (Set.Ico (0 : ℝ) (2 * Real.pi)) :=
        measureReal_mono hsub (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
      have hico : volume.real (Set.Ico (0 : ℝ) (2 * Real.pi)) = 2 * Real.pi := by
        rw [measureReal_def, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal (by positivity)]
      rw [hico] at hle
      exact (div_le_one (by positivity)).mpr hle
    have h2 : (1 : ℝ) ≤ 16 * (d : ℝ) ^ 2 * η := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
      have h2d : 0 < 2 * (d : ℝ) := by positivity
      have : 1 ≤ 2 * (d : ℝ) * η := by
        have := (div_le_iff₀ h2d).mp hbig
        linarith
      nlinarith
    exact h1.trans h2
  have hη_lt : η < 1 / (2 * (d : ℝ)) := not_le.mp hbig
  set Q : ℂ[X] := trigLiftPoly d p y g
  by_cases hQ0 : Q = 0
  · have hh0 : ∀ θ, h θ = 0 := by
      intro θ
      have hev : Q.eval (Complex.exp (θ * Complex.I)) =
          (Complex.exp (θ * Complex.I)) ^ d * (h θ : ℂ) := eval_trigLiftPoly hp y g θ
      rw [hQ0, Polynomial.eval_zero] at hev
      have hne : (Complex.exp (θ * Complex.I)) ^ d ≠ 0 := pow_ne_zero d (Complex.exp_ne_zero _)
      have h0c : ((h θ : ℝ) : ℂ) = 0 := (mul_eq_zero.mp hev.symm).resolve_left hne
      exact Complex.ofReal_eq_zero.mp h0c
    have hh'0 : ∀ θ, h' θ = 0 := by
      intro θ
      have hd := hasDerivAt_eval_rot p y g θ
      have hconst : HasDerivAt h 0 θ := by
        have hfun : h = fun _ ↦ (0 : ℝ) := funext hh0
        rw [hfun]; exact hasDerivAt_const θ 0
      exact hd.unique hconst
    have hempty : S = ∅ := by
      ext θ
      simp only [S, Set.mem_sep_iff, mem_empty_iff_false, iff_false, not_and, not_lt]
      intro _
      rw [hh'0 θ, abs_zero, mul_zero]
      exact abs_nonneg _
    have h0 : volume.real S / (2 * Real.pi) = 0 := by simp [hempty]
    change volume.real S / (2 * Real.pi) ≤ _
    rw [h0]
    positivity
  -- Now `Q ≠ 0`, so `Q` splits over `ℂ` into `Q.roots` (at most `2d` roots).
  have hQdeg : Q.natDegree ≤ 2 * d := natDegree_trigLiftPoly_le hp y g
  have hQroots_card : Q.roots.card ≤ 2 * d := (Polynomial.card_roots' Q).trans hQdeg
  have hsplit : Q =
      Polynomial.C Q.leadingCoeff * (Q.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod :=
    (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.splits Q).natDegree_eq_card_roots.symm).symm
  -- Any `θ ∈ S` lies in `{θ ∈ [0, 2π) | ‖e^{iθ} - r‖ < 4 d η}` for some `r ∈ Q.roots`.
  have hcover : S ⊆ ⋃ r ∈ Q.roots.toFinset,
      {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
        ‖Complex.exp (θ * Complex.I) - r‖ < 4 * (d : ℝ) * η} := by
    intro θ ⟨hθ, hratio⟩
    set z : ℂ := Complex.exp (θ * Complex.I)
    have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
    have hznorm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    by_cases hh_zero : h θ = 0
    · have hQz : Q.eval z = 0 := by
        have hev : Q.eval z = z ^ d * (h θ : ℂ) := eval_trigLiftPoly hp y g θ
        rw [hev, hh_zero, Complex.ofReal_zero, mul_zero]
      have hrmem : z ∈ Q.roots := (Polynomial.mem_roots hQ0).mpr hQz
      rw [Set.mem_iUnion₂]
      refine ⟨z, Multiset.mem_toFinset.mpr hrmem, hθ, ?_⟩
      change ‖z - z‖ < 4 * (d : ℝ) * η
      rw [sub_self, norm_zero]
      positivity
    · -- Differentiate `z^d · h(θ) = Q(z)` w.r.t. `θ`!
      have hQz_ne : Q.eval z ≠ 0 := by
        have hev : Q.eval z = z ^ d * (h θ : ℂ) := eval_trigLiftPoly hp y g θ
        rw [hev]
        exact mul_ne_zero (pow_ne_zero d hz_ne) (Complex.ofReal_ne_zero.mpr hh_zero)
      have hd_lhs : HasDerivAt (fun t : ℝ ↦ (Complex.exp (t * Complex.I)) ^ d * ((h t : ℝ) : ℂ))
          ((d : ℂ) * Complex.I * z ^ d * (h θ : ℂ) + z ^ d * (h' θ : ℂ)) θ := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (Complex.exp (t * Complex.I)) ^ d)
            ((d : ℂ) * z ^ (d - 1) * (Complex.I * z)) θ := by
          have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I))
              (Complex.I * z) θ := by
            have hlin : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) Complex.I θ := by
              simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
            simpa [z, mul_comm] using hlin.cexp
          have := hexp.fun_pow d
          simpa using this
        have h1' : HasDerivAt (fun t : ℝ ↦ (Complex.exp (t * Complex.I)) ^ d)
            ((d : ℂ) * Complex.I * z ^ d) θ := by
          convert h1 using 1
          have hpow : z ^ (d - 1) * z = z ^ d := by
            rw [← pow_succ, Nat.sub_add_cancel hd_pos]
          calc (d : ℂ) * Complex.I * z ^ d = (d : ℂ) * Complex.I * (z ^ (d - 1) * z) := by rw [hpow]
            _ = (d : ℂ) * z ^ (d - 1) * (Complex.I * z) := by ring
        have h2 : HasDerivAt (fun t : ℝ ↦ ((h t : ℝ) : ℂ)) (h' θ : ℂ) θ :=
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_eval_rot p y g θ)
        exact h1'.fun_mul h2
      have hd_rhs : HasDerivAt (fun t : ℝ ↦ Q.eval (Complex.exp (t * Complex.I)))
          ((derivative Q).eval z * (Complex.I * z)) θ := by
        have hlin : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) Complex.I θ := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
        have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I))
            (Complex.I * z) θ := by simpa [z, mul_comm] using hlin.cexp
        exact (Polynomial.hasDerivAt Q z).comp θ hexp
      have heq_fn : (fun t : ℝ ↦ (Complex.exp (t * Complex.I)) ^ d * ((h t : ℝ) : ℂ)) =
          fun t : ℝ ↦ Q.eval (Complex.exp (t * Complex.I)) :=
        funext fun t ↦ (eval_trigLiftPoly hp y g t).symm
      rw [heq_fn] at hd_lhs
      have hderiv_eq : (d : ℂ) * Complex.I * z ^ d * (h θ : ℂ) + z ^ d * (h' θ : ℂ) =
          (derivative Q).eval z * (Complex.I * z) := hd_lhs.unique hd_rhs
      have hlogderiv : (derivative Q).eval z / Q.eval z = (Q.roots.map fun r ↦ (z - r)⁻¹).sum := by
        have hprod_deriv : ∀ (m : Multiset ℂ), (∀ r ∈ m, z - r ≠ 0) →
            (derivative (m.map fun r ↦ Polynomial.X - Polynomial.C r).prod).eval z /
              (m.map fun r ↦ Polynomial.X - Polynomial.C r).prod.eval z =
            (m.map fun r ↦ (z - r)⁻¹).sum := by
          intro m
          induction m using Multiset.induction_on with
          | empty => intro _; simp
          | cons a m ih =>
            intro hne
            simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.derivative_mul,
              Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
              sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C, Multiset.sum_cons]
            have ha : z - a ≠ 0 := hne a (Multiset.mem_cons_self a m)
            have hm : (m.map fun r ↦ Polynomial.X - Polynomial.C r).prod.eval z ≠ 0 := by
              rw [Polynomial.eval_multiset_prod]
              intro h0
              rcases Multiset.prod_eq_zero_iff.mp h0 with hm0
              rcases Multiset.mem_map.mp hm0 with ⟨P, hP, hPz⟩
              rcases Multiset.mem_map.mp hP with ⟨r, hr, rfl⟩
              simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hPz
              exact hne r (Multiset.mem_cons_of_mem hr) hPz
            rw [← ih fun r hr ↦ hne r (Multiset.mem_cons_of_mem hr)]
            field_simp [ha, hm]
        have hne_roots : ∀ r ∈ Q.roots, z - r ≠ 0 := by
          intro r hr hz0
          have hzr : z = r := sub_eq_zero.mp hz0
          subst hzr
          exact hQz_ne ((Polynomial.mem_roots hQ0).mp hr)
        have hlc_ne : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
        conv_lhs => rw [hsplit]
        rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_mul,
          Polynomial.eval_C, mul_div_mul_left _ _ hlc_ne]
        exact hprod_deriv Q.roots hne_roots
      -- Divide `hderiv_eq` by `z^d * h(θ) = Q(z)`!
      have hdiv_eq : ((h' θ / h θ : ℝ) : ℂ) =
          Complex.I * (z * ((derivative Q).eval z / Q.eval z) - (d : ℂ)) := by
        have hQz_eq : Q.eval z = z ^ d * (h θ : ℂ) := eval_trigLiftPoly hp y g θ
        have hzd_ne : z ^ d ≠ 0 := pow_ne_zero d hz_ne
        have hh_ne : (h θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh_zero
        push_cast
        rw [hQz_eq]
        field_simp [hzd_ne, hh_ne]
        linear_combination hderiv_eq
      -- Take norms!
      have hratio_le : |h' θ| / |h θ| ≤ (d : ℝ) + (Q.roots.map fun r ↦ ‖z - r‖⁻¹).sum := by
        have h1 : |h' θ| / |h θ| = ‖((h' θ / h θ : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_div]
        rw [h1, hdiv_eq, norm_mul, Complex.norm_I, one_mul, hlogderiv]
        calc ‖z * (Q.roots.map fun r ↦ (z - r)⁻¹).sum - (d : ℂ)‖
            ≤ ‖z * (Q.roots.map fun r ↦ (z - r)⁻¹).sum‖ + ‖(d : ℂ)‖ := norm_sub_le _ _
          _ = ‖(Q.roots.map fun r ↦ (z - r)⁻¹).sum‖ + (d : ℝ) := by
              rw [norm_mul, hznorm, one_mul, Complex.norm_natCast]
          _ ≤ (Q.roots.map fun r ↦ ‖z - r‖⁻¹).sum + (d : ℝ) := by
              gcongr
              have hms : ∀ m : Multiset ℂ, ‖(m.map fun r ↦ (z - r)⁻¹).sum‖ ≤
                  (m.map fun r ↦ ‖z - r‖⁻¹).sum := by
                intro m
                induction m using Multiset.induction_on with
                | empty => simp
                | cons a m ih =>
                  simp only [Multiset.map_cons, Multiset.sum_cons]
                  calc ‖(z - a)⁻¹ + (m.map fun r ↦ (z - r)⁻¹).sum‖
                      ≤ ‖(z - a)⁻¹‖ + ‖(m.map fun r ↦ (z - r)⁻¹).sum‖ := norm_add_le _ _
                    _ = ‖z - a‖⁻¹ + ‖(m.map fun r ↦ (z - r)⁻¹).sum‖ := by rw [norm_inv]
                    _ ≤ ‖z - a‖⁻¹ + (m.map fun r ↦ ‖z - r‖⁻¹).sum := add_le_add le_rfl ih
              exact hms Q.roots
          _ = (d : ℝ) + (Q.roots.map fun r ↦ ‖z - r‖⁻¹).sum := add_comm _ _
      have hgt : 1 / η < |h' θ| / |h θ| := by
        have habs_pos : 0 < |h θ| := abs_pos.mpr hh_zero
        rw [div_lt_div_iff₀ hη habs_pos, one_mul, mul_comm]
        exact hratio
      have hsum_gt : 1 / (2 * η) < (Q.roots.map fun r ↦ ‖z - r‖⁻¹).sum := by
        have hd_lt : (d : ℝ) < 1 / (2 * η) := by
          have h2d : 0 < 2 * (d : ℝ) := by positivity
          have h1 : 2 * (d : ℝ) * η < 1 := by
            have := (lt_div_iff₀ h2d).mp hη_lt
            linarith
          rw [lt_div_iff₀ (by positivity : 0 < 2 * η)]
          linarith
        have hhalf : 1 / η = 1 / (2 * η) + 1 / (2 * η) := by
          field_simp [ne_of_gt hη]; ring
        linarith
      -- Pigeonhole: at least one `r ∈ Q.roots` has `‖z - r‖⁻¹ > 1 / (4 d η)`!
      have hex_root : ∃ r ∈ Q.roots, ‖z - r‖ < 4 * (d : ℝ) * η := by
        by_contra hall
        push Not at hall
        have hle_sum : (Q.roots.map fun r ↦ ‖z - r‖⁻¹).sum ≤
            (Q.roots.card : ℝ) * (4 * (d : ℝ) * η)⁻¹ := by
          have hms : ∀ m : Multiset ℂ, (∀ r ∈ m, 4 * (d : ℝ) * η ≤ ‖z - r‖) →
              (m.map fun r ↦ ‖z - r‖⁻¹).sum ≤ (m.card : ℝ) * (4 * (d : ℝ) * η)⁻¹ := by
            intro m
            induction m using Multiset.induction_on with
            | empty => intro _; simp
            | cons a m ih =>
              intro hm
              simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
                Nat.cast_one]
              have ha := inv_anti₀ (by positivity) (hm a (Multiset.mem_cons_self a m))
              have htail := ih fun r hr ↦ hm r (Multiset.mem_cons_of_mem hr)
              linarith
          exact hms Q.roots hall
        have hcardR : (Q.roots.card : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hQroots_card
        have hup : (Q.roots.card : ℝ) * (4 * (d : ℝ) * η)⁻¹ ≤ 1 / (2 * η) := by
          calc (Q.roots.card : ℝ) * (4 * (d : ℝ) * η)⁻¹
              ≤ (2 * (d : ℝ)) * (4 * (d : ℝ) * η)⁻¹ := by gcongr
            _ = 1 / (2 * η) := by
                have hdne : (d : ℝ) ≠ 0 := by positivity
                field_simp [hdne, ne_of_gt hη]; ring
        linarith
      rcases hex_root with ⟨r, hr, hdist⟩
      rw [Set.mem_iUnion₂]
      exact ⟨r, Multiset.mem_toFinset.mpr hr, hθ, hdist⟩
  have hvol : volume S ≤ ENNReal.ofReal (32 * Real.pi * (d : ℝ) ^ 2 * η) := by
    calc volume S
        ≤ volume (⋃ r ∈ Q.roots.toFinset,
            {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
              ‖Complex.exp (θ * Complex.I) - r‖ < 4 * (d : ℝ) * η}) := measure_mono hcover
      _ ≤ ∑ r ∈ Q.roots.toFinset, volume
            {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
              ‖Complex.exp (θ * Complex.I) - r‖ < 4 * (d : ℝ) * η} := measure_biUnion_finset_le _ _
      _ ≤ ∑ _r ∈ Q.roots.toFinset, ENNReal.ofReal (4 * Real.pi * (4 * (d : ℝ) * η)) :=
            Finset.sum_le_sum fun r _ ↦ volume_circle_ball_le r (by positivity)
      _ = (Q.roots.toFinset.card : ℝ≥0∞) * ENNReal.ofReal (16 * Real.pi * (d : ℝ) * η) := by
            rw [Finset.sum_const, nsmul_eq_mul]; congr 2; ring
      _ ≤ ENNReal.ofReal (2 * (d : ℝ)) * ENNReal.ofReal (16 * Real.pi * (d : ℝ) * η) := by
            gcongr
            have hc : (Q.roots.toFinset.card : ℝ) ≤ 2 * (d : ℝ) := by
              have h1 : Q.roots.toFinset.card ≤ Q.roots.card := Multiset.toFinset_card_le Q.roots
              exact_mod_cast h1.trans hQroots_card
            rw [← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal hc
      _ = ENNReal.ofReal (32 * Real.pi * (d : ℝ) ^ 2 * η) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
  rw [measureReal_def, div_le_iff₀ (by positivity : 0 < 2 * Real.pi)]
  have htr : (volume S).toReal ≤ 32 * Real.pi * (d : ℝ) ^ 2 * η :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hvol
  linarith

/-! ### 2. Gaussian Rotation Invariance and First-Order Gradient Ratio Bound -/

/-- Orthogonal rotation `(y, g) ↦ (cos θ · y + sin θ · g, -sin θ · y + cos θ · g)` preserves
`(stdGaussPi n).prod (stdGaussPi n)`. -/
private theorem measurePreserving_gaussianRot (n : ℕ) (θ : ℝ) :
    MeasurePreserving
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        (fun i ↦ p.1 i * Real.cos θ + p.2 i * Real.sin θ,
         fun i ↦ -p.1 i * Real.sin θ + p.2 i * Real.cos θ))
      ((stdGaussPi n).prod (stdGaussPi n))
      ((stdGaussPi n).prod (stdGaussPi n)) := by
  let R : EuclideanSpace ℝ (Fin n ⊕ Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
    { toFun := fun v ↦ WithLp.toLp 2 (Sum.elim
        (fun i ↦ v (Sum.inl i) * Real.cos θ + v (Sum.inr i) * Real.sin θ)
        (fun i ↦ -v (Sum.inl i) * Real.sin θ + v (Sum.inr i) * Real.cos θ))
      invFun := fun v ↦ WithLp.toLp 2 (Sum.elim
        (fun i ↦ v (Sum.inl i) * Real.cos θ - v (Sum.inr i) * Real.sin θ)
        (fun i ↦ v (Sum.inl i) * Real.sin θ + v (Sum.inr i) * Real.cos θ))
      map_add' := fun u v ↦ by
        ext x; rcases x with i | i <;>
          simp only [WithLp.ofLp_add, Pi.add_apply, Sum.elim_inl, Sum.elim_inr] <;> ring
      map_smul' := fun c u ↦ by
        ext x; rcases x with i | i <;>
          simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            Sum.elim_inl, Sum.elim_inr] <;> ring
      left_inv := fun v ↦ by
        ext x
        have hs := Real.sin_sq_add_cos_sq θ
        rcases x with i | i <;> simp only [Sum.elim_inl, Sum.elim_inr]
        · linear_combination v.ofLp (Sum.inl i) * hs
        · linear_combination v.ofLp (Sum.inr i) * hs
      right_inv := fun v ↦ by
        ext x
        have hs := Real.sin_sq_add_cos_sq θ
        rcases x with i | i <;> simp only [Sum.elim_inl, Sum.elim_inr]
        · linear_combination v.ofLp (Sum.inl i) * hs
        · linear_combination v.ofLp (Sum.inr i) * hs
      norm_map' := fun v ↦ by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        simp only [Fintype.sum_sum_type, Real.norm_eq_abs, sq_abs, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hs := Real.sin_sq_add_cos_sq θ
        change (v.ofLp (Sum.inl i) * Real.cos θ + v.ofLp (Sum.inr i) * Real.sin θ) ^ 2 +
            (-v.ofLp (Sum.inl i) * Real.sin θ + v.ofLp (Sum.inr i) * Real.cos θ) ^ 2 =
          v.ofLp (Sum.inl i) ^ 2 + v.ofLp (Sum.inr i) ^ 2
        linear_combination (v.ofLp (Sum.inl i) ^ 2 + v.ofLp (Sum.inr i) ^ 2) * hs }
  let E := EuclideanSpace ℝ (Fin n ⊕ Fin n)
  have hrot_std : MeasurePreserving R (stdGaussian E) (stdGaussian E) :=
    ⟨R.continuous.measurable, stdGaussian_map R⟩
  -- Transport via `(Fin n → ℝ) × (Fin n → ℝ) ≃ᵐ (Fin n ⊕ Fin n → ℝ) ≃ᵐ E`!
  let e1 : ((Fin n → ℝ) × (Fin n → ℝ)) ≃ᵐ (Fin n ⊕ Fin n → ℝ) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n ↦ ℝ)).symm
  have he1 : MeasurePreserving e1 ((stdGaussPi n).prod (stdGaussPi n))
      (Measure.pi fun _ : Fin n ⊕ Fin n ↦ gaussianReal 0 1) := by
    simp_rw [stdGaussPi_eq_pi]
    exact measurePreserving_sumPiEquivProdPi_symm fun _ : Fin n ⊕ Fin n ↦ gaussianReal 0 1
  have he2 : MeasurePreserving (WithLp.toLp 2)
      (Measure.pi fun _ : Fin n ⊕ Fin n ↦ gaussianReal 0 1) (stdGaussian E) :=
    measurePreserving_toLp_pi_gaussianReal (Fin n ⊕ Fin n)
  let toE : ((Fin n → ℝ) × (Fin n → ℝ)) ≃ᵐ E :=
    e1.trans (MeasurableEquiv.toLp 2 (Fin n ⊕ Fin n → ℝ))
  have htoE : MeasurePreserving toE ((stdGaussPi n).prod (stdGaussPi n)) (stdGaussian E) :=
    he2.comp he1
  have hcomp := (htoE.symm.comp (hrot_std.comp htoE))
  convert hcomp using 1
  ext ⟨y, g⟩ <;> rfl

/-- Standard normal probability of landing outside `(-1/2, 1/2)` is at least `1/2`. -/
private theorem half_le_gaussianReal_abs_ge_half :
    (1 : ℝ) / 2 ≤ (gaussianReal 0 1).real {z : ℝ | (1 : ℝ) / 2 ≤ |z|} := by
  have hcompl : {z : ℝ | (1 : ℝ) / 2 ≤ |z|} = (Set.Ioo (-(1 : ℝ) / 2) (1 / 2))ᶜ := by
    ext z
    simp only [Set.mem_ofPred_eq, mem_compl_iff, Set.mem_Ioo]
    constructor
    · intro h ⟨h1, h2⟩
      rcases le_or_gt 0 z with hz | hz
      · rw [abs_of_nonneg hz] at h; linarith
      · rw [abs_of_neg hz] at h; linarith
    · intro h
      by_contra hlt
      push Not at hlt
      exact h (by rcases abs_lt.mp hlt with ⟨h1, h2⟩; exact ⟨by linarith, h2⟩)
  rw [hcompl, probReal_compl_eq_one_sub measurableSet_Ioo]
  have hle : gaussianReal 0 1 (Set.Ioo (-(1 : ℝ) / 2) (1 / 2)) ≤ ENNReal.ofReal (1 / 2) := by
    refine (gaussianReal_le_ofReal_mul_volume 0 one_ne_zero _).trans ?_
    rw [Real.volume_Ioo, show (1 : ℝ) / 2 - -(1 : ℝ) / 2 = 1 by ring, ENNReal.ofReal_one, mul_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [NNReal.coe_one, mul_one, inv_le_comm₀ (Real.sqrt_pos.mpr (by positivity)) (by norm_num)]
    rw [show ((1 : ℝ) / 2)⁻¹ = 2 by norm_num, Real.le_sqrt (by norm_num) (by positivity)]
    linarith [Real.pi_gt_three]
  have htr : (gaussianReal 0 1).real (Set.Ioo (-(1 : ℝ) / 2) (1 / 2)) ≤ 1 / 2 :=
    ENNReal.toReal_le_of_le_ofReal (by norm_num) hle
  linarith

/-- First-order gradient norm equals Euclidean norm of the partial-derivative vector. -/
private theorem polyGradSq_one_eq_sum_pderiv_sq {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (y : Fin n → ℝ) :
    polyGradSq 1 p y = ∑ i : Fin n, (MvPolynomial.eval y (MvPolynomial.pderiv i p)) ^ 2 := by
  rw [polyGradSq_eq_sum]
  symm
  refine Finset.sum_bij (fun i _ ↦ Function.update (0 : Fin n → ℕ) i 1) ?_ ?_ ?_ ?_
  · intro i _
    rw [mem_multiIndicesEq, multiNorm_eq_sum]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Function.update_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro i₁ _ i₂ _ heq
    have hval := congr_fun heq i₁
    simp only [Function.update_self] at hval
    by_contra hne
    rw [Function.update_of_ne hne, Pi.zero_apply] at hval
    omega
  · intro α hα
    have h1 : multiNorm α = 1 := mem_multiIndicesEq.mp hα
    have hex : ∃ i : Fin n, α i = 1 := by
      by_contra hall; push Not at hall
      have h0 : ∀ i : Fin n, α i = 0 := fun i ↦ by
        have hle : α i ≤ multiNorm α :=
          Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        have := hall i; omega
      have : multiNorm α = 0 := by simp [multiNorm_eq_sum, h0]
      omega
    rcases hex with ⟨i, hi⟩
    refine ⟨i, Finset.mem_univ i, ?_⟩
    ext j
    by_cases hji : j = i
    · subst hji; simp [hi]
    · rw [Function.update_of_ne hji, Pi.zero_apply]
      have hsum : α i + ∑ k ∈ Finset.univ.erase i, α k = 1 := by
        rwa [Finset.add_sum_erase Finset.univ α (Finset.mem_univ i)]
      have hrest : ∑ k ∈ Finset.univ.erase i, α k = 0 := by omega
      exact ((Finset.sum_eq_zero_iff.mp hrest) j
        (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)).symm
  · intro i _
    have hpd : mvPolyPDeriv (Function.update (0 : Fin n → ℕ) i 1) p = MvPolynomial.pderiv i p := by
      rw [show (1 : ℕ) = (0 : Fin n → ℕ) i + 1 by simp,
        ← mvPolyPDeriv_pderiv 0 i p, mvPolyPDeriv_zero]
    rw [hpd]

/-- First-order Kelley–Meka ratio bound: for any degree-`≤ d` polynomial `p` and `η > 0`,
`Pr_y[‖∇p(y)‖ > (2 / η) |p(y)|] ≤ 32 d² η`. -/
private theorem prob_grad_gt_mul_abs_le {n d : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : p.totalDegree ≤ d) {η : ℝ} (hη : 0 < η) :
    (stdGaussPi n).real {y : Fin n → ℝ | (2 / η) * |MvPolynomial.eval y p| < polyGradNorm 1 p y} ≤
      32 * (d : ℝ) ^ 2 * η := by
  let A : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    {q | |MvPolynomial.eval q.1 p| <
      η * |∑ i : Fin n, MvPolynomial.eval q.1 (MvPolynomial.pderiv i p) * q.2 i|}
  have hA_meas : MeasurableSet A := by
    have hf1 : Continuous (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦ |MvPolynomial.eval q.1 p|) :=
      ((MvPolynomial.continuous_eval p).comp continuous_fst).abs
    have hf2 : Continuous (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦
        η * |∑ i : Fin n, MvPolynomial.eval q.1 (MvPolynomial.pderiv i p) * q.2 i|) := by
      refine continuous_const.mul (Continuous.abs (continuous_finset_sum' _ _ fun i _ ↦ ?_))
      exact ((MvPolynomial.continuous_eval _).comp continuous_fst).mul
        ((continuous_apply i).comp continuous_snd)
    exact isOpen_lt hf1 hf2 |>.measurableSet
  -- Step 1: Bound `((stdGaussPi n).prod (stdGaussPi n)).real A ≤ 16 d² η` via rotation invariance!
  have hA_le : ((stdGaussPi n).prod (stdGaussPi n)).real A ≤ 16 * (d : ℝ) ^ 2 * η := by
    let μ := (stdGaussPi n).prod (stdGaussPi n)
    let rot : ℝ → (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) := fun θ q ↦
      (fun i ↦ q.1 i * Real.cos θ + q.2 i * Real.sin θ,
       fun i ↦ -q.1 i * Real.sin θ + q.2 i * Real.cos θ)
    have hrot_ind : ∀ θ : ℝ,
        μ.real A = ∫ q, Set.indicator A (fun _ ↦ (1 : ℝ)) (rot θ q) ∂μ := by
      intro θ
      have hmp := measurePreserving_gaussianRot n θ
      have hmap := integral_map (μ := μ) hmp.measurable.aemeasurable
        ((measurable_const (a := (1 : ℝ))).indicator hA_meas).aestronglyMeasurable
      rw [hmp.map_eq, integral_indicator_const _ hA_meas, smul_eq_mul, mul_one] at hmap
      exact hmap
    have hmeas_ind : Measurable (fun z : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) ↦
        Set.indicator A (fun _ ↦ (1 : ℝ)) (rot z.1 z.2)) := by
      refine (measurable_const.indicator hA_meas).comp ?_
      refine Measurable.prodMk ?_ ?_
      · exact measurable_pi_iff.mpr fun i ↦ by
          have h1 : Measurable
              (fun z : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) ↦ z.2.1 i * Real.cos z.1) :=
            ((measurable_pi_apply i).comp measurable_snd.fst).mul
              (Real.continuous_cos.measurable.comp measurable_fst)
          have h2 : Measurable
              (fun z : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) ↦ z.2.2 i * Real.sin z.1) :=
            ((measurable_pi_apply i).comp measurable_snd.snd).mul
              (Real.continuous_sin.measurable.comp measurable_fst)
          exact h1.add h2
      · exact measurable_pi_iff.mpr fun i ↦ by
          have h1 : Measurable
              (fun z : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) ↦ -z.2.1 i * Real.sin z.1) :=
            (((measurable_pi_apply i).comp measurable_snd.fst).neg).mul
              (Real.continuous_sin.measurable.comp measurable_fst)
          have h2 : Measurable
              (fun z : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) ↦ z.2.2 i * Real.cos z.1) :=
            ((measurable_pi_apply i).comp measurable_snd.snd).mul
              (Real.continuous_cos.measurable.comp measurable_fst)
          exact h1.add h2
    let ν : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi))
    have hν_fin : IsFiniteMeasure ν := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ, Real.volume_Ico, sub_zero]
      exact ENNReal.ofReal_lt_top
    have hint_prod : Integrable (fun z : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) ↦
        Set.indicator A (fun _ ↦ (1 : ℝ)) (rot z.1 z.2)) (ν.prod μ) := by
      refine Integrable.of_bound hmeas_ind.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs]
      by_cases hz : rot z.1 z.2 ∈ A <;> simp [hz]
    have hconst_int : (2 * Real.pi) * μ.real A =
        ∫ θ, (∫ q, Set.indicator A (fun _ ↦ (1 : ℝ)) (rot θ q) ∂μ) ∂ν := by
      simp_rw [← hrot_ind]
      rw [integral_const, smul_eq_mul]
      congr 1
      rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero,
        ENNReal.toReal_ofReal (by positivity)]
    have hfub : ∫ θ, (∫ q, Set.indicator A (fun _ ↦ (1 : ℝ)) (rot θ q) ∂μ) ∂ν =
        ∫ q, (∫ θ, Set.indicator A (fun _ ↦ (1 : ℝ)) (rot θ q) ∂ν) ∂μ :=
      integral_integral_swap hint_prod
    have hinner : ∀ q : (Fin n → ℝ) × (Fin n → ℝ),
        (∫ θ, Set.indicator A (fun _ ↦ (1 : ℝ)) (rot θ q) ∂ν) ≤
          (2 * Real.pi) * (16 * (d : ℝ) ^ 2 * η) := by
      intro ⟨y, g⟩
      have hset : {θ : ℝ | rot θ (y, g) ∈ A} ∩ Set.Ico (0 : ℝ) (2 * Real.pi) =
          {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
            |MvPolynomial.eval (fun i ↦ y i * Real.cos θ + g i * Real.sin θ) p| <
              η * |∑ i : Fin n,
                MvPolynomial.eval (fun j ↦ y j * Real.cos θ + g j * Real.sin θ)
                  (MvPolynomial.pderiv i p) *
                (-y i * Real.sin θ + g i * Real.cos θ)|} := by
        ext θ; simp [A, rot, and_comm]
      have hmeas_q : MeasurableSet {θ : ℝ | rot θ (y, g) ∈ A} :=
        (hmeas_ind.comp (measurable_id.prodMk (measurable_const (a := (y, g)))))
          (measurableSet_singleton 1) |> fun h ↦ by
            convert h using 1
            ext θ; by_cases hA : rot θ (y, g) ∈ A <;> simp [hA]
      have hEq_int : ∫ θ, Set.indicator A (fun _ ↦ (1 : ℝ)) (rot θ (y, g)) ∂ν =
          volume.real ({θ : ℝ | rot θ (y, g) ∈ A} ∩ Set.Ico (0 : ℝ) (2 * Real.pi)) := by
        have hfn : (fun θ ↦ Set.indicator A (fun _ ↦ (1 : ℝ)) (rot θ (y, g))) =
            Set.indicator {θ : ℝ | rot θ (y, g) ∈ A} (fun _ ↦ (1 : ℝ)) := by
          ext θ; by_cases hA : rot θ (y, g) ∈ A <;> simp [hA]
        rw [hfn, integral_indicator_const _ hmeas_q, smul_eq_mul, mul_one,
          measureReal_def, Measure.restrict_apply hmeas_q, ← measureReal_def]
      rw [hEq_int, hset]
      have hbd := measure_trigonometric_deriv_ratio_le p hp y g hη
      exact (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hbd |>.trans_eq (mul_comm _ _)
    have htotal : (2 * Real.pi) * μ.real A ≤ (2 * Real.pi) * (16 * (d : ℝ) ^ 2 * η) := by
      rw [hconst_int, hfub]
      calc ∫ q, (∫ θ, Set.indicator A (fun _ ↦ (1 : ℝ)) (rot θ q) ∂ν) ∂μ
          ≤ ∫ _q, (2 * Real.pi) * (16 * (d : ℝ) ^ 2 * η) ∂μ := by
            refine integral_mono ?_ (integrable_const _) hinner
            exact hint_prod.integral_prod_right
        _ = (2 * Real.pi) * (16 * (d : ℝ) ^ 2 * η) := by simp
    exact le_of_mul_le_mul_left htotal (by positivity)
  -- Step 2: Slice `A` along fixed `y` and use `Pr_g[|⟨∇p(y), g⟩| ≥ (1/2) ‖∇p(y)‖] ≥ 1/2`!
  let B : Set (Fin n → ℝ) :=
    {y : Fin n → ℝ | (2 / η) * |MvPolynomial.eval y p| < polyGradNorm 1 p y}
  have hB_meas : MeasurableSet B := by
    have h1 : Continuous (fun y : Fin n → ℝ ↦ (2 / η) * |MvPolynomial.eval y p|) :=
      continuous_const.mul (MvPolynomial.continuous_eval p).abs
    have h2 : Continuous (fun y : Fin n → ℝ ↦ polyGradNorm 1 p y) := by
      simp_rw [polyGradNorm_eq_sqrt, polyGradSq_eq_sum]
      exact Real.continuous_sqrt.comp (continuous_finset_sum' _ _ fun α _ ↦
        (MvPolynomial.continuous_eval _).pow 2)
    exact (isOpen_lt h1 h2).measurableSet
  have hslice : ∀ y : Fin n → ℝ,
      Set.indicator B (fun _ ↦ (1 : ℝ) / 2) y ≤
        ∫ g, Set.indicator A (fun _ ↦ (1 : ℝ)) (y, g) ∂stdGaussPi n := by
    intro y
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy]
      have hy' : (2 / η) * |MvPolynomial.eval y p| < polyGradNorm 1 p y := hy
      have hgrad_pos : 0 < polyGradNorm 1 p y := by
        have h0 : 0 ≤ (2 / η) * |MvPolynomial.eval y p| := by positivity
        linarith
      let a : Fin n → ℝ := fun i ↦ MvPolynomial.eval y (MvPolynomial.pderiv i p)
      have ha_norm : Real.sqrt (a ⬝ᵥ a) = polyGradNorm 1 p y := by
        rw [polyGradNorm_eq_sqrt, polyGradSq_one_eq_sum_pderiv_sq]
        congr 1; simp [dotProduct, a, sq]
      have hsub : {g : Fin n → ℝ | (1 : ℝ) / 2 * polyGradNorm 1 p y ≤ |a ⬝ᵥ g|} ⊆
          {g : Fin n → ℝ | (y, g) ∈ A} := by
        intro g hg
        simp only [Set.mem_ofPred_eq, A] at hg ⊢
        have hdot : (∑ i : Fin n, MvPolynomial.eval y (MvPolynomial.pderiv i p) * g i) =
            a ⬝ᵥ g := rfl
        rw [hdot]
        have h1 : |MvPolynomial.eval y p| < (η / 2) * polyGradNorm 1 p y := by
          have : 2 * |MvPolynomial.eval y p| < η * polyGradNorm 1 p y := by
            rwa [div_mul_eq_mul_div, div_lt_iff₀ hη, mul_comm (polyGradNorm 1 p y)] at hy'
          linarith
        have h2 : (η / 2) * polyGradNorm 1 p y ≤ η * |a ⬝ᵥ g| := by
          have : (1 / 2) * polyGradNorm 1 p y ≤ |a ⬝ᵥ g| := hg
          nlinarith
        linarith
      have hA_y_meas : MeasurableSet {g : Fin n → ℝ | (y, g) ∈ A} :=
        (measurable_const.prodMk measurable_id) hA_meas
      have hInt : ∫ g, Set.indicator A (fun _ ↦ (1 : ℝ)) (y, g) ∂stdGaussPi n =
          (stdGaussPi n).real {g : Fin n → ℝ | (y, g) ∈ A} := by
        have hfn : (fun g ↦ Set.indicator A (fun _ ↦ (1 : ℝ)) (y, g)) =
            Set.indicator {g : Fin n → ℝ | (y, g) ∈ A} (fun _ ↦ (1 : ℝ)) := by
          ext g; by_cases hg : (y, g) ∈ A <;> simp [hg]
        rw [hfn, integral_indicator_const _ hA_y_meas, smul_eq_mul, mul_one]
      rw [hInt]
      have hmap := pi_gaussianReal_map_dotProduct_eq_map_const_mul a
      have hprob_ge : (1 : ℝ) / 2 ≤
          (stdGaussPi n).real {g : Fin n → ℝ | (1 : ℝ) / 2 * polyGradNorm 1 p y ≤ |a ⬝ᵥ g|} := by
        have hset_eq : {g : Fin n → ℝ | (1 : ℝ) / 2 * polyGradNorm 1 p y ≤ |a ⬝ᵥ g|} =
            (a ⬝ᵥ ·) ⁻¹' {u : ℝ | (1 : ℝ) / 2 * polyGradNorm 1 p y ≤ |u|} := rfl
        have hs_meas : MeasurableSet {u : ℝ | (1 : ℝ) / 2 * polyGradNorm 1 p y ≤ |u|} :=
          isClosed_le continuous_const continuous_abs |>.measurableSet
        have hdot_meas : Measurable (fun g : Fin n → ℝ ↦ a ⬝ᵥ g) := by
          unfold dotProduct; fun_prop
        have hmap_real : ((stdGaussPi n).map (a ⬝ᵥ ·)).real
              {u : ℝ | (1 : ℝ) / 2 * polyGradNorm 1 p y ≤ |u|} =
            (stdGaussPi n).real
              ((a ⬝ᵥ ·) ⁻¹' {u : ℝ | (1 : ℝ) / 2 * polyGradNorm 1 p y ≤ |u|}) := by
          rw [measureReal_def, measureReal_def, Measure.map_apply hdot_meas hs_meas]
        rw [hset_eq, ← hmap_real]
        rw [stdGaussPi_eq_pi]
        rw [hmap, ha_norm]
        have hmul_meas : Measurable (fun z : ℝ ↦ polyGradNorm 1 p y * z) := by fun_prop
        rw [measureReal_def, Measure.map_apply hmul_meas hs_meas]
        have hpre : (fun z : ℝ ↦ polyGradNorm 1 p y * z) ⁻¹'
            {u : ℝ | (1 : ℝ) / 2 * polyGradNorm 1 p y ≤ |u|} =
            {z : ℝ | (1 : ℝ) / 2 ≤ |z|} := by
          ext z
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, abs_mul, abs_of_pos hgrad_pos]
          constructor <;> intro h <;> nlinarith
        rw [hpre, ← measureReal_def]
        exact half_le_gaussianReal_abs_ge_half
      exact hprob_ge.trans (measureReal_mono hsub)
    · rw [Set.indicator_of_notMem hy]
      exact integral_nonneg fun g ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hIntA : ((stdGaussPi n).prod (stdGaussPi n)).real A =
      ∫ y, (∫ g, Set.indicator A (fun _ ↦ (1 : ℝ)) (y, g) ∂stdGaussPi n) ∂stdGaussPi n := by
    have hintA : Integrable (Set.indicator A (fun _ ↦ (1 : ℝ)))
        ((stdGaussPi n).prod (stdGaussPi n)) :=
      (integrable_const (1 : ℝ)).indicator hA_meas
    rw [← integral_prod _ hintA, integral_indicator_const _ hA_meas, smul_eq_mul, mul_one]
  have hIntB : (1 : ℝ) / 2 * (stdGaussPi n).real B ≤
      ((stdGaussPi n).prod (stdGaussPi n)).real A := by
    rw [hIntA]
    have hint_B : Integrable (Set.indicator B (fun _ ↦ (1 : ℝ) / 2)) (stdGaussPi n) :=
      (integrable_const _).indicator hB_meas
    have hint_A : Integrable (fun y ↦ ∫ g, Set.indicator A (fun _ ↦ (1 : ℝ)) (y, g) ∂stdGaussPi n)
        (stdGaussPi n) :=
      ((integrable_const (1 : ℝ)).indicator hA_meas).integral_prod_left
    have h1 := integral_mono hint_B hint_A hslice
    rw [integral_indicator_const _ hB_meas, smul_eq_mul, mul_comm] at h1
    exact h1
  linarith

/-! ### 3. Gaussian Quadratic Form Fourth-Moment Bound and Paley–Zygmund -/

/-- Exact Gaussian moments `𝔼[Z²] = 1` and `𝔼[Z⁴] = 3` for `Z ~ 𝒩(0, 1)`. -/
private theorem integral_pow_two_gaussianReal :
    ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
  have h1 := integral_aeval_hermite_mul_aeval_hermite 1 1
  simp only [Polynomial.hermite_one, Polynomial.aeval_X, ← sq, ↓reduceIte,
    Nat.factorial_one, Nat.cast_one] at h1
  exact h1

private theorem integral_pow_four_gaussianReal :
    ∫ t : ℝ, t ^ 4 ∂gaussianReal 0 1 = 3 := by
  have h2 := integral_aeval_hermite_mul_aeval_hermite 2 2
  have hH2 : ∀ t : ℝ, (aeval t (Polynomial.hermite 2) : ℝ) = t ^ 2 - 1 := by
    intro t
    have : Polynomial.hermite 2 = Polynomial.X ^ 2 - 1 := by
      rw [Polynomial.hermite_succ_succ, Polynomial.hermite_one, Polynomial.hermite_zero]
      simp [sq]
    rw [this]; simp
  simp_rw [hH2] at h2
  have hexp : ∀ t : ℝ, (t ^ 2 - 1) * (t ^ 2 - 1) = t ^ 4 - 2 * t ^ 2 + 1 := fun t ↦ by ring
  simp_rw [hexp] at h2
  have hi4 := TauCeti.integrable_pow_gaussianReal 0 1 4
  have hi2 := TauCeti.integrable_pow_gaussianReal 0 1 2
  have hadd := integral_add (hi4.sub (hi2.const_mul 2)) (integrable_const (1 : ℝ))
  have hsub := integral_sub hi4 (hi2.const_mul 2)
  dsimp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
  rw [hadd, hsub, integral_const_mul, integral_pow_two_gaussianReal, integral_const,
    probReal_univ, smul_eq_mul, one_mul] at h2
  simp [Nat.factorial] at h2
  linarith

/-- For independent standard Gaussians `w : ι → ℝ` and vectors `u, v : ι → ℝ`,
`𝔼[(u ⬝ w)² (v ⬝ w)²] ≤ 3 (∑ u_α²) (∑ v_β²)`. -/
private theorem integral_sq_dotProduct_mul_sq_dotProduct_le {ι : Type*} [Fintype ι]
    (u v : ι → ℝ) :
    ∫ w : ι → ℝ, (u ⬝ᵥ w) ^ 2 * (v ⬝ᵥ w) ^ 2 ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) ≤
      3 * (∑ a : ι, u a ^ 2) * (∑ b : ι, v b ^ 2) := by
  classical
  have h4th : ∀ a : ι → ℝ,
      ∫ w : ι → ℝ, (a ⬝ᵥ w) ^ 4 ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
        3 * (∑ i : ι, a i ^ 2) ^ 2 := by
    intro a
    have hdot_meas : Measurable (fun w : ι → ℝ ↦ a ⬝ᵥ w) := by unfold dotProduct; fun_prop
    have hmap := pi_gaussianReal_map_dotProduct_eq_map_const_mul a
    have h1 : ∫ w : ι → ℝ, (a ⬝ᵥ w) ^ 4 ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
        ∫ x : ℝ, x ^ 4 ∂((Measure.pi fun _ : ι ↦ gaussianReal 0 1).map (a ⬝ᵥ ·)) :=
      (integral_map hdot_meas.aemeasurable (continuous_pow 4).aestronglyMeasurable).symm
    rw [h1, hmap, integral_map (by fun_prop) (continuous_pow 4).aestronglyMeasurable]
    simp_rw [mul_pow]
    rw [integral_const_mul, integral_pow_four_gaussianReal]
    have hsq : Real.sqrt (a ⬝ᵥ a) ^ 4 = (∑ i : ι, a i ^ 2) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by
        unfold dotProduct; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (a i))]
      congr 1; simp [dotProduct, sq]
    rw [hsq]; ring
  set Su := ∑ a : ι, u a ^ 2
  set Sv := ∑ b : ι, v b ^ 2
  by_cases hSu : Su = 0
  · have hu0 : ∀ a : ι, u a = 0 := fun a ↦ sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hSu a (Finset.mem_univ a))
    simp [dotProduct, hu0, hSu]
  by_cases hSv : Sv = 0
  · have hv0 : ∀ b : ι, v b = 0 := fun b ↦ sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hSv b (Finset.mem_univ b))
    simp [dotProduct, hv0, hSv]
  have hSu_pos : 0 < Su := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hSu)
  have hSv_pos : 0 < Sv := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hSv)
  let c : ℝ := Sv / Su
  have hc_pos : 0 < c := div_pos hSv_pos hSu_pos
  have hpt : ∀ w : ι → ℝ, (u ⬝ᵥ w) ^ 2 * (v ⬝ᵥ w) ^ 2 ≤
      (c / 2) * (u ⬝ᵥ w) ^ 4 + (1 / (2 * c)) * (v ⬝ᵥ w) ^ 4 := fun w ↦ by
    have hsq : 0 ≤ (Real.sqrt c * (u ⬝ᵥ w) ^ 2 - (Real.sqrt c)⁻¹ * (v ⬝ᵥ w) ^ 2) ^ 2 := sq_nonneg _
    have hsc : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc_pos.le
    have hsc_ne : Real.sqrt c ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc_pos)
    have hexp : (Real.sqrt c * (u ⬝ᵥ w) ^ 2 - (Real.sqrt c)⁻¹ * (v ⬝ᵥ w) ^ 2) ^ 2 =
        c * (u ⬝ᵥ w) ^ 4 - 2 * ((u ⬝ᵥ w) ^ 2 * (v ⬝ᵥ w) ^ 2) + c⁻¹ * (v ⬝ᵥ w) ^ 4 := by
      have h1 : (Real.sqrt c * (u ⬝ᵥ w) ^ 2 - (Real.sqrt c)⁻¹ * (v ⬝ᵥ w) ^ 2) ^ 2 =
          Real.sqrt c ^ 2 * (u ⬝ᵥ w) ^ 4 -
            2 * (Real.sqrt c * (Real.sqrt c)⁻¹) * ((u ⬝ᵥ w) ^ 2 * (v ⬝ᵥ w) ^ 2) +
            (Real.sqrt c)⁻¹ ^ 2 * (v ⬝ᵥ w) ^ 4 := by ring
      rw [h1, hsc, mul_inv_cancel₀ hsc_ne, inv_pow, hsc]; ring
    rw [hexp] at hsq
    rw [show 1 / (2 * c) = c⁻¹ / 2 by field_simp [ne_of_gt hc_pos]]; linarith
  have hi_dot4 : ∀ a : ι → ℝ, Integrable (fun w : ι → ℝ ↦ (a ⬝ᵥ w) ^ 4)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := fun a ↦ by
    have hdot_meas : Measurable (fun w : ι → ℝ ↦ a ⬝ᵥ w) := by unfold dotProduct; fun_prop
    have h1 : Integrable (fun x : ℝ ↦ x ^ 4)
        ((Measure.pi fun _ : ι ↦ gaussianReal 0 1).map (a ⬝ᵥ ·)) := by
      rw [pi_gaussianReal_map_dotProduct_eq_map_const_mul a,
        integrable_map_measure (continuous_pow 4).aestronglyMeasurable (by fun_prop)]
      simpa [Function.comp_def, mul_pow] using
        (TauCeti.integrable_pow_gaussianReal 0 1 4).const_mul _
    exact (integrable_map_measure (continuous_pow 4).aestronglyMeasurable
      hdot_meas.aemeasurable).mp h1
  have hi_u4 := hi_dot4 u
  have hi_v4 := hi_dot4 v
  have hi_prod : Integrable (fun w : ι → ℝ ↦ (u ⬝ᵥ w) ^ 2 * (v ⬝ᵥ w) ^ 2)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
    refine ((hi_u4.const_mul (c / 2)).add (hi_v4.const_mul (1 / (2 * c)))).mono' ?_ ?_
    · exact (((by unfold dotProduct; fun_prop : Continuous fun w ↦ u ⬝ᵥ w).pow 2).mul
        ((by unfold dotProduct; fun_prop : Continuous fun w ↦ v ⬝ᵥ w).pow 2)).aestronglyMeasurable
    · filter_upwards with w
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt w
  calc ∫ w, (u ⬝ᵥ w) ^ 2 * (v ⬝ᵥ w) ^ 2 ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)
      ≤ ∫ w, ((c / 2) * (u ⬝ᵥ w) ^ 4 + (1 / (2 * c)) * (v ⬝ᵥ w) ^ 4)
          ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
        integral_mono hi_prod ((hi_u4.const_mul _).add (hi_v4.const_mul _)) hpt
    _ = (c / 2) * (3 * Su ^ 2) + (1 / (2 * c)) * (3 * Sv ^ 2) := by
        rw [integral_add (hi_u4.const_mul _) (hi_v4.const_mul _),
          integral_const_mul, integral_const_mul, h4th u, h4th v]
    _ = 3 * Su * Sv := by
        dsimp only [c]; field_simp [ne_of_gt hSu_pos, ne_of_gt hSv_pos]; ring

/-- Paley–Zygmund lower bound for Gaussian quadratic forms:
for any matrix `A : Fin n → ι → ℝ` with `S = ∑ i, ∑ β, (A i β)² > 0`,
`Pr_{w ~ 𝒩(0,1)^ι}[∑ i, (A i ⬝ w)² ≥ S / 4] ≥ 3 / 16`. -/
private theorem prob_gaussian_quadForm_ge_quarter {n : ℕ} {ι : Type*} [Fintype ι]
    (A : Fin n → ι → ℝ) (hS : 0 < ∑ i : Fin n, ∑ β : ι, (A i β) ^ 2) :
    (3 : ℝ) / 16 ≤
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1).real
        {w : ι → ℝ | (∑ i : Fin n, ∑ β : ι, (A i β) ^ 2) / 4 ≤ ∑ i : Fin n, (A i ⬝ᵥ w) ^ 2} := by
  classical
  let μ := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  let S : ℝ := ∑ i : Fin n, ∑ β : ι, (A i β) ^ 2
  let Z : (ι → ℝ) → ℝ := fun w ↦ ∑ i : Fin n, (A i ⬝ᵥ w) ^ 2
  have hZ_cont : Continuous Z := by
    refine continuous_finset_sum' _ _ fun i _ ↦ ?_
    have : Continuous (fun w : ι → ℝ ↦ A i ⬝ᵥ w) := by unfold dotProduct; fun_prop
    exact this.pow 2
  have hi_sq : ∀ i : Fin n, Integrable (fun w : ι → ℝ ↦ (A i ⬝ᵥ w) ^ 2) μ := by
    intro i
    have hdot_meas : Measurable (fun w : ι → ℝ ↦ A i ⬝ᵥ w) := by unfold dotProduct; fun_prop
    have h1 : Integrable (fun x : ℝ ↦ x ^ 2) (μ.map (A i ⬝ᵥ ·)) := by
      rw [pi_gaussianReal_map_dotProduct_eq_map_const_mul,
        integrable_map_measure (continuous_pow 2).aestronglyMeasurable (by fun_prop)]
      simpa [Function.comp_def, mul_pow] using
        (TauCeti.integrable_pow_gaussianReal 0 1 2).const_mul _
    exact (integrable_map_measure (continuous_pow 2).aestronglyMeasurable
      hdot_meas.aemeasurable).mp h1
  have hEZ : ∫ w, Z w ∂μ = S := by
    dsimp only [Z, S]
    rw [MeasureTheory.integral_finsetSum _ fun i _ ↦ hi_sq i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdot_meas : Measurable (fun w : ι → ℝ ↦ A i ⬝ᵥ w) := by unfold dotProduct; fun_prop
    have h1 : ∫ w, (A i ⬝ᵥ w) ^ 2 ∂μ = ∫ x : ℝ, x ^ 2 ∂(μ.map (A i ⬝ᵥ ·)) :=
      (integral_map hdot_meas.aemeasurable (continuous_pow 2).aestronglyMeasurable).symm
    rw [h1, pi_gaussianReal_map_dotProduct_eq_map_const_mul,
      integral_map (by fun_prop) (continuous_pow 2).aestronglyMeasurable]
    simp_rw [mul_pow]
    rw [integral_const_mul, integral_pow_two_gaussianReal, mul_one,
      Real.sq_sqrt (by unfold dotProduct; exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)]
    simp [dotProduct, sq]
  have hi_Z : Integrable Z μ := MeasureTheory.integrable_finsetSum _ fun i _ ↦ hi_sq i
  have hi_prod : ∀ i j : Fin n, Integrable (fun w : ι → ℝ ↦ (A i ⬝ᵥ w) ^ 2 * (A j ⬝ᵥ w) ^ 2) μ := by
    intro i j
    have hi4 : ∀ k : Fin n, Integrable (fun w : ι → ℝ ↦ (A k ⬝ᵥ w) ^ 4) μ := by
      intro k
      have hdot_meas : Measurable (fun w : ι → ℝ ↦ A k ⬝ᵥ w) := by unfold dotProduct; fun_prop
      have h1 : Integrable (fun x : ℝ ↦ x ^ 4) (μ.map (A k ⬝ᵥ ·)) := by
        rw [pi_gaussianReal_map_dotProduct_eq_map_const_mul,
          integrable_map_measure (continuous_pow 4).aestronglyMeasurable (by fun_prop)]
        simpa [Function.comp_def, mul_pow] using
          (TauCeti.integrable_pow_gaussianReal 0 1 4).const_mul _
      exact (integrable_map_measure (continuous_pow 4).aestronglyMeasurable
        hdot_meas.aemeasurable).mp h1
    refine ((hi4 i).add (hi4 j)).mono' ?_ ?_
    · have hi_c : Continuous (fun w : ι → ℝ ↦ A i ⬝ᵥ w) := by unfold dotProduct; fun_prop
      have hj_c : Continuous (fun w : ι → ℝ ↦ A j ⬝ᵥ w) := by unfold dotProduct; fun_prop
      exact ((hi_c.pow 2).mul (hj_c.pow 2)).aestronglyMeasurable
    · filter_upwards with w
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg ((A i ⬝ᵥ w) ^ 2 - (A j ⬝ᵥ w) ^ 2),
        sq_nonneg ((A i ⬝ᵥ w) ^ 2), sq_nonneg ((A j ⬝ᵥ w) ^ 2)]
  have hi_Z2 : Integrable (fun w ↦ Z w ^ 2) μ := by
    have heq : (fun w ↦ Z w ^ 2) =
        fun w ↦ ∑ i : Fin n, ∑ j : Fin n, (A i ⬝ᵥ w) ^ 2 * (A j ⬝ᵥ w) ^ 2 := by
      ext w; dsimp only [Z]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    rw [heq]
    exact MeasureTheory.integrable_finsetSum _ fun i _ ↦
      MeasureTheory.integrable_finsetSum _ fun j _ ↦ hi_prod i j
  have hEZ2 : ∫ w, Z w ^ 2 ∂μ ≤ 3 * S ^ 2 := by
    have heq : (fun w ↦ Z w ^ 2) =
        fun w ↦ ∑ i : Fin n, ∑ j : Fin n, (A i ⬝ᵥ w) ^ 2 * (A j ⬝ᵥ w) ^ 2 := by
      ext w; dsimp only [Z]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    rw [heq, MeasureTheory.integral_finsetSum _ fun i _ ↦
      MeasureTheory.integrable_finsetSum _ fun j _ ↦ hi_prod i j]
    calc ∑ i : Fin n, ∫ w, ∑ j : Fin n, (A i ⬝ᵥ w) ^ 2 * (A j ⬝ᵥ w) ^ 2 ∂μ
        = ∑ i : Fin n, ∑ j : Fin n, ∫ w, (A i ⬝ᵥ w) ^ 2 * (A j ⬝ᵥ w) ^ 2 ∂μ := by
          refine Finset.sum_congr rfl fun i _ ↦
            MeasureTheory.integral_finsetSum _ fun j _ ↦ hi_prod i j
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, 3 * (∑ β : ι, (A i β) ^ 2) * (∑ γ : ι, (A j γ) ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            integral_sq_dotProduct_mul_sq_dotProduct_le (A i) (A j)
      _ = 3 * S ^ 2 := by
          dsimp only [S]
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  let E : Set (ι → ℝ) := {w | S / 4 ≤ Z w}
  have hE_meas : MeasurableSet E := (isClosed_le continuous_const hZ_cont).measurableSet
  have hlow : (3 : ℝ) / 4 * S ≤ ∫ w, Set.indicator E Z w ∂μ := by
    have hpt : ∀ w, Z w ≤ S / 4 + Set.indicator E Z w := by
      intro w
      by_cases hw : w ∈ E
      · rw [Set.indicator_of_mem hw]; linarith
      · rw [Set.indicator_of_notMem hw, add_zero]; exact le_of_not_ge hw
    have h1 := integral_mono hi_Z ((integrable_const (S / 4)).add (hi_Z.indicator hE_meas)) hpt
    dsimp only [Pi.add_apply] at h1
    rw [hEZ, integral_add (integrable_const _) (hi_Z.indicator hE_meas),
      integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
    linarith
  have hpt2 : ∀ w, Set.indicator E Z w ≤
      (1 / (8 * S)) * Z w ^ 2 + (2 * S) * Set.indicator E (fun _ ↦ (1 : ℝ)) w := by
    intro w
    by_cases hw : w ∈ E
    · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, mul_one]
      have hsq : 0 ≤ (Z w - 4 * S) ^ 2 := sq_nonneg _
      have hdiv : (1 / (8 * S)) * (Z w - 4 * S) ^ 2 ≥ 0 := by positivity
      have hSne : S ≠ 0 := ne_of_gt hS
      have hexp : (1 / (8 * S)) * (Z w - 4 * S) ^ 2 =
          (1 / (8 * S)) * Z w ^ 2 - Z w + 2 * S := by
        rw [one_div]; field_simp [hSne]; ring
      linarith
    · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw, mul_zero, add_zero]
      positivity
  have h2 := integral_mono (hi_Z.indicator hE_meas)
    ((hi_Z2.const_mul _).add
      ((integrable_const (1 : ℝ)).indicator hE_meas |>.const_mul (2 * S))) hpt2
  dsimp only [Pi.add_apply] at h2
  rw [integral_add (hi_Z2.const_mul _)
      ((integrable_const (1 : ℝ)).indicator hE_meas |>.const_mul _),
    integral_const_mul, integral_const_mul, integral_indicator_const _ hE_meas,
    smul_eq_mul, mul_one] at h2
  have h3 : (1 / (8 * S)) * ∫ w, Z w ^ 2 ∂μ ≤ (3 / 8) * S := by
    calc (1 / (8 * S)) * ∫ w, Z w ^ 2 ∂μ
        ≤ (1 / (8 * S)) * (3 * S ^ 2) := mul_le_mul_of_nonneg_left hEZ2 (by positivity)
      _ = (3 / 8) * S := by field_simp [ne_of_gt hS]
  have h4 : (3 : ℝ) / 8 * S ≤ (2 * S) * μ.real E := by linarith
  have h5 : (3 : ℝ) / 16 * (2 * S) ≤ (2 * S) * μ.real E := by linarith
  nlinarith

/-! ### 4. Higher-Order Kelley–Meka Derivative Ratio Bound (`lem:good_event`) -/

/-- Single-order derivative ratio bound: for `1 ≤ t ≤ d` and `η > 0`,
`Pr_y[‖∇^t p(y)‖ > (12 / η) ‖∇^{t-1} p(y)‖] ≤ 512 d² η`. -/
private theorem prob_grad_order_gt_le {n d : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : p.totalDegree ≤ d) {t : ℕ} (ht1 : 1 ≤ t) {η : ℝ} (hη : 0 < η) :
    (stdGaussPi n).real
      {y : Fin n → ℝ | (12 / η) * polyGradNorm (t - 1) p y < polyGradNorm t p y} ≤
      512 * (d : ℝ) ^ 2 * η := by
  let I := multiIndicesEq n (t - 1)
  let μW : Measure (I → ℝ) := Measure.pi fun _ : I ↦ gaussianReal 0 1
  -- Random linear combination `q_w(y) = ∑_{β ∈ I} w_β ∂^β p(y)` of degree `≤ d`.
  let qPoly : (I → ℝ) → MvPolynomial (Fin n) ℝ := fun w ↦
    ∑ β : I, MvPolynomial.C (w β) * mvPolyPDeriv β.1 p
  have hq_deg : ∀ w : I → ℝ, (qPoly w).totalDegree ≤ d := by
    intro w
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun β _ ↦ ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp only [MvPolynomial.totalDegree_C, zero_add]
    exact (totalDegree_mvPolyPDeriv_le β.1 p).trans (by omega)
  let E : Set ((I → ℝ) × (Fin n → ℝ)) :=
    {wy | (2 / η) * |MvPolynomial.eval wy.2 (qPoly wy.1)| < polyGradNorm 1 (qPoly wy.1) wy.2}
  have hE_meas : MeasurableSet E := by
    have hq_eval : Continuous (fun wy : (I → ℝ) × (Fin n → ℝ) ↦
        MvPolynomial.eval wy.2 (qPoly wy.1)) := by
      have : (fun wy : (I → ℝ) × (Fin n → ℝ) ↦ MvPolynomial.eval wy.2 (qPoly wy.1)) =
          fun wy ↦ ∑ β : I, wy.1 β * MvPolynomial.eval wy.2 (mvPolyPDeriv β.1 p) := by
        ext ⟨w, y⟩; simp [qPoly]
      rw [this]
      refine continuous_finset_sum' _ _ fun β _ ↦ ?_
      exact ((continuous_apply β).comp continuous_fst).mul
        ((MvPolynomial.continuous_eval _).comp continuous_snd)
    have hq_grad : Continuous (fun wy : (I → ℝ) × (Fin n → ℝ) ↦
        polyGradNorm 1 (qPoly wy.1) wy.2) := by
      have : (fun wy : (I → ℝ) × (Fin n → ℝ) ↦ polyGradNorm 1 (qPoly wy.1) wy.2) =
          fun wy ↦ Real.sqrt (∑ i : Fin n,
            (∑ β : I, wy.1 β *
              MvPolynomial.eval wy.2 (MvPolynomial.pderiv i (mvPolyPDeriv β.1 p))) ^ 2) := by
        ext ⟨w, y⟩
        rw [polyGradNorm_eq_sqrt, polyGradSq_one_eq_sum_pderiv_sq]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1; simp [qPoly, map_sum]
      rw [this]
      refine Real.continuous_sqrt.comp (continuous_finset_sum' _ _ fun i _ ↦
        (continuous_finset_sum' _ _ fun β _ ↦ ?_).pow 2)
      exact ((continuous_apply β).comp continuous_fst).mul
        ((MvPolynomial.continuous_eval _).comp continuous_snd)
    exact (isOpen_lt (continuous_const.mul hq_eval.abs) hq_grad).measurableSet
  -- Step 1: Upper bound `(μW.prod (stdGaussPi n)).real E ≤ 32 d² η` via `prob_grad_gt_mul_abs_le`!
  have hE_up : (μW.prod (stdGaussPi n)).real E ≤ 32 * (d : ℝ) ^ 2 * η := by
    have hIntE : (μW.prod (stdGaussPi n)).real E =
        ∫ w, (∫ y, Set.indicator E (fun _ ↦ (1 : ℝ)) (w, y) ∂stdGaussPi n) ∂μW := by
      have hint : Integrable (Set.indicator E (fun _ ↦ (1 : ℝ))) (μW.prod (stdGaussPi n)) :=
        (integrable_const (1 : ℝ)).indicator hE_meas
      rw [← integral_prod _ hint, integral_indicator_const _ hE_meas, smul_eq_mul, mul_one]
    rw [hIntE]
    have hslice : ∀ w : I → ℝ,
        (∫ y, Set.indicator E (fun _ ↦ (1 : ℝ)) (w, y) ∂stdGaussPi n) ≤ 32 * (d : ℝ) ^ 2 * η := by
      intro w
      have hm : MeasurableSet {y : Fin n → ℝ | (w, y) ∈ E} :=
        (measurable_const.prodMk measurable_id) hE_meas
      have heq : (fun y ↦ Set.indicator E (fun _ ↦ (1 : ℝ)) (w, y)) =
          Set.indicator {y : Fin n → ℝ | (w, y) ∈ E} (fun _ ↦ (1 : ℝ)) := by
        ext y; by_cases hy : (w, y) ∈ E <;> simp [hy]
      rw [heq, integral_indicator_const _ hm, smul_eq_mul, mul_one]
      exact prob_grad_gt_mul_abs_le (qPoly w) (hq_deg w) hη
    calc ∫ w, (∫ y, Set.indicator E (fun _ ↦ (1 : ℝ)) (w, y) ∂stdGaussPi n) ∂μW
        ≤ ∫ _w, (32 * (d : ℝ) ^ 2 * η) ∂μW := by
          refine integral_mono (((integrable_const (1 : ℝ)).indicator hE_meas).integral_prod_left)
            (integrable_const _) hslice
      _ = 32 * (d : ℝ) ^ 2 * η := by simp
  -- Step 2: Lower bound the `w`-slice at any `y ∈ B` by `1 / 16`!
  let B : Set (Fin n → ℝ) :=
    {y : Fin n → ℝ | (12 / η) * polyGradNorm (t - 1) p y < polyGradNorm t p y}
  have hB_meas : MeasurableSet B := by
    have hc : ∀ k, Continuous (fun y : Fin n → ℝ ↦ polyGradNorm k p y) := fun k ↦ by
      simp_rw [polyGradNorm_eq_sqrt, polyGradSq_eq_sum]
      exact Real.continuous_sqrt.comp (continuous_finset_sum' _ _ fun α _ ↦
        (MvPolynomial.continuous_eval _).pow 2)
    exact (isOpen_lt (continuous_const.mul (hc (t - 1))) (hc t)).measurableSet
  have hslice_y : ∀ y : Fin n → ℝ,
      Set.indicator B (fun _ ↦ (1 : ℝ) / 16) y ≤
        ∫ w, Set.indicator E (fun _ ↦ (1 : ℝ)) (w, y) ∂μW := by
    intro y
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy]
      have hy' : (12 / η) * polyGradNorm (t - 1) p y < polyGradNorm t p y := hy
      have hy_pos : 0 < polyGradNorm t p y := by
        have hnn : 0 ≤ (12 / η) * polyGradNorm (t - 1) p y :=
          mul_nonneg (by positivity) (polyGradNorm_nonneg _ _ _)
        linarith
      let u : I → ℝ := fun β ↦ MvPolynomial.eval y (mvPolyPDeriv β.1 p)
      let A : Fin n → I → ℝ := fun i β ↦
        MvPolynomial.eval y (MvPolynomial.pderiv i (mvPolyPDeriv β.1 p))
      have hu_norm : ∑ β : I, u β ^ 2 = polyGradSq (t - 1) p y := by
        rw [polyGradSq_eq_sum, ← Finset.sum_coe_sort I]
      have hAS : polyGradSq t p y ≤ ∑ i : Fin n, ∑ β : I, (A i β) ^ 2 := by
        have hex_coord : ∀ γ ∈ multiIndicesEq n t, ∃ i : Fin n, 1 ≤ γ i := by
          intro γ hγ
          have h1 : multiNorm γ = t := mem_multiIndicesEq.mp hγ
          by_contra hall; push Not at hall
          have h0 : ∀ i : Fin n, γ i = 0 := fun i ↦ by have := hall i; omega
          have : multiNorm γ = 0 := by simp [multiNorm_eq_sum, h0]
          omega
        let pickI : (γ : Fin n → ℕ) → γ ∈ multiIndicesEq n t → Fin n := fun γ hγ ↦
          (hex_coord γ hγ).choose
        let pickB : (γ : Fin n → ℕ) → γ ∈ multiIndicesEq n t → I := fun γ hγ ↦
          ⟨Function.update γ (pickI γ hγ) (γ (pickI γ hγ) - 1), by
            rw [mem_multiIndicesEq]
            have h1 : multiNorm γ = t := mem_multiIndicesEq.mp hγ
            have hi : 1 ≤ γ (pickI γ hγ) := (hex_coord γ hγ).choose_spec
            simp_rw [multiNorm_eq_sum] at h1 ⊢
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (pickI γ hγ)),
              Function.update_self]
            have hrest : ∑ j ∈ Finset.univ.erase (pickI γ hγ),
                Function.update γ (pickI γ hγ) (γ (pickI γ hγ) - 1) j =
                ∑ j ∈ Finset.univ.erase (pickI γ hγ), γ j := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            rw [hrest]
            rw [← Finset.add_sum_erase Finset.univ γ (Finset.mem_univ (pickI γ hγ))] at h1
            omega⟩
        have hinj : ∀ γ₁ (h₁ : γ₁ ∈ multiIndicesEq n t) γ₂ (h₂ : γ₂ ∈ multiIndicesEq n t),
            ((pickI γ₁ h₁, pickB γ₁ h₁) : Fin n × I) = (pickI γ₂ h₂, pickB γ₂ h₂) → γ₁ = γ₂ := by
          intro γ₁ h₁ γ₂ h₂ heq
          have hIeq : pickI γ₁ h₁ = pickI γ₂ h₂ := congrArg Prod.fst heq
          have hBeq : (pickB γ₁ h₁).1 = (pickB γ₂ h₂).1 := congrArg (fun x ↦ x.2.1) heq
          ext j
          by_cases hj : j = pickI γ₁ h₁
          · subst hj
            have h1 : 1 ≤ γ₁ (pickI γ₁ h₁) := (hex_coord γ₁ h₁).choose_spec
            have h2 : 1 ≤ γ₂ (pickI γ₁ h₁) := by rw [hIeq]; exact (hex_coord γ₂ h₂).choose_spec
            have hval := congr_fun hBeq (pickI γ₁ h₁)
            dsimp only [pickB] at hval
            rw [Function.update_self, hIeq, Function.update_self, ← hIeq] at hval
            omega
          · have hval := congr_fun hBeq j
            dsimp only [pickB] at hval
            rw [Function.update_of_ne hj, Function.update_of_ne (hIeq ▸ hj)] at hval
            exact hval
        rw [← Fintype.sum_prod_type', polyGradSq_eq_sum, ← Finset.sum_attach (multiIndicesEq n t)]
        let emb : {γ // γ ∈ multiIndicesEq n t} ↪ Fin n × I :=
          ⟨fun γ ↦ (pickI γ.1 γ.2, pickB γ.1 γ.2),
            fun γ₁ γ₂ h ↦ Subtype.ext (hinj γ₁.1 γ₁.2 γ₂.1 γ₂.2 h)⟩
        calc ∑ γ ∈ (multiIndicesEq n t).attach, (MvPolynomial.eval y (mvPolyPDeriv γ.1 p)) ^ 2
            = ∑ x ∈ (multiIndicesEq n t).attach.map emb, (A x.1 x.2) ^ 2 := by
              rw [Finset.sum_map]
              refine Finset.sum_congr rfl fun γ _ ↦ ?_
              change (MvPolynomial.eval y (mvPolyPDeriv γ.1 p)) ^ 2 =
                (A (pickI γ.1 γ.2) (pickB γ.1 γ.2)) ^ 2
              dsimp only [A]
              have hpd : MvPolynomial.pderiv (pickI γ.1 γ.2) (mvPolyPDeriv (pickB γ.1 γ.2).1 p) =
                  mvPolyPDeriv γ.1 p := by
                let ei : Fin n → ℕ := Function.update 0 (pickI γ.1 γ.2) 1
                have hei : ∀ q : MvPolynomial (Fin n) ℝ,
                    mvPolyPDeriv ei q = MvPolynomial.pderiv (pickI γ.1 γ.2) q := fun q ↦ by
                  dsimp only [ei]
                  rw [show (1 : ℕ) = (0 : Fin n → ℕ) (pickI γ.1 γ.2) + 1 by simp,
                    ← mvPolyPDeriv_pderiv, mvPolyPDeriv_zero]
                rw [← hei, ← mvPolyPDeriv_add_index, add_comm, mvPolyPDeriv_add_index,
                  hei, mvPolyPDeriv_pderiv]
                congr 1; ext j; dsimp only [pickB]
                by_cases hj : j = pickI γ.1 γ.2
                · subst hj
                  have hi : 1 ≤ γ.1 (pickI γ.1 γ.2) := (hex_coord γ.1 γ.2).choose_spec
                  simp only [Function.update_self]; omega
                · simp [Function.update_of_ne hj]
              rw [hpd]
          _ ≤ ∑ x : Fin n × I, (A x.1 x.2) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
      have hS_pos : 0 < ∑ i : Fin n, ∑ β : I, (A i β) ^ 2 :=
        lt_of_lt_of_le (by rw [← polyGradNorm_sq]; positivity) hAS
      let E₁ : Set (I → ℝ) := {w | |u ⬝ᵥ w| ≤ 3 * polyGradNorm (t - 1) p y}
      let E₂ : Set (I → ℝ) :=
        {w | (∑ i : Fin n, ∑ β : I, (A i β) ^ 2) / 4 ≤ ∑ i : Fin n, (A i ⬝ᵥ w) ^ 2}
      have hE₁_meas : MeasurableSet E₁ := by
        have : Continuous (fun w : I → ℝ ↦ |u ⬝ᵥ w|) := by unfold dotProduct; fun_prop
        exact (isClosed_le this continuous_const).measurableSet
      have hE₂_meas : MeasurableSet E₂ := by
        have : Continuous (fun w : I → ℝ ↦ ∑ i : Fin n, (A i ⬝ᵥ w) ^ 2) :=
          continuous_finset_sum' _ _ fun i _ ↦
            (by unfold dotProduct; fun_prop : Continuous fun w ↦ A i ⬝ᵥ w).pow 2
        exact (isClosed_le continuous_const this).measurableSet
      have hE₁_prob : (8 : ℝ) / 9 ≤ μW.real E₁ := by
        by_cases h0 : polyGradNorm (t - 1) p y = 0
        · have hu0 : ∀ β : I, u β = 0 := fun β ↦ by
            have hsq0 : polyGradSq (t - 1) p y = 0 := by
              have := polyGradNorm_sq (t - 1) p y; rw [h0] at this; linarith
            rw [← hu_norm] at hsq0
            exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
              (fun _ _ ↦ sq_nonneg _)).mp hsq0 β (Finset.mem_univ β))
          have huniv : E₁ = Set.univ := by
            ext w; simp [E₁, dotProduct, hu0, h0]
          rw [huniv, probReal_univ]; norm_num
        · have hpos : 0 < polyGradNorm (t - 1) p y :=
            lt_of_le_of_ne (polyGradNorm_nonneg _ _ _) (Ne.symm h0)
          have hcompl : E₁ᶜ = {w : I → ℝ | 3 * polyGradNorm (t - 1) p y < |u ⬝ᵥ w|} := by
            ext w; simp [E₁]
          have hsub_ge : E₁ᶜ ⊆ {w : I → ℝ | 3 * polyGradNorm (t - 1) p y ≤ |u ⬝ᵥ w|} :=
            fun _ hw ↦ le_of_lt (by simpa [hcompl] using hw)
          have hcheb : μW {w : I → ℝ | 3 * polyGradNorm (t - 1) p y ≤ |u ⬝ᵥ w|} ≤
              ENNReal.ofReal (1 / 9) := by
            have hdot_meas : Measurable (fun w : I → ℝ ↦ u ⬝ᵥ w) := by unfold dotProduct; fun_prop
            have hs_meas : MeasurableSet {x : ℝ | 3 * polyGradNorm (t - 1) p y ≤ |x|} :=
              (isClosed_le continuous_const continuous_abs).measurableSet
            change μW ((u ⬝ᵥ ·) ⁻¹' {x : ℝ | 3 * polyGradNorm (t - 1) p y ≤ |x|}) ≤ _
            rw [← Measure.map_apply hdot_meas hs_meas]
            dsimp only [μW]; rw [pi_gaussianReal_map_dotProduct u]
            have hvar : ((‖WithLp.toLp 2 u‖₊ ^ 2 : ℝ≥0) : ℝ) = polyGradSq (t - 1) p y := by
              rw [NNReal.coe_pow, coe_nnNorm, EuclideanSpace.norm_eq,
                Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
              simpa only [Real.norm_eq_abs, sq_abs] using hu_norm
            have hbd := gaussianReal_meas_ge_le 0 (‖WithLp.toLp 2 u‖₊ ^ 2)
              (by positivity : 0 < 3 * polyGradNorm (t - 1) p y)
            simp only [sub_zero] at hbd
            refine hbd.trans (ENNReal.ofReal_le_ofReal ?_)
            rw [hvar, ← polyGradNorm_sq]
            have hne : polyGradNorm (t - 1) p y ≠ 0 := ne_of_gt hpos
            field_simp [hne]; norm_num
          have hle_compl : μW.real E₁ᶜ ≤ 1 / 9 :=
            (measureReal_mono hsub_ge).trans (ENNReal.toReal_le_of_le_ofReal (by norm_num) hcheb)
          have := probReal_compl_eq_one_sub (μ := μW) hE₁_meas
          linarith
      have hE₂_prob : (3 : ℝ) / 16 ≤ μW.real E₂ := prob_gaussian_quadForm_ge_quarter A hS_pos
      have hinter_prob : (1 : ℝ) / 16 ≤ μW.real (E₁ ∩ E₂) := by
        have := measureReal_union_add_inter (μ := μW) (s := E₁) hE₂_meas
        have : μW.real (E₁ ∪ E₂) ≤ 1 :=
          (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
        linarith
      have hsub_E : E₁ ∩ E₂ ⊆ {w : I → ℝ | (w, y) ∈ E} := by
        intro w ⟨hw1, hw2⟩
        simp only [Set.mem_ofPred_eq, E]
        have hq_val : MvPolynomial.eval y (qPoly w) = u ⬝ᵥ w := by
          simp [qPoly, dotProduct, u, mul_comm]
        have hq_grad_sq : polyGradSq 1 (qPoly w) y = ∑ i : Fin n, (A i ⬝ᵥ w) ^ 2 := by
          rw [polyGradSq_one_eq_sum_pderiv_sq]
          refine Finset.sum_congr rfl fun i _ ↦ congrArg (· ^ 2) ?_
          simp [qPoly, dotProduct, A, map_sum, mul_comm]
        rw [hq_val, polyGradNorm_eq_sqrt, hq_grad_sq]
        have hgrad_ge : (1 : ℝ) / 2 * polyGradNorm t p y ≤
            Real.sqrt (∑ i : Fin n, (A i ⬝ᵥ w) ^ 2) := by
          rw [Real.le_sqrt (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          have h1 := (div_le_div_of_nonneg_right hAS (by norm_num)).trans hw2
          rw [← polyGradNorm_sq] at h1; linarith
        have hsmall : (2 / η) * |u ⬝ᵥ w| ≤ (6 / η) * polyGradNorm (t - 1) p y := by
          have : |u ⬝ᵥ w| ≤ 3 * polyGradNorm (t - 1) p y := hw1
          have h6 : (2 / η) * (3 * polyGradNorm (t - 1) p y) =
              (6 / η) * polyGradNorm (t - 1) p y := by ring
          nlinarith [show (0 : ℝ) < 2 / η by positivity]
        have hy' : (12 / η) * polyGradNorm (t - 1) p y < polyGradNorm t p y := hy
        have h12 : (1 / 2 : ℝ) * ((12 / η) * polyGradNorm (t - 1) p y) =
            (6 / η) * polyGradNorm (t - 1) p y := by ring
        linarith
      have hEy_meas : MeasurableSet {w : I → ℝ | (w, y) ∈ E} :=
        (measurable_id.prodMk measurable_const) hE_meas
      have hInt : ∫ w, Set.indicator E (fun _ ↦ (1 : ℝ)) (w, y) ∂μW =
          μW.real {w : I → ℝ | (w, y) ∈ E} := by
        have hfn : (fun w ↦ Set.indicator E (fun _ ↦ (1 : ℝ)) (w, y)) =
            Set.indicator {w : I → ℝ | (w, y) ∈ E} (fun _ ↦ (1 : ℝ)) := by
          ext w; by_cases hw : (w, y) ∈ E <;> simp [hw]
        rw [hfn, integral_indicator_const _ hEy_meas, smul_eq_mul, mul_one]
      rw [hInt]
      exact hinter_prob.trans (measureReal_mono hsub_E)
    · rw [Set.indicator_of_notMem hy]
      exact integral_nonneg fun w ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hIntE_swap : (μW.prod (stdGaussPi n)).real E =
      ∫ y, (∫ w, Set.indicator E (fun _ ↦ (1 : ℝ)) (w, y) ∂μW) ∂stdGaussPi n := by
    rw [← integral_prod_symm _ ((integrable_const (1 : ℝ)).indicator hE_meas),
      integral_indicator_const _ hE_meas, smul_eq_mul, mul_one]
  have hlowB : (1 : ℝ) / 16 * (stdGaussPi n).real B ≤ (μW.prod (stdGaussPi n)).real E := by
    rw [hIntE_swap]
    have h1 := integral_mono
      ((integrable_const ((1 : ℝ) / 16) (μ := stdGaussPi n)).indicator hB_meas)
      (((integrable_const (1 : ℝ)
        (μ := μW.prod (stdGaussPi n))).indicator hE_meas).integral_prod_right)
      hslice_y
    rwa [integral_indicator_const _ hB_meas, smul_eq_mul, mul_comm] at h1
  linarith

/-- **Lemma 2.9** (`lem:good_event`, Lemma 6 of [KM22], `preliminary.tex:129-136`):
for any multivariate polynomial `p : ℝ^n → ℝ` of degree `≤ d` and any `ε > 0`,
`Pr_{y ~ 𝒩(0,1)^n}[∃ t ∈ {1, ..., d}, ‖∇^t p(y)‖ > (6144 / ε) ‖∇^{t-1} p(y)‖] ≤ ε d³`. -/
theorem lem_good_event {n d : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ d)
    {ε : ℝ} (hε : 0 < ε) :
    (stdGaussPi n).real {y : Fin n → ℝ | ∃ t ∈ Finset.Icc 1 d,
        (6144 / ε) * polyGradNorm (t - 1) p y < polyGradNorm t p y} ≤ ε * (d : ℝ) ^ 3 := by
  let S : ℕ → Set (Fin n → ℝ) := fun t ↦
    {y : Fin n → ℝ | (6144 / ε) * polyGradNorm (t - 1) p y < polyGradNorm t p y}
  have hunion : {y : Fin n → ℝ | ∃ t ∈ Finset.Icc 1 d,
      (6144 / ε) * polyGradNorm (t - 1) p y < polyGradNorm t p y} = ⋃ t ∈ Finset.Icc 1 d, S t := by
    ext y; simp [S]
  rw [hunion]
  calc (stdGaussPi n).real (⋃ t ∈ Finset.Icc 1 d, S t)
      ≤ ∑ t ∈ Finset.Icc 1 d, (stdGaussPi n).real (S t) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _t ∈ Finset.Icc 1 d, ε * (d : ℝ) ^ 2 := Finset.sum_le_sum fun t ht ↦ by
        have hbd := prob_grad_order_gt_le p hp (Finset.mem_Icc.mp ht).1
          (by positivity : 0 < ε / 512)
        rw [show 12 / (ε / 512) = 6144 / ε by ring] at hbd; exact hbd.trans_eq (by ring)
    _ = ε * (d : ℝ) ^ 3 := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring

end Papers.arxiv_2504_10904
