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

public import Papers.arxiv_2510_07250.NonlinearYoung

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Tail Integrals and Pointwise Jordan-Mass Bounds (`arXiv:2510.07250`)

Gaussian tail bounds and pointwise Jordan-mass estimates (`jordanMass_nonlinearTarget_int_and_one`,
`jordanMass_nonlinearTarget_case1`, `jordanMass_nonlinearTarget_case2`) for Section 2.3 of Lou,
Bresler, and Pananjady (`arXiv:2510.07250`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Polynomial ProbabilityTheory Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2510_07250

private lemma ntd_eq (f : ℝ → ℝ) (τ y θ : ℝ) :
    nonlinearTargetDensity f τ y θ =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((y - f (θ / τ)) ^ 2 / 2)) := by
  change ProbabilityTheory.gaussianPDFReal (f (θ / τ)) 1 y = _
  rw [ProbabilityTheory.gaussianPDFReal_def]
  simp [neg_div]

private lemma tsk_eq (N : ℕ) (σ : ℝ) (v : ℝ → ℝ → ℝ) (y x : ℝ) :
    truncSignedKernel N σ v y x = ∑ k ∈ Finset.range (N + 1),
      ((-1 : ℝ) ^ k * σ ^ (2 * k) / (((2 * k)‼ : ℕ) : ℝ)) *
        iteratedDeriv (2 * k) (fun t ↦ v y t) x := rfl

private lemma jPos_eq (S : ℝ → ℝ → ℝ) (x : ℝ) :
    jordanPosMass S x = ∫ y : ℝ, max (S y x) 0 := rfl

private lemma jNeg_eq (S : ℝ → ℝ → ℝ) (x : ℝ) :
    jordanNegMass S x = ∫ y : ℝ, max (-S y x) 0 := rfl

/-- Quadratic-exponent domination for `gaussianSourceDensity 1 θ x`:
$u(x; \theta) \le \frac{e^{\theta^2/2}}{\sqrt{2\pi}} e^{-x^2/4}$. -/
theorem gaussianSourceDensity_one_le_exp (θ x : ℝ) :
    gaussianSourceDensity 1 θ x ≤
      Real.exp (θ ^ 2 / 2) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 4))) := by
  rw [gaussianSourceDensity_eq one_pos, mul_one, one_pow, mul_one]
  have hsq : x ^ 2 / 4 - θ ^ 2 / 2 ≤ (x - θ) ^ 2 / 2 := by
    linarith [sq_nonneg (x - 2 * θ)]
  calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((x - θ) ^ 2 / 2))
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (θ ^ 2 / 2 - x ^ 2 / 4) := by
        gcongr; linarith
    _ = Real.exp (θ ^ 2 / 2) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 4))) := by
        rw [sub_eq_add_neg, Real.exp_add]; ring

private lemma compl_Icc_eq_Ioi_union_Iio (τ : ℝ) :
    (Set.Icc (-τ) τ)ᶜ = Set.Ioi τ ∪ Set.Iio (-τ) := by
  ext x
  simp only [Set.mem_compl_iff, Set.mem_Icc, not_and, not_le, Set.mem_union, Set.mem_Ioi,
    Set.mem_Iio]
  constructor
  · intro h
    rcases lt_or_ge x (-τ) with hlt | hge
    · exact Or.inr hlt
    · exact Or.inl (h hge)
  · intro h hge
    rcases h with hgt | hlt
    · exact hgt
    · linarith

/-- Tail Gaussian source integral bound over `{x : ℝ | τ < |x|}`:
$\int_{|x| > \tau} u(x; \theta)\,dx \le \sqrt{2}\, e^{\theta^2/2 - \tau^2/4}$. -/
theorem setIntegral_compl_Icc_gaussianSourceDensity_one_le {τ : ℝ} (hτ : 0 ≤ τ) (θ : ℝ) :
    ∫ x in (Set.Icc (-τ) τ)ᶜ, gaussianSourceDensity 1 θ x ≤
      Real.sqrt 2 * Real.exp (θ ^ 2 / 2 - τ ^ 2 / 4) := by
  have hint_u : Integrable (gaussianSourceDensity 1 θ) volume :=
    integrable_gaussianPDFReal θ (Real.toNNReal (1 ^ 2))
  have hint_g : Integrable (fun x : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  let C : ℝ := Real.exp (θ ^ 2 / 2) * (Real.sqrt (2 * Real.pi))⁻¹
  have hC0 : 0 ≤ C := by positivity
  have hpt : ∀ x : ℝ, gaussianSourceDensity 1 θ x ≤ C * Real.exp (-(1 / 4 : ℝ) * x ^ 2) :=
    fun x ↦ (gaussianSourceDensity_one_le_exp θ x).trans_eq (by dsimp only [C]; ring_nf)
  have hdisj : Disjoint (Set.Ioi τ) (Set.Iio (-τ)) :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ by
      rw [Set.mem_Ioi] at h1; rw [Set.mem_Iio] at h2; linarith
  have htail := integral_tail_exp_neg_mul_sq (b := (1 / 4 : ℝ)) (a := τ) (by norm_num) hτ
  have hI1 : ∫ x in Set.Ioi τ, gaussianSourceDensity 1 θ x ≤
      C * ∫ x in Set.Ioi τ, Real.exp (-(1 / 4 : ℝ) * x ^ 2) :=
    (setIntegral_mono_on hint_u.integrableOn (hint_g.const_mul C).integrableOn
      measurableSet_Ioi fun x _ ↦ hpt x).trans_eq (integral_const_mul C _)
  have hI2 : ∫ x in Set.Iio (-τ), gaussianSourceDensity 1 θ x ≤
      C * ∫ x in Set.Iio (-τ), Real.exp (-(1 / 4 : ℝ) * x ^ 2) :=
    (setIntegral_mono_on hint_u.integrableOn (hint_g.const_mul C).integrableOn
      measurableSet_Iio fun x _ ↦ hpt x).trans_eq (integral_const_mul C _)
  have hconst : C * Real.sqrt (Real.pi / (1 / 4 : ℝ)) =
      Real.sqrt 2 * Real.exp (θ ^ 2 / 2) := by
    have h4 : Real.sqrt (Real.pi / (1 / 4 : ℝ)) = 2 * Real.sqrt Real.pi := by
      rw [show Real.pi / (1 / 4 : ℝ) = 2 ^ 2 * Real.pi by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
    have h2pi : (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.sqrt Real.pi) = Real.sqrt 2 := by
      have hne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      rw [Real.sqrt_mul zero_le_two, mul_inv]
      calc (Real.sqrt 2)⁻¹ * (Real.sqrt Real.pi)⁻¹ * (2 * Real.sqrt Real.pi)
          = ((Real.sqrt Real.pi)⁻¹ * Real.sqrt Real.pi) *
              ((Real.sqrt 2)⁻¹ * (Real.sqrt 2 * Real.sqrt 2)) := by
            rw [Real.mul_self_sqrt zero_le_two]; ring
        _ = Real.sqrt 2 := by
            rw [inv_mul_cancel₀ hne, one_mul, ← mul_assoc, inv_mul_cancel₀ hne2, one_mul]
    calc C * Real.sqrt (Real.pi / (1 / 4 : ℝ))
        = Real.exp (θ ^ 2 / 2) * ((Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.sqrt Real.pi)) := by
          dsimp only [C]; rw [h4]; ring
      _ = Real.sqrt 2 * Real.exp (θ ^ 2 / 2) := by rw [h2pi]; ring
  rw [compl_Icc_eq_Ioi_union_Iio τ,
    setIntegral_union hdisj measurableSet_Iio hint_u.integrableOn hint_u.integrableOn]
  calc (∫ x in Set.Ioi τ, gaussianSourceDensity 1 θ x) +
        (∫ x in Set.Iio (-τ), gaussianSourceDensity 1 θ x)
      ≤ C * ((∫ x in Set.Ioi τ, Real.exp (-(1 / 4 : ℝ) * x ^ 2)) +
          (∫ x in Set.Iio (-τ), Real.exp (-(1 / 4 : ℝ) * x ^ 2))) := by linarith
    _ ≤ C * (Real.sqrt (Real.pi / (1 / 4 : ℝ)) * Real.exp (-(1 / 4 : ℝ) * τ ^ 2)) := by gcongr
    _ = (C * Real.sqrt (Real.pi / (1 / 4 : ℝ))) * Real.exp (-(1 / 4 : ℝ) * τ ^ 2) := by ring
    _ = Real.sqrt 2 * (Real.exp (θ ^ 2 / 2) * Real.exp (-(τ ^ 2 / 4))) := by
          rw [hconst]; ring_nf
    _ = Real.sqrt 2 * Real.exp (θ ^ 2 / 2 - τ ^ 2 / 4) := by
          rw [← Real.exp_add, sub_eq_add_neg]

/-- Tail integral bound for `exp (x^2 / 8) * u(x; θ)` over `{x : ℝ | τ < |x|}`:
$\int_{|x| > \tau} e^{x^2/8} u(x; \theta)\,dx \le 2\, e^{\theta^2/2 - \tau^2/8}$. -/
theorem setIntegral_compl_Icc_exp_mul_gaussianSourceDensity_one_le
    {τ : ℝ} (hτ : 0 ≤ τ) (θ : ℝ) :
    ∫ x in (Set.Icc (-τ) τ)ᶜ, Real.exp (x ^ 2 / 8) * gaussianSourceDensity 1 θ x ≤
      2 * Real.exp (θ ^ 2 / 2 - τ ^ 2 / 8) := by
  have hint_g : Integrable (fun x : ℝ ↦ Real.exp (-(1 / 8 : ℝ) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  let C : ℝ := Real.exp (θ ^ 2 / 2) * (Real.sqrt (2 * Real.pi))⁻¹
  have hC0 : 0 ≤ C := by positivity
  have hpt : ∀ x : ℝ, Real.exp (x ^ 2 / 8) * gaussianSourceDensity 1 θ x ≤
      C * Real.exp (-(1 / 8 : ℝ) * x ^ 2) := fun x ↦ by
    calc Real.exp (x ^ 2 / 8) * gaussianSourceDensity 1 θ x
        ≤ Real.exp (x ^ 2 / 8) *
            (Real.exp (θ ^ 2 / 2) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 4)))) :=
          mul_le_mul_of_nonneg_left (gaussianSourceDensity_one_le_exp θ x) (Real.exp_pos _).le
      _ = C * (Real.exp (x ^ 2 / 8) * Real.exp (-(x ^ 2 / 4))) := by dsimp only [C]; ring
      _ = C * Real.exp (-(1 / 8 : ℝ) * x ^ 2) := by
          rw [← Real.exp_add]; congr 2; ring
  have hint_f : Integrable (fun x : ℝ ↦ Real.exp (x ^ 2 / 8) *
      gaussianSourceDensity 1 θ x) volume := by
    refine (hint_g.const_mul C).mono' ((Real.continuous_exp.comp
      ((continuous_id.pow 2).div_const 8)).measurable.mul
        (measurable_gaussianPDFReal _ _)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (gaussianSourceDensity_nonneg 1 θ x))]
    exact hpt x
  have hdisj : Disjoint (Set.Ioi τ) (Set.Iio (-τ)) :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ by
      rw [Set.mem_Ioi] at h1; rw [Set.mem_Iio] at h2; linarith
  have htail := integral_tail_exp_neg_mul_sq (b := (1 / 8 : ℝ)) (a := τ) (by norm_num) hτ
  have hI1 : ∫ x in Set.Ioi τ, Real.exp (x ^ 2 / 8) * gaussianSourceDensity 1 θ x ≤
      C * ∫ x in Set.Ioi τ, Real.exp (-(1 / 8 : ℝ) * x ^ 2) :=
    (setIntegral_mono_on hint_f.integrableOn (hint_g.const_mul C).integrableOn
      measurableSet_Ioi fun x _ ↦ hpt x).trans_eq (integral_const_mul C _)
  have hI2 : ∫ x in Set.Iio (-τ), Real.exp (x ^ 2 / 8) * gaussianSourceDensity 1 θ x ≤
      C * ∫ x in Set.Iio (-τ), Real.exp (-(1 / 8 : ℝ) * x ^ 2) :=
    (setIntegral_mono_on hint_f.integrableOn (hint_g.const_mul C).integrableOn
      measurableSet_Iio fun x _ ↦ hpt x).trans_eq (integral_const_mul C _)
  have hconst : C * Real.sqrt (Real.pi / (1 / 8 : ℝ)) = 2 * Real.exp (θ ^ 2 / 2) := by
    have h8 : Real.sqrt (Real.pi / (1 / 8 : ℝ)) = 2 * Real.sqrt (2 * Real.pi) := by
      rw [show Real.pi / (1 / 8 : ℝ) = 2 ^ 2 * (2 * Real.pi) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
    calc C * Real.sqrt (Real.pi / (1 / 8 : ℝ))
        = 2 * Real.exp (θ ^ 2 / 2) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 * Real.pi)) := by
          dsimp only [C]; rw [h8]; ring
      _ = 2 * Real.exp (θ ^ 2 / 2) := by
          rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', mul_one]
  rw [compl_Icc_eq_Ioi_union_Iio τ,
    setIntegral_union hdisj measurableSet_Iio hint_f.integrableOn hint_f.integrableOn]
  calc (∫ x in Set.Ioi τ, Real.exp (x ^ 2 / 8) * gaussianSourceDensity 1 θ x) +
        (∫ x in Set.Iio (-τ), Real.exp (x ^ 2 / 8) * gaussianSourceDensity 1 θ x)
      ≤ C * ((∫ x in Set.Ioi τ, Real.exp (-(1 / 8 : ℝ) * x ^ 2)) +
          (∫ x in Set.Iio (-τ), Real.exp (-(1 / 8 : ℝ) * x ^ 2))) := by linarith
    _ ≤ C * (Real.sqrt (Real.pi / (1 / 8 : ℝ)) * Real.exp (-(1 / 8 : ℝ) * τ ^ 2)) := by gcongr
    _ = (C * Real.sqrt (Real.pi / (1 / 8 : ℝ))) * Real.exp (-(1 / 8 : ℝ) * τ ^ 2) := by ring
    _ = 2 * (Real.exp (θ ^ 2 / 2) * Real.exp (-(τ ^ 2 / 8))) := by rw [hconst]; ring_nf
    _ = 2 * Real.exp (θ ^ 2 / 2 - τ ^ 2 / 8) := by rw [← Real.exp_add, sub_eq_add_neg]

/-- Geometric series bound `∑ k ∈ Icc 1 N, (1 / 2 : ℝ) ^ k ≤ 1`. -/
theorem geom_Icc_half_le_one (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ k ≤ 1 := by
  have hm := mul_geom_sum (1 / 2 : ℝ) (N + 1)
  have hsub : ∑ k ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ k ≤
      ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ k - 1 := by
    have h0 : (0 : ℕ) ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.succ_pos N)
    conv_rhs => rhs; rw [← pow_zero (1 / 2 : ℝ)]
    rw [← Finset.sum_erase_eq_sub h0]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk ↦ Finset.mem_erase.mpr ⟨by rw [Finset.mem_Icc] at hk; omega,
        Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega)⟩)
      (fun _ _ _ ↦ by positivity)
  have hnn : 0 ≤ (1 / 2 : ℝ) ^ (N + 1) := by positivity
  linarith

private lemma truncSignedKernel_one_decomp (f : ℝ → ℝ) (τ : ℝ) (N : ℕ) (y x : ℝ) :
    truncSignedKernel N 1 (nonlinearTargetDensity f τ) y x =
      nonlinearTargetDensity f τ y x + ∑ k ∈ Finset.Icc 1 N,
        ((-1 : ℝ) ^ k / (((2 * k)‼ : ℕ) : ℝ)) *
          iteratedDeriv (2 * k) (fun t ↦ nonlinearTargetDensity f τ y t) x := by
  have h0d : ((0‼ : ℕ) : ℝ) = 1 := by exact_mod_cast (rfl : 0‼ = 1)
  rw [tsk_eq, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.mul_zero, iteratedDeriv_zero, h0d, div_one]
  rw [add_comm]
  congr 1
  exact Finset.sum_bij (fun k _ ↦ k + 1)
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos k, by rw [Finset.mem_range] at hk; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
      by rw [Finset.mem_Icc] at hk; omega⟩)
    (fun _ _ ↦ by ring)

/-- Pointwise integrability, unit total mass, and `1 ≤ jordanPosMass S x` for
`truncSignedKernel N 1 (nonlinearTargetDensity f τ)`. -/
theorem jordanMass_nonlinearTarget_int_and_one {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    {τ : ℝ} (hτ_pos : 0 < τ) (N : ℕ) (x : ℝ) :
    let S := truncSignedKernel N 1 (nonlinearTargetDensity f τ)
    Integrable (fun y : ℝ ↦ S y x) volume ∧
    (∫ y : ℝ, S y x) = 1 ∧
    1 ≤ jordanPosMass S x ∧
    |jordanPosMass S x - 1| + jordanNegMass S x = 2 * (jordanPosMass S x - 1) := by
  intro S
  let v := nonlinearTargetDensity f τ
  have hv_int : Integrable (fun y : ℝ ↦ v y x) volume := integrable_gaussianPDFReal (f (x / τ)) 1
  have hv_one : (∫ y : ℝ, v y x) = 1 := integral_gaussianPDFReal_eq_one (f (x / τ)) one_ne_zero
  have hS_int : Integrable (fun y : ℝ ↦ S y x) volume := by
    rw [show (fun y ↦ S y x) = fun y ↦ v y x + ∑ k ∈ Finset.Icc 1 N,
        ((-1 : ℝ) ^ k / (((2 * k)‼ : ℕ) : ℝ)) * iteratedDeriv (2 * k) (fun t ↦ v y t) x from
      funext fun y ↦ truncSignedKernel_one_decomp f τ N y x]
    exact hv_int.add (integrable_finsetSum _ fun k _ ↦
      (integrable_iteratedDeriv_nonlinearTargetDensity hf hτ_pos (2 * k) x).const_mul _)
  have hS_one : (∫ y : ℝ, S y x) = 1 := by
    rw [show (fun y ↦ S y x) = fun y ↦ v y x + ∑ k ∈ Finset.Icc 1 N,
        ((-1 : ℝ) ^ k / (((2 * k)‼ : ℕ) : ℝ)) * iteratedDeriv (2 * k) (fun t ↦ v y t) x from
      funext fun y ↦ truncSignedKernel_one_decomp f τ N y x,
      integral_add hv_int (integrable_finsetSum _ fun k _ ↦
        (integrable_iteratedDeriv_nonlinearTargetDensity hf hτ_pos (2 * k) x).const_mul _),
      hv_one, integral_finsetSum _ fun k _ ↦
        (integrable_iteratedDeriv_nonlinearTargetDensity hf hτ_pos (2 * k) x).const_mul _]
    have hz : ∑ k ∈ Finset.Icc 1 N, ∫ y : ℝ,
        ((-1 : ℝ) ^ k / (((2 * k)‼ : ℕ) : ℝ)) * iteratedDeriv (2 * k) (fun t ↦ v y t) x = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [integral_const_mul, positivity_nonlinear_c hf hτ_pos (by omega : 1 ≤ 2 * k) x, mul_zero]
    rw [hz, add_zero]
  have hip : Integrable (fun y : ℝ ↦ max (S y x) 0) volume := hS_int.sup (integrable_zero _ _ _)
  have hin : Integrable (fun y : ℝ ↦ max (-S y x) 0) volume :=
    hS_int.neg.sup (integrable_zero _ _ _)
  have hdiff : jordanPosMass S x - jordanNegMass S x = 1 := by
    rw [jPos_eq, jNeg_eq, ← integral_sub hip hin, ← hS_one]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by
      rcases le_total (S y x) 0 with hy | hy <;> simp [hy])
  have hq0 : 0 ≤ jordanNegMass S x := jNeg_eq S x ▸ integral_nonneg fun _ ↦ le_max_right _ 0
  have hp1 : 1 ≤ jordanPosMass S x := by linarith
  refine ⟨hS_int, hS_one, hp1, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hp1)]
  linarith

/-- Pointwise Jordan-mass bound (`Case 1`: `|x| ≤ τ`) on a positivity ball of radius `√r`. -/
theorem jordanMass_nonlinearTarget_case1 {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    {cTildeLink τ r : ℝ} (hcT : 0 < cTildeLink) (hτ_pos : 0 < τ) (hr : 1 ≤ r) (N : ℕ)
    (hpos_ball : ∀ {x y : ℝ}, |x| ≤ τ → |y - f (x / τ)| ≤ Real.sqrt r →
      0 ≤ truncSignedKernel N 1 (nonlinearTargetDensity f τ) y x)
    (hL_bd : 16 * Real.exp 2 * (cTildeLink ⊔ 1) ^ 2 *
      (linkL f cTildeLink (2 * N) ⊔ 1) ^ 2 * (N : ℝ) ≤ τ ^ 2)
    {x : ℝ} (hx : |x| ≤ τ) :
    let S := truncSignedKernel N 1 (nonlinearTargetDensity f τ)
    jordanPosMass S x ≤ 1 + 12 * Real.exp (-r / 8) ∧
    |jordanPosMass S x - 1| + jordanNegMass S x ≤ 24 * Real.exp (-r / 8) := by
  intro S
  let v := nonlinearTargetDensity f τ
  let L₀ : ℝ := linkL f cTildeLink (2 * N) ⊔ 1
  obtain ⟨hS_int, _, _, hge⟩ := jordanMass_nonlinearTarget_int_and_one hf hτ_pos N x
  have hv_int : Integrable (fun y : ℝ ↦ v y x) volume := integrable_gaussianPDFReal (f (x / τ)) 1
  have hv_one : (∫ y : ℝ, v y x) = 1 := integral_gaussianPDFReal_eq_one (f (x / τ)) one_ne_zero
  have hv_nn : ∀ y : ℝ, 0 ≤ v y x := fun y ↦ gaussianPDFReal_nonneg (f (x / τ)) 1 y
  have hcT_le : cTildeLink ^ 2 ≤ (cTildeLink ⊔ 1) ^ 2 :=
    pow_le_pow_left₀ hcT.le (le_max_left _ _) 2
  have hexp2_eq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
  let μ₀ : ℝ := f (x / τ)
  let A : Set ℝ := Set.Icc (μ₀ - Real.sqrt r) (μ₀ + Real.sqrt r)
  let B : Set ℝ := Set.Ioi (μ₀ + Real.sqrt r)
  let C : Set ℝ := Set.Iio (μ₀ - Real.sqrt r)
  have hdisj_BC : Disjoint B C := Set.disjoint_left.mpr fun y hB hC ↦ by
    rw [Set.mem_Ioi] at hB; rw [Set.mem_Iio] at hC; linarith [Real.sqrt_nonneg r]
  have hdisj_A_BC : Disjoint A (B ∪ C) := Set.disjoint_left.mpr fun y hA hBC ↦ by
    rw [Set.mem_Icc] at hA
    rcases hBC with hB | hC
    · rw [Set.mem_Ioi] at hB; linarith
    · rw [Set.mem_Iio] at hC; linarith
  have hABC : A ∪ (B ∪ C) = Set.univ := by
    ext y
    simp only [A, B, C, Set.mem_union, Set.mem_Icc, Set.mem_Ioi, Set.mem_Iio, Set.mem_univ,
      iff_true]
    by_cases h1 : μ₀ - Real.sqrt r ≤ y
    · by_cases h2 : y ≤ μ₀ + Real.sqrt r
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inl (lt_of_not_ge h2))
    · exact Or.inr (Or.inr (lt_of_not_ge h1))
  have hsplit : ∀ {g : ℝ → ℝ}, Integrable g volume →
      (∫ y : ℝ, g y) = (∫ y in A, g y) + ((∫ y in B, g y) + (∫ y in C, g y)) := fun {g} hg ↦ by
    rw [← setIntegral_univ, ← hABC,
      setIntegral_union hdisj_A_BC (measurableSet_Ioi.union measurableSet_Iio) hg.integrableOn
        hg.integrableOn,
      setIntegral_union hdisj_BC measurableSet_Iio hg.integrableOn hg.integrableOn]
  have hip : Integrable (fun y : ℝ ↦ max (S y x) 0) volume :=
    hS_int.sup (integrable_zero _ _ _)
  have hA_eq : ∫ y in A, max (S y x) 0 = ∫ y in A, S y x :=
    setIntegral_congr_fun measurableSet_Icc fun y hy ↦ by
      have hy' : |y - f (x / τ)| ≤ Real.sqrt r :=
        abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      exact max_eq_left (hpos_ball hx hy')
  have hterm_int : ∀ k : ℕ, Integrable (fun y : ℝ ↦
      ((-1 : ℝ) ^ k / (((2 * k)‼ : ℕ) : ℝ)) * iteratedDeriv (2 * k) (fun t ↦ v y t) x) volume :=
    fun k ↦ (integrable_iteratedDeriv_nonlinearTargetDensity hf hτ_pos (2 * k) x).const_mul _
  have hterm_abs_int : ∀ k : ℕ, Integrable (fun y : ℝ ↦
      (1 / (((2 * k)‼ : ℕ) : ℝ)) * |iteratedDeriv (2 * k) (fun t ↦ v y t) x|) volume :=
    fun k ↦ (integrable_iteratedDeriv_nonlinearTargetDensity hf hτ_pos (2 * k) x).abs.const_mul _
  have hS_A : ∫ y in A, S y x = (∫ y in A, v y x) + ∑ k ∈ Finset.Icc 1 N,
      ((-1 : ℝ) ^ k / (((2 * k)‼ : ℕ) : ℝ)) *
        ∫ y in A, iteratedDeriv (2 * k) (fun t ↦ v y t) x := by
    have heq : EqOn (fun y ↦ S y x) (fun y ↦ v y x + ∑ k ∈ Finset.Icc 1 N,
        ((-1 : ℝ) ^ k / (((2 * k)‼ : ℕ) : ℝ)) *
          iteratedDeriv (2 * k) (fun t ↦ v y t) x) A :=
      fun y _ ↦ truncSignedKernel_one_decomp f τ N y x
    rw [setIntegral_congr_fun measurableSet_Icc heq, integral_add hv_int.integrableOn
      (integrable_finsetSum _ fun k _ ↦ (hterm_int k).integrableOn),
      integral_finsetSum _ fun k _ ↦ (hterm_int k).integrableOn]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  have hS_tail : ∀ {E : Set ℝ}, MeasurableSet E →
      ∫ y in E, max (S y x) 0 ≤ (∫ y in E, v y x) + ∑ k ∈ Finset.Icc 1 N,
        (1 / (((2 * k)‼ : ℕ) : ℝ)) *
          ∫ y in E, |iteratedDeriv (2 * k) (fun t ↦ v y t) x| := fun {E} hE ↦ by
    have hdom : IntegrableOn (fun y ↦ v y x + ∑ k ∈ Finset.Icc 1 N,
        (1 / (((2 * k)‼ : ℕ) : ℝ)) * |iteratedDeriv (2 * k) (fun t ↦ v y t) x|) E volume :=
      hv_int.integrableOn.add (integrable_finsetSum _ fun k _ ↦ (hterm_abs_int k).integrableOn)
    have hpt : ∀ y ∈ E, max (S y x) 0 ≤ v y x + ∑ k ∈ Finset.Icc 1 N,
        (1 / (((2 * k)‼ : ℕ) : ℝ)) * |iteratedDeriv (2 * k) (fun t ↦ v y t) x| := fun y _ ↦ by
      refine max_le ?_ (add_nonneg (hv_nn y) (Finset.sum_nonneg fun _ _ ↦ by positivity))
      dsimp only [S]
      rw [truncSignedKernel_one_decomp f τ N y x]
      calc v y x + ∑ k ∈ Finset.Icc 1 N, ((-1 : ℝ) ^ k / (((2 * k)‼ : ℕ) : ℝ)) *
              iteratedDeriv (2 * k) (fun t ↦ v y t) x
          ≤ v y x + ∑ k ∈ Finset.Icc 1 N,
              |((-1 : ℝ) ^ k / (((2 * k)‼ : ℕ) : ℝ)) *
                iteratedDeriv (2 * k) (fun t ↦ v y t) x| :=
            add_le_add le_rfl (Finset.sum_le_sum fun _ _ ↦ le_abs_self _)
        _ = v y x + ∑ k ∈ Finset.Icc 1 N,
              (1 / (((2 * k)‼ : ℕ) : ℝ)) * |iteratedDeriv (2 * k) (fun t ↦ v y t) x| := by
            congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
              abs_of_nonneg (Nat.cast_nonneg _), one_div]
    refine (setIntegral_mono_on hip.integrableOn hdom hE hpt).trans_eq ?_
    rw [integral_add hv_int.integrableOn
        (integrable_finsetSum _ fun k _ ↦ (hterm_abs_int k).integrableOn),
      integral_finsetSum _ fun k _ ↦ (hterm_abs_int k).integrableOn]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  have hA_tail : ∀ k ∈ Finset.Icc 1 N, ((-1 : ℝ) ^ k / (((2 * k)‼ : ℕ) : ℝ)) *
      (∫ y in A, iteratedDeriv (2 * k) (fun t ↦ v y t) x) ≤
      (1 / (((2 * k)‼ : ℕ) : ℝ)) *
        ((∫ y in B, |iteratedDeriv (2 * k) (fun t ↦ v y t) x|) +
          (∫ y in C, |iteratedDeriv (2 * k) (fun t ↦ v y t) x|)) := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    have hint_k := integrable_iteratedDeriv_nonlinearTargetDensity hf hτ_pos (2 * k) x
    have hz := positivity_nonlinear_c hf hτ_pos (by omega : 1 ≤ 2 * k) x
    rw [hsplit hint_k] at hz
    have hA_eq_neg : ∫ y in A, iteratedDeriv (2 * k) (fun t ↦ v y t) x =
        -((∫ y in B, iteratedDeriv (2 * k) (fun t ↦ v y t) x) +
          (∫ y in C, iteratedDeriv (2 * k) (fun t ↦ v y t) x)) := by linarith
    calc ((-1 : ℝ) ^ k / (((2 * k)‼ : ℕ) : ℝ)) *
          (∫ y in A, iteratedDeriv (2 * k) (fun t ↦ v y t) x)
        ≤ |((-1 : ℝ) ^ k / (((2 * k)‼ : ℕ) : ℝ)) *
            (∫ y in A, iteratedDeriv (2 * k) (fun t ↦ v y t) x)| := le_abs_self _
      _ = (1 / (((2 * k)‼ : ℕ) : ℝ)) *
            |(∫ y in B, iteratedDeriv (2 * k) (fun t ↦ v y t) x) +
              (∫ y in C, iteratedDeriv (2 * k) (fun t ↦ v y t) x)| := by
          rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
            abs_of_nonneg (Nat.cast_nonneg _), one_div, hA_eq_neg, abs_neg]
      _ ≤ (1 / (((2 * k)‼ : ℕ) : ℝ)) *
            ((∫ y in B, |iteratedDeriv (2 * k) (fun t ↦ v y t) x|) +
              (∫ y in C, |iteratedDeriv (2 * k) (fun t ↦ v y t) x|)) := by
          gcongr
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
          · rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
  have hp_sum : jordanPosMass S x ≤ 1 + 2 * ∑ k ∈ Finset.Icc 1 N,
      (1 / (((2 * k)‼ : ℕ) : ℝ)) *
        ((∫ y in B, |iteratedDeriv (2 * k) (fun t ↦ v y t) x|) +
          (∫ y in C, |iteratedDeriv (2 * k) (fun t ↦ v y t) x|)) := by
    have hv_split : (∫ y in A, v y x) + ((∫ y in B, v y x) + (∫ y in C, v y x)) = 1 := by
      rw [← hsplit hv_int, hv_one]
    calc jordanPosMass S x
        = (∫ y in A, max (S y x) 0) +
            ((∫ y in B, max (S y x) 0) + (∫ y in C, max (S y x) 0)) := by
          rw [jPos_eq, hsplit hip]
      _ ≤ ((∫ y in A, v y x) + ∑ k ∈ Finset.Icc 1 N,
            ((-1 : ℝ) ^ k / (((2 * k)‼ : ℕ) : ℝ)) *
              ∫ y in A, iteratedDeriv (2 * k) (fun t ↦ v y t) x) +
          (((∫ y in B, v y x) + ∑ k ∈ Finset.Icc 1 N, (1 / (((2 * k)‼ : ℕ) : ℝ)) *
              ∫ y in B, |iteratedDeriv (2 * k) (fun t ↦ v y t) x|) +
            ((∫ y in C, v y x) + ∑ k ∈ Finset.Icc 1 N, (1 / (((2 * k)‼ : ℕ) : ℝ)) *
              ∫ y in C, |iteratedDeriv (2 * k) (fun t ↦ v y t) x|)) := by
          rw [hA_eq, hS_A]
          exact add_le_add le_rfl (add_le_add (hS_tail (E := B) measurableSet_Ioi)
            (hS_tail (E := C) measurableSet_Iio))
      _ ≤ 1 + ∑ k ∈ Finset.Icc 1 N, (1 / (((2 * k)‼ : ℕ) : ℝ)) *
            ((∫ y in B, |iteratedDeriv (2 * k) (fun t ↦ v y t) x|) +
              (∫ y in C, |iteratedDeriv (2 * k) (fun t ↦ v y t) x|)) +
          ∑ k ∈ Finset.Icc 1 N, (1 / (((2 * k)‼ : ℕ) : ℝ)) *
            ((∫ y in B, |iteratedDeriv (2 * k) (fun t ↦ v y t) x|) +
              (∫ y in C, |iteratedDeriv (2 * k) (fun t ↦ v y t) x|)) := by
          have hsum_A := Finset.sum_le_sum hA_tail
          have hsum_BC : (∑ k ∈ Finset.Icc 1 N, (1 / (((2 * k)‼ : ℕ) : ℝ)) *
                ∫ y in B, |iteratedDeriv (2 * k) (fun t ↦ v y t) x|) +
              (∑ k ∈ Finset.Icc 1 N, (1 / (((2 * k)‼ : ℕ) : ℝ)) *
                ∫ y in C, |iteratedDeriv (2 * k) (fun t ↦ v y t) x|) =
              ∑ k ∈ Finset.Icc 1 N, (1 / (((2 * k)‼ : ℕ) : ℝ)) *
                ((∫ y in B, |iteratedDeriv (2 * k) (fun t ↦ v y t) x|) +
                  (∫ y in C, |iteratedDeriv (2 * k) (fun t ↦ v y t) x|)) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
          linarith
      _ = _ := by ring
  have hterm_1 : ∀ k ∈ Finset.Icc 1 N, (1 / (((2 * k)‼ : ℕ) : ℝ)) *
      ((∫ y in B, |iteratedDeriv (2 * k) (fun t ↦ v y t) x|) +
        (∫ y in C, |iteratedDeriv (2 * k) (fun t ↦ v y t) x|)) ≤
      2 * Real.sqrt (2 * Real.pi) * Real.exp (-r / 8) * (1 / 2 : ℝ) ^ k := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    have hb := positivity_nonlinear_b_radius hf hcT hτ_pos (zero_lt_one.trans_le hr) hk.1 hx
    have hfac : ((2 * k)! : ℝ) / (((2 * k)‼ : ℕ) : ℝ) ≤ (2 * (N : ℝ)) ^ k :=
      (factorial_div_doubleFactorial_le k).trans
        (pow_le_pow_left₀ (by positivity) (by gcongr; exact_mod_cast hk.2) k)
    have hLk : linkL f cTildeLink (2 * k) ⊔ 1 ≤ L₀ :=
      sup_le_sup_right (linkL_mono hf hcT.le (by omega)) 1
    have hbase : 8 * Real.exp 2 * cTildeLink ^ 2 * (N : ℝ) * L₀ ^ 2 / τ ^ 2 ≤ 1 / 2 := by
      have h1 : 8 * Real.exp 2 * cTildeLink ^ 2 * (N : ℝ) * L₀ ^ 2 ≤
          (1 / 2 : ℝ) * (16 * Real.exp 2 * (cTildeLink ⊔ 1) ^ 2 * L₀ ^ 2 * (N : ℝ)) := by
        calc 8 * Real.exp 2 * cTildeLink ^ 2 * (N : ℝ) * L₀ ^ 2
            = (1 / 2 : ℝ) * (16 * Real.exp 2 * cTildeLink ^ 2 * L₀ ^ 2 * (N : ℝ)) := by ring
          _ ≤ (1 / 2 : ℝ) * (16 * Real.exp 2 * (cTildeLink ⊔ 1) ^ 2 * L₀ ^ 2 * (N : ℝ)) := by
              gcongr
      rw [div_le_iff₀ (sq_pos_of_pos hτ_pos)]
      linarith only [h1, hL_bd]
    calc (1 / (((2 * k)‼ : ℕ) : ℝ)) *
          ((∫ y in B, |iteratedDeriv (2 * k) (fun t ↦ v y t) x|) +
            (∫ y in C, |iteratedDeriv (2 * k) (fun t ↦ v y t) x|))
        ≤ (1 / (((2 * k)‼ : ℕ) : ℝ)) *
            (2 * Real.sqrt (2 * Real.pi) * Real.exp (-r / 8) * ((2 * k)! : ℝ) *
              (2 * Real.exp 1 * cTildeLink / τ) ^ (2 * k) *
              (linkL f cTildeLink (2 * k) ⊔ 1) ^ (2 * k)) := by gcongr
      _ ≤ 2 * Real.sqrt (2 * Real.pi) * Real.exp (-r / 8) *
            ((((2 * k)! : ℝ) / (((2 * k)‼ : ℕ) : ℝ)) *
              (2 * Real.exp 1 * cTildeLink / τ) ^ (2 * k) * L₀ ^ (2 * k)) := by
            have hle : (linkL f cTildeLink (2 * k) ⊔ 1) ^ (2 * k) ≤ L₀ ^ (2 * k) :=
              pow_le_pow_left₀ (le_trans zero_le_one (le_max_right _ _)) hLk _
            calc _ = 2 * Real.sqrt (2 * Real.pi) * Real.exp (-r / 8) *
                  ((((2 * k)! : ℝ) / (((2 * k)‼ : ℕ) : ℝ)) *
                    (2 * Real.exp 1 * cTildeLink / τ) ^ (2 * k) *
                    (linkL f cTildeLink (2 * k) ⊔ 1) ^ (2 * k)) := by ring
              _ ≤ _ := by gcongr
      _ ≤ 2 * Real.sqrt (2 * Real.pi) * Real.exp (-r / 8) *
            ((2 * (N : ℝ)) ^ k * (2 * Real.exp 1 * cTildeLink / τ) ^ (2 * k) * L₀ ^ (2 * k)) := by
            gcongr
      _ = 2 * Real.sqrt (2 * Real.pi) * Real.exp (-r / 8) *
            (8 * Real.exp 2 * cTildeLink ^ 2 * (N : ℝ) * L₀ ^ 2 / τ ^ 2) ^ k := by
            congr 1
            rw [pow_mul, pow_mul, div_pow, mul_pow, mul_pow, mul_pow, ← hexp2_eq]
            simp only [← mul_pow]
            congr 1; ring
      _ ≤ 2 * Real.sqrt (2 * Real.pi) * Real.exp (-r / 8) * (1 / 2 : ℝ) ^ k := by gcongr
  have h4pi : 4 * Real.sqrt (2 * Real.pi) ≤ 12 := by
    have hsq : (4 * Real.sqrt (2 * Real.pi)) ^ 2 ≤ 12 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith only [Real.pi_lt_d2]
    exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by norm_num))
  have hp_le : jordanPosMass S x ≤ 1 + 12 * Real.exp (-r / 8) := by
    calc jordanPosMass S x
        ≤ 1 + 2 * ∑ k ∈ Finset.Icc 1 N,
            2 * Real.sqrt (2 * Real.pi) * Real.exp (-r / 8) * (1 / 2 : ℝ) ^ k :=
          hp_sum.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum hterm_1) zero_le_two))
      _ = 1 + 4 * Real.sqrt (2 * Real.pi) * Real.exp (-r / 8) *
            ∑ k ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ k := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 1 + 4 * Real.sqrt (2 * Real.pi) * Real.exp (-r / 8) * 1 := by
          gcongr; exact geom_Icc_half_le_one N
      _ ≤ 1 + 12 * Real.exp (-r / 8) := by rw [mul_one]; gcongr
  exact ⟨hp_le, by rw [hge]; linarith⟩

/-- Pointwise Jordan-mass bound (`Case 2`: `τ < |x|`). -/
theorem jordanMass_nonlinearTarget_case2 {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    {cTildeLink τ : ℝ} (hcT : 0 < cTildeLink) (hτ_pos : 0 < τ) (N : ℕ)
    (hLTildeBdd : BddAbove ((fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 (2 * N),
      |iteratedDeriv j f x| / (cTildeLink ^ j * (j ! : ℝ)) *
        Real.exp (-(τ ^ 2 * x ^ 2 / (8 * ((2 * N : ℕ) : ℝ))))) '' {x : ℝ | 1 ≤ |x|}))
    (hLTilde_bd : 16 * Real.exp 2 * (cTildeLink ⊔ 1) ^ 2 *
      (linkLTilde f cTildeLink (2 * N) τ ⊔ 1) ^ 2 * (N : ℝ) ≤ τ ^ 2)
    {x : ℝ} (hx : τ < |x|) :
    let S := truncSignedKernel N 1 (nonlinearTargetDensity f τ)
    |jordanPosMass S x - 1| + jordanNegMass S x ≤
      4 * Real.sqrt Real.pi * Real.exp (x ^ 2 / 8) := by
  intro S
  let v := nonlinearTargetDensity f τ
  let L₁ : ℝ := linkLTilde f cTildeLink (2 * N) τ ⊔ 1
  obtain ⟨hS_int, _, _, hge⟩ := jordanMass_nonlinearTarget_int_and_one hf hτ_pos N x
  have hv_int : Integrable (fun y : ℝ ↦ v y x) volume := integrable_gaussianPDFReal (f (x / τ)) 1
  have hv_one : (∫ y : ℝ, v y x) = 1 := integral_gaussianPDFReal_eq_one (f (x / τ)) one_ne_zero
  have hv_nn : ∀ y : ℝ, 0 ≤ v y x := fun y ↦ gaussianPDFReal_nonneg (f (x / τ)) 1 y
  have hcT_le : cTildeLink ^ 2 ≤ (cTildeLink ⊔ 1) ^ 2 :=
    pow_le_pow_left₀ hcT.le (le_max_left _ _) 2
  have hexp2_eq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
  have hx_ge1 : 1 ≤ |x / τ| := by
    rw [abs_div, abs_of_pos hτ_pos, one_le_div hτ_pos]; exact hx.le
  have hpt_pos : ∀ y : ℝ, max (S y x) 0 ≤ v y x + ∑ k ∈ Finset.Icc 1 N,
      (1 / (((2 * k)‼ : ℕ) : ℝ)) * |iteratedDeriv (2 * k) (fun t ↦ v y t) x| := fun y ↦ by
    refine max_le ?_ (add_nonneg (hv_nn y) (Finset.sum_nonneg fun _ _ ↦ by positivity))
    dsimp only [S]
    rw [truncSignedKernel_one_decomp f τ N y x]
    calc v y x + ∑ k ∈ Finset.Icc 1 N, ((-1 : ℝ) ^ k / (((2 * k)‼ : ℕ) : ℝ)) *
            iteratedDeriv (2 * k) (fun t ↦ v y t) x
        ≤ v y x + ∑ k ∈ Finset.Icc 1 N,
            |((-1 : ℝ) ^ k / (((2 * k)‼ : ℕ) : ℝ)) *
              iteratedDeriv (2 * k) (fun t ↦ v y t) x| :=
          add_le_add le_rfl (Finset.sum_le_sum fun _ _ ↦ le_abs_self _)
      _ = v y x + ∑ k ∈ Finset.Icc 1 N,
            (1 / (((2 * k)‼ : ℕ) : ℝ)) * |iteratedDeriv (2 * k) (fun t ↦ v y t) x| := by
          congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
            abs_of_nonneg (Nat.cast_nonneg _), one_div]
  have hterm_abs_int : ∀ k : ℕ, Integrable (fun y : ℝ ↦
      (1 / (((2 * k)‼ : ℕ) : ℝ)) * |iteratedDeriv (2 * k) (fun t ↦ v y t) x|) volume :=
    fun k ↦ (integrable_iteratedDeriv_nonlinearTargetDensity hf hτ_pos (2 * k) x).abs.const_mul _
  have hdom_int : Integrable (fun y : ℝ ↦ v y x + ∑ k ∈ Finset.Icc 1 N,
      (1 / (((2 * k)‼ : ℕ) : ℝ)) * |iteratedDeriv (2 * k) (fun t ↦ v y t) x|) volume :=
    hv_int.add (integrable_finsetSum _ fun k _ ↦ hterm_abs_int k)
  have hp_le : jordanPosMass S x ≤ 1 + ∑ k ∈ Finset.Icc 1 N,
      (1 / (((2 * k)‼ : ℕ) : ℝ)) * ∫ y : ℝ, |iteratedDeriv (2 * k) (fun t ↦ v y t) x| := by
    rw [jPos_eq]
    refine (integral_mono (hS_int.sup (integrable_zero _ _ _)) hdom_int hpt_pos).trans_eq ?_
    rw [integral_add hv_int (integrable_finsetSum _ fun k _ ↦ hterm_abs_int k),
      hv_one, integral_finsetSum _ fun k _ ↦ hterm_abs_int k]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  have hterm_2 : ∀ k ∈ Finset.Icc 1 N, (1 / (((2 * k)‼ : ℕ) : ℝ)) *
      (∫ y : ℝ, |iteratedDeriv (2 * k) (fun t ↦ v y t) x|) ≤
      2 * Real.sqrt Real.pi * Real.exp (x ^ 2 / 8) * (1 / 2 : ℝ) ^ k := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    let S2k : ℝ := ∑ j ∈ Finset.Icc 1 (2 * k),
      |iteratedDeriv j f (x / τ)| / (cTildeLink ^ j * (j ! : ℝ))
    have hS2k0 : 0 ≤ S2k := Finset.sum_nonneg fun _ _ ↦ by positivity
    let μ₀ : ℝ := f (x / τ)
    obtain ⟨he_int, he_eq⟩ := exp_sub_div_four_integral μ₀
    let Ck : ℝ := ((2 * cTildeLink) ^ (2 * k) / τ ^ (2 * k)) * ((2 * k)! : ℝ) *
      Real.exp ((2 * k : ℕ) : ℝ) * max (S2k ^ (2 * k)) 1
    have hpt_d : ∀ y : ℝ, |iteratedDeriv (2 * k) (fun t ↦ v y t) x| ≤
        Ck * Real.exp (-((y - μ₀) ^ 2 / 4)) := fun y ↦ by
      have hbd := aux_derivative_bound_nonlinear hf hcT hτ_pos (by omega : 1 ≤ 2 * k) y x
      have hexp_eq : -(((f (x / τ) - y) / Real.sqrt 2) ^ 2 / 2) = -((y - μ₀) ^ 2 / 4) := by
        dsimp only [μ₀]; rw [div_pow, Real.sq_sqrt zero_le_two]; ring
      rw [hexp_eq] at hbd
      exact hbd.trans_eq (by dsimp only [Ck, S2k]; ring)
    have hint_d := (integrable_iteratedDeriv_nonlinearTargetDensity hf hτ_pos (2 * k) x).abs
    have hInt_d : (∫ y : ℝ, |iteratedDeriv (2 * k) (fun t ↦ v y t) x|) ≤
        2 * Real.sqrt Real.pi * Ck := by
      calc (∫ y : ℝ, |iteratedDeriv (2 * k) (fun t ↦ v y t) x|)
          ≤ ∫ y : ℝ, Ck * Real.exp (-((y - μ₀) ^ 2 / 4)) :=
            integral_mono hint_d (he_int.const_mul Ck) hpt_d
        _ = 2 * Real.sqrt Real.pi * Ck := by rw [integral_const_mul, he_eq]; ring
    have hbdd_2k := bddAbove_linkLTilde_of_le f hcT.le (m := 2 * k) (n := 2 * N)
      (by omega) (by omega) τ hLTildeBdd
    have hL_2k : linkLTilde f cTildeLink (2 * k) τ ≤ L₁ :=
      (linkLTilde_mono_of_bddAbove f hcT.le (m := 2 * k) (n := 2 * N)
        (by omega) (by omega) τ hLTildeBdd).trans (le_max_left _ _)
    have hS2k_le : S2k * Real.exp (-(x ^ 2 / (8 * ((2 * k : ℕ) : ℝ)))) ≤ L₁ := by
      have h1 := sum_iteratedDeriv_mul_exp_le_linkLTilde f cTildeLink (2 * k) τ hx_ge1 hbdd_2k
      have harg : τ ^ 2 * (x / τ) ^ 2 = x ^ 2 := by field_simp [hτ_pos.ne']
      rw [harg] at h1
      exact h1.trans hL_2k
    have hmax_le : max (S2k ^ (2 * k)) 1 ≤ L₁ ^ (2 * k) * Real.exp (x ^ 2 / 8) := by
      have hexp_mul : (Real.exp (x ^ 2 / (8 * ((2 * k : ℕ) : ℝ)))) ^ (2 * k) =
          Real.exp (x ^ 2 / 8) := by
        rw [← Real.exp_nat_mul]
        congr 1
        have hne : ((2 * k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hne]
      have h1L : 1 ≤ L₁ * Real.exp (x ^ 2 / (8 * ((2 * k : ℕ) : ℝ))) :=
        one_le_mul_of_one_le_of_one_le (le_max_right _ _) (Real.one_le_exp (by positivity))
      have hSL : S2k ≤ L₁ * Real.exp (x ^ 2 / (8 * ((2 * k : ℕ) : ℝ))) := by
        have := mul_le_mul_of_nonneg_right hS2k_le
          (Real.exp_pos (x ^ 2 / (8 * ((2 * k : ℕ) : ℝ)))).le
        rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
      have hmax1 : max S2k 1 ≤ L₁ * Real.exp (x ^ 2 / (8 * ((2 * k : ℕ) : ℝ))) :=
        max_le hSL h1L
      have hmax_pow : max (S2k ^ (2 * k)) 1 ≤ (max S2k 1) ^ (2 * k) :=
        max_le (pow_le_pow_left₀ hS2k0 (le_max_left _ _) _) (one_le_pow₀ (le_max_right _ _))
      exact hmax_pow.trans ((pow_le_pow_left₀ (by positivity) hmax1 (2 * k)).trans_eq
        (by rw [mul_pow, hexp_mul]))
    have hfac : ((2 * k)! : ℝ) / (((2 * k)‼ : ℕ) : ℝ) ≤ (2 * (N : ℝ)) ^ k :=
      (factorial_div_doubleFactorial_le k).trans
        (pow_le_pow_left₀ (by positivity) (by gcongr; exact_mod_cast hk.2) k)
    have hbase : 8 * Real.exp 2 * cTildeLink ^ 2 * (N : ℝ) * L₁ ^ 2 / τ ^ 2 ≤ 1 / 2 := by
      have h1 : 8 * Real.exp 2 * cTildeLink ^ 2 * (N : ℝ) * L₁ ^ 2 ≤
          (1 / 2 : ℝ) * (16 * Real.exp 2 * (cTildeLink ⊔ 1) ^ 2 * L₁ ^ 2 * (N : ℝ)) := by
        calc 8 * Real.exp 2 * cTildeLink ^ 2 * (N : ℝ) * L₁ ^ 2
            = (1 / 2 : ℝ) * (16 * Real.exp 2 * cTildeLink ^ 2 * L₁ ^ 2 * (N : ℝ)) := by ring
          _ ≤ (1 / 2 : ℝ) * (16 * Real.exp 2 * (cTildeLink ⊔ 1) ^ 2 * L₁ ^ 2 * (N : ℝ)) := by
              gcongr
      rw [div_le_iff₀ (sq_pos_of_pos hτ_pos)]
      linarith only [h1, hLTilde_bd]
    have hexp2k : Real.exp ((2 * k : ℕ) : ℝ) = (Real.exp 1) ^ (2 * k) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc (1 / (((2 * k)‼ : ℕ) : ℝ)) * (∫ y : ℝ, |iteratedDeriv (2 * k) (fun t ↦ v y t) x|)
        ≤ (1 / (((2 * k)‼ : ℕ) : ℝ)) * (2 * Real.sqrt Real.pi * Ck) := by gcongr
      _ = 2 * Real.sqrt Real.pi * ((((2 * k)! : ℝ) / (((2 * k)‼ : ℕ) : ℝ)) *
            ((2 * cTildeLink / τ) ^ (2 * k) * Real.exp ((2 * k : ℕ) : ℝ))) *
            max (S2k ^ (2 * k)) 1 := by
          dsimp only [Ck]; rw [div_pow]; ring
      _ ≤ 2 * Real.sqrt Real.pi *
            ((2 * (N : ℝ)) ^ k * (2 * Real.exp 1 * cTildeLink / τ) ^ (2 * k)) *
            (L₁ ^ (2 * k) * Real.exp (x ^ 2 / 8)) := by
          rw [hexp2k, ← mul_pow, show 2 * cTildeLink / τ * Real.exp 1 =
            2 * Real.exp 1 * cTildeLink / τ by ring]
          gcongr
      _ = 2 * Real.sqrt Real.pi * Real.exp (x ^ 2 / 8) *
            (8 * Real.exp 2 * cTildeLink ^ 2 * (N : ℝ) * L₁ ^ 2 / τ ^ 2) ^ k := by
          have hpow : (2 * (N : ℝ)) ^ k * (2 * Real.exp 1 * cTildeLink / τ) ^ (2 * k) *
              L₁ ^ (2 * k) =
              (8 * Real.exp 2 * cTildeLink ^ 2 * (N : ℝ) * L₁ ^ 2 / τ ^ 2) ^ k := by
            rw [pow_mul _ 2 k, pow_mul L₁ 2 k, div_pow, mul_pow, mul_pow, mul_pow, ← hexp2_eq]
            simp only [← mul_pow]
            congr 1; ring
          rw [← hpow]; ring
      _ ≤ 2 * Real.sqrt Real.pi * Real.exp (x ^ 2 / 8) * (1 / 2 : ℝ) ^ k := by gcongr
  have hp_sub : jordanPosMass S x - 1 ≤ 2 * Real.sqrt Real.pi * Real.exp (x ^ 2 / 8) := by
    calc jordanPosMass S x - 1
        ≤ ∑ k ∈ Finset.Icc 1 N, (1 / (((2 * k)‼ : ℕ) : ℝ)) *
            ∫ y : ℝ, |iteratedDeriv (2 * k) (fun t ↦ v y t) x| := by linarith
      _ ≤ ∑ k ∈ Finset.Icc 1 N,
            2 * Real.sqrt Real.pi * Real.exp (x ^ 2 / 8) * (1 / 2 : ℝ) ^ k :=
          Finset.sum_le_sum hterm_2
      _ = 2 * Real.sqrt Real.pi * Real.exp (x ^ 2 / 8) *
            ∑ k ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ k := by rw [← Finset.mul_sum]
      _ ≤ 2 * Real.sqrt Real.pi * Real.exp (x ^ 2 / 8) * 1 := by
          gcongr; exact geom_Icc_half_le_one N
      _ = 2 * Real.sqrt Real.pi * Real.exp (x ^ 2 / 8) := mul_one _
  rw [hge]
  linarith

end Papers.arxiv_2510_07250
