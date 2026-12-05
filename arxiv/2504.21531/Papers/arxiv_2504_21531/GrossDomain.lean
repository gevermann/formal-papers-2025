module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrabet Becher, Maher Boudabra, Fathi
   Haggui, "A Numerical scheme to approximate the solution of the planar Skorokhod embedding
   problem", arXiv:2504.21531, https://arxiv.org/abs/2504.21531. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2504_21531.QuantileConvergence

/-!
# Gross's Conformal Map, Compactly Uniform Approximation, and Affine Scaling

This module formalizes Gross's Fourier power-series construction of planar Skorokhod embedding
domains and its approximation and scaling properties from Sections 1 and 3 of Becher, Boudabra,
and Haggui (`arXiv:2504.21531`):

* The cosine Fourier coefficients `grossFourierCoeff q k` of `θ ↦ q(|θ| / π)` on `(-π, π)`
  and their equivalence with `2 ∫_{(0, 1)} q(u) cos(k π u) du`
  (`grossFourierCoeff_eq_circleIntegral`, corresponding to eq. `\label{fouier equality}`).
* Gross's power series `grossMap q z = ∑'_{k ≥ 1} a_k z^k` and domain `grossDomain q = G(𝔻)` on
  the open unit disc `Metric.ball (0 : ℂ) 1`, together with coefficient bounds
  (`abs_grossFourierCoeff_sub_le`), geometric error bounds on `Metric.closedBall 0 r`
  (`norm_grossMap_sub_le`), and holomorphicity on `Metric.ball (0 : ℂ) 1`
  (`differentiableOn_grossMap`).
* **Theorem 3** (`tendstoUniformlyOn_grossMap`, `\label{main theorem}`): if `q_n → q` in
  `L¹(0, 1)`, then `G_n → G` uniformly on every compact subset `K ⊆ Metric.ball (0 : ℂ) 1`.
* **Theorem 5** (`tendstoUniformlyOn_grossMap_of_bdd`, `\label{bounded quantile}`): if `μ_n ⇒ μ`
  and `(q_n)` is uniformly bounded on `(0, 1)`, then `G_n → G` uniformly on compact subsets of `𝔻`.
* **Lemma 20** (`grossFourierCoeff_affine`, `grossMap_affine`, `grossDomain_affine`,
  `grossMapWithMean_affine`, and `grossDomainWithMean_affine`): affine scaling `q̃ = α q + β`
  scales all positive-index Fourier coefficients `a_k` (`k ≥ 1`) by `α`, giving
  `G_{q̃}(z) = α G_q(z)` and `G_{q̃}(𝔻) = α G_q(𝔻)` (while including the mean term
  `a_0 = ∫_{(0, 1)} q` shifts by `+ β`).

## Main declarations

* `Papers.«arxiv-2504.21531».grossFourierCoeff`
* `Papers.«arxiv-2504.21531».grossFourierCoeff_eq_circleIntegral`
* `Papers.«arxiv-2504.21531».grossMap`
* `Papers.«arxiv-2504.21531».grossDomain`
* `Papers.«arxiv-2504.21531».differentiableOn_grossMap`
* `Papers.«arxiv-2504.21531».tendstoUniformlyOn_grossMap`
* `Papers.«arxiv-2504.21531».tendstoUniformlyOn_grossMap_of_bdd`
* `Papers.«arxiv-2504.21531».grossMap_affine`
* `Papers.«arxiv-2504.21531».grossDomain_affine`
* `Papers.«arxiv-2504.21531».grossMapWithMean_affine`
* `Papers.«arxiv-2504.21531».grossDomainWithMean_affine`

## Source correspondence

Corresponds to `NumericalApproach.tex` (`arXiv:2504.21531`,
Sections 1 and 3):
* Equation `\label{fouier equality}` (`grossFourierCoeff`,
  `grossFourierCoeff_eq_circleIntegral`)
* Theorem 3 (`\label{main theorem}`: `norm_grossMap_sub_le`, `tendstoUniformlyOn_grossMap`)
* Theorem 5 (`\label{bounded quantile}`: `tendstoUniformlyOn_grossMap_of_bdd`)
* Lemma 20 (`grossFourierCoeff_affine`, `grossMap_affine`, `grossDomain_affine`,
  `grossMapWithMean_affine`, `grossDomainWithMean_affine`, `range_affine_normalize_Ioo`)

## Formalization notes

In Section 3 (`NumericalApproach.tex`, Lemma 20 and eq. `\widetilde{q} = \frac{1}{b-a}q - a`),
Gross's dashed series `G(z) = ∑_{k ≥ 1} a_k z^k` has zero `k = 0` term, so `q̃ = α q + β` yields
`G_{q̃}(z) = α G_q(z)` and `G_{q̃}(𝔻) = α G_q(𝔻)` (whereas translating by `+ β` requires retaining
the mean term `a_0 = ∫_{(0, 1)} q`, formalized in `grossMapWithMean_affine` and
`grossDomainWithMean_affine`); and mapping `(a, b)` to `(0, 1)` requires `(q - a) / (b - a)`
rather than `q / (b - a) - a` (`range_affine_normalize_Ioo`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2504_21531

/-! ### Gross's Fourier coefficients and power series on the unit disc -/

/-- The `k`-th cosine Fourier coefficient `a_k = 2 ∫_{(0, 1)} q(u) cos(k π u) du` of
`θ ↦ q(|θ| / π)` on `(-π, π)` (eq. `\label{fouier equality}` of `arXiv:2504.21531`). -/
def grossFourierCoeff (q : ℝ → ℝ) (k : ℕ) : ℝ :=
  2 * ∫ u in Ioo (0 : ℝ) 1, q u * Real.cos ((k : ℝ) * Real.pi * u)

/-- Unfolding lemma for `grossFourierCoeff`. -/
lemma grossFourierCoeff_def (q : ℝ → ℝ) (k : ℕ) :
    grossFourierCoeff q k =
      2 * ∫ u in Ioo (0 : ℝ) 1, q u * Real.cos ((k : ℝ) * Real.pi * u) :=
  rfl

private lemma integrableOn_mul_cos {q : ℝ → ℝ} (hq : IntegrableOn q (Ioo (0 : ℝ) 1)) (k : ℕ) :
    IntegrableOn (fun u ↦ q u * Real.cos ((k : ℝ) * Real.pi * u)) (Ioo (0 : ℝ) 1) := by
  have hm : Measurable (fun u : ℝ ↦ Real.cos ((k : ℝ) * Real.pi * u)) :=
    Real.continuous_cos.measurable.comp (measurable_const.mul measurable_id)
  have h1 := hq.bdd_mul hm.aestronglyMeasurable
    (Eventually.of_forall fun u ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  exact IntegrableOn.congr_fun h1 (fun u _ ↦ by ring) measurableSet_Ioo

/-- `grossFourierCoeff q k` equals `π⁻¹ ∫_{(-π, π)} q(|θ| / π) cos(k θ) dθ`. -/
theorem grossFourierCoeff_eq_circleIntegral {q : ℝ → ℝ}
    (hq : IntegrableOn q (Ioo (0 : ℝ) 1)) (k : ℕ) :
    grossFourierCoeff q k =
      Real.pi⁻¹ * ∫ θ in Ioo (-Real.pi) Real.pi, q (|θ| / Real.pi) * Real.cos ((k : ℝ) * θ) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hcos_int : IntegrableOn (fun u ↦ q u * Real.cos ((k : ℝ) * Real.pi * u)) (Ioo (0 : ℝ) 1) :=
    integrableOn_mul_cos hq k
  have hpos_ioo :
      IntegrableOn (fun θ : ℝ ↦ q (|θ| / Real.pi) * Real.cos ((k : ℝ) * θ)) (Ioo 0 Real.pi) := by
    let g : ℝ → ℝ := (Ioo 0 Real.pi).indicator
      fun θ ↦ q (|θ| / Real.pi) * Real.cos ((k : ℝ) * θ)
    have hg_comp : Integrable (fun u : ℝ ↦ g (Real.pi * u)) volume := by
      have heq : (fun u : ℝ ↦ g (Real.pi * u)) =
          (Ioo (0 : ℝ) 1).indicator
            (fun u ↦ q (|Real.pi * u| / Real.pi) * Real.cos ((k : ℝ) * (Real.pi * u))) := by
        ext u
        by_cases hu : u ∈ Ioo (0 : ℝ) 1
        · have hpu : Real.pi * u ∈ Ioo 0 Real.pi :=
            ⟨mul_pos hpi hu.1, by nlinarith [hu.2]⟩
          simp [g, hu, hpu]
        · have hpu : Real.pi * u ∉ Ioo 0 Real.pi := by
            rintro ⟨h1, h2⟩
            exact hu ⟨pos_of_mul_pos_right h1 hpi.le, by nlinarith⟩
          simp [g, hu, hpu]
      rw [heq, integrable_indicator_iff measurableSet_Ioo]
      refine hcos_int.congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
      rw [abs_of_pos (mul_pos hpi hu.1), mul_div_cancel_left₀ u hpi.ne', ← mul_assoc]
    exact (integrable_indicator_iff measurableSet_Ioo).mp
      ((integrable_comp_mul_left_iff g hpi.ne').mp hg_comp)
  have hpos_int :
      IntervalIntegrable (fun θ : ℝ ↦ q (|θ| / Real.pi) * Real.cos ((k : ℝ) * θ)) volume
        0 Real.pi :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hpi.le).mpr hpos_ioo
  have hneg_ioo :
      IntegrableOn (fun θ : ℝ ↦ q (|θ| / Real.pi) * Real.cos ((k : ℝ) * θ))
        (Ioo (-Real.pi) 0) := by
    have h1 := hpos_ioo.comp_neg
    rw [neg_Ioo, neg_zero] at h1
    refine h1.congr_fun (fun θ _ ↦ ?_) measurableSet_Ioo
    simp [abs_neg, mul_neg, Real.cos_neg]
  have hneg_int :
      IntervalIntegrable (fun θ : ℝ ↦ q (|θ| / Real.pi) * Real.cos ((k : ℝ) * θ)) volume
        (-Real.pi) 0 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mpr hneg_ioo
  have hhalf :
      ∫ θ in (0 : ℝ)..Real.pi, q (|θ| / Real.pi) * Real.cos ((k : ℝ) * θ) =
        Real.pi * ∫ u in (0 : ℝ)..1, q u * Real.cos ((k : ℝ) * Real.pi * u) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun θ : ℝ ↦ q (|θ| / Real.pi) * Real.cos ((k : ℝ) * θ)) (a := (0 : ℝ)) (b := 1) hpi.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
    have hcongr :
        (∫ u in (0 : ℝ)..1, q (|Real.pi * u| / Real.pi) * Real.cos ((k : ℝ) * (Real.pi * u))) =
          ∫ u in (0 : ℝ)..1, q u * Real.cos ((k : ℝ) * Real.pi * u) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with u hu
      rw [Set.uIoc_of_le zero_le_one] at hu
      rw [abs_of_pos (mul_pos hpi hu.1), mul_div_cancel_left₀ u hpi.ne', mul_assoc]
    rw [hcongr] at hcomp
    calc
      ∫ θ in (0 : ℝ)..Real.pi, q (|θ| / Real.pi) * Real.cos ((k : ℝ) * θ)
          = Real.pi * (Real.pi⁻¹ *
              ∫ θ in (0 : ℝ)..Real.pi, q (|θ| / Real.pi) * Real.cos ((k : ℝ) * θ)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hpi.ne', one_mul]
      _ = Real.pi * ∫ u in (0 : ℝ)..1, q u * Real.cos ((k : ℝ) * Real.pi * u) := by
            rw [hcomp]
  have hneg :
      ∫ θ in (-Real.pi)..0, q (|θ| / Real.pi) * Real.cos ((k : ℝ) * θ) =
        ∫ θ in (0 : ℝ)..Real.pi, q (|θ| / Real.pi) * Real.cos ((k : ℝ) * θ) := by
    have h1 := intervalIntegral.integral_comp_neg
      (fun θ : ℝ ↦ q (|θ| / Real.pi) * Real.cos ((k : ℝ) * θ)) (a := (0 : ℝ)) (b := Real.pi)
    simp only [neg_zero, abs_neg, mul_neg, Real.cos_neg] at h1
    exact h1.symm
  have hfull :
      ∫ θ in (-Real.pi)..Real.pi, q (|θ| / Real.pi) * Real.cos ((k : ℝ) * θ) =
        2 * Real.pi * ∫ u in (0 : ℝ)..1, q u * Real.cos ((k : ℝ) * Real.pi * u) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hneg_int hpos_int, hneg, hhalf]
    ring
  rw [grossFourierCoeff_def, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith), hfull]
  field_simp [hpi.ne']

/-- Uniform bound on `|grossFourierCoeff q k|` in terms of the `L¹(0, 1)` norm of `q`. -/
theorem abs_grossFourierCoeff_le {q : ℝ → ℝ} (hq : IntegrableOn q (Ioo (0 : ℝ) 1)) (k : ℕ) :
    |grossFourierCoeff q k| ≤ 2 * ∫ u in Ioo (0 : ℝ) 1, |q u| := by
  rw [grossFourierCoeff_def, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  gcongr
  calc
    |∫ u in Ioo (0 : ℝ) 1, q u * Real.cos ((k : ℝ) * Real.pi * u)|
        ≤ ∫ u in Ioo (0 : ℝ) 1, |q u * Real.cos ((k : ℝ) * Real.pi * u)| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ u in Ioo (0 : ℝ) 1, |q u| := by
      refine setIntegral_mono_on (integrableOn_mul_cos hq k).abs hq.abs measurableSet_Ioo
        fun u _ ↦ ?_
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- Uniform coefficient difference bound `|a_k(q₁) - a_k(q₂)| ≤ 2 ‖q₁ - q₂‖_{L¹(0, 1)}`. -/
theorem abs_grossFourierCoeff_sub_le {q₁ q₂ : ℝ → ℝ}
    (hq₁ : IntegrableOn q₁ (Ioo (0 : ℝ) 1)) (hq₂ : IntegrableOn q₂ (Ioo (0 : ℝ) 1)) (k : ℕ) :
    |grossFourierCoeff q₁ k - grossFourierCoeff q₂ k| ≤
      2 * ∫ u in Ioo (0 : ℝ) 1, |q₁ u - q₂ u| := by
  have hsub : grossFourierCoeff q₁ k - grossFourierCoeff q₂ k =
      grossFourierCoeff (fun u ↦ q₁ u - q₂ u) k := by
    simp only [grossFourierCoeff_def, sub_mul]
    rw [← mul_sub, ← integral_sub (integrableOn_mul_cos hq₁ k) (integrableOn_mul_cos hq₂ k)]
  rw [hsub]
  exact abs_grossFourierCoeff_le (hq₁.sub hq₂) k

/-- Gross's conformal map `G(z) = ∑'_{k ≥ 1} a_k z^k` on the unit disc, encoded by a quantile
function `q`. -/
def grossMap (q : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, (grossFourierCoeff q (k + 1) : ℂ) * z ^ (k + 1)

/-- Unfolding lemma for `grossMap`. -/
lemma grossMap_def (q : ℝ → ℝ) (z : ℂ) :
    grossMap q z = ∑' k : ℕ, (grossFourierCoeff q (k + 1) : ℂ) * z ^ (k + 1) :=
  rfl

/-- Gross's `μ`-domain `U = G(𝔻)` as the image of the open unit disc `Metric.ball (0 : ℂ) 1`
under `grossMap q`. -/
def grossDomain (q : ℝ → ℝ) : Set ℂ :=
  grossMap q '' Metric.ball (0 : ℂ) 1

/-- Unfolding lemma for `grossDomain`. -/
lemma grossDomain_def (q : ℝ → ℝ) :
    grossDomain q = grossMap q '' Metric.ball (0 : ℂ) 1 :=
  rfl

/-- Gross's power series maps the origin to the origin (`G(0) = 0`). -/
@[simp]
theorem grossMap_zero (q : ℝ → ℝ) : grossMap q 0 = 0 := by
  simp [grossMap_def]

/-- Norm summability of the series defining `grossMap q z` for `‖z‖ < 1` when `q ∈ L¹(0, 1)`. -/
theorem summable_norm_grossMap_term {q : ℝ → ℝ} (hq : IntegrableOn q (Ioo (0 : ℝ) 1))
    {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun k : ℕ ↦ ‖(grossFourierCoeff q (k + 1) : ℂ) * z ^ (k + 1)‖) := by
  set C : ℝ := 2 * ∫ u in Ioo (0 : ℝ) 1, |q u|
  have hgeom : Summable (fun k : ℕ ↦ C * ‖z‖ ^ (k + 1)) :=
    ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left ‖z‖
      |>.congr fun k ↦ by ring).mul_left C
  refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  exact mul_le_mul_of_nonneg_right (abs_grossFourierCoeff_le hq (k + 1))
    (pow_nonneg (norm_nonneg z) _)

/-- Gross's map `grossMap q` is complex differentiable (holomorphic) on the open unit disc
`Metric.ball (0 : ℂ) 1` whenever `q ∈ L¹(0, 1)`. -/
theorem differentiableOn_grossMap {q : ℝ → ℝ} (hq : IntegrableOn q (Ioo (0 : ℝ) 1)) :
    DifferentiableOn ℂ (grossMap q) (Metric.ball (0 : ℂ) 1) := by
  intro z₀ hz₀
  obtain ⟨r, hzr, hr1⟩ := exists_between (Metric.mem_ball.mp hz₀)
  rw [dist_zero_right] at hzr
  have hrpos : 0 < r := (norm_nonneg z₀).trans_lt hzr
  set C : ℝ := 2 * ∫ u in Ioo (0 : ℝ) 1, |q u|
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ abs_nonneg _)
  have hmaj : Summable (fun k : ℕ ↦ C * r ^ (k + 1)) :=
    ((summable_geometric_of_lt_one hrpos.le hr1).mul_left r
      |>.congr fun k ↦ by ring).mul_left C
  have hunif : TendstoUniformlyOn
      (fun n : ℕ ↦ fun z : ℂ ↦
        ∑ k ∈ Finset.range n, (grossFourierCoeff q (k + 1) : ℂ) * z ^ (k + 1))
      (grossMap q) atTop (Metric.ball (0 : ℂ) r) := by
    refine tendstoUniformlyOn_tsum_nat hmaj fun k z hz ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    exact mul_le_mul (abs_grossFourierCoeff_le hq (k + 1))
      (pow_le_pow_left₀ (norm_nonneg z) hz.le _) (pow_nonneg (norm_nonneg z) _) hC
  have hdiff : DifferentiableOn ℂ (grossMap q) (Metric.ball (0 : ℂ) r) := by
    refine hunif.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun n z _ ↦ ?_) Metric.isOpen_ball
    exact DifferentiableAt.differentiableWithinAt
      (DifferentiableAt.fun_sum fun k _ ↦ ((differentiableAt_id.pow (k + 1)).const_mul _))
  have hz₀_r : z₀ ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hzr
  exact (hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hz₀_r)).differentiableWithinAt

/-! ### Theorem 3 & Theorem 5: Compactly uniform convergence of `G_n` to `G` -/

/-- Geometric error bound on `Metric.closedBall (0 : ℂ) r` (`0 ≤ r < 1`):
`‖G₁(z) - G₂(z)‖ ≤ (2 r / (1 - r)) ‖q₁ - q₂‖_{L¹(0, 1)}` (Theorem 3 proof, `arXiv:2504.21531`). -/
theorem norm_grossMap_sub_le {q₁ q₂ : ℝ → ℝ}
    (hq₁ : IntegrableOn q₁ (Ioo (0 : ℝ) 1)) (hq₂ : IntegrableOn q₂ (Ioo (0 : ℝ) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) r) :
    ‖grossMap q₁ z - grossMap q₂ z‖ ≤
      (2 * r / (1 - r)) * ∫ u in Ioo (0 : ℝ) 1, |q₁ u - q₂ u| := by
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hz1 : ‖z‖ < 1 := hz.trans_lt hr1
  have hs1 : Summable (fun k : ℕ ↦ (grossFourierCoeff q₁ (k + 1) : ℂ) * z ^ (k + 1)) :=
    (summable_norm_grossMap_term hq₁ hz1).of_norm
  have hs2 : Summable (fun k : ℕ ↦ (grossFourierCoeff q₂ (k + 1) : ℂ) * z ^ (k + 1)) :=
    (summable_norm_grossMap_term hq₂ hz1).of_norm
  set D : ℝ := 2 * ∫ u in Ioo (0 : ℝ) 1, |q₁ u - q₂ u|
  have hD : 0 ≤ D := mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ abs_nonneg _)
  have hmaj : Summable (fun k : ℕ ↦ D * r ^ (k + 1)) :=
    ((summable_geometric_of_lt_one hr0 hr1).mul_left r |>.congr fun k ↦ by ring).mul_left D
  have hs_diff : Summable (fun k : ℕ ↦
      ‖((grossFourierCoeff q₁ (k + 1) - grossFourierCoeff q₂ (k + 1) : ℝ) : ℂ) *
        z ^ (k + 1)‖) := by
    refine hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    exact mul_le_mul (abs_grossFourierCoeff_sub_le hq₁ hq₂ (k + 1))
      (pow_le_pow_left₀ (norm_nonneg z) hz _) (pow_nonneg (norm_nonneg z) _) hD
  have hdiff_eq :
      grossMap q₁ z - grossMap q₂ z =
        ∑' k : ℕ, ((grossFourierCoeff q₁ (k + 1) - grossFourierCoeff q₂ (k + 1) : ℝ) : ℂ) *
          z ^ (k + 1) := by
    rw [grossMap_def, grossMap_def, ← hs1.tsum_sub hs2]
    congr 1 with k
    push_cast
    ring
  rw [hdiff_eq]
  calc
    ‖∑' k : ℕ, ((grossFourierCoeff q₁ (k + 1) - grossFourierCoeff q₂ (k + 1) : ℝ) : ℂ) *
        z ^ (k + 1)‖
        ≤ ∑' k : ℕ, ‖((grossFourierCoeff q₁ (k + 1) - grossFourierCoeff q₂ (k + 1) : ℝ) : ℂ) *
            z ^ (k + 1)‖ :=
          norm_tsum_le_tsum_norm hs_diff
    _ ≤ ∑' k : ℕ, D * r ^ (k + 1) := by
          refine hs_diff.tsum_le_tsum (fun k ↦ ?_) hmaj
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
          exact mul_le_mul (abs_grossFourierCoeff_sub_le hq₁ hq₂ (k + 1))
            (pow_le_pow_left₀ (norm_nonneg z) hz _) (pow_nonneg (norm_nonneg z) _) hD
    _ = D * (r * (1 - r)⁻¹) := by
          have hshift : (fun k : ℕ ↦ D * r ^ (k + 1)) = fun k : ℕ ↦ (D * r) * r ^ k := by
            ext k; ring
          rw [hshift, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
          ring
    _ = (2 * r / (1 - r)) * ∫ u in Ioo (0 : ℝ) 1, |q₁ u - q₂ u| := by
          simp only [D, div_eq_mul_inv]
          ring

/-- **Theorem 3** (`\label{main theorem}` of `arXiv:2504.21531`): if `q_n → q` in `L¹(0, 1)`,
then `G_n → G` uniformly on every compact subset `K` of the open unit disc
`Metric.ball (0 : ℂ) 1`. -/
theorem tendstoUniformlyOn_grossMap {qs : ℕ → ℝ → ℝ} {q : ℝ → ℝ}
    (hqs : ∀ n, IntegrableOn (qs n) (Ioo (0 : ℝ) 1)) (hq : IntegrableOn q (Ioo (0 : ℝ) 1))
    (hL1 : Tendsto (fun n ↦ ∫ u in Ioo (0 : ℝ) 1, |qs n u - q u|) atTop (𝓝 0))
    {K : Set ℂ} (hK : IsCompact K) (hKsub : K ⊆ Metric.ball (0 : ℂ) 1) :
    TendstoUniformlyOn (fun n ↦ grossMap (qs n)) (grossMap q) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact Eventually.of_forall fun _ _ h ↦ False.elim h
  obtain ⟨zmax, hzmaxK, hzmax⟩ :=
    hK.exists_isMaxOn hKne (continuous_norm.continuousOn)
  have hzmax_lt : ‖zmax‖ < 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hKsub hzmaxK
  set r : ℝ := max (1 / 2) ‖zmax‖
  have hr0 : 0 ≤ r := le_trans (by norm_num) (le_max_left _ _)
  have hr1 : r < 1 := max_lt (by norm_num) hzmax_lt
  have hKball : K ⊆ Metric.closedBall (0 : ℂ) r := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hzmax hz).trans (le_max_right _ _)
  set C : ℝ := 2 * r / (1 - r)
  have hCpos : 0 < C := by
    have : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have : 0 < 1 - r := sub_pos.mpr hr1
    positivity
  have hεC : 0 < ε / C := div_pos hε hCpos
  filter_upwards [(tendsto_order.1 hL1).2 (ε / C) hεC] with n hn z hz
  rw [dist_comm, dist_eq_norm]
  calc
    ‖grossMap (qs n) z - grossMap q z‖
        ≤ C * ∫ u in Ioo (0 : ℝ) 1, |qs n u - q u| :=
          norm_grossMap_sub_le (hqs n) hq hr0 hr1 (hKball hz)
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hn hCpos
    _ = ε := mul_div_cancel₀ ε hCpos.ne'

/-- **Theorem 5** (`\label{bounded quantile}` of `arXiv:2504.21531`): if `μ_n ⇒ μ` and the
quantile sequence `(q_n)` is uniformly bounded on `(0, 1)`, then `G_n → G` uniformly on every
compact subset `K` of the open unit disc `Metric.ball (0 : ℂ) 1`. -/
theorem tendstoUniformlyOn_grossMap_of_bdd
    (μs : ℕ → Measure ℝ) (μ : Measure ℝ) (hw : WeaklyConvergesTo μs μ)
    {M : ℝ} (hbdd : ∀ n : ℕ, ∀ u ∈ Ioo (0 : ℝ) 1, |(μs n).quantile u| ≤ M)
    {K : Set ℂ} (hK : IsCompact K) (hKsub : K ⊆ Metric.ball (0 : ℂ) 1) :
    TendstoUniformlyOn (fun n ↦ grossMap (μs n).quantile) (grossMap μ.quantile) atTop K := by
  have hqs : ∀ n, IntegrableOn (μs n).quantile (Ioo (0 : ℝ) 1) := by
    intro n
    refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := M)).mono'
      (Measure.measurable_quantile (μs n)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    simpa [Real.norm_eq_abs] using hbdd n u hu
  have hq : IntegrableOn μ.quantile (Ioo (0 : ℝ) 1) := by
    refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := M)).mono'
      (Measure.measurable_quantile μ).aestronglyMeasurable ?_
    filter_upwards [tendsto_quantile_ae_of_weaklyConvergesTo μs μ hw,
      ae_restrict_mem measurableSet_Ioo] with u hu huIoo
    have hmem := isClosed_Icc.mem_of_tendsto hu
      (Eventually.of_forall fun n ↦ abs_le.mp (hbdd n u huIoo))
    simpa [Real.norm_eq_abs] using abs_le.mpr hmem
  exact tendstoUniformlyOn_grossMap hqs hq
    (tendsto_integral_abs_quantile_sub_of_bdd μs μ hw hbdd) hK hKsub

/-! ### Lemma 20: Affine scaling of quantiles and Gross domains -/

private lemma setIntegral_cos_nat_mul_pi_Ioo {k : ℕ} (hk : 1 ≤ k) :
    ∫ u in Ioo (0 : ℝ) 1, Real.cos ((k : ℝ) * Real.pi * u) = 0 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Real.sin ((k : ℝ) * Real.pi * t) / ((k : ℝ) * Real.pi))
        (Real.cos ((k : ℝ) * Real.pi * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ ↦ (k : ℝ) * Real.pi * t) ((k : ℝ) * Real.pi) u := by
      simpa using (hasDerivAt_id u).const_mul ((k : ℝ) * Real.pi)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin ((k : ℝ) * Real.pi * t))
        (Real.cos ((k : ℝ) * Real.pi * u) * ((k : ℝ) * Real.pi)) u :=
      (Real.hasDerivAt_sin _).comp u h1
    convert h2.div_const ((k : ℝ) * Real.pi) using 1
    field_simp [hk0, hpi0]
  have hcont : Continuous (fun x : ℝ ↦ Real.cos ((k : ℝ) * Real.pi * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  simp [Real.sin_nat_mul_pi]

/-- **Lemma 20 (Fourier coefficients)**: for `k ≥ 1`, an affine transformation
`q̃ = α q + β` scales the `k`-th cosine Fourier coefficient by `α` (`a_k(α q + β) = α a_k(q)`). -/
theorem grossFourierCoeff_affine {q : ℝ → ℝ} (hq : IntegrableOn q (Ioo (0 : ℝ) 1))
    (α β : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    grossFourierCoeff (fun u ↦ α * q u + β) k = α * grossFourierCoeff q k := by
  have h1 : IntegrableOn (fun u ↦ α * (q u * Real.cos ((k : ℝ) * Real.pi * u))) (Ioo (0 : ℝ) 1) :=
    (integrableOn_mul_cos hq k).const_mul α
  have h2 : IntegrableOn (fun u ↦ β * Real.cos ((k : ℝ) * Real.pi * u)) (Ioo (0 : ℝ) 1) := by
    have hcont : Continuous (fun u : ℝ ↦ β * Real.cos ((k : ℝ) * Real.pi * u)) :=
      continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    exact (hcont.integrableOn_Ioc).congr_set_ae Ioo_ae_eq_Ioc
  have hrewrite :
      (fun u ↦ (α * q u + β) * Real.cos ((k : ℝ) * Real.pi * u)) =
        fun u ↦ α * (q u * Real.cos ((k : ℝ) * Real.pi * u)) +
          β * Real.cos ((k : ℝ) * Real.pi * u) := by
    ext u; ring
  rw [grossFourierCoeff_def, hrewrite, integral_add h1 h2, integral_const_mul, integral_const_mul,
    setIntegral_cos_nat_mul_pi_Ioo hk, mul_zero, add_zero, grossFourierCoeff_def]
  ring

/-- **Lemma 20 (Gross dashed power series)**: for `q̃ = α q + β`, Gross's dashed power series
satisfies `G_{α q + β}(z) = α G_q(z)` for every `z : ℂ`. -/
theorem grossMap_affine {q : ℝ → ℝ} (hq : IntegrableOn q (Ioo (0 : ℝ) 1))
    (α β : ℝ) (z : ℂ) :
    grossMap (fun u ↦ α * q u + β) z = (α : ℂ) * grossMap q z := by
  simp only [grossMap_def]
  have hterm :
      (fun k : ℕ ↦ (grossFourierCoeff (fun u ↦ α * q u + β) (k + 1) : ℂ) * z ^ (k + 1)) =
        fun k : ℕ ↦ (α : ℂ) * ((grossFourierCoeff q (k + 1) : ℂ) * z ^ (k + 1)) := by
    ext k
    rw [grossFourierCoeff_affine hq α β (by omega)]
    push_cast
    ring
  rw [hterm, tsum_mul_left]

/-- **Lemma 20 (Gross dashed domain)**: for `q̃ = α q + β`, Gross's dashed domain `G(𝔻)` scales
by `α`: `grossDomain (α q + β) = ((α : ℂ) * ·) '' grossDomain q`. -/
theorem grossDomain_affine {q : ℝ → ℝ} (hq : IntegrableOn q (Ioo (0 : ℝ) 1)) (α β : ℝ) :
    grossDomain (fun u ↦ α * q u + β) = ((α : ℂ) * ·) '' grossDomain q := by
  ext w
  simp only [grossDomain_def, mem_image, Metric.mem_ball]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨grossMap q z, ⟨z, hz, rfl⟩, (grossMap_affine hq α β z).symm⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, grossMap_affine hq α β z⟩

/-- Gross's full Fourier series including the `k = 0` mean term `a_0(q) = ∫_{(0, 1)} q(u) du`:
`G^{full}_q(z) = a_0(q) + G_q(z)`. -/
def grossMapWithMean (q : ℝ → ℝ) (z : ℂ) : ℂ :=
  ((∫ u in Ioo (0 : ℝ) 1, q u : ℝ) : ℂ) + grossMap q z

/-- Unfolding lemma for `grossMapWithMean`. -/
lemma grossMapWithMean_def (q : ℝ → ℝ) (z : ℂ) :
    grossMapWithMean q z = ((∫ u in Ioo (0 : ℝ) 1, q u : ℝ) : ℂ) + grossMap q z :=
  rfl

/-- Gross's domain including the `k = 0` mean term `a_0(q) = ∫_{(0, 1)} q(u) du`. -/
def grossDomainWithMean (q : ℝ → ℝ) : Set ℂ :=
  grossMapWithMean q '' Metric.ball (0 : ℂ) 1

/-- Unfolding lemma for `grossDomainWithMean`. -/
lemma grossDomainWithMean_def (q : ℝ → ℝ) :
    grossDomainWithMean q = grossMapWithMean q '' Metric.ball (0 : ℂ) 1 :=
  rfl

/-- When the mean term `a_0 = ∫_{(0, 1)} q` is included, `q̃ = α q + β` transforms the map by
both dilation `α` and translation `β`: `G^{full}_{α q + β}(z) = α G^{full}_q(z) + β`. -/
theorem grossMapWithMean_affine {q : ℝ → ℝ} (hq : IntegrableOn q (Ioo (0 : ℝ) 1))
    (α β : ℝ) (z : ℂ) :
    grossMapWithMean (fun u ↦ α * q u + β) z =
      (α : ℂ) * grossMapWithMean q z + (β : ℂ) := by
  have hconst : IntegrableOn (fun _ : ℝ ↦ β) (Ioo (0 : ℝ) 1) :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hmean :
      ∫ u in Ioo (0 : ℝ) 1, (α * q u + β) = α * (∫ u in Ioo (0 : ℝ) 1, q u) + β := by
    rw [integral_add (hq.const_mul α) hconst, integral_const_mul, setIntegral_const]
    simp [Measure.real]
  simp only [grossMapWithMean_def, hmean, grossMap_affine hq α β z]
  push_cast
  ring

/-- **Lemma 20 (repaired with mean term)**: for `q̃ = α q + β`,
`grossDomainWithMean (α q + β) = (fun w ↦ α * w + β) '' grossDomainWithMean q`. -/
theorem grossDomainWithMean_affine {q : ℝ → ℝ} (hq : IntegrableOn q (Ioo (0 : ℝ) 1)) (α β : ℝ) :
    grossDomainWithMean (fun u ↦ α * q u + β) =
      (fun w : ℂ ↦ (α : ℂ) * w + (β : ℂ)) '' grossDomainWithMean q := by
  ext w
  simp only [grossDomainWithMean_def, mem_image, Metric.mem_ball]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨grossMapWithMean q z, ⟨z, hz, rfl⟩, (grossMapWithMean_affine hq α β z).symm⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, grossMapWithMean_affine hq α β z⟩

/-- Counterexample for Lemma 20 with the dashed series `G(z) = ∑_{k ≥ 1} a_k z^k`: for `q = 0`
(the quantile of `δ_0`, a centered probability measure with all moments finite) and `β = 1`,
`grossDomain (q + 1) = {0}` whereas translating `grossDomain q = {0}` by `+ 1` gives `{1}`. -/
theorem erratum_lemma20_dashed_shift_ne :
    grossDomain (fun _ : ℝ ↦ (1 : ℝ)) ≠
      (fun w : ℂ ↦ w + (1 : ℂ)) '' grossDomain (fun _ : ℝ ↦ (0 : ℝ)) := by
  have h0_int : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Ioo (0 : ℝ) 1) :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hzero : ∀ z : ℂ, grossMap (fun _ : ℝ ↦ (0 : ℝ)) z = 0 := by
    intro z
    simp [grossMap_def, grossFourierCoeff_def]
  have hdom0 : grossDomain (fun _ : ℝ ↦ (0 : ℝ)) = {0} := by
    ext w
    simp only [grossDomain_def, mem_image, Metric.mem_ball, dist_zero_right, mem_singleton_iff,
      hzero]
    constructor
    · rintro ⟨_, _, rfl⟩; rfl
    · rintro rfl; exact ⟨0, by norm_num, rfl⟩
  have hdom1 : grossDomain (fun _ : ℝ ↦ (1 : ℝ)) = {0} := by
    have hfun : (fun _ : ℝ ↦ (1 : ℝ)) = fun u ↦ 1 * (0 : ℝ) + 1 := by ext; norm_num
    rw [hfun, grossDomain_affine h0_int 1 1, hdom0]
    simp
  rw [hdom1, hdom0]
  simp

/-- Exact range normalization (Section 3, eq. `\widetilde{q}`): for `a < b`, `(q u - a) / (b - a)`
lies in `(0, 1)` if and only if `q u ∈ (a, b)`, with inverse `q u = (b - a) * q̃ u + a`. -/
theorem range_affine_normalize_Ioo {a b x : ℝ} (hab : a < b) :
    (x - a) / (b - a) ∈ Ioo (0 : ℝ) 1 ↔ x ∈ Ioo a b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  simp only [mem_Ioo, div_pos_iff_of_pos_right hba, div_lt_one hba]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Counterexample for the Section 3 normalization formula `\widetilde{q} = q / (b - a) - a`
(line 788): for centered support `(a, b) = (-1, 1)` (`a < 0 < b`) and `x = 1 / 2 ∈ (-1, 1)`,
`x / (b - a) - a = 5 / 4 ∉ (0, 1)` and `(b - a) * (x / (b - a) - a) + a ≠ x`. -/
theorem erratum_lemma20_normalize_out_of_range :
    let a : ℝ := -1
    let b : ℝ := 1
    let x : ℝ := 1 / 2
    x ∈ Ioo a b ∧ x / (b - a) - a ∉ Ioo (0 : ℝ) 1 ∧
      (b - a) * (x / (b - a) - a) + a ≠ x := by
  norm_num

end Papers.arxiv_2504_21531
