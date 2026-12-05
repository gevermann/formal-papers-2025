module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan B. Hill, "Symmetrization for high
   dimensional dependent random variables", arXiv:2506.00547v1, https://arxiv.org/abs/2506.00547v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.BoundedMomentsMGF
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2506_00547.Concentration
public import Papers.arxiv_2506_00547.Defs
public import Papers.arxiv_2506_00547.UnboundedSymmetrization

import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.SubGaussian

/-!
# Conditional Hoeffding Bound and Maximal Moment Inequality

Conditional Hoeffding $q$-th moment bound for block-multiplied partial sums, Theorem 3.1
(`\label{th:max_mom}`), Corollary 3.2 (`\label{cor:max_mom}`), and Remarks 3.1–3.2 for
high-dimensional dependent random vectors (`arXiv:2506.00547v1`).

## Main declarations

- `hoeffdingMaxMomentConst`, `condHoeffdingBound`, `deterministic_hoeffding_max_moment`,
  `cond_hoeffding_max_moment`: conditional Hoeffding $q$-th moment inequality
  (`\label{sec:max_mom}`).
- `maxCoordLpNorm`, `maximal_moment_bound_general`, `maximal_moment_bound_case_a`,
  `maximal_moment_bound_case_b_of_const`, `maximal_moment_bound_case_b`: Theorem 3.1
  (`\label{th:max_mom}`) general, $\mathcal{L}_{qr}$-bounded, and stretched-exponential
  maximal moment inequalities.
- `cor_maximal_moment_rem_case_a`, `cor_maximal_moment_rem_case_b`,
  `remark31_lp_dimension_bound`, `remark32_subexp_rate`: Corollary 3.2 (`\label{cor:max_mom}`)
  tail rates and Remarks 3.1–3.2.

## Source correspondence

`symm_convex_dep_v12.tex`: Section 3 (`\label{sec:max_mom}`),
Theorem 3.1 (`\label{th:max_mom}`), Corollary 3.2 (`\label{cor:max_mom}`), and Remarks 3.1–3.2.

## Formalization notes

See `Papers/arxiv_2506_00547/Errata.lean` and `README.md#formalization-notes` for the
$q$-dependent constant $C_{\mathrm{Hoeff}}(q)$ in the conditional Hoeffding bound, the absence
of $n^{-q/2}$ in $\mathcal{R}_{n,1}'$, and the $2^{q-1}$ / remainder factors in Theorem 3.1 and
Corollary 3.2.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Asymptotics
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2506_00547

private lemma sup'_nn {p : ℕ} [NeZero p] {f : Fin p → ℝ} (hf : 0 ≤ f ⟨0, NeZero.pos p⟩) :
    0 ≤ Finset.sup' Finset.univ Finset.univ_nonempty f :=
  hf.trans (Finset.le_sup' f (Finset.mem_univ _))
private lemma rpow_eq_mul_sub_one {a : ℝ} (ha : 0 < a) (q : ℝ) : a ^ q = a * a ^ (q - 1) := by
  conv_lhs => rw [show q = 1 + (q - 1) by ring, Real.rpow_add ha, Real.rpow_one]
private lemma continuous_sup' {p : ℕ} [NeZero p] :
    Continuous (fun v : Fin p → ℝ ↦ Finset.sup' Finset.univ Finset.univ_nonempty v) :=
  Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ continuous_apply i
private lemma aemeasurable_cma {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℕ}
    [NeZero p] {X : Fin p → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) μ) :
    AEMeasurable (fun ω ↦ coordMaxAbs (fun i ↦ X i ω)) μ :=
  (continuous_sup'.measurable.comp (continuous_pi fun i ↦ continuous_abs.comp
    (continuous_apply i)).measurable).comp_aemeasurable (aemeasurable_pi_iff.mpr hX)

/-! ### 1. Conditional Hoeffding $q$-th Moment Inequality -/

section ConditionalHoeffding

/-- $q$-dependent prefactor $C_{\mathrm{Hoeff}}(q)$ in the conditional Hoeffding $q$-th moment
inequality (`\label{sec:max_mom}`). -/
@[expose] def hoeffdingMaxMomentConst (q : ℝ) : ℝ :=
  1 + 2 ^ (q - 1) * (q * Real.sqrt (Real.pi / (4 * Real.log 2)) +
    (2 / Real.log 2) ^ (q / 2) * ProbabilityTheory.hoeffdingMomentConst q)

/-- Definitional unfolding of `hoeffdingMaxMomentConst`. -/
lemma hoeffdingMaxMomentConst_def (q : ℝ) :
    hoeffdingMaxMomentConst q = 1 + 2 ^ (q - 1) * (q * Real.sqrt (Real.pi / (4 * Real.log 2)) +
      (2 / Real.log 2) ^ (q / 2) * ProbabilityTheory.hoeffdingMomentConst q) := rfl

/-- Positivity of `hoeffdingMaxMomentConst q` for all $q \ge 1$. -/
lemma hoeffdingMaxMomentConst_pos {q : ℝ} (hq : 1 ≤ q) : 0 < hoeffdingMaxMomentConst q := by
  rw [hoeffdingMaxMomentConst_def]
  have := Real.log_pos one_lt_two; have := ProbabilityTheory.hoeffdingMomentConst_pos q
  positivity

/-- Nonnegativity of `hoeffdingMaxMomentConst q` for all $q \ge 1$. -/
lemma hoeffdingMaxMomentConst_nonneg {q : ℝ} (hq : 1 ≤ q) : 0 ≤ hoeffdingMaxMomentConst q :=
  (hoeffdingMaxMomentConst_pos hq).le

/-- Conditional Hoeffding $q$-th moment upper bound
$C_{\mathrm{Hoeff}}(q)\, 2^{q/2} c^q (\ln(2p)/n)^{q/2}
\mathbb{E}[\max_i (n^{-1} \sum_l \mathcal{S}_{n,l}^2(i))^{q/2}]$. -/
@[expose] def condHoeffdingBound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N b p : ℕ} [NeZero p] (x : Fin p → Fin (N * b) → Ω → ℝ) (q c : ℝ) : ℝ :=
  hoeffdingMaxMomentConst q * 2 ^ (q / 2) * c ^ q *
    (Real.log (2 * (p : ℝ)) / ((N * b : ℕ) : ℝ)) ^ (q / 2) * ∫ ω, (Finset.sup' Finset.univ
      Finset.univ_nonempty (fun i : Fin p ↦ ((N * b : ℕ) : ℝ)⁻¹ * ∑ l : Fin N,
        (blockSum x l i ω) ^ 2)) ^ (q / 2) ∂μ

/-- Definitional unfolding of `condHoeffdingBound`. -/
lemma condHoeffdingBound_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N b p : ℕ} [NeZero p] (x : Fin p → Fin (N * b) → Ω → ℝ) (q c : ℝ) :
    condHoeffdingBound μ x q c = hoeffdingMaxMomentConst q * 2 ^ (q / 2) * c ^ q *
      (Real.log (2 * (p : ℝ)) / ((N * b : ℕ) : ℝ)) ^ (q / 2) * ∫ ω, (Finset.sup' Finset.univ
        Finset.univ_nonempty (fun i : Fin p ↦ ((N * b : ℕ) : ℝ)⁻¹ * ∑ l : Fin N,
          (blockSum x l i ω) ^ 2)) ^ (q / 2) ∂μ := rfl

private lemma hasSubgaussianMGF_block_avg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N b p : ℕ} [NeZero p] {c : ℝ} (hc : 0 ≤ c)
    (s : Fin N → Fin p → ℝ) {ε : Fin N → Ω → ℝ} (hε_i : iIndepFun ε μ)
    (hε_m : ∀ l, AEMeasurable (ε l) μ) (hε_0 : ∀ l, ∫ ω, ε l ω ∂μ = 0)
    (hε_b : ∀ l, ∀ᵐ ω ∂μ, |ε l ω| ≤ c) :
    let M₂ := Finset.sup' Finset.univ Finset.univ_nonempty
      (fun i : Fin p ↦ ((N * b : ℕ) : ℝ)⁻¹ * ∑ l : Fin N, (s l i) ^ 2)
    ∀ i : Fin p, HasSubgaussianMGF (fun ω ↦ ((N * b : ℕ) : ℝ)⁻¹ * ∑ l : Fin N, ε l ω * s l i)
      (Real.toNNReal (c ^ 2 * ((N * b : ℕ) : ℝ)⁻¹ * M₂)) μ := by
  intro M₂ i; have hM₂ : 0 ≤ M₂ := sup'_nn (by positivity)
  have hε_sub : ∀ l, HasSubgaussianMGF (ε l) (Real.toNNReal (c ^ 2)) μ := fun l ↦ by
    convert hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hε_m l)
      (by filter_upwards [hε_b l] with ω hω using abs_le.mp hω) (hε_0 l)
    ext; simp [Real.coe_toNNReal _ (sq_nonneg c), sub_neg_eq_add, ← two_mul, abs_of_nonneg hc]
  let a : Fin N → ℝ := fun l ↦ ((N * b : ℕ) : ℝ)⁻¹ * s l i
  refine ((HasSubgaussianMGF.sum_of_iIndepFun (hε_i.comp (fun l r ↦ a l * r) fun _ ↦
      measurable_const.mul measurable_id) (c := fun l ↦ NNReal.mk ((a l) ^ 2)
      (sq_nonneg (a l)) * Real.toNNReal (c ^ 2)) (s := Finset.univ) fun l _ ↦
      (hε_sub l).const_mul (a l)).mono ?_).congr (Filter.Eventually.of_forall fun ω ↦ by
    simp only [a, Finset.mul_sum, Function.comp]; exact Finset.sum_congr rfl fun l _ ↦ by ring)
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (sq_nonneg c),
    Real.coe_toNNReal _ (by positivity : 0 ≤ c ^ 2 * ((N * b : ℕ) : ℝ)⁻¹ * M₂),
    show ∑ l : Fin N, (a l) ^ 2 * c ^ 2 = c ^ 2 * ((N * b : ℕ) : ℝ)⁻¹ * (((N * b : ℕ) : ℝ)⁻¹ *
      ∑ l : Fin N, (s l i) ^ 2) by simp [a, mul_pow, ← Finset.sum_mul, ← Finset.mul_sum]; ring]
  exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j : Fin p ↦
    ((N * b : ℕ) : ℝ)⁻¹ * ∑ l : Fin N, (s l j) ^ 2) (Finset.mem_univ i)) (by positivity)

private lemma hoeffding_prefactor_le {q : ℝ} (hq : 1 ≤ q) :
    2⁻¹ * (2 ^ (-q / 2) * q * Real.Gamma (q / 2)) ≤ ProbabilityTheory.hoeffdingMomentConst q := by
  rcases eq_or_lt_of_le hq with rfl | hgt
  · rw [ProbabilityTheory.hoeffdingMomentConst_one,
      show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by norm_num, Real.Gamma_one_half_eq, mul_one]
    have := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num : (-(1 / 2 : ℝ)) ≤ 0)
    have : Real.sqrt Real.pi ≤ 2 := (Real.sqrt_le_sqrt Real.pi_lt_four.le).trans_eq
      (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two])
    nlinarith [Real.rpow_nonneg zero_le_two (-(1 / 2 : ℝ)), Real.sqrt_nonneg Real.pi]
  · rw [ProbabilityTheory.hoeffdingMomentConst_of_one_lt hgt]
    have := Real.Gamma_pos_of_pos (half_pos (zero_lt_one.trans hgt))
    exact mul_le_of_le_one_left (by positivity) (by norm_num)

private lemma lintegral_hoeffding_max_moment_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N b p : ℕ} [NeZero p] {q c : ℝ}
    (hq : 1 ≤ q) (hc : 0 ≤ c) (s : Fin N → Fin p → ℝ) {ε : Fin N → Ω → ℝ}
    (hε_indep : iIndepFun ε μ) (hε_meas : ∀ l, AEMeasurable (ε l) μ)
    (hε_mean : ∀ l, ∫ ω, ε l ω ∂μ = 0) (hε_bound : ∀ l, ∀ᵐ ω ∂μ, |ε l ω| ≤ c) :
    let M₂ := Finset.sup' Finset.univ Finset.univ_nonempty
      (fun i : Fin p ↦ ((N * b : ℕ) : ℝ)⁻¹ * ∑ l : Fin N, (s l i) ^ 2)
    ∫⁻ ω, ENNReal.ofReal ((coordMaxAbs (fun i : Fin p ↦
        ((N * b : ℕ) : ℝ)⁻¹ * ∑ l : Fin N, ε l ω * s l i)) ^ q) ∂μ ≤
      ENNReal.ofReal (hoeffdingMaxMomentConst q * 2 ^ (q / 2) * c ^ q *
        (Real.log (2 * (p : ℝ)) / ((N * b : ℕ) : ℝ)) ^ (q / 2) * M₂ ^ (q / 2)) := by
  intro M₂; have hq_pos := zero_lt_one.trans_le hq
  have hM₂_nn : 0 ≤ M₂ := sup'_nn (by positivity)
  let Z : Fin p → Ω → ℝ := fun i ω ↦ ((N * b : ℕ) : ℝ)⁻¹ * ∑ l : Fin N, ε l ω * s l i
  let v₀ : ℝ≥0 := Real.toNNReal (c ^ 2 * ((N * b : ℕ) : ℝ)⁻¹ * M₂)
  have hZ_sub := hasSubgaussianMGF_block_avg (b := b) hc s hε_indep hε_meas hε_mean hε_bound
  change ∀ i, HasSubgaussianMGF (Z i) v₀ μ at hZ_sub
  rcases eq_zero_or_pos v₀ with hv₀_zero | hv₀_pos
  · suffices h0 : ∀ᵐ ω ∂μ, ENNReal.ofReal ((coordMaxAbs fun i ↦ Z i ω) ^ q) = 0 from
      ((lintegral_congr_ae h0).trans lintegral_zero).le.trans bot_le
    filter_upwards [(ae_ball_iff Finset.univ.countable_toSet).mpr fun i _ ↦
      (hv₀_zero ▸ hZ_sub i).ae_eq_zero_of_hasSubgaussianMGF_zero] with ω hω
    have hcma : coordMaxAbs (fun i ↦ Z i ω) = 0 := le_antisymm
      ((coordMaxAbs_le_iff _ _).mpr fun i ↦ by simp [hω i (Finset.mem_univ i)])
      (coordMaxAbs_nonneg _)
    simp [hcma, Real.zero_rpow hq_pos.ne']
  have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr (NeZero.pos p)
  have hlog2p : 0 < Real.log (2 * p) := Real.log_pos (by linarith)
  let r₀ : ℝ := Real.sqrt (2 * (v₀ : ℝ) * Real.log (2 * (p : ℝ)))
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (by positivity)
  have hr₀_rpow : r₀ ^ q = 2 ^ (q / 2) * c ^ q *
      (Real.log (2 * (p : ℝ)) / ((N * b : ℕ) : ℝ)) ^ (q / 2) * M₂ ^ (q / 2) := by
    dsimp only [r₀]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), one_div_mul_eq_div,
      Real.coe_toNNReal _ (by positivity), show 2 * (c ^ 2 * ((N * b : ℕ) : ℝ)⁻¹ * M₂) *
        Real.log (2 * (p : ℝ)) = 2 * c ^ 2 * (Real.log (2 * (p : ℝ)) /
        ((N * b : ℕ) : ℝ)) * M₂ by ring, Real.mul_rpow (by positivity) hM₂_nn,
      Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow zero_le_two (sq_nonneg c),
      ← Real.rpow_natCast c 2, ← Real.rpow_mul hc, Nat.cast_ofNat,
      show (2 : ℝ) * (q / 2) = q by ring]
  rw [lintegral_rpow_eq_lintegral_meas_le_mul μ (Filter.Eventually.of_forall fun _ ↦
      coordMaxAbs_nonneg _) (aemeasurable_cma fun i ↦ (hZ_sub i).aemeasurable) hq_pos,
    ← Set.Ioc_union_Ioi_eq_Ioi hr₀_pos.le,
    lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same, mul_add]
  let C_tail : ℝ := 2 ^ (q - 1) * (q * Real.sqrt (Real.pi / (4 * Real.log 2)) +
    (2 / Real.log 2) ^ (q / 2) * ProbabilityTheory.hoeffdingMomentConst q)
  refine (add_le_add (?_ : _ ≤ ENNReal.ofReal (r₀ ^ q))
    (?_ : _ ≤ ENNReal.ofReal (C_tail * r₀ ^ q))).trans_eq ?_
  · exact (mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Ioc fun _ _ ↦
        mul_le_of_le_one_left bot_le prob_le_one) zero_le).trans_eq <| by
      rw [← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le
          hr₀_pos.le).mp (intervalIntegral.intervalIntegrable_rpow (Or.inl (by linarith))))
          (ae_restrict_of_forall_mem measurableSet_Ioc fun _ hr ↦ Real.rpow_nonneg hr.1.le _),
        ← intervalIntegral.integral_of_le hr₀_pos.le, integral_rpow (Or.inl (by linarith)),
        show q - 1 + 1 = q by ring, Real.zero_rpow hq_pos.ne', sub_zero, div_eq_inv_mul,
        ← ENNReal.ofReal_mul hq_pos.le, mul_inv_cancel_left₀ hq_pos.ne']
  · let b₀ : ℝ := (2 * (v₀ : ℝ))⁻¹
    let g : ℝ → ℝ := fun u ↦ 2 ^ (q - 1) * (r₀ ^ (q - 1) * Real.exp (-b₀ * u ^ 2) +
      u ^ (q - 1) * Real.exp (-b₀ * u ^ 2))
    have htail : ∀ r ∈ Ioi r₀, μ {ω | r ≤ coordMaxAbs (fun i ↦ Z i ω)} *
        ENNReal.ofReal (r ^ (q - 1)) ≤ ENNReal.ofReal (g (r - r₀)) := fun r (hr : r₀ < r) ↦ by
      have htr : μ.real {ω | r ≤ coordMaxAbs (fun i ↦ Z i ω)} ≤
          Real.exp (-b₀ * (r - r₀) ^ 2) :=
        (measure_sup'_abs_ge_le_of_hasSubgaussianMGF (s := Finset.univ) Finset.univ_nonempty
          (fun i _ ↦ hZ_sub i) hv₀_pos (hr₀_pos.trans hr).le).trans <| by
          simp only [Finset.card_univ, Fintype.card_fin]
          rw [← Real.exp_log (by linarith : 0 < 2 * (p : ℝ)), ← Real.exp_add,
            show Real.log (2 * (p : ℝ)) = r₀ ^ 2 / (2 * (v₀ : ℝ)) by
              rw [Real.sq_sqrt (by positivity)]; field_simp]
          exact Real.exp_le_exp.mpr <| by
            dsimp [b₀]; rw [neg_mul, ← div_eq_inv_mul, ← add_div, ← neg_div,
              div_le_div_iff_of_pos_right (by positivity)]; nlinarith
      have hpow : r ^ (q - 1) ≤ 2 ^ (q - 1) * ((r - r₀) ^ (q - 1) + r₀ ^ (q - 1)) := by
        have hrm : r ≤ 2 * max (r - r₀) r₀ := by
          linarith [le_max_left (r - r₀) r₀, le_max_right (r - r₀) r₀]
        have hm : r ^ (q - 1) ≤ 2 ^ (q - 1) * (max (r - r₀) r₀) ^ (q - 1) :=
          (Real.rpow_le_rpow (hr₀_pos.trans hr).le hrm (by linarith)).trans_eq
            (Real.mul_rpow zero_le_two (le_max_of_le_right hr₀_pos.le))
        rcases le_total (r - r₀) r₀ with h | h <;>
          [rw [max_eq_right h] at hm; rw [max_eq_left h] at hm] <;>
          nlinarith [Real.rpow_nonneg (sub_nonneg.mpr hr.le) (q - 1),
            Real.rpow_nonneg hr₀_pos.le (q - 1), Real.rpow_nonneg zero_le_two (q - 1)]
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _),
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_le_ofReal <| (mul_le_mul htr hpow (Real.rpow_nonneg
        (hr₀_pos.trans hr).le _) (Real.exp_nonneg _)).trans_eq (by dsimp [g]; ring)
    have hg_i1 := (integrable_exp_neg_mul_sq (by positivity : 0 < b₀)).integrableOn (s := Ioi 0)
    have hg_i2 :=
      integrableOn_rpow_mul_exp_neg_mul_sq (by positivity : 0 < b₀) (by linarith : (-1 : ℝ) < q - 1)
    have h2v_bd : 2 * (v₀ : ℝ) ≤ r₀ ^ 2 / Real.log 2 := by
      rw [le_div_iff₀ (Real.log_pos one_lt_two), Real.sq_sqrt (by positivity)]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log zero_lt_two (by linarith)) (by positivity)
    have hI1_int : ∫ u in Ioi 0, Real.exp (-b₀ * u ^ 2) ≤
        Real.sqrt (Real.pi / (4 * Real.log 2)) * r₀ := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      rw [integral_gaussian_Ioi, show Real.pi / b₀ = Real.pi * (2 * (v₀ : ℝ)) by
          dsimp [b₀]; rw [div_inv_eq_mul], div_le_iff₀ zero_lt_two]
      calc Real.sqrt (Real.pi * (2 * (v₀ : ℝ)))
          ≤ Real.sqrt (Real.pi * (r₀ ^ 2 / Real.log 2)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h2v_bd Real.pi_pos.le)
        _ = Real.sqrt (Real.pi / (4 * Real.log 2) * r₀ ^ 2 * 2 ^ 2) := by
            congr 1; ring
        _ = Real.sqrt (Real.pi / (4 * Real.log 2)) * r₀ * 2 := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
              Real.sqrt_sq hr₀_pos.le, Real.sqrt_sq zero_le_two]
    have hI2 : q * ∫ u in Ioi 0, u ^ (q - 1) * Real.exp (-b₀ * u ^ 2) ≤
        (2 / Real.log 2) ^ (q / 2) * hoeffdingMomentConst q * r₀ ^ q := by
      rw [setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [← Real.rpow_two],
        integral_rpow_mul_exp_neg_mul_rpow two_pos (by linarith) (by positivity : 0 < b₀),
        show q - 1 + 1 = q by ring, neg_div, Real.rpow_neg (by positivity),
        Real.inv_rpow (by positivity), inv_inv]
      have h2v : (2 * (v₀ : ℝ)) ^ (q / 2) ≤ (2 / Real.log 2) ^ (q / 2) * 2 ^ (-q / 2) * r₀ ^ q := by
        have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
        calc (2 * (v₀ : ℝ)) ^ (q / 2)
            ≤ (r₀ ^ 2 / Real.log 2) ^ (q / 2) :=
              Real.rpow_le_rpow (by positivity) h2v_bd (by positivity)
          _ = (2 / Real.log 2 * 2⁻¹ * r₀ ^ 2) ^ (q / 2) := by congr 1; ring
          _ = (2 / Real.log 2) ^ (q / 2) * (2⁻¹) ^ (q / 2) * (r₀ ^ 2) ^ (q / 2) := by
              rw [Real.mul_rpow (by positivity) (sq_nonneg r₀),
                Real.mul_rpow (by positivity) (by positivity)]
          _ = (2 / Real.log 2) ^ (q / 2) * 2 ^ (-q / 2) * r₀ ^ q := by
              rw [Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_div,
                ← Real.rpow_natCast r₀ 2, ← Real.rpow_mul hr₀_pos.le, Nat.cast_ofNat,
                show (2 : ℝ) * (q / 2) = q by ring]
      refine ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        h2v (by positivity)) (Real.Gamma_pos_of_pos (half_pos hq_pos)).le) hq_pos.le).trans_eq
        (by ring)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hoeffding_prefactor_le hq) (by positivity)) (Real.rpow_nonneg hr₀_pos.le q))
    refine (mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Ioi htail)
      zero_le).trans ?_
    have hg_int : IntegrableOn g (Ioi 0) volume :=
      ((hg_i1.const_mul (r₀ ^ (q - 1))).add hg_i2).const_mul (2 ^ (q - 1))
    rw [← lintegral_indicator measurableSet_Ioi,
      show (Ioi r₀).indicator (fun r ↦ ENNReal.ofReal (g (r - r₀))) =
        fun u ↦ (Ioi (0 : ℝ)).indicator (fun y ↦ ENNReal.ofReal (g y)) (u + (-r₀)) by
        ext u; simp only [Set.indicator, mem_Ioi]; split_ifs <;> first | rfl | linarith,
      lintegral_add_right_eq_self, lintegral_indicator measurableSet_Ioi,
      ← ofReal_integral_eq_lintegral_ofReal hg_int
        (ae_restrict_of_forall_mem measurableSet_Ioi
          fun u (hu : 0 < u) ↦ by dsimp [g]; have := hu.le; positivity),
      ← ENNReal.ofReal_mul hq_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hI1 : q * (r₀ ^ (q - 1) * ∫ u in Ioi 0, Real.exp (-b₀ * u ^ 2)) ≤
        q * Real.sqrt (Real.pi / (4 * Real.log 2)) * r₀ ^ q :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI1_int
        (Real.rpow_nonneg hr₀_pos.le _)) hq_pos.le).trans_eq
        (by rw [rpow_eq_mul_sub_one hr₀_pos q]; ring)
    dsimp [g, C_tail]
    rw [integral_const_mul, integral_add (hg_i1.const_mul _) hg_i2, integral_const_mul]
    have h2q1 : 0 ≤ (2 : ℝ) ^ (q - 1) := Real.rpow_nonneg zero_le_two _
    calc q * (2 ^ (q - 1) * ((r₀ ^ (q - 1) * ∫ u in Ioi 0, Real.exp (-b₀ * u ^ 2)) +
            ∫ u in Ioi 0, u ^ (q - 1) * Real.exp (-b₀ * u ^ 2)))
        = 2 ^ (q - 1) * (q * (r₀ ^ (q - 1) * ∫ u in Ioi 0, Real.exp (-b₀ * u ^ 2)) +
            q * ∫ u in Ioi 0, u ^ (q - 1) * Real.exp (-b₀ * u ^ 2)) := by ring
      _ ≤ 2 ^ (q - 1) * (q * Real.sqrt (Real.pi / (4 * Real.log 2)) * r₀ ^ q +
            (2 / Real.log 2) ^ (q / 2) * hoeffdingMomentConst q * r₀ ^ q) :=
          mul_le_mul_of_nonneg_left (add_le_add hI1 hI2) h2q1
      _ = 2 ^ (q - 1) * (q * Real.sqrt (Real.pi / (4 * Real.log 2)) +
            (2 / Real.log 2) ^ (q / 2) * hoeffdingMomentConst q) * r₀ ^ q := by ring
  · have := hoeffdingMomentConst_nonneg q; have := Real.log_pos one_lt_two; dsimp [C_tail]
    rw [← ENNReal.ofReal_add (Real.rpow_nonneg hr₀_pos.le q) (by positivity),
      show r₀ ^ q + _ = hoeffdingMaxMomentConst q * r₀ ^ q by
        rw [hoeffdingMaxMomentConst_def]; ring, hr₀_rpow]
    congr 1; ring

/-- Deterministic conditional Hoeffding $q$-th moment inequality (`\label{sec:max_mom}`). -/
theorem deterministic_hoeffding_max_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N b p : ℕ} [NeZero p]
    {q c : ℝ} (hq : 1 ≤ q) (hc : 0 ≤ c) (s : Fin N → Fin p → ℝ) {ε : Fin N → Ω → ℝ}
    (hε_indep : iIndepFun ε μ) (hε_meas : ∀ l, AEMeasurable (ε l) μ)
    (hε_mean : ∀ l, ∫ ω, ε l ω ∂μ = 0) (hε_bound : ∀ l, ∀ᵐ ω ∂μ, |ε l ω| ≤ c) :
    let M₂ := Finset.sup' Finset.univ Finset.univ_nonempty
      (fun i : Fin p ↦ ((N * b : ℕ) : ℝ)⁻¹ * ∑ l : Fin N, (s l i) ^ 2)
    ∫ ω, (coordMaxAbs (fun i : Fin p ↦ ((N * b : ℕ) : ℝ)⁻¹ * ∑ l : Fin N, ε l ω * s l i)) ^ q ∂μ ≤
      hoeffdingMaxMomentConst q * 2 ^ (q / 2) * c ^ q *
        (Real.log (2 * (p : ℝ)) / ((N * b : ℕ) : ℝ)) ^ (q / 2) * M₂ ^ (q / 2) := by
  intro M₂
  have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * (p : ℝ) by
    have : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr (NeZero.pos p); linarith)
  have := hoeffdingMaxMomentConst_nonneg hq; have : 0 ≤ M₂ := sup'_nn (by positivity)
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦
      Real.rpow_nonneg (coordMaxAbs_nonneg _) q) ((aemeasurable_cma fun i ↦
      (Finset.aemeasurable_fun_sum Finset.univ fun l _ ↦
        (hε_meas l).mul_const (s l i)).const_mul _).pow_const q).aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (lintegral_hoeffding_max_moment_le hq hc s
    hε_indep hε_meas hε_mean hε_bound)).trans_eq (ENNReal.toReal_ofReal (by positivity))

/-- Conditional Hoeffding $q$-th moment inequality (`\label{sec:max_mom}`). -/
theorem cond_hoeffding_max_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N b p : ℕ} [NeZero p] {q c : ℝ}
    (hq : 1 ≤ q) (hc : 0 ≤ c) {x : Fin p → Fin (N * b) → Ω → ℝ}
    (hx_meas : ∀ i t, AEMeasurable (x i t) μ) {ε : Fin N → Ω → ℝ}
    (hε_meas : ∀ l, AEMeasurable (ε l) μ) (hindep_xε : IndepFun (fun ω (q' : Fin p ×
      Fin (N * b)) ↦ x q'.1 q'.2 ω) (fun ω l ↦ ε l ω) μ) (hε_indep : iIndepFun ε μ)
    (hε_mean : ∀ l, ∫ ω, ε l ω ∂μ = 0) (hε_bound : ∀ l, ∀ᵐ ω ∂μ, |ε l ω| ≤ c)
    (hint_rhs : Integrable (fun ω ↦ (Finset.sup' Finset.univ Finset.univ_nonempty
      (fun i : Fin p ↦ ((N * b : ℕ) : ℝ)⁻¹ * ∑ l : Fin N, (blockSum x l i ω) ^ 2)) ^
        (q / 2)) μ) :
    Integrable (fun ω ↦ (coordMaxAbs (fun i ↦ symmSampleMean x ε i ω)) ^ q) μ ∧
      ∫ ω, (coordMaxAbs (fun i ↦ symmSampleMean x ε i ω)) ^ q ∂μ ≤
        condHoeffdingBound μ x q c := by
  let X : Ω → Fin p × Fin (N * b) → ℝ := fun ω q' ↦ x q'.1 q'.2 ω
  let Y : Ω → Fin N → ℝ := fun ω l ↦ ε l ω
  have hX_m : AEMeasurable X μ := aemeasurable_pi_iff.mpr fun q' ↦ hx_meas q'.1 q'.2
  have hY_m : AEMeasurable Y μ := aemeasurable_pi_iff.mpr hε_meas
  let S₀ : (Fin p × Fin (N * b) → ℝ) → Fin N → Fin p → ℝ :=
    fun x₀ l i ↦ ∑ k : Fin b, x₀ (i, blockIndex l k)
  let F : (Fin p × Fin (N * b) → ℝ) × (Fin N → ℝ) → ℝ := fun z ↦ (coordMaxAbs (fun i : Fin p ↦
    ((N * b : ℕ) : ℝ)⁻¹ * ∑ l : Fin N, z.2 l * S₀ z.1 l i)) ^ q
  let C_pre : ℝ := hoeffdingMaxMomentConst q * 2 ^ (q / 2) * c ^ q *
    (Real.log (2 * (p : ℝ)) / ((N * b : ℕ) : ℝ)) ^ (q / 2)
  let G : (Fin p × Fin (N * b) → ℝ) → ℝ := fun x₀ ↦ C_pre * (Finset.sup' Finset.univ
    Finset.univ_nonempty (fun i : Fin p ↦ ((N * b : ℕ) : ℝ)⁻¹ * ∑ l : Fin N, (S₀ x₀ l i) ^ 2)) ^
      (q / 2)
  have hS₀ : ∀ l i, Continuous (fun x₀ : Fin p × Fin (N * b) → ℝ ↦ S₀ x₀ l i) := fun l i ↦
    continuous_finsetSum Finset.univ fun k _ ↦ continuous_apply (i, blockIndex l k)
  have hF_c : Continuous F := (continuous_sup'.comp <| continuous_pi fun i ↦ continuous_abs.comp
    (continuous_const.mul (continuous_finsetSum Finset.univ fun l _ ↦ ((continuous_apply l).comp
      continuous_snd).mul ((hS₀ l i).comp continuous_fst)))).rpow_const
    fun _ ↦ Or.inr (by linarith)
  have hG_m : Measurable (fun x₀ ↦ ENNReal.ofReal (G x₀)) := ENNReal.measurable_ofReal.comp
    (continuous_const.mul <| (continuous_sup'.comp <| continuous_pi fun i ↦ continuous_const.mul
      (continuous_finsetSum Finset.univ fun l _ ↦ (hS₀ l i).pow 2)).rpow_const
      fun _ ↦ Or.inr (by linarith)).measurable
  have hF_m := ENNReal.measurable_ofReal.comp hF_c.measurable
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (F (X ω, Y ω)) ∂μ ≤ ∫⁻ ω, ENNReal.ofReal (G (X ω)) ∂μ :=
    (lintegral_map' hF_m.aemeasurable (hX_m.prodMk hY_m)).symm.trans_le <| by
      rw [hindep_xε.map_prod_eq_prod_map_map hX_m hY_m, lintegral_prod _ hF_m.aemeasurable]
      refine (lintegral_mono fun x₀ ↦ ?_).trans_eq (lintegral_map' hG_m.aemeasurable hX_m)
      change ∫⁻ y₀, ENNReal.ofReal (F (x₀, y₀)) ∂Measure.map Y μ ≤ ENNReal.ofReal (G x₀)
      rw [lintegral_map' (f := fun y₀ ↦ ENNReal.ofReal (F (x₀, y₀)))
        (hF_m.comp (measurable_const.prodMk measurable_id)).aemeasurable hY_m]
      exact lintegral_hoeffding_max_moment_le hq hc (S₀ x₀) hε_indep hε_meas hε_mean hε_bound
  have hC_nn : 0 ≤ C_pre := by
    have : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr (NeZero.pos p)
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * p)
    have := hoeffdingMaxMomentConst_nonneg hq; positivity
  have hGX : Integrable (fun ω ↦ G (X ω)) μ := hint_rhs.const_mul C_pre
  have hFX_m := (hF_c.measurable.comp_aemeasurable (hX_m.prodMk hY_m)).aestronglyMeasurable
  refine ⟨⟨hFX_m, (lintegral_congr fun ω ↦ by
    have hnn : 0 ≤ F (X ω, Y ω) := Real.rpow_nonneg (coordMaxAbs_nonneg _) q
    change ((‖F (X ω, Y ω)‖₊ : ℝ≥0) : ℝ≥0∞) = ((Real.toNNReal (F (X ω, Y ω)) : ℝ≥0) : ℝ≥0∞)
    rw [Real.nnNorm_of_nonneg hnn, Real.toNNReal_of_nonneg hnn]).trans_lt
    (hlint_le.trans_lt hGX.lintegral_lt_top)⟩, ?_⟩
  rw [condHoeffdingBound_def, ← integral_const_mul]
  change ∫ ω, F (X ω, Y ω) ∂μ ≤ ∫ ω, G (X ω) ∂μ
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦
      Real.rpow_nonneg (coordMaxAbs_nonneg _) q) hFX_m,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ mul_nonneg hC_nn
      (Real.rpow_nonneg (sup'_nn (by positivity)) _)) hGX.aestronglyMeasurable]
  exact ENNReal.toReal_mono hGX.lintegral_lt_top.ne hlint_le

end ConditionalHoeffding

/-! ### 2. Maximal Moment Inequality (`\label{th:max_mom}`) -/

section MaximalMomentTheorem

/-- Envelope moment functional $\mathcal{M}_n := \max_{1 \le t \le n}
\|\max_{1 \le i \le p} |x_{i,t}|\|_r$ (`\label{th:max_mom}`). -/
@[expose] def maxCoordLpNorm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (r : ℝ)
    {p n : ℕ} [NeZero p] [NeZero n] (x : Fin p → Fin n → Ω → ℝ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty
    (fun t : Fin n ↦ lpNormReal μ r (fun ω ↦ coordMaxAbs (fun i ↦ x i t ω)))

/-- Definitional unfolding of `maxCoordLpNorm`. -/
lemma maxCoordLpNorm_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (r : ℝ)
    {p n : ℕ} [NeZero p] [NeZero n] (x : Fin p → Fin n → Ω → ℝ) :
    maxCoordLpNorm μ r x = Finset.sup' Finset.univ Finset.univ_nonempty
      (fun t : Fin n ↦ lpNormReal μ r (fun ω ↦ coordMaxAbs (fun i ↦ x i t ω))) := rfl

/-- Nonnegativity of `maxCoordLpNorm`. -/
lemma maxCoordLpNorm_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (r : ℝ)
    {p n : ℕ} [NeZero p] [NeZero n] (x : Fin p → Fin n → Ω → ℝ) :
    0 ≤ maxCoordLpNorm μ r x := sup'_nn (lpNormReal_nonneg _ _ _)

private lemma finset_sum_rpow_le {n : ℕ} [NeZero n] {q : ℝ} (hq : 1 ≤ q)
    {y : Fin n → ℝ} (hy : ∀ t, 0 ≤ y t) :
    (∑ t : Fin n, y t) ^ q ≤ (n : ℝ) ^ (q - 1) * ∑ t : Fin n, y t ^ q := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hc := (convexOn_rpow hq).map_sum_le (t := Finset.univ) (w := fun _ : Fin n ↦ (n : ℝ)⁻¹)
    (p := y) (fun _ _ ↦ by positivity) (by simp [hn.ne']) fun t _ ↦ hy t
  simp only [smul_eq_mul, ← Finset.mul_sum, Real.mul_rpow (inv_nonneg.mpr hn.le)
    (Finset.sum_nonneg fun t _ ↦ hy t), Real.inv_rpow hn.le,
    inv_mul_le_iff₀ (Real.rpow_pos_of_pos hn q)] at hc
  exact hc.trans_eq (by rw [rpow_eq_mul_sub_one hn q]; field_simp [hn.ne'])

private lemma integrable_rpow_of_le_const_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n p : ℕ} [NeZero n] [NeZero p] {q r C : ℝ} (hq : 1 ≤ q)
    (hr : 1 < r) (hC : 0 ≤ C) {x : Fin p → Fin n → Ω → ℝ} (hx_m : ∀ i t, AEMeasurable (x i t) μ)
    (hint_x : ∀ t : Fin n, Integrable (fun ω ↦ (coordMaxAbs (fun i ↦ x i t ω)) ^ (q * r)) μ)
    {Z : Ω → ℝ} (hZ_m : AEMeasurable Z μ) (hZ_nn : ∀ ω, 0 ≤ Z ω)
    (hZ_le : ∀ ω, Z ω ≤ C * ∑ t : Fin n, coordMaxAbs (fun i ↦ x i t ω)) :
    Integrable (fun ω ↦ Z ω ^ q) μ := by
  have hint_t : ∀ t : Fin n, Integrable (fun ω ↦ (coordMaxAbs (fun i ↦ x i t ω)) ^ q) μ :=
    fun t ↦ ((integrable_const (1 : ℝ)).add (hint_x t)).mono'
      ((aemeasurable_cma (p := p) fun i ↦ hx_m i t).pow_const q).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (coordMaxAbs_nonneg _) q), Pi.add_apply]
        have := Real.rpow_nonneg (coordMaxAbs_nonneg (fun i ↦ x i t ω)) (q * r)
        rcases le_or_gt (coordMaxAbs (fun i ↦ x i t ω)) 1 with h | h
        · linarith [Real.rpow_le_one (coordMaxAbs_nonneg _) h (zero_le_one.trans hq)]
        · linarith [Real.rpow_le_rpow_of_exponent_le h.le (by nlinarith : q ≤ q * r)])
  refine ((integrable_finsetSum Finset.univ fun t _ ↦ hint_t t).const_mul
      (C ^ q * (n : ℝ) ^ (q - 1))).mono' (hZ_m.pow_const q).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hZ_nn ω) q), mul_assoc]
  have hsum_nn : 0 ≤ ∑ t : Fin n, coordMaxAbs (fun i ↦ x i t ω) :=
    Finset.sum_nonneg fun _ _ ↦ coordMaxAbs_nonneg _
  calc Z ω ^ q ≤ (C * ∑ t : Fin n, coordMaxAbs (fun i ↦ x i t ω)) ^ q :=
        Real.rpow_le_rpow (hZ_nn ω) (hZ_le ω) (zero_le_one.trans hq)
    _ = C ^ q * (∑ t : Fin n, coordMaxAbs (fun i ↦ x i t ω)) ^ q :=
        Real.mul_rpow hC hsum_nn
    _ ≤ C ^ q * ((n : ℝ) ^ (q - 1) * ∑ t : Fin n, coordMaxAbs (fun i ↦ x i t ω) ^ q) :=
        mul_le_mul_of_nonneg_left
          (finset_sum_rpow_le (n := n) hq fun _ ↦ coordMaxAbs_nonneg _) (by positivity)

private lemma integrable_blockSum_sq_sup_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N b p : ℕ} [NeZero N] [NeZero b] [NeZero p] {q r : ℝ}
    (hq : 1 ≤ q) (hr : 1 < r) {x : Fin p → Fin (N * b) → Ω → ℝ}
    (hx_m : ∀ i t, AEMeasurable (x i t) μ) (hint_x : ∀ t : Fin (N * b),
      Integrable (fun ω ↦ (coordMaxAbs (fun i ↦ x i t ω)) ^ (q * r)) μ) :
    Integrable (fun ω ↦ (Finset.sup' Finset.univ Finset.univ_nonempty (fun i : Fin p ↦
      ((N * b : ℕ) : ℝ)⁻¹ * ∑ l : Fin N, (blockSum x l i ω) ^ 2)) ^ (q / 2)) μ := by
  let M : Ω → ℝ := fun ω ↦ Finset.sup' Finset.univ Finset.univ_nonempty fun i : Fin p ↦
    ((N * b : ℕ) : ℝ)⁻¹ * ∑ l : Fin N, (blockSum x l i ω) ^ 2
  have hM_m : AEMeasurable M μ := continuous_sup'.measurable.comp_aemeasurable
    (aemeasurable_pi_iff.mpr fun i ↦ (Finset.aemeasurable_fun_sum Finset.univ fun l _ ↦
      (Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
        hx_m i (blockIndex l k)).pow_const 2).const_mul _)
  refine (integrable_rpow_of_le_const_sum hq hr (Real.sqrt_nonneg b) hx_m hint_x hM_m.sqrt
    (fun _ ↦ Real.sqrt_nonneg _) fun ω ↦ Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ coordMaxAbs_nonneg _), ?_⟩).congr
    (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [M]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (sup'_nn (by positivity)),
        one_div_mul_eq_div])
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg b)]
  set S := ∑ t : Fin (N * b), coordMaxAbs (fun j ↦ x j t ω)
  dsimp only [M]
  refine (Finset.sup'_le _ _ fun i _ ↦ mul_le_mul_of_nonneg_left
    ((Finset.sum_le_card_nsmul Finset.univ _ (((b : ℝ) * S) ^ 2) fun l _ ↦ ?_).trans_eq
      (by rw [Finset.card_fin, nsmul_eq_mul])) (by positivity)).trans_eq <| by
    push_cast
    field_simp [Nat.cast_ne_zero.mpr (NeZero.ne N), Nat.cast_ne_zero.mpr (NeZero.ne b)]
  rw [blockSum_apply, ← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans ?_) 2
  exact (Finset.sum_le_card_nsmul Finset.univ _ S fun k _ ↦ (abs_apply_le_coordMaxAbs _ i).trans
    (Finset.single_le_sum (fun _ _ ↦ coordMaxAbs_nonneg _) (Finset.mem_univ _))).trans_eq
    (by rw [Finset.card_fin, nsmul_eq_mul])

/-- Theorem 3.1 (`\label{th:max_mom}`), general remainder form. -/
theorem maximal_moment_bound_general {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N b p : ℕ} [NeZero N] [NeZero b] [NeZero p] {U q r c : ℝ}
    (hU : 0 ≤ U) (hq : 1 ≤ q) (hr : 1 < r) (hc : 0 ≤ c) {x : Fin p → Fin (N * b) → Ω → ℝ}
    (hx_meas : ∀ i t, AEMeasurable (x i t) μ) {ε : Fin N → Ω → ℝ}
    (hε_meas : ∀ l, AEMeasurable (ε l) μ) (hindep_xε : IndepFun (fun ω (q' : Fin p ×
      Fin (N * b)) ↦ x q'.1 q'.2 ω) (fun ω l ↦ ε l ω) μ) (hε_indep : iIndepFun ε μ)
    (hε_mean : ∀ l, ∫ ω, ε l ω ∂μ = 0) (hε_bound : ∀ l, ∀ᵐ ω ∂μ, |ε l ω| ≤ c) (hint_x :
      ∀ t : Fin (N * b), Integrable (fun ω ↦ (coordMaxAbs (fun i ↦ x i t ω)) ^ (q * r)) μ)
    (XGauss : Fin p → Ω → ℝ) :
    let ρ := kolmogorovMaxDist μ (normPartialSum x) XGauss
    let ρStar := kolmogorovMaxDist μ (normBlockPartialSum x ε) XGauss
    ∫ ω, (coordMaxAbs (fun i ↦ sampleMean x i ω)) ^ q ∂μ ≤
      2 ^ (q - 1) * condHoeffdingBound μ x q c + 2 ^ (q - 1) * (ρ + ρStar) * U ^ q +
        truncationTailRemainder μ x (fun u ↦ u ^ q) U r := by
  intro ρ ρStar; have hn : 1 ≤ N * b := Nat.mul_pos (NeZero.pos N) (NeZero.pos b)
  obtain ⟨hint_symm_q, hhoeff⟩ := cond_hoeffding_max_moment hq hc hx_meas hε_meas hindep_xε
    hε_indep hε_mean hε_bound (integrable_blockSum_sq_sup_rpow hq hr hx_meas hint_x)
  have hfun_2q : (fun ω ↦ (2 * coordMaxAbs (fun i ↦ symmSampleMean x ε i ω)) ^ q) =
      fun ω ↦ 2 ^ q * (coordMaxAbs (fun i ↦ symmSampleMean x ε i ω)) ^ q :=
    funext fun _ ↦ Real.mul_rpow zero_le_two (coordMaxAbs_nonneg _)
  have hsymm := symmetrization_unbounded_upper hU hr (hasLossDeriv_rpow hq) hx_meas hε_meas
    (fun t ↦ (integrable_rpow_loss_rpow_iff μ q r
      (Filter.Eventually.of_forall fun _ ↦ coordMaxAbs_nonneg _)).mpr (hint_x t))
    (hfun_2q ▸ hint_symm_q.const_mul (2 ^ q)) XGauss
  dsimp only at hsymm ⊢
  rw [show (1 / 2 : ℝ) * ∫ ω, (2 * coordMaxAbs (fun i ↦ symmSampleMean x ε i ω)) ^ q ∂μ =
        2 ^ (q - 1) * ∫ ω, (coordMaxAbs (fun i ↦ symmSampleMean x ε i ω)) ^ q ∂μ by
      rw [hfun_2q, integral_const_mul, rpow_eq_mul_sub_one zero_lt_two q]; ring,
    show 2 * truncationBlockingRemainder ρ ρStar U (N * b) (fun u ↦ q * u ^ (q - 1)) =
        2 ^ (q - 1) * (ρ + ρStar) * U ^ q by
      rw [truncationBlockingRemainder_eq hn hU (hasLossDeriv_rpow hq),
        Real.mul_rpow zero_le_two hU, rpow_eq_mul_sub_one zero_lt_two q]; ring] at hsymm
  linarith [mul_le_mul_of_nonneg_left hhoeff (Real.rpow_nonneg zero_le_two (q - 1))]

private lemma truncationTailRemainder_rpow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n p : ℕ} [NeZero n] [NeZero p] {U q r B : ℝ}
    (hq : 0 < q) (hr : 1 < r) (x : Fin p → Fin n → Ω → ℝ)
    (htail : μ.real {ω | U ≤ coordMaxAbs (fun i ↦ sampleMean x i ω)} ≤ B) :
    truncationTailRemainder μ x (fun u ↦ u ^ q) U r ≤
      2 ^ (q - 1) * B ^ ((r - 1) / r) * maxCoordLpNorm μ (q * r) x ^ q := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hsup : Finset.sup' Finset.univ Finset.univ_nonempty (fun t : Fin n ↦
      lpNormReal μ r (fun ω ↦ (2 * coordMaxAbs (fun i ↦ x i t ω)) ^ q)) ≤
      2 ^ q * maxCoordLpNorm μ (q * r) x ^ q := Finset.sup'_le _ _ fun t _ ↦ by
    rw [lpNormReal_rpow_loss_eq μ hq hr_pos (Filter.Eventually.of_forall fun _ ↦
      coordMaxAbs_nonneg _), maxCoordLpNorm_def]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (lpNormReal_nonneg _ _ _) ?_ hq.le)
      (by positivity)
    exact Finset.le_sup'
      (fun s : Fin n ↦ lpNormReal μ (q * r) (fun ω ↦ coordMaxAbs (fun i ↦ x i s ω)))
      (Finset.mem_univ t)
  rw [truncationTailRemainder_def]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow measureReal_nonneg htail
    (div_nonneg (sub_nonneg.mpr hr.le) hr_pos.le)) (by norm_num)) hsup
    (sup'_nn (lpNormReal_nonneg _ _ _)) (mul_nonneg (by norm_num)
      (Real.rpow_nonneg (measureReal_nonneg.trans htail) _))).trans_eq
    (by rw [rpow_eq_mul_sub_one zero_lt_two q]; ring)

/-- Theorem 3.1(a) (`\label{th:max_mom}`), $\mathcal{L}_{qr}$-bounded regime. -/
theorem maximal_moment_bound_case_a {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N b p : ℕ} [NeZero N] [NeZero b] [NeZero p] {U q r c : ℝ}
    (hU : 0 < U) (hq : 1 ≤ q) (hr : 1 < r) (hc : 0 ≤ c) {x : Fin p → Fin (N * b) → Ω → ℝ}
    (hx_meas : ∀ i t, AEMeasurable (x i t) μ) {ε : Fin N → Ω → ℝ}
    (hε_meas : ∀ l, AEMeasurable (ε l) μ) (hindep_xε : IndepFun (fun ω (q' : Fin p ×
      Fin (N * b)) ↦ x q'.1 q'.2 ω) (fun ω l ↦ ε l ω) μ) (hε_indep : iIndepFun ε μ)
    (hε_mean : ∀ l, ∫ ω, ε l ω ∂μ = 0) (hε_bound : ∀ l, ∀ᵐ ω ∂μ, |ε l ω| ≤ c) (hint_x :
      ∀ t : Fin (N * b), Integrable (fun ω ↦ (coordMaxAbs (fun i ↦ x i t ω)) ^ (q * r)) μ)
    (hmom_pos : 0 < U ^ (-q) * maxCoordMoment μ x q)
    (hmom_lt : U ^ (-q) * maxCoordMoment μ x q < Real.log p) (XGauss : Fin p → Ω → ℝ) :
    let ρ := kolmogorovMaxDist μ (normPartialSum x) XGauss
    let ρStar := kolmogorovMaxDist μ (normBlockPartialSum x ε) XGauss
    ∫ ω, (coordMaxAbs (fun i ↦ sampleMean x i ω)) ^ q ∂μ ≤
      2 ^ (q - 1) * condHoeffdingBound μ x q c + 2 ^ (q - 1) * (ρ + ρStar) * U ^ q +
        2 ^ (q - 1 / r) * (Real.log p / Real.log (U ^ q * (maxCoordMoment μ x q)⁻¹ *
          Real.log p)) ^ ((r - 1) / r) * maxCoordLpNorm μ (q * r) x ^ q := by
  have hq_pos := zero_lt_one.trans_le hq; have hr_pos := zero_lt_one.trans hr
  have hP_le := prob_max_abs_ge_claim_b x hx_meas hU hq_pos (fun i ↦
    integrable_rpow_of_le_const_sum hq hr (by positivity) hx_meas hint_x
      ((Finset.aemeasurable_fun_sum Finset.univ fun t _ ↦ hx_meas i t).const_mul _).norm
      (fun _ ↦ abs_nonneg _) fun ω ↦ (abs_apply_le_coordMaxAbs _ i).trans
        (coordMaxAbs_sampleMean_le x ω)) hmom_pos hmom_lt
  have hdenom_pos : 0 < Real.log (U ^ q * (maxCoordMoment μ x q)⁻¹ * Real.log p) := by
    rw [show U ^ q * (maxCoordMoment μ x q)⁻¹ = (U ^ (-q) * maxCoordMoment μ x q)⁻¹ by
      rw [mul_inv_rev, Real.rpow_neg hU.le, inv_inv, mul_comm]]
    exact Real.log_pos <| (inv_mul_cancel₀ hmom_pos.ne').symm.trans_lt
      (mul_lt_mul_of_pos_left hmom_lt (inv_pos.mpr hmom_pos))
  have htail := truncationTailRemainder_rpow_le hq_pos hr x (by simpa [mul_div_assoc] using hP_le)
  rw [Real.mul_rpow zero_le_two (div_nonneg (hmom_pos.trans hmom_lt).le hdenom_pos.le),
    ← mul_assoc (2 ^ (q - 1)), show (2 : ℝ) ^ (q - 1) * (2 : ℝ) ^ ((r - 1) / r) = 2 ^ (q - 1 / r)
      by rw [← Real.rpow_add zero_lt_two]; congr 1; field_simp [hr_pos.ne']; ring] at htail
  exact (maximal_moment_bound_general hU.le hq hr hc hx_meas hε_meas hindep_xε hε_indep
    hε_mean hε_bound hint_x XGauss).trans (add_le_add le_rfl htail)

/-- Theorem 3.1(b) (`\label{th:max_mom}`), explicit-constant stretched-exponential tail regime. -/
theorem maximal_moment_bound_case_b_of_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N b p : ℕ} [NeZero N] [NeZero b] [NeZero p] {U q r c a b₀ γ φ C₀ : ℝ}
    (hU : 0 < U) (hq : 1 ≤ q) (hr : 1 < r) (hc : 0 ≤ c) (ha : 0 < a) (hb₀ : 0 < b₀) (hγ : 0 < γ)
    (hφ : 0 < φ) (hφγ : φ < γ) (hp : Real.exp 1 < (p : ℝ)) (hC₀ : 0 < C₀)
    {x : Fin p → Fin (N * b) → Ω → ℝ} (hx_meas : ∀ i t, AEMeasurable (x i t) μ)
    {ε : Fin N → Ω → ℝ} (hε_meas : ∀ l, AEMeasurable (ε l) μ) (hindep_xε : IndepFun (fun ω (q' :
      Fin p × Fin (N * b)) ↦ x q'.1 q'.2 ω) (fun ω l ↦ ε l ω) μ) (hε_indep : iIndepFun ε μ)
    (hε_mean : ∀ l, ∫ ω, ε l ω ∂μ = 0) (hε_bound : ∀ l, ∀ᵐ ω ∂μ, |ε l ω| ≤ c) (hint_x :
      ∀ t : Fin (N * b), Integrable (fun ω ↦ (coordMaxAbs (fun i ↦ x i t ω)) ^ (q * r)) μ)
    (htail : ∀ i : Fin p, μ.real {ω | U ≤ |sampleMean x i ω|} ≤
      a * Real.exp (-b₀ * ((N * b : ℕ) : ℝ) ^ γ * U ^ γ))
    (hdim : Real.log p ≤ C₀ * Real.exp (b₀ * ((N * b : ℕ) : ℝ) ^ (γ - φ) * U ^ (γ - φ)))
    (XGauss : Fin p → Ω → ℝ) :
    let ρ := kolmogorovMaxDist μ (normPartialSum x) XGauss
    let ρStar := kolmogorovMaxDist μ (normBlockPartialSum x ε) XGauss
    ∫ ω, (coordMaxAbs (fun i ↦ sampleMean x i ω)) ^ q ∂μ ≤
      2 ^ (q - 1) * condHoeffdingBound μ x q c + 2 ^ (q - 1) * (ρ + ρStar) * U ^ q +
        2 ^ (q - 1) * (1 + a * C₀ ^ (((N * b : ℕ) : ℝ) ^ φ * U ^ φ) / Real.log p) ^ ((r - 1) / r) *
        (Real.log p / (((N * b : ℕ) : ℝ) ^ φ * U ^ φ * Real.log (Real.log p))) ^ ((r - 1) / r) *
        maxCoordLpNorm μ (q * r) x ^ q := by
  have hlogp_gt1 : 1 < Real.log p :=
    (Real.log_exp 1).symm.trans_lt (Real.log_lt_log (Real.exp_pos 1) hp)
  have := zero_lt_one.trans hlogp_gt1; have := Real.log_pos hlogp_gt1
  have htail_r := truncationTailRemainder_rpow_le (zero_lt_one.trans_le hq) hr x
    (prob_max_abs_ge_claim_c_of_const x hx_meas (Nat.mul_pos (NeZero.pos N) (NeZero.pos b))
      hU ha hb₀ hγ hφ hφγ hp hC₀ htail hdim)
  rw [Real.mul_rpow (by positivity) (by positivity), ← mul_assoc (2 ^ (q - 1))] at htail_r
  exact (maximal_moment_bound_general hU.le hq hr hc hx_meas hε_meas hindep_xε hε_indep
    hε_mean hε_bound hint_x XGauss).trans (add_le_add le_rfl htail_r)

/-- Theorem 3.1(b) (`\label{th:max_mom}`), unit-constant stretched-exponential tail regime
($C_0 = 1$). -/
theorem maximal_moment_bound_case_b {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N b p : ℕ} [NeZero N] [NeZero b] [NeZero p] {U q r c a b₀ γ φ : ℝ}
    (hU : 0 < U) (hq : 1 ≤ q) (hr : 1 < r) (hc : 0 ≤ c) (ha : 0 < a) (hb₀ : 0 < b₀) (hγ : 0 < γ)
    (hφ : 0 < φ) (hφγ : φ < γ) (hp : Real.exp 1 < (p : ℝ)) {x : Fin p → Fin (N * b) → Ω → ℝ}
    (hx_meas : ∀ i t, AEMeasurable (x i t) μ) {ε : Fin N → Ω → ℝ}
    (hε_meas : ∀ l, AEMeasurable (ε l) μ) (hindep_xε : IndepFun (fun ω (q' : Fin p ×
      Fin (N * b)) ↦ x q'.1 q'.2 ω) (fun ω l ↦ ε l ω) μ) (hε_indep : iIndepFun ε μ)
    (hε_mean : ∀ l, ∫ ω, ε l ω ∂μ = 0) (hε_bound : ∀ l, ∀ᵐ ω ∂μ, |ε l ω| ≤ c) (hint_x :
      ∀ t : Fin (N * b), Integrable (fun ω ↦ (coordMaxAbs (fun i ↦ x i t ω)) ^ (q * r)) μ)
    (htail : ∀ i : Fin p, μ.real {ω | U ≤ |sampleMean x i ω|} ≤
      a * Real.exp (-b₀ * ((N * b : ℕ) : ℝ) ^ γ * U ^ γ))
    (hdim : Real.log p ≤ Real.exp (b₀ * ((N * b : ℕ) : ℝ) ^ (γ - φ) * U ^ (γ - φ)))
    (XGauss : Fin p → Ω → ℝ) :
    let ρ := kolmogorovMaxDist μ (normPartialSum x) XGauss
    let ρStar := kolmogorovMaxDist μ (normBlockPartialSum x ε) XGauss
    ∫ ω, (coordMaxAbs (fun i ↦ sampleMean x i ω)) ^ q ∂μ ≤
      2 ^ (q - 1) * condHoeffdingBound μ x q c + 2 ^ (q - 1) * (ρ + ρStar) * U ^ q +
        2 ^ (q - 1) * (1 + a) ^ ((r - 1) / r) * (Real.log p /
          (((N * b : ℕ) : ℝ) ^ φ * U ^ φ * Real.log (Real.log p))) ^ ((r - 1) / r) *
        maxCoordLpNorm μ (q * r) x ^ q := by
  have hmain := maximal_moment_bound_case_b_of_const hU hq hr hc ha hb₀ hγ hφ hφγ hp zero_lt_one
    hx_meas hε_meas hindep_xε hε_indep hε_mean hε_bound hint_x htail (by simpa using hdim) XGauss
  dsimp only at hmain ⊢; rw [Real.one_rpow, mul_one] at hmain
  have hlogp_gt1 : 1 < Real.log p :=
    (Real.log_exp 1).symm.trans_lt (Real.log_lt_log (Real.exp_pos 1) hp)
  have := Real.log_pos hlogp_gt1; have := maxCoordLpNorm_nonneg μ (q * r) x
  refine hmain.trans (by gcongr; exact div_le_self ha.le hlogp_gt1.le)

end MaximalMomentTheorem

/-! ### 3. Corollary 3.2 (`\label{cor:max_mom}`) and Remarks 3.1–3.2 -/

section CorollaryAndRemarks

private lemma log_nat_gt_one_of_three_le {p : ℕ} (hp : 3 ≤ p) : 1 < Real.log (p : ℝ) :=
  (Real.log_exp 1).symm.trans_lt (Real.log_lt_log (Real.exp_pos 1)
    ((Real.exp_one_lt_d9.trans (by norm_num)).trans_le (by exact_mod_cast hp : (3 : ℝ) ≤ p)))

private lemma isLittleO_rem_of_denom_lb {p : ℕ → ℕ} {M g D denom : ℕ → ℝ} {q r C cD : ℝ}
    (hr : 1 < r) (hC : 0 < C) (hcD : 0 < cD)
    (hlogp_pos : ∀ᶠ n : ℕ in atTop, 0 < Real.log (p n)) (hM_pos : ∀ᶠ n : ℕ in atTop, 0 < M n)
    (hg_pos : ∀ᶠ n : ℕ in atTop, 0 < g n) (hD_pos : ∀ᶠ n : ℕ in atTop, 0 < D n)
    (hdenom_lb : ∀ᶠ n : ℕ in atTop, cD * D n ≤ denom n)
    (hdim_o : (fun n : ℕ ↦ Real.log (p n)) =o[atTop]
      (fun n : ℕ ↦ (g n) ^ (-(r / (r - 1))) * (M n) ^ (-(q * r / (r - 1))) * D n)) :
    (fun n : ℕ ↦ C * (Real.log (p n) / denom n) ^ ((r - 1) / r) * (M n) ^ q) =o[atTop]
      (fun n : ℕ ↦ (g n)⁻¹) := by
  have hr_pos := zero_lt_one.trans hr; have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hmul : (r / (r - 1)) * ((r - 1) / r) = 1 := by field_simp [hr_pos.ne', hr1.ne']
  rw [isLittleO_iff] at hdim_o ⊢; intro ε hε
  filter_upwards [hdim_o (mul_pos hcD (Real.rpow_pos_of_pos (div_pos hε hC) (r / (r - 1)))),
    hlogp_pos, hM_pos, hg_pos, hD_pos, hdenom_lb] with n hn_o hlp hMn hgn hDn hdlb
  have hcDD := mul_pos hcD hDn; have hdenom_pos : 0 < denom n := hcDD.trans_le hdlb
  rw [Real.norm_of_nonneg hlp.le, Real.norm_of_nonneg (by positivity)] at hn_o
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hdiv : Real.log (p n) / denom n ≤
      (ε / C) ^ (r / (r - 1)) * (g n) ^ (-(r / (r - 1))) * (M n) ^ (-(q * r / (r - 1))) := by
    calc Real.log (p n) / denom n
        ≤ Real.log (p n) / (cD * D n) :=
          div_le_div_of_nonneg_left hlp.le hcDD hdlb
      _ ≤ (cD * (ε / C) ^ (r / (r - 1)) *
            ((g n) ^ (-(r / (r - 1))) * (M n) ^ (-(q * r / (r - 1))) * D n)) / (cD * D n) :=
          div_le_div_of_nonneg_right hn_o hcDD.le
      _ = (ε / C) ^ (r / (r - 1)) * (g n) ^ (-(r / (r - 1))) * (M n) ^ (-(q * r / (r - 1))) := by
          field_simp [hcD.ne', hDn.ne']
  have hrpow : (Real.log (p n) / denom n) ^ ((r - 1) / r) ≤
      (ε / C) * (g n)⁻¹ * (M n) ^ (-q) := by
    calc (Real.log (p n) / denom n) ^ ((r - 1) / r)
        ≤ ((ε / C) ^ (r / (r - 1)) * (g n) ^ (-(r / (r - 1))) *
            (M n) ^ (-(q * r / (r - 1)))) ^ ((r - 1) / r) :=
          Real.rpow_le_rpow (div_nonneg hlp.le hdenom_pos.le) hdiv (by positivity)
      _ = ((ε / C) ^ (r / (r - 1))) ^ ((r - 1) / r) *
            ((g n) ^ (-(r / (r - 1)))) ^ ((r - 1) / r) *
            ((M n) ^ (-(q * r / (r - 1)))) ^ ((r - 1) / r) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity)]
      _ = (ε / C) * (g n)⁻¹ * (M n) ^ (-q) := by
          rw [← Real.rpow_mul (div_pos hε hC).le, ← Real.rpow_mul hgn.le,
            ← Real.rpow_mul hMn.le, hmul, Real.rpow_one, neg_mul, hmul, Real.rpow_neg hgn.le,
            Real.rpow_one, neg_mul, mul_div_assoc q, mul_assoc q, hmul, mul_one]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hC.le)
    (by positivity)).trans_eq (by
    rw [show C * ((ε / C) * (g n)⁻¹ * (M n) ^ (-q)) * (M n) ^ q = (C * (ε / C)) * (g n)⁻¹ *
      ((M n) ^ (-q) * (M n) ^ q) by ring, mul_div_cancel₀ _ hC.ne', ← Real.rpow_add hMn,
      neg_add_cancel, Real.rpow_zero, mul_one])

/-- Corollary 3.2(a) (`\label{cor:max_mom}`): $o(1 / g_n)$ vanishing of Case (a) tail bound. -/
theorem cor_maximal_moment_rem_case_a {p : ℕ → ℕ} {U m M g : ℕ → ℝ} {q r δ : ℝ}
    (hr : 1 < r) (hδ : 0 < δ) (hp_ge : ∀ᶠ n : ℕ in atTop, 3 ≤ p n)
    (hU_pos : ∀ᶠ n : ℕ in atTop, 0 < U n) (hm_pos : ∀ᶠ n : ℕ in atTop, 0 < m n)
    (hM_pos : ∀ᶠ n : ℕ in atTop, 0 < M n) (hg_pos : ∀ᶠ n : ℕ in atTop, 0 < g n)
    (hnm_gt : ∀ᶠ n : ℕ in atTop, 1 < (n : ℝ) / m n)
    (hU_growth : ∀ᶠ n : ℕ in atTop, ((n : ℝ) / m n) ^ δ ≤ (U n) ^ q / m n)
    (hdim_o : (fun n : ℕ ↦ Real.log (p n)) =o[atTop]
      (fun n : ℕ ↦ (g n) ^ (-(r / (r - 1))) * (M n) ^ (-(q * r / (r - 1))) *
        Real.log ((n : ℝ) / m n))) :
    (fun n : ℕ ↦ 2 ^ (q - 1 / r) *
      (Real.log (p n) / Real.log ((U n) ^ q * (m n)⁻¹ * Real.log (p n))) ^ ((r - 1) / r) *
      (M n) ^ q) =o[atTop] (fun n : ℕ ↦ (g n)⁻¹) := by
  refine isLittleO_rem_of_denom_lb hr (Real.rpow_pos_of_pos zero_lt_two _) hδ
    (hp_ge.mono fun _ h ↦ zero_lt_one.trans (log_nat_gt_one_of_three_le h))
    hM_pos hg_pos (hnm_gt.mono fun _ h ↦ Real.log_pos h) ?_ hdim_o
  filter_upwards [hp_ge, hU_pos, hm_pos, hnm_gt, hU_growth] with n hp3 hUn hmn hnm hUg
  rw [← Real.log_rpow (zero_lt_one.trans hnm) δ]
  exact Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hnm) δ) <|
    (by simpa [div_eq_mul_inv] using hUg : ((n : ℝ) / m n) ^ δ ≤ (U n) ^ q * (m n)⁻¹).trans
      (le_mul_of_one_le_right (by positivity) (log_nat_gt_one_of_three_le hp3).le)

/-- Corollary 3.2(b) (`\label{cor:max_mom}`): $o(1 / g_n)$ vanishing of Case (b) tail bound. -/
theorem cor_maximal_moment_rem_case_b {p : ℕ → ℕ} {U M g : ℕ → ℝ} {q r a φ : ℝ}
    (hr : 1 < r) (ha : 0 < a) (hp_gt : ∀ᶠ n : ℕ in atTop, Real.exp 1 < (p n : ℝ))
    (hU_lb : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (φ / 2) ≤ (U n) ^ φ * Real.log (Real.log (p n)))
    (hg_pos : ∀ᶠ n : ℕ in atTop, 0 < g n) (hM_pos : ∀ᶠ n : ℕ in atTop, 0 < M n)
    (hdim_o : (fun n : ℕ ↦ Real.log (p n)) =o[atTop]
      (fun n : ℕ ↦ (g n) ^ (-(r / (r - 1))) * (M n) ^ (-(q * r / (r - 1))) *
        (n : ℝ) ^ (3 * φ / 2))) :
    (fun n : ℕ ↦ 2 ^ (q - 1) * (1 + a) ^ ((r - 1) / r) *
      (Real.log (p n) / ((n : ℝ) ^ φ * (U n) ^ φ * Real.log (Real.log (p n)))) ^ ((r - 1) / r) *
      (M n) ^ q) =o[atTop] (fun n : ℕ ↦ (g n)⁻¹) := by
  refine isLittleO_rem_of_denom_lb hr (mul_pos (Real.rpow_pos_of_pos zero_lt_two _)
      (Real.rpow_pos_of_pos (by linarith) _)) zero_lt_one
    (hp_gt.mono fun _ h ↦ zero_lt_one.trans
      ((Real.log_exp 1).symm.trans_lt (Real.log_lt_log (Real.exp_pos 1) h)))
    hM_pos hg_pos ((eventually_ge_atTop 1).mono fun n hn ↦
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _) ?_ hdim_o
  filter_upwards [hU_lb, eventually_ge_atTop 1] with n hUlb hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  rw [one_mul, show (3 * φ / 2 : ℝ) = φ + φ / 2 by ring, Real.rpow_add hn_pos]
  exact (mul_le_mul_of_nonneg_left hUlb (Real.rpow_nonneg hn_pos.le φ)).trans_eq (by ring)

/-- Remark 3.1 (`\label{sec:max_mom}`): dimension-moment bound
$\mathcal{M}_n \le p^{1 / (rq)} \max_t (\max_i \mathbb{E}|x_{i,t}|^{rq})^{1 / (rq)}$. -/
theorem remark31_lp_dimension_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {p n : ℕ} [NeZero p] [NeZero n] {r q : ℝ} (hr : 0 < r) (hq : 0 < q)
    {x : Fin p → Fin n → Ω → ℝ} (hx_meas : ∀ i t, AEMeasurable (x i t) μ)
    (hint : ∀ (i : Fin p) (t : Fin n), Integrable (fun ω ↦ |x i t ω| ^ (r * q)) μ) :
    maxCoordLpNorm μ (r * q) x ≤ (p : ℝ) ^ (1 / (r * q)) * Finset.sup' Finset.univ
      Finset.univ_nonempty (fun t : Fin n ↦ (Finset.sup' Finset.univ Finset.univ_nonempty
        (fun i : Fin p ↦ ∫ ω, |x i t ω| ^ (r * q) ∂μ)) ^ (1 / (r * q))) := by
  have hrq := mul_pos hr hq; have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  rw [maxCoordLpNorm_def]; refine Finset.sup'_le _ _ fun t _ ↦ ?_
  let M_t := Finset.sup' Finset.univ Finset.univ_nonempty fun i : Fin p ↦
    ∫ ω, |x i t ω| ^ (r * q) ∂μ
  have hpoint : ∀ ω, |coordMaxAbs (fun i ↦ x i t ω)| ^ (r * q) ≤
      ∑ i : Fin p, |x i t ω| ^ (r * q) := fun ω ↦ by
    obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i ↦ |x i t ω|
    rw [abs_of_nonneg (coordMaxAbs_nonneg _), coordMaxAbs_def, heq]
    exact Finset.single_le_sum (f := fun i : Fin p ↦ |x i t ω| ^ (r * q))
      (fun _ _ ↦ by positivity) hi₀
  have hI := integrable_finsetSum Finset.univ fun i _ ↦ hint i t
  have hint_le : ∫ ω, |coordMaxAbs (fun i ↦ x i t ω)| ^ (r * q) ∂μ ≤ (p : ℝ) * M_t :=
    (integral_mono (hI.mono' ((aemeasurable_cma fun i ↦
        hx_meas i t).norm.pow_const _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]; exact hpoint ω))
      hI hpoint).trans <| by
      rw [integral_finsetSum Finset.univ fun i _ ↦ hint i t]
      exact (Finset.sum_le_card_nsmul Finset.univ _ M_t fun i _ ↦
        Finset.le_sup' _ (Finset.mem_univ i)).trans_eq (by rw [Finset.card_fin, nsmul_eq_mul])
  rw [lpNormReal_def]; dsimp only [M_t] at hint_le
  exact ((Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hint_le
    (by positivity)).trans_eq (Real.mul_rpow hp_pos.le (sup'_nn (integral_nonneg fun _ ↦
      by positivity)))).trans (mul_le_mul_of_nonneg_left
    (Finset.le_sup' (fun s : Fin n ↦ (Finset.sup' Finset.univ Finset.univ_nonempty
      (fun i : Fin p ↦ ∫ ω, |x i s ω| ^ (r * q) ∂μ)) ^ (1 / (r * q))) (Finset.mem_univ t))
    (by positivity))

/-- Remark 3.2 (`\label{sec:max_mom}`): explicit exponent simplification for sub-exponential tails
($\gamma = 1$, $\phi = 1 - \iota$, $g_n = n^{3\phi / 4}$). -/
theorem remark32_subexp_rate {q ψ ι C_M : ℝ} (hq : 1 ≤ q) (hψ : 0 ≤ ψ)
    (hι_pos : 0 < ι) (hι_lt : ι < 1) (hCM : 0 < C_M) {p : ℕ → ℕ} {M : ℕ → ℝ}
    (hp_ge : ∀ᶠ n : ℕ in atTop, 3 ≤ p n) (hM_pos : ∀ᶠ n : ℕ in atTop, 0 < M n)
    (hM_bound : ∀ᶠ n : ℕ in atTop, M n ≤ C_M * (Real.log (p n)) ^ ψ)
    (hdim_o : (fun n : ℕ ↦ Real.log (p n)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (3 / (4 * (1 + q * ψ)) - ι))) :
    let φ : ℝ := 1 - ι
    let g : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (3 * φ / 4)
    (∀ {n : ℕ}, 1 ≤ n →
      ((n : ℝ) ^ (3 * φ / 2) / g n) ^ (1 / (1 + q * ψ)) =
        (n : ℝ) ^ (3 * (1 - ι) / (4 * (1 + q * ψ))) ∧
      (n : ℝ) ^ (3 / (4 * (1 + q * ψ)) - ι) ≤
        (n : ℝ) ^ (3 * (1 - ι) / (4 * (1 + q * ψ))) ∧
      (g n)⁻¹ ≤ (n : ℝ) ^ (-(3 / 4 : ℝ) + ι)) ∧
    ((fun n : ℕ ↦ (g n)⁻¹) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 4 : ℝ) + ι))) ∧
    ∃ r₀ : ℝ, 1 < r₀ ∧ ∀ {r : ℝ}, r₀ ≤ r →
      (fun n : ℕ ↦ Real.log (p n)) =o[atTop]
        (fun n : ℕ ↦ (g n) ^ (-(r / (r - 1))) * (M n) ^ (-(q * r / (r - 1))) *
          (n : ℝ) ^ (3 * φ / 2)) := by
  intro φ g; have h1qψ : 1 ≤ 1 + q * ψ := by nlinarith
  have h1qψ_pos : 0 < 1 + q * ψ := zero_lt_one.trans_le h1qψ
  have hg_le : ∀ {n : ℕ}, 1 ≤ n → (g n)⁻¹ ≤ (n : ℝ) ^ (-(3 / 4 : ℝ) + ι) := fun {n} hn ↦ by
    dsimp [g]; rw [← Real.rpow_neg (Nat.cast_nonneg n)]
    exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn)
      (by dsimp [φ]; linarith only [hι_pos])
  refine ⟨fun {n} hn ↦ ?_, isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono fun n hn ↦ by
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    exact hg_le hn⟩, ?_⟩
  · have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; have hnp : (0 : ℝ) < n := by positivity
    refine ⟨by dsimp [g]; rw [← Real.rpow_sub hnp, show 3 * φ / 2 - 3 * φ / 4 = 3 * φ / 4 by ring,
      ← Real.rpow_mul hnp.le]; congr 1; dsimp [φ]; field_simp [h1qψ_pos.ne'],
      Real.rpow_le_rpow_of_exponent_le hn1 (by
        have hι4 : 3 * ι ≤ 4 * (1 + q * ψ) * ι := by nlinarith
        rw [div_sub' (by positivity), div_le_div_iff_of_pos_right (by positivity)]
        linarith only [hι4]), hg_le hn⟩
  let A := 3 * φ / 4; let B := 1 + q * ψ; let α_t := 3 / (4 * B) - ι
  have hΔ_pos : 0 < A - α_t * B := by
    have hιB : 3 * ι < 4 * B * ι := by nlinarith
    have hαB : α_t * B = 3 / 4 - ι * B := by dsimp [α_t, B]; field_simp [h1qψ_pos.ne']
    have hA : A = 3 * (1 - ι) / 4 := rfl; linarith only [hιB, hαB, hA]
  refine ⟨max 2 ((2 * A - α_t) / (A - α_t * B) + 1),
    lt_of_lt_of_le one_lt_two (le_max_left _ _), fun {r} hr ↦ ?_⟩
  have hr2 : 2 ≤ r := (le_max_left _ _).trans hr
  have hr1 : 0 < r - 1 := sub_pos.mpr (one_lt_two.trans_le hr2); have hnum : 0 < r * B - 1 := by
    nlinarith
  have hrem := div_pos hnum hr1
  have hexp_r : max α_t 0 * ((r * B - 1) / (r - 1)) ≤ 3 * φ * (r - 2) / (4 * (r - 1)) := by
    have h1 := (div_le_iff₀ hΔ_pos).mp (le_sub_iff_add_le.mpr ((le_max_right (2 : ℝ) _).trans hr))
    rw [max_mul_of_nonneg _ _ hrem.le, zero_mul]
    refine max_le ?_ (by have : 0 ≤ r - 2 := sub_nonneg.mpr hr2; positivity)
    rw [← mul_div_assoc, show 3 * φ * (r - 2) / (4 * (r - 1)) = A * (r - 2) / (r - 1) by
      dsimp [A]; rw [div_eq_div_iff (by positivity) hr1.ne']; ring,
      div_le_div_iff_of_pos_right hr1]; linarith only [h1, hΔ_pos]
  rw [isLittleO_iff] at hdim_o ⊢; intro ε hε
  let K := C_M ^ (q * r / (r - 1)); have hK : 0 < K := Real.rpow_pos_of_pos hCM _
  filter_upwards [hdim_o (Real.rpow_pos_of_pos (div_pos hε hK) _), hp_ge, hM_pos, hM_bound,
    eventually_ge_atTop 1] with n hn_o hp3 hMn_pos hMn_b hn1
  have hn1' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1; have hn_pos : (0 : ℝ) < n := by positivity
  have hlp : 0 < Real.log (p n) := zero_lt_one.trans (log_nat_gt_one_of_three_le hp3)
  rw [Real.norm_of_nonneg hlp.le, Real.norm_of_nonneg (by positivity)] at hn_o ⊢
  have hlp_pow : (Real.log (p n)) ^ ((r * B - 1) / (r - 1)) ≤
      (ε / K) * (n : ℝ) ^ (3 * φ * (r - 2) / (4 * (r - 1))) :=
    (Real.rpow_le_rpow hlp.le (hn_o.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn1' (le_max_left _ _)) (by positivity)))
      hrem.le).trans <| by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_mul (div_pos hε hK).le, show (r - 1) / (r * B - 1) *
          ((r * B - 1) / (r - 1)) = 1 by field_simp [hr1.ne', hnum.ne'], Real.rpow_one]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn1' hexp_r) (by positivity)
  have h1 : Real.log (p n) * M n ^ (q * r / (r - 1)) ≤
      ε * (g n) ^ (-(r / (r - 1))) * (n : ℝ) ^ (3 * φ / 2) := by
    have hm1 := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hMn_pos.le hMn_b (by positivity : 0 ≤ q * r / (r - 1))) hlp.le
    rw [Real.mul_rpow hCM.le (by positivity), ← Real.rpow_mul hlp.le, mul_left_comm,
      show ψ * (q * r / (r - 1)) = (r * B - 1) / (r - 1) - 1 by
        dsimp [B]; field_simp [hr1.ne']; ring, ← rpow_eq_mul_sub_one hlp] at hm1
    refine hm1.trans ((mul_le_mul_of_nonneg_left hlp_pow hK.le).trans_eq ?_)
    rw [← mul_assoc, mul_div_cancel₀ _ hK.ne',
      show (n : ℝ) ^ (3 * φ * (r - 2) / (4 * (r - 1))) =
        (g n) ^ (-(r / (r - 1))) * (n : ℝ) ^ (3 * φ / 2) by
      dsimp [g]; rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
      congr 1; field_simp [hr1.ne']; ring]; ring
  calc Real.log (p n) = Real.log (p n) * M n ^ (q * r / (r - 1)) *
          M n ^ (-(q * r / (r - 1))) := by
        rw [mul_assoc, ← Real.rpow_add hMn_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    _ ≤ ε * (g n) ^ (-(r / (r - 1))) * (n : ℝ) ^ (3 * φ / 2) *
          M n ^ (-(q * r / (r - 1))) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hMn_pos.le _)
    _ = ε * ((g n) ^ (-(r / (r - 1))) * M n ^ (-(q * r / (r - 1))) *
          (n : ℝ) ^ (3 * φ / 2)) := by ring

end CorollaryAndRemarks

end Papers.arxiv_2506_00547
