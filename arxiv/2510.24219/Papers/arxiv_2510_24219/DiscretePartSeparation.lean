module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Khartov, "Denseness in total
   variation and the class of rational-infinitely divisible distributions", arXiv:2510.24219,
   https://arxiv.org/abs/2510.24219. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_24219.Defs

import PaperLib.Probability.LevyProcess.QuasiInfinitelyDivisibleExt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact

/-!
# Discrete-Part Characteristic-Function Separation for Rational-Infinitely Divisible Mixtures

Proves Khartov's discrete-part separation lemma (`\label{lm_fdsep0}` in
`DensenessQ_Arxiv_v2.tex`) under
standard Lean axioms: if `F = c_d * F_d + (1 - c_d) * F_c` belongs to `RID` with `c_d ∈ [0, 1]`,
`c_d > 0`, `F_d ∈ DFdisc`, and `F_c ∈ DFcont`, then `inf_{t ∈ ℝ} |f_d(t)| > 0`.

The proof combines:
1. Bohr almost-periodic relative density of uniform-width almost-period intervals for discrete
   characteristic functions via compactness of finite torus cubes;
2. Wiener's mean-square Fourier decay `(2T)⁻¹ ∫_{-T}^T |f_c(t)|² dt → 0` for continuous
   (`NullSingletonClass`) distribution functions;
3. The bounded-step Lévy–Khintchine modulus lower bound
   `κ ‖f(τ + a)‖² ≤ ‖f(τ)‖` (`|a| ≤ L₀`) from
   `ProbabilityTheory.IsConvQuasiInfinitelyDivisible.exists_pos_mul_sq_norm_charFun_le`.

## Source correspondence

- `arXiv:2510.24219v2`, `\label{lm_fdsep0}` (`DensenessQ_Arxiv_v2.tex`): `lm_fdsep0`,
  `exists_pos_le_norm_cdfCharFun_of_mem_RID_mix_disc_cont`.
-/

public section

namespace Papers.arxiv_2510_24219

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal MeasureTheory NNReal

/-! ### Infimum equivalence for `‖cdfCharFun F t‖` -/

/-- The range of `t ↦ ‖cdfCharFun F t‖` on `ℝ` is bounded below by `0`. -/
theorem bddBelow_range_norm_cdfCharFun (F : ℝ → ℝ) :
    BddBelow (range fun t : ℝ ↦ ‖cdfCharFun F t‖) :=
  ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩

/-- Strict positivity of `⨅ t : ℝ, ‖cdfCharFun F t‖` is equivalent to a uniform positive lower
bound `∃ c > 0, ∀ t : ℝ, c ≤ ‖cdfCharFun F t‖`. -/
theorem pos_ciInf_norm_cdfCharFun_iff {F : ℝ → ℝ} :
    (0 < ⨅ t : ℝ, ‖cdfCharFun F t‖) ↔ ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, c ≤ ‖cdfCharFun F t‖ :=
  ⟨fun h ↦ ⟨⨅ t : ℝ, ‖cdfCharFun F t‖, h,
      fun t ↦ ciInf_le (bddBelow_range_norm_cdfCharFun F) t⟩,
    fun ⟨_, hc, hle⟩ ↦ lt_of_lt_of_le hc (le_ciInf hle)⟩

/-! ### Atomic decomposition and Bohr almost-period intervals for `DFdisc` -/

private lemma norm_cexp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) - 1 =
      ((Real.cos θ - 1 : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm Complex.I, Complex.exp_mul_I]
    push_cast; ring
  have hsq : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [Complex.sq_norm, hexp, Complex.normSq_add_mul_I]
    have htrig : (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
      have hc := Real.cos_two_mul' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at hc
      nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq (θ / 2)]
    have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have hsin2 : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hsin 2
    rw [htrig, sq_abs]
    linarith
  exact nonneg_le_nonneg_of_sq_le_sq (abs_nonneg θ) (by simpa only [sq] using hsq)

private lemma norm_cexp_I_mul_mul (t x : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))‖ = 1 := by
  rw [show Complex.I * (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Atomic measure and characteristic-function expansion of a discrete distribution function
`F ∈ DFdisc` over a countable carrier `S : Set ℝ`. -/
theorem discrete_cdfCharFun_decomp {F : ℝ → ℝ} (hF : F ∈ DFdisc) :
    ∃ (S : Set ℝ), S.Countable ∧
      HasSum (fun i : S ↦ (cdfMeasure F).real {i.1}) 1 ∧
      cdfMeasure F = Measure.sum (fun i : S ↦
        ENNReal.ofReal ((cdfMeasure F).real {i.1}) • Measure.dirac i.1) ∧
      ∀ t : ℝ, cdfCharFun F t = ∑' i : S,
        (((cdfMeasure F).real {i.1} : ℝ) : ℂ) *
          Complex.exp (Complex.I * (t : ℂ) * (i.1 : ℂ)) := by
  obtain ⟨_, S, hS_cnt, hS_null⟩ := mem_DFdisc_iff.mp hF
  let : Countable S := hS_cnt.to_subtype
  let μ := cdfMeasure F
  have hdisj : Pairwise fun i j : S ↦ Disjoint ({i.1} : Set ℝ) ({j.1} : Set ℝ) :=
    fun _ _ hij ↦ disjoint_singleton.mpr (Subtype.val_injective.ne hij)
  have hmeas_eq : ∀ E : Set ℝ, MeasurableSet E →
      μ E = ∑' i : S, ENNReal.ofReal (μ.real {i.1}) * Measure.dirac i.1 E := by
    intro E hE
    have hES : μ E = μ (E ∩ S) := by
      have hdiff : μ (E \ S) = 0 := measure_mono_null (sdiff_subset_compl E S) hS_null
      rw [← measure_inter_add_sdiff E hS_cnt.measurableSet, hdiff, add_zero]
    have hunion : E ∩ S = ⋃ i : S, E ∩ {i.1} := by
      ext x
      simp only [mem_inter_iff, mem_iUnion, mem_singleton_iff, Subtype.exists]
      exact ⟨fun ⟨hxE, hxS⟩ ↦ ⟨x, hxS, hxE, rfl⟩, fun ⟨_, hyS, hxE, hxy⟩ ↦ ⟨hxE, hxy ▸ hyS⟩⟩
    have hdisj_E : Pairwise fun i j : S ↦ Disjoint (E ∩ {i.1}) (E ∩ {j.1}) :=
      fun _ _ hij ↦ (hdisj hij).mono inter_subset_right inter_subset_right
    rw [hES, hunion, measure_iUnion hdisj_E (fun _ ↦ hE.inter (measurableSet_singleton _))]
    refine tsum_congr fun i ↦ ?_
    by_cases hxi : i.1 ∈ E
    · rw [inter_eq_right.mpr (singleton_subset_iff.mpr hxi), Measure.dirac_apply' _ hE,
        indicator_of_mem hxi, Pi.one_apply, mul_one, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top μ _)]
    · rw [inter_singleton_eq_empty.mpr hxi, measure_empty, Measure.dirac_apply' _ hE,
        indicator_of_notMem hxi, mul_zero]
  have hmu_sum :
      μ = Measure.sum (fun i : S ↦ ENNReal.ofReal (μ.real {i.1}) • Measure.dirac i.1) := by
    ext E hE
    rw [hmeas_eq E hE, Measure.sum_apply _ hE]
    simp only [smul_apply, smul_eq_mul]
  have htsum_enn : (∑' i : S, μ {i.1}) = 1 := by
    have huniv := hmeas_eq univ MeasurableSet.univ
    rw [measure_univ] at huniv
    refine (tsum_congr fun i ↦ ?_).trans huniv.symm
    rw [Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have hsum_real : Summable (fun i : S ↦ μ.real {i.1}) := by
    simpa [Measure.real] using ENNReal.summable_toReal (f := fun i : S ↦ μ {i.1})
      (by rw [htsum_enn]; exact ENNReal.one_ne_top)
  have htsum_real : (∑' i : S, μ.real {i.1}) = 1 := by
    simp only [Measure.real]
    rw [← ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top μ _), htsum_enn, ENNReal.toReal_one]
  refine ⟨S, hS_cnt, htsum_real ▸ hsum_real.hasSum, hmu_sum, fun t ↦ ?_⟩
  have hint_char : Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) μ :=
    Integrable.of_bound (by fun_prop) 1
      (ae_of_all _ fun _ ↦ by rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  rw [hmu_sum] at hint_char
  conv_lhs =>
    rw [cdfCharFun_apply, show cdfMeasure F = μ from rfl, charFun_apply_real, hmu_sum,
      integral_sum_measure hint_char]
  refine tsum_congr fun i ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal measureReal_nonneg,
    Complex.real_smul]
  exact congrArg _ (congrArg Complex.exp (by ring))

private lemma exists_almostPeriod_Icc_of_mem_DFdisc {F : ℝ → ℝ} (hF : F ∈ DFdisc)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L η : ℝ, 0 < L ∧ 0 < η ∧ 2 * η ≤ L ∧
      ∀ a : ℝ, ∃ s ∈ Icc (a + η) (a + L - η),
        ∀ u ∈ Icc (s - η) (s + η), ∀ t : ℝ,
          ‖cdfCharFun F (t + u) - cdfCharFun F t‖ < ε := by
  obtain ⟨S, _, hp_has, _, hcf_eq⟩ := discrete_cdfCharFun_decomp hF
  let p : S → ℝ := fun i ↦ (cdfMeasure F).real {i.1}
  have hp_nn : ∀ i : S, 0 ≤ p i := fun _ ↦ measureReal_nonneg
  have hp_sum : Summable p := hp_has.summable
  have hp_tsum : ∑' i : S, p i = 1 := hp_has.tsum_eq
  obtain ⟨F₀, hF₀_ev⟩ :=
    eventually_atTop.mp (Metric.tendsto_nhds.mp hp_has (ε / 6) (by positivity))
  have hF₀_dist := hF₀_ev F₀ le_rfl
  rw [Real.dist_eq, abs_sub_lt_iff] at hF₀_dist
  let Fc : Set S := (↑F₀ : Set S)ᶜ
  have htail_lt : (∑' i : Fc, p i.1) < ε / 6 := by
    have hadd := hp_sum.sum_add_tsum_compl (s := F₀)
    linarith [hF₀_dist.2, hp_tsum]
  have hsum_le_one : ∑ i ∈ F₀, p i ≤ 1 := by
    have hadd := hp_sum.sum_add_tsum_compl (s := F₀)
    have hnn_compl : 0 ≤ ∑' i : Fc, p i.1 := tsum_nonneg fun i ↦ hp_nn i.1
    linarith [hp_tsum]
  let P₀ : ℝ → ℂ := fun t ↦
    ∑ i ∈ F₀, (p i : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (i.1 : ℂ))
  have htrunc : ∀ t : ℝ, ‖cdfCharFun F t - P₀ t‖ < ε / 6 := fun t ↦ by
    let g : S → ℂ := fun i ↦ (p i : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (i.1 : ℂ))
    have hg_sum : Summable g := Summable.of_norm <| hp_sum.congr fun i ↦ by
      dsimp only [g]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp_nn i), norm_cexp_I_mul_mul, mul_one]
    have hadd := hg_sum.sum_add_tsum_compl (s := F₀)
    have hsub : cdfCharFun F t - P₀ t = ∑' i : Fc, g i.1 := by
      rw [hcf_eq t]; dsimp only [P₀, g]; linear_combination -hadd
    have hg_compl_norm : Summable fun i : Fc ↦ ‖g i.1‖ :=
      (hp_sum.comp_injective Subtype.val_injective).congr fun i ↦ by
        dsimp only [Function.comp_def, g]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp_nn i.1), norm_cexp_I_mul_mul,
          mul_one]
    rw [hsub]
    calc ‖∑' i : Fc, g i.1‖
        ≤ ∑' i : Fc, ‖g i.1‖ := norm_tsum_le_tsum_norm hg_compl_norm
      _ = ∑' i : Fc, p i.1 := tsum_congr fun i ↦ by
          dsimp only [g]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp_nn i.1), norm_cexp_I_mul_mul,
            mul_one]
      _ < ε / 6 := htail_lt
  let φ : ℝ → (F₀ → ℂ) := fun r j ↦ Complex.exp (Complex.I * (r : ℂ) * (j.1.1 : ℂ))
  let K : Set (F₀ → ℂ) := closure (range φ)
  have hK_sub : K ⊆ Metric.closedBall (0 : F₀ → ℂ) 1 := by
    refine closure_minimal ?_ Metric.isClosed_closedBall
    rintro _ ⟨r, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    exact (norm_cexp_I_mul_mul r j.1.1).le
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : F₀ → ℂ) 1).of_isClosed_subset isClosed_closure hK_sub
  have hK_cov : K ⊆ ⋃ r : ℝ, Metric.ball (φ r) (ε / 6) := by
    intro z hz
    obtain ⟨_, ⟨r, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hz (ε / 6) (by positivity)
    exact mem_iUnion.mpr ⟨r, by rwa [Metric.mem_ball]⟩
  obtain ⟨S_fin, hS_fin⟩ :=
    hK_compact.elim_finite_subcover (fun r : ℝ ↦ Metric.ball (φ r) (ε / 6))
      (fun _ ↦ Metric.isOpen_ball) hK_cov
  let R : ℝ := ∑ s₀ ∈ S_fin, |s₀|
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let M_freq : ℝ := 1 + ∑ i ∈ F₀, |i.1|
  have hM_pos : 0 < M_freq := by
    have hnn : 0 ≤ ∑ i ∈ F₀, |i.1| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  let η : ℝ := min (1 / 2) ((ε / 6) / M_freq)
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos (by positivity) hM_pos)
  let L : ℝ := 2 * R + 2 * η
  have hL_pos : 0 < L := by linarith
  refine ⟨L, η, hL_pos, hη_pos, by linarith, fun a ↦ ?_⟩
  let r₀ : ℝ := a + η + R
  have hr₀_mem : φ r₀ ∈ K := subset_closure ⟨r₀, rfl⟩
  have hr₀_cov := hS_fin hr₀_mem
  simp only [mem_iUnion, Metric.mem_ball] at hr₀_cov
  obtain ⟨s₀, hs₀_mem, hs₀_dist⟩ := hr₀_cov
  have hs₀_le : |s₀| ≤ R := Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) hs₀_mem
  have hs₀_bounds := abs_le.mp hs₀_le
  let s : ℝ := r₀ - s₀
  refine ⟨s, ⟨by dsimp [s, r₀]; linarith, by dsimp [s, r₀, L]; linarith⟩, fun u hu t ↦ ?_⟩
  have hu_abs : |u - s| ≤ η := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hP₀_diff : ‖P₀ (t + u) - P₀ t‖ ≤ ε / 3 := by
    have hrew : P₀ (t + u) - P₀ t = ∑ i ∈ F₀, (p i : ℂ) *
        (Complex.exp (Complex.I * (t : ℂ) * (i.1 : ℂ)) *
          (Complex.exp (Complex.I * (u : ℂ) * (i.1 : ℂ)) - 1)) := by
      dsimp only [P₀]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hexp : Complex.I * ((t + u : ℝ) : ℂ) * (i.1 : ℂ) =
          Complex.I * (t : ℂ) * (i.1 : ℂ) + Complex.I * (u : ℂ) * (i.1 : ℂ) := by
        push_cast; ring
      rw [hexp, Complex.exp_add]
      ring
    rw [hrew]
    calc ‖∑ i ∈ F₀, (p i : ℂ) * (Complex.exp (Complex.I * (t : ℂ) * (i.1 : ℂ)) *
            (Complex.exp (Complex.I * (u : ℂ) * (i.1 : ℂ)) - 1))‖
        ≤ ∑ i ∈ F₀, ‖(p i : ℂ) * (Complex.exp (Complex.I * (t : ℂ) * (i.1 : ℂ)) *
            (Complex.exp (Complex.I * (u : ℂ) * (i.1 : ℂ)) - 1))‖ := norm_sum_le _ _
      _ = ∑ i ∈ F₀, p i * ‖Complex.exp (Complex.I * (u : ℂ) * (i.1 : ℂ)) - 1‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp_nn i),
            norm_cexp_I_mul_mul, one_mul]
      _ ≤ ∑ i ∈ F₀, p i * (ε / 3) := by
          refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (hp_nn i)
          have h1 : ‖Complex.exp (Complex.I * (s : ℂ) * (i.1 : ℂ)) - 1‖ < ε / 6 := by
            have hcoord : dist (φ r₀ ⟨i, hi⟩) (φ s₀ ⟨i, hi⟩) < ε / 6 :=
              (dist_pi_lt_iff (by positivity)).mp hs₀_dist ⟨i, hi⟩
            rw [dist_eq_norm] at hcoord
            have hmul_norm : ‖Complex.exp (Complex.I * (s : ℂ) * (i.1 : ℂ)) - 1‖ =
                ‖φ r₀ ⟨i, hi⟩ - φ s₀ ⟨i, hi⟩‖ := by
              have hunit := norm_cexp_I_mul_mul s₀ i.1
              calc ‖Complex.exp (Complex.I * (s : ℂ) * (i.1 : ℂ)) - 1‖
                  = ‖(Complex.exp (Complex.I * (s : ℂ) * (i.1 : ℂ)) - 1) *
                      Complex.exp (Complex.I * (s₀ : ℂ) * (i.1 : ℂ))‖ := by
                        rw [norm_mul, hunit, mul_one]
                _ = ‖φ r₀ ⟨i, hi⟩ - φ s₀ ⟨i, hi⟩‖ := by
                    dsimp only [φ, s]
                    rw [sub_mul, one_mul, ← Complex.exp_add]
                    refine congrArg norm (congrArg (· - _) (congrArg Complex.exp ?_))
                    push_cast; ring
            rwa [hmul_norm]
          have h2 : ‖Complex.exp (Complex.I * (u : ℂ) * (i.1 : ℂ)) -
              Complex.exp (Complex.I * (s : ℂ) * (i.1 : ℂ))‖ < ε / 6 := by
            have hfac : Complex.exp (Complex.I * (u : ℂ) * (i.1 : ℂ)) -
                Complex.exp (Complex.I * (s : ℂ) * (i.1 : ℂ)) =
                Complex.exp (Complex.I * (s : ℂ) * (i.1 : ℂ)) *
                  (Complex.exp (Complex.I * (((u - s) * i.1 : ℝ) : ℂ)) - 1) := by
              have hexp : Complex.I * (u : ℂ) * (i.1 : ℂ) =
                  Complex.I * (s : ℂ) * (i.1 : ℂ) +
                    Complex.I * (((u - s) * i.1 : ℝ) : ℂ) := by
                push_cast; ring
              rw [hexp, Complex.exp_add]
              ring
            have hi_le : |i.1| < M_freq := by
              have hle := Finset.single_le_sum (f := fun j : S ↦ |j.1|)
                (fun _ _ ↦ abs_nonneg _) hi
              dsimp only [M_freq]; linarith
            have hη_le : η ≤ (ε / 6) / M_freq := min_le_right _ _
            rw [hfac, norm_mul, norm_cexp_I_mul_mul, one_mul]
            calc ‖Complex.exp (Complex.I * (((u - s) * i.1 : ℝ) : ℂ)) - 1‖
                ≤ |(u - s) * i.1| := norm_cexp_I_mul_sub_one_le _
              _ = |u - s| * |i.1| := abs_mul _ _
              _ ≤ ((ε / 6) / M_freq) * |i.1| :=
                  mul_le_mul (hu_abs.trans hη_le) le_rfl (abs_nonneg _) (by positivity)
              _ < ((ε / 6) / M_freq) * M_freq :=
                  mul_lt_mul_of_pos_left hi_le (div_pos (by positivity) hM_pos)
              _ = ε / 6 := div_mul_cancel₀ _ hM_pos.ne'
          have htri := norm_add_le
            (Complex.exp (Complex.I * (u : ℂ) * (i.1 : ℂ)) -
              Complex.exp (Complex.I * (s : ℂ) * (i.1 : ℂ)))
            (Complex.exp (Complex.I * (s : ℂ) * (i.1 : ℂ)) - 1)
          rw [sub_add_sub_cancel] at htri
          linarith
      _ = (∑ i ∈ F₀, p i) * (ε / 3) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (ε / 3) := mul_le_mul_of_nonneg_right hsum_le_one (by positivity)
      _ = ε / 3 := one_mul _
  have h1 := htrunc (t + u)
  have h2 := htrunc t
  have hsplit : cdfCharFun F (t + u) - cdfCharFun F t =
      (cdfCharFun F (t + u) - P₀ (t + u)) + (P₀ (t + u) - P₀ t) - (cdfCharFun F t - P₀ t) := by
    ring
  rw [hsplit]
  have htri1 := norm_sub_le
    ((cdfCharFun F (t + u) - P₀ (t + u)) + (P₀ (t + u) - P₀ t))
    (cdfCharFun F t - P₀ t)
  have htri2 := norm_add_le (cdfCharFun F (t + u) - P₀ (t + u)) (P₀ (t + u) - P₀ t)
  linarith

/-! ### Wiener's mean-square decay for `DFcont` -/

private lemma norm_sq_cdfCharFun_eq_prod_cos (F : ℝ → ℝ) (t : ℝ) :
    ‖cdfCharFun F t‖ ^ 2 =
      ∫ z : ℝ × ℝ, Real.cos (t * (z.1 - z.2)) ∂((cdfMeasure F).prod (cdfMeasure F)) := by
  let μ := cdfMeasure F
  have hcos_int : Integrable (fun x : ℝ ↦ Real.cos (t * x)) μ :=
    Integrable.of_bound (by fun_prop) 1
      (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hsin_int : Integrable (fun x : ℝ ↦ Real.sin (t * x)) μ :=
    Integrable.of_bound (by fun_prop) 1
      (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  have hcf_split : cdfCharFun F t =
      ((∫ x : ℝ, Real.cos (t * x) ∂μ : ℝ) : ℂ) +
        ((∫ x : ℝ, Real.sin (t * x) ∂μ : ℝ) : ℂ) * Complex.I := by
    rw [cdfCharFun_apply, show cdfMeasure F = μ from rfl, charFun_apply_real]
    have heq : (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) =
        fun x : ℝ ↦ Complex.ofRealCLM (Real.cos (t * x)) +
          Complex.ofRealCLM (Real.sin (t * x)) * Complex.I := by
      ext x
      rw [← Complex.ofReal_mul, Complex.exp_mul_I]
      simp [Complex.ofReal_cos, Complex.ofReal_sin]
    rw [heq, integral_add (Complex.ofRealCLM.integrable_comp hcos_int)
      ((Complex.ofRealCLM.integrable_comp hsin_int).mul_const Complex.I),
      integral_mul_const, Complex.ofRealCLM.integral_comp_comm hcos_int,
      Complex.ofRealCLM.integral_comp_comm hsin_int]
    rfl
  rw [Complex.sq_norm, hcf_split, Complex.normSq_add_mul_I]
  have hprod_cos : (∫ x : ℝ, Real.cos (t * x) ∂μ) ^ 2 =
      ∫ z : ℝ × ℝ, Real.cos (t * z.1) * Real.cos (t * z.2) ∂(μ.prod μ) := by
    rw [sq, ← integral_prod_mul (μ := μ) (ν := μ) (fun x ↦ Real.cos (t * x))
      (fun y ↦ Real.cos (t * y))]
  have hprod_sin : (∫ x : ℝ, Real.sin (t * x) ∂μ) ^ 2 =
      ∫ z : ℝ × ℝ, Real.sin (t * z.1) * Real.sin (t * z.2) ∂(μ.prod μ) := by
    rw [sq, ← integral_prod_mul (μ := μ) (ν := μ) (fun x ↦ Real.sin (t * x))
      (fun y ↦ Real.sin (t * y))]
  have hint1 : Integrable (fun z : ℝ × ℝ ↦ Real.cos (t * z.1) * Real.cos (t * z.2)) (μ.prod μ) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [Real.abs_cos_le_one (t * z.1), Real.abs_cos_le_one (t * z.2),
        abs_nonneg (Real.cos (t * z.1)), abs_nonneg (Real.cos (t * z.2))])
  have hint2 : Integrable (fun z : ℝ × ℝ ↦ Real.sin (t * z.1) * Real.sin (t * z.2)) (μ.prod μ) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [Real.abs_sin_le_one (t * z.1), Real.abs_sin_le_one (t * z.2),
        abs_nonneg (Real.sin (t * z.1)), abs_nonneg (Real.sin (t * z.2))])
  rw [hprod_cos, hprod_sin, ← integral_add hint1 hint2]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [mul_sub, Real.cos_sub]

private lemma integral_Icc_cos_mul_eq {T : ℝ} (hT : 0 < T) (d : ℝ) :
    (1 / (2 * T)) * (∫ t in Icc (-T) T, Real.cos (t * d)) =
      if d = 0 then 1 else Real.sin (T * d) / (T * d) := by
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  split_ifs with hd
  · subst hd
    simp only [mul_zero, Real.cos_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one,
      sub_neg_eq_add, ← two_mul]
    field_simp [hT.ne']
  · have hderiv : ∀ t ∈ Set.uIcc (-T) T,
        HasDerivAt (fun s : ℝ ↦ Real.sin (s * d) / d) (Real.cos (t * d)) t := fun t _ ↦ by
      refine (((hasDerivAt_id t).mul_const d).sin.div_const d).congr_deriv ?_
      simp [mul_div_cancel_right₀ _ hd]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [neg_mul, Real.sin_neg]
    field_simp [hT.ne', hd]
    ring

private lemma tendsto_mean_sq_cdfCharFun_of_mem_DFcont {F_c : ℝ → ℝ} (hFc : F_c ∈ DFcont) :
    Tendsto (fun T : ℝ ↦ (1 / (2 * T)) * ∫ t in Icc (-T) T, ‖cdfCharFun F_c t‖ ^ 2)
      atTop (𝓝 0) := by
  have hFc_df : F_c ∈ DF := (mem_DFcont_iff.mp hFc).1
  let μ := cdfMeasure F_c
  let : NullSingletonClass μ := (mem_DFcont_iff_nullSingletonClass hFc_df).mp hFc
  let ker : ℝ → ℝ × ℝ → ℝ := fun T z ↦
    if z.1 = z.2 then 1 else Real.sin (T * (z.1 - z.2)) / (T * (z.1 - z.2))
  have hdiag_null : (μ.prod μ) {z : ℝ × ℝ | z.1 = z.2} = 0 := by
    have hmeas : MeasurableSet {z : ℝ × ℝ | z.1 = z.2} :=
      isClosed_eq continuous_fst continuous_snd |>.measurableSet
    rw [Measure.prod_apply hmeas]
    have hsing : ∀ x : ℝ, μ (Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 = z.2}) = 0 := fun x ↦ by
      have hpre : Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 = z.2} = {x} := by
        ext y; simp [eq_comm]
      rw [hpre, measure_singleton]
    simp_rw [hsing]
    simp
  have hae_ne : ∀ᵐ z ∂(μ.prod μ), z.1 ≠ z.2 := by
    rw [ae_iff]
    simpa only [not_ne_iff] using hdiag_null
  have hker_eq : ∀ {T : ℝ}, 0 < T →
      (1 / (2 * T)) * (∫ t in Icc (-T) T, ‖cdfCharFun F_c t‖ ^ 2) =
        ∫ z : ℝ × ℝ, ker T z ∂(μ.prod μ) := by
    intro T hT
    have : Fact (volume (Icc (-T) T) < ⊤) := ⟨by simp [Real.volume_Icc]⟩
    have : IsFiniteMeasure (volume.restrict (Icc (-T) T)) := ⟨by simp [Real.volume_Icc]⟩
    simp_rw [norm_sq_cdfCharFun_eq_prod_cos F_c]
    have hprod_int : Integrable (fun p : ℝ × (ℝ × ℝ) ↦ Real.cos (p.1 * (p.2.1 - p.2.2)))
        ((volume.restrict (Icc (-T) T)).prod (μ.prod μ)) :=
      Integrable.of_bound (by fun_prop) 1
        (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    rw [integral_integral_swap hprod_int, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [ker]
    rw [integral_Icc_cos_mul_eq hT (z.1 - z.2)]
    by_cases hz : z.1 = z.2 <;> simp [hz, sub_eq_zero]
  have hker_meas : ∀ T : ℝ, AEStronglyMeasurable (ker T) (μ.prod μ) := fun T ↦ by
    have hdiag_m : MeasurableSet {z : ℝ × ℝ | z.1 = z.2} :=
      isClosed_eq continuous_fst continuous_snd |>.measurableSet
    have hm : Measurable (ker T) := Measurable.ite hdiag_m measurable_const
      ((Real.continuous_sin.comp (continuous_const.mul (continuous_fst.sub continuous_snd))
        ).measurable.div (continuous_const.mul (continuous_fst.sub continuous_snd)).measurable)
    exact hm.aestronglyMeasurable
  have hker_bound : ∀ᶠ T : ℝ in atTop, ∀ᵐ z ∂(μ.prod μ), ‖ker T z‖ ≤ 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    refine ae_of_all _ fun z ↦ ?_
    dsimp only [ker]
    split_ifs with hz
    · simp
    · rw [Real.norm_eq_abs, abs_div]
      have hden_pos : 0 < |T * (z.1 - z.2)| :=
        abs_pos.mpr (mul_ne_zero hT.ne' (sub_ne_zero.mpr hz))
      exact (div_le_one hden_pos).mpr Real.abs_sin_le_abs
  have hker_lim : ∀ᵐ z ∂(μ.prod μ), Tendsto (fun T : ℝ ↦ ker T z) atTop (𝓝 0) := by
    filter_upwards [hae_ne] with z hz
    have hd_pos : 0 < |z.1 - z.2| := abs_pos.mpr (sub_ne_zero.mpr hz)
    have hinv : Tendsto (fun T : ℝ ↦ (T * |z.1 - z.2|)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Tendsto.atTop_mul_const hd_pos tendsto_id)
    refine squeeze_zero_norm' ?_ hinv
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    dsimp only [ker]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_pos hT]
    calc |Real.sin (T * (z.1 - z.2))| / (T * |z.1 - z.2|)
        ≤ 1 / (T * |z.1 - z.2|) :=
          div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
      _ = (T * |z.1 - z.2|)⁻¹ := one_div _
  have htend_ker : Tendsto (fun T : ℝ ↦ ∫ z : ℝ × ℝ, ker T z ∂(μ.prod μ)) atTop (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall hker_meas) hker_bound (integrable_const (1 : ℝ)) hker_lim
  refine htend_ker.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact (hker_eq hT).symm

/-! ### Proof of Khartov's discrete-part separation lemma (`\label{lm_fdsep0}`) -/

private lemma exists_mem_Icc_lt_of_setIntegral_sq_lt {g : ℝ → ℝ} (hg_cont : Continuous g)
    {α β r : ℝ} (hαβ : α < β) (hr : 0 < r)
    (hint : ∫ x in Icc α β, g x ^ 2 < (β - α) * r ^ 2) :
    ∃ x ∈ Icc α β, g x < r := by
  by_contra hno
  push Not at hno
  have hge : (β - α) * r ^ 2 ≤ ∫ x in Icc α β, g x ^ 2 := by
    have hconst : ∫ _ in Icc α β, r ^ 2 = (β - α) * r ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hαβ.le)]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Icc]))
      (hg_cont.pow 2).integrableOn_Icc measurableSet_Icc fun x hx ↦ ?_
    exact pow_le_pow_left₀ hr.le (hno x hx) 2
  linarith

/-- Uniform positive lower bound formulation of `\label{lm_fdsep0}`: if a mixture
`F = c_d * F_d + (1 - c_d) * F_c` with `c_d ∈ [0, 1]`, `c_d > 0`, `F_d ∈ DFdisc`, and
`F_c ∈ DFcont` belongs to `RID`, then `∃ δ > 0, ∀ t : ℝ, δ ≤ ‖cdfCharFun F_d t‖`. -/
theorem exists_pos_le_norm_cdfCharFun_of_mem_RID_mix_disc_cont {F F_d F_c : ℝ → ℝ} {c_d : ℝ}
    (hc : c_d ∈ Icc (0 : ℝ) 1) (hFd : F_d ∈ DFdisc) (hFc : F_c ∈ DFcont)
    (hF : ∀ x : ℝ, F x = c_d * F_d x + (1 - c_d) * F_c x)
    (hF_rid : F ∈ RID) (hc_pos : 0 < c_d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, δ ≤ ‖cdfCharFun F_d t‖ := by
  have hFd_df : F_d ∈ DF := (mem_DFdisc_iff.mp hFd).1
  have hFc_df : F_c ∈ DF := (mem_DFcont_iff.mp hFc).1
  have hcf_mix : ∀ t : ℝ, cdfCharFun F t =
      (c_d : ℂ) * cdfCharFun F_d t + (1 - (c_d : ℂ)) * cdfCharFun F_c t := fun t ↦ by
    rw [show F = fun x ↦ c_d * F_d x + (1 - c_d) * F_c x from funext hF]
    exact cdfCharFun_convexComb hFd_df hFc_df hc t
  obtain ⟨L₀, η₀, hL₀_pos, hη₀_pos, _, hbohr₀⟩ :=
    exists_almostPeriod_Icc_of_mem_DFdisc hFd (ε := 1 / 4) (by norm_num)
  obtain ⟨κ, hκ_pos, hκ_bound⟩ :=
    (mem_RID_iff.mp hF_rid).2.exists_pos_mul_sq_norm_charFun_le hL₀_pos.le
  let γ : ℝ := κ * (c_d / 2) ^ 2
  have hγ_pos : 0 < γ := mul_pos hκ_pos (pow_pos (half_pos hc_pos) 2)
  by_contra hnot
  let ε : ℝ := min (γ / 8) (c_d / 8)
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hex_small : ∃ t_ε : ℝ, ‖cdfCharFun F_d t_ε‖ < ε := by
    by_contra hall
    push Not at hall
    exact hnot ⟨ε, hε_pos, hall⟩
  obtain ⟨t_ε, ht_ε⟩ := hex_small
  obtain ⟨L₁, η₁, hL₁_pos, hη₁_pos, _, hbohr₁⟩ :=
    exists_almostPeriod_Icc_of_mem_DFdisc hFd hε_pos
  let D : ℝ := L₁ + L₀
  have hD_pos : 0 < D := add_pos hL₁_pos hL₀_pos
  let η_int : ℝ := min ((2 * η₁) * ε ^ 2) ((2 * η₀) * (c_d / 4) ^ 2)
  have hη_int_pos : 0 < η_int :=
    lt_min (mul_pos (by positivity) (sq_pos_of_pos hε_pos))
      (mul_pos (by positivity) (pow_pos (by positivity) 2))
  have hg_cont : Continuous (fun w : ℝ ↦ ‖cdfCharFun F_c w‖) := by
    simp only [cdfCharFun_apply]
    exact Continuous.norm continuous_charFun
  obtain ⟨k, hk_int⟩ : ∃ k : ℕ,
      ∫ w in Icc (t_ε + (k : ℝ) * D) (t_ε + ((k : ℝ) + 1) * D),
        ‖cdfCharFun F_c w‖ ^ 2 < η_int := by
    by_contra hall_ge
    push Not at hall_ge
    let T_seq : ℕ → ℝ := fun n ↦ |t_ε| + ((n + 1 : ℕ) : ℝ) * D
    have hT_pos : ∀ n : ℕ, 0 < T_seq n := fun n ↦
      add_pos_of_nonneg_of_pos (abs_nonneg _) (mul_pos (by positivity) hD_pos)
    have hT_top : Tendsto T_seq atTop atTop :=
      tendsto_const_nhds.add_atTop
        (Tendsto.atTop_mul_const hD_pos
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    have hmean_zero := (tendsto_mean_sq_cdfCharFun_of_mem_DFcont hFc).comp hT_top
    have hlow_seq : ∀ n : ℕ,
        (((n + 1 : ℕ) : ℝ) * η_int) / (2 * T_seq n) ≤
          (1 / (2 * T_seq n)) *
            ∫ w in Icc (-T_seq n) (T_seq n), ‖cdfCharFun F_c w‖ ^ 2 := fun n ↦ by
      have hmul_nn : 0 ≤ ((n + 1 : ℕ) : ℝ) * D := by positivity
      have hsum_le : ((n + 1 : ℕ) : ℝ) * η_int ≤
          ∫ w in Icc (-T_seq n) (T_seq n), ‖cdfCharFun F_c w‖ ^ 2 := by
        have hstep_eq : ∀ j : ℕ,
            ∫ w in Icc (t_ε + (j : ℝ) * D) (t_ε + ((j : ℝ) + 1) * D),
              ‖cdfCharFun F_c w‖ ^ 2 =
            ∫ w in (t_ε + (j : ℝ) * D)..(t_ε + ((j : ℝ) + 1) * D),
              ‖cdfCharFun F_c w‖ ^ 2 := fun j ↦ by
          rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
            ← intervalIntegral.integral_of_le (by linarith)]
        have hadj : (∑ j ∈ Finset.range (n + 1),
            ∫ w in (t_ε + (j : ℝ) * D)..(t_ε + ((j : ℝ) + 1) * D),
              ‖cdfCharFun F_c w‖ ^ 2) =
            ∫ w in t_ε..(t_ε + ((n + 1 : ℕ) : ℝ) * D), ‖cdfCharFun F_c w‖ ^ 2 := by
          have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (n := n + 1)
            (a := fun j : ℕ ↦ t_ε + (j : ℝ) * D)
            (fun j _ ↦ Continuous.intervalIntegrable (hg_cont.pow 2) _ _)
          simpa using h
        have hsub_icc : Icc t_ε (t_ε + ((n + 1 : ℕ) : ℝ) * D) ⊆ Icc (-T_seq n) (T_seq n) := by
          intro w hw
          have habs := le_abs_self t_ε
          have hneg_abs := neg_abs_le t_ε
          dsimp only [T_seq]
          exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
        calc ((n + 1 : ℕ) : ℝ) * η_int
            = ∑ _ ∈ Finset.range (n + 1), η_int := by simp
          _ ≤ ∑ j ∈ Finset.range (n + 1),
                ∫ w in Icc (t_ε + (j : ℝ) * D) (t_ε + ((j : ℝ) + 1) * D),
                  ‖cdfCharFun F_c w‖ ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ hall_ge j
          _ = ∫ w in t_ε..(t_ε + ((n + 1 : ℕ) : ℝ) * D), ‖cdfCharFun F_c w‖ ^ 2 := by
              simp_rw [hstep_eq]; exact hadj
          _ = ∫ w in Icc t_ε (t_ε + ((n + 1 : ℕ) : ℝ) * D), ‖cdfCharFun F_c w‖ ^ 2 := by
              rw [intervalIntegral.integral_of_le (by linarith),
                Measure.restrict_congr_set Ioc_ae_eq_Icc]
          _ ≤ ∫ w in Icc (-T_seq n) (T_seq n), ‖cdfCharFun F_c w‖ ^ 2 :=
              setIntegral_mono_set (hg_cont.pow 2).integrableOn_Icc
                (ae_of_all _ fun _ ↦ sq_nonneg _) hsub_icc.eventuallySubset
      have hTn : 0 < T_seq n := hT_pos n
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hsum_le (by positivity)
    have hN_large : ∃ n : ℕ, |t_ε| ≤ ((n + 1 : ℕ) : ℝ) * D := by
      obtain ⟨n, hn⟩ := exists_nat_gt (|t_ε| / D)
      refine ⟨n, ?_⟩
      have h1 : |t_ε| / D ≤ ((n + 1 : ℕ) : ℝ) :=
        hn.le.trans (by exact_mod_cast Nat.le_succ n)
      exact (div_le_iff₀ hD_pos).mp h1
    obtain ⟨n₀, hn₀⟩ := hN_large
    have hlow_const : ∀ n ≥ n₀, η_int / (4 * D) ≤
        (1 / (2 * T_seq n)) *
          ∫ w in Icc (-T_seq n) (T_seq n), ‖cdfCharFun F_c w‖ ^ 2 := by
      intro n hn
      refine le_trans ?_ (hlow_seq n)
      have hn_le : ((n₀ + 1 : ℕ) : ℝ) * D ≤ ((n + 1 : ℕ) : ℝ) * D :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hn 1) hD_pos.le
      have h2T : 2 * T_seq n ≤ 4 * (((n + 1 : ℕ) : ℝ) * D) := by
        dsimp only [T_seq]
        linarith
      have hTn : 0 < T_seq n := hT_pos n
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hη_int_pos]
    have hev_lt := hmean_zero.eventually (gt_mem_nhds (by positivity : 0 < η_int / (4 * D)))
    obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp hev_lt
    let m := max n₀ n₁
    have hlt := hn₁ m (le_max_right _ _)
    have hge := hlow_const m (le_max_left _ _)
    dsimp only [Function.comp_def] at hlt
    linarith
  obtain ⟨s_k, hs_k_mem, hs_k_ap⟩ := hbohr₁ ((k : ℝ) * D)
  let α₁ : ℝ := t_ε + s_k - η₁
  let β₁ : ℝ := t_ε + s_k + η₁
  have hsub₁ : Icc α₁ β₁ ⊆ Icc (t_ε + (k : ℝ) * D) (t_ε + ((k : ℝ) + 1) * D) := by
    intro w hw
    dsimp only [α₁, β₁, D] at hw ⊢
    exact ⟨by linarith [hs_k_mem.1, hw.1], by linarith [hs_k_mem.2, hw.2, hL₀_pos]⟩
  have hint₁ : ∫ w in Icc α₁ β₁, ‖cdfCharFun F_c w‖ ^ 2 < (β₁ - α₁) * ε ^ 2 := by
    have hle : ∫ w in Icc α₁ β₁, ‖cdfCharFun F_c w‖ ^ 2 ≤
        ∫ w in Icc (t_ε + (k : ℝ) * D) (t_ε + ((k : ℝ) + 1) * D), ‖cdfCharFun F_c w‖ ^ 2 :=
      setIntegral_mono_set (hg_cont.pow 2).integrableOn_Icc
        (ae_of_all _ fun _ ↦ sq_nonneg _) hsub₁.eventuallySubset
    have hlen : β₁ - α₁ = 2 * η₁ := by dsimp [α₁, β₁]; ring
    rw [hlen]
    exact hle.trans_lt (hk_int.trans_le (min_le_left _ _))
  obtain ⟨τ, hτ_mem, hFc_τ⟩ :=
    exists_mem_Icc_lt_of_setIntegral_sq_lt hg_cont (by dsimp [α₁, β₁]; linarith) hε_pos hint₁
  have hu_mem : τ - t_ε ∈ Icc (s_k - η₁) (s_k + η₁) := by
    dsimp only [α₁, β₁] at hτ_mem
    exact ⟨by linarith [hτ_mem.1], by linarith [hτ_mem.2]⟩
  have hFd_τ : ‖cdfCharFun F_d τ‖ < 2 * ε := by
    have hap := hs_k_ap (τ - t_ε) hu_mem t_ε
    rw [add_sub_cancel] at hap
    have htri := norm_add_le (cdfCharFun F_d τ - cdfCharFun F_d t_ε) (cdfCharFun F_d t_ε)
    rw [sub_add_cancel] at htri
    linarith
  have hF_τ_lt : ‖cdfCharFun F τ‖ < γ / 2 := by
    rw [hcf_mix τ, show (1 : ℂ) - (c_d : ℂ) = ((1 - c_d : ℝ) : ℂ) by push_cast; rfl]
    have htri := norm_add_le ((c_d : ℂ) * cdfCharFun F_d τ)
      (((1 - c_d : ℝ) : ℂ) * cdfCharFun F_c τ)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.1,
      Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hc.2)] at htri
    have hε_γ : ε ≤ γ / 8 := min_le_left _ _
    nlinarith [hc.1, hc.2, norm_nonneg (cdfCharFun F_d τ), norm_nonneg (cdfCharFun F_c τ)]
  obtain ⟨s₀, hs₀_mem, hs₀_ap⟩ := hbohr₀ τ
  let α₀ : ℝ := s₀ - η₀
  let β₀ : ℝ := s₀ + η₀
  have hsub₀ : Icc α₀ β₀ ⊆ Icc (t_ε + (k : ℝ) * D) (t_ε + ((k : ℝ) + 1) * D) := by
    intro w hw
    dsimp only [α₀, β₀] at hw
    dsimp only [α₁, β₁] at hτ_mem
    dsimp only [D]
    exact ⟨by linarith [hw.1, hs₀_mem.1, hτ_mem.1, hs_k_mem.1],
      by linarith [hw.2, hs₀_mem.2, hτ_mem.2, hs_k_mem.2]⟩
  have hint₀ : ∫ w in Icc α₀ β₀, ‖cdfCharFun F_c w‖ ^ 2 < (β₀ - α₀) * (c_d / 4) ^ 2 := by
    have hle : ∫ w in Icc α₀ β₀, ‖cdfCharFun F_c w‖ ^ 2 ≤
        ∫ w in Icc (t_ε + (k : ℝ) * D) (t_ε + ((k : ℝ) + 1) * D), ‖cdfCharFun F_c w‖ ^ 2 :=
      setIntegral_mono_set (hg_cont.pow 2).integrableOn_Icc
        (ae_of_all _ fun _ ↦ sq_nonneg _) hsub₀.eventuallySubset
    have hlen : β₀ - α₀ = 2 * η₀ := by dsimp [α₀, β₀]; ring
    rw [hlen]
    exact hle.trans_lt (hk_int.trans_le (min_le_right _ _))
  obtain ⟨w₀, hw₀_mem, hFc_w₀⟩ :=
    exists_mem_Icc_lt_of_setIntegral_sq_lt hg_cont (by dsimp [α₀, β₀]; linarith)
      (by positivity) hint₀
  let a : ℝ := w₀ - τ
  have ha_abs : |a| ≤ L₀ := by
    dsimp only [a]
    dsimp only [α₀, β₀] at hw₀_mem
    rw [abs_le]
    exact ⟨by linarith [hw₀_mem.1, hs₀_mem.1, hL₀_pos], by linarith [hw₀_mem.2, hs₀_mem.2]⟩
  have hFd_w₀ : 3 / 4 ≤ ‖cdfCharFun F_d (τ + a)‖ := by
    have hap := hs₀_ap w₀ hw₀_mem 0
    have hcf0 : cdfCharFun F_d 0 = 1 := by simp [cdfCharFun_apply]
    rw [zero_add, hcf0] at hap
    have hw_eq : τ + a = w₀ := by dsimp [a]; ring
    rw [hw_eq]
    have htri := norm_add_le (cdfCharFun F_d w₀) (1 - cdfCharFun F_d w₀)
    have hnorm_rev : ‖(1 : ℂ) - cdfCharFun F_d w₀‖ < 1 / 4 := by
      rwa [norm_sub_rev]
    rw [add_sub_cancel, norm_one] at htri
    linarith
  have hF_w₀_ge : c_d / 2 ≤ ‖cdfCharFun F (τ + a)‖ := by
    have hw_eq : τ + a = w₀ := by dsimp [a]; ring
    rw [hcf_mix (τ + a), show (1 : ℂ) - (c_d : ℂ) = ((1 - c_d : ℝ) : ℂ) by push_cast; rfl]
    have htri := norm_sub_le
      ((c_d : ℂ) * cdfCharFun F_d (τ + a) + ((1 - c_d : ℝ) : ℂ) * cdfCharFun F_c (τ + a))
      (((1 - c_d : ℝ) : ℂ) * cdfCharFun F_c (τ + a))
    rw [add_sub_cancel_right, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.1,
      Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hc.2)] at htri
    rw [← hw_eq] at hFc_w₀
    nlinarith [hc.1, hc.2, norm_nonneg (cdfCharFun F_c (τ + a))]
  have hlow := hκ_bound τ a ha_abs
  simp only [← cdfCharFun_apply] at hlow
  have hsq_ge : (c_d / 2) ^ 2 ≤ ‖cdfCharFun F (τ + a)‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hF_w₀_ge 2
  have hγ_le : γ ≤ ‖cdfCharFun F τ‖ := by
    dsimp only [γ]
    exact (mul_le_mul_of_nonneg_left hsq_ge hκ_pos.le).trans hlow
  linarith

/-- **Khartov's discrete-part characteristic-function separation lemma** (`\label{lm_fdsep0}`):
if `F(x) = c_d F_d(x) + (1 - c_d) F_c(x)` (`x ∈ ℝ`) with `c_d ∈ [0, 1]`, `F_d ∈ DFdisc`,
`F_c ∈ DFcont`, `F ∈ RID`, and `c_d > 0`, then `inf_{t ∈ ℝ} |f_d(t)| > 0`. -/
theorem lm_fdsep0 {F F_d F_c : ℝ → ℝ} {c_d : ℝ}
    (hc : c_d ∈ Icc (0 : ℝ) 1) (hFd : F_d ∈ DFdisc) (hFc : F_c ∈ DFcont)
    (hF : ∀ x : ℝ, F x = c_d * F_d x + (1 - c_d) * F_c x)
    (hF_rid : F ∈ RID) (hc_pos : 0 < c_d) :
    0 < ⨅ t : ℝ, ‖cdfCharFun F_d t‖ :=
  pos_ciInf_norm_cdfCharFun_iff.mpr
    (exists_pos_le_norm_cdfCharFun_of_mem_RID_mix_disc_cont hc hFd hFc hF hF_rid hc_pos)

end Papers.arxiv_2510_24219
