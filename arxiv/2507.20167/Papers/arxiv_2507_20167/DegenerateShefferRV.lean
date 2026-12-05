module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Degenerate
   Sheffer-type polynomials and degenerate Sheffer polynomials associated with a random variable",
   arXiv:2507.20167, https://arxiv.org/abs/2507.20167. Original paper copyright (c) 2025 Taekyun Kim
   and Dae San Kim, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or arXiv is implied. See README.md.
-/

public import Papers.arxiv_2507_20167.HigherOrderDegenerate
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Moments.MGFAnalytic
public import TauCeti.Analysis.Analytic.TaylorSeries

/-!
# Degenerate Sheffer Polynomials Associated with a Random Variable

Formalization of the first half of Section 3 of Taekyun Kim and Dae San Kim, *Degenerate
Sheffer-type polynomials and degenerate Sheffer polynomials associated with a random variable*
(`TK_Kim_136.tex`, `arXiv:2507.20167`), covering the MGF
existence hypothesis (Eq. (24)), the degenerate Sheffer polynomials $S_{n,\lambda}^Y(x)$
associated with a real random variable $Y$ (Eq. (25)), and Theorems 3.1–3.4 (Eqs. (26)–(32)).

## Main declarations

- **Real degenerate logarithm & exponential bridge**: `degenerateLog`,
  `degenerateExp_eq_exp_degenerateLog_mul`, `analyticAt_degenerateLog_zero`,
  `taylorSeries_degenerateLog`.
- **Moment generating series & degenerate Sheffer polynomials $S_{n,\lambda}^Y(x)$**:
  `zero_mem_interior_integrableExpSet_iff`, `degExpMomentSeries`, `degenerateShefferRVSeries`,
  `degenerateShefferRV`, `degenerateShefferRVNum`, `eventually_hasSum_degenerateShefferRV`.
- **General properties & special distributions (Theorems 3.1–3.4)**:
  `integral_degenerateShefferRV_add` (Theorem 3.1),
  `degenerateShefferRV_add_rv` and `degenerateShefferRV_eq_sum_choose` (Theorem 3.2),
  `degenerateShefferRV_uniform` (Theorem 3.3),
  `degenerateShefferRV_bernoulliHalf` (Theorem 3.4).

## Source correspondence

- **Section 3, Eq. (24) (`lines 350–353`)**: `zero_mem_interior_integrableExpSet_iff`.
- **Section 3, Eq. (25) (`lines 358–361`)**: `degExpMomentSeries`,
  `degenerateShefferRVSeries`, `degenerateShefferRV`, `eventually_hasSum_degenerateShefferRV`.
- **Section 3, Theorem 3.1 (`lines 369–374`, Eq. (26))**:
  `integral_degenerateShefferRV_add`.
- **Section 3, Theorem 3.2 (`lines 389–398`, Eqs. (27)–(28))**:
  `degenerateShefferRV_add_rv`, `degenerateShefferRV_eq_sum_choose`.
- **Section 3, Theorem 3.3 (`lines 410–415`, Eqs. (29)–(30))**:
  `degenerateShefferRV_uniform`.
- **Section 3, Theorem 3.4 (`lines 425–430`, Eqs. (31)–(32))**:
  `degenerateShefferRV_bernoulliHalf`.

## Formalization notes

1. Line 396 of `TK_Kim_136.tex` (second display of Theorem 3.2) prints $S_{1,\lambda}^{Y_1}(x)$
   instead of $S_{n,\lambda}^{Y_1}(x)$ on the left-hand side of the Appell expansion; see
   `degenerateShefferRV_eq_sum_choose` and `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2507_20167

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Filter Bernoulli
open scoped PowerSeries Topology ENNReal NNReal

private lemma ratCast_mul_factorial_inv_rv {n k : ℕ} (hkn : k ≤ n) :
    (n.factorial : ℝ) * ((k.factorial : ℝ)⁻¹) * (((n - k).factorial : ℝ)⁻¹) =
      (n.choose k : ℝ) := by
  have hch : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  field_simp [hk0, hnk0]; linarith

private lemma integrable_sum_range_rv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {f : ℕ → Ω → ℝ} (hf : ∀ k < n, Integrable (f k) P) :
    Integrable (fun ω ↦ ∑ k ∈ Finset.range n, f k ω) P := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)).add (hf n (Nat.lt_succ_self n))

private lemma integral_sum_range_rv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {f : ℕ → Ω → ℝ} (hf : ∀ k < n, Integrable (f k) P) :
    (∫ ω, ∑ k ∈ Finset.range n, f k ω ∂P) = ∑ k ∈ Finset.range n, ∫ ω, f k ω ∂P := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    rw [integral_add (integrable_sum_range_rv fun k hk ↦ hf k (Nat.lt_succ_of_lt hk))
      (hf n (Nat.lt_succ_self n)), ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)]

/-! ### Real degenerate logarithm and exponential-MGF bridge -/

/-- The real degenerate logarithm $L_\lambda(t) = \frac{\log(1 + \lambda t)}{\lambda}$ for
$\lambda \neq 0$, extended continuously at $\lambda = 0$ by $L_0(t) = t$. -/
noncomputable def degenerateLog (lam t : ℝ) : ℝ :=
  if lam = 0 then t else Real.log (1 + lam * t) / lam

/-- Definitional formula for `degenerateLog`. -/
theorem degenerateLog_def (lam t : ℝ) :
    degenerateLog lam t = if lam = 0 then t else Real.log (1 + lam * t) / lam := rfl

@[simp, grind =]
theorem degenerateLog_zero_left (t : ℝ) : degenerateLog 0 t = t := by
  simp [degenerateLog_def]

/-- Evaluation formula $L_\lambda(t) = \frac{\log(1 + \lambda t)}{\lambda}$ for $\lambda \neq 0$. -/
theorem degenerateLog_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (t : ℝ) :
    degenerateLog lam t = Real.log (1 + lam * t) / lam := by
  simp [degenerateLog_def, hlam]

@[simp, grind =]
theorem degenerateLog_zero_right (lam : ℝ) : degenerateLog lam 0 = 0 := by
  by_cases h : lam = 0 <;> simp [degenerateLog_def, h]

/-- Bridge identity $e_\lambda^x(t) = \exp(L_\lambda(t) \cdot x)$ whenever $1 + \lambda t > 0$. -/
theorem degenerateExp_eq_exp_degenerateLog_mul {lam : ℝ} (x t : ℝ) (hpos : 0 < 1 + lam * t) :
    Real.degenerateExp lam x t = Real.exp (degenerateLog lam t * x) := by
  by_cases h : lam = 0
  · subst h; simp [mul_comm]
  · rw [Real.degenerateExp_of_ne_zero h, degenerateLog_of_ne_zero h, Real.rpow_def_of_pos hpos]
    congr 1; ring

private lemma abs_mul_lt_one_of_lt_inv_norm_rv {lam t : ℝ} (ht : |t| < (|lam| + 1)⁻¹) :
    |lam * t| < 1 := by
  have hpos : 0 < |lam| + 1 := by positivity
  have hmul : (|lam| + 1) * |t| < 1 := calc
    (|lam| + 1) * |t| < (|lam| + 1) * (|lam| + 1)⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ hpos.ne'
  rw [abs_mul]; nlinarith [abs_nonneg t]

private lemma hasFPowerSeriesOnBall_degenerateLog (lam : ℝ) :
    HasFPowerSeriesOnBall (degenerateLog lam)
      (.ofScalars ℝ fun n ↦
        match n with
        | 0 => 0
        | k + 1 => (-lam) ^ k / (k + 1 : ℝ))
      0 (((‖lam‖₊ + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  let r0 : ℝ≥0 := (‖lam‖₊ + 1)⁻¹
  let c : ℕ → ℝ := fun n ↦ match n with | 0 => 0 | k + 1 => (-lam) ^ k / (k + 1 : ℝ)
  let p : FormalMultilinearSeries ℝ ℝ ℝ := .ofScalars ℝ c
  have hr0_pos : (0 : ℝ≥0) < r0 := by dsimp only [r0]; positivity
  have hrad : (r0 : ℝ≥0∞) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr_real : (r : ℝ) < (|lam| + 1)⁻¹ := by
      simpa [r0, Real.norm_eq_abs] using (mod_cast hr : (r : ℝ) < r0)
    have hlt : |lam * (r : ℝ)| < 1 := abs_mul_lt_one_of_lt_inv_norm_rv
      (by simpa [abs_of_nonneg r.coe_nonneg] using hr_real)
    have hgeom : Summable fun k : ℕ ↦ (r : ℝ) * |lam * (r : ℝ)| ^ k :=
      (summable_geometric_of_abs_lt_one (by rwa [abs_abs])).mul_left (r : ℝ)
    have hdom : Summable fun k : ℕ ↦ ‖p.coeff (k + 1) * (r : ℝ) ^ (k + 1)‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hgeom
      dsimp only [p, c]
      rw [FormalMultilinearSeries.coeff_ofScalars, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
        abs_neg, abs_of_nonneg (pow_nonneg r.coe_nonneg (k + 1)),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k + 1 : ℝ))]
      have hdiv : |lam| ^ k / (k + 1 : ℝ) ≤ |lam| ^ k :=
        div_le_self (by positivity) (by linarith [(Nat.cast_nonneg (α := ℝ) k)])
      calc
        |lam| ^ k / (k + 1 : ℝ) * (r : ℝ) ^ (k + 1)
            ≤ |lam| ^ k * (r : ℝ) ^ (k + 1) := by gcongr
        _ = (r : ℝ) * |lam * (r : ℝ)| ^ k := by
              rw [abs_mul, abs_of_nonneg r.coe_nonneg, mul_pow, pow_succ]; ring
    have hsum_all : Summable fun n : ℕ ↦ ‖p.coeff n * (r : ℝ) ^ n‖ :=
      (summable_nat_add_iff 1).mp hdom
    refine p.le_radius_of_tendsto (l := 0) (hsum_all.tendsto_atTop_zero.congr fun n ↦ ?_)
    simp [norm_mul, Real.norm_eq_abs, mul_comm]
  refine ⟨hrad, ENNReal.coe_pos.mpr hr0_pos, fun {y} hy ↦ ?_⟩
  rw [zero_add]
  have hy_lt : |y| < (|lam| + 1)⁻¹ := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr hr0_pos)] at hy
    simpa [r0, coe_nnNorm, Real.norm_eq_abs] using hy
  have hlt := abs_mul_lt_one_of_lt_inv_norm_rv hy_lt
  have h0 : p 0 (fun _ ↦ y) = 0 := by simp [p, c]
  suffices htail : HasSum (fun k : ℕ ↦ p (k + 1) (fun _ ↦ y)) (degenerateLog lam y) by
    have hshift := (hasSum_nat_add_iff (f := fun n : ℕ ↦ p n (fun _ ↦ y)) 1).mp htail
    rwa [Finset.sum_range_one, h0, add_zero] at hshift
  by_cases hlam : lam = 0
  · subst hlam
    have hsingle : HasSum (fun k : ℕ ↦ p (k + 1) (fun _ ↦ y)) (p 1 (fun _ ↦ y)) := by
      refine hasSum_single 0 fun k hk ↦ ?_
      simp [p, c, hk]
    refine hsingle.congr_fun (fun _ ↦ rfl) |>.trans_eq ?_
    simp [p, c]
  · by_cases hy0 : y = 0
    · subst hy0
      have hzero : HasSum (fun k : ℕ ↦ p (k + 1) (fun _ ↦ (0 : ℝ))) 0 := by
        refine (hasSum_zero (α := ℝ)).congr_fun fun k ↦ ?_
        simp [p, c]
      simp
    · have hdae := (Real.hasSum_daeheeNumber_div_factorial hlt (mul_ne_zero hlam hy0)).mul_left y
      refine hdae.congr_fun (fun k ↦ ?_) |>.trans_eq ?_
      · have hq : (daeheeNumber k : ℝ) / (k.factorial : ℝ) = (-1 : ℝ) ^ k / ((k : ℝ) + 1) := by
          exact_mod_cast daeheeNumber_div_factorial k
        have hrhs : y * ((daeheeNumber k : ℝ) * ((lam * y) ^ k / (k.factorial : ℝ))) =
            y * (((daeheeNumber k : ℝ) / (k.factorial : ℝ)) * (lam * y) ^ k) := by ring
        rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff,
          FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, hrhs, hq]
        dsimp only [c]
        have hneg : (-lam) ^ k = (-1 : ℝ) ^ k * lam ^ k := by rw [neg_eq_neg_one_mul, mul_pow]
        rw [hneg, mul_pow, pow_succ]
        ring
      · rw [degenerateLog_of_ne_zero hlam]
        field_simp [hlam, hy0]

/-- Real analyticity of `degenerateLog lam` at `t = 0`. -/
theorem analyticAt_degenerateLog_zero (lam : ℝ) : AnalyticAt ℝ (degenerateLog lam) 0 :=
  (hasFPowerSeriesOnBall_degenerateLog lam).analyticAt

/-- Taylor series of `degenerateLog lam` at `t = 0` equals `PowerSeries.degLog lam`. -/
theorem taylorSeries_degenerateLog (lam : ℝ) :
    TauCeti.taylorSeries (degenerateLog lam) 0 = (PowerSeries.degLog lam : ℝ⟦X⟧) := by
  have hp := (hasFPowerSeriesOnBall_degenerateLog lam).hasFPowerSeriesAt
  ext n
  rw [hp.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars]
  cases n with
  | zero => simp
  | succ k =>
    rw [PowerSeries.coeff_degLog_succ, eq_ratCast]
    push_cast; ring

/-- Analyticity, value at `0`, and Taylor series of `dslope (degenerateLog lam) 0`. -/
theorem analyticAt_dslope_degenerateLog_zero (lam : ℝ) :
    AnalyticAt ℝ (dslope (degenerateLog lam) 0) 0 ∧
      dslope (degenerateLog lam) 0 0 = 1 ∧
      TauCeti.taylorSeries (dslope (degenerateLog lam) 0) 0 =
        PowerSeries.rescale lam (PowerSeries.daehee ℝ) := by
  have hd := (hasFPowerSeriesOnBall_degenerateLog lam).hasFPowerSeriesAt.dslope_fslope
  have h0 : dslope (degenerateLog lam) 0 0 = 1 := by
    rw [← hd.coeff_zero 1, ← FormalMultilinearSeries.coeff, FormalMultilinearSeries.coeff_fslope,
      FormalMultilinearSeries.coeff_ofScalars]
    simp
  refine ⟨hd.analyticAt, h0, ?_⟩
  ext k
  rw [hd.coeff_taylorSeries, FormalMultilinearSeries.coeff_fslope,
    FormalMultilinearSeries.coeff_ofScalars, PowerSeries.coeff_rescale,
    PowerSeries.coeff_daehee, daeheeNumber_div_factorial, eq_ratCast]
  push_cast
  have hneg : (-lam) ^ k = lam ^ k * (-1 : ℝ) ^ k := by
    rw [neg_eq_neg_one_mul, mul_pow, mul_comm]
  rw [hneg]
  ring

/-! ### Moment generating function assumption and `degExpMomentSeries` -/

/-- Equivalence between `0 ∈ interior (integrableExpSet Y P)` and existence of an exponential
moment neighborhood `(-r, r)` around `0` (Section 3, Eq. (24)). -/
theorem zero_mem_interior_integrableExpSet_iff {Ω : Type*} [MeasurableSpace Ω]
    (Y : Ω → ℝ) (P : Measure Ω) :
    (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet Y P) ↔
      ∃ r > 0, ∀ t : ℝ, |t| < r → Integrable (fun ω ↦ Real.exp (t * Y ω)) P := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨fun ⟨r, hr, hsub⟩ ↦ ⟨r, hr, fun t ht ↦ ?_⟩,
    fun ⟨r, hr, hsub⟩ ↦ ⟨r, hr, fun t ht ↦ ?_⟩⟩
  · exact hsub (by simpa [Metric.mem_ball, dist_zero_right] using ht)
  · exact hsub t (by simpa [Metric.mem_ball, dist_zero_right] using ht)

/-- Integrability of all polynomial moments `Y ^ k` when the MGF of `Y` exists near `0`. -/
theorem integrable_pow_of_zero_mem_interior_integrableExpSet {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} (hY : AEMeasurable Y P)
    (hmgf : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet Y P)) (k : ℕ) :
    Integrable (fun ω ↦ Y ω ^ k) P := by
  obtain ⟨r, hr, hsub⟩ := (zero_mem_interior_integrableExpSet_iff Y P).mp hmgf
  let u : ℝ := r / 2
  have hu : 0 < u := by dsimp only [u]; positivity
  have hint_pos : Integrable (fun ω ↦ Real.exp (u * Y ω)) P :=
    hsub u (by rw [abs_of_pos hu]; dsimp only [u]; linarith)
  have hint_neg : Integrable (fun ω ↦ Real.exp ((-u) * Y ω)) P :=
    hsub (-u) (by rw [abs_neg, abs_of_pos hu]; dsimp only [u]; linarith)
  have hmeas_k : AEStronglyMeasurable (fun ω ↦ Y ω ^ k) P :=
    ((continuous_pow k).aemeasurable.comp_aemeasurable hY).aestronglyMeasurable
  refine Integrable.mono' ((hint_pos.add hint_neg).const_mul ((k.factorial : ℝ) / u ^ k))
    hmeas_k (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  have hsum_le := Real.sum_le_exp_of_nonneg (x := u * |Y ω|) (by positivity) (k + 1)
  have hterm_le : (u * |Y ω|) ^ k / (k.factorial : ℝ) ≤ Real.exp (u * |Y ω|) :=
    (Finset.single_le_sum (fun i _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans hsum_le
  have hexp_abs : Real.exp (u * |Y ω|) ≤ Real.exp (u * Y ω) + Real.exp ((-u) * Y ω) := by
    rcases le_total 0 (Y ω) with hy | hy
    · rw [abs_of_nonneg hy]
      linarith [Real.exp_pos ((-u) * Y ω)]
    · rw [abs_of_nonpos hy, mul_neg, ← neg_mul]
      linarith [Real.exp_pos (u * Y ω)]
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hu_pow : (0 : ℝ) < u ^ k := pow_pos hu k
  have hk_bound : |Y ω| ^ k ≤ ((k.factorial : ℝ) / u ^ k) * Real.exp (u * |Y ω|) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hu_pow]
    have hmul := (div_le_iff₀ hfac_pos).mp hterm_le
    rw [mul_pow] at hmul
    linarith
  exact hk_bound.trans (mul_le_mul_of_nonneg_left hexp_abs (by positivity))

/-- Integrability of `(Y)_{k,\lambda}` when the MGF of `Y` exists near `0`. -/
theorem integrable_degenerateDescFactorial_of_zero_mem_interior {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} (hY : AEMeasurable Y P)
    (hmgf : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet Y P))
    (lam : ℝ) (k : ℕ) :
    Integrable (fun ω ↦ degenerateDescFactorial lam (Y ω) k) P := by
  have heq : (fun ω ↦ degenerateDescFactorial lam (Y ω) k) =
      fun ω ↦ ∑ l ∈ Finset.range (k + 1), degenerateStirlingFirst lam k l * Y ω ^ l := by
    ext ω; exact degenerateDescFactorial_eq_sum_degenerateStirlingFirst lam (Y ω) k
  rw [heq]
  refine integrable_sum_range_rv fun l _ ↦ ?_
  exact (integrable_pow_of_zero_mem_interior_integrableExpSet hY hmgf l).const_mul _

/-- Formal exponential moment generating series
$\sum_{k=0}^\infty E[(Y)_{k,\lambda}] \frac{X^k}{k!} \in \mathbb{R}\llbracket X \rrbracket$. -/
noncomputable def degExpMomentSeries {Ω : Type*} [MeasurableSpace Ω]
    (Y : Ω → ℝ) (P : Measure Ω) (lam : ℝ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun k ↦
    algebraMap ℚ ℝ (k.factorial : ℚ)⁻¹ * ∫ ω, degenerateDescFactorial lam (Y ω) k ∂P

/-- Definitional formula for `degExpMomentSeries`. -/
theorem degExpMomentSeries_def {Ω : Type*} [MeasurableSpace Ω]
    (Y : Ω → ℝ) (P : Measure Ω) (lam : ℝ) :
    degExpMomentSeries Y P lam = PowerSeries.mk fun k ↦
      algebraMap ℚ ℝ (k.factorial : ℚ)⁻¹ * ∫ ω, degenerateDescFactorial lam (Y ω) k ∂P := rfl

@[simp, grind =]
theorem coeff_degExpMomentSeries {Ω : Type*} [MeasurableSpace Ω]
    (Y : Ω → ℝ) (P : Measure Ω) (lam : ℝ) (k : ℕ) :
    PowerSeries.coeff k (degExpMomentSeries Y P lam) =
      algebraMap ℚ ℝ (k.factorial : ℚ)⁻¹ * ∫ ω, degenerateDescFactorial lam (Y ω) k ∂P := by
  rw [degExpMomentSeries_def, PowerSeries.coeff_mk]

@[simp, grind =]
theorem constantCoeff_degExpMomentSeries {Ω : Type*} [MeasurableSpace Ω]
    (Y : Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] (lam : ℝ) :
    PowerSeries.constantCoeff (degExpMomentSeries Y P lam) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_degExpMomentSeries]
  simp

private lemma abs_degenerateDescFactorial_le (lam y : ℝ) (k : ℕ) :
    |degenerateDescFactorial lam y k| ≤ degenerateDescFactorial (-|lam|) (|y|) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [degenerateDescFactorial_succ, degenerateDescFactorial_succ, abs_mul]
    have h1 : 0 ≤ degenerateDescFactorial (-|lam|) (|y|) k := by
      rw [degenerateDescFactorial_def]
      refine Finset.prod_nonneg fun i _ ↦ ?_
      have hi : (0 : ℝ) ≤ (i : ℝ) * |lam| := by positivity
      linarith [abs_nonneg y]
    have h2 : |y - (k : ℝ) * lam| ≤ |y| - (k : ℝ) * (-|lam|) := by
      calc
        |y - (k : ℝ) * lam| ≤ |y| + |(k : ℝ) * lam| := abs_sub y ((k : ℝ) * lam)
        _ = |y| + (k : ℝ) * |lam| := by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
        _ = |y| - (k : ℝ) * (-|lam|) := by ring
    exact mul_le_mul ih h2 (abs_nonneg _) h1

/-- Analyticity and Taylor series of `t ↦ ∫ ω, Real.degenerateExp lam (Y ω) t ∂P` at `0`. -/
theorem analyticAt_integral_degenerateExp_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} (hY : AEMeasurable Y P)
    (hmgf : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet Y P)) (lam : ℝ) :
    AnalyticAt ℝ (fun t ↦ ∫ ω, Real.degenerateExp lam (Y ω) t ∂P) 0 ∧
      TauCeti.taylorSeries (fun t ↦ ∫ ω, Real.degenerateExp lam (Y ω) t ∂P) 0 =
        degExpMomentSeries Y P lam := by
  have hev_pos : ∀ᶠ t in nhds (0 : ℝ), 0 < 1 + lam * t := by
    have hc : Continuous (fun t : ℝ ↦ 1 + lam * t) := by fun_prop
    exact (tendsto_const_nhds (x := (0 : ℝ))).eventually_lt
      (by simpa using hc.tendsto 0) zero_lt_one
  have hev_eq : (fun t ↦ ∫ ω, Real.degenerateExp lam (Y ω) t ∂P) =ᶠ[𝓝 0]
      fun t ↦ ProbabilityTheory.mgf Y P (degenerateLog lam t) := by
    filter_upwards [hev_pos] with t hpos
    simp_rw [degenerateExp_eq_exp_degenerateLog_mul _ _ hpos, ProbabilityTheory.mgf]
  have ha_mgf : AnalyticAt ℝ (fun t ↦ ProbabilityTheory.mgf Y P (degenerateLog lam t)) 0 :=
    (ProbabilityTheory.analyticAt_mgf (by simpa using hmgf)).comp_of_eq
      (analyticAt_degenerateLog_zero lam) (degenerateLog_zero_right lam)
  refine ⟨ha_mgf.congr hev_eq.symm, ?_⟩
  obtain ⟨r1, hr1, hsub1⟩ := (zero_mem_interior_integrableExpSet_iff Y P).mp hmgf
  have hev_abs : ∀ᶠ t in nhds (0 : ℝ),
      |lam * t| < 1 ∧ 0 < 1 + (-|lam|) * |t| ∧ |degenerateLog (-|lam|) (|t|)| < r1 := by
    have hc1 : Continuous (fun t : ℝ ↦ |lam * t|) := by fun_prop
    have hc2 : Continuous (fun t : ℝ ↦ 1 + (-|lam|) * |t|) := by fun_prop
    have hc3 : Filter.Tendsto (fun t : ℝ ↦ ‖degenerateLog (-|lam|) (|t|)‖) (nhds 0)
        (nhds ‖degenerateLog (-|lam|) 0‖) :=
      Filter.Tendsto.norm ((analyticAt_degenerateLog_zero (-|lam|)).continuousAt.tendsto.comp
        (by simpa using continuous_abs.tendsto (0 : ℝ)))
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
    · exact (hc1.tendsto 0).eventually (Iio_mem_nhds (by simp))
    · exact (tendsto_const_nhds (x := (0 : ℝ))).eventually_lt
        (by simpa using hc2.tendsto 0) zero_lt_one
    · simpa only [Real.norm_eq_abs] using hc3.eventually (Iio_mem_nhds (by simpa using hr1))
  obtain ⟨p, r0, hp⟩ := ha_mgf.congr hev_eq.symm
  obtain ⟨ε, hε, hmem⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Metric.eball_mem_nhds (0 : ℝ) hp.r_pos) hev_abs)
  have hY_abs : AEMeasurable (fun ω ↦ |Y ω|) P :=
    continuous_abs.aemeasurable.comp_aemeasurable hY
  have hsum_coeff : ∀ t : ℝ, |t| < ε →
      HasSum (fun k : ℕ ↦
          (∫ ω, degenerateDescFactorial lam (Y ω) k ∂P) * (t ^ k / (k.factorial : ℝ)))
        (∫ ω, Real.degenerateExp lam (Y ω) t ∂P) := by
    intro t ht
    have ht_ball := hmem (by simpa [Metric.mem_ball, dist_zero_right] using ht :
      t ∈ Metric.ball (0 : ℝ) ε)
    obtain ⟨hlt1, hpos_abs, hlog_lt⟩ := ht_ball.2
    let c0 := degenerateLog (-|lam|) (|t|)
    have hint_pos : Integrable (fun ω ↦ Real.exp (c0 * Y ω)) P := hsub1 c0 hlog_lt
    have hint_neg : Integrable (fun ω ↦ Real.exp ((-c0) * Y ω)) P :=
      hsub1 (-c0) (by rwa [abs_neg])
    have hdom_int : Integrable (fun ω ↦ Real.exp (c0 * Y ω) + Real.exp ((-c0) * Y ω)) P :=
      hint_pos.add hint_neg
    have hlt_abs : abs ((-|lam|) * |t|) < 1 := by
      simpa [abs_mul, abs_neg, abs_abs] using hlt1
    have htsum_int : Integrable (fun ω ↦
        ∑' k : ℕ,
          degenerateDescFactorial (-|lam|) (|Y ω|) k * (|t| ^ k / (k.factorial : ℝ))) P := by
      have heq_exp : (fun ω ↦ ∑' k : ℕ,
            degenerateDescFactorial (-|lam|) (|Y ω|) k * (|t| ^ k / (k.factorial : ℝ))) =
          fun ω ↦ Real.degenerateExp (-|lam|) (|Y ω|) (|t|) := by
        ext ω; exact (Real.tsum_degenerateExp (x := |Y ω|) hlt_abs).symm
      rw [heq_exp]
      refine Integrable.mono' hdom_int ?_ (ae_of_all P fun ω ↦ ?_)
      · have hcont : Continuous fun y : ℝ ↦ Real.degenerateExp (-|lam|) y (|t|) := by
          have h1 : (fun y : ℝ ↦ Real.degenerateExp (-|lam|) y (|t|)) =
              fun y : ℝ ↦ Real.exp (c0 * y) := by
            ext y; exact degenerateExp_eq_exp_degenerateLog_mul y (|t|) hpos_abs
          rw [h1]; fun_prop
        exact (hcont.aemeasurable.comp_aemeasurable hY_abs).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (by
            rw [degenerateExp_eq_exp_degenerateLog_mul (|Y ω|) (|t|) hpos_abs]
            exact Real.exp_nonneg _),
          degenerateExp_eq_exp_degenerateLog_mul (|Y ω|) (|t|) hpos_abs]
        rcases le_total 0 (Y ω) with hy | hy
        · rw [abs_of_nonneg hy]; linarith [Real.exp_pos ((-c0) * Y ω)]
        · rw [abs_of_nonpos hy, mul_neg, ← neg_mul]; linarith [Real.exp_pos (c0 * Y ω)]
    have hdc := MeasureTheory.hasSum_integral_of_dominated_convergence
      (μ := P)
      (F := fun k ω ↦ degenerateDescFactorial lam (Y ω) k * (t ^ k / (k.factorial : ℝ)))
      (bound := fun k ω ↦
        degenerateDescFactorial (-|lam|) (|Y ω|) k * (|t| ^ k / (k.factorial : ℝ)))
      (f := fun ω ↦ Real.degenerateExp lam (Y ω) t)
      (fun k ↦ ((integrable_degenerateDescFactorial_of_zero_mem_interior
        hY hmgf lam k).mul_const _).aestronglyMeasurable)
      (fun k ↦ ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
        exact mul_le_mul_of_nonneg_right
          (abs_degenerateDescFactorial_le lam (Y ω) k) (by positivity))
      (ae_of_all P fun ω ↦ (Real.hasSum_degenerateExp (x := |Y ω|) hlt_abs).summable)
      htsum_int
      (ae_of_all P fun ω ↦ Real.hasSum_degenerateExp (x := Y ω) hlt1)
    simpa [integral_mul_const] using hdc
  ext n
  have hts_eq : TauCeti.taylorSeries (fun t ↦ ∫ ω, Real.degenerateExp lam (Y ω) t ∂P) 0 =
      PowerSeries.mk fun k ↦
        (∫ ω, degenerateDescFactorial lam (Y ω) k ∂P) / (k.factorial : ℝ) := by
    let q : FormalMultilinearSeries ℝ ℝ ℝ :=
      .ofScalars ℝ fun k ↦ (∫ ω, degenerateDescFactorial lam (Y ω) k ∂P) / (k.factorial : ℝ)
    let r2 : ℝ≥0 := ⟨ε / 2, by positivity⟩
    have hr2_pos : (0 : ℝ≥0) < r2 := NNReal.coe_lt_coe.mp (by
      change (0 : ℝ) < ε / 2; positivity)
    have hrad2 : (r2 : ℝ≥0∞) ≤ q.radius := by
      refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
      have hr_lt : |(r : ℝ)| < ε := by
        have hr' : (r : ℝ) < (r2 : ℝ) := NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hr)
        change (r : ℝ) < ε / 2 at hr'
        rw [abs_of_nonneg r.coe_nonneg]; linarith
      have hnorm := (hsum_coeff (r : ℝ) hr_lt).summable.tendsto_atTop_zero.norm
      rw [norm_zero] at hnorm
      refine q.le_radius_of_tendsto (l := 0) (hnorm.congr fun k ↦ ?_)
      dsimp only [q]
      simp only [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_div, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg r.coe_nonneg k), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
      ring
    have hfps2 : HasFPowerSeriesAt (fun t ↦ ∫ ω, Real.degenerateExp lam (Y ω) t ∂P) q 0 := by
      refine ⟨r2, hrad2, ENNReal.coe_pos.mpr hr2_pos, fun {y} hy ↦ ?_⟩
      rw [zero_add]
      have hy_lt : |y| < ε := by
        rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
          ← ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr hr2_pos)] at hy
        change |y| < ε / 2 at hy
        linarith
      exact (hsum_coeff y hy_lt).congr_fun fun k ↦ by
        rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff,
          FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
        ring
    ext k
    rw [hfps2.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars, PowerSeries.coeff_mk]
  rw [hts_eq, PowerSeries.coeff_mk, coeff_degExpMomentSeries, eq_ratCast]
  push_cast; ring

/-! ### Degenerate Sheffer polynomials $S_{n,\lambda}^Y(x)$ associated with $Y$ -/

/-- Formal exponential generating series
$\sum_{n=0}^{\infty} \frac{S_{n,\lambda}^Y(x)}{n!} X^n
= \frac{e_\lambda^x(X)}{\sum_{k=0}^\infty E[(Y)_{k,\lambda}] X^k / k!}
\in \mathbb{R}\llbracket X \rrbracket$ (Section 3, Eq. (25)). -/
noncomputable def degenerateShefferRVSeries {Ω : Type*} [MeasurableSpace Ω]
    (Y : Ω → ℝ) (P : Measure Ω) (lam x : ℝ) : ℝ⟦X⟧ :=
  PowerSeries.invOfUnit (degExpMomentSeries Y P lam) 1 * PowerSeries.degExp lam x

/-- Definitional formula for `degenerateShefferRVSeries`. -/
theorem degenerateShefferRVSeries_def {Ω : Type*} [MeasurableSpace Ω]
    (Y : Ω → ℝ) (P : Measure Ω) (lam x : ℝ) :
    degenerateShefferRVSeries Y P lam x =
      PowerSeries.invOfUnit (degExpMomentSeries Y P lam) 1 * PowerSeries.degExp lam x := rfl

@[simp, grind =]
theorem constantCoeff_degenerateShefferRVSeries {Ω : Type*} [MeasurableSpace Ω]
    (Y : Ω → ℝ) (P : Measure Ω) (lam x : ℝ) :
    PowerSeries.constantCoeff (degenerateShefferRVSeries Y P lam x) = 1 := by
  rw [degenerateShefferRVSeries_def, map_mul, PowerSeries.constantCoeff_invOfUnit,
    PowerSeries.constantCoeff_degExp, mul_one]
  simp

theorem degenerateShefferRVSeries_mul_degExpMomentSeries {Ω : Type*} [MeasurableSpace Ω]
    (Y : Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] (lam x : ℝ) :
    degenerateShefferRVSeries Y P lam x * degExpMomentSeries Y P lam =
      PowerSeries.degExp lam x := by
  rw [degenerateShefferRVSeries_def, mul_right_comm,
    PowerSeries.invOfUnit_mul _ 1 (by simp), one_mul]

/-- The $n$-th degenerate Sheffer polynomial $S_{n,\lambda}^Y(x)$ associated with the real
random variable $Y$ (Section 3, Eq. (25)). -/
noncomputable def degenerateShefferRV {Ω : Type*} [MeasurableSpace Ω]
    (Y : Ω → ℝ) (P : Measure Ω) (lam x : ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * PowerSeries.coeff n (degenerateShefferRVSeries Y P lam x)

/-- Definitional formula for `degenerateShefferRV`. -/
theorem degenerateShefferRV_def {Ω : Type*} [MeasurableSpace Ω]
    (Y : Ω → ℝ) (P : Measure Ω) (lam x : ℝ) (n : ℕ) :
    degenerateShefferRV Y P lam x n =
      (n.factorial : ℝ) * PowerSeries.coeff n (degenerateShefferRVSeries Y P lam x) := rfl

@[simp, grind =]
theorem coeff_degenerateShefferRVSeries {Ω : Type*} [MeasurableSpace Ω]
    (Y : Ω → ℝ) (P : Measure Ω) (lam x : ℝ) (n : ℕ) :
    PowerSeries.coeff n (degenerateShefferRVSeries Y P lam x) =
      ((n.factorial : ℝ)⁻¹) * degenerateShefferRV Y P lam x n := by
  rw [degenerateShefferRV_def, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]

@[simp, grind =]
theorem degenerateShefferRV_zero {Ω : Type*} [MeasurableSpace Ω]
    (Y : Ω → ℝ) (P : Measure Ω) (lam x : ℝ) :
    degenerateShefferRV Y P lam x 0 = 1 := by
  rw [degenerateShefferRV_def, PowerSeries.coeff_zero_eq_constantCoeff,
    constantCoeff_degenerateShefferRVSeries]
  simp

/-- The $n$-th degenerate Sheffer number $S_{n,\lambda}^Y(0)$ associated with $Y$. -/
noncomputable def degenerateShefferRVNum {Ω : Type*} [MeasurableSpace Ω]
    (Y : Ω → ℝ) (P : Measure Ω) (lam : ℝ) (n : ℕ) : ℝ :=
  degenerateShefferRV Y P lam 0 n

/-- Definitional formula for `degenerateShefferRVNum`. -/
theorem degenerateShefferRVNum_def {Ω : Type*} [MeasurableSpace Ω]
    (Y : Ω → ℝ) (P : Measure Ω) (lam : ℝ) (n : ℕ) :
    degenerateShefferRVNum Y P lam n = degenerateShefferRV Y P lam 0 n := rfl

@[simp, grind =]
theorem degenerateShefferRVNum_zero {Ω : Type*} [MeasurableSpace Ω]
    (Y : Ω → ℝ) (P : Measure Ω) (lam : ℝ) :
    degenerateShefferRVNum Y P lam 0 = 1 :=
  degenerateShefferRV_zero Y P lam 0

/-- Equality of formal moment generating series implies equality of `degenerateShefferRVSeries`. -/
theorem degenerateShefferRVSeries_eq_of_degExpMomentSeries_eq
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {Y₁ : Ω₁ → ℝ} {P₁ : Measure Ω₁} {Y₂ : Ω₂ → ℝ} {P₂ : Measure Ω₂} {lam : ℝ}
    (h : degExpMomentSeries Y₁ P₁ lam = degExpMomentSeries Y₂ P₂ lam) (x : ℝ) :
    degenerateShefferRVSeries Y₁ P₁ lam x = degenerateShefferRVSeries Y₂ P₂ lam x := by
  simp only [degenerateShefferRVSeries_def, h]

/-- Equality of formal moment generating series implies equality of `degenerateShefferRV`. -/
theorem degenerateShefferRV_eq_of_degExpMomentSeries_eq
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {Y₁ : Ω₁ → ℝ} {P₁ : Measure Ω₁} {Y₂ : Ω₂ → ℝ} {P₂ : Measure Ω₂} {lam : ℝ}
    (h : degExpMomentSeries Y₁ P₁ lam = degExpMomentSeries Y₂ P₂ lam) (x : ℝ) (n : ℕ) :
    degenerateShefferRV Y₁ P₁ lam x n = degenerateShefferRV Y₂ P₂ lam x n := by
  simp only [degenerateShefferRV_def, degenerateShefferRVSeries_eq_of_degExpMomentSeries_eq h]

/-- Convergent exponential generating function expansion for $S_{n,\lambda}^Y(x)$ around $t = 0$
(Section 3, Eq. (25)): there exists $r > 0$ such that for all $|t| < r$,
$E[e_\lambda^Y(t)] > 0$ and
$\sum_{n=0}^\infty S_{n,\lambda}^Y(x) \frac{t^n}{n!} = \frac{e_\lambda^x(t)}{E[e_\lambda^Y(t)]}$. -/
theorem eventually_hasSum_degenerateShefferRV {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P)
    (hmgf : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet Y P))
    (lam x : ℝ) :
    ∃ r > 0, ∀ t : ℝ, |t| < r →
      0 < (∫ ω, Real.degenerateExp lam (Y ω) t ∂P) ∧
      HasSum (fun n : ℕ ↦ degenerateShefferRV Y P lam x n * t ^ n / (n.factorial : ℝ))
        (Real.degenerateExp lam x t / ∫ ω, Real.degenerateExp lam (Y ω) t ∂P) := by
  obtain ⟨ha_den, hts_den⟩ := analyticAt_integral_degenerateExp_zero hY hmgf lam
  have hden0 : (∫ ω, Real.degenerateExp lam (Y ω) 0 ∂P) = 1 := by simp
  have ha_inv : AnalyticAt ℝ (fun t ↦ (∫ ω, Real.degenerateExp lam (Y ω) t ∂P)⁻¹) 0 :=
    ha_den.inv (by rw [hden0]; exact one_ne_zero)
  have hev_pos : ∀ᶠ t in nhds (0 : ℝ), 0 < ∫ ω, Real.degenerateExp lam (Y ω) t ∂P :=
    (tendsto_const_nhds (x := (0 : ℝ))).eventually_lt ha_den.continuousAt
      (by dsimp only; rw [hden0]; exact zero_lt_one)
  have hts_inv :
      TauCeti.taylorSeries (fun t ↦ (∫ ω, Real.degenerateExp lam (Y ω) t ∂P)⁻¹) 0 =
        PowerSeries.invOfUnit (degExpMomentSeries Y P lam) 1 := by
    have hev : ((fun t ↦ (∫ ω, Real.degenerateExp lam (Y ω) t ∂P)⁻¹) *
        fun t ↦ ∫ ω, Real.degenerateExp lam (Y ω) t ∂P) =ᶠ[𝓝 0] fun _ : ℝ ↦ (1 : ℝ) := by
      filter_upwards [hev_pos] with t ht
      exact inv_mul_cancel₀ ht.ne'
    have hprod :
        TauCeti.taylorSeries (fun t ↦ (∫ ω, Real.degenerateExp lam (Y ω) t ∂P)⁻¹) 0 *
          degExpMomentSeries Y P lam = 1 := by
      rw [← hts_den, ← TauCeti.taylorSeries_mul ha_inv ha_den, TauCeti.taylorSeries_congr hev,
        TauCeti.taylorSeries_const, map_one]
    calc
      TauCeti.taylorSeries (fun t ↦ (∫ ω, Real.degenerateExp lam (Y ω) t ∂P)⁻¹) 0
          = (TauCeti.taylorSeries (fun t ↦ (∫ ω, Real.degenerateExp lam (Y ω) t ∂P)⁻¹) 0 *
              degExpMomentSeries Y P lam) *
              PowerSeries.invOfUnit (degExpMomentSeries Y P lam) 1 := by
            rw [mul_assoc, mul_comm (degExpMomentSeries Y P lam),
              PowerSeries.invOfUnit_mul _ 1 (by simp), mul_one]
      _ = PowerSeries.invOfUnit (degExpMomentSeries Y P lam) 1 := by rw [hprod, one_mul]
  let g : ℝ → ℝ := fun t ↦ Real.degenerateExp lam x t / ∫ ω, Real.degenerateExp lam (Y ω) t ∂P
  have hg_eq : g = (fun t ↦ (∫ ω, Real.degenerateExp lam (Y ω) t ∂P)⁻¹) *
      Real.degenerateExp lam x := by
    ext t; simp [g, div_eq_inv_mul]
  have ha_g : AnalyticAt ℝ g 0 := by
    rw [hg_eq]; exact ha_inv.mul (analyticAt_degenerateExp_zero lam x)
  have hts_g : TauCeti.taylorSeries g 0 = degenerateShefferRVSeries Y P lam x := by
    rw [hg_eq, TauCeti.taylorSeries_mul ha_inv (analyticAt_degenerateExp_zero lam x), hts_inv,
      taylorSeries_degenerateExp, degenerateShefferRVSeries_def]
  obtain ⟨p, r0, hp⟩ := ha_g
  obtain ⟨ε, hε, hmem⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Metric.eball_mem_nhds (0 : ℝ) hp.r_pos) hev_pos)
  refine ⟨ε, hε, fun t ht ↦ ?_⟩
  have ht_ball := hmem (by simpa [Metric.mem_ball, dist_zero_right] using ht :
    t ∈ Metric.ball (0 : ℝ) ε)
  refine ⟨ht_ball.2, ?_⟩
  have hs := hp.hasSum ht_ball.1
  rw [zero_add] at hs
  refine hs.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, ← hp.hasFPowerSeriesAt.coeff_taylorSeries,
    hts_g, coeff_degenerateShefferRVSeries]
  ring

/-! ### Degenerate random variable $Y = 0$, Theorem 3.2, and Theorem 3.1 -/

/-- For the identically zero random variable $Y = 0$, `degExpMomentSeries 0 P lam = 1`. -/
@[simp]
theorem degExpMomentSeries_zero_rv {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (lam : ℝ) :
    degExpMomentSeries (0 : Ω → ℝ) P lam = 1 := by
  ext k
  rw [coeff_degExpMomentSeries]
  cases k with
  | zero => simp
  | succ k =>
    have h0 : degenerateDescFactorial lam (0 : ℝ) (k + 1) = 0 := by
      rw [degenerateDescFactorial_def]
      exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.zero_lt_succ k)) (by simp)
    simp [h0]

/-- For $Y = 0$, $S_{n,\lambda}^0(x) = (x)_{n,\lambda}$. -/
@[simp]
theorem degenerateShefferRV_zero_rv {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (lam x : ℝ) (n : ℕ) :
    degenerateShefferRV (0 : Ω → ℝ) P lam x n = degenerateDescFactorial lam x n := by
  have hinv1 : PowerSeries.invOfUnit (1 : ℝ⟦X⟧) 1 = 1 := by
    simpa using PowerSeries.mul_invOfUnit (1 : ℝ⟦X⟧) 1 (by simp)
  rw [degenerateShefferRV_def, degenerateShefferRVSeries_def, degExpMomentSeries_zero_rv,
    hinv1, one_mul, PowerSeries.coeff_degExp, Algebra.smul_def, eq_ratCast]
  push_cast
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn0]

/-- If $Y_1, Y_2$ are independent with MGFs finite near $0$, then $Y_1 + Y_2$ has finite MGF near
$0$ and $\mathrm{degExpMomentSeries}(Y_1 + Y_2) = \mathrm{degExpMomentSeries}(Y_1) \cdot
\mathrm{degExpMomentSeries}(Y_2)$. -/
theorem degExpMomentSeries_add_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y₁ Y₂ : Ω → ℝ}
    (hY₁ : AEMeasurable Y₁ P) (hY₂ : AEMeasurable Y₂ P)
    (hind : ProbabilityTheory.IndepFun Y₁ Y₂ P)
    (hmgf₁ : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet Y₁ P))
    (hmgf₂ : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet Y₂ P))
    (lam : ℝ) :
    (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet (Y₁ + Y₂) P) ∧
      degExpMomentSeries (Y₁ + Y₂) P lam =
        degExpMomentSeries Y₁ P lam * degExpMomentSeries Y₂ P lam := by
  obtain ⟨r1, hr1, hsub1⟩ := (zero_mem_interior_integrableExpSet_iff Y₁ P).mp hmgf₁
  obtain ⟨r2, hr2, hsub2⟩ := (zero_mem_interior_integrableExpSet_iff Y₂ P).mp hmgf₂
  have hmgf12 : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet (Y₁ + Y₂) P) := by
    rw [zero_mem_interior_integrableExpSet_iff]
    refine ⟨min r1 r2, lt_min hr1 hr2, fun t ht ↦ ?_⟩
    exact hind.integrable_exp_mul_add (hsub1 t (lt_of_lt_of_le ht (min_le_left _ _)))
      (hsub2 t (lt_of_lt_of_le ht (min_le_right _ _)))
  refine ⟨hmgf12, ?_⟩
  obtain ⟨ha12, hts12⟩ := analyticAt_integral_degenerateExp_zero (hY₁.add hY₂) hmgf12 lam
  obtain ⟨ha1, hts1⟩ := analyticAt_integral_degenerateExp_zero hY₁ hmgf₁ lam
  obtain ⟨ha2, hts2⟩ := analyticAt_integral_degenerateExp_zero hY₂ hmgf₂ lam
  have hev_pos : ∀ᶠ t in nhds (0 : ℝ), 0 < 1 + lam * t := by
    have hc : Continuous (fun t : ℝ ↦ 1 + lam * t) := by fun_prop
    exact (tendsto_const_nhds (x := (0 : ℝ))).eventually_lt
      (by simpa using hc.tendsto 0) zero_lt_one
  have hev_eq : (fun t ↦ ∫ ω, Real.degenerateExp lam ((Y₁ + Y₂) ω) t ∂P) =ᶠ[𝓝 0]
      (fun t ↦ ∫ ω, Real.degenerateExp lam (Y₁ ω) t ∂P) *
        (fun t ↦ ∫ ω, Real.degenerateExp lam (Y₂ ω) t ∂P) := by
    filter_upwards [hev_pos] with t hpos
    simp only [Pi.mul_apply, degenerateExp_eq_exp_degenerateLog_mul _ _ hpos]
    change ProbabilityTheory.mgf (Y₁ + Y₂) P (degenerateLog lam t) =
      ProbabilityTheory.mgf Y₁ P (degenerateLog lam t) *
        ProbabilityTheory.mgf Y₂ P (degenerateLog lam t)
    exact hind.mgf_add' hY₁.aestronglyMeasurable hY₂.aestronglyMeasurable
  rw [← hts12, ← hts1, ← hts2, TauCeti.taylorSeries_congr hev_eq,
    TauCeti.taylorSeries_mul ha1 ha2]

/-- Generating series identity for independent random variables $Y_1, Y_2$
(Section 3, Eq. (27)):
$S_{\lambda}^{Y_1 + Y_2}(x + y; X) = S_{\lambda}^{Y_1}(x; X) S_{\lambda}^{Y_2}(y; X)$. -/
theorem degenerateShefferRVSeries_add_rv {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y₁ Y₂ : Ω → ℝ}
    (hY₁ : AEMeasurable Y₁ P) (hY₂ : AEMeasurable Y₂ P)
    (hind : ProbabilityTheory.IndepFun Y₁ Y₂ P)
    (hmgf₁ : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet Y₁ P))
    (hmgf₂ : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet Y₂ P))
    (lam x y : ℝ) :
    degenerateShefferRVSeries (Y₁ + Y₂) P lam (x + y) =
      degenerateShefferRVSeries Y₁ P lam x * degenerateShefferRVSeries Y₂ P lam y := by
  have hm := (degExpMomentSeries_add_of_indepFun hY₁ hY₂ hind hmgf₁ hmgf₂ lam).2
  have hu1 : IsUnit (degExpMomentSeries Y₁ P lam) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  have hu2 : IsUnit (degExpMomentSeries Y₂ P lam) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  have hinv : PowerSeries.invOfUnit (degExpMomentSeries (Y₁ + Y₂) P lam) 1 =
      PowerSeries.invOfUnit (degExpMomentSeries Y₁ P lam) 1 *
        PowerSeries.invOfUnit (degExpMomentSeries Y₂ P lam) 1 := by
    apply hu1.mul_right_injective
    apply hu2.mul_right_injective
    calc
      degExpMomentSeries Y₂ P lam * (degExpMomentSeries Y₁ P lam *
          PowerSeries.invOfUnit (degExpMomentSeries (Y₁ + Y₂) P lam) 1)
          = degExpMomentSeries (Y₁ + Y₂) P lam *
              PowerSeries.invOfUnit (degExpMomentSeries (Y₁ + Y₂) P lam) 1 := by
            rw [hm]; ring
      _ = 1 := PowerSeries.mul_invOfUnit _ 1 (by simp)
      _ = (degExpMomentSeries Y₁ P lam * PowerSeries.invOfUnit (degExpMomentSeries Y₁ P lam) 1) *
            (degExpMomentSeries Y₂ P lam * PowerSeries.invOfUnit (degExpMomentSeries Y₂ P lam) 1) :=
          by
            rw [PowerSeries.mul_invOfUnit _ 1 (by simp),
              PowerSeries.mul_invOfUnit _ 1 (by simp), one_mul]
      _ = degExpMomentSeries Y₂ P lam * (degExpMomentSeries Y₁ P lam *
            (PowerSeries.invOfUnit (degExpMomentSeries Y₁ P lam) 1 *
              PowerSeries.invOfUnit (degExpMomentSeries Y₂ P lam) 1)) := by ring
  rw [degenerateShefferRVSeries_def, degenerateShefferRVSeries_def, degenerateShefferRVSeries_def,
    hinv, PowerSeries.degExp_add]
  ring

/-- **Theorem 3.2 (first display, Eq. (27))**: For independent random variables
$Y_1, Y_2$ with MGFs existing near $0$ and $n \ge 0$,
$S_{n,\lambda}^{Y_1 + Y_2}(x + y) = \sum_{k=0}^n \binom{n}{k} S_{k,\lambda}^{Y_1}(x)
S_{n-k,\lambda}^{Y_2}(y)$. -/
theorem degenerateShefferRV_add_rv {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y₁ Y₂ : Ω → ℝ}
    (hY₁ : AEMeasurable Y₁ P) (hY₂ : AEMeasurable Y₂ P)
    (hind : ProbabilityTheory.IndepFun Y₁ Y₂ P)
    (hmgf₁ : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet Y₁ P))
    (hmgf₂ : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet Y₂ P))
    (lam x y : ℝ) (n : ℕ) :
    degenerateShefferRV (Y₁ + Y₂) P lam (x + y) n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * degenerateShefferRV Y₁ P lam x k *
          degenerateShefferRV Y₂ P lam y (n - k) := by
  rw [degenerateShefferRV_def, degenerateShefferRVSeries_add_rv hY₁ hY₂ hind hmgf₁ hmgf₂,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coeff_degenerateShefferRVSeries, coeff_degenerateShefferRVSeries]
  have hch := ratCast_mul_factorial_inv_rv hkn
  calc
    (n.factorial : ℝ) * (((k.factorial : ℝ)⁻¹ * degenerateShefferRV Y₁ P lam x k) *
        (((n - k).factorial : ℝ)⁻¹ * degenerateShefferRV Y₂ P lam y (n - k)))
        = ((n.factorial : ℝ) * (k.factorial : ℝ)⁻¹ * ((n - k).factorial : ℝ)⁻¹) *
            degenerateShefferRV Y₁ P lam x k * degenerateShefferRV Y₂ P lam y (n - k) := by ring
    _ = (n.choose k : ℝ) * degenerateShefferRV Y₁ P lam x k *
          degenerateShefferRV Y₂ P lam y (n - k) := by rw [hch]

/-- **Theorem 3.2 (second display, Eq. (28), repaired)**: Appell-type expansion
$S_{n,\lambda}^Y(x) = \sum_{k=0}^n \binom{n}{k} S_{k,\lambda}^Y(0) (x)_{n-k,\lambda}$
(setting $Y_2 = 0, y = 0$ in `degenerateShefferRV_add_rv`). -/
theorem degenerateShefferRV_eq_sum_choose {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : AEMeasurable Y P)
    (hmgf : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet Y P))
    (lam x : ℝ) (n : ℕ) :
    degenerateShefferRV Y P lam x n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * degenerateShefferRV Y P lam 0 k *
          degenerateDescFactorial lam x (n - k) := by
  have h0_mgf : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet (0 : Ω → ℝ) P) := by
    rw [zero_mem_interior_integrableExpSet_iff]
    exact ⟨1, zero_lt_one, fun _ _ ↦ by simp⟩
  have hind0 : ProbabilityTheory.IndepFun Y (fun _ : Ω ↦ (0 : ℝ)) P :=
    ProbabilityTheory.indepFun_const_right Y (0 : ℝ)
  have hsum := degenerateShefferRV_add_rv hY aemeasurable_const hind0 hmgf h0_mgf lam 0 x n
  have hadd0 : Y + (fun _ : Ω ↦ (0 : ℝ)) = Y := by ext ω; simp
  rw [hadd0, zero_add] at hsum
  rw [hsum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact congr_arg _ (degenerateShefferRV_zero_rv P lam x (n - k))

/-- Integrability of $S_{n,\lambda}^Y(x + Y)$ when the MGF of $Y$ exists near $0$. -/
theorem integrable_degenerateShefferRV_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : AEMeasurable Y P)
    (hmgf : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet Y P))
    (lam x : ℝ) (n : ℕ) :
    Integrable (fun ω ↦ degenerateShefferRV Y P lam (x + Y ω) n) P := by
  have heq : (fun ω ↦ degenerateShefferRV Y P lam (x + Y ω) n) =
      fun ω ↦ ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - k + 1),
        ((n.choose k : ℝ) * degenerateShefferRV Y P lam 0 k * ((n - k).choose j : ℝ) *
          degenerateDescFactorial lam x j) *
          degenerateDescFactorial lam (Y ω) (n - k - j) := by
    ext ω
    rw [degenerateShefferRV_eq_sum_choose hY hmgf lam (x + Y ω) n]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [degenerateDescFactorial_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [heq]
  refine integrable_sum_range_rv fun k _ ↦ integrable_sum_range_rv fun j _ ↦ ?_
  exact (integrable_degenerateDescFactorial_of_zero_mem_interior
    hY hmgf lam (n - k - j)).const_mul _

/-- **Theorem 3.1 (Eq. (26))**: For a random variable $Y$ whose MGF exists in a
neighborhood of $0$ and any $n \ge 0$, $E[S_{n,\lambda}^Y(x + Y)] = (x)_{n,\lambda}$. -/
theorem integral_degenerateShefferRV_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : AEMeasurable Y P)
    (hmgf : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet Y P))
    (lam x : ℝ) (n : ℕ) :
    (∫ ω, degenerateShefferRV Y P lam (x + Y ω) n ∂P) = degenerateDescFactorial lam x n := by
  have hprod :
      PowerSeries.coeff n (degenerateShefferRVSeries Y P lam x * degExpMomentSeries Y P lam) =
        PowerSeries.coeff n (PowerSeries.degExp lam x) := by
    rw [degenerateShefferRVSeries_mul_degExpMomentSeries]
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_degExp, Algebra.smul_def, eq_ratCast] at hprod
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hsum_id :
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * degenerateShefferRV Y P lam x k *
          (∫ ω, degenerateDescFactorial lam (Y ω) (n - k) ∂P) =
        degenerateDescFactorial lam x n := by
    have hmul := congr_arg (fun z : ℝ ↦ (n.factorial : ℝ) * z) hprod
    dsimp only at hmul
    push_cast at hmul
    rw [Finset.mul_sum] at hmul
    have hlhs :
        ∑ k ∈ Finset.range (n + 1),
          (n.factorial : ℝ) * (PowerSeries.coeff k (degenerateShefferRVSeries Y P lam x) *
            PowerSeries.coeff (n - k) (degExpMomentSeries Y P lam)) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * degenerateShefferRV Y P lam x k *
            (∫ ω, degenerateDescFactorial lam (Y ω) (n - k) ∂P) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [coeff_degenerateShefferRVSeries, coeff_degExpMomentSeries, eq_ratCast]
      push_cast
      have hch := ratCast_mul_factorial_inv_rv hkn
      calc
        (n.factorial : ℝ) * (((k.factorial : ℝ)⁻¹ * degenerateShefferRV Y P lam x k) *
            (((n - k).factorial : ℝ)⁻¹ *
              ∫ ω, degenerateDescFactorial lam (Y ω) (n - k) ∂P))
            = ((n.factorial : ℝ) * (k.factorial : ℝ)⁻¹ * ((n - k).factorial : ℝ)⁻¹) *
                degenerateShefferRV Y P lam x k *
                (∫ ω, degenerateDescFactorial lam (Y ω) (n - k) ∂P) := by ring
        _ = (n.choose k : ℝ) * degenerateShefferRV Y P lam x k *
              (∫ ω, degenerateDescFactorial lam (Y ω) (n - k) ∂P) := by rw [hch]
    rw [hlhs] at hmul
    calc
      ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * degenerateShefferRV Y P lam x k *
            (∫ ω, degenerateDescFactorial lam (Y ω) (n - k) ∂P)
          = (n.factorial : ℝ) * ((n.factorial : ℝ)⁻¹ * degenerateDescFactorial lam x n) := hmul
      _ = degenerateDescFactorial lam x n := by field_simp [hn0]
  have hpoint :
      (fun ω ↦ degenerateShefferRV Y P lam (x + Y ω) n) =
        fun ω ↦ ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * degenerateShefferRV Y P lam x k) *
            degenerateDescFactorial lam (Y ω) (n - k) := by
    ext ω
    have hser_eq : degenerateShefferRVSeries Y P lam (x + Y ω) =
        degenerateShefferRVSeries Y P lam x *
          PowerSeries.mk fun r ↦
            algebraMap ℚ ℝ (r.factorial : ℚ)⁻¹ * degenerateDescFactorial lam (Y ω) r := by
      rw [degenerateShefferRVSeries_def, degenerateShefferRVSeries_def,
        PowerSeries.degExp_add, mul_assoc]
      congr 2
    rw [degenerateShefferRV_def, hser_eq, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [coeff_degenerateShefferRVSeries, PowerSeries.coeff_mk, eq_ratCast]
    push_cast
    have hch := ratCast_mul_factorial_inv_rv hkn
    calc
      (n.factorial : ℝ) * (((k.factorial : ℝ)⁻¹ * degenerateShefferRV Y P lam x k) *
          (((n - k).factorial : ℝ)⁻¹ * degenerateDescFactorial lam (Y ω) (n - k)))
          = ((n.factorial : ℝ) * (k.factorial : ℝ)⁻¹ * ((n - k).factorial : ℝ)⁻¹) *
              degenerateShefferRV Y P lam x k *
              degenerateDescFactorial lam (Y ω) (n - k) := by ring
      _ = ((n.choose k : ℝ) * degenerateShefferRV Y P lam x k) *
            degenerateDescFactorial lam (Y ω) (n - k) := by rw [hch]
  rw [hpoint, integral_sum_range_rv fun k _ ↦
    (integrable_degenerateDescFactorial_of_zero_mem_interior hY hmgf lam (n - k)).const_mul _]
  simpa only [integral_const_mul] using hsum_id

/-! ### Uniform distribution $Y \sim U[0,1]$ (Theorem 3.3, Eqs. (29)–(30)) -/

/-- A random variable $Y \sim U[0,1]$ (`MeasureTheory.pdf.IsUniform Y (Set.Icc 0 1) P volume`)
has finite MGF everywhere, hence `0 ∈ interior (integrableExpSet Y P)`. -/
theorem zero_mem_interior_integrableExpSet_of_isUniform_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ}
    (hu : MeasureTheory.pdf.IsUniform Y (Set.Icc (0 : ℝ) 1) P volume) :
    (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet Y P) := by
  have hvol0 : volume (Set.Icc (0 : ℝ) 1) ≠ 0 := by simp [Real.volume_Icc]
  have hvolTop : volume (Set.Icc (0 : ℝ) 1) ≠ ⊤ := by simp [Real.volume_Icc]
  have : IsProbabilityMeasure P := hu.isProbabilityMeasure hvol0 hvolTop
  rw [zero_mem_interior_integrableExpSet_iff]
  refine ⟨1, zero_lt_one, fun t _ ↦ ?_⟩
  refine ProbabilityTheory.integrable_exp_mul_of_mem_Icc (a := 0) (b := 1) hu.aemeasurable ?_
  have hmap : P.map Y = ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) 1) := hu.map_eq
  have hae_map : ∀ᵐ y ∂(P.map Y), y ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hmap, ae_iff, ProbabilityTheory.cond_apply measurableSet_Icc]
    have hempty : Set.Icc (0 : ℝ) 1 ∩ {a | a ∉ Set.Icc (0 : ℝ) 1} = ∅ := by
      ext x; simp
    rw [hempty, measure_empty, mul_zero]
  exact ae_of_ae_map hu.aemeasurable hae_map

/-- **Eq. (29)**: For $Y \sim U[0,1]$ and $1 + \lambda t > 0$,
$E[e_\lambda^Y(t)] = \int_0^1 e_\lambda^y(t) \, dy$. -/
theorem integral_degenerateExp_uniform {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ}
    (hu : MeasureTheory.pdf.IsUniform Y (Set.Icc (0 : ℝ) 1) P volume)
    (lam t : ℝ) (hpos : 0 < 1 + lam * t) :
    (∫ ω, Real.degenerateExp lam (Y ω) t ∂P) = ∫ y in (0 : ℝ)..1, Real.degenerateExp lam y t := by
  have hcont : Continuous fun y : ℝ ↦ Real.degenerateExp lam y t := by
    have heq : (fun y : ℝ ↦ Real.degenerateExp lam y t) =
        fun y : ℝ ↦ Real.exp (degenerateLog lam t * y) := by
      ext y; exact degenerateExp_eq_exp_degenerateLog_mul y t hpos
    rw [heq]; fun_prop
  have hint_map : Integrable (fun y : ℝ ↦ Real.degenerateExp lam y t) (P.map Y) := by
    rw [hu.map_eq, ProbabilityTheory.cond, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
      inv_one, one_smul]
    exact hcont.integrableOn_Icc
  rw [← integral_map hu.aemeasurable hint_map.aestronglyMeasurable, hu.map_eq,
    ProbabilityTheory.cond, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, inv_one, one_smul,
    intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    MeasureTheory.integral_Icc_eq_integral_Ioo]

/-- Closed form of the interval integral $\int_0^1 e_\lambda^y(t) \, dy$ for $t \neq 0$ and
$1 + \lambda t > 0$ (Eq. (29)). -/
theorem intervalIntegral_degenerateExp_ne_zero {lam t : ℝ} (ht : t ≠ 0)
    (hpos : 0 < 1 + lam * t) :
    (∫ y in (0 : ℝ)..1, Real.degenerateExp lam y t) =
      (Real.degenerateExp lam 1 t - 1) / degenerateLog lam t := by
  have hlog_ne : degenerateLog lam t ≠ 0 := by
    by_cases hlam : lam = 0
    · subst hlam; simpa using ht
    · rw [degenerateLog_of_ne_zero hlam, div_ne_zero_iff]
      refine ⟨?_, hlam⟩
      rw [Real.log_ne_zero]
      refine ⟨hpos.ne', ?_, by linarith⟩
      intro h1
      exact ht (mul_left_cancel₀ hlam (by linarith))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1)
    (f := fun y : ℝ ↦ Real.exp (degenerateLog lam t * y) / degenerateLog lam t)
    (f' := fun y : ℝ ↦ Real.degenerateExp lam y t)
    (fun y _ ↦ by
      rw [degenerateExp_eq_exp_degenerateLog_mul y t hpos]
      have hd : HasDerivAt (fun z : ℝ ↦ Real.exp (degenerateLog lam t * z))
          (Real.exp (degenerateLog lam t * y) * (degenerateLog lam t * 1)) y :=
        (hasDerivAt_id y).const_mul (degenerateLog lam t) |>.exp
      have hd' := hd.div_const (degenerateLog lam t)
      have hval : Real.exp (degenerateLog lam t * y) * (degenerateLog lam t * 1) /
          degenerateLog lam t = Real.exp (degenerateLog lam t * y) := by
        field_simp [hlog_ne]
      rwa [hval] at hd')
    (by
      have hc : Continuous fun y : ℝ ↦ Real.exp (degenerateLog lam t * y) := by fun_prop
      exact (hc.congr fun y ↦
        (degenerateExp_eq_exp_degenerateLog_mul y t hpos).symm).intervalIntegrable _ _)
  rw [hftc, mul_one, mul_zero, Real.exp_zero, ← sub_div,
    ← mul_one (degenerateLog lam t), ← degenerateExp_eq_exp_degenerateLog_mul 1 t hpos]

/-- Formal moment generating series for $Y \sim U[0,1]$:
$\mathrm{degExpMomentSeries}\,Y\,P\,\lambda =
(\mathrm{rescale}\,\lambda\,(\mathrm{daehee}\,\mathbb{R}))^{-1} \cdot
\mathrm{degExpShift}\,\lambda$. -/
theorem degExpMomentSeries_uniform {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ}
    (hu : MeasureTheory.pdf.IsUniform Y (Set.Icc (0 : ℝ) 1) P volume)
    (lam : ℝ) :
    degExpMomentSeries Y P lam =
      PowerSeries.invOfUnit (PowerSeries.rescale lam (PowerSeries.daehee ℝ)) 1 *
        PowerSeries.degExpShift lam := by
  have hvol0 : volume (Set.Icc (0 : ℝ) 1) ≠ 0 := by simp [Real.volume_Icc]
  have hvolTop : volume (Set.Icc (0 : ℝ) 1) ≠ ⊤ := by simp [Real.volume_Icc]
  have : IsProbabilityMeasure P := hu.isProbabilityMeasure hvol0 hvolTop
  have hmgf := zero_mem_interior_integrableExpSet_of_isUniform_Icc hu
  obtain ⟨_, hts_num⟩ := analyticAt_integral_degenerateExp_zero hu.aemeasurable hmgf lam
  obtain ⟨ha_exp, hexp0, hts_exp⟩ := analyticAt_dslope_degenerateExp_one lam
  obtain ⟨ha_log, hlog0, hts_log⟩ := analyticAt_dslope_degenerateLog_zero lam
  have hc_daehee :
      PowerSeries.constantCoeff (PowerSeries.rescale lam (PowerSeries.daehee ℝ)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale]
    simp
  have hev_log_pos : ∀ᶠ t in nhds (0 : ℝ), 0 < dslope (degenerateLog lam) 0 t :=
    (tendsto_const_nhds (x := (0 : ℝ))).eventually_lt ha_log.continuousAt
      (by rw [hlog0]; exact zero_lt_one)
  have hev_1pos : ∀ᶠ t in nhds (0 : ℝ), 0 < 1 + lam * t := by
    have hc : Continuous (fun t : ℝ ↦ 1 + lam * t) := by fun_prop
    exact (tendsto_const_nhds (x := (0 : ℝ))).eventually_lt
      (by simpa using hc.tendsto 0) zero_lt_one
  have ha_inv_log : AnalyticAt ℝ (fun t ↦ (dslope (degenerateLog lam) 0 t)⁻¹) 0 :=
    ha_log.inv (by rw [hlog0]; exact one_ne_zero)
  have hts_inv_log :
      TauCeti.taylorSeries (fun t ↦ (dslope (degenerateLog lam) 0 t)⁻¹) 0 =
        PowerSeries.invOfUnit (PowerSeries.rescale lam (PowerSeries.daehee ℝ)) 1 := by
    have hev1 : ((fun t ↦ (dslope (degenerateLog lam) 0 t)⁻¹) *
        dslope (degenerateLog lam) 0) =ᶠ[𝓝 0] fun _ : ℝ ↦ (1 : ℝ) := by
      filter_upwards [hev_log_pos] with t ht
      exact inv_mul_cancel₀ ht.ne'
    have hprod :
        TauCeti.taylorSeries (fun t ↦ (dslope (degenerateLog lam) 0 t)⁻¹) 0 *
          PowerSeries.rescale lam (PowerSeries.daehee ℝ) = 1 := by
      rw [← hts_log, ← TauCeti.taylorSeries_mul ha_inv_log ha_log, TauCeti.taylorSeries_congr hev1,
        TauCeti.taylorSeries_const, map_one]
    calc
      TauCeti.taylorSeries (fun t ↦ (dslope (degenerateLog lam) 0 t)⁻¹) 0
          = (TauCeti.taylorSeries (fun t ↦ (dslope (degenerateLog lam) 0 t)⁻¹) 0 *
              PowerSeries.rescale lam (PowerSeries.daehee ℝ)) *
              PowerSeries.invOfUnit (PowerSeries.rescale lam (PowerSeries.daehee ℝ)) 1 := by
            rw [mul_assoc, mul_comm (PowerSeries.rescale lam (PowerSeries.daehee ℝ)),
              PowerSeries.invOfUnit_mul _ 1 hc_daehee, mul_one]
      _ = PowerSeries.invOfUnit (PowerSeries.rescale lam (PowerSeries.daehee ℝ)) 1 := by
            rw [hprod, one_mul]
  have hev_eq : (fun t ↦ ∫ ω, Real.degenerateExp lam (Y ω) t ∂P) =ᶠ[𝓝 0]
      (fun t ↦ (dslope (degenerateLog lam) 0 t)⁻¹) * dslope (Real.degenerateExp lam 1) 0 := by
    have hev_ne : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
        (∫ ω, Real.degenerateExp lam (Y ω) t ∂P) =
          (((fun s ↦ (dslope (degenerateLog lam) 0 s)⁻¹) *
            dslope (Real.degenerateExp lam 1) 0 : ℝ → ℝ) t) := by
      have hnhds : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, 0 < 1 + lam * t :=
        nhdsWithin_le_nhds hev_1pos
      filter_upwards [hnhds, self_mem_nhdsWithin] with t hpos ht0
      have ht : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht0
      rw [integral_degenerateExp_uniform hu lam t hpos,
        intervalIntegral_degenerateExp_ne_zero ht hpos,
        Pi.mul_apply, dslope_of_ne _ ht, dslope_of_ne _ ht,
        slope_def_field, slope_def_field,
        degenerateLog_zero_right, Real.degenerateExp_zero_arg, sub_zero, sub_zero]
      field_simp [ht]
    filter_upwards [eventually_nhdsWithin_iff.mp hev_ne] with t ht
    by_cases ht0 : t = 0
    · rw [ht0, Pi.mul_apply, hlog0, hexp0]
      norm_num
    · exact ht ht0
  rw [← hts_num, TauCeti.taylorSeries_congr hev_eq,
    TauCeti.taylorSeries_mul ha_inv_log ha_exp, hts_inv_log, hts_exp]

/-- Generating series for $Y \sim U[0,1]$ (Eq. (30)):
`degenerateShefferRVSeries Y P lam x =
PowerSeries.rescale lam (PowerSeries.daehee ℝ) * PowerSeries.degenerateBernoulliSeries lam x`. -/
theorem degenerateShefferRVSeries_uniform {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ}
    (hu : MeasureTheory.pdf.IsUniform Y (Set.Icc (0 : ℝ) 1) P volume)
    (lam x : ℝ) :
    degenerateShefferRVSeries Y P lam x =
      PowerSeries.rescale lam (PowerSeries.daehee ℝ) *
        PowerSeries.degenerateBernoulliSeries lam x := by
  have : IsProbabilityMeasure P :=
    hu.isProbabilityMeasure (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc])
  have hc_daehee :
      PowerSeries.constantCoeff (PowerSeries.rescale lam (PowerSeries.daehee ℝ)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale]
    simp
  have hm := degExpMomentSeries_uniform hu lam
  have hinv : PowerSeries.invOfUnit (degExpMomentSeries Y P lam) 1 =
      PowerSeries.rescale lam (PowerSeries.daehee ℝ) *
        PowerSeries.invOfUnit (PowerSeries.degExpShift lam) 1 := by
    have hm_u : IsUnit (degExpMomentSeries Y P lam) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by
        rw [hm, map_mul, PowerSeries.constantCoeff_invOfUnit,
          PowerSeries.constantCoeff_degExpShift]
        simp)
    apply hm_u.mul_right_injective
    dsimp only
    rw [PowerSeries.mul_invOfUnit _ 1 (constantCoeff_degExpMomentSeries Y P lam), hm]
    symm
    calc
      (PowerSeries.invOfUnit (PowerSeries.rescale lam (PowerSeries.daehee ℝ)) 1 *
          PowerSeries.degExpShift lam) *
          (PowerSeries.rescale lam (PowerSeries.daehee ℝ) *
            PowerSeries.invOfUnit (PowerSeries.degExpShift lam) 1)
          = (PowerSeries.invOfUnit (PowerSeries.rescale lam (PowerSeries.daehee ℝ)) 1 *
              PowerSeries.rescale lam (PowerSeries.daehee ℝ)) *
              (PowerSeries.degExpShift lam *
                PowerSeries.invOfUnit (PowerSeries.degExpShift lam) 1) := by ring
      _ = 1 := by
            rw [PowerSeries.invOfUnit_mul _ 1 hc_daehee,
              PowerSeries.mul_invOfUnit _ 1 (by simp), mul_one]
  rw [degenerateShefferRVSeries_def, hinv, PowerSeries.degenerateBernoulliSeries_def,
    PowerSeries.degenerateBernoulliNumberSeries_def]
  ring

/-- **Theorem 3.3 (Eq. (30))**: For $Y \sim U[0,1]$ and $n \ge 0$,
$S_{n,\lambda}^Y(x) = \sum_{k=0}^n \binom{n}{k} \beta_{k,\lambda}(x)
\frac{(-\lambda)^{n-k} (n - k)!}{n - k + 1}$. -/
theorem degenerateShefferRV_uniform {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ}
    (hu : MeasureTheory.pdf.IsUniform Y (Set.Icc (0 : ℝ) 1) P volume)
    (lam x : ℝ) (n : ℕ) :
    degenerateShefferRV Y P lam x n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * degenerateBernoulli lam x k *
          (((-lam) ^ (n - k) * ((n - k).factorial : ℝ)) / ((n - k + 1 : ℕ) : ℝ)) := by
  rw [degenerateShefferRV_def, degenerateShefferRVSeries_uniform hu,
    mul_comm (PowerSeries.rescale lam (PowerSeries.daehee ℝ)),
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hq : (daeheeNumber (n - k) : ℝ) / ((n - k).factorial : ℝ) =
      (-1 : ℝ) ^ (n - k) / ((n - k + 1 : ℕ) : ℝ) := by
    have h1 : (daeheeNumber (n - k) : ℝ) / ((n - k).factorial : ℝ) =
        (-1 : ℝ) ^ (n - k) / (((n - k : ℕ) : ℝ) + 1) := by
      exact_mod_cast daeheeNumber_div_factorial (n - k)
    simpa only [Nat.cast_add, Nat.cast_one] using h1
  rw [PowerSeries.coeff_degenerateBernoulliSeries, PowerSeries.coeff_rescale,
    PowerSeries.coeff_daehee, eq_ratCast, eq_ratCast]
  simp only [Rat.cast_div, Rat.cast_natCast, Rat.cast_inv]
  rw [hq]
  have hch := ratCast_mul_factorial_inv_rv hkn
  have hnk_fac : ((n - k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hnk1 : ((n - k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  calc
    (n.factorial : ℝ) * (((k.factorial : ℝ)⁻¹ * degenerateBernoulli lam x k) *
        (lam ^ (n - k) * ((-1 : ℝ) ^ (n - k) / ((n - k + 1 : ℕ) : ℝ))))
        = ((n.factorial : ℝ) * (k.factorial : ℝ)⁻¹ * ((n - k).factorial : ℝ)⁻¹) *
            degenerateBernoulli lam x k *
            (((-1 : ℝ) * lam) ^ (n - k) * ((n - k).factorial : ℝ) / ((n - k + 1 : ℕ) : ℝ)) := by
          rw [mul_pow]; field_simp [hnk_fac, hnk1]
    _ = (n.choose k : ℝ) * degenerateBernoulli lam x k *
          (((-lam) ^ (n - k) * ((n - k).factorial : ℝ)) / ((n - k + 1 : ℕ) : ℝ)) := by
          rw [hch, neg_one_mul]

/-! ### Symmetric Bernoulli distribution $Y \sim \mathrm{Ber}(1/2)$ (Theorem 3.4) -/

/-- The canonical symmetric Bernoulli probability measure $\mathrm{Ber}(1/2)$ on $\{0, 1\} \subset
\mathbb{R}$. -/
noncomputable def bernoulliHalfMeasure : Measure ℝ :=
  ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ)
    ⟨1 / 2, by norm_num, by norm_num⟩

theorem bernoulliHalfMeasure_def :
    bernoulliHalfMeasure =
      ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) ⟨1 / 2, by norm_num, by norm_num⟩ :=
  rfl

instance instIsProbabilityMeasureBernoulliHalfMeasure :
    IsProbabilityMeasure bernoulliHalfMeasure := by
  rw [bernoulliHalfMeasure_def]
  infer_instance

theorem integrable_bernoulliHalfMeasure (f : ℝ → ℝ) :
    Integrable f bernoulliHalfMeasure := by
  rw [bernoulliHalfMeasure_def]
  exact ProbabilityTheory.integrable_bernoulliMeasure (1 : ℝ) (0 : ℝ) _ _

theorem integral_bernoulliHalfMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℝ → E) :
    ∫ x, f x ∂bernoulliHalfMeasure = (1 / 2 : ℝ) • f 1 + (1 / 2 : ℝ) • f 0 := by
  rw [bernoulliHalfMeasure_def, ProbabilityTheory.integral_bernoulliMeasure]
  rw [show (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) by norm_num]

/-- A random variable $Y \sim \mathrm{Ber}(1/2)$ (`HasLaw Y bernoulliHalfMeasure P`) has finite
MGF everywhere, hence `0 ∈ interior (integrableExpSet Y P)`. -/
theorem zero_mem_interior_integrableExpSet_of_hasLaw_bernoulliHalf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    (hber : ProbabilityTheory.HasLaw Y bernoulliHalfMeasure P) :
    (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet Y P) := by
  have : IsProbabilityMeasure P := hber.isProbabilityMeasure
  rw [zero_mem_interior_integrableExpSet_iff]
  refine ⟨1, zero_lt_one, fun t _ ↦ ?_⟩
  have hint_map : Integrable (fun z : ℝ ↦ Real.exp (t * z)) (P.map Y) := by
    rw [hber.map_eq]
    exact ProbabilityTheory.integrable_bernoulliMeasure (1 : ℝ) (0 : ℝ) _ _
  exact (integrable_map_measure hint_map.aestronglyMeasurable hber.aemeasurable).mp hint_map

/-- **Eq. (31)**: For $Y \sim \mathrm{Ber}(1/2)$,
$E[e_\lambda^Y(t)] = \frac{e_\lambda^1(t) + 1}{2}$. -/
theorem integral_degenerateExp_bernoulliHalf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    (hber : ProbabilityTheory.HasLaw Y bernoulliHalfMeasure P)
    (lam t : ℝ) :
    (∫ ω, Real.degenerateExp lam (Y ω) t ∂P) = (Real.degenerateExp lam 1 t + 1) / 2 := by
  have hint_map : Integrable (fun z : ℝ ↦ Real.degenerateExp lam z t) (P.map Y) := by
    rw [hber.map_eq]
    exact integrable_bernoulliHalfMeasure _
  rw [← integral_map hber.aemeasurable hint_map.aestronglyMeasurable, hber.map_eq,
    integral_bernoulliHalfMeasure]
  simp only [smul_eq_mul, Real.degenerateExp_zero_right]
  ring

/-- Formal moment generating series for $Y \sim \mathrm{Ber}(1/2)$:
`degExpMomentSeries Y P lam = degExpHalfShift lam`. -/
theorem degExpMomentSeries_bernoulliHalf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    (hber : ProbabilityTheory.HasLaw Y bernoulliHalfMeasure P)
    (lam : ℝ) :
    degExpMomentSeries Y P lam = degExpHalfShift lam := by
  have : IsProbabilityMeasure P := hber.isProbabilityMeasure
  have hmgf := zero_mem_interior_integrableExpSet_of_hasLaw_bernoulliHalf hber
  obtain ⟨_, hts_num⟩ := analyticAt_integral_degenerateExp_zero hber.aemeasurable hmgf lam
  have heq : (fun t ↦ ∫ ω, Real.degenerateExp lam (Y ω) t ∂P) =
      (fun _ : ℝ ↦ (1 / 2 : ℝ)) * (Real.degenerateExp lam 1 + fun _ ↦ 1) := by
    ext t
    rw [integral_degenerateExp_bernoulliHalf hber lam t]
    simp [div_eq_inv_mul, mul_comm]
  rw [← hts_num, heq,
    TauCeti.taylorSeries_mul analyticAt_const
      ((analyticAt_degenerateExp_zero lam 1).add analyticAt_const),
    TauCeti.taylorSeries_add (analyticAt_degenerateExp_zero lam 1) analyticAt_const,
    TauCeti.taylorSeries_const, TauCeti.taylorSeries_const, map_one,
    taylorSeries_degenerateExp, degExpHalfShift_def, Algebra.smul_def,
    IsScalarTower.algebraMap_apply ℚ ℝ ℝ⟦X⟧, PowerSeries.algebraMap_eq]
  norm_num

/-- Generating series for $Y \sim \mathrm{Ber}(1/2)$ (Eq. (32)):
`degenerateShefferRVSeries Y P lam x = degenerateEulerSeries lam x`. -/
theorem degenerateShefferRVSeries_bernoulliHalf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    (hber : ProbabilityTheory.HasLaw Y bernoulliHalfMeasure P)
    (lam x : ℝ) :
    degenerateShefferRVSeries Y P lam x = degenerateEulerSeries lam x := by
  rw [degenerateShefferRVSeries_def, degExpMomentSeries_bernoulliHalf hber,
    ← degenerateEulerNumberSeries_def, ← degenerateEulerSeries_def]

/-- **Theorem 3.4 (Eq. (32))**: For $Y \sim \mathrm{Ber}(1/2)$ and $n \ge 0$,
$S_{n,\lambda}^Y(x) = \mathcal{E}_{n,\lambda}(x)$. -/
theorem degenerateShefferRV_bernoulliHalf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    (hber : ProbabilityTheory.HasLaw Y bernoulliHalfMeasure P)
    (lam x : ℝ) (n : ℕ) :
    degenerateShefferRV Y P lam x n = degenerateEuler lam x n := by
  rw [degenerateShefferRV_def, degenerateShefferRVSeries_bernoulliHalf hber,
    degenerateEuler_def, eq_ratCast]
  push_cast
  rfl

end

end Papers.arxiv_2507_20167
