module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Ebner, Daniel Hlubinka, "A
   goodness-of-fit test for the Zeta distribution with unknown parameter", arXiv:2512.24128,
   https://arxiv.org/abs/2512.24128. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.Zipf.Basic
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Birth–Death Stein Operator and Zeta Characterization (Theorem 1.1)

Formalizes the birth–death rates `λ_k = 1`, `μ_k = (k / (k - 1))^s`, detailed balance, the
discrete Stein operator `L_s`, and the forward and converse characterization of the Zeta
distribution (Section 1, `\label{eq:SOP}` and `\label{thm:char1}`) under standard Lean axioms.

## Main declarations

* **Birth–death rates & Stein operator**: `Papers.arxiv_2512_24128.birthRate`,
  `Papers.arxiv_2512_24128.deathRate`, `Papers.arxiv_2512_24128.steinOp`,
  `Papers.arxiv_2512_24128.zipfWeightReal_eq_succ_mul_deathRate`,
  `Papers.arxiv_2512_24128.sum_Icc_zipfWeightReal_mul_steinOp`.
* **Theorem 1.1**:
  `Papers.arxiv_2512_24128.integral_steinOp_zipfMeasure_eq_zero_iff`,
  `Papers.arxiv_2512_24128.integral_steinOp_eq_zero_iff_of_hasLaw_zipfMeasure`,
  `Papers.arxiv_2512_24128.integral_steinOp_zipfMeasure_eq_zero_of_integrable`,
  `Papers.arxiv_2512_24128.integral_steinOp_zipfMeasure_eq_zero_of_bdd`,
  `Papers.arxiv_2512_24128.integral_steinOp_zipfMeasure_eq_zero_of_summable_diff`,
  `Papers.arxiv_2512_24128.thm_char1_forward_counterexample`,
  `Papers.arxiv_2512_24128.eq_zipfMeasure_of_forall_bounded_integral_steinOp_eq_zero`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2512_24128

/-! ### 1. Birth–Death Rates and Stein Operator `L_s` -/

section SteinOperator

/-- The constant birth rate `λ_k = 1` of the birth–death process on positive integers. -/
def birthRate (_k : ℕ) : ℝ := 1

/-- Definitional formula for `birthRate`. -/
theorem birthRate_def (k : ℕ) : birthRate k = 1 := rfl

@[simp, grind =]
theorem birthRate_eq_one (k : ℕ) : birthRate k = 1 := rfl

/-- The death rate `μ_k` of the birth–death process: `0` for `k ≤ 1` and `(k / (k - 1)) ^ s` for
`k ≥ 2`. -/
def deathRate (s : ℝ) (k : ℕ) : ℝ :=
  if k ≤ 1 then 0 else ((k : ℝ) / ((k : ℝ) - 1)) ^ s

/-- Definitional formula for `deathRate`. -/
theorem deathRate_def (s : ℝ) (k : ℕ) :
    deathRate s k = if k ≤ 1 then 0 else ((k : ℝ) / ((k : ℝ) - 1)) ^ s := rfl

@[simp, grind =]
theorem deathRate_zero (s : ℝ) : deathRate s 0 = 0 := by simp [deathRate_def]

@[simp, grind =]
theorem deathRate_one (s : ℝ) : deathRate s 1 = 0 := by simp [deathRate_def]

/-- The death rate vanishes for `k ≤ 1`. -/
theorem deathRate_of_le_one (s : ℝ) {k : ℕ} (hk : k ≤ 1) : deathRate s k = 0 := by
  simp [deathRate_def, hk]

/-- The death rate at `k ≥ 2` equals `(k / (k - 1)) ^ s`. -/
theorem deathRate_of_two_le (s : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    deathRate s k = ((k : ℝ) / ((k : ℝ) - 1)) ^ s := by
  rw [deathRate_def]; split_ifs <;> first | rfl | omega

/-- The death rate at `k + 1` for `k ≥ 1`. -/
theorem deathRate_succ (s : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    deathRate s (k + 1) = (((k : ℝ) + 1) / (k : ℝ)) ^ s := by
  rw [deathRate_of_two_le s (by omega)]; push_cast; ring_nf

/-- Every death rate is nonnegative. -/
theorem deathRate_nonneg (s : ℝ) (k : ℕ) : 0 ≤ deathRate s k := by
  by_cases hk : k ≤ 1
  · simp [deathRate_of_le_one s hk]
  · rw [deathRate_of_two_le s (by omega)]
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
    exact Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg k) (by linarith)) s

/-- The death rate is strictly positive for `k ≥ 2`. -/
theorem deathRate_pos (s : ℝ) {k : ℕ} (hk : 2 ≤ k) : 0 < deathRate s k := by
  rw [deathRate_of_two_le s hk]
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  exact Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) s

/-- For `2 ≤ x`, the ratio `x / (x - 1)` lies in `(1, 2]`. -/
theorem ratio_bounds_of_two_le {x : ℕ} (hx : 2 ≤ x) :
    1 < (x : ℝ) / ((x : ℝ) - 1) ∧ (x : ℝ) / ((x : ℝ) - 1) ≤ 2 := by
  have hx2 : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hden : (0 : ℝ) < (x : ℝ) - 1 := by linarith
  exact ⟨(one_lt_div hden).mpr (by linarith), (div_le_iff₀ hden).mpr (by linarith)⟩

/-- For `2 ≤ x`, `(x / (x - 1)) ^ s ≤ 2 ^ max s 0`. -/
theorem ratio_rpow_le_two_rpow_max (s : ℝ) {x : ℕ} (hx : 2 ≤ x) :
    ((x : ℝ) / ((x : ℝ) - 1)) ^ s ≤ 2 ^ max s 0 := by
  obtain ⟨hr1, hr2⟩ := ratio_bounds_of_two_le hx
  rcases le_total 0 s with hs | hs
  · rw [max_eq_left hs]
    exact Real.rpow_le_rpow (zero_le_one.trans hr1.le) hr2 hs
  · rw [max_eq_right hs, Real.rpow_zero]
    exact (Real.rpow_le_rpow_of_nonpos zero_lt_one hr1.le hs).trans_eq (Real.one_rpow s)

/-- For every `k`, the death rate `deathRate s k` is bounded by `2 ^ max s 0`. -/
theorem deathRate_le_two_rpow_max (s : ℝ) (k : ℕ) : deathRate s k ≤ 2 ^ max s 0 := by
  by_cases hk : k ≤ 1
  · rw [deathRate_of_le_one s hk]; exact Real.rpow_nonneg zero_le_two _
  · rw [deathRate_of_two_le s (by omega)]; exact ratio_rpow_le_two_rpow_max s (by omega)

/-- The Zeta Stein operator `L_s f(k) = (f (k + 1) - f k) + μ_k (f (k - 1) - f k)`. -/
def steinOp (s : ℝ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  (f (k + 1) - f k) + deathRate s k * (f (k - 1) - f k)

/-- Definitional formula for `steinOp`. -/
theorem steinOp_def (s : ℝ) (f : ℕ → ℝ) (k : ℕ) :
    steinOp s f k = (f (k + 1) - f k) + deathRate s k * (f (k - 1) - f k) := rfl

@[simp, grind =]
theorem steinOp_one (s : ℝ) (f : ℕ → ℝ) : steinOp s f 1 = f 2 - f 1 := by simp [steinOp_def]

/-- Explicit formula for `steinOp s f k` when `k ≥ 2`. -/
theorem steinOp_of_two_le (s : ℝ) (f : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k) :
    steinOp s f k =
      (f (k + 1) - f k) + ((k : ℝ) / ((k : ℝ) - 1)) ^ s * (f (k - 1) - f k) := by
  rw [steinOp_def, deathRate_of_two_le s hk]

/-- Detailed balance for the Zipf weights and birth–death rates: for `s > 1` and `k ≥ 1`,
`p_s(k) = p_s(k + 1) μ_{k + 1}`. -/
theorem zipfWeightReal_eq_succ_mul_deathRate {s : ℝ} (hs : 1 < s) {k : ℕ} (hk : 1 ≤ k) :
    zipfWeightReal s k = zipfWeightReal s (k + 1) * deathRate s (k + 1) := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hζ : (riemannZeta (s : ℂ)).re ≠ 0 := (riemannZeta_re_pos_of_one_lt hs).ne'
  rw [zipfWeightReal_def, zipfWeightReal_def, deathRate_succ s hk]
  push_cast
  rw [Real.div_rpow hk1.le hk0.le, Real.rpow_neg hk0.le, Real.rpow_neg hk1.le]
  field_simp [(Real.rpow_pos_of_pos hk1 s).ne', (Real.rpow_pos_of_pos hk0 s).ne']

/-- Exact finite telescoping identity for `∑ k ∈ Icc 1 N, p_s(k) L_s f(k)`: for `s > 1` and
`N ≥ 1`, the partial sum collapses to the single boundary flux `p_s(N) (f (N + 1) - f N)`. -/
theorem sum_Icc_zipfWeightReal_mul_steinOp {s : ℝ} (hs : 1 < s) (f : ℕ → ℝ) {N : ℕ}
    (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, zipfWeightReal s k * steinOp s f k =
      zipfWeightReal s N * (f (N + 1) - f N) := by
  induction N, hN using Nat.le_induction with
  | base => simp [steinOp_one]
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih, steinOp_def, Nat.add_sub_cancel]
    have hdb : zipfWeightReal s (m + 1) * deathRate s (m + 1) = zipfWeightReal s m :=
      (zipfWeightReal_eq_succ_mul_deathRate hs hm).symm
    linear_combination (f m - f (m + 1)) * hdb

end SteinOperator

/-! ### 2. Theorem 1.1: Characterization and Boundary Sharpness -/

section Theorem11

private lemma integrable_zipfMeasure_iff_summable {s : ℝ} (hs : 1 < s) {g : ℕ → ℝ} :
    Integrable g (zipfMeasure s) ↔ Summable fun k : ℕ ↦ zipfWeightReal s k * |g k| := by
  rw [zipfMeasure_eq_sum_dirac hs, integrable_sum_dirac_iff (zipfWeight_ne_top s)]
  simp only [zipfWeight_toReal hs, Real.norm_eq_abs]

/-- **Sharp forward Stein identity for the Zeta law.** Assuming `L_s f` is integrable under
`zipfMeasure s` (`s > 1`), its expectation vanishes if and only if the discrete boundary flux
`N ^ (-s) * (f (N + 1) - f N)` tends to `0`. -/
theorem integral_steinOp_zipfMeasure_eq_zero_iff {s : ℝ} (hs : 1 < s) {f : ℕ → ℝ}
    (hf : Integrable (steinOp s f) (zipfMeasure s)) :
    ∫ k, steinOp s f k ∂zipfMeasure s = 0 ↔
      Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-s) * (f (N + 1) - f N)) atTop (𝓝 0) := by
  have hsum_abs := (integrable_zipfMeasure_iff_summable hs).mp hf
  have hsum : Summable fun k : ℕ ↦ zipfWeightReal s k * steinOp s f k :=
    Summable.of_norm (hsum_abs.congr fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (zipfWeightReal_nonneg hs k)])
  have htsum : ∫ k, steinOp s f k ∂zipfMeasure s =
      ∑' k : ℕ, zipfWeightReal s k * steinOp s f k := by
    rw [integral_countable hf]
    exact tsum_congr fun k ↦ by rw [smul_eq_mul, zipfMeasure_real_singleton hs k]
  have hlim_partial :
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), zipfWeightReal s k * steinOp s f k)
        atTop (𝓝 (∫ k, steinOp s f k ∂zipfMeasure s)) := by
    rw [htsum]; exact (tendsto_add_atTop_iff_nat 1).mpr hsum.hasSum.tendsto_sum_nat
  have hζ_pos : 0 < (riemannZeta (s : ℂ)).re := riemannZeta_re_pos_of_one_lt hs
  have hlim_scaled :
      Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-s) * (f (N + 1) - f N)) atTop
        (𝓝 ((riemannZeta (s : ℂ)).re * ∫ k, steinOp s f k ∂zipfMeasure s)) := by
    refine (hlim_partial.const_mul (riemannZeta (s : ℂ)).re).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hrange : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp), zipfWeightReal_zero (by linarith), zero_mul,
      zero_add, sum_Icc_zipfWeightReal_mul_steinOp hs f hN, zipfWeightReal_def]
    field_simp [hζ_pos.ne']
  exact ⟨fun h0 ↦ by simpa [h0] using hlim_scaled,
    fun h0 ↦ (mul_eq_zero.mp (tendsto_nhds_unique hlim_scaled h0)).resolve_left hζ_pos.ne'⟩

/-- **`HasLaw` form of the sharp Stein identity.** Any random variable `X` distributed as
`zipfMeasure s` (`s > 1`) satisfies `E[L_s f(X)] = 0` (when `L_s f(X)` is integrable) if and
only if `N ^ (-s) * (f (N + 1) - f N) → 0`. -/
theorem integral_steinOp_eq_zero_iff_of_hasLaw_zipfMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℕ} {s : ℝ} (hs : 1 < s) (hX : HasLaw X (zipfMeasure s) μ)
    {f : ℕ → ℝ} (hf : Integrable (fun ω ↦ steinOp s f (X ω)) μ) :
    ∫ ω, steinOp s f (X ω) ∂μ = 0 ↔
      Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-s) * (f (N + 1) - f N)) atTop (𝓝 0) := by
  have hmeas_law : AEStronglyMeasurable (steinOp s f) (zipfMeasure s) :=
    Measurable.of_discrete.aestronglyMeasurable
  have hf_law : Integrable (steinOp s f) (zipfMeasure s) := by
    rw [← hX.map_eq]
    exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable hX.aemeasurable).mpr
      hf
  have hint : ∫ ω, steinOp s f (X ω) ∂μ = ∫ k, steinOp s f k ∂zipfMeasure s :=
    hX.integral_comp hmeas_law
  rw [hint]
  exact integral_steinOp_zipfMeasure_eq_zero_iff hs hf_law

/-- If `f` itself is integrable under `zipfMeasure s` (`s > 1`), then `L_s f` is integrable and
has zero expectation. -/
theorem integral_steinOp_zipfMeasure_eq_zero_of_integrable {s : ℝ} (hs : 1 < s) {f : ℕ → ℝ}
    (hf : Integrable f (zipfMeasure s)) : ∫ k, steinOp s f k ∂zipfMeasure s = 0 := by
  have hsum_f := (integrable_zipfMeasure_iff_summable hs).mp hf
  have hbound : ∀ k : ℕ, 2 ≤ k →
      zipfWeightReal s k * |steinOp s f k| ≤
        2 ^ s * (zipfWeightReal s (k + 1) * |f (k + 1)|) +
          (1 + 2 ^ s) * (zipfWeightReal s k * |f k|) +
          zipfWeightReal s (k - 1) * |f (k - 1)| := by
    intro k hk
    have hwk := zipfWeightReal_nonneg hs k
    have hdb_succ := zipfWeightReal_eq_succ_mul_deathRate hs (by omega : 1 ≤ k)
    have hdb_pred : zipfWeightReal s k * deathRate s k = zipfWeightReal s (k - 1) := by
      rw [zipfWeightReal_eq_succ_mul_deathRate hs (by omega : 1 ≤ k - 1),
        show (k - 1) + 1 = k by omega]
    have hmu_succ : deathRate s (k + 1) ≤ 2 ^ s := by
      simpa [max_eq_left (zero_le_one.trans hs.le)] using deathRate_le_two_rpow_max s (k + 1)
    have hmu_k : deathRate s k ≤ 2 ^ s := by
      simpa [max_eq_left (zero_le_one.trans hs.le)] using deathRate_le_two_rpow_max s k
    have hstep1 : zipfWeightReal s k * |f (k + 1)| ≤
        2 ^ s * (zipfWeightReal s (k + 1) * |f (k + 1)|) := by
      rw [hdb_succ]
      calc zipfWeightReal s (k + 1) * deathRate s (k + 1) * |f (k + 1)|
          = deathRate s (k + 1) * (zipfWeightReal s (k + 1) * |f (k + 1)|) := by ring
        _ ≤ 2 ^ s * (zipfWeightReal s (k + 1) * |f (k + 1)|) :=
            mul_le_mul_of_nonneg_right hmu_succ
              (mul_nonneg (zipfWeightReal_nonneg hs _) (abs_nonneg _))
    have hstep2 : zipfWeightReal s k * (deathRate s k * |f (k - 1)|) =
        zipfWeightReal s (k - 1) * |f (k - 1)| := by rw [← mul_assoc, hdb_pred]
    have hstep3 : zipfWeightReal s k * (deathRate s k * |f k|) ≤
        2 ^ s * (zipfWeightReal s k * |f k|) := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_right hmu_k (mul_nonneg hwk (abs_nonneg _))
    have htri : |steinOp s f k| ≤
        (|f (k + 1)| + |f k|) + deathRate s k * (|f (k - 1)| + |f k|) := by
      rw [steinOp_def]
      refine (abs_add_le _ _).trans (add_le_add (abs_sub _ _) ?_)
      rw [abs_mul, abs_of_nonneg (deathRate_nonneg s k)]
      exact mul_le_mul_of_nonneg_left (abs_sub _ _) (deathRate_nonneg s k)
    calc zipfWeightReal s k * |steinOp s f k|
        ≤ zipfWeightReal s k * ((|f (k + 1)| + |f k|) + deathRate s k * (|f (k - 1)| + |f k|)) :=
          mul_le_mul_of_nonneg_left htri hwk
      _ = zipfWeightReal s k * |f (k + 1)| + zipfWeightReal s k * |f k| +
            (zipfWeightReal s k * (deathRate s k * |f (k - 1)|) +
              zipfWeightReal s k * (deathRate s k * |f k|)) := by ring
      _ ≤ 2 ^ s * (zipfWeightReal s (k + 1) * |f (k + 1)|) + zipfWeightReal s k * |f k| +
            (zipfWeightReal s (k - 1) * |f (k - 1)| + 2 ^ s * (zipfWeightReal s k * |f k|)) := by
          linarith [hstep1, hstep2, hstep3]
      _ = _ := by ring
  have hsum_rhs : Summable fun m : ℕ ↦
      2 ^ s * (zipfWeightReal s (m + 3) * |f (m + 3)|) +
        (1 + 2 ^ s) * (zipfWeightReal s (m + 2) * |f (m + 2)|) +
        zipfWeightReal s (m + 1) * |f (m + 1)| :=
    ((((summable_nat_add_iff 3).mpr hsum_f).mul_left _).add
      (((summable_nat_add_iff 2).mpr hsum_f).mul_left _)).add
      ((summable_nat_add_iff 1).mpr hsum_f)
  have hf_stein : Integrable (steinOp s f) (zipfMeasure s) := by
    rw [integrable_zipfMeasure_iff_summable hs, ← summable_nat_add_iff 2]
    exact Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (zipfWeightReal_nonneg hs _) (abs_nonneg _))
      (fun m ↦ by simpa [Nat.add_sub_cancel, add_assoc] using hbound (m + 2) (by omega)) hsum_rhs
  rw [integral_steinOp_zipfMeasure_eq_zero_iff hs hf_stein, tendsto_zero_iff_abs_tendsto_zero]
  have hζ_pos : 0 < (riemannZeta (s : ℂ)).re := riemannZeta_re_pos_of_one_lt hs
  have hlim_zero := hsum_f.tendsto_atTop_zero
  have hlim_bound : Tendsto (fun N : ℕ ↦
      (riemannZeta (s : ℂ)).re * (2 ^ s * (zipfWeightReal s (N + 1) * |f (N + 1)|) +
        zipfWeightReal s N * |f N|)) atTop (𝓝 0) := by
    simpa using (((((tendsto_add_atTop_iff_nat 1).mpr hlim_zero).const_mul (2 ^ s)).add
      hlim_zero).const_mul (riemannZeta (s : ℂ)).re)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hlim_bound
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hdb : zipfWeightReal s N ≤ 2 ^ s * zipfWeightReal s (N + 1) := by
    rw [zipfWeightReal_eq_succ_mul_deathRate hs hN, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (zipfWeightReal_nonneg hs (N + 1))
    simpa [max_eq_left (zero_le_one.trans hs.le)] using deathRate_le_two_rpow_max s (N + 1)
  have hrpow : (N : ℝ) ^ (-s) = (riemannZeta (s : ℂ)).re * zipfWeightReal s N := by
    rw [zipfWeightReal_def]; field_simp [hζ_pos.ne']
  dsimp only [Function.comp_apply]
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)]
  calc (N : ℝ) ^ (-s) * |f (N + 1) - f N|
      ≤ (N : ℝ) ^ (-s) * (|f (N + 1)| + |f N|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    _ = (riemannZeta (s : ℂ)).re *
          (zipfWeightReal s N * |f (N + 1)| + zipfWeightReal s N * |f N|) := by rw [hrpow]; ring
    _ ≤ (riemannZeta (s : ℂ)).re *
          (2 ^ s * (zipfWeightReal s (N + 1) * |f (N + 1)|) + zipfWeightReal s N * |f N|) := by
        have hmul : zipfWeightReal s N * |f (N + 1)| ≤
            2 ^ s * (zipfWeightReal s (N + 1) * |f (N + 1)|) :=
          (mul_le_mul_of_nonneg_right hdb (abs_nonneg _)).trans_eq (mul_assoc _ _ _)
        gcongr

/-- Every bounded function `f : ℕ → ℝ` satisfies `E_{P_s}[L_s f(X)] = 0` for `s > 1`. -/
theorem integral_steinOp_zipfMeasure_eq_zero_of_bdd {s : ℝ} (hs : 1 < s) {f : ℕ → ℝ}
    (hbdd : ∃ C, ∀ k, |f k| ≤ C) : ∫ k, steinOp s f k ∂zipfMeasure s = 0 := by
  obtain ⟨C, hC⟩ := hbdd
  have hprob := isProbabilityMeasure_zipfMeasure hs
  exact integral_steinOp_zipfMeasure_eq_zero_of_integrable hs
    (Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable C
      (Eventually.of_forall fun k ↦ by simpa only [Real.norm_eq_abs] using hC k))

/-- If the weighted first differences `k ^ (-s) * |f (k + 1) - f k|` are summable (`s > 1`), then
`L_s f` is integrable under `zipfMeasure s` and has zero expectation. -/
theorem integral_steinOp_zipfMeasure_eq_zero_of_summable_diff {s : ℝ} (hs : 1 < s) {f : ℕ → ℝ}
    (hsum : Summable fun k : ℕ ↦ (k : ℝ) ^ (-s) * |f (k + 1) - f k|) :
    ∫ k, steinOp s f k ∂zipfMeasure s = 0 := by
  have hsum_rhs : Summable fun m : ℕ ↦
      (riemannZeta (s : ℂ)).re⁻¹ *
        (((m + 2 : ℕ) : ℝ) ^ (-s) * |f (m + 3) - f (m + 2)| +
          ((m + 1 : ℕ) : ℝ) ^ (-s) * |f (m + 2) - f (m + 1)|) :=
    (((summable_nat_add_iff 2).mpr hsum).add ((summable_nat_add_iff 1).mpr hsum)).mul_left _
  have hf_stein : Integrable (steinOp s f) (zipfMeasure s) := by
    rw [integrable_zipfMeasure_iff_summable hs, ← summable_nat_add_iff 2]
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (zipfWeightReal_nonneg hs _) (abs_nonneg _))
      (fun m ↦ ?_) hsum_rhs
    have hdb : zipfWeightReal s (m + 2) * deathRate s (m + 2) = zipfWeightReal s (m + 1) := by
      simpa using (zipfWeightReal_eq_succ_mul_deathRate hs (by omega : 1 ≤ m + 1)).symm
    have htri : |steinOp s f (m + 2)| ≤
        |f (m + 3) - f (m + 2)| + deathRate s (m + 2) * |f (m + 1) - f (m + 2)| := by
      rw [steinOp_def, show m + 2 - 1 = m + 1 by omega]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_of_nonneg (deathRate_nonneg s (m + 2))]
    calc zipfWeightReal s (m + 2) * |steinOp s f (m + 2)|
        ≤ zipfWeightReal s (m + 2) *
            (|f (m + 3) - f (m + 2)| + deathRate s (m + 2) * |f (m + 1) - f (m + 2)|) :=
          mul_le_mul_of_nonneg_left htri (zipfWeightReal_nonneg hs (m + 2))
      _ = zipfWeightReal s (m + 2) * |f (m + 3) - f (m + 2)| +
            zipfWeightReal s (m + 1) * |f (m + 2) - f (m + 1)| := by
          rw [mul_add, ← mul_assoc, hdb, abs_sub_comm (f (m + 1)) (f (m + 2))]
      _ = _ := by simp only [zipfWeightReal_def]; ring
  rw [integral_steinOp_zipfMeasure_eq_zero_iff hs hf_stein, tendsto_zero_iff_abs_tendsto_zero]
  refine hsum.tendsto_atTop_zero.congr fun N ↦ ?_
  dsimp only [Function.comp_apply]
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)]

/-- **Erratum 1 counterexample.** For every `s > 1`, `f k = ∑ j ∈ Ico 1 k, j ^ s` satisfies
`L_s f(1) = 1` and `L_s f(k) = 0` for `k ≥ 2`, so `L_s f` is integrable under `zipfMeasure s`, yet
its expectation is `(ζ(s).re)⁻¹ > 0`. -/
theorem thm_char1_forward_counterexample {s : ℝ} (hs : 1 < s) :
    let f : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.Ico 1 k, (j : ℝ) ^ s
    (∀ k, 1 ≤ k → steinOp s f k = if k = 1 then 1 else 0) ∧
      Integrable (steinOp s f) (zipfMeasure s) ∧
      ∫ k, steinOp s f k ∂zipfMeasure s = ((riemannZeta (s : ℂ)).re)⁻¹ ∧
      0 < ∫ k, steinOp s f k ∂zipfMeasure s ∧
      ∫ k, steinOp s f k ∂zipfMeasure s ≠ 0 := by
  intro f
  have hval : ∀ k, 1 ≤ k → steinOp s f k = if k = 1 then 1 else 0 := by
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simp [f, steinOp_one]
    · rw [steinOp_of_two_le s f hk2]; split_ifs with hk1
      · omega
      · have hsucc : f (k + 1) - f k = (k : ℝ) ^ s := by simp [f, Finset.sum_Ico_succ_top hk]
        have hpred : f (k - 1) - f k = -((k : ℝ) - 1) ^ s := by
          have hsum : f k - f (k - 1) = ((k - 1 : ℕ) : ℝ) ^ s := by
            dsimp [f]; nth_rw 1 [← show (k - 1) + 1 = k by omega]
            rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k - 1)]; ring
          rw [← neg_sub (f k) (f (k - 1)), hsum, Nat.cast_sub hk]; simp
        have hk_pos : (0 : ℝ) < (k : ℝ) - 1 := by
          have hk2r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
          linarith
        rw [hsucc, hpred, Real.div_rpow (Nat.cast_nonneg k) hk_pos.le]
        field_simp [(Real.rpow_pos_of_pos hk_pos s).ne']; ring
  have hae : steinOp s f =ᵐ[zipfMeasure s] Set.indicator {1} 1 := by
    filter_upwards [ae_pos_zipfMeasure s] with k hk
    rw [hval k hk]
    by_cases hk1 : k = 1 <;> simp [hk1]
  have hint : Integrable (steinOp s f) (zipfMeasure s) := by
    have hprob := isProbabilityMeasure_zipfMeasure hs
    exact ((integrable_const (1 : ℝ)).indicator (measurableSet_singleton 1)).congr hae.symm
  have hInt : ∫ k, steinOp s f k ∂zipfMeasure s = ((riemannZeta (s : ℂ)).re)⁻¹ := by
    rw [integral_congr_ae hae, integral_indicator_one (measurableSet_singleton 1),
      zipfMeasure_real_singleton hs 1, zipfWeightReal_def]
    simp
  have hpos : 0 < ∫ k, steinOp s f k ∂zipfMeasure s := by
    rw [hInt]; exact inv_pos.mpr (riemannZeta_re_pos_of_one_lt hs)
  exact ⟨hval, hint, hInt, hpos, hpos.ne'⟩

/-- Singleton masses of any probability measure on `ℕ` sum to `1`. -/
theorem hasSum_measureReal_singleton_one (P : Measure ℕ) [IsProbabilityMeasure P] :
    HasSum (fun k : ℕ ↦ P.real {k}) 1 := by
  have h1 := integral_countable (integrable_const (1 : ℝ) : Integrable (fun _ : ℕ ↦ (1 : ℝ)) P)
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
  have hs_P : Summable (fun k : ℕ ↦ P.real {k}) := by
    simpa using summable_measureReal_mul_norm_of_integrable
      (integrable_const (1 : ℝ) : Integrable (fun _ : ℕ ↦ (1 : ℝ)) P)
  have htsum_eq : ∑' k : ℕ, P.real {k} = 1 := h1.symm
  exact htsum_eq ▸ hs_P.hasSum

/-- Detailed balance `P.real {m} = P.real {m + 1} * deathRate s (m + 1)` implies power-law decay
`P.real {m} = P.real {1} * m ^ (-s)` for all `m ≥ 1`. -/
theorem measureReal_eq_mul_rpow_of_detailedBalance {P : Measure ℕ} (s : ℝ)
    (hdb : ∀ m : ℕ, 1 ≤ m → P.real {m} = P.real {m + 1} * deathRate s (m + 1)) :
    ∀ m : ℕ, 1 ≤ m → P.real {m} = P.real {1} * (m : ℝ) ^ (-s) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hstep := hdb k hk
    rw [ih, deathRate_succ s hk, Real.div_rpow hk1.le hk0.le, Real.rpow_neg hk0.le] at hstep
    push_cast
    rw [Real.rpow_neg hk1.le]
    field_simp [(Real.rpow_pos_of_pos hk1 s).ne', (Real.rpow_pos_of_pos hk0 s).ne'] at hstep ⊢
    linarith

/-- Any probability measure `P` on `ℕ` with `P {0} = 0` whose singleton masses scale as
`P.real {m} = P.real {1} * m ^ (-s)` (`s > 1`) equals `zipfMeasure s`. -/
theorem eq_zipfMeasure_of_measureReal_eq_mul_rpow {P : Measure ℕ} [IsProbabilityMeasure P]
    (hP0 : P {0} = 0) {s : ℝ} (hs : 1 < s)
    (hpow : ∀ m : ℕ, 1 ≤ m → P.real {m} = P.real {1} * (m : ℝ) ^ (-s)) :
    P = zipfMeasure s := by
  have hsum_P := hasSum_measureReal_singleton_one P
  have hP1_mul := (TauCeti.hasSum_nat_rpow_neg_riemannZeta_re hs).mul_left (P.real {1})
  have heq_fun : (fun k : ℕ ↦ P.real {k}) = fun k : ℕ ↦ P.real {1} * (k : ℝ) ^ (-s) := by
    ext k; rcases k with _ | m
    · simp [measureReal_def, hP0, Real.zero_rpow (by linarith : -s ≠ 0)]
    · exact hpow (m + 1) (by omega)
  rw [heq_fun] at hsum_P
  have hP1 : P.real {1} = ((riemannZeta s).re)⁻¹ :=
    eq_inv_of_mul_eq_one_left (hP1_mul.unique hsum_P)
  have hprob_zipf := isProbabilityMeasure_zipfMeasure hs
  refine ext_iff_measureReal_singleton.mpr fun k ↦ ?_
  rw [zipfMeasure_real_singleton hs k]
  rcases k with _ | m
  · simp [measureReal_def, hP0, zipfWeightReal_zero (by linarith : s ≠ 0)]
  · rw [hpow (m + 1) (by omega), hP1, zipfWeightReal_def, div_eq_inv_mul]

/-- **Converse of Theorem 1.1.** Any probability measure `P` on `ℕ` with `P {0} = 0` that
annihilates `L_s f` for all bounded `f : ℕ → ℝ` (`s > 1`) equals `zipfMeasure s`. -/
theorem eq_zipfMeasure_of_forall_bounded_integral_steinOp_eq_zero {P : Measure ℕ}
    [IsProbabilityMeasure P] (hP0 : P {0} = 0) {s : ℝ} (hs : 1 < s)
    (hStein : ∀ f : ℕ → ℝ, (∃ C, ∀ k, |f k| ≤ C) → ∫ k, steinOp s f k ∂P = 0) :
    P = zipfMeasure s := by
  refine eq_zipfMeasure_of_measureReal_eq_mul_rpow hP0 hs
    (measureReal_eq_mul_rpow_of_detailedBalance s fun m hm ↦ ?_)
  let f : ℕ → ℝ := fun k ↦ if k ≤ m then 1 else 0
  have hzero := hStein f ⟨1, fun k ↦ by dsimp [f]; split_ifs <;> norm_num⟩
  have hstein_eq : steinOp s f =
      fun k ↦ Set.indicator {m} (fun _ ↦ (-1 : ℝ)) k +
        Set.indicator {m + 1} (fun _ ↦ deathRate s (m + 1)) k := by
    ext k
    rcases lt_trichotomy k m with hlt | rfl | hgt
    · rw [steinOp_def, Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hlt.ne),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (by omega))]
      dsimp [f]; split_ifs <;> first | omega | ring
    · rw [steinOp_def, Set.indicator_of_mem rfl,
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (by omega))]
      dsimp [f]; split_ifs <;> first | omega | ring
    · by_cases hsucc : k = m + 1
      · subst hsucc
        rw [steinOp_def, Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (by omega)),
          Set.indicator_of_mem rfl]
        dsimp [f]; split_ifs <;> first | omega | ring
      · rw [steinOp_def, Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (by omega)),
          Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hsucc)]
        dsimp [f]; split_ifs <;> first | omega | ring
  rw [hstein_eq, integral_add ((integrable_const (-1 : ℝ)).indicator (measurableSet_singleton m))
      ((integrable_const _).indicator (measurableSet_singleton (m + 1))),
    integral_indicator_const (-1 : ℝ) (measurableSet_singleton m),
    integral_indicator_const (deathRate s (m + 1)) (measurableSet_singleton (m + 1)),
    smul_eq_mul, smul_eq_mul] at hzero
  linarith

end Theorem11

end Papers.arxiv_2512_24128
