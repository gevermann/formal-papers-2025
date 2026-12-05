module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Carfagnini, "A note on small
   probabilities for spherical random fields at a critical regime", arXiv:2508.08562 (v1),
   https://arxiv.org/abs/2508.08562. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_08562.Defs
public import Papers.arxiv_2508_08562.HarmonicProjection

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Moments.Variance

/-!
# Super-Exponential Scales and Tangent-Gradient Borel--Cantelli Recurrence

Defines the super-exponential scale sequences `lilL` ($L_m = 2^{(m+2)^{3(m+2)}}$) and
`lilR` ($r_m = e^{-m} L_m^{-1}$), constructs the tangent-gradient partial sums `gradPartial`,
and proves the almost-sure block-independent Borel--Cantelli recurrence
`ae_frequently_grad_small` showing that $\phi(r_{n+1}) r_{n+1} \|\nabla_S T(x)\| \to 0$ along
an infinite subsequence almost surely under `IsotropicSphericalGaussianField` and
`HasCriticalPowerSpectrum`.

## Main declarations

* `Papers.arxiv_2508_08562.lilL`, `Papers.arxiv_2508_08562.lilR`: super-exponential
  cutoff and radius scale sequences.
* `Papers.arxiv_2508_08562.gradPartial`: truncated tangent-gradient partial sums in an
  orthonormal tangent frame.
* `Papers.arxiv_2508_08562.ae_frequently_grad_small`: almost-sure recurrence of small
  normalized tangent-gradient norms along the sequence $r_n$.

## Source correspondence

* Supports the critical-regime Chung LIL vanishing theorem (`ae_liminf_phi_mul_ballSup_eq_zero`
  in `WeakChungLIL.lean`) refuting `Final_Paper.tex:267-276` and
  `Final_Paper.tex:415-419` (`\label{prop.weak.Chung}`, part (ii)).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2508_08562

/-! ### 1. Elementary Analytic and Gaussian Helpers -/

private lemma one_half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 :=
  lt_trans (by norm_num) Real.log_two_gt_d9

private lemma two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  linarith [Real.add_one_lt_exp one_ne_zero]

private lemma harmonic_sum_Icc_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ ℓ ∈ Finset.Icc 1 M, ((ℓ : ℝ))⁻¹ ≤ 1 + Real.log (M : ℝ) := by
  induction M with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_succ_iff.mp hM) with rfl | hk
    · simp
    · have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext ℓ; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hk1 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hk2 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hstep := Real.log_le_sub_one_of_pos (div_pos hk1 hk2)
      rw [Real.log_div hk1.ne' hk2.ne'] at hstep
      have heq : 1 - (k : ℝ) / ((k : ℝ) + 1) = ((k : ℝ) + 1)⁻¹ := by
        field_simp [hk2.ne']; ring
      rw [hsplit, Finset.sum_insert (by simp), Nat.cast_add, Nat.cast_one]
      linarith only [ih hk, hstep, heq]

private lemma tendsto_sum_range_inv_mul_log_atTop :
    Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.range K, (((n : ℝ) + 3) * Real.log ((n : ℝ) + 3))⁻¹)
      atTop atTop := by
  let g : ℕ → ℝ := fun n ↦ Real.log (Real.log ((n : ℝ) + 3))
  have hterm (n : ℕ) : g (n + 1) - g n ≤ (((n : ℝ) + 3) * Real.log ((n : ℝ) + 3))⁻¹ := by
    have hla : 0 < Real.log ((n : ℝ) + 3) :=
      Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hlb : 0 < Real.log ((n : ℝ) + 4) :=
      Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have h1 := Real.log_le_sub_one_of_pos
      (div_pos (by linarith : 0 < (n : ℝ) + 4) (by linarith : 0 < (n : ℝ) + 3))
    rw [Real.log_div (by linarith) (by linarith)] at h1
    have h1' : Real.log ((n : ℝ) + 4) - Real.log ((n : ℝ) + 3) ≤ ((n : ℝ) + 3)⁻¹ := by
      have : ((n : ℝ) + 4) / ((n : ℝ) + 3) - 1 = ((n : ℝ) + 3)⁻¹ := by
        field_simp [show (n : ℝ) + 3 ≠ 0 by linarith]; ring
      linarith
    have h2 := Real.log_le_sub_one_of_pos (div_pos hlb hla)
    rw [Real.log_div hlb.ne' hla.ne'] at h2
    dsimp [g]; rw [show ((n + 1 : ℕ) : ℝ) + 3 = (n : ℝ) + 4 by push_cast; ring]
    calc Real.log (Real.log ((n : ℝ) + 4)) - Real.log (Real.log ((n : ℝ) + 3))
        ≤ Real.log ((n : ℝ) + 4) / Real.log ((n : ℝ) + 3) - 1 := h2
      _ = (Real.log ((n : ℝ) + 4) - Real.log ((n : ℝ) + 3)) / Real.log ((n : ℝ) + 3) := by
          field_simp [hla.ne']
      _ ≤ ((n : ℝ) + 3)⁻¹ / Real.log ((n : ℝ) + 3) := div_le_div_of_nonneg_right h1' hla.le
      _ = (((n : ℝ) + 3) * Real.log ((n : ℝ) + 3))⁻¹ := by rw [div_eq_mul_inv, mul_inv]
  have hsum_le (K : ℕ) :
      g K - g 0 ≤ ∑ n ∈ Finset.range K, (((n : ℝ) + 3) * Real.log ((n : ℝ) + 3))⁻¹ := by
    rw [← Finset.sum_range_sub g K]; exact Finset.sum_le_sum fun n _ ↦ hterm n
  have hlim : Tendsto (fun K : ℕ ↦ g K + (-g 0)) atTop atTop :=
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right atTop 3 tendsto_natCast_atTop_atTop))).atTop_add
      (tendsto_const_nhds (x := -g 0))
  exact tendsto_atTop_mono (fun K ↦ (by linarith [hsum_le K] : g K + (-g 0) ≤ _)) hlim

private lemma small_ball_gaussianReal_zero_one_lower {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (2 / √(2 * Real.pi)) * Real.exp (-1 / 2) * t ≤
      (gaussianReal 0 1).real {x : ℝ | |x| ≤ t} := by
  rw [show {x : ℝ | |x| ≤ t} = Set.Icc (-t) t by ext x; simp [abs_le],
    Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc
      fun x _ ↦ gaussianPDFReal_nonneg 0 1 x),
    ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by linarith),
    show (2 / √(2 * Real.pi)) * Real.exp (-1 / 2) * t =
      ∫ _ in (-t)..t, (√(2 * Real.pi))⁻¹ * Real.exp (-1 / 2) by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
  refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
    (integrable_gaussianPDFReal 0 1).intervalIntegrable fun x hx ↦ ?_
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith [hx.1, hx.2, ht1])) (by positivity)

private lemma large_ball_gaussianReal_zero_one_lower {t : ℝ} (ht : 0 ≤ t) :
    1 - 2 * Real.exp (-t ^ 2 / 2) ≤ (gaussianReal 0 1).real {x : ℝ | |x| ≤ t} := by
  have hsubg : HasSubgaussianMGF (id : ℝ → ℝ) 1 (gaussianReal 0 1) :=
    ⟨fun s ↦ integrable_exp_mul_gaussianReal s, fun s ↦ by rw [mgf_id_gaussianReal]; simp⟩
  have h1 : (gaussianReal 0 1).real {x : ℝ | t ≤ id x} ≤ Real.exp (-t ^ 2 / 2) := by
    simpa using hsubg.measure_ge_le ht
  have h2 : (gaussianReal 0 1).real {x : ℝ | t ≤ (-id) x} ≤ Real.exp (-t ^ 2 / 2) := by
    simpa using hsubg.neg.measure_ge_le ht
  have htail : (gaussianReal 0 1).real {x : ℝ | t < |x|} ≤ 2 * Real.exp (-t ^ 2 / 2) :=
    (measureReal_mono (s₁ := {x : ℝ | t < |x|})
      (s₂ := {x : ℝ | t ≤ id x} ∪ {x : ℝ | t ≤ (-id) x})
      fun x (hx : t < |x|) ↦ (lt_abs.mp hx).imp (fun h : t < x ↦ h.le)
        fun h : t < -x ↦ by change t ≤ -x; linarith).trans
      ((measureReal_union_le _ _).trans (by linarith))
  have hsum := measureReal_add_measureReal_compl (μ := gaussianReal 0 1)
    (s := {x : ℝ | |x| ≤ t}) (measurableSet_le continuous_abs.measurable measurable_const)
  rw [probReal_univ, show {x : ℝ | |x| ≤ t}ᶜ = {x : ℝ | t < |x|} by ext x; simp [not_le]] at hsum
  linarith

private lemma gaussianReal_abs_le_of_var_le {v : ℝ≥0} {σ c : ℝ} (hσ : 0 < σ)
    (hv : (v : ℝ) ≤ σ ^ 2) (hc : 0 ≤ c) :
    (gaussianReal 0 1).real {x : ℝ | |x| ≤ c / σ} ≤
      (gaussianReal 0 v).real {x : ℝ | |x| ≤ c} := by
  by_cases hv0 : v = 0
  · subst hv0; rw [gaussianReal_zero_var]; simp only [Measure.real_def]
    rw [Measure.dirac_apply' 0 (measurableSet_le continuous_abs.measurable measurable_const)]
    simp only [Set.mem_ofPred_eq, abs_zero, hc, Set.indicator_of_mem, Pi.one_apply,
      ENNReal.toReal_one]
    exact measureReal_le_one
  · let s := √(v : ℝ)
    have hsp : 0 < s := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv0))
    have hmp : (gaussianReal 0 1).map (fun x ↦ s * x) = gaussianReal 0 v := by
      simpa [s, Real.sq_sqrt (NNReal.coe_nonneg v)] using
        gaussianReal_map_const_mul (μ := 0) (v := 1) s
    rw [← hmp]; simp only [Measure.real_def]
    rw [Measure.map_apply (measurable_const_mul s)
      (measurableSet_le continuous_abs.measurable measurable_const)]
    refine measureReal_mono fun x (hx : |x| ≤ c / σ) ↦ ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, abs_mul, abs_of_pos hsp]
    exact (le_div_iff₀' hsp).mp (hx.trans
      (div_le_div_of_nonneg_left hc hsp (Real.sqrt_le_iff.mpr ⟨hσ.le, hv⟩)))

private lemma prob_abs_le_map_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hXm : Measurable X) (hXg : HasGaussianLaw X P)
    (hX0 : ∫ ω, X ω ∂P = 0) (c : ℝ) :
    P.real {ω | |X ω| ≤ c} = (gaussianReal 0 Var[X; P].toNNReal).real {x : ℝ | |x| ≤ c} := by
  have hlaw : P.map X = gaussianReal 0 Var[X; P].toNNReal := by
    simpa [hX0] using hXg.map_eq_gaussianReal
  rw [← hlaw, Measure.real, Measure.real, Measure.map_apply hXm
    (measurableSet_le continuous_abs.measurable measurable_const)]; rfl

/-- Finite sum of `MemLp fᵢ 2 P` functions is in `MemLp · 2 P`. -/
theorem memLp_finset_sum_wk {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    convert (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) using 1
    ext ω; exact Finset.sum_insert ha

/-- Continuity of finite coordinate evaluation sums on function spaces `I → ℝ`. -/
theorem continuous_finset_sum_eval {α I : Type*} (S : Finset α) (idx : α → I) :
    Continuous (fun g : I → ℝ ↦ ∑ a ∈ S, g (idx a)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    convert (continuous_apply (idx a)).add ih using 1; ext g; exact Finset.sum_insert ha

/-! ### 2. Super-Exponential Scale Sequence and Logarithmic Bounds -/

/-- Super-exponential spectral block cutoff $L_n = 2^{(n+2)^{3(n+2)}}$. -/
@[expose] def lilL (n : ℕ) : ℕ := 2 ^ ((n + 2) ^ (3 * (n + 2)))

/-- Definitional unfolding of `lilL`. -/
theorem lilL_def (n : ℕ) : lilL n = 2 ^ ((n + 2) ^ (3 * (n + 2))) := rfl

/-- Super-exponential radius scale $r_n = (e^n L_n)^{-1}$. -/
@[expose] def lilR (n : ℕ) : ℝ := (Real.exp (n : ℝ) * (lilL n : ℝ))⁻¹

/-- Definitional unfolding of `lilR`. -/
theorem lilR_def (n : ℕ) : lilR n = (Real.exp (n : ℝ) * (lilL n : ℝ))⁻¹ := rfl

private lemma lilL_exp_ge_64 (n : ℕ) : 64 ≤ (n + 2) ^ (3 * (n + 2)) :=
  le_trans (by norm_num : 64 ≤ 2 ^ 6) (le_trans (Nat.pow_le_pow_left (by omega) 6)
    (Nat.pow_le_pow_right (by omega) (by omega)))

/-- Lower bound $4 \le L_n$ for all $n \in \mathbb{N}$. -/
theorem lilL_ge_four (n : ℕ) : 4 ≤ lilL n :=
  le_trans (by norm_num : 4 ≤ 2 ^ 64) (Nat.pow_le_pow_right (by norm_num) (lilL_exp_ge_64 n))

/-- Strict monotonicity of the scale sequence $L_n$. -/
theorem lilL_strictMono : StrictMono lilL :=
  strictMono_nat_of_lt_succ fun n ↦ Nat.pow_lt_pow_right (by norm_num)
    (lt_of_lt_of_le (Nat.pow_lt_pow_left (by omega) (by positivity))
      (Nat.pow_le_pow_right (by omega) (by omega)))

/-- Strict positivity $0 < r_n$ for all $n \in \mathbb{N}$. -/
theorem lilR_pos (n : ℕ) : 0 < lilR n := by
  dsimp [lilR]; have := lilL_ge_four n; positivity

/-- Convergence $r_n \to 0^+$ as $n \to \infty$. -/
theorem tendsto_lilR_nhdsGT_zero : Tendsto lilR atTop (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall lilR_pos⟩
  have hle (n : ℕ) : lilR n ≤ (2 : ℝ)⁻¹ ^ n := by
    have hL : (1 : ℝ) ≤ (lilL n : ℝ) := by exact_mod_cast le_trans (by omega) (lilL_ge_four n)
    have hexp : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
      calc (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) two_lt_exp_one.le n
        _ = Real.exp ((n : ℕ) * 1) := (Real.exp_nat_mul 1 n).symm
        _ = Real.exp (n : ℝ) := by simp
    rw [lilR, inv_pow]
    exact inv_anti₀ (by positivity) (hexp.trans (le_mul_of_one_le_right (Real.exp_pos _).le hL))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    (fun n ↦ (lilR_pos n).le) hle

private lemma lilR_lt_exp_neg_four (n : ℕ) : lilR n < Real.exp (-4) := by
  have hexp4 : Real.exp 4 < (81 : ℝ) := by
    have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      _ < 3 ^ 4 := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
      _ = 81 := by norm_num
  have hL : (81 : ℝ) ≤ (lilL n : ℝ) := by
    exact_mod_cast le_trans (by norm_num : 81 ≤ 2 ^ 64)
      (Nat.pow_le_pow_right (by norm_num) (lilL_exp_ge_64 n))
  have h2 : Real.exp 4 < Real.exp (n : ℝ) * (lilL n : ℝ) :=
    lt_of_lt_of_le (hexp4.trans_le hL) (le_mul_of_one_le_left (by positivity)
      (Real.one_le_exp (Nat.cast_nonneg n)))
  rw [lilR, Real.exp_neg]; exact inv_strictAnti₀ (Real.exp_pos 4) h2

/-- Upper bound $r_n < e^{-e}$ ensuring $\phi(r_n) > 0$. -/
theorem lilR_lt_exp_neg_exp_one (n : ℕ) : lilR n < Real.exp (-Real.exp 1) :=
  (lilR_lt_exp_neg_four n).trans (Real.exp_lt_exp.mpr
    (by linarith [lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3)]))

/-- Exact logarithmic identity $\ln L_n = (n+2)^{3(n+2)} \ln 2$. -/
theorem log_lilL_eq (n : ℕ) :
    Real.log (lilL n : ℝ) = (((n + 2 : ℕ) : ℝ) ^ (3 * (n + 2))) * Real.log 2 := by
  dsimp [lilL]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; push_cast; ring

private lemma log_lilL_pos (n : ℕ) : 0 < Real.log (lilL n : ℝ) := by
  rw [log_lilL_eq]; exact mul_pos (by positivity) (Real.log_pos one_lt_two)

private lemma log_lilL_succ_ge (n : ℕ) :
    ((n : ℝ) + 3) ^ 3 * Real.log (lilL n : ℝ) ≤ Real.log (lilL (n + 1) : ℝ) := by
  rw [log_lilL_eq, log_lilL_eq]
  have hbase : ((n + 2 : ℕ) : ℝ) ^ (3 * (n + 2)) ≤ ((n + 3 : ℕ) : ℝ) ^ (3 * (n + 2)) :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : n + 2 ≤ n + 3)) _
  have h1 : (((n + 2 : ℕ) : ℝ) ^ (3 * (n + 2))) * ((n : ℝ) + 3) ^ 3 ≤
      (((n + 1 + 2 : ℕ) : ℝ) ^ (3 * (n + 1 + 2))) := by
    rw [show n + 1 + 2 = n + 3 by omega, show 3 * (n + 3) = 3 * (n + 2) + 3 by omega, pow_add]
    push_cast at hbase ⊢; exact mul_le_mul_of_nonneg_right hbase (by positivity)
  nlinarith [Real.log_pos one_lt_two]

/-- Two-sided bounds $\ln L_n \le |\ln r_n| \le 2 \ln L_n$. -/
theorem abs_log_lilR_bounds (n : ℕ) :
    Real.log (lilL n : ℝ) ≤ |Real.log (lilR n)| ∧
      |Real.log (lilR n)| ≤ 2 * Real.log (lilL n : ℝ) := by
  have hlilR_lt1 : lilR n < 1 :=
    (lilR_lt_exp_neg_four n).trans (Real.exp_lt_one_iff.mpr (by norm_num))
  have hlilL_pos : (0 : ℝ) < (lilL n : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) (lilL_ge_four n)
  have habs : |Real.log (lilR n)| = (n : ℝ) + Real.log (lilL n : ℝ) := by
    rw [abs_of_neg (Real.log_neg (lilR_pos n) hlilR_lt1), lilR, Real.log_inv, neg_neg,
      Real.log_mul (Real.exp_ne_zero _) hlilL_pos.ne', Real.log_exp]
  have hn_le : (n : ℝ) ≤ Real.log (lilL n : ℝ) := by
    rw [log_lilL_eq]
    have hpow : 2 * (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ (3 * (n + 2)) := by
      exact_mod_cast (show 2 * n ≤ (n + 2) ^ (3 * (n + 2)) from
        (by nlinarith : 2 * n ≤ (n + 2) ^ 2).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    nlinarith [one_half_lt_log_two]
  rw [habs]; exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by linarith⟩

/-- Two-sided bounds $2(n+2)\ln(n+2) \le \ln|\ln r_n| \le 4(n+2)\ln(n+2)$. -/
theorem log_abs_log_lilR_bounds (n : ℕ) :
    2 * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) ≤ Real.log |Real.log (lilR n)| ∧
      Real.log |Real.log (lilR n)| ≤ 4 * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := by
  have hbounds := abs_log_lilR_bounds n; have hlogL := log_lilL_pos n
  have hn2_ge2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlog_n2 : Real.log 2 ≤ Real.log ((n : ℝ) + 2) := Real.log_le_log zero_lt_two hn2_ge2
  have hlog_logL : Real.log (Real.log (lilL n : ℝ)) =
      3 * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) + Real.log (Real.log 2) := by
    rw [log_lilL_eq, Real.log_mul (by positivity) (Real.log_pos one_lt_two).ne',
      Real.log_pow]; push_cast; ring
  have hlog_log2_lo : -Real.log 2 < Real.log (Real.log 2) := by
    rw [← Real.log_inv]
    exact Real.log_lt_log (by positivity) (by simpa [one_div] using one_half_lt_log_two)
  have hlog_log2_hi : Real.log (Real.log 2) < 0 :=
    Real.log_neg (by linarith [one_half_lt_log_two])
      ((Real.log_lt_iff_lt_exp zero_lt_two).mpr two_lt_exp_one)
  have hlog2_le_prod : Real.log 2 ≤ ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := by
    nlinarith [Real.log_pos one_lt_two]
  refine ⟨by linarith [Real.log_le_log hlogL hbounds.1], ?_⟩
  calc Real.log |Real.log (lilR n)| ≤ Real.log (2 * Real.log (lilL n : ℝ)) :=
        Real.log_le_log (lt_of_lt_of_le hlogL hbounds.1) hbounds.2
    _ = Real.log 2 + Real.log (Real.log (lilL n : ℝ)) := Real.log_mul two_ne_zero hlogL.ne'
    _ ≤ 4 * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := by linarith

/-- Strict positivity $0 < \phi(r_n)$ for all $n \in \mathbb{N}$. -/
theorem phi_lilR_pos (n : ℕ) : 0 < phi (lilR n) :=
  phi_pos (lilR_pos n) (lilR_lt_exp_neg_exp_one n)

/-- Product identity $\phi(r_n) r_n = \sqrt{\ln|\ln r_n| / |\ln r_n|}$. -/
theorem phi_lilR_mul_lilR (n : ℕ) :
    phi (lilR n) * lilR n = Real.sqrt (Real.log |Real.log (lilR n)| / |Real.log (lilR n)|) := by
  have hr := lilR_pos n
  have hprod_nn : 0 ≤ ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) :=
    mul_nonneg (by positivity) (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).le
  have hlog_nn : 0 ≤ Real.log |Real.log (lilR n)| := by linarith [(log_abs_log_lilR_bounds n).1]
  rw [phi_def, show Real.log |Real.log (lilR n)| / (lilR n ^ 2 * |Real.log (lilR n)|) =
      (Real.log |Real.log (lilR n)| / |Real.log (lilR n)|) * (lilR n)⁻¹ ^ 2 by ring,
    Real.sqrt_mul (div_nonneg hlog_nn (abs_nonneg _)),
    Real.sqrt_sq (inv_nonneg.mpr hr.le), mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]

/-! ### 3. Tangent-Gradient Block Independence and Borel–Cantelli Recurrence -/

/-- Partial sum $\sum_{\ell \in S} \partial_{v_j} T_\ell(x)$ of directional tangent-gradient
projections over a finite frequency band $S \subset \mathbb{N}$. -/
@[expose] def gradPartial {Ω : Type*} (T : Sphere2 → Ω → ℝ) (x : Sphere2) (v : Fin 2 → Sphere2)
    (S : Finset ℕ) (j : Fin 2) (ω : Ω) : ℝ :=
  ∑ ℓ ∈ S, tangentGradProj T ℓ (v j) x ω

/-- Definitional unfolding of `gradPartial`. -/
theorem gradPartial_def {Ω : Type*} (T : Sphere2 → Ω → ℝ) (x : Sphere2) (v : Fin 2 → Sphere2)
    (S : Finset ℕ) (j : Fin 2) (ω : Ω) :
    gradPartial T x v S j ω = ∑ ℓ ∈ S, tangentGradProj T ℓ (v j) x ω := rfl

/-- Measurability of `gradPartial T x v S j`. -/
theorem measurable_gradPartial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C) (x : Sphere2) (v : Fin 2 → Sphere2)
    (S : Finset ℕ) (j : Fin 2) : Measurable (gradPartial T x v S j) :=
  Finset.measurable_sum S fun ℓ _ ↦ measurable_tangentGradProj hT ℓ (v j) x

/-- Square-integrability of `gradPartial T x v S j` in $L^2(\mathbb{P})$. -/
theorem memLp_two_gradPartial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C) (x : Sphere2) (v : Fin 2 → Sphere2)
    (S : Finset ℕ) (j : Fin 2) : MemLp (gradPartial T x v S j) 2 P :=
  memLp_finset_sum_wk S fun ℓ _ ↦ memLp_two_tangentGradProj hT ℓ (v j) x

/-- Centeredness $\mathbb{E}[\mathtt{gradPartial}] = 0$. -/
theorem integral_gradPartial_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C) (x : Sphere2) (v : Fin 2 → Sphere2)
    (S : Finset ℕ) (j : Fin 2) : ∫ ω, gradPartial T x v S j ω ∂P = 0 := by
  dsimp [gradPartial]
  rw [integral_finsetSum S fun ℓ _ ↦ (memLp_two_tangentGradProj hT ℓ (v j) x).integrable one_le_two]
  exact Finset.sum_eq_zero fun ℓ _ ↦ integral_tangentGradProj_eq_zero hT ℓ (v j) x

private lemma integral_gradPartial_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C) (x : Sphere2) (v : Fin 2 → Sphere2)
    (hv : ∀ j, @inner ℝ _ _ x.1 (v j).1 = 0) (hv_orth : @inner ℝ _ _ (v 0).1 (v 1).1 = 0)
    (S : Finset ℕ) (j₁ j₂ : Fin 2) :
    ∫ ω, gradPartial T x v S j₁ ω * gradPartial T x v S j₂ ω ∂P =
      if j₁ = j₂ then
        ∑ ℓ ∈ S, C ℓ * ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) * ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2)
      else 0 := by
  have hint (ℓ₁ ℓ₂ : ℕ) :
      Integrable (fun ω ↦ tangentGradProj T ℓ₁ (v j₁) x ω * tangentGradProj T ℓ₂ (v j₂) x ω) P :=
    (memLp_two_tangentGradProj hT ℓ₁ (v j₁) x).integrable_mul
      (memLp_two_tangentGradProj hT ℓ₂ (v j₂) x)
  rw [show (fun ω ↦ gradPartial T x v S j₁ ω * gradPartial T x v S j₂ ω) =
      fun ω ↦ ∑ ℓ₁ ∈ S, ∑ ℓ₂ ∈ S,
        tangentGradProj T ℓ₁ (v j₁) x ω * tangentGradProj T ℓ₂ (v j₂) x ω from funext fun ω ↦ by
    dsimp [gradPartial]; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _,
    integral_finsetSum S fun ℓ₁ _ ↦ integrable_finsetSum S fun ℓ₂ _ ↦ hint ℓ₁ ℓ₂]
  simp_rw [integral_finsetSum S fun ℓ₂ _ ↦ hint _ ℓ₂,
    integral_tangentGradProj_mul hT _ _ (hv j₁) (hv j₂)]
  have hdiag : (∑ ℓ₁ ∈ S, ∑ ℓ₂ ∈ S, if ℓ₁ = ℓ₂ then
      C ℓ₁ * ((2 * (ℓ₁ : ℝ) + 1) / (4 * Real.pi) *
        ((ℓ₁ : ℝ) * ((ℓ₁ : ℝ) + 1) / 2) * @inner ℝ _ _ (v j₁).1 (v j₂).1) else 0) =
      ∑ ℓ₁ ∈ S, C ℓ₁ * ((2 * (ℓ₁ : ℝ) + 1) / (4 * Real.pi) *
        ((ℓ₁ : ℝ) * ((ℓ₁ : ℝ) + 1) / 2) * @inner ℝ _ _ (v j₁).1 (v j₂).1) :=
    Finset.sum_congr rfl fun ℓ₁ hℓ₁ ↦ by simp [hℓ₁]
  rw [hdiag]
  fin_cases j₁ <;> fin_cases j₂
  · simp [mul_assoc]
  · simp [hv_orth]
  · simp [real_inner_comm, hv_orth]
  · simp [mul_assoc]

private lemma variance_gradPartial_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C) {c : ℝ} (hc : 1 ≤ c)
    (hC_hi : ∀ ℓ : ℕ, 1 ≤ ℓ → C ℓ ≤ c * (ℓ : ℝ) ^ (-4 : ℝ))
    (x : Sphere2) (v : Fin 2 → Sphere2)
    (hv : ∀ j, @inner ℝ _ _ x.1 (v j).1 = 0) (hv_orth : @inner ℝ _ _ (v 0).1 (v 1).1 = 0)
    {M : ℕ} (hM : 4 ≤ M) {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 M) (j : Fin 2) :
    Var[gradPartial T x v S j; P] ≤ 2 * c * Real.log (M : ℝ) := by
  have hmem := memLp_two_gradPartial hT x v S j
  rw [variance_eq_integral hmem.aemeasurable, integral_gradPartial_eq_zero hT x v S j]
  simp only [sub_zero, sq]
  rw [integral_gradPartial_mul hT x v hv hv_orth S j j, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hterm (ℓ : ℕ) (hℓ : ℓ ∈ S) :
      C ℓ * ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) * ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2) ≤
        c * ((ℓ : ℝ))⁻¹ := by
    have hℓ_mem := Finset.mem_Icc.mp (hS hℓ)
    have hℓ_ge1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ_mem.1
    have hℓ_pos : (0 : ℝ) < ℓ := by linarith
    have hfac1 : (2 * (ℓ : ℝ) + 1) / (4 * Real.pi) ≤ ℓ := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [Real.two_le_pi]
    have hfac2 : (ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2 ≤ (ℓ : ℝ) ^ 2 := by nlinarith
    have hC_nn := hT.spectrum_nonneg ℓ
    refine (mul_le_mul (mul_le_mul (hC_hi ℓ hℓ_mem.1) hfac1 (by positivity) (by positivity))
      hfac2 (by positivity) (by positivity)).trans_eq ?_
    have hrpow : (ℓ : ℝ) ^ (-4 : ℝ) * (ℓ : ℝ) * (ℓ : ℝ) ^ 2 = ((ℓ : ℝ))⁻¹ := by
      rw [Real.rpow_neg hℓ_pos.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [hℓ_pos.ne']
    nlinarith
  have hsum_le :
      ∑ ℓ ∈ S, C ℓ * ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) * ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2) ≤
        c * ∑ ℓ ∈ Finset.Icc 1 M, ((ℓ : ℝ))⁻¹ :=
    (Finset.sum_le_sum hterm).trans ((Finset.sum_le_sum_of_subset_of_nonneg hS
      fun _ _ _ ↦ by positivity).trans_eq (Finset.mul_sum _ _ _).symm)
  have hlog_ge1 : 1 ≤ Real.log (M : ℝ) := by
    have hM_ge : Real.exp 1 ≤ M :=
      (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 4)).le.trans
        (by exact_mod_cast hM)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hM_ge
  calc ∑ ℓ ∈ S, C ℓ * ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) * ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2)
      ≤ c * (1 + Real.log (M : ℝ)) := hsum_le.trans
        (mul_le_mul_of_nonneg_left (harmonic_sum_Icc_le (by omega)) (by positivity))
    _ ≤ 2 * c * Real.log (M : ℝ) := by nlinarith

private lemma isGaussianProcess_gradPartial_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C) (x : Sphere2) (v : Fin 2 → Sphere2)
    (S : Finset ℕ) :
    IsGaussianProcess (fun (j : Fin 2) ω ↦ gradPartial T x v S j ω) P := by
  classical
  refine (isGaussianProcess_sphericalLayerProj_and_tangentGradProj hT).of_isGaussianProcess
    fun j ↦ ?_
  let I : Finset (Sphere2 ⊕ (ℕ × Sphere2) ⊕ (ℕ × Sphere2 × Sphere2)) :=
    S.image (fun ℓ ↦ Sum.inr (Sum.inr (ℓ, v j, x)))
  let L : (I → ℝ) →L[ℝ] ℝ :=
    { toFun := fun g ↦ ∑ ℓ ∈ S.attach,
        g ⟨Sum.inr (Sum.inr (ℓ.1, v j, x)), Finset.mem_image_of_mem _ ℓ.2⟩
      map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum]
      cont := continuous_finset_sum_eval S.attach _ }
  exact ⟨I, L, fun ω ↦ (Finset.sum_attach S fun ℓ ↦ tangentGradProj T ℓ (v j) x ω).symm⟩

private lemma indepFun_gradPartial_components {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C) (x : Sphere2) (v : Fin 2 → Sphere2)
    (hv : ∀ j, @inner ℝ _ _ x.1 (v j).1 = 0) (hv_orth : @inner ℝ _ _ (v 0).1 (v 1).1 = 0)
    (S : Finset ℕ) :
    IndepFun (gradPartial T x v S 0) (gradPartial T x v S 1) P := by
  have hgp : IsGaussianProcess
      (Sum.elim (fun _ : Fin 1 ↦ gradPartial T x v S 0) (fun _ : Fin 1 ↦ gradPartial T x v S 1))
      P := by
    rw [show Sum.elim (fun _ : Fin 1 ↦ gradPartial T x v S 0)
        (fun _ : Fin 1 ↦ gradPartial T x v S 1) = (fun j ω ↦ gradPartial T x v S j ω) ∘
        Sum.elim (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ : Fin 1 ↦ (1 : Fin 2)) from by
      ext u ω; cases u <;> rfl]
    exact (isGaussianProcess_gradPartial_pair hT x v S).comp_right _
  have hind := hgp.indepFun_of_covariance_eq_zero
    (fun _ ↦ (measurable_gradPartial hT x v S 0).aemeasurable)
    (fun _ ↦ (measurable_gradPartial hT x v S 1).aemeasurable)
    (fun _ _ ↦ by
      rw [covariance_eq_sub (memLp_two_gradPartial hT x v S 0) (memLp_two_gradPartial hT x v S 1),
        integral_gradPartial_eq_zero hT x v S 0, integral_gradPartial_eq_zero hT x v S 1,
        zero_mul, sub_zero]
      exact (integral_gradPartial_mul hT x v hv hv_orth S 0 1).trans (by simp))
  exact hind.comp (measurable_pi_apply (0 : Fin 1)) (measurable_pi_apply (0 : Fin 1))

private lemma indepFun_gradPartial_disjoint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C) (x : Sphere2) (v : Fin 2 → Sphere2)
    (hv : ∀ j, @inner ℝ _ _ x.1 (v j).1 = 0) {S₁ S₂ : Finset ℕ} (hdisj : Disjoint S₁ S₂) :
    IndepFun
      (fun ω (p : S₁ × Fin 2) ↦ tangentGradProj T p.1.1 (v p.2) x ω)
      (fun ω ↦ (gradPartial T x v S₂ 0 ω, gradPartial T x v S₂ 1 ω)) P := by
  have hfin := (iIndepFun_tangentGradProj hT x v hv).indepFun_finset S₁ S₂ hdisj
    fun ℓ ↦ measurable_pi_iff.mpr fun j ↦ measurable_tangentGradProj hT ℓ (v j) x
  let f1 : (S₁ → Fin 2 → ℝ) → (S₁ × Fin 2 → ℝ) := fun g p ↦ g p.1 p.2
  let f2 : (S₂ → Fin 2 → ℝ) → ℝ × ℝ := fun g ↦
    (∑ ℓ ∈ S₂.attach, g ℓ 0, ∑ ℓ ∈ S₂.attach, g ℓ 1)
  have hf1 : Measurable f1 := measurable_pi_iff.mpr fun p ↦
    (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  have hf2 : Measurable f2 := Measurable.prodMk
    (Finset.measurable_sum S₂.attach fun ℓ _ ↦ (measurable_pi_apply 0).comp (measurable_pi_apply ℓ))
    (Finset.measurable_sum S₂.attach fun ℓ _ ↦ (measurable_pi_apply 1).comp (measurable_pi_apply ℓ))
  have heq2 : (fun ω ↦ (gradPartial T x v S₂ 0 ω, gradPartial T x v S₂ 1 ω)) =
      f2 ∘ fun ω (ℓ : S₂) (j : Fin 2) ↦ tangentGradProj T ℓ.1 (v j) x ω := by
    funext ω; dsimp [f2, gradPartial]; congr 1 <;>
    exact (Finset.sum_attach S₂ fun ℓ ↦ tangentGradProj T ℓ (v _) x ω).symm
  rw [show (fun ω (p : S₁ × Fin 2) ↦ tangentGradProj T p.1.1 (v p.2) x ω) =
      f1 ∘ fun ω (ℓ : S₁) (j : Fin 2) ↦ tangentGradProj T ℓ.1 (v j) x ω from rfl, heq2]
  exact hfin.comp hf1 hf2

private lemma measureReal_grad_step
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    (x : Sphere2) (v : Fin 2 → Sphere2) (hv : ∀ j, @inner ℝ _ _ x.1 (v j).1 = 0)
    (L : ℕ → ℕ) (hL_mono : Monotone L) (hL1 : ∀ n, 1 ≤ L n) (τ : ℕ → ℝ) {m K : ℕ}
    (hmK : m ≤ K + 1) :
    let G : ℕ → Fin 2 → Ω → ℝ := fun n j ω ↦ gradPartial T x v (Finset.Icc 1 (L n)) j ω
    let U : ℕ → Fin 2 → Ω → ℝ :=
      fun n j ω ↦ gradPartial T x v (Finset.Ioc (L n) (L (n + 1))) j ω
    let A : ℕ → Set Ω := fun n ↦ {ω | |G (n + 1) 0 ω| ≤ τ n ∧ |G (n + 1) 1 ω| ≤ τ n}
    P.real (⋂ k ∈ Finset.Icc m (K + 1), (A k)ᶜ) ≤
      (1 - P.real {ω | |U (K + 1) 0 ω| ≤ τ (K + 1) / 2 ∧
          |U (K + 1) 1 ω| ≤ τ (K + 1) / 2}) *
        P.real (⋂ k ∈ Finset.Icc m K, (A k)ᶜ) +
      P.real {ω | τ (K + 1) / 2 < |G (K + 1) 0 ω| ∨ τ (K + 1) / 2 < |G (K + 1) 1 ω|} := by
  intro G U A
  let past : Set Ω := ⋂ k ∈ Finset.Icc m K, (A k)ᶜ
  let EU : Set Ω := {ω | |U (K + 1) 0 ω| ≤ τ (K + 1) / 2 ∧ |U (K + 1) 1 ω| ≤ τ (K + 1) / 2}
  let EV : Set Ω := {ω | τ (K + 1) / 2 < |G (K + 1) 0 ω| ∨ τ (K + 1) / 2 < |G (K + 1) 1 ω|}
  have hinter_eq : (⋂ k ∈ Finset.Icc m (K + 1), (A k)ᶜ) = past ∩ (A (K + 1))ᶜ := by
    ext ω; simp only [past, Set.mem_iInter, Set.mem_inter_iff, Finset.mem_Icc]
    refine ⟨fun h ↦ ⟨fun k hk ↦ h k ⟨hk.1, by omega⟩, h (K + 1) ⟨hmK, le_rfl⟩⟩,
      fun ⟨h1, h2⟩ k hk ↦ ?_⟩
    rcases eq_or_lt_of_le hk.2 with rfl | _
    · exact h2
    · exact h1 k ⟨hk.1, by omega⟩
  have hsub : past ∩ (A (K + 1))ᶜ ⊆ (past ∩ EUᶜ) ∪ EV := fun ω ⟨hpast, hnotA⟩ ↦ by
    by_cases hEV : ω ∈ EV
    · exact Or.inr hEV
    · refine Or.inl ⟨hpast, fun hEU ↦ hnotA ?_⟩
      simp only [EV, Set.mem_ofPred_eq, not_or, not_lt] at hEV
      simp only [EU, Set.mem_ofPred_eq] at hEU
      have hadd (j : Fin 2) : G (K + 1 + 1) j ω = G (K + 1) j ω + U (K + 1) j ω := by
        have hle : L (K + 1) ≤ L (K + 1 + 1) := hL_mono (by omega)
        have h1 := hL1 (K + 1)
        have hun : Finset.Icc 1 (L (K + 1 + 1)) =
            Finset.Icc 1 (L (K + 1)) ∪ Finset.Ioc (L (K + 1)) (L (K + 1 + 1)) := by
          ext ℓ; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
        have hdisj : Disjoint (Finset.Icc 1 (L (K + 1))) (Finset.Ioc (L (K + 1)) (L (K + 1 + 1))) :=
          Finset.disjoint_left.mpr fun ℓ h1 h2 ↦ by
            rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
        dsimp [G, U, gradPartial]; rw [hun, Finset.sum_union hdisj]
      exact ⟨(hadd 0 ▸ abs_add_le _ _).trans (by linarith [hEV.1, hEU.1]),
        (hadd 1 ▸ abs_add_le _ _).trans (by linarith [hEV.2, hEU.2])⟩
  have hind_split : P.real (past ∩ EUᶜ) = (1 - P.real EU) * P.real past := by
    let S_past := Finset.Icc 1 (L (K + 1))
    let Φ_past : Ω → (S_past × Fin 2 → ℝ) := fun ω p ↦ tangentGradProj T p.1.1 (v p.2) x ω
    let Φ_U : Ω → ℝ × ℝ := fun ω ↦ (U (K + 1) 0 ω, U (K + 1) 1 ω)
    have h_ind := indepFun_gradPartial_disjoint hT x v hv
      (S₁ := S_past) (S₂ := Finset.Ioc (L (K + 1)) (L (K + 1 + 1)))
      (Finset.disjoint_left.mpr fun ℓ h1 h2 ↦ by
        rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega)
    let P_set : Set (S_past × Fin 2 → ℝ) := ⋂ k ∈ Finset.Icc m K,
      {g | ¬ (|∑ ℓ : S_past, if ℓ.1 ≤ L (k + 1) then g (ℓ, 0) else 0| ≤ τ k ∧
        |∑ ℓ : S_past, if ℓ.1 ≤ L (k + 1) then g (ℓ, 1) else 0| ≤ τ k)}
    have hP_meas : MeasurableSet P_set := by
      have hsm (k : ℕ) (j : Fin 2) : Measurable (fun g : S_past × Fin 2 → ℝ ↦
          ∑ ℓ : S_past, if ℓ.1 ≤ L (k + 1) then g (ℓ, j) else 0) :=
        Finset.measurable_sum Finset.univ fun ℓ _ ↦ by
          by_cases h : ℓ.1 ≤ L (k + 1) <;> simp [h, measurable_pi_apply]
      exact MeasurableSet.biInter (Finset.Icc m K).countable_toSet fun k _ ↦
        ((measurableSet_le (continuous_abs.measurable.comp (hsm k 0)) measurable_const).inter
          (measurableSet_le (continuous_abs.measurable.comp (hsm k 1)) measurable_const)).compl
    have hP_pre : Φ_past ⁻¹' P_set = past := by
      ext ω; simp only [Set.mem_preimage, Set.mem_iInter, P_set, past, A, Set.mem_ofPred_eq,
        Set.mem_compl_iff]
      refine forall₂_congr fun k hk ↦ ?_
      have hk_le : L (k + 1) ≤ L (K + 1) := hL_mono (by have := (Finset.mem_Icc.mp hk).2; omega)
      have hsum_eq (j : Fin 2) :
          (∑ ℓ : S_past, if ℓ.1 ≤ L (k + 1) then Φ_past ω (ℓ, j) else 0) = G (k + 1) j ω := by
        dsimp [G, gradPartial, Φ_past]
        rw [Finset.sum_attach S_past (fun ℓ ↦ if ℓ ≤ L (k + 1) then
          tangentGradProj T ℓ (v j) x ω else 0), ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext ℓ; simp only [S_past, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hk_le⟩, h.2⟩⟩
      simp_rw [hsum_eq]
    let U_set : Set (ℝ × ℝ) := {p | |p.1| ≤ τ (K + 1) / 2 ∧ |p.2| ≤ τ (K + 1) / 2}
    have hU_set_meas : MeasurableSet U_set :=
      (measurableSet_le (continuous_abs.comp continuous_fst).measurable measurable_const).inter
        (measurableSet_le (continuous_abs.comp continuous_snd).measurable measurable_const)
    have hU_meas : MeasurableSet EU :=
      (measurableSet_le (continuous_abs.measurable.comp (measurable_gradPartial hT x v _ 0))
        measurable_const).inter
        (measurableSet_le (continuous_abs.measurable.comp (measurable_gradPartial hT x v _ 1))
          measurable_const)
    have hcomp : P.real (EUᶜ) = 1 - P.real EU := by
      have hs := measureReal_add_measureReal_compl (μ := P) hU_meas; rw [probReal_univ] at hs
      linarith
    have hmul := congrArg ENNReal.toReal
      (h_ind.measure_inter_preimage_eq_mul P_set U_setᶜ hP_meas hU_set_meas.compl)
    rw [ENNReal.toReal_mul] at hmul
    have hU_pre : Φ_U ⁻¹' U_setᶜ = EUᶜ := rfl
    rw [← hP_pre, ← hU_pre, Measure.real_def, hmul, hP_pre, hU_pre, ← Measure.real_def,
      ← Measure.real_def, hcomp, mul_comm]
  calc P.real (⋂ k ∈ Finset.Icc m (K + 1), (A k)ᶜ)
      = P.real (past ∩ (A (K + 1))ᶜ) := by rw [hinter_eq]
    _ ≤ P.real ((past ∩ EUᶜ) ∪ EV) := measureReal_mono hsub
    _ ≤ P.real (past ∩ EUᶜ) + P.real EV := measureReal_union_le _ _
    _ = (1 - P.real EU) * P.real past + P.real EV := by rw [hind_split]

/-- Almost-sure Borel--Cantelli recurrence for normalized tangent-gradient partial sums along the
super-exponential scale sequence `lilL` and `lilR`. -/
theorem ae_frequently_grad_small
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C) (hC : HasCriticalPowerSpectrum C)
    (x v₀ v₁ : Sphere2)
    (hx₀ : @inner ℝ _ _ x.1 v₀.1 = 0) (hx₁ : @inner ℝ _ _ x.1 v₁.1 = 0)
    (hv₀₁ : @inner ℝ _ _ v₀.1 v₁.1 = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∃ᶠ n in atTop,
      phi (lilR (n + 1)) * lilR (n + 1) *
        (|gradPartial T x ![v₀, v₁] (Finset.Icc 1 (lilL (n + 1))) 0 ω| +
          |gradPartial T x ![v₀, v₁] (Finset.Icc 1 (lilL (n + 1))) 1 ω|) ≤ δ / 2 := by
  obtain ⟨c, hc, hC_b⟩ := hC
  let v : Fin 2 → Sphere2 := ![v₀, v₁]
  have hv : ∀ j, @inner ℝ _ _ x.1 (v j).1 = 0 := fun j ↦ by fin_cases j <;> simpa [v]
  let G : ℕ → Fin 2 → Ω → ℝ := fun n j ω ↦ gradPartial T x v (Finset.Icc 1 (lilL n)) j ω
  let U : ℕ → Fin 2 → Ω → ℝ := fun n j ω ↦
    gradPartial T x v (Finset.Ioc (lilL n) (lilL (n + 1))) j ω
  let τ : ℕ → ℝ := fun n ↦ (δ / 4) * (phi (lilR (n + 1)) * lilR (n + 1))⁻¹
  have hτ_pos (n : ℕ) : 0 < τ n :=
    mul_pos (by positivity) (inv_pos.mpr (mul_pos (phi_lilR_pos (n + 1)) (lilR_pos (n + 1))))
  have hτ_sq_ge (n : ℕ) :
      (δ ^ 2 / 64) * Real.log (lilL (n + 1) : ℝ) / (((n : ℝ) + 3) * Real.log ((n : ℝ) + 3)) ≤
        τ n ^ 2 := by
    have hlog_n3 : 0 < Real.log ((n : ℝ) + 3) :=
      Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hlog_pos : 0 < Real.log |Real.log (lilR (n + 1))| := by
      have := (log_abs_log_lilR_bounds (n + 1)).1
      rw [show (((n + 1 : ℕ) : ℝ) + 2) = (n : ℝ) + 3 by push_cast; ring] at this
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have habs_pos : 0 < |Real.log (lilR (n + 1))| :=
      lt_of_lt_of_le (log_lilL_pos (n + 1)) (abs_log_lilR_bounds (n + 1)).1
    have hinv_sq : (phi (lilR (n + 1)) * lilR (n + 1))⁻¹ ^ 2 =
        |Real.log (lilR (n + 1))| / Real.log |Real.log (lilR (n + 1))| := by
      rw [phi_lilR_mul_lilR (n + 1), inv_pow, Real.sq_sqrt (div_nonneg hlog_pos.le habs_pos.le),
        inv_div]
    rw [show τ n ^ 2 = (δ ^ 2 / 16) * (phi (lilR (n + 1)) * lilR (n + 1))⁻¹ ^ 2 by dsimp [τ]; ring,
      hinv_sq]
    have h2 := (log_abs_log_lilR_bounds (n + 1)).2
    rw [show ((n + 1 : ℕ) : ℝ) + 2 = (n : ℝ) + 3 by push_cast; ring] at h2
    have hdiv := div_le_div₀ habs_pos.le (abs_log_lilR_bounds (n + 1)).1 hlog_pos h2
    calc (δ ^ 2 / 64) * Real.log (lilL (n + 1) : ℝ) / (((n : ℝ) + 3) * Real.log ((n : ℝ) + 3))
        = (δ ^ 2 / 16) *
          (Real.log (lilL (n + 1) : ℝ) / (4 * ((n : ℝ) + 3) * Real.log ((n : ℝ) + 3))) := by
            field_simp [hlog_n3.ne', show (n : ℝ) + 3 ≠ 0 by positivity]; ring
      _ ≤ (δ ^ 2 / 16) * (|Real.log (lilR (n + 1))| / Real.log |Real.log (lilR (n + 1))|) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
  have hvarU (n : ℕ) (j : Fin 2) : Var[U n j; P] ≤ 2 * c * Real.log (lilL (n + 1) : ℝ) :=
    variance_gradPartial_le hT hc (fun ℓ hℓ ↦ (hC_b ℓ hℓ).2) x v hv hv₀₁ (lilL_ge_four (n + 1))
      (fun _ hℓ ↦ Finset.mem_Icc.mpr ⟨le_trans (le_trans (by norm_num) (lilL_ge_four n))
        (Finset.mem_Ioc.mp hℓ).1.le, (Finset.mem_Ioc.mp hℓ).2⟩) j
  have hvarV (n : ℕ) (j : Fin 2) : Var[G n j; P] ≤ 2 * c * Real.log (lilL n : ℝ) :=
    variance_gradPartial_le hT hc (fun ℓ hℓ ↦ (hC_b ℓ hℓ).2) x v hv hv₀₁ (lilL_ge_four n)
      Finset.Subset.rfl j
  let c₀ : ℝ := (2 / √(2 * Real.pi)) * Real.exp (-1 / 2)
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  let q : ℕ → ℝ := fun n ↦ P.real {ω | |U n 0 ω| ≤ τ n / 2 ∧ |U n 1 ω| ≤ τ n / 2}
  let e : ℕ → ℝ := fun n ↦ P.real {ω | τ n / 2 < |G n 0 ω| ∨ τ n / 2 < |G n 1 ω|}
  let A : ℕ → Set Ω := fun n ↦ {ω | |G (n + 1) 0 ω| ≤ τ n ∧ |G (n + 1) 1 ω| ≤ τ n}
  have hq_bounds (n : ℕ) :
      c₀ ^ 2 * min 1 (δ ^ 2 / (512 * c * ((n : ℝ) + 3) * Real.log ((n : ℝ) + 3))) ≤ q n := by
    have hlog_n3 : 0 < Real.log ((n : ℝ) + 3) :=
      Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    let σ : ℝ := Real.sqrt (2 * c * Real.log (lilL (n + 1) : ℝ))
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (mul_pos (by positivity) (log_lilL_pos (n + 1)))
    let r_n : ℝ := δ / Real.sqrt (512 * c * ((n : ℝ) + 3) * Real.log ((n : ℝ) + 3))
    let t : ℝ := min 1 r_n
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hδ (Real.sqrt_pos.mpr (by positivity)))
    have ht_le_ratio : t ≤ (τ n / 2) / σ := by
      have hden_pos : 0 < 512 * c * ((n : ℝ) + 3) * Real.log ((n : ℝ) + 3) := by positivity
      have hnum_pos : 0 < 2 * c * Real.log (lilL (n + 1) : ℝ) :=
        mul_pos (by positivity) (log_lilL_pos (n + 1))
      have h1 := hτ_sq_ge n; rw [div_le_iff₀ (mul_pos (by positivity) hlog_n3)] at h1
      have hsq : r_n ^ 2 ≤ ((τ n / 2) / σ) ^ 2 := by
        rw [div_pow, div_pow, Real.sq_sqrt hden_pos.le, Real.sq_sqrt hnum_pos.le,
          div_le_div_iff₀ hden_pos hnum_pos]; nlinarith [log_lilL_pos (n + 1)]
      exact (min_le_right 1 r_n).trans (by
        have : 0 ≤ r_n := by dsimp [r_n]; positivity
        nlinarith [div_nonneg (by linarith [hτ_pos n] : 0 ≤ τ n / 2) hσ_pos.le])
    have hcomp (j : Fin 2) : c₀ * t ≤ P.real {ω | |U n j ω| ≤ τ n / 2} := by
      rw [prob_abs_le_map_gaussian (measurable_gradPartial hT x v _ j)
        ((isGaussianProcess_gradPartial_pair hT x v _).hasGaussianLaw_eval j)
        (integral_gradPartial_eq_zero hT x v _ j)]
      refine (small_ball_gaussianReal_zero_one_lower ht_pos.le (min_le_left _ _)).trans ?_
      refine (measureReal_mono (s₁ := {y : ℝ | |y| ≤ t}) (s₂ := {y : ℝ | |y| ≤ (τ n / 2) / σ})
        fun _ hy ↦ le_trans hy ht_le_ratio).trans (gaussianReal_abs_le_of_var_le hσ_pos ?_
          (by linarith [hτ_pos n]))
      exact (Real.coe_toNNReal _ (variance_nonneg _ _)).le.trans
        ((hvarU n j).trans_eq (Real.sq_sqrt (mul_pos (by positivity)
          (log_lilL_pos (n + 1))).le).symm)
    have hmeas0 : MeasurableSet {y : ℝ | |y| ≤ τ n / 2} :=
      measurableSet_le continuous_abs.measurable measurable_const
    have hinter : q n = P.real {ω | |U n 0 ω| ≤ τ n / 2} * P.real {ω | |U n 1 ω| ≤ τ n / 2} := by
      have h := congrArg ENNReal.toReal ((indepFun_gradPartial_components hT x v hv hv₀₁
        (Finset.Ioc (lilL n) (lilL (n + 1)))).measure_inter_preimage_eq_mul
        {y : ℝ | |y| ≤ τ n / 2} {y : ℝ | |y| ≤ τ n / 2} hmeas0 hmeas0)
      rw [ENNReal.toReal_mul] at h
      dsimp [q]; rw [Measure.real_def, Measure.real_def, Measure.real_def,
        show {ω | |U n 0 ω| ≤ τ n / 2 ∧ |U n 1 ω| ≤ τ n / 2} =
          (U n 0 ⁻¹' {y | |y| ≤ τ n / 2}) ∩ (U n 1 ⁻¹' {y | |y| ≤ τ n / 2}) from rfl]
      exact h
    have ht_sq : min 1 (r_n ^ 2) ≤ t ^ 2 := by
      dsimp [t]; rcases le_total 1 r_n with h1 | h1
      · rw [min_eq_left h1, one_pow, min_eq_left (by nlinarith : 1 ≤ r_n ^ 2)]
      · have hr0 : 0 ≤ r_n := by dsimp [r_n]; positivity
        rw [min_eq_right h1, min_eq_right (by nlinarith : r_n ^ 2 ≤ 1)]
    have hrn_sq : r_n ^ 2 = δ ^ 2 / (512 * c * ((n : ℝ) + 3) * Real.log ((n : ℝ) + 3)) := by
      dsimp [r_n]; rw [div_pow, Real.sq_sqrt (by positivity)]
    rw [← hrn_sq]
    exact (mul_le_mul_of_nonneg_left ht_sq (sq_nonneg _)).trans <|
      ((by rw [hinter, sq]; exact mul_le_mul (hcomp 0) (hcomp 1) (by positivity) (by positivity) :
        (c₀ * t) ^ 2 ≤ q n).trans_eq' (by ring))
  let a_e : ℝ := δ ^ 2 / (1024 * c)
  have ha_e : 0 < a_e := by dsimp [a_e]; positivity
  have he_le (n : ℕ) : e n ≤ 4 * Real.exp (-a_e * ((n : ℝ) + 3)) := by
    let σV : ℝ := Real.sqrt (2 * c * Real.log (lilL n : ℝ))
    have hσV_pos : 0 < σV := Real.sqrt_pos.mpr (mul_pos (by positivity) (log_lilL_pos n))
    have harg_ge : a_e * ((n : ℝ) + 3) ≤ ((τ n / 2) / σV) ^ 2 / 2 := by
      have hlog_n3_pos : 0 < Real.log ((n : ℝ) + 3) :=
        Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hlog_n3_le : Real.log ((n : ℝ) + 3) ≤ (n : ℝ) + 3 :=
        (Real.log_le_sub_one_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans (by linarith)
      have hdiv : ((n : ℝ) + 3) * Real.log (lilL n : ℝ) ≤
          Real.log (lilL (n + 1) : ℝ) / (((n : ℝ) + 3) * Real.log ((n : ℝ) + 3)) := by
        rw [le_div_iff₀ (mul_pos (by positivity) hlog_n3_pos)]
        calc ((n : ℝ) + 3) * Real.log (lilL n : ℝ) * (((n : ℝ) + 3) * Real.log ((n : ℝ) + 3))
            ≤ ((n : ℝ) + 3) * Real.log (lilL n : ℝ) * (((n : ℝ) + 3) * ((n : ℝ) + 3)) := by
              gcongr
          _ = ((n : ℝ) + 3) ^ 3 * Real.log (lilL n : ℝ) := by ring
          _ ≤ Real.log (lilL (n + 1) : ℝ) := log_lilL_succ_ge n
      have htau_ge : (δ ^ 2 / 64) * ((n : ℝ) + 3) * Real.log (lilL n : ℝ) ≤ τ n ^ 2 := by
        rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans
          (by simpa [mul_div_assoc'] using hτ_sq_ge n)
      rw [div_pow, Real.sq_sqrt (mul_pos (by positivity) (log_lilL_pos n)).le,
        div_div, le_div_iff₀ (by positivity [log_lilL_pos n])]
      calc a_e * ((n : ℝ) + 3) * (2 * c * Real.log (lilL n : ℝ) * 2)
          = (δ ^ 2 / 256) * ((n : ℝ) + 3) * Real.log (lilL n : ℝ) := by
              dsimp [a_e]; field_simp [show c ≠ 0 by linarith]; ring
        _ ≤ (τ n / 2) ^ 2 := by linarith
    have hcomp (j : Fin 2) :
        P.real {ω | τ n / 2 < |G n j ω|} ≤ 2 * Real.exp (-a_e * ((n : ℝ) + 3)) := by
      have hs := measureReal_add_measureReal_compl (μ := P) (s := {ω | |G n j ω| ≤ τ n / 2})
        (measurableSet_le (continuous_abs.measurable.comp (measurable_gradPartial hT x v _ j))
          measurable_const)
      rw [probReal_univ, show {ω | |G n j ω| ≤ τ n / 2}ᶜ = {ω | τ n / 2 < |G n j ω|} by
          ext ω; simp [not_le],
        prob_abs_le_map_gaussian (measurable_gradPartial hT x v _ j)
          ((isGaussianProcess_gradPartial_pair hT x v _).hasGaussianLaw_eval j)
          (integral_gradPartial_eq_zero hT x v _ j)] at hs
      have hge := (large_ball_gaussianReal_zero_one_lower (t := (τ n / 2) / σV)
        (div_nonneg (by linarith [hτ_pos n]) hσV_pos.le)).trans (gaussianReal_abs_le_of_var_le
        hσV_pos ((Real.coe_toNNReal _ (variance_nonneg _ _)).le.trans
        ((hvarV n j).trans_eq (Real.sq_sqrt (mul_pos (by positivity)
          (log_lilL_pos n)).le).symm)) (by linarith [hτ_pos n]))
      have hexp : Real.exp (-((τ n / 2) / σV) ^ 2 / 2) ≤ Real.exp (-a_e * ((n : ℝ) + 3)) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith
    exact (measureReal_mono (s₂ := {ω | τ n / 2 < |G n 0 ω|} ∪ {ω | τ n / 2 < |G n 1 ω|})
      fun _ hω ↦ hω).trans ((measureReal_union_le _ _).trans (by linarith [hcomp 0, hcomp 1]))
  have he_summable : Summable e :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun n ↦ (he_le n).trans_eq (by
      rw [show -a_e * ((n : ℝ) + 3) = -3 * a_e + (n : ℕ) * (-a_e) by ring, Real.exp_add,
        Real.exp_nat_mul]; ring))
      ((summable_geometric_of_lt_one (Real.exp_pos (-a_e)).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha_e))).mul_left (4 * Real.exp (-3 * a_e)))
  have hq_diverge : Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.range K, q n) atTop atTop := by
    let κ : ℝ := δ ^ 2 / (512 * c); let N₀ : ℕ := ⌈κ⌉₊
    have hterm_ge (n : ℕ) (hn : N₀ ≤ n) :
        c₀ ^ 2 * κ * (((n : ℝ) + 3) * Real.log ((n : ℝ) + 3))⁻¹ ≤ q n := by
      have hlog_n3 : 0 < Real.log ((n : ℝ) + 3) :=
        Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hlog_ge1 : 1 ≤ Real.log ((n : ℝ) + 3) := by
        have hexp3 : Real.exp 1 ≤ (n : ℝ) + 3 :=
          (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3)).le.trans
            (by linarith [Nat.cast_nonneg (α := ℝ) n])
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp3
      have hN₀ : κ ≤ ((n : ℝ) + 3) * Real.log ((n : ℝ) + 3) := by
        nlinarith [(Nat.le_ceil κ).trans (Nat.cast_le.mpr hn), Nat.cast_nonneg (α := ℝ) n]
      have h1 : δ ^ 2 / (512 * c * ((n : ℝ) + 3) * Real.log ((n : ℝ) + 3)) ≤ 1 := by
        rw [show δ ^ 2 / (512 * c * ((n : ℝ) + 3) * Real.log ((n : ℝ) + 3)) =
            κ / (((n : ℝ) + 3) * Real.log ((n : ℝ) + 3)) by
              dsimp [κ]; field_simp [show c ≠ 0 by linarith, hlog_n3.ne',
                show (n : ℝ) + 3 ≠ 0 by positivity], div_le_one (by positivity)]
        exact hN₀
      calc c₀ ^ 2 * κ * (((n : ℝ) + 3) * Real.log ((n : ℝ) + 3))⁻¹
          = c₀ ^ 2 * (δ ^ 2 / (512 * c * ((n : ℝ) + 3) * Real.log ((n : ℝ) + 3))) := by
            dsimp [κ]; field_simp [show c ≠ 0 by linarith, hlog_n3.ne',
              show (n : ℝ) + 3 ≠ 0 by positivity]
        _ ≤ q n := by simpa [min_eq_right h1] using hq_bounds n
    let sN₀ : ℝ := ∑ n ∈ Finset.range N₀, (((n : ℝ) + 3) * Real.log ((n : ℝ) + 3))⁻¹
    have hκ_pos : 0 < c₀ ^ 2 * κ := by positivity [show 0 < κ by positivity]
    have htend := Tendsto.const_mul_atTop hκ_pos
      (tendsto_sum_range_inv_mul_log_atTop.atTop_add (tendsto_const_nhds (x := -sN₀)))
    rw [tendsto_atTop_atTop] at htend ⊢
    intro M₀; obtain ⟨M, hM⟩ := htend M₀
    refine ⟨max N₀ M, fun K hK ↦ (hM K (le_trans (le_max_right _ _) hK)).trans ?_⟩
    rw [show (∑ n ∈ Finset.range K, (((n : ℝ) + 3) * Real.log ((n : ℝ) + 3))⁻¹) + (-sN₀) =
        (∑ n ∈ Finset.range K, (((n : ℝ) + 3) * Real.log ((n : ℝ) + 3))⁻¹) - sN₀ by ring,
      ← Finset.sum_Ico_eq_sub _ (le_trans (le_max_left _ _) hK), Finset.mul_sum]
    exact (Finset.sum_le_sum fun n hn ↦ hterm_ge n (Finset.mem_Ico.mp hn).1).trans
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ hn ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2) fun _ _ _ ↦ measureReal_nonneg)
  have hB_iter {m J : ℕ} (hmJ : m ≤ J) (d : ℕ) :
      P.real (⋂ k ∈ Finset.Icc m (J + d), (A k)ᶜ) ≤
        Real.exp (-∑ i ∈ Finset.range d, q (J + 1 + i)) +
          ∑ i ∈ Finset.range d, e (J + 1 + i) := by
    induction d with
    | zero => simp [measureReal_le_one]
    | succ k ih =>
      have h1q_nn : 0 ≤ 1 - q (J + k + 1) := sub_nonneg.mpr measureReal_le_one
      have h1q_exp : 1 - q (J + k + 1) ≤ Real.exp (-q (J + k + 1)) := by
        linarith [Real.add_one_le_exp (-q (J + k + 1))]
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.range k, e (J + 1 + i) :=
        Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
      rw [show J + (k + 1) = J + k + 1 by ring]
      refine (measureReal_grad_step hT x v hv lilL lilL_strictMono.monotone
        (fun j ↦ le_trans (by norm_num) (lilL_ge_four j)) τ (by omega : m ≤ J + k + 1)).trans ?_
      have hmul1 := mul_le_mul_of_nonneg_left ih h1q_nn
      have hmul2 := mul_le_mul_of_nonneg_right h1q_exp
        (Real.exp_nonneg (-∑ i ∈ Finset.range k, q (J + 1 + i)))
      have hmul3 := mul_le_of_le_one_left hsum_nn (by linarith [show 0 ≤ q (J + k + 1) from
        measureReal_nonneg] : 1 - q (J + k + 1) ≤ 1)
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        congrArg q (by ring : J + 1 + k = J + k + 1),
        congrArg e (by ring : J + 1 + k = J + k + 1), neg_add, Real.exp_add,
        mul_comm (Real.exp (-∑ i ∈ Finset.range k, q (J + 1 + i)))]
      linarith
  have hnull (m : ℕ) : P (⋂ k ∈ Set.Ici m, (A k)ᶜ) = 0 := by
    refine (measureReal_eq_zero_iff (measure_ne_top P _)).mp (le_antisymm
      (le_of_forall_pos_le_add fun ε hε ↦ ?_) measureReal_nonneg)
    rw [zero_add]
    have htail_lim : Tendsto (fun J : ℕ ↦ ∑' i : ℕ, e (J + i)) atTop (𝓝 0) := by
      have hcon : (fun J : ℕ ↦ ∑' i : ℕ, e (J + i)) =
          fun J : ℕ ↦ (∑' k : ℕ, e k) - ∑ k ∈ Finset.range J, e k := by
        ext J; have hadd := he_summable.sum_add_tsum_nat_add J
        simp_rw [add_comm _ J] at hadd; linarith
      rw [hcon]
      simpa using (tendsto_const_nhds (x := ∑' k : ℕ, e k)).sub
        he_summable.hasSum.tendsto_sum_nat
    obtain ⟨J₁, hJ₁⟩ := Metric.tendsto_atTop.mp htail_lim (ε / 2) (by linarith)
    let J := max m J₁
    have htail_small : ∑' i : ℕ, e (J + 1 + i) < ε / 2 := by
      have h := hJ₁ (J + 1) (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ measureReal_nonneg)] at h
      simpa [add_comm, add_assoc] using h
    have hq_tail : Tendsto (fun d : ℕ ↦ ∑ i ∈ Finset.range d, q (J + 1 + i)) atTop atTop := by
      let sJ : ℝ := ∑ k ∈ Finset.range (J + 1), q k
      refine ((hq_diverge.comp (tendsto_add_atTop_nat (J + 1))).atTop_add
        (tendsto_const_nhds (x := -sJ))).congr fun d ↦ ?_
      dsimp only [Function.comp_apply]; rw [add_comm d (J + 1), Finset.sum_range_add]
      dsimp [sJ]; ring
    obtain ⟨d, hd⟩ := Metric.tendsto_atTop.mp
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hq_tail)) (ε / 2) (by linarith)
    have hd' := hd d le_rfl; dsimp only [Function.comp_apply] at hd'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.exp_pos _).le] at hd'
    have hsub_inter : (⋂ k ∈ Set.Ici m, (A k)ᶜ) ⊆ ⋂ k ∈ Finset.Icc m (J + d), (A k)ᶜ :=
      fun _ hω ↦ Set.mem_iInter₂.mpr fun k hk ↦ Set.mem_iInter₂.mp hω k (Finset.mem_Icc.mp hk).1
    have hsum_e_le : ∑ i ∈ Finset.range d, e (J + 1 + i) ≤ ∑' i : ℕ, e (J + 1 + i) :=
      ((summable_nat_add_iff (J + 1)).mpr he_summable |>.congr fun i ↦ by
        rw [add_comm (J + 1) i]).sum_le_tsum (Finset.range d) fun _ _ ↦ measureReal_nonneg
    calc P.real (⋂ k ∈ Set.Ici m, (A k)ᶜ)
        ≤ P.real (⋂ k ∈ Finset.Icc m (J + d), (A k)ᶜ) := measureReal_mono hsub_inter
      _ ≤ Real.exp (-∑ i ∈ Finset.range d, q (J + 1 + i)) +
            ∑ i ∈ Finset.range d, e (J + 1 + i) := hB_iter (le_max_left m J₁) d
      _ ≤ ε / 2 + ε / 2 := add_le_add hd'.le (hsum_e_le.trans htail_small.le)
      _ = ε := by ring
  rw [ae_iff]; refine measure_mono_null (fun ω hω ↦ ?_) (measure_iUnion_null hnull)
  simp only [Set.mem_ofPred_eq, Filter.not_frequently, Filter.eventually_atTop, not_le] at hω
  obtain ⟨m, hm⟩ := hω; refine Set.mem_iUnion.mpr ⟨m, Set.mem_iInter₂.mpr fun k hk hAk ↦ ?_⟩
  have hphi_pos := mul_pos (phi_lilR_pos (k + 1)) (lilR_pos (k + 1))
  have hle : phi (lilR (k + 1)) * lilR (k + 1) * (|G (k + 1) 0 ω| + |G (k + 1) 1 ω|) ≤ δ / 2 :=
    (mul_le_mul_of_nonneg_left (add_le_add hAk.1 hAk.2) hphi_pos.le).trans_eq (by
      dsimp [τ]; rw [← two_mul, ← mul_assoc (2 : ℝ), mul_comm (2 * (δ / 4)), ← mul_assoc,
        mul_inv_cancel₀ hphi_pos.ne', one_mul]; ring)
  exact (hm k hk).not_ge hle

end Papers.arxiv_2508_08562
