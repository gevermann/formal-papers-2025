module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eloy Mosig, Andrea Agazzi, Dario Trevisan,
   "Quantitative convergence of trained single layer neural networks to Gaussian processes",
   arXiv:2509.24544 (v1), https://arxiv.org/abs/2509.24544. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Papers.arxiv_2509_24544.Concentration
public import Papers.arxiv_2509_24544.Defs
public import Papers.arxiv_2509_24544.MatrixOperator
public import Papers.arxiv_2509_24544.WassersteinProps

import PaperLib.Probability.Moments.Rosenthal
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Initialization Moments and Quantitative Wasserstein Normal Approximation

Gaussian initialization decompositions, conditional Gaussian laws, quantitative $p$-Wasserstein
normal approximations at initialization (Theorem B.3), empirical
preactivation covariance $L^p$ bounds, and initialization residual moments (Lemma B.8) for
`arXiv:2509.24544v1` under standard Lean axioms.
-/

public section

open MeasureTheory ProbabilityTheory Matrix WithLp Set Filter
open scoped MatrixOrder RealInnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2509_24544

private lemma continuousOn_psdSqrt {n : ℕ} :
    ContinuousOn (psdSqrt : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
      {A : Matrix (Fin n) (Fin n) ℝ | A.PosSemidef} := by
  open scoped Matrix.Norms.L2Operator in
  have h : ContinuousOn (CFC.sqrt : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
      {A : Matrix (Fin n) (Fin n) ℝ | 0 ≤ A} := CFC.continuousOn_sqrt
  refine (h.mono (show {A : Matrix (Fin n) (Fin n) ℝ | A.PosSemidef} ⊆ {A | 0 ≤ A} from
    fun _ hA ↦ hA.nonneg)).congr fun _ hA ↦
      (CFC.sqrt_unique (psdSqrt_mul_self hA) (posSemidef_psdSqrt hA).nonneg).symm

open scoped Matrix.Norms.Frobenius

section PrivateHelpers

private lemma isProbMap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → β} (hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf .univ, Set.preimage_univ, measure_univ]⟩

private lemma frobenius_norm_sq_eq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, (A i j) ^ 2 := by
  have hnn : ‖A‖₊ ^ 2 = ∑ i : m, ∑ j : n, ‖A i j‖₊ ^ 2 := by
    rw [Matrix.frobenius_nnNorm_def, ← NNReal.sqrt_eq_rpow, NNReal.sq_sqrt]
    simp_rw [NNReal.rpow_two]
  simpa only [NNReal.coe_pow, coe_nnNorm, NNReal.coe_sum, Real.norm_eq_abs, sq_abs] using
    congrArg ((↑) : ℝ≥0 → ℝ) hnn

private lemma norm_toEuclideanLin_le_frobenius_norm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : ‖Matrix.toEuclideanLin M w‖ ≤ ‖M‖ * ‖w‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (norm_nonneg M) (norm_nonneg w)) ?_
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, frobenius_norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [show ((Matrix.toEuclideanLin M w).ofLp i) ^ 2 = (∑ j : Fin n, M i j * w.ofLp j) ^ 2 by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, mulVec, dotProduct],
    EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) (fun j ↦ w.ofLp j)

private lemma sum_pow_le_card_pow_mul_sum {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 0 ≤ a i)
    {p : ℕ} (hp : 1 ≤ p) : (∑ i : Fin m, a i) ^ p ≤ (m : ℝ) ^ (p - 1) * ∑ i : Fin m, a i ^ p := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [zero_pow (show p ≠ 0 by omega)]
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have h := Real.pow_arith_mean_le_arith_mean_pow (s := Finset.univ)
      (fun _ : Fin m ↦ (m : ℝ)⁻¹) a (fun _ _ ↦ by positivity) (by simp [hm_pos.ne'])
      (fun i _ ↦ ha i) p
    rw [← Finset.mul_sum, ← Finset.mul_sum, mul_pow, inv_pow] at h
    have hmul := mul_le_mul_of_nonneg_left h (pow_nonneg hm_pos.le p)
    rwa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero p hm_pos.ne'), one_mul, ← mul_assoc,
      show (m : ℝ) ^ p * (m : ℝ)⁻¹ = (m : ℝ) ^ (p - 1) by
        conv_lhs => rw [← Nat.sub_add_cancel hp, pow_succ]
        rw [mul_assoc, mul_inv_cancel₀ hm_pos.ne', mul_one]] at hmul

private lemma frobenius_norm_pow_le_sum_abs_pow {n p : ℕ} (hp : 1 ≤ p)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖M‖ ^ p ≤ ((n * n : ℕ) : ℝ) ^ (p - 1) * ∑ i : Fin n, ∑ j : Fin n, |M i j| ^ p := by
  have hle : ‖M‖ ≤ ∑ k : Fin n × Fin n, |M k.1 k.2| := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) ?_
    rw [frobenius_norm_sq_eq,
      show (∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2) = ∑ k : Fin n × Fin n, |M k.1 k.2| ^ 2 by
        rw [Fintype.sum_prod_type]; simp_rw [sq_abs]]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
  let e := finProdFinEquiv (m := n) (n := n)
  calc ‖M‖ ^ p ≤ (∑ k : Fin (n * n), |M (e.symm k).1 (e.symm k).2|) ^ p := by
        rw [e.symm.sum_comp (fun k : Fin n × Fin n ↦ |M k.1 k.2|)]
        exact pow_le_pow_left₀ (norm_nonneg M) hle p
    _ ≤ ((n * n : ℕ) : ℝ) ^ (p - 1) * ∑ k : Fin (n * n), |M (e.symm k).1 (e.symm k).2| ^ p :=
        sum_pow_le_card_pow_mul_sum (fun _ ↦ abs_nonneg _) hp
    _ = ((n * n : ℕ) : ℝ) ^ (p - 1) * ∑ i : Fin n, ∑ j : Fin n, |M i j| ^ p := by
        rw [e.symm.sum_comp (fun k : Fin n × Fin n ↦ |M k.1 k.2| ^ p),
          Fintype.sum_prod_type (fun k : Fin n × Fin n ↦ |M k.1 k.2| ^ p)]

private lemma add_pow_le_two_pow_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {p : ℕ} (hp : 1 ≤ p) :
    (a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := by
  simpa [Fin.sum_univ_two] using sum_pow_le_card_pow_mul_sum (m := 2)
    (a := fun i : Fin 2 ↦ if i = 0 then a else b) (fun i ↦ by fin_cases i <;> assumption) hp

private lemma rpow_inv_le_imp_pow_le {x y : ℝ} {p : ℕ} (hp : 1 ≤ p) (hx : 0 ≤ x)
    (h : x ^ (1 / (p : ℝ)) ≤ y) : x ≤ y ^ p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hx _) h hp_pos.le
  rwa [← Real.rpow_mul hx, one_div_mul_cancel hp_pos.ne', Real.rpow_one, Real.rpow_natCast] at h1

private lemma memLp_iff_integrable_norm_pow {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {f : Ω → E} {p : ℕ} (hp : 1 ≤ p) (hfm : AEStronglyMeasurable f μ) :
    MemLp f (ENNReal.ofReal (p : ℝ)) μ ↔ Integrable (fun ω ↦ ‖f ω‖ ^ p) μ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp0 : ENNReal.ofReal (p : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  rw [← memLp_norm_rpow_iff hfm hp0 ENNReal.ofReal_ne_top,
    ENNReal.div_self hp0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp_pos.le,
    memLp_one_iff_integrable]
  simp only [Real.rpow_natCast]

private lemma memLp_sq_of_memLp_two_mul {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {f : Ω → E} {q : ℝ} (hf : MemLp f (ENNReal.ofReal (2 * q)) μ) :
    MemLp (fun g ↦ ‖f g‖ ^ 2) (ENNReal.ofReal q) μ := by
  have hdiv : ENNReal.ofReal (2 * q) / 2 = ENNReal.ofReal q := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_div_of_pos zero_lt_two]
    ring_nf
  simpa only [hdiv, ENNReal.toReal_ofNat, Real.rpow_two] using
    (memLp_norm_rpow_iff hf.aestronglyMeasurable two_ne_zero (by norm_num)).mpr hf

private lemma eLpNorm_eq_ofReal_integral_norm_pow {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {f : Ω → E} {p : ℕ} (hp : 1 ≤ p)
    (hf : MemLp f (ENNReal.ofReal (p : ℝ)) μ) : eLpNorm f (ENNReal.ofReal (p : ℝ)) μ =
      ENNReal.ofReal ((∫ ω, ‖f ω‖ ^ p ∂μ) ^ (1 / (p : ℝ))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
    hf.aestronglyMeasurable, eLpNorm', ENNReal.toReal_ofReal hp_pos.le,
    show (∫⁻ ω, ‖f ω‖ₑ ^ (p : ℝ) ∂μ) = ENNReal.ofReal (∫ ω, ‖f ω‖ ^ p ∂μ) by
      rw [ofReal_integral_eq_lintegral_ofReal
        ((memLp_iff_integrable_norm_pow hp hf.aestronglyMeasurable).mp hf)
        (Filter.Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) _)]
      exact lintegral_congr fun _ ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le,
          Real.rpow_natCast],
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _)
      (by positivity)]

private lemma integral_inner_stdGaussian_pow_two_mul {k : ℕ} (u : EuclideanSpace ℝ (Fin k))
    (m : ℕ) : ∫ a, ⟪u, a⟫ ^ (2 * m) ∂(stdGaussian (EuclideanSpace ℝ (Fin k))) =
      ((2 * m - 1).doubleFactorial : ℝ) * ‖u‖ ^ (2 * m) := by
  have hlaw : (stdGaussian (EuclideanSpace ℝ (Fin k))).map (fun a ↦ ⟪u, a⟫) =
      (gaussianReal 0 1).map (fun z ↦ ‖u‖ * z) := by
    apply Measure.ext_of_charFun; ext t
    rw [charFun_apply_real, charFun_apply_real, integral_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop),
      show (fun a : EuclideanSpace ℝ (Fin k) ↦ Complex.exp ((t : ℂ) * (⟪u, a⟫ : ℂ) * Complex.I)) =
        fun a ↦ Complex.exp ((⟪a, t • u⟫ : ℂ) * Complex.I) by
          ext a; congr 2; rw [real_inner_comm, inner_smul_right]; push_cast; ring,
      show (fun z : ℝ ↦ Complex.exp ((t : ℂ) * ((‖u‖ * z : ℝ) : ℂ) * Complex.I)) =
        fun z : ℝ ↦ Complex.exp (((t * ‖u‖ : ℝ) : ℂ) * (z : ℂ) * Complex.I) by
          ext z; congr 2; push_cast; ring,
      ← charFun_apply, charFun_stdGaussian, ← charFun_apply_real, charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one,
      Complex.ofReal_one, one_mul, norm_smul, Real.norm_eq_abs, mul_pow, Complex.ofReal_mul]
    congr 1; rw [← Complex.ofReal_pow, sq_abs]; push_cast; ring
  rw [← integral_map (by fun_prop) (continuous_pow (2 * m)).aestronglyMeasurable, hlaw,
    integral_map (by fun_prop) (continuous_pow (2 * m)).aestronglyMeasurable]
  simp_rw [mul_pow]
  rw [integral_const_mul, show ∫ z, z ^ (2 * m) ∂(gaussianReal 0 1) =
    ((2 * m - 1).doubleFactorial : ℝ) by
      simpa [sub_zero, NNReal.coe_one, one_pow, one_mul] using
        TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 m, mul_comm]

private lemma iIndepFun_centered_avg_lp_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n₁ p : ℕ} (hn₁ : 1 ≤ n₁) (hp : 1 ≤ p) {X : Fin n₁ → Ω → ℝ}
    (h_indep : iIndepFun X μ) (hmean : ∀ v : Fin n₁, ∫ ω, X v ω ∂μ = 0)
    (hLp : ∀ v : Fin n₁, MemLp (X v) (ENNReal.ofReal (max (p : ℝ) 2)) μ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ v : Fin n₁, eLpNorm (X v) (ENNReal.ofReal (max (p : ℝ) 2)) μ ≤ ENNReal.ofReal M) :
    (∫ ω, |(n₁ : ℝ)⁻¹ * ∑ v : Fin n₁, X v ω| ^ p ∂μ) ^ (1 / (p : ℝ)) ≤
      rosenthalExplicitConst * rosenthalOrderScale (max (p : ℝ) 2) * M / Real.sqrt (n₁ : ℝ) := by
  set q : ℝ := max (p : ℝ) 2; have hq2 : 2 ≤ q := le_max_right _ _
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast hn₁
  have h2_le_q : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq2
  have hsum_rpow : ∀ {r : ℝ} (_ : 2 ≤ r) {f : Fin n₁ → ℝ≥0∞} (_ : ∀ v, f v ≤ ENNReal.ofReal M),
      (∑ v : Fin n₁, f v ^ r) ^ (1 / r) ≤ ENNReal.ofReal (Real.sqrt (n₁ : ℝ) * M) := by
    intro r hr f hf; have hr_pos : 0 < r := by linarith
    have hsum_le : (∑ v : Fin n₁, f v ^ r) ≤ (n₁ : ℝ≥0∞) * ENNReal.ofReal M ^ r :=
      (Finset.sum_le_sum (g := fun _ : Fin n₁ ↦ ENNReal.ofReal M ^ r) fun v _ ↦
        ENNReal.rpow_le_rpow (hf v) hr_pos.le).trans_eq (by simp)
    refine (ENNReal.rpow_le_rpow hsum_le (by positivity)).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hr_pos.ne', ENNReal.rpow_one, ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_rpow_of_nonneg hn₁_pos.le (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hM)
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn₁)
      (one_div_le_one_div_of_le zero_lt_two hr)
  have hsum2 : eLpNorm (fun ω ↦ ∑ v : Fin n₁, X v ω) 2 μ ≤
      ENNReal.ofReal (Real.sqrt (n₁ : ℝ) * M) := by
    rw [h_indep.eLpNorm_sum_two_eq (fun v _ ↦ hmean v) fun v _ ↦ (hLp v).mono_exponent h2_le_q]
    exact hsum_rpow le_rfl fun v ↦ (eLpNorm_le_eLpNorm_of_exponent_le h2_le_q).trans (hbound v)
  have hros := (eLpNorm_sum_le_explicit_rosenthal (s := Finset.univ) hq2 h_indep
    (fun v _ ↦ hmean v) (fun v _ ↦ hLp v)).trans
    (mul_le_mul_right (max_le hsum2 (hsum_rpow hq2 hbound)) _)
  have havg_mem : MemLp (fun ω ↦ (n₁ : ℝ)⁻¹ * ∑ v : Fin n₁, X v ω) (ENNReal.ofReal (p : ℝ)) μ :=
    ((memLp_finsetSum Finset.univ fun v _ ↦ hLp v).const_mul _).mono_exponent
      (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hrc : 0 ≤ rosenthalExplicitConst * rosenthalOrderScale q :=
    mul_nonneg rosenthalExplicitConst_pos.le (rosenthalOrderScale_pos hq2).le
  have hle : eLpNorm (fun ω ↦ (n₁ : ℝ)⁻¹ * ∑ v : Fin n₁, X v ω) (ENNReal.ofReal (p : ℝ)) μ ≤
      ENNReal.ofReal (rosenthalExplicitConst * rosenthalOrderScale q * M / Real.sqrt (n₁ : ℝ)) :=
    calc eLpNorm (fun ω ↦ (n₁ : ℝ)⁻¹ * ∑ v : Fin n₁, X v ω) (ENNReal.ofReal (p : ℝ)) μ
        ≤ eLpNorm (fun ω ↦ (n₁ : ℝ)⁻¹ * ∑ v : Fin n₁, X v ω) (ENNReal.ofReal q) μ :=
          eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      _ = ‖(n₁ : ℝ)⁻¹‖ₑ * eLpNorm (fun ω ↦ ∑ v : Fin n₁, X v ω) (ENNReal.ofReal q) μ :=
          eLpNorm_const_smul (n₁ : ℝ)⁻¹ (fun ω ↦ ∑ v : Fin n₁, X v ω) _ _
      _ ≤ ENNReal.ofReal (n₁ : ℝ)⁻¹ * (ENNReal.ofReal
            (rosenthalExplicitConst * rosenthalOrderScale q) *
              ENNReal.ofReal (Real.sqrt (n₁ : ℝ) * M)) := by
          rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]; gcongr
      _ = ENNReal.ofReal
            (rosenthalExplicitConst * rosenthalOrderScale q * M / Real.sqrt (n₁ : ℝ)) := by
          rw [← ENNReal.ofReal_mul hrc, ← ENNReal.ofReal_mul (by positivity)]; congr 1
          have hsq : (n₁ : ℝ)⁻¹ * Real.sqrt (n₁ : ℝ) = (Real.sqrt (n₁ : ℝ))⁻¹ := by
            field_simp [(Real.sqrt_pos.mpr hn₁_pos).ne']; exact Real.sq_sqrt hn₁_pos.le
          rw [show (n₁ : ℝ)⁻¹ * (rosenthalExplicitConst * rosenthalOrderScale q *
              (Real.sqrt (n₁ : ℝ) * M)) = rosenthalExplicitConst * rosenthalOrderScale q * M *
                ((n₁ : ℝ)⁻¹ * Real.sqrt (n₁ : ℝ)) by ring, hsq, div_eq_mul_inv]
  rw [eLpNorm_eq_ofReal_integral_norm_pow hp havg_mem,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  simpa only [Real.norm_eq_abs] using hle

end PrivateHelpers

/-! ### 1. Gaussian Initialization Decomposition & Conditional Gaussian Law -/

section GaussianInit

variable {n₀ n₁ n : ℕ}

/-- Standard Gaussian matrix law on `Matrix (Fin n₀) (Fin n₁) ℝ`. -/
noncomputable def innerGaussianMeasure (n₀ n₁ : ℕ) : Measure (Matrix (Fin n₀) (Fin n₁) ℝ) :=
  (stdGaussian (EuclideanSpace ℝ (Fin n₀ × Fin n₁))).map (fun w ↦ Matrix.of fun u v ↦ w.ofLp (u, v))
theorem innerGaussianMeasure_def (n₀ n₁ : ℕ) :
    innerGaussianMeasure n₀ n₁ = (stdGaussian (EuclideanSpace ℝ (Fin n₀ × Fin n₁))).map
      (fun w ↦ Matrix.of fun u v ↦ w.ofLp (u, v)) := by rfl

private theorem continuous_matrixOfEuclid :
    Continuous (fun w : EuclideanSpace ℝ (Fin n₀ × Fin n₁) ↦ Matrix.of fun u v ↦ w.ofLp (u, v)) :=
  continuous_pi fun u ↦ continuous_pi fun v ↦
    (continuous_apply (u, v)).comp (PiLp.continuous_ofLp 2 _)

/-- The inner-layer Gaussian matrix measure is a probability measure. -/
instance instIsProbabilityMeasureInnerGaussianMeasure (n₀ n₁ : ℕ) :
    IsProbabilityMeasure (innerGaussianMeasure n₀ n₁) :=
  isProbMap continuous_matrixOfEuclid.measurable.aemeasurable

/-- Column vector `θ^{(0)}_{·, v} ∈ EuclideanSpace ℝ (Fin n₀)` of hidden neuron `v`. -/
def neuronCol (θ : ParamSpace n₀ n₁) (v : Fin n₁) : EuclideanSpace ℝ (Fin n₀) :=
  WithLp.toLp 2 fun u ↦ innerWeights θ u v
theorem neuronCol_def (θ : ParamSpace n₀ n₁) (v : Fin n₁) :
    neuronCol θ v = WithLp.toLp 2 fun u ↦ innerWeights θ u v := by rfl
@[simp] theorem neuronCol_ofLp_apply (θ : ParamSpace n₀ n₁) (v : Fin n₁) (u : Fin n₀) :
    (neuronCol θ v).ofLp u = innerWeights θ u v := by rfl

@[fun_prop] theorem continuous_neuronCol (v : Fin n₁) :
    Continuous (fun θ : ParamSpace n₀ n₁ ↦ neuronCol θ v) :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun u ↦
    (continuous_apply v).comp ((continuous_apply u).comp continuous_innerWeights)
@[fun_prop] theorem measurable_neuronCol (v : Fin n₁) :
    Measurable (fun θ : ParamSpace n₀ n₁ ↦ neuronCol θ v) := (continuous_neuronCol v).measurable

/-- Representation of `preactivation x θ v` via the Euclidean inner product with `neuronCol θ v`. -/
theorem preactivation_eq_inner_neuronCol (x : EuclideanSpace ℝ (Fin n₀))
    (θ : ParamSpace n₀ n₁) (v : Fin n₁) :
    preactivation x θ v = (Real.sqrt (n₀ : ℝ))⁻¹ * ⟪x, neuronCol θ v⟫ := by
  rw [preactivation_def]; congr 1
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, neuronCol_ofLp_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

@[simp] theorem preactivation_mkParams (x : EuclideanSpace ℝ (Fin n₀))
    (W : Matrix (Fin n₀) (Fin n₁) ℝ) (a : EuclideanSpace ℝ (Fin n₁)) (v : Fin n₁) :
    preactivation x (mkParams W a) v = preactivation x (mkParams W 0) v := by
  simp [preactivation_def]

private lemma map_eq_stdGaussian_of_isometry {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {f : ParamSpace n₀ n₁ → H} (hf : Measurable f)
    (hiso : ∀ t : H, ∃ tEmb : ParamSpace n₀ n₁,
      (∀ θ, ⟪f θ, t⟫ = ⟪θ, tEmb⟫) ∧ ‖tEmb‖ ^ 2 = ‖t‖ ^ 2) :
    (gaussianInitMeasure n₀ n₁).map f = stdGaussian H := by
  apply Measure.ext_of_charFun; ext t; obtain ⟨tEmb, hinner, hnorm⟩ := hiso t
  rw [gaussianInitMeasure_def, charFun_apply, integral_map hf.aemeasurable (by fun_prop),
    charFun_stdGaussian]
  simp_rw [hinner, ← charFun_apply, charFun_stdGaussian, ← Complex.ofReal_pow, hnorm]

private def innerEuclidProj (θ : ParamSpace n₀ n₁) : EuclideanSpace ℝ (Fin n₀ × Fin n₁) :=
  WithLp.toLp 2 fun uv ↦ θ.ofLp (Sum.inl uv)
private theorem continuous_innerEuclidProj : Continuous (innerEuclidProj (n₀ := n₀) (n₁ := n₁)) :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun uv ↦
    (continuous_apply (Sum.inl uv)).comp (PiLp.continuous_ofLp 2 _)

private theorem map_innerEuclidProj_gaussianInitMeasure :
    (gaussianInitMeasure n₀ n₁).map innerEuclidProj =
      stdGaussian (EuclideanSpace ℝ (Fin n₀ × Fin n₁)) :=
  map_eq_stdGaussian_of_isometry continuous_innerEuclidProj.measurable fun t ↦
    ⟨mkParams (Matrix.of fun u v ↦ t.ofLp (u, v)) 0, fun θ ↦ by
       rw [inner_paramSpace_eq, innerWeights_mkParams, outerWeights_mkParams, inner_zero_right,
         add_zero]; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
         Fintype.sum_prod_type, innerEuclidProj, Matrix.of_apply, innerWeights_apply]
       exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _, by
       rw [norm_paramSpace_sq, innerWeights_mkParams, outerWeights_mkParams, norm_zero,
         zero_pow two_ne_zero, add_zero, frobenius_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
         Fintype.sum_prod_type]; rfl⟩

/-- Under `gaussianInitMeasure n₀ n₁`, `innerWeights` has law `innerGaussianMeasure n₀ n₁`. -/
theorem map_innerWeights_gaussianInitMeasure :
    (gaussianInitMeasure n₀ n₁).map innerWeights = innerGaussianMeasure n₀ n₁ := by
  have hcomp : (innerWeights : ParamSpace n₀ n₁ → Matrix (Fin n₀) (Fin n₁) ℝ) =
      (fun w : EuclideanSpace ℝ (Fin n₀ × Fin n₁) ↦ Matrix.of fun u v ↦ w.ofLp (u, v)) ∘
        innerEuclidProj := by ext θ u v; simp [innerWeights_apply, innerEuclidProj]
  rw [innerGaussianMeasure_def, ← map_innerEuclidProj_gaussianInitMeasure,
    Measure.map_map continuous_matrixOfEuclid.measurable continuous_innerEuclidProj.measurable,
    hcomp]

/-- Independence of `innerWeights` and `outerWeights` under `gaussianInitMeasure n₀ n₁`. -/
theorem indepFun_innerWeights_outerWeights :
    IndepFun (innerWeights (n₀ := n₀) (n₁ := n₁)) outerWeights (gaussianInitMeasure n₀ n₁) := by
  have hind : IndepFun (innerEuclidProj (n₀ := n₀) (n₁ := n₁)) outerWeights
      (gaussianInitMeasure n₀ n₁) := by
    rw [indepFun_iff_charFun_prod continuous_innerEuclidProj.measurable.aemeasurable
      measurable_outerWeights.aemeasurable]; intro t
    have hm_pair : Measurable (fun ω : ParamSpace n₀ n₁ ↦
        WithLp.toLp 2 (innerEuclidProj ω, outerWeights ω)) :=
      (WithLp.measurable_toLp 2 _).comp
        (continuous_innerEuclidProj.measurable.prodMk measurable_outerWeights)
    rw [map_innerEuclidProj_gaussianInitMeasure, map_outerWeights_gaussianInitMeasure n₀ n₁,
      charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_add, gaussianInitMeasure_def,
      charFun_apply, integral_map hm_pair.aemeasurable (by fun_prop)]
    let tEmb := mkParams (Matrix.of fun u v ↦ t.ofLp.1.ofLp (u, v)) t.ofLp.2
    have hinner : ∀ θ, ⟪WithLp.toLp 2 (innerEuclidProj θ, outerWeights θ), t⟫ = ⟪θ, tEmb⟫ := by
      intro θ; rw [WithLp.prod_inner_apply, inner_paramSpace_eq, innerWeights_mkParams,
        outerWeights_mkParams]; congr 1
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type,
        innerEuclidProj, Matrix.of_apply, innerWeights_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hnorm : ‖tEmb‖ ^ 2 = ‖t.ofLp.1‖ ^ 2 + ‖t.ofLp.2‖ ^ 2 := by
      rw [norm_paramSpace_sq, innerWeights_mkParams, outerWeights_mkParams, frobenius_norm_sq_eq]
      simp only [Matrix.of_apply, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    simp_rw [hinner, ← charFun_apply, charFun_stdGaussian, ← Complex.ofReal_pow, hnorm]
    congr 1; push_cast; ring
  have hcomp : (innerWeights : ParamSpace n₀ n₁ → Matrix (Fin n₀) (Fin n₁) ℝ) =
      (fun w : EuclideanSpace ℝ (Fin n₀ × Fin n₁) ↦ Matrix.of fun u v ↦ w.ofLp (u, v)) ∘
        innerEuclidProj := by ext θ u v; simp [innerWeights_apply, innerEuclidProj]
  rw [hcomp]; exact hind.comp continuous_matrixOfEuclid.measurable measurable_id

/-- Joint product law of `(innerWeights, outerWeights)` under `gaussianInitMeasure n₀ n₁`. -/
theorem map_innerWeights_prod_outerWeights_gaussianInitMeasure :
    (gaussianInitMeasure n₀ n₁).map (fun θ ↦ (innerWeights θ, outerWeights θ)) =
      (innerGaussianMeasure n₀ n₁).prod (stdGaussian (EuclideanSpace ℝ (Fin n₁))) := by
  rw [(indepFun_iff_map_prod_eq_prod_map_map measurable_innerWeights.aemeasurable
      measurable_outerWeights.aemeasurable).mp indepFun_innerWeights_outerWeights,
    map_innerWeights_gaussianInitMeasure, map_outerWeights_gaussianInitMeasure n₀ n₁]

/-- Each hidden neuron's inner-weight column `neuronCol · v` has law `stdGaussian`. -/
theorem map_neuronCol_gaussianInitMeasure (v : Fin n₁) :
    (gaussianInitMeasure n₀ n₁).map (fun θ ↦ neuronCol θ v) =
      stdGaussian (EuclideanSpace ℝ (Fin n₀)) :=
  map_eq_stdGaussian_of_isometry (measurable_neuronCol v) fun t ↦
    ⟨mkParams (Matrix.of fun u w ↦ if w = v then t.ofLp u else 0) 0, fun θ ↦ by
       rw [inner_paramSpace_eq, innerWeights_mkParams, outerWeights_mkParams, inner_zero_right,
         add_zero]; simp only [Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
         Finset.mem_univ, ↓reduceIte, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
         neuronCol_ofLp_apply]
       exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _, by
       rw [norm_paramSpace_sq, innerWeights_mkParams, outerWeights_mkParams, norm_zero,
         zero_pow two_ne_zero, add_zero, frobenius_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
       exact Finset.sum_congr rfl fun _ _ ↦ by simp [ite_pow]⟩

/-- Each outer weight coordinate `(outerWeights θ).ofLp v` has law `gaussianReal 0 1`. -/
theorem map_outerWeights_apply_gaussianInitMeasure (v : Fin n₁) :
    (gaussianInitMeasure n₀ n₁).map (fun θ ↦ (outerWeights θ).ofLp v) = gaussianReal 0 1 :=
  (hasLaw_outerWeights_apply_gaussianInitMeasure n₀ v).map_eq

/-- Mutual independence of the hidden-neuron weight pairs `(neuronCol θ v, (outerWeights θ).ofLp v)`
across `v : Fin n₁` under `gaussianInitMeasure n₀ n₁`. -/
theorem iIndepFun_neuronPair :
    iIndepFun (fun (v : Fin n₁) (θ : ParamSpace n₀ n₁) ↦
      WithLp.toLp 2 (neuronCol θ v, (outerWeights θ).ofLp v)) (gaussianInitMeasure n₀ n₁) := by
  have hmv : ∀ v : Fin n₁, Measurable (fun θ : ParamSpace n₀ n₁ ↦
      WithLp.toLp 2 (neuronCol θ v, (outerWeights θ).ofLp v)) := fun v ↦
    (WithLp.measurable_toLp 2 _).comp ((measurable_neuronCol v).prodMk
      (((continuous_apply v).comp (PiLp.continuous_ofLp 2 _)).measurable.comp
        measurable_outerWeights))
  have hlaw : ∀ v : Fin n₁, (gaussianInitMeasure n₀ n₁).map (fun θ ↦
      WithLp.toLp 2 (neuronCol θ v, (outerWeights θ).ofLp v)) =
      stdGaussian (WithLp 2 (EuclideanSpace ℝ (Fin n₀) × ℝ)) := fun v ↦
    map_eq_stdGaussian_of_isometry (hmv v) fun t ↦
      ⟨mkParams (Matrix.of fun u w ↦ if w = v then t.ofLp.1.ofLp u else 0)
        (EuclideanSpace.single v t.ofLp.2), fun θ ↦ by
         rw [WithLp.prod_inner_apply, inner_paramSpace_eq, innerWeights_mkParams,
           outerWeights_mkParams]; congr 1
         · simp only [Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
             ↓reduceIte, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, neuronCol_ofLp_apply]
           exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
         · simp [PiLp.inner_apply, mul_comm], by
         rw [norm_paramSpace_sq, innerWeights_mkParams, outerWeights_mkParams, frobenius_norm_sq_eq,
           WithLp.prod_norm_sq_eq_of_L2]; congr 1
         · rw [EuclideanSpace.real_norm_sq_eq]
           exact Finset.sum_congr rfl fun _ _ ↦ by simp [ite_pow]
         · simp⟩
  rw [iIndepFun_iff_charFun_pi fun v ↦ (hmv v).aemeasurable]; intro t
  simp_rw [hlaw, charFun_stdGaussian, ← Complex.exp_sum]
  have hm_pi : Measurable (fun ω : ParamSpace n₀ n₁ ↦
      WithLp.toLp 2 fun x : Fin n₁ ↦ WithLp.toLp 2 (neuronCol ω x, (outerWeights ω).ofLp x)) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr hmv)
  rw [gaussianInitMeasure_def, charFun_apply, integral_map hm_pi.aemeasurable (by fun_prop)]
  let tEmb : ParamSpace n₀ n₁ :=
    mkParams (Matrix.of fun u v ↦ (t v).ofLp.1.ofLp u) (WithLp.toLp 2 fun v ↦ (t v).ofLp.2)
  have hinner : ∀ θ, ⟪WithLp.toLp 2 fun v ↦ WithLp.toLp 2 (neuronCol θ v,
      (outerWeights θ).ofLp v), t⟫ = ⟪θ, tEmb⟫ := fun θ ↦ by
    rw [inner_paramSpace_eq, innerWeights_mkParams, outerWeights_mkParams]
    simp only [PiLp.inner_apply, WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial,
      neuronCol_ofLp_apply, Matrix.of_apply, Finset.sum_add_distrib]; congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hnorm : ‖tEmb‖ ^ 2 = ∑ v : Fin n₁, ‖t v‖ ^ 2 := by
    rw [norm_paramSpace_sq, innerWeights_mkParams, outerWeights_mkParams, frobenius_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Finset.sum_comm]
    simp_rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq, Finset.sum_add_distrib,
      Matrix.of_apply, Real.norm_eq_abs, sq_abs]; rfl
  simp_rw [hinner, ← charFun_apply, charFun_stdGaussian, ← Complex.ofReal_pow, hnorm]
  congr 1; rw [Complex.ofReal_sum, ← Finset.sum_neg_distrib, Finset.sum_div]

/-- Mutual independence of the hidden-neuron inner-weight columns `neuronCol · v` across `v`. -/
theorem iIndepFun_neuronCol :
    iIndepFun (fun (v : Fin n₁) (θ : ParamSpace n₀ n₁) ↦ neuronCol θ v)
      (gaussianInitMeasure n₀ n₁) :=
  iIndepFun_neuronPair.comp (fun _ p ↦ p.ofLp.1) fun _ ↦
    measurable_fst.comp (WithLp.measurable_ofLp 2 _)

/-- Mutual independence of the outer weight coordinates `(outerWeights θ).ofLp v` across `v`. -/
theorem iIndepFun_outerWeights_apply :
    iIndepFun (fun (v : Fin n₁) (θ : ParamSpace n₀ n₁) ↦ (outerWeights θ).ofLp v)
      (gaussianInitMeasure n₀ n₁) :=
  iIndepFun_neuronPair.comp (fun _ p ↦ p.ofLp.2) fun _ ↦
    measurable_snd.comp (WithLp.measurable_ofLp 2 _)

/-- Empirical NNGP Gram matrix `n₁⁻¹ ∑_v Φ(h_v(x_i; θ)) Φ(h_v(x_j; θ))` across a dataset `𝒳`. -/
noncomputable def empiricalNNGPMatrix (Φ : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (θ : ParamSpace n₀ n₁) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    (n₁ : ℝ)⁻¹ * ∑ v : Fin n₁, Φ (preactivation (𝒳 i) θ v) * Φ (preactivation (𝒳 j) θ v)
theorem empiricalNNGPMatrix_def (Φ : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (θ : ParamSpace n₀ n₁) : empiricalNNGPMatrix Φ 𝒳 θ = Matrix.of fun i j ↦
      (n₁ : ℝ)⁻¹ * ∑ v : Fin n₁, Φ (preactivation (𝒳 i) θ v) * Φ (preactivation (𝒳 j) θ v) := by
  rfl
@[simp] theorem empiricalNNGPMatrix_apply (Φ : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (θ : ParamSpace n₀ n₁) (i j : Fin n) : empiricalNNGPMatrix Φ 𝒳 θ i j =
      (n₁ : ℝ)⁻¹ * ∑ v : Fin n₁, Φ (preactivation (𝒳 i) θ v) * Φ (preactivation (𝒳 j) θ v) := by
  rfl
@[simp] theorem empiricalNNGPMatrix_mkParams (Φ : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (W : Matrix (Fin n₀) (Fin n₁) ℝ) (a : EuclideanSpace ℝ (Fin n₁)) :
    empiricalNNGPMatrix Φ 𝒳 (mkParams W a) = empiricalNNGPMatrix Φ 𝒳 (mkParams W 0) := by
  ext i j; simp
theorem empiricalNNGPMatrix_eq_mkParams_zero (Φ : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (θ : ParamSpace n₀ n₁) :
    empiricalNNGPMatrix Φ 𝒳 θ = empiricalNNGPMatrix Φ 𝒳 (mkParams (innerWeights θ) 0) := by
  conv_lhs => rw [← mkParams_innerWeights_outerWeights θ]
  exact empiricalNNGPMatrix_mkParams Φ 𝒳 _ _

theorem isSymm_empiricalNNGPMatrix (Φ : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (θ : ParamSpace n₀ n₁) : (empiricalNNGPMatrix Φ 𝒳 θ).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, empiricalNNGPMatrix_apply]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
theorem isHermitian_empiricalNNGPMatrix (Φ : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (θ : ParamSpace n₀ n₁) : (empiricalNNGPMatrix Φ 𝒳 θ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_empiricalNNGPMatrix Φ 𝒳 θ)

theorem dotProduct_empiricalNNGPMatrix_mulVec (Φ : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (θ : ParamSpace n₀ n₁) (c : Fin n → ℝ) : c ⬝ᵥ (empiricalNNGPMatrix Φ 𝒳 θ *ᵥ c) =
      (n₁ : ℝ)⁻¹ * ∑ v : Fin n₁, (∑ i : Fin n, c i * Φ (preactivation (𝒳 i) θ v)) ^ 2 := by
  simp only [dotProduct, mulVec, empiricalNNGPMatrix_apply]
  have hsq : ∀ v : Fin n₁, (∑ i : Fin n, c i * Φ (preactivation (𝒳 i) θ v)) ^ 2 = ∑ i : Fin n,
      ∑ j : Fin n, c i * c j * (Φ (preactivation (𝒳 i) θ v) * Φ (preactivation (𝒳 j) θ v)) := by
    intro v; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hsq, Finset.mul_sum]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem posSemidef_empiricalNNGPMatrix (Φ : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (θ : ParamSpace n₀ n₁) : (empiricalNNGPMatrix Φ 𝒳 θ).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_empiricalNNGPMatrix Φ 𝒳 θ) fun c ↦ by
    rw [star_trivial, dotProduct_empiricalNNGPMatrix_mulVec]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem measurable_empiricalNNGPMatrix {Φ : ℝ → ℝ} (hΦ : Measurable Φ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) :
    Measurable (empiricalNNGPMatrix Φ 𝒳 : ParamSpace n₀ n₁ → Matrix (Fin n) (Fin n) ℝ) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  simp only [empiricalNNGPMatrix_apply]
  exact measurable_const.mul (Finset.measurable_sum _ fun v _ ↦
    (hΦ.comp (measurable_preactivation (𝒳 i) v)).mul (hΦ.comp (measurable_preactivation (𝒳 j) v)))

/-- Conditional Gaussian law of `shallowNetVec Φ 𝒳` given fixed inner weights `W`. -/
theorem map_shallowNetVec_mkParams_stdGaussian (Φ : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (W : Matrix (Fin n₀) (Fin n₁) ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin n₁))).map (fun a ↦ shallowNetVec Φ 𝒳 (mkParams W a)) =
      multivariateGaussian 0 (empiricalNNGPMatrix Φ 𝒳 (mkParams W 0)) := by
  have hcont : Continuous (fun a : EuclideanSpace ℝ (Fin n₁) ↦
      shallowNetVec Φ 𝒳 (mkParams W a)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    simp only [shallowNetVec_ofLp_apply, shallowNet_def, preactivation_mkParams,
      outerWeights_mkParams]; fun_prop
  apply Measure.ext_of_charFun; ext t
  rw [charFun_apply, integral_map hcont.measurable.aemeasurable (by fun_prop),
    charFun_multivariateGaussian (posSemidef_empiricalNNGPMatrix Φ 𝒳 (mkParams W 0)) t]
  let u : EuclideanSpace ℝ (Fin n₁) := WithLp.toLp 2 fun v ↦
    (Real.sqrt (n₁ : ℝ))⁻¹ * ∑ i : Fin n, t.ofLp i * Φ (preactivation (𝒳 i) (mkParams W 0) v)
  have hinner : ∀ a, ⟪shallowNetVec Φ 𝒳 (mkParams W a), t⟫ = ⟪a, u⟫ := fun a ↦ by
    simp only [u, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, shallowNetVec_ofLp_apply,
      shallowNet_def, preactivation_mkParams, outerWeights_mkParams, Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hnorm : ‖u‖ ^ 2 = t.ofLp ⬝ᵥ (empiricalNNGPMatrix Φ 𝒳 (mkParams W 0) *ᵥ t.ofLp) := by
    rw [EuclideanSpace.real_norm_sq_eq, dotProduct_empiricalNNGPMatrix_mulVec]
    simp only [u, mul_pow, ← Finset.mul_sum]
    congr 1; rw [sq, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n₁)]
  simp_rw [hinner, ← charFun_apply, charFun_stdGaussian, inner_zero_right, Complex.ofReal_zero,
    zero_mul, zero_sub, ← Complex.ofReal_pow, hnorm, neg_div]

private lemma lipschitz_abs_le_one_add {φ : ℝ → ℝ} (hφ : ∃ K : ℝ≥0, LipschitzWith K φ) :
    0 ≤ funcLipConst φ ∧ ∀ z : ℝ, |φ z| ≤ (funcLipConst φ + |φ 0|) * (1 + |z|) := by
  have hnn : 0 ≤ funcLipConst φ := by
    rcases hφ with ⟨K, hK⟩; rw [funcLipConst_def]
    exact le_csInf ⟨(K : ℝ), K.coe_nonneg, K, rfl, hK⟩ fun _ hL ↦ hL.1
  refine ⟨hnn, fun z ↦ ?_⟩
  have h0 : |φ z - φ 0| ≤ funcLipConst φ * |z| := by
    by_cases hz : z = 0
    · subst hz; simp
    · have hpos : 0 < |z| := abs_pos.mpr hz
      rcases hφ with ⟨K₀, hK₀⟩; rw [← div_le_iff₀ hpos, funcLipConst_def]
      refine le_csInf ⟨(K₀ : ℝ), K₀.coe_nonneg, K₀, rfl, hK₀⟩ fun L ⟨_, K, hKL, hK⟩ ↦ ?_
      subst hKL; rw [div_le_iff₀ hpos]; simpa [Real.dist_eq] using hK.dist_le_mul z 0
  nlinarith [abs_sub_abs_le_abs_sub (φ z) (φ 0), abs_nonneg z, abs_nonneg (φ 0)]

private lemma memLp_comp_preact_stdGaussian {φ : ℝ → ℝ} (hφ : ∃ K : ℝ≥0, LipschitzWith K φ)
    (x : EuclideanSpace ℝ (Fin n₀)) {q : ℝ≥0∞} (hq : q ≠ ∞) :
    MemLp (fun g : EuclideanSpace ℝ (Fin n₀) ↦ φ ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪x, g⟫)) q
      (stdGaussian (EuclideanSpace ℝ (Fin n₀))) := by
  rcases hφ with ⟨K, hK⟩; obtain ⟨hnn, hlin⟩ := lipschitz_abs_le_one_add ⟨K, hK⟩
  let μ := stdGaussian (EuclideanSpace ℝ (Fin n₀)); let R : ℝ := (Real.sqrt (n₀ : ℝ))⁻¹ * ‖x‖
  have hdom : MemLp (fun g : EuclideanSpace ℝ (Fin n₀) ↦ (funcLipConst φ + |φ 0|) * (1 + R * ‖g‖))
      q μ := ((memLp_const (1 : ℝ)).add ((IsGaussian.memLp_id μ q hq).norm.const_mul R)).const_mul _
  refine MemLp.mono' hdom
    (hK.continuous.comp (continuous_const.mul
      (continuous_const.inner continuous_id))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g ↦ ?_)
  rw [Real.norm_eq_abs]
  refine (hlin _).trans (mul_le_mul_of_nonneg_left ?_ (by linarith [abs_nonneg (φ 0)]))
  rw [abs_mul, abs_of_nonneg (by positivity)]
  have hcs := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x g)
    (show 0 ≤ (Real.sqrt (n₀ : ℝ))⁻¹ by positivity)
  dsimp [R]; linarith

private lemma dotProduct_nngpKernelMatrix_mulVec {Φ : ℝ → ℝ}
    (hΦ : ∃ K : ℝ≥0, LipschitzWith K Φ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (c : Fin n → ℝ) :
    c ⬝ᵥ (nngpKernelMatrix Φ 𝒳 *ᵥ c) =
      ∫ ξ, (∑ i : Fin n, c i * Φ ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪𝒳 i, ξ⟫)) ^ 2
        ∂(stdGaussian (EuclideanSpace ℝ (Fin n₀))) := by
  rcases hΦ with ⟨K, hK⟩; let μ := stdGaussian (EuclideanSpace ℝ (Fin n₀))
  have hint : ∀ i j : Fin n, Integrable (fun ξ : EuclideanSpace ℝ (Fin n₀) ↦ c i * c j *
      (Φ ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪𝒳 i, ξ⟫) * Φ ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪𝒳 j, ξ⟫))) μ :=
    fun i j ↦ ((memLp_comp_preact_stdGaussian ⟨K, hK⟩ (𝒳 i) (q := 2) (by norm_num)).integrable_mul
      (memLp_comp_preact_stdGaussian ⟨K, hK⟩ (𝒳 j) (q := 2) (by norm_num))).const_mul _
  calc c ⬝ᵥ (nngpKernelMatrix Φ 𝒳 *ᵥ c)
      = ∑ i : Fin n, ∑ j : Fin n, ∫ ξ, c i * c j *
          (Φ ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪𝒳 i, ξ⟫) * Φ ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪𝒳 j, ξ⟫)) ∂μ := by
        simp only [dotProduct, mulVec, nngpKernelMatrix_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [nngpKernel_eq_integral_stdGaussian hK.continuous.measurable,
          show c i * ((∫ ξ, Φ ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪𝒳 i, ξ⟫) *
              Φ ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪𝒳 j, ξ⟫) ∂μ) * c j) =
            (c i * c j) * ∫ ξ, Φ ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪𝒳 i, ξ⟫) *
              Φ ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪𝒳 j, ξ⟫) ∂μ by ring, ← integral_const_mul]
    _ = ∫ ξ, ∑ i : Fin n, ∑ j : Fin n, c i * c j *
          (Φ ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪𝒳 i, ξ⟫) * Φ ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪𝒳 j, ξ⟫)) ∂μ :=
        (Finset.sum_congr rfl fun i _ ↦
          (integral_finsetSum Finset.univ fun j _ ↦ hint i j).symm).trans
          (integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j).symm
    _ = ∫ ξ, (∑ i : Fin n, c i * Φ ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪𝒳 i, ξ⟫)) ^ 2 ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
          dsimp only; rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma posSemidef_nngpKernelMatrix_of_lipschitz {Φ : ℝ → ℝ}
    (hΦ : ∃ K : ℝ≥0, LipschitzWith K Φ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) :
    (nngpKernelMatrix Φ 𝒳).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_nngpKernelMatrix Φ 𝒳) fun c ↦ by
    rw [star_trivial, dotProduct_nngpKernelMatrix_mulVec hΦ 𝒳 c]
    exact integral_nonneg fun _ ↦ sq_nonneg _

private lemma inner_toEuclideanLin_eq_dotProduct {A : Matrix (Fin n) (Fin n) ℝ}
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, Matrix.toEuclideanLin A v⟫ = u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma psd_toEuclideanLin_eq_zero_of_inner_eq_zero {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) {u : EuclideanSpace ℝ (Fin n)} (hu : ⟪u, Matrix.toEuclideanLin A u⟫ = 0) :
    Matrix.toEuclideanLin A u = 0 := by
  have hsq : ‖Matrix.toEuclideanLin (psdSqrt A) u‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    have hadj := Matrix.inner_toEuclideanLin_toEuclideanLin (psdSqrt A) 1 u
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_psdSqrt hA).eq, Matrix.mul_one,
      psdSqrt_mul_self hA, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply] at hadj
    rw [hadj, hu]
  rw [← psdSqrt_mul_self hA]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)]

/-- Almost surely under `gaussianInitMeasure n₀ n₁`, the kernel of `nngpKernelMatrix Φ 𝒳` is
contained in the kernel of `empiricalNNGPMatrix Φ 𝒳 θ` for any Lipschitz activation `Φ`. -/
theorem ae_ker_nngpKernelMatrix_le_empiricalNNGPMatrix {Φ : ℝ → ℝ}
    (hΦ : ∃ K : ℝ≥0, LipschitzWith K Φ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) :
    ∀ᵐ θ ∂(gaussianInitMeasure n₀ n₁), ∀ w : EuclideanSpace ℝ (Fin n),
      Matrix.toEuclideanLin (nngpKernelMatrix Φ 𝒳) w = 0 →
        Matrix.toEuclideanLin (empiricalNNGPMatrix Φ 𝒳 θ) w = 0 := by
  rcases hΦ with ⟨K, hK⟩; let P := gaussianInitMeasure n₀ n₁; let B := nngpKernelMatrix Φ 𝒳
  let hH := (posSemidef_nngpKernelMatrix_of_lipschitz ⟨K, hK⟩ 𝒳).isHermitian
  have hV_vec : ∀ u : EuclideanSpace ℝ (Fin n), Matrix.toEuclideanLin B u = 0 →
      ∀ᵐ θ ∂P, Matrix.toEuclideanLin (empiricalNNGPMatrix Φ 𝒳 θ) u = 0 := fun u hu ↦ by
    rcases Nat.eq_zero_or_pos n₁ with rfl | hn₁
    · exact Filter.Eventually.of_forall fun θ ↦ by
        rw [show empiricalNNGPMatrix Φ 𝒳 θ = 0 by ext i j; simp]; simp
    · let ψ : EuclideanSpace ℝ (Fin n₀) → ℝ :=
        fun ξ ↦ (∑ i : Fin n, u.ofLp i * Φ ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪𝒳 i, ξ⟫)) ^ 2
      have hψ_int : Integrable ψ (stdGaussian (EuclideanSpace ℝ (Fin n₀))) := by
        simpa [ψ, Real.norm_eq_abs, sq_abs] using (memLp_finsetSum Finset.univ fun i _ ↦
          (memLp_comp_preact_stdGaussian ⟨K, hK⟩ (𝒳 i) (by norm_num)).const_mul
            (u.ofLp i)).integrable_sq
      have hψ0 : ∫ ξ, ψ ξ ∂(stdGaussian (EuclideanSpace ℝ (Fin n₀))) = 0 := by
        rw [← dotProduct_nngpKernelMatrix_mulVec ⟨K, hK⟩ 𝒳 u.ofLp,
          ← inner_toEuclideanLin_eq_dotProduct, show nngpKernelMatrix Φ 𝒳 = B from rfl, hu,
          inner_zero_right]
      have hterm : ∀ v : Fin n₁, Integrable (fun θ : ParamSpace n₀ n₁ ↦
            (∑ i : Fin n, u.ofLp i * Φ (preactivation (𝒳 i) θ v)) ^ 2) P ∧
          ∫ θ, (∑ i : Fin n, u.ofLp i * Φ (preactivation (𝒳 i) θ v)) ^ 2 ∂P = 0 := fun v ↦ by
        have hm : Integrable ψ (P.map fun θ ↦ neuronCol θ v) := by
          rwa [map_neuronCol_gaussianInitMeasure]
        have hfun : (fun θ : ParamSpace n₀ n₁ ↦
            (∑ i : Fin n, u.ofLp i * Φ (preactivation (𝒳 i) θ v)) ^ 2) =
            ψ ∘ fun θ ↦ neuronCol θ v := by
          ext θ; dsimp [ψ]; simp_rw [preactivation_eq_inner_neuronCol]
        have hmap := integral_map (μ := P) (measurable_neuronCol v).aemeasurable
          hm.aestronglyMeasurable
        rw [map_neuronCol_gaussianInitMeasure] at hmap
        exact ⟨hfun ▸ (integrable_map_measure hm.aestronglyMeasurable
            (measurable_neuronCol v).aemeasurable).mp hm,
          (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
            dsimp [ψ]; simp_rw [preactivation_eq_inner_neuronCol])).trans (hmap.symm.trans hψ0)⟩
      have hg_eq : ∀ θ, ⟪u, Matrix.toEuclideanLin (empiricalNNGPMatrix Φ 𝒳 θ) u⟫ =
          (n₁ : ℝ)⁻¹ * ∑ v : Fin n₁, (∑ i : Fin n, u.ofLp i * Φ (preactivation (𝒳 i) θ v)) ^ 2 :=
        fun θ ↦ by rw [inner_toEuclideanLin_eq_dotProduct, dotProduct_empiricalNNGPMatrix_mulVec]
      have hg_int : Integrable (fun θ ↦ ⟪u, Matrix.toEuclideanLin (empiricalNNGPMatrix Φ 𝒳 θ) u⟫)
          P := by rw [funext hg_eq]; exact (integrable_finsetSum Finset.univ fun v _ ↦
            (hterm v).1).const_mul _
      have hg_zero : ∫ θ, ⟪u, Matrix.toEuclideanLin (empiricalNNGPMatrix Φ 𝒳 θ) u⟫ ∂P = 0 := by
        rw [funext hg_eq, integral_const_mul, integral_finsetSum Finset.univ fun v _ ↦ (hterm v).1]
        simp [fun v ↦ (hterm v).2]
      exact ((integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun θ ↦ by
        rw [hg_eq]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        hg_int).mp hg_zero).mono fun θ hθ ↦
          psd_toEuclideanLin_eq_zero_of_inner_eq_zero (posSemidef_empiricalNNGPMatrix Φ 𝒳 θ) hθ
  have heig : ∀ j : Fin n, Matrix.toEuclideanLin B (hH.eigenvectorBasis j) =
      hH.eigenvalues j • hH.eigenvectorBasis j := fun j ↦ by
    ext k; simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
      congrFun (hH.mulVec_eigenvectorBasis j) k
  have hall : ∀ᵐ θ ∂P, ∀ j : Fin n, hH.eigenvalues j = 0 →
      Matrix.toEuclideanLin (empiricalNNGPMatrix Φ 𝒳 θ) (hH.eigenvectorBasis j) = 0 :=
    eventually_all.mpr fun j ↦ if hj : hH.eigenvalues j = 0 then
      (hV_vec (hH.eigenvectorBasis j) (by rw [heig j, hj, zero_smul])).mono fun _ h _ ↦ h
    else Filter.Eventually.of_forall fun _ h ↦ absurd h hj
  refine hall.mono fun θ hθ w hw ↦ ?_
  rw [(hH.eigenvectorBasis.sum_repr' w).symm, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [map_smul]
  by_cases hj : hH.eigenvalues j = 0
  · rw [hθ j hj, smul_zero]
  · have hsymm : ⟪Matrix.toEuclideanLin B (hH.eigenvectorBasis j), w⟫ =
        ⟪hH.eigenvectorBasis j, Matrix.toEuclideanLin B w⟫ := by
      rw [real_inner_comm, inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hH.isSymm.eq, dotProduct_comm]
    rw [heig j, inner_smul_left, conj_trivial, hw, inner_zero_right] at hsymm
    rw [(mul_eq_zero.mp hsymm).resolve_left hj, zero_smul]

end GaussianInit

/-! ### 2. Quantitative Wasserstein CLT at Initialization & Residual Moments -/

section WassersteinCLTAndMoments

variable {n₀ n₁ n : ℕ}

private noncomputable def preactCovScale (x x' : EuclideanSpace ℝ (Fin n₀)) (p : ℕ) : ℝ :=
  let μ₀ := stdGaussian (EuclideanSpace ℝ (Fin n₀))
  let q : ℝ := max (p : ℝ) 2
  let R : ℝ := max ((Real.sqrt (n₀ : ℝ))⁻¹ * ‖x‖) ((Real.sqrt (n₀ : ℝ))⁻¹ * ‖x'‖)
  let g₀ : EuclideanSpace ℝ (Fin n₀) → ℝ := fun ξ ↦ (1 + R * ‖ξ‖) ^ 2
  let G : EuclideanSpace ℝ (Fin n₀) → ℝ := fun ξ ↦ g₀ ξ + ∫ ζ, g₀ ζ ∂μ₀
  rosenthalExplicitConst * rosenthalOrderScale q * ((eLpNorm G (ENNReal.ofReal q) μ₀).toReal + 1)

private lemma preactCovScale_pos (x x' : EuclideanSpace ℝ (Fin n₀)) {p : ℕ} (_hp : 1 ≤ p) :
    0 < preactCovScale x x' p := by
  dsimp [preactCovScale]
  exact mul_pos (mul_pos rosenthalExplicitConst_pos (rosenthalOrderScale_pos (le_max_right _ _)))
    (by positivity)

private lemma empCov_centered_lp_bound (x x' : EuclideanSpace ℝ (Fin n₀)) {p : ℕ} (hp : 1 ≤ p)
    {φ : ℝ → ℝ} (hφ : ∃ K : ℝ≥0, LipschitzWith K φ) {n₁ : ℕ} (hn₁ : 1 ≤ n₁) :
    MemLp (fun θ : ParamSpace n₀ n₁ ↦
        (n₁ : ℝ)⁻¹ * ∑ v : Fin n₁, φ (preactivation x θ v) * φ (preactivation x' θ v) -
          nngpKernel φ x x') (ENNReal.ofReal (p : ℝ)) (gaussianInitMeasure n₀ n₁) ∧
    (∫ θ, |(n₁ : ℝ)⁻¹ * ∑ v : Fin n₁, φ (preactivation x θ v) * φ (preactivation x' θ v) -
        nngpKernel φ x x'| ^ p ∂(gaussianInitMeasure n₀ n₁)) ^ (1 / (p : ℝ)) ≤
      preactCovScale x x' p * (funcLipConst φ + |φ 0|) ^ 2 / Real.sqrt (n₁ : ℝ) := by
  rcases hφ with ⟨K, hK⟩
  let μ₀ := stdGaussian (EuclideanSpace ℝ (Fin n₀)); let P := gaussianInitMeasure n₀ n₁
  set q : ℝ := max (p : ℝ) 2
  set R : ℝ := max ((Real.sqrt (n₀ : ℝ))⁻¹ * ‖x‖) ((Real.sqrt (n₀ : ℝ))⁻¹ * ‖x'‖)
  let g₀ : EuclideanSpace ℝ (Fin n₀) → ℝ := fun ξ ↦ (1 + R * ‖ξ‖) ^ 2
  let G : EuclideanSpace ℝ (Fin n₀) → ℝ := fun ξ ↦ g₀ ξ + ∫ ζ, g₀ ζ ∂μ₀
  obtain ⟨hfl_nn, hlin⟩ := lipschitz_abs_le_one_add ⟨K, hK⟩
  set L : ℝ := funcLipConst φ + |φ 0|
  have hL : 0 ≤ L := by linarith [abs_nonneg (φ 0)]
  have hg₀_lp : ∀ r : ℝ, MemLp g₀ (ENNReal.ofReal r) μ₀ := fun r ↦ by
    simpa [g₀, Real.norm_eq_abs, sq_abs] using memLp_sq_of_memLp_two_mul ((memLp_const (1 : ℝ)).add
      ((IsGaussian.memLp_id μ₀ (ENNReal.ofReal (2 * r)) ENNReal.ofReal_ne_top).norm.const_mul R))
  have hg₀_int : Integrable g₀ μ₀ := memLp_one_iff_integrable.mp (by simpa using hg₀_lp 1)
  have hG_lp : MemLp G (ENNReal.ofReal q) μ₀ := (hg₀_lp q).add (memLp_const _)
  have hpt : ∀ z : EuclideanSpace ℝ (Fin n₀), (Real.sqrt (n₀ : ℝ))⁻¹ * ‖z‖ ≤ R →
      ∀ ξ, |φ ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪z, ξ⟫)| ≤ L * (1 + R * ‖ξ‖) := fun z hz ξ ↦ by
    refine (hlin _).trans (mul_le_mul_of_nonneg_left ?_ hL)
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hcs := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm z ξ)
      (show 0 ≤ (Real.sqrt (n₀ : ℝ))⁻¹ by positivity)
    linarith [mul_le_mul_of_nonneg_right hz (norm_nonneg ξ)]
  have hprod_le : ∀ ξ, |φ ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪x, ξ⟫) *
      φ ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪x', ξ⟫)| ≤ L ^ 2 * g₀ ξ := fun ξ ↦ by
    rw [abs_mul]
    exact (mul_le_mul (hpt x (le_max_left _ _) ξ) (hpt x' (le_max_right _ _) ξ)
      (abs_nonneg _) (mul_nonneg hL (by positivity))).trans_eq (by dsimp [g₀]; ring)
  have hint_prod : Integrable (fun ξ : EuclideanSpace ℝ (Fin n₀) ↦
      φ ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪x, ξ⟫) * φ ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪x', ξ⟫)) μ₀ :=
    (memLp_comp_preact_stdGaussian ⟨K, hK⟩ x (q := 2) (by norm_num)).integrable_mul
      (memLp_comp_preact_stdGaussian ⟨K, hK⟩ x' (q := 2) (by norm_num))
  have hker_le : |nngpKernel φ x x'| ≤ L ^ 2 * ∫ ζ, g₀ ζ ∂μ₀ := by
    rw [nngpKernel_eq_integral_stdGaussian hK.continuous.measurable, ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans ((integral_mono hint_prod.norm
      (hg₀_int.const_mul _) fun ξ ↦ by rw [Real.norm_eq_abs]; exact hprod_le ξ).trans_eq
        (integral_const_mul _ _))
  let ψ : EuclideanSpace ℝ (Fin n₀) → ℝ := fun ξ ↦
    φ ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪x, ξ⟫) * φ ((Real.sqrt (n₀ : ℝ))⁻¹ * ⟪x', ξ⟫) - nngpKernel φ x x'
  have hψ_cont : Continuous ψ :=
    ((hK.continuous.comp (continuous_const.mul (continuous_const.inner continuous_id))).mul
      (hK.continuous.comp (continuous_const.mul (continuous_const.inner continuous_id)))).sub
      continuous_const
  have hψ_le : ∀ ξ, |ψ ξ| ≤ L ^ 2 * G ξ := fun ξ ↦ by
    dsimp [ψ, G]; rw [mul_add]; exact (abs_sub _ _).trans (add_le_add (hprod_le ξ) hker_le)
  set M₀ : ℝ := (eLpNorm G (ENNReal.ofReal q) μ₀).toReal + 1
  have hψ_norm : eLpNorm ψ (ENNReal.ofReal q) μ₀ ≤ ENNReal.ofReal (L ^ 2 * M₀) := by
    refine (eLpNorm_mono_ae (g := L ^ 2 • G) hψ_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ ?_)).trans ?_
    · rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg
        (sq_nonneg L) (add_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)))]
      exact hψ_le ξ
    · rw [eLpNorm_const_smul (L ^ 2) G _ _, ← ofReal_norm, Real.norm_of_nonneg (sq_nonneg L),
        ENNReal.ofReal_mul (sq_nonneg L)]
      gcongr; rw [← ENNReal.ofReal_toReal hG_lp.eLpNorm_lt_top.ne]
      exact ENNReal.ofReal_le_ofReal (by dsimp [M₀]; linarith)
  let X : Fin n₁ → ParamSpace n₀ n₁ → ℝ := fun v θ ↦ ψ (neuronCol θ v)
  have hX_indep : iIndepFun X P := iIndepFun_neuronCol.comp (fun _ ↦ ψ) (fun _ ↦ hψ_cont.measurable)
  have hX_mean : ∀ v : Fin n₁, ∫ θ, X v θ ∂P = 0 := fun v ↦ by
    have hm := integral_map (μ := P) (measurable_neuronCol v).aemeasurable
      hψ_cont.aestronglyMeasurable
    rw [map_neuronCol_gaussianInitMeasure] at hm; rw [← hm]; dsimp [ψ]
    rw [integral_sub hint_prod (integrable_const _), integral_const, probReal_univ, one_smul,
      ← nngpKernel_eq_integral_stdGaussian hK.continuous.measurable, sub_self]
  have hX_lp : ∀ v : Fin n₁, MemLp (X v) (ENNReal.ofReal q) P := fun v ↦ by
    have hm : MemLp ψ (ENNReal.ofReal q) (P.map fun θ ↦ neuronCol θ v) := by
      rw [map_neuronCol_gaussianInitMeasure]
      exact MemLp.mono' (hG_lp.const_mul (L ^ 2)) hψ_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ξ ↦ by rw [Real.norm_eq_abs]; exact hψ_le ξ)
    exact (memLp_map_measure_iff hm.aestronglyMeasurable
      (measurable_neuronCol v).aemeasurable).mp hm
  have hX_bound : ∀ v : Fin n₁, eLpNorm (X v) (ENNReal.ofReal q) P ≤ ENNReal.ofReal (L ^ 2 * M₀) :=
    fun v ↦ by
      have heq := eLpNorm_map_measure hψ_cont.aestronglyMeasurable
        (measurable_neuronCol v).aemeasurable (p := ENNReal.ofReal q) (μ := P)
      rw [map_neuronCol_gaussianInitMeasure] at heq; exact heq.symm.trans_le hψ_norm
  have havg_eq : ∀ θ : ParamSpace n₀ n₁, (n₁ : ℝ)⁻¹ * ∑ v : Fin n₁, X v θ =
      (n₁ : ℝ)⁻¹ * ∑ v : Fin n₁, φ (preactivation x θ v) * φ (preactivation x' θ v) -
        nngpKernel φ x x' := fun θ ↦ by
    have hn₁_ne : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [X, ψ]; simp_rw [← preactivation_eq_inner_neuronCol, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub,
      inv_mul_cancel_left₀ hn₁_ne]
  have hmem : MemLp (fun θ ↦ (n₁ : ℝ)⁻¹ * ∑ v : Fin n₁, X v θ) (ENNReal.ofReal (p : ℝ)) P :=
    ((memLp_finsetSum Finset.univ fun v _ ↦ hX_lp v).const_mul _).mono_exponent
      (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hres := iIndepFun_centered_avg_lp_bound hn₁ hp hX_indep hX_mean hX_lp
    (mul_nonneg (sq_nonneg L) (by positivity)) hX_bound
  simp_rw [havg_eq] at hres
  exact ⟨funext havg_eq ▸ hmem,
    hres.trans_eq (by dsimp only [preactCovScale, M₀, G, g₀, R, q, μ₀, L]; ring)⟩

/-- Preactivation empirical covariance $L^p$ bound: for inputs `x, x'` and `1 ≤ p`, there exists
`c > 0` independent of `φ` and `n₁` such that the $p$-th moment of the empirical preactivation
covariance error is bounded by `c * ((funcLipConst φ + |φ 0|) ^ 2 / √n₁) ^ p` for every Lipschitz
`φ` and `1 ≤ n₁`. -/
theorem trevisan_preact_empirical_cov_lp_bound (x x' : EuclideanSpace ℝ (Fin n₀))
    {p : ℕ} (hp : 1 ≤ p) :
    ∃ c > 0, ∀ {φ : ℝ → ℝ}, (∃ K : ℝ≥0, LipschitzWith K φ) → ∀ {n₁ : ℕ}, 1 ≤ n₁ →
      ∫ θ, |(n₁ : ℝ)⁻¹ * ∑ v : Fin n₁,
          φ (preactivation x θ v) * φ (preactivation x' θ v) -
        nngpKernel φ x x'| ^ p ∂(gaussianInitMeasure n₀ n₁) ≤
        c * ((funcLipConst φ + |φ 0|) ^ 2 / Real.sqrt (n₁ : ℝ)) ^ p :=
  ⟨preactCovScale x x' p ^ p, pow_pos (preactCovScale_pos x x' hp) p, fun {_} hφ {_} hn₁ ↦
    (rpow_inv_le_imp_pow_le hp (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) p)
      (empCov_centered_lp_bound x x' hp hφ hn₁).2).trans_eq (by rw [mul_div_assoc, mul_pow])⟩

/-- Preactivation empirical covariance $\mathcal{W}_p$ bound against the deterministic NNGP
limit. -/
theorem trevisan_preact_empirical_cov_wasserstein_bound (x x' : EuclideanSpace ℝ (Fin n₀))
    {p : ℕ} (hp : 1 ≤ p) :
    ∃ c > 0, ∀ {φ : ℝ → ℝ}, (∃ K : ℝ≥0, LipschitzWith K φ) → ∀ {n₁ : ℕ}, 1 ≤ n₁ →
      TauCeti.wassersteinEDist (ENNReal.ofReal (p : ℝ))
        ((gaussianInitMeasure n₀ n₁).map (fun θ ↦ euclideanSpaceFinOneEquiv
          ((n₁ : ℝ)⁻¹ * ∑ v : Fin n₁, φ (preactivation x θ v) * φ (preactivation x' θ v))))
        (Measure.dirac (euclideanSpaceFinOneEquiv (nngpKernel φ x x'))) ≤
        ENNReal.ofReal (c * (funcLipConst φ + |φ 0|) ^ 2 / Real.sqrt (n₁ : ℝ)) := by
  refine ⟨preactCovScale x x' p, preactCovScale_pos x x' hp, fun {φ} hφ {n₁} hn₁ ↦ ?_⟩
  let P := gaussianInitMeasure n₀ n₁
  let c₀ := euclideanSpaceFinOneEquiv (nngpKernel φ x x')
  let f : ParamSpace n₀ n₁ → EuclideanSpace ℝ (Fin 1) := fun θ ↦ euclideanSpaceFinOneEquiv
    ((n₁ : ℝ)⁻¹ * ∑ v : Fin n₁, φ (preactivation x θ v) * φ (preactivation x' θ v))
  obtain ⟨hmem, hbound⟩ := empCov_centered_lp_bound x x' hp hφ hn₁
  have hf_lp : MemLp f (ENNReal.ofReal (p : ℝ)) P := by
    have hsub := euclideanSpaceFinOneEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
      hmem
    have hfun : f = fun θ ↦ euclideanSpaceFinOneEquiv
        ((n₁ : ℝ)⁻¹ * ∑ v : Fin n₁, φ (preactivation x θ v) * φ (preactivation x' θ v) -
          nngpKernel φ x x') + c₀ := by ext θ; simp [f, c₀, sub_add_cancel]
    exact hfun ▸ hsub.add (memLp_const c₀)
  rw [show Measure.dirac c₀ = P.map (fun _ : ParamSpace n₀ n₁ ↦ c₀) by simp]
  refine (wass_prop_1_coupling_bound_memLp (p := (p : ℝ)) (by exact_mod_cast hp) hf_lp
    (memLp_const c₀)).trans (ENNReal.ofReal_le_ofReal ?_)
  have hnorm : ∀ θ, ‖f θ - c₀‖ ^ (p : ℝ) = |(n₁ : ℝ)⁻¹ * ∑ v : Fin n₁,
      φ (preactivation x θ v) * φ (preactivation x' θ v) - nngpKernel φ x x'| ^ p := fun θ ↦ by
    rw [Real.rpow_natCast, show f θ - c₀ = euclideanSpaceFinOneEquiv _ from (map_sub _ _ _).symm,
      LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
  simp_rw [hnorm]; exact hbound

private lemma continuous_empiricalNNGPMatrix {Φ : ℝ → ℝ} (hΦ : Continuous Φ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) :
    Continuous (empiricalNNGPMatrix Φ 𝒳 : ParamSpace n₀ n₁ → Matrix (Fin n) (Fin n) ℝ) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [empiricalNNGPMatrix_apply]; fun_prop

private lemma integral_frobenius_empiricalNNGPMatrix_sub_pow_le {Φ : ℝ → ℝ}
    (hΦ : ∃ K : ℝ≥0, LipschitzWith K Φ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    {p : ℕ} (hp : 1 ≤ p) :
    ∃ C > 0, ∀ {n₁ : ℕ}, 1 ≤ n₁ →
      Integrable (fun θ : ParamSpace n₀ n₁ ↦
          ‖empiricalNNGPMatrix Φ 𝒳 θ - nngpKernelMatrix Φ 𝒳‖ ^ p)
        (gaussianInitMeasure n₀ n₁) ∧
      ∫ θ, ‖empiricalNNGPMatrix Φ 𝒳 θ - nngpKernelMatrix Φ 𝒳‖ ^ p
          ∂(gaussianInitMeasure n₀ n₁) ≤ C / (n₁ : ℝ) ^ ((p : ℝ) / 2) := by
  rcases hΦ with ⟨K, hK⟩
  let b : Fin n → Fin n → ℝ := fun i j ↦
    (preactCovScale (𝒳 i) (𝒳 j) p * (funcLipConst Φ + |Φ 0|) ^ 2) ^ p
  set S : ℝ := ∑ i : Fin n, ∑ j : Fin n, b i j
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    pow_nonneg (mul_nonneg (preactCovScale_pos (𝒳 i) (𝒳 j) hp).le (sq_nonneg _)) p
  refine ⟨((n * n : ℕ) : ℝ) ^ (p - 1) * S + 1, by positivity, fun {n₁} hn₁ ↦ ?_⟩
  let P := gaussianInitMeasure n₀ n₁
  have hpt : ∀ θ : ParamSpace n₀ n₁,
      ‖empiricalNNGPMatrix Φ 𝒳 θ - nngpKernelMatrix Φ 𝒳‖ ^ p ≤
        ((n * n : ℕ) : ℝ) ^ (p - 1) * ∑ i : Fin n, ∑ j : Fin n,
          |(empiricalNNGPMatrix Φ 𝒳 θ - nngpKernelMatrix Φ 𝒳) i j| ^ p :=
    fun _ ↦ frobenius_norm_pow_le_sum_abs_pow hp _
  have hentry_int : ∀ i j : Fin n, Integrable (fun θ : ParamSpace n₀ n₁ ↦
      |(empiricalNNGPMatrix Φ 𝒳 θ - nngpKernelMatrix Φ 𝒳) i j| ^ p) P := fun i j ↦ by
    have hm := (empCov_centered_lp_bound (𝒳 i) (𝒳 j) hp ⟨K, hK⟩ hn₁).1
    simpa only [Matrix.sub_apply, empiricalNNGPMatrix_apply, nngpKernelMatrix_apply,
      Real.norm_eq_abs] using (memLp_iff_integrable_norm_pow hp hm.aestronglyMeasurable).mp hm
  have hdom_int : Integrable (fun θ : ParamSpace n₀ n₁ ↦ ((n * n : ℕ) : ℝ) ^ (p - 1) *
      ∑ i : Fin n, ∑ j : Fin n, |(empiricalNNGPMatrix Φ 𝒳 θ - nngpKernelMatrix Φ 𝒳) i j| ^ p) P :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hentry_int i j).const_mul _
  have hf_int : Integrable (fun θ : ParamSpace n₀ n₁ ↦
      ‖empiricalNNGPMatrix Φ 𝒳 θ - nngpKernelMatrix Φ 𝒳‖ ^ p) P :=
    hdom_int.mono' ((((continuous_empiricalNNGPMatrix hK.continuous 𝒳).sub
      continuous_const).norm.pow p)).aestronglyMeasurable (Filter.Eventually.of_forall fun θ ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) p)]; exact hpt θ)
  refine ⟨hf_int, (integral_mono hf_int hdom_int hpt).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hentry_int i j]
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast hn₁
  have hsqrt_pow : (Real.sqrt (n₁ : ℝ)) ^ p = (n₁ : ℝ) ^ ((p : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn₁_pos.le, one_div_mul_eq_div]
  have hsum_le : (∑ i : Fin n, ∫ θ, (∑ j : Fin n,
      |(empiricalNNGPMatrix Φ 𝒳 θ - nngpKernelMatrix Φ 𝒳) i j| ^ p) ∂P) ≤
      S / (n₁ : ℝ) ^ ((p : ℝ) / 2) := by
    refine (Finset.sum_congr rfl fun i _ ↦
      integral_finsetSum Finset.univ fun j _ ↦ hentry_int i j).trans_le ?_
    refine (Finset.sum_le_sum (g := fun i : Fin n ↦ ∑ j : Fin n, b i j / (n₁ : ℝ) ^ ((p : ℝ) / 2))
      fun i _ ↦ Finset.sum_le_sum (g := fun j : Fin n ↦ b i j / (n₁ : ℝ) ^ ((p : ℝ) / 2))
      fun j _ ↦ ?_).trans_eq (by simp_rw [← Finset.sum_div]; rfl)
    have hb := rpow_inv_le_imp_pow_le hp (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) p)
      (empCov_centered_lp_bound (𝒳 i) (𝒳 j) hp ⟨K, hK⟩ hn₁).2
    rw [div_pow, hsqrt_pow] at hb
    simpa only [Matrix.sub_apply, empiricalNNGPMatrix_apply, nngpKernelMatrix_apply, b] using hb
  refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans ?_
  rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma continuous_toEuclideanLin (M : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦ Matrix.toEuclideanLin M ξ) :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap.continuous

private lemma map_toEuclideanLin_psdSqrt_stdGaussian {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) : (stdGaussian (EuclideanSpace ℝ (Fin n))).map
      (fun ξ ↦ Matrix.toEuclideanLin (psdSqrt A) ξ) = multivariateGaussian 0 A := by
  have hm := (continuous_toEuclideanLin (psdSqrt A)).measurable
  apply Measure.ext_of_charFun; ext t
  rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop), charFun_multivariateGaussian hA t]
  let u : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin (psdSqrt A) t
  have hinner : ∀ ξ, ⟪Matrix.toEuclideanLin (psdSqrt A) ξ, t⟫ = ⟪ξ, u⟫ := fun ξ ↦ by
    rw [real_inner_comm, inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_psdSqrt hA).eq, dotProduct_comm]
  have hnorm : ‖u‖ ^ 2 = t.ofLp ⬝ᵥ (A *ᵥ t.ofLp) := by
    rw [← real_inner_self_eq_norm_sq]
    have hadj := Matrix.inner_toEuclideanLin_toEuclideanLin (psdSqrt A) 1 t
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_psdSqrt hA).eq, Matrix.mul_one,
      psdSqrt_mul_self hA, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply] at hadj
    rw [hadj, inner_toEuclideanLin_eq_dotProduct]
  simp_rw [hinner, ← charFun_apply, charFun_stdGaussian, inner_zero_right, Complex.ofReal_zero,
    zero_mul, zero_sub, ← Complex.ofReal_pow, hnorm, neg_div]

private noncomputable def initSqrtCoupling (Φ : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (w : ParamSpace n₀ n₁ × EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanLin (psdSqrt (empiricalNNGPMatrix Φ 𝒳 w.1)) w.2

private lemma continuous_initSqrtCoupling {Φ : ℝ → ℝ} (hΦ : Continuous Φ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) : Continuous (initSqrtCoupling (n₁ := n₁) Φ 𝒳) := by
  have hsqrt : Continuous (fun θ : ParamSpace n₀ n₁ ↦ psdSqrt (empiricalNNGPMatrix Φ 𝒳 θ)) :=
    continuousOn_psdSqrt.comp_continuous (continuous_empiricalNNGPMatrix hΦ 𝒳)
      (posSemidef_empiricalNNGPMatrix Φ 𝒳)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  have hij : ∀ j : Fin n, Continuous (fun w : ParamSpace n₀ n₁ × EuclideanSpace ℝ (Fin n) ↦
      psdSqrt (empiricalNNGPMatrix Φ 𝒳 w.1) i j * w.2.ofLp j) := fun j ↦
    ((continuous_apply j).comp ((continuous_apply i).comp (hsqrt.comp continuous_fst))).mul
      (((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp continuous_snd)
  change Continuous fun w : ParamSpace n₀ n₁ × EuclideanSpace ℝ (Fin n) ↦
    ∑ j : Fin n, psdSqrt (empiricalNNGPMatrix Φ 𝒳 w.1) i j * w.2.ofLp j
  fun_prop

private lemma map_initSqrtCoupling_eq_map_shallowNetVec {Φ : ℝ → ℝ} (hΦ : Continuous Φ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) :
    ((gaussianInitMeasure n₀ n₁).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))).map
      (initSqrtCoupling Φ 𝒳) = (gaussianInitMeasure n₀ n₁).map (shallowNetVec Φ 𝒳) := by
  let P := gaussianInitMeasure n₀ n₁; let μξ := stdGaussian (EuclideanSpace ℝ (Fin n))
  let μW := innerGaussianMeasure n₀ n₁; let μa := stdGaussian (EuclideanSpace ℝ (Fin n₁))
  have hc1 := continuous_initSqrtCoupling (n₁ := n₁) hΦ 𝒳
  have hc2 : Continuous (fun p : Matrix (Fin n₀) (Fin n₁) ℝ × EuclideanSpace ℝ (Fin n₁) ↦
      shallowNetVec Φ 𝒳 (mkParams p.1 p.2)) :=
    (continuous_shallowNetVec hΦ 𝒳).comp continuous_mkParams
  have hmap_net : P.map (shallowNetVec Φ 𝒳) =
      (μW.prod μa).map (fun p ↦ shallowNetVec Φ 𝒳 (mkParams p.1 p.2)) := by
    rw [← map_innerWeights_prod_outerWeights_gaussianInitMeasure,
      Measure.map_map hc2.measurable (measurable_innerWeights.prodMk measurable_outerWeights)]
    congr 1; ext θ; simp [mkParams_innerWeights_outerWeights]
  rw [hmap_net]; apply Measure.ext_of_charFun; ext t
  let e : EuclideanSpace ℝ (Fin n) → ℂ := fun y ↦ Complex.exp ((⟪y, t⟫ : ℂ) * Complex.I)
  have he : Continuous e := by dsimp [e]; fun_prop
  have hint1 : Integrable (fun w ↦ e (initSqrtCoupling Φ 𝒳 w)) (P.prod μξ) :=
    Integrable.of_bound (he.comp hc1).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have hint2 : Integrable (fun p : Matrix (Fin n₀) (Fin n₁) ℝ × EuclideanSpace ℝ (Fin n₁) ↦
      e (shallowNetVec Φ 𝒳 (mkParams p.1 p.2))) (μW.prod μa) :=
    Integrable.of_bound (he.comp hc2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  rw [charFun_apply, charFun_apply,
    integral_map hc1.measurable.aemeasurable he.aestronglyMeasurable,
    integral_map hc2.measurable.aemeasurable he.aestronglyMeasurable,
    integral_prod _ hint1, integral_prod _ hint2]
  have hslice_cont : Continuous (fun W : Matrix (Fin n₀) (Fin n₁) ℝ ↦
      charFun (multivariateGaussian 0 (empiricalNNGPMatrix Φ 𝒳 (mkParams W 0))) t) := by
    have hcf : ∀ W : Matrix (Fin n₀) (Fin n₁) ℝ,
        charFun (multivariateGaussian 0 (empiricalNNGPMatrix Φ 𝒳 (mkParams W 0))) t = Complex.exp
          (-((t.ofLp ⬝ᵥ (empiricalNNGPMatrix Φ 𝒳 (mkParams W 0) *ᵥ t.ofLp) : ℝ) : ℂ) / 2) :=
      fun W ↦ by
        rw [charFun_multivariateGaussian (posSemidef_empiricalNNGPMatrix Φ 𝒳 (mkParams W 0)) t]
        congr 1; simp; ring
    simp_rw [hcf]
    have hW : Continuous (fun W : Matrix (Fin n₀) (Fin n₁) ℝ ↦
        empiricalNNGPMatrix Φ 𝒳 (mkParams W 0)) :=
      (continuous_empiricalNNGPMatrix (n₁ := n₁) hΦ 𝒳).comp
        (continuous_mkParams.comp (continuous_id.prodMk continuous_const))
    have hij : ∀ i j : Fin n, Continuous (fun W : Matrix (Fin n₀) (Fin n₁) ℝ ↦
        empiricalNNGPMatrix Φ 𝒳 (mkParams W 0) i j * t.ofLp j) := fun i j ↦
      ((continuous_apply j).comp ((continuous_apply i).comp hW)).mul continuous_const
    have hi : ∀ i : Fin n, Continuous (fun W : Matrix (Fin n₀) (Fin n₁) ℝ ↦
        t.ofLp i * ∑ j : Fin n, empiricalNNGPMatrix Φ 𝒳 (mkParams W 0) i j * t.ofLp j) := by
      intro i; fun_prop
    have hquad : Continuous (fun W : Matrix (Fin n₀) (Fin n₁) ℝ ↦
        t.ofLp ⬝ᵥ (empiricalNNGPMatrix Φ 𝒳 (mkParams W 0) *ᵥ t.ofLp)) := by
      simp only [dotProduct, mulVec]; fun_prop
    fun_prop
  have h1 : ∀ θ : ParamSpace n₀ n₁, (∫ ξ, e (initSqrtCoupling Φ 𝒳 (θ, ξ)) ∂μξ) =
      charFun (multivariateGaussian 0 (empiricalNNGPMatrix Φ 𝒳 (mkParams (innerWeights θ) 0))) t :=
    fun θ ↦ by
      have hmθ := (continuous_toEuclideanLin (psdSqrt (empiricalNNGPMatrix Φ 𝒳 θ))).measurable
      rw [← empiricalNNGPMatrix_eq_mkParams_zero Φ 𝒳 θ,
        ← map_toEuclideanLin_psdSqrt_stdGaussian (posSemidef_empiricalNNGPMatrix Φ 𝒳 θ),
        charFun_apply, integral_map hmθ.aemeasurable he.aestronglyMeasurable]
      rfl
  have h2 : ∀ W : Matrix (Fin n₀) (Fin n₁) ℝ, (∫ a, e (shallowNetVec Φ 𝒳 (mkParams W a)) ∂μa) =
      charFun (multivariateGaussian 0 (empiricalNNGPMatrix Φ 𝒳 (mkParams W 0))) t := fun W ↦ by
    have hmW : Measurable (fun a : EuclideanSpace ℝ (Fin n₁) ↦ shallowNetVec Φ 𝒳 (mkParams W a)) :=
      (hc2.comp (continuous_const.prodMk continuous_id)).measurable
    rw [← map_shallowNetVec_mkParams_stdGaussian Φ 𝒳 W, charFun_apply,
      integral_map hmW.aemeasurable he.aestronglyMeasurable]
  simp_rw [h1, h2]
  have hmap := integral_map (μ := P) measurable_innerWeights.aemeasurable
    hslice_cont.aestronglyMeasurable
  rw [map_innerWeights_gaussianInitMeasure] at hmap; exact hmap.symm

/-- Quantitative $p$-Wasserstein normal approximation at initialization: for any Lipschitz
activation `Φ`, training inputs `𝒳`, and `1 ≤ p`, there exists `c > 0` independent of `n₁` such
that for all `1 ≤ n₁`, $\mathcal{W}_p(f_0(\mathcal{X}), G_0(\mathcal{X})) \le c / \sqrt{n_1}$. -/
theorem trevisan_init_wasserstein_bound {Φ : ℝ → ℝ}
    (hΦ : ∃ K : ℝ≥0, LipschitzWith K Φ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    {p : ℕ} (hp : 1 ≤ p) :
    ∃ c > 0, ∀ {n₁ : ℕ}, 1 ≤ n₁ →
      TauCeti.wassersteinEDist (ENNReal.ofReal (p : ℝ))
        ((gaussianInitMeasure n₀ n₁).map (shallowNetVec Φ 𝒳))
        (multivariateGaussian 0 (nngpKernelMatrix Φ 𝒳)) ≤
        ENNReal.ofReal (c / Real.sqrt (n₁ : ℝ)) := by
  rcases hΦ with ⟨K, hK⟩; let B := nngpKernelMatrix Φ 𝒳
  have hB := posSemidef_nngpKernelMatrix_of_lipschitz ⟨K, hK⟩ 𝒳
  let μξ := stdGaussian (EuclideanSpace ℝ (Fin n))
  obtain ⟨C_mat, hC_mat_pos, hC_mat⟩ :=
    integral_frobenius_empiricalNNGPMatrix_sub_pow_le ⟨K, hK⟩ 𝒳 hp
  have hξ_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ p) μξ :=
    (memLp_iff_integrable_norm_pow hp aestronglyMeasurable_id).mp
      (IsGaussian.memLp_id μξ (ENNReal.ofReal (p : ℝ)) ENNReal.ofReal_ne_top)
  set Iξ : ℝ := ∫ ξ, ‖ξ‖ ^ p ∂μξ
  have hIξ_nn : 0 ≤ Iξ := integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) p
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  set c : ℝ := (Real.sqrt (posEigenMin B))⁻¹ * (C_mat * (Iξ + 1)) ^ (1 / (p : ℝ))
  refine ⟨c, mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (posEigenMin_pos B)))
    (Real.rpow_pos_of_pos (mul_pos hC_mat_pos (by linarith)) _), fun {n₁} hn₁ ↦ ?_⟩
  let P := gaussianInitMeasure n₀ n₁; obtain ⟨hfrob_int, hfrob_le⟩ := hC_mat (n₁ := n₁) hn₁
  let fθ : ParamSpace n₀ n₁ → ℝ :=
    fun θ ↦ ((Real.sqrt (posEigenMin B))⁻¹) ^ p * ‖empiricalNNGPMatrix Φ 𝒳 θ - B‖ ^ p
  let limMap : ParamSpace n₀ n₁ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun w ↦ Matrix.toEuclideanLin (psdSqrt B) w.2
  have hlim_cont : Continuous limMap := (continuous_toEuclideanLin (psdSqrt B)).comp continuous_snd
  have hlim_law : (P.prod μξ).map limMap = multivariateGaussian 0 B := by
    change (P.prod μξ).map ((fun ξ ↦ Matrix.toEuclideanLin (psdSqrt B) ξ) ∘ Prod.snd) = _
    rw [← Measure.map_map (continuous_toEuclideanLin (psdSqrt B)).measurable measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul, map_toEuclideanLin_psdSqrt_stdGaussian hB]
  let gξ : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦ ‖ξ‖ ^ p
  have hdom_int : Integrable (fun w ↦ fθ w.1 * gξ w.2) (P.prod μξ) :=
    (hfrob_int.const_mul _).mul_prod hξ_int
  have hQ_ae : ∀ᵐ w ∂(P.prod μξ), ‖psdSqrt (empiricalNNGPMatrix Φ 𝒳 w.1) - psdSqrt B‖ ≤
      (Real.sqrt (posEigenMin B))⁻¹ * ‖empiricalNNGPMatrix Φ 𝒳 w.1 - B‖ :=
    (Measure.quasiMeasurePreserving_fst (μ := P) (ν := μξ)).ae
      ((ae_ker_nngpKernelMatrix_le_empiricalNNGPMatrix (n₁ := n₁) ⟨K, hK⟩ 𝒳).mono fun θ hθ ↦
        frobenius_psdSqrt_sub_le (posSemidef_empiricalNNGPMatrix Φ 𝒳 θ) hB hθ)
  have hae_le : ∀ᵐ w ∂(P.prod μξ),
      ‖initSqrtCoupling (n₁ := n₁) Φ 𝒳 w - limMap w‖ ^ p ≤ fθ w.1 * gξ w.2 :=
    hQ_ae.mono fun w hw ↦ by
      have hsub : initSqrtCoupling Φ 𝒳 w - limMap w =
          Matrix.toEuclideanLin (psdSqrt (empiricalNNGPMatrix Φ 𝒳 w.1) - psdSqrt B) w.2 := by
        simp [initSqrtCoupling, limMap, map_sub, LinearMap.sub_apply]
      rw [hsub]
      exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_toEuclideanLin_le_frobenius_norm _ w.2).trans
        (mul_le_mul_of_nonneg_right hw (norm_nonneg w.2))) p).trans_eq (by dsimp [fθ, gξ]; ring)
  have hdiff_int : Integrable (fun w ↦ ‖initSqrtCoupling (n₁ := n₁) Φ 𝒳 w - limMap w‖ ^ p)
      (P.prod μξ) :=
    hdom_int.mono' ((((continuous_initSqrtCoupling hK.continuous 𝒳).sub hlim_cont).norm).pow
      p).aestronglyMeasurable (hae_le.mono fun w hw ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) p)]; exact hw)
  have hval_le : ∫ w, ‖initSqrtCoupling (n₁ := n₁) Φ 𝒳 w - limMap w‖ ^ p ∂(P.prod μξ) ≤
      (c / Real.sqrt (n₁ : ℝ)) ^ p := by
    refine (integral_mono_ae hdiff_int hdom_int hae_le).trans ?_
    rw [show P.prod μξ = Measure.prod P μξ from rfl, integral_prod_mul fθ gξ,
      show ∫ θ, fθ θ ∂P = ((Real.sqrt (posEigenMin B))⁻¹) ^ p *
        ∫ θ, ‖empiricalNNGPMatrix Φ 𝒳 θ - B‖ ^ p ∂P from integral_const_mul _ _]
    have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast hn₁
    have hcp : c ^ p = ((Real.sqrt (posEigenMin B))⁻¹) ^ p * (C_mat * (Iξ + 1)) := by
      dsimp [c]; rw [mul_pow, ← Real.rpow_natCast ((C_mat * (Iξ + 1)) ^ (1 / (p : ℝ))),
        ← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    rw [div_pow, hcp, Real.sqrt_eq_rpow (n₁ : ℝ), ← Real.rpow_natCast ((n₁ : ℝ) ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul hn₁_pos.le, one_div_mul_eq_div]
    have hξ_le : ∫ y, gξ y ∂μξ ≤ Iξ + 1 := by dsimp [gξ, Iξ]; linarith
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hfrob_le (by positivity)) hξ_le hIξ_nn
      (by positivity)).trans_eq (by ring)
  dsimp only [P, μξ] at hlim_law hdiff_int hval_le ⊢
  rw [← map_initSqrtCoupling_eq_map_shallowNetVec hK.continuous 𝒳, ← hlim_law]
  have hw := wass_prop_1_coupling_bound
    (P := (gaussianInitMeasure n₀ n₁).prod (stdGaussian (EuclideanSpace ℝ (Fin n))))
    (p := (p : ℝ)) (by exact_mod_cast hp)
    (continuous_initSqrtCoupling (n₁ := n₁) hK.continuous 𝒳).aestronglyMeasurable
    hlim_cont.aestronglyMeasurable
  simp_rw [Real.rpow_natCast] at hw
  rw [← ofReal_integral_eq_lintegral_ofReal hdiff_int
      (Filter.Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) p),
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) p)
      (by positivity)] at hw
  refine hw.trans (ENNReal.ofReal_le_ofReal ?_)
  have hpow := Real.rpow_le_rpow (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) p) hval_le
    (show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity)
  rwa [← Real.rpow_natCast (c / Real.sqrt (n₁ : ℝ)), ← Real.rpow_mul (by positivity),
    mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hpow

/-- Powered $p$-Wasserstein initialization bound:
$\mathcal{W}_p^p(f_0(\mathcal{X}), G_0(\mathcal{X})) \le c / n_1^{p / 2}$. -/
theorem trevisan_init_wasserstein_rpow_bound {Φ : ℝ → ℝ}
    (hΦ : ∃ K : ℝ≥0, LipschitzWith K Φ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    {p : ℕ} (hp : 1 ≤ p) :
    ∃ c > 0, ∀ {n₁ : ℕ}, 1 ≤ n₁ →
      TauCeti.wassersteinEDist (ENNReal.ofReal (p : ℝ))
        ((gaussianInitMeasure n₀ n₁).map (shallowNetVec Φ 𝒳))
        (multivariateGaussian 0 (nngpKernelMatrix Φ 𝒳)) ^ (p : ℝ) ≤
        ENNReal.ofReal (c / (n₁ : ℝ) ^ ((p : ℝ) / 2)) := by
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := trevisan_init_wasserstein_bound hΦ 𝒳 hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  refine ⟨c₀ ^ p, pow_pos hc₀_pos p, fun {n₁} hn₁ ↦ ?_⟩
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast hn₁
  refine (ENNReal.rpow_le_rpow (hc₀ hn₁) hp_pos.le).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le, Real.rpow_natCast, div_pow,
    Real.sqrt_eq_rpow, ← Real.rpow_natCast ((n₁ : ℝ) ^ (1 / 2 : ℝ)), ← Real.rpow_mul hn₁_pos.le,
    one_div_mul_eq_div]

/-- Squared $2$-Wasserstein initialization bound:
$\mathcal{W}_2^2(f_0(\mathcal{X}), G_0(\mathcal{X})) \le c / n_1$. -/
theorem trevisan_init_wasserstein_two_sq_bound {Φ : ℝ → ℝ}
    (hΦ : ∃ K : ℝ≥0, LipschitzWith K Φ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) :
    ∃ c > 0, ∀ {n₁ : ℕ}, 1 ≤ n₁ →
      TauCeti.wassersteinEDist 2 ((gaussianInitMeasure n₀ n₁).map (shallowNetVec Φ 𝒳))
        (multivariateGaussian 0 (nngpKernelMatrix Φ 𝒳)) ^ (2 : ℝ) ≤
        ENNReal.ofReal (c / (n₁ : ℝ)) := by
  obtain ⟨c, hc_pos, hc⟩ := trevisan_init_wasserstein_rpow_bound hΦ 𝒳 (p := 2) (by omega)
  exact ⟨c, hc_pos, fun hn₁ ↦ by
    simpa [show ENNReal.ofReal ((2 : ℕ) : ℝ) = 2 by norm_num,
      show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num] using hc hn₁⟩

private lemma shallowNet_even_moment_le {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (x : EuclideanSpace ℝ (Fin n₀)) (m : ℕ) :
    Integrable (fun θ : ParamSpace n₀ n₁ ↦ (shallowNet Φ x θ) ^ (2 * m))
        (gaussianInitMeasure n₀ n₁) ∧
      ∫ θ, (shallowNet Φ x θ) ^ (2 * m) ∂(gaussianInitMeasure n₀ n₁) ≤
        ((2 * m - 1).doubleFactorial : ℝ) * funcSupNorm Φ ^ (2 * m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · let μW := innerGaussianMeasure n₀ n₁; let μa := stdGaussian (EuclideanSpace ℝ (Fin n₁))
    let u : Matrix (Fin n₀) (Fin n₁) ℝ → EuclideanSpace ℝ (Fin n₁) := fun W ↦
      WithLp.toLp 2 fun v ↦ (Real.sqrt (n₁ : ℝ))⁻¹ * Φ (preactivation x (mkParams W 0) v)
    have hu_norm : ∀ W, ‖u W‖ ≤ funcSupNorm Φ := fun W ↦ by
      refine le_of_pow_le_pow_left₀ two_ne_zero hΦ.funcSupNorm_nonneg ?_
      rw [EuclideanSpace.real_norm_sq_eq]; simp only [u, mul_pow, ← Finset.mul_sum]
      rcases Nat.eq_zero_or_pos n₁ with rfl | hn₁
      · simp [sq_nonneg]
      · have hn₁_ne : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₁.ne'
        have hsum : ∑ v : Fin n₁, Φ (preactivation x (mkParams W 0) v) ^ 2 ≤
            (n₁ : ℝ) * funcSupNorm Φ ^ 2 :=
          (Finset.sum_le_sum (g := fun _ : Fin n₁ ↦ funcSupNorm Φ ^ 2) fun v _ ↦ by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hΦ.abs_le_funcSupNorm _) 2
          ).trans_eq (by simp)
        exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by
          rw [sq, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n₁), inv_mul_cancel_left₀ hn₁_ne])
    have heq : ∀ W a, shallowNet Φ x (mkParams W a) = ⟪u W, a⟫ := fun W a ↦ by
      simp only [u, shallowNet_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        preactivation_mkParams, outerWeights_mkParams, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    let g : Matrix (Fin n₀) (Fin n₁) ℝ × EuclideanSpace ℝ (Fin n₁) → ℝ :=
      fun p ↦ (shallowNet Φ x (mkParams p.1 p.2)) ^ (2 * m)
    have hg_cont : Continuous g :=
      ((continuous_shallowNet hΦ.continuous x).comp continuous_mkParams).pow (2 * m)
    have ha_int : Integrable (fun a : EuclideanSpace ℝ (Fin n₁) ↦ ‖a‖ ^ (2 * m)) μa :=
      (memLp_iff_integrable_norm_pow (by omega) aestronglyMeasurable_id).mp
        (IsGaussian.memLp_id μa _ ENNReal.ofReal_ne_top)
    have hg_int : Integrable g (μW.prod μa) :=
      ((integrable_const (funcSupNorm Φ ^ (2 * m))).mul_prod ha_int).mono'
        hg_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (by dsimp [g]; exact (even_two_mul m).pow_nonneg _)]
          dsimp [g]; rw [heq, ← (even_two_mul m).pow_abs, ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hu_norm p.1) (norm_nonneg _))) (2 * m))
    have hcomp : g ∘ (fun θ : ParamSpace n₀ n₁ ↦ (innerWeights θ, outerWeights θ)) =
        fun θ ↦ (shallowNet Φ x θ) ^ (2 * m) := by ext θ; simp [g]
    have hP_int : Integrable (fun θ : ParamSpace n₀ n₁ ↦ (shallowNet Φ x θ) ^ (2 * m))
        (gaussianInitMeasure n₀ n₁) := by
      rw [← hcomp]; exact (integrable_map_measure hg_cont.aestronglyMeasurable
        (measurable_innerWeights.prodMk measurable_outerWeights).aemeasurable).mp
        (map_innerWeights_prod_outerWeights_gaussianInitMeasure.symm ▸ hg_int)
    refine ⟨hP_int, ?_⟩
    have hmap := integral_map (μ := gaussianInitMeasure n₀ n₁)
      (measurable_innerWeights.prodMk measurable_outerWeights).aemeasurable
      hg_cont.aestronglyMeasurable
    rw [map_innerWeights_prod_outerWeights_gaussianInitMeasure] at hmap
    have hlhs : ∫ θ, (shallowNet Φ x θ) ^ (2 * m) ∂(gaussianInitMeasure n₀ n₁) =
        ∫ p, g p ∂(μW.prod μa) :=
      (integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ by simp [g])).trans hmap.symm
    let B₀ : ℝ := ((2 * m - 1).doubleFactorial : ℝ) * funcSupNorm Φ ^ (2 * m)
    rw [hlhs, integral_prod _ hg_int]
    refine (integral_mono hg_int.integral_prod_left (integrable_const B₀) fun W ↦ ?_).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
    dsimp only [g]; simp_rw [heq]
    rw [integral_inner_stdGaussian_pow_two_mul (u W) m]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hu_norm W) _)
      (Nat.cast_nonneg _)

private lemma norm_shallowNetVec_even_moment_le {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) {m : ℕ} (hm : 1 ≤ m) :
    Integrable (fun θ : ParamSpace n₀ n₁ ↦ ‖shallowNetVec Φ 𝒳 θ‖ ^ (2 * m))
        (gaussianInitMeasure n₀ n₁) ∧
      ∫ θ, ‖shallowNetVec Φ 𝒳 θ‖ ^ (2 * m) ∂(gaussianInitMeasure n₀ n₁) ≤
        (n : ℝ) ^ m * ((2 * m - 1).doubleFactorial : ℝ) * funcSupNorm Φ ^ (2 * m) := by
  let P := gaussianInitMeasure n₀ n₁
  have hpt : ∀ θ : ParamSpace n₀ n₁, ‖shallowNetVec Φ 𝒳 θ‖ ^ (2 * m) ≤
      (n : ℝ) ^ (m - 1) * ∑ i : Fin n, (shallowNet Φ (𝒳 i) θ) ^ (2 * m) := fun θ ↦ by
    rw [pow_mul, EuclideanSpace.real_norm_sq_eq]
    refine (sum_pow_le_card_pow_mul_sum (fun _ ↦ sq_nonneg _) hm).trans_eq ?_
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [shallowNetVec_ofLp_apply, ← pow_mul]
  have hdom : Integrable (fun θ : ParamSpace n₀ n₁ ↦
      (n : ℝ) ^ (m - 1) * ∑ i : Fin n, (shallowNet Φ (𝒳 i) θ) ^ (2 * m)) P :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      (shallowNet_even_moment_le hΦ (𝒳 i) m).1).const_mul _
  have hf_int : Integrable (fun θ : ParamSpace n₀ n₁ ↦ ‖shallowNetVec Φ 𝒳 θ‖ ^ (2 * m)) P :=
    hdom.mono' (((continuous_shallowNetVec hΦ.continuous 𝒳).norm).pow (2 * m)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]; exact hpt θ)
  refine ⟨hf_int, (integral_mono hf_int hdom hpt).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
    (shallowNet_even_moment_le hΦ (𝒳 i) m).1]
  have hsum : ∑ i : Fin n, ∫ θ, (shallowNet Φ (𝒳 i) θ) ^ (2 * m) ∂P ≤
      (n : ℝ) * (((2 * m - 1).doubleFactorial : ℝ) * funcSupNorm Φ ^ (2 * m)) :=
    (Finset.sum_le_sum (g := fun _ : Fin n ↦
      ((2 * m - 1).doubleFactorial : ℝ) * funcSupNorm Φ ^ (2 * m)) fun i _ ↦
        (shallowNet_even_moment_le hΦ (𝒳 i) m).2).trans_eq (by simp)
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
  rw [← mul_assoc, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hm]

/-- Finite $L^p$ moments of the initial residual `shallowNetVec Φ 𝒳 · - y` for every `p : ℕ`. -/
theorem memLp_shallowNetVec_sub {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n)) (p : ℕ) :
    MemLp (fun θ : ParamSpace n₀ n₁ ↦ shallowNetVec Φ 𝒳 θ - y)
      (ENNReal.ofReal (p : ℝ)) (gaussianInitMeasure n₀ n₁) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [Nat.cast_zero, ENNReal.ofReal_zero]
    exact memLp_zero_iff_aestronglyMeasurable.mpr
      ((continuous_shallowNetVec hΦ.continuous 𝒳).sub continuous_const).aestronglyMeasurable
  · have h2p : MemLp (shallowNetVec Φ 𝒳) (ENNReal.ofReal ((2 * p : ℕ) : ℝ))
        (gaussianInitMeasure n₀ n₁) :=
      (memLp_iff_integrable_norm_pow (by omega)
        (continuous_shallowNetVec hΦ.continuous 𝒳).aestronglyMeasurable).mpr
        (norm_shallowNetVec_even_moment_le hΦ 𝒳 hp).1
    exact (h2p.mono_exponent (ENNReal.ofReal_le_ofReal (by exact_mod_cast (by omega : p ≤ 2 * p)))
      ).sub (memLp_const y)

/-- Integrability of `‖shallowNetVec Φ 𝒳 θ - y‖ ^ p` under `gaussianInitMeasure n₀ n₁`. -/
theorem integrable_norm_shallowNetVec_sub_pow {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n)) (p : ℕ) :
    Integrable (fun θ : ParamSpace n₀ n₁ ↦ ‖shallowNetVec Φ 𝒳 θ - y‖ ^ p)
      (gaussianInitMeasure n₀ n₁) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · exact (memLp_iff_integrable_norm_pow hp
      ((continuous_shallowNetVec hΦ.continuous 𝒳).sub continuous_const).aestronglyMeasurable).mp
      (memLp_shallowNetVec_sub hΦ 𝒳 y p)

/-- Even-moment bound on the initial residual `shallowNetVec Φ 𝒳 θ - y` (`1 ≤ m`). -/
theorem integral_norm_shallowNetVec_sub_even_pow_le {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) {m : ℕ} (hm : 1 ≤ m) :
    ∫ θ, ‖shallowNetVec Φ 𝒳 θ - y‖ ^ (2 * m) ∂(gaussianInitMeasure n₀ n₁) ≤
      2 ^ (2 * m - 1) * ((n : ℝ) ^ m * ((2 * m - 1).doubleFactorial : ℝ) *
        funcSupNorm Φ ^ (2 * m) + ‖y‖ ^ (2 * m)) := by
  obtain ⟨hf_int, hf_le⟩ := norm_shallowNetVec_even_moment_le (n₁ := n₁) hΦ 𝒳 hm
  have hdom : Integrable (fun θ : ParamSpace n₀ n₁ ↦
      2 ^ (2 * m - 1) * (‖shallowNetVec Φ 𝒳 θ‖ ^ (2 * m) + ‖y‖ ^ (2 * m)))
      (gaussianInitMeasure n₀ n₁) := (hf_int.add (integrable_const _)).const_mul _
  refine (integral_mono (integrable_norm_shallowNetVec_sub_pow hΦ 𝒳 y (2 * m)) hdom fun θ ↦
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) (2 * m)).trans
      (add_pow_le_two_pow_mul (norm_nonneg _) (norm_nonneg _) (by omega))).trans ?_
  rw [integral_const_mul, integral_add hf_int (integrable_const _), integral_const, probReal_univ,
    one_smul]; gcongr

/-- Fourth-moment bound on the initial residual:
$\mathbb{E}[\|f_0(\mathcal{X}) - y\|^4] \le 32 n^2 \|\Phi\|_\infty^4 + 8 \|y\|^4$. -/
theorem integral_norm_shallowNetVec_sub_pow_four_le {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) :
    ∫ θ, ‖shallowNetVec Φ 𝒳 θ - y‖ ^ 4 ∂(gaussianInitMeasure n₀ n₁) ≤
      32 * (n : ℝ) ^ 2 * funcSupNorm Φ ^ 4 + 8 * ‖y‖ ^ 4 := by
  have h := integral_norm_shallowNetVec_sub_even_pow_le (n₁ := n₁) hΦ 𝒳 y (m := 2) (by omega)
  have hdf : (2 * 2 - 1).doubleFactorial = 3 := by decide
  rw [hdf, show 2 * 2 = 4 by omega, Nat.cast_ofNat, show (2 : ℝ) ^ (4 - 1) = 8 by norm_num] at h
  nlinarith [sq_nonneg (n : ℝ), pow_nonneg hΦ.funcSupNorm_nonneg 4]

/-- First-moment bound on the initial residual:
$\mathbb{E}[\|f_0(\mathcal{X}) - y\|] \le \sqrt{n}\,\|\Phi\|_\infty + \|y\|$. -/
theorem integral_norm_shallowNetVec_sub_le {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) :
    ∫ θ, ‖shallowNetVec Φ 𝒳 θ - y‖ ∂(gaussianInitMeasure n₀ n₁) ≤
      Real.sqrt (n : ℝ) * funcSupNorm Φ + ‖y‖ := by
  have hf1 : Integrable (fun θ : ParamSpace n₀ n₁ ↦ ‖shallowNetVec Φ 𝒳 θ‖)
      (gaussianInitMeasure n₀ n₁) := by
    simpa using integrable_norm_shallowNetVec_sub_pow (n₁ := n₁) hΦ 𝒳 0 1
  obtain ⟨hf2, hf2_le⟩ := norm_shallowNetVec_even_moment_le (n₁ := n₁) hΦ 𝒳 (m := 1) le_rfl
  have hdf1 : (2 * 1 - 1).doubleFactorial = 1 := by decide
  rw [Nat.mul_one] at hf2; rw [Nat.mul_one, pow_one, hdf1, Nat.cast_one, mul_one] at hf2_le
  set μf : ℝ := ∫ θ, ‖shallowNetVec Φ 𝒳 θ‖ ∂(gaussianInitMeasure n₀ n₁)
  have hvar : 0 ≤ (∫ θ, ‖shallowNetVec Φ 𝒳 θ‖ ^ 2 ∂(gaussianInitMeasure n₀ n₁)) - μf ^ 2 := by
    have hnn : 0 ≤ ∫ θ, (‖shallowNetVec Φ 𝒳 θ‖ - μf) ^ 2 ∂(gaussianInitMeasure n₀ n₁) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have h12 : Integrable (fun θ : ParamSpace n₀ n₁ ↦
        ‖shallowNetVec Φ 𝒳 θ‖ ^ 2 - 2 * μf * ‖shallowNetVec Φ 𝒳 θ‖) (gaussianInitMeasure n₀ n₁) :=
      hf2.sub (hf1.const_mul (2 * μf))
    have hexp : (fun θ : ParamSpace n₀ n₁ ↦ (‖shallowNetVec Φ 𝒳 θ‖ - μf) ^ 2) =
        fun θ ↦ (‖shallowNetVec Φ 𝒳 θ‖ ^ 2 - 2 * μf * ‖shallowNetVec Φ 𝒳 θ‖) + μf ^ 2 := by
      ext θ; ring
    rw [hexp, integral_add h12 (integrable_const _), integral_sub hf2 (hf1.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
    linarith
  have hμf_sq : μf ^ 2 ≤ (Real.sqrt (n : ℝ) * funcSupNorm Φ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; linarith
  have hμf_le : μf ≤ Real.sqrt (n : ℝ) * funcSupNorm Φ := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg (n : ℝ)) hΦ.funcSupNorm_nonneg]
  have hsub_int : Integrable (fun θ : ParamSpace n₀ n₁ ↦ ‖shallowNetVec Φ 𝒳 θ - y‖)
      (gaussianInitMeasure n₀ n₁) := by
    simpa using integrable_norm_shallowNetVec_sub_pow (n₁ := n₁) hΦ 𝒳 y 1
  have hsum_int : Integrable (fun θ : ParamSpace n₀ n₁ ↦ ‖shallowNetVec Φ 𝒳 θ‖ + ‖y‖)
      (gaussianInitMeasure n₀ n₁) := hf1.add (integrable_const ‖y‖)
  refine (integral_mono hsub_int hsum_int fun θ ↦ norm_sub_le _ _).trans ?_
  rw [integral_add hf1 (integrable_const _), integral_const, probReal_univ, one_smul]; linarith

end WassersteinCLTAndMoments

end Papers.arxiv_2509_24544
