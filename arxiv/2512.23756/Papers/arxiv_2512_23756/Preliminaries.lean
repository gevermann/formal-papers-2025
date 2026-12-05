module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Mackenzie, "Sparse Random Matrices
   for Dimensionality Reduction", arXiv:2512.23756, https://arxiv.org/abs/2512.23756. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Rademacher.Basic
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.Probability.Moments.HansonWright

/-!
# Preliminaries for Sparse Random Matrices for Dimensionality Reduction

This module formalizes Section 1.2 (`sec:preliminaries`) of Pierre Mackenzie,
*Sparse Random Matrices for Dimensionality Reduction* (`arXiv:2512.23756`).

## Main definitions

* `Papers.arxiv_2512_23756.frobeniusNorm`: Frobenius norm of a real square matrix
  (`main.tex:79-84`).
* `Papers.arxiv_2512_23756.operatorNorm`: Euclidean operator norm of a real square matrix
  (`main.tex:87-92`).

## Main results

* `Papers.arxiv_2512_23756.markov_inequality`: Markov's inequality (`main.tex:71-76`).
* `Papers.arxiv_2512_23756.operatorNorm_eq_sSup`: supremum characterization of the operator
  norm over the Euclidean unit sphere (`main.tex:90`).
* `Papers.arxiv_2512_23756.operatorNorm_le_of_symm_abs_quad_le`: symmetric quadratic-form
  bound for the operator norm.
* `Papers.arxiv_2512_23756.hanson_wright_moment_bound` and
  `Papers.arxiv_2512_23756.hanson_wright_inequality`: $L^t$ moment form of the Hanson–Wright
  inequality for independent Rademacher vectors (`thm:hanson-wright`, `main.tex:96-102`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2512_23756

/-! ### Markov's inequality -/

/-- **Markov's inequality** (`main.tex:71-76`): for a nonnegative integrable random variable `X`
and `a > 0`, `P(X ≥ a) ≤ E[X] / a`. -/
theorem markov_inequality {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX_nonneg : 0 ≤ᵐ[P] X) (hX_int : Integrable X P)
    {a : ℝ} (ha : 0 < a) :
    P.real {ω | a ≤ X ω} ≤ (∫ ω, X ω ∂P) / a := by
  rw [le_div_iff₀ ha, mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg hX_nonneg hX_int a

/-! ### Matrix Frobenius norm and operator norm -/

/-- The **Frobenius norm** of a real square matrix (`main.tex:79-84`):
`‖A‖_F = √(∑ i, ∑ j, |A i j| ^ 2)`. -/
def frobeniusNorm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, |A i j| ^ 2)

/-- The Frobenius norm is nonnegative. -/
theorem frobeniusNorm_nonneg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    0 ≤ frobeniusNorm A :=
  Real.sqrt_nonneg _

/-- The squared Frobenius norm equals the sum of squared entries. -/
theorem frobeniusNorm_sq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    frobeniusNorm A ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  have hnonneg : 0 ≤ ∑ i : ι, ∑ j : ι, |A i j| ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [frobeniusNorm, Real.sq_sqrt hnonneg]
  simp only [sq_abs]

/-- `frobeniusNorm` agrees with Mathlib's `Matrix.Norms.Frobenius` norm. -/
theorem frobeniusNorm_eq_norm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    open scoped Matrix.Norms.Frobenius in
    frobeniusNorm A = ‖A‖ := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobeniusNorm, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, ← Real.rpow_natCast]
  norm_num

/-- A nonzero matrix has strictly positive Frobenius norm. -/
theorem frobeniusNorm_pos_of_ne_zero {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} (hA : A ≠ 0) :
    0 < frobeniusNorm A := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobeniusNorm_eq_norm]
  exact norm_pos_iff.mpr hA

/-- The **Euclidean operator norm** of a real square matrix (`main.tex:87-92`), defined via
Mathlib's canonical `Matrix.Norms.L2Operator` norm. -/
def operatorNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) : ℝ :=
  open scoped Matrix.Norms.L2Operator in ‖A‖

/-- The operator norm is nonnegative. -/
theorem operatorNorm_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    0 ≤ operatorNorm A := by
  open scoped Matrix.Norms.L2Operator in
  exact norm_nonneg A

/-- `operatorNorm` agrees with Mathlib's `Matrix.Norms.L2Operator` norm. -/
theorem operatorNorm_eq_l2_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    open scoped Matrix.Norms.L2Operator in
    operatorNorm A = ‖A‖ := by
  unfold operatorNorm; rfl

/-- Supremum characterization of the operator norm over the unit sphere (`main.tex:90`):
`‖A‖_2 = sup_{‖x‖_2 = 1} ‖A x‖_2`. -/
theorem operatorNorm_eq_sSup {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    operatorNorm A =
      sSup ((fun x : EuclideanSpace ℝ ι ↦ ‖Matrix.toEuclideanLin A x‖) '' Metric.sphere 0 1) := by
  open scoped Matrix.Norms.L2Operator in
  rw [operatorNorm, ← Matrix.l2_opNorm_toEuclideanCLM, ← ContinuousLinearMap.sSup_sphere_eq_norm]
  rfl

/-- Submultiplicativity for matrix-vector multiplication in Euclidean norm. -/
theorem norm_toEuclideanLin_le_operatorNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    ‖Matrix.toEuclideanLin A x‖ ≤ operatorNorm A * ‖x‖ := by
  open scoped Matrix.Norms.L2Operator in
  have h := (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm x
  rw [Matrix.l2_opNorm_toEuclideanCLM, ← operatorNorm_eq_l2_opNorm] at h
  exact h

/-- A nonzero matrix has strictly positive operator norm. -/
theorem operatorNorm_pos_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A ≠ 0) :
    0 < operatorNorm A := by
  open scoped Matrix.Norms.L2Operator in
  rw [operatorNorm_eq_l2_opNorm]
  exact norm_pos_iff.mpr hA

/-- Polarization bound for symmetric real matrices: if `|xᵀ A x| ≤ C ‖x‖₂²` for all `x`,
then `‖A‖₂ ≤ C`. -/
theorem operatorNorm_le_of_symm_abs_quad_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) {C : ℝ} (hC : 0 ≤ C)
    (hquad : ∀ x : ι → ℝ, |x ⬝ᵥ A *ᵥ x| ≤ C * ∑ i, x i ^ 2) :
    operatorNorm A ≤ C := by
  open scoped Matrix.Norms.L2Operator in
  rw [operatorNorm, ← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  set T := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  by_cases hTx : T x = 0
  · rw [hTx, norm_zero]
    positivity
  have hTx_pos : 0 < ‖T x‖ := norm_pos_iff.mpr hTx
  have hx_pos : 0 < ‖x‖ := by
    by_contra hx0
    have hx_eq : x = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hx0) (norm_nonneg x))
    exact hTx (by simp [hx_eq])
  set y : EuclideanSpace ℝ ι := (‖x‖ / ‖T x‖) • T x
  have hy_norm : ‖y‖ = ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hTx_pos.ne']
  have hsymm (u v : EuclideanSpace ℝ ι) : ⟪u, T v⟫ = ⟪v, T u⟫ := by
    rw [Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM,
      Matrix.dotProduct_mulVec, dotProduct_comm,
      ← Matrix.mulVec_transpose, hA.eq]
  have hpol : 4 * ⟪y, T x⟫ = ⟪x + y, T (x + y)⟫ - ⟪x - y, T (x - y)⟫ := by
    rw [map_add, map_sub, inner_add_left, inner_add_right, inner_add_right,
      inner_sub_left, inner_sub_right, inner_sub_right, hsymm x y]
    ring
  have hbound (z : EuclideanSpace ℝ ι) : |⟪z, T z⟫| ≤ C * ‖z‖ ^ 2 := by
    rw [Matrix.inner_toEuclideanCLM, EuclideanSpace.real_norm_sq_eq]
    exact hquad z.ofLp
  have hpar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) :=
    parallelogram_law_with_norm ℝ x y
  have hinner_y : ⟪y, T x⟫ = ‖x‖ * ‖T x‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hTx_pos.ne']
  have h4 : 4 * (‖x‖ * ‖T x‖) ≤ 4 * (C * ‖x‖ ^ 2) := by
    calc 4 * (‖x‖ * ‖T x‖)
        = 4 * ⟪y, T x⟫ := by rw [hinner_y]
      _ = ⟪x + y, T (x + y)⟫ - ⟪x - y, T (x - y)⟫ := hpol
      _ ≤ |⟪x + y, T (x + y)⟫| + |⟪x - y, T (x - y)⟫| := by
          linarith [le_abs_self ⟪x + y, T (x + y)⟫, neg_le_abs ⟪x - y, T (x - y)⟫]
      _ ≤ C * ‖x + y‖ ^ 2 + C * ‖x - y‖ ^ 2 := add_le_add (hbound _) (hbound _)
      _ = C * (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) := by ring
      _ = 4 * (C * ‖x‖ ^ 2) := by rw [hpar, hy_norm]; ring
  nlinarith

/-! ### Rademacher sub-Gaussianity and Hanson–Wright moment inequality -/

/-- The standard Rademacher distribution is `1`-sub-Gaussian. -/
theorem hasSubgaussianMGF_id_rademacherMeasure :
    HasSubgaussianMGF id 1 TauCeti.Probability.rademacherMeasure := by
  refine ⟨fun t ↦ TauCeti.Probability.integrable_exp_mul_id_rademacherMeasure t, fun t ↦ ?_⟩
  rw [TauCeti.Probability.mgf_id_rademacherMeasure, NNReal.coe_one, one_mul]
  exact Real.cosh_le_exp_half_sq t

/-- Any random variable distributed according to `rademacherMeasure` is `1`-sub-Gaussian. -/
theorem hasSubgaussianMGF_of_hasLaw_rademacherMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X TauCeti.Probability.rademacherMeasure P) :
    HasSubgaussianMGF X 1 P := by
  rw [← HasSubgaussianMGF.id_map_iff hX.aemeasurable, hX.map_eq]
  exact hasSubgaussianMGF_id_rademacherMeasure

/-- Elementary upper bound `Γ(x + 1) ≤ (3 e)^x * x^x` for all real `x ≥ 1`. -/
private theorem gamma_add_one_le {x : ℝ} (hx : 1 ≤ x) :
    Real.Gamma (x + 1) ≤ (3 * Real.exp 1) ^ x * x ^ x := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  let n : ℕ := Nat.ceil x
  have hn_pos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have : x ≤ 0 := Nat.ceil_eq_zero.mp h0
    linarith)
  have hxn : x ≤ (n : ℝ) := Nat.le_ceil x
  have hnm1_lt : ((n - 1 : ℕ) : ℝ) < x := by
    have hlt : (n : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_pos.le
    rw [Nat.cast_sub hn_pos, Nat.cast_one]
    linarith
  have hdom : ∀ u ∈ Ioi (0 : ℝ),
      Real.exp (-u) * u ^ x ≤ Real.exp (-u) * 1 + Real.exp (-u) * u ^ n := by
    intro u hu
    have hu_pos : 0 < u := hu
    have hpow : u ^ x ≤ 1 + u ^ n := by
      by_cases hu1 : u ≤ 1
      · have h1 : u ^ x ≤ 1 := Real.rpow_le_one hu_pos.le hu1 hx_pos.le
        linarith [pow_nonneg hu_pos.le n]
      · have hu1' : 1 ≤ u := le_of_not_ge hu1
        have h2 : u ^ x ≤ u ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1' hxn
        rw [Real.rpow_natCast] at h2
        linarith
    have := mul_le_mul_of_nonneg_left hpow (Real.exp_pos (-u)).le
    linarith
  have hint_x : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ x) (Ioi 0) := by
    simpa [add_sub_cancel_right] using Real.GammaIntegral_convergent (s := x + 1) (by linarith)
  have hint_0 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * (1 : ℝ)) (Ioi 0) := by
    simpa using Real.GammaIntegral_convergent (s := 1) zero_lt_one
  have hint_n : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ n) (Ioi 0) := by
    have h := Real.GammaIntegral_convergent (s := (n : ℝ) + 1) (by positivity)
    refine h.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    simp only [add_sub_cancel_right, Real.rpow_natCast]
  have hGamma_le : Real.Gamma (x + 1) ≤ 1 + (n.factorial : ℝ) := by
    rw [Real.Gamma_eq_integral (by linarith)]
    simp only [add_sub_cancel_right]
    calc ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ x
        ≤ ∫ u in Ioi (0 : ℝ), (Real.exp (-u) * 1 + Real.exp (-u) * u ^ n) :=
          setIntegral_mono_on hint_x (hint_0.add hint_n) measurableSet_Ioi hdom
      _ = (∫ u in Ioi (0 : ℝ), Real.exp (-u) * 1) +
            ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ n :=
          integral_add hint_0 hint_n
      _ = Real.Gamma 1 + Real.Gamma ((n : ℝ) + 1) := by
          congr 1
          · rw [Real.Gamma_eq_integral zero_lt_one]
            simp
          · rw [Real.Gamma_eq_integral (by positivity)]
            refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
            simp [Real.rpow_natCast]
      _ = 1 + (n.factorial : ℝ) := by
          rw [Real.Gamma_one, Real.Gamma_nat_eq_factorial]
  have hfact_le : (n.factorial : ℝ) ≤ (x + 1) * x ^ x := by
    have hfac_rec : n.factorial = n * (n - 1).factorial := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, hm⟩
      rw [hm, Nat.factorial_succ]
      simp
    have hpow_fac : (n - 1).factorial ≤ (n - 1) ^ (n - 1) := Nat.factorial_le_pow (n - 1)
    have hpow_le_x : (((n - 1).factorial : ℕ) : ℝ) ≤ x ^ x := by
      calc (((n - 1).factorial : ℕ) : ℝ)
          ≤ (((n - 1) ^ (n - 1) : ℕ) : ℝ) := by exact_mod_cast hpow_fac
        _ = ((n - 1 : ℕ) : ℝ) ^ (n - 1) := by push_cast; rfl
        _ ≤ x ^ (n - 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hnm1_lt.le _
        _ = x ^ ((n - 1 : ℕ) : ℝ) := (Real.rpow_natCast x (n - 1)).symm
        _ ≤ x ^ x := Real.rpow_le_rpow_of_exponent_le hx hnm1_lt.le
    have hn_le : (n : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx_pos.le).le
    rw [hfac_rec, Nat.cast_mul]
    exact mul_le_mul hn_le hpow_le_x (Nat.cast_nonneg _) (by positivity)
  have h1_le_xx : 1 ≤ x ^ x := Real.one_le_rpow hx hx_pos.le
  have h3x : x + 2 ≤ (3 * Real.exp 1) ^ x := by
    have h3 : (3 : ℝ) ≤ 3 ^ x := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hx
    have hexp : x ≤ Real.exp 1 ^ x := by
      rw [← Real.exp_mul, one_mul]
      linarith [Real.add_one_le_exp x]
    calc x + 2 ≤ 3 * x := by linarith
      _ ≤ 3 ^ x * Real.exp 1 ^ x := mul_le_mul h3 hexp hx_pos.le (by positivity)
      _ = (3 * Real.exp 1) ^ x := (Real.mul_rpow (by positivity) (Real.exp_pos 1).le).symm
  calc Real.Gamma (x + 1)
      ≤ 1 + (x + 1) * x ^ x := by linarith
    _ ≤ (x + 2) * x ^ x := by nlinarith
    _ ≤ (3 * Real.exp 1) ^ x * x ^ x := by gcongr

/-- Integrability of `u ↦ u ^ q * exp (-b * u ^ p)` on `(0, ∞)` for `p > 0`, `q > -1`, `b > 0`. -/
private theorem integrableOn_rpow_mul_exp_neg_mul_rpow {p q b : ℝ}
    (hp : 0 < p) (hq : -1 < q) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ ↦ u ^ q * Real.exp (-b * u ^ p)) (Ioi 0) := by
  by_contra hnot
  have hzero : ∫ x in Ioi (0 : ℝ), x ^ q * Real.exp (-b * x ^ p) = 0 := integral_undef hnot
  rw [integral_rpow_mul_exp_neg_mul_rpow hp hq hb] at hzero
  have hb_pos : 0 < b ^ (-(q + 1) / p) := Real.rpow_pos_of_pos hb _
  have hG_pos : 0 < Real.Gamma ((q + 1) / p) := Real.Gamma_pos_of_pos (div_pos (by linarith) hp)
  have hpos : 0 < b ^ (-(q + 1) / p) * (1 / p) * Real.Gamma ((q + 1) / p) := by positivity
  linarith

/-- Convert a two-regime sub-exponential tail bound (such as Hanson–Wright) into an `L^t` moment
bound for all real `t ≥ 2`. -/
private theorem moment_le_of_subexponential_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P)
    {c F M : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hF : 0 < F) (hM : 0 < M)
    (htail : ∀ u : ℝ, 0 ≤ u →
      P.real {ω | u < |Y ω|} ≤ 2 * Real.exp (-c * min (u ^ 2 / F ^ 2) (u / M)))
    {t : ℝ} (ht : 2 ≤ t) :
    Integrable (fun ω ↦ |Y ω| ^ t) P ∧
      ∫ ω, |Y ω| ^ t ∂P ≤
        (6 * Real.exp 1 / c) ^ t * (max (Real.sqrt t * F) (t * M)) ^ t := by
  have ht_pos : 0 < t := by linarith
  let b1 : ℝ := c / F ^ 2
  let b2 : ℝ := c / M
  have hb1 : 0 < b1 := by positivity
  have hb2 : 0 < b2 := by positivity
  let g1 : ℝ → ℝ := fun u ↦ u ^ (t - 1) * Real.exp (-b1 * u ^ (2 : ℝ))
  let g2 : ℝ → ℝ := fun u ↦ u ^ (t - 1) * Real.exp (-b2 * u ^ (1 : ℝ))
  have hg1_int : IntegrableOn g1 (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (q := t - 1) (b := b1)
      (by norm_num) (by linarith) hb1
  have hg2_int : IntegrableOn g2 (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (q := t - 1) (b := b2)
      zero_lt_one (by linarith) hb2
  have hI1 : ∫ u in Ioi (0 : ℝ), g1 u =
      b1 ^ (-t / 2) * (1 / 2) * Real.Gamma (t / 2) := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := t - 1) (b := b1)
      (by norm_num) (by linarith) hb1
    simpa [g1, sub_add_cancel] using h
  have hI2 : ∫ u in Ioi (0 : ℝ), g2 u = b2 ^ (-t) * Real.Gamma t := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := t - 1) (b := b2)
      zero_lt_one (by linarith) hb2
    simpa [g2, sub_add_cancel] using h
  -- Layer-cake bound in `ℝ≥0∞`.
  have hlc : ∫⁻ ω, ENNReal.ofReal (|Y ω| ^ t) ∂P ≤
      ENNReal.ofReal (2 * t * ((∫ u in Ioi (0 : ℝ), g1 u) + ∫ u in Ioi (0 : ℝ), g2 u)) := by
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul P (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      hY.norm ht_pos]
    have hpt : ∀ u ∈ Ioi (0 : ℝ),
        P {ω | u < |Y ω|} * ENNReal.ofReal (u ^ (t - 1)) ≤
          ENNReal.ofReal (2 * (g1 u + g2 u)) := by
      intro u hu
      have hu0 : 0 < u := hu
      have hmeas_eq : P {ω | u < |Y ω|} = ENNReal.ofReal (P.real {ω | u < |Y ω|}) := by
        rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)]
      rw [hmeas_eq, ← ENNReal.ofReal_mul measureReal_nonneg]
      refine ENNReal.ofReal_le_ofReal ?_
      have htail_u := htail u hu0.le
      have hexp_min : Real.exp (-c * min (u ^ 2 / F ^ 2) (u / M)) ≤
          Real.exp (-b1 * u ^ (2 : ℝ)) + Real.exp (-b2 * u ^ (1 : ℝ)) := by
        rcases min_cases (u ^ 2 / F ^ 2) (u / M) with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · rw [hmin]
          have heq : -c * (u ^ 2 / F ^ 2) = -b1 * u ^ (2 : ℝ) := by
            rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
            dsimp [b1]; ring
          rw [heq]; linarith [Real.exp_pos (-b2 * u ^ (1 : ℝ))]
        · rw [hmin]
          have heq : -c * (u / M) = -b2 * u ^ (1 : ℝ) := by
            rw [Real.rpow_one]; dsimp [b2]; ring
          rw [heq]; linarith [Real.exp_pos (-b1 * u ^ (2 : ℝ))]
      have hprob_le : P.real {ω | u < |Y ω|} ≤
          2 * (Real.exp (-b1 * u ^ (2 : ℝ)) + Real.exp (-b2 * u ^ (1 : ℝ))) :=
        htail_u.trans (mul_le_mul_of_nonneg_left hexp_min zero_le_two)
      have hmul := mul_le_mul_of_nonneg_right hprob_le (Real.rpow_nonneg hu0.le (t - 1))
      dsimp [g1, g2]
      linarith
    have hle_lint : ∫⁻ u in Ioi (0 : ℝ), P {ω | u < |Y ω|} * ENNReal.ofReal (u ^ (t - 1)) ≤
        ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (2 * (g1 u + g2 u)) :=
      setLIntegral_mono_ae' measurableSet_Ioi (.of_forall hpt)
    have hg_nonneg : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ 2 * (g1 u + g2 u) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      dsimp [g1, g2]; positivity
    have hg_sum_int : IntegrableOn (fun u ↦ 2 * (g1 u + g2 u)) (Ioi 0) :=
      (hg1_int.add hg2_int).const_mul 2
    calc ENNReal.ofReal t *
            ∫⁻ u in Ioi (0 : ℝ), P {ω | u < |Y ω|} * ENNReal.ofReal (u ^ (t - 1))
        ≤ ENNReal.ofReal t * ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (2 * (g1 u + g2 u)) := by
          gcongr
      _ = ENNReal.ofReal t * ENNReal.ofReal (∫ u in Ioi (0 : ℝ), 2 * (g1 u + g2 u)) := by
          rw [ofReal_integral_eq_lintegral_ofReal hg_sum_int hg_nonneg]
      _ = ENNReal.ofReal (t * ∫ u in Ioi (0 : ℝ), 2 * (g1 u + g2 u)) :=
          (ENNReal.ofReal_mul ht_pos.le).symm
      _ = ENNReal.ofReal (2 * t * ((∫ u in Ioi (0 : ℝ), g1 u) + ∫ u in Ioi (0 : ℝ), g2 u)) := by
          rw [integral_const_mul, integral_add hg1_int hg2_int]; ring_nf
  have hY_int : Integrable (fun ω ↦ |Y ω| ^ t) P := by
    refine ⟨(hY.norm.pow_const t).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have henorm : (fun ω ↦ ‖|Y ω| ^ t‖ₑ) = fun ω ↦ ENNReal.ofReal (|Y ω| ^ t) :=
      funext fun ω ↦ Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _)
    rw [henorm]
    exact hlc.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hY_int, ?_⟩
  -- Compare each of the two Gamma terms to `(3 e / c) ^ t * max (√t F) (t M) ^ t`.
  have hsqrt_c : c ≤ Real.sqrt c := by
    rw [Real.le_sqrt hc.le hc.le]
    nlinarith
  have hinv_sqrt_c : 1 / Real.sqrt c ≤ 1 / c :=
    one_div_le_one_div_of_le hc hsqrt_c
  set B : ℝ := max (Real.sqrt t * F) (t * M)
  have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hterm1 : 2 * t * ∫ u in Ioi (0 : ℝ), g1 u ≤
      2 * (3 * Real.exp 1 / c) ^ t * B ^ t := by
    rw [hI1]
    have hgamma : t * (1 / 2) * Real.Gamma (t / 2) = Real.Gamma (t / 2 + 1) := by
      rw [Real.Gamma_add_one (by positivity)]; ring
    have hb1_rpow : b1 ^ (-t / 2) = (F / Real.sqrt c) ^ t := by
      have hb1_eq : b1 = (Real.sqrt c / F) ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, div_pow, Real.sq_sqrt hc.le]
      rw [hb1_eq, ← Real.rpow_mul (by positivity)]
      have hexp : (2 : ℝ) * (-t / 2) = -t := by ring
      rw [hexp, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    have hGam_le := gamma_add_one_le (x := t / 2) (by linarith)
    have h3e_le : (3 * Real.exp 1) ^ (t / 2) ≤ (3 * Real.exp 1) ^ t := by
      have hbase : 1 ≤ 3 * Real.exp 1 := by linarith [Real.one_le_exp (zero_le_one : (0 : ℝ) ≤ 1)]
      exact Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
    have hthalf_le : (t / 2) ^ (t / 2) ≤ Real.sqrt t ^ t := by
      have hsq : Real.sqrt t ^ t = t ^ (t / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht_pos.le]; congr 1; ring
      rw [hsq]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    have hGam_t : Real.Gamma (t / 2 + 1) ≤ (3 * Real.exp 1) ^ t * Real.sqrt t ^ t :=
      hGam_le.trans (mul_le_mul h3e_le hthalf_le (by positivity) (by positivity))
    have hF_le : F / Real.sqrt c ≤ F / c := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv_sqrt_c hF.le
    calc 2 * t * (b1 ^ (-t / 2) * (1 / 2) * Real.Gamma (t / 2))
        = 2 * b1 ^ (-t / 2) * (t * (1 / 2) * Real.Gamma (t / 2)) := by ring
      _ = 2 * (F / Real.sqrt c) ^ t * Real.Gamma (t / 2 + 1) := by rw [hb1_rpow, hgamma]
      _ ≤ 2 * (F / c) ^ t * ((3 * Real.exp 1) ^ t * Real.sqrt t ^ t) := by
          gcongr
      _ = 2 * (3 * Real.exp 1 / c) ^ t * (Real.sqrt t * F) ^ t := by
          rw [Real.div_rpow hF.le hc.le, Real.div_rpow (by positivity) hc.le,
            Real.mul_rpow (Real.sqrt_nonneg t) hF.le]
          ring
      _ ≤ 2 * (3 * Real.exp 1 / c) ^ t * B ^ t := by
          gcongr
          exact le_max_left _ _
  have hterm2 : 2 * t * ∫ u in Ioi (0 : ℝ), g2 u ≤
      2 * (3 * Real.exp 1 / c) ^ t * B ^ t := by
    rw [hI2]
    have hgamma : t * Real.Gamma t = Real.Gamma (t + 1) := (Real.Gamma_add_one ht_pos.ne').symm
    have hb2_rpow : b2 ^ (-t) = (M / c) ^ t := by
      rw [Real.rpow_neg hb2.le, ← Real.inv_rpow hb2.le]; dsimp [b2]; rw [inv_div]
    have hGam_le := gamma_add_one_le (x := t) (by linarith)
    calc 2 * t * (b2 ^ (-t) * Real.Gamma t)
        = 2 * (M / c) ^ t * Real.Gamma (t + 1) := by rw [← hgamma, ← hb2_rpow]; ring
      _ ≤ 2 * (M / c) ^ t * ((3 * Real.exp 1) ^ t * t ^ t) := by gcongr
      _ = 2 * (3 * Real.exp 1 / c) ^ t * (t * M) ^ t := by
          rw [Real.div_rpow hM.le hc.le, Real.div_rpow (by positivity) hc.le,
            Real.mul_rpow ht_pos.le hM.le]
          ring
      _ ≤ 2 * (3 * Real.exp 1 / c) ^ t * B ^ t := by
          gcongr
          exact le_max_right _ _
  have hfour_le : (4 : ℝ) ≤ (2 : ℝ) ^ t := by
    have h2 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h2]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ht
  have hint_le : ∫ ω, |Y ω| ^ t ∂P ≤
      2 * t * ((∫ u in Ioi (0 : ℝ), g1 u) + ∫ u in Ioi (0 : ℝ), g2 u) := by
    have hnonneg_rhs :
        0 ≤ 2 * t * ((∫ u in Ioi (0 : ℝ), g1 u) + ∫ u in Ioi (0 : ℝ), g2 u) := by
      have hi1 : 0 ≤ ∫ u in Ioi (0 : ℝ), g1 u :=
        setIntegral_nonneg measurableSet_Ioi fun u hu ↦ by
          have : 0 < u := hu; dsimp [g1]; positivity
      have hi2 : 0 ≤ ∫ u in Ioi (0 : ℝ), g2 u :=
        setIntegral_nonneg measurableSet_Ioi fun u hu ↦ by
          have : 0 < u := hu; dsimp [g2]; positivity
      positivity
    rw [← ENNReal.ofReal_le_ofReal_iff hnonneg_rhs,
      ofReal_integral_eq_lintegral_ofReal hY_int
        (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    exact hlc
  calc ∫ ω, |Y ω| ^ t ∂P
      ≤ 2 * t * (∫ u in Ioi (0 : ℝ), g1 u) + 2 * t * (∫ u in Ioi (0 : ℝ), g2 u) := by
        linarith
    _ ≤ 4 * (3 * Real.exp 1 / c) ^ t * B ^ t := by linarith
    _ ≤ (2 : ℝ) ^ t * (3 * Real.exp 1 / c) ^ t * B ^ t := by gcongr
    _ = (6 * Real.exp 1 / c) ^ t * B ^ t := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        congr 2; ring

/-- **Hanson–Wright moment inequality** (polymorphic index version, generalizing
`thm:hanson-wright`, `main.tex:96-102`): there is a universal constant `C > 0` such that for
any finite family of independent Rademacher random variables `z`, any real square matrix `B`,
and every real `t ≥ 2`,
`E[|zᵀ B z - E[zᵀ B z]|^t] ≤ C^t * max(√t ‖B‖_F, t ‖B‖_2)^t`. -/
theorem hanson_wright_moment_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
        {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {z : ι → Ω → ℝ}, iIndepFun z P →
        (∀ i, HasLaw (z i) TauCeti.Probability.rademacherMeasure P) →
        ∀ (B : Matrix ι ι ℝ) {t : ℝ}, 2 ≤ t →
          Integrable (fun ω ↦ |(fun i ↦ z i ω) ⬝ᵥ B *ᵥ (fun i ↦ z i ω) -
            ∫ ω', (fun i ↦ z i ω') ⬝ᵥ B *ᵥ (fun i ↦ z i ω') ∂P| ^ t) P ∧
          ∫ ω, |(fun i ↦ z i ω) ⬝ᵥ B *ᵥ (fun i ↦ z i ω) -
            ∫ ω', (fun i ↦ z i ω') ⬝ᵥ B *ᵥ (fun i ↦ z i ω') ∂P| ^ t ∂P ≤
              C ^ t * (max (Real.sqrt t * frobeniusNorm B) (t * operatorNorm B)) ^ t := by
  refine ⟨6 * Real.exp 1 / (1 / 3200 : ℝ), by positivity, ?_⟩
  intro ι _ _ Ω _ P _ z hindep hlaw B t ht
  by_cases hB : B = 0
  · subst hB
    have hzero : (fun ω ↦ |(fun i ↦ z i ω) ⬝ᵥ (0 : Matrix ι ι ℝ) *ᵥ (fun i ↦ z i ω) -
        ∫ ω', (fun i ↦ z i ω') ⬝ᵥ (0 : Matrix ι ι ℝ) *ᵥ (fun i ↦ z i ω') ∂P| ^ t) =
        fun _ ↦ (0 : ℝ) := by
      funext ω
      simp [Real.zero_rpow (by linarith : t ≠ 0)]
    rw [hzero]
    refine ⟨integrable_zero _ _ _, ?_⟩
    rw [integral_zero]
    have hmax_nn : 0 ≤ max (Real.sqrt t * frobeniusNorm (0 : Matrix ι ι ℝ))
        (t * operatorNorm (0 : Matrix ι ι ℝ)) :=
      le_trans (mul_nonneg (by linarith) (operatorNorm_nonneg _)) (le_max_right _ _)
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hmax_nn _)
  have hsub : ∀ i, HasSubgaussianMGF (z i) 1 P :=
    fun i ↦ hasSubgaussianMGF_of_hasLaw_rademacherMeasure (hlaw i)
  have hF_pos : 0 < frobeniusNorm B := frobeniusNorm_pos_of_ne_zero hB
  have hM_pos : 0 < operatorNorm B := operatorNorm_pos_of_ne_zero hB
  let Y : Ω → ℝ := fun ω ↦ (fun i ↦ z i ω) ⬝ᵥ B *ᵥ (fun i ↦ z i ω) -
    ∫ ω', (fun i ↦ z i ω') ⬝ᵥ B *ᵥ (fun i ↦ z i ω') ∂P
  have hY_meas : AEMeasurable Y P := by
    have hquad : AEMeasurable (fun ω ↦ (fun i ↦ z i ω) ⬝ᵥ B *ᵥ (fun i ↦ z i ω)) P := by
      simp only [dotProduct, Matrix.mulVec]
      refine Finset.aemeasurable_fun_sum _ fun i _ ↦ (hlaw i).aemeasurable.mul ?_
      refine Finset.aemeasurable_fun_sum _ fun j _ ↦ aemeasurable_const.mul (hlaw j).aemeasurable
    exact hquad.sub aemeasurable_const
  have htail : ∀ u : ℝ, 0 ≤ u →
      P.real {ω | u < |Y ω|} ≤
        2 * Real.exp (-(1 / 3200 : ℝ) *
          min (u ^ 2 / frobeniusNorm B ^ 2) (u / operatorNorm B)) := by
    intro u hu
    have hhw := hindep.measureReal_abs_dotProduct_mulVec_sub_integral_gt_le hsub B hu
    simpa only [Y, NNReal.coe_one, one_pow, one_mul, frobeniusNorm_sq,
      operatorNorm_eq_l2_opNorm] using hhw
  exact moment_le_of_subexponential_tail hY_meas (by norm_num) (by norm_num)
    hF_pos hM_pos htail ht

/-- **Hanson–Wright Inequality** (`thm:hanson-wright`, `main.tex:96-102`):
for a vector `z` of `n` i.i.d. Rademacher random variables, any real `n × n` matrix `B`
(in particular any symmetric matrix), and every `t ≥ 2`,
`E[|zᵀ B z - E[zᵀ B z]|^t] ≤ C^t * max(√t ‖B‖_F, t ‖B‖_2)^t`. -/
theorem hanson_wright_inequality :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {z : Fin n → Ω → ℝ}, iIndepFun z P →
        (∀ i, HasLaw (z i) TauCeti.Probability.rademacherMeasure P) →
        ∀ (B : Matrix (Fin n) (Fin n) ℝ) {t : ℝ}, 2 ≤ t →
          ∫ ω, |(fun i ↦ z i ω) ⬝ᵥ B *ᵥ (fun i ↦ z i ω) -
            ∫ ω', (fun i ↦ z i ω') ⬝ᵥ B *ᵥ (fun i ↦ z i ω') ∂P| ^ t ∂P ≤
              C ^ t * (max (Real.sqrt t * frobeniusNorm B) (t * operatorNorm B)) ^ t := by
  obtain ⟨C, hC, hbound⟩ := hanson_wright_moment_bound
  exact ⟨C, hC, fun {n} {Ω} _ {P} _ {z} hindep hlaw B {t} ht ↦ (hbound hindep hlaw B ht).2⟩

end Papers.arxiv_2512_23756
