module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. V. Ivanov, "An etude on a
   renormalization", arXiv:2504.12818, https://arxiv.org/abs/2504.12818, DOI:
   https://doi.org/10.1142/S0219025725500092. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12818.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import TauCeti.Order.Partition.Pairing

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Combinatorics.Enumerative.PerfectMatching.Pairing

/-!
# Diagrammatic Technique and Wick Contraction Operators

Section 3 ("Physical approach", Examples 3–7, Definitions 9–11, Lemma 5) of A. V. Ivanov's
*An etude on a renormalization* (`arXiv:2504.12818`): Gaussian identities, diagrammatic
propagators/cycles, pair partitions, Wick operators `ℍ` and `ℍ₁`, and the binomial tadpole
decomposition.

## Source correspondence

- `34_eng.tex:438-458`: `coordLaplacian`,
  `integral_exp_linear_gaussian`, `iteratedDeriv_exp_quarter_sq_zero`,
  `integral_gaussian_std_even_pow`, `integral_actionNormSq_pow_eq_laplacian_exp`,
  `hasSum_binomial_half_neg_one_sub_I_mul`, `hasSum_integral_gaussian_std_even_pow`.
- `34_eng.tex:464-502`:
  `propagator`, `diagramQuad`, `cycleNext`, `cycleDiagramVal`, small-cycle identities.
- `34_eng.tex:506-563` &
  `\label{34-f-19}`: `allPairings`, `hasTadpole`, `allNoTadpolePairings`,
  `pairingDiagramVal_eq_prod_cycle`, `wickOp`, `wickOpNoTadpole`,
  `wickOp_X_pow_eq_sum_wickOpNoTadpole`, and evaluations on `X`, `X^2`, `X^3`.

## Formalization Notes

In `34_eng.tex:446`, the generating exponential reads `b_j` instead of
`β_j`; corrected in `integral_exp_linear_gaussian`, `integral_actionNormSq_pow_eq_laplacian_exp`.
-/

public section

namespace Papers.arxiv_2504_12818

open MeasureTheory Filter Topology Real Complex Finset
open scoped BigOperators Nat

/-! ## Multi-dimensional Gaussian moments and binomial series -/

/-- Coordinate Laplacian `(∑ i, ∂²/∂c_i²) f` on functions `f : (Fin n → ℝ) → ℝ`. -/
noncomputable def coordLaplacian {n : ℕ} (f : (Fin n → ℝ) → ℝ) (c : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, iteratedDeriv 2 (fun t : ℝ ↦ f (Function.update c i t)) (c i)
lemma coordLaplacian_def {n : ℕ} (f : (Fin n → ℝ) → ℝ) : coordLaplacian f = fun c ↦
    ∑ i : Fin n, iteratedDeriv 2 (fun t : ℝ ↦ f (Function.update c i t)) (c i) := by rfl
@[simp] lemma coordLaplacian_apply {n : ℕ} (f : (Fin n → ℝ) → ℝ) (c : Fin n → ℝ) :
    coordLaplacian f c =
      ∑ i : Fin n, iteratedDeriv 2 (fun t : ℝ ↦ f (Function.update c i t)) (c i) := by rfl

private lemma toNNReal_two_mul_inv {βj : ℝ} (hβ : 0 < βj) :
    ((Real.toNNReal (2 * βj)⁻¹ : NNReal) : ℝ) = (2 * βj)⁻¹ ∧ Real.toNNReal (2 * βj)⁻¹ ≠ 0 :=
  have hc := Real.coe_toNNReal (2 * βj)⁻¹ (by positivity)
  ⟨hc, NNReal.coe_ne_zero.mp (by rw [hc]; positivity)⟩
private lemma gaussianPDFReal_eq_std {βj : ℝ} (hβ : 0 < βj) (x : ℝ) :
    ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (2 * βj)⁻¹) x =
      (Real.sqrt (Real.pi / βj))⁻¹ * Real.exp (-βj * x ^ 2) := by
  simp only [ProbabilityTheory.gaussianPDFReal_def, sub_zero, (toNNReal_two_mul_inv hβ).1]
  rw [show 2 * Real.pi * (2 * βj)⁻¹ = Real.pi / βj by field_simp [hβ.ne'],
    show -x ^ 2 / (2 * (2 * βj)⁻¹) = -βj * x ^ 2 by field_simp [hβ.ne']]
private lemma mgf_gaussianCoordMeasure {βj : ℝ} (hβ : 0 < βj) :
    ProbabilityTheory.mgf id (gaussianCoordMeasure βj) = fun t ↦ Real.exp (t ^ 2 / (4 * βj)) :=
  funext fun _ ↦ by rw [gaussianCoordMeasure_def, ProbabilityTheory.mgf_id_gaussianReal,
    (toNNReal_two_mul_inv hβ).1]; exact congrArg Real.exp (by ring)

/-- Multi-dimensional Gaussian generating integral with linear source `c`. -/
theorem integral_exp_linear_gaussian {n : ℕ} {β : ℕ → ℝ} (hβ : ∀ j : Fin n, 0 < β j.1)
    (c : Fin n → ℝ) :
    ∫ a : Fin n → ℝ, (∏ j : Fin n, (Real.sqrt (Real.pi / β j.1))⁻¹) *
        Real.exp (-∑ j : Fin n, β j.1 * (a j) ^ 2 + ∑ j : Fin n, c j * a j) =
      Real.exp (1 / 4 * ∑ j : Fin n, (c j) ^ 2 / β j.1) := by
  have h1d (j : Fin n) : ∫ x : ℝ, (Real.sqrt (Real.pi / β j.1))⁻¹ *
      Real.exp (-β j.1 * x ^ 2 + c j * x) = Real.exp ((c j) ^ 2 / (4 * β j.1)) := by
    rw [← congrFun (mgf_gaussianCoordMeasure (hβ j)) (c j), ProbabilityTheory.mgf,
      gaussianCoordMeasure_def, ProbabilityTheory.integral_gaussianReal_eq_integral_smul
        (toNNReal_two_mul_inv (hβ j)).2]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp only [id_eq, smul_eq_mul, gaussianPDFReal_eq_std (hβ j) x]
      rw [mul_assoc, ← Real.exp_add, mul_comm (c j)])
  have hfac (a : Fin n → ℝ) : (∏ j : Fin n, (Real.sqrt (Real.pi / β j.1))⁻¹) *
      Real.exp (-∑ j : Fin n, β j.1 * (a j) ^ 2 + ∑ j : Fin n, c j * a j) = ∏ j : Fin n,
      (Real.sqrt (Real.pi / β j.1))⁻¹ * Real.exp (-β j.1 * (a j) ^ 2 + c j * a j) := by
    rw [prod_mul_distrib, ← Real.exp_sum, ← sum_neg_distrib, ← sum_add_distrib]
    exact congrArg (_ * Real.exp ·) (sum_congr rfl fun _ _ ↦ by ring)
  simp_rw [hfac, integral_fintype_prod_volume_eq_prod (f := fun (j : Fin n) (x : ℝ) ↦
    (Real.sqrt (Real.pi / β j.1))⁻¹ * Real.exp (-β j.1 * x ^ 2 + c j * x)), h1d, ← Real.exp_sum]
  rw [mul_sum]; exact congrArg Real.exp (sum_congr rfl fun _ _ ↦ by ring)

/-- Even derivatives of `exp (t ^ 2 / 4)` at `t = 0`. -/
theorem iteratedDeriv_exp_quarter_sq_zero (k : ℕ) :
    iteratedDeriv (2 * k) (fun t : ℝ ↦ Real.exp (t ^ 2 / 4)) 0 =
      (Nat.factorial (2 * k) : ℝ) / ((Nat.factorial k : ℝ) * 2 ^ (2 * k)) := by
  have hstep (m : ℕ) : iteratedDeriv (m + 2) (fun t : ℝ ↦ Real.exp (t ^ 2 / 4)) 0 =
      ((m + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ * iteratedDeriv m (fun t : ℝ ↦ Real.exp (t ^ 2 / 4)) 0 := by
    have hd : deriv (fun t : ℝ ↦ Real.exp (t ^ 2 / 4)) =
        (fun t ↦ (2 : ℝ)⁻¹ * t) * fun t ↦ Real.exp (t ^ 2 / 4) := funext fun t ↦ by
      rw [(((hasDerivAt_pow 2 t).div_const 4).exp).deriv]; simp; ring
    have hid (i) : iteratedDeriv i (fun t : ℝ ↦ (2 : ℝ)⁻¹ * t) 0 =
        if i = 1 then (2 : ℝ)⁻¹ else 0 := by
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_id_zero]; split_ifs <;> simp
    rw [iteratedDeriv_succ', hd, iteratedDeriv_mul (by fun_prop) (by fun_prop), sum_eq_single 1
      (fun _ _ hi ↦ by simp [hid, hi]) (fun h ↦ absurd (mem_range.mpr (by omega)) h)]; simp [hid]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, hstep, ih, show (2 : ℝ) ^ (2 * k + 2) =
      4 * 2 ^ (2 * k) by ring, Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (2 * k),
      Nat.factorial_succ k]; push_cast; field_simp; ring

private lemma integrable_gaussian_mul_pow {βj : ℝ} (hβ : 0 < βj) (m : ℕ) :
    Integrable (fun x : ℝ ↦ (Real.sqrt (Real.pi / βj))⁻¹ * Real.exp (-βj * x ^ 2) * x ^ m) := by
  have hint : Integrable (fun x : ℝ ↦ x ^ m) (gaussianCoordMeasure βj) := by
    rcases eq_or_ne m 0 with rfl | hm; · simp
    exact ((gaussianCoordMeasure_def βj ▸ ProbabilityTheory.memLp_id_gaussianReal m
      ).integrable_norm_pow (Nat.cast_ne_zero.mpr hm)).mono'
      (continuous_pow m).aestronglyMeasurable (Eventually.of_forall fun _ ↦ by simp)
  rw [gaussianCoordMeasure_def, ProbabilityTheory.gaussianReal_of_var_ne_zero _
    (toNNReal_two_mul_inv hβ).2, integrable_withDensity_iff
    (ProbabilityTheory.measurable_gaussianPDF 0 _)
    (Eventually.of_forall fun _ ↦ ProbabilityTheory.gaussianPDF_lt_top)] at hint
  exact hint.congr (Eventually.of_forall fun x ↦ by
    dsimp only; rw [ProbabilityTheory.toReal_gaussianPDF, gaussianPDFReal_eq_std hβ x]; ring)
private lemma integral_gaussian_mul_pow_two_mul {βj : ℝ} (hβ : 0 < βj) (k : ℕ) :
    ∫ x : ℝ, (Real.sqrt (Real.pi / βj))⁻¹ * Real.exp (-βj * x ^ 2) * x ^ (2 * k) =
      iteratedDeriv (2 * k) (fun t : ℝ ↦ Real.exp (t ^ 2 / (4 * βj))) 0 := by
  have hid := ProbabilityTheory.iteratedDeriv_mgf_zero (by simp [gaussianCoordMeasure_def,
    ProbabilityTheory.integrableExpSet_id_gaussianReal] : (0 : ℝ) ∈ interior
      (ProbabilityTheory.integrableExpSet id (gaussianCoordMeasure βj))) (2 * k)
  rw [mgf_gaussianCoordMeasure hβ, gaussianCoordMeasure_def] at hid
  rw [hid, ProbabilityTheory.integral_gaussianReal_eq_integral_smul (toNNReal_two_mul_inv hβ).2]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    simp only [Pi.pow_apply, id_eq, smul_eq_mul]; rw [gaussianPDFReal_eq_std hβ x, mul_comm])
/-- 1D Gaussian even moment identity. -/
theorem integral_gaussian_std_even_pow (k : ℕ) :
    ∫ t : ℝ, (Real.sqrt Real.pi)⁻¹ * Real.exp (-t ^ 2) * t ^ (2 * k) =
      (Nat.factorial (2 * k) : ℝ) / ((Nat.factorial k : ℝ) * 2 ^ (2 * k)) := by
  simpa [div_one, one_mul, mul_one, neg_mul, iteratedDeriv_exp_quarter_sq_zero] using
    integral_gaussian_mul_pow_two_mul zero_lt_one k

private def finSnocEquiv {k : ℕ} (α : Type*) : (Fin k → α) × α ≃ (Fin (k + 1) → α) :=
  ⟨fun p ↦ Fin.snoc (α := fun _ ↦ α) p.1 p.2, fun g ↦ (Fin.init g, g (Fin.last k)),
    fun ⟨_, _⟩ ↦ by ext m <;> simp [Fin.init_snoc], Fin.snoc_init_self⟩
private lemma iterate_coordLaplacian_prod {n : ℕ} (h : Fin n → ℝ → ℝ)
    (hh : ∀ j, ContDiff ℝ ⊤ (h j)) (k : ℕ) (c : Fin n → ℝ) :
    (coordLaplacian^[k] (fun c : Fin n → ℝ ↦ ∏ j : Fin n, h j (c j))) c = ∑ f : Fin k → Fin n,
      ∏ j : Fin n, iteratedDeriv (2 * #{m : Fin k | f m = j}) (h j) (c j) := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    let df (f : Fin k → Fin n) (j : Fin n) := iteratedDeriv (2 * #{m : Fin k | f m = j}) (h j)
    have hprod (f : Fin k → Fin n) (i : Fin n) :
        (fun t : ℝ ↦ ∏ j, df f j (Function.update c i t j)) =
          fun t ↦ (∏ j ∈ univ.erase i, df f j (c j)) * df f i t := funext fun t ↦ by
      rw [← mul_prod_erase univ _ (mem_univ i), mul_comm, Function.update_self]
      congr 1; exact prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (ne_of_mem_erase hj)]
    rw [Function.iterate_succ_apply', funext ih, coordLaplacian_apply]
    refine Eq.trans (sum_congr rfl (g := fun i ↦ ∑ f : Fin k → Fin n,
      (∏ j ∈ univ.erase i, df f j (c j)) * iteratedDeriv 2 (df f i) (c i)) fun i _ ↦ ?_) ?_
    · have hcd (f) : ContDiff ℝ 2 (df f i) := contDiff_of_differentiable_iteratedDeriv fun r _ ↦
        by simp only [df, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]
           rw [← iteratedDeriv_eq_iterate]
           exact (hh i).differentiable_iteratedDeriv _ (WithTop.coe_lt_top _)
      rw [iteratedDeriv_fun_sum fun f _ ↦ by
        rw [hprod f i]; exact (contDiff_const.mul (hcd f)).contDiffAt]
      exact sum_congr rfl fun f _ ↦ by rw [hprod f i, iteratedDeriv_const_mul_field]
    · rw [sum_comm, ← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (finSnocEquiv (Fin n)) _ _ fun ⟨f, i⟩ ↦ ?_
      have hcard (j : Fin n) : #{m : Fin (k + 1) | finSnocEquiv (Fin n) (f, i) m = j} =
          #{m : Fin k | f m = j} + if i = j then 1 else 0 := by
        rw [card_filter, card_filter, Fin.sum_univ_castSucc]
        simp [finSnocEquiv, Fin.snoc_castSucc, Fin.snoc_last]
      conv_rhs => rw [← mul_prod_erase univ _ (mem_univ i), mul_comm]
      refine congrArg₂ (· * ·) (prod_congr rfl fun j hj ↦ by
        simp [df, hcard j, ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_mem_erase hj).symm]) ?_
      rw [hcard i, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        show 2 * (#{m | f m = i} + 1) = 2 + 2 * #{m | f m = i} by ring]
      simp [df, iteratedDeriv_eq_iterate, Function.iterate_add_apply]

/-- Multi-dimensional Gaussian moment-differentiation identity. -/
theorem integral_actionNormSq_pow_eq_laplacian_exp {n : ℕ} {β : ℕ → ℝ}
    (hβ : ∀ j : Fin n, 0 < β j.1) (k : ℕ) :
    ∫ a : Fin n → ℝ, (∏ j : Fin n, (Real.sqrt (Real.pi / β j.1))⁻¹) *
        Real.exp (-∑ j : Fin n, β j.1 * (a j) ^ 2) * (∑ j : Fin n, (a j) ^ 2) ^ k =
      (coordLaplacian^[k] (fun c : Fin n → ℝ ↦
        ∫ a : Fin n → ℝ, (∏ j : Fin n, (Real.sqrt (Real.pi / β j.1))⁻¹) *
          Real.exp (-∑ j : Fin n, β j.1 * (a j) ^ 2 + ∑ j : Fin n, c j * a j))) 0 ∧
    (coordLaplacian^[k] (fun c : Fin n → ℝ ↦
        ∫ a : Fin n → ℝ, (∏ j : Fin n, (Real.sqrt (Real.pi / β j.1))⁻¹) *
          Real.exp (-∑ j : Fin n, β j.1 * (a j) ^ 2 + ∑ j : Fin n, c j * a j))) 0 =
      (coordLaplacian^[k] (fun c : Fin n → ℝ ↦
        Real.exp (1 / 4 * ∑ j : Fin n, (c j) ^ 2 / β j.1))) 0 := by
  simp_rw [integral_exp_linear_gaussian hβ]; refine ⟨?_, trivial⟩
  rw [show (fun c : Fin n → ℝ ↦ Real.exp (1 / 4 * ∑ j : Fin n, (c j) ^ 2 / β j.1)) =
      fun c ↦ ∏ j : Fin n, Real.exp ((c j) ^ 2 / (4 * β j.1)) from funext fun _ ↦ by
        rw [← Real.exp_sum, mul_sum]; congr 1; exact sum_congr rfl fun _ _ ↦ by ring,
    iterate_coordLaplacian_prod (fun j t ↦ Real.exp (t ^ 2 / (4 * β j.1))) (fun _ ↦ by fun_prop)]
  have hpow (a : Fin n → ℝ) : (∏ j : Fin n, (Real.sqrt (Real.pi / β j.1))⁻¹) *
      Real.exp (-∑ j : Fin n, β j.1 * (a j) ^ 2) * (∑ j : Fin n, (a j) ^ 2) ^ k =
      ∑ f : Fin k → Fin n, ∏ j : Fin n, (Real.sqrt (Real.pi / β j.1))⁻¹ *
        Real.exp (-β j.1 * (a j) ^ 2) * (a j) ^ (2 * #{m : Fin k | f m = j}) := by
    rw [sum_pow', Fintype.piFinset_univ, mul_sum]; refine sum_congr rfl fun f _ ↦ ?_
    rw [← prod_fiberwise (s := univ) (g := f) (f := fun m ↦ (a (f m)) ^ 2), ← sum_neg_distrib,
      Real.exp_sum, ← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun j _ ↦ by
      rw [prod_congr rfl (fun _ hm ↦ by rw [(mem_filter.mp hm).2]), prod_const, ← pow_mul, neg_mul]
  have hint : ∀ f ∈ (univ : Finset (Fin k → Fin n)), Integrable (fun a : Fin n → ℝ ↦
      ∏ j : Fin n, (Real.sqrt (Real.pi / β j.1))⁻¹ * Real.exp (-β j.1 * (a j) ^ 2) *
        (a j) ^ (2 * #{m : Fin k | f m = j})) := fun _ _ ↦
    Integrable.fintype_prod fun j ↦ integrable_gaussian_mul_pow (hβ j) _
  simp_rw [hpow]; rw [MeasureTheory.integral_finsetSum univ hint]
  refine sum_congr rfl fun f _ ↦ (integral_fintype_prod_volume_eq_prod (f := fun j x ↦
    (Real.sqrt (Real.pi / β j.1))⁻¹ * Real.exp (-β j.1 * x ^ 2) *
      x ^ (2 * #{m : Fin k | f m = j}))).trans ?_
  exact prod_congr rfl fun j _ ↦ integral_gaussian_mul_pow_two_mul (hβ j) _

/-- Binomial power series for `(1 - i s) ^ (-1 / 2)` when `|s| < 1`. -/
theorem hasSum_binomial_half_neg_one_sub_I_mul {s : ℝ} (hs : |s| < 1) :
    HasSum (fun k : ℕ ↦ (Complex.I * (s : ℂ)) ^ k / (Nat.factorial k : ℂ) *
        ((Nat.factorial (2 * k) : ℂ) / ((Nat.factorial k : ℂ) * 2 ^ (2 * k))))
      ((1 - Complex.I * (s : ℂ)) ^ (-(1 : ℂ) / 2)) := by
  have hk (m : ℕ) : (Nat.factorial m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hchoose (k : ℕ) : Ring.choose (-(1 : ℂ) / 2) k = (-1 : ℂ) ^ k *
      (Nat.factorial (2 * k) : ℂ) / ((Nat.factorial k : ℂ) ^ 2 * 2 ^ (2 * k)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := Ring.descPochhammer_eq_factorial_smul_choose (-(1 : ℂ) / 2) (k + 1)
      simp only [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
        Polynomial.smeval_X, Polynomial.smeval_natCast,
        Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul, Nat.factorial_succ] at h
      refine mul_left_cancel₀ (hk (k + 1)) ?_; rw [Nat.factorial_succ]; push_cast at h ⊢
      rw [← h, ih, show 2 * (k + 1) = 2 * k + 2 by ring, Nat.factorial_succ (2 * k + 1),
        Nat.factorial_succ (2 * k)]; push_cast; rw [pow_add]
      field_simp [hk k, Nat.cast_add_one_ne_zero k]; ring
  have hy : -(Complex.I * (s : ℂ)) ∈ Metric.eball (0 : ℂ) 1 := by
    simpa [Metric.mem_eball, Real.eNorm_eq_ofReal_abs, eNorm_eq_nnNorm, ENNReal.ofReal_lt_one]
  have hsum := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := -(1 : ℂ) / 2)).hasSum hy
  simp only [binomialSeries_apply, smul_eq_mul, List.prod_ofFn, prod_const, card_fin,
    zero_add] at hsum; rw [sub_eq_add_neg]
  refine hsum.congr_fun fun k ↦ ?_; rw [hchoose k, neg_pow (I * (s : ℂ)) k]; field_simp [hk k]
  rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num

/-- Convergent 1D Gaussian moment series matching `(1 - i s) ^ (-1 / 2)` for `|s| < 1`. -/
theorem hasSum_integral_gaussian_std_even_pow {s : ℝ} (hs : |s| < 1) :
    HasSum (fun k : ℕ ↦ (Complex.I * (s : ℂ)) ^ k / (Nat.factorial k : ℂ) *
        ((∫ t : ℝ, (Real.sqrt Real.pi)⁻¹ * Real.exp (-t ^ 2) * t ^ (2 * k) : ℝ) : ℂ))
      ((1 - Complex.I * (s : ℂ)) ^ (-(1 : ℂ) / 2)) :=
  (hasSum_binomial_half_neg_one_sub_I_mul hs).congr_fun fun k ↦ by
    rw [integral_gaussian_std_even_pow k]; push_cast; rfl

/-! ## Diagrammatic technique: propagators, quadratic forms, and cycles -/

/-- Diagrammatic propagator `δ_{ij} u_i / 2`. -/
noncomputable def propagator (u : ℕ → ℝ) (i j : ℕ) : ℝ := if i = j then u i / 2 else 0
lemma propagator_def (u : ℕ → ℝ) :
    propagator u = fun i j ↦ if i = j then u i / 2 else 0 := by rfl
@[simp] lemma propagator_self (u : ℕ → ℝ) (i : ℕ) : propagator u i i = u i / 2 := by
  simp [propagator]
@[simp] lemma propagator_of_ne (u : ℕ → ℝ) {i j : ℕ} (h : i ≠ j) : propagator u i j = 0 := by
  simp [propagator, h]
lemma propagator_comm (u : ℕ → ℝ) (i j : ℕ) : propagator u i j = propagator u j i := by
  by_cases h : i = j <;> simp [propagator, h, Ne.symm]
lemma propagator_invRegBeta_self (β : ℕ → ℝ) (ρ : ℝ → ℝ) (Λ : ℝ) (j : ℕ) :
    propagator (invRegBeta β ρ Λ) j j = (2 * regBeta β ρ Λ j)⁻¹ := by
  rw [propagator_self, ← regBeta_inv_eq, div_eq_mul_inv, mul_inv_rev]

/-- Quadratic contraction `∑' (i, j), a_i * propagator u i j * a_j`. -/
noncomputable def diagramQuad (u : ℕ → ℝ) (a : ℕ → ℝ) : ℝ :=
  ∑' p : ℕ × ℕ, a p.1 * propagator u p.1 p.2 * a p.2
lemma diagramQuad_def (u a : ℕ → ℝ) :
    diagramQuad u a = ∑' p : ℕ × ℕ, a p.1 * propagator u p.1 p.2 * a p.2 := by rfl
private lemma diagramQuad_off_diag (u a : ℕ → ℝ) {p : ℕ × ℕ}
    (hp : p ∉ Set.range (fun j : ℕ ↦ (j, j))) : a p.1 * propagator u p.1 p.2 * a p.2 = 0 := by
  rw [propagator_of_ne u fun h ↦ hp ⟨p.1, Prod.ext rfl h⟩, mul_zero, zero_mul]
theorem summable_diagramQuad_iff (u a : ℕ → ℝ) :
    Summable (fun p : ℕ × ℕ ↦ a p.1 * propagator u p.1 p.2 * a p.2) ↔
      Summable (fun j : ℕ ↦ (u j / 2) * (a j) ^ 2) := by
  rw [← Function.Injective.summable_iff (g := fun j : ℕ ↦ (j, j))
    (fun _ _ h ↦ (Prod.mk.inj h).1) fun _ ↦ diagramQuad_off_diag u a]
  exact summable_congr fun j ↦ by simp only [Function.comp_apply, propagator_self]; ring
theorem diagramQuad_eq_tsum (u a : ℕ → ℝ) :
    diagramQuad u a = ∑' j : ℕ, (u j / 2) * (a j) ^ 2 := by
  rw [diagramQuad_def, ← Function.Injective.tsum_eq (g := fun j : ℕ ↦ (j, j))
    (fun _ _ h ↦ (Prod.mk.inj h).1) fun _ hp ↦ by_contra fun hm ↦ hp (diagramQuad_off_diag u a hm)]
  exact tsum_congr fun j ↦ by simp only [propagator_self]; ring
theorem diagramQuad_invRegBeta_eq (β : ℕ → ℝ) (ρ : ℝ → ℝ) (Λ : ℝ) (a : ℕ → ℝ) :
    diagramQuad (invRegBeta β ρ Λ) a = ∑' j : ℕ, (2 * regBeta β ρ Λ j)⁻¹ * (a j) ^ 2 := by
  rw [diagramQuad_eq_tsum]
  exact tsum_congr fun j ↦ by rw [← propagator_invRegBeta_self β ρ Λ j, propagator_self]

/-- Cyclic successor `m + 1 mod k` on `Fin k`. -/
def cycleNext {k : ℕ} (m : Fin k) : Fin k := ⟨(m.1 + 1) % k, Nat.mod_lt _ m.pos⟩
lemma cycleNext_def {k : ℕ} (m : Fin k) :
    cycleNext m = ⟨(m.1 + 1) % k, Nat.mod_lt _ m.pos⟩ := by rfl
/-- Value of a `k`-vertex cycle diagram. -/
noncomputable def cycleDiagramVal (k : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑' j : Fin k → ℕ, ∏ m : Fin k, propagator u (j m) (j (cycleNext m))
lemma cycleDiagramVal_def (k : ℕ) (u : ℕ → ℝ) : cycleDiagramVal k u =
    ∑' j : Fin k → ℕ, ∏ m : Fin k, propagator u (j m) (j (cycleNext m)) := by rfl
private lemma cycle_prod_ne_zero_const {k : ℕ} (hk : 1 ≤ k) (u : ℕ → ℝ) (j : Fin k → ℕ)
    (hj : ∏ m : Fin k, propagator u (j m) (j (cycleNext m)) ≠ 0) (m : Fin k) :
    j m = j ⟨0, hk⟩ := by
  suffices ∀ t (ht : t < k), j ⟨t, ht⟩ = j ⟨0, hk⟩ from this m.1 m.2
  intro t; induction t with
  | zero => exact fun _ ↦ rfl
  | succ t ih =>
    intro ht
    have h0 : j ⟨t, Nat.lt_of_succ_lt ht⟩ = j (cycleNext ⟨t, Nat.lt_of_succ_lt ht⟩) :=
      by_contra fun hne ↦ prod_ne_zero_iff.mp hj _ (mem_univ _) (propagator_of_ne u hne)
    rw [show cycleNext ⟨t, _⟩ = ⟨t + 1, ht⟩ by simp [cycleNext_def, Nat.mod_eq_of_lt ht]] at h0
    exact h0.symm.trans (ih _)
theorem summable_cycleDiagramVal {k : ℕ} (hk : 1 ≤ k) {u : ℕ → ℝ}
    (hu : Summable (fun j : ℕ ↦ (u j) ^ k)) :
    Summable (fun j : Fin k → ℕ ↦ ∏ m : Fin k, propagator u (j m) (j (cycleNext m))) := by
  rw [← Function.Injective.summable_iff (g := fun (x : ℕ) (_ : Fin k) ↦ x)
    (fun _ _ h ↦ congrFun h ⟨0, hk⟩) fun j hj ↦ by_contra fun hne ↦
      hj ⟨j ⟨0, hk⟩, funext fun m ↦ (cycle_prod_ne_zero_const hk u j hne m).symm⟩]
  simpa [Function.comp_def, propagator_self, div_eq_inv_mul, mul_pow] using hu.mul_left (2 ^ k)⁻¹
/-- Closed form for a `k`-vertex cycle diagram (`1 ≤ k`): `2⁻¹ ^ k * ∑' j, (u j) ^ k`. -/
theorem cycleDiagramVal_eq {k : ℕ} (hk : 1 ≤ k) (u : ℕ → ℝ) :
    cycleDiagramVal k u = 2⁻¹ ^ k * ∑' j : ℕ, (u j) ^ k := by
  rw [cycleDiagramVal_def, ← Function.Injective.tsum_eq (g := fun (x : ℕ) (_ : Fin k) ↦ x)
    (fun _ _ h ↦ congrFun h ⟨0, hk⟩) fun j hj ↦ ⟨j ⟨0, hk⟩,
      funext fun m ↦ (cycle_prod_ne_zero_const hk u j (Function.mem_support.mp hj) m).symm⟩,
    ← tsum_mul_left]
  exact tsum_congr fun x ↦ by simp [propagator_self, div_eq_inv_mul, mul_pow]
theorem cycleDiagramVal_invRegBeta {k : ℕ} (hk : 1 ≤ k) (β : ℕ → ℝ) (ρ : ℝ → ℝ) (Λ : ℝ) :
    cycleDiagramVal k (invRegBeta β ρ Λ) = 2⁻¹ ^ k * bSum k (regBeta β ρ Λ) := by
  rw [cycleDiagramVal_eq hk, bSum_def]; simp [regBeta_inv_eq]

/-- Sum `∑' j, u j` expressed via the 1-vertex cycle diagram. -/
theorem tsum_eq_two_mul_cycleDiagramVal_one (u : ℕ → ℝ) :
    ∑' j : ℕ, u j = 2 * cycleDiagramVal 1 u := by rw [cycleDiagramVal_eq (le_refl 1)]; simp
theorem tsum_sq_eq_four_mul_cycleDiagramVal_two (u : ℕ → ℝ) :
    ∑' j : ℕ, (u j) ^ 2 = 4 * cycleDiagramVal 2 u := by rw [cycleDiagramVal_eq (by omega)]; ring
theorem tsum_cube_eq_eight_mul_cycleDiagramVal_three (u : ℕ → ℝ) :
    ∑' j : ℕ, (u j) ^ 3 = 8 * cycleDiagramVal 3 u := by rw [cycleDiagramVal_eq (by omega)]; ring
theorem bSum_one_regBeta_eq (β : ℕ → ℝ) (ρ : ℝ → ℝ) (Λ : ℝ) : bSum 1 (regBeta β ρ Λ) = 2 *
    cycleDiagramVal 1 (invRegBeta β ρ Λ) := by rw [cycleDiagramVal_invRegBeta (le_refl 1)]; ring
theorem bSum_two_regBeta_eq (β : ℕ → ℝ) (ρ : ℝ → ℝ) (Λ : ℝ) : bSum 2 (regBeta β ρ Λ) = 4 *
    cycleDiagramVal 2 (invRegBeta β ρ Λ) := by rw [cycleDiagramVal_invRegBeta (by omega)]; ring
theorem bSum_three_regBeta_eq (β : ℕ → ℝ) (ρ : ℝ → ℝ) (Λ : ℝ) : bSum 3 (regBeta β ρ Λ) = 8 *
    cycleDiagramVal 3 (invRegBeta β ρ Λ) := by rw [cycleDiagramVal_invRegBeta (by omega)]; ring

private abbrev PairPart (k : ℕ) := Finpartition (univ : Finset (Fin k × Fin 2))

/-- All pair partitions of the `2k` half-edges `Fin k × Fin 2`. -/
noncomputable def allPairings (k : ℕ) : Finset (Finpartition (univ : Finset (Fin k × Fin 2))) :=
  univ.filter Finpartition.IsPairing
lemma allPairings_def (k : ℕ) : allPairings k = univ.filter Finpartition.IsPairing := by rfl
@[simp] lemma mem_allPairings_iff {k : ℕ} {P : Finpartition (univ : Finset (Fin k × Fin 2))} :
    P ∈ allPairings k ↔ P.IsPairing := by simp [allPairings]

/-- Predicate that a pairing contains a self-loop (tadpole) at some vertex `v : Fin k`. -/
def hasTadpole {k : ℕ} (P : Finpartition (univ : Finset (Fin k × Fin 2))) : Prop :=
  ∃ v : Fin k, ({(v, (0 : Fin 2)), (v, (1 : Fin 2))} : Finset (Fin k × Fin 2)) ∈ P.parts
lemma hasTadpole_iff {k : ℕ} (P : Finpartition (univ : Finset (Fin k × Fin 2))) :
    hasTadpole P ↔ ∃ v : Fin k,
      ({(v, (0 : Fin 2)), (v, (1 : Fin 2))} : Finset (Fin k × Fin 2)) ∈ P.parts := by rfl
instance instDecidableHasTadpole {k : ℕ} (P : Finpartition (univ : Finset (Fin k × Fin 2))) :
    Decidable (hasTadpole P) := decidable_of_iff _ (hasTadpole_iff P).symm

/-- All tadpole-free pair partitions of `Fin k × Fin 2`. -/
noncomputable def allNoTadpolePairings (k : ℕ) :
    Finset (Finpartition (univ : Finset (Fin k × Fin 2))) :=
  (allPairings k).filter (fun P ↦ ¬ hasTadpole P)
lemma allNoTadpolePairings_def (k : ℕ) :
    allNoTadpolePairings k = (allPairings k).filter (fun P ↦ ¬ hasTadpole P) := by rfl
@[simp] lemma mem_allNoTadpolePairings_iff {k : ℕ}
    {P : Finpartition (univ : Finset (Fin k × Fin 2))} :
    P ∈ allNoTadpolePairings k ↔ P.IsPairing ∧ ¬ hasTadpole P := by simp [allNoTadpolePairings]

/-- Propagator factor associated with a single 2-element block `B ⊆ Fin k × Fin 2`. -/
noncomputable def blockPropagator (u : ℕ → ℝ) {k : ℕ} (B : Finset (Fin k × Fin 2))
    (idx : Fin k → ℕ) : ℝ :=
  if h : #B = 2 then propagator u (idx (card_eq_two.mp h).choose.1)
    (idx (card_eq_two.mp h).choose_spec.choose.1) else 0
lemma blockPropagator_pair (u : ℕ → ℝ) {k : ℕ} {x y : Fin k × Fin 2} (hxy : x ≠ y)
    (idx : Fin k → ℕ) : blockPropagator u {x, y} idx = propagator u (idx x.1) (idx y.1) := by
  rw [blockPropagator]; split_ifs with h; swap; · exact absurd (card_pair hxy) h
  have ⟨hs1, hs2⟩ := (card_eq_two.mp h).choose_spec.choose_spec
  have hm (z) (hz : z ∈ ({x, y} : Finset (Fin k × Fin 2))) : z = x ∨ z = y := by simpa using hz
  rcases hm _ (hs2.symm ▸ mem_insert_self _ _) with h1 | h1 <;>
    rcases hm _ (hs2.symm ▸ mem_insert_of_mem (mem_singleton_self _)) with h2 | h2
  exacts [absurd (h1.trans h2.symm) hs1, by rw [h2, h1],
    by rw [h2, h1, propagator_comm], absurd (h1.trans h2.symm) hs1]

/-- Product of propagators across all paired blocks of `P` at index assignment `idx`. -/
noncomputable def pairingPropagatorProd (u : ℕ → ℝ) {k : ℕ}
    (P : Finpartition (univ : Finset (Fin k × Fin 2))) (idx : Fin k → ℕ) : ℝ :=
  ∏ B ∈ P.parts, blockPropagator u B idx
lemma pairingPropagatorProd_def (u : ℕ → ℝ) {k : ℕ}
    (P : Finpartition (univ : Finset (Fin k × Fin 2))) (idx : Fin k → ℕ) :
    pairingPropagatorProd u P idx = ∏ B ∈ P.parts, blockPropagator u B idx := by rfl

/-- Contraction value of pairing `P` obtained by summing over all vertex index assignments. -/
noncomputable def pairingDiagramVal (u : ℕ → ℝ) {k : ℕ}
    (P : Finpartition (univ : Finset (Fin k × Fin 2))) : ℝ :=
  ∑' idx : Fin k → ℕ, pairingPropagatorProd u P idx
lemma pairingDiagramVal_def (u : ℕ → ℝ) {k : ℕ}
    (P : Finpartition (univ : Finset (Fin k × Fin 2))) :
    pairingDiagramVal u P = ∑' idx : Fin k → ℕ, pairingPropagatorProd u P idx := by rfl

private def pairingAdj {k : ℕ} (P : PairPart k) (v w : Fin k) : Prop :=
  ∃ B ∈ P.parts, (∃ a : Fin 2, (v, a) ∈ B) ∧ (∃ b : Fin 2, (w, b) ∈ B)
private def pairingSetoid {k : ℕ} (P : PairPart k) : Setoid (Fin k) :=
  ⟨Relation.EqvGen (pairingAdj P), Relation.EqvGen.is_equivalence _⟩
private noncomputable instance instDecidableRelPairingSetoid {k : ℕ} (P : PairPart k) :
    DecidableRel (pairingSetoid P).r := Classical.decRel _
private noncomputable def pairingCompPartition {k : ℕ} (P : PairPart k) :
    Finpartition (univ : Finset (Fin k)) := Finpartition.ofSetoid (pairingSetoid P)
/-- Connected vertex components of `(Fin k, P)`. -/
noncomputable def pairingComponents {k : ℕ} (P : Finpartition (univ : Finset (Fin k × Fin 2))) :
    Finset (Finset (Fin k)) := (pairingCompPartition P).parts
private def partsInComp {k : ℕ} (P : PairPart k) (C : Finset (Fin k)) :
    Finset (Finset (Fin k × Fin 2)) := P.parts.filter fun B ↦ ∃ e ∈ B, e.1 ∈ C
private lemma pairing_block_fst_mem_comp {k : ℕ} {P : PairPart k} {C : Finset (Fin k)}
    (hC : C ∈ pairingComponents P) {B : Finset (Fin k × Fin 2)} (hB : B ∈ partsInComp P C)
    {e : Fin k × Fin 2} (he : e ∈ B) : e.1 ∈ C := by
  obtain ⟨hBP, e₀, he₀, he₀C⟩ := mem_filter.mp hB
  rw [← (pairingCompPartition P).part_eq_of_mem hC he₀C]
  exact Finpartition.mem_part_ofSetoid_iff_rel.mpr (.rel _ _ ⟨B, hBP, ⟨e₀.2, he₀⟩, ⟨e.2, he⟩⟩)
private lemma biUnion_partsInComp {k : ℕ} (P : PairPart k) {C : Finset (Fin k)}
    (hC : C ∈ pairingComponents P) :
    (partsInComp P C).biUnion id = C ×ˢ (univ : Finset (Fin 2)) := ext fun e ↦ by
  simp only [mem_biUnion, id_eq, mem_product, mem_univ, and_true]
  exact ⟨fun ⟨_, hB, heB⟩ ↦ pairing_block_fst_mem_comp hC hB heB, fun heC ↦ ⟨P.part e,
    mem_filter.mpr ⟨P.part_mem.mpr (mem_univ e), e, P.mem_part (mem_univ e), heC⟩,
    P.mem_part (mem_univ e)⟩⟩
private lemma card_partsInComp {k : ℕ} {P : PairPart k} (hP : P.IsPairing) {C : Finset (Fin k)}
    (hC : C ∈ pairingComponents P) : #(partsInComp P C) = #C := by
  have hsum := (card_biUnion (s := partsInComp P C) (t := id)
    (P.disjoint.subset (filter_subset _ P.parts))).symm
  have h2 : ∑ B ∈ partsInComp P C, #(id B) = #(partsInComp P C) * 2 := by
    dsimp only [id_eq]
    rw [sum_congr rfl fun B hB ↦ Finpartition.isPairing_iff.mp hP B
      (by simp only [partsInComp, mem_filter] at hB; exact hB.1), sum_const, smul_eq_mul]
  change ∑ B ∈ partsInComp P C, #(id B) = #((partsInComp P C).biUnion id) at hsum
  rw [h2, biUnion_partsInComp P hC, card_product, card_univ, Fintype.card_fin] at hsum; omega

private lemma tsum_fin_pi_prod : ∀ {n : ℕ} (g : Fin n → ℕ → ℝ), (∀ i, Summable (g i)) →
    Summable (fun p : Fin n → ℕ ↦ ∏ i, g i (p i)) ∧
      ∑' p : Fin n → ℕ, ∏ i, g i (p i) = ∏ i, ∑' x, g i x
  | 0, _, _ => ⟨Summable.of_finite, by simp⟩
  | n + 1, g, hg => by
    obtain ⟨hs, hts⟩ := tsum_fin_pi_prod (fun i ↦ g i.castSucc) (fun i ↦ hg i.castSucc)
    have h1 := summable_norm_iff.mpr hs; have h2 := summable_norm_iff.mpr (hg (Fin.last n))
    have hpe : (fun p : (Fin n → ℕ) × ℕ ↦ ∏ i : Fin (n + 1), g i (finSnocEquiv ℕ p i)) =
        fun p ↦ (∏ i : Fin n, g i.castSucc (p.1 i)) * g (Fin.last n) p.2 := funext fun ⟨_, _⟩ ↦
      by rw [Fin.prod_univ_castSucc]; simp [finSnocEquiv, Fin.snoc_castSucc, Fin.snoc_last]
    refine ⟨(finSnocEquiv ℕ).summable_iff.mp
      (by simpa [Function.comp_def, hpe] using summable_mul_of_summable_norm h1 h2), ?_⟩
    rw [← (finSnocEquiv ℕ).tsum_eq, hpe, ← tsum_mul_tsum_of_summable_norm h1 h2, hts,
      Fin.prod_univ_castSucc]
private lemma tsum_fintype_pi_prod {ι : Type*} [Fintype ι] (g : ι → ℕ → ℝ)
    (hg : ∀ i, Summable (g i)) : Summable (fun p : ι → ℕ ↦ ∏ i : ι, g i (p i)) ∧
      ∑' p : ι → ℕ, ∏ i : ι, g i (p i) = ∏ i : ι, ∑' x : ℕ, g i x := by
  let e := Fintype.equivFin ι
  let eFn : (Fin (Fintype.card ι) → ℕ) ≃ (ι → ℕ) :=
    ⟨fun f i ↦ f (e i), fun f m ↦ f (e.symm m), fun _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩
  obtain ⟨hs, hts⟩ := tsum_fin_pi_prod (fun m ↦ g (e.symm m)) (fun m ↦ hg (e.symm m))
  have hc : (fun p ↦ ∏ i : ι, g i (eFn p i)) = fun p ↦ ∏ m, g (e.symm m) (p m) :=
    funext fun p ↦ by rw [← e.symm.prod_comp]; exact prod_congr rfl fun m _ ↦ by simp [eFn]
  refine ⟨eFn.summable_iff.mp (hc ▸ hs : Summable (fun p ↦ ∏ i : ι, g i (eFn p i))), ?_⟩
  rw [← eFn.tsum_eq]; change ∑' p, (∏ i : ι, g i (eFn p i)) = _; rw [hc, hts, ← e.symm.prod_comp]

private lemma pairing_eqvGen_exists_adj {k : ℕ} (P : PairPart k) (idx : Fin k → ℕ) :
    ∀ {v w : Fin k}, Relation.EqvGen (pairingAdj P) v w → idx v ≠ idx w →
      ∃ x y : Fin k, pairingAdj P x y ∧ idx x ≠ idx y
  | _, _, .rel a b hab, hvw => ⟨a, b, hab, hvw⟩
  | _, _, .refl _, hvw => absurd rfl hvw
  | _, _, .symm _ _ h, hvw => pairing_eqvGen_exists_adj P idx h hvw.symm
  | a, _, .trans _ m _ h₁ h₂, hvw => if ham : idx a = idx m then
      pairing_eqvGen_exists_adj P idx h₂ (ham ▸ hvw) else pairing_eqvGen_exists_adj P idx h₁ ham
private lemma pairingPropagatorProd_eq_zero_of_not_const {k : ℕ} {P : PairPart k} (hP : P.IsPairing)
    (u : ℕ → ℝ) {idx : Fin k → ℕ}
    (hnot : ¬ ∀ C ∈ pairingComponents P, ∀ v ∈ C, ∀ w ∈ C, idx v = idx w) :
    pairingPropagatorProd u P idx = 0 := by
  push Not at hnot; obtain ⟨C, hC, v, hv, w, hw, hvw⟩ := hnot
  obtain ⟨x, y, ⟨B, hBP, ⟨a, ha⟩, ⟨b, hb⟩⟩, hxy⟩ := pairing_eqvGen_exists_adj P idx
    (Finpartition.mem_part_ofSetoid_iff_rel.mp ((pairingCompPartition P).part_eq_of_mem hC hv ▸ hw))
    hvw
  have he_ne : (x, a) ≠ (y, b) := fun h ↦ hxy (congrArg (fun p : Fin k × Fin 2 ↦ idx p.1) h)
  have hB_eq : B = {(x, a), (y, b)} := (eq_of_subset_of_card_le (fun z hz ↦ by
    rcases mem_insert.mp hz with rfl | hz
    · exact ha
    · rw [mem_singleton.mp hz]; exact hb)
    (by rw [card_pair he_ne, Finpartition.isPairing_iff.mp hP B hBP])).symm
  rw [pairingPropagatorProd_def]
  exact prod_eq_zero hBP (by rw [hB_eq, blockPropagator_pair u he_ne, propagator_of_ne u hxy])

/-- Connected-component factorization of a pairing diagram. -/
theorem pairingDiagramVal_eq_prod_cycle {k : ℕ}
    {P : Finpartition (univ : Finset (Fin k × Fin 2))} (hP : P.IsPairing)
    {u : ℕ → ℝ} (hu : ∀ m : ℕ, 1 ≤ m → m ≤ k → Summable (fun j : ℕ ↦ (u j) ^ m)) :
    Summable (pairingPropagatorProd u P) ∧ pairingDiagramVal u P =
      ∏ C ∈ pairingComponents P, (2⁻¹ ^ C.card * ∑' j : ℕ, (u j) ^ C.card) := by
  let Q := pairingCompPartition P
  let lift : (pairingComponents P → ℕ) → (Fin k → ℕ) :=
    fun g v ↦ g ⟨Q.part v, Q.part_mem.mpr (mem_univ v)⟩
  have hlift_inj : Function.Injective lift := fun _ _ heq ↦ funext fun ⟨C, hC⟩ ↦ by
    obtain ⟨v, hv⟩ := Q.nonempty_of_mem_parts hC
    have hsub : (⟨Q.part v, Q.part_mem.mpr (mem_univ v)⟩ : pairingComponents P) = ⟨C, hC⟩ :=
      Subtype.ext (Q.part_eq_of_mem hC hv)
    have hv' := congrFun heq v
    dsimp only [lift] at hv'
    rwa [hsub] at hv'
  have hsupp : Function.support (pairingPropagatorProd u P) ⊆ Set.range lift := fun idx hidx ↦
    by_contra fun hnr ↦ hidx (pairingPropagatorProd_eq_zero_of_not_const hP u fun hc ↦ hnr
      ⟨fun C ↦ idx (Q.nonempty_of_mem_parts C.2).choose, funext fun v ↦
        hc (Q.part v) (Q.part_mem.mpr (mem_univ v)) _
          (Q.nonempty_of_mem_parts (Q.part_mem.mpr (mem_univ v))).choose_spec v
          (Q.mem_part (mem_univ v))⟩)
  have hparts_biU : P.parts = (pairingComponents P).biUnion (partsInComp P) := ext fun B ↦ by
    simp only [mem_biUnion, partsInComp, mem_filter]
    exact ⟨fun hB ↦ let ⟨e, he⟩ := P.nonempty_of_mem_parts hB
      ⟨Q.part e.1, Q.part_mem.mpr (mem_univ _), hB, e, he, Q.mem_part (mem_univ _)⟩,
      fun ⟨_, _, hBP, _⟩ ↦ hBP⟩
  have hdisj_biU : (pairingComponents P : Set (Finset (Fin k))).PairwiseDisjoint (partsInComp P) :=
    fun _ hC₁ _ hC₂ hne ↦ disjoint_left.mpr fun _ hB₁ hB₂ ↦
      let ⟨_, he⟩ := P.nonempty_of_mem_parts (mem_filter.mp hB₁).1
      disjoint_left.mp (Q.disjoint hC₁ hC₂ hne)
        (pairing_block_fst_mem_comp hC₁ hB₁ he) (pairing_block_fst_mem_comp hC₂ hB₂ he)
  have hcomp_eq : (fun g : pairingComponents P → ℕ ↦ pairingPropagatorProd u P (lift g)) =
      fun g ↦ ∏ C : pairingComponents P, 2⁻¹ ^ C.1.card * (u (g C)) ^ C.1.card := funext fun g ↦ by
    rw [pairingPropagatorProd_def, hparts_biU, prod_biUnion hdisj_biU, ← prod_attach]
    refine prod_congr rfl fun C _ ↦ ?_
    have hfac (B) (hB : B ∈ partsInComp P C.1) : blockPropagator u B (lift g) = 2⁻¹ * u (g C) := by
      obtain ⟨e₁, e₂, he₁₂, hBeq⟩ :=
        card_eq_two.mp (Finpartition.isPairing_iff.mp hP B (mem_filter.mp hB).1)
      have hp {e} (he : e ∈ B) : ⟨Q.part e.1, Q.part_mem.mpr (mem_univ _)⟩ = C :=
        Subtype.ext (Q.part_eq_of_mem C.2 (pairing_block_fst_mem_comp C.2 hB he))
      rw [hBeq, blockPropagator_pair u he₁₂]; simp [lift, hp (hBeq ▸ mem_insert_self _ _),
        hp (hBeq ▸ mem_insert_of_mem (mem_singleton_self _)), div_eq_inv_mul]
    rw [prod_congr rfl hfac, prod_const, card_partsInComp hP C.2, mul_pow]
  obtain ⟨hs_pi, hts_pi⟩ := tsum_fintype_pi_prod
    (fun (C : pairingComponents P) (x : ℕ) ↦ 2⁻¹ ^ C.1.card * (u x) ^ C.1.card) fun C ↦
      (hu C.1.card (card_pos.mpr (Q.nonempty_of_mem_parts C.2))
        (by simpa using card_le_univ C.1)).mul_left _
  refine ⟨(hlift_inj.summable_iff (fun idx hidx ↦ by_contra fun hne ↦ hidx (hsupp hne))).mp
    (hcomp_eq ▸ hs_pi : Summable (fun g ↦ pairingPropagatorProd u P (lift g))), ?_⟩
  rw [pairingDiagramVal_def, ← hlift_inj.tsum_eq hsupp, hcomp_eq, hts_pi,
    ← prod_attach (s := pairingComponents P)]; exact prod_congr rfl fun C _ ↦ tsum_mul_left
theorem pairingDiagramVal_eq_prod_cycleDiagramVal {k : ℕ}
    {P : Finpartition (univ : Finset (Fin k × Fin 2))} (hP : P.IsPairing)
    {u : ℕ → ℝ} (hu : ∀ m : ℕ, 1 ≤ m → m ≤ k → Summable (fun j : ℕ ↦ (u j) ^ m)) :
    pairingDiagramVal u P = ∏ C ∈ pairingComponents P, cycleDiagramVal C.card u := by
  rw [(pairingDiagramVal_eq_prod_cycle hP hu).2, ← prod_attach (s := pairingComponents P),
    ← prod_attach (s := pairingComponents P)]
  exact prod_congr rfl fun C _ ↦ (cycleDiagramVal_eq
    (card_pos.mpr ((pairingCompPartition P).nonempty_of_mem_parts C.2)) u).symm
/-- Number of pair partitions of `Fin k × Fin 2` equals `(2k - 1)!!`. -/
theorem card_allPairings (k : ℕ) : #(allPairings k) = (2 * k - 1)‼ := by
  rw [allPairings_def, ← Fintype.card_subtype,
    Fintype.card_congr TauCeti.PerfectMatching.pairingEquiv.symm]
  exact TauCeti.card_perfectMatching (Fin k × Fin 2) (by simp [Fintype.card_prod, mul_comm])
/-- Sum of connected-component sizes of any pairing on `Fin k × Fin 2` equals `k`. -/
theorem sum_card_pairingComponents {k : ℕ}
    (P : Finpartition (univ : Finset (Fin k × Fin 2))) :
    ∑ C ∈ pairingComponents P, #C = k := by
  simpa [pairingComponents] using (pairingCompPartition P).sum_card_parts
/-- Every connected component of a pairing is nonempty (`1 ≤ #C`). -/
theorem one_le_card_of_mem_pairingComponents {k : ℕ}
    {P : Finpartition (univ : Finset (Fin k × Fin 2))} {C : Finset (Fin k)}
    (hC : C ∈ pairingComponents P) : 1 ≤ #C :=
  card_pos.mpr ((pairingCompPartition P).nonempty_of_mem_parts hC)
/-- Every connected component of a tadpole-free pairing has cardinality at least `2`. -/
theorem two_le_card_of_mem_pairingComponents {k : ℕ}
    {P : Finpartition (univ : Finset (Fin k × Fin 2))} (hP : P ∈ allNoTadpolePairings k)
    {C : Finset (Fin k)} (hC : C ∈ pairingComponents P) : 2 ≤ #C := by
  obtain ⟨hPp, hPnt⟩ := mem_allNoTadpolePairings_iff.mp hP
  have := one_le_card_of_mem_pairingComponents hC
  by_contra hlt; obtain ⟨v, rfl⟩ := card_eq_one.mp (by omega : #C = 1)
  obtain ⟨B, hBeq⟩ := card_eq_one.mp (card_partsInComp hPp hC)
  have hBu := biUnion_partsInComp P hC; rw [hBeq, singleton_biUnion, id_eq] at hBu
  exact hPnt ⟨v, (by
    ext ⟨w, a⟩
    simp only [hBu, mem_product, mem_singleton, mem_univ, and_true, mem_insert, Prod.mk.injEq]
    fin_cases a <;> simp [eq_comm] :
    B = {(v, 0), (v, 1)}) ▸ (mem_filter.mp (hBeq ▸ mem_singleton_self B)).1⟩

private noncomputable def polyLinearEval (val : ℕ → ℂ) : Polynomial ℂ →ₗ[ℂ] ℂ where
  toFun p := p.sum fun k c ↦ c * val k
  map_add' p q := Polynomial.sum_add_index p q _ (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _
  map_smul' a p := by
    rw [Polynomial.sum_eq_of_subset _ (fun k ↦ zero_mul (val k)) (Polynomial.support_smul a p)]
    simp [Polynomial.sum_def, mul_sum, smul_eq_mul, mul_assoc]
private lemma univ_fin0_eq_bot : (univ : Finset (Fin 0 × Fin 2)) = ⊥ := ext fun x ↦ Fin.elim0 x.1
private noncomputable def zeroFinpartition : PairPart 0 :=
  (Finpartition.empty (Finset (Fin 0 × Fin 2))).copy univ_fin0_eq_bot.symm
private lemma sum_pairings_zero (s : Finset (PairPart 0)) (h0 : zeroFinpartition ∈ s) (u : ℕ → ℝ) :
    ∑ P ∈ s, (pairingDiagramVal u P : ℂ) = 1 := by
  rw [sum_eq_single zeroFinpartition (fun P _ h ↦ absurd (Finpartition.ext (by
      simp [Finpartition.parts_eq_empty_iff.mpr univ_fin0_eq_bot])) h) (fun h ↦ absurd h0 h),
    pairingDiagramVal_def, tsum_eq_single (fun _ ↦ 0) fun g hg ↦ absurd (Subsingleton.elim g _) hg]
  simp [pairingPropagatorProd_def, Finpartition.parts_eq_empty_iff.mpr univ_fin0_eq_bot]
private lemma polyLinearEval_C (val : ℕ → ℂ) (h0 : val 0 = 1) (a : ℂ) :
    polyLinearEval val (Polynomial.C a) = a := by
  change (Polynomial.C a).sum (fun _ c ↦ c * val _) = a
  rw [Polynomial.sum_C_index (f := fun _ c ↦ c * val _) (zero_mul _), h0, mul_one]

/-- Wick contraction operator `ℍ : ℂ[S_1] →ₗ[ℂ] ℂ`. -/
noncomputable def wickOp (u : ℕ → ℝ) : Polynomial ℂ →ₗ[ℂ] ℂ :=
  polyLinearEval fun k ↦ ∑ P ∈ allPairings k, (pairingDiagramVal u P : ℂ)
lemma wickOp_def (u : ℕ → ℝ) (p : Polynomial ℂ) :
    wickOp u p = p.sum fun k c ↦ c * ∑ P ∈ allPairings k, (pairingDiagramVal u P : ℂ) := by rfl
@[simp] lemma wickOp_X_pow (u : ℕ → ℝ) (k : ℕ) :
    wickOp u (Polynomial.X ^ k) = ∑ P ∈ allPairings k, (pairingDiagramVal u P : ℂ) := by
  simp [wickOp, polyLinearEval, Polynomial.X_pow_eq_monomial]
@[simp] lemma wickOp_C (u : ℕ → ℝ) (a : ℂ) : wickOp u (Polynomial.C a) = a := polyLinearEval_C _
  (sum_pairings_zero _ (mem_allPairings_iff.mpr
    (Finpartition.isPairing_iff.mpr fun _ hb ↦ by simp [zeroFinpartition] at hb)) u) a
@[simp] lemma wickOp_one (u : ℕ → ℝ) : wickOp u 1 = 1 := by rw [← Polynomial.C_1, wickOp_C]

/-- Tadpole-free Wick contraction operator `ℍ₁ : ℂ[S_1] →ₗ[ℂ] ℂ`. -/
noncomputable def wickOpNoTadpole (u : ℕ → ℝ) : Polynomial ℂ →ₗ[ℂ] ℂ :=
  polyLinearEval fun k ↦ ∑ P ∈ allNoTadpolePairings k, (pairingDiagramVal u P : ℂ)
lemma wickOpNoTadpole_def (u : ℕ → ℝ) (p : Polynomial ℂ) : wickOpNoTadpole u p =
    p.sum fun k c ↦ c * ∑ P ∈ allNoTadpolePairings k, (pairingDiagramVal u P : ℂ) := by rfl
@[simp] lemma wickOpNoTadpole_X_pow (u : ℕ → ℝ) (k : ℕ) : wickOpNoTadpole u (Polynomial.X ^ k) =
    ∑ P ∈ allNoTadpolePairings k, (pairingDiagramVal u P : ℂ) := by
  simp [wickOpNoTadpole, polyLinearEval, Polynomial.X_pow_eq_monomial]
@[simp] lemma wickOpNoTadpole_C (u : ℕ → ℝ) (a : ℂ) : wickOpNoTadpole u (Polynomial.C a) = a :=
  polyLinearEval_C _ (sum_pairings_zero _ (mem_allNoTadpolePairings_iff.mpr
    ⟨Finpartition.isPairing_iff.mpr fun _ hb ↦ by simp [zeroFinpartition] at hb,
      fun ⟨v, _⟩ ↦ Fin.elim0 v⟩) u) a
@[simp] lemma wickOpNoTadpole_one (u : ℕ → ℝ) :
    wickOpNoTadpole u 1 = 1 := by rw [← Polynomial.C_1, wickOpNoTadpole_C]

/-! ### Tadpole binomial decomposition and low-degree evaluations -/
private def ordS {j : ℕ} (S : Finset (Fin j)) : Fin S.card ≃o S := S.orderIsoOfFin rfl
private def tadBlock {j : ℕ} (v : Fin j) : Finset (Fin j × Fin 2) := {(v, 0), (v, 1)}
private lemma tadBlock_mem {j : ℕ} {v w : Fin j} {a : Fin 2} :
    (v, a) ∈ tadBlock w ↔ v = w := by fin_cases a <;> simp [tadBlock]
private lemma tadBlock_mem0 {j : ℕ} (v : Fin j) : (v, (0 : Fin 2)) ∈ tadBlock v :=
  (tadBlock_mem (a := 0)).mpr rfl
private def tadpoleVertices {k : ℕ} (P : PairPart k) : Finset (Fin k) :=
  univ.filter fun v ↦ tadBlock v ∈ P.parts
private lemma mem_tadpoleVertices_iff {k : ℕ} {P : PairPart k} (v : Fin k) :
    v ∈ tadpoleVertices P ↔ tadBlock v ∈ P.parts := by simp [tadpoleVertices]
private def embSubsetProd {j : ℕ} (S : Finset (Fin j)) : Fin S.card × Fin 2 ↪ Fin j × Fin 2 :=
  ⟨fun p ↦ ((ordS S p.1).1, p.2), fun _ _ h ↦
    Prod.ext ((ordS S).injective (Subtype.ext (Prod.mk.inj h).1)) (Prod.mk.inj h).2⟩
private lemma embSubsetProd_apply {j : ℕ} (S : Finset (Fin j)) (p : Fin S.card × Fin 2) :
    embSubsetProd S p = ((ordS S p.1).1, p.2) := by rfl
private def embParts {j : ℕ} (S : Finset (Fin j)) :
    Finset (Fin S.card × Fin 2) ↪ Finset (Fin j × Fin 2) :=
  ⟨Finset.map (embSubsetProd S), Finset.map_injective _⟩
private def liftPairing {j : ℕ} (S : Finset (Fin j)) (Q : PairPart S.card) : PairPart j :=
  Finpartition.ofExistsUnique (Q.parts.map (embParts S) ∪ Sᶜ.image tadBlock)
    (fun _ _ ↦ subset_univ _) (fun ⟨v, a⟩ _ ↦ by
      by_cases hv : v ∈ S
      · let e₀ : Fin S.card × Fin 2 := ((ordS S).symm ⟨v, hv⟩, a)
        have hemb : embSubsetProd S e₀ = (v, a) := by simp [embSubsetProd_apply, e₀]
        refine ⟨embParts S (Q.part e₀), ⟨mem_union_left _ (mem_map_of_mem _
          (Q.part_mem.mpr (mem_univ _))), hemb ▸ mem_map_of_mem _ (Q.mem_part (mem_univ _))⟩,
          fun t ⟨ht, het⟩ ↦ ?_⟩
        rcases mem_union.mp ht with ht | ht
        · obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp ht
          obtain ⟨e', he', hee'⟩ := Finset.mem_map.mp het
          exact congrArg (embParts S) (Q.part_eq_of_mem hB
            ((embSubsetProd S).injective (hee'.trans hemb.symm) ▸ he')).symm
        · obtain ⟨_, hw, rfl⟩ := mem_image.mp ht
          exact absurd (tadBlock_mem.mp het ▸ hv) (mem_compl.mp hw)
      · refine ⟨tadBlock v, ⟨mem_union_right _ (mem_image_of_mem _ (mem_compl.mpr hv)),
          tadBlock_mem.mpr rfl⟩, fun t ⟨ht, het⟩ ↦ ?_⟩
        rcases mem_union.mp ht with ht | ht
        · obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp ht
          obtain ⟨⟨m, _⟩, _, hm⟩ := Finset.mem_map.mp het
          exact absurd ((Prod.mk.inj hm).1 ▸ (ordS S m).2) hv
        · obtain ⟨_, _, rfl⟩ := mem_image.mp ht; rw [tadBlock_mem.mp het])
    (fun h ↦ by rcases mem_union.mp h with h | h
                · obtain ⟨B, hB, hBe⟩ := Finset.mem_map.mp h
                  exact Q.ne_empty hB (Finset.map_eq_empty.mp hBe)
                · obtain ⟨v, _, hv⟩ := mem_image.mp h
                  exact notMem_empty _ (hv ▸ tadBlock_mem0 v))
private lemma liftPairing_parts {j : ℕ} (S : Finset (Fin j)) (Q : PairPart S.card) :
    (liftPairing S Q).parts = Q.parts.map (embParts S) ∪ Sᶜ.image tadBlock := by rfl

private lemma isPairing_liftPairing {j : ℕ} {S : Finset (Fin j)} {Q : PairPart S.card}
    (hQ : Q.IsPairing) : (liftPairing S Q).IsPairing := by
  refine Finpartition.isPairing_iff.mpr fun _ hB ↦ ?_
  rcases mem_union.mp (liftPairing_parts S Q ▸ hB) with h | h
  · obtain ⟨_, hB₀, rfl⟩ := Finset.mem_map.mp h
    exact (card_map _).trans (Finpartition.isPairing_iff.mp hQ _ hB₀)
  · obtain ⟨_, _, rfl⟩ := mem_image.mp h
    exact card_pair fun h ↦ Fin.zero_ne_one (Prod.mk.inj h).2
private lemma tadpoleVertices_liftPairing {j : ℕ} {S : Finset (Fin j)} {Q : PairPart S.card}
    (hnt : ¬ hasTadpole Q) : tadpoleVertices (liftPairing S Q) = Sᶜ := by
  ext v; rw [mem_tadpoleVertices_iff, liftPairing_parts, mem_union]
  refine ⟨fun h ↦ ?_, fun hv ↦ Or.inr (mem_image_of_mem _ hv)⟩; rcases h with h | h
  · obtain ⟨B₀, hB₀, hBeq⟩ := Finset.mem_map.mp h; change B₀.map (embSubsetProd S) = _ at hBeq
    obtain ⟨⟨m, _⟩, _, hm⟩ := Finset.mem_map.mp (hBeq.symm ▸ tadBlock_mem0 v)
    have htab : ({(m, (0 : Fin 2)), (m, (1 : Fin 2))} : Finset _).map (embSubsetProd S) =
        B₀.map (embSubsetProd S) := by
      rw [hBeq, map_insert, map_singleton]
      simp [embSubsetProd_apply, (Prod.mk.inj hm).1, tadBlock]
    exact absurd ⟨m, Finset.map_injective (embSubsetProd S) htab ▸ hB₀⟩ hnt
  · obtain ⟨_, hw, hwe⟩ := mem_image.mp h
    exact (tadBlock_mem.mp (hwe.symm ▸ tadBlock_mem0 v)) ▸ hw
private lemma liftPairing_inj {j : ℕ} {S : Finset (Fin j)} {Q₁ Q₂ : PairPart S.card}
    (heq : liftPairing S Q₁ = liftPairing S Q₂) : Q₁ = Q₂ := by
  have hsub (A C : PairPart S.card) (h : liftPairing S A = liftPairing S C) : A.parts ⊆ C.parts :=
    fun B hB ↦ by
      rcases mem_union.mp (liftPairing_parts S C ▸
          (h ▸ liftPairing_parts S A ▸ mem_union_left _ (mem_map_of_mem _ hB))) with hm | hm
      · obtain ⟨_, hB', hBeq⟩ := Finset.mem_map.mp hm
        exact Finset.map_injective (embSubsetProd S) hBeq ▸ hB'
      · obtain ⟨w, hv, hve⟩ := mem_image.mp hm; obtain ⟨e, he⟩ := A.nonempty_of_mem_parts hB
        have h0 : embSubsetProd S e ∈ tadBlock w := hve.symm ▸ mem_map_of_mem _ he
        exact absurd (tadBlock_mem.mp h0 ▸ (ordS S e.1).2) (mem_compl.mp hv)
  exact Finpartition.ext (Subset.antisymm (hsub Q₁ Q₂ heq) (hsub Q₂ Q₁ heq.symm))

private lemma exists_liftPairing_of_tadpoleVertices_eq {j : ℕ} (S : Finset (Fin j))
    {P : PairPart j} (hP : P.IsPairing) (hT : tadpoleVertices P = Sᶜ) :
    ∃ Q, ∃ _ : Q ∈ allNoTadpolePairings S.card, liftPairing S Q = P := by
  have hmap {B : Finset (Fin j × Fin 2)} (hB : B ∈ P.parts) (hBS : ∃ e ∈ B, e.1 ∈ S) :
      embParts S (B.preimage (embSubsetProd S) (embSubsetProd S).injective.injOn) = B := by
    ext ⟨v, a⟩; simp only [embParts, Function.Embedding.coeFn_mk, Finset.mem_map, mem_preimage]
    refine ⟨fun ⟨_, hp, hpe⟩ ↦ hpe ▸ hp, fun hv ↦ ?_⟩; obtain ⟨e₀, he₀, hS₀⟩ := hBS
    have hvS : v ∈ S := by_contra fun h2 ↦ h2 (tadBlock_mem.mp ((P.eq_of_mem_parts hB
      ((mem_tadpoleVertices_iff _).mp (hT ▸ mem_compl.mpr h2)) hv (tadBlock_mem.mpr rfl)) ▸
      he₀) ▸ hS₀)
    have hveq : embSubsetProd S ((ordS S).symm ⟨v, hvS⟩, a) = (v, a) := by
      simp [embSubsetProd_apply]
    exact ⟨_, hveq.symm ▸ hv, hveq⟩
  let Q : PairPart S.card := Finpartition.ofExistsUnique
    (P.parts.preimage (embParts S) (embParts S).injective.injOn) (fun _ _ ↦ subset_univ _)
    (fun p _ ↦ by
      let e := embSubsetProd S p
      have hB₀ := hmap (P.part_mem.mpr (mem_univ e)) ⟨e, P.mem_part (mem_univ e), (ordS S p.1).2⟩
      refine ⟨(P.part e).preimage (embSubsetProd S) (embSubsetProd S).injective.injOn,
        ⟨mem_preimage.mpr (by rw [hB₀]; exact P.part_mem.mpr (mem_univ e)), mem_preimage.mpr
          (P.mem_part (mem_univ e))⟩, fun B₁ ⟨h1, h2⟩ ↦ (embParts S).injective ?_⟩
      rw [hB₀]; exact (P.part_eq_of_mem (mem_preimage.mp h1) (mem_map_of_mem _ h2)).symm)
    (fun h ↦ P.empty_notMem_parts (by simp [embParts] at h))
  have hmemQ {B₀} : B₀ ∈ Q.parts ↔ embParts S B₀ ∈ P.parts :=
    Finset.mem_preimage (hf := (embParts S).injective.injOn)
  have hQp : Q.IsPairing := Finpartition.isPairing_iff.mpr fun B₀ hB₀ ↦ by
    simpa [embParts] using Finpartition.isPairing_iff.mp hP (embParts S B₀) (hmemQ.mp hB₀)
  have hQnt : ¬ hasTadpole Q := fun ⟨m, hm⟩ ↦ mem_compl.mp (hT ▸ (mem_tadpoleVertices_iff _).mpr
    (by have hm' := hmemQ.mp hm
        rwa [show embParts S {(m, (0 : Fin 2)), (m, (1 : Fin 2))} = tadBlock (ordS S m).1 by
          simp [embParts, embSubsetProd_apply, tadBlock]] at hm')) (ordS S m).2
  refine ⟨Q, mem_allNoTadpolePairings_iff.mpr ⟨hQp, hQnt⟩, Finpartition.ext (ext fun B ↦ ?_)⟩
  rw [liftPairing_parts, mem_union, Finset.mem_map, mem_image]
  refine ⟨fun h ↦ ?_, fun hB ↦ ?_⟩
  · rcases h with ⟨B₀, hB₀, rfl⟩ | ⟨v, hv, rfl⟩
    exacts [hmemQ.mp hB₀, (mem_tadpoleVertices_iff v).mp (hT ▸ hv)]
  · obtain ⟨e, he⟩ := P.nonempty_of_mem_parts hB; by_cases heS : e.1 ∈ S
    · exact Or.inl ⟨_, hmemQ.mpr (by rw [hmap hB ⟨e, he, heS⟩]; exact hB), hmap hB ⟨e, he, heS⟩⟩
    · exact Or.inr ⟨e.1, mem_compl.mpr heS, (P.eq_of_mem_parts hB
        ((mem_tadpoleVertices_iff e.1).mp (hT ▸ mem_compl.mpr heS)) he
        (tadBlock_mem.mpr rfl)).symm⟩

private lemma pairingDiagramVal_liftPairing {j : ℕ} (S : Finset (Fin j))
    {Q : PairPart S.card} (hQ : Q.IsPairing) (u : ℕ → ℝ) :
    pairingDiagramVal u (liftPairing S Q) =
      pairingDiagramVal u Q * ((∑' n : ℕ, u n) / 2) ^ (j - S.card) := by
  let splitEquiv : (Fin j → ℕ) ≃ (Fin S.card → ℕ) × (↥Sᶜ → ℕ) :=
    ⟨fun idx ↦ (fun m ↦ idx (ordS S m).1, fun v ↦ idx v.1),
     fun p v ↦ if hv : v ∈ S then p.1 ((ordS S).symm ⟨v, hv⟩) else p.2 ⟨v, mem_compl.mpr hv⟩,
     fun _ ↦ by ext v; by_cases hv : v ∈ S <;> simp [hv], fun ⟨_, _⟩ ↦ Prod.ext
       (funext fun m ↦ by simp [(ordS S m).2]) (funext fun ⟨_, hv⟩ ↦ by simp [mem_compl.mp hv])⟩
  have hdisj : Disjoint (Q.parts.map (embParts S)) (Sᶜ.image tadBlock) :=
    disjoint_left.mpr fun _ hL hR ↦ by
      obtain ⟨B₀, _, rfl⟩ := Finset.mem_map.mp hL; obtain ⟨v, hv, hveq⟩ := mem_image.mp hR
      obtain ⟨⟨m, _⟩, _, hm⟩ :=
        Finset.mem_map.mp (hveq ▸ tadBlock_mem0 v : (v, 0) ∈ embParts S B₀)
      exact (mem_compl.mp hv) ((Prod.mk.inj hm).1 ▸ (ordS S m).2)
  have hprod_split (p : (Fin S.card → ℕ) × (↥Sᶜ → ℕ)) :
      pairingPropagatorProd u (liftPairing S Q) (splitEquiv.symm p) =
        pairingPropagatorProd u Q p.1 * ∏ v : ↥Sᶜ, (u (p.2 v) / 2) := by
    have hsp₁ (m : Fin S.card) : splitEquiv.symm p (ordS S m).1 = p.1 m :=
      congrFun (congrArg Prod.fst (splitEquiv.apply_symm_apply p)) m
    have hsp₂ (v : ↥Sᶜ) : splitEquiv.symm p v.1 = p.2 v :=
      congrFun (congrArg Prod.snd (splitEquiv.apply_symm_apply p)) v
    rw [pairingPropagatorProd_def, liftPairing_parts, prod_union hdisj, prod_map,
      pairingPropagatorProd_def]; congr 1
    · refine prod_congr rfl fun B hB ↦ ?_
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (Finpartition.isPairing_iff.mp hQ B hB)
      change blockPropagator u (Finset.map (embSubsetProd S) {x, y}) _ = _
      rw [map_insert, map_singleton, blockPropagator_pair u ((embSubsetProd S).injective.ne hxy),
        blockPropagator_pair u hxy, embSubsetProd_apply, embSubsetProd_apply, hsp₁, hsp₁]
    · rw [prod_image fun _ _ _ _ hv ↦ by simpa [tadBlock] using congrArg (·.image Prod.fst) hv,
        ← prod_coe_sort Sᶜ]
      exact prod_congr rfl fun v _ ↦ by
        rw [tadBlock, blockPropagator_pair u (fun h ↦ Fin.zero_ne_one (Prod.mk.inj h).2),
          hsp₂ v, propagator_self]
  have hsc_card : Fintype.card ↥Sᶜ = j - S.card := by
    rw [Fintype.card_coe, card_compl, Fintype.card_fin]
  rw [pairingDiagramVal_def, ← splitEquiv.symm.tsum_eq]; simp_rw [hprod_split]
  by_cases hSc : Sᶜ.Nonempty; swap
  · rw [not_nonempty_iff_eq_empty] at hSc
    have : IsEmpty ↥Sᶜ := ⟨fun ⟨_, hx⟩ ↦ by simp [hSc] at hx⟩
    let e1 : (Fin S.card → ℕ) × (↥Sᶜ → ℕ) ≃ (Fin S.card → ℕ) := Equiv.prodUnique _ _
    rw [← e1.symm.tsum_eq, show j - S.card = 0 by
        rw [← hsc_card, Fintype.card_coe, hSc, card_empty], pow_zero, mul_one,
      pairingDiagramVal_def]; exact tsum_congr fun _ ↦ by simp [e1, univ_eq_empty]
  by_cases hu : Summable u
  · have hu_pow : ∀ m, 1 ≤ m → m ≤ S.card → Summable (fun n ↦ u n ^ m) := fun m hm _ ↦
      (summable_norm_iff.mpr hu).of_norm_bounded_eventually_nat <| ((summable_norm_iff.mpr
        hu).tendsto_atTop_zero.eventually (Iio_mem_nhds zero_lt_one)).mono fun n hn ↦ by
          rw [norm_pow]; exact (pow_le_pow_of_le_one (norm_nonneg _) hn.le hm).trans (pow_one _).le
    obtain ⟨hsT, htsT⟩ :=
      tsum_fintype_pi_prod (fun (_ : ↥Sᶜ) n ↦ u n / 2) (fun _ ↦ hu.div_const 2)
    rw [← tsum_mul_tsum_of_summable_norm (summable_norm_iff.mpr
      (pairingDiagramVal_eq_prod_cycle hQ hu_pow).1) (summable_norm_iff.mpr hsT),
      ← pairingDiagramVal_def, htsT, prod_const, card_univ, hsc_card, tsum_div_const]
  · have hpos : j - S.card ≠ 0 := by
      rw [← hsc_card, Fintype.card_coe]; exact (card_pos.mpr hSc).ne'
    rw [tsum_eq_zero_of_not_summable hu, zero_div, zero_pow hpos, mul_zero]
    refine tsum_eq_zero_of_not_summable fun hs ↦ hu ?_
    obtain ⟨n₀, hn₀⟩ : ∃ n₀, u n₀ ≠ 0 :=
      not_forall.mp fun h ↦ hu (summable_zero.congr fun n ↦ (h n).symm)
    obtain ⟨v₀, hv₀⟩ := hSc; let v₀' : ↥Sᶜ := ⟨v₀, hv₀⟩
    have hQ_nz : pairingPropagatorProd u Q (fun _ ↦ n₀) ≠ 0 := by
      rw [pairingPropagatorProd_def, prod_ne_zero_iff]; intro B hB
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (Finpartition.isPairing_iff.mp hQ B hB)
      simpa [blockPropagator_pair u hxy, two_ne_zero] using hn₀
    have hsl (m) : pairingPropagatorProd u Q (fun _ ↦ n₀) *
        ∏ v : ↥Sᶜ, u (Function.update (fun _ ↦ n₀) v₀' m v) / 2 =
        (pairingPropagatorProd u Q (fun _ ↦ n₀) * (u n₀ / 2) ^ (#Sᶜ - 1) / 2) * u m := by
      rw [← mul_prod_erase univ _ (mem_univ v₀'), Function.update_self, prod_congr rfl
        (fun _ hv ↦ by rw [Function.update_of_ne (ne_of_mem_erase hv)]), prod_const,
        card_erase_of_mem (mem_univ v₀'), card_univ, Fintype.card_coe]; ring
    have hss := hs.comp_injective (fun _ _ hm ↦ by simpa using congrFun (Prod.mk.inj hm).2 v₀' :
      Function.Injective fun m ↦ (fun _ : Fin S.card ↦ n₀, Function.update (fun _ ↦ n₀) v₀' m))
    simp_rw [Function.comp_def, hsl] at hss
    exact (summable_mul_left_iff (div_ne_zero (mul_ne_zero hQ_nz
      (pow_ne_zero _ (div_ne_zero hn₀ two_ne_zero))) two_ne_zero)).mp hss

private lemma sum_allPairings_fiber {j : ℕ} {M : Type*} [AddCommMonoid M] (f : PairPart j → M)
    (g : ∀ k : ℕ, PairPart k → M) (hfg : ∀ (S : Finset (Fin j)) (Q : PairPart S.card)
      (_ : Q ∈ allNoTadpolePairings S.card), f (liftPairing S Q) = g S.card Q) :
    ∑ P ∈ allPairings j, f P =
      ∑ i ∈ range (j + 1), Nat.choose j i • ∑ Q ∈ allNoTadpolePairings i, g i Q := by
  rw [← sum_fiberwise_of_maps_to (g := fun P ↦ (tadpoleVertices P)ᶜ)
    (fun _ _ ↦ mem_powerset.mpr (subset_univ _)) f]
  have hS : ∀ S ∈ (univ : Finset (Fin j)).powerset,
      ∑ P ∈ (allPairings j).filter (fun P ↦ (tadpoleVertices P)ᶜ = S), f P =
        ∑ Q ∈ allNoTadpolePairings S.card, g S.card Q := fun S _ ↦ (sum_bij
      (fun Q _ ↦ liftPairing S Q) (fun Q hQ ↦ by
        obtain ⟨hQp, hQnt⟩ := mem_allNoTadpolePairings_iff.mp hQ
        rw [mem_filter, mem_allPairings_iff]
        exact ⟨isPairing_liftPairing hQp, by rw [tadpoleVertices_liftPairing hQnt, compl_compl]⟩)
      (fun _ _ _ _ heq ↦ liftPairing_inj heq) (fun P hP ↦ by
        rw [mem_filter, mem_allPairings_iff] at hP
        exact exists_liftPairing_of_tadpoleVertices_eq S hP.1 (by rw [← hP.2, compl_compl]))
      (fun Q hQ ↦ (hfg S Q hQ).symm)).symm
  rw [sum_congr rfl hS, ← sum_fiberwise_of_maps_to (g := Finset.card) (t := range (j + 1))
    (fun S _ ↦ mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ S)))]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_congr rfl (fun S hS ↦ by rw [(mem_filter.mp hS).2]), sum_const, show
    (univ : Finset (Fin j)).powerset.filter (fun S ↦ S.card = i) = powersetCard i univ from
      ext fun T ↦ by simp [mem_powersetCard], card_powersetCard, card_univ, Fintype.card_fin]

/-- Binomial decomposition of `wickOp u (X ^ j)` via tadpole-free contractions `wickOpNoTadpole`
and the tadpole weight `(∑' n, u n) / 2`. -/
theorem wickOp_X_pow_eq_sum_wickOpNoTadpole (u : ℕ → ℝ) (j : ℕ) :
    wickOp u (Polynomial.X ^ j) = ∑ i ∈ range (j + 1), (Nat.choose j i : ℂ) *
        wickOpNoTadpole u (Polynomial.X ^ i) * (((∑' n : ℕ, u n) / 2 : ℝ) : ℂ) ^ (j - i) := by
  rw [wickOp_X_pow, sum_allPairings_fiber (fun P ↦ (pairingDiagramVal u P : ℂ))
    (fun k Q ↦ (pairingDiagramVal u Q : ℂ) * (((∑' n : ℕ, u n) / 2 : ℝ) : ℂ) ^ (j - k))
    fun S Q hQ ↦ by
      rw [pairingDiagramVal_liftPairing S (mem_allNoTadpolePairings_iff.mp hQ).1 u]
      push_cast; rfl]
  refine sum_congr rfl fun i _ ↦ ?_; rw [← sum_mul, wickOpNoTadpole_X_pow, nsmul_eq_mul]; ring
theorem wickOpNoTadpole_eq_wickOp_of_tsum_eq_zero {u : ℕ → ℝ} (hu : ∑' n : ℕ, u n = 0)
    (j : ℕ) : wickOpNoTadpole u (Polynomial.X ^ j) = wickOp u (Polynomial.X ^ j) := by
  rw [wickOp_X_pow_eq_sum_wickOpNoTadpole, hu, zero_div, Complex.ofReal_zero, sum_eq_single j
    (fun i hi hij ↦ by simp [zero_pow (Nat.sub_ne_zero_of_lt
      ((Nat.lt_succ_iff.mp (mem_range.mp hi)).lt_of_ne hij))])
    (fun hj ↦ absurd (mem_range.mpr (Nat.lt_succ_self j)) hj)]; simp

private lemma small_pairing_counts (c : ℕ → ℕ)
    (hsum : ∀ j, ∑ i ∈ range (j + 1), Nat.choose j i * c i = (2 * j - 1)‼) :
    c 0 = 1 ∧ c 1 = 0 ∧ c 2 = 2 ∧ c 3 = 8 := by
  have c0 : c 0 = 1 := by simpa using hsum 0
  have s1 : c 0 + c 1 = 1 := by simpa [sum_range_succ] using hsum 1
  have s2 : c 0 + 2 * c 1 + c 2 = 3 := by
    have hd : (2 * 2 - 1)‼ = 3 := rfl
    simpa [sum_range_succ, Nat.choose_succ_succ, hd, mul_comm] using hsum 2
  have s3 : c 0 + 3 * c 1 + 3 * c 2 + c 3 = 15 := by
    have hd : (2 * 3 - 1)‼ = 15 := rfl
    simpa [sum_range_succ, Nat.choose_succ_succ, hd, mul_comm] using hsum 3
  exact ⟨c0, by omega, by omega, by omega⟩
private lemma card_allNoTadpolePairings_small :
    #(allNoTadpolePairings 0) = 1 ∧ #(allNoTadpolePairings 1) = 0 ∧
      #(allNoTadpolePairings 2) = 2 ∧ #(allNoTadpolePairings 3) = 8 :=
  small_pairing_counts (fun i ↦ #(allNoTadpolePairings i)) fun j ↦ by
    rw [← card_allPairings j]
    simpa [sum_const, smul_eq_mul] using (sum_allPairings_fiber (j := j) (fun _ ↦ (1 : ℕ))
      (fun _ _ ↦ (1 : ℕ)) (fun _ _ _ ↦ rfl)).symm
private lemma pairingDiagramVal_noTadpole_small {k : ℕ} (hk2 : 2 ≤ k) (hk3 : k ≤ 3)
    {P : PairPart k} (hP : P ∈ allNoTadpolePairings k) (u : ℕ → ℝ) :
    pairingDiagramVal u P = (∑' n : ℕ, (u n) ^ k) / 2 ^ k := by
  obtain ⟨hPp, _⟩ := mem_allNoTadpolePairings_iff.mp hP
  have hge2 : ∀ C ∈ pairingComponents P, 2 ≤ #C := fun _ hC ↦
    two_le_card_of_mem_pairingComponents hP hC
  have hle1 : #(pairingComponents P) ≤ 1 := by
    have hsum : ∑ C ∈ pairingComponents P, #C = k := sum_card_pairingComponents P
    have := sum_le_sum hge2; simp only [sum_const, smul_eq_mul, mul_comm, hsum] at this; omega
  let v₀ : Fin k := ⟨0, by omega⟩
  have hsupp : Function.support (pairingPropagatorProd u P) ⊆
      Set.range (fun (n : ℕ) (_ : Fin k) ↦ n) := fun idx hidx ↦ by
    have hc : ∀ C ∈ pairingComponents P, ∀ v ∈ C, ∀ w ∈ C, idx v = idx w :=
      by_contra fun hn ↦ hidx (pairingPropagatorProd_eq_zero_of_not_const hPp u hn)
    let Q := pairingCompPartition P
    exact ⟨idx v₀, funext fun w ↦ (hc _ (Q.part_mem.mpr (mem_univ v₀)) w
      ((card_le_one.mp hle1 _ (Q.part_mem.mpr (mem_univ w)) _ (Q.part_mem.mpr (mem_univ v₀))) ▸
        Q.mem_part (mem_univ w)) v₀ (Q.mem_part (mem_univ v₀))).symm⟩
  have hpcard : #P.parts = k := by have h1 := hPp.card_eq_two_mul; simp at h1; omega
  rw [pairingDiagramVal_def, ← Function.Injective.tsum_eq (g := fun (n : ℕ) (_ : Fin k) ↦ n)
    (fun _ _ h ↦ congrFun h v₀) hsupp, ← tsum_div_const]
  refine tsum_congr fun n ↦ ?_
  rw [pairingPropagatorProd_def, prod_congr rfl (g := fun _ ↦ u n / 2) fun B hB ↦ by
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (Finpartition.isPairing_iff.mp hPp B hB)
    exact (blockPropagator_pair u hxy _).trans (propagator_self u n), prod_const, hpcard, div_pow]

private lemma tsum_invRegBeta_pow (β : ℕ → ℝ) (ρ : ℝ → ℝ) (Λ : ℝ) (k : ℕ) :
    ∑' n : ℕ, (invRegBeta β ρ Λ n) ^ k = bSum k (regBeta β ρ Λ) := by
  rw [bSum_def]; simp [regBeta_inv_eq]

/-- Tadpole-free Wick contraction of `X`: vanishes identically. -/
@[simp] theorem wickOpNoTadpole_X (u : ℕ → ℝ) : wickOpNoTadpole u Polynomial.X = 0 := by
  rw [← pow_one (Polynomial.X : Polynomial ℂ), wickOpNoTadpole_X_pow,
    card_eq_zero.mp card_allNoTadpolePairings_small.2.1, sum_empty]
/-- Tadpole-free Wick contraction of `X^2`. -/
theorem wickOpNoTadpole_X_sq (u : ℕ → ℝ) :
    wickOpNoTadpole u (Polynomial.X ^ 2) = (((∑' n : ℕ, (u n) ^ 2) / 2 : ℝ) : ℂ) := by
  rw [wickOpNoTadpole_X_pow, sum_congr rfl (fun P hP ↦ congrArg Complex.ofReal
    (pairingDiagramVal_noTadpole_small (le_refl 2) (by omega) hP u)), sum_const,
    card_allNoTadpolePairings_small.2.2.1, nsmul_eq_mul]; push_cast; ring
/-- Tadpole-free Wick contraction of `X^3`. -/
theorem wickOpNoTadpole_X_cube (u : ℕ → ℝ) :
    wickOpNoTadpole u (Polynomial.X ^ 3) = ((∑' n : ℕ, (u n) ^ 3 : ℝ) : ℂ) := by
  rw [wickOpNoTadpole_X_pow, sum_congr rfl (fun P hP ↦ congrArg Complex.ofReal
    (pairingDiagramVal_noTadpole_small (by omega) (le_refl 3) hP u)), sum_const,
    card_allNoTadpolePairings_small.2.2.2, nsmul_eq_mul]; push_cast; ring
theorem wickOpNoTadpole_invRegBeta_X_sq (β : ℕ → ℝ) (ρ : ℝ → ℝ) (Λ : ℝ) :
    wickOpNoTadpole (invRegBeta β ρ Λ) (Polynomial.X ^ 2) =
      ((bSum 2 (regBeta β ρ Λ) / 2 : ℝ) : ℂ) := by
  rw [wickOpNoTadpole_X_sq, tsum_invRegBeta_pow]
theorem wickOpNoTadpole_invRegBeta_X_cube (β : ℕ → ℝ) (ρ : ℝ → ℝ) (Λ : ℝ) :
    wickOpNoTadpole (invRegBeta β ρ Λ) (Polynomial.X ^ 3) =
      ((bSum 3 (regBeta β ρ Λ) : ℝ) : ℂ) := by
  rw [wickOpNoTadpole_X_cube, tsum_invRegBeta_pow]

/-- Explicit value of `wickOp u X`. -/
theorem wickOp_X (u : ℕ → ℝ) : wickOp u Polynomial.X = (((∑' n : ℕ, u n) / 2 : ℝ) : ℂ) := by
  rw [← pow_one (Polynomial.X : Polynomial ℂ), wickOp_X_pow_eq_sum_wickOpNoTadpole]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, pow_one,
    Nat.choose_zero_right, Nat.choose_self, wickOpNoTadpole_one, wickOpNoTadpole_X]; push_cast; ring
/-- Explicit value of `wickOp u (X^2)`. -/
theorem wickOp_X_sq (u : ℕ → ℝ) : wickOp u (Polynomial.X ^ 2) =
    (((∑' n : ℕ, u n) ^ 2 / 4 + (∑' n : ℕ, (u n) ^ 2) / 2 : ℝ) : ℂ) := by
  rw [wickOp_X_pow_eq_sum_wickOpNoTadpole]; simp only [sum_range_succ, range_zero, sum_empty,
    zero_add, pow_zero, pow_one, Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right,
    wickOpNoTadpole_one, wickOpNoTadpole_X, wickOpNoTadpole_X_sq]; push_cast; ring
/-- Explicit value of `wickOp u (X^3)`. -/
theorem wickOp_X_cube (u : ℕ → ℝ) : wickOp u (Polynomial.X ^ 3) =
    (((∑' n : ℕ, u n) ^ 3 / 8 +
      3 / 4 * (∑' n : ℕ, u n) * (∑' n : ℕ, (u n) ^ 2) + ∑' n : ℕ, (u n) ^ 3 : ℝ) : ℂ) := by
  rw [wickOp_X_pow_eq_sum_wickOpNoTadpole]; simp only [sum_range_succ, range_zero, sum_empty,
    zero_add, pow_zero, pow_one, Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right,
    Nat.choose_succ_self_right 2, wickOpNoTadpole_one, wickOpNoTadpole_X, wickOpNoTadpole_X_sq,
    wickOpNoTadpole_X_cube]; push_cast; ring
theorem wickOp_invRegBeta_X (β : ℕ → ℝ) (ρ : ℝ → ℝ) (Λ : ℝ) :
    wickOp (invRegBeta β ρ Λ) Polynomial.X = ((bSum 1 (regBeta β ρ Λ) / 2 : ℝ) : ℂ) := by
  rw [wickOp_X]; simp [← tsum_invRegBeta_pow β ρ Λ 1]
theorem wickOp_invRegBeta_X_sq (β : ℕ → ℝ) (ρ : ℝ → ℝ) (Λ : ℝ) :
    wickOp (invRegBeta β ρ Λ) (Polynomial.X ^ 2) =
      (((bSum 1 (regBeta β ρ Λ)) ^ 2 / 4 + bSum 2 (regBeta β ρ Λ) / 2 : ℝ) : ℂ) := by
  rw [wickOp_X_sq]; simp [← tsum_invRegBeta_pow β ρ Λ 1, tsum_invRegBeta_pow]
theorem wickOp_invRegBeta_X_cube (β : ℕ → ℝ) (ρ : ℝ → ℝ) (Λ : ℝ) :
    wickOp (invRegBeta β ρ Λ) (Polynomial.X ^ 3) =
      (((bSum 1 (regBeta β ρ Λ)) ^ 3 / 8 + 3 / 4 * bSum 1 (regBeta β ρ Λ) *
        bSum 2 (regBeta β ρ Λ) + bSum 3 (regBeta β ρ Λ) : ℝ) : ℂ) := by
  rw [wickOp_X_cube]; simp [← tsum_invRegBeta_pow β ρ Λ 1, tsum_invRegBeta_pow]

end Papers.arxiv_2504_12818
