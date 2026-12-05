module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunfan Zhao, "Concentration Inequalities
   for Sub-Weibull Random Tensors", arXiv:2509.03439 (v2), https://arxiv.org/abs/2509.03439.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_03439.Basic

import PaperLib.Probability.Concentration.SubWeibullSum
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2509_03439.HansonWrightBase

/-!
# Sub-Exponential and Sub-Weibull Hanson–Wright Inequalities (`0 < α ≤ 1`)

This module formalizes the $0 < \alpha \le 1$ case of Section 3 (`def:2.4`, `thm:3.1`) of
*Concentration Inequalities for Sub-Weibull Random Tensors* (`arXiv:2509.03439v2`):
the off-diagonal $2^k$-moment induction for decoupled bilinear sub-Weibull forms and, via the
shared infrastructure in `HansonWrightBase`, the off-diagonal and full sub-exponential
Hanson–Wright tail bounds.

## Main definitions

* `offDiagMomentConst`: explicit constant in the decoupled $2^k$-moment bound ($0 < \alpha \le 1$).

## Main results

* `hanson_wright_offDiag_moments_subExp`: uniform $2^k$-moment bound for decoupled bilinear
  sub-Weibull forms ($0 < \alpha \le 1$).
* `hanson_wright_offDiag_tail_subExp`: off-diagonal Hanson–Wright tail for $0 < \alpha \le 1$.
* `hanson_wright_subExp`: full Hanson–Wright inequality for $0 < \alpha \le 1$ (`thm:3.1`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Matrix.Norms.L2Operator Matrix

namespace Papers.arxiv_2509_03439

/-! ### 1. Local Scalar, Moment, and Integrability Helpers -/

section SubExpHelpers

private lemma two_mul_le_exp {p : ℕ} : 2 * (p : ℝ) ≤ Real.exp (p : ℝ) := by
  have h1 := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg p) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
    pow_zero, pow_one, zero_add] at h1
  linarith [sq_nonneg ((p : ℝ) - 1)]

private lemma mul_pow_rpow_one_div {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) {q : ℕ} (hq : 0 < q) :
    (c ^ q * x) ^ (1 / (q : ℝ)) = c * x ^ (1 / (q : ℝ)) := by
  rw [Real.mul_rpow (pow_nonneg hc q) hx, ← Real.rpow_natCast c q, ← Real.rpow_mul hc,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hq.ne'), Real.rpow_one]

private lemma le_pow_of_rpow_one_div_le {x b : ℝ} (hx : 0 ≤ x) {q : ℕ} (hq : 0 < q)
    (h : x ^ (1 / (q : ℝ)) ≤ b) : x ≤ b ^ q :=
  (show (x ^ (1 / (q : ℝ))) ^ q = x by
    rw [← Real.rpow_natCast _ q, ← Real.rpow_mul hx,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hq.ne'), Real.rpow_one]).symm.trans_le
    (pow_le_pow_left₀ (Real.rpow_nonneg hx _) h q)

private lemma integrable_decoupled_abs_pow {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] {n p : ℕ} (hp : 1 ≤ p) (B : Matrix (Fin n) (Fin n) ℝ)
    {U : Fin n → Ω₁ → ℝ} {V : Fin n → Ω₂ → ℝ} (hUm : ∀ i, AEStronglyMeasurable (U i) μ₁)
    (hVm : ∀ j, AEStronglyMeasurable (V j) μ₂) (hUp : ∀ i, Integrable (fun ω₁ ↦ |U i ω₁| ^ p) μ₁)
    (hVp : ∀ j, Integrable (fun ω₂ ↦ |V j ω₂| ^ p) μ₂) :
    Integrable (fun p' : Ω₁ × Ω₂ ↦ |∑ i : Fin n, ∑ j : Fin n, B i j * U i p'.1 * V j p'.2| ^ p)
      (μ₁.prod μ₂) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [zero_pow (by omega : p ≠ 0)]
  · have : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn_pos⟩, ⟨0, hn_pos⟩)⟩
    have haes : AEStronglyMeasurable (fun p' : Ω₁ × Ω₂ ↦
        |∑ i : Fin n, ∑ j : Fin n, B i j * U i p'.1 * V j p'.2| ^ p) (μ₁.prod μ₂) :=
      ((Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
          (((hUm i).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst).const_mul (B i j)).mul
            ((hVm j).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).norm).pow p
    refine Integrable.mono' ((integrable_finsetSum (Finset.univ : Finset (Fin n × Fin n))
      fun q _ ↦ ((hUp q.1).mul_prod (hVp q.2)).const_mul (|B q.1 q.2| ^ p)).const_mul
      ((Fintype.card (Fin n × Fin n) : ℝ) ^ (p - 1))) haes (.of_forall fun p' ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) p)]
    exact ((pow_le_pow_left₀ (abs_nonneg _) ((Fintype.sum_prod_type (fun q : Fin n × Fin n ↦
        B q.1 q.2 * U q.1 p'.1 * V q.2 p'.2)).symm ▸ Finset.abs_sum_le_sum_abs _ _) p).trans
      (sum_pow_le_card_pow_mul_sum_pow Finset.univ Finset.univ_nonempty
        (fun q : Fin n × Fin n ↦ |B q.1 q.2 * U q.1 p'.1 * V q.2 p'.2|)
        (fun _ _ ↦ abs_nonneg _) hp)).trans_eq (by
      congr 1; exact Finset.sum_congr rfl fun q _ ↦ by rw [abs_mul, abs_mul, mul_pow, mul_pow,
        mul_assoc])

private lemma sum_mul_sq_expand {Ω : Type*} {n : ℕ} (a : Fin n → ℝ) (X : Fin n → Ω → ℝ) :
    (fun ω ↦ (∑ i : Fin n, a i * X i ω) ^ 2) =
      fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, (a i * a j) * (X i ω * X j ω) := by
  ext ω; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma integral_sum_mul_sq_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} (hindep : iIndepFun X μ)
    (hXm : ∀ i, AEStronglyMeasurable (X i) μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hint : ∀ i, Integrable (X i) μ) (hsq : ∀ i, Integrable (fun ω ↦ X i ω ^ 2) μ)
    (a : Fin n → ℝ) :
    Integrable (fun ω ↦ (∑ i : Fin n, a i * X i ω) ^ 2) μ ∧
      ∫ ω, (∑ i : Fin n, a i * X i ω) ^ 2 ∂μ = ∑ i : Fin n, a i ^ 2 * ∫ ω, X i ω ^ 2 ∂μ := by
  have hint_ij (i j : Fin n) : Integrable (fun ω ↦ (a i * a j) * (X i ω * X j ω)) μ := by
    by_cases hij : i = j
    · subst hij; simpa [sq] using (hsq i).const_mul (a i * a i)
    · exact (IndepFun.integrable_mul (hindep.indepFun hij) (hint i) (hint j)).const_mul _
  rw [sum_mul_sq_expand]
  refine ⟨integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j, ?_⟩
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j,
    Finset.sum_eq_single i (fun j _ hij ↦ by
      rw [integral_const_mul, IndepFun.integral_fun_mul_eq_mul_integral
        (hindep.indepFun hij.symm) (hXm i) (hXm j), hmean i, zero_mul, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ i) h), ← sq]
  simp_rw [← sq, integral_const_mul]

private lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
  refine Real.sqrt_le_sqrt ?_; rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

private lemma aestronglyMeasurable_finset_sup' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (hs : s.Nonempty) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun ω ↦ s.sup' hs (fun i ↦ f i ω)) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simpa using hf a (Finset.mem_insert_self a ∅)
    · rw [show (fun ω ↦ (insert a s).sup' hs (fun i ↦ f i ω)) =
          fun ω ↦ max (f a ω) (s.sup' hs' (fun i ↦ f i ω)) from
        funext fun ω ↦ Finset.sup'_insert hs' (fun i ↦ f i ω)]
      exact continuous_max.comp_aestronglyMeasurable
        ((hf a (Finset.mem_insert_self a s)).prodMk
          (ih hs' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma quadForm_transpose_mul_self_eq {Ω : Type*} {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (V : Fin n → Ω → ℝ) (ω : Ω) :
    ∑ i : Fin n, (∑ j : Fin n, M i j * V j ω) ^ 2 = quadForm (Mᵀ * M) V ω := by
  rw [quadForm_def]; simp_rw [sq, Finset.sum_mul, Finset.mul_sum, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

end SubExpHelpers

/-! ### 2. Off-Diagonal `2^k`-Moment Bound for `0 < α ≤ 1` -/

section SubExpOffDiagMoments

private noncomputable def swSumK0 (α : ℝ) : ℝ :=
  4 * Real.exp 1 * (4 : ℝ) ^ (1 / α - 1) * α ^ (-1 / α)

private lemma swSumK0_pos {α : ℝ} (hα : 0 < α) : 0 < swSumK0 α := by dsimp [swSumK0]; positivity

/-- Explicit constant in the sub-exponential off-diagonal `2^k`-moment bound (`0 < α ≤ 1`). -/
noncomputable def offDiagMomentConst (α : ℝ) : ℝ :=
  let K₀ := swSumK0 α; let K₀' := swSumK0 (α / 2); let S₀ := sqCenteredScale α
  let M₂ := Real.sqrt (sqMomentFactor α); let cBase := sqMomentFactor α / Real.sqrt 2
  let cDiag := 2 * K₀ * (M₂ + 2 * Real.sqrt (K₀' * S₀))
  let cInf := 4 * K₀ ^ 2 * Real.exp (2 / α - 1 / 2); let aOff := 4 * Real.sqrt 2 * K₀
  max cBase (max (4 * aOff ^ 2) (2 * (cDiag + cInf)))

/-- Positivity of `offDiagMomentConst α` for `0 < α`. -/
theorem offDiagMomentConst_pos {α : ℝ} (hα : 0 < α) : 0 < offDiagMomentConst α := by
  dsimp [offDiagMomentConst]; have hK₀ := swSumK0_pos hα
  exact lt_of_lt_of_le (by positivity : 0 < 4 * (4 * Real.sqrt 2 * swSumK0 α) ^ 2)
    (le_trans (le_max_left _ _) (le_max_right _ _))

private lemma integral_sum_mul_sq_le_sqMomentFactor {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {α : ℝ} (hα0 : 0 < α) {n : ℕ} {X : Fin n → Ω → ℝ}
    (hind : iIndepFun X μ) (hXm : ∀ i, AEStronglyMeasurable (X i) μ)
    (hm : ∀ i, ∫ ω, X i ω ∂μ = 0) (hmem : ∀ i, MemOrliczPsi α (X i) μ)
    (hn : ∀ i, psiOrliczNorm α (X i) μ ≤ 1) (a : Fin n → ℝ) :
    ∫ ω, (∑ i : Fin n, a i * X i ω) ^ 2 ∂μ ≤ sqMomentFactor α * ∑ i : Fin n, a i ^ 2 := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  rw [(integral_sum_mul_sq_of_iIndepFun hind hXm hm (fun i ↦ (hmem i).integrable hα0 (hXm i))
    (fun i ↦ integrable_sq_of_memOrliczPsi hα0 (hXm i) (hmem i)) a).2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_; rw [mul_comm (sqMomentFactor α)]
  exact mul_le_mul_of_nonneg_left ((integral_sq_le_sqMomentFactor hα0 (hXm i) (hmem i)
    (hn i)).trans_eq (by rw [one_pow, mul_one])) (sq_nonneg _)

private lemma base_moment_bound {α : ℝ} (hα0 : 0 < α) {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {n : ℕ}
    {U : Fin n → Ω₁ → ℝ} {V : Fin n → Ω₂ → ℝ}
    (hind₁ : iIndepFun U μ₁) (hind₂ : iIndepFun V μ₂)
    (hUm : ∀ i, AEStronglyMeasurable (U i) μ₁) (hVm : ∀ j, AEStronglyMeasurable (V j) μ₂)
    (hm₁ : ∀ i, ∫ ω₁, U i ω₁ ∂μ₁ = 0) (hm₂ : ∀ j, ∫ ω₂, V j ω₂ ∂μ₂ = 0)
    (hmem₁ : ∀ i, MemOrliczPsi α (U i) μ₁) (hmem₂ : ∀ j, MemOrliczPsi α (V j) μ₂)
    (hn₁ : ∀ i, psiOrliczNorm α (U i) μ₁ ≤ 1) (hn₂ : ∀ j, psiOrliczNorm α (V j) μ₂ ≤ 1)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    (∫ p' : Ω₁ × Ω₂,
        |∑ i : Fin n, ∑ j : Fin n, M i j * U i p'.1 * V j p'.2| ^ (2 ^ 1) ∂(μ₁.prod μ₂)) ^
        (1 / ((2 ^ 1 : ℕ) : ℝ)) ≤
      offDiagMomentConst α * (Real.sqrt ((2 ^ 1 : ℕ) : ℝ) * QuadraticConc.frobeniusNorm M +
        ((2 ^ 1 : ℕ) : ℝ) ^ (2 / α) * ‖M‖) := by
  have : IsProbabilityMeasure μ₁ := hind₁.isProbabilityMeasure
  have : IsProbabilityMeasure μ₂ := hind₂.isProbabilityMeasure
  have hsq_eq (p' : Ω₁ × Ω₂) : |∑ i : Fin n, ∑ j : Fin n, M i j * U i p'.1 * V j p'.2| ^ 2 =
      (∑ i : Fin n, (∑ j : Fin n, M i j * V j p'.2) * U i p'.1) ^ 2 := by
    rw [sq_abs]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hprod_int' : Integrable (fun p' : Ω₁ × Ω₂ ↦
      (∑ i : Fin n, (∑ j : Fin n, M i j * V j p'.2) * U i p'.1) ^ 2) (μ₁.prod μ₂) :=
    (integrable_decoupled_abs_pow one_le_two M hUm hVm
      (fun i ↦ integrable_abs_pow_of_memOrliczPsi hα0 (hUm i) (hmem₁ i) 2)
      (fun j ↦ integrable_abs_pow_of_memOrliczPsi hα0 (hVm j) (hmem₂ j) 2)).congr
      (.of_forall hsq_eq)
  have hinner_int (i : Fin n) : Integrable (fun ω₂ ↦ (∑ j : Fin n, M i j * V j ω₂) ^ 2) μ₂ :=
    (integral_sum_mul_sq_of_iIndepFun hind₂ hVm hm₂ (fun j ↦ (hmem₂ j).integrable hα0 (hVm j))
      (fun j ↦ integrable_sq_of_memOrliczPsi hα0 (hVm j) (hmem₂ j)) (M i)).1
  have hint_tot : ∫ p' : Ω₁ × Ω₂,
      |∑ i : Fin n, ∑ j : Fin n, M i j * U i p'.1 * V j p'.2| ^ (2 ^ 1) ∂(μ₁.prod μ₂) ≤
      (sqMomentFactor α * QuadraticConc.frobeniusNorm M) ^ 2 := by
    rw [pow_one]; simp_rw [hsq_eq]; rw [integral_prod_symm _ hprod_int']
    calc ∫ ω₂, ∫ ω₁, (∑ i : Fin n, (∑ j : Fin n, M i j * V j ω₂) * U i ω₁) ^ 2 ∂μ₁ ∂μ₂
        ≤ ∫ ω₂, sqMomentFactor α * ∑ i : Fin n, (∑ j : Fin n, M i j * V j ω₂) ^ 2 ∂μ₂ :=
          integral_mono hprod_int'.integral_prod_right
            ((integrable_finsetSum Finset.univ fun i _ ↦ hinner_int i).const_mul _)
            (fun ω₂ ↦ integral_sum_mul_sq_le_sqMomentFactor hα0 hind₁ hUm hm₁ hmem₁ hn₁ _)
      _ = sqMomentFactor α * ∑ i : Fin n, ∫ ω₂, (∑ j : Fin n, M i j * V j ω₂) ^ 2 ∂μ₂ := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hinner_int i]
      _ ≤ sqMomentFactor α * ∑ i : Fin n, sqMomentFactor α * ∑ j : Fin n, M i j ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            integral_sum_mul_sq_le_sqMomentFactor hα0 hind₂ hVm hm₂ hmem₂ hn₂ (M i))
            (sqMomentFactor_pos hα0).le
      _ = (sqMomentFactor α * QuadraticConc.frobeniusNorm M) ^ 2 := by
          rw [← Finset.mul_sum, mul_pow, QuadraticConc.frobeniusNorm_sq,
            QuadraticConc.frobeniusNormSq_def]; ring
  have hrpow : (∫ p' : Ω₁ × Ω₂,
      |∑ i : Fin n, ∑ j : Fin n, M i j * U i p'.1 * V j p'.2| ^ (2 ^ 1) ∂(μ₁.prod μ₂)) ^
      (1 / ((2 ^ 1 : ℕ) : ℝ)) ≤ sqMomentFactor α * QuadraticConc.frobeniusNorm M := by
    rw [show (1 / ((2 ^ 1 : ℕ) : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_sqrt hint_tot).trans_eq (Real.sqrt_sq
      (mul_nonneg (sqMomentFactor_pos hα0).le (QuadraticConc.frobeniusNorm_nonneg M)))
  have hsq2 : sqMomentFactor α ≤ offDiagMomentConst α * Real.sqrt ((2 ^ 1 : ℕ) : ℝ) := by
    rw [show ((2 ^ 1 : ℕ) : ℝ) = 2 by norm_num]
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _ : sqMomentFactor α / Real.sqrt 2 ≤
      offDiagMomentConst α) (Real.sqrt_nonneg 2)).trans_eq'
      (div_mul_cancel₀ _ (Real.sqrt_pos.mpr zero_lt_two).ne')
  refine hrpow.trans ((mul_le_mul_of_nonneg_right hsq2
    (QuadraticConc.frobeniusNorm_nonneg M)).trans ?_)
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
    (offDiagMomentConst_pos hα0).le

private lemma l2_step_scalar_combine {α K₀ K₀' S₀ M₂ C F No E D_lp O_lp Q_lp : ℝ}
    {m q : ℕ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hK₀ : 0 ≤ K₀) (hK₀' : 0 ≤ K₀') (hS₀ : 0 ≤ S₀)
    (hM₂ : 0 ≤ M₂) (hC : 0 ≤ C) (hF : 0 ≤ F) (hNo : 0 ≤ No) (hm : 1 ≤ m) (hq : q = 2 * m)
    (hE0 : 0 ≤ E) (hD0 : 0 ≤ D_lp) (hO0 : 0 ≤ O_lp) (hQ_le : Q_lp ≤ E + D_lp + O_lp)
    (hE_bd : E ≤ M₂ ^ 2 * F ^ 2)
    (hD_bd : D_lp ≤ K₀' * S₀ * (Real.sqrt (m : ℝ) * No * F + (m : ℝ) ^ (2 / α) * No ^ 2))
    (hO_bd : O_lp ≤ 4 * C * (Real.sqrt (m : ℝ) * No * F + 2 * (m : ℝ) ^ (2 / α) * No ^ 2)) :
    K₀ * Real.sqrt (q : ℝ) * Real.sqrt Q_lp ≤
      (2 * K₀ * (M₂ + 2 * Real.sqrt (K₀' * S₀)) + 4 * Real.sqrt 2 * K₀ * Real.sqrt C) *
        (Real.sqrt (q : ℝ) * F + (q : ℝ) ^ (2 / α) * No) := by
  have hpr_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqr_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqr_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hpr_le_qr : (m : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : m ≤ q)
  set S : ℝ := Real.sqrt (q : ℝ) * F + (q : ℝ) ^ (2 / α) * No
  have hS0 : 0 ≤ S := by positivity
  have hqNo : (q : ℝ) ^ (2 / α) * No ≤ S := le_add_of_nonneg_left (by positivity)
  have hcross : Real.sqrt (q : ℝ) * Real.sqrt (Real.sqrt (m : ℝ) * No * F) ≤ S / 2 := by
    have hsq_half : Real.sqrt (Real.sqrt (m : ℝ) * No * F) ≤ (F + Real.sqrt (m : ℝ) * No) / 2 := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (F + Real.sqrt (m : ℝ) * No) / 2)]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (F - Real.sqrt (m : ℝ) * No)])
    have hq_exp : (1 : ℝ) ≤ 2 / α := (le_div_iff₀ hα0).mpr (by linarith)
    have hprod_pr : Real.sqrt (q : ℝ) * Real.sqrt (m : ℝ) ≤ (q : ℝ) ^ (2 / α) :=
      ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hpr_le_qr) (Real.sqrt_nonneg _)).trans_eq
        (Real.mul_self_sqrt hqr_pos.le)).trans
        ((Real.rpow_one (q : ℝ)).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hqr_ge1 hq_exp))
    calc Real.sqrt (q : ℝ) * Real.sqrt (Real.sqrt (m : ℝ) * No * F)
        ≤ Real.sqrt (q : ℝ) * ((F + Real.sqrt (m : ℝ) * No) / 2) :=
          mul_le_mul_of_nonneg_left hsq_half (Real.sqrt_nonneg _)
      _ = (Real.sqrt (q : ℝ) * F + Real.sqrt (q : ℝ) * Real.sqrt (m : ℝ) * No) / 2 := by ring
      _ ≤ (Real.sqrt (q : ℝ) * F + (q : ℝ) ^ (2 / α) * No) / 2 := by gcongr
      _ = S / 2 := rfl
  have hdiag_pow : Real.sqrt (q : ℝ) * ((m : ℝ) ^ (1 / α) * No) ≤ (q : ℝ) ^ (2 / α) * No := by
    rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ hNo
    rw [Real.sqrt_eq_rpow]
    refine ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hpr_pos.le hpr_le_qr (by positivity))
      (by positivity)).trans_eq (Real.rpow_add hqr_pos _ _).symm).trans
      (Real.rpow_le_rpow_of_exponent_le hqr_ge1 ?_)
    have hhalf : (1 / 2 : ℝ) ≤ 1 / α := by rw [div_le_div_iff₀ zero_lt_two hα0]; linarith
    rw [show (2 : ℝ) / α = 2 * (1 / α) by ring]; linarith
  have hquad_rt (d : ℝ) (hd : 0 ≤ d) (Y : ℝ)
      (hY : Y ≤ Real.sqrt (m : ℝ) * No * F + d ^ 2 * (m : ℝ) ^ (2 / α) * No ^ 2) :
      Real.sqrt (q : ℝ) * Real.sqrt Y ≤ (1 / 2 + d) * S := by
    have hrt :
        Real.sqrt Y ≤ Real.sqrt (Real.sqrt (m : ℝ) * No * F) + d * (m : ℝ) ^ (1 / α) * No := by
      refine (Real.sqrt_le_sqrt hY).trans
        ((sqrt_add_le (by positivity) (by positivity)).trans_eq ?_)
      congr 1; rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd,
        Real.sqrt_sq hNo, Real.sqrt_eq_rpow, ← Real.rpow_mul hpr_pos.le,
        show (2 / α) * (1 / 2 : ℝ) = 1 / α by ring, mul_assoc]
    exact ((mul_le_mul_of_nonneg_left hrt (Real.sqrt_nonneg _)).trans_eq (by ring)).trans
      ((add_le_add hcross (mul_le_mul_of_nonneg_left (hdiag_pow.trans hqNo) hd)).trans_eq
        (by ring))
  have hE_rt : Real.sqrt (q : ℝ) * Real.sqrt E ≤ 2 * M₂ * S := by
    have hrt : Real.sqrt E ≤ M₂ * F := (Real.sqrt_le_sqrt hE_bd).trans_eq
      (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hM₂, Real.sqrt_sq hF])
    have h1 : Real.sqrt (q : ℝ) * Real.sqrt E ≤ M₂ * S :=
      ((mul_le_mul_of_nonneg_left hrt (Real.sqrt_nonneg _)).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hM₂)
    linarith [mul_nonneg hM₂ hS0]
  have hD_rt : Real.sqrt (q : ℝ) * Real.sqrt D_lp ≤ 4 * Real.sqrt (K₀' * S₀) * S := by
    have hq_rt := (hquad_rt 1 zero_le_one _ (by rw [one_pow, one_mul])).trans
      (mul_le_mul_of_nonneg_right (by norm_num : (1 / 2 + 1 : ℝ) ≤ 2) hS0)
    have h1 : Real.sqrt (q : ℝ) * Real.sqrt D_lp ≤ 2 * Real.sqrt (K₀' * S₀) * S := by
      refine (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hD_bd).trans_eq
        (Real.sqrt_mul (by positivity) _)) (Real.sqrt_nonneg _)).trans ?_
      rw [mul_left_comm]
      exact (mul_le_mul_of_nonneg_left hq_rt (Real.sqrt_nonneg _)).trans_eq (by ring)
    linarith [mul_nonneg (Real.sqrt_nonneg (K₀' * S₀)) hS0]
  have hO_rt : Real.sqrt (q : ℝ) * Real.sqrt O_lp ≤ 4 * Real.sqrt 2 * Real.sqrt C * S := by
    have hrt : Real.sqrt O_lp ≤ 2 * Real.sqrt C *
        Real.sqrt (Real.sqrt (m : ℝ) * No * F + 2 * (m : ℝ) ^ (2 / α) * No ^ 2) :=
      (Real.sqrt_le_sqrt hO_bd).trans_eq (by
        rw [Real.sqrt_mul (by positivity), show (4 : ℝ) * C = 2 ^ 2 * C by ring,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two])
    have hq_rt := (hquad_rt (Real.sqrt 2) (Real.sqrt_nonneg 2) _
        (by rw [Real.sq_sqrt zero_le_two])).trans (mul_le_mul_of_nonneg_right
      (by linarith [Real.one_le_sqrt.mpr one_le_two] : 1 / 2 + Real.sqrt 2 ≤ 2 * Real.sqrt 2) hS0)
    exact (mul_le_mul_of_nonneg_left hrt (Real.sqrt_nonneg _)).trans
      (by rw [mul_left_comm]; exact (mul_le_mul_of_nonneg_left hq_rt
        (by positivity)).trans_eq (by ring))
  have htot_rt : Real.sqrt Q_lp ≤ Real.sqrt E + Real.sqrt D_lp + Real.sqrt O_lp := by
    have h1 := (Real.sqrt_le_sqrt hQ_le).trans (sqrt_add_le (add_nonneg hE0 hD0) hO0)
    linarith [sqrt_add_le hE0 hD0]
  have h1 : Real.sqrt (q : ℝ) * Real.sqrt Q_lp ≤
      Real.sqrt (q : ℝ) * Real.sqrt E + Real.sqrt (q : ℝ) * Real.sqrt D_lp +
        Real.sqrt (q : ℝ) * Real.sqrt O_lp :=
    (mul_le_mul_of_nonneg_left htot_rt (Real.sqrt_nonneg _)).trans_eq (by ring)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left h1 hK₀).trans ((mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hE_rt hD_rt) hO_rt) hK₀).trans_eq (by dsimp [S]; ring))

private lemma linf_step_scalar_combine {α K₀ F No : ℝ} {m : ℕ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hF : 0 ≤ F) (hNo : 0 ≤ No) (hm2 : 2 ≤ m) :
    K₀ * ((2 * m : ℕ) : ℝ) ^ (1 / α) * (2 * K₀ * ((2 * m : ℕ) : ℝ) ^ (1 / α) *
        (F ^ (1 / (m : ℝ)) * No ^ (1 - 1 / (m : ℝ)))) ≤
      4 * K₀ ^ 2 * Real.exp (2 / α - 1 / 2) *
        (Real.sqrt ((2 * m : ℕ) : ℝ) * F + ((2 * m : ℕ) : ℝ) ^ (2 / α) * No) := by
  set q : ℕ := 2 * m
  have hpr_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpr_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hqr_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_nn : 0 ≤ 2 / α - 1 / 2 := by
    have : (1 : ℝ) ≤ 1 / α := (one_le_div hα0).mpr hα1
    rw [show (2 : ℝ) / α = 2 * (1 / α) by ring]; linarith
  have hexp_q : (q : ℝ) ^ ((2 / α - 1 / 2) / (m : ℝ)) ≤ Real.exp (2 / α - 1 / 2) := by
    have hq_1p : (q : ℝ) ^ (1 / (m : ℝ)) ≤ Real.exp 1 := by
      have h2m : (q : ℝ) ≤ Real.exp (m : ℝ) := by
        rw [show (q : ℝ) = 2 * (m : ℝ) by dsimp [q]; push_cast; ring]
        exact two_mul_le_exp
      have h3 := Real.rpow_le_rpow hqr_pos.le h2m (by positivity : 0 ≤ 1 / (m : ℝ))
      rwa [← Real.exp_mul, mul_one_div_cancel hpr_pos.ne'] at h3
    have h4 := Real.rpow_le_rpow (by positivity) hq_1p hexp_nn
    rwa [← Real.rpow_mul hqr_pos.le, one_div_mul_eq_div, ← Real.exp_mul, one_mul] at h4
  have hyoung :
      (Real.sqrt (q : ℝ) * F) ^ (1 / (m : ℝ)) * ((q : ℝ) ^ (2 / α) * No) ^ (1 - 1 / (m : ℝ)) ≤
        Real.sqrt (q : ℝ) * F + (q : ℝ) ^ (2 / α) * No := by
    have hw1 : 0 ≤ 1 / (m : ℝ) := by positivity
    have hm1 : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hpr_pos.le
    exact (Real.geom_mean_le_arith_mean2_weighted hw1 (sub_nonneg.mpr hm1)
      (mul_nonneg (Real.sqrt_nonneg _) hF) (mul_nonneg (Real.rpow_nonneg hqr_pos.le _) hNo)
      (by ring)).trans (add_le_add
        (mul_le_of_le_one_left (mul_nonneg (Real.sqrt_nonneg _) hF) hm1)
        (mul_le_of_le_one_left (mul_nonneg (Real.rpow_nonneg hqr_pos.le _) hNo)
          (sub_le_self 1 hw1)))
  have hsplit_q : (q : ℝ) ^ (2 / α) * F ^ (1 / (m : ℝ)) * No ^ (1 - 1 / (m : ℝ)) =
      (q : ℝ) ^ ((2 / α - 1 / 2) / (m : ℝ)) *
        ((Real.sqrt (q : ℝ) * F) ^ (1 / (m : ℝ)) *
          ((q : ℝ) ^ (2 / α) * No) ^ (1 - 1 / (m : ℝ))) := by
    rw [Real.mul_rpow (Real.sqrt_nonneg _) hF, Real.mul_rpow (Real.rpow_nonneg hqr_pos.le _) hNo,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hqr_pos.le, ← Real.rpow_mul hqr_pos.le]
    have hq_exp : (q : ℝ) ^ (2 / α) = (q : ℝ) ^ ((2 / α - 1 / 2) / (m : ℝ)) *
        ((q : ℝ) ^ ((1 / 2 : ℝ) * (1 / (m : ℝ))) * (q : ℝ) ^ (2 / α * (1 - 1 / (m : ℝ)))) := by
      rw [← Real.rpow_add hqr_pos _ _, ← Real.rpow_add hqr_pos _ _]
      congr 1; field_simp [hpr_pos.ne']; ring
    conv_lhs => rw [hq_exp]
    ring
  have hq2 : (q : ℝ) ^ (1 / α) * (q : ℝ) ^ (1 / α) = (q : ℝ) ^ (2 / α) := by
    rw [← Real.rpow_add hqr_pos (1 / α) (1 / α)]; congr 1; ring
  calc K₀ * (q : ℝ) ^ (1 / α) *
        (2 * K₀ * (q : ℝ) ^ (1 / α) * (F ^ (1 / (m : ℝ)) * No ^ (1 - 1 / (m : ℝ))))
      = 2 * K₀ ^ 2 * ((q : ℝ) ^ (2 / α) * F ^ (1 / (m : ℝ)) * No ^ (1 - 1 / (m : ℝ))) := by
        calc _ = 2 * K₀ ^ 2 * (((q : ℝ) ^ (1 / α) * (q : ℝ) ^ (1 / α)) *
              (F ^ (1 / (m : ℝ)) * No ^ (1 - 1 / (m : ℝ)))) := by ring
          _ = _ := by rw [hq2]; ring
    _ ≤ 2 * K₀ ^ 2 *
          (Real.exp (2 / α - 1 / 2) * (Real.sqrt (q : ℝ) * F + (q : ℝ) ^ (2 / α) * No)) := by
        rw [hsplit_q]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hexp_q hyoung (by positivity) (by positivity))
          (by positivity)
    _ ≤ 4 * K₀ ^ 2 * Real.exp (2 / α - 1 / 2) *
          (Real.sqrt (q : ℝ) * F + (q : ℝ) ^ (2 / α) * No) := by
        have hpos :
            0 ≤ Real.exp (2 / α - 1 / 2) * (Real.sqrt (q : ℝ) * F + (q : ℝ) ^ (2 / α) * No) := by
          positivity
        exact (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg K₀] :
          2 * K₀ ^ 2 ≤ 4 * K₀ ^ 2) hpos).trans_eq (by ring)

private lemma offDiag_moments_step_l2 {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {Ω₂ : Type*} [MeasurableSpace Ω₂] {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂]
    {n : ℕ} (hn_pos : 0 < n) {V : Fin n → Ω₂ → ℝ} (hind₂ : iIndepFun V μ₂)
    (hVm : ∀ j, AEStronglyMeasurable (V j) μ₂)
    (hmem₂ : ∀ j, MemOrliczPsi α (V j) μ₂) (hn₂ : ∀ j, psiOrliczNorm α (V j) μ₂ ≤ 1)
    (M : Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (hk : 1 ≤ k)
    (ih : ∀ B : Matrix (Fin n) (Fin n) ℝ,
      (∫ q' : Ω₂ × Ω₂, |∑ i : Fin n, ∑ j : Fin n, B i j * V i q'.1 * V j q'.2| ^ (2 ^ k)
          ∂(μ₂.prod μ₂)) ^ (1 / ((2 ^ k : ℕ) : ℝ)) ≤
        offDiagMomentConst α * (Real.sqrt ((2 ^ k : ℕ) : ℝ) * QuadraticConc.frobeniusNorm B +
          ((2 ^ k : ℕ) : ℝ) ^ (2 / α) * ‖B‖)) :
    let q : ℕ := 2 ^ (k + 1)
    let K₀ := swSumK0 α; let K₀' := swSumK0 (α / 2); let S₀ := sqCenteredScale α
    let M₂ := Real.sqrt (sqMomentFactor α)
    let cDiag := 2 * K₀ * (M₂ + 2 * Real.sqrt (K₀' * S₀)); let aOff := 4 * Real.sqrt 2 * K₀
    let A : Ω₂ → ℝ := fun ω₂ ↦
      K₀ * Real.sqrt (q : ℝ) * Real.sqrt (∑ i : Fin n, (∑ j : Fin n, M i j * V j ω₂) ^ 2)
    Integrable (fun ω₂ ↦ |A ω₂| ^ q) μ₂ ∧
      (∫ ω₂, |A ω₂| ^ q ∂μ₂) ^ (1 / (q : ℝ)) ≤
        (cDiag + aOff * Real.sqrt (offDiagMomentConst α)) *
          (Real.sqrt (q : ℝ) * QuadraticConc.frobeniusNorm M + (q : ℝ) ^ (2 / α) * ‖M‖) := by
  intro q K₀ K₀' S₀ M₂ cDiag aOff A
  let m : ℕ := 2 ^ k
  have hm1 : 1 ≤ m := Nat.one_le_pow k 2 (by omega)
  have hq_eq : q = 2 * m := by dsimp [q, m]; rw [pow_succ']
  have hpr_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqr_eq_2pr : (q : ℝ) = 2 * (m : ℝ) := by rw [hq_eq]; push_cast; ring
  let v : Fin n → Ω₂ → ℝ := fun i ω₂ ↦ ∑ j : Fin n, M i j * V j ω₂
  have hvm (i : Fin n) : AEStronglyMeasurable (v i) μ₂ :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ (hVm j).const_mul (M i j)
  have hv_int (i : Fin n) : Integrable (fun ω₂ ↦ |v i ω₂| ^ q) μ₂ :=
    integrable_row_sum_pow hα0 (by omega) hVm hmem₂ (M i)
  have hK₀ : 0 < K₀ := swSumK0_pos hα0
  have hA_eq (ω₂ : Ω₂) :
      |A ω₂| ^ q = (K₀ * Real.sqrt (q : ℝ)) ^ q * (∑ i : Fin n, v i ω₂ ^ 2) ^ m := by
    rw [abs_of_nonneg (by dsimp only [A]; positivity)]; dsimp only [A]
    rw [mul_pow]; congr 1
    rw [hq_eq, pow_mul, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hA_meas : AEStronglyMeasurable (fun ω₂ ↦ |A ω₂| ^ q) μ₂ :=
    (((Real.continuous_sqrt.comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ (hvm i).pow 2)).const_mul
        _).norm).pow q
  have hA_int : Integrable (fun ω₂ ↦ |A ω₂| ^ q) μ₂ := by
    have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
    refine Integrable.mono' ((integrable_finsetSum Finset.univ fun i _ ↦ hv_int i).const_mul
      ((K₀ * Real.sqrt (q : ℝ)) ^ q * (n : ℝ) ^ (m - 1))) hA_meas (.of_forall fun ω₂ ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) q), hA_eq ω₂]
    have hs := sum_pow_le_card_pow_mul_sum_pow (Finset.univ : Finset (Fin n))
      Finset.univ_nonempty (fun i ↦ v i ω₂ ^ 2) (fun _ _ ↦ sq_nonneg _) hm1
    simp only [Finset.card_univ, Fintype.card_fin] at hs
    have hs' :
        (∑ i : Fin n, v i ω₂ ^ 2) ^ m ≤ (n : ℝ) ^ (m - 1) * ∑ i : Fin n, |v i ω₂| ^ q :=
      hs.trans_eq (by
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [hq_eq, pow_mul, sq_abs])
    exact (mul_le_mul_of_nonneg_left hs' (by positivity)).trans_eq (by ring)
  refine ⟨hA_int, ?_⟩
  let N : Matrix (Fin n) (Fin n) ℝ := Mᵀ * M
  have hNii (i : Fin n) : 0 ≤ N i i := by
    dsimp [N]; simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hA_pull : (∫ ω₂, |A ω₂| ^ q ∂μ₂) ^ (1 / (q : ℝ)) =
      K₀ * Real.sqrt (q : ℝ) * Real.sqrt ((∫ ω₂, |quadForm N V ω₂| ^ m ∂μ₂) ^ (1 / (m : ℝ))) := by
    rw [show ∫ ω₂, |A ω₂| ^ q ∂μ₂ = (K₀ * Real.sqrt (q : ℝ)) ^ q * ∫ ω₂, |quadForm N V ω₂| ^ m ∂μ₂
        from by
      rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun ω₂ ↦ ?_); dsimp only
      rw [hA_eq ω₂, quadForm_transpose_mul_self_eq M V ω₂,
        abs_of_nonneg ((quadForm_transpose_mul_self_eq M V ω₂).symm ▸
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)],
      mul_pow_rpow_one_div (by positivity) (integral_nonneg fun _ ↦ by positivity) (by omega),
      show (1 / (q : ℝ)) = (1 / (m : ℝ)) * (1 / 2 : ℝ) by rw [hqr_eq_2pr]; ring,
      Real.rpow_mul (integral_nonneg fun _ ↦ by positivity), ← Real.sqrt_eq_rpow]
  let E : ℝ := ∑ i : Fin n, N i i * ∫ ω₂, V i ω₂ ^ 2 ∂μ₂
  let D : Ω₂ → ℝ := fun ω₂ ↦ ∑ i : Fin n, N i i * (V i ω₂ ^ 2 - ∫ ω', V i ω' ^ 2 ∂μ₂)
  let O : Ω₂ → ℝ := fun ω₂ ↦ quadForm N.offDiagPart V ω₂
  have hDm : AEStronglyMeasurable D μ₂ := Finset.aestronglyMeasurable_fun_sum Finset.univ
    fun i _ ↦ (((hVm i).pow 2).sub aestronglyMeasurable_const).const_mul (N i i)
  have hD_memLp : MemLp D (m : ℝ≥0∞) μ₂ := by
    rw [show D = ∑ i : Fin n, fun ω₂ ↦ N i i * (V i ω₂ ^ 2 - ∫ ω', V i ω' ^ 2 ∂μ₂) from
      funext fun _ ↦ by simp [D]]
    exact memLp_sum_finset Finset.univ fun i _ ↦ (memLp_nat_of_memOrliczPsi (half_pos hα0)
      (((hVm i).pow 2).sub aestronglyMeasurable_const) (memOrliczPsi_sq_sub_integral hα0
        (hα1.trans one_le_two) one_pos (hVm i) (hmem₂ i) (hn₂ i)).1 m).const_mul (N i i)
  have hE0 : 0 ≤ E :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hNii i) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hmink : (∫ ω₂, |quadForm N V ω₂| ^ m ∂μ₂) ^ (1 / (m : ℝ)) ≤
      E + (∫ ω₂, |D ω₂| ^ m ∂μ₂) ^ (1 / (m : ℝ)) + (∫ ω₂, |O ω₂| ^ m ∂μ₂) ^ (1 / (m : ℝ)) := by
    have hE_eq : (∫ _ : Ω₂, |E| ^ m ∂μ₂) ^ (1 / (m : ℝ)) = E := by
      rw [integral_const, probReal_univ, one_smul, ← Real.rpow_natCast |E| m,
        ← Real.rpow_mul (abs_nonneg E), mul_one_div_cancel hpr_pos.ne', Real.rpow_one,
        abs_of_nonneg hE0]
    have h1 := rpow_integral_abs_add_pow_le hm1 (aestronglyMeasurable_const.add hDm)
      (aestronglyMeasurable_quadForm N.offDiagPart hVm)
      (integrable_abs_pow_of_memLp (by omega) ((memLp_const E).add hD_memLp))
    have h2 := rpow_integral_abs_add_pow_le hm1 aestronglyMeasurable_const hDm
      (integrable_const (|E| ^ m))
    rw [hE_eq] at h2
    have hsplit (ω₂ : Ω₂) : quadForm N V ω₂ = (E + D ω₂) + O ω₂ := by
      rw [quadForm_eq_diag_add_offDiag]; dsimp [E, D, O]; rw [← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [show (fun ω₂ ↦ |quadForm N V ω₂| ^ m) = fun ω₂ ↦ |(E + D ω₂) + O ω₂| ^ m from
      funext fun ω₂ ↦ by rw [hsplit ω₂]]
    exact h1.trans (add_le_add h2 le_rfl)
  have hE_bd : E ≤ M₂ ^ 2 * QuadraticConc.frobeniusNorm M ^ 2 := by
    rw [Real.sq_sqrt (sqMomentFactor_pos hα0).le]
    calc E ≤ ∑ i : Fin n, sqMomentFactor α * N i i := Finset.sum_le_sum fun i _ ↦ by
          rw [mul_comm (sqMomentFactor α)]
          exact mul_le_mul_of_nonneg_left
            ((integral_sq_le_sqMomentFactor hα0 (hVm i) (hmem₂ i) (hn₂ i)).trans_eq (by ring))
            (hNii i)
      _ = sqMomentFactor α * QuadraticConc.frobeniusNorm M ^ 2 := by
          rw [← Finset.mul_sum, QuadraticConc.frobeniusNorm_sq, QuadraticConc.frobeniusNormSq_def]
          congr 1; simp_rw [N, Matrix.mul_apply, Matrix.transpose_apply,
            ← sq]; exact Finset.sum_comm
  have hD_bd : (∫ ω₂, |D ω₂| ^ m ∂μ₂) ^ (1 / (m : ℝ)) ≤
      K₀' * S₀ *
        (Real.sqrt (m : ℝ) * ‖M‖ * QuadraticConc.frobeniusNorm M +
          (m : ℝ) ^ (2 / α) * ‖M‖ ^ 2) := by
    have hm_halves : m = 2 * 2 ^ (k - 1) := by dsimp [m]; rw [← pow_succ', Nat.sub_add_cancel hk]
    have hZ_orlicz := fun i ↦ memOrliczPsi_sq_sub_integral hα0 (hα1.trans one_le_two) one_pos
      (hVm i) (hmem₂ i) (hn₂ i)
    have hsw := rpow_integral_abs_sum_mul_pow_two_mul_le_of_memOrliczPsi
      (hind₂.comp (fun i u ↦ u ^ 2 - ∫ ω', V i ω' ^ 2 ∂μ₂)
        fun _ ↦ (measurable_id.pow_const 2).sub measurable_const)
      (fun i ↦ (show Continuous fun u : ℝ ↦ u ^ 2 - ∫ ω', V i ω' ^ 2 ∂μ₂ by
        fun_prop).comp_aestronglyMeasurable (hVm i))
      (fun i ↦ by dsimp [Function.comp_def]; rw [integral_sub
        (integrable_sq_of_memOrliczPsi hα0 (hVm i) (hmem₂ i)) (integrable_const _),
        integral_const, probReal_univ, one_smul, sub_self])
      (half_pos hα0) (div_le_one_of_le₀ (hα1.trans one_le_two) zero_le_two)
      (sqCenteredScale_pos hα0).le (fun i ↦ (hZ_orlicz i).1)
      (fun i ↦ (hZ_orlicz i).2.trans_eq (by rw [one_pow, mul_one]))
      (fun i ↦ N i i) (norm_nonneg N) (fun i ↦ Matrix.abs_diag_le_l2_opNorm N i)
      (Nat.one_le_pow (k - 1) 2 (by omega))
    rw [show 4 * Real.exp 1 * (4 : ℝ) ^ (1 / (α / 2) - 1) * (α / 2) ^ (-1 / (α / 2)) = K₀' from
      rfl] at hsw
    simp_rw [← hm_halves, show (1 : ℝ) / (α / 2) = 2 / α by ring] at hsw
    have hdiagN : Real.sqrt (∑ i : Fin n, N i i ^ 2) ≤ ‖M‖ * QuadraticConc.frobeniusNorm M := by
      refine le_trans ?_ (frobeniusNorm_transpose_mul_self_le M)
      rw [QuadraticConc.frobeniusNorm_def, QuadraticConc.frobeniusNormSq_def]
      refine Real.sqrt_le_sqrt ?_; rw [← Matrix.sum_diag_sq_add_sum_offDiagPart_sq N]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        sq_nonneg _)
    refine hsw.trans ?_; rw [l2_opNorm_transpose_mul_self M, mul_comm (‖M‖ ^ 2)]
    have hK₀'S₀ : 0 ≤ K₀' * S₀ :=
      mul_nonneg (swSumK0_pos (half_pos hα0)).le (sqCenteredScale_pos hα0).le
    rw [mul_assoc (Real.sqrt (m : ℝ))]; gcongr
  have hO_bd : (∫ ω₂, |O ω₂| ^ m ∂μ₂) ^ (1 / (m : ℝ)) ≤
      4 * offDiagMomentConst α * (Real.sqrt (m : ℝ) * ‖M‖ * QuadraticConc.frobeniusNorm M +
        2 * (m : ℝ) ^ (2 / α) * ‖M‖ ^ 2) := by
    obtain ⟨Λ, hB_op, hN_off, hB_frob, hdec⟩ := rpow_integral_quadForm_offDiag_le_decoupled hind₂
      hVm N hm1 (fun j ↦ integrable_abs_pow_of_memOrliczPsi hα0 (hVm j) (hmem₂ j) m)
    let B : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j ↦ if i ∈ Λ ∧ j ∈ Λᶜ then N.offDiagPart i j else 0
    have hB_frob' : QuadraticConc.frobeniusNorm B ≤ ‖M‖ * QuadraticConc.frobeniusNorm M :=
      (by simp_rw [QuadraticConc.frobeniusNorm_def, QuadraticConc.frobeniusNormSq_def]
          exact Real.sqrt_le_sqrt hB_frob :
        QuadraticConc.frobeniusNorm B ≤ QuadraticConc.frobeniusNorm N).trans
        (frobeniusNorm_transpose_mul_self_le M)
    have hB_op' : ‖B‖ ≤ 2 * ‖M‖ ^ 2 :=
      (hB_op.trans hN_off).trans_eq (by rw [l2_opNorm_transpose_mul_self M])
    refine (hdec.trans (mul_le_mul_of_nonneg_left (ih B) zero_le_four)).trans ?_
    rw [← mul_assoc]
    have := (offDiagMomentConst_pos hα0).le
    refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hB_frob'
      (Real.sqrt_nonneg _)) (mul_le_mul_of_nonneg_left hB_op' (by positivity)))
      (by positivity)).trans_eq (by ring)
  rw [hA_pull]
  exact l2_step_scalar_combine hα0 hα1 hK₀.le (swSumK0_pos (half_pos hα0)).le
    (sqCenteredScale_pos hα0).le (Real.sqrt_nonneg _) (offDiagMomentConst_pos hα0).le
    (QuadraticConc.frobeniusNorm_nonneg M) (norm_nonneg M) hm1 hq_eq hE0
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _) hmink hE_bd hD_bd hO_bd

private lemma offDiag_moments_step_linf {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {Ω₂ : Type*} [MeasurableSpace Ω₂] {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂]
    {n : ℕ} [Nonempty (Fin n)] {V : Fin n → Ω₂ → ℝ} (hind₂ : iIndepFun V μ₂)
    (hVm : ∀ j, AEStronglyMeasurable (V j) μ₂) (hm₂ : ∀ j, ∫ ω₂, V j ω₂ ∂μ₂ = 0)
    (hmem₂ : ∀ j, MemOrliczPsi α (V j) μ₂) (hn₂ : ∀ j, psiOrliczNorm α (V j) μ₂ ≤ 1)
    (M : Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (hk : 1 ≤ k) :
    let q : ℕ := 2 ^ (k + 1); let K₀ := swSumK0 α
    let cInf := 4 * K₀ ^ 2 * Real.exp (2 / α - 1 / 2)
    let Binf : Ω₂ → ℝ := fun ω₂ ↦
      K₀ * (q : ℝ) ^ (1 / α) * Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ |∑ j : Fin n, M i j * V j ω₂|)
    Integrable (fun ω₂ ↦ |Binf ω₂| ^ q) μ₂ ∧
      (∫ ω₂, |Binf ω₂| ^ q ∂μ₂) ^ (1 / (q : ℝ)) ≤
        cInf * (Real.sqrt (q : ℝ) * QuadraticConc.frobeniusNorm M + (q : ℝ) ^ (2 / α) * ‖M‖) := by
  intro q K₀ cInf Binf
  let m : ℕ := 2 ^ k
  have hm2 : 2 ≤ m := by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hk
  have hq_eq : q = 2 * m := by dsimp [q, m]; rw [pow_succ']
  have hqr_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqr_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hqr_eq_2pr : (q : ℝ) = 2 * (m : ℝ) := by rw [hq_eq]; push_cast; ring
  have hK₀ : 0 < K₀ := swSumK0_pos hα0
  let v : Fin n → Ω₂ → ℝ := fun i ω₂ ↦ ∑ j : Fin n, M i j * V j ω₂
  have hvm (i : Fin n) : AEStronglyMeasurable (v i) μ₂ :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ (hVm j).const_mul (M i j)
  have hv_int (i : Fin n) : Integrable (fun ω₂ ↦ |v i ω₂| ^ q) μ₂ :=
    integrable_row_sum_pow hα0 (by omega) hVm hmem₂ (M i)
  have hB_meas : AEStronglyMeasurable (fun ω₂ ↦ |Binf ω₂| ^ q) μ₂ :=
    ((aestronglyMeasurable_finset_sup' Finset.univ Finset.univ_nonempty (fun i ω₂ ↦ |v i ω₂|)
      (fun i _ ↦ (hvm i).norm)).const_mul _).norm.pow q
  have hB_eq_le (ω₂ : Ω₂) :
      |Binf ω₂| ^ q ≤ (K₀ * (q : ℝ) ^ (1 / α)) ^ q * ∑ i : Fin n, |v i ω₂| ^ q := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ |v i ω₂|)
    rw [abs_of_nonneg (by dsimp [Binf]; rw [hi₀]; exact mul_nonneg (by positivity) (abs_nonneg _))]
    dsimp [Binf]; rw [mul_pow, hi₀]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun i _ ↦ pow_nonneg (abs_nonneg (v i ω₂)) q) (Finset.mem_univ i₀))
      (by positivity)
  have hB_int : Integrable (fun ω₂ ↦ |Binf ω₂| ^ q) μ₂ :=
    Integrable.mono' ((integrable_finsetSum Finset.univ fun i _ ↦ hv_int i).const_mul _)
      hB_meas (.of_forall fun ω₂ ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hB_eq_le ω₂)
  refine ⟨hB_int, ?_⟩
  have hI_le : (∫ ω₂, |Binf ω₂| ^ q ∂μ₂) ^ (1 / (q : ℝ)) ≤
      K₀ * (q : ℝ) ^ (1 / α) * (∑ i : Fin n, ∫ ω₂, |v i ω₂| ^ q ∂μ₂) ^ (1 / (q : ℝ)) := by
    have h1 := (integral_mono hB_int ((integrable_finsetSum Finset.univ fun i _ ↦
      hv_int i).const_mul _) hB_eq_le).trans_eq (by
      rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hv_int i])
    exact (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) h1 (by positivity)).trans_eq
      (mul_pow_rpow_one_div (by positivity) (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦
        by positivity) (by omega))
  let r : Fin n → ℝ := fun i ↦ Real.sqrt (∑ j : Fin n, M i j ^ 2)
  have hsi_le (i : Fin n) :
      (∫ ω₂, |v i ω₂| ^ q ∂μ₂) ^ (1 / (q : ℝ)) ≤ 2 * K₀ * (q : ℝ) ^ (1 / α) * r i := by
    have hsw := rpow_integral_abs_sum_mul_pow_two_mul_le_of_memOrliczPsi hind₂ hVm hm₂ hα0 hα1
      zero_le_one hmem₂ hn₂ (M i) (Real.sqrt_nonneg _) (fun j ↦
        (Real.sqrt_sq_eq_abs (M i j)).symm ▸
          Real.sqrt_le_sqrt (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)))
      (by omega : 1 ≤ m)
    simp_rw [← hq_eq, mul_one] at hsw
    have hrt_le : Real.sqrt (q : ℝ) ≤ (q : ℝ) ^ (1 / α) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hqr_ge1
        ((div_le_div_iff₀ zero_lt_two hα0).mpr (by linarith))
    refine hsw.trans ?_; change K₀ * (Real.sqrt (q : ℝ) * r i + r i * (q : ℝ) ^ (1 / α)) ≤ _
    exact ((by gcongr : K₀ * (Real.sqrt (q : ℝ) * r i + r i * (q : ℝ) ^ (1 / α)) ≤
      K₀ * ((q : ℝ) ^ (1 / α) * r i + r i * (q : ℝ) ^ (1 / α)))).trans_eq (by ring)
  have hsum_si : ∑ i : Fin n, ∫ ω₂, |v i ω₂| ^ q ∂μ₂ ≤
      (2 * K₀ * (q : ℝ) ^ (1 / α)) ^ q * ∑ i : Fin n, r i ^ q := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    exact (le_pow_of_rpow_one_div_le (integral_nonneg fun _ ↦ by positivity) (by omega)
      (hsi_le i)).trans_eq (mul_pow _ (r i) q)
  set F : ℝ := QuadraticConc.frobeniusNorm M; set No : ℝ := ‖M‖
  rcases eq_or_lt_of_le (norm_nonneg M) with hNo_eq | hNo_pos
  · rw [show ∫ ω₂, |Binf ω₂| ^ q ∂μ₂ = ∫ _ : Ω₂, (0 : ℝ) ∂μ₂ from
        integral_congr_ae (.of_forall fun ω₂ ↦ by
          simp [Binf, norm_eq_zero.mp hNo_eq.symm, zero_pow (by omega : q ≠ 0)]),
      integral_zero, Real.zero_rpow (one_div_pos.mpr hqr_pos).ne']
    exact mul_nonneg (by dsimp [cInf, K₀, swSumK0]; positivity)
      (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (QuadraticConc.frobeniusNorm_nonneg M))
        (mul_nonneg (Real.rpow_nonneg hqr_pos.le _) (norm_nonneg M)))
  · have hrow_sum : ∑ i : Fin n, r i ^ q ≤ No ^ (q - 2) * F ^ 2 :=
      calc ∑ i : Fin n, r i ^ q
          = ∑ i : Fin n, r i ^ 2 * r i ^ (q - 2) := Finset.sum_congr rfl fun i _ ↦ by
            rw [← pow_add, Nat.add_sub_cancel' (by omega : 2 ≤ q)]
        _ ≤ ∑ i : Fin n, r i ^ 2 * No ^ (q - 2) := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Real.sqrt_nonneg _) (row_frob_le_opNorm M i) _) (sq_nonneg _)
        _ = No ^ (q - 2) * F ^ 2 := by
            rw [← Finset.sum_mul, mul_comm, QuadraticConc.frobeniusNorm_sq,
              QuadraticConc.frobeniusNormSq_def]
            congr 1; exact Finset.sum_congr rfl fun i _ ↦
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsum_rpow : (∑ i : Fin n, ∫ ω₂, |v i ω₂| ^ q ∂μ₂) ^ (1 / (q : ℝ)) ≤
        2 * K₀ * (q : ℝ) ^ (1 / α) * (F ^ (1 / (m : ℝ)) * No ^ (1 - 1 / (m : ℝ))) := by
      have h2 := (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦
        by positivity) (hsum_si.trans (mul_le_mul_of_nonneg_left hrow_sum (by positivity)))
        (by positivity : 0 ≤ 1 / (q : ℝ))).trans_eq
        (mul_pow_rpow_one_div (by positivity) (by positivity) (by omega))
      rw [Real.mul_rpow (by positivity) (sq_nonneg F), ← Real.rpow_natCast No (q - 2),
        ← Real.rpow_mul hNo_pos.le, ← Real.rpow_natCast F 2,
        ← Real.rpow_mul (QuadraticConc.frobeniusNorm_nonneg M)] at h2
      have hpr_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      refine h2.trans_eq ?_
      rw [show ((q - 2 : ℕ) : ℝ) * (1 / (q : ℝ)) = 1 - 1 / (m : ℝ) by
          rw [Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_two, hqr_eq_2pr]; field_simp [hpr_pos.ne'],
        show ((2 : ℕ) : ℝ) * (1 / (q : ℝ)) = 1 / (m : ℝ) by
          rw [Nat.cast_ofNat, hqr_eq_2pr]; field_simp [hpr_pos.ne']]
      ring
    have hcomb := linf_step_scalar_combine (K₀ := K₀) hα0 hα1
      (QuadraticConc.frobeniusNorm_nonneg M) hNo_pos.le hm2
    simp_rw [← hq_eq] at hcomb
    exact (hI_le.trans (mul_le_mul_of_nonneg_left hsum_rpow (by positivity))).trans hcomb

private lemma offDiag_moments_step {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {n : ℕ}
    {U : Fin n → Ω₁ → ℝ} {V : Fin n → Ω₂ → ℝ}
    (hind₁ : iIndepFun U μ₁) (hind₂ : iIndepFun V μ₂)
    (hUm : ∀ i, AEStronglyMeasurable (U i) μ₁) (hVm : ∀ j, AEStronglyMeasurable (V j) μ₂)
    (hm₁ : ∀ i, ∫ ω₁, U i ω₁ ∂μ₁ = 0) (hm₂ : ∀ j, ∫ ω₂, V j ω₂ ∂μ₂ = 0)
    (hmem₁ : ∀ i, MemOrliczPsi α (U i) μ₁) (hmem₂ : ∀ j, MemOrliczPsi α (V j) μ₂)
    (hn₁ : ∀ i, psiOrliczNorm α (U i) μ₁ ≤ 1) (hn₂ : ∀ j, psiOrliczNorm α (V j) μ₂ ≤ 1)
    (M : Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (hk : 1 ≤ k)
    (ih : ∀ B : Matrix (Fin n) (Fin n) ℝ,
      (∫ q' : Ω₂ × Ω₂, |∑ i : Fin n, ∑ j : Fin n, B i j * V i q'.1 * V j q'.2| ^ (2 ^ k)
          ∂(μ₂.prod μ₂)) ^ (1 / ((2 ^ k : ℕ) : ℝ)) ≤
        offDiagMomentConst α * (Real.sqrt ((2 ^ k : ℕ) : ℝ) * QuadraticConc.frobeniusNorm B +
          ((2 ^ k : ℕ) : ℝ) ^ (2 / α) * ‖B‖)) :
    (∫ p' : Ω₁ × Ω₂,
        |∑ i : Fin n, ∑ j : Fin n, M i j * U i p'.1 * V j p'.2| ^ (2 ^ (k + 1)) ∂(μ₁.prod μ₂)) ^
        (1 / ((2 ^ (k + 1) : ℕ) : ℝ)) ≤
      offDiagMomentConst α * (Real.sqrt ((2 ^ (k + 1) : ℕ) : ℝ) * QuadraticConc.frobeniusNorm M +
        ((2 ^ (k + 1) : ℕ) : ℝ) ^ (2 / α) * ‖M‖) := by
  have : IsProbabilityMeasure μ₁ := hind₁.isProbabilityMeasure
  have : IsProbabilityMeasure μ₂ := hind₂.isProbabilityMeasure
  let m : ℕ := 2 ^ k; let q : ℕ := 2 ^ (k + 1)
  have hm1 : 1 ≤ m := Nat.one_le_pow k 2 (by omega)
  have hq_eq : q = 2 * m := by dsimp [q, m]; rw [pow_succ']
  have hqr_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [Subsingleton.elim M 0, zero_pow (by omega : 2 ^ (k + 1) ≠ 0),
      QuadraticConc.frobeniusNorm_zero]
  · have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
    have hprod_int : Integrable (fun p' : Ω₁ × Ω₂ ↦
        |∑ i : Fin n, ∑ j : Fin n, M i j * U i p'.1 * V j p'.2| ^ q) (μ₁.prod μ₂) :=
      integrable_decoupled_abs_pow (by omega) M hUm hVm
        (fun i ↦ integrable_abs_pow_of_memOrliczPsi hα0 (hUm i) (hmem₁ i) q)
        (fun j ↦ integrable_abs_pow_of_memOrliczPsi hα0 (hVm j) (hmem₂ j) q)
    let K₀ := swSumK0 α
    let cDiag := 2 * K₀ * (Real.sqrt (sqMomentFactor α) +
      2 * Real.sqrt (swSumK0 (α / 2) * sqCenteredScale α))
    let cInf := 4 * K₀ ^ 2 * Real.exp (2 / α - 1 / 2); let aOff := 4 * Real.sqrt 2 * K₀
    let v : Fin n → Ω₂ → ℝ := fun i ω₂ ↦ ∑ j : Fin n, M i j * V j ω₂
    let A : Ω₂ → ℝ := fun ω₂ ↦ K₀ * Real.sqrt (q : ℝ) * Real.sqrt (∑ i : Fin n, v i ω₂ ^ 2)
    let Binf : Ω₂ → ℝ := fun ω₂ ↦
      K₀ * (q : ℝ) ^ (1 / α) * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |v i ω₂|)
    have hl2 := offDiag_moments_step_l2 hα0 hα1 hn_pos hind₂ hVm hmem₂ hn₂ M hk ih
    have hlinf := offDiag_moments_step_linf hα0 hα1 hind₂ hVm hm₂ hmem₂ hn₂ M hk
    have hvm (i : Fin n) : AEStronglyMeasurable (v i) μ₂ :=
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ (hVm j).const_mul (M i j)
    have hA_meas : AEStronglyMeasurable A μ₂ := (Real.continuous_sqrt.comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ (hvm i).pow 2)).const_mul _
    have hB_meas : AEStronglyMeasurable Binf μ₂ := (aestronglyMeasurable_finset_sup' Finset.univ
      Finset.univ_nonempty (fun i ω₂ ↦ |v i ω₂|) (fun i _ ↦ (hvm i).norm)).const_mul _
    have hAB_int : Integrable (fun ω₂ ↦ |A ω₂ + Binf ω₂| ^ q) μ₂ := integrable_abs_pow_of_memLp
      (by omega) ((memLp_of_integrable_abs_pow (by omega) hA_meas hl2.1).add
        (memLp_of_integrable_abs_pow (by omega) hB_meas hlinf.1))
    have hpt_cond (ω₂ : Ω₂) :
        ∫ ω₁, |∑ i : Fin n, ∑ j : Fin n, M i j * U i ω₁ * V j ω₂| ^ q ∂μ₁ ≤
          |A ω₂ + Binf ω₂| ^ q := by
      have hsum_eq : (fun ω₁ ↦ |∑ i : Fin n, ∑ j : Fin n, M i j * U i ω₁ * V j ω₂| ^ q) =
          fun ω₁ ↦ |∑ i : Fin n, v i ω₂ * U i ω₁| ^ q := by
        ext ω₁; congr 2; exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum_eq]
      have hsw := rpow_integral_abs_sum_mul_pow_two_mul_le_of_memOrliczPsi hind₁ hUm hm₁ hα0 hα1
        zero_le_one hmem₁ hn₁ (fun i ↦ v i ω₂)
        ((abs_nonneg _).trans (Finset.le_sup' (fun i ↦ |v i ω₂|) (Finset.mem_univ ⟨0, hn_pos⟩)))
        (fun i ↦ Finset.le_sup' (fun i ↦ |v i ω₂|) (Finset.mem_univ i)) hm1
      simp_rw [← hq_eq, mul_one] at hsw
      have hAB_nn : 0 ≤ A ω₂ + Binf ω₂ := add_nonneg (by dsimp [A, K₀, swSumK0]; positivity)
        (mul_nonneg (by dsimp [K₀, swSumK0]; positivity)
          ((abs_nonneg _).trans (Finset.le_sup' (fun i ↦ |v i ω₂|) (Finset.mem_univ ⟨0, hn_pos⟩))))
      exact (le_pow_of_rpow_one_div_le (integral_nonneg fun _ ↦ by positivity) (by omega)
        (hsw.trans_eq (by dsimp [A, Binf, K₀, swSumK0]; ring) :
          (∫ ω₁, |∑ i : Fin n, v i ω₂ * U i ω₁| ^ q ∂μ₁) ^ (1 / (q : ℝ)) ≤
            A ω₂ + Binf ω₂)).trans_eq (by rw [abs_of_nonneg hAB_nn])
    have hprod_le : (∫ p' : Ω₁ × Ω₂,
        |∑ i : Fin n, ∑ j : Fin n, M i j * U i p'.1 * V j p'.2| ^ q ∂(μ₁.prod μ₂)) ^ (1 / (q : ℝ)) ≤
        (∫ ω₂, |A ω₂| ^ q ∂μ₂) ^ (1 / (q : ℝ)) + (∫ ω₂, |Binf ω₂| ^ q ∂μ₂) ^ (1 / (q : ℝ)) :=
      (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity)
        (by rw [integral_prod_symm _ hprod_int]
            exact integral_mono hprod_int.integral_prod_right hAB_int hpt_cond)
        (by positivity)).trans (rpow_integral_abs_add_pow_le (by omega) hA_meas hB_meas hl2.1)
    have hconst_le :
        (cDiag + aOff * Real.sqrt (offDiagMomentConst α)) + cInf ≤ offDiagMomentConst α := by
      set C : ℝ := offDiagMomentConst α
      have haOff_sq : 4 * aOff ^ 2 ≤ C := by
        dsimp [C, offDiagMomentConst, aOff]; exact le_trans (le_max_left _ _) (le_max_right _ _)
      have hdiag_inf : 2 * (cDiag + cInf) ≤ C := by
        dsimp [C, offDiagMomentConst, cDiag, cInf]
        exact le_trans (le_max_right _ _) (le_max_right _ _)
      have h1 : (2 * aOff) * Real.sqrt C ≤ Real.sqrt C * Real.sqrt C :=
        mul_le_mul_of_nonneg_right
          (Real.le_sqrt_of_sq_le (by linarith [show (2 * aOff) ^ 2 = 4 * aOff ^ 2 by ring]))
          (Real.sqrt_nonneg C)
      rw [Real.mul_self_sqrt (offDiagMomentConst_pos hα0).le] at h1; linarith
    refine (hprod_le.trans (add_le_add hl2.2 hlinf.2)).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hconst_le (add_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (QuadraticConc.frobeniusNorm_nonneg M))
      (mul_nonneg (Real.rpow_nonneg hqr_pos.le _) (norm_nonneg M)))

private lemma offDiag_moments_symm {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} {V : Fin n → Ω → ℝ}
    (hind : iIndepFun V μ) (hVm : ∀ j, AEStronglyMeasurable (V j) μ)
    (hm : ∀ j, ∫ ω, V j ω ∂μ = 0) (hmem : ∀ j, MemOrliczPsi α (V j) μ)
    (hn : ∀ j, psiOrliczNorm α (V j) μ ≤ 1) :
    ∀ k : ℕ, 1 ≤ k → ∀ (M : Matrix (Fin n) (Fin n) ℝ),
      (∫ p' : Ω × Ω, |∑ i : Fin n, ∑ j : Fin n,
          M i j * V i p'.1 * V j p'.2| ^ (2 ^ k) ∂(μ.prod μ)) ^
          (1 / ((2 ^ k : ℕ) : ℝ)) ≤
        offDiagMomentConst α * (Real.sqrt ((2 ^ k : ℕ) : ℝ) * QuadraticConc.frobeniusNorm M +
          ((2 ^ k : ℕ) : ℝ) ^ (2 / α) * ‖M‖) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact fun M ↦ base_moment_bound hα0 hind hind hVm hVm hm hm hmem hmem hn hn M
  | succ k hk ih =>
    exact fun M ↦ offDiag_moments_step hα0 hα1 hind hind hVm hVm hm hm hmem hmem hn hn M hk ih

/-- **Uniform `2^k`-moment bound for decoupled bilinear sub-Weibull forms (`0 < α ≤ 1`)**:
for independent centered unit-scale $\psi_\alpha$ coordinate families `U`, `V`, every `k ≥ 1`,
and every matrix `M`, the `2^k`-norm of `∑ i, ∑ j, M i j * U i p'.1 * V j p'.2` is bounded by
`offDiagMomentConst α * (Real.sqrt (2 ^ k) * ‖M‖_F + (2 ^ k) ^ (2 / α) * ‖M‖)`. -/
theorem hanson_wright_offDiag_moments_subExp {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {n : ℕ}
    {U : Fin n → Ω₁ → ℝ} {V : Fin n → Ω₂ → ℝ}
    (hind₁ : iIndepFun U μ₁) (hind₂ : iIndepFun V μ₂)
    (hUm : ∀ i, AEStronglyMeasurable (U i) μ₁) (hVm : ∀ j, AEStronglyMeasurable (V j) μ₂)
    (hm₁ : ∀ i, ∫ ω₁, U i ω₁ ∂μ₁ = 0) (hm₂ : ∀ j, ∫ ω₂, V j ω₂ ∂μ₂ = 0)
    (hmem₁ : ∀ i, MemOrliczPsi α (U i) μ₁) (hmem₂ : ∀ j, MemOrliczPsi α (V j) μ₂)
    (hn₁ : ∀ i, psiOrliczNorm α (U i) μ₁ ≤ 1) (hn₂ : ∀ j, psiOrliczNorm α (V j) μ₂ ≤ 1)
    (M : Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (∫ p' : Ω₁ × Ω₂,
        |∑ i : Fin n, ∑ j : Fin n, M i j * U i p'.1 * V j p'.2| ^ (2 ^ k) ∂(μ₁.prod μ₂)) ^
        (1 / ((2 ^ k : ℕ) : ℝ)) ≤
      offDiagMomentConst α * (Real.sqrt ((2 ^ k : ℕ) : ℝ) * QuadraticConc.frobeniusNorm M +
        ((2 ^ k : ℕ) : ℝ) ^ (2 / α) * ‖M‖) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  rcases k' with _ | k'
  · exact base_moment_bound hα0 hind₁ hind₂ hUm hVm hm₁ hm₂ hmem₁ hmem₂ hn₁ hn₂ M
  · exact offDiag_moments_step hα0 hα1 hind₁ hind₂ hUm hVm hm₁ hm₂ hmem₁ hmem₂ hn₁ hn₂ M
      (by omega : 1 ≤ k' + 1)
      (offDiag_moments_symm hα0 hα1 hind₂ hVm hm₂ hmem₂ hn₂ (k' + 1) (by omega))

end SubExpOffDiagMoments

/-! ### 3. Off-Diagonal and Full Sub-Exponential Hanson–Wright Tails (`0 < α ≤ 1`) -/

section SubExpTail

/-- **Off-diagonal Hanson–Wright tail inequality for `0 < α ≤ 1`**: for mutually independent
centered coordinates `X i` with `psiOrliczNorm α (X i) μ ≤ K` (`K > 0`), the off-diagonal
quadratic form concentrates with two-regime rate `2 * exp (-c * min (t^2 / (K^4 * ‖A‖_F^2))
((t / (K^2 * ‖A‖))^(α/2)))` for a universal constant `c > 0` depending only on `α`. -/
theorem hanson_wright_offDiag_tail_subExp {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ},
        iIndepFun X μ → (∀ i, AEStronglyMeasurable (X i) μ) → (∀ i, ∫ ω, X i ω ∂μ = 0) →
        ∀ {K : ℝ}, 0 < K → (∀ i, MemOrliczPsi α (X i) μ) → (∀ i, psiOrliczNorm α (X i) μ ≤ K) →
          ∀ (A : Matrix (Fin n) (Fin n) ℝ) {t : ℝ}, 0 ≤ t →
            μ.real {ω | t ≤ |quadForm A.offDiagPart X ω|} ≤
              2 * Real.exp (-c * min (t ^ 2 / (K ^ 4 * QuadraticConc.frobeniusNorm A ^ 2))
                ((t / (K ^ 2 * ‖A‖)) ^ (α / 2))) :=
  hanson_wright_offDiag_tail_of_moments hα0 (hα1.trans one_le_two) (offDiagMomentConst_pos hα0)
    fun {_} _ {_} {_} {_} {_} hind₁ hind₂ hUm hVm hm₁ hm₂ hmem₁ hmem₂ hn₁ hn₂ M {_} hk ↦
      hanson_wright_offDiag_moments_subExp hα0 hα1 hind₁ hind₂ hUm hVm hm₁ hm₂
        hmem₁ hmem₂ hn₁ hn₂ M hk

/-- **Full sub-exponential Hanson–Wright inequality (`thm:3.1`, `0 < α ≤ 1`)**: for mutually
independent centered coordinates `X i` with `psiOrliczNorm α (X i) μ ≤ K` (`K > 0`), any
matrix `A : Matrix (Fin n) (Fin n) ℝ`, and every `t ≥ 0`,
`μ.real {ω | t ≤ |quadForm A X ω - ∫ quadForm A X|} ≤ 2 * exp (-c * min (t^2 / (K^4 *
varianceProxy A)) ((t / (K^2 * operatorScale A))^(α/2)))` for a universal constant `c > 0`
depending only on `α`. -/
theorem hanson_wright_subExp {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ},
        iIndepFun X μ → (∀ i, AEStronglyMeasurable (X i) μ) → (∀ i, ∫ ω, X i ω ∂μ = 0) →
        ∀ {K : ℝ}, 0 < K → (∀ i, MemOrliczPsi α (X i) μ) → (∀ i, psiOrliczNorm α (X i) μ ≤ K) →
          ∀ (A : Matrix (Fin n) (Fin n) ℝ) {t : ℝ}, 0 ≤ t →
            μ.real {ω | t ≤ |quadForm A X ω - ∫ ω', quadForm A X ω' ∂μ|} ≤
              2 * Real.exp (-c * min (t ^ 2 / (K ^ 4 * varianceProxy A))
                ((t / (K ^ 2 * operatorScale A)) ^ (α / 2))) :=
  hanson_wright_of_diag_and_offDiag hα0 (hα1.trans one_le_two)
    (hanson_wright_offDiag_tail_subExp hα0 hα1)

end SubExpTail

end Papers.arxiv_2509_03439
