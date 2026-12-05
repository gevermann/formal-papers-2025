module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Penghui Yao, Mingnan Zhao, "A Pseudorandom
   Generator for Functions of Low-Degree Polynomial Threshold Functions", arXiv:2504.10904,
   https://arxiv.org/abs/2504.10904. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_10904.BumpAndTaylor
public import Papers.arxiv_2504_10904.DerivativeConcentration
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Derivative-Ratio Mollifier and 1D Taylor Machinery

Defines the smooth derivative-ratio mollifier `G` (`fool.tex:35-37`, `eq:molli`), polynomial
representations of shifted derivative norms, and the 1D directional Leibniz/Taylor and
concentration moment infrastructure supporting **Lemma 3.2** (`lem_molli`).

* `mollifierFactor`, `mollifierG`: the smooth mollifier (`eq:molli`).
* `gradSqShiftPoly`, `gradDiffSqPoly`: polynomial representations of shifted derivative norms.
* `iteratedDeriv_prod_smoothLogRatio_line`, `taylor_lagrange_unit_interval`: directional Taylor.
* `good_zero_propagates`, `good_gradSq_le`, `good_diffNorm_moment_le`: good-point bounds.
-/

public section

open MeasureTheory ProbabilityTheory MvPolynomial Finset Real Set Filter Topology
open scoped BigOperators ContDiff Nat

namespace Papers.arxiv_2504_10904

/-! ### 1. The Mollifier Function `G` (`eq:molli`) -/

/-- Single derivative-ratio mollifier factor
`ρ(log(u / (16 ε² v)))`, extended continuously by `1` when `v ≤ 0` and `0` when `v > 0, u ≤ 0`. -/
@[expose] noncomputable def mollifierFactor (ε u v : ℝ) : ℝ :=
  if v ≤ 0 then 1
  else if u ≤ 0 then 0
  else smoothLogRatio (-Real.log (16 * ε ^ 2)) u v

/-- Piecewise expansion of `mollifierFactor ε u v`. -/
theorem mollifierFactor_eq_ite (ε u v : ℝ) :
    mollifierFactor ε u v =
      if v ≤ 0 then 1
      else if u ≤ 0 then 0
      else smoothLogRatio (-Real.log (16 * ε ^ 2)) u v := rfl

/-- The derivative-ratio mollifier `G(z)` of `fool.tex:35-37` (`eq:molli`):
`∏_{i=1}^k ∏_{t=0}^{d-1} ρ(log(‖∇^t p_i(z)‖² / (16 ε² ‖∇^{t+1} p_i(z)‖²)))`. -/
@[expose] noncomputable def mollifierG {n k : ℕ} (d : ℕ) (ε : ℝ)
    (p : Fin k → MvPolynomial (Fin n) ℝ) (z : Fin n → ℝ) : ℝ :=
  ∏ i : Fin k, ∏ t ∈ Finset.range d,
    mollifierFactor ε (polyGradSq t (p i) z) (polyGradSq (t + 1) (p i) z)

/-- Product expansion of `mollifierG d ε p z`. -/
theorem mollifierG_eq_prod {n k : ℕ} (d : ℕ) (ε : ℝ)
    (p : Fin k → MvPolynomial (Fin n) ℝ) (z : Fin n → ℝ) :
    mollifierG d ε p z =
      ∏ i : Fin k, ∏ t ∈ Finset.range d,
        mollifierFactor ε (polyGradSq t (p i) z) (polyGradSq (t + 1) (p i) z) := rfl

theorem mollifierFactor_nonneg (ε u v : ℝ) : 0 ≤ mollifierFactor ε u v := by
  unfold mollifierFactor
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact smoothRho_nonneg _

theorem mollifierFactor_le_one (ε u v : ℝ) : mollifierFactor ε u v ≤ 1 := by
  unfold mollifierFactor
  split_ifs
  · exact le_rfl
  · exact zero_le_one
  · exact smoothRho_le_one _

theorem mollifierFactor_eq_zero_of_le {ε u v : ℝ} (hε : 0 < ε) (hv : 0 < v)
    (hle : u ≤ 16 * ε ^ 2 * v) : mollifierFactor ε u v = 0 := by
  unfold mollifierFactor
  rw [ite_eq_right (not_le.mpr hv)]
  split_ifs with hu
  · rfl
  · have hu_pos : 0 < u := lt_of_not_ge hu
    rw [smoothLogRatio_eq_smoothRho]
    refine smoothRho_zero_of_nonpos ?_
    have hlog : Real.log u ≤ Real.log (16 * ε ^ 2 * v) := Real.log_le_log hu_pos hle
    rw [Real.log_mul (by positivity) hv.ne'] at hlog
    linarith

theorem mollifierFactor_eq_one_of_le {ε u v : ℝ} (hε : 0 < ε) (_hv : 0 ≤ v)
    (hle : Real.exp 1 * (16 * ε ^ 2 * v) ≤ u) : mollifierFactor ε u v = 1 := by
  unfold mollifierFactor
  split_ifs with hv0 hu0
  · rfl
  · have hv_pos : 0 < v := lt_of_not_ge hv0
    have hu_pos : 0 < Real.exp 1 * (16 * ε ^ 2 * v) := by positivity
    linarith
  · have hv_pos : 0 < v := lt_of_not_ge hv0
    have hu_pos : 0 < u := lt_of_not_ge hu0
    rw [smoothLogRatio_eq_smoothRho]
    refine smoothRho_one_of_one_le ?_
    have hlog : Real.log (Real.exp 1 * (16 * ε ^ 2 * v)) ≤ Real.log u :=
      Real.log_le_log (by positivity) hle
    rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp,
      Real.log_mul (by positivity) hv_pos.ne'] at hlog
    linarith

theorem mollifierG_nonneg {n k : ℕ} (d : ℕ) (ε : ℝ)
    (p : Fin k → MvPolynomial (Fin n) ℝ) (z : Fin n → ℝ) :
    0 ≤ mollifierG d ε p z :=
  Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ mollifierFactor_nonneg _ _ _

theorem mollifierG_le_one {n k : ℕ} (d : ℕ) (ε : ℝ)
    (p : Fin k → MvPolynomial (Fin n) ℝ) (z : Fin n → ℝ) :
    mollifierG d ε p z ≤ 1 := by
  refine Finset.prod_le_one₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ mollifierFactor_nonneg _ _ _)
    fun _ _ ↦ ?_
  exact Finset.prod_le_one₀ (fun _ _ ↦ mollifierFactor_nonneg _ _ _)
    fun _ _ ↦ mollifierFactor_le_one _ _ _

theorem mollifierG_eq_zero_of_factor_zero {n k : ℕ} {d : ℕ} {ε : ℝ}
    {p : Fin k → MvPolynomial (Fin n) ℝ} {z : Fin n → ℝ}
    {i₀ : Fin k} {t₀ : ℕ} (ht₀ : t₀ < d)
    (h0 : mollifierFactor ε (polyGradSq t₀ (p i₀) z) (polyGradSq (t₀ + 1) (p i₀) z) = 0) :
    mollifierG d ε p z = 0 := by
  unfold mollifierG
  refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
  exact Finset.prod_eq_zero (Finset.mem_range.mpr ht₀) h0

theorem mollifierG_eq_one_of_ratios {n k : ℕ} {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {p : Fin k → MvPolynomial (Fin n) ℝ} {z : Fin n → ℝ}
    (hrat : ∀ (i : Fin k) (t : ℕ), t < d →
      polyGradNorm (t + 1) (p i) z ≤ (1 / (7 * ε)) * polyGradNorm t (p i) z) :
    mollifierG d ε p z = 1 := by
  unfold mollifierG
  refine Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun t ht ↦ ?_
  have h1 := hrat i t (Finset.mem_range.mp ht)
  have hsq : polyGradSq (t + 1) (p i) z ≤ (1 / (7 * ε)) ^ 2 * polyGradSq t (p i) z := by
    rw [← polyGradNorm_sq, ← polyGradNorm_sq, ← mul_pow]
    exact pow_le_pow_left₀ (polyGradNorm_nonneg _ _ _) h1 2
  have he49 : Real.exp 1 * 16 ≤ 49 := by
    have := Real.exp_one_lt_d9
    linarith
  refine mollifierFactor_eq_one_of_le hε (polyGradSq_nonneg _ _ _) ?_
  have h49 : 49 * ε ^ 2 * polyGradSq (t + 1) (p i) z ≤ polyGradSq t (p i) z := by
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 49 * ε ^ 2)
    have hsimp : 49 * ε ^ 2 * ((1 / (7 * ε)) ^ 2 * polyGradSq t (p i) z) =
        polyGradSq t (p i) z := by
      field_simp [hε.ne']; ring
    linarith
  have hnn : 0 ≤ ε ^ 2 * polyGradSq (t + 1) (p i) z :=
    mul_nonneg (sq_nonneg _) (polyGradSq_nonneg _ _ _)
  nlinarith

theorem measurable_polyGradSq {n : ℕ} (t : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    Measurable (polyGradSq t p) := by
  rw [show polyGradSq t p =
    fun x ↦ ∑ α ∈ multiIndicesEq n t, (MvPolynomial.eval x (mvPolyPDeriv α p)) ^ 2 from
      funext (polyGradSq_eq_sum t p)]
  refine Finset.measurable_sum _ fun α _ ↦ ?_
  exact ((MvPolynomial.continuous_eval (mvPolyPDeriv α p)).pow 2).measurable

theorem measurable_mollifierFactor (ε : ℝ) :
    Measurable (fun q : ℝ × ℝ ↦ mollifierFactor ε q.1 q.2) := by
  have hm_smooth : Measurable (fun q : ℝ × ℝ ↦
      smoothLogRatio (-Real.log (16 * ε ^ 2)) q.1 q.2) := by
    simp_rw [smoothLogRatio_eq_smoothRho]
    exact (contDiff_smoothRho (m := 0)).continuous.measurable.comp
      (((Real.measurable_log.comp measurable_fst).sub
        (Real.measurable_log.comp measurable_snd)).add measurable_const)
  have hm1 : MeasurableSet {q : ℝ × ℝ | q.2 ≤ 0} :=
    isClosed_le continuous_snd continuous_const |>.measurableSet
  have hm2 : MeasurableSet {q : ℝ × ℝ | q.1 ≤ 0} :=
    isClosed_le continuous_fst continuous_const |>.measurableSet
  exact Measurable.ite hm1 measurable_const (Measurable.ite hm2 measurable_const hm_smooth)

theorem measurable_mollifierG {n k : ℕ} (d : ℕ) (ε : ℝ)
    (p : Fin k → MvPolynomial (Fin n) ℝ) : Measurable (mollifierG d ε p) := by
  unfold mollifierG
  refine Finset.measurable_prod _ fun i _ ↦ Finset.measurable_prod _ fun t _ ↦ ?_
  exact (measurable_mollifierFactor ε).comp
    ((measurable_polyGradSq t (p i)).prodMk (measurable_polyGradSq (t + 1) (p i)))

theorem integrable_mollifierG_shift {n k : ℕ} (d : ℕ) (ε lam : ℝ)
    (p : Fin k → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ)
    (μ : Measure (Fin n → ℝ)) [IsFiniteMeasure μ] :
    Integrable (fun y ↦ mollifierG d ε p (fun r ↦ x r + Real.sqrt lam * y r)) μ := by
  have hshift : Measurable (fun y : Fin n → ℝ ↦ fun r : Fin n ↦ x r + Real.sqrt lam * y r) :=
    measurable_pi_iff.mpr fun r ↦
      measurable_const.add (measurable_const.mul (measurable_pi_apply r))
  refine Integrable.of_bound
    ((measurable_mollifierG d ε p).comp hshift).aestronglyMeasurable 1
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mollifierG_nonneg _ _ _ _)]
  exact mollifierG_le_one _ _ _ _

/-! ### 2. Polynomial Representations of Shifted Derivative Norms -/

/-- Multivariate polynomial in `y` evaluating to `‖∇^t p(x + √λ y)‖²`. -/
@[expose] noncomputable def gradSqShiftPoly {n : ℕ} (t : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) (lam : ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ α ∈ multiIndicesEq n t, (polyShift (mvPolyPDeriv α p) x lam) ^ 2

theorem eval_gradSqShiftPoly {n : ℕ} (t : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (x y : Fin n → ℝ) (lam : ℝ) :
    MvPolynomial.eval y (gradSqShiftPoly t p x lam) =
      polyGradSq t p (fun r ↦ x r + Real.sqrt lam * y r) := by
  unfold gradSqShiftPoly
  rw [polyGradSq_eq_sum]
  simp only [map_sum, map_pow, eval_polyShift]

private theorem totalDegree_sum_le_of_forall {ι σ : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℝ) {d : ℕ} (h : ∀ a ∈ s, (f a).totalDegree ≤ d) :
    (∑ a ∈ s, f a).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb)))

theorem totalDegree_gradSqShiftPoly_le {n d : ℕ} (t : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (hp : p.totalDegree ≤ d) (x : Fin n → ℝ) (lam : ℝ) :
    (gradSqShiftPoly t p x lam).totalDegree ≤ 2 * d := by
  unfold gradSqShiftPoly
  refine totalDegree_sum_le_of_forall _ _ fun α _ ↦ ?_
  refine (MvPolynomial.totalDegree_pow _ 2).trans ?_
  have h1 : (polyShift (mvPolyPDeriv α p) x lam).totalDegree ≤ d :=
    (totalDegree_polyShift_le _ _ _).trans ((totalDegree_mvPolyPDeriv_le α p).trans (by omega))
  omega

/-- Multivariate polynomial in `y` evaluating to `‖∇^t p(x + √λ y) - ∇^t φ(x)‖²`. -/
@[expose] noncomputable def gradDiffSqPoly {n : ℕ} (t : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) (lam : ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ α ∈ multiIndicesEq n t,
    (polyShift (mvPolyPDeriv α p) x lam -
      MvPolynomial.C (MvPolynomial.eval x (mvPolyPDeriv α (smoothedPoly lam p)))) ^ 2

theorem eval_gradDiffSqPoly {n : ℕ} (t : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (x y : Fin n → ℝ) (lam : ℝ) :
    MvPolynomial.eval y (gradDiffSqPoly t p x lam) = polyGradDiffSq t p x lam y := by
  unfold gradDiffSqPoly
  rw [polyGradDiffSq_eq_sum]
  simp only [map_sum, map_pow, map_sub, eval_polyShift, MvPolynomial.eval_C]

theorem totalDegree_gradDiffSqPoly_le {n d : ℕ} (t : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (hp : p.totalDegree ≤ d) (x : Fin n → ℝ) (lam : ℝ) :
    (gradDiffSqPoly t p x lam).totalDegree ≤ 2 * d := by
  unfold gradDiffSqPoly
  refine totalDegree_sum_le_of_forall _ _ fun α _ ↦ ?_
  refine (MvPolynomial.totalDegree_pow _ 2).trans ?_
  have h1 : (polyShift (mvPolyPDeriv α p) x lam -
      MvPolynomial.C (MvPolynomial.eval x (mvPolyPDeriv α (smoothedPoly lam p)))).totalDegree ≤
      d := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
    exact (totalDegree_polyShift_le _ _ _).trans
      ((totalDegree_mvPolyPDeriv_le α p).trans (by omega))
  omega

/-! ### 3. Supported Multi-Indices and 1D Leibniz / Taylor Formulas -/

/-- Multi-indices supported on `A` with sum `q`. -/
def suppMultiEq {ι : Type*} [DecidableEq ι] [Fintype ι]
    (A : Finset ι) (q : ℕ) : Finset (ι → ℕ) :=
  (Fintype.piFinset fun i : ι ↦ if i ∈ A then Finset.range (q + 1) else {0}).filter
    fun α ↦ ∑ i ∈ A, α i = q

/-- Membership characterization for `suppMultiEq`. -/
theorem mem_suppMultiEq {ι : Type*} [DecidableEq ι] [Fintype ι]
    {A : Finset ι} {q : ℕ} {α : ι → ℕ} :
    α ∈ suppMultiEq A q ↔ (∀ i ∉ A, α i = 0) ∧ ∑ i ∈ A, α i = q := by
  simp only [suppMultiEq, mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi ↦ ?_, h2⟩
    have := h1 i
    simpa [hi] using this
  · rintro ⟨h1, h2⟩
    refine ⟨fun i ↦ ?_, h2⟩
    by_cases hi : i ∈ A
    · simp only [hi, ↓reduceIte, Finset.mem_range]
      have hle : α i ≤ ∑ j ∈ A, α j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
      omega
    · simp [hi, h1 i hi]

/-- Cardinality bound `|(suppMultiEq A q)| ≤ |A|^q`. -/
theorem card_suppMultiEq_le {ι : Type*} [DecidableEq ι] [Fintype ι]
    (A : Finset ι) (q : ℕ) : (suppMultiEq A q).card ≤ A.card ^ q := by
  induction q with
  | zero =>
    have hsub : suppMultiEq A 0 ⊆ {(0 : ι → ℕ)} := fun α hα ↦ by
      rw [mem_suppMultiEq] at hα
      rw [Finset.mem_singleton]
      ext i
      by_cases hi : i ∈ A
      · exact (Finset.sum_eq_zero_iff.mp hα.2) i hi
      · exact hα.1 i hi
    exact (Finset.card_le_card hsub).trans (by simp)
  | succ q ih =>
    let step : ι × (ι → ℕ) → (ι → ℕ) := fun p ↦ Function.update p.2 p.1 (p.2 p.1 + 1)
    have hsub : suppMultiEq A (q + 1) ⊆ (A ×ˢ suppMultiEq A q).image step := by
      intro α hα
      rw [mem_suppMultiEq] at hα
      have hex : ∃ a ∈ A, 0 < α a := by
        by_contra hno; push Not at hno
        have h0 : ∑ i ∈ A, α i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ Nat.eq_zero_of_le_zero (hno i hi)
        omega
      rcases hex with ⟨a, haA, ha_pos⟩
      let β : ι → ℕ := Function.update α a (α a - 1)
      refine Finset.mem_image.mpr ⟨(a, β), ?_, ?_⟩
      · rw [Finset.mem_product, mem_suppMultiEq]
        refine ⟨haA, fun i hi ↦ ?_, ?_⟩
        · have hne : i ≠ a := fun h ↦ hi (h ▸ haA)
          simp [β, hne, hα.1 i hi]
        · have hsum : ∑ i ∈ A, α i = α a + ∑ i ∈ A.erase a, α i :=
            (Finset.add_sum_erase _ _ haA).symm
          have hsumβ : ∑ i ∈ A, β i = β a + ∑ i ∈ A.erase a, β i :=
            (Finset.add_sum_erase _ _ haA).symm
          have herase : ∑ i ∈ A.erase a, β i = ∑ i ∈ A.erase a, α i :=
            Finset.sum_congr rfl fun i hi ↦ by
              simp [β, (Finset.mem_erase.mp hi).1]
          rw [hsumβ, herase]
          simp only [β, Function.update_self]
          omega
      · ext i
        by_cases hi : i = a
        · subst hi; simp only [step, β, Function.update_self]; omega
        · simp [step, β, hi]
    calc (suppMultiEq A (q + 1)).card
        ≤ ((A ×ˢ suppMultiEq A q).image step).card := Finset.card_le_card hsub
      _ ≤ (A ×ˢ suppMultiEq A q).card := Finset.card_image_le
      _ = A.card * (suppMultiEq A q).card := Finset.card_product _ _
      _ ≤ A.card * A.card ^ q := Nat.mul_le_mul_left _ ih
      _ = A.card ^ (q + 1) := by rw [pow_succ']

private theorem contDiffAt_finset_prod {ι : Type*} (s : Finset ι)
    (h : ι → ℝ → ℝ) {θ : ℝ} (hcd : ∀ j ∈ s, ContDiffAt ℝ ∞ (h j) θ) :
    ContDiffAt ℝ ∞ (fun t ↦ ∏ j ∈ s, h j t) θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiffAt_const
  | insert a s ha ih =>
    have hfun : (fun t ↦ ∏ j ∈ insert a s, h j t) = fun t ↦ h a t * ∏ j ∈ s, h j t := by
      ext t; exact Finset.prod_insert ha
    rw [hfun]
    exact (hcd a (Finset.mem_insert_self a s)).mul
      (ih fun j hj ↦ hcd j (Finset.mem_insert_of_mem hj))

private theorem contDiff_iteratedDeriv_infty {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k g) := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hg
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp ih).2

private theorem iteratedDeriv_iteratedDeriv (k l : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv k (iteratedDeriv l f) = iteratedDeriv (k + l) f := by
  induction k with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, Nat.succ_add, ← iteratedDeriv_succ]

private theorem iteratedDeriv_comp_affine {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (t : ℕ)
    (a b x : ℝ) :
    iteratedDeriv t (fun y ↦ g (a * y + b)) x = a ^ t * iteratedDeriv t g (a * x + b) := by
  induction t generalizing x with
  | zero => simp [iteratedDeriv_zero]
  | succ t ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv t (fun y ↦ g (a * y + b)) =
        fun y ↦ a ^ t * iteratedDeriv t g (a * y + b) := funext fun y ↦ ih y
    rw [hfun]
    have hdg : HasDerivAt (iteratedDeriv t g)
        (iteratedDeriv (t + 1) g (a * x + b)) (a * x + b) := by
      have hd :=
        ((contDiff_iteratedDeriv_infty hg t).differentiable (by simp) (a * x + b)).hasDerivAt
      simpa [iteratedDeriv_succ] using hd
    have hlin : HasDerivAt (fun y : ℝ ↦ a * y + b) a x := by
      simpa using ((hasDerivAt_id x).const_mul a).add_const b
    have hcomp := (hdg.comp x hlin).const_mul (a ^ t)
    have hd := hcomp.deriv
    dsimp only [Function.comp_apply] at hd
    rw [hd, pow_succ]
    ring

private theorem iteratedDeriv_finset_prod_div_factorial {ι : Type*} [DecidableEq ι] [Fintype ι]
    (A : Finset ι) (h : ι → ℝ → ℝ) {θ : ℝ}
    (hcd : ∀ j ∈ A, ContDiffAt ℝ ∞ (h j) θ) (q : ℕ) :
    iteratedDeriv q (fun t ↦ ∏ j ∈ A, h j t) θ / (q ! : ℝ) =
      ∑ ν ∈ suppMultiEq A q, ∏ j ∈ A, (iteratedDeriv (ν j) (h j) θ / ((ν j)! : ℝ)) := by
  induction A using Finset.induction_on generalizing q with
  | empty =>
    cases q with
    | zero =>
      have h0 : suppMultiEq (∅ : Finset ι) 0 = {0} := by
        ext ν; rw [mem_suppMultiEq, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, _⟩; ext i; exact h1 i (Finset.notMem_empty i)
        · rintro rfl; simp
      simp [h0]
    | succ q =>
      have hemp : suppMultiEq (∅ : Finset ι) (q + 1) = ∅ := by
        ext ν; rw [mem_suppMultiEq]; simp
      have hderiv0 : iteratedDeriv (q + 1) (fun _ : ℝ ↦ (1 : ℝ)) θ = 0 := by
        rw [iteratedDeriv_succ', deriv_const']; simp
      simp [hemp, hderiv0]
  | insert a s ha ih =>
    have hcd_a : ContDiffAt ℝ q (h a) θ :=
      (hcd a (Finset.mem_insert_self a s)).of_le (by exact_mod_cast le_top)
    have hcd_s : ∀ j ∈ s, ContDiffAt ℝ ∞ (h j) θ :=
      fun j hj ↦ hcd j (Finset.mem_insert_of_mem hj)
    have hcd_prod : ContDiffAt ℝ q (fun t ↦ ∏ j ∈ s, h j t) θ :=
      (contDiffAt_finset_prod s h hcd_s).of_le (by exact_mod_cast le_top)
    have hfun : (fun t ↦ ∏ j ∈ insert a s, h j t) = (h a) * (fun t ↦ ∏ j ∈ s, h j t) := by
      ext t; simp [Finset.prod_insert ha]
    rw [hfun, iteratedDeriv_mul hcd_a hcd_prod, Finset.sum_div]
    have hstep : ∑ r ∈ Finset.range (q + 1),
        (q.choose r : ℝ) * iteratedDeriv r (h a) θ *
          iteratedDeriv (q - r) (fun t ↦ ∏ j ∈ s, h j t) θ / (q ! : ℝ) =
        ∑ r ∈ Finset.range (q + 1),
          (iteratedDeriv r (h a) θ / (r ! : ℝ)) *
            (iteratedDeriv (q - r) (fun t ↦ ∏ j ∈ s, h j t) θ / ((q - r)! : ℝ)) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrq : r ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hch : (q.choose r : ℝ) * ((r ! : ℝ) * ((q - r)! : ℝ)) = (q ! : ℝ) := by
        rw [← mul_assoc]
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrq
      have hqne : (q ! : ℝ) ≠ 0 := by positivity
      have hrne : (r ! : ℝ) ≠ 0 := by positivity
      have hqrne : ((q - r)! : ℝ) ≠ 0 := by positivity
      field_simp [hqne, hrne, hqrne]
      rw [← hch]; ring
    rw [hstep]
    simp_rw [ih hcd_s]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma' (Finset.range (q + 1)) (fun r ↦ suppMultiEq s (q - r))
      (fun r ν ↦ iteratedDeriv r (h a) θ / (r ! : ℝ) *
        ∏ j ∈ s, (iteratedDeriv (ν j) (h j) θ / ((ν j)! : ℝ)))]
    refine Finset.sum_bij
      (fun (p : Σ r : ℕ, ι → ℕ) _ ↦ Function.update p.2 a p.1) ?_ ?_ ?_ ?_
    · intro ⟨r, ν⟩ hp
      rw [Finset.mem_sigma, Finset.mem_range, mem_suppMultiEq] at hp
      dsimp only at hp
      rw [mem_suppMultiEq]
      refine ⟨fun i hi ↦ ?_, ?_⟩
      · have hne : i ≠ a := fun h ↦ hi (h ▸ Finset.mem_insert_self a s)
        have hns : i ∉ s := fun h ↦ hi (Finset.mem_insert_of_mem h)
        simp [hne, hp.2.1 i hns]
      · dsimp only
        rw [Finset.sum_insert ha, Function.update_self]
        have hrest : ∑ x ∈ s, Function.update ν a r x = ∑ x ∈ s, ν x :=
          Finset.sum_congr rfl fun x hx ↦ Function.update_of_ne (by rintro rfl; exact ha hx) _ _
        have hq1 : r < q + 1 := hp.1
        have hq2 : ∑ x ∈ s, ν x = q - r := hp.2.2
        rw [hrest, hq2]; omega
    · intro ⟨r₁, ν₁⟩ hp₁ ⟨r₂, ν₂⟩ hp₂ heq
      rw [Finset.mem_sigma, Finset.mem_range, mem_suppMultiEq] at hp₁ hp₂
      dsimp only at hp₁ hp₂
      have hr : r₁ = r₂ := by
        have := congrFun heq a; simpa using this
      subst hr
      have hν : ν₁ = ν₂ := by
        ext i
        by_cases hi : i = a
        · subst hi; rw [hp₁.2.1 i ha, hp₂.2.1 i ha]
        · have := congrFun heq i; simpa [hi] using this
      subst hν; rfl
    · intro μ hμ
      rw [mem_suppMultiEq] at hμ
      have hμa : μ a ≤ q := by
        have := Finset.single_le_sum (f := μ) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_insert_self a s)
        omega
      let ν : ι → ℕ := Function.update μ a 0
      refine ⟨⟨μ a, ν⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, Finset.mem_range, mem_suppMultiEq]
        dsimp only
        refine ⟨by omega, fun i hi ↦ ?_, ?_⟩
        · by_cases hia : i = a
          · subst hia; simp [ν]
          · simp [ν, hia, hμ.1 i (by simp [hia, hi])]
        · have h1 := hμ.2
          rw [Finset.sum_insert ha] at h1
          have hrest : ∑ i ∈ s, ν i = ∑ i ∈ s, μ i :=
            Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (by rintro rfl; exact ha hi) _ _
          rw [hrest]; omega
      · ext i
        by_cases hi : i = a
        · subst hi; simp [ν]
        · simp [ν, hi]
    · intro ⟨r, ν⟩ _
      rw [Finset.prod_insert ha, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (by rintro rfl; exact ha hj)]

/-- Explicit Stirling-sum expansion of `mixedDerivLogRatio c r s u v` on `(0, ∞)²`. -/
private noncomputable def explicitMixed (c : ℝ) (r s : ℕ) (u v : ℝ) : ℝ :=
  u⁻¹ ^ r * v⁻¹ ^ s * ∑ k ∈ Finset.range (r + 1), ∑ l ∈ Finset.range (s + 1),
    (stirlingCoeff r k : ℝ) * (stirlingCoeff s l : ℝ) * (-1 : ℝ) ^ l *
      iteratedDeriv (k + l) smoothRho (Real.log u - Real.log v + c)

private theorem mixedDerivLogRatio_eq_explicitMixed (c : ℝ) (r s : ℕ) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) :
    mixedDerivLogRatio c r s u v = explicitMixed c r s u v := by
  unfold explicitMixed
  rw [mixedDerivLogRatio_eq_iteratedDeriv]
  have hinner : ∀ u' > 0, iteratedDeriv s (fun t ↦ smoothLogRatio c u' t) v =
      v⁻¹ ^ s * ∑ l ∈ Finset.range (s + 1),
        (stirlingCoeff s l : ℝ) * (-1 : ℝ) ^ l *
          iteratedDeriv l smoothRho (Real.log u' - Real.log v + c) := by
    intro u' _
    let g : ℝ → ℝ := fun y ↦ smoothRho (Real.log u' - y + c)
    have hg : ContDiff ℝ ∞ g :=
      contDiff_smoothRho.comp ((contDiff_const.sub contDiff_id).add contDiff_const)
    have h1 := iteratedDeriv_comp_log hg s hv
    have hgl : ∀ l y,
        iteratedDeriv l g y = (-1 : ℝ) ^ l * iteratedDeriv l smoothRho (Real.log u' - y + c) := by
      intro l y
      have hrew : g = fun z ↦ smoothRho ((-1 : ℝ) * z + (Real.log u' + c)) := by
        ext z; simp [g]; ring_nf
      rw [hrew, iteratedDeriv_comp_affine contDiff_smoothRho l (-1 : ℝ) (Real.log u' + c) y]
      congr 2; ring
    simp_rw [smoothLogRatio_eq_smoothRho]
    change iteratedDeriv s (fun t ↦ g (Real.log t)) v = _
    rw [h1]; congr 1
    refine Finset.sum_congr rfl fun l _ ↦ by rw [hgl l (Real.log v)]; ring
  have hnhds : (fun u' ↦ iteratedDeriv s (fun t ↦ smoothLogRatio c u' t) v) =ᶠ[𝓝 u]
      fun u' ↦ v⁻¹ ^ s * ∑ l ∈ Finset.range (s + 1),
        (stirlingCoeff s l : ℝ) * (-1 : ℝ) ^ l *
          iteratedDeriv l smoothRho (Real.log u' - Real.log v + c) :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hu) fun u' hu' ↦ hinner u' hu'
  rw [hnhds.iteratedDeriv_eq r]
  let G : ℝ → ℝ := fun y ↦ v⁻¹ ^ s * ∑ l ∈ Finset.range (s + 1),
    (stirlingCoeff s l : ℝ) * (-1 : ℝ) ^ l * iteratedDeriv l smoothRho (y - Real.log v + c)
  have hG : ContDiff ℝ ∞ G := by
    refine contDiff_const.mul (ContDiff.sum fun l _ ↦ contDiff_const.mul ?_)
    exact (contDiff_iteratedDeriv_infty contDiff_smoothRho l).comp
      ((contDiff_id.sub contDiff_const).add contDiff_const)
  have houter := iteratedDeriv_comp_log hG r hu
  have hGk : ∀ k y, iteratedDeriv k G y =
      v⁻¹ ^ s * ∑ l ∈ Finset.range (s + 1),
        (stirlingCoeff s l : ℝ) * (-1 : ℝ) ^ l *
          iteratedDeriv (k + l) smoothRho (y - Real.log v + c) := by
    intro k y
    dsimp only [G]
    rw [iteratedDeriv_const_mul_field]
    congr 1
    have hcd : ∀ l ∈ Finset.range (s + 1),
        ContDiffAt ℝ k (fun z ↦ (stirlingCoeff s l : ℝ) * (-1 : ℝ) ^ l *
          iteratedDeriv l smoothRho (z - Real.log v + c)) y := fun l _ ↦
      ((contDiff_const.mul ((contDiff_iteratedDeriv_infty contDiff_smoothRho l).comp
        ((contDiff_id.sub contDiff_const).add contDiff_const))).of_le
        (by exact_mod_cast le_top)).contDiffAt
    rw [iteratedDeriv_fun_sum hcd]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [iteratedDeriv_const_mul_field]
    congr 1
    have hshift : (fun z ↦ iteratedDeriv l smoothRho (z - Real.log v + c)) =
        fun z ↦ iteratedDeriv l smoothRho (z + (c - Real.log v)) := by
      ext z; congr 1; ring
    rw [hshift, iteratedDeriv_comp_add_const, iteratedDeriv_iteratedDeriv]
    dsimp only
    rw [show y + (c - Real.log v) = y - Real.log v + c by ring]
  change iteratedDeriv r (fun u' ↦ G (Real.log u')) u = _
  rw [houter]
  simp_rw [hGk]
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_assoc, mul_comm (stirlingCoeff r k : ℝ) (v⁻¹ ^ s), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

private theorem mixedDerivLogRatio_eq_swap (c : ℝ) (r s : ℕ) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) :
    iteratedDeriv s (fun t ↦ iteratedDeriv r (fun w ↦ smoothLogRatio c w t) u) v =
      mixedDerivLogRatio c r s u v := by
  rw [mixedDerivLogRatio_eq_explicitMixed c r s hu hv]
  unfold explicitMixed
  have hinner : ∀ v' > 0, iteratedDeriv r (fun w ↦ smoothLogRatio c w v') u =
      u⁻¹ ^ r * ∑ k ∈ Finset.range (r + 1),
        (stirlingCoeff r k : ℝ) *
          iteratedDeriv k smoothRho (Real.log u - Real.log v' + c) := by
    intro v' _
    let g : ℝ → ℝ := fun y ↦ smoothRho (y - Real.log v' + c)
    have hg : ContDiff ℝ ∞ g :=
      contDiff_smoothRho.comp ((contDiff_id.sub contDiff_const).add contDiff_const)
    have h1 := iteratedDeriv_comp_log hg r hu
    have hgk : ∀ k y,
        iteratedDeriv k g y = iteratedDeriv k smoothRho (y - Real.log v' + c) := by
      intro k y
      have hrew : g = fun z ↦ smoothRho (z + (c - Real.log v')) := by
        ext z; simp [g]; ring_nf
      rw [hrew, iteratedDeriv_comp_add_const]
      dsimp only
      congr 1; ring
    simp_rw [smoothLogRatio_eq_smoothRho]
    change iteratedDeriv r (fun w ↦ g (Real.log w)) u = _
    rw [h1]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ by rw [hgk k (Real.log u)]
  have hnhds : (fun v' ↦ iteratedDeriv r (fun w ↦ smoothLogRatio c w v') u) =ᶠ[𝓝 v]
      fun v' ↦ u⁻¹ ^ r * ∑ k ∈ Finset.range (r + 1),
        (stirlingCoeff r k : ℝ) *
          iteratedDeriv k smoothRho (Real.log u - Real.log v' + c) :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hv) fun v' hv' ↦ hinner v' hv'
  rw [hnhds.iteratedDeriv_eq s]
  let H : ℝ → ℝ := fun y ↦ u⁻¹ ^ r * ∑ k ∈ Finset.range (r + 1),
    (stirlingCoeff r k : ℝ) * iteratedDeriv k smoothRho (Real.log u - y + c)
  have hH : ContDiff ℝ ∞ H := by
    refine contDiff_const.mul (ContDiff.sum fun k _ ↦ contDiff_const.mul ?_)
    exact (contDiff_iteratedDeriv_infty contDiff_smoothRho k).comp
      ((contDiff_const.sub contDiff_id).add contDiff_const)
  have houter := iteratedDeriv_comp_log hH s hv
  have hHl : ∀ l y, iteratedDeriv l H y =
      u⁻¹ ^ r * ∑ k ∈ Finset.range (r + 1),
        (stirlingCoeff r k : ℝ) * (-1 : ℝ) ^ l *
          iteratedDeriv (k + l) smoothRho (Real.log u - y + c) := by
    intro l y
    dsimp only [H]
    rw [iteratedDeriv_const_mul_field]
    congr 1
    have hcd : ∀ k ∈ Finset.range (r + 1),
        ContDiffAt ℝ l (fun z ↦ (stirlingCoeff r k : ℝ) *
          iteratedDeriv k smoothRho (Real.log u - z + c)) y := fun k _ ↦
      ((contDiff_const.mul ((contDiff_iteratedDeriv_infty contDiff_smoothRho k).comp
        ((contDiff_const.sub contDiff_id).add contDiff_const))).of_le
        (by exact_mod_cast le_top)).contDiffAt
    rw [iteratedDeriv_fun_sum hcd]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iteratedDeriv_const_mul_field]
    have hrew : (fun z ↦ iteratedDeriv k smoothRho (Real.log u - z + c)) =
        fun z ↦ iteratedDeriv k smoothRho ((-1 : ℝ) * z + (Real.log u + c)) := by
      ext z; congr 1; ring
    rw [hrew, iteratedDeriv_comp_affine (contDiff_iteratedDeriv_infty contDiff_smoothRho k) l
      (-1 : ℝ) (Real.log u + c) y, iteratedDeriv_iteratedDeriv, add_comm l k]
    rw [show (-1 : ℝ) * y + (Real.log u + c) = Real.log u - y + c by ring]
    ring
  change iteratedDeriv s (fun v' ↦ H (Real.log v')) v = _
  rw [houter]
  simp_rw [hHl]
  rw [Finset.mul_sum, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

private theorem contDiffAt_explicitMixed (c : ℝ) (r s : ℕ) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ explicitMixed c r s q.1 q.2) (u, v) := by
  unfold explicitMixed
  have hlog1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ Real.log q.1) (u, v) :=
    (Real.contDiffAt_log.mpr hu.ne').comp (u, v) contDiffAt_fst
  have hlog2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ Real.log q.2) (u, v) :=
    (Real.contDiffAt_log.mpr hv.ne').comp (u, v) contDiffAt_snd
  have hinv1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ q.1⁻¹ ^ r) (u, v) :=
    (contDiffAt_fst.inv hu.ne').pow r
  have hinv2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ q.2⁻¹ ^ s) (u, v) :=
    (contDiffAt_snd.inv hv.ne').pow s
  refine (hinv1.mul hinv2).mul (ContDiffAt.sum fun k _ ↦ ContDiffAt.sum fun l _ ↦ ?_)
  refine contDiffAt_const.mul ?_
  exact ((contDiff_iteratedDeriv_infty contDiff_smoothRho (k + l)).contDiffAt).comp (u, v)
    ((hlog1.sub hlog2).add contDiffAt_const)

private theorem hasDerivAt_mixedDerivLogRatio_line (c : ℝ) (r s : ℕ) {a b da db θ : ℝ}
    (hu : 0 < a + θ * da) (hv : 0 < b + θ * db) :
    HasDerivAt (fun t ↦ mixedDerivLogRatio c r s (a + t * da) (b + t * db))
      (mixedDerivLogRatio c (r + 1) s (a + θ * da) (b + θ * db) * da +
        mixedDerivLogRatio c r (s + 1) (a + θ * da) (b + θ * db) * db) θ := by
  set u := a + θ * da
  set v := b + θ * db
  have hcd := contDiffAt_explicitMixed c r s hu hv
  have hfderiv : HasFDerivAt (fun q : ℝ × ℝ ↦ explicitMixed c r s q.1 q.2)
      (fderiv ℝ (fun q : ℝ × ℝ ↦ explicitMixed c r s q.1 q.2) (u, v)) (u, v) :=
    (hcd.differentiableAt (by simp)).hasFDerivAt
  let L := fderiv ℝ (fun q : ℝ × ℝ ↦ explicitMixed c r s q.1 q.2) (u, v)
  have hdu : L (1, 0) = mixedDerivLogRatio c (r + 1) s u v := by
    have hcurve : HasDerivAt (fun w : ℝ ↦ (w, v)) (1, 0) u :=
      (hasDerivAt_id u).prodMk (hasDerivAt_const u v)
    have hcomp := hfderiv.comp_hasDerivAt u hcurve
    have heq : (fun w : ℝ ↦ mixedDerivLogRatio c r s w v) =ᶠ[𝓝 u]
        fun w : ℝ ↦ explicitMixed c r s w v :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hu) fun w hw ↦
        mixedDerivLogRatio_eq_explicitMixed c r s hw hv
    have h1 := (hcomp.congr_of_eventuallyEq heq).deriv
    rw [← h1]
    simp_rw [mixedDerivLogRatio_eq_iteratedDeriv]
    rw [iteratedDeriv_succ]
  have hdv : L (0, 1) = mixedDerivLogRatio c r (s + 1) u v := by
    have hcurve : HasDerivAt (fun w : ℝ ↦ (u, w)) (0, 1) v :=
      (hasDerivAt_const v u).prodMk (hasDerivAt_id v)
    have hcomp := hfderiv.comp_hasDerivAt v hcurve
    have heq : (fun w : ℝ ↦ iteratedDeriv s
          (fun t ↦ iteratedDeriv r (fun z ↦ smoothLogRatio c z t) u) w) =ᶠ[𝓝 v]
        fun w : ℝ ↦ explicitMixed c r s u w :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hv) fun w hw ↦ by
        rw [mixedDerivLogRatio_eq_swap c r s hu hw,
          mixedDerivLogRatio_eq_explicitMixed c r s hu hw]
    have h1 := (hcomp.congr_of_eventuallyEq heq).deriv
    rw [← h1, ← mixedDerivLogRatio_eq_swap c r (s + 1) hu hv, iteratedDeriv_succ]
  have hline : HasDerivAt (fun t : ℝ ↦ (a + t * da, b + t * db)) (da, db) θ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ a + t * da) da θ := by
      simpa using ((hasDerivAt_id θ).mul_const da).const_add a
    have h2 : HasDerivAt (fun t : ℝ ↦ b + t * db) db θ := by
      simpa using ((hasDerivAt_id θ).mul_const db).const_add b
    exact h1.prodMk h2
  have hcomp := hfderiv.comp_hasDerivAt θ hline
  have hLval : L (da, db) =
      mixedDerivLogRatio c (r + 1) s u v * da + mixedDerivLogRatio c r (s + 1) u v * db := by
    have hvec : (da, db) = da • ((1 : ℝ), (0 : ℝ)) + db • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hdu, hdv]
    ring
  rw [hLval] at hcomp
  have hcont1 : ContinuousAt (fun t : ℝ ↦ a + t * da) θ := by fun_prop
  have hcont2 : ContinuousAt (fun t : ℝ ↦ b + t * db) θ := by fun_prop
  have hnhds : (fun t : ℝ ↦ mixedDerivLogRatio c r s (a + t * da) (b + t * db)) =ᶠ[𝓝 θ]
      fun t : ℝ ↦ explicitMixed c r s (a + t * da) (b + t * db) := by
    filter_upwards [hcont1.eventually (Ioi_mem_nhds hu),
      hcont2.eventually (Ioi_mem_nhds hv)] with t ht1 ht2
    exact mixedDerivLogRatio_eq_explicitMixed c r s ht1 ht2
  exact hcomp.congr_of_eventuallyEq hnhds

private theorem iteratedDeriv_smoothLogRatio_line (c : ℝ) (q : ℕ) {a b da db θ : ℝ}
    (hu : 0 < a + θ * da) (hv : 0 < b + θ * db) :
    iteratedDeriv q (fun t ↦ smoothLogRatio c (a + t * da) (b + t * db)) θ =
      ∑ r ∈ Finset.range (q + 1), (q.choose r : ℝ) *
        mixedDerivLogRatio c r (q - r) (a + θ * da) (b + θ * db) *
          da ^ r * db ^ (q - r) := by
  induction q generalizing θ with
  | zero =>
    simp [mixedDerivLogRatio_eq_iteratedDeriv]
  | succ q ih =>
    rw [iteratedDeriv_succ]
    have hcont1 : ContinuousAt (fun t : ℝ ↦ a + t * da) θ := by fun_prop
    have hcont2 : ContinuousAt (fun t : ℝ ↦ b + t * db) θ := by fun_prop
    have hnhds : iteratedDeriv q (fun t ↦ smoothLogRatio c (a + t * da) (b + t * db)) =ᶠ[𝓝 θ]
        fun t ↦ ∑ r ∈ Finset.range (q + 1), (q.choose r : ℝ) *
          mixedDerivLogRatio c r (q - r) (a + t * da) (b + t * db) *
            da ^ r * db ^ (q - r) := by
      filter_upwards [hcont1.eventually (Ioi_mem_nhds hu),
        hcont2.eventually (Ioi_mem_nhds hv)] with t ht1 ht2
      exact ih ht1 ht2
    rw [hnhds.deriv_eq]
    have hderiv_sum : HasDerivAt
        (fun t ↦ ∑ r ∈ Finset.range (q + 1), (q.choose r : ℝ) *
          mixedDerivLogRatio c r (q - r) (a + t * da) (b + t * db) *
            da ^ r * db ^ (q - r))
        (∑ r ∈ Finset.range (q + 1), (q.choose r : ℝ) *
          (mixedDerivLogRatio c (r + 1) (q - r) (a + θ * da) (b + θ * db) * da +
            mixedDerivLogRatio c r (q - r + 1) (a + θ * da) (b + θ * db) * db) *
            da ^ r * db ^ (q - r)) θ := by
      refine HasDerivAt.fun_sum fun r _ ↦ ?_
      have hd := hasDerivAt_mixedDerivLogRatio_line c r (q - r) hu hv
      exact (((hd.const_mul (q.choose r : ℝ)).mul_const (da ^ r)).mul_const (db ^ (q - r)))
    rw [hderiv_sum.deriv]
    let M : ℕ → ℕ → ℝ := fun r s ↦
      mixedDerivLogRatio c r s (a + θ * da) (b + θ * db) * da ^ r * db ^ s
    have hsplit : ∑ r ∈ Finset.range (q + 1), (q.choose r : ℝ) *
        (mixedDerivLogRatio c (r + 1) (q - r) (a + θ * da) (b + θ * db) * da +
          mixedDerivLogRatio c r (q - r + 1) (a + θ * da) (b + θ * db) * db) *
          da ^ r * db ^ (q - r) =
        (∑ r ∈ Finset.range (q + 1), (q.choose r : ℝ) * M (r + 1) (q - r)) +
        (∑ r ∈ Finset.range (q + 1), (q.choose r : ℝ) * M r (q - r + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [M]; rw [pow_succ, pow_succ]; ring
    rw [hsplit]
    have h1 : ∑ r ∈ Finset.range (q + 1), (q.choose r : ℝ) * M (r + 1) (q - r) =
        ∑ r ∈ Finset.range q, (q.choose r : ℝ) * M (r + 1) (q - r) +
          (q.choose q : ℝ) * M (q + 1) 0 := by
      rw [Finset.sum_range_succ]; simp
    have h2 : ∑ r ∈ Finset.range (q + 1), (q.choose r : ℝ) * M r (q - r + 1) =
        (q.choose 0 : ℝ) * M 0 (q + 1) +
          ∑ r ∈ Finset.range q, (q.choose (r + 1) : ℝ) * M (r + 1) (q - r) := by
      rw [Finset.sum_range_succ', add_comm]
      congr 1
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrq : r < q := Finset.mem_range.mp hr
      rw [show q - (r + 1) + 1 = q - r by omega]
    rw [h1, h2]
    have hrhs : ∑ r ∈ Finset.range (q + 2), ((q + 1).choose r : ℝ) *
        mixedDerivLogRatio c r (q + 1 - r) (a + θ * da) (b + θ * db) *
          da ^ r * db ^ (q + 1 - r) =
        ∑ r ∈ Finset.range (q + 2), ((q + 1).choose r : ℝ) * M r (q + 1 - r) := by
      refine Finset.sum_congr rfl fun r _ ↦ by dsimp only [M]; ring
    rw [hrhs, Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero, Nat.cast_one]
    have hmid : ∑ r ∈ Finset.range q, ((q + 1).choose (r + 1) : ℝ) * M (r + 1) (q - r) =
        (∑ r ∈ Finset.range q, (q.choose r : ℝ) * M (r + 1) (q - r)) +
        (∑ r ∈ Finset.range q, (q.choose (r + 1) : ℝ) * M (r + 1) (q - r)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]; ring
    simp only [Nat.succ_sub_succ_eq_sub]
    rw [hmid]; ring

/-- Smoothness of `smoothLogRatio` along a positive affine line segment. -/
theorem contDiffAt_smoothLogRatio_line (c : ℝ) {a b da db θ : ℝ}
    (hu : 0 < a + θ * da) (hv : 0 < b + θ * db) :
    ContDiffAt ℝ ∞ (fun t ↦ smoothLogRatio c (a + t * da) (b + t * db)) θ := by
  simp_rw [smoothLogRatio_eq_smoothRho]
  have h1 : ContDiffAt ℝ ∞ (fun t : ℝ ↦ Real.log (a + t * da)) θ :=
    (Real.contDiffAt_log.mpr hu.ne').comp θ
      (contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const))
  have h2 : ContDiffAt ℝ ∞ (fun t : ℝ ↦ Real.log (b + t * db)) θ :=
    (Real.contDiffAt_log.mpr hv.ne').comp θ
      (contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const))
  exact (contDiff_smoothRho.contDiffAt).comp θ ((h1.sub h2).add contDiffAt_const)

/-- Directional `q`-th derivative of a finite product of `smoothLogRatio` factors. -/
theorem iteratedDeriv_prod_smoothLogRatio_line {ι : Type*} [DecidableEq ι] [Fintype ι]
    (A : Finset ι) (c : ℝ) (a b da db : ι → ℝ) {θ : ℝ}
    (hu : ∀ j ∈ A, 0 < a j + θ * da j) (hv : ∀ j ∈ A, 0 < b j + θ * db j) (q : ℕ) :
    iteratedDeriv q (fun t ↦ ∏ j ∈ A, smoothLogRatio c (a j + t * da j) (b j + t * db j)) θ /
        (q ! : ℝ) =
      ∑ γ ∈ suppMultiEq (A.disjSum A) q,
        ∏ j ∈ A,
          (mixedDerivLogRatio c (γ (Sum.inl j)) (γ (Sum.inr j))
              (a j + θ * da j) (b j + θ * db j) /
            (((γ (Sum.inl j))! : ℝ) * ((γ (Sum.inr j))! : ℝ))) *
          da j ^ (γ (Sum.inl j)) * db j ^ (γ (Sum.inr j)) := by
  have hcd : ∀ j ∈ A,
      ContDiffAt ℝ ∞ (fun t ↦ smoothLogRatio c (a j + t * da j) (b j + t * db j)) θ :=
    fun j hj ↦ contDiffAt_smoothLogRatio_line c (hu j hj) (hv j hj)
  rw [iteratedDeriv_finset_prod_div_factorial A _ hcd q]
  have hfac_term : ∀ ν ∈ suppMultiEq A q,
      ∏ j ∈ A, (iteratedDeriv (ν j)
        (fun t ↦ smoothLogRatio c (a j + t * da j) (b j + t * db j)) θ / ((ν j)! : ℝ)) =
      ∑ r ∈ Fintype.piFinset (fun j : ι ↦ if j ∈ A then Finset.range (ν j + 1) else {0}),
        ∏ j ∈ A,
          (mixedDerivLogRatio c (r j) (ν j - r j) (a j + θ * da j) (b j + θ * db j) /
            (((r j)! : ℝ) * ((ν j - r j)! : ℝ))) *
          da j ^ (r j) * db j ^ (ν j - r j) := by
    intro ν _
    have hprod_eq : ∏ j ∈ A, (iteratedDeriv (ν j)
        (fun t ↦ smoothLogRatio c (a j + t * da j) (b j + t * db j)) θ / ((ν j)! : ℝ)) =
        ∏ j ∈ A, ∑ rj ∈ Finset.range (ν j + 1),
          (mixedDerivLogRatio c rj (ν j - rj) (a j + θ * da j) (b j + θ * db j) /
            ((rj ! : ℝ) * ((ν j - rj)! : ℝ))) *
          da j ^ rj * db j ^ (ν j - rj) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [iteratedDeriv_smoothLogRatio_line c (ν j) (hu j hj) (hv j hj), Finset.sum_div]
      refine Finset.sum_congr rfl fun rj hrj ↦ ?_
      have hrle : rj ≤ ν j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hrj)
      have hch : ((ν j).choose rj : ℝ) * ((rj ! : ℝ) * ((ν j - rj)! : ℝ)) = ((ν j)! : ℝ) := by
        rw [← mul_assoc]
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrle
      have hne1 : ((ν j)! : ℝ) ≠ 0 := by positivity
      have hne2 : (rj ! : ℝ) ≠ 0 := by positivity
      have hne3 : ((ν j - rj)! : ℝ) ≠ 0 := by positivity
      field_simp [hne1, hne2, hne3]
      rw [← hch]; ring
    rw [hprod_eq, Finset.prod_sum]
    refine Finset.sum_bij (fun f _ i ↦ if hi : i ∈ A then f i hi else 0) ?_ ?_ ?_ ?_
    · intro f hf
      rw [Finset.mem_pi] at hf
      rw [Fintype.mem_piFinset]
      intro i
      by_cases hi : i ∈ A
      · simp [hi, hf i hi]
      · simp [hi]
    · intro f₁ _ f₂ _ heq
      ext i hi
      have := congrFun heq i
      simpa [hi] using this
    · intro r hr
      rw [Fintype.mem_piFinset] at hr
      refine ⟨fun i _ ↦ r i, Finset.mem_pi.mpr fun i hi ↦ by simpa [hi] using hr i, ?_⟩
      ext i
      by_cases hi : i ∈ A
      · simp [hi]
      · simp only [hi, ↓reduceDIte]
        have hri := hr i
        simp only [hi, ↓reduceIte, Finset.mem_singleton] at hri
        exact hri.symm
    · intro f _
      rw [← Finset.prod_attach A (fun j ↦
        mixedDerivLogRatio c (if hi : j ∈ A then f j hi else 0)
            (ν j - if hi : j ∈ A then f j hi else 0) (a j + θ * da j) (b j + θ * db j) /
          (((if hi : j ∈ A then f j hi else 0)! : ℝ) *
            ((ν j - if hi : j ∈ A then f j hi else 0)! : ℝ)) *
        da j ^ (if hi : j ∈ A then f j hi else 0) *
        db j ^ (ν j - if hi : j ∈ A then f j hi else 0))]
      refine Finset.prod_congr rfl fun j _ ↦ by simp [j.2]
  rw [Finset.sum_congr rfl hfac_term,
    Finset.sum_sigma' (suppMultiEq A q)
      (fun ν ↦ Fintype.piFinset fun j : ι ↦ if j ∈ A then Finset.range (ν j + 1) else {0})
      (fun ν r ↦ ∏ j ∈ A, (mixedDerivLogRatio c (r j) (ν j - r j)
        (a j + θ * da j) (b j + θ * db j) / (((r j)! : ℝ) * ((ν j - r j)! : ℝ)) *
        da j ^ (r j) * db j ^ (ν j - r j)))]
  refine Finset.sum_bij
    (fun p _ x ↦ match x with
      | Sum.inl j => p.2 j
      | Sum.inr j => p.1 j - p.2 j) ?_ ?_ ?_ ?_
  · intro ⟨ν, r⟩ hp
    rw [Finset.mem_sigma, mem_suppMultiEq, Fintype.mem_piFinset] at hp
    dsimp only at hp
    rw [mem_suppMultiEq]
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · cases x with
      | inl j =>
        have hj : j ∉ A := fun h ↦ hx (Finset.mem_disjSum.mpr (Or.inl ⟨j, h, rfl⟩))
        have := hp.2 j; simpa [hj] using this
      | inr j =>
        have hj : j ∉ A := fun h ↦ hx (Finset.mem_disjSum.mpr (Or.inr ⟨j, h, rfl⟩))
        simp [hp.1.1 j hj]
    · rw [Finset.sum_disjSum]
      dsimp only
      rw [← Finset.sum_add_distrib, ← hp.1.2]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hrj : r j ≤ ν j := by
        have := hp.2 j; simp only [hj, ↓reduceIte, Finset.mem_range] at this; omega
      omega
  · intro ⟨ν₁, r₁⟩ hp₁ ⟨ν₂, r₂⟩ hp₂ heq
    rw [Finset.mem_sigma, mem_suppMultiEq, Fintype.mem_piFinset] at hp₁ hp₂
    dsimp only at hp₁ hp₂
    have hr : r₁ = r₂ := by
      ext j; exact congrFun heq (Sum.inl j)
    have hν : ν₁ = ν₂ := by
      ext j
      by_cases hj : j ∈ A
      · have hr1 : r₁ j ≤ ν₁ j := by
          have := hp₁.2 j; simp only [hj, ↓reduceIte, Finset.mem_range] at this; omega
        have hr2 : r₂ j ≤ ν₂ j := by
          have := hp₂.2 j; simp only [hj, ↓reduceIte, Finset.mem_range] at this; omega
        have hsub : ν₁ j - r₁ j = ν₂ j - r₂ j := congrFun heq (Sum.inr j)
        have hrj : r₁ j = r₂ j := congrFun hr j
        omega
      · rw [hp₁.1.1 j hj, hp₂.1.1 j hj]
    subst hr; subst hν; rfl
  · intro γ hγ
    rw [mem_suppMultiEq] at hγ
    let ν : ι → ℕ := fun j ↦ γ (Sum.inl j) + γ (Sum.inr j)
    let r : ι → ℕ := fun j ↦ γ (Sum.inl j)
    refine ⟨⟨ν, r⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma, mem_suppMultiEq, Fintype.mem_piFinset]
      dsimp only
      refine ⟨⟨fun j hj ↦ ?_, ?_⟩, fun j ↦ ?_⟩
      · have h1 : γ (Sum.inl j) = 0 :=
          hγ.1 (Sum.inl j) (by simp [Finset.mem_disjSum, hj])
        have h2 : γ (Sum.inr j) = 0 :=
          hγ.1 (Sum.inr j) (by simp [Finset.mem_disjSum, hj])
        simp [ν, h1, h2]
      · have hsum := hγ.2
        rw [Finset.sum_disjSum, ← Finset.sum_add_distrib] at hsum
        exact hsum
      · by_cases hj : j ∈ A
        · simp only [hj, ↓reduceIte, Finset.mem_range, ν, r]; omega
        · simp only [hj, ↓reduceIte, Finset.mem_singleton, r]
          exact hγ.1 (Sum.inl j) (by simp [Finset.mem_disjSum, hj])
    · ext x
      cases x with
      | inl j => rfl
      | inr j => simp [ν, r]
  · intro ⟨ν, r⟩ _
    rfl

/-- Lagrange Taylor remainder on `[0, 1]` for a `C^∞` univariate function. -/
theorem taylor_lagrange_unit_interval {f : ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hf : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ f θ) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      f 1 - ∑ q ∈ Finset.range m, iteratedDeriv q f 0 / (q ! : ℝ) =
        iteratedDeriv m f θ / (m ! : ℝ) := by
  have hcd_on : ContDiffOn ℝ m f (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact fun θ hθ ↦ ((hf θ hθ).of_le (by exact_mod_cast le_top)).contDiffWithinAt
  have hm_cast : ((m - 1 : ℕ) : WithTop ℕ∞) + 1 = (m : WithTop ℕ∞) := by
    exact_mod_cast Nat.sub_add_cancel hm
  have hlag := taylor_mean_remainder_lagrange_iteratedDeriv (f := f) (x₀ := 0) (x := 1)
    (n := m - 1) (by norm_num) (hm_cast.symm ▸ hcd_on)
  rcases hlag with ⟨θ, hθ, heq⟩
  rw [Set.uIoo_of_le zero_le_one] at hθ
  rw [Nat.sub_add_cancel hm, sub_zero, one_pow, mul_one] at heq
  have htaylor : taylorWithinEval f (m - 1) (Set.uIcc (0 : ℝ) 1) 0 1 =
      ∑ q ∈ Finset.range m, iteratedDeriv q f 0 / (q ! : ℝ) := by
    rw [taylor_within_apply, Nat.sub_add_cancel hm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [sub_zero, one_pow, mul_one, smul_eq_mul, div_eq_inv_mul]
    congr 1
    have huniq : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      exact uniqueDiffOn_Icc zero_lt_one
    have hck : ContDiffAt ℝ q f 0 :=
      (hf 0 ⟨le_rfl, zero_le_one⟩).of_le (by exact_mod_cast le_top)
    exact iteratedDerivWithin_eq_iteratedDeriv huniq hck Set.left_mem_uIcc
  rw [htaylor] at heq
  exact ⟨θ, hθ, heq⟩

/-! ### 4. Supporting Bounds for Terms 1, 2, and 3 -/

/-- At a good point `x`, if `‖∇^t φ_i(x)‖ = 0` (`t ≤ d`), then `‖∇^j φ_i(x)‖ = 0` for all
`j ≥ t`, hence `∇^t p_i(x + √λ y) = 0` identically for all `y`. -/
theorem good_zero_propagates {n k d : ℕ} {ε lam : ℝ} (hlam0 : 0 ≤ lam)
    {p : Fin k → MvPolynomial (Fin n) ℝ} (hp : ∀ i, (p i).totalDegree ≤ d)
    {x : Fin n → ℝ} (hgood : IsGoodPoint d ε lam p x)
    (i : Fin k) {t : ℕ} (ht : t ≤ d)
    (h0 : polyGradSq t (smoothedPoly lam (p i)) x = 0) :
    ∀ y : Fin n → ℝ,
      polyGradSq t (p i) (fun r ↦ x r + Real.sqrt lam * y r) = 0 ∧
      polyGradDiffNorm t (p i) x lam y = 0 := by
  have hall_phi : ∀ j : ℕ, t ≤ j → polyGradSq j (smoothedPoly lam (p i)) x = 0 := by
    intro j hj
    by_cases hjd : j ≤ d
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
      induction m with
      | zero => simpa using h0
      | succ m ih =>
        have hprev := ih (by omega) (by omega)
        have hstep := hgood i (t + m) (by omega)
        have hprev_norm : polyGradNorm (t + m) (smoothedPoly lam (p i)) x = 0 := by
          rw [polyGradNorm_eq_sqrt, hprev, Real.sqrt_zero]
        rw [hprev_norm, mul_zero] at hstep
        have hnorm0 : polyGradNorm (t + m + 1) (smoothedPoly lam (p i)) x = 0 :=
          le_antisymm hstep (polyGradNorm_nonneg _ _ _)
        rw [show t + (m + 1) = t + m + 1 by omega, ← polyGradNorm_sq, hnorm0, zero_pow two_ne_zero]
    · rw [polyGradSq_eq_sum]
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      have hdeg : (smoothedPoly lam (p i)).totalDegree ≤ d :=
        (totalDegree_smoothedPoly_le lam (p i)).trans (hp i)
      have hα_gt : (smoothedPoly lam (p i)).totalDegree < multiNorm α := by
        rw [mem_multiIndicesEq.mp hα]; omega
      rw [mvPolyPDeriv_eq_zero_of_totalDegree_lt hα_gt, map_zero, zero_pow two_ne_zero]
  have hderiv_zero : ∀ (β : Fin n → ℕ), t ≤ multiNorm β →
      MvPolynomial.eval x (mvPolyPDeriv β (smoothedPoly lam (p i))) = 0 := by
    intro β hβ
    have hsum0 := hall_phi (multiNorm β) hβ
    rw [polyGradSq_eq_sum] at hsum0
    have hsq0 : (MvPolynomial.eval x (mvPolyPDeriv β (smoothedPoly lam (p i)))) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum0 β
        (mem_multiIndicesEq.mpr rfl)
    exact sq_eq_zero_iff.mp hsq0
  have hshift_zero : ∀ (y : Fin n → ℝ) (β : Fin n → ℕ), multiNorm β = t →
      MvPolynomial.eval (fun r ↦ x r + Real.sqrt lam * y r) (mvPolyPDeriv β (p i)) = 0 := by
    intro y β hβ
    rw [lem_expanding (d := d) (mvPolyPDeriv β (p i))
      ((totalDegree_mvPolyPDeriv_le β (p i)).trans (by have := hp i; omega)) x y hlam0]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [mvPolyPDeriv_smoothedPoly, ← mvPolyPDeriv_add_index, ← mvPolyPDeriv_smoothedPoly]
    have hnorm : t ≤ multiNorm (α + β) := by
      rw [multiNorm_eq_sum]; simp only [Pi.add_apply, Finset.sum_add_distrib]
      have : ∑ r, β r = t := hβ
      omega
    rw [hderiv_zero (α + β) hnorm, zero_div, zero_mul, zero_mul]
  intro y
  constructor
  · rw [polyGradSq_eq_sum]
    refine Finset.sum_eq_zero fun β hβ ↦ ?_
    rw [hshift_zero y β (mem_multiIndicesEq.mp hβ), zero_pow two_ne_zero]
  · rw [polyGradDiffNorm_eq_sqrt, polyGradDiffSq_eq_sum]
    have hsum0 : ∑ β ∈ multiIndicesEq n t,
        (MvPolynomial.eval (fun r ↦ x r + Real.sqrt lam * y r) (mvPolyPDeriv β (p i)) -
          MvPolynomial.eval x (mvPolyPDeriv β (smoothedPoly lam (p i)))) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun β hβ ↦ ?_
      have hβt := mem_multiIndicesEq.mp hβ
      rw [hshift_zero y β hβt, hderiv_zero β (le_of_eq hβt.symm), sub_zero, zero_pow two_ne_zero]
    rw [hsum0, Real.sqrt_zero]

/-- At a good point `x`, iterated gradient ratio bound
`‖∇^j φ_i(x)‖² ≤ (ε⁻²)^(j - t) · ‖∇^t φ_i(x)‖²` for `t ≤ j ≤ d`. -/
theorem good_gradSq_le {n k d : ℕ} {ε lam : ℝ} (hε : 0 < ε)
    {p : Fin k → MvPolynomial (Fin n) ℝ} {x : Fin n → ℝ}
    (hgood : IsGoodPoint d ε lam p x) (i : Fin k) {t j : ℕ} (htj : t ≤ j) (hjd : j ≤ d) :
    polyGradSq j (smoothedPoly lam (p i)) x ≤
      (ε⁻¹ ^ 2) ^ (j - t) * polyGradSq t (smoothedPoly lam (p i)) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le htj
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := hgood i (t + m) (by omega)
    have hsq : polyGradSq (t + m + 1) (smoothedPoly lam (p i)) x ≤
        ε⁻¹ ^ 2 * polyGradSq (t + m) (smoothedPoly lam (p i)) x := by
      rw [← polyGradNorm_sq, ← polyGradNorm_sq, ← mul_pow]
      exact pow_le_pow_left₀ (polyGradNorm_nonneg _ _ _) hstep 2
    have hprev := ih (by omega) (by omega)
    rw [show t + (m + 1) - t = (t + m - t) + 1 by omega, pow_succ']
    calc polyGradSq (t + (m + 1)) (smoothedPoly lam (p i)) x
        ≤ ε⁻¹ ^ 2 * polyGradSq (t + m) (smoothedPoly lam (p i)) x := hsq
      _ ≤ ε⁻¹ ^ 2 * ((ε⁻¹ ^ 2) ^ (t + m - t) * polyGradSq t (smoothedPoly lam (p i)) x) :=
          mul_le_mul_of_nonneg_left hprev (by positivity)
      _ = ε⁻¹ ^ 2 * (ε⁻¹ ^ 2) ^ (t + m - t) * polyGradSq t (smoothedPoly lam (p i)) x := by ring

/-- Concentration moment bound at a good point `x`: when `lam * d * R / ε² ≤ 1/2`,
`∫ (polyGradDiffNorm t (p i) x lam y)^q ∂stdGaussPi n ≤
  (2 * lam * d * q / ε²)^(q/2) * ‖∇^t φ‖^q`. -/
theorem good_diffNorm_moment_le {n k d : ℕ} {ε lam : ℝ} (hε : 0 < ε) (hlam0 : 0 ≤ lam)
    {p : Fin k → MvPolynomial (Fin n) ℝ} (hp : ∀ i, (p i).totalDegree ≤ d)
    {x : Fin n → ℝ} (hgood : IsGoodPoint d ε lam p x)
    (i : Fin k) {t q : ℕ} (ht : t ≤ d) (hq : 1 ≤ q)
    (hsmall : lam * (d : ℝ) * (q : ℝ) / ε ^ 2 ≤ 1 / 2) :
    ∫ y : Fin n → ℝ, (polyGradDiffNorm t (p i) x lam y) ^ q ∂stdGaussPi n ≤
      (2 * lam * (d : ℝ) * (q : ℝ) / ε ^ 2) ^ ((q : ℝ) / 2) *
        polyGradNorm t (smoothedPoly lam (p i)) x ^ q := by
  have hconc := lem_concentrate hlam0 (p i) (hp i) x ht hq
  have hsum_le : ∑ j ∈ Finset.Icc (t + 1) d,
      (lam * (d : ℝ) * (q : ℝ)) ^ (j - t) * polyGradSq j (smoothedPoly lam (p i)) x ≤
      (2 * lam * (d : ℝ) * (q : ℝ) / ε ^ 2) * polyGradSq t (smoothedPoly lam (p i)) x := by
    set u : ℝ := lam * (d : ℝ) * (q : ℝ) / ε ^ 2
    have hu0 : 0 ≤ u := by positivity
    have hstep : ∑ j ∈ Finset.Icc (t + 1) d,
        (lam * (d : ℝ) * (q : ℝ)) ^ (j - t) * polyGradSq j (smoothedPoly lam (p i)) x ≤
        (∑ j ∈ Finset.Icc (t + 1) d, u ^ (j - t)) * polyGradSq t (smoothedPoly lam (p i)) x := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj_mem := Finset.mem_Icc.mp hj
      have hrat := good_gradSq_le hε hgood i (t := t) (j := j) (by omega) hj_mem.2
      calc (lam * (d : ℝ) * (q : ℝ)) ^ (j - t) * polyGradSq j (smoothedPoly lam (p i)) x
          ≤ (lam * (d : ℝ) * (q : ℝ)) ^ (j - t) *
              ((ε⁻¹ ^ 2) ^ (j - t) * polyGradSq t (smoothedPoly lam (p i)) x) :=
            mul_le_mul_of_nonneg_left hrat (by positivity)
        _ = u ^ (j - t) * polyGradSq t (smoothedPoly lam (p i)) x := by
            rw [← mul_assoc, ← mul_pow]; congr 2; dsimp only [u]; rw [inv_pow, div_eq_mul_inv]
    refine hstep.trans (mul_le_mul_of_nonneg_right ?_ (polyGradSq_nonneg _ _ _))
    have hgeom_le : ∑ j ∈ Finset.Icc (t + 1) d, u ^ (j - t) ≤ 2 * u := by
      have hrew : ∑ j ∈ Finset.Icc (t + 1) d, u ^ (j - t) =
          u * ∑ r ∈ Finset.range (d - t), u ^ r := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun j _ ↦ j - (t + 1)) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
        · intro j₁ hj₁ j₂ hj₂ heq
          rw [Finset.mem_Icc] at hj₁ hj₂; omega
        · intro r hr; rw [Finset.mem_range] at hr
          refine ⟨t + 1 + r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; rw [Finset.mem_Icc] at hj
          rw [show j - t = (j - (t + 1)) + 1 by omega, pow_succ']
      rw [hrew]
      have hsum_r : ∑ r ∈ Finset.range (d - t), u ^ r ≤ 2 := by
        calc ∑ r ∈ Finset.range (d - t), u ^ r
            ≤ ∑ r ∈ Finset.range (d - t), (1 / 2 : ℝ) ^ r :=
              Finset.sum_le_sum fun r _ ↦ pow_le_pow_left₀ hu0 hsmall r
          _ ≤ 2 := by
              have hg := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) (d - t)
              rw [hg]
              have hdiv : ((1 / 2 : ℝ) ^ (d - t) - 1) / (1 / 2 - 1) =
                  2 - 2 * (1 / 2 : ℝ) ^ (d - t) := by ring
              rw [hdiv]
              have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (d - t) := by positivity
              linarith
      nlinarith
    calc ∑ j ∈ Finset.Icc (t + 1) d, u ^ (j - t) ≤ 2 * u := hgeom_le
      _ = 2 * lam * (d : ℝ) * (q : ℝ) / ε ^ 2 := by dsimp only [u]; ring
  have hpow := Real.rpow_le_rpow
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ pow_nonneg (polyGradDiffNorm_nonneg _ _ _ _ _) q) _)
    (hconc.trans (Real.sqrt_le_sqrt hsum_le)) (by positivity : (0 : ℝ) ≤ q)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [← Real.rpow_mul (integral_nonneg fun _ ↦ pow_nonneg (polyGradDiffNorm_nonneg _ _ _ _ _) q),
    one_div_mul_cancel hqpos.ne', Real.rpow_one] at hpow
  refine hpow.trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
    show (1 / 2 : ℝ) * (q : ℝ) = (q : ℝ) / 2 by ring,
    ← polyGradNorm_eq_sqrt, Real.rpow_natCast]

/-- Pointwise weighted AM-GM for integer powers summing to `q > 0`:
`∏ s ∈ S, f s ^ (e s) ≤ ∑ s ∈ S, ((e s : ℝ) / q) * (f s)^q`. -/
theorem prod_pow_le_weighted_sum_pow {α : Type*} (S : Finset α)
    (f : α → ℝ) (hf : ∀ s ∈ S, 0 ≤ f s) (e : α → ℕ) {q : ℕ} (hq : 0 < q)
    (hsum : ∑ s ∈ S, e s = q) :
    ∏ s ∈ S, (f s) ^ (e s) ≤ ∑ s ∈ S, ((e s : ℝ) / (q : ℝ)) * (f s) ^ q := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hw_nn : ∀ s ∈ S, 0 ≤ (e s : ℝ) / (q : ℝ) := fun s _ ↦ by positivity
  have hw_sum : ∑ s ∈ S, (e s : ℝ) / (q : ℝ) = 1 := by
    rw [← Finset.sum_div, ← Nat.cast_sum, hsum, div_self hqpos.ne']
  have hz_nn : ∀ s ∈ S, 0 ≤ (f s) ^ q := fun s hs ↦ pow_nonneg (hf s hs) q
  have hamgm := Real.geom_mean_le_arith_mean_weighted S (fun s ↦ (e s : ℝ) / (q : ℝ))
    (fun s ↦ (f s) ^ q) hw_nn hw_sum hz_nn
  refine (le_of_eq ?_).trans hamgm
  refine Finset.prod_congr rfl fun s hs ↦ ?_
  rw [← Real.rpow_natCast (f s) q, ← Real.rpow_mul (hf s hs),
    mul_div_cancel₀ _ hqpos.ne', Real.rpow_natCast]

/-- Product-of-derivative-factor bound from `fact_deri_repaired`:
for `|γ| = q` supported on `A.disjSum A`,
`∏ j ∈ A, |mixedDerivLogRatio c (γ_L j) (γ_R j) u_j v_j| / ((γ_L j)! (γ_R j)!) ≤
  (160 q^4)^q / ...`. -/
theorem prod_mixedDerivLogRatio_le {ι : Type*} [DecidableEq ι] [Fintype ι]
    (A : Finset ι) (c : ℝ) (u v : ι → ℝ)
    (hu : ∀ j ∈ A, 0 < u j) (hv : ∀ j ∈ A, 0 < v j)
    {q : ℕ} {γ : ι ⊕ ι → ℕ} (hγ : γ ∈ suppMultiEq (A.disjSum A) q) :
    ∏ j ∈ A,
      (|mixedDerivLogRatio c (γ (Sum.inl j)) (γ (Sum.inr j)) (u j) (v j)| /
        (((γ (Sum.inl j))! : ℝ) * ((γ (Sum.inr j))! : ℝ))) ≤
      (160 * (q : ℝ) ^ 4) ^ q /
        ∏ j ∈ A, (u j ^ (γ (Sum.inl j)) * v j ^ (γ (Sum.inr j))) := by
  have hsum_q : ∑ j ∈ A, (γ (Sum.inl j) + γ (Sum.inr j)) = q := by
    have h1 := (mem_suppMultiEq.mp hγ).2
    rwa [Finset.sum_disjSum, ← Finset.sum_add_distrib] at h1
  have hterm : ∀ j ∈ A,
      |mixedDerivLogRatio c (γ (Sum.inl j)) (γ (Sum.inr j)) (u j) (v j)| /
        (((γ (Sum.inl j))! : ℝ) * ((γ (Sum.inr j))! : ℝ)) ≤
      (160 * (q : ℝ) ^ 4) ^ (γ (Sum.inl j) + γ (Sum.inr j)) /
        (u j ^ (γ (Sum.inl j)) * v j ^ (γ (Sum.inr j))) := by
    intro j hj
    set nj := γ (Sum.inl j) + γ (Sum.inr j)
    have hnj_le : nj ≤ q := by
      rw [← hsum_q]
      exact Finset.single_le_sum (f := fun j ↦ γ (Sum.inl j) + γ (Sum.inr j))
        (fun _ _ ↦ Nat.zero_le _) hj
    have hfac1 : (1 : ℝ) ≤ ((γ (Sum.inl j))! : ℝ) * ((γ (Sum.inr j))! : ℝ) := by
      have : 1 ≤ (γ (Sum.inl j))! * (γ (Sum.inr j))! :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      exact_mod_cast this
    have hfd := fact_deri_repaired c (γ (Sum.inl j)) (γ (Sum.inr j)) (hu j hj) (hv j hj)
    rw [abs_of_pos (hu j hj), abs_of_pos (hv j hj)] at hfd
    have hdiv1 : |mixedDerivLogRatio c (γ (Sum.inl j)) (γ (Sum.inr j)) (u j) (v j)| /
        (((γ (Sum.inl j))! : ℝ) * ((γ (Sum.inr j))! : ℝ)) ≤
        |mixedDerivLogRatio c (γ (Sum.inl j)) (γ (Sum.inr j)) (u j) (v j)| :=
      div_le_self (abs_nonneg _) hfac1
    refine hdiv1.trans (hfd.trans ?_)
    refine div_le_div_of_nonneg_right ?_ (mul_nonneg (pow_nonneg (hu j hj).le _)
      (pow_nonneg (hv j hj).le _))
    rw [mul_pow, ← pow_mul, ← pow_mul]
    have hqpow : (nj : ℝ) ^ (nj * 4) ≤ (q : ℝ) ^ (4 * nj) := by
      rw [mul_comm nj 4]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hnj_le) _
    exact mul_le_mul_of_nonneg_left hqpow (by positivity)
  calc ∏ j ∈ A, (|mixedDerivLogRatio c (γ (Sum.inl j)) (γ (Sum.inr j)) (u j) (v j)| /
          (((γ (Sum.inl j))! : ℝ) * ((γ (Sum.inr j))! : ℝ)))
      ≤ ∏ j ∈ A, ((160 * (q : ℝ) ^ 4) ^ (γ (Sum.inl j) + γ (Sum.inr j)) /
          (u j ^ (γ (Sum.inl j)) * v j ^ (γ (Sum.inr j)))) :=
        Finset.prod_le_prod₀ (fun j _ ↦ by positivity) hterm
    _ = (∏ j ∈ A, (160 * (q : ℝ) ^ 4) ^ (γ (Sum.inl j) + γ (Sum.inr j))) /
          ∏ j ∈ A, (u j ^ (γ (Sum.inl j)) * v j ^ (γ (Sum.inr j))) := by
        rw [Finset.prod_div_distrib]
    _ = (160 * (q : ℝ) ^ 4) ^ q /
          ∏ j ∈ A, (u j ^ (γ (Sum.inl j)) * v j ^ (γ (Sum.inr j))) := by
        rw [Finset.prod_pow_eq_pow_sum, hsum_q]

/-- Cauchy–Schwarz inequality for `∫ |f| * 1_E ≤ √(∫ f²) * √(μ.real E)`. -/
theorem integral_abs_mul_indicator_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} {E : Set α}
    (hf2 : Integrable (fun y ↦ f y ^ 2) μ) (hf_meas : AEStronglyMeasurable f μ)
    (hE : MeasurableSet E) :
    ∫ y, |f y| * E.indicator (fun _ ↦ (1 : ℝ)) y ∂μ ≤
      Real.sqrt (∫ y, f y ^ 2 ∂μ) * Real.sqrt (μ.real E) := by
  have hint_prod : Integrable (fun y ↦ |f y| * E.indicator (fun _ ↦ (1 : ℝ)) y) μ := by
    refine (hf2.add (integrable_const (1 : ℝ))).mono'
      (hf_meas.norm.mul ((aestronglyMeasurable_const).indicator hE))
      (Eventually.of_forall fun y ↦ ?_)
    have hind : E.indicator (fun _ ↦ (1 : ℝ)) y ≤ 1 := by
      by_cases hy : y ∈ E <;> simp [hy]
    have hind0 : 0 ≤ E.indicator (fun _ ↦ (1 : ℝ)) y :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hind0)]
    dsimp only [Pi.add_apply]
    nlinarith [abs_nonneg (f y), sq_abs (f y)]
  have hint_ind : Integrable (E.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hE
  -- Use `0 ≤ ∫ (t |f| - 1_E)^2` for `t > 0`, or directly `2 a b ≤ a² + b²` scaled!
  set A := Real.sqrt (∫ y, f y ^ 2 ∂μ)
  set B := Real.sqrt (μ.real E)
  by_cases hA0 : A = 0
  · have hf2_0 : ∫ y, f y ^ 2 ∂μ = 0 := by
      have h1 : A ^ 2 = ∫ y, f y ^ 2 ∂μ :=
        Real.sq_sqrt (integral_nonneg (μ := μ) fun y ↦ sq_nonneg (f y))
      rw [hA0, zero_pow two_ne_zero] at h1; exact h1.symm
    have hae0 : (fun y ↦ f y ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun y ↦ sq_nonneg (f y)) hf2).mp hf2_0
    have hae_prod : (fun y ↦ |f y| * E.indicator (fun _ ↦ (1 : ℝ)) y) =ᵐ[μ] fun _ ↦ 0 := by
      filter_upwards [hae0] with y hy
      have hfy : f y = 0 := sq_eq_zero_iff.mp hy
      simp [hfy]
    rw [integral_congr_ae hae_prod, integral_zero, hA0, zero_mul]
  · by_cases hB0 : B = 0
    · have hE0 : μ.real E = 0 := by
        have h1 : B ^ 2 = μ.real E := Real.sq_sqrt measureReal_nonneg
        rw [hB0, zero_pow two_ne_zero] at h1; exact h1.symm
      have hμE0 : μ E = 0 := by
        rw [measureReal_def] at hE0
        exact (ENNReal.toReal_eq_zero_iff _).mp hE0 |>.resolve_right (measure_ne_top μ E)
      have hae0 : E.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[μ] 0 := by
        filter_upwards [compl_mem_ae_iff.mpr hμE0] with y hy
        exact Set.indicator_of_notMem hy _
      have hae_prod : (fun y ↦ |f y| * E.indicator (fun _ ↦ (1 : ℝ)) y) =ᵐ[μ] fun _ ↦ 0 := by
        filter_upwards [hae0] with y hy
        simp [hy]
      rw [integral_congr_ae hae_prod, integral_zero, hB0, mul_zero]
    · have hApos : 0 < A := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hA0)
      have hBpos : 0 < B := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hB0)
      have hpt : ∀ y, |f y| * E.indicator (fun _ ↦ (1 : ℝ)) y ≤
          (B / (2 * A)) * f y ^ 2 + (A / (2 * B)) * E.indicator (fun _ ↦ (1 : ℝ)) y := fun y ↦ by
        have hind_sq : (E.indicator (fun _ ↦ (1 : ℝ)) y) ^ 2 = E.indicator (fun _ ↦ (1 : ℝ)) y := by
          by_cases hy : y ∈ E <;> simp [hy]
        have hsq : 0 ≤ (Real.sqrt (B / (2 * A)) * |f y| -
            Real.sqrt (A / (2 * B)) * E.indicator (fun _ ↦ (1 : ℝ)) y) ^ 2 := sq_nonneg _
        have hcross : Real.sqrt (B / (2 * A)) * Real.sqrt (A / (2 * B)) = 1 / 2 := by
          rw [← Real.sqrt_mul (by positivity)]
          have : B / (2 * A) * (A / (2 * B)) = (1 / 2 : ℝ) ^ 2 := by
            field_simp [hApos.ne', hBpos.ne']
          rw [this, Real.sqrt_sq (by norm_num)]
        have hsq1 : Real.sqrt (B / (2 * A)) ^ 2 = B / (2 * A) := Real.sq_sqrt (by positivity)
        have hsq2 : Real.sqrt (A / (2 * B)) ^ 2 = A / (2 * B) := Real.sq_sqrt (by positivity)
        have hexp : (Real.sqrt (B / (2 * A)) * |f y| -
              Real.sqrt (A / (2 * B)) * E.indicator (fun _ ↦ (1 : ℝ)) y) ^ 2 =
            (B / (2 * A)) * f y ^ 2 - |f y| * E.indicator (fun _ ↦ (1 : ℝ)) y +
              (A / (2 * B)) * E.indicator (fun _ ↦ (1 : ℝ)) y := by
          have h1 : (Real.sqrt (B / (2 * A)) * |f y| -
              Real.sqrt (A / (2 * B)) * E.indicator (fun _ ↦ (1 : ℝ)) y) ^ 2 =
              Real.sqrt (B / (2 * A)) ^ 2 * |f y| ^ 2 -
              2 * (Real.sqrt (B / (2 * A)) * Real.sqrt (A / (2 * B))) *
                (|f y| * E.indicator (fun _ ↦ (1 : ℝ)) y) +
              Real.sqrt (A / (2 * B)) ^ 2 * (E.indicator (fun _ ↦ (1 : ℝ)) y) ^ 2 := by ring
          rw [h1, hsq1, hsq2, hcross, sq_abs, hind_sq]; ring
        linarith
      have hint_rhs : Integrable (fun y ↦
          (B / (2 * A)) * f y ^ 2 + (A / (2 * B)) * E.indicator (fun _ ↦ (1 : ℝ)) y) μ :=
        (hf2.const_mul _).add (hint_ind.const_mul _)
      calc ∫ y, |f y| * E.indicator (fun _ ↦ (1 : ℝ)) y ∂μ
          ≤ ∫ y, ((B / (2 * A)) * f y ^ 2 +
              (A / (2 * B)) * E.indicator (fun _ ↦ (1 : ℝ)) y) ∂μ :=
            integral_mono hint_prod hint_rhs hpt
        _ = (B / (2 * A)) * (∫ y, f y ^ 2 ∂μ) +
              (A / (2 * B)) * (∫ y, E.indicator (fun _ ↦ (1 : ℝ)) y ∂μ) := by
            rw [integral_add (hf2.const_mul _) (hint_ind.const_mul _),
              integral_const_mul, integral_const_mul]
        _ = (B / (2 * A)) * A ^ 2 + (A / (2 * B)) * B ^ 2 := by
            rw [Real.sq_sqrt (integral_nonneg fun y ↦ sq_nonneg (f y)),
              integral_indicator_const _ hE, smul_eq_mul, mul_one,
              Real.sq_sqrt measureReal_nonneg]
        _ = A * B := by field_simp [hApos.ne', hBpos.ne']; ring

end Papers.arxiv_2504_10904
