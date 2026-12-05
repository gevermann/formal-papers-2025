module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lasse Leskelä, Matvei Zhukov, "Sharp
   constants relating the sub-Gaussian norm and the sub-Gaussian parameter", arXiv:2507.05928,
   https://arxiv.org/abs/2507.05928, DOI: https://doi.org/10.1214/26-ecp761. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_05928.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Non-Attainment of the MGF Maximum on Three-Point Laws

Formalizes Lemma 2.8 of Leskelä and Zhukov: for every $s \ne 0$, the
moment-generating functional $\mu \mapsto M_\mu(s)$ on $\mathcal{H}$ does not attain a maximum on
the three-point stratum $\mathcal{H}_3$, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_05928.threePointDomain`,
  `Papers.arxiv_2507_05928.threePointDomain_def`,
  `Papers.arxiv_2507_05928.mem_threePointDomain_iff`,
  `Papers.arxiv_2507_05928.threePointFeasible`,
  `Papers.arxiv_2507_05928.threePointFeasible_def`,
  `Papers.arxiv_2507_05928.mem_threePointFeasible_iff`: Euclidean domains $G_3$ and $H_3$
  parametrizing three-point supports with positive weights and moment constraints.
* `Papers.arxiv_2507_05928.threePointMeasure`,
  `Papers.arxiv_2507_05928.threePointMeasure_def`,
  `Papers.arxiv_2507_05928.isProbabilityMeasure_threePointMeasure`,
  `Papers.arxiv_2507_05928.threePointProbMeasure`,
  `Papers.arxiv_2507_05928.integral_threePointMeasure`,
  `Papers.arxiv_2507_05928.measureMGF_threePointProbMeasure`,
  `Papers.arxiv_2507_05928.threePointProbMeasure_mem_finiteSupportMomentSet`,
  `Papers.arxiv_2507_05928.exists_mem_threePointFeasible_of_mem_finiteSupportMomentSet_three`:
  Bijective correspondence between $H_3$ and $\mathcal{H}_3 = \mathrm{finiteSupportMomentSet}\ 3$.
* `Papers.arxiv_2507_05928.exists_lagrange_multipliers_of_isMaxOn_threePointFeasible`:
  First-order Lagrange multiplier stationarity $u(x_i) = 0$ and $u'(x_i) = 0$ at a maximizer
  $(p, x) \in H_3$ of $(q, y) \mapsto \sum_i q_i \exp(s y_i)$ via smooth implicit perturbation
  $p(t) = \mathrm{gradMomentMatrix}(x(t))^{-1} (1, 0, c)^\top$.
* `Papers.arxiv_2507_05928.not_exists_isMaxOn_threePointFeasible`,
  `Papers.arxiv_2507_05928.not_exists_isMaxOn_measureMGF_finiteSupportMomentSet_three`,
  `Papers.arxiv_2507_05928.not_exists_forall_le_measureMGF_finiteSupportMomentSet_three`,
  `Papers.arxiv_2507_05928.not_exists_isMaxOn_measureMGF_momentSet_of_mem_three`:
  Rolle's-theorem and strict-convexity contradiction establishing that $\mu \mapsto M_\mu(s)$
  attains no maximum on $\mathcal{H}_3$ for $s \ne 0$.

## Source correspondence

`Paper.tex` (`arXiv:2507.05928v1`):
* `\label{the:NoMaximumOnH3}` (Lemma 2.8, `\eqref{eq:Dirac3}`, `\eqref{eq:LagrangeMultiplier}`):
  `threePointDomain`, `threePointFeasible`, `threePointMeasure`, `threePointProbMeasure`,
  `threePointProbMeasure_mem_finiteSupportMomentSet`,
  `exists_mem_threePointFeasible_of_mem_finiteSupportMomentSet_three`,
  `exists_lagrange_multipliers_of_isMaxOn_threePointFeasible`,
  `not_exists_isMaxOn_threePointFeasible`,
  `not_exists_isMaxOn_measureMGF_finiteSupportMomentSet_three`,
  `not_exists_forall_le_measureMGF_finiteSupportMomentSet_three`,
  `not_exists_isMaxOn_measureMGF_momentSet_of_mem_three`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology Matrix

namespace Papers.arxiv_2507_05928

/-! ### Euclidean parametrization of three-point laws $\mathcal{H}_3$ -/

section EuclideanParametrization

/-- Open Euclidean domain $G_3 = \{(p, x) \in (0, \infty)^3 \times \mathbb{R}^3 : x_0, x_1, x_2
pairwise distinct\}$ parametrizing three-point supports with strictly positive weights. -/
def threePointDomain : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  {px | (∀ i, 0 < px.1 i) ∧ Function.Injective px.2}

/-- Definitional expansion of `threePointDomain`. -/
lemma threePointDomain_def :
    threePointDomain =
      {px : (Fin 3 → ℝ) × (Fin 3 → ℝ) | (∀ i, 0 < px.1 i) ∧ Function.Injective px.2} :=
  rfl

/-- Membership characterization for `threePointDomain`. -/
@[simp, grind =]
theorem mem_threePointDomain_iff {px : (Fin 3 → ℝ) × (Fin 3 → ℝ)} :
    px ∈ threePointDomain ↔ (∀ i, 0 < px.1 i) ∧ Function.Injective px.2 :=
  Iff.rfl

/-- Feasible Euclidean domain $H_3 \subset G_3$ parametrizing centered three-point probability
measures satisfying $\sum_{i=0}^2 p_i \exp(x_i^2) \le 2$. -/
def threePointFeasible : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  {px ∈ threePointDomain |
    ∑ i, px.1 i = 1 ∧ ∑ i, px.1 i * px.2 i = 0 ∧ ∑ i, px.1 i * Real.exp (px.2 i ^ 2) ≤ 2}

/-- Definitional expansion of `threePointFeasible`. -/
lemma threePointFeasible_def :
    threePointFeasible =
      {px ∈ threePointDomain |
        ∑ i, px.1 i = 1 ∧ ∑ i, px.1 i * px.2 i = 0 ∧
          ∑ i, px.1 i * Real.exp (px.2 i ^ 2) ≤ 2} :=
  rfl

/-- Membership characterization for `threePointFeasible`. -/
@[simp, grind =]
theorem mem_threePointFeasible_iff {px : (Fin 3 → ℝ) × (Fin 3 → ℝ)} :
    px ∈ threePointFeasible ↔
      px ∈ threePointDomain ∧
        ∑ i, px.1 i = 1 ∧ ∑ i, px.1 i * px.2 i = 0 ∧
        ∑ i, px.1 i * Real.exp (px.2 i ^ 2) ≤ 2 :=
  Iff.rfl

/-- The finite atomic measure $\sum_{i=0}^2 p_i \delta_{x_i}$ on $\mathbb{R}$. -/
def threePointMeasure (p x : Fin 3 → ℝ) : Measure ℝ :=
  ∑ i : Fin 3, ENNReal.ofReal (p i) • Measure.dirac (x i)

/-- Definitional expansion of `threePointMeasure`. -/
lemma threePointMeasure_def (p x : Fin 3 → ℝ) :
    threePointMeasure p x = ∑ i : Fin 3, ENNReal.ofReal (p i) • Measure.dirac (x i) :=
  rfl

/-- Whenever `p` is entrywise nonnegative and sums to `1`, `threePointMeasure p x` is a
probability measure on `ℝ`. -/
theorem isProbabilityMeasure_threePointMeasure {p x : Fin 3 → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) : IsProbabilityMeasure (threePointMeasure p x) := by
  refine ⟨?_⟩
  simp only [threePointMeasure, Fin.sum_univ_three, add_apply, smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (hp 0) (hp 1),
    ← ENNReal.ofReal_add (add_nonneg (hp 0) (hp 1)) (hp 2)]
  rw [Fin.sum_univ_three] at hsum
  rw [hsum, ENNReal.ofReal_one]

/-- The probability measure on `ℝ` associated to nonnegative weights `p` summing to `1` and
support points `x`. -/
def threePointProbMeasure (p x : Fin 3 → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    ProbabilityMeasure ℝ :=
  ⟨threePointMeasure p x, isProbabilityMeasure_threePointMeasure hp hsum⟩

/-- Underlying measure coercion of `threePointProbMeasure`. -/
@[simp]
theorem coe_threePointProbMeasure (p x : Fin 3 → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    (threePointProbMeasure p x hp hsum : Measure ℝ) = threePointMeasure p x :=
  rfl

/-- Integration against `threePointMeasure p x` for nonnegative weights `p`. -/
theorem integral_threePointMeasure {p x : Fin 3 → ℝ} (hp : ∀ i, 0 ≤ p i) (g : ℝ → ℝ) :
    ∫ y : ℝ, g y ∂(threePointMeasure p x) = ∑ i : Fin 3, p i * g (x i) := by
  have hi : ∀ i : Fin 3, Integrable g (ENNReal.ofReal (p i) • Measure.dirac (x i)) :=
    fun i ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  simp only [threePointMeasure, Fin.sum_univ_three]
  rw [integral_add_measure ((hi 0).add_measure (hi 1)) (hi 2),
    integral_add_measure (hi 0) (hi 1)]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp _), smul_eq_mul]

/-- The moment-generating function of `threePointProbMeasure p x` is
`∑ i, p i * Real.exp (s * x i)`. -/
theorem measureMGF_threePointProbMeasure (p x : Fin 3 → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (s : ℝ) :
    measureMGF (threePointProbMeasure p x hp hsum) s = ∑ i : Fin 3, p i * Real.exp (s * x i) := by
  rw [measureMGF_def, mgf, coe_threePointProbMeasure]
  exact integral_threePointMeasure hp (fun y ↦ Real.exp (s * y))

/-- Every `(p, x) ∈ threePointFeasible` induces a probability measure in
`finiteSupportMomentSet 3`. -/
theorem threePointProbMeasure_mem_finiteSupportMomentSet {px : (Fin 3 → ℝ) × (Fin 3 → ℝ)}
    (hpx : px ∈ threePointFeasible) :
    threePointProbMeasure px.1 px.2 (fun i ↦ (hpx.1.1 i).le) hpx.2.1 ∈
      finiteSupportMomentSet 3 := by
  obtain ⟨⟨hp_pos, hx_inj⟩, hsum_one, hmean, hexp⟩ := hpx
  have hp_nonneg : ∀ i, 0 ≤ px.1 i := fun i ↦ (hp_pos i).le
  have hint : Integrable (fun y : ℝ ↦ Real.exp (y ^ 2)) (threePointMeasure px.1 px.2) := by
    have hi : ∀ i : Fin 3,
        Integrable (fun y : ℝ ↦ Real.exp (y ^ 2))
          (ENNReal.ofReal (px.1 i) • Measure.dirac (px.2 i)) :=
      fun i ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    simp only [threePointMeasure, Fin.sum_univ_three]
    exact ((hi 0).add_measure (hi 1)).add_measure (hi 2)
  refine ⟨mem_momentSet_iff_integral_exp_sq_le_two.mpr ⟨hint, ?_, ?_⟩,
    px.1, px.2, hx_inj, hp_pos, rfl⟩
  · rw [coe_threePointProbMeasure, integral_threePointMeasure hp_nonneg]
    exact hexp
  · rw [coe_threePointProbMeasure, integral_threePointMeasure hp_nonneg (fun y ↦ y)]
    exact hmean

/-- Every probability measure `μ ∈ finiteSupportMomentSet 3` is represented by some
`(p, x) ∈ threePointFeasible`. -/
theorem exists_mem_threePointFeasible_of_mem_finiteSupportMomentSet_three
    {μ : ProbabilityMeasure ℝ} (hμ : μ ∈ finiteSupportMomentSet 3) :
    ∃ (px : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (hpx : px ∈ threePointFeasible),
      μ = threePointProbMeasure px.1 px.2 (fun i ↦ (hpx.1.1 i).le) hpx.2.1 := by
  obtain ⟨hμ_mem, p, x, hx_inj, hp_pos, hsum⟩ := mem_finiteSupportMomentSet_iff.mp hμ
  have hp_nonneg : ∀ i, 0 ≤ p i := fun i ↦ (hp_pos i).le
  have hmeas_eq : (μ : Measure ℝ) = threePointMeasure p x := hsum
  have hsum_one : ∑ i, p i = 1 := by
    have huniv : (1 : ℝ≥0∞) =
        ENNReal.ofReal (p 0) + ENNReal.ofReal (p 1) + ENNReal.ofReal (p 2) := by
      have h1 : (μ : Measure ℝ) univ = 1 := measure_univ
      rw [hmeas_eq, threePointMeasure_def, Fin.sum_univ_three] at h1
      simpa only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one] using h1.symm
    rw [← ENNReal.ofReal_add (hp_nonneg 0) (hp_nonneg 1),
      ← ENNReal.ofReal_add (add_nonneg (hp_nonneg 0) (hp_nonneg 1)) (hp_nonneg 2),
      ← ENNReal.ofReal_one] at huniv
    have hsum_nonneg : 0 ≤ p 0 + p 1 + p 2 :=
      add_nonneg (add_nonneg (hp_nonneg 0) (hp_nonneg 1)) (hp_nonneg 2)
    rw [Fin.sum_univ_three]
    exact (ENNReal.ofReal_eq_ofReal_iff hsum_nonneg zero_le_one).mp huniv.symm
  have hmean : ∑ i, p i * x i = 0 := by
    have hm := hμ_mem.2
    rw [hmeas_eq, integral_threePointMeasure hp_nonneg (fun y ↦ y)] at hm
    exact hm
  have hexp : ∑ i, p i * Real.exp (x i ^ 2) ≤ 2 := by
    have he := (mem_momentSet_iff_integral_exp_sq_le_two.mp hμ_mem).2.1
    rw [hmeas_eq, integral_threePointMeasure hp_nonneg] at he
    exact he
  have hpx : (p, x) ∈ threePointFeasible := ⟨⟨hp_pos, hx_inj⟩, hsum_one, hmean, hexp⟩
  refine ⟨(p, x), hpx, ProbabilityMeasure.toMeasure_injective ?_⟩
  exact hmeas_eq

end EuclideanParametrization

/-! ### First-order Lagrange stationarity at a maximizer on $H_3$ -/

section LagrangeStationarity

private lemma differentiableAt_matrix_det {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ r k, DifferentiableAt ℝ (fun t ↦ A t r k) 0) :
    DifferentiableAt ℝ (fun t ↦ (A t).det) 0 := by
  simp_rw [Matrix.det_apply]
  refine DifferentiableAt.fun_sum fun σ _ ↦ ?_
  have hprod : DifferentiableAt ℝ (fun t ↦ ∏ i : Fin 3, A t (σ i) i) 0 := by
    simp only [Fin.prod_univ_three]
    exact ((hA (σ 0) 0).fun_mul (hA (σ 1) 1)).fun_mul (hA (σ 2) 2)
  simpa [Units.smul_def, zsmul_eq_mul] using hprod.const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)

private lemma differentiableAt_matrix_adjugate {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ r k, DifferentiableAt ℝ (fun t ↦ A t r k) 0) (i j : Fin 3) :
    DifferentiableAt ℝ (fun t ↦ (A t).adjugate i j) 0 := by
  simp_rw [Matrix.adjugate_apply]
  refine differentiableAt_matrix_det fun r k ↦ ?_
  by_cases hr : r = j
  · subst hr
    simp only [Matrix.updateRow_self]
    exact differentiableAt_const _
  · simp only [Matrix.updateRow_ne hr]
    exact hA r k

private lemma differentiableAt_matrix_inv {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ r k, DifferentiableAt ℝ (fun t ↦ A t r k) 0) (hdet : (A 0).det ≠ 0) (i j : Fin 3) :
    DifferentiableAt ℝ (fun t ↦ (A t)⁻¹ i j) 0 := by
  have hdet_diff := differentiableAt_matrix_det hA
  have hadj_diff := differentiableAt_matrix_adjugate hA i j
  have hinv_eq : (fun t ↦ (A t)⁻¹ i j) = fun t ↦ (A t).det⁻¹ * (A t).adjugate i j := by
    ext t
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hinv_eq]
  exact (hdet_diff.inv hdet).fun_mul hadj_diff

private lemma hasDerivAt_gradMomentMatrix_entry (x : Fin 3 → ℝ) (j r k : Fin 3) :
    HasDerivAt (fun t : ℝ ↦ gradMomentMatrix (x + t • (Pi.single j (1 : ℝ) : Fin 3 → ℝ)) r k)
      (match r with
        | 0 => 0
        | 1 => (Pi.single j (1 : ℝ) : Fin 3 → ℝ) k
        | 2 => 2 * x k * Real.exp (x k ^ 2) * (Pi.single j (1 : ℝ) : Fin 3 → ℝ) k) 0 := by
  fin_cases r
  · exact hasDerivAt_const 0 (1 : ℝ)
  · simpa using (hasDerivAt_const (0 : ℝ) (x k)).fun_add
      ((hasDerivAt_id' (0 : ℝ)).mul_const ((Pi.single j (1 : ℝ) : Fin 3 → ℝ) k))
  · have hlin : HasDerivAt (fun t : ℝ ↦ x k + t * (Pi.single j (1 : ℝ) : Fin 3 → ℝ) k)
        ((Pi.single j (1 : ℝ) : Fin 3 → ℝ) k) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (x k)).fun_add
        ((hasDerivAt_id' (0 : ℝ)).mul_const ((Pi.single j (1 : ℝ) : Fin 3 → ℝ) k))
    have hexp := (hlin.pow 2).exp
    refine hexp.congr_deriv ?_
    simp only [Pi.pow_apply, zero_mul, add_zero, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring

/-- If `(p, x) ∈ threePointFeasible` maximizes `(q, y) ↦ ∑ i, q i * Real.exp (s * y i)` on
`threePointFeasible`, then there exist Lagrange multipliers `lam : Fin 3 → ℝ` such that
`u(t) = Real.exp (s * t) + lam 0 + lam 1 * t + lam 2 * Real.exp (t ^ 2)` satisfies
`u (x i) = 0` and `u' (x i) = 0` for all `i : Fin 3`. -/
theorem exists_lagrange_multipliers_of_isMaxOn_threePointFeasible {s : ℝ}
    {px : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (hpx : px ∈ threePointFeasible)
    (hmax : IsMaxOn (fun qy : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
      ∑ i : Fin 3, qy.1 i * Real.exp (s * qy.2 i)) threePointFeasible px) :
    ∃ lam : Fin 3 → ℝ, ∀ i : Fin 3,
      Real.exp (s * px.2 i) + lam 0 + lam 1 * px.2 i + lam 2 * Real.exp (px.2 i ^ 2) = 0 ∧
      s * Real.exp (s * px.2 i) + lam 1 + 2 * lam 2 * px.2 i * Real.exp (px.2 i ^ 2) = 0 := by
  obtain ⟨⟨hp_pos, hx_inj⟩, hsum_one, hmean, hexp⟩ := hpx
  set p : Fin 3 → ℝ := px.1
  set x : Fin 3 → ℝ := px.2
  set c : ℝ := ∑ i : Fin 3, p i * Real.exp (x i ^ 2)
  set v : Fin 3 → ℝ := ![1, 0, c]
  have hu_mat : IsUnit (gradMomentMatrix x) := isUnit_gradMomentMatrix_iff.mpr hx_inj
  have hdet0 : (gradMomentMatrix x).det ≠ 0 := det_gradMomentMatrix_ne_zero_iff.mpr hx_inj
  have hAx_p : gradMomentMatrix x *ᵥ p = v := by
    ext r
    fin_cases r
    · simp [Matrix.mulVec, dotProduct, v, hsum_one]
    · simp [Matrix.mulVec, dotProduct, v, mul_comm, hmean]
    · simp [Matrix.mulVec, dotProduct, v, c, mul_comm]
  let lam : Fin 3 → ℝ := -((fun i : Fin 3 ↦ Real.exp (s * x i)) ᵥ* (gradMomentMatrix x)⁻¹)
  have hdet0_unit : IsUnit (gradMomentMatrix x).det := isUnit_iff_ne_zero.mpr hdet0
  have hlam_mul : lam ᵥ* gradMomentMatrix x = -(fun i : Fin 3 ↦ Real.exp (s * x i)) := by
    dsimp only [lam]
    rw [Matrix.neg_vecMul, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hdet0_unit,
      Matrix.vecMul_one]
  refine ⟨lam, fun j ↦ ⟨?_, ?_⟩⟩
  · have hj := congr_fun hlam_mul j
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, gradMomentMatrix_apply_zero,
      mul_one, gradMomentMatrix_apply_one, gradMomentMatrix_apply_two, Pi.neg_apply] at hj
    linarith
  · let x_t : ℝ → Fin 3 → ℝ := fun t ↦ x + t • (Pi.single j (1 : ℝ) : Fin 3 → ℝ)
    let A : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ gradMomentMatrix (x_t t)
    let p_t : ℝ → Fin 3 → ℝ := fun t ↦ (A t)⁻¹ *ᵥ v
    let dA : Fin 3 → Fin 3 → ℝ := fun r k ↦ match r with
      | 0 => 0
      | 1 => (Pi.single j (1 : ℝ) : Fin 3 → ℝ) k
      | 2 => 2 * x k * Real.exp (x k ^ 2) * (Pi.single j (1 : ℝ) : Fin 3 → ℝ) k
    have hA0 : A 0 = gradMomentMatrix x := by simp [A, x_t]
    have hx0 : x_t 0 = x := by simp [x_t]
    have hA_deriv : ∀ r k, HasDerivAt (fun t ↦ A t r k) (dA r k) 0 :=
      fun r k ↦ hasDerivAt_gradMomentMatrix_entry x j r k
    have hA_diff : ∀ r k, DifferentiableAt ℝ (fun t ↦ A t r k) 0 :=
      fun r k ↦ (hA_deriv r k).differentiableAt
    have hp_diff : ∀ i, DifferentiableAt ℝ (fun t ↦ p_t t i) 0 := fun i ↦ by
      simp only [p_t, Matrix.mulVec, dotProduct]
      exact DifferentiableAt.fun_sum fun k _ ↦
        (differentiableAt_matrix_inv hA_diff (hA0 ▸ hdet0) i k).mul_const (v k)
    have hp0 : p_t 0 = p := by
      dsimp only [p_t]
      rw [hA0, ← hAx_p, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet0_unit,
        Matrix.one_mulVec]
    have hdet_ev : ∀ᶠ t in 𝓝 (0 : ℝ), (A t).det ≠ 0 :=
      ((differentiableAt_matrix_det hA_diff).continuousAt.ne_iff_eventually_ne
        continuousAt_const).mp (hA0 ▸ hdet0)
    have hp_pos_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : Fin 3, 0 < p_t t i := by
      rw [eventually_all]
      intro i
      have hcont : ContinuousAt (fun t ↦ p_t t i) 0 := (hp_diff i).continuousAt
      have hpos0 : 0 < p_t 0 i := by rw [hp0]; exact hp_pos i
      exact hcont.eventually (lt_mem_nhds hpos0)
    have hAp_ev : ∀ᶠ t in 𝓝 (0 : ℝ), A t *ᵥ p_t t = v := by
      refine hdet_ev.mono fun t hdt ↦ ?_
      dsimp only [p_t]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (A t) (isUnit_iff_ne_zero.mpr hdt),
        Matrix.one_mulVec]
    have hfeas_ev : ∀ᶠ t in 𝓝 (0 : ℝ), (p_t t, x_t t) ∈ threePointFeasible := by
      refine (hdet_ev.and (hp_pos_ev.and hAp_ev)).mono fun t ⟨hdt, hpt_pos, hApt⟩ ↦ ?_
      have hx_inj_t : Function.Injective (x_t t) :=
        det_gradMomentMatrix_ne_zero_iff.mp hdt
      have hr0 := congr_fun hApt 0
      have hr1 := congr_fun hApt 1
      have hr2 := congr_fun hApt 2
      simp only [A, Matrix.mulVec, dotProduct, gradMomentMatrix_apply_zero, one_mul,
        gradMomentMatrix_apply_one, gradMomentMatrix_apply_two, v, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two] at hr0 hr1 hr2
      refine ⟨⟨hpt_pos, hx_inj_t⟩, hr0, ?_, ?_⟩
      · simpa [mul_comm] using hr1
      · have h2 : ∑ i : Fin 3, p_t t i * Real.exp (x_t t i ^ 2) = c := by
          simpa [mul_comm] using hr2
        rw [h2]
        exact hexp
    have hloc_max : IsLocalMax (fun t : ℝ ↦ ∑ i : Fin 3, p_t t i * Real.exp (s * x_t t i)) 0 := by
      rw [IsLocalMax, IsMaxFilter]
      refine hfeas_ev.mono fun t ht ↦ ?_
      have hle : ∑ i : Fin 3, p_t t i * Real.exp (s * x_t t i) ≤
          ∑ i : Fin 3, p i * Real.exp (s * x i) := hmax ht
      change ∑ i : Fin 3, p_t t i * Real.exp (s * x_t t i) ≤
        ∑ i : Fin 3, p_t 0 i * Real.exp (s * x_t 0 i)
      rw [hp0, hx0]
      exact hle
    let p' : Fin 3 → ℝ := fun i ↦ deriv (fun t ↦ p_t t i) 0
    have hp'_deriv : ∀ i, HasDerivAt (fun t ↦ p_t t i) (p' i) 0 :=
      fun i ↦ (hp_diff i).hasDerivAt
    have hx_exp_deriv : ∀ i : Fin 3,
        HasDerivAt (fun t : ℝ ↦ Real.exp (s * x_t t i))
          (s * Real.exp (s * x i) * (Pi.single j (1 : ℝ) : Fin 3 → ℝ) i) 0 := by
      intro i
      have hlin : HasDerivAt (fun t : ℝ ↦ s * (x i + t * (Pi.single j (1 : ℝ) : Fin 3 → ℝ) i))
          (s * (Pi.single j (1 : ℝ) : Fin 3 → ℝ) i) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ x i + t * (Pi.single j (1 : ℝ) : Fin 3 → ℝ) i)
            ((Pi.single j (1 : ℝ) : Fin 3 → ℝ) i) 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) (x i)).fun_add
            ((hasDerivAt_id' (0 : ℝ)).mul_const ((Pi.single j (1 : ℝ) : Fin 3 → ℝ) i))
        exact h1.const_mul s
      refine (hlin.exp).congr_deriv ?_
      simp only [zero_mul, add_zero]
      ring
    have hf_deriv : HasDerivAt (fun t : ℝ ↦ ∑ i : Fin 3, p_t t i * Real.exp (s * x_t t i))
        (∑ i : Fin 3, (p' i * Real.exp (s * x i) +
          p i * (s * Real.exp (s * x i) * (Pi.single j (1 : ℝ) : Fin 3 → ℝ) i))) 0 := by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      have h1 := (hp'_deriv i).fun_mul (hx_exp_deriv i)
      simpa [hp0, x_t] using h1
    have hf_stat : ∑ i : Fin 3, (p' i * Real.exp (s * x i) +
        p i * (s * Real.exp (s * x i) * (Pi.single j (1 : ℝ) : Fin 3 → ℝ) i)) = 0 :=
      hloc_max.hasDerivAt_eq_zero hf_deriv
    have hAp_deriv : ∀ r : Fin 3,
        ∑ i : Fin 3, (dA r i * p i + gradMomentMatrix x r i * p' i) = 0 := by
      intro r
      have hrow_ev : (fun t : ℝ ↦ ∑ i : Fin 3, A t r i * p_t t i) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ v r :=
        hAp_ev.mono fun t ht ↦ congr_fun ht r
      have hrow_deriv : HasDerivAt (fun t : ℝ ↦ ∑ i : Fin 3, A t r i * p_t t i)
          (∑ i : Fin 3, (dA r i * p i + gradMomentMatrix x r i * p' i)) 0 := by
        refine HasDerivAt.fun_sum fun i _ ↦ ?_
        have h1 := (hA_deriv r i).fun_mul (hp'_deriv i)
        rw [hA0, hp0] at h1
        exact h1
      exact (hrow_deriv.congr_of_eventuallyEq hrow_ev.symm).unique
        (hasDerivAt_const (0 : ℝ) (v r))
    have hlam_dot : ∑ r : Fin 3, lam r *
        (∑ i : Fin 3, (dA r i * p i + gradMomentMatrix x r i * p' i)) = 0 := by
      simp [hAp_deriv]
    have hp'_elim : ∑ i : Fin 3, p' i * Real.exp (s * x i) =
        ∑ r : Fin 3, lam r * (∑ i : Fin 3, dA r i * p i) := by
      have h1 : ∑ r : Fin 3, lam r * ∑ i : Fin 3, gradMomentMatrix x r i * p' i =
          -(∑ i : Fin 3, p' i * Real.exp (s * x i)) := by
        have hswap : ∑ r : Fin 3, lam r * ∑ i : Fin 3, gradMomentMatrix x r i * p' i =
            ∑ i : Fin 3, (∑ r : Fin 3, lam r * gradMomentMatrix x r i) * p' i := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
        rw [hswap]
        have hterm : ∀ i : Fin 3, (∑ r : Fin 3, lam r * gradMomentMatrix x r i) * p' i =
            -(p' i * Real.exp (s * x i)) := by
          intro i
          have hi := congr_fun hlam_mul i
          simp only [Matrix.vecMul, dotProduct, Pi.neg_apply] at hi
          rw [hi]
          ring
        simp_rw [hterm, Finset.sum_neg_distrib]
      have hsplit : ∑ r : Fin 3, lam r *
          (∑ i : Fin 3, (dA r i * p i + gradMomentMatrix x r i * p' i)) =
          (∑ r : Fin 3, lam r * ∑ i : Fin 3, dA r i * p i) +
            ∑ r : Fin 3, lam r * ∑ i : Fin 3, gradMomentMatrix x r i * p' i := by
        simp_rw [Finset.sum_add_distrib, mul_add]
        exact Finset.sum_add_distrib
      linarith
    rw [Finset.sum_add_distrib, hp'_elim] at hf_stat
    have hfactor : p j * (s * Real.exp (s * x j) + lam 1 +
        2 * lam 2 * x j * Real.exp (x j ^ 2)) = 0 := by
      dsimp only [dA] at hf_stat
      fin_cases j <;> simp only [Fin.sum_univ_three, Pi.single_apply, one_mul,
        zero_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ↓reduceIte,
        zero_ne_one, one_ne_zero, Fin.reduceEq, mul_zero] at hf_stat ⊢ <;> linarith
    exact (mul_eq_zero.mp hfactor).resolve_left (hp_pos j).ne'

end LagrangeStationarity

/-! ### Rolle's theorem and strict convexity contradiction -/

section NonAttainment

private lemma exists_ordered_three_of_injective_aux {x : Fin 3 → ℝ} (hx : Function.Injective x) :
    ∃ a b d : ℝ, a < b ∧ b < d ∧ ({a, b, d} : Set ℝ) ⊆ Set.range x := by
  have h01 : x 0 ≠ x 1 := hx.ne (by decide)
  have h02 : x 0 ≠ x 2 := hx.ne (by decide)
  have h12 : x 1 ≠ x 2 := hx.ne (by decide)
  rcases lt_or_gt_of_ne h01 with h01' | h01' <;>
    rcases lt_or_gt_of_ne h02 with h02' | h02' <;>
    rcases lt_or_gt_of_ne h12 with h12' | h12'
  · exact ⟨x 0, x 1, x 2, h01', h12', by simp [Set.insert_subset_iff]⟩
  · exact ⟨x 0, x 2, x 1, h02', h12', by simp [Set.insert_subset_iff]⟩
  · exfalso; linarith
  · exact ⟨x 2, x 0, x 1, h02', h01', by simp [Set.insert_subset_iff]⟩
  · exact ⟨x 1, x 0, x 2, h01', h02', by simp [Set.insert_subset_iff]⟩
  · exfalso; linarith
  · exact ⟨x 1, x 2, x 0, h12', h02', by simp [Set.insert_subset_iff]⟩
  · exact ⟨x 2, x 1, x 0, h12', h01', by simp [Set.insert_subset_iff]⟩

private lemma not_three_zeros_of_second_deriv_pos {s lam2 : ℝ} (hs : s ≠ 0) (hlam2 : lam2 < 0)
    {z₁ z₂ z₃ : ℝ} (hz12 : z₁ < z₂) (hz23 : z₂ < z₃)
    (hz₁ : s ^ 2 * Real.exp (s * z₁) + 2 * lam2 * (1 + 2 * z₁ ^ 2) * Real.exp (z₁ ^ 2) = 0)
    (hz₂ : s ^ 2 * Real.exp (s * z₂) + 2 * lam2 * (1 + 2 * z₂ ^ 2) * Real.exp (z₂ ^ 2) = 0)
    (hz₃ : s ^ 2 * Real.exp (s * z₃) + 2 * lam2 * (1 + 2 * z₃ ^ 2) * Real.exp (z₃ ^ 2) = 0) :
    False := by
  set C : ℝ := 2 * (-lam2) / s ^ 2
  have hC : 0 < C := by
    have h1 : 0 < -lam2 := neg_pos.mpr hlam2
    have h2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
    positivity
  let w : ℝ → ℝ := fun t ↦ t ^ 2 - s * t + Real.log (1 + 2 * t ^ 2) + Real.log C
  let w' : ℝ → ℝ := fun t ↦ 2 * t - s + 4 * t / (1 + 2 * t ^ 2)
  let w'' : ℝ → ℝ := fun t ↦ (6 + 8 * t ^ 4) / (1 + 2 * t ^ 2) ^ 2
  have hw_of_u'' : ∀ t : ℝ,
      s ^ 2 * Real.exp (s * t) + 2 * lam2 * (1 + 2 * t ^ 2) * Real.exp (t ^ 2) = 0 →
        w t = 0 := by
    intro t ht
    have heq : s ^ 2 * Real.exp (s * t) =
        2 * (-lam2) * (1 + 2 * t ^ 2) * Real.exp (t ^ 2) := by
      linarith
    have hprod : Real.exp (t ^ 2 - s * t) * (1 + 2 * t ^ 2) * C = 1 := by
      rw [Real.exp_sub]
      dsimp only [C]
      have hst : Real.exp (s * t) ≠ 0 := (Real.exp_pos _).ne'
      have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
      field_simp [hst, hs2]
      rw [mul_comm t s]
      linarith
    have hlog := congrArg Real.log hprod
    rw [Real.log_one, Real.log_mul (mul_ne_zero (Real.exp_pos _).ne' (by positivity)) hC.ne',
      Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp] at hlog
    exact hlog
  have hw'_deriv : ∀ t : ℝ, HasDerivAt w (w' t) t := by
    intro t
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 - s * y) (2 * t - s) t := by
      have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      have hlin : HasDerivAt (fun y : ℝ ↦ s * y) s t := by
        simpa using (hasDerivAt_id' t).const_mul s
      exact hsq.sub hlin
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.log (1 + 2 * y ^ 2)) (4 * t / (1 + 2 * t ^ 2)) t := by
      have hpoly : HasDerivAt (fun y : ℝ ↦ 1 + 2 * y ^ 2) (4 * t) t := by
        have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
        exact ((hasDerivAt_const t (1 : ℝ)).fun_add (hsq.const_mul 2)).congr_deriv (by ring)
      exact hpoly.log (by positivity)
    exact (h1.fun_add h2).add_const (Real.log C)
  have hw''_deriv : ∀ t : ℝ, HasDerivAt w' (w'' t) t := by
    intro t
    have h1 : HasDerivAt (fun y : ℝ ↦ 2 * y - s) 2 t := by
      simpa using ((hasDerivAt_id' t).const_mul 2).sub_const s
    have hnum : HasDerivAt (fun y : ℝ ↦ 4 * y) 4 t := by
      simpa using (hasDerivAt_id' t).const_mul 4
    have hden : HasDerivAt (fun y : ℝ ↦ 1 + 2 * y ^ 2) (4 * t) t := by
      have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      exact ((hasDerivAt_const t (1 : ℝ)).fun_add (hsq.const_mul 2)).congr_deriv (by ring)
    have hquot := hnum.div hden (by positivity)
    refine (h1.fun_add hquot).congr_deriv ?_
    dsimp only [w'']
    have hne : 1 + 2 * t ^ 2 ≠ 0 := by positivity
    field_simp [hne]
    ring
  have hw'_strictMono : StrictMono w' :=
    strictMono_of_deriv_pos fun t ↦ by
      rw [(hw''_deriv t).deriv]
      dsimp only [w'']
      positivity
  have hw_cont : Continuous w :=
    continuous_iff_continuousAt.mpr fun t ↦ (hw'_deriv t).differentiableAt.continuousAt
  obtain ⟨ξ₁, hξ₁, hw'₁⟩ :=
    exists_hasDerivAt_eq_zero hz12 hw_cont.continuousOn
      ((hw_of_u'' z₁ hz₁).trans (hw_of_u'' z₂ hz₂).symm) fun t _ ↦ hw'_deriv t
  obtain ⟨ξ₂, hξ₂, hw'₂⟩ :=
    exists_hasDerivAt_eq_zero hz23 hw_cont.continuousOn
      ((hw_of_u'' z₂ hz₂).trans (hw_of_u'' z₃ hz₃).symm) fun t _ ↦ hw'_deriv t
  have hξ12 : ξ₁ < ξ₂ := hξ₁.2.trans hξ₂.1
  have hlt := hw'_strictMono hξ12
  linarith

/-- For any $s \ne 0$, the Euclidean objective $(p, x) \mapsto \sum_{i=0}^2 p_i \exp(s x_i)$
does not attain a maximum on `threePointFeasible` ($H_3$). -/
theorem not_exists_isMaxOn_threePointFeasible {s : ℝ} (hs : s ≠ 0) :
    ¬ ∃ px ∈ threePointFeasible,
      IsMaxOn (fun qy : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        ∑ i : Fin 3, qy.1 i * Real.exp (s * qy.2 i)) threePointFeasible px := by
  rintro ⟨px, hpx, hmax⟩
  obtain ⟨lam, hlam⟩ := exists_lagrange_multipliers_of_isMaxOn_threePointFeasible hpx hmax
  let u : ℝ → ℝ := fun t ↦ Real.exp (s * t) + lam 0 + lam 1 * t + lam 2 * Real.exp (t ^ 2)
  let u' : ℝ → ℝ := fun t ↦ s * Real.exp (s * t) + lam 1 + 2 * lam 2 * t * Real.exp (t ^ 2)
  let u'' : ℝ → ℝ := fun t ↦
    s ^ 2 * Real.exp (s * t) + 2 * lam 2 * (1 + 2 * t ^ 2) * Real.exp (t ^ 2)
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (u' t) t := by
    intro t
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp (s * y)) (s * Real.exp (s * t)) t :=
      ((Real.hasDerivAt_exp (s * t)).comp t ((hasDerivAt_id' t).const_mul s)).congr_deriv
        (by ring)
    have h2 : HasDerivAt (fun y : ℝ ↦ lam 1 * y) (lam 1) t := by
      simpa using (hasDerivAt_id' t).const_mul (lam 1)
    have h3 : HasDerivAt (fun y : ℝ ↦ lam 2 * Real.exp (y ^ 2))
        (2 * lam 2 * t * Real.exp (t ^ 2)) t := by
      have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      have hexp := ((Real.hasDerivAt_exp (t ^ 2)).comp t hsq).const_mul (lam 2)
      refine hexp.congr_deriv ?_
      ring
    refine (((h1.add_const (lam 0)).fun_add h2).fun_add h3).congr_deriv ?_
    dsimp only [u']
  have hu'_deriv : ∀ t : ℝ, HasDerivAt u' (u'' t) t := by
    intro t
    have h1 : HasDerivAt (fun y : ℝ ↦ s * Real.exp (s * y)) (s ^ 2 * Real.exp (s * t)) t := by
      have hexp :=
        ((Real.hasDerivAt_exp (s * t)).comp t ((hasDerivAt_id' t).const_mul s)).const_mul s
      refine hexp.congr_deriv ?_
      ring
    have h2 : HasDerivAt (fun y : ℝ ↦ 2 * lam 2 * y * Real.exp (y ^ 2))
        (2 * lam 2 * (1 + 2 * t ^ 2) * Real.exp (t ^ 2)) t := by
      have hlin : HasDerivAt (fun y : ℝ ↦ 2 * lam 2 * y) (2 * lam 2) t := by
        simpa using (hasDerivAt_id' t).const_mul (2 * lam 2)
      have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      have hexp := (Real.hasDerivAt_exp (t ^ 2)).comp t hsq
      refine (hlin.fun_mul hexp).congr_deriv ?_
      simp only [Function.comp_apply]
      ring
    refine ((h1.add_const (lam 1)).fun_add h2).congr_deriv ?_
    dsimp only [u'']
  obtain ⟨a, b, d, hab, hbd, hsub⟩ := exists_ordered_three_of_injective_aux hpx.1.2
  have hu_at : ∀ y ∈ ({a, b, d} : Set ℝ), u y = 0 ∧ u' y = 0 := by
    intro y hy
    obtain ⟨i, rfl⟩ := hsub hy
    exact hlam i
  obtain ⟨hua, hu'a⟩ := hu_at a (by simp)
  obtain ⟨hub, hu'b⟩ := hu_at b (by simp)
  obtain ⟨hud, hu'd⟩ := hu_at d (by simp)
  have hu_cont : Continuous u := by fun_prop
  have hu'_cont : Continuous u' := by fun_prop
  obtain ⟨r₁, hr₁, hu'r₁⟩ :=
    exists_hasDerivAt_eq_zero hab hu_cont.continuousOn (hua.trans hub.symm) fun t _ ↦ hu_deriv t
  obtain ⟨r₂, hr₂, hu'r₂⟩ :=
    exists_hasDerivAt_eq_zero hbd hu_cont.continuousOn (hub.trans hud.symm) fun t _ ↦ hu_deriv t
  obtain ⟨z₁, hz₁, hu''z₁⟩ :=
    exists_hasDerivAt_eq_zero hr₁.1 hu'_cont.continuousOn (hu'a.trans hu'r₁.symm)
      fun t _ ↦ hu'_deriv t
  obtain ⟨z₂, hz₂, hu''z₂⟩ :=
    exists_hasDerivAt_eq_zero hr₁.2 hu'_cont.continuousOn (hu'r₁.trans hu'b.symm)
      fun t _ ↦ hu'_deriv t
  obtain ⟨z₃, hz₃, hu''z₃⟩ :=
    exists_hasDerivAt_eq_zero hr₂.1 hu'_cont.continuousOn (hu'b.trans hu'r₂.symm)
      fun t _ ↦ hu'_deriv t
  have hz12 : z₁ < z₂ := hz₁.2.trans hz₂.1
  have hz23 : z₂ < z₃ := hz₂.2.trans hz₃.1
  rcases le_or_gt 0 (lam 2) with hlam2 | hlam2
  · have hpos : 0 < u'' z₁ := by
      dsimp only [u'']
      have h1 : 0 < s ^ 2 * Real.exp (s * z₁) :=
        mul_pos (sq_pos_of_ne_zero hs) (Real.exp_pos _)
      have h2 : 0 ≤ 2 * lam 2 * (1 + 2 * z₁ ^ 2) * Real.exp (z₁ ^ 2) := by positivity
      linarith
    linarith
  · exact not_three_zeros_of_second_deriv_pos hs hlam2 hz12 hz23 hu''z₁ hu''z₂ hu''z₃

/-- Main theorem (Lemma 2.8): for any $s \ne 0$, the functional
$\mu \mapsto M_\mu(s)$ does not attain a maximum on `finiteSupportMomentSet 3` ($\mathcal{H}_3$). -/
theorem not_exists_isMaxOn_measureMGF_finiteSupportMomentSet_three {s : ℝ} (hs : s ≠ 0) :
    ¬ ∃ μ_star ∈ finiteSupportMomentSet 3,
      IsMaxOn (fun μ : ProbabilityMeasure ℝ ↦ measureMGF μ s)
        (finiteSupportMomentSet 3) μ_star := by
  rintro ⟨μ_star, hμ_star, hmax⟩
  obtain ⟨px, hpx, rfl⟩ :=
    exists_mem_threePointFeasible_of_mem_finiteSupportMomentSet_three hμ_star
  refine not_exists_isMaxOn_threePointFeasible hs ⟨px, hpx, fun qy hqy ↦ ?_⟩
  have hmem := threePointProbMeasure_mem_finiteSupportMomentSet hqy
  have hle : measureMGF (threePointProbMeasure qy.1 qy.2 (fun i ↦ (hqy.1.1 i).le) hqy.2.1) s ≤
      measureMGF (threePointProbMeasure px.1 px.2 (fun i ↦ (hpx.1.1 i).le) hpx.2.1) s :=
    hmax hmem
  rw [measureMGF_threePointProbMeasure, measureMGF_threePointProbMeasure] at hle
  exact hle

/-- Quantifier form of Lemma 2.8: for any $s \ne 0$, no $\mu_* \in \mathcal{H}_3$ satisfies
$M_\mu(s) \le M_{\mu_*}(s)$ for all $\mu \in \mathcal{H}_3$. -/
theorem not_exists_forall_le_measureMGF_finiteSupportMomentSet_three {s : ℝ} (hs : s ≠ 0) :
    ¬ ∃ μ_star ∈ finiteSupportMomentSet 3,
      ∀ μ ∈ finiteSupportMomentSet 3, measureMGF μ s ≤ measureMGF μ_star s := by
  simpa only [isMaxOn_iff] using not_exists_isMaxOn_measureMGF_finiteSupportMomentSet_three hs

/-- Restriction form of Lemma 2.8: for any $s \ne 0$, no $\mu_* \in \mathcal{H}_3$ maximizes
$\mu \mapsto M_\mu(s)$ on the full moment set $\mathcal{H}$. -/
theorem not_exists_isMaxOn_measureMGF_momentSet_of_mem_three {s : ℝ} (hs : s ≠ 0) :
    ¬ ∃ μ_star ∈ finiteSupportMomentSet 3,
      IsMaxOn (fun μ : ProbabilityMeasure ℝ ↦ measureMGF μ s) momentSet μ_star := by
  rintro ⟨μ_star, hμ_star, hmax⟩
  exact not_exists_isMaxOn_measureMGF_finiteSupportMomentSet_three hs
    ⟨μ_star, hμ_star, hmax.of_subset (finiteSupportMomentSet_subset 3)⟩

end NonAttainment

end Papers.arxiv_2507_05928
end
