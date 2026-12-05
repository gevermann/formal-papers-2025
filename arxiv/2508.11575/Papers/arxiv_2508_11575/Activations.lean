module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nges Brian Njungle, Michel A. Kinsy,
   "Activate Me!: Designing Efficient Activation Functions for Privacy-Preserving Machine
   Learning with Fully Homomorphic Encryption", arXiv:2508.11575,
   https://arxiv.org/abs/2508.11575. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2508_11575.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic and Algebraic Properties of Square and ReLU Activations

Formalizes the mathematical properties of the square activation function (Section 4.1,
`main.tex:198-232`) and the Rectified Linear Unit (ReLU) activation function (Section 4.2,
`main.tex:194, 234-244`) from Njungle and Kinsy (`arXiv:2508.11575`).

## Main results

* `contDiff_squareAct`, `hasDerivAt_squareAct`, `isLinearMap_deriv_squareAct`: the square
  activation is smooth everywhere with linear derivative `f'(x) = 2x`.
* `squareAct_nonneg`, `squareAct_neg`, `not_injective_squareAct`,
  `tendsto_abs_deriv_squareAct_atTop`, `not_bddAbove_range_abs_deriv_squareAct`: non-negativity,
  sign elimination, and unbounded derivative growth of `x ↦ x^2`.
* `relu_eq_zero_of_nonpos`, `relu_eq_self_of_nonneg`, `relu_mul_of_nonneg`,
  `lipschitzWith_relu`, `hasDerivAt_relu_of_pos`, `hasDerivAt_relu_of_neg`: thresholding,
  positive homogeneity, 1-Lipschitz continuity, and piecewise gradient behavior of ReLU.
* `not_differentiableAt_relu_zero`, `not_exists_polynomial_eval_eq_relu`: ReLU is neither
  smooth (not differentiable at `0`) nor representable by any real polynomial.
-/

public section

namespace Papers.arxiv_2508_11575

open Filter Polynomial

/-! ### Section 4.1: Square Activation Function -/

/-- The square activation function is everywhere nonnegative (`main.tex:227`). -/
theorem squareAct_nonneg (x : ℝ) : 0 ≤ squareAct x := by
  rw [squareAct_eq]
  exact sq_nonneg x

/-- Squaring eliminates sign information: `f(-x) = f(x)` (`main.tex:227`). -/
theorem squareAct_neg (x : ℝ) : squareAct (-x) = squareAct x := by
  rw [squareAct_eq, squareAct_eq, neg_sq]

/-- Because it eliminates sign information, `squareAct` is not injective (`main.tex:227`). -/
theorem not_injective_squareAct : ¬ Function.Injective squareAct := by
  intro hinj
  have h := hinj (squareAct_neg 1)
  linarith

/-- The square activation function is smooth (`C^∞`) everywhere (`main.tex:226`). -/
@[fun_prop]
theorem contDiff_squareAct : ContDiff ℝ (⊤ : WithTop ℕ∞) squareAct := by
  have h : squareAct = fun x : ℝ => x ^ 2 := funext squareAct_eq
  rw [h]
  exact contDiff_id.pow 2

/-- The square activation function is differentiable everywhere (`main.tex:226`). -/
@[fun_prop]
theorem differentiable_squareAct : Differentiable ℝ squareAct :=
  contDiff_squareAct.differentiable (by simp)

/-- The derivative of `squareAct` at `x` is `2 * x` (`main.tex:226`). -/
theorem hasDerivAt_squareAct (x : ℝ) : HasDerivAt squareAct (2 * x) x := by
  have h : squareAct = fun t : ℝ => t ^ 2 := funext squareAct_eq
  rw [h]
  simpa using hasDerivAt_pow 2 x

/-- Exact derivative formula `deriv squareAct x = 2 * x` (`main.tex:226`). -/
theorem deriv_squareAct (x : ℝ) : deriv squareAct x = 2 * x :=
  (hasDerivAt_squareAct x).deriv

/-- The derivative `x ↦ deriv squareAct x = 2 * x` is a linear map (`main.tex:226`). -/
theorem isLinearMap_deriv_squareAct : IsLinearMap ℝ (deriv squareAct) :=
  { map_add := fun x y => by rw [deriv_squareAct, deriv_squareAct, deriv_squareAct]; ring
    map_smul := fun c x => by
      simp only [smul_eq_mul, deriv_squareAct]
      ring }

/-- The derivative magnitude `|deriv squareAct x| = 2 |x|` grows without bound as `x → ∞`
(`main.tex:228`). -/
theorem tendsto_abs_deriv_squareAct_atTop :
    Tendsto (fun x : ℝ => |deriv squareAct x|) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨max 0 (b / 2), fun x hx => ?_⟩
  rw [deriv_squareAct, abs_of_nonneg (by linarith [le_max_left 0 (b / 2)])]
  linarith [le_max_right 0 (b / 2)]

/-- The range of `|deriv squareAct x|` is unbounded above (`main.tex:228`). -/
theorem not_bddAbove_range_abs_deriv_squareAct :
    ¬ BddAbove (Set.range fun x : ℝ => |deriv squareAct x|) := by
  rintro ⟨M, hM⟩
  have h1 : |deriv squareAct (max 0 M + 1)| ≤ M := hM ⟨max 0 M + 1, rfl⟩
  rw [deriv_squareAct, abs_of_nonneg (by linarith [le_max_left (0 : ℝ) M])] at h1
  linarith [le_max_left (0 : ℝ) M, le_max_right (0 : ℝ) M]

/-! ### Section 4.2: ReLU Activation Function -/

/-- ReLU sets all nonpositive inputs to `0` (`main.tex:236, 243`). -/
theorem relu_eq_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) : relu x = 0 := by
  rw [relu_eq_max, max_eq_left hx]

/-- ReLU acts as the identity on nonnegative inputs (`main.tex:236, 240`). -/
theorem relu_eq_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : relu x = x := by
  rw [relu_eq_max, max_eq_right hx]

/-- ReLU is everywhere nonnegative. -/
theorem relu_nonneg (x : ℝ) : 0 ≤ relu x := by
  rw [relu_eq_max]
  exact le_max_left 0 x

/-- Equivalent piecewise identity `relu x = (x + |x|) / 2`, used for its Chebyshev expansion. -/
theorem relu_eq_half_add_abs (x : ℝ) : relu x = (x + |x|) / 2 := by
  rw [relu_eq_max]
  rcases le_total 0 x with hx | hx
  · rw [max_eq_right hx, abs_of_nonneg hx]
    ring
  · rw [max_eq_left hx, abs_of_nonpos hx]
    ring

/-- Positive homogeneity of ReLU: `relu (c * x) = c * relu x` for `c ≥ 0`. -/
theorem relu_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : relu (c * x) = c * relu x := by
  rw [relu_eq_max, relu_eq_max, mul_max_of_nonneg _ _ hc, mul_zero]

/-- ReLU is idempotent: `relu (relu x) = relu x`. -/
theorem relu_idem (x : ℝ) : relu (relu x) = relu x :=
  relu_eq_self_of_nonneg (relu_nonneg x)

/-- ReLU is monotone nondecreasing. -/
@[gcongr]
theorem relu_mono : Monotone relu := by
  intro x y hxy
  rw [relu_eq_max, relu_eq_max]
  exact max_le_max_left 0 hxy

/-- ReLU is 1-Lipschitz on `ℝ`. -/
theorem lipschitzWith_relu : LipschitzWith 1 relu := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, relu_eq_half_add_abs]
  have hsub : (x + |x|) / 2 - (y + |y|) / 2 = ((x - y) + (|x| - |y|)) / 2 := by ring
  rw [hsub, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]
  have htri : |(x - y) + (|x| - |y|)| ≤ |x - y| + |(|x| - |y|)| := abs_add_le _ _
  have habs : |(|x| - |y|)| ≤ |x - y| := abs_abs_sub_abs_le_abs_sub x y
  linarith

/-- ReLU is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_relu : Continuous relu :=
  lipschitzWith_relu.continuous

/-- ReLU preserves unit gradient flow on positive inputs (`main.tex:243`). -/
theorem hasDerivAt_relu_of_pos {x : ℝ} (hx : 0 < x) : HasDerivAt relu 1 x := by
  refine (hasDerivAt_id x).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  exact relu_eq_self_of_nonneg (le_of_lt hy)

/-- Exact derivative `deriv relu x = 1` for `x > 0` (`main.tex:243`). -/
theorem deriv_relu_of_pos {x : ℝ} (hx : 0 < x) : deriv relu x = 1 :=
  (hasDerivAt_relu_of_pos hx).deriv

/-- ReLU has zero derivative on negative inputs (`main.tex:243`). -/
theorem hasDerivAt_relu_of_neg {x : ℝ} (hx : x < 0) : HasDerivAt relu 0 x := by
  refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds hx] with y hy
  exact relu_eq_zero_of_nonpos (le_of_lt hy)

/-- Exact derivative `deriv relu x = 0` for `x < 0` (`main.tex:243`). -/
theorem deriv_relu_of_neg {x : ℝ} (hx : x < 0) : deriv relu x = 0 :=
  (hasDerivAt_relu_of_neg hx).deriv

/-- ReLU is not differentiable at `0`, witnessing that ReLU is non-smooth (`main.tex:194`). -/
theorem not_differentiableAt_relu_zero : ¬ DifferentiableAt ℝ relu 0 := by
  rintro ⟨f', hf'⟩
  have hderiv := hf'.hasDerivAt
  have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv
  have hpos : Tendsto (slope relu 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0 : ℝ) < t := ht
    simp [slope, relu_eq_self_of_nonneg (le_of_lt ht'), relu_eq_zero_of_nonpos le_rfl,
      inv_mul_cancel₀ (ne_of_gt ht')]
  have hneg : Tendsto (slope relu 0) (nhdsWithin 0 (Set.Iio 0)) (nhds (0 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t < (0 : ℝ) := ht
    simp [slope, relu_eq_zero_of_nonpos (le_of_lt ht'), relu_eq_zero_of_nonpos le_rfl]
  have hf1 : f' 1 = 1 := by
    have hsub : Set.Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun t ht =>
      Set.mem_compl_singleton_iff.mpr (ne_of_gt ht)
    have h1 := hslope.mono_left (nhdsWithin_mono 0 hsub)
    exact tendsto_nhds_unique h1 hpos
  have hf0 : f' 1 = 0 := by
    have hsub : Set.Iio (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun t ht =>
      Set.mem_compl_singleton_iff.mpr (ne_of_lt ht)
    have h0 := hslope.mono_left (nhdsWithin_mono 0 hsub)
    exact tendsto_nhds_unique h0 hneg
  linarith

/-- ReLU is not differentiable on `ℝ` (`main.tex:194`). -/
theorem not_differentiable_relu : ¬ Differentiable ℝ relu :=
  fun h => not_differentiableAt_relu_zero (h 0)

/-- ReLU is non-polynomial: no real polynomial coincides with `relu` on `ℝ` (`main.tex:194`). -/
theorem not_exists_polynomial_eval_eq_relu :
    ¬ ∃ p : Polynomial ℝ, ∀ x : ℝ, p.eval x = relu x := by
  rintro ⟨p, hp⟩
  have hp0 : p = 0 := by
    by_contra hne
    have hsub : Set.Iic (0 : ℝ) ⊆ (p.roots.toFinset : Set ℝ) := by
      intro x hx
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot,
        hp x, relu_eq_zero_of_nonpos hx]
    have hinf : (Set.Iic (0 : ℝ)).Infinite := Set.Iic_infinite 0
    exact hinf ((p.roots.toFinset.finite_toSet).subset hsub)
  have h1 := hp 1
  rw [hp0, Polynomial.eval_zero, relu_eq_self_of_nonneg (by positivity : (0 : ℝ) ≤ 1)] at h1
  norm_num at h1

end Papers.arxiv_2508_11575
