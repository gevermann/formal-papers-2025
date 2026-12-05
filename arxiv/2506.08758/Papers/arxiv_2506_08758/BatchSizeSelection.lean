module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Boresta, Alberto De Santis, Stefano
   Lucidi, "On the Batch Size Selection in Stochastic Gradient Methods Using No-Replacement
   Sampling", arXiv:2506.08758, https://arxiv.org/abs/2506.08758. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08758.SamplingAnalysis
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Adaptive No-Replacement Batch Size Selection, Smoothness, and SGD Variance Control

This module formalizes the adaptive without-replacement batch-size selection law, population-size
boundedness, asymptotic saturation, comparison with with-replacement batch sizes, derivative and
concavity smoothness properties, and end-to-end SGD variance control from Section 2.2 of Boresta, De
Santis, and Lucidi, *On the Batch Size Selection in Stochastic Gradient Methods Using
No-Replacement Sampling* (`arXiv:2506.08758`):

1. **Adaptive batch-size lower bounds and integer batch sizes**:
   - `replBatchSizeLower V eps = V / eps` and `replBatchSizeNat V eps = max 1 ⌈V / eps⌉₊`.
   - `noReplBatchSizeLower N V eps = N * V / ((N - 1) * eps + V)` and
     `noReplBatchSizeNat N V eps = max 1 ⌈noReplBatchSizeLower N V eps⌉₊`.
2. **Variance-bound equivalence, boundedness, and saturation**:
   - `abss_iff_noReplBatchVariance_le`: equivalence between `noReplBatchSizeLower N
     (componentGradVar N f x) eps ≤ N_S` and `noReplBatchVariance N f N_S x ≤ eps`.
   - `noReplBatchSizeLower_nonneg`, `noReplBatchSizeLower_le_N`, `noReplBatchSizeLower_lt_N`,
     `noReplBatchSizeNat_le_N`, `noReplBatchSizeNat_lt_N_iff`, and
     `tendsto_noReplBatchSizeLower_nhdsWithin_zero`.
3. **Comparison with with-replacement batch sizes**:
   - Möbius representation `noReplBatchSizeLower_eq_mobius`, strict continuous dominations
     `noReplBatchSizeLower_lt_replBatchSizeLower` and `noReplBatchSizeLower_lt_min`, and integer
     dominations `noReplBatchSizeNat_le_min_replBatchSizeNat` and
     `noReplBatchSizeNat_lt_min_of_gt`.
4. **Monotonicity, derivatives, concavity, and smoother growth**:
   - `strictAntiOn_replBatchSizeLower` and `strictAntiOn_noReplBatchSizeLower` on `Set.Ioi 0`.
   - `hasDerivAt_replBatchSizeLower`, `hasDerivAt_noReplBatchSizeLower`,
     `abs_deriv_noReplBatchSizeLower_lt`, and `abs_deriv_noReplBatchSizeLower_lt_of_mul_le`.
   - Inverse-tolerance growth curves `noReplGrowthCurve` and `replGrowthCurve` with
     `strictMonoOn_noReplGrowthCurve`, `hasDerivAt_noReplGrowthCurve`,
     `strictConcaveOn_noReplGrowthCurve`, and `tendsto_deriv_noReplGrowthCurve_atTop`.
5. **End-to-end SGD variance control and concrete intended-domain witnesses**:
   - `noRepl_sgd_abss_satisfies_assumption1` and `noRepl_sgd_abss_var_tendsto_zero`.
   - `benchmark_regime_N30000_C10` and `benchmark_2d_quadratic_sgd_witness`.

## Main declarations

* `Papers.arxiv_2506_08758.replBatchSizeLower`,
  `Papers.arxiv_2506_08758.replBatchSizeLower_def`,
  `Papers.arxiv_2506_08758.replBatchSizeLower_zero`,
  `Papers.arxiv_2506_08758.noReplBatchSizeLower`,
  `Papers.arxiv_2506_08758.noReplBatchSizeLower_def`,
  `Papers.arxiv_2506_08758.noReplBatchSizeLower_zero`,
  `Papers.arxiv_2506_08758.noReplBatchSizeLower_zero_var`,
  `Papers.arxiv_2506_08758.replBatchSizeNat`,
  `Papers.arxiv_2506_08758.replBatchSizeNat_def`,
  `Papers.arxiv_2506_08758.replBatchSizeNat_zero`,
  `Papers.arxiv_2506_08758.noReplBatchSizeNat`,
  `Papers.arxiv_2506_08758.noReplBatchSizeNat_def`,
  `Papers.arxiv_2506_08758.noReplBatchSizeNat_zero`,
  `Papers.arxiv_2506_08758.noReplBatchSizeNat_zero_var`,
  `Papers.arxiv_2506_08758.one_le_replBatchSizeNat`,
  `Papers.arxiv_2506_08758.one_le_noReplBatchSizeNat`,
  `Papers.arxiv_2506_08758.le_replBatchSizeNat`,
  `Papers.arxiv_2506_08758.le_noReplBatchSizeNat`.
* `Papers.arxiv_2506_08758.abss_iff_noReplBatchVariance_le`,
  `Papers.arxiv_2506_08758.noReplBatchVariance_le_of_le_var`,
  `Papers.arxiv_2506_08758.noReplBatchSizeLower_nonneg`,
  `Papers.arxiv_2506_08758.noReplBatchSizeLower_le_N`,
  `Papers.arxiv_2506_08758.noReplBatchSizeLower_lt_N`,
  `Papers.arxiv_2506_08758.noReplBatchSizeNat_le_N`,
  `Papers.arxiv_2506_08758.noReplBatchSizeLower_mono_var`,
  `Papers.arxiv_2506_08758.noReplBatchSizeNat_lt_N_iff`,
  `Papers.arxiv_2506_08758.tendsto_noReplBatchSizeLower_nhdsWithin_zero`.
* `Papers.arxiv_2506_08758.noReplBatchSizeLower_eq_mobius`,
  `Papers.arxiv_2506_08758.noReplBatchSizeLower_lt_replBatchSizeLower`,
  `Papers.arxiv_2506_08758.noReplBatchSizeLower_lt_min`,
  `Papers.arxiv_2506_08758.noReplBatchSizeNat_le_min_replBatchSizeNat`,
  `Papers.arxiv_2506_08758.noReplBatchSizeNat_lt_min_of_gt`.
* `Papers.arxiv_2506_08758.strictAntiOn_replBatchSizeLower`,
  `Papers.arxiv_2506_08758.strictAntiOn_noReplBatchSizeLower`,
  `Papers.arxiv_2506_08758.hasDerivAt_replBatchSizeLower`,
  `Papers.arxiv_2506_08758.hasDerivAt_noReplBatchSizeLower`,
  `Papers.arxiv_2506_08758.abs_deriv_noReplBatchSizeLower_lt`,
  `Papers.arxiv_2506_08758.abs_deriv_noReplBatchSizeLower_lt_of_mul_le`,
  `Papers.arxiv_2506_08758.noReplGrowthCurve`,
  `Papers.arxiv_2506_08758.noReplGrowthCurve_def`,
  `Papers.arxiv_2506_08758.noReplGrowthCurve_zero_pop`,
  `Papers.arxiv_2506_08758.noReplGrowthCurve_zero_var`,
  `Papers.arxiv_2506_08758.noReplGrowthCurve_zero`,
  `Papers.arxiv_2506_08758.replGrowthCurve`,
  `Papers.arxiv_2506_08758.replGrowthCurve_def`,
  `Papers.arxiv_2506_08758.replGrowthCurve_zero_var`,
  `Papers.arxiv_2506_08758.replGrowthCurve_zero`,
  `Papers.arxiv_2506_08758.noReplBatchSizeLower_eq_growthCurve`,
  `Papers.arxiv_2506_08758.replBatchSizeLower_eq_growthCurve`,
  `Papers.arxiv_2506_08758.strictMonoOn_noReplGrowthCurve`,
  `Papers.arxiv_2506_08758.hasDerivAt_noReplGrowthCurve`,
  `Papers.arxiv_2506_08758.strictConcaveOn_noReplGrowthCurve`,
  `Papers.arxiv_2506_08758.tendsto_deriv_noReplGrowthCurve_atTop`.
* `Papers.arxiv_2506_08758.noRepl_sgd_abss_satisfies_assumption1`,
  `Papers.arxiv_2506_08758.noRepl_sgd_abss_var_tendsto_zero`,
  `Papers.arxiv_2506_08758.benchmark_regime_N30000_C10`,
  `Papers.arxiv_2506_08758.benchmark_2d_quadratic_sgd_witness`.

## Source correspondence

* Section 2.1 of `arXiv:2506.08758` (Equation (7)) for the with-replacement batch-size
  lower bound `replBatchSizeLower`.
* Section 2.2 of `arXiv:2506.08758` (Equation (14), Figure 1) for
  the adaptive without-replacement batch-size rule `noReplBatchSizeLower`, integer ceiling selection
  `noReplBatchSizeNat`, population cap `< N`, saturation as `ε → 0⁺`, comparison against
  `min N (replBatchSizeNat V eps)`, smoother derivative and concavity growth properties, and the
  `N = 30000, C = 10` regime.
-/

@[expose] public section

open Filter Finset InnerProductSpace MeasureTheory ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_2506_08758

/-! ### Batch-size selection rules -/

section BatchSizeDefinitions

/-- Continuous lower bound `V / eps` for the batch size under ordered sampling with replacement,
given gradient variance bound `V` and variance tolerance `eps`. -/
noncomputable def replBatchSizeLower (V eps : ℝ) : ℝ :=
  V / eps

/-- Definitional expansion of `replBatchSizeLower`. -/
theorem replBatchSizeLower_def (V eps : ℝ) :
    replBatchSizeLower V eps = V / eps :=
  rfl

/-- For zero variance bound `V = 0`, `replBatchSizeLower` equals `0`. -/
@[simp]
theorem replBatchSizeLower_zero (eps : ℝ) :
    replBatchSizeLower 0 eps = 0 := by
  simp [replBatchSizeLower_def]

/-- Continuous lower bound `(N : ℝ) * V / (((N : ℝ) - 1) * eps + V)` for the adaptive batch size
under sampling without replacement from population `N`, given variance bound `V` and tolerance
`eps`. -/
noncomputable def noReplBatchSizeLower (N : ℕ) (V eps : ℝ) : ℝ :=
  (N : ℝ) * V / (((N : ℝ) - 1) * eps + V)

/-- Definitional expansion of `noReplBatchSizeLower`. -/
theorem noReplBatchSizeLower_def (N : ℕ) (V eps : ℝ) :
    noReplBatchSizeLower N V eps = (N : ℝ) * V / (((N : ℝ) - 1) * eps + V) :=
  rfl

/-- For population size `N = 0`, `noReplBatchSizeLower` equals `0`. -/
@[simp]
theorem noReplBatchSizeLower_zero (V eps : ℝ) :
    noReplBatchSizeLower 0 V eps = 0 := by
  simp [noReplBatchSizeLower_def]

/-- For zero variance bound `V = 0`, `noReplBatchSizeLower` equals `0`. -/
@[simp]
theorem noReplBatchSizeLower_zero_var (N : ℕ) (eps : ℝ) :
    noReplBatchSizeLower N 0 eps = 0 := by
  simp [noReplBatchSizeLower_def]

/-- Integer batch size `max 1 ⌈replBatchSizeLower V eps⌉₊` selected under sampling with
replacement. -/
noncomputable def replBatchSizeNat (V eps : ℝ) : ℕ :=
  max 1 ⌈replBatchSizeLower V eps⌉₊

/-- Definitional expansion of `replBatchSizeNat`. -/
theorem replBatchSizeNat_def (V eps : ℝ) :
    replBatchSizeNat V eps = max 1 ⌈replBatchSizeLower V eps⌉₊ :=
  rfl

/-- For zero variance bound `V = 0`, `replBatchSizeNat` equals `1`. -/
@[simp]
theorem replBatchSizeNat_zero (eps : ℝ) :
    replBatchSizeNat 0 eps = 1 := by
  simp [replBatchSizeNat_def]

/-- Integer batch size `max 1 ⌈noReplBatchSizeLower N V eps⌉₊` selected by the adaptive
without-replacement batch-size rule. -/
noncomputable def noReplBatchSizeNat (N : ℕ) (V eps : ℝ) : ℕ :=
  max 1 ⌈noReplBatchSizeLower N V eps⌉₊

/-- Definitional expansion of `noReplBatchSizeNat`. -/
theorem noReplBatchSizeNat_def (N : ℕ) (V eps : ℝ) :
    noReplBatchSizeNat N V eps = max 1 ⌈noReplBatchSizeLower N V eps⌉₊ :=
  rfl

/-- For population size `N = 0`, `noReplBatchSizeNat` equals `1`. -/
@[simp]
theorem noReplBatchSizeNat_zero (V eps : ℝ) :
    noReplBatchSizeNat 0 V eps = 1 := by
  simp [noReplBatchSizeNat_def]

/-- For zero variance bound `V = 0`, `noReplBatchSizeNat` equals `1`. -/
@[simp]
theorem noReplBatchSizeNat_zero_var (N : ℕ) (eps : ℝ) :
    noReplBatchSizeNat N 0 eps = 1 := by
  simp [noReplBatchSizeNat_def]

/-- Every with-replacement integer batch size `replBatchSizeNat V eps` is at least `1`. -/
@[simp]
theorem one_le_replBatchSizeNat (V eps : ℝ) :
    1 ≤ replBatchSizeNat V eps :=
  le_max_left 1 _

/-- Every without-replacement integer batch size `noReplBatchSizeNat N V eps` is at least `1`. -/
@[simp]
theorem one_le_noReplBatchSizeNat (N : ℕ) (V eps : ℝ) :
    1 ≤ noReplBatchSizeNat N V eps :=
  le_max_left 1 _

/-- The integer batch size `replBatchSizeNat V eps` dominates `replBatchSizeLower V eps`. -/
theorem le_replBatchSizeNat (V eps : ℝ) :
    replBatchSizeLower V eps ≤ (replBatchSizeNat V eps : ℝ) :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))

/-- The integer batch size `noReplBatchSizeNat N V eps` dominates `noReplBatchSizeLower N V eps`.
-/
theorem le_noReplBatchSizeNat (N : ℕ) (V eps : ℝ) :
    noReplBatchSizeLower N V eps ≤ (noReplBatchSizeNat N V eps : ℝ) :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))

end BatchSizeDefinitions

/-! ### Variance-bound equivalence, boundedness, and asymptotic saturation -/

section VarianceBoundAndSaturation

/-- Equivalence between the adaptive without-replacement batch-size condition
`noReplBatchSizeLower N (componentGradVar N f x) eps ≤ N_S` and the batch gradient variance bound
`noReplBatchVariance N f N_S x ≤ eps` for `2 ≤ N`, `1 ≤ N_S ≤ N`, and `0 < eps`. -/
theorem abss_iff_noReplBatchVariance_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N N_S : ℕ} (hN : 2 ≤ N) (hNS1 : 1 ≤ N_S) (hNS : N_S ≤ N)
    (f : Fin N → E → ℝ) (x : E) {eps : ℝ} (heps : 0 < eps) :
    noReplBatchSizeLower N (componentGradVar N f x) eps ≤ (N_S : ℝ) ↔
      noReplBatchVariance N f N_S x ≤ eps := by
  rw [noReplBatchSizeLower_def]
  exact (noRepl_varianceBound_iff hN hNS1 hNS f x heps).symm

/-- Nonnegativity of `noReplBatchSizeLower N V eps` for any `N : ℕ`, `0 ≤ V`, and `0 ≤ eps`. -/
theorem noReplBatchSizeLower_nonneg (N : ℕ) {V eps : ℝ} (hV : 0 ≤ V) (heps : 0 ≤ eps) :
    0 ≤ noReplBatchSizeLower N V eps := by
  cases N with
  | zero => simp
  | succ m =>
    rw [noReplBatchSizeLower_def]
    have hm : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
    exact div_nonneg (by positivity) (by positivity)

/-- Upper bound `noReplBatchSizeLower N V eps ≤ N` for `1 ≤ N`, `0 ≤ V`, and `0 ≤ eps`. -/
theorem noReplBatchSizeLower_le_N {N : ℕ} (hN : 1 ≤ N) {V eps : ℝ}
    (hV : 0 ≤ V) (heps : 0 ≤ eps) :
    noReplBatchSizeLower N V eps ≤ (N : ℝ) := by
  rw [noReplBatchSizeLower_def]
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  set d : ℝ := ((N : ℝ) - 1) * eps + V
  have hd_nn : 0 ≤ d := by positivity
  rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
  · rw [← hd0, div_zero]
    positivity
  · rw [div_le_iff₀ hd_pos]
    have hdiff : (N : ℝ) * d - (N : ℝ) * V = (N : ℝ) * ((N : ℝ) - 1) * eps := by
      dsimp [d]; ring
    have hmul_nn : 0 ≤ (N : ℝ) * ((N : ℝ) - 1) * eps := by positivity
    linarith

/-- Strict population cap `noReplBatchSizeLower N V eps < N` for `2 ≤ N`, `0 ≤ V`, and `0 < eps`. -/
theorem noReplBatchSizeLower_lt_N {N : ℕ} (hN : 2 ≤ N) {V eps : ℝ}
    (hV : 0 ≤ V) (heps : 0 < eps) :
    noReplBatchSizeLower N V eps < (N : ℝ) := by
  rw [noReplBatchSizeLower_def]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hden_pos : 0 < ((N : ℝ) - 1) * eps + V := by positivity
  rw [div_lt_iff₀ hden_pos]
  nlinarith [mul_pos hN_pos (mul_pos hN1_pos heps)]

/-- The adaptive integer batch size `noReplBatchSizeNat N V eps` never exceeds `N` whenever `1 ≤ N`,
`0 ≤ V`, and `0 ≤ eps`. -/
theorem noReplBatchSizeNat_le_N {N : ℕ} (hN : 1 ≤ N) {V eps : ℝ}
    (hV : 0 ≤ V) (heps : 0 ≤ eps) :
    noReplBatchSizeNat N V eps ≤ N := by
  rw [noReplBatchSizeNat_def]
  exact max_le hN (Nat.ceil_le.mpr (noReplBatchSizeLower_le_N hN hV heps))

/-- Monotonicity of `noReplBatchSizeLower N V eps` with respect to the variance bound `V ≥ 0`
for `1 ≤ N` and `0 ≤ eps`. -/
theorem noReplBatchSizeLower_mono_var {N : ℕ} (hN : 1 ≤ N) {V₁ V₂ eps : ℝ}
    (hV₁ : 0 ≤ V₁) (hV : V₁ ≤ V₂) (heps : 0 ≤ eps) :
    noReplBatchSizeLower N V₁ eps ≤ noReplBatchSizeLower N V₂ eps := by
  have hV₂ : 0 ≤ V₂ := hV₁.trans hV
  rcases eq_or_lt_of_le hV₁ with rfl | hV₁_pos
  · simp [noReplBatchSizeLower_nonneg N hV₂ heps]
  · have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hV₂_pos : 0 < V₂ := hV₁_pos.trans_le hV
    have hd₁ : 0 < ((N : ℝ) - 1) * eps + V₁ := by positivity
    have hd₂ : 0 < ((N : ℝ) - 1) * eps + V₂ := by positivity
    rw [noReplBatchSizeLower_def, noReplBatchSizeLower_def, div_le_div_iff₀ hd₁ hd₂]
    have hdiff : (N : ℝ) * V₂ * (((N : ℝ) - 1) * eps + V₁) -
        (N : ℝ) * V₁ * (((N : ℝ) - 1) * eps + V₂) =
        (N : ℝ) * ((N : ℝ) - 1) * eps * (V₂ - V₁) := by ring
    have hnonneg : 0 ≤ (N : ℝ) * ((N : ℝ) - 1) * eps * (V₂ - V₁) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hV)
    linarith

/-- Variance bound from an upper bound on component gradient variance: if `2 ≤ N`, `0 < eps`,
`componentGradVar N f x ≤ C`, and `noReplBatchSizeNat N C eps ≤ N_S ≤ N`, then
`noReplBatchVariance N f N_S x ≤ eps`. -/
theorem noReplBatchVariance_le_of_le_var
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N N_S : ℕ} (hN : 2 ≤ N) (hNS : N_S ≤ N)
    (f : Fin N → E → ℝ) (x : E) {C eps : ℝ} (hC : componentGradVar N f x ≤ C)
    (heps : 0 < eps) (hb : noReplBatchSizeNat N C eps ≤ N_S) :
    noReplBatchVariance N f N_S x ≤ eps := by
  have hNS1 : 1 ≤ N_S := (one_le_noReplBatchSizeNat N C eps).trans hb
  have hlow_le : noReplBatchSizeLower N (componentGradVar N f x) eps ≤ (N_S : ℝ) :=
    (noReplBatchSizeLower_mono_var (by omega) (componentGradVar_nonneg N f x) hC heps.le).trans
      ((le_noReplBatchSizeNat N C eps).trans (Nat.cast_le.mpr hb))
  exact (abss_iff_noReplBatchVariance_le hN hNS1 hNS f x heps).mp hlow_le

/-- Characterization of when the integer batch size `noReplBatchSizeNat N V eps` is strictly less
than `N` for `2 ≤ N`, `0 ≤ V`, and `0 < eps`: namely `V ≤ ((N : ℝ) - 1) ^ 2 * eps`. -/
theorem noReplBatchSizeNat_lt_N_iff {N : ℕ} (hN : 2 ≤ N) {V eps : ℝ}
    (hV : 0 ≤ V) (heps : 0 < eps) :
    noReplBatchSizeNat N V eps < N ↔ V ≤ ((N : ℝ) - 1) ^ 2 * eps := by
  have h1N : 1 < N := by omega
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hden_pos : 0 < ((N : ℝ) - 1) * eps + V := by positivity
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [noReplBatchSizeNat_def, max_lt_iff, and_iff_right h1N, Nat.lt_iff_le_pred (by omega),
    Nat.ceil_le, hcast, noReplBatchSizeLower_def, div_le_iff₀ hden_pos]
  have hid : ((N : ℝ) - 1) * (((N : ℝ) - 1) * eps + V) - (N : ℝ) * V =
      ((N : ℝ) - 1) ^ 2 * eps - V := by ring
  constructor <;> intro h <;> linarith

/-- Asymptotic saturation of `noReplBatchSizeLower N V` as the variance tolerance `eps → 0⁺`: for
`2 ≤ N` and `0 < V`, `noReplBatchSizeLower N V eps` converges to `N`. -/
theorem tendsto_noReplBatchSizeLower_nhdsWithin_zero {N : ℕ} (hN : 2 ≤ N) {V : ℝ}
    (hV : 0 < V) :
    Tendsto (noReplBatchSizeLower N V) (𝓝[>] 0) (𝓝 (N : ℝ)) := by
  have hN1_nn : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  let c : ℝ := (N : ℝ) * ((N : ℝ) - 1) / V
  have hlow : ∀ᶠ eps in 𝓝[>] (0 : ℝ), (N : ℝ) - c * eps ≤ noReplBatchSizeLower N V eps := by
    refine eventually_mem_nhdsWithin.mono fun eps heps ↦ ?_
    have heps_pos : 0 < eps := heps
    have hden_pos : 0 < ((N : ℝ) - 1) * eps + V := by positivity
    have hV_le : V ≤ ((N : ℝ) - 1) * eps + V := by nlinarith
    rw [noReplBatchSizeLower_def, sub_le_iff_le_add]
    have hdiff : (N : ℝ) - (N : ℝ) * V / (((N : ℝ) - 1) * eps + V) =
        (N : ℝ) * ((N : ℝ) - 1) * eps / (((N : ℝ) - 1) * eps + V) := by
      field_simp [hden_pos.ne']
      ring
    have hbound : (N : ℝ) * ((N : ℝ) - 1) * eps / (((N : ℝ) - 1) * eps + V) ≤ c * eps := by
      have h1 : (N : ℝ) * ((N : ℝ) - 1) * eps / (((N : ℝ) - 1) * eps + V) ≤
          (N : ℝ) * ((N : ℝ) - 1) * eps / V :=
        div_le_div_of_nonneg_left (by positivity) hV hV_le
      have h2 : (N : ℝ) * ((N : ℝ) - 1) * eps / V = c * eps := by
        dsimp [c]; ring
      exact h1.trans_eq h2
    linarith
  have hhigh : ∀ᶠ eps in 𝓝[>] (0 : ℝ), noReplBatchSizeLower N V eps ≤ (N : ℝ) :=
    eventually_mem_nhdsWithin.mono fun _ heps ↦ (noReplBatchSizeLower_lt_N hN hV.le heps).le
  have htend_low : Tendsto (fun eps : ℝ ↦ (N : ℝ) - c * eps) (𝓝[>] 0) (𝓝 (N : ℝ)) := by
    have hlim : Tendsto (fun eps : ℝ ↦ (N : ℝ) - c * eps) (𝓝 0) (𝓝 ((N : ℝ) - c * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_id)
    simpa using hlim.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_low tendsto_const_nhds hlow hhigh

end VarianceBoundAndSaturation

/-! ### Comparison with replacement batch sizes -/

section ReplacementComparison

/-- Rational (Möbius) relation expressing `noReplBatchSizeLower N V eps` in terms of the
with-replacement lower bound `replBatchSizeLower V eps` for `eps ≠ 0`. -/
theorem noReplBatchSizeLower_eq_mobius (N : ℕ) (V : ℝ) {eps : ℝ} (heps : eps ≠ 0) :
    noReplBatchSizeLower N V eps =
      (N : ℝ) * replBatchSizeLower V eps / (((N : ℝ) - 1) + replBatchSizeLower V eps) := by
  rw [noReplBatchSizeLower_def, replBatchSizeLower_def]
  have hden : ((N : ℝ) - 1) + V / eps = (((N : ℝ) - 1) * eps + V) / eps := by
    field_simp [heps]
  have hnum : (N : ℝ) * (V / eps) = ((N : ℝ) * V) / eps := by ring
  rw [hden, hnum, div_div_div_cancel_right₀ heps]

/-- Strict domination `noReplBatchSizeLower N V eps < replBatchSizeLower V eps` whenever `2 ≤ N`
and `0 < eps < V`. -/
theorem noReplBatchSizeLower_lt_replBatchSizeLower {N : ℕ} (hN : 2 ≤ N) {V eps : ℝ}
    (heps : 0 < eps) (hlt : eps < V) :
    noReplBatchSizeLower N V eps < replBatchSizeLower V eps := by
  have hV : 0 < V := heps.trans hlt
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hden_pos : 0 < ((N : ℝ) - 1) * eps + V := by positivity
  rw [noReplBatchSizeLower_def, replBatchSizeLower_def, div_lt_div_iff₀ hden_pos heps]
  have hdiff : V * (((N : ℝ) - 1) * eps + V) - (N : ℝ) * V * eps = V * (V - eps) := by ring
  have hpos : 0 < V * (V - eps) := mul_pos hV (sub_pos.mpr hlt)
  linarith

/-- Strict domination `noReplBatchSizeLower N V eps < min (N : ℝ) (replBatchSizeLower V eps)`
whenever `2 ≤ N` and `0 < eps < V`. -/
theorem noReplBatchSizeLower_lt_min {N : ℕ} (hN : 2 ≤ N) {V eps : ℝ}
    (heps : 0 < eps) (hlt : eps < V) :
    noReplBatchSizeLower N V eps < min (N : ℝ) (replBatchSizeLower V eps) :=
  lt_min (noReplBatchSizeLower_lt_N hN (heps.trans hlt).le heps)
    (noReplBatchSizeLower_lt_replBatchSizeLower hN heps hlt)

/-- For all `2 ≤ N`, `0 ≤ V`, and `0 < eps`, the integer without-replacement batch size satisfies
`noReplBatchSizeNat N V eps ≤ min N (replBatchSizeNat V eps)`. -/
theorem noReplBatchSizeNat_le_min_replBatchSizeNat {N : ℕ} (hN : 2 ≤ N) {V eps : ℝ}
    (hV : 0 ≤ V) (heps : 0 < eps) :
    noReplBatchSizeNat N V eps ≤ min N (replBatchSizeNat V eps) := by
  refine le_min (noReplBatchSizeNat_le_N (by omega) hV heps.le) ?_
  rcases le_or_gt V eps with hle | hlt
  · have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hden_pos : 0 < ((N : ℝ) - 1) * eps + V := by positivity
    have hle1 : noReplBatchSizeLower N V eps ≤ 1 := by
      rw [noReplBatchSizeLower_def, div_le_one hden_pos]
      have hdiff : ((N : ℝ) - 1) * eps + V - (N : ℝ) * V =
          ((N : ℝ) - 1) * (eps - V) := by ring
      have hmul_nn : 0 ≤ ((N : ℝ) - 1) * (eps - V) :=
        mul_nonneg hN1_pos.le (sub_nonneg.mpr hle)
      linarith
    have hceil1 : ⌈noReplBatchSizeLower N V eps⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using hle1)
    have hnat1 : noReplBatchSizeNat N V eps = 1 := by
      rw [noReplBatchSizeNat_def]
      exact max_eq_left hceil1
    rw [hnat1]
    exact one_le_replBatchSizeNat V eps
  · rw [noReplBatchSizeNat_def, replBatchSizeNat_def]
    exact max_le_max_left 1
      (Nat.ceil_mono (noReplBatchSizeLower_lt_replBatchSizeLower hN heps hlt).le)

/-- When the with-replacement integer batch size exceeds `N` (`N < replBatchSizeNat V eps`) and
`V ≤ ((N : ℝ) - 1) ^ 2 * eps`, `noReplBatchSizeNat N V eps` is strictly smaller than
`min N (replBatchSizeNat V eps)`. -/
theorem noReplBatchSizeNat_lt_min_of_gt {N : ℕ} (hN : 2 ≤ N) {V eps : ℝ}
    (hV : 0 ≤ V) (heps : 0 < eps) (hle : V ≤ ((N : ℝ) - 1) ^ 2 * eps)
    (hgt : N < replBatchSizeNat V eps) :
    noReplBatchSizeNat N V eps < min N (replBatchSizeNat V eps) := by
  have hltN : noReplBatchSizeNat N V eps < N :=
    (noReplBatchSizeNat_lt_N_iff hN hV heps).mpr hle
  exact lt_min hltN (hltN.trans hgt)

end ReplacementComparison

/-! ### Monotonicity, derivatives, concavity, and smoother batch-size growth -/

section SmoothnessAndConcavity

/-- For `0 < V`, `replBatchSizeLower V` is strictly antitone on `Set.Ioi (0 : ℝ)`. -/
theorem strictAntiOn_replBatchSizeLower {V : ℝ} (hV : 0 < V) :
    StrictAntiOn (replBatchSizeLower V) (Set.Ioi (0 : ℝ)) := by
  intro eps₁ heps₁ _ _ hlt
  exact div_lt_div_of_pos_left hV heps₁ hlt

/-- For `2 ≤ N` and `0 < V`, `noReplBatchSizeLower N V` is strictly antitone on `Set.Ioi (0 : ℝ)`.
-/
theorem strictAntiOn_noReplBatchSizeLower {N : ℕ} (hN : 2 ≤ N) {V : ℝ} (hV : 0 < V) :
    StrictAntiOn (noReplBatchSizeLower N V) (Set.Ioi (0 : ℝ)) := by
  intro eps₁ heps₁ eps₂ _ hlt
  have hNV : 0 < (N : ℝ) * V := mul_pos (Nat.cast_pos.mpr (by omega)) hV
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have heps₁_pos : 0 < eps₁ := heps₁
  have hden₁ : 0 < ((N : ℝ) - 1) * eps₁ + V := by positivity
  have hden_lt : ((N : ℝ) - 1) * eps₁ + V < ((N : ℝ) - 1) * eps₂ + V :=
    add_lt_add_left (mul_lt_mul_of_pos_left hlt hN1) V
  exact div_lt_div_of_pos_left hNV hden₁ hden_lt

/-- Derivative of `replBatchSizeLower V` at any `eps > 0`. -/
theorem hasDerivAt_replBatchSizeLower (V : ℝ) {eps : ℝ} (heps : 0 < eps) :
    HasDerivAt (replBatchSizeLower V) (-V / eps ^ 2) eps := by
  have hid : HasDerivAt (fun x : ℝ ↦ x) 1 eps := hasDerivAt_id eps
  have hdiv := (hasDerivAt_const eps V).fun_div hid heps.ne'
  have hval : (0 * eps - V * 1) / eps ^ 2 = -V / eps ^ 2 := by ring
  rwa [hval] at hdiv

/-- Derivative of `noReplBatchSizeLower N V` at any `eps > 0` for `2 ≤ N` and `0 ≤ V`. -/
theorem hasDerivAt_noReplBatchSizeLower {N : ℕ} (hN : 2 ≤ N) {V eps : ℝ}
    (hV : 0 ≤ V) (heps : 0 < eps) :
    HasDerivAt (noReplBatchSizeLower N V)
      (-(N : ℝ) * ((N : ℝ) - 1) * V / (((N : ℝ) - 1) * eps + V) ^ 2) eps := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hden_pos : 0 < ((N : ℝ) - 1) * eps + V := by positivity
  have hid : HasDerivAt (fun x : ℝ ↦ x) 1 eps := hasDerivAt_id eps
  have hden_deriv : HasDerivAt (fun x : ℝ ↦ ((N : ℝ) - 1) * x + V) ((N : ℝ) - 1) eps := by
    have h := (hid.const_mul ((N : ℝ) - 1)).add_const V
    rwa [mul_one] at h
  have hdiv := (hasDerivAt_const eps ((N : ℝ) * V)).fun_div hden_deriv hden_pos.ne'
  have hval : (0 * (((N : ℝ) - 1) * eps + V) - (N : ℝ) * V * ((N : ℝ) - 1)) /
      (((N : ℝ) - 1) * eps + V) ^ 2 =
      -(N : ℝ) * ((N : ℝ) - 1) * V / (((N : ℝ) - 1) * eps + V) ^ 2 := by ring
  rwa [hval] at hdiv

/-- Strictly smaller derivative magnitude for without-replacement batch-size selection compared to
with-replacement selection across `0 < eps ≤ 2 * V` whenever `2 ≤ N`. -/
theorem abs_deriv_noReplBatchSizeLower_lt {N : ℕ} (hN : 2 ≤ N) {V eps : ℝ}
    (heps : 0 < eps) (hle : eps ≤ 2 * V) :
    |deriv (noReplBatchSizeLower N V) eps| < |deriv (replBatchSizeLower V) eps| := by
  have hV : 0 < V := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hden_pos : 0 < ((N : ℝ) - 1) * eps + V := by positivity
  rw [(hasDerivAt_noReplBatchSizeLower hN hV.le heps).deriv,
    (hasDerivAt_replBatchSizeLower V heps).deriv]
  have hnum_pos : 0 ≤ (N : ℝ) * ((N : ℝ) - 1) * V := by positivity
  have habs1 : |-(N : ℝ) * ((N : ℝ) - 1) * V / (((N : ℝ) - 1) * eps + V) ^ 2| =
      (N : ℝ) * ((N : ℝ) - 1) * V / (((N : ℝ) - 1) * eps + V) ^ 2 := by
    rw [abs_div, abs_of_nonpos (by linarith), abs_of_pos (sq_pos_of_pos hden_pos)]
    ring
  have habs2 : |-V / eps ^ 2| = V / eps ^ 2 := by
    rw [abs_div, abs_neg, abs_of_pos hV, abs_of_pos (sq_pos_of_pos heps)]
  rw [habs1, habs2, div_lt_div_iff₀ (sq_pos_of_pos hden_pos) (sq_pos_of_pos heps)]
  have hid : V * (((N : ℝ) - 1) * eps + V) ^ 2 -
      (N : ℝ) * ((N : ℝ) - 1) * V * eps ^ 2 =
      V * (V ^ 2 + ((N : ℝ) - 1) * eps * (2 * V - eps)) := by ring
  have hpos : 0 < V * (V ^ 2 + ((N : ℝ) - 1) * eps * (2 * V - eps)) :=
    mul_pos hV (add_pos_of_pos_of_nonneg (sq_pos_of_pos hV)
      (mul_nonneg (mul_nonneg hN1_pos.le heps.le) (sub_nonneg.mpr hle)))
  linarith

/-- Strictly smaller derivative magnitude for without-replacement batch-size selection compared to
with-replacement selection under the large-batch regime `((N : ℝ) - 1) * eps ≤ V` for `2 ≤ N` and
`0 < eps`. -/
theorem abs_deriv_noReplBatchSizeLower_lt_of_mul_le {N : ℕ} (hN : 2 ≤ N) {V eps : ℝ}
    (heps : 0 < eps) (hmul : ((N : ℝ) - 1) * eps ≤ V) :
    |deriv (noReplBatchSizeLower N V) eps| < |deriv (replBatchSizeLower V) eps| := by
  have h1N : (1 : ℝ) ≤ (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have heps_le : eps ≤ 2 * V := by nlinarith
  exact abs_deriv_noReplBatchSizeLower_lt hN heps heps_le

/-- Inverse-tolerance growth curve `t ↦ (N : ℝ) * V * t / (((N : ℝ) - 1) + V * t)` (`t = eps⁻¹`)
for adaptive batch-size selection without replacement. -/
noncomputable def noReplGrowthCurve (N : ℕ) (V t : ℝ) : ℝ :=
  (N : ℝ) * V * t / (((N : ℝ) - 1) + V * t)

/-- Definitional expansion of `noReplGrowthCurve`. -/
theorem noReplGrowthCurve_def (N : ℕ) (V t : ℝ) :
    noReplGrowthCurve N V t = (N : ℝ) * V * t / (((N : ℝ) - 1) + V * t) :=
  rfl

/-- For population size `N = 0`, `noReplGrowthCurve` equals `0`. -/
@[simp]
theorem noReplGrowthCurve_zero_pop (V t : ℝ) :
    noReplGrowthCurve 0 V t = 0 := by
  simp [noReplGrowthCurve_def]

/-- For zero variance bound `V = 0`, `noReplGrowthCurve` equals `0`. -/
@[simp]
theorem noReplGrowthCurve_zero_var (N : ℕ) (t : ℝ) :
    noReplGrowthCurve N 0 t = 0 := by
  simp [noReplGrowthCurve_def]

/-- At inverse tolerance `t = 0`, `noReplGrowthCurve` equals `0`. -/
@[simp]
theorem noReplGrowthCurve_zero (N : ℕ) (V : ℝ) :
    noReplGrowthCurve N V 0 = 0 := by
  simp [noReplGrowthCurve_def]

/-- Inverse-tolerance growth curve `t ↦ V * t` (`t = eps⁻¹`) for batch-size selection with
replacement. -/
noncomputable def replGrowthCurve (V t : ℝ) : ℝ :=
  V * t

/-- Definitional expansion of `replGrowthCurve`. -/
theorem replGrowthCurve_def (V t : ℝ) :
    replGrowthCurve V t = V * t :=
  rfl

/-- For zero variance bound `V = 0`, `replGrowthCurve` equals `0`. -/
@[simp]
theorem replGrowthCurve_zero_var (t : ℝ) :
    replGrowthCurve 0 t = 0 := by
  simp [replGrowthCurve_def]

/-- At inverse tolerance `t = 0`, `replGrowthCurve` equals `0`. -/
@[simp]
theorem replGrowthCurve_zero (V : ℝ) :
    replGrowthCurve V 0 = 0 := by
  simp [replGrowthCurve_def]

/-- Reparameterization `noReplBatchSizeLower N V eps = noReplGrowthCurve N V eps⁻¹` for `eps ≠ 0`.
-/
theorem noReplBatchSizeLower_eq_growthCurve (N : ℕ) (V : ℝ) {eps : ℝ} (heps : eps ≠ 0) :
    noReplBatchSizeLower N V eps = noReplGrowthCurve N V eps⁻¹ := by
  rw [noReplBatchSizeLower_def, noReplGrowthCurve_def]
  field_simp [heps]

/-- Reparameterization `replBatchSizeLower V eps = replGrowthCurve V eps⁻¹`. -/
theorem replBatchSizeLower_eq_growthCurve (V eps : ℝ) :
    replBatchSizeLower V eps = replGrowthCurve V eps⁻¹ := by
  rw [replBatchSizeLower_def, replGrowthCurve_def, div_eq_mul_inv]

/-- Strict monotonicity of `noReplGrowthCurve N V` on `Set.Ici (0 : ℝ)` for `2 ≤ N` and `0 < V`. -/
theorem strictMonoOn_noReplGrowthCurve {N : ℕ} (hN : 2 ≤ N) {V : ℝ} (hV : 0 < V) :
    StrictMonoOn (noReplGrowthCurve N V) (Set.Ici (0 : ℝ)) := by
  intro t₁ ht₁ t₂ _ hlt
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have ht₁_nn : 0 ≤ t₁ := ht₁
  have ht₂_nn : 0 ≤ t₂ := ht₁_nn.trans hlt.le
  have hden₁ : 0 < ((N : ℝ) - 1) + V * t₁ := by positivity
  have hden₂ : 0 < ((N : ℝ) - 1) + V * t₂ := by positivity
  rw [noReplGrowthCurve_def, noReplGrowthCurve_def, div_lt_div_iff₀ hden₁ hden₂]
  have hdiff : (N : ℝ) * V * t₂ * (((N : ℝ) - 1) + V * t₁) -
      (N : ℝ) * V * t₁ * (((N : ℝ) - 1) + V * t₂) =
      (N : ℝ) * ((N : ℝ) - 1) * V * (t₂ - t₁) := by ring
  have hpos : 0 < (N : ℝ) * ((N : ℝ) - 1) * V * (t₂ - t₁) :=
    mul_pos (mul_pos (mul_pos hN_pos hN1_pos) hV) (sub_pos.mpr hlt)
  linarith

private lemma hasDerivAt_affine (a b x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ a + b * y) b x := by
  have hid : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
  have h := (hid.const_mul b).const_add a
  rwa [mul_one] at h

/-- Derivative of `noReplGrowthCurve N V` at any `t ≥ 0` for `2 ≤ N` and `0 ≤ V`. -/
theorem hasDerivAt_noReplGrowthCurve {N : ℕ} (hN : 2 ≤ N) {V : ℝ} (hV : 0 ≤ V)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (noReplGrowthCurve N V)
      ((N : ℝ) * ((N : ℝ) - 1) * V / (((N : ℝ) - 1) + V * t) ^ 2) t := by
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hden_pos : 0 < ((N : ℝ) - 1) + V * t := by positivity
  have hnum : HasDerivAt (fun x : ℝ ↦ (N : ℝ) * V * x) ((N : ℝ) * V) t := by
    have h := (hasDerivAt_id t).const_mul ((N : ℝ) * V)
    rwa [mul_one] at h
  have hdiv := hnum.fun_div (hasDerivAt_affine ((N : ℝ) - 1) V t) hden_pos.ne'
  have hval : ((N : ℝ) * V * (((N : ℝ) - 1) + V * t) - (N : ℝ) * V * t * V) /
      (((N : ℝ) - 1) + V * t) ^ 2 =
      (N : ℝ) * ((N : ℝ) - 1) * V / (((N : ℝ) - 1) + V * t) ^ 2 := by ring
  rwa [hval] at hdiv

/-- Strict concavity of `noReplGrowthCurve N V` on `Set.Ioi (0 : ℝ)` for `2 ≤ N` and `0 < V`,
established via its strictly negative second derivative. -/
theorem strictConcaveOn_noReplGrowthCurve {N : ℕ} (hN : 2 ≤ N) {V : ℝ} (hV : 0 < V) :
    StrictConcaveOn ℝ (Set.Ioi (0 : ℝ)) (noReplGrowthCurve N V) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hcont : ContinuousOn (noReplGrowthCurve N V) (Set.Ioi (0 : ℝ)) :=
    fun t ht ↦ (hasDerivAt_noReplGrowthCurve hN hV.le ht.le).continuousAt.continuousWithinAt
  refine strictConcaveOn_of_deriv2_neg' (convex_Ioi (0 : ℝ)) hcont fun t ht ↦ ?_
  have ht_pos : 0 < t := ht
  have hden_pos : 0 < ((N : ℝ) - 1) + V * t := by positivity
  let g₁ : ℝ → ℝ := fun x ↦ (N : ℝ) * ((N : ℝ) - 1) * V / (((N : ℝ) - 1) + V * x) ^ 2
  have hev : deriv (noReplGrowthCurve N V) =ᶠ[𝓝 t] g₁ :=
    eventually_of_mem (Ioi_mem_nhds ht) fun x hx ↦
      (hasDerivAt_noReplGrowthCurve hN hV.le hx.le).deriv
  have hsq_deriv : HasDerivAt (fun x : ℝ ↦ (((N : ℝ) - 1) + V * x) ^ 2)
      (2 * (((N : ℝ) - 1) + V * t) ^ (2 - 1) * V) t :=
    (hasDerivAt_affine ((N : ℝ) - 1) V t).fun_pow 2
  have hg₁_deriv : HasDerivAt g₁
      (-2 * (N : ℝ) * ((N : ℝ) - 1) * V ^ 2 / (((N : ℝ) - 1) + V * t) ^ 3) t := by
    have hdiv := (hasDerivAt_const t ((N : ℝ) * ((N : ℝ) - 1) * V)).fun_div
      hsq_deriv (pow_ne_zero 2 hden_pos.ne')
    have hval : (0 * (((N : ℝ) - 1) + V * t) ^ 2 -
        (N : ℝ) * ((N : ℝ) - 1) * V * (2 * (((N : ℝ) - 1) + V * t) ^ (2 - 1) * V)) /
        ((((N : ℝ) - 1) + V * t) ^ 2) ^ 2 =
        -2 * (N : ℝ) * ((N : ℝ) - 1) * V ^ 2 / (((N : ℝ) - 1) + V * t) ^ 3 := by
      field_simp [hden_pos.ne']
      ring
    rwa [hval] at hdiv
  have hd2 : deriv (deriv (noReplGrowthCurve N V)) t =
      -2 * (N : ℝ) * ((N : ℝ) - 1) * V ^ 2 / (((N : ℝ) - 1) + V * t) ^ 3 :=
    (hg₁_deriv.congr_of_eventuallyEq hev).deriv
  change deriv (deriv (noReplGrowthCurve N V)) t < 0
  rw [hd2]
  have hpos_num : 0 < 2 * (N : ℝ) * ((N : ℝ) - 1) * V ^ 2 := by positivity
  exact div_neg_of_neg_of_pos (by linarith) (pow_pos hden_pos 3)

/-- Vanishing marginal growth rate `Tendsto (deriv (noReplGrowthCurve N V)) atTop (𝓝 0)` as the
inverse tolerance `t → ∞` for `2 ≤ N` and `0 < V`. -/
theorem tendsto_deriv_noReplGrowthCurve_atTop {N : ℕ} (hN : 2 ≤ N) {V : ℝ} (hV : 0 < V) :
    Tendsto (deriv (noReplGrowthCurve N V)) atTop (𝓝 0) := by
  have hev : deriv (noReplGrowthCurve N V) =ᶠ[atTop]
      fun t : ℝ ↦ (N : ℝ) * ((N : ℝ) - 1) * V / (((N : ℝ) - 1) + V * t) ^ 2 :=
    (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
      (hasDerivAt_noReplGrowthCurve hN hV.le ht).deriv
  have hden : Tendsto (fun t : ℝ ↦ (((N : ℝ) - 1) + V * t) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (tendsto_atTop_add_const_left atTop ((N : ℝ) - 1) (tendsto_id.const_mul_atTop hV))
  exact (tendsto_const_nhds.div_atTop hden).congr' hev.symm

end SmoothnessAndConcavity

/-! ### End-to-end variance-controlled SGD schedule and concrete benchmarks -/

section VarianceControlledSGD

/-- End-to-end variance-controlled SGD schedule theorem: for `2 ≤ N`, component functions
`f : Fin N → E → ℝ` with uniformly bounded component gradient variance `∀ x, componentGradVar N f x
≤ C`, summable positive variance tolerances `ε : ℕ → ℝ`, and without-replacement mini-batches `S k`
of cardinality `#(S k) = noReplBatchSizeNat N C (ε k)`, every batch size satisfies `1 ≤ #(S k) ≤ N`,
every mini-batch gradient estimator is unbiased along the SGD iterates `sgdIter f α S x₀ k`, and
the sequence of batch gradient variances satisfies `HasSummableVarianceControl ε`. -/
theorem noRepl_sgd_abss_satisfies_assumption1
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} (hN : 2 ≤ N) (f : Fin N → E → ℝ) (ε : ℕ → ℝ)
    (hε_pos : ∀ k, 0 < ε k) (hε_sum : Summable ε)
    {C : ℝ} (hC : ∀ x, componentGradVar N f x ≤ C)
    (α : ℕ → ℝ) (x₀ : E) (S : ℕ → Finset (Fin N))
    (hS : ∀ k, #(S k) = noReplBatchSizeNat N C (ε k)) :
    (∀ k, 1 ≤ #(S k) ∧ #(S k) ≤ N) ∧
    (∀ k, ∫ B, batchGrad f B (sgdIter f α S x₀ k) ∂noReplMeasure N (#(S k)) =
      fullGrad N f (sgdIter f α S x₀ k)) ∧
    HasSummableVarianceControl ε
      (fun k ↦ noReplBatchVariance N f (#(S k)) (sgdIter f α S x₀ k)) := by
  have hC_nn : 0 ≤ C := (componentGradVar_nonneg N f 0).trans (hC 0)
  have hbounds : ∀ k, 1 ≤ #(S k) ∧ #(S k) ≤ N := fun k ↦ by
    rw [hS k]
    exact ⟨one_le_noReplBatchSizeNat N C (ε k),
      noReplBatchSizeNat_le_N (by omega) hC_nn (hε_pos k).le⟩
  refine ⟨hbounds, fun k ↦ ?_, ?_⟩
  · exact prop2_integral (hbounds k).1 (hbounds k).2 f (sgdIter f α S x₀ k)
  · rw [hasSummableVarianceControl_iff]
    refine ⟨hε_sum, fun k ↦ (hε_pos k).le, fun k ↦ ?_⟩
    exact noReplBatchVariance_le_of_le_var hN (hbounds k).2 f (sgdIter f α S x₀ k)
      (hC _) (hε_pos k) (hS k).symm.le

/-- Under the hypotheses of `noRepl_sgd_abss_satisfies_assumption1`, the without-replacement batch
gradient variance along the SGD iterates converges to `0` as `k → ∞`. -/
theorem noRepl_sgd_abss_var_tendsto_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} (hN : 2 ≤ N) (f : Fin N → E → ℝ) (ε : ℕ → ℝ)
    (hε_pos : ∀ k, 0 < ε k) (hε_sum : Summable ε)
    {C : ℝ} (hC : ∀ x, componentGradVar N f x ≤ C)
    (α : ℕ → ℝ) (x₀ : E) (S : ℕ → Finset (Fin N))
    (hS : ∀ k, #(S k) = noReplBatchSizeNat N C (ε k)) :
    Tendsto (fun k ↦ noReplBatchVariance N f (#(S k)) (sgdIter f α S x₀ k)) atTop (𝓝 0) :=
  (noRepl_sgd_abss_satisfies_assumption1 hN f ε hε_pos hε_sum hC α x₀ S hS).2.2.var_tendsto_zero
    fun k ↦ noReplBatchVariance_nonneg N f (#(S k)) (sgdIter f α S x₀ k)

/-- Intended-domain numerical regime benchmark with `N = 30000`, variance bound `C = 10`, and
geometric tolerance schedule `ε k = 10 * (1 / 2) ^ k`: verifies summability of `ε`, bounds `1 ≤
noReplBatchSizeNat 30000 10 (ε k) ≤ 30000`, global domination by `min 30000 (replBatchSizeNat 10
(ε k))`, strict domination for `k ≥ 19` (on the continuous lower bound for all `k ≥ 19` and on the
integer batch size throughout `19 ≤ k ≤ 29`), and convergence `noReplBatchSizeLower 30000 10 (ε k)
→ 30000`. -/
theorem benchmark_regime_N30000_C10 :
    let ε : ℕ → ℝ := fun k ↦ 10 * (1 / 2 : ℝ) ^ k
    Summable ε ∧
    (∀ k, 1 ≤ noReplBatchSizeNat 30000 10 (ε k) ∧
      noReplBatchSizeNat 30000 10 (ε k) ≤ 30000) ∧
    (∀ k, noReplBatchSizeNat 30000 10 (ε k) ≤
      min 30000 (replBatchSizeNat 10 (ε k))) ∧
    (∀ k, 19 ≤ k →
      noReplBatchSizeLower 30000 10 (ε k) <
        min (30000 : ℝ) (replBatchSizeLower 10 (ε k))) ∧
    (∀ k, 19 ≤ k → k ≤ 29 →
      noReplBatchSizeNat 30000 10 (ε k) <
        min 30000 (replBatchSizeNat 10 (ε k))) ∧
    Tendsto (fun k ↦ noReplBatchSizeLower 30000 10 (ε k)) atTop (𝓝 (30000 : ℝ)) := by
  intro ε
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by dsimp [ε]; positivity
  have hε_sum : Summable ε :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left 10
  have hinv_pow : ∀ k : ℕ, (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k = 1 := fun k ↦ by
    rw [← mul_pow]
    norm_num
  have hrepl_eq : ∀ k, replBatchSizeLower 10 (ε k) = (2 : ℝ) ^ k := fun k ↦ by
    rw [replBatchSizeLower_def]
    dsimp [ε]
    refine (div_eq_iff (by positivity)).mpr ?_
    calc (10 : ℝ) = 10 * ((1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k) := by rw [hinv_pow k, mul_one]
      _ = (2 : ℝ) ^ k * (10 * (1 / 2 : ℝ) ^ k) := by ring
  refine ⟨hε_sum, fun k ↦ ⟨one_le_noReplBatchSizeNat 30000 10 (ε k),
      noReplBatchSizeNat_le_N (by omega) (by norm_num) (hε_pos k).le⟩,
    fun k ↦ noReplBatchSizeNat_le_min_replBatchSizeNat (by omega) (by norm_num) (hε_pos k),
    fun k hk ↦ ?_, fun k hk19 hk29 ↦ ?_, ?_⟩
  · have hltN : noReplBatchSizeLower 30000 10 (ε k) < (30000 : ℝ) :=
      noReplBatchSizeLower_lt_N (by omega) (by norm_num) (hε_pos k)
    have hpow : (30000 : ℝ) < (2 : ℝ) ^ k := by
      have h19 : (30000 : ℝ) < (2 : ℝ) ^ 19 := by norm_num
      have hle_pow : (2 : ℝ) ^ 19 ≤ (2 : ℝ) ^ k :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
      linarith
    exact lt_min hltN (hltN.trans (hpow.trans_eq (hrepl_eq k).symm))
  · have hpow_gt : (30000 : ℝ) < (2 : ℝ) ^ k := by
      have h19 : (30000 : ℝ) < (2 : ℝ) ^ 19 := by norm_num
      have hle_pow : (2 : ℝ) ^ 19 ≤ (2 : ℝ) ^ k :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk19
      linarith
    have hgt_nat : 30000 < replBatchSizeNat 10 (ε k) := by
      have hlt_real : (30000 : ℝ) < (replBatchSizeNat 10 (ε k) : ℝ) :=
        hpow_gt.trans_eq (hrepl_eq k).symm |>.trans_le (le_replBatchSizeNat 10 (ε k))
      exact Nat.cast_lt.mp hlt_real
    have hpow_le : (2 : ℝ) ^ k ≤ ((30000 : ℝ) - 1) ^ 2 := by
      have hle_pow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ 29 :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk29
      have h29 : (2 : ℝ) ^ 29 ≤ ((30000 : ℝ) - 1) ^ 2 := by norm_num
      exact hle_pow.trans h29
    have hle_var : (10 : ℝ) ≤ ((30000 : ℝ) - 1) ^ 2 * ε k := by
      have hmul : (10 : ℝ) = (2 : ℝ) ^ k * ε k := by
        dsimp [ε]
        calc (10 : ℝ) = 10 * ((1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k) := by rw [hinv_pow k, mul_one]
          _ = (2 : ℝ) ^ k * (10 * (1 / 2 : ℝ) ^ k) := by ring
      rw [hmul]
      exact mul_le_mul_of_nonneg_right hpow_le (hε_pos k).le
    exact noReplBatchSizeNat_lt_min_of_gt (by omega) (by norm_num) (hε_pos k) hle_var hgt_nat
  · have htend0 : Tendsto ε atTop (𝓝 0) := by
      have hp : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa [ε] using hp.const_mul 10
    have htend_within : Tendsto ε atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨htend0, Eventually.of_forall hε_pos⟩
    exact (tendsto_noReplBatchSizeLower_nhdsWithin_zero (by omega : 2 ≤ 30000)
      (by norm_num : (0 : ℝ) < 10)).comp htend_within

private noncomputable def quadCenter2D : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (2 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  | 1 => EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  | 2 => (-2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

private noncomputable def quadComp2D (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ‖x - quadCenter2D i‖ ^ 2

private lemma hasGradientAt_quadComp2D (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (quadComp2D i) (x - quadCenter2D i) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y - quadCenter2D i)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x :=
    (hasFDerivAt_id x).sub_const (quadCenter2D i)
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - quadCenter2D i‖ ^ 2)
      (2 • (innerSL ℝ (x - quadCenter2D i)).comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) x :=
    hsub.norm_sq
  have hscaled := hnorm.const_mul (1 / 2 : ℝ)
  have hdual : (1 / 2 : ℝ) • (2 • (innerSL ℝ (x - quadCenter2D i)).comp
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) =
      toDual ℝ (EuclideanSpace ℝ (Fin 2)) (x - quadCenter2D i) := by
    ext y
    simp
  rwa [hdual] at hscaled

private lemma quadCenter2D_injective : Function.Injective quadCenter2D := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [quadCenter2D, PiLp.ext_iff] at hij ⊢ <;> norm_num at hij

private lemma quadComp2D_ne {i j : Fin 3} (hij : i ≠ j) :
    quadComp2D i ≠ quadComp2D j := by
  intro h
  have hg := congrArg (fun g ↦ gradient g 0) h
  rw [(hasGradientAt_quadComp2D i 0).gradient, (hasGradientAt_quadComp2D j 0).gradient,
    zero_sub, zero_sub, neg_inj] at hg
  exact hij (quadCenter2D_injective hg)

private lemma quadCenter2D_sum_zero :
    ∑ i : Fin 3, quadCenter2D i = 0 := by
  rw [Fin.sum_univ_three]
  ext j
  fin_cases j <;> simp [quadCenter2D] <;> norm_num

private lemma quadCenter2D_sum_norm_sq :
    ∑ i : Fin 3, ‖-quadCenter2D i‖ ^ 2 = 12 := by
  rw [Fin.sum_univ_three]
  simp only [norm_neg, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, quadCenter2D,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply]
  norm_num

/-- Non-degenerate 2D finite-sum quadratic optimization witness on `EuclideanSpace ℝ (Fin 2)` with
`N = 3` distinct quadratic components `f 0, f 1, f 2`: verifies differentiability everywhere,
constant component gradient variance `componentGradVar 3 f x = 4`, exact batch variances
`noReplBatchVariance 3 f 2 x = 1 < 2 = replTupleBatchVariance 3 f 2 x < 5 / 2 =
replMultisetBatchVariance 3 f 2 x`, unbiasedness, and `HasSummableVarianceControl` along
`sgdIter`. -/
theorem benchmark_2d_quadratic_sgd_witness :
    ∃ (f : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (ε : ℕ → ℝ) (α : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
      (S : ℕ → Finset (Fin 3)),
      f 0 ≠ f 1 ∧ f 0 ≠ f 2 ∧ f 1 ≠ f 2 ∧
      (∀ i x, DifferentiableAt ℝ (f i) x) ∧
      (∀ x, componentGradVar 3 f x = 4) ∧
      (∀ x, replTupleBatchVariance 3 f 2 x = 2) ∧
      (∀ x, replMultisetBatchVariance 3 f 2 x = 5 / 2) ∧
      (∀ x, noReplBatchVariance 3 f 2 x = 1) ∧
      (∀ x, noReplBatchVariance 3 f 2 x < replTupleBatchVariance 3 f 2 x ∧
        replTupleBatchVariance 3 f 2 x < replMultisetBatchVariance 3 f 2 x) ∧
      (∀ k, 0 < ε k) ∧ Summable ε ∧
      (∀ k, #(S k) = noReplBatchSizeNat 3 4 (ε k) ∧
        1 ≤ #(S k) ∧ #(S k) ≤ 3) ∧
      (∀ k, ∫ B, batchGrad f B (sgdIter f α S x₀ k) ∂noReplMeasure 3 (#(S k)) =
        fullGrad 3 f (sgdIter f α S x₀ k)) ∧
      HasSummableVarianceControl ε
        (fun k ↦ noReplBatchVariance 3 f (#(S k)) (sgdIter f α S x₀ k)) := by
  classical
  let ε : ℕ → ℝ := fun k ↦ 4 * (1 / 2 : ℝ) ^ k
  let α : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let x₀ : EuclideanSpace ℝ (Fin 2) :=
    (3 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
      (4 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let S : ℕ → Finset (Fin 3) := fun k ↦
    if noReplBatchSizeNat 3 4 (ε k) = 1 then {0}
    else if noReplBatchSizeNat 3 4 (ε k) = 2 then {0, 1}
    else Finset.univ
  have hgrad : ∀ i x, gradient (quadComp2D i) x = x - quadCenter2D i :=
    fun i x ↦ (hasGradientAt_quadComp2D i x).gradient
  have hdiff : ∀ i x, DifferentiableAt ℝ (quadComp2D i) x :=
    fun i x ↦ (hasGradientAt_quadComp2D i x).differentiableAt
  have hfull : ∀ x, fullGrad 3 quadComp2D x = x := fun x ↦ by
    rw [fullGrad_def]
    simp_rw [hgrad, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, quadCenter2D_sum_zero, sub_zero, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul]
    norm_num
  have hcomp : ∀ x, componentGradVar 3 quadComp2D x = 4 := fun x ↦ by
    rw [componentGradVar_def]
    simp_rw [hgrad, hfull, sub_sub_cancel_left, quadCenter2D_sum_norm_sq]
    norm_num
  have htup : ∀ x, replTupleBatchVariance 3 quadComp2D 2 x = 2 := fun x ↦ by
    rw [prop1_variance_tuple (by omega) (by omega) quadComp2D x, hcomp x]
    norm_num
  have hmult : ∀ x, replMultisetBatchVariance 3 quadComp2D 2 x = 5 / 2 := fun x ↦ by
    rw [prop1_variance_multiset (by omega) (by omega) quadComp2D x, hcomp x]
    norm_num
  have hno : ∀ x, noReplBatchVariance 3 quadComp2D 2 x = 1 := fun x ↦ by
    rw [prop2_variance (by omega) (by omega) (by omega) quadComp2D x, hcomp x]
    norm_num
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by dsimp [ε]; positivity
  have hε_sum : Summable ε :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left 4
  have hS_card : ∀ k, #(S k) = noReplBatchSizeNat 3 4 (ε k) := fun k ↦ by
    have h1 : 1 ≤ noReplBatchSizeNat 3 4 (ε k) := one_le_noReplBatchSizeNat 3 4 (ε k)
    have h3 : noReplBatchSizeNat 3 4 (ε k) ≤ 3 :=
      noReplBatchSizeNat_le_N (by omega) (by norm_num) (hε_pos k).le
    dsimp [S]
    split_ifs with hb1 hb2
    · rw [hb1, Finset.card_singleton]
    · rw [hb2, Finset.card_pair (by decide)]
    · have hb3 : noReplBatchSizeNat 3 4 (ε k) = 3 := by omega
      rw [hb3, Finset.card_univ, Fintype.card_fin]
  have hsgd := noRepl_sgd_abss_satisfies_assumption1 (by omega : 2 ≤ 3) quadComp2D ε hε_pos
    hε_sum (C := 4) (fun x ↦ (hcomp x).le) α x₀ S hS_card
  refine ⟨quadComp2D, ε, α, x₀, S, quadComp2D_ne (by decide), quadComp2D_ne (by decide),
    quadComp2D_ne (by decide), hdiff, hcomp, htup, hmult, hno,
    fun x ↦ ⟨by rw [hno x, htup x]; norm_num, by rw [htup x, hmult x]; norm_num⟩,
    hε_pos, hε_sum, fun k ↦ ⟨hS_card k, (hsgd.1 k).1, (hsgd.1 k).2⟩, hsgd.2.1, hsgd.2.2⟩

end VarianceControlledSGD

end Papers.arxiv_2506_08758
