module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rustem Islamov, Yarden As, Ilyas Fatkhullin,
   "Safe-EF: Error Feedback for Nonsmooth Constrained Optimization", arXiv:2505.06053 (v1),
   https://arxiv.org/abs/2505.06053v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06053.StochasticSafeEFDynamics

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Measure.Real

/-!
# Repaired Exponential Supermartingale Bound for Stochastic Safe-EF (Theorem F.3)

Formalization of Appendix F, repaired Theorem F.3 of
`arXiv:2505.06053v1`, building on `StochasticSafeEFDynamics`:

1. **Per-step potential and suffix sum**: `stochSafeEFAtilde`, `stochSafeEFVOf` /
   `stochSafeEFV`, `stochSafeEFZOf` / `stochSafeEFZ`, and `stochSafeEFSumOf` / `stochSafeEFSum`
   (with `_def` / `_self` / `_step` API lemmas).
2. **Noise expansion and one-step conditional MGF bound**: `stochSafeEFAtilde_le_noise`,
   `stochSafeEF_one_step_condExp_exp_Z_le_of`, and `stochSafeEF_one_step_condExp_exp_Z_le`.
3. **Backward supermartingale induction (Theorem F.3)**: `stochSafeEF_theorem_stoch_of` and
   `stochSafeEF_theorem_stoch`.

All declarations live in `namespace Papers.arxiv_2505_06053` under standard Lean axioms.

## Source correspondence

From `main.tex` (`arXiv:2505.06053v1`):

- `\label{th:theorem_stoch}` (Appendix F, Theorem F.3, lines 1802–2091, repaired with
  $g(x^t) - g(x^*)$ inside $\widetilde{A}_t$): `stochSafeEFAtilde`, `stochSafeEFVOf`,
  `stochSafeEFV`, `stochSafeEFZOf`, `stochSafeEFZ`, `stochSafeEFSumOf`, `stochSafeEFSum`,
  `stochSafeEF_one_step_condExp_exp_Z_le_of`, `stochSafeEF_one_step_condExp_exp_Z_le`,
  `stochSafeEF_theorem_stoch_of`, `stochSafeEF_theorem_stoch`.

## Formalization Notes

See `README.md#formalization-notes` for Theorem F.3's $\widetilde{A}_t$ bias repair (replacing
$c$ with $g(x^t) - g(x^*)$ inside $A_t$ and deferring the $c/2$ constraint concentration bound to
the joint $1 - 2\beta$ event).
-/

public section

open MeasureTheory Filter Finset BigOperators Optimization
open scoped ENNReal InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2505_06053

/-! ### Exponential supermartingale bound for Theorem F.3 -/

section TheoremF3

/-- Repaired per-step stochastic regret increment $\widetilde{A}_t$ for Theorem F.3
(`th:theorem_stoch`): uses $g(x^t) - g(x^*)$ on $\{t \in \mathcal{N}_{\mathrm{stoch}}\}$. -/
noncomputable def stochSafeEFAtilde {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (n : ℕ) (γ c δ M : ℝ) (f g : Fin n → E → ℝ) (gHat : ℕ → Ω → ℝ)
    (iter : ℕ → Ω → SafeEFState n E) (xStar : E) (t : ℕ) (ω : Ω) : ℝ :=
  (if c < gHat t ω then 2 * γ * (distAverage n g (iter t ω).x - distAverage n g xStar) else 0) +
    (if gHat t ω ≤ c then 2 * γ * (distAverage n f (iter t ω).x - distAverage n f xStar)
      else 0) -
    ‖stochSafeEFVirtualIter γ (iter t ω) - xStar‖ ^ 2 +
    ‖stochSafeEFVirtualIter γ (iter (t + 1) ω) - xStar‖ ^ 2 -
    (12 * Real.sqrt (1 - δ) / δ + 2) * γ ^ 2 * M ^ 2

/-- Definitional unfolding of `stochSafeEFAtilde`. -/
theorem stochSafeEFAtilde_def {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (n : ℕ) (γ c δ M : ℝ) (f g : Fin n → E → ℝ) (gHat : ℕ → Ω → ℝ)
    (iter : ℕ → Ω → SafeEFState n E) (xStar : E) (t : ℕ) (ω : Ω) :
    stochSafeEFAtilde n γ c δ M f g gHat iter xStar t ω =
      (if c < gHat t ω then
          2 * γ * (distAverage n g (iter t ω).x - distAverage n g xStar) else 0) +
        (if gHat t ω ≤ c then
          2 * γ * (distAverage n f (iter t ω).x - distAverage n f xStar) else 0) -
        ‖stochSafeEFVirtualIter γ (iter t ω) - xStar‖ ^ 2 +
        ‖stochSafeEFVirtualIter γ (iter (t + 1) ω) - xStar‖ ^ 2 -
        (12 * Real.sqrt (1 - δ) / δ + 2) * γ ^ 2 * M ^ 2 := by rfl

/-- Parameterized drift weight $v_t^{(k)} = \frac{k \gamma^2 w_t^2 M^2}{n}$ (with $k = 48$ matching
`eq:def_C1` and tight $k = 24$ from the $3/2$ Liu–Zhou–Orabona bound). -/
noncomputable def stochSafeEFVOf (k : ℝ) (n : ℕ) (γ M w : ℝ) : ℝ :=
  k * γ ^ 2 * w ^ 2 * M ^ 2 / (n : ℝ)

/-- Definitional unfolding of `stochSafeEFVOf`. -/
theorem stochSafeEFVOf_def (k : ℝ) (n : ℕ) (γ M w : ℝ) :
    stochSafeEFVOf k n γ M w = k * γ ^ 2 * w ^ 2 * M ^ 2 / (n : ℝ) := by rfl

/-- Auxiliary drift weight $v_t = \frac{48 \gamma^2 w_t^2 M^2}{n}$. -/
noncomputable def stochSafeEFV (n : ℕ) (γ M w : ℝ) : ℝ := stochSafeEFVOf 48 n γ M w

/-- Definitional unfolding of `stochSafeEFV`. -/
theorem stochSafeEFV_def (n : ℕ) (γ M w : ℝ) :
    stochSafeEFV n γ M w = 48 * γ ^ 2 * w ^ 2 * M ^ 2 / (n : ℝ) := by rfl

/-- Weighted and variance-penalized per-step increment
$Z_t^{(k)} = w_t \widetilde{A}_t - v_t^{(k)} \|\widetilde{x}^t - x^*\|^2$. -/
noncomputable def stochSafeEFZOf {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (k : ℝ) (n : ℕ) (γ c δ M : ℝ) (w : ℕ → ℝ) (f g : Fin n → E → ℝ) (gHat : ℕ → Ω → ℝ)
    (iter : ℕ → Ω → SafeEFState n E) (xStar : E) (t : ℕ) (ω : Ω) : ℝ :=
  w t * stochSafeEFAtilde n γ c δ M f g gHat iter xStar t ω -
    stochSafeEFVOf k n γ M (w t) * ‖stochSafeEFVirtualIter γ (iter t ω) - xStar‖ ^ 2

/-- Definitional unfolding of `stochSafeEFZOf`. -/
theorem stochSafeEFZOf_def {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (k : ℝ) (n : ℕ) (γ c δ M : ℝ) (w : ℕ → ℝ) (f g : Fin n → E → ℝ) (gHat : ℕ → Ω → ℝ)
    (iter : ℕ → Ω → SafeEFState n E) (xStar : E) (t : ℕ) (ω : Ω) :
    stochSafeEFZOf k n γ c δ M w f g gHat iter xStar t ω =
      w t * stochSafeEFAtilde n γ c δ M f g gHat iter xStar t ω -
        stochSafeEFVOf k n γ M (w t) * ‖stochSafeEFVirtualIter γ (iter t ω) - xStar‖ ^ 2 := by rfl

/-- Weighted and variance-penalized per-step increment
$Z_t = w_t \widetilde{A}_t - v_t \|\widetilde{x}^t - x^*\|^2$. -/
noncomputable def stochSafeEFZ {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (n : ℕ) (γ c δ M : ℝ) (w : ℕ → ℝ) (f g : Fin n → E → ℝ) (gHat : ℕ → Ω → ℝ)
    (iter : ℕ → Ω → SafeEFState n E) (xStar : E) (t : ℕ) (ω : Ω) : ℝ :=
  stochSafeEFZOf 48 n γ c δ M w f g gHat iter xStar t ω

/-- Definitional unfolding of `stochSafeEFZ`. -/
theorem stochSafeEFZ_def {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (n : ℕ) (γ c δ M : ℝ) (w : ℕ → ℝ) (f g : Fin n → E → ℝ) (gHat : ℕ → Ω → ℝ)
    (iter : ℕ → Ω → SafeEFState n E) (xStar : E) (t : ℕ) (ω : Ω) :
    stochSafeEFZ n γ c δ M w f g gHat iter xStar t ω =
      w t * stochSafeEFAtilde n γ c δ M f g gHat iter xStar t ω -
        stochSafeEFV n γ M (w t) * ‖stochSafeEFVirtualIter γ (iter t ω) - xStar‖ ^ 2 := by rfl

/-- Parameterized suffix sum $S_t^{(k)} = \sum_{l=t}^{T-1} Z_l^{(k)}$. -/
noncomputable def stochSafeEFSumOf {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (k : ℝ) (n : ℕ) (γ c δ M : ℝ) (w : ℕ → ℝ) (f g : Fin n → E → ℝ) (gHat : ℕ → Ω → ℝ)
    (iter : ℕ → Ω → SafeEFState n E) (xStar : E) (t T : ℕ) (ω : Ω) : ℝ :=
  ∑ l ∈ Finset.Ico t T, stochSafeEFZOf k n γ c δ M w f g gHat iter xStar l ω

/-- Definitional unfolding of `stochSafeEFSumOf`. -/
theorem stochSafeEFSumOf_def {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (k : ℝ) (n : ℕ) (γ c δ M : ℝ) (w : ℕ → ℝ) (f g : Fin n → E → ℝ) (gHat : ℕ → Ω → ℝ)
    (iter : ℕ → Ω → SafeEFState n E) (xStar : E) (t T : ℕ) (ω : Ω) :
    stochSafeEFSumOf k n γ c δ M w f g gHat iter xStar t T ω =
      ∑ l ∈ Finset.Ico t T, stochSafeEFZOf k n γ c δ M w f g gHat iter xStar l ω := by rfl

/-- Suffix sum $S_t = \sum_{l=t}^{T-1} Z_l$ for backward supermartingale induction. -/
noncomputable def stochSafeEFSum {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (n : ℕ) (γ c δ M : ℝ) (w : ℕ → ℝ) (f g : Fin n → E → ℝ) (gHat : ℕ → Ω → ℝ)
    (iter : ℕ → Ω → SafeEFState n E) (xStar : E) (t T : ℕ) (ω : Ω) : ℝ :=
  stochSafeEFSumOf 48 n γ c δ M w f g gHat iter xStar t T ω

/-- Definitional unfolding of `stochSafeEFSum`. -/
theorem stochSafeEFSum_def {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (n : ℕ) (γ c δ M : ℝ) (w : ℕ → ℝ) (f g : Fin n → E → ℝ) (gHat : ℕ → Ω → ℝ)
    (iter : ℕ → Ω → SafeEFState n E) (xStar : E) (t T : ℕ) (ω : Ω) :
    stochSafeEFSum n γ c δ M w f g gHat iter xStar t T ω =
      ∑ l ∈ Finset.Ico t T, stochSafeEFZ n γ c δ M w f g gHat iter xStar l ω := by rfl

/-- Empty suffix sum $S_T^{(k)} = 0$. -/
@[simp] theorem stochSafeEFSumOf_self {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (k : ℝ) (n : ℕ) (γ c δ M : ℝ) (w : ℕ → ℝ) (f g : Fin n → E → ℝ) (gHat : ℕ → Ω → ℝ)
    (iter : ℕ → Ω → SafeEFState n E) (xStar : E) (T : ℕ) (ω : Ω) :
    stochSafeEFSumOf k n γ c δ M w f g gHat iter xStar T T ω = 0 := by
  simp [stochSafeEFSumOf_def]

/-- Empty suffix sum $S_T = 0$. -/
@[simp] theorem stochSafeEFSum_self {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (n : ℕ) (γ c δ M : ℝ) (w : ℕ → ℝ) (f g : Fin n → E → ℝ) (gHat : ℕ → Ω → ℝ)
    (iter : ℕ → Ω → SafeEFState n E) (xStar : E) (T : ℕ) (ω : Ω) :
    stochSafeEFSum n γ c δ M w f g gHat iter xStar T T ω = 0 := by simp [stochSafeEFSum_def]

/-- One-step suffix sum decomposition $S_t^{(k)} = Z_t^{(k)} + S_{t+1}^{(k)}$ for $t < T$. -/
theorem stochSafeEFSumOf_step {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (k : ℝ) (n : ℕ) (γ c δ M : ℝ) (w : ℕ → ℝ) (f g : Fin n → E → ℝ) (gHat : ℕ → Ω → ℝ)
    (iter : ℕ → Ω → SafeEFState n E) (xStar : E) {t T : ℕ} (ht : t < T) (ω : Ω) :
    stochSafeEFSumOf k n γ c δ M w f g gHat iter xStar t T ω =
      stochSafeEFZOf k n γ c δ M w f g gHat iter xStar t ω +
        stochSafeEFSumOf k n γ c δ M w f g gHat iter xStar (t + 1) T ω := by
  rw [stochSafeEFSumOf_def, stochSafeEFSumOf_def, Finset.sum_eq_sum_Ico_succ_bot ht]

/-- One-step suffix sum decomposition $S_t = Z_t + S_{t+1}$ for $t < T$. -/
theorem stochSafeEFSum_step {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (n : ℕ) (γ c δ M : ℝ) (w : ℕ → ℝ) (f g : Fin n → E → ℝ) (gHat : ℕ → Ω → ℝ)
    (iter : ℕ → Ω → SafeEFState n E) (xStar : E) {t T : ℕ} (ht : t < T) (ω : Ω) :
    stochSafeEFSum n γ c δ M w f g gHat iter xStar t T ω =
      stochSafeEFZ n γ c δ M w f g gHat iter xStar t ω +
        stochSafeEFSum n γ c δ M w f g gHat iter xStar (t + 1) T ω := by
  rw [stochSafeEFSum_def, stochSafeEFSum_def, Finset.sum_eq_sum_Ico_succ_bot ht]

/-- Pointwise deterministic inequality bounding $\widetilde{A}_t$ by
the switching stochastic subgradient noise $X_i^t = h_{\mathrm{true},i}^t - h_i^t$. -/
theorem stochSafeEFAtilde_le_noise {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 0 < n) {γ c δ M : ℝ} (hγ : 0 ≤ γ) {Ci : Fin n → E → E}
    {f g : Fin n → E → ℝ} {f' g' : Fin n → E → E} {gStoch : ℕ → Fin n → Ω → E → ℝ}
    {fStochGrad gStochGrad : ℕ → Fin n → Ω → E → E}
    (hCi : ∀ i : Fin n, IsContractiveCompressor δ (Ci i))
    (hf : ∀ i : Fin n, IsConvexSubgradOracle (f i) (f' i))
    (hg : ∀ i : Fin n, IsConvexSubgradOracle (g i) (g' i))
    (hf' : ∀ i : Fin n, HasBoundedSubgradOracle M (f' i))
    (hg' : ∀ i : Fin n, HasBoundedSubgradOracle M (g' i))
    (x0 xStar : E) (t : ℕ) (ω : Ω)
    (hfStoch : ∀ s ≤ t, ∀ i : Fin n, HasBoundedSubgradOracle M (fStochGrad s i ω))
    (hgStoch : ∀ s ≤ t, ∀ i : Fin n, HasBoundedSubgradOracle M (gStochGrad s i ω)) :
    let iter := stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0
    let gHat := stochSafeEFGHat n gStoch (fun s ω' ↦ (iter s ω').x)
    let X : Fin n → E := fun i ↦ if c < gHat t ω
      then g' i (iter t ω).x - gStochGrad t i ω (iter t ω).x
      else f' i (iter t ω).x - fStochGrad t i ω (iter t ω).x
    (∀ i : Fin n, ‖X i‖ ≤ 2 * M) ∧
      stochSafeEFAtilde n γ c δ M f g gHat iter xStar t ω ≤
        (2 * γ / (n : ℝ)) * ∑ i : Fin n, ⟪stochSafeEFVirtualIter γ (iter t ω) - xStar, X i⟫_ℝ +
          (2 * γ ^ 2 / (n : ℝ)) * ∑ i : Fin n, ‖X i‖ ^ 2 := by
  intro iter gHat X
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have i0 : Fin n := ⟨0, hn⟩; have hM := (hf' i0).nonneg
  have hδ := (hCi i0).delta_pos; have h1δ := (hCi i0).one_sub_delta_nonneg
  have hX_bdd : ∀ i : Fin n, ‖X i‖ ≤ 2 * M := fun i ↦ by
    dsimp [X]; split_ifs
    · exact (norm_sub_le _ _).trans (by
        linarith [hg' i (iter t ω).x, hgStoch t le_rfl i (iter t ω).x])
    · exact (norm_sub_le _ _).trans (by
        linarith [hf' i (iter t ω).x, hfStoch t le_rfl i (iter t ω).x])
  refine ⟨hX_bdd, ?_⟩
  set x := (iter t ω).x; set xt := stochSafeEFVirtualIter γ (iter t ω)
  set xtn := stochSafeEFVirtualIter γ (iter (t + 1) ω)
  set eAvg := safeEFWorkerErrorAvg (iter t ω)
  set h := safeEFDir n c (fun j y ↦ gStoch t j ω y) (fun j y ↦ fStochGrad t j ω y)
    (fun j y ↦ gStochGrad t j ω y) x
  set hAvg : E := (n : ℝ)⁻¹ • ∑ i : Fin n, h i
  set htrue : Fin n → E := fun i ↦ if c < gHat t ω then g' i x else f' i x
  set htrueAvg : E := (n : ℝ)⁻¹ • ∑ i : Fin n, htrue i
  have hh_eq : ∀ i, h i = htrue i - X i := fun i ↦ by
    have hgHat : gHat t ω = distAverage n (fun j y ↦ gStoch t j ω y) x :=
      stochSafeEFGHat_def n gStoch (fun s ω' ↦ (iter s ω').x) t ω
    dsimp only [h, htrue, X]
    rw [safeEFDir_def, ← hgHat]
    by_cases hgt : c < gHat t ω
    · simp [hgt, hgt.not_ge, x]
    · simp [hgt, not_lt.mp hgt, x]
  have hstep : xtn - xStar = (xt - xStar) - γ • hAvg := by
    change stochSafeEFVirtualIter γ (iter (t + 1) ω) - xStar =
      (stochSafeEFVirtualIter γ (iter t ω) - xStar) - γ • safeEFDirAvg n c
        (fun j y ↦ gStoch t j ω y) (fun j y ↦ fStochGrad t j ω y) (fun j y ↦ gStochGrad t j ω y) x
    rw [stochSafeEFVirtualIter_succ, sub_right_comm]
  have hnorm_sq : ‖xtn - xStar‖ ^ 2 - ‖xt - xStar‖ ^ 2 =
      -2 * γ * ⟪hAvg, xt - xStar⟫_ℝ + γ ^ 2 * ‖hAvg‖ ^ 2 := by
    rw [hstep, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (xt - xStar) hAvg,
      norm_smul, Real.norm_of_nonneg hγ, mul_pow]; ring
  have hx_split : x - xStar = (xt - xStar) + γ • eAvg := by
    dsimp [xt, eAvg]; rw [stochSafeEFVirtualIter_def]; abel
  have hinner_split : ⟪hAvg, xt - xStar⟫_ℝ = ⟪hAvg, x - xStar⟫_ℝ - γ * ⟪hAvg, eAvg⟫_ℝ := by
    rw [hx_split, inner_add_right, real_inner_smul_right]; ring
  have hdiff_inner : ⟪htrueAvg, x - xStar⟫_ℝ - ⟪hAvg, x - xStar⟫_ℝ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪x - xStar, X i⟫_ℝ := by
    have hv : htrueAvg - hAvg = (n : ℝ)⁻¹ • ∑ i : Fin n, X i := by
      dsimp [htrueAvg, hAvg]; rw [← smul_sub, ← Finset.sum_sub_distrib]
      exact congrArg ((n : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun i _ ↦ by rw [hh_eq i]; abel)
    rw [← inner_sub_left, hv, real_inner_smul_left, sum_inner]
    exact congrArg ((n : ℝ)⁻¹ * ·)
      (Finset.sum_congr rfl fun i _ ↦ (real_inner_comm (X i) (x - xStar)).symm)
  have hX_split : ∑ i : Fin n, ⟪x - xStar, X i⟫_ℝ =
      (∑ i : Fin n, ⟪xt - xStar, X i⟫_ℝ) + γ * ∑ i : Fin n, ⟪eAvg, X i⟫_ℝ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hx_split, inner_add_left, real_inner_smul_left]
  have he_norm : ‖eAvg‖ ≤ 2 * Real.sqrt (1 - δ) / δ * M := norm_stochSafeEFWorkerErrorAvg_le
    hn hCi hM x0 ω (fun s hs i ↦ hfStoch s hs.le i) (fun s hs i ↦ hgStoch s hs.le i)
  have hh_norm : ‖hAvg‖ ≤ M :=
    norm_safeEFDirAvg_le hn (fun i ↦ hfStoch t le_rfl i) (fun i ↦ hgStoch t le_rfl i) x
  have hhe_le : 2 * γ ^ 2 * ⟪hAvg, eAvg⟫_ℝ ≤ (4 * Real.sqrt (1 - δ) / δ) * γ ^ 2 * M ^ 2 :=
    (mul_le_mul_of_nonneg_left ((real_inner_le_norm hAvg eAvg).trans
      (mul_le_mul hh_norm he_norm (norm_nonneg _) hM)) (by positivity)).trans_eq (by ring)
  have hXe_le : 2 * γ ^ 2 * (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪eAvg, X i⟫_ℝ ≤
      (8 * Real.sqrt (1 - δ) / δ) * γ ^ 2 * M ^ 2 := by
    have hsum_le : ∑ i : Fin n, ⟪eAvg, X i⟫_ℝ ≤ (n : ℝ) * (4 * Real.sqrt (1 - δ) / δ * M ^ 2) :=
      (Finset.sum_le_sum fun i _ ↦ (real_inner_le_norm eAvg (X i)).trans
        (mul_le_mul he_norm (hX_bdd i) (norm_nonneg _) (by positivity))).trans_eq
        (by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring)
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
      (by field_simp [hn_pos.ne']; ring)
  have hh_sq_le : γ ^ 2 * ‖hAvg‖ ^ 2 ≤
      2 * γ ^ 2 * M ^ 2 + (2 * γ ^ 2 / (n : ℝ)) * ∑ i : Fin n, ‖X i‖ ^ 2 := by
    have havg_sq : ‖hAvg‖ ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖h i‖ ^ 2 := by
      dsimp [hAvg]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), mul_pow]
      have h1 := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ h) 2).trans (by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i ↦ ‖h i‖))
      exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans_eq (by field_simp [hn_pos.ne'])
    have hterm_sq : ∀ i : Fin n, ‖h i‖ ^ 2 ≤ 2 * M ^ 2 + 2 * ‖X i‖ ^ 2 := fun i ↦ by
      have htb : ‖htrue i‖ ≤ M := by dsimp [htrue]; split_ifs <;> [exact hg' i x; exact hf' i x]
      have htri : ‖h i‖ ^ 2 ≤ (‖htrue i‖ + ‖X i‖) ^ 2 := by
        rw [hh_eq i]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
      nlinarith [sq_nonneg (‖htrue i‖ - ‖X i‖), pow_le_pow_left₀ (norm_nonneg _) htb 2]
    have havg_final : ‖hAvg‖ ^ 2 ≤ 2 * M ^ 2 + (2 / (n : ℝ)) * ∑ i : Fin n, ‖X i‖ ^ 2 :=
      havg_sq.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm_sq i)
        (inv_nonneg.mpr hn_pos.le)).trans_eq (by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum]; field_simp [hn_pos.ne']))
    exact (mul_le_mul_of_nonneg_left havg_final (sq_nonneg γ)).trans_eq (by ring)
  have hconv : (if c < gHat t ω then 2 * γ * (distAverage n g x - distAverage n g xStar) else 0) +
      (if gHat t ω ≤ c then 2 * γ * (distAverage n f x - distAverage n f xStar) else 0) ≤
      2 * γ * ⟪htrueAvg, x - xStar⟫_ℝ := by
    by_cases hgt : c < gHat t ω
    · simp only [hgt, hgt.not_ge, ↓reduceIte, add_zero, show htrueAvg = (n : ℝ)⁻¹ • ∑ i, g' i x by
        simp [htrueAvg, htrue, hgt]]
      exact mul_le_mul_of_nonneg_left
        ((IsConvexSubgradOracle.distAverage hg).sub_le_inner x xStar) (by positivity)
    · simp only [hgt, not_lt.mp hgt, ↓reduceIte, zero_add,
        show htrueAvg = (n : ℝ)⁻¹ • ∑ i, f' i x by simp [htrueAvg, htrue, hgt]]
      exact mul_le_mul_of_nonneg_left
        ((IsConvexSubgradOracle.distAverage hf).sub_le_inner x xStar) (by positivity)
  have halg : 2 * γ * ⟪htrueAvg, x - xStar⟫_ℝ - 2 * γ * ⟪hAvg, x - xStar⟫_ℝ =
      (2 * γ / (n : ℝ)) * ∑ i : Fin n, ⟪xt - xStar, X i⟫_ℝ +
        2 * γ ^ 2 * (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪eAvg, X i⟫_ℝ := by
    rw [← mul_sub, hdiff_inner, hX_split]; ring
  rw [stochSafeEFAtilde_def]
  linarith [hnorm_sq, show -2 * γ * ⟪hAvg, xt - xStar⟫_ℝ =
      -2 * γ * ⟪hAvg, x - xStar⟫_ℝ + 2 * γ ^ 2 * ⟪hAvg, eAvg⟫_ℝ by rw [hinner_split]; ring,
    hconv, hhe_le, hXe_le, hh_sq_le, halg, show (12 * Real.sqrt (1 - δ) / δ + 2) * γ ^ 2 * M ^ 2 =
      (4 * Real.sqrt (1 - δ) / δ) * γ ^ 2 * M ^ 2 +
        (8 * Real.sqrt (1 - δ) / δ) * γ ^ 2 * M ^ 2 + 2 * γ ^ 2 * M ^ 2 by ring]

private lemma stronglyMeasurable_virtualSub {Ω E : Type*} {m : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} (γ : ℝ) {s : Ω → SafeEFState n E}
    (xStar : E) (hx : StronglyMeasurable[m] (fun ω ↦ (s ω).x))
    (he : ∀ i : Fin n, StronglyMeasurable[m] (fun ω ↦ (s ω).e i)) :
    StronglyMeasurable[m] (fun ω ↦ stochSafeEFVirtualIter γ (s ω) - xStar) := by
  simp_rw [stochSafeEFVirtualIter_def, safeEFWorkerErrorAvg_def]
  exact (hx.sub (((Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ he i).const_smul
    (n : ℝ)⁻¹).const_smul γ)).sub stronglyMeasurable_const

private lemma stronglyMeasurable_switchTerm {Ω E : Type*} {m₀ m₁ m𝒢 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (hn : 0 < n) {M : ℝ} (α : ℝ)
    {φ : Fin n → E → ℝ} {φ' : Fin n → E → E} {S : Set ℝ}
    (hφ : ∀ i, IsConvexSubgradOracle (φ i) (φ' i))
    (hφ' : ∀ i, HasBoundedSubgradOracle M (φ' i)) (hS : MeasurableSet S)
    {gHat : Ω → ℝ} {x : Ω → E} (xStar : E) (hm₀ : m₀ ≤ m₁) (hm𝒢 : m𝒢 ≤ m₁)
    (hx : StronglyMeasurable[m₀] x) (hgHat : @Measurable Ω ℝ m𝒢 inferInstance gHat) :
    StronglyMeasurable[m₁] (fun ω ↦ by
      classical exact if gHat ω ∈ S then α * (distAverage n φ (x ω) - distAverage n φ xStar)
        else 0) := by
  classical
  exact StronglyMeasurable.ite (hS.preimage (hgHat.mono hm𝒢 le_rfl))
    ((((continuous_of_isConvexSubgradOracle_bounded (IsConvexSubgradOracle.distAverage hφ)
      (fun y ↦ HasBoundedSubgradOracle.avg_norm_le hn hφ' y)).comp_stronglyMeasurable
      (hx.mono hm₀)).sub stronglyMeasurable_const).const_mul α) stronglyMeasurable_const

private lemma stronglyMeasurable_stochSafeEFZOf {Ω E : Type*} {m₀ m₁ m𝒢 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (k : ℝ) (hn : 0 < n) {γ c δ M : ℝ}
    (w : ℕ → ℝ) {f g : Fin n → E → ℝ} {f' g' : Fin n → E → E}
    (hf : ∀ i : Fin n, IsConvexSubgradOracle (f i) (f' i))
    (hg : ∀ i : Fin n, IsConvexSubgradOracle (g i) (g' i))
    (hf' : ∀ i : Fin n, HasBoundedSubgradOracle M (f' i))
    (hg' : ∀ i : Fin n, HasBoundedSubgradOracle M (g' i))
    {gHat : ℕ → Ω → ℝ} {iter : ℕ → Ω → SafeEFState n E} (xStar : E) {t : ℕ}
    (hm₀ : m₀ ≤ m₁) (hm𝒢 : m𝒢 ≤ m₁) (hx_t : StronglyMeasurable[m₀] (fun ω ↦ (iter t ω).x))
    (he_t : ∀ i : Fin n, StronglyMeasurable[m₀] (fun ω ↦ (iter t ω).e i))
    (hx_next : StronglyMeasurable[m₁] (fun ω ↦ (iter (t + 1) ω).x))
    (he_next : ∀ i : Fin n, StronglyMeasurable[m₁] (fun ω ↦ (iter (t + 1) ω).e i))
    (hgHat : @Measurable Ω ℝ m𝒢 inferInstance (gHat t)) :
    StronglyMeasurable[m₁] (fun ω ↦ stochSafeEFZOf k n γ c δ M w f g gHat iter xStar t ω) := by
  classical
  have hxt := (stronglyMeasurable_virtualSub γ xStar hx_t he_t).mono hm₀
  have hxn := stronglyMeasurable_virtualSub γ xStar hx_next he_next
  have hA : StronglyMeasurable[m₁]
      (fun ω ↦ stochSafeEFAtilde n γ c δ M f g gHat iter xStar t ω) := by
    simp only [stochSafeEFAtilde_def]
    exact ((((stronglyMeasurable_switchTerm hn (2 * γ) hg hg' measurableSet_Ioi xStar hm₀ hm𝒢 hx_t
      hgHat).add (stronglyMeasurable_switchTerm hn (2 * γ) hf hf' measurableSet_Iic xStar hm₀ hm𝒢
      hx_t hgHat)).sub (hxt.norm.pow 2)).add (hxn.norm.pow 2)).sub stronglyMeasurable_const
  simp only [stochSafeEFZOf_def]
  exact (hA.const_mul (w t)).sub ((hxt.norm.pow 2).const_mul (stochSafeEFVOf k n γ M (w t)))

private lemma stronglyMeasurable_stochSafeEFZ {Ω E : Type*} {m₀ m₁ m𝒢 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (hn : 0 < n) {γ c δ M : ℝ}
    (w : ℕ → ℝ) {f g : Fin n → E → ℝ} {f' g' : Fin n → E → E}
    (hf : ∀ i : Fin n, IsConvexSubgradOracle (f i) (f' i))
    (hg : ∀ i : Fin n, IsConvexSubgradOracle (g i) (g' i))
    (hf' : ∀ i : Fin n, HasBoundedSubgradOracle M (f' i))
    (hg' : ∀ i : Fin n, HasBoundedSubgradOracle M (g' i))
    {gHat : ℕ → Ω → ℝ} {iter : ℕ → Ω → SafeEFState n E} (xStar : E) {t : ℕ}
    (hm₀ : m₀ ≤ m₁) (hm𝒢 : m𝒢 ≤ m₁) (hx_t : StronglyMeasurable[m₀] (fun ω ↦ (iter t ω).x))
    (he_t : ∀ i : Fin n, StronglyMeasurable[m₀] (fun ω ↦ (iter t ω).e i))
    (hx_next : StronglyMeasurable[m₁] (fun ω ↦ (iter (t + 1) ω).x))
    (he_next : ∀ i : Fin n, StronglyMeasurable[m₁] (fun ω ↦ (iter (t + 1) ω).e i))
    (hgHat : @Measurable Ω ℝ m𝒢 inferInstance (gHat t)) :
    StronglyMeasurable[m₁] (fun ω ↦ stochSafeEFZ n γ c δ M w f g gHat iter xStar t ω) :=
  stronglyMeasurable_stochSafeEFZOf 48 hn w hf hg hf' hg' xStar hm₀ hm𝒢 hx_t he_t hx_next he_next
    hgHat

private lemma stochSafeEFZOf_le_const {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℝ} (hk : 0 ≤ k) {n : ℕ} (hn : 0 < n) {γ c δ M : ℝ} (hγ : 0 ≤ γ) (hM : 0 ≤ M) {t : ℕ}
    (w : ℕ → ℝ) (hw : 0 ≤ w t) {Ci : Fin n → E → E} {f g : Fin n → E → ℝ} {f' g' : Fin n → E → E}
    {gStoch : ℕ → Fin n → Ω → E → ℝ} {fStochGrad gStochGrad : ℕ → Fin n → Ω → E → E}
    (hCi : ∀ i : Fin n, IsContractiveCompressor δ (Ci i))
    (hf : ∀ i : Fin n, IsConvexSubgradOracle (f i) (f' i))
    (hg : ∀ i : Fin n, IsConvexSubgradOracle (g i) (g' i))
    (hf' : ∀ i : Fin n, HasBoundedSubgradOracle M (f' i))
    (hg' : ∀ i : Fin n, HasBoundedSubgradOracle M (g' i))
    (hfStoch : ∀ s ω (i : Fin n), HasBoundedSubgradOracle M (fStochGrad s i ω))
    (hgStoch : ∀ s ω (i : Fin n), HasBoundedSubgradOracle M (gStochGrad s i ω)) (x0 xStar : E) :
    let iter := stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0
    let gHat := stochSafeEFGHat n gStoch (fun s ω ↦ (iter s ω).x)
    ∃ CZ : ℝ, ∀ ω, stochSafeEFZOf k n γ c δ M w f g gHat iter xStar t ω ≤ CZ := by
  intro iter gHat
  have i0 : Fin n := ⟨0, hn⟩; have h1δ := (hCi i0).one_sub_delta_nonneg
  have hδ := (hCi i0).delta_pos
  set R0 := ‖x0 - xStar‖ + ((t + 1 : ℕ) : ℝ) * γ * M
  set Rx := (t : ℝ) * γ * M + γ * (2 * Real.sqrt (1 - δ) / δ * M) + ‖x0 - xStar‖
  have hRx_nn : 0 ≤ Rx := by positivity
  have hfg_diff : ∀ {φ : Fin n → E → ℝ} {φ' : Fin n → E → E},
      (∀ i, IsConvexSubgradOracle (φ i) (φ' i)) → (∀ i, HasBoundedSubgradOracle M (φ' i)) →
      ∀ ω, distAverage n φ (iter t ω).x - distAverage n φ xStar ≤ M * Rx := fun hφ hφ' ω ↦ by
    have hx_bdd := norm_stochSafeEFIter_x_sub_le (t := t) (c := c) (gStoch := gStoch)
      hn hγ hCi hM x0 ω (fun s _ i ↦ hfStoch s ω i) (fun s _ i ↦ hgStoch s ω i)
    have hx_norm : ‖(iter t ω).x - xStar‖ ≤ Rx := by
      have := norm_add_le ((iter t ω).x - x0) (x0 - xStar); rw [sub_add_sub_cancel] at this
      linarith
    exact ((IsConvexSubgradOracle.distAverage hφ).sub_le_inner (iter t ω).x xStar).trans
      ((real_inner_le_norm _ _).trans (mul_le_mul (HasBoundedSubgradOracle.avg_norm_le hn hφ' _)
        hx_norm (norm_nonneg _) hM))
  refine ⟨w t * (4 * γ * (M * Rx) + R0 ^ 2), fun ω ↦ ?_⟩
  rw [stochSafeEFZOf_def, stochSafeEFAtilde_def]
  have hite : ∀ {φ : Fin n → E → ℝ} {φ' : Fin n → E → E} {p : Prop} [Decidable p],
      (∀ i, IsConvexSubgradOracle (φ i) (φ' i)) → (∀ i, HasBoundedSubgradOracle M (φ' i)) →
      (if p then 2 * γ * (distAverage n φ (iter t ω).x - distAverage n φ xStar) else 0) ≤
        2 * γ * (M * Rx) := fun hφ hφ' ↦ by
    split_ifs
    · exact mul_le_mul_of_nonneg_left (hfg_diff hφ hφ' ω) (by positivity)
    · positivity
  have hnorm_next : ‖stochSafeEFVirtualIter γ (iter (t + 1) ω) - xStar‖ ^ 2 ≤ R0 ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (norm_stochSafeEFVirtualIter_sub_le (t := t + 1) (c := c) (Ci := Ci) (gStoch := gStoch)
        hn hγ x0 xStar ω (fun s _ i ↦ hfStoch s ω i) (fun s _ i ↦ hgStoch s ω i)) 2
  have hV_nn : 0 ≤ stochSafeEFVOf k n γ M (w t) *
      ‖stochSafeEFVirtualIter γ (iter t ω) - xStar‖ ^ 2 := by rw [stochSafeEFVOf_def]; positivity
  nlinarith [hite (p := c < gHat t ω) hg hg', hite (p := gHat t ω ≤ c) hf hf', hnorm_next,
    sq_nonneg ‖stochSafeEFVirtualIter γ (iter t ω) - xStar‖,
    show 0 ≤ (12 * Real.sqrt (1 - δ) / δ + 2) * γ ^ 2 * M ^ 2 by positivity]

private lemma stochSafeEF_fin_prod_condExp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {ℋ : Fin (n + 1) → MeasurableSpace Ω}
    (hℋ_mono : Monotone ℋ) (hℋΩ : ∀ k, ℋ k ≤ mΩ) {ψ : Fin n → Ω → ℝ}
    (hψ_meas : ∀ j : Fin n, StronglyMeasurable[ℋ j.succ] (ψ j))
    (hψ_nn : ∀ j : Fin n, ∀ ω, 0 ≤ ψ j ω)
    (hψ_cond : ∀ j : Fin n, Integrable (ψ j) P ∧ P[ψ j | ℋ j.castSucc] ≤ᵐ[P] fun _ ↦ 1) :
    Integrable (fun ω ↦ ∏ j : Fin n, ψ j ω) P ∧
      P[fun ω ↦ ∏ j : Fin n, ψ j ω | ℋ 0] ≤ᵐ[P] fun _ ↦ 1 := by
  let Pprod : ℕ → Ω → ℝ := fun k ω ↦ ∏ j : Fin n, if j.1 < k then ψ j ω else 1
  have hstep : ∀ k (hk : k ≤ n), StronglyMeasurable[ℋ ⟨k, Nat.lt_succ_of_le hk⟩] (Pprod k) ∧
      Integrable (Pprod k) P ∧ P[Pprod k | ℋ 0] ≤ᵐ[P] fun _ ↦ 1 := fun k hk ↦ by
    induction k with
    | zero =>
        rw [show Pprod 0 = fun _ ↦ 1 from funext fun _ ↦ by simp [Pprod],
          condExp_const (μ := P) (hℋΩ 0) (1 : ℝ)]
        exact ⟨stronglyMeasurable_const, integrable_const 1,
          Filter.Eventually.of_forall fun _ ↦ le_rfl⟩
    | succ k ih =>
        have hk_lt : k < n := hk; obtain ⟨ih_meas, ih_int, ih_ce⟩ := ih hk_lt.le
        set jk : Fin n := ⟨k, hk_lt⟩
        have hsplit : Pprod (k + 1) = fun ω ↦ Pprod k ω * ψ jk ω := by
          ext ω; dsimp [Pprod]
          have hmul : (∏ j : Fin n, if j.1 < k + 1 then ψ j ω else 1) =
              ∏ j : Fin n, (if j.1 < k then ψ j ω else 1) * (if j = jk then ψ j ω else 1) :=
            Finset.prod_congr rfl fun j _ ↦ by
              rcases Nat.lt_trichotomy j.1 k with h | h | h
              · simp [h, show j ≠ jk from fun h' ↦ h.ne (congrArg Fin.val h'),
                  Nat.lt_succ_of_lt h]
              · have hjk : j = jk := Fin.ext h
                subst hjk; simp [jk]
              · simp [h.not_gt, show j ≠ jk from fun h' ↦ h.ne' (congrArg Fin.val h'),
                  show ¬ j.1 < k + 1 by omega]
          rw [hmul, Finset.prod_mul_distrib, Finset.prod_ite_eq']; simp
        have hP_nn : ∀ᵐ ω ∂P, 0 ≤ Pprod k ω := Filter.Eventually.of_forall fun ω ↦
          Finset.prod_nonneg fun j _ ↦ by split_ifs <;> [exact hψ_nn j ω; exact zero_le_one]
        have hψ_nn' : ∀ᵐ ω ∂P, 0 ≤ ψ jk ω := Filter.Eventually.of_forall (hψ_nn jk)
        refine ⟨hsplit ▸ (ih_meas.mono (hℋ_mono (Fin.castSucc_le_succ jk))).mul (hψ_meas jk),
          hsplit ▸ integrable_mul_of_condExp_le_const (hℋΩ jk.castSucc)
            ih_meas.aestronglyMeasurable hP_nn ih_int hψ_nn' (hψ_cond jk).1 (hψ_cond jk).2, ?_⟩
        rw [hsplit]
        filter_upwards [condExp_mul_le_of_le_const (hℋ_mono (Fin.zero_le jk.castSucc))
          (hℋΩ jk.castSucc) ih_meas.aestronglyMeasurable hP_nn ih_int hψ_nn'
          (hψ_cond jk).1 (hψ_cond jk).2, ih_ce] with ω h1 h2; exact h1.trans (by linarith)
  have heq : (fun ω ↦ ∏ j : Fin n, ψ j ω) = Pprod n :=
    funext fun ω ↦ Finset.prod_congr rfl fun j _ ↦ by simp [j.isLt]
  exact heq ▸ ⟨(hstep n le_rfl).2.1, (hstep n le_rfl).2.2⟩

/-- Parameterized one-step conditional supermartingale bound at iteration $t < T$ for `k ≥ 24`
using `condExp_exp_inner_add_sq_le_three_halves`:
$\mathbb{E}[\exp(Z_t^{(k)}) \mid \mathcal{F}_t] \le \exp(\frac{k}{2} M^2 \gamma^2 w_t)$ a.e. -/
theorem stochSafeEF_one_step_condExp_exp_Z_le_of {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {k : ℝ} (hk : 24 ≤ k) {n : ℕ} (hn : 0 < n) {γ c δ M wt : ℝ} (hγ : 0 ≤ γ)
    (hM : 0 < M) (hwt_nn : 0 ≤ wt) (hwt_le : γ ^ 2 * wt ≤ (n : ℝ) / (32 * M ^ 2))
    {Ci : Fin n → E → E} {f g : Fin n → E → ℝ} {f' g' : Fin n → E → E}
    {gStoch : ℕ → Fin n → Ω → E → ℝ} {fStochGrad gStochGrad : ℕ → Fin n → Ω → E → E}
    (hCi : ∀ i : Fin n, IsContractiveCompressor δ (Ci i))
    (hf : ∀ i : Fin n, IsConvexSubgradOracle (f i) (f' i))
    (hg : ∀ i : Fin n, IsConvexSubgradOracle (g i) (g' i))
    (hf' : ∀ i : Fin n, HasBoundedSubgradOracle M (f' i))
    (hg' : ∀ i : Fin n, HasBoundedSubgradOracle M (g' i))
    (hfStoch : ∀ s ω (i : Fin n), HasBoundedSubgradOracle M (fStochGrad s i ω))
    (hgStoch : ∀ s ω (i : Fin n), HasBoundedSubgradOracle M (gStochGrad s i ω))
    (x0 xStar : E) {t : ℕ} {ℱ : Filtration ℕ mΩ} {𝒢 : MeasurableSpace Ω}
    {ℋ : Fin (n + 1) → MeasurableSpace Ω} (hℱ𝒢 : ℱ t ≤ 𝒢) (hℋ0 : ℋ 0 = 𝒢)
    (hℋ_mono : Monotone ℋ) (hℋ_le : ℋ (Fin.last n) ≤ ℱ (t + 1)) (w : ℕ → ℝ) (hwt_eq : w t = wt)
    (hx_t : StronglyMeasurable[ℱ t]
      (fun ω ↦ (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).x))
    (he_t : ∀ i : Fin n, StronglyMeasurable[ℱ t]
      (fun ω ↦ (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).e i))
    (hx_next : StronglyMeasurable[ℱ (t + 1)]
      (fun ω ↦ (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 (t + 1) ω).x))
    (he_next : ∀ i : Fin n, StronglyMeasurable[ℱ (t + 1)]
      (fun ω ↦ (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 (t + 1) ω).e i))
    (hgHat_meas : @Measurable Ω ℝ 𝒢 inferInstance
      (stochSafeEFGHat n gStoch
        (fun s ω ↦ (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 s ω).x) t))
    (hf'_meas : ∀ i : Fin n, StronglyMeasurable[ℋ i.succ]
      (fun ω ↦ f' i (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).x -
        fStochGrad t i ω (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).x))
    (hg'_meas : ∀ i : Fin n, StronglyMeasurable[ℋ i.succ]
      (fun ω ↦ g' i (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).x -
        gStochGrad t i ω (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).x))
    (hf_cond : ∀ i : Fin n,
      P[fun ω ↦ f' i (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).x -
        fStochGrad t i ω (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).x |
        ℋ i.castSucc] =ᵐ[P] 0)
    (hg_cond : ∀ i : Fin n,
      P[fun ω ↦ g' i (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).x -
        gStochGrad t i ω (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).x |
        ℋ i.castSucc] =ᵐ[P] 0) :
    let iter := stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0
    let gHat := stochSafeEFGHat n gStoch (fun s ω ↦ (iter s ω).x)
    Integrable (fun ω ↦ Real.exp (stochSafeEFZOf k n γ c δ M w f g gHat iter xStar t ω)) P ∧
      P[fun ω ↦ Real.exp (stochSafeEFZOf k n γ c δ M w f g gHat iter xStar t ω) | ℱ t] ≤ᵐ[P]
        fun _ ↦ Real.exp ((k / 2) * M ^ 2 * γ ^ 2 * wt) := by
  intro iter gHat
  have hk_nn : 0 ≤ k := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h𝒢ℋ : ∀ j : Fin (n + 1), 𝒢 ≤ ℋ j := fun j ↦ hℋ0 ▸ hℋ_mono (Fin.zero_le j)
  have h𝒢_le : 𝒢 ≤ ℱ (t + 1) := (h𝒢ℋ (Fin.last n)).trans hℋ_le
  have h𝒢Ω : 𝒢 ≤ mΩ := h𝒢_le.trans (ℱ.le (t + 1))
  have hℋΩ : ∀ j : Fin (n + 1), ℋ j ≤ mΩ :=
    fun j ↦ (hℋ_mono (Fin.le_last j)).trans (hℋ_le.trans (ℱ.le (t + 1)))
  have hxtilde_t := stronglyMeasurable_virtualSub γ xStar hx_t he_t
  have hZ_meas : StronglyMeasurable[ℱ (t + 1)]
      (fun ω ↦ stochSafeEFZOf k n γ c δ M w f g gHat iter xStar t ω) :=
    stronglyMeasurable_stochSafeEFZOf k hn w hf hg hf' hg' xStar (ℱ.mono (Nat.le_succ t))
      h𝒢_le hx_t he_t hx_next he_next hgHat_meas
  obtain ⟨CZ, hCZ⟩ := stochSafeEFZOf_le_const (t := t) hk_nn hn hγ hM.le w (hwt_eq ▸ hwt_nn)
    hCi hf hg hf' hg' hfStoch hgStoch x0 xStar
  have hexpZ_int : Integrable
      (fun ω ↦ Real.exp (stochSafeEFZOf k n γ c δ M w f g gHat iter xStar t ω)) P :=
    (integrable_const (Real.exp CZ)).mono' (Real.continuous_exp.comp_stronglyMeasurable
      (hZ_meas.mono (ℱ.le (t + 1)))).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (hCZ ω))
  let X : Fin n → Ω → E := fun i ω ↦ if c < gHat t ω
    then g' i (iter t ω).x - gStochGrad t i ω (iter t ω).x
    else f' i (iter t ω).x - fStochGrad t i ω (iter t ω).x
  let a : Ω → E := fun ω ↦ (2 * γ * wt / (n : ℝ)) • (stochSafeEFVirtualIter γ (iter t ω) - xStar)
  let b := Real.sqrt (2 * γ ^ 2 * wt / (n : ℝ))
  let U : Ω → ℝ := fun ω ↦ (k / 16) * (‖a ω‖ ^ 2 + b ^ 2) * (2 * M) ^ 2
  let ψ : Fin n → Ω → ℝ := fun i ω ↦ Real.exp (⟪a ω, X i ω⟫_ℝ + b ^ 2 * ‖X i ω‖ ^ 2 - U ω)
  have hb_sq : b ^ 2 = 2 * γ ^ 2 * wt / (n : ℝ) := Real.sq_sqrt (by positivity)
  have hbR : b ^ 2 * (2 * M) ^ 2 ≤ 1 / 4 := by
    rw [hb_sq, div_mul_eq_mul_div, div_le_iff₀ hn_pos]
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hwt_le (by norm_num : (0 : ℝ) ≤ 8)) (sq_nonneg M)
    have h2 : 8 * ((n : ℝ) / (32 * M ^ 2)) * M ^ 2 = (n : ℝ) / 4 := by field_simp [hM.ne']; ring
    linarith
  have hS_set : @MeasurableSet Ω 𝒢 {ω | c < gHat t ω} := measurableSet_Ioi.preimage hgHat_meas
  have hX_meas : ∀ i : Fin n, StronglyMeasurable[ℋ i.succ] (X i) := fun i ↦
    StronglyMeasurable.ite (h𝒢ℋ i.succ _ hS_set) (hg'_meas i) (hf'_meas i)
  have hX_bdd : ∀ i : Fin n, ∀ ω, ‖X i ω‖ ≤ 2 * M := fun i ω ↦
    (stochSafeEFAtilde_le_noise (c := c) (gStoch := gStoch) hn hγ hCi hf hg hf' hg' x0 xStar t ω
      (fun s _ j ↦ hfStoch s ω j) (fun s _ j ↦ hgStoch s ω j)).1 i
  have ha_meas : ∀ j : Fin (n + 1), StronglyMeasurable[ℋ j] a :=
    fun j ↦ (hxtilde_t.mono (hℱ𝒢.trans (h𝒢ℋ j))).const_smul _
  have ha_bdd : ∀ ω, ‖a ω‖ ≤ (2 * γ * wt / (n : ℝ)) * (‖x0 - xStar‖ + (t : ℝ) * γ * M) :=
    fun ω ↦ by
      dsimp [a]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (norm_stochSafeEFVirtualIter_sub_le hn hγ x0 xStar ω
        (fun s _ i ↦ hfStoch s ω i) (fun s _ i ↦ hgStoch s ω i)) (by positivity)
  have hU_meas : ∀ j : Fin (n + 1), StronglyMeasurable[ℋ j] U := fun j ↦
    ((((ha_meas j).norm.pow 2).add_const (b ^ 2)).const_mul (k / 16)).mul_const ((2 * M) ^ 2)
  have hint2M : ∀ {Y : Ω → E}, StronglyMeasurable[mΩ] Y → (∀ ω, ‖Y ω‖ ≤ 2 * M) →
      Integrable Y P := fun hYm hYb ↦
    (integrable_const (2 * M)).mono' hYm.aestronglyMeasurable (Filter.Eventually.of_forall hYb)
  have hψ_cond : ∀ i : Fin n, Integrable (ψ i) P ∧ P[ψ i | ℋ i.castSucc] ≤ᵐ[P] fun _ ↦ 1 :=
    fun i ↦ by
      have hX_int := hint2M ((hX_meas i).mono (hℋΩ i.succ)) (hX_bdd i)
      have hS_cast : @MeasurableSet Ω (ℋ i.castSucc) {ω | c < gHat t ω} := h𝒢ℋ i.castSucc _ hS_set
      have hX_split : X i = {ω | c < gHat t ω}.indicator
          (fun ω ↦ g' i (iter t ω).x - gStochGrad t i ω (iter t ω).x) +
        {ω | c < gHat t ω}ᶜ.indicator
          (fun ω ↦ f' i (iter t ω).x - fStochGrad t i ω (iter t ω).x) := by
        ext ω; by_cases hω : c < gHat t ω <;> simp [X, hω]
      have hg_int := hint2M ((hg'_meas i).mono (hℋΩ i.succ)) fun ω ↦
        (norm_sub_le _ _).trans (by linarith [hg' i (iter t ω).x, hgStoch t ω i (iter t ω).x])
      have hf_int := hint2M ((hf'_meas i).mono (hℋΩ i.succ)) fun ω ↦
        (norm_sub_le _ _).trans (by linarith [hf' i (iter t ω).x, hfStoch t ω i (iter t ω).x])
      have hX_cond : P[X i | ℋ i.castSucc] =ᵐ[P] 0 := by
        rw [hX_split]
        filter_upwards [condExp_add (hg_int.indicator ((hℋΩ i.castSucc) _ hS_cast))
          (hf_int.indicator ((hℋΩ i.castSucc) _ hS_cast.compl)) (ℋ i.castSucc) (μ := P),
          condExp_indicator hg_int hS_cast, condExp_indicator hf_int hS_cast.compl,
          hg_cond i, hf_cond i] with ω h1 h2 h3 h4 h5
        rw [Pi.add_apply] at h1; rw [h1, h2, h3]
        by_cases hω : c < gHat t ω
        · have hm : ω ∈ {ω | c < gHat t ω} := hω
          rw [Set.indicator_of_mem hm, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hm),
            add_zero]; exact h4
        · have hnm : ω ∉ {ω | c < gHat t ω} := hω
          rw [Set.indicator_of_notMem hnm, Set.indicator_of_mem (Set.mem_compl hnm), zero_add]
          exact h5
      have hφ_ce : P[fun ω ↦ Real.exp (⟪a ω, X i ω⟫_ℝ + b ^ 2 * ‖X i ω‖ ^ 2) | ℋ i.castSucc] ≤ᵐ[P]
          fun ω ↦ Real.exp (U ω) :=
        (condExp_exp_inner_add_sq_le_three_halves (hℋΩ i.castSucc) hbR hX_int
          (Filter.Eventually.of_forall (hX_bdd i)) hX_cond
          (ha_meas i.castSucc).aestronglyMeasurable
          (Filter.Eventually.of_forall ha_bdd)).trans (Filter.Eventually.of_forall fun ω ↦
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)))
      have hφ_int := @integrable_exp_inner_add_sq Ω E mΩ P inferInstance inferInstance
        inferInstance a (X i) _ (2 * M) b
        ((ha_meas i.castSucc).mono (hℋΩ i.castSucc)).aestronglyMeasurable
        (Filter.Eventually.of_forall ha_bdd) ((hX_meas i).mono (hℋΩ i.succ)).aestronglyMeasurable
        (Filter.Eventually.of_forall (hX_bdd i))
      have heU_int : Integrable (fun ω ↦ Real.exp (-U ω) * Real.exp (U ω)) P :=
        (integrable_const (1 : ℝ)).congr (Filter.Eventually.of_forall fun ω ↦ by
          dsimp only; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
      have hψ_eq : ψ i = fun ω ↦
          Real.exp (-U ω) * Real.exp (⟪a ω, X i ω⟫_ℝ + b ^ 2 * ‖X i ω‖ ^ 2) := by
        ext ω; dsimp [ψ]; rw [← Real.exp_add]; ring_nf
      rw [hψ_eq]
      have heU_meas := Real.continuous_exp.comp_stronglyMeasurable (hU_meas i.castSucc).neg
      refine ⟨integrable_mul_of_condExp_le (hℋΩ i.castSucc) heU_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
        (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hφ_int hφ_ce heU_int,
        (condExp_mul_le_of_condExp_le (hℋΩ i.castSucc) heU_meas.aestronglyMeasurable
          (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
          (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hφ_int hφ_ce heU_int).trans
          (Filter.Eventually.of_forall fun ω ↦ by
            change Real.exp (-U ω) * Real.exp (U ω) ≤ 1
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])⟩
  have hψ_meas : ∀ j : Fin n, StronglyMeasurable[ℋ j.succ] (ψ j) := fun j ↦
    Real.continuous_exp.comp_stronglyMeasurable (((ha_meas j.succ).inner (hX_meas j)).add
      (((hX_meas j).norm.pow 2).const_mul (b ^ 2)) |>.sub (hU_meas j.succ))
  obtain ⟨hPprod_int, hPprod_ce0⟩ := stochSafeEF_fin_prod_condExp hℋ_mono hℋΩ hψ_meas
    (fun j ω ↦ (Real.exp_pos _).le) hψ_cond
  have hPprod_ce : P[fun ω ↦ ∏ j : Fin n, ψ j ω | 𝒢] ≤ᵐ[P] fun _ ↦ 1 := hℋ0 ▸ hPprod_ce0
  have hZ_pt : ∀ ω, Real.exp (stochSafeEFZOf k n γ c δ M w f g gHat iter xStar t ω) ≤
      Real.exp ((k / 2) * M ^ 2 * γ ^ 2 * wt) * ∏ j : Fin n, ψ j ω := fun ω ↦ by
    have hA_le := (stochSafeEFAtilde_le_noise (c := c) (gStoch := gStoch) hn hγ hCi hf hg hf' hg'
      x0 xStar t ω (fun s _ j ↦ hfStoch s ω j) (fun s _ j ↦ hgStoch s ω j)).2
    have hU_sum : ∑ _j : Fin n, U ω =
        stochSafeEFVOf k n γ M wt * ‖stochSafeEFVirtualIter γ (iter t ω) - xStar‖ ^ 2 +
          (k / 2) * M ^ 2 * γ ^ 2 * wt := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; dsimp [U, a]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, hb_sq, stochSafeEFVOf_def]
      field_simp [hn_pos.ne']; ring
    have hexp_prod : Real.exp ((k / 2) * M ^ 2 * γ ^ 2 * wt) * ∏ j : Fin n, ψ j ω =
        Real.exp ((∑ j : Fin n, (⟪a ω, X j ω⟫_ℝ + b ^ 2 * ‖X j ω‖ ^ 2)) -
          stochSafeEFVOf k n γ M wt * ‖stochSafeEFVirtualIter γ (iter t ω) - xStar‖ ^ 2) := by
      dsimp [ψ]; rw [← Real.exp_sum, ← Real.exp_add, Finset.sum_sub_distrib, hU_sum]
      congr 1; ring
    have hsum_rew : ∑ j : Fin n, (⟪a ω, X j ω⟫_ℝ + b ^ 2 * ‖X j ω‖ ^ 2) =
        wt * ((2 * γ / (n : ℝ)) * ∑ j : Fin n,
          ⟪stochSafeEFVirtualIter γ (iter t ω) - xStar, X j ω⟫_ℝ +
          (2 * γ ^ 2 / (n : ℝ)) * ∑ j : Fin n, ‖X j ω‖ ^ 2) := by
      rw [Finset.sum_add_distrib, hb_sq, ← Finset.mul_sum]
      have h1 : ∑ j : Fin n, ⟪a ω, X j ω⟫_ℝ = wt * ((2 * γ / (n : ℝ)) *
          ∑ j : Fin n, ⟪stochSafeEFVirtualIter γ (iter t ω) - xStar, X j ω⟫_ℝ) := by
        dsimp [a]; simp_rw [real_inner_smul_left]; rw [← Finset.mul_sum]; ring
      rw [h1]; ring
    rw [hexp_prod, Real.exp_le_exp, stochSafeEFZOf_def, hwt_eq, hsum_rew]
    linarith [mul_le_mul_of_nonneg_left hA_le hwt_nn]
  have hce_𝒢 : P[fun ω ↦ Real.exp (stochSafeEFZOf k n γ c δ M w f g gHat iter xStar t ω) | 𝒢] ≤ᵐ[P]
      fun _ ↦ Real.exp ((k / 2) * M ^ 2 * γ ^ 2 * wt) := by
    filter_upwards [condExp_mono (m := 𝒢) hexpZ_int (hPprod_int.const_mul _)
      (Filter.Eventually.of_forall hZ_pt), condExp_smul (Real.exp ((k / 2) * M ^ 2 * γ ^ 2 * wt))
      (fun ω ↦ ∏ j : Fin n, ψ j ω) 𝒢 (μ := P), hPprod_ce] with ω h1 h2 h3
    change P[fun ω ↦
      Real.exp ((k / 2) * M ^ 2 * γ ^ 2 * wt) * ∏ j : Fin n, ψ j ω | 𝒢] ω = _ at h2
    rw [h2] at h1; exact h1.trans (mul_le_of_le_one_right (Real.exp_pos _).le h3)
  refine ⟨hexpZ_int, ?_⟩
  have hconst := condExp_const (hℱ𝒢.trans h𝒢Ω) (Real.exp ((k / 2) * M ^ 2 * γ ^ 2 * wt)) (μ := P)
  filter_upwards [condExp_condExp_of_le (μ := P) hℱ𝒢 h𝒢Ω
    (f := fun ω ↦ Real.exp (stochSafeEFZOf k n γ c δ M w f g gHat iter xStar t ω)),
    condExp_mono (m := ℱ t) (integrable_condExp (μ := P) (m := 𝒢))
      (integrable_const _) hce_𝒢] with ω h1 h2
  rw [← h1]; exact h2.trans_eq (congrFun hconst ω)

/-- One-step conditional supermartingale bound at iteration $t < T$ for Theorem F.3:
chaining worker-by-worker through `ℋ t` gives
$\mathbb{E}[\exp(Z_t) \mid \mathcal{F}_t] \le \exp(24 M^2 \gamma^2 w_t)$ a.e. -/
theorem stochSafeEF_one_step_condExp_exp_Z_le {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {n : ℕ} (hn : 0 < n) {γ c δ M wt : ℝ} (hγ : 0 ≤ γ) (hM : 0 < M)
    (hwt_nn : 0 ≤ wt) (hwt_le : γ ^ 2 * wt ≤ (n : ℝ) / (32 * M ^ 2)) {Ci : Fin n → E → E}
    {f g : Fin n → E → ℝ} {f' g' : Fin n → E → E} {gStoch : ℕ → Fin n → Ω → E → ℝ}
    {fStochGrad gStochGrad : ℕ → Fin n → Ω → E → E}
    (hCi : ∀ i : Fin n, IsContractiveCompressor δ (Ci i))
    (hf : ∀ i : Fin n, IsConvexSubgradOracle (f i) (f' i))
    (hg : ∀ i : Fin n, IsConvexSubgradOracle (g i) (g' i))
    (hf' : ∀ i : Fin n, HasBoundedSubgradOracle M (f' i))
    (hg' : ∀ i : Fin n, HasBoundedSubgradOracle M (g' i))
    (hfStoch : ∀ s ω (i : Fin n), HasBoundedSubgradOracle M (fStochGrad s i ω))
    (hgStoch : ∀ s ω (i : Fin n), HasBoundedSubgradOracle M (gStochGrad s i ω))
    (x0 xStar : E) {t : ℕ} {ℱ : Filtration ℕ mΩ} {𝒢 : MeasurableSpace Ω}
    {ℋ : Fin (n + 1) → MeasurableSpace Ω} (hℱ𝒢 : ℱ t ≤ 𝒢) (hℋ0 : ℋ 0 = 𝒢)
    (hℋ_mono : Monotone ℋ) (hℋ_le : ℋ (Fin.last n) ≤ ℱ (t + 1)) (w : ℕ → ℝ) (hwt_eq : w t = wt)
    (hx_t : StronglyMeasurable[ℱ t]
      (fun ω ↦ (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).x))
    (he_t : ∀ i : Fin n, StronglyMeasurable[ℱ t]
      (fun ω ↦ (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).e i))
    (hx_next : StronglyMeasurable[ℱ (t + 1)]
      (fun ω ↦ (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 (t + 1) ω).x))
    (he_next : ∀ i : Fin n, StronglyMeasurable[ℱ (t + 1)]
      (fun ω ↦ (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 (t + 1) ω).e i))
    (hgHat_meas : @Measurable Ω ℝ 𝒢 inferInstance
      (stochSafeEFGHat n gStoch
        (fun s ω ↦ (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 s ω).x) t))
    (hf'_meas : ∀ i : Fin n, StronglyMeasurable[ℋ i.succ]
      (fun ω ↦ f' i (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).x -
        fStochGrad t i ω (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).x))
    (hg'_meas : ∀ i : Fin n, StronglyMeasurable[ℋ i.succ]
      (fun ω ↦ g' i (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).x -
        gStochGrad t i ω (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).x))
    (hf_cond : ∀ i : Fin n,
      P[fun ω ↦ f' i (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).x -
        fStochGrad t i ω (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).x |
        ℋ i.castSucc] =ᵐ[P] 0)
    (hg_cond : ∀ i : Fin n,
      P[fun ω ↦ g' i (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).x -
        gStochGrad t i ω (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).x |
        ℋ i.castSucc] =ᵐ[P] 0) :
    let iter := stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0
    let gHat := stochSafeEFGHat n gStoch (fun s ω ↦ (iter s ω).x)
    Integrable (fun ω ↦ Real.exp (stochSafeEFZ n γ c δ M w f g gHat iter xStar t ω)) P ∧
      P[fun ω ↦ Real.exp (stochSafeEFZ n γ c δ M w f g gHat iter xStar t ω) | ℱ t] ≤ᵐ[P]
        fun _ ↦ Real.exp (24 * M ^ 2 * γ ^ 2 * wt) := by
  have h := stochSafeEF_one_step_condExp_exp_Z_le_of (mΩ := mΩ) (𝒢 := 𝒢) (k := 48) (by norm_num) hn
    hγ hM hwt_nn hwt_le hCi hf hg hf' hg' hfStoch hgStoch x0 xStar hℱ𝒢 hℋ0 hℋ_mono hℋ_le w hwt_eq
    hx_t he_t hx_next he_next hgHat_meas hf'_meas hg'_meas hf_cond hg_cond
  simpa only [stochSafeEFZ, show ((48 : ℝ) / 2) = 24 by norm_num] using h

/-- **Parameterized Theorem F.3 (`\label{th:theorem_stoch}`, `k ≥ 24`)**:
backward induction yields for every $t \le T$:
$$\mathbb{E}[\exp(S_t^{(k)}) \mid \mathcal{F}_t] \le
  \exp\left(\frac{k}{2} M^2 \sum_{l=t}^{T-1} \gamma^2 w_l\right) \quad \text{a.e.}$$ -/
theorem stochSafeEF_theorem_stoch_of {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {k : ℝ} (hk : 24 ≤ k) {n T : ℕ} (hn : 0 < n) {γ c δ M : ℝ} (hγ : 0 ≤ γ) (hM : 0 < M)
    {w : ℕ → ℝ} (hw_nn : ∀ l < T, 0 ≤ w l) (hw_le : ∀ l < T, γ ^ 2 * w l ≤ (n : ℝ) / (32 * M ^ 2))
    {Ci : Fin n → E → E} {f g : Fin n → E → ℝ} {f' g' : Fin n → E → E}
    {gStoch : ℕ → Fin n → Ω → E → ℝ} {fStochGrad gStochGrad : ℕ → Fin n → Ω → E → E}
    (hCi : ∀ i : Fin n, IsContractiveCompressor δ (Ci i))
    (hCi_meas : ∀ i : Fin n, Measurable (Ci i))
    (hf : ∀ i : Fin n, IsConvexSubgradOracle (f i) (f' i))
    (hg : ∀ i : Fin n, IsConvexSubgradOracle (g i) (g' i))
    (hf' : ∀ i : Fin n, HasBoundedSubgradOracle M (f' i))
    (hg' : ∀ i : Fin n, HasBoundedSubgradOracle M (g' i))
    (hf'_meas : ∀ i : Fin n, Measurable (f' i)) (hg'_meas : ∀ i : Fin n, Measurable (g' i))
    (hfStoch : ∀ s ω (i : Fin n), HasBoundedSubgradOracle M (fStochGrad s i ω))
    (hgStoch : ∀ s ω (i : Fin n), HasBoundedSubgradOracle M (gStochGrad s i ω))
    (x0 xStar : E) {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω}
    {ℋ : ℕ → Fin (n + 1) → MeasurableSpace Ω}
    (hℱ𝒢 : ∀ t < T, ℱ t ≤ 𝒢 t) (hℋ0 : ∀ t < T, ℋ t 0 = 𝒢 t)
    (hℋ_mono : ∀ t < T, Monotone (ℋ t)) (hℋ_le : ∀ t < T, ℋ t (Fin.last n) ≤ ℱ (t + 1))
    (hgStoch_meas : ∀ t < T, ∀ i : Fin n,
      @Measurable (Ω × E) ℝ ((𝒢 t).prod inferInstance) _ (fun p ↦ gStoch t i p.1 p.2))
    (hfStoch_meas : ∀ t < T, ∀ i : Fin n,
      @Measurable (Ω × E) E ((ℋ t i.succ).prod inferInstance) _ (fun p ↦ fStochGrad t i p.1 p.2))
    (hgStochGrad_meas : ∀ t < T, ∀ i : Fin n,
      @Measurable (Ω × E) E ((ℋ t i.succ).prod inferInstance) _
        (fun p ↦ gStochGrad t i p.1 p.2))
    (hf_cond : ∀ t < T, ∀ i : Fin n,
      P[fun ω ↦ f' i (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).x -
        fStochGrad t i ω (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).x |
        ℋ t i.castSucc] =ᵐ[P] 0)
    (hg_cond : ∀ t < T, ∀ i : Fin n,
      P[fun ω ↦ g' i (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).x -
        gStochGrad t i ω (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).x |
        ℋ t i.castSucc] =ᵐ[P] 0)
    {t : ℕ} (ht : t ≤ T) :
    let iter := stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0
    let gHat := stochSafeEFGHat n gStoch (fun s ω ↦ (iter s ω).x)
    Integrable (fun ω ↦ Real.exp (stochSafeEFSumOf k n γ c δ M w f g gHat iter xStar t T ω)) P ∧
      P[fun ω ↦ Real.exp (stochSafeEFSumOf k n γ c δ M w f g gHat iter xStar t T ω) | ℱ t] ≤ᵐ[P]
        fun _ ↦ Real.exp ((k / 2) * M ^ 2 * ∑ l ∈ Finset.Ico t T, γ ^ 2 * w l) := by
  intro iter gHat
  have h𝒢ℱ : ∀ s < T, 𝒢 s ≤ ℱ (s + 1) := fun s hs ↦
    (hℋ0 s hs ▸ hℋ_mono s hs (Fin.zero_le (Fin.last n))).trans (hℋ_le s hs)
  have hlift : ∀ {Φ : ℕ → Fin n → Ω → E → E}, (∀ s < T, ∀ i : Fin n,
        @Measurable (Ω × E) E ((ℋ s i.succ).prod inferInstance) _ (fun p ↦ Φ s i p.1 p.2)) →
      ∀ s < T, ∀ i : Fin n,
        @Measurable (Ω × E) E ((ℱ (s + 1)).prod inferInstance) _ (fun p ↦ Φ s i p.1 p.2) :=
    fun hΦ s hs i ↦ (hΦ s hs i).mono
      (MeasurableSpace.prod_mono ((hℋ_mono s hs (Fin.le_last i.succ)).trans (hℋ_le s hs)) le_rfl)
      le_rfl
  obtain ⟨hstate_meas, hgHat_meas⟩ := stronglyMeasurable_stochSafeEFIter x0 hℱ𝒢 h𝒢ℱ hCi_meas
    hgStoch_meas (hlift hfStoch_meas) (hlift hgStochGrad_meas)
  suffices hback : ∀ d : ℕ, d ≤ T →
      Integrable (fun ω ↦
        Real.exp (stochSafeEFSumOf k n γ c δ M w f g gHat iter xStar (T - d) T ω)) P ∧
      P[fun ω ↦ Real.exp (stochSafeEFSumOf k n γ c δ M w f g gHat iter xStar (T - d) T ω) |
          ℱ (T - d)] ≤ᵐ[P]
        fun _ ↦ Real.exp ((k / 2) * M ^ 2 * ∑ l ∈ Finset.Ico (T - d) T, γ ^ 2 * w l) by
    have hd := hback (T - t) (Nat.sub_le T t); rwa [Nat.sub_sub_self ht] at hd
  intro d hd
  induction d with
  | zero =>
      simp only [Nat.sub_zero, stochSafeEFSumOf_self, Real.exp_zero, Finset.Ico_self,
        Finset.sum_empty, mul_zero]
      rw [condExp_const (μ := P) (ℱ.le T) (1 : ℝ)]
      exact ⟨integrable_const 1, Filter.Eventually.of_forall fun _ ↦ le_rfl⟩
  | succ d ih =>
      obtain ⟨ih_int, ih_ce⟩ := ih (Nat.le_of_succ_le hd)
      set s := T - (d + 1)
      have hsT : s < T :=
        Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ d) hd) (Nat.zero_lt_succ d)
      have hs_succ : s + 1 = T - d := by omega
      obtain ⟨hx_s, he_s⟩ := hstate_meas s hsT.le
      obtain ⟨hx_s1, he_s1⟩ := hstate_meas (s + 1) hsT
      have hgrad_m : ∀ {φ' : Fin n → E → E} {Φ : ℕ → Fin n → Ω → E → E},
          (∀ i, Measurable (φ' i)) → (∀ s < T, ∀ i : Fin n,
            @Measurable (Ω × E) E ((ℋ s i.succ).prod inferInstance) _ (fun p ↦ Φ s i p.1 p.2)) →
          ∀ i : Fin n, StronglyMeasurable[ℋ s i.succ]
            (fun ω ↦ φ' i (iter s ω).x - Φ s i ω (iter s ω).x) := fun hφ' hΦ i ↦ by
        have hx_ℋ : Measurable[ℋ s i.succ] (fun ω ↦ (iter s ω).x) := hx_s.measurable.mono
          ((hℱ𝒢 s hsT).trans (hℋ0 s hsT ▸ hℋ_mono s hsT (Fin.zero_le i.succ))) le_rfl
        exact ((hφ' i).comp hx_ℋ).stronglyMeasurable.sub
          (stronglyMeasurable_comp_joint (hΦ s hsT i) hx_ℋ)
      obtain ⟨hZ_int, hZ_ce⟩ := stochSafeEF_one_step_condExp_exp_Z_le_of hk hn hγ hM (hw_nn s hsT)
        (hw_le s hsT) hCi hf hg hf' hg' hfStoch hgStoch x0 xStar (hℱ𝒢 s hsT) (hℋ0 s hsT)
        (hℋ_mono s hsT) (hℋ_le s hsT) w rfl hx_s he_s hx_s1 he_s1 (hgHat_meas s hsT)
        (hgrad_m hf'_meas hfStoch_meas) (hgrad_m hg'_meas hgStochGrad_meas)
        (hf_cond s hsT) (hg_cond s hsT)
      have hsplit :
          (fun ω ↦ Real.exp (stochSafeEFSumOf k n γ c δ M w f g gHat iter xStar s T ω)) =
          fun ω ↦ Real.exp (stochSafeEFZOf k n γ c δ M w f g gHat iter xStar s ω) *
            Real.exp (stochSafeEFSumOf k n γ c δ M w f g gHat iter xStar (s + 1) T ω) := by
        ext ω; rw [stochSafeEFSumOf_step k n γ c δ M w f g gHat iter xStar hsT ω, Real.exp_add]
      have hZ_meas' : AEStronglyMeasurable[ℱ (s + 1)]
          (fun ω ↦ Real.exp (stochSafeEFZOf k n γ c δ M w f g gHat iter xStar s ω)) P :=
        (Real.continuous_exp.comp_stronglyMeasurable
          (stronglyMeasurable_stochSafeEFZOf k hn w hf hg hf' hg' xStar (ℱ.mono (Nat.le_succ s))
            (h𝒢ℱ s hsT) hx_s he_s hx_s1 he_s1 (hgHat_meas s hsT))).aestronglyMeasurable
      have hS1_ce : P[fun ω ↦ Real.exp (stochSafeEFSumOf k n γ c δ M w f g gHat iter xStar
            (s + 1) T ω) | ℱ (s + 1)] ≤ᵐ[P]
          fun _ ↦ Real.exp ((k / 2) * M ^ 2 * ∑ l ∈ Finset.Ico (s + 1) T, γ ^ 2 * w l) := by
        simpa only [hs_succ] using ih_ce
      rw [hsplit]
      refine ⟨integrable_mul_of_condExp_le_const (ℱ.le (s + 1)) hZ_meas'
        (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hZ_int
        (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) (hs_succ ▸ ih_int) hS1_ce, ?_⟩
      filter_upwards [condExp_mul_le_of_le_const (ℱ.mono (Nat.le_succ s)) (ℱ.le (s + 1)) hZ_meas'
        (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hZ_int
        (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) (hs_succ ▸ ih_int) hS1_ce,
        hZ_ce] with ω h1 h2
      calc P[fun ω ↦ Real.exp (stochSafeEFZOf k n γ c δ M w f g gHat iter xStar s ω) *
            Real.exp (stochSafeEFSumOf k n γ c δ M w f g gHat iter xStar (s + 1) T ω) | ℱ s] ω
        _ ≤ Real.exp ((k / 2) * M ^ 2 * ∑ l ∈ Finset.Ico (s + 1) T, γ ^ 2 * w l) *
              Real.exp ((k / 2) * M ^ 2 * γ ^ 2 * w s) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
        _ = Real.exp ((k / 2) * M ^ 2 * ∑ l ∈ Finset.Ico s T, γ ^ 2 * w l) := by
            rw [← Real.exp_add, Finset.sum_eq_sum_Ico_succ_bot hsT]; congr 1; ring

/-- **Theorem F.3** of `arXiv:2505.06053v1` (repaired):
under the two-stage filtration `ℱ t ≤ 𝒢 t ≤ ℋ t ≤ ℱ (t + 1)` and weight condition
`γ ^ 2 * w l ≤ n / (32 * M ^ 2)`, backward induction gives for every $t \le T$:
$$\mathbb{E}[\exp(S_t) \mid \mathcal{F}_t] \le
  \exp\left(24 M^2 \sum_{l=t}^{T-1} \gamma^2 w_l\right) \quad \text{a.e.}$$ -/
theorem stochSafeEF_theorem_stoch {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {n T : ℕ} (hn : 0 < n) {γ c δ M : ℝ} (hγ : 0 ≤ γ) (hM : 0 < M)
    {w : ℕ → ℝ} (hw_nn : ∀ l < T, 0 ≤ w l) (hw_le : ∀ l < T, γ ^ 2 * w l ≤ (n : ℝ) / (32 * M ^ 2))
    {Ci : Fin n → E → E} {f g : Fin n → E → ℝ} {f' g' : Fin n → E → E}
    {gStoch : ℕ → Fin n → Ω → E → ℝ} {fStochGrad gStochGrad : ℕ → Fin n → Ω → E → E}
    (hCi : ∀ i : Fin n, IsContractiveCompressor δ (Ci i))
    (hCi_meas : ∀ i : Fin n, Measurable (Ci i))
    (hf : ∀ i : Fin n, IsConvexSubgradOracle (f i) (f' i))
    (hg : ∀ i : Fin n, IsConvexSubgradOracle (g i) (g' i))
    (hf' : ∀ i : Fin n, HasBoundedSubgradOracle M (f' i))
    (hg' : ∀ i : Fin n, HasBoundedSubgradOracle M (g' i))
    (hf'_meas : ∀ i : Fin n, Measurable (f' i)) (hg'_meas : ∀ i : Fin n, Measurable (g' i))
    (hfStoch : ∀ s ω (i : Fin n), HasBoundedSubgradOracle M (fStochGrad s i ω))
    (hgStoch : ∀ s ω (i : Fin n), HasBoundedSubgradOracle M (gStochGrad s i ω))
    (x0 xStar : E) {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω}
    {ℋ : ℕ → Fin (n + 1) → MeasurableSpace Ω}
    (hℱ𝒢 : ∀ t < T, ℱ t ≤ 𝒢 t) (hℋ0 : ∀ t < T, ℋ t 0 = 𝒢 t)
    (hℋ_mono : ∀ t < T, Monotone (ℋ t)) (hℋ_le : ∀ t < T, ℋ t (Fin.last n) ≤ ℱ (t + 1))
    (hgStoch_meas : ∀ t < T, ∀ i : Fin n,
      @Measurable (Ω × E) ℝ ((𝒢 t).prod inferInstance) _ (fun p ↦ gStoch t i p.1 p.2))
    (hfStoch_meas : ∀ t < T, ∀ i : Fin n,
      @Measurable (Ω × E) E ((ℋ t i.succ).prod inferInstance) _ (fun p ↦ fStochGrad t i p.1 p.2))
    (hgStochGrad_meas : ∀ t < T, ∀ i : Fin n,
      @Measurable (Ω × E) E ((ℋ t i.succ).prod inferInstance) _
        (fun p ↦ gStochGrad t i p.1 p.2))
    (hf_cond : ∀ t < T, ∀ i : Fin n,
      P[fun ω ↦ f' i (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).x -
        fStochGrad t i ω (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).x |
        ℋ t i.castSucc] =ᵐ[P] 0)
    (hg_cond : ∀ t < T, ∀ i : Fin n,
      P[fun ω ↦ g' i (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).x -
        gStochGrad t i ω (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).x |
        ℋ t i.castSucc] =ᵐ[P] 0)
    {t : ℕ} (ht : t ≤ T) :
    let iter := stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0
    let gHat := stochSafeEFGHat n gStoch (fun s ω ↦ (iter s ω).x)
    Integrable (fun ω ↦ Real.exp (stochSafeEFSum n γ c δ M w f g gHat iter xStar t T ω)) P ∧
      P[fun ω ↦ Real.exp (stochSafeEFSum n γ c δ M w f g gHat iter xStar t T ω) | ℱ t] ≤ᵐ[P]
        fun _ ↦ Real.exp (24 * M ^ 2 * ∑ l ∈ Finset.Ico t T, γ ^ 2 * w l) := by
  have h := stochSafeEF_theorem_stoch_of (mΩ := mΩ) (k := 48) (by norm_num) hn hγ hM hw_nn hw_le
    hCi hCi_meas hf hg hf' hg' hf'_meas hg'_meas hfStoch hgStoch x0 xStar hℱ𝒢 hℋ0 hℋ_mono hℋ_le
    hgStoch_meas hfStoch_meas hgStochGrad_meas hf_cond hg_cond ht
  simpa only [stochSafeEFSum, show ((48 : ℝ) / 2) = 24 by norm_num] using h

end TheoremF3

end Papers.arxiv_2505_06053
