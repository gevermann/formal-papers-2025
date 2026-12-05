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

public import Papers.arxiv_2505_06053.StochasticSafeEF

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Real

/-!
# Backward Weight Schedule and Repaired Corollary F.4 for Stochastic Safe-EF

Formalization of the Section 5 expectation-oracle bridge and Appendix F backward weight schedule
and repaired Corollary F.4 of `arXiv:2505.06053v1`:

1. **Expectation-oracle convexity and boundedness bridge**: Bochner expectation preserves
   $M$-bounded subgradient oracles (`hasBoundedSubgradOracle_integral`) and global convex
   subgradient oracles (`isConvexSubgradOracle_integral`).
2. **Backward weight schedule and weighted ergodic iterate**: constants `stochSafeEFC1Of` /
   `stochSafeEFC1`, backward weight recursion `stochSafeEFWeightAux`, `stochSafeEFWeight`,
   normalized weights `stochSafeEFNormWeight`, interval bounds, drift-canceling recursion, and
   weighted ergodic iterate `stochSafeEFWeightedAvgIter` with Jensen and
   concentration-perturbed constraint bounds.
3. **Repaired Corollary F.4**: weighted cumulative regret
   `stochSafeEFWeightedRegret`, high-probability bounds `stochSafeEFRegretBoundOf` /
   `stochSafeEFRegretBound`, deterministic telescoping `stochSafeEFSumOf_zero_ge` /
   `stochSafeEFSum_zero_ge`, high-probability weighted regret bounds `stochSafeEF_cor_g5_of` /
   `stochSafeEF_cor_g5`, and unweighted specialization `stochSafeEF_cor_g5_unweighted_of_nonneg`.

All declarations live in `namespace Papers.arxiv_2505_06053` under standard Lean axioms.

## Source correspondence

From `main.tex` (`arXiv:2505.06053v1`):

- `\label{eq:problem_stochastic}`,
  `\label{asmp:stoch_convexity}` (Section 5, lines 385–412):
  `hasBoundedSubgradOracle_integral`, `isConvexSubgradOracle_integral`.
- `\label{eq:def_C1}` and weight recursion (Appendix F, lines 2148–2169):
  `stochSafeEFC1Of`, `stochSafeEFC1`, `stochSafeEFWeightAux`, `stochSafeEFWeight`,
  `stochSafeEFNormWeight`, `stochSafeEFWeightAux_bounds`, `stochSafeEFWeight_le_repaired`,
  `stochSafeEFWeight_mem_Icc`, `stochSafeEFNormWeight_mem_Icc`, `stochSafeEFWeight_rec_of`,
  `stochSafeEFWeight_rec`, `stochSafeEFWeight_zero_add_V_le_of`,
  `stochSafeEFWeight_zero_add_V_le`, `stochSafeEFWeight_gamma_sq_le_of`,
  `stochSafeEFWeight_gamma_sq_le`, `stochSafeEFWeightedAvgIter`.
- `\label{cor:g5}` (Appendix F, Corollary F.4, lines 2094–2208):
  `stochSafeEFWeightedRegret`, `stochSafeEFRegretBoundOf`, `stochSafeEFRegretBound`,
  `stochSafeEFSumOf_zero_ge`, `stochSafeEFSum_zero_ge`, `stochSafeEF_cor_g5_compl_le_of`,
  `stochSafeEF_cor_g5_compl_le`, `stochSafeEF_cor_g5_of`, `stochSafeEF_cor_g5`,
  `stochSafeEF_cor_g5_unweighted_of_nonneg`.

## Formalization Notes

See `README.md#formalization-notes` for the $0$-indexed weight bound denominator
$C_1 + \frac{C_1}{T}(t + 1)$ and the weighted ergodic iterate $\overline{x}_w^T$ avoiding negative
sign flips of $f(x^t) - f(x^*)$ when $x^t$ is slightly infeasible.
-/

@[expose] public section

open MeasureTheory Filter Finset BigOperators Optimization
open scoped ENNReal InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2505_06053

/-! ### 1. Expectation-oracle convexity and boundedness bridge -/

section ExpectationOracles

/-- Bochner expectation against a probability measure preserves $M$-bounded subgradient oracles. -/
theorem hasBoundedSubgradOracle_integral {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E] {M : ℝ}
    {Φ' : Ω → E → E} (hΦ' : ∀ ω, HasBoundedSubgradOracle M (Φ' ω)) :
    HasBoundedSubgradOracle M (fun x ↦ ∫ ω, Φ' ω x ∂P) := fun x ↦ by
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := P) (Filter.Eventually.of_forall fun ω ↦ hΦ' ω x)

/-- Bochner integration preserves global convex subgradient oracles whenever all pointwise
evaluations and subgradients are integrable. -/
theorem isConvexSubgradOracle_integral {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Φ : Ω → E → ℝ} {Φ' : Ω → E → E}
    (hΦ : ∀ ω, IsConvexSubgradOracle (Φ ω) (Φ' ω))
    (hΦ_int : ∀ x, Integrable (fun ω ↦ Φ ω x) P)
    (hΦ'_int : ∀ x, Integrable (fun ω ↦ Φ' ω x) P) :
    IsConvexSubgradOracle (fun x ↦ ∫ ω, Φ ω x ∂P) (fun x ↦ ∫ ω, Φ' ω x ∂P) := fun x y ↦ by
  let L : E →L[ℝ] ℝ := innerSL ℝ (y - x)
  have hL_int : Integrable (fun ω ↦ ⟪Φ' ω x, y - x⟫_ℝ) P :=
    (L.integrable_comp (hΦ'_int x)).congr
      (Filter.Eventually.of_forall fun ω ↦ real_inner_comm (Φ' ω x) (y - x))
  have hL_comm : ⟪∫ ω, Φ' ω x ∂P, y - x⟫_ℝ = ∫ ω, ⟪Φ' ω x, y - x⟫_ℝ ∂P := by
    calc ⟪∫ ω, Φ' ω x ∂P, y - x⟫_ℝ
      _ = L (∫ ω, Φ' ω x ∂P) := real_inner_comm (y - x) _
      _ = ∫ ω, L (Φ' ω x) ∂P := (L.integral_comp_comm (hΦ'_int x)).symm
      _ = ∫ ω, ⟪Φ' ω x, y - x⟫_ℝ ∂P :=
          integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ real_inner_comm _ (y - x))
  rw [hL_comm, ← integral_add (hΦ_int x) hL_int]
  exact integral_mono ((hΦ_int x).add hL_int) (hΦ_int y) fun ω ↦ hΦ ω x y

end ExpectationOracles

/-! ### 2. Weight schedule and weighted ergodic iterate -/

section WeightSchedule

/-- Parameterized normalization constant $C_1^{(k)} = \frac{k \widetilde{\gamma}^2 M^2}{n}$
for the backward weight schedule of stochastic `Safe-EF` ($k = 48$ in `eq:def_C1`, tight $k = 24$
from the $3/2$ Liu–Zhou–Orabona bound). -/
noncomputable def stochSafeEFC1Of (k : ℝ) (n : ℕ) (γtilde M : ℝ) : ℝ :=
  k * γtilde ^ 2 * M ^ 2 / (n : ℝ)

/-- Definitional unfolding of `stochSafeEFC1Of`. -/
theorem stochSafeEFC1Of_def (k : ℝ) (n : ℕ) (γtilde M : ℝ) :
    stochSafeEFC1Of k n γtilde M = k * γtilde ^ 2 * M ^ 2 / (n : ℝ) := rfl

@[simp, grind =] theorem stochSafeEFC1Of_apply (k : ℝ) (n : ℕ) (γtilde M : ℝ) :
    stochSafeEFC1Of k n γtilde M = k * γtilde ^ 2 * M ^ 2 / (n : ℝ) := rfl

/-- Positivity of `stochSafeEFC1Of` when $k, n, \widetilde{\gamma}, M > 0$. -/
theorem stochSafeEFC1Of_pos {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) {γtilde M : ℝ}
    (hγtilde : 0 < γtilde) (hM : 0 < M) : 0 < stochSafeEFC1Of k n γtilde M := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn; rw [stochSafeEFC1Of_def]; positivity

/-- Normalization constant $C_1 = \frac{48 \widetilde{\gamma}^2 M^2}{n}$ for the backward weight
schedule of stochastic `Safe-EF`. -/
noncomputable def stochSafeEFC1 (n : ℕ) (γtilde M : ℝ) : ℝ :=
  stochSafeEFC1Of 48 n γtilde M

/-- Definitional unfolding of `stochSafeEFC1`. -/
theorem stochSafeEFC1_def (n : ℕ) (γtilde M : ℝ) :
    stochSafeEFC1 n γtilde M = 48 * γtilde ^ 2 * M ^ 2 / (n : ℝ) := rfl

@[simp, grind =] theorem stochSafeEFC1_apply (n : ℕ) (γtilde M : ℝ) :
    stochSafeEFC1 n γtilde M = 48 * γtilde ^ 2 * M ^ 2 / (n : ℝ) := rfl

/-- Positivity of `stochSafeEFC1` when $n, \widetilde{\gamma}, M > 0$. -/
theorem stochSafeEFC1_pos {n : ℕ} (hn : 0 < n) {γtilde M : ℝ} (hγtilde : 0 < γtilde)
    (hM : 0 < M) : 0 < stochSafeEFC1 n γtilde M :=
  stochSafeEFC1Of_pos (by norm_num) hn hγtilde hM

/-- Forward auxiliary sequence $u_k$ with $u_0 = \frac{1}{2 C_1}$ and
$u_{k+1} = u_k + \frac{C_1}{T} u_k^2$ generating the backward weights $w_t = u_{T - 1 - t}$. -/
noncomputable def stochSafeEFWeightAux (C1 : ℝ) (T : ℕ) : ℕ → ℝ
  | 0 => 1 / (2 * C1)
  | k + 1 => stochSafeEFWeightAux C1 T k + C1 / (T : ℝ) * (stochSafeEFWeightAux C1 T k) ^ 2

@[simp, grind =] theorem stochSafeEFWeightAux_zero (C1 : ℝ) (T : ℕ) :
    stochSafeEFWeightAux C1 T 0 = 1 / (2 * C1) := rfl

@[simp, grind =] theorem stochSafeEFWeightAux_succ (C1 : ℝ) (T k : ℕ) :
    stochSafeEFWeightAux C1 T (k + 1) =
      stochSafeEFWeightAux C1 T k + C1 / (T : ℝ) * (stochSafeEFWeightAux C1 T k) ^ 2 := rfl

/-- Backward weight schedule $w_t = u_{T - 1 - t}$ for $0 \le t < T$. -/
noncomputable def stochSafeEFWeight (C1 : ℝ) (T t : ℕ) : ℝ :=
  stochSafeEFWeightAux C1 T (T - 1 - t)

/-- Definitional unfolding of `stochSafeEFWeight`. -/
theorem stochSafeEFWeight_def (C1 : ℝ) (T t : ℕ) :
    stochSafeEFWeight C1 T t = stochSafeEFWeightAux C1 T (T - 1 - t) := rfl

@[simp, grind =] theorem stochSafeEFWeight_apply (C1 : ℝ) (T t : ℕ) :
    stochSafeEFWeight C1 T t = stochSafeEFWeightAux C1 T (T - 1 - t) := rfl

/-- Normalized weight $\widehat{w}_t = 2 C_1 w_t \in [1, 2]$. -/
noncomputable def stochSafeEFNormWeight (C1 : ℝ) (T t : ℕ) : ℝ :=
  2 * C1 * stochSafeEFWeight C1 T t

/-- Definitional unfolding of `stochSafeEFNormWeight`. -/
theorem stochSafeEFNormWeight_def (C1 : ℝ) (T t : ℕ) :
    stochSafeEFNormWeight C1 T t = 2 * C1 * stochSafeEFWeight C1 T t := rfl

@[simp, grind =] theorem stochSafeEFNormWeight_apply (C1 : ℝ) (T t : ℕ) :
    stochSafeEFNormWeight C1 T t = 2 * C1 * stochSafeEFWeight C1 T t := rfl

/-- Sharp lower and upper bounds on `stochSafeEFWeightAux`: for $0 < C_1$, $0 < T$, and $k \le T$,
$\frac{1}{2 C_1} \le u_k \le \frac{T}{C_1 (2 T - k)}$. -/
theorem stochSafeEFWeightAux_bounds {C1 : ℝ} (hC1 : 0 < C1) {T : ℕ} (hT : 0 < T) {k : ℕ}
    (hk : k ≤ T) :
    1 / (2 * C1) ≤ stochSafeEFWeightAux C1 T k ∧
      stochSafeEFWeightAux C1 T k ≤ (T : ℝ) / (C1 * (2 * (T : ℝ) - (k : ℝ))) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  induction k with
  | zero =>
      simp only [stochSafeEFWeightAux_zero, Nat.cast_zero, sub_zero, le_rfl, true_and]
      exact le_of_eq (by field_simp [hC1.ne', hT_pos.ne'])
  | succ k ih =>
      have hkT : (k : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast hk
      obtain ⟨hlo, hhi⟩ := ih (Nat.le_of_succ_le hk)
      set a : ℝ := 2 * (T : ℝ) - (k : ℝ)
      have ha1_pos : 0 < a - 1 := by dsimp [a]; linarith
      have ha_pos : 0 < a := by linarith
      have hu_nn : 0 ≤ stochSafeEFWeightAux C1 T k := (by positivity : 0 ≤ 1 / (2 * C1)).trans hlo
      rw [stochSafeEFWeightAux_succ]
      refine ⟨by linarith [show 0 ≤ C1 / (T : ℝ) * (stochSafeEFWeightAux C1 T k) ^ 2 by positivity],
        ?_⟩
      have hsq : (stochSafeEFWeightAux C1 T k) ^ 2 ≤ ((T : ℝ) / (C1 * a)) ^ 2 :=
        pow_le_pow_left₀ hu_nn hhi 2
      have hstep : stochSafeEFWeightAux C1 T k + C1 / (T : ℝ) * (stochSafeEFWeightAux C1 T k) ^ 2 ≤
          (T : ℝ) / (C1 * a) + C1 / (T : ℝ) * ((T : ℝ) / (C1 * a)) ^ 2 :=
        add_le_add hhi (mul_le_mul_of_nonneg_left hsq (by positivity))
      have halg : (T : ℝ) / (C1 * a) + C1 / (T : ℝ) * ((T : ℝ) / (C1 * a)) ^ 2 ≤
          (T : ℝ) / (C1 * (a - 1)) := by
        rw [div_pow, mul_pow]
        have hrew : (T : ℝ) / (C1 * a) + C1 / (T : ℝ) * ((T : ℝ) ^ 2 / (C1 ^ 2 * a ^ 2)) =
            (T : ℝ) * (a + 1) / (C1 * a ^ 2) := by
          field_simp [hC1.ne', hT_pos.ne', ha_pos.ne']
        rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      refine hstep.trans (halg.trans_eq ?_); congr 2; dsimp [a]; push_cast; ring

/-- Terminal weight value $w_{T - 1} = \frac{1}{2 C_1}$. -/
theorem stochSafeEFWeight_last (C1 : ℝ) (T : ℕ) :
    stochSafeEFWeight C1 T (T - 1) = 1 / (2 * C1) := by simp

/-- Repaired $0$-indexed upper bound $w_t \le \frac{1}{C_1 + \frac{C_1}{T}(t + 1)}$ for $t < T$. -/
theorem stochSafeEFWeight_le_repaired {C1 : ℝ} (hC1 : 0 < C1) {T t : ℕ} (ht : t < T) :
    stochSafeEFWeight C1 T t ≤ 1 / (C1 + C1 / (T : ℝ) * ((t : ℝ) + 1)) := by
  have hT : 0 < T := Nat.zero_lt_of_lt ht
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hhi := (stochSafeEFWeightAux_bounds hC1 hT (show T - 1 - t ≤ T by omega)).2
  have hcast : ((T - 1 - t : ℕ) : ℝ) = (T : ℝ) - 1 - (t : ℝ) := by
    have h1 : 1 + t ≤ T := by omega
    rw [Nat.sub_sub, Nat.cast_sub h1, Nat.cast_add, Nat.cast_one]; ring
  rw [stochSafeEFWeight_def]; refine hhi.trans_eq ?_; rw [hcast]
  have hden : C1 + C1 / (T : ℝ) * ((t : ℝ) + 1) > 0 := by positivity
  have hden2 : 2 * (T : ℝ) - ((T : ℝ) - 1 - (t : ℝ)) > 0 := by
    linarith [Nat.cast_nonneg (α := ℝ) t]
  rw [div_eq_div_iff (by positivity) hden.ne']; field_simp [hT_pos.ne']; ring

/-- Two-sided uniform enclosure $\frac{1}{2 C_1} \le w_t \le \frac{1}{C_1}$ for $t < T$. -/
theorem stochSafeEFWeight_mem_Icc {C1 : ℝ} (hC1 : 0 < C1) {T t : ℕ} (ht : t < T) :
    1 / (2 * C1) ≤ stochSafeEFWeight C1 T t ∧ stochSafeEFWeight C1 T t ≤ 1 / C1 := by
  have hT : 0 < T := Nat.zero_lt_of_lt ht
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hnn : 0 ≤ C1 / (T : ℝ) * ((t : ℝ) + 1) := by positivity
  exact ⟨by rw [stochSafeEFWeight_def]; exact (stochSafeEFWeightAux_bounds hC1 hT (by omega)).1,
    (stochSafeEFWeight_le_repaired hC1 ht).trans (one_div_le_one_div_of_le hC1 (by linarith))⟩

/-- Normalized weights satisfy $1 \le \widehat{w}_t \le 2$ for $t < T$. -/
theorem stochSafeEFNormWeight_mem_Icc {C1 : ℝ} (hC1 : 0 < C1) {T t : ℕ} (ht : t < T) :
    1 ≤ stochSafeEFNormWeight C1 T t ∧ stochSafeEFNormWeight C1 T t ≤ 2 := by
  obtain ⟨hlo, hhi⟩ := stochSafeEFWeight_mem_Icc hC1 ht
  rw [stochSafeEFNormWeight_def]
  exact ⟨(by field_simp [hC1.ne'] : (1 : ℝ) = 2 * C1 * (1 / (2 * C1))).trans_le
      (mul_le_mul_of_nonneg_left hlo (by positivity)),
    (mul_le_mul_of_nonneg_left hhi (by positivity)).trans_eq (by field_simp [hC1.ne'])⟩

private lemma stochSafeEFVOf_eq_C1Of_div_T {k : ℝ} {n T : ℕ} (hT : 0 < T) (γtilde M u : ℝ) :
    stochSafeEFVOf k n (γtilde / Real.sqrt (T : ℝ)) M u =
      stochSafeEFC1Of k n γtilde M / (T : ℝ) * u ^ 2 := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  rw [stochSafeEFVOf_def, stochSafeEFC1Of_def, div_pow, Real.sq_sqrt hT_pos.le]
  field_simp [hT_pos.ne']

/-- Exact backward drift-canceling recursion $w_{t+1} + v_{t+1}^{(k)} = w_t$ for $t + 1 < T$. -/
theorem stochSafeEFWeight_rec_of (k : ℝ) {n T t : ℕ} (ht : t + 1 < T) (γtilde M : ℝ) :
    let γ := γtilde / Real.sqrt (T : ℝ)
    let C1 := stochSafeEFC1Of k n γtilde M
    stochSafeEFWeight C1 T (t + 1) + stochSafeEFVOf k n γ M (stochSafeEFWeight C1 T (t + 1)) =
      stochSafeEFWeight C1 T t := by
  intro γ C1; have hT : 0 < T := by omega
  have hsub : T - 1 - t = (T - 1 - (t + 1)) + 1 := by omega
  rw [stochSafeEFWeight_def C1 T t, hsub, stochSafeEFWeightAux_succ, ← stochSafeEFWeight_def,
    stochSafeEFVOf_eq_C1Of_div_T hT γtilde M]

/-- Exact backward drift-canceling recursion $w_{t+1} + v_{t+1} = w_t$ for $t + 1 < T$. -/
theorem stochSafeEFWeight_rec {n T t : ℕ} (ht : t + 1 < T) (γtilde M : ℝ) :
    let γ := γtilde / Real.sqrt (T : ℝ)
    let C1 := stochSafeEFC1 n γtilde M
    stochSafeEFWeight C1 T (t + 1) + stochSafeEFV n γ M (stochSafeEFWeight C1 T (t + 1)) =
      stochSafeEFWeight C1 T t := by
  have h := stochSafeEFWeight_rec_of (n := n) 48 ht γtilde M
  simpa only [stochSafeEFC1_def, stochSafeEFC1Of_def, stochSafeEFV_def, stochSafeEFVOf_def] using h

/-- Boundary inequality $w_0 + v_0^{(k)} \le \frac{1}{C_1^{(k)}}$ at $t = 0$. -/
theorem stochSafeEFWeight_zero_add_V_le_of {k : ℝ} (hk : 0 < k) {n T : ℕ} (hn : 0 < n)
    (hT : 0 < T) {γtilde M : ℝ} (hγtilde : 0 < γtilde) (hM : 0 < M) :
    let γ := γtilde / Real.sqrt (T : ℝ)
    let C1 := stochSafeEFC1Of k n γtilde M
    stochSafeEFWeight C1 T 0 + stochSafeEFVOf k n γ M (stochSafeEFWeight C1 T 0) ≤ 1 / C1 := by
  intro γ C1; have hC1 : 0 < C1 := stochSafeEFC1Of_pos hk hn hγtilde hM
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have huT : stochSafeEFWeight C1 T 0 + stochSafeEFVOf k n γ M (stochSafeEFWeight C1 T 0) =
      stochSafeEFWeightAux C1 T T := by
    rw [stochSafeEFVOf_eq_C1Of_div_T hT γtilde M, stochSafeEFWeight_def,
      ← stochSafeEFWeightAux_succ, show (T - 1 - 0) + 1 = T by omega]
  rw [huT]; refine (stochSafeEFWeightAux_bounds hC1 hT le_rfl).2.trans_eq ?_
  field_simp [hC1.ne', hT_pos.ne']; ring

/-- Boundary inequality $w_0 + v_0 \le \frac{1}{C_1}$ at $t = 0$. -/
theorem stochSafeEFWeight_zero_add_V_le {n T : ℕ} (hn : 0 < n) (hT : 0 < T) {γtilde M : ℝ}
    (hγtilde : 0 < γtilde) (hM : 0 < M) :
    let γ := γtilde / Real.sqrt (T : ℝ)
    let C1 := stochSafeEFC1 n γtilde M
    stochSafeEFWeight C1 T 0 + stochSafeEFV n γ M (stochSafeEFWeight C1 T 0) ≤ 1 / C1 := by
  have h := stochSafeEFWeight_zero_add_V_le_of (k := 48) (by norm_num) hn hT hγtilde hM
  simpa only [stochSafeEFC1_def, stochSafeEFC1Of_def, stochSafeEFV_def, stochSafeEFVOf_def] using h

/-- Parameterized step-size/weight condition $\gamma^2 w_t \le \frac{n}{32 M^2}$ for all
$k \ge 24$ and $T \ge 1$ (splitting $T = 1$, where $w_0 = \frac{1}{2 C_1}$, from $T \ge 2$). -/
theorem stochSafeEFWeight_gamma_sq_le_of {k : ℝ} (hk : 24 ≤ k) {n T t : ℕ} (hn : 0 < n)
    (ht : t < T) {γtilde M : ℝ} (hγtilde : 0 < γtilde) (hM : 0 < M) :
    let γ := γtilde / Real.sqrt (T : ℝ)
    let C1 := stochSafeEFC1Of k n γtilde M
    γ ^ 2 * stochSafeEFWeight C1 T t ≤ (n : ℝ) / (32 * M ^ 2) := by
  intro γ C1
  have hk_pos : 0 < k := by linarith
  have hT : 0 < T := Nat.zero_lt_of_lt ht
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hC1 : 0 < C1 := stochSafeEFC1Of_pos hk_pos hn hγtilde hM
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hγ_sq : γ ^ 2 = γtilde ^ 2 / (T : ℝ) := by
    dsimp [γ]; rw [div_pow, Real.sq_sqrt hT_pos.le]
  by_cases hT1 : T = 1
  · subst hT1
    have ht0 : t = 0 := Nat.lt_one_iff.mp ht
    subst ht0
    have hw0 : stochSafeEFWeight C1 1 0 = 1 / (2 * C1) := by simp
    calc γ ^ 2 * stochSafeEFWeight C1 1 0
      _ = (γtilde ^ 2 / (1 : ℝ)) * (1 / (2 * C1)) := by rw [hγ_sq, hw0]; norm_num
      _ = (n : ℝ) / (2 * k * M ^ 2) := by
          dsimp [C1, stochSafeEFC1Of]
          field_simp [hk_pos.ne', hγtilde.ne', hM.ne', hn_pos.ne']
      _ ≤ (n : ℝ) / (32 * M ^ 2) := div_le_div_of_nonneg_left (Nat.cast_nonneg n)
          (by positivity) (by nlinarith [sq_pos_of_pos hM])
  · have hT2 : 2 ≤ T := by omega
    have hT2' : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
    have hkT : (32 : ℝ) ≤ k * (T : ℝ) := by nlinarith
    calc γ ^ 2 * stochSafeEFWeight C1 T t
      _ ≤ (γtilde ^ 2 / (T : ℝ)) * (1 / C1) := by
          rw [hγ_sq]
          exact mul_le_mul_of_nonneg_left (stochSafeEFWeight_mem_Icc hC1 ht).2 (by positivity)
      _ = (n : ℝ) / (k * M ^ 2 * (T : ℝ)) := by
          dsimp [C1, stochSafeEFC1Of]
          field_simp [hT_pos.ne', hk_pos.ne', hγtilde.ne', hM.ne', hn_pos.ne']
      _ ≤ (n : ℝ) / (32 * M ^ 2) := div_le_div_of_nonneg_left (Nat.cast_nonneg n)
          (by positivity) (by nlinarith [sq_pos_of_pos hM, hkT])

/-- Step-size/weight condition $\gamma^2 w_t \le \frac{n}{32 M^2}$ required by Theorem F.3. -/
theorem stochSafeEFWeight_gamma_sq_le {n T t : ℕ} (hn : 0 < n) (ht : t < T) {γtilde M : ℝ}
    (hγtilde : 0 < γtilde) (hM : 0 < M) :
    let γ := γtilde / Real.sqrt (T : ℝ)
    let C1 := stochSafeEFC1 n γtilde M
    γ ^ 2 * stochSafeEFWeight C1 T t ≤ (n : ℝ) / (32 * M ^ 2) := by
  have h := stochSafeEFWeight_gamma_sq_le_of (k := 48) (by norm_num) hn ht hγtilde hM
  simpa only [stochSafeEFC1_def, stochSafeEFC1Of_def] using h

/-- Weighted ergodic iterate
$\overline{x}_w^T(\omega) = \left(\sum_{t \in \mathcal{B}_{\mathrm{stoch}}(\omega)} w_t\right)^{-1}
\sum_{t \in \mathcal{B}_{\mathrm{stoch}}(\omega)} w_t x^t(\omega)$ of stochastic `Safe-EF`. -/
noncomputable def stochSafeEFWeightedAvgIter {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (c : ℝ) (w : ℕ → ℝ) (gHat : ℕ → Ω → ℝ) (x : ℕ → Ω → E) (T : ℕ) (ω : Ω) : E :=
  (∑ t ∈ stochSafeEFFeasibleSteps c gHat T ω, w t)⁻¹ •
    ∑ t ∈ stochSafeEFFeasibleSteps c gHat T ω, w t • x t ω

/-- Definitional unfolding of `stochSafeEFWeightedAvgIter`. -/
theorem stochSafeEFWeightedAvgIter_def {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (c : ℝ) (w : ℕ → ℝ) (gHat : ℕ → Ω → ℝ) (x : ℕ → Ω → E) (T : ℕ) (ω : Ω) :
    stochSafeEFWeightedAvgIter c w gHat x T ω =
      (∑ t ∈ stochSafeEFFeasibleSteps c gHat T ω, w t)⁻¹ •
        ∑ t ∈ stochSafeEFFeasibleSteps c gHat T ω, w t • x t ω := rfl

/-- Jensen inequality for `stochSafeEFWeightedAvgIter` under positive weights on $[0, T)$. -/
theorem convexOn_apply_stochSafeEFWeightedAvgIter_le {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ) {c : ℝ} {w : ℕ → ℝ} {gHat : ℕ → Ω → ℝ}
    {x : ℕ → Ω → E} {T : ℕ} {ω : Ω} (hB : (stochSafeEFFeasibleSteps c gHat T ω).Nonempty)
    (hw : ∀ t < T, 0 < w t) :
    φ (stochSafeEFWeightedAvgIter c w gHat x T ω) ≤
      (∑ t ∈ stochSafeEFFeasibleSteps c gHat T ω, w t)⁻¹ *
        ∑ t ∈ stochSafeEFFeasibleSteps c gHat T ω, w t * φ (x t ω) := by
  set B := stochSafeEFFeasibleSteps c gHat T ω
  have hwB : ∀ t ∈ B, 0 < w t := fun t ht ↦ hw t (mem_stochSafeEFFeasibleSteps_iff.mp ht).1
  have hW : 0 < ∑ t ∈ B, w t := Finset.sum_pos hwB hB
  rw [stochSafeEFWeightedAvgIter_def, Finset.smul_sum, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun _ _ ↦ smul_smul _ _ _]
  exact (hφ.map_sum_le (fun t ht ↦ mul_nonneg (inv_nonneg.mpr hW.le) (hwB t ht).le)
    (by rw [← Finset.mul_sum, inv_mul_cancel₀ hW.ne'])
    (fun _ _ ↦ Set.mem_univ _)).trans_eq (Finset.sum_congr rfl fun _ _ ↦ by simp [mul_assoc])

/-- Under uniform $\varepsilon$-concentration
$|\hat{g}^t(\omega) - g(x^t(\omega))| \le \varepsilon$ for $t < T$, the weighted ergodic iterate
satisfies $g(\overline{x}_w^T(\omega)) \le c + \varepsilon$. -/
theorem distAverage_g_stochSafeEFWeightedAvgIter_le_add {Ω E : Type*} [AddCommGroup E]
    [Module ℝ E] {n : ℕ} {c ε : ℝ} {w : ℕ → ℝ} {g : Fin n → E → ℝ}
    (hg : ∀ i : Fin n, ConvexOn ℝ Set.univ (g i)) {gHat : ℕ → Ω → ℝ} {x : ℕ → Ω → E}
    {T : ℕ} {ω : Ω} (hB : (stochSafeEFFeasibleSteps c gHat T ω).Nonempty)
    (hw : ∀ t < T, 0 < w t)
    (hconc : ∀ t < T, |gHat t ω - distAverage n g (x t ω)| ≤ ε) :
    distAverage n g (stochSafeEFWeightedAvgIter c w gHat x T ω) ≤ c + ε := by
  set B := stochSafeEFFeasibleSteps c gHat T ω
  have hwB : ∀ t ∈ B, 0 < w t := fun t ht ↦ hw t (mem_stochSafeEFFeasibleSteps_iff.mp ht).1
  have hW : 0 < ∑ t ∈ B, w t := Finset.sum_pos hwB hB
  have hsum : ∑ t ∈ B, w t * distAverage n g (x t ω) ≤ (∑ t ∈ B, w t) * (c + ε) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left ?_ (hwB t ht).le
    obtain ⟨htT, _⟩ := mem_stochSafeEFFeasibleSteps_iff.mp ht
    linarith [(abs_le.mp (hconc t htT)).1]
  exact (convexOn_apply_stochSafeEFWeightedAvgIter_le (convexOn_distAverage convex_univ hg) hB
    hw).trans ((mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hW.le)).trans_eq
      (inv_mul_cancel_left₀ hW.ne' _))

/-- Under uniform $\varepsilon$-concentration
$|\hat{g}^t(\omega) - g(x^t(\omega))| \le \varepsilon$ for $t < T$, the unweighted ergodic iterate
satisfies $g(\overline{x}^T(\omega)) \le c + \varepsilon$. -/
theorem distAverage_g_stochSafeEFAvgIter_le_add {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} {c ε : ℝ} {g : Fin n → E → ℝ} (hg : ∀ i : Fin n, ConvexOn ℝ Set.univ (g i))
    {gHat : ℕ → Ω → ℝ} {x : ℕ → Ω → E} {T : ℕ} {ω : Ω}
    (hB : (stochSafeEFFeasibleSteps c gHat T ω).Nonempty)
    (hconc : ∀ t < T, |gHat t ω - distAverage n g (x t ω)| ≤ ε) :
    distAverage n g (stochSafeEFAvgIter c gHat x T ω) ≤ c + ε := by
  set B := stochSafeEFFeasibleSteps c gHat T ω
  have hcard : (0 : ℝ) < #B := Nat.cast_pos.mpr hB.card_pos
  have hsum : ∑ t ∈ B, distAverage n g (x t ω) ≤ (#B : ℝ) * (c + ε) := by
    calc ∑ t ∈ B, distAverage n g (x t ω)
      _ ≤ ∑ _t ∈ B, (c + ε) := Finset.sum_le_sum fun t ht ↦ by
          obtain ⟨htT, _⟩ := mem_stochSafeEFFeasibleSteps_iff.mp ht
          linarith [(abs_le.mp (hconc t htT)).1]
      _ = (#B : ℝ) * (c + ε) := by rw [Finset.sum_const, nsmul_eq_mul]
  exact (convexOn_apply_stochSafeEFAvgIter_le (convexOn_distAverage convex_univ hg) hB).trans
    ((mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard.le)).trans_eq
      (inv_mul_cancel_left₀ hcard.ne' _))

end WeightSchedule

/-! ### 3. Repaired Corollary F.4 -/

section CorollaryG5

/-- Weighted cumulative regret across infeasible constraint steps and feasible objective steps under
the normalized backward weights $\widehat{w}_t = 2 C_1 w_t$:
$$\sum_{t \in \mathcal{N}} \gamma \widehat{w}_t (g(x^t) - g(x^*)) +
  \sum_{t \in \mathcal{B}} \gamma \widehat{w}_t (f(x^t) - f(x^*)).$$ -/
noncomputable def stochSafeEFWeightedRegret {Ω E : Type*} (n T : ℕ) (γ c C1 : ℝ)
    (f g : Fin n → E → ℝ) (gHat : ℕ → Ω → ℝ) (x : ℕ → Ω → E) (xStar : E) (ω : Ω) : ℝ :=
  (∑ t ∈ stochSafeEFInfeasibleSteps c gHat T ω,
      γ * stochSafeEFNormWeight C1 T t * (distAverage n g (x t ω) - distAverage n g xStar)) +
    (∑ t ∈ stochSafeEFFeasibleSteps c gHat T ω,
      γ * stochSafeEFNormWeight C1 T t * (distAverage n f (x t ω) - distAverage n f xStar))

/-- Definitional unfolding of `stochSafeEFWeightedRegret`. -/
theorem stochSafeEFWeightedRegret_def {Ω E : Type*} (n T : ℕ) (γ c C1 : ℝ)
    (f g : Fin n → E → ℝ) (gHat : ℕ → Ω → ℝ) (x : ℕ → Ω → E) (xStar : E) (ω : Ω) :
    stochSafeEFWeightedRegret n T γ c C1 f g gHat x xStar ω =
      (∑ t ∈ stochSafeEFInfeasibleSteps c gHat T ω,
          γ * stochSafeEFNormWeight C1 T t * (distAverage n g (x t ω) - distAverage n g xStar)) +
        (∑ t ∈ stochSafeEFFeasibleSteps c gHat T ω,
          γ * stochSafeEFNormWeight C1 T t *
            (distAverage n f (x t ω) - distAverage n f xStar)) := rfl

@[simp, grind =] theorem stochSafeEFWeightedRegret_apply {Ω E : Type*} (n T : ℕ) (γ c C1 : ℝ)
    (f g : Fin n → E → ℝ) (gHat : ℕ → Ω → ℝ) (x : ℕ → Ω → E) (xStar : E) (ω : Ω) :
    stochSafeEFWeightedRegret n T γ c C1 f g gHat x xStar ω =
      (∑ t ∈ stochSafeEFInfeasibleSteps c gHat T ω,
          γ * stochSafeEFNormWeight C1 T t * (distAverage n g (x t ω) - distAverage n g xStar)) +
        (∑ t ∈ stochSafeEFFeasibleSteps c gHat T ω,
          γ * stochSafeEFNormWeight C1 T t *
            (distAverage n f (x t ω) - distAverage n f xStar)) := rfl

/-- Parameterized cumulative high-probability regret bound
$C_1 \log(1 / \beta) + \|x^0 - x^*\|^2 +
  \gamma^2 M^2 (k / 2 + 2 + \frac{12 \sqrt{1 - \delta}}{\delta}) T$. -/
noncomputable def stochSafeEFRegretBoundOf {E : Type*} [NormedAddCommGroup E] (k C1 β : ℝ)
    (x0 xStar : E) (γ M δ : ℝ) (T : ℕ) : ℝ :=
  C1 * Real.log (1 / β) + ‖x0 - xStar‖ ^ 2 +
    γ ^ 2 * M ^ 2 * (k / 2 + 2 + 12 * Real.sqrt (1 - δ) / δ) * (T : ℝ)

/-- Definitional unfolding of `stochSafeEFRegretBoundOf`. -/
theorem stochSafeEFRegretBoundOf_def {E : Type*} [NormedAddCommGroup E] (k C1 β : ℝ)
    (x0 xStar : E) (γ M δ : ℝ) (T : ℕ) :
    stochSafeEFRegretBoundOf k C1 β x0 xStar γ M δ T =
      C1 * Real.log (1 / β) + ‖x0 - xStar‖ ^ 2 +
        γ ^ 2 * M ^ 2 * (k / 2 + 2 + 12 * Real.sqrt (1 - δ) / δ) * (T : ℝ) := rfl

/-- Nonnegativity of `stochSafeEFRegretBoundOf` for $k \ge 0$, $C_1 > 0$, $\beta \in (0, 1)$, and
$\delta > 0$. -/
theorem stochSafeEFRegretBoundOf_nonneg {E : Type*} [NormedAddCommGroup E] {k C1 β γ M δ : ℝ}
    {T : ℕ} (x0 xStar : E) (hk : 0 ≤ k) (hC1 : 0 < C1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hδ : 0 < δ) :
    0 ≤ stochSafeEFRegretBoundOf k C1 β x0 xStar γ M δ T := by
  rw [stochSafeEFRegretBoundOf_def]
  have hlog : 0 ≤ Real.log (1 / β) := Real.log_nonneg ((one_le_div hβ.1).mpr hβ.2.le)
  positivity

/-- Cumulative high-probability regret bound
$C_1 \log(1 / \beta) + \|x^0 - x^*\|^2 +
  \gamma^2 M^2 (26 + \frac{12 \sqrt{1 - \delta}}{\delta}) T$
for stochastic `Safe-EF`. -/
noncomputable def stochSafeEFRegretBound {E : Type*} [NormedAddCommGroup E] (C1 β : ℝ)
    (x0 xStar : E) (γ M δ : ℝ) (T : ℕ) : ℝ :=
  C1 * Real.log (1 / β) + ‖x0 - xStar‖ ^ 2 +
    γ ^ 2 * M ^ 2 * (26 + 12 * Real.sqrt (1 - δ) / δ) * (T : ℝ)

/-- Definitional unfolding of `stochSafeEFRegretBound`. -/
theorem stochSafeEFRegretBound_def {E : Type*} [NormedAddCommGroup E] (C1 β : ℝ)
    (x0 xStar : E) (γ M δ : ℝ) (T : ℕ) :
    stochSafeEFRegretBound C1 β x0 xStar γ M δ T =
      C1 * Real.log (1 / β) + ‖x0 - xStar‖ ^ 2 +
        γ ^ 2 * M ^ 2 * (26 + 12 * Real.sqrt (1 - δ) / δ) * (T : ℝ) := rfl

private lemma stochSafeEFRegretBound_eq_of48 {E : Type*} [NormedAddCommGroup E] (C1 β : ℝ)
    (x0 xStar : E) (γ M δ : ℝ) (T : ℕ) :
    stochSafeEFRegretBound C1 β x0 xStar γ M δ T =
      stochSafeEFRegretBoundOf 48 C1 β x0 xStar γ M δ T := by
  rw [stochSafeEFRegretBound_def, stochSafeEFRegretBoundOf_def]; norm_num

/-- Monotonicity comparison of `stochSafeEFRegretBound` against the looser constant $50$. -/
theorem stochSafeEFRegretBound_le_fifty {E : Type*} [NormedAddCommGroup E] (C1 β : ℝ)
    (x0 xStar : E) (γ M δ : ℝ) (T : ℕ) :
    stochSafeEFRegretBound C1 β x0 xStar γ M δ T ≤
      C1 * Real.log (1 / β) + ‖x0 - xStar‖ ^ 2 +
        γ ^ 2 * M ^ 2 * (50 + 12 * Real.sqrt (1 - δ) / δ) * (T : ℝ) := by
  rw [stochSafeEFRegretBound_def]; have hnn : 0 ≤ γ ^ 2 * M ^ 2 * (T : ℝ) := by positivity
  nlinarith

/-- Nonnegativity of `stochSafeEFRegretBound` for $C_1 > 0$, $\beta \in (0, 1)$, and
$\delta > 0$. -/
theorem stochSafeEFRegretBound_nonneg {E : Type*} [NormedAddCommGroup E] {C1 β γ M δ : ℝ}
    {T : ℕ} (x0 xStar : E) (hC1 : 0 < C1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ) :
    0 ≤ stochSafeEFRegretBound C1 β x0 xStar γ M δ T := by
  rw [stochSafeEFRegretBound_eq_of48]
  exact stochSafeEFRegretBoundOf_nonneg x0 xStar (by norm_num) hC1 hβ hδ

/-- Parameterized deterministic telescoping lower bound on $S_0^{(k)} = \sum_{t=0}^{T-1} Z_t^{(k)}$
under the backward weight schedule $w_t = \mathrm{stochSafeEFWeight}(C_1^{(k)}, T, t)$. -/
theorem stochSafeEFSumOf_zero_ge {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {k : ℝ} (hk : 0 < k) {n T : ℕ} (hn : 0 < n) (hT : 0 < T) {γtilde c δ M : ℝ}
    (hγtilde : 0 < γtilde) (hM : 0 < M) (f g : Fin n → E → ℝ) (gHat : ℕ → Ω → ℝ)
    (iter : ℕ → Ω → SafeEFState n E) (x0 xStar : E) (ω : Ω)
    (hinit : stochSafeEFVirtualIter (γtilde / Real.sqrt (T : ℝ)) (iter 0 ω) = x0) :
    let γ := γtilde / Real.sqrt (T : ℝ); let C1 := stochSafeEFC1Of k n γtilde M
    let w := stochSafeEFWeight C1 T
    (1 / C1) * (stochSafeEFWeightedRegret n T γ c C1 f g gHat (fun s ω' ↦ (iter s ω').x) xStar ω +
        2⁻¹ * ‖stochSafeEFVirtualIter γ (iter T ω) - xStar‖ ^ 2 - ‖x0 - xStar‖ ^ 2) -
      (12 * Real.sqrt (1 - δ) / δ + 2) * γ ^ 2 * M ^ 2 * (∑ t ∈ Finset.range T, w t) ≤
      stochSafeEFSumOf k n γ c δ M w f g gHat iter xStar 0 T ω := by
  intro γ C1 w; have hC1 : 0 < C1 := stochSafeEFC1Of_pos hk hn hγtilde hM
  let D : ℕ → ℝ := fun t ↦ ‖stochSafeEFVirtualIter γ (iter t ω) - xStar‖ ^ 2
  let W : ℕ → ℝ | 0 => w 0 + stochSafeEFVOf k n γ M (w 0) | t + 1 => w t
  have htele_term : ∀ t ∈ Finset.range T,
      w t * D (t + 1) - (w t + stochSafeEFVOf k n γ M (w t)) * D t =
        W (t + 1) * D (t + 1) - W t * D t := fun t ht ↦ by
    cases t with
    | zero => rfl
    | succ s =>
        have hs : s + 1 < T := Finset.mem_range.mp ht
        change w (s + 1) * D (s + 2) -
            (w (s + 1) + stochSafeEFVOf k n γ M (w (s + 1))) * D (s + 1) =
          w (s + 1) * D (s + 2) - w s * D (s + 1)
        rw [stochSafeEFWeight_rec_of k hs γtilde M]
  have hWT : W T = 1 / (2 * C1) := by
    rw [show T = (T - 1) + 1 by omega]; exact stochSafeEFWeight_last C1 T
  have htele_sum : (1 / C1) * (2⁻¹ * D T - ‖x0 - xStar‖ ^ 2) ≤
      ∑ t ∈ Finset.range T, (w t * D (t + 1) - (w t + stochSafeEFVOf k n γ M (w t)) * D t) := by
    rw [Finset.sum_congr rfl htele_term, Finset.sum_range_sub (fun t ↦ W t * D t) T, hWT,
      show D 0 = ‖x0 - xStar‖ ^ 2 by dsimp [D]; rw [hinit]]
    have h0 := mul_le_mul_of_nonneg_right
      (stochSafeEFWeight_zero_add_V_le_of hk hn hT hγtilde hM : W 0 ≤ 1 / C1)
      (sq_nonneg ‖x0 - xStar‖)
    have hhalf : (1 / C1) * (2⁻¹ * D T) = 1 / (2 * C1) * D T := by ring
    linarith
  have hsumN : ∑ t ∈ Finset.range T, (if c < gHat t ω then
        w t * (2 * γ * (distAverage n g (iter t ω).x - distAverage n g xStar)) else 0) =
      (1 / C1) * ∑ t ∈ stochSafeEFInfeasibleSteps c gHat T ω,
        γ * stochSafeEFNormWeight C1 T t *
          (distAverage n g (iter t ω).x - distAverage n g xStar) := by
    rw [stochSafeEFInfeasibleSteps_def, ← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [stochSafeEFNormWeight_def]; dsimp [w]; field_simp [hC1.ne']
  have hsumB : ∑ t ∈ Finset.range T, (if gHat t ω ≤ c then
        w t * (2 * γ * (distAverage n f (iter t ω).x - distAverage n f xStar)) else 0) =
      (1 / C1) * ∑ t ∈ stochSafeEFFeasibleSteps c gHat T ω,
        γ * stochSafeEFNormWeight C1 T t *
          (distAverage n f (iter t ω).x - distAverage n f xStar) := by
    rw [stochSafeEFFeasibleSteps_def, ← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [stochSafeEFNormWeight_def]; dsimp [w]; field_simp [hC1.ne']
  rw [stochSafeEFSumOf_def, Nat.Ico_zero_eq_range]
  have hZ_split : ∑ t ∈ Finset.range T, stochSafeEFZOf k n γ c δ M w f g gHat iter xStar t ω =
      (∑ t ∈ Finset.range T, if c < gHat t ω then
          w t * (2 * γ * (distAverage n g (iter t ω).x - distAverage n g xStar)) else 0) +
      (∑ t ∈ Finset.range T, if gHat t ω ≤ c then
          w t * (2 * γ * (distAverage n f (iter t ω).x - distAverage n f xStar)) else 0) +
      (∑ t ∈ Finset.range T, (w t * D (t + 1) - (w t + stochSafeEFVOf k n γ M (w t)) * D t)) -
      (12 * Real.sqrt (1 - δ) / δ + 2) * γ ^ 2 * M ^ 2 * (∑ t ∈ Finset.range T, w t) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [stochSafeEFZOf_def, stochSafeEFAtilde_def]; dsimp [D]; split_ifs <;> ring
  rw [hZ_split, hsumN, hsumB, stochSafeEFWeightedRegret_def]; dsimp [D] at htele_sum; linarith

/-- Deterministic telescoping lower bound on $S_0 = \sum_{t=0}^{T-1} Z_t$ under the backward
weight schedule $w_t = \mathrm{stochSafeEFWeight}(C_1, T, t)$. -/
theorem stochSafeEFSum_zero_ge {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {n T : ℕ} (hn : 0 < n) (hT : 0 < T) {γtilde c δ M : ℝ} (hγtilde : 0 < γtilde) (hM : 0 < M)
    (f g : Fin n → E → ℝ) (gHat : ℕ → Ω → ℝ) (iter : ℕ → Ω → SafeEFState n E) (x0 xStar : E)
    (ω : Ω) (hinit : stochSafeEFVirtualIter (γtilde / Real.sqrt (T : ℝ)) (iter 0 ω) = x0) :
    let γ := γtilde / Real.sqrt (T : ℝ); let C1 := stochSafeEFC1 n γtilde M
    let w := stochSafeEFWeight C1 T
    (1 / C1) * (stochSafeEFWeightedRegret n T γ c C1 f g gHat (fun s ω' ↦ (iter s ω').x) xStar ω +
        2⁻¹ * ‖stochSafeEFVirtualIter γ (iter T ω) - xStar‖ ^ 2 - ‖x0 - xStar‖ ^ 2) -
      (12 * Real.sqrt (1 - δ) / δ + 2) * γ ^ 2 * M ^ 2 * (∑ t ∈ Finset.range T, w t) ≤
      stochSafeEFSum n γ c δ M w f g gHat iter xStar 0 T ω := by
  have h := stochSafeEFSumOf_zero_ge (k := 48) (c := c) (δ := δ) (by norm_num) hn hT hγtilde hM f g
    gHat iter x0 xStar ω hinit
  simpa only [stochSafeEFC1_def, stochSafeEFC1Of_def, stochSafeEFSum_def, stochSafeEFSumOf_def,
    stochSafeEFZ_def, stochSafeEFZOf_def, stochSafeEFV_def, stochSafeEFVOf_def] using h

private lemma one_sub_le_measureReal_of_compl_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Set Ω} {p : ℝ} (h : P.real Aᶜ ≤ p) : 1 - p ≤ P.real A := by
  have huniv : (1 : ℝ) ≤ P.real A + P.real Aᶜ := by
    simpa only [Set.union_compl_self, probReal_univ] using measureReal_union_le (μ := P) A Aᶜ
  linarith

end CorollaryG5

section StochasticCorG5

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {n T : ℕ} {γtilde c δ M β : ℝ}
  {Ci : Fin n → E → E} {f g : Fin n → E → ℝ} {f' g' : Fin n → E → E}
  {gStoch : ℕ → Fin n → Ω → E → ℝ} {fStochGrad gStochGrad : ℕ → Fin n → Ω → E → E}
  {x0 xStar : E} {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω}
  {ℋ : ℕ → Fin (n + 1) → MeasurableSpace Ω}
  (hn : 0 < n) (hT : 0 < T) (hγtilde : 0 < γtilde) (hM : 0 < M) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
  (hCi : ∀ i, IsContractiveCompressor δ (Ci i)) (hCi_meas : ∀ i, Measurable (Ci i))
  (hf : ∀ i, IsConvexSubgradOracle (f i) (f' i)) (hg : ∀ i, IsConvexSubgradOracle (g i) (g' i))
  (hf' : ∀ i, HasBoundedSubgradOracle M (f' i)) (hg' : ∀ i, HasBoundedSubgradOracle M (g' i))
  (hf'_meas : ∀ i, Measurable (f' i)) (hg'_meas : ∀ i, Measurable (g' i))
  (hfStoch : ∀ s ω i, HasBoundedSubgradOracle M (fStochGrad s i ω))
  (hgStoch : ∀ s ω i, HasBoundedSubgradOracle M (gStochGrad s i ω))
  (hℱ𝒢 : ∀ t < T, ℱ t ≤ 𝒢 t) (hℋ0 : ∀ t < T, ℋ t 0 = 𝒢 t)
  (hℋ_mono : ∀ t < T, Monotone (ℋ t)) (hℋ_le : ∀ t < T, ℋ t (Fin.last n) ≤ ℱ (t + 1))
  (hgStoch_meas : ∀ t < T, ∀ i : Fin n,
    @Measurable (Ω × E) ℝ ((𝒢 t).prod inferInstance) _ (fun p ↦ gStoch t i p.1 p.2))
  (hfStoch_meas : ∀ t < T, ∀ i : Fin n,
    @Measurable (Ω × E) E ((ℋ t i.succ).prod inferInstance) _ (fun p ↦ fStochGrad t i p.1 p.2))
  (hgStochGrad_meas : ∀ t < T, ∀ i : Fin n,
    @Measurable (Ω × E) E ((ℋ t i.succ).prod inferInstance) _ (fun p ↦ gStochGrad t i p.1 p.2))
  (hf_cond : ∀ t < T, ∀ i : Fin n,
    P[fun ω ↦ f' i (stochSafeEFIter n (γtilde / Real.sqrt (T : ℝ)) c Ci gStoch fStochGrad
        gStochGrad x0 t ω).x - fStochGrad t i ω (stochSafeEFIter n (γtilde / Real.sqrt (T : ℝ))
        c Ci gStoch fStochGrad gStochGrad x0 t ω).x | ℋ t i.castSucc] =ᵐ[P] 0)
  (hg_cond : ∀ t < T, ∀ i : Fin n,
    P[fun ω ↦ g' i (stochSafeEFIter n (γtilde / Real.sqrt (T : ℝ)) c Ci gStoch fStochGrad
        gStochGrad x0 t ω).x - gStochGrad t i ω (stochSafeEFIter n (γtilde / Real.sqrt (T : ℝ))
        c Ci gStoch fStochGrad gStochGrad x0 t ω).x | ℋ t i.castSucc] =ᵐ[P] 0)

include hn hT hγtilde hM hβ hCi hCi_meas hf hg hf' hg' hf'_meas hg'_meas hfStoch hgStoch
  hℱ𝒢 hℋ0 hℋ_mono hℋ_le hgStoch_meas hfStoch_meas hgStochGrad_meas hf_cond hg_cond

/-- Parameterized complement tail bound ($\le \beta$) for `k ≥ 24` in repaired Corollary F.4
(`stochSafeEFRegretBoundOf k`). -/
theorem stochSafeEF_cor_g5_compl_le_of {k : ℝ} (hk : 24 ≤ k) :
    let γ := γtilde / Real.sqrt (T : ℝ); let C1 := stochSafeEFC1Of k n γtilde M
    let iter := stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0
    let gHat := stochSafeEFGHat n gStoch (fun s ω ↦ (iter s ω).x)
    P.real {ω | stochSafeEFWeightedRegret n T γ c C1 f g gHat (fun s ω' ↦ (iter s ω').x) xStar ω +
      2⁻¹ * ‖stochSafeEFVirtualIter γ (iter T ω) - xStar‖ ^ 2 ≤
        stochSafeEFRegretBoundOf k C1 β x0 xStar γ M δ T}ᶜ ≤ β := by
  intro γ C1 iter gHat
  have hk_pos : 0 < k := by linarith
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  have hC1 : 0 < C1 := stochSafeEFC1Of_pos hk_pos hn hγtilde hM
  have i0 : Fin n := ⟨0, hn⟩
  have hδ := (hCi i0).delta_pos; have h1δ := (hCi i0).one_sub_delta_nonneg
  let w := stochSafeEFWeight C1 T
  obtain ⟨hS0_int, hS0_ce⟩ := stochSafeEF_theorem_stoch_of hk hn hγ_pos.le hM
    (fun l hl ↦ (by positivity : 0 ≤ 1 / (2 * C1)).trans (stochSafeEFWeight_mem_Icc hC1 hl).1)
    (fun l hl ↦ stochSafeEFWeight_gamma_sq_le_of hk hn hl hγtilde hM) hCi hCi_meas hf hg hf' hg'
    hf'_meas hg'_meas hfStoch hgStoch x0 xStar hℱ𝒢 hℋ0 hℋ_mono hℋ_le hgStoch_meas hfStoch_meas
    hgStochGrad_meas hf_cond hg_cond (Nat.zero_le T)
  set A : ℝ := (k / 2) * M ^ 2 * ∑ l ∈ Finset.range T, γ ^ 2 * w l
  have hE_le : ∫ ω, Real.exp (stochSafeEFSumOf k n γ c δ M w f g gHat iter xStar 0 T ω) ∂P ≤
      Real.exp A := by
    have hce' : P[fun ω ↦ Real.exp (stochSafeEFSumOf k n γ c δ M w f g gHat iter xStar 0 T ω) |
        ℱ 0] ≤ᵐ[P] fun _ ↦ Real.exp A := by simpa only [Nat.Ico_zero_eq_range] using hS0_ce
    calc ∫ ω, Real.exp (stochSafeEFSumOf k n γ c δ M w f g gHat iter xStar 0 T ω) ∂P
      _ = ∫ ω, P[fun ω ↦ Real.exp (stochSafeEFSumOf k n γ c δ M w f g gHat iter xStar 0 T ω) |
            ℱ 0] ω ∂P := (integral_condExp (ℱ.le 0)).symm
      _ ≤ ∫ _ω, Real.exp A ∂P := integral_mono_ae integrable_condExp (integrable_const _) hce'
      _ = Real.exp A := by simp [probReal_univ]
  set U : ℝ := A + Real.log (1 / β)
  have hS0_tail :
      P.real {ω | U ≤ stochSafeEFSumOf k n γ c δ M w f g gHat iter xStar 0 T ω} ≤ β := by
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hS0_int (Real.exp U)
    have hmono : P.real {ω | U ≤ stochSafeEFSumOf k n γ c δ M w f g gHat iter xStar 0 T ω} ≤
        P.real {ω | Real.exp U ≤
          Real.exp (stochSafeEFSumOf k n γ c δ M w f g gHat iter xStar 0 T ω)} :=
      measureReal_mono fun _ hω ↦ Real.exp_le_exp.mpr hω
    have hdiv := (le_div_iff₀' (Real.exp_pos U)).mpr
      ((mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le).trans (hmarkov.trans hE_le))
    refine hdiv.trans_eq ?_
    rw [← Real.exp_sub, show A - U = -Real.log (1 / β) by dsimp [U]; ring, Real.exp_neg,
      Real.exp_log (div_pos zero_lt_one hβ.1), one_div, inv_inv]
  have hw_sum : ∑ t ∈ Finset.range T, w t ≤ (T : ℝ) / C1 :=
    (Finset.sum_le_sum fun t ht ↦
      (stochSafeEFWeight_mem_Icc hC1 (Finset.mem_range.mp ht)).2).trans_eq
      (by simp [Finset.sum_const, div_eq_mul_inv])
  have hA_eq : A = (k / 2) * γ ^ 2 * M ^ 2 * ∑ t ∈ Finset.range T, w t := by
    dsimp [A]; rw [← Finset.mul_sum]; ring
  refine (measureReal_mono fun ω hω ↦ ?_).trans hS0_tail
  have hlt : stochSafeEFRegretBoundOf k C1 β x0 xStar γ M δ T <
      stochSafeEFWeightedRegret n T γ c C1 f g gHat (fun s ω' ↦ (iter s ω').x) xStar ω +
        2⁻¹ * ‖stochSafeEFVirtualIter γ (iter T ω) - xStar‖ ^ 2 := not_le.mp hω
  change U ≤ stochSafeEFSumOf k n γ c δ M w f g gHat iter xStar 0 T ω
  have htele := stochSafeEFSumOf_zero_ge hk_pos (c := c) (δ := δ) hn hT hγtilde hM f g gHat iter x0
    xStar ω (by simp [iter])
  have hmul_sum : (k / 2 + 2 + 12 * Real.sqrt (1 - δ) / δ) * γ ^ 2 * M ^ 2 *
      (∑ t ∈ Finset.range T, w t) ≤
      (1 / C1) * (γ ^ 2 * M ^ 2 * (k / 2 + 2 + 12 * Real.sqrt (1 - δ) / δ) * (T : ℝ)) :=
    (mul_le_mul_of_nonneg_left hw_sum (by positivity)).trans_eq (by ring)
  have hU_le : U ≤ (1 / C1) *
        (stochSafeEFRegretBoundOf k C1 β x0 xStar γ M δ T - ‖x0 - xStar‖ ^ 2) -
      (12 * Real.sqrt (1 - δ) / δ + 2) * γ ^ 2 * M ^ 2 * (∑ t ∈ Finset.range T, w t) := by
    dsimp [U]; rw [hA_eq, stochSafeEFRegretBoundOf_def]
    have hlog : Real.log (1 / β) = (1 / C1) * (C1 * Real.log (1 / β)) := by field_simp [hC1.ne']
    linarith
  have hlt_scaled := mul_lt_mul_of_pos_left (sub_lt_sub_right hlt (‖x0 - xStar‖ ^ 2))
    (one_div_pos.mpr hC1)
  linarith

/-- Parameterized **Repaired Corollary F.4** for `k ≥ 24`. -/
theorem stochSafeEF_cor_g5_of {k : ℝ} (hk : 24 ≤ k) :
    let γ := γtilde / Real.sqrt (T : ℝ); let C1 := stochSafeEFC1Of k n γtilde M
    let iter := stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0
    let gHat := stochSafeEFGHat n gStoch (fun s ω ↦ (iter s ω).x)
    1 - β ≤ P.real {ω | (∑ t ∈ stochSafeEFInfeasibleSteps c gHat T ω,
        γ * stochSafeEFNormWeight C1 T t * (distAverage n g (iter t ω).x - distAverage n g xStar)) +
      (∑ t ∈ stochSafeEFFeasibleSteps c gHat T ω,
        γ * stochSafeEFNormWeight C1 T t * (distAverage n f (iter t ω).x - distAverage n f xStar)) +
      2⁻¹ * ‖stochSafeEFVirtualIter γ (iter T ω) - xStar‖ ^ 2 ≤
        stochSafeEFRegretBoundOf k C1 β x0 xStar γ M δ T} := by
  simpa only [stochSafeEFWeightedRegret_def] using
    one_sub_le_measureReal_of_compl_le (stochSafeEF_cor_g5_compl_le_of (xStar := xStar) hn hT
      hγtilde hM hβ hCi hCi_meas hf hg hf' hg' hf'_meas hg'_meas hfStoch hgStoch hℱ𝒢 hℋ0 hℋ_mono
      hℋ_le hgStoch_meas hfStoch_meas hgStochGrad_meas hf_cond hg_cond hk)

/-- Complement tail bound ($\le \beta$) for the weighted regret event in repaired Corollary F.4. -/
theorem stochSafeEF_cor_g5_compl_le :
    let γ := γtilde / Real.sqrt (T : ℝ); let C1 := stochSafeEFC1 n γtilde M
    let iter := stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0
    let gHat := stochSafeEFGHat n gStoch (fun s ω ↦ (iter s ω).x)
    P.real {ω | stochSafeEFWeightedRegret n T γ c C1 f g gHat (fun s ω' ↦ (iter s ω').x) xStar ω +
      2⁻¹ * ‖stochSafeEFVirtualIter γ (iter T ω) - xStar‖ ^ 2 ≤
        stochSafeEFRegretBound C1 β x0 xStar γ M δ T}ᶜ ≤ β := by
  have h := stochSafeEF_cor_g5_compl_le_of (xStar := xStar) (k := 48) hn hT hγtilde hM hβ hCi
    hCi_meas hf hg hf' hg' hf'_meas hg'_meas hfStoch hgStoch hℱ𝒢 hℋ0 hℋ_mono hℋ_le hgStoch_meas
    hfStoch_meas hgStochGrad_meas hf_cond hg_cond (by norm_num)
  simpa only [stochSafeEFC1_def, stochSafeEFC1Of_def, stochSafeEFRegretBound_eq_of48,
    stochSafeEFRegretBoundOf_def] using h

/-- **Repaired Corollary F.4** of `arXiv:2505.06053v1`: under the backward
weight schedule $w_t = \mathrm{stochSafeEFWeight}(C_1, T, t)$ with normalized weights
$\widehat{w}_t = 2 C_1 w_t \in [1, 2]$, with probability at least $1 - \beta$ the weighted regret
and terminal virtual-iterate distance satisfy the cumulative bound `stochSafeEFRegretBound`. -/
theorem stochSafeEF_cor_g5 :
    let γ := γtilde / Real.sqrt (T : ℝ); let C1 := stochSafeEFC1 n γtilde M
    let iter := stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0
    let gHat := stochSafeEFGHat n gStoch (fun s ω ↦ (iter s ω).x)
    1 - β ≤ P.real {ω | (∑ t ∈ stochSafeEFInfeasibleSteps c gHat T ω,
        γ * stochSafeEFNormWeight C1 T t * (distAverage n g (iter t ω).x - distAverage n g xStar)) +
      (∑ t ∈ stochSafeEFFeasibleSteps c gHat T ω,
        γ * stochSafeEFNormWeight C1 T t * (distAverage n f (iter t ω).x - distAverage n f xStar)) +
      2⁻¹ * ‖stochSafeEFVirtualIter γ (iter T ω) - xStar‖ ^ 2 ≤
        stochSafeEFRegretBound C1 β x0 xStar γ M δ T} := by
  simpa only [stochSafeEFWeightedRegret_def] using
    one_sub_le_measureReal_of_compl_le (stochSafeEF_cor_g5_compl_le (xStar := xStar) hn hT hγtilde
      hM hβ hCi hCi_meas hf hg hf' hg' hf'_meas hg'_meas hfStoch hgStoch hℱ𝒢 hℋ0 hℋ_mono hℋ_le
      hgStoch_meas hfStoch_meas hgStochGrad_meas hf_cond hg_cond)

/-- Unweighted specialization of `stochSafeEF_cor_g5` when $f(x^*) \le f(x^t)$ for all $t < T$
and $g(x^*) \le g(x^t)$ on infeasible steps, using $\widehat{w}_t \ge 1$. -/
theorem stochSafeEF_cor_g5_unweighted_of_nonneg
    (hf_min : ∀ t < T, ∀ ω, distAverage n f xStar ≤ distAverage n f (stochSafeEFIter n
      (γtilde / Real.sqrt (T : ℝ)) c Ci gStoch fStochGrad gStochGrad x0 t ω).x)
    (hg_infeas : ∀ t < T, ∀ ω, c < stochSafeEFGHat n gStoch (fun s ω' ↦ (stochSafeEFIter n
      (γtilde / Real.sqrt (T : ℝ)) c Ci gStoch fStochGrad gStochGrad x0 s ω').x) t ω →
      distAverage n g xStar ≤ distAverage n g (stochSafeEFIter n (γtilde / Real.sqrt (T : ℝ)) c
        Ci gStoch fStochGrad gStochGrad x0 t ω).x) :
    let γ := γtilde / Real.sqrt (T : ℝ); let C1 := stochSafeEFC1 n γtilde M
    let iter := stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0
    let gHat := stochSafeEFGHat n gStoch (fun s ω ↦ (iter s ω).x)
    1 - β ≤ P.real {ω | (∑ t ∈ stochSafeEFInfeasibleSteps c gHat T ω,
        γ * (distAverage n g (iter t ω).x - distAverage n g xStar)) +
      (∑ t ∈ stochSafeEFFeasibleSteps c gHat T ω,
        γ * (distAverage n f (iter t ω).x - distAverage n f xStar)) +
      2⁻¹ * ‖stochSafeEFVirtualIter γ (iter T ω) - xStar‖ ^ 2 ≤
        stochSafeEFRegretBound C1 β x0 xStar γ M δ T} := by
  intro γ C1 iter gHat
  have hγ_nn : 0 ≤ γ := by dsimp [γ]; positivity
  have hC1 : 0 < C1 := stochSafeEFC1_pos hn hγtilde hM
  refine (stochSafeEF_cor_g5 (xStar := xStar) hn hT hγtilde hM hβ hCi hCi_meas hf hg hf' hg'
    hf'_meas hg'_meas hfStoch hgStoch hℱ𝒢 hℋ0 hℋ_mono hℋ_le hgStoch_meas hfStoch_meas
    hgStochGrad_meas hf_cond hg_cond).trans (measureReal_mono fun ω hω ↦ ?_)
  have hN_le : ∑ t ∈ stochSafeEFInfeasibleSteps c gHat T ω,
        γ * (distAverage n g (iter t ω).x - distAverage n g xStar) ≤
      ∑ t ∈ stochSafeEFInfeasibleSteps c gHat T ω,
        γ * stochSafeEFNormWeight C1 T t * (distAverage n g (iter t ω).x - distAverage n g xStar) :=
    Finset.sum_le_sum fun t ht ↦ by
      obtain ⟨htT, hgt⟩ := mem_stochSafeEFInfeasibleSteps_iff.mp ht
      have h1 := mul_le_mul_of_nonneg_left (stochSafeEFNormWeight_mem_Icc hC1 htT).1 hγ_nn
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr (hg_infeas t htT ω hgt))
  have hB_le : ∑ t ∈ stochSafeEFFeasibleSteps c gHat T ω,
        γ * (distAverage n f (iter t ω).x - distAverage n f xStar) ≤
      ∑ t ∈ stochSafeEFFeasibleSteps c gHat T ω,
        γ * stochSafeEFNormWeight C1 T t * (distAverage n f (iter t ω).x - distAverage n f xStar) :=
    Finset.sum_le_sum fun t ht ↦ by
      obtain ⟨htT, _⟩ := mem_stochSafeEFFeasibleSteps_iff.mp ht
      have h1 := mul_le_mul_of_nonneg_left (stochSafeEFNormWeight_mem_Icc hC1 htT).1 hγ_nn
      simpa only [mul_one] using mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr (hf_min t htT ω))
  change _ ≤ _ at hω ⊢; linarith

end StochasticCorG5

end Papers.arxiv_2505_06053
