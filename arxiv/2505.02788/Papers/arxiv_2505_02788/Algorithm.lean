module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Supreeth Mysore Venkatesh, Antonio
   Macaluso, Diego Arenas, Matthias Klusch, Andreas Dengel, "i-QLS: Quantum-supported Algorithm
   for Least Squares Optimization in Non-Linear Regression", arXiv:2505.02788,
   https://arxiv.org/abs/2505.02788, DOI: https://doi.org/10.1007/978-3-031-97629-2_2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02788.QUBO
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The i-QLS Iterative Algorithm and Contraction Bounds (`arXiv:2505.02788`, Section 2.3)

This module formalizes the Iterative Quantum-Assisted Least Squares (`i-QLS`) algorithm from
Section 2.3 (`main.tex:255-342`, Eq. (11), Algorithm 1), together with the sound unconditional
properties proved in the first part of the proof of Lemma 1 (`main.tex:351-376`, Eq. (12)) and
the iteration-count scaling in Section 4 (`main.tex:619-623`).

## Main definitions

- `Papers.arxiv_2505_02788.contractionScale`: Step-size scaling factor $f(m) = 2$ if $m = 1$
  and $1$ otherwise (`main.tex:303-307`).
- `Papers.arxiv_2505_02788.contractionFactor`: Per-iteration contraction ratio
  $f(m)(2^m - 1)$ (`main.tex:361-368`).
- `Papers.arxiv_2505_02788.nextLower`, `Papers.arxiv_2505_02788.nextUpper`: Refined interval
  bounds $w_i^{(k)*} \mp \delta_i^{(k-1)} / (2 f(m))$ (`main.tex:290-309`).
- `Papers.arxiv_2505_02788.IQLSTrace`: An exact execution trace of Algorithm 1, recording the
  interval bounds and exact QUBO minimizers at every iteration.
- `Papers.arxiv_2505_02788.IQLSTrace.weight`: Weight iterate $\mathbf{w}^{(k)*}$ (with
  $\mathbf{w}^{(0)} = (\mathbf{u}^{(0)} + \boldsymbol{\ell}^{(0)}) / 2$ per `main.tex:172`).

## Main results

- `Papers.arxiv_2505_02788.exists_iqlsTrace`: An exact execution trace exists unconditionally
  for all problem parameters.
- `Papers.arxiv_2505_02788.IQLSTrace.intervalWidth_eq`: Exact geometric search-interval
  contraction $\Delta_i^{(k)} = \Delta_i^{(0)} / (f(m)(2^m - 1))^k$
  (`main.tex:365-367`, Eq. (12)).
- `Papers.arxiv_2505_02788.IQLSTrace.tendsto_intervalWidth_zero`: $\Delta_i^{(k)} \to 0$ as
  $k \to \infty$ for all $m \ge 1$ (`main.tex:368-371`).
- `Papers.arxiv_2505_02788.IQLSTrace.intervalWidth_le_of_log_le`: Logarithmic iteration bound
  $K \ge \log_{f(m)(2^m - 1)}(\Delta_i^{(0)} / \varepsilon) \implies \Delta_i^{(K)} \le
  \varepsilon$ (`main.tex:619-623`).
- `Papers.arxiv_2505_02788.IQLSTrace.abs_weight_sub_weight_one_lt`: Exact reachable-radius
  bound $|w_i^{(k)*} - w_i^{(1)*}| < \Delta_i^{(0)} / (2 (f(m)(2^m - 1) - 1))$ for all $k \ge 1$.
- `Papers.arxiv_2505_02788.IQLSTrace.exists_tendsto_weight` and
  `Papers.arxiv_2505_02788.IQLSTrace.tendsto_mse_limit`: Every i-QLS trace converges
  exponentially to a unique limit weight $\hat{\mathbf{w}}$ with $E^{(k)} \to E(\hat{\mathbf{w}})$
  (`main.tex:372-376`).
-/

public section

namespace Papers.arxiv_2505_02788

open Filter Topology

/-- Piece-wise contraction scale `f(m) = 2` if `m = 1`, else `1`
(`main.tex:303-307`, Eq. `eqn:search_interval_update`). -/
def contractionScale (m : ℕ) : ℝ :=
  if m = 1 then 2 else 1

/-- Per-iteration search-interval contraction factor `f(m) * (2^m - 1)` (`main.tex:361-368`). -/
def contractionFactor (m : ℕ) : ℝ :=
  contractionScale m * ((2 : ℝ) ^ m - 1)

/-- Updated lower bound `l_i^{(k)} = w_i^{(k)*} - δ_i^{(k-1)} / (2 f(m))`
(`main.tex:292-296`, Eq. `eqn:search_interval_update`). -/
noncomputable def nextLower {d : ℕ} (m : ℕ) (l u w : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ w i - stepSize m l u i / (2 * contractionScale m)

/-- Updated upper bound `u_i^{(k)} = w_i^{(k)*} + δ_i^{(k-1)} / (2 f(m))`
(`main.tex:298-302`, Eq. `eqn:search_interval_update`). -/
noncomputable def nextUpper {d : ℕ} (m : ℕ) (l u w : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ w i + stepSize m l u i / (2 * contractionScale m)

/-- `contractionScale m` is strictly positive for all `m`. -/
theorem contractionScale_pos (m : ℕ) : (0 : ℝ) < contractionScale m := by
  unfold contractionScale
  split_ifs <;> norm_num

/-- For `m = 1`, `contractionFactor 1 = 2`. -/
theorem contractionFactor_one : contractionFactor 1 = 2 := by
  unfold contractionFactor contractionScale
  norm_num

/-- Componentwise formula for `nextLower`. -/
theorem nextLower_apply {d : ℕ} (m : ℕ) (l u w : Fin d → ℝ) (i : Fin d) :
    nextLower m l u w i = w i - stepSize m l u i / (2 * contractionScale m) := by
  rfl

/-- Componentwise formula for `nextUpper`. -/
theorem nextUpper_apply {d : ℕ} (m : ℕ) (l u w : Fin d → ℝ) (i : Fin d) :
    nextUpper m l u w i = w i + stepSize m l u i / (2 * contractionScale m) := by
  rfl

/-- For `m = 1`, `contractionScale 1 = 2`. -/
theorem contractionScale_one : contractionScale 1 = 2 := by
  unfold contractionScale
  norm_num

/-- For `2 ≤ m`, `contractionScale m = 1`. -/
theorem contractionScale_of_two_le {m : ℕ} (hm : 2 ≤ m) : contractionScale m = 1 := by
  have hne : m ≠ 1 := by omega
  simp [contractionScale, hne]

/-- For `2 ≤ m`, `contractionFactor m = 2^m - 1`. -/
theorem contractionFactor_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    contractionFactor m = (2 : ℝ) ^ m - 1 := by
  have hne : m ≠ 1 := by omega
  simp [contractionFactor, contractionScale, hne]

/-- For all `1 ≤ m`, the contraction factor satisfies `2 ≤ f(m) * (2^m - 1)`. -/
theorem two_le_contractionFactor {m : ℕ} (hm : 1 ≤ m) : (2 : ℝ) ≤ contractionFactor m := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [contractionFactor_one]
  · have h2 : 2 ≤ m := hm2
    rw [contractionFactor_of_two_le h2]
    have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ m := by
      calc
        (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) h2
    linarith

/-- For all `1 ≤ m`, the contraction factor strictly exceeds `1` (`main.tex:368`). -/
theorem one_lt_contractionFactor {m : ℕ} (hm : 1 ≤ m) : (1 : ℝ) < contractionFactor m :=
  lt_of_lt_of_le one_lt_two (two_le_contractionFactor hm)

/-- For all `1 ≤ m`, the contraction factor is strictly positive. -/
theorem contractionFactor_pos {m : ℕ} (hm : 1 ≤ m) : (0 : ℝ) < contractionFactor m :=
  lt_trans zero_lt_one (one_lt_contractionFactor hm)

/-- One-step interval width contraction `Δ_i^{(k)} = Δ_i^{(k-1)} / (f(m) * (2^m - 1))`
(`main.tex:361`). -/
theorem intervalWidth_next {d : ℕ} (m : ℕ) (l u w : Fin d → ℝ) (i : Fin d) :
    intervalWidth (nextLower m l u w) (nextUpper m l u w) i =
      intervalWidth l u i / contractionFactor m := by
  rw [intervalWidth_eq_sub]
  unfold nextLower nextUpper contractionFactor
  rw [stepSize_eq_div]
  have hpos : contractionScale m ≠ 0 := ne_of_gt (contractionScale_pos m)
  field_simp [hpos]
  ring

/-- Exact execution trace of the i-QLS algorithm (`main.tex:255-342`,
Algorithm 1 `\label{algo:iterative_QA_LS}`). At iteration `k + 1` (for `k : ℕ`), the algorithm
discretizes `[lower k, upper k]` with `m` bits per coordinate, picks an exact global minimizer
`bits k` of the resulting QUBO objective `discretizedSSE X y m (lower k) (upper k)`, and updates
`lower (k + 1)` and `upper (k + 1)` via Eq. `eqn:search_interval_update`. -/
@[ext]
structure IQLSTrace {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ) (m : ℕ)
    (l₀ u₀ : Fin d → ℝ) where
  /-- Sequence of lower-bound vectors `l^{(k)}` for `k = 0, 1, 2, …`. -/
  lower : ℕ → Fin d → ℝ
  /-- Sequence of upper-bound vectors `u^{(k)}` for `k = 0, 1, 2, …`. -/
  upper : ℕ → Fin d → ℝ
  /-- Exact QUBO minimizer `b^{(k+1)*}` selected at iteration `k + 1`. -/
  bits : ℕ → Fin d → Fin m → Bool
  /-- Initial lower bound `l^{(0)} = l₀`. -/
  lower_zero : lower 0 = l₀
  /-- Initial upper bound `u^{(0)} = u₀`. -/
  upper_zero : upper 0 = u₀
  /-- Global optimality of `bits k` for the QUBO objective at iteration `k + 1`. -/
  bits_isMin : ∀ (k : ℕ) (b : Fin d → Fin m → Bool),
    discretizedSSE X y m (lower k) (upper k) (bits k) ≤
      discretizedSSE X y m (lower k) (upper k) b
  /-- Lower-bound update rule (Eq. `eqn:search_interval_update`). -/
  lower_succ : ∀ k : ℕ,
    lower (k + 1) =
      nextLower m (lower k) (upper k) (discretizedWeight m (lower k) (upper k) (bits k))
  /-- Upper-bound update rule (Eq. `eqn:search_interval_update`). -/
  upper_succ : ∀ k : ℕ,
    upper (k + 1) =
      nextUpper m (lower k) (upper k) (discretizedWeight m (lower k) (upper k) (bits k))

/-- Weight vector `w^{(k)*}` produced by an i-QLS trace (`main.tex:172, 283-286, 333`).
At `k = 0` this is the midpoint `(u₀ + l₀) / 2`; at `k + 1` it is the decoded QUBO optimum
`discretizedWeight m (T.lower k) (T.upper k) (T.bits k)`. -/
noncomputable def IQLSTrace.weight {N d m : ℕ} {X : Matrix (Fin N) (Fin d) ℝ}
    {y : Fin N → ℝ} {l₀ u₀ : Fin d → ℝ} (T : IQLSTrace X y m l₀ u₀) :
    ℕ → Fin d → ℝ
  | 0 => fun i ↦ (u₀ i + l₀ i) / 2
  | k + 1 => discretizedWeight m (T.lower k) (T.upper k) (T.bits k)

/-- Initial weight vector `w^{(0)} = (u₀ + l₀) / 2` (`main.tex:172`). -/
@[simp]
theorem IQLSTrace.weight_zero {N d m : ℕ} {X : Matrix (Fin N) (Fin d) ℝ}
    {y : Fin N → ℝ} {l₀ u₀ : Fin d → ℝ} (T : IQLSTrace X y m l₀ u₀) (i : Fin d) :
    T.weight 0 i = (u₀ i + l₀ i) / 2 := by
  rfl

/-- Successor weight vector `w^{(k+1)*} = discretizedWeight m (T.lower k) (T.upper k) (T.bits k)`
(`main.tex:283-286`). -/
@[simp]
theorem IQLSTrace.weight_succ {N d m : ℕ} {X : Matrix (Fin N) (Fin d) ℝ}
    {y : Fin N → ℝ} {l₀ u₀ : Fin d → ℝ} (T : IQLSTrace X y m l₀ u₀) (k : ℕ) :
    T.weight (k + 1) = discretizedWeight m (T.lower k) (T.upper k) (T.bits k) := by
  rfl

/-- Unconditional existence of an exact i-QLS execution trace for any problem inputs. -/
theorem exists_iqlsTrace {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ) (m : ℕ)
    (l₀ u₀ : Fin d → ℝ) : Nonempty (IQLSTrace X y m l₀ u₀) := by
  let chooseBits : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → Fin m → Bool) :=
    fun l u ↦ (exists_min_discretizedSSE X y m l u).choose
  have hchoose : ∀ l u b,
      discretizedSSE X y m l u (chooseBits l u) ≤ discretizedSSE X y m l u b :=
    fun l u ↦ (exists_min_discretizedSSE X y m l u).choose_spec
  let bounds : ℕ → (Fin d → ℝ) × (Fin d → ℝ) :=
    Nat.rec (l₀, u₀) fun _ p ↦
      let b := chooseBits p.1 p.2
      let w := discretizedWeight m p.1 p.2 b
      (nextLower m p.1 p.2 w, nextUpper m p.1 p.2 w)
  exact ⟨{
    lower := fun k ↦ (bounds k).1
    upper := fun k ↦ (bounds k).2
    bits := fun k ↦ chooseBits (bounds k).1 (bounds k).2
    lower_zero := rfl
    upper_zero := rfl
    bits_isMin := fun k b ↦ hchoose (bounds k).1 (bounds k).2 b
    lower_succ := fun _ ↦ rfl
    upper_succ := fun _ ↦ rfl
  }⟩

/-- Exact geometric contraction of the search-interval width at every iteration `k`
(`main.tex:365-367`, Eq. `eqn:search_interval_shrinking`). -/
theorem IQLSTrace.intervalWidth_eq {N d m : ℕ} {X : Matrix (Fin N) (Fin d) ℝ}
    {y : Fin N → ℝ} {l₀ u₀ : Fin d → ℝ} (T : IQLSTrace X y m l₀ u₀)
    (i : Fin d) (k : ℕ) :
    intervalWidth (T.lower k) (T.upper k) i =
      intervalWidth l₀ u₀ i / contractionFactor m ^ k := by
  induction k with
  | zero =>
    rw [T.lower_zero, T.upper_zero, pow_zero, div_one]
  | succ k ih =>
    rw [T.lower_succ k, T.upper_succ k, intervalWidth_next, ih, div_div, pow_succ]

/-- Search bounds remain ordered `lower k i ≤ upper k i` across all iterations when `1 ≤ m` and
`l₀ i ≤ u₀ i`. -/
theorem IQLSTrace.lower_le_upper {N d m : ℕ} (hm : 1 ≤ m) {X : Matrix (Fin N) (Fin d) ℝ}
    {y : Fin N → ℝ} {l₀ u₀ : Fin d → ℝ} (T : IQLSTrace X y m l₀ u₀)
    {i : Fin d} (hlu : l₀ i ≤ u₀ i) (k : ℕ) :
    T.lower k i ≤ T.upper k i := by
  have hw : 0 ≤ intervalWidth (T.lower k) (T.upper k) i := by
    rw [T.intervalWidth_eq i k, intervalWidth_eq_sub]
    exact div_nonneg (sub_nonneg.mpr hlu) (pow_nonneg (le_of_lt (contractionFactor_pos hm)) k)
  rw [intervalWidth_eq_sub] at hw
  linarith

/-- Search-interval width converges to `0` as `k → ∞` for every `1 ≤ m` (`main.tex:368-371`). -/
theorem IQLSTrace.tendsto_intervalWidth_zero {N d m : ℕ} (hm : 1 ≤ m)
    {X : Matrix (Fin N) (Fin d) ℝ} {y : Fin N → ℝ} {l₀ u₀ : Fin d → ℝ}
    (T : IQLSTrace X y m l₀ u₀) (i : Fin d) :
    Tendsto (fun k ↦ intervalWidth (T.lower k) (T.upper k) i) atTop (𝓝 0) := by
  have hfun : (fun k ↦ intervalWidth (T.lower k) (T.upper k) i) =
      fun k ↦ intervalWidth l₀ u₀ i * (contractionFactor m)⁻¹ ^ k := by
    ext k
    rw [T.intervalWidth_eq i k, div_eq_mul_inv, inv_pow]
  rw [hfun]
  have hr0 : 0 ≤ (contractionFactor m)⁻¹ := inv_nonneg.mpr (le_of_lt (contractionFactor_pos hm))
  have hr1 : (contractionFactor m)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_contractionFactor hm)
  have hpow : Tendsto (fun k : ℕ ↦ (contractionFactor m)⁻¹ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  simpa using hpow.const_mul (intervalWidth l₀ u₀ i)

/-- Logarithmic iteration bound for search-interval precision (`main.tex:619-623`):
if `k ≥ log_{f(m)(2^m - 1)}(Δ_i^{(0)} / ε)`, then `Δ_i^{(k)} ≤ ε`. -/
theorem IQLSTrace.intervalWidth_le_of_log_le {N d m : ℕ} (hm : 1 ≤ m)
    {X : Matrix (Fin N) (Fin d) ℝ} {y : Fin N → ℝ} {l₀ u₀ : Fin d → ℝ}
    (T : IQLSTrace X y m l₀ u₀) {i : Fin d} {ε : ℝ}
    (hΔ : 0 < intervalWidth l₀ u₀ i) (hε : 0 < ε) {k : ℕ}
    (hk : Real.logb (contractionFactor m) (intervalWidth l₀ u₀ i / ε) ≤ (k : ℝ)) :
    intervalWidth (T.lower k) (T.upper k) i ≤ ε := by
  rw [T.intervalWidth_eq i k]
  have hb1 : 1 < contractionFactor m := one_lt_contractionFactor hm
  have hb0 : 0 < contractionFactor m := contractionFactor_pos hm
  have hratio : 0 < intervalWidth l₀ u₀ i / ε := div_pos hΔ hε
  have hrpow : intervalWidth l₀ u₀ i / ε ≤ contractionFactor m ^ (k : ℝ) :=
    (Real.logb_le_iff_le_rpow hb1 hratio).mp hk
  rw [Real.rpow_natCast] at hrpow
  have hpow_pos : 0 < contractionFactor m ^ k := pow_pos hb0 k
  rw [div_le_iff₀ hpow_pos]
  have hmul := (div_le_iff₀ hε).mp hrpow
  linarith

/-- Lower bound at iteration `k + 1` is centered at `weight (k + 1)` with half-width
`Δ_i^{(k + 1)} / 2`. -/
theorem IQLSTrace.lower_succ_eq_sub_half_width {N d m : ℕ} {X : Matrix (Fin N) (Fin d) ℝ}
    {y : Fin N → ℝ} {l₀ u₀ : Fin d → ℝ} (T : IQLSTrace X y m l₀ u₀)
    (k : ℕ) (i : Fin d) :
    T.lower (k + 1) i =
      T.weight (k + 1) i - intervalWidth (T.lower (k + 1)) (T.upper (k + 1)) i / 2 := by
  rw [T.lower_succ k, T.upper_succ k, intervalWidth_eq_sub]
  unfold nextLower nextUpper IQLSTrace.weight
  ring

/-- Upper bound at iteration `k + 1` is centered at `weight (k + 1)` with half-width
`Δ_i^{(k + 1)} / 2`. -/
theorem IQLSTrace.upper_succ_eq_add_half_width {N d m : ℕ} {X : Matrix (Fin N) (Fin d) ℝ}
    {y : Fin N → ℝ} {l₀ u₀ : Fin d → ℝ} (T : IQLSTrace X y m l₀ u₀)
    (k : ℕ) (i : Fin d) :
    T.upper (k + 1) i =
      T.weight (k + 1) i + intervalWidth (T.lower (k + 1)) (T.upper (k + 1)) i / 2 := by
  rw [T.lower_succ k, T.upper_succ k, intervalWidth_eq_sub]
  unfold nextLower nextUpper IQLSTrace.weight
  ring

/-- Every weight iterate `weight (k + 1) i` belongs to the current search interval
`[lower k i, upper k i]`. -/
theorem IQLSTrace.weight_succ_mem_Icc {N d m : ℕ} (hm : 1 ≤ m) {X : Matrix (Fin N) (Fin d) ℝ}
    {y : Fin N → ℝ} {l₀ u₀ : Fin d → ℝ} (T : IQLSTrace X y m l₀ u₀)
    (hlu : ∀ j : Fin d, l₀ j ≤ u₀ j) (k : ℕ) (i : Fin d) :
    T.weight (k + 1) i ∈ Set.Icc (T.lower k i) (T.upper k i) := by
  unfold IQLSTrace.weight
  exact discretizedWeight_mem_Icc hm (fun j ↦ T.lower_le_upper hm (hlu j) k) (T.bits k) i

/-- Geometric single-step movement bound: for every `k : ℕ`,
`|w_i^{(k+2)*} - w_i^{(k+1)*}| ≤ Δ_i^{(0)} / (2 * (f(m)(2^m - 1))^(k + 1))`. -/
theorem IQLSTrace.abs_weight_succ_sub_le {N d m : ℕ} (hm : 1 ≤ m)
    {X : Matrix (Fin N) (Fin d) ℝ} {y : Fin N → ℝ} {l₀ u₀ : Fin d → ℝ}
    (T : IQLSTrace X y m l₀ u₀) (hlu : ∀ j : Fin d, l₀ j ≤ u₀ j) (k : ℕ) (i : Fin d) :
    |T.weight (k + 2) i - T.weight (k + 1) i| ≤
      intervalWidth l₀ u₀ i / (2 * contractionFactor m ^ (k + 1)) := by
  have hmem := T.weight_succ_mem_Icc hm hlu (k + 1) i
  rw [T.lower_succ_eq_sub_half_width k i, T.upper_succ_eq_add_half_width k i] at hmem
  rw [T.intervalWidth_eq i (k + 1)] at hmem
  rw [abs_le]
  have hhalf : intervalWidth l₀ u₀ i / contractionFactor m ^ (k + 1) / 2 =
      intervalWidth l₀ u₀ i / (2 * contractionFactor m ^ (k + 1)) := by
    rw [div_div, mul_comm]
  rw [hhalf] at hmem
  constructor <;> linarith [hmem.1, hmem.2]

/-- Cumulative geometric displacement bound from the first iterate `w_i^{(1)*}`:
for every `n : ℕ`,
`|w_i^{(n+1)*} - w_i^{(1)*}| ≤ Δ_i^{(0)} * (1 - q⁻¹^n) / (2 * (q - 1))`,
where `q = contractionFactor m`. -/
theorem IQLSTrace.abs_weight_sub_weight_one_le {N d m : ℕ} (hm : 1 ≤ m)
    {X : Matrix (Fin N) (Fin d) ℝ} {y : Fin N → ℝ} {l₀ u₀ : Fin d → ℝ}
    (T : IQLSTrace X y m l₀ u₀) (hlu : ∀ j : Fin d, l₀ j ≤ u₀ j) (n : ℕ) (i : Fin d) :
    |T.weight (n + 1) i - T.weight 1 i| ≤
      intervalWidth l₀ u₀ i * (1 - (contractionFactor m)⁻¹ ^ n) /
        (2 * (contractionFactor m - 1)) := by
  have hq1 : 1 < contractionFactor m := one_lt_contractionFactor hm
  have hq0 : 0 < contractionFactor m := contractionFactor_pos hm
  have hr_ne : (contractionFactor m)⁻¹ ≠ 1 := ne_of_lt (inv_lt_one_of_one_lt₀ hq1)
  have htelesc : |T.weight (n + 1) i - T.weight 1 i| ≤
      ∑ j ∈ Finset.range n, |T.weight (j + 2) i - T.weight (j + 1) i| := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have htri : |T.weight (k + 2) i - T.weight 1 i| ≤
          |T.weight (k + 1) i - T.weight 1 i| + |T.weight (k + 2) i - T.weight (k + 1) i| := by
        have heq : T.weight (k + 2) i - T.weight 1 i =
            (T.weight (k + 1) i - T.weight 1 i) + (T.weight (k + 2) i - T.weight (k + 1) i) := by
          ring
        rw [heq]
        exact abs_add_le _ _
      linarith
  have hsum_le : ∑ j ∈ Finset.range n, |T.weight (j + 2) i - T.weight (j + 1) i| ≤
      ∑ j ∈ Finset.range n,
        (intervalWidth l₀ u₀ i / (2 * contractionFactor m)) * (contractionFactor m)⁻¹ ^ j := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hstep := T.abs_weight_succ_sub_le hm hlu j i
    have hrewrite : intervalWidth l₀ u₀ i / (2 * contractionFactor m ^ (j + 1)) =
        (intervalWidth l₀ u₀ i / (2 * contractionFactor m)) * (contractionFactor m)⁻¹ ^ j := by
      rw [pow_succ', inv_pow]
      field_simp [ne_of_gt hq0]
    linarith
  have hgeom :
      (∑ j ∈ Finset.range n,
        (intervalWidth l₀ u₀ i / (2 * contractionFactor m)) * (contractionFactor m)⁻¹ ^ j) =
      intervalWidth l₀ u₀ i * (1 - (contractionFactor m)⁻¹ ^ n) /
        (2 * (contractionFactor m - 1)) := by
    rw [← Finset.mul_sum, geom_sum_eq hr_ne]
    have hq_sub : contractionFactor m - 1 ≠ 0 := by linarith
    have h1q : 1 - contractionFactor m ≠ 0 := by linarith
    have h1r : (contractionFactor m)⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr hr_ne
    field_simp [ne_of_gt hq0, hq_sub, h1q, h1r]
    ring
  linarith

/-- Strict reachable-radius bound: when `l₀ i < u₀ i` and `1 ≤ m`, every iterate `k ≥ 1` remains
strictly within radius `Δ_i^{(0)} / (2 * (f(m)(2^m - 1) - 1))` of the first iterate `w_i^{(1)*}`. -/
theorem IQLSTrace.abs_weight_sub_weight_one_lt {N d m : ℕ} (hm : 1 ≤ m)
    {X : Matrix (Fin N) (Fin d) ℝ} {y : Fin N → ℝ} {l₀ u₀ : Fin d → ℝ}
    (T : IQLSTrace X y m l₀ u₀) (hlu : ∀ j : Fin d, l₀ j ≤ u₀ j)
    {i : Fin d} (hlt : l₀ i < u₀ i) {k : ℕ} (hk : 1 ≤ k) :
    |T.weight k i - T.weight 1 i| <
      intervalWidth l₀ u₀ i / (2 * (contractionFactor m - 1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hle := T.abs_weight_sub_weight_one_le hm hlu n i
  have hΔ : 0 < intervalWidth l₀ u₀ i := by
    rw [intervalWidth_eq_sub]
    exact sub_pos.mpr hlt
  have hq1 : 1 < contractionFactor m := one_lt_contractionFactor hm
  have hpow : 0 < (contractionFactor m)⁻¹ ^ n := pow_pos (inv_pos.mpr (contractionFactor_pos hm)) n
  have hstrict :
      intervalWidth l₀ u₀ i * (1 - (contractionFactor m)⁻¹ ^ n) /
          (2 * (contractionFactor m - 1)) <
        intervalWidth l₀ u₀ i / (2 * (contractionFactor m - 1)) := by
    refine div_lt_div_of_pos_right ?_ (by linarith)
    nlinarith
  exact lt_of_le_of_lt hle hstrict

/-- Every i-QLS trace converges to a unique limit weight vector `wHat : Fin d → ℝ`
(`main.tex:372`). Note that `wHat` need not equal the true least squares optimum `wStar` when
columns of `X` are correlated (see `Convergence.lean`). -/
theorem IQLSTrace.exists_tendsto_weight {N d m : ℕ} (hm : 1 ≤ m)
    {X : Matrix (Fin N) (Fin d) ℝ} {y : Fin N → ℝ} {l₀ u₀ : Fin d → ℝ}
    (T : IQLSTrace X y m l₀ u₀) (hlu : ∀ j : Fin d, l₀ j ≤ u₀ j) :
    ∃ wHat : Fin d → ℝ, Tendsto T.weight atTop (𝓝 wHat) := by
  have hcoord : ∀ i : Fin d, ∃ a : ℝ, Tendsto (fun k ↦ T.weight k i) atTop (𝓝 a) := by
    intro i
    have hq0 : 0 < contractionFactor m := contractionFactor_pos hm
    have hr1 : (contractionFactor m)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_contractionFactor hm)
    have hcauchy : CauchySeq (fun n ↦ T.weight (n + 1) i) := by
      refine cauchySeq_of_le_geometric (contractionFactor m)⁻¹
        (intervalWidth l₀ u₀ i / (2 * contractionFactor m)) hr1 fun n ↦ ?_
      rw [Real.dist_eq, abs_sub_comm]
      have hstep := T.abs_weight_succ_sub_le hm hlu n i
      have heq : intervalWidth l₀ u₀ i / (2 * contractionFactor m ^ (n + 1)) =
          intervalWidth l₀ u₀ i / (2 * contractionFactor m) * (contractionFactor m)⁻¹ ^ n := by
        rw [pow_succ', inv_pow]
        field_simp [ne_of_gt hq0]
      linarith
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨a, (tendsto_add_atTop_iff_nat 1).mp ha⟩
  choose wHat hwHat using hcoord
  exact ⟨wHat, tendsto_pi_nhds.mpr hwHat⟩

/-- Along any i-QLS trace converging to `wHat`, both the SSE and MSE converge to their values at
`wHat` (`main.tex:374-376`). -/
theorem IQLSTrace.tendsto_mse_limit {N d : ℕ} {X : Matrix (Fin N) (Fin d) ℝ}
    {y : Fin N → ℝ} {m : ℕ} {l₀ u₀ wHat : Fin d → ℝ} (T : IQLSTrace X y m l₀ u₀)
    (hw : Tendsto T.weight atTop (𝓝 wHat)) :
    Tendsto (fun k ↦ sse X y (T.weight k)) atTop (𝓝 (sse X y wHat)) ∧
      Tendsto (fun k ↦ mse X y (T.weight k)) atTop (𝓝 (mse X y wHat)) :=
  ⟨(continuous_sse X y).continuousAt.tendsto.comp hw,
    (continuous_mse X y).continuousAt.tendsto.comp hw⟩

end Papers.arxiv_2505_02788
