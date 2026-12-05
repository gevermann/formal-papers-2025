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

public import Papers.arxiv_2505_02788.Algorithm

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence Refutation and Positive Domain for Lemma 1 (`arXiv:2505.02788`, Section 2.3)

This module formally refutes Lemma 1 (`\label{lemma:convergence}`, `main.tex:345-347`) of
Venkatesh et al., *i-QLS: Quantum-supported Algorithm for Least Squares Optimization in
Non-Linear Regression* (`arXiv:2505.02788`) as stated for general well-posed multivariate least
squares problems, and proves the exact positive convergence regime where the proof argument holds.

## Mathematical summary

Lemma 1 (`main.tex:345-347`) asserts that whenever a least squares problem $\mathbf{y} =
\mathbf{X}\mathbf{w}^*$ is well-posed (unique optimal $\mathbf{w}^*$) and $w_i^* \in
[\ell_i^{(0)}, u_i^{(0)}]$ for all $i$, the MSE of the i-QLS iterates converges exponentially to
$0$. Its proof (`main.tex:355`) assumes that minimizing the QUBO objective selects the discrete
grid value closest to $w_i^*$ in each coordinate. While this holds for $d = 1$ or orthogonal
feature columns ($\mathbf{X}^\top \mathbf{X}$ diagonal), it fails whenever features are
correlated: for $\mathbf{X} = \begin{pmatrix} 1 & 2 \\ 0 & 1 \end{pmatrix}$ ($\det \mathbf{X} =
1$), $\mathbf{w}^* = (4/5, 3/5)^\top$, and any bit precision $m \ge 1$, the first QUBO iteration
uniquely selects $w_1^{(1)*} = 0$ even though $w_1^* = 4/5$, after which the shrinking search
intervals can never move coordinate $1$ beyond $3/4$, leaving both SSE and MSE uniformly bounded
away from $0$ for all $k \ge 1$.

## Main results

- `Papers.arxiv_2505_02788.lemma_convergence_refuted`: Explicit counterexample refuting Lemma 1
  for every bit precision $m \ge 1$ under all standing and local hypotheses (`1 / 2000 < sse` and
  `1 / 4000 < mse` for all $k \ge 1$ on every valid i-QLS trace).
- `Papers.arxiv_2505_02788.lemma_convergence_refuted_unit_box`: Refutation inside the fixed
  symmetric initial box $[-1, 1]^2$ for every $m \ge 1$.
- `Papers.arxiv_2505_02788.not_lemma_convergence_general`: Direct negation of the universally
  quantified statement of Lemma 1 (`main.tex:345-347`).
- `Papers.arxiv_2505_02788.tendsto_mse_zero_of_coordNearest`: Exponential convergence to $0$
  whenever each iteration satisfies the coordinatewise-nearest selection condition (`main.tex:355`).
- `Papers.arxiv_2505_02788.tendsto_mse_zero_of_diag_gram`: Exponential convergence to $0$ for
  every consistent system with orthogonal nonzero columns (positive diagonal $\mathbf{X}^\top
  \mathbf{X}$) and any $m \ge 1$.
- `Papers.arxiv_2505_02788.tendsto_mse_zero_one_dim`: Unconditional exponential convergence for
  all well-posed 1-feature ($d = 1$) least squares problems and all $m \ge 1$.
- `Papers.arxiv_2505_02788.wellPosed_nonvacuity_witness` and
  `Papers.arxiv_2505_02788.diag_gram_convergence_nonvacuity_witness`: Concrete non-degenerate
  joint-hypothesis inhabitation witnesses.
-/

public section

namespace Papers.arxiv_2505_02788

open Filter Matrix Topology

/-! ### Part 1: Refutation of Lemma 1 (`\label{lemma:convergence}`, `main.tex:345-347`) -/

/-- Counterexample feature matrix `X = [[1, 2], [0, 1]] ∈ ℝ^{2 × 2}` with `det X = 1`. -/
def counterexampleX : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 0, 1 => 2
    | 1, 0 => 0
    | _, _ => 1

/-- Counterexample true weight vector `w* = (4/5, 3/5)`. -/
noncomputable def counterexampleWStar : Fin 2 → ℝ :=
  fun i ↦ if i.1 = 0 then (4 : ℝ) / 5 else 3 / 5

/-- Counterexample target vector `y = X *ᵥ w* = (2, 3/5)`. -/
noncomputable def counterexampleY : Fin 2 → ℝ :=
  fun i ↦ if i.1 = 0 then 2 else 3 / 5

/-- Counterexample initial lower bound `l₀ = (0, 0)`. -/
def counterexampleLower : Fin 2 → ℝ :=
  fun _ ↦ 0

/-- Counterexample initial upper bound `u₀ = (2^m - 1, 2^m - 1)`. -/
def counterexampleUpper (m : ℕ) : Fin 2 → ℝ :=
  fun _ ↦ (2 : ℝ) ^ m - 1

/-- Action of `counterexampleX` on any vector `w : Fin 2 → ℝ`. -/
theorem counterexampleX_mulVec (w : Fin 2 → ℝ) :
    (counterexampleX *ᵥ w) 0 = w 0 + 2 * w 1 ∧ (counterexampleX *ᵥ w) 1 = w 1 := by
  constructor
  · simp [counterexampleX, mulVec_apply, dotProduct, Fin.sum_univ_two]
  · simp [counterexampleX, mulVec_apply, dotProduct, Fin.sum_univ_two]

/-- The counterexample least squares problem `(counterexampleX, counterexampleY)` is well-posed
with unique solution `counterexampleWStar`. -/
theorem counterexample_wellPosed :
    IsWellPosed counterexampleX counterexampleY counterexampleWStar := by
  rw [isWellPosed_iff]
  constructor
  · ext i
    fin_cases i
    · change (counterexampleX *ᵥ counterexampleWStar) 0 = counterexampleY 0
      rw [(counterexampleX_mulVec counterexampleWStar).1]
      simp only [counterexampleWStar, counterexampleY, Fin.val_zero, ↓reduceIte, Fin.val_one,
        one_ne_zero]
      norm_num
    · change (counterexampleX *ᵥ counterexampleWStar) 1 = counterexampleY 1
      rw [(counterexampleX_mulVec counterexampleWStar).2]
      simp only [counterexampleWStar, counterexampleY, Fin.val_one, one_ne_zero, ↓reduceIte]
  · intro w hw
    have h0 := congrFun hw 0
    have h1 := congrFun hw 1
    have hm := counterexampleX_mulVec w
    rw [hm.1] at h0
    rw [hm.2] at h1
    ext i
    fin_cases i
    · change w 0 = counterexampleWStar 0
      simp only [counterexampleWStar, counterexampleY, Fin.val_zero, ↓reduceIte, Fin.val_one,
        one_ne_zero] at h0 h1 ⊢
      linarith
    · change w 1 = counterexampleWStar 1
      simp only [counterexampleWStar, counterexampleY, Fin.val_one, one_ne_zero, ↓reduceIte]
        at h1 ⊢
      linarith

/-- For every `1 ≤ m`, `counterexampleWStar` lies strictly in the interior of the initial box
`[0, 2^m - 1]^2`. -/
theorem counterexample_mem_Ioo {m : ℕ} (hm : 1 ≤ m) (i : Fin 2) :
    counterexampleLower i < counterexampleWStar i ∧
      counterexampleWStar i < counterexampleUpper m i := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m - 1 := one_le_two_pow_sub_one hm
  fin_cases i
  · simp only [counterexampleLower, counterexampleWStar, counterexampleUpper, ↓reduceIte]
    constructor <;> linarith
  · simp only [counterexampleLower, counterexampleWStar, counterexampleUpper,
      one_ne_zero, ↓reduceIte]
    constructor <;> linarith

/-- Explicit SSE formula for the counterexample problem. -/
theorem counterexample_sse_eq (w : Fin 2 → ℝ) :
    sse counterexampleX counterexampleY w =
      (2 - (w 0 + 2 * w 1)) ^ 2 + (3 / 5 - w 1) ^ 2 := by
  rw [sse_eq_sum_sq, Fin.sum_univ_two]
  have hm := counterexampleX_mulVec w
  rw [hm.1, hm.2]
  simp [counterexampleY]

/-- Coercivity bound relating coordinate-0 error `(4/5 - w 0)^2` to `sse`. -/
theorem counterexample_coord0_sq_le_five_mul_sse (w : Fin 2 → ℝ) :
    ((4 : ℝ) / 5 - w 0) ^ 2 ≤ 5 * sse counterexampleX counterexampleY w := by
  rw [counterexample_sse_eq]
  nlinarith [sq_nonneg (2 * (2 - (w 0 + 2 * w 1)) + (3 / 5 - w 1))]

/-- Initial step size of the counterexample equals `1` in both coordinates for every `1 ≤ m`. -/
theorem counterexample_stepSize {m : ℕ} (hm : 1 ≤ m) (i : Fin 2) :
    stepSize m counterexampleLower (counterexampleUpper m) i = 1 := by
  rw [stepSize_eq_div, intervalWidth_eq_sub]
  simp only [counterexampleLower, counterexampleUpper, sub_zero]
  exact div_self (ne_of_gt (two_pow_sub_one_pos hm))

/-- At iteration `k = 1`, EVERY valid i-QLS trace on the counterexample uniquely selects the grid
point `(0, 1)` (independent of tie-breaking and valid for every `1 ≤ m`). -/
theorem counterexample_first_step_unique {m : ℕ} (hm : 1 ≤ m)
    (T : IQLSTrace counterexampleX counterexampleY m counterexampleLower (counterexampleUpper m)) :
    T.weight 1 0 = 0 ∧ T.weight 1 1 = 1 := by
  have h2m : 1 < 2 ^ m := by
    calc
      1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  let pCand : Fin 2 → Fin (2 ^ m) := fun i ↦
    if i.1 = 0 then ⟨0, Nat.two_pow_pos m⟩ else ⟨1, h2m⟩
  obtain ⟨bCand, hbCand⟩ :=
    exists_bits_discretizedWeight_eq_gridPoint m counterexampleLower (counterexampleUpper m) pCand
  have hwCand0 : discretizedWeight m counterexampleLower (counterexampleUpper m) bCand 0 = 0 := by
    rw [hbCand 0, gridPoint_eq, counterexample_stepSize hm 0]
    simp [counterexampleLower, pCand]
  have hwCand1 : discretizedWeight m counterexampleLower (counterexampleUpper m) bCand 1 = 1 := by
    rw [hbCand 1, gridPoint_eq, counterexample_stepSize hm 1]
    simp [counterexampleLower, pCand]
  have hsse_cand :
      discretizedSSE counterexampleX counterexampleY m counterexampleLower (counterexampleUpper m)
        bCand = 4 / 25 := by
    rw [discretizedSSE_eq, counterexample_sse_eq, hwCand0, hwCand1]
    norm_num
  have hmin := T.bits_isMin 0 bCand
  rw [T.lower_zero, T.upper_zero, hsse_cand] at hmin
  let a : ℕ := binaryDecodeNat m (T.bits 0 0)
  let b : ℕ := binaryDecodeNat m (T.bits 0 1)
  have hw0 : T.weight 1 0 = (a : ℝ) := by
    rw [T.weight_succ 0, discretizedWeight_apply, T.lower_zero, T.upper_zero,
      counterexample_stepSize hm 0]
    simp [counterexampleLower, a]
  have hw1 : T.weight 1 1 = (b : ℝ) := by
    rw [T.weight_succ 0, discretizedWeight_apply, T.lower_zero, T.upper_zero,
      counterexample_stepSize hm 1]
    simp [counterexampleLower, b]
  have hle : (2 - ((a : ℝ) + 2 * (b : ℝ))) ^ 2 + (3 / 5 - (b : ℝ)) ^ 2 ≤ 4 / 25 := by
    have hEq : discretizedSSE counterexampleX counterexampleY m counterexampleLower
        (counterexampleUpper m) (T.bits 0) =
        sse counterexampleX counterexampleY (T.weight 1) := by
      rw [discretizedSSE_eq, T.weight_succ 0, T.lower_zero, T.upper_zero]
    rw [hEq, counterexample_sse_eq, hw0, hw1] at hmin
    exact hmin
  have hlin_eq : a + 2 * b = 2 := by
    by_contra hne
    have hge1 : (1 : ℝ) ≤ |2 - ((a : ℝ) + 2 * (b : ℝ))| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle1 : a + 2 * b ≤ 1 := by omega
        have hle1' : (a : ℝ) + 2 * (b : ℝ) ≤ 1 := by exact_mod_cast hle1
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have hge3 : 3 ≤ a + 2 * b := by omega
        have hge3' : (3 : ℝ) ≤ (a : ℝ) + 2 * (b : ℝ) := by exact_mod_cast hge3
        rw [abs_of_nonpos (by linarith)]
        linarith
    have hsq1 : (1 : ℝ) ≤ (2 - ((a : ℝ) + 2 * (b : ℝ))) ^ 2 := by
      have hsq_abs : (1 : ℝ) ^ 2 ≤ |2 - ((a : ℝ) + 2 * (b : ℝ))| ^ 2 :=
        pow_le_pow_left₀ zero_le_one hge1 2
      simpa [sq_abs] using hsq_abs
    nlinarith [sq_nonneg ((3 : ℝ) / 5 - (b : ℝ))]
  have hb_eq : b = 1 := by
    have hb_le : b ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb_le with hb0 | hb1
    · exfalso
      rw [hb0] at hle
      simp only [Nat.cast_zero, mul_zero, add_zero, sub_zero] at hle
      nlinarith [sq_nonneg ((2 : ℝ) - (a : ℝ))]
    · exact hb1
  have ha_eq : a = 0 := by omega
  rw [hw0, hw1, ha_eq, hb_eq]
  simp

/-- Reachable radius bound for the counterexample is at most `3/4` for every `1 ≤ m`. -/
theorem counterexample_radius_le {m : ℕ} (hm : 1 ≤ m) :
    intervalWidth counterexampleLower (counterexampleUpper m) 0 /
        (2 * (contractionFactor m - 1)) ≤ (3 : ℝ) / 4 := by
  rw [intervalWidth_eq_sub]
  simp only [counterexampleLower, counterexampleUpper, sub_zero]
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [contractionFactor_one]
    norm_num
  · have h2 : 2 ≤ m := hm2
    rw [contractionFactor_of_two_le h2]
    have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ m := by
      calc
        (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) h2
    have hden : (0 : ℝ) < 2 * ((2 : ℝ) ^ m - 1 - 1) := by linarith
    rw [div_le_iff₀ hden]
    linarith

/-- Uniform positive lower bounds on SSE and MSE for EVERY iteration `k ≥ 1` of EVERY valid
i-QLS trace on the counterexample problem. -/
theorem counterexample_error_lower_bound {m : ℕ} (hm : 1 ≤ m)
    (T : IQLSTrace counterexampleX counterexampleY m counterexampleLower (counterexampleUpper m))
    {k : ℕ} (hk : 1 ≤ k) :
    (1 : ℝ) / 2000 < sse counterexampleX counterexampleY (T.weight k) ∧
      (1 : ℝ) / 4000 < mse counterexampleX counterexampleY (T.weight k) := by
  have hlu : ∀ j : Fin 2, counterexampleLower j ≤ counterexampleUpper m j := fun j ↦ by
    have hmem := counterexample_mem_Ioo hm j
    linarith
  have hlt0 : counterexampleLower 0 < counterexampleUpper m 0 := by
    have hmem := counterexample_mem_Ioo hm 0
    linarith
  have hrad := T.abs_weight_sub_weight_one_lt hm hlu hlt0 hk
  have hstep1 := (counterexample_first_step_unique hm T).1
  rw [hstep1, sub_zero] at hrad
  have hw0_lt : T.weight k 0 < (3 : ℝ) / 4 := by
    have habs := (abs_lt.mp hrad).2
    linarith [counterexample_radius_le hm]
  have hgap : (1 : ℝ) / 20 < (4 : ℝ) / 5 - T.weight k 0 := by linarith
  have hsq : ((1 : ℝ) / 20) ^ 2 < ((4 : ℝ) / 5 - T.weight k 0) ^ 2 := by
    nlinarith
  have hcoerc := counterexample_coord0_sq_le_five_mul_sse (T.weight k)
  have hsse : (1 : ℝ) / 2000 < sse counterexampleX counterexampleY (T.weight k) := by
    linarith
  have hmse : (1 : ℝ) / 4000 < mse counterexampleX counterexampleY (T.weight k) := by
    rw [mse_eq_inv_mul_sse]
    norm_num at hsse ⊢
    linarith
  exact ⟨hsse, hmse⟩

/-- Helper: a sequence bounded below by a positive constant `c > 0` for all `k ≥ 1` cannot converge
to `0`. -/
private theorem not_tendsto_zero_of_pos_lower_bound {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hge : ∀ k : ℕ, 1 ≤ k → c < f k) : ¬ Tendsto f atTop (𝓝 0) := by
  intro htend
  have hev : ∀ᶠ k in atTop, f k < c :=
    htend.eventually (Iio_mem_nhds hc)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
  have h1 := hK (max K 1) (le_max_left K 1)
  have h2 := hge (max K 1) (le_max_right K 1)
  linarith

/-- **Refutation of Lemma 1 (`\label{lemma:convergence}`, `main.tex:345-347`)**:
For EVERY bit precision `m ≥ 1`, there exists a well-posed 2-feature linear least squares problem
`(X, y, w*)` with `w*_i ∈ (l₀_i, u₀_i)` strictly inside the initial bounds and a nonempty family of
exact i-QLS traces such that EVERY exact trace has both SSE and MSE uniformly bounded away from
`0` for all `k ≥ 1` (hence neither converges to `0`, let alone exponentially). -/
theorem lemma_convergence_refuted (m : ℕ) (hm : 1 ≤ m) :
    ∃ (X : Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 2 → ℝ) (wStar l₀ u₀ : Fin 2 → ℝ),
      IsWellPosed X y wStar ∧
      (∀ i : Fin 2, l₀ i < wStar i ∧ wStar i < u₀ i) ∧
      Nonempty (IQLSTrace X y m l₀ u₀) ∧
      ∀ T : IQLSTrace X y m l₀ u₀,
        (∀ k : ℕ, 1 ≤ k → (1 : ℝ) / 2000 < sse X y (T.weight k) ∧
          (1 : ℝ) / 4000 < mse X y (T.weight k)) ∧
        ¬ Tendsto (fun k ↦ sse X y (T.weight k)) atTop (𝓝 0) ∧
        ¬ Tendsto (fun k ↦ mse X y (T.weight k)) atTop (𝓝 0) := by
  refine ⟨counterexampleX, counterexampleY, counterexampleWStar, counterexampleLower,
    counterexampleUpper m, counterexample_wellPosed, counterexample_mem_Ioo hm,
    exists_iqlsTrace _ _ _ _ _, fun T ↦ ?_⟩
  refine ⟨fun k hk ↦ counterexample_error_lower_bound hm T hk, ?_, ?_⟩
  · exact not_tendsto_zero_of_pos_lower_bound (by norm_num) fun k hk ↦
      (counterexample_error_lower_bound hm T hk).1
  · exact not_tendsto_zero_of_pos_lower_bound (by norm_num) fun k hk ↦
      (counterexample_error_lower_bound hm T hk).2

/-- Direct negation of the universally quantified literal statement of Lemma 1
(`\label{lemma:convergence}`, `main.tex:345-347`). -/
theorem not_lemma_convergence_general :
    ¬ (∀ (N d m : ℕ), 1 ≤ N → 1 ≤ d → 1 ≤ m →
        ∀ (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ) (wStar l₀ u₀ : Fin d → ℝ),
          IsWellPosed X y wStar →
          (∀ i : Fin d, l₀ i ≤ wStar i ∧ wStar i ≤ u₀ i) →
          ∀ T : IQLSTrace X y m l₀ u₀,
            Tendsto (fun k ↦ mse X y (T.weight k)) atTop (𝓝 0)) := by
  intro hclaim
  obtain ⟨X, y, wStar, l₀, u₀, hwp, hmem, ⟨T⟩, href⟩ := lemma_convergence_refuted 2 (by norm_num)
  have htend := hclaim 2 2 2 (by norm_num) (by norm_num) (by norm_num) X y wStar l₀ u₀ hwp
    (fun i ↦ ⟨le_of_lt (hmem i).1, le_of_lt (hmem i).2⟩) T
  exact (href T).2.2 htend

/-- **Refutation of Lemma 1 inside the fixed symmetric unit box `[-1, 1]^2`**:
Even when the initial search box is fixed to `[-1, 1]^2` (as in the experiments of `main.tex`),
for EVERY bit precision `m ≥ 1`, there exists a well-posed 2-feature problem on `counterexampleX`
whose unique solution `w*` lies strictly in `(-1, 1)^2` and for which EVERY exact i-QLS trace
fails to converge to `0`. -/
theorem lemma_convergence_refuted_unit_box (m : ℕ) (hm : 1 ≤ m) :
    ∃ (y : Fin 2 → ℝ) (wStar : Fin 2 → ℝ),
      IsWellPosed counterexampleX y wStar ∧
      (∀ i : Fin 2, (-1 : ℝ) < wStar i ∧ wStar i < 1) ∧
      Nonempty (IQLSTrace counterexampleX y m (fun _ ↦ -1) (fun _ ↦ 1)) ∧
      ∀ T : IQLSTrace counterexampleX y m (fun _ ↦ -1) (fun _ ↦ 1),
        (∀ k : ℕ, 1 ≤ k →
          (2 / ((2 : ℝ) ^ m - 1)) ^ 2 / 4000 < mse counterexampleX y (T.weight k)) ∧
        ¬ Tendsto (fun k ↦ mse counterexampleX y (T.weight k)) atTop (𝓝 0) := by
  let l₀ : Fin 2 → ℝ := fun _ ↦ -1
  let u₀ : Fin 2 → ℝ := fun _ ↦ 1
  let δ : ℝ := 2 / ((2 : ℝ) ^ m - 1)
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ m - 1 := two_pow_sub_one_pos hm
  have hδ_pos : 0 < δ := div_pos two_pos hden_pos
  have hδ_le : δ ≤ 2 := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m - 1 := one_le_two_pow_sub_one hm
    dsimp only [δ]
    rw [div_le_iff₀ hden_pos]
    linarith
  let wStar : Fin 2 → ℝ := fun i ↦ -1 + δ * counterexampleWStar i
  let y : Fin 2 → ℝ := counterexampleX *ᵥ wStar
  have hwp : IsWellPosed counterexampleX y wStar := by
    rw [isWellPosed_iff]
    refine ⟨rfl, fun w hw ↦ ?_⟩
    have h0 := congrFun hw 0
    have h1 := congrFun hw 1
    have hmw := counterexampleX_mulVec w
    have hms := counterexampleX_mulVec wStar
    dsimp only [y] at h0 h1
    rw [hmw.1, hms.1] at h0
    rw [hmw.2, hms.2] at h1
    ext i
    fin_cases i
    · change w 0 = wStar 0
      linarith
    · change w 1 = wStar 1
      linarith
  have hmem : ∀ i : Fin 2, l₀ i < wStar i ∧ wStar i < u₀ i := by
    intro i
    fin_cases i
    · simp only [l₀, u₀, wStar, counterexampleWStar, ↓reduceIte]
      constructor <;> nlinarith
    · simp only [l₀, u₀, wStar, counterexampleWStar, one_ne_zero, ↓reduceIte]
      constructor <;> nlinarith
  refine ⟨y, wStar, hwp, hmem, exists_iqlsTrace _ _ _ _ _, fun T ↦ ?_⟩
  have hstep_δ : ∀ i : Fin 2, stepSize m l₀ u₀ i = δ := fun i ↦ by
    rw [stepSize_eq_div, intervalWidth_eq_sub]
    simp only [l₀, u₀, δ]
    ring
  have hsse_scale : ∀ w : Fin 2 → ℝ,
      sse counterexampleX y w =
        ((w 0 + 1 - δ * (4 / 5)) + 2 * (w 1 + 1 - δ * (3 / 5))) ^ 2 +
          (w 1 + 1 - δ * (3 / 5)) ^ 2 := by
    intro w
    rw [sse_eq_sum_sq, Fin.sum_univ_two]
    have hmw := counterexampleX_mulVec w
    have hms := counterexampleX_mulVec wStar
    dsimp only [y]
    rw [hmw.1, hmw.2, hms.1, hms.2]
    simp only [wStar, counterexampleWStar, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
    ring
  have hstep1 : T.weight 1 0 = -1 := by
    have h2m : 1 < 2 ^ m := by
      calc
        1 < 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    let pCand : Fin 2 → Fin (2 ^ m) := fun i ↦
      if i.1 = 0 then ⟨0, Nat.two_pow_pos m⟩ else ⟨1, h2m⟩
    obtain ⟨bCand, hbCand⟩ := exists_bits_discretizedWeight_eq_gridPoint m l₀ u₀ pCand
    have hwCand0 : discretizedWeight m l₀ u₀ bCand 0 = -1 := by
      rw [hbCand 0, gridPoint_eq, hstep_δ 0]
      simp [l₀, pCand]
    have hwCand1 : discretizedWeight m l₀ u₀ bCand 1 = -1 + δ := by
      rw [hbCand 1, gridPoint_eq, hstep_δ 1]
      simp [l₀, pCand]
    have hsse_cand : discretizedSSE counterexampleX y m l₀ u₀ bCand = δ ^ 2 * (4 / 25) := by
      rw [discretizedSSE_eq, hsse_scale, hwCand0, hwCand1]
      ring
    have hmin := T.bits_isMin 0 bCand
    rw [T.lower_zero, T.upper_zero, hsse_cand] at hmin
    let a : ℕ := binaryDecodeNat m (T.bits 0 0)
    let b : ℕ := binaryDecodeNat m (T.bits 0 1)
    have hw0 : T.weight 1 0 = -1 + δ * (a : ℝ) := by
      rw [T.weight_succ 0, discretizedWeight_apply, T.lower_zero, T.upper_zero, hstep_δ 0]
    have hw1 : T.weight 1 1 = -1 + δ * (b : ℝ) := by
      rw [T.weight_succ 0, discretizedWeight_apply, T.lower_zero, T.upper_zero, hstep_δ 1]
    have hle : δ ^ 2 * ((2 - ((a : ℝ) + 2 * (b : ℝ))) ^ 2 + (3 / 5 - (b : ℝ)) ^ 2) ≤
        δ ^ 2 * (4 / 25) := by
      have hEq : discretizedSSE counterexampleX y m l₀ u₀ (T.bits 0) =
          sse counterexampleX y (T.weight 1) := by
        rw [discretizedSSE_eq, T.weight_succ 0, T.lower_zero, T.upper_zero]
      rw [hEq, hsse_scale, hw0, hw1] at hmin
      linarith
    have hle' : (2 - ((a : ℝ) + 2 * (b : ℝ))) ^ 2 + (3 / 5 - (b : ℝ)) ^ 2 ≤ 4 / 25 :=
      le_of_mul_le_mul_left hle (sq_pos_of_pos hδ_pos)
    have hlin_eq : a + 2 * b = 2 := by
      by_contra hne
      have hge1 : (1 : ℝ) ≤ |2 - ((a : ℝ) + 2 * (b : ℝ))| := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle1 : (a : ℝ) + 2 * (b : ℝ) ≤ 1 := by
            exact_mod_cast (show a + 2 * b ≤ 1 by omega)
          rw [abs_of_nonneg (by linarith)]
          linarith
        · have hge3 : (3 : ℝ) ≤ (a : ℝ) + 2 * (b : ℝ) := by
            exact_mod_cast (show 3 ≤ a + 2 * b by omega)
          rw [abs_of_nonpos (by linarith)]
          linarith
      have hsq1 : (1 : ℝ) ≤ (2 - ((a : ℝ) + 2 * (b : ℝ))) ^ 2 := by
        have hsq_abs : (1 : ℝ) ^ 2 ≤ |2 - ((a : ℝ) + 2 * (b : ℝ))| ^ 2 :=
          pow_le_pow_left₀ zero_le_one hge1 2
        simpa [sq_abs] using hsq_abs
      nlinarith [sq_nonneg ((3 : ℝ) / 5 - (b : ℝ))]
    have hb_eq : b = 1 := by
      have hb_le : b ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb_le with hb0 | hb1
      · exfalso
        rw [hb0] at hle'
        simp only [Nat.cast_zero, mul_zero, add_zero, sub_zero] at hle'
        nlinarith [sq_nonneg ((2 : ℝ) - (a : ℝ))]
      · exact hb1
    have ha_eq : a = 0 := by omega
    rw [hw0, ha_eq]
    simp
  have hrad_le : intervalWidth l₀ u₀ 0 / (2 * (contractionFactor m - 1)) ≤ (3 : ℝ) / 4 * δ := by
    rw [intervalWidth_eq_sub]
    simp only [l₀, u₀, δ]
    rcases eq_or_lt_of_le hm with rfl | hm2
    · rw [contractionFactor_one]
      norm_num
    · have h2 : 2 ≤ m := hm2
      rw [contractionFactor_of_two_le h2]
      have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ m := by
        calc
          (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
          _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) h2
      have hd1 : (0 : ℝ) < 2 * ((2 : ℝ) ^ m - 1 - 1) := by linarith
      have hd2 : (0 : ℝ) < (2 : ℝ) ^ m - 1 := by linarith
      rw [show (1 : ℝ) - -1 = 2 by norm_num]
      rw [div_le_iff₀ hd1]
      have hmul : (3 : ℝ) / 4 * (2 / ((2 : ℝ) ^ m - 1)) * (2 * ((2 : ℝ) ^ m - 1 - 1)) =
          3 * ((2 : ℝ) ^ m - 2) / ((2 : ℝ) ^ m - 1) := by
        field_simp [ne_of_gt hd2]
        ring
      rw [hmul, le_div_iff₀ hd2]
      linarith
  have hbound : ∀ k : ℕ, 1 ≤ k → δ ^ 2 / 4000 < mse counterexampleX y (T.weight k) := by
    intro k hk
    have hlu : ∀ j : Fin 2, l₀ j ≤ u₀ j := fun _ ↦ by norm_num [l₀, u₀]
    have hlt0 : l₀ 0 < u₀ 0 := by norm_num [l₀, u₀]
    have hrad := T.abs_weight_sub_weight_one_lt hm hlu (i := 0) hlt0 hk
    rw [hstep1] at hrad
    have hw0_lt : T.weight k 0 - (-1) < (3 : ℝ) / 4 * δ :=
      lt_of_lt_of_le (abs_lt.mp hrad).2 hrad_le
    have hgap : (1 : ℝ) / 20 * δ < (4 : ℝ) / 5 * δ - (T.weight k 0 + 1) := by linarith
    have hcoerc : ((4 : ℝ) / 5 * δ - (T.weight k 0 + 1)) ^ 2 ≤
        5 * sse counterexampleX y (T.weight k) := by
      rw [hsse_scale]
      set u1 := T.weight k 0 + 1 - δ * (4 / 5)
      set u2 := T.weight k 1 + 1 - δ * (3 / 5)
      have hkey : ((4 : ℝ) / 5 * δ - (T.weight k 0 + 1)) ^ 2 = u1 ^ 2 := by
        dsimp only [u1]
        ring
      rw [hkey]
      nlinarith [sq_nonneg (2 * u1 + 5 * u2)]
    have hsq : ((1 : ℝ) / 20 * δ) ^ 2 < ((4 : ℝ) / 5 * δ - (T.weight k 0 + 1)) ^ 2 := by
      have hpos : 0 < (1 : ℝ) / 20 * δ := by linarith
      nlinarith
    have hsse : δ ^ 2 / 2000 < sse counterexampleX y (T.weight k) := by
      nlinarith
    rw [mse_eq_inv_mul_sse]
    norm_num at hsse ⊢
    linarith
  exact ⟨hbound, not_tendsto_zero_of_pos_lower_bound (by positivity) hbound⟩

/-! ### Part 2: Positive Convergence Domain (Coordinatewise-Nearest, Orthogonal Columns, and 1D) -/

/-- Coordinatewise nearest-grid-point selection condition assumed in the proof of Lemma 1
(`main.tex:178, 355`): in every coordinate `i`, `w i` is a closest point to `wStar i` among the
`2^m` equally spaced grid points in `[l i, u i]`. -/
def IsCoordNearest {d : ℕ} (m : ℕ) (l u wStar w : Fin d → ℝ) : Prop :=
  ∀ (i : Fin d) (p : Fin (2 ^ m)), |w i - wStar i| ≤ |gridPoint m l u i p - wStar i|

/-- Any point `x ∈ [l i, u i]` is within half a step size `δ_i / 2` of some grid point on the
`2^m`-point uniform grid in `[l i, u i]`. -/
theorem exists_gridPoint_dist_le_half_step {d m : ℕ} (hm : 1 ≤ m) {l u : Fin d → ℝ} {i : Fin d}
    (hlu : l i ≤ u i) {x : ℝ} (hx : x ∈ Set.Icc (l i) (u i)) :
    ∃ p : Fin (2 ^ m), |gridPoint m l u i p - x| ≤ stepSize m l u i / 2 := by
  have hden : (0 : ℝ) < (2 : ℝ) ^ m - 1 := two_pow_sub_one_pos hm
  rcases eq_or_lt_of_le hlu with heq | hlt
  · refine ⟨⟨0, Nat.two_pow_pos m⟩, ?_⟩
    have hx_eq : x = l i := le_antisymm (heq ▸ hx.2) hx.1
    rw [gridPoint_zero, hx_eq, sub_self, abs_zero, stepSize_eq_div, intervalWidth_eq_sub, heq,
      sub_self, zero_div, zero_div]
  · have hδ : 0 < stepSize m l u i := by
      rw [stepSize_eq_div, intervalWidth_eq_sub]
      exact div_pos (sub_pos.mpr hlt) hden
    let t : ℝ := (x - l i) / stepSize m l u i
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) (le_of_lt hδ)
    have htm : t ≤ (2 : ℝ) ^ m - 1 := by
      dsimp only [t]
      rw [div_le_iff₀ hδ, stepSize_eq_div, intervalWidth_eq_sub,
        mul_div_cancel₀ _ (ne_of_gt hden)]
      linarith [hx.2]
    let q : ℕ := Nat.floor t
    have hq_le_t : (q : ℝ) ≤ t := Nat.floor_le ht0
    have ht_lt_q1 : t < (q : ℝ) + 1 := Nat.lt_floor_add_one t
    have hq_le_max : q ≤ 2 ^ m - 1 := by
      have hcast : ((2 ^ m - 1 : ℕ) : ℝ) = (2 : ℝ) ^ m - 1 := by
        rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      have hq_real : (q : ℝ) ≤ ((2 ^ m - 1 : ℕ) : ℝ) := by
        rw [hcast]
        linarith
      exact_mod_cast hq_real
    by_cases htop : q = 2 ^ m - 1
    · refine ⟨⟨2 ^ m - 1, Nat.sub_lt (Nat.two_pow_pos m) Nat.zero_lt_one⟩, ?_⟩
      have ht_eq : t = (2 : ℝ) ^ m - 1 := by
        have hcast : ((2 ^ m - 1 : ℕ) : ℝ) = (2 : ℝ) ^ m - 1 := by
          rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        rw [htop, hcast] at hq_le_t
        linarith
      have hx_eq : x = u i := by
        have := (div_eq_iff (ne_of_gt hδ)).mp ht_eq
        rw [stepSize_eq_div, intervalWidth_eq_sub, mul_div_cancel₀ _ (ne_of_gt hden)] at this
        linarith
      rw [gridPoint_last hm, hx_eq, sub_self, abs_zero]
      linarith
    · have hq_lt : q < 2 ^ m - 1 := Nat.lt_of_le_of_ne hq_le_max htop
      have hq_lt_pow : q < 2 ^ m := by omega
      have hq1_lt_pow : q + 1 < 2 ^ m := by omega
      by_cases hhalf : t - (q : ℝ) ≤ 1 / 2
      · refine ⟨⟨q, hq_lt_pow⟩, ?_⟩
        rw [gridPoint_eq]
        have hx_repr : x = l i + stepSize m l u i * t := by
          dsimp only [t]
          rw [mul_div_cancel₀ _ (ne_of_gt hδ)]
          ring
        have hdiff : l i + stepSize m l u i * (q : ℝ) - x =
            stepSize m l u i * ((q : ℝ) - t) := by
          rw [hx_repr]
          ring
        rw [hdiff, abs_mul, abs_of_pos hδ, abs_of_nonpos (by linarith)]
        nlinarith
      · refine ⟨⟨q + 1, hq1_lt_pow⟩, ?_⟩
        rw [gridPoint_eq]
        have hx_repr : x = l i + stepSize m l u i * t := by
          dsimp only [t]
          rw [mul_div_cancel₀ _ (ne_of_gt hδ)]
          ring
        have hdiff : l i + stepSize m l u i * ((q + 1 : ℕ) : ℝ) - x =
            stepSize m l u i * (((q : ℝ) + 1) - t) := by
          rw [hx_repr, Nat.cast_add, Nat.cast_one]
          ring
        rw [hdiff, abs_mul, abs_of_pos hδ, abs_of_nonneg (by linarith)]
        nlinarith

/-- When `y = X *ᵥ wStar` and the Gram matrix `Xᵀ * X` is diagonal with strictly positive
diagonal entries (orthogonal nonzero feature columns), every global QUBO minimizer automatically
satisfies the coordinatewise-nearest grid-point property `IsCoordNearest`. -/
theorem isCoordNearest_of_diag_gram {N d m : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    {y : Fin N → ℝ} {wStar l u : Fin d → ℝ} (hy : X *ᵥ wStar = y)
    (hdiag : ∀ i j : Fin d, i ≠ j → (Xᵀ * X) i j = 0)
    (hpos : ∀ i : Fin d, 0 < (Xᵀ * X) i i)
    {bStar : Fin d → Fin m → Bool}
    (hmin : ∀ b : Fin d → Fin m → Bool,
      discretizedSSE X y m l u bStar ≤ discretizedSSE X y m l u b) :
    IsCoordNearest m l u wStar (discretizedWeight m l u bStar) := by
  intro i p
  classical
  let bAlt : Fin d → Fin m → Bool := Function.update bStar i (binaryEncodeNat m p.1)
  have hle := hmin bAlt
  rw [discretizedSSE_eq, discretizedSSE_eq,
    sse_eq_sum_diag_sq_of_diag_gram X hy hdiag,
    sse_eq_sum_diag_sq_of_diag_gram X hy hdiag] at hle
  have hsplit := Finset.add_sum_erase (s := Finset.univ)
    (f := fun j : Fin d ↦ (Xᵀ * X) j j * (discretizedWeight m l u bStar j - wStar j) ^ 2)
    (Finset.mem_univ i)
  have hsplitAlt := Finset.add_sum_erase (s := Finset.univ)
    (f := fun j : Fin d ↦ (Xᵀ * X) j j * (discretizedWeight m l u bAlt j - wStar j) ^ 2)
    (Finset.mem_univ i)
  have hother :
      ∑ j ∈ Finset.univ.erase i,
          (Xᵀ * X) j j * (discretizedWeight m l u bStar j - wStar j) ^ 2 =
        ∑ j ∈ Finset.univ.erase i,
          (Xᵀ * X) j j * (discretizedWeight m l u bAlt j - wStar j) ^ 2 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp [discretizedWeight_apply, bAlt, Function.update_of_ne hji]
  have hcoord :
      (Xᵀ * X) i i * (discretizedWeight m l u bStar i - wStar i) ^ 2 ≤
        (Xᵀ * X) i i * (discretizedWeight m l u bAlt i - wStar i) ^ 2 := by
    linarith
  have hsq : (discretizedWeight m l u bStar i - wStar i) ^ 2 ≤
      (discretizedWeight m l u bAlt i - wStar i) ^ 2 :=
    le_of_mul_le_mul_left hcoord (hpos i)
  have halt_eq : discretizedWeight m l u bAlt i = gridPoint m l u i p := by
    rw [discretizedWeight_apply, gridPoint_eq]
    simp only [bAlt, Function.update_self, binaryDecodeNat_binaryEncodeNat m p.2]
  rw [halt_eq] at hsq
  exact sq_le_sq.mp hsq

/-- Exponential coordinate-error decay for ALL `m ≥ 1` (covering both `m = 1` and `m ≥ 2`) along
any i-QLS trace whose iterations satisfy coordinatewise-nearest grid selection. -/
theorem IQLSTrace.abs_weight_sub_le_of_coordNearest {N d m : ℕ} (hm : 1 ≤ m)
    {X : Matrix (Fin N) (Fin d) ℝ} {y : Fin N → ℝ} {l₀ u₀ wStar : Fin d → ℝ}
    (T : IQLSTrace X y m l₀ u₀)
    (hinit : ∀ i : Fin d, l₀ i ≤ wStar i ∧ wStar i ≤ u₀ i)
    (hnear : ∀ k : ℕ, IsCoordNearest m (T.lower k) (T.upper k) wStar (T.weight (k + 1)))
    (i : Fin d) {k : ℕ} (hk : 1 ≤ k) :
    |T.weight k i - wStar i| ≤ intervalWidth l₀ u₀ i / contractionFactor m ^ k := by
  have hlu : ∀ j : Fin d, l₀ j ≤ u₀ j := fun j ↦ le_trans (hinit j).1 (hinit j).2
  rcases eq_or_lt_of_le hm with rfl | hm2
  · -- Case m = 1: induction on n where k = n + 1, invariant |w^{(n+1)} - w*| ≤ Δ^{(n+1)}
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hind : ∀ n : ℕ,
        |T.weight (n + 1) i - wStar i| ≤
          intervalWidth (T.lower (n + 1)) (T.upper (n + 1)) i := by
      intro n
      induction n with
      | zero =>
        have hmem : wStar i ∈ Set.Icc (T.lower 0 i) (T.upper 0 i) := by
          rw [T.lower_zero, T.upper_zero]
          exact hinit i
        obtain ⟨p, hp⟩ := exists_gridPoint_dist_le_half_step (le_refl 1)
          (T.lower_le_upper (le_refl 1) (hlu i) 0) hmem
        have hle := le_trans (hnear 0 i p) hp
        have hstep_eq : stepSize 1 (T.lower 0) (T.upper 0) i / 2 =
            intervalWidth (T.lower 1) (T.upper 1) i := by
          rw [T.intervalWidth_eq i 1, T.lower_zero, T.upper_zero, stepSize_eq_div,
            contractionFactor_one, pow_one]
          norm_num
        linarith
      | succ n ih =>
        have hΔ_nonneg : 0 ≤ intervalWidth (T.lower (n + 1)) (T.upper (n + 1)) i := by
          rw [intervalWidth_eq_sub]
          exact sub_nonneg.mpr (T.lower_le_upper (le_refl 1) (hlu i) (n + 1))
        have hΔ_next : intervalWidth (T.lower (n + 2)) (T.upper (n + 2)) i =
            intervalWidth (T.lower (n + 1)) (T.upper (n + 1)) i / 2 := by
          rw [T.intervalWidth_eq i (n + 2), T.intervalWidth_eq i (n + 1),
            contractionFactor_one, pow_succ, div_div]
        have hg0 : gridPoint 1 (T.lower (n + 1)) (T.upper (n + 1)) i ⟨0, by norm_num⟩ =
            T.weight (n + 1) i - intervalWidth (T.lower (n + 1)) (T.upper (n + 1)) i / 2 := by
          rw [gridPoint_zero, T.lower_succ_eq_sub_half_width n i]
        have hg1 : gridPoint 1 (T.lower (n + 1)) (T.upper (n + 1)) i ⟨1, by norm_num⟩ =
            T.weight (n + 1) i + intervalWidth (T.lower (n + 1)) (T.upper (n + 1)) i / 2 := by
          have hlast := gridPoint_last (le_refl 1) (T.lower (n + 1)) (T.upper (n + 1)) i
          simpa [T.upper_succ_eq_add_half_width n i] using hlast
        have hpair : ∃ p : Fin (2 ^ 1),
            |gridPoint 1 (T.lower (n + 1)) (T.upper (n + 1)) i p - wStar i| ≤
              intervalWidth (T.lower (n + 1)) (T.upper (n + 1)) i / 2 := by
          have habs := abs_le.mp ih
          by_cases hsign : T.weight (n + 1) i ≤ wStar i
          · refine ⟨⟨1, by norm_num⟩, ?_⟩
            rw [hg1, abs_le]
            constructor <;> linarith
          · refine ⟨⟨0, by norm_num⟩, ?_⟩
            rw [hg0, abs_le]
            constructor <;> linarith
        obtain ⟨p, hp⟩ := hpair
        have hle := le_trans (hnear (n + 1) i p) hp
        linarith
    simpa [T.intervalWidth_eq i (n + 1)] using hind n
  · -- Case m ≥ 2: invariant w* ∈ [l^{(k)}, u^{(k)}] for all k ≥ 0
    have h2 : 2 ≤ m := hm2
    have hmem_all : ∀ k : ℕ, wStar i ∈ Set.Icc (T.lower k i) (T.upper k i) := by
      intro k
      induction k with
      | zero =>
        rw [T.lower_zero, T.upper_zero]
        exact hinit i
      | succ k ih =>
        obtain ⟨p, hp⟩ := exists_gridPoint_dist_le_half_step hm
          (T.lower_le_upper hm (hlu i) k) ih
        have hdist : |T.weight (k + 1) i - wStar i| ≤ stepSize m (T.lower k) (T.upper k) i / 2 :=
          le_trans (hnear k i p) hp
        rw [T.lower_succ k, T.upper_succ k, nextLower_apply, nextUpper_apply,
          contractionScale_of_two_le h2, mul_one, ← T.weight_succ k]
        have habs := abs_le.mp hdist
        exact ⟨by linarith, by linarith⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
    obtain ⟨p, hp⟩ := exists_gridPoint_dist_le_half_step hm
      (T.lower_le_upper hm (hlu i) n) (hmem_all n)
    have hdist : |T.weight (n + 1) i - wStar i| ≤ stepSize m (T.lower n) (T.upper n) i / 2 :=
      le_trans (hnear n i p) hp
    have hstep_eq : stepSize m (T.lower n) (T.upper n) i =
        intervalWidth l₀ u₀ i / contractionFactor m ^ (n + 1) := by
      rw [stepSize_eq_div, T.intervalWidth_eq i n, ← contractionFactor_of_two_le h2,
        div_div, pow_succ]
    have hΔ_nonneg : 0 ≤ intervalWidth l₀ u₀ i / contractionFactor m ^ (n + 1) := by
      rw [intervalWidth_eq_sub]
      exact div_nonneg (sub_nonneg.mpr (hlu i))
        (pow_nonneg (le_of_lt (contractionFactor_pos hm)) (n + 1))
    linarith

/-- Explicit exponential upper bound on SSE under coordinatewise-nearest grid selection
for every `m ≥ 1` and `k ≥ 1`. -/
theorem IQLSTrace.sse_le_of_coordNearest {N d m : ℕ} (hm : 1 ≤ m)
    {X : Matrix (Fin N) (Fin d) ℝ} {y : Fin N → ℝ} {l₀ u₀ wStar : Fin d → ℝ}
    (T : IQLSTrace X y m l₀ u₀) (hy : X *ᵥ wStar = y)
    (hinit : ∀ i : Fin d, l₀ i ≤ wStar i ∧ wStar i ≤ u₀ i)
    (hnear : ∀ k : ℕ, IsCoordNearest m (T.lower k) (T.upper k) wStar (T.weight (k + 1)))
    {k : ℕ} (hk : 1 ≤ k) :
    sse X y (T.weight k) ≤
      (∑ n : Fin N, (∑ i : Fin d, |X n i| * intervalWidth l₀ u₀ i) ^ 2) /
        contractionFactor m ^ (2 * k) := by
  have hq_pos : 0 < contractionFactor m ^ k := pow_pos (contractionFactor_pos hm) k
  rw [sse_eq_sum_sq, Finset.sum_div]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hres : y n - (X *ᵥ T.weight k) n = ∑ i : Fin d, X n i * (wStar i - T.weight k i) := by
    have hyn : y n = (X *ᵥ wStar) n := congrFun hy.symm n
    rw [hyn, mulVec_apply, mulVec_apply, dotProduct, dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.row_apply]
    ring
  have habs_le : |y n - (X *ᵥ T.weight k) n| ≤
      (∑ i : Fin d, |X n i| * intervalWidth l₀ u₀ i) / contractionFactor m ^ k := by
    rw [hres, Finset.sum_div]
    calc
      |∑ i : Fin d, X n i * (wStar i - T.weight k i)|
          ≤ ∑ i : Fin d, |X n i * (wStar i - T.weight k i)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin d, |X n i| * |T.weight k i - wStar i| := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [abs_mul, abs_sub_comm]
      _ ≤ ∑ i : Fin d, |X n i| * (intervalWidth l₀ u₀ i / contractionFactor m ^ k) := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
              (T.abs_weight_sub_le_of_coordNearest hm hinit hnear i hk) (abs_nonneg _)
      _ = ∑ i : Fin d, |X n i| * intervalWidth l₀ u₀ i / contractionFactor m ^ k := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
  have hsq := pow_le_pow_left₀ (abs_nonneg _) habs_le 2
  rw [sq_abs, div_pow, ← pow_mul, mul_comm k 2] at hsq
  exact hsq

/-- Exponential convergence of both SSE and MSE to `0` under coordinatewise-nearest grid
selection (`main.tex:355-381`). -/
theorem IQLSTrace.tendsto_mse_zero_of_coordNearest {N d m : ℕ} (hm : 1 ≤ m)
    {X : Matrix (Fin N) (Fin d) ℝ} {y : Fin N → ℝ} {l₀ u₀ wStar : Fin d → ℝ}
    (T : IQLSTrace X y m l₀ u₀) (hy : X *ᵥ wStar = y)
    (hinit : ∀ i : Fin d, l₀ i ≤ wStar i ∧ wStar i ≤ u₀ i)
    (hnear : ∀ k : ℕ, IsCoordNearest m (T.lower k) (T.upper k) wStar (T.weight (k + 1))) :
    Tendsto (fun k ↦ sse X y (T.weight k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ mse X y (T.weight k)) atTop (𝓝 0) := by
  let C : ℝ := ∑ n : Fin N, (∑ i : Fin d, |X n i| * intervalWidth l₀ u₀ i) ^ 2
  have hbase_nonneg : 0 ≤ ((contractionFactor m) ^ 2)⁻¹ :=
    inv_nonneg.mpr (sq_nonneg _)
  have hbase_lt : ((contractionFactor m) ^ 2)⁻¹ < 1 := by
    have hq1 : 1 < contractionFactor m := one_lt_contractionFactor hm
    have hsq1 : (1 : ℝ) < contractionFactor m ^ 2 := by nlinarith
    exact inv_lt_one_of_one_lt₀ hsq1
  have hupper : Tendsto (fun k : ℕ ↦ C / contractionFactor m ^ (2 * k)) atTop (𝓝 0) := by
    have hfun : (fun k : ℕ ↦ C / contractionFactor m ^ (2 * k)) =
        fun k ↦ C * ((contractionFactor m) ^ 2)⁻¹ ^ k := by
      ext k
      rw [pow_mul, div_eq_mul_inv, inv_pow]
    rw [hfun]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hbase_nonneg hbase_lt).const_mul C
  have hsse : Tendsto (fun k ↦ sse X y (T.weight k)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · exact Filter.Eventually.of_forall fun k ↦ sse_nonneg X y (T.weight k)
    · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      exact T.sse_le_of_coordNearest hm hy hinit hnear hk
  have hmse : Tendsto (fun k ↦ mse X y (T.weight k)) atTop (𝓝 0) := by
    have hfun : (fun k ↦ mse X y (T.weight k)) = fun k ↦ (N : ℝ)⁻¹ * sse X y (T.weight k) :=
      funext fun k ↦ mse_eq_inv_mul_sse X y (T.weight k)
    rw [hfun]
    simpa using hsse.const_mul (N : ℝ)⁻¹
  exact ⟨hsse, hmse⟩

/-- **Positive Convergence Theorem (Orthogonal Feature Columns / Positive Diagonal Gram Matrix)**:
When `y = X *ᵥ wStar`, `Xᵀ * X` is diagonal with strictly positive diagonal entries, and
`l₀ i ≤ wStar i ≤ u₀ i` for all `i`, EVERY exact i-QLS trace for ANY `m ≥ 1` satisfies the sharp
exponential decay bound `sse X y (T.weight k) ≤ (∑ i, (Xᵀ * X) i i * Δ_i^{(0)2}) / q^(2k)` and
converges to `0` in both SSE and MSE. -/
theorem IQLSTrace.tendsto_mse_zero_of_diag_gram {N d m : ℕ} (hm : 1 ≤ m)
    {X : Matrix (Fin N) (Fin d) ℝ} {y : Fin N → ℝ} {l₀ u₀ wStar : Fin d → ℝ}
    (T : IQLSTrace X y m l₀ u₀) (hy : X *ᵥ wStar = y)
    (hdiag : ∀ i j : Fin d, i ≠ j → (Xᵀ * X) i j = 0)
    (hpos : ∀ i : Fin d, 0 < (Xᵀ * X) i i)
    (hinit : ∀ i : Fin d, l₀ i ≤ wStar i ∧ wStar i ≤ u₀ i) :
    (∀ k : ℕ, 1 ≤ k →
      sse X y (T.weight k) ≤
        (∑ i : Fin d, (Xᵀ * X) i i * intervalWidth l₀ u₀ i ^ 2) /
          contractionFactor m ^ (2 * k)) ∧
    Tendsto (fun k ↦ sse X y (T.weight k)) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ mse X y (T.weight k)) atTop (𝓝 0) := by
  have hnear : ∀ k : ℕ, IsCoordNearest m (T.lower k) (T.upper k) wStar (T.weight (k + 1)) := by
    intro k
    rw [T.weight_succ k]
    exact isCoordNearest_of_diag_gram X hy hdiag hpos (T.bits_isMin k)
  refine ⟨fun k hk ↦ ?_, T.tendsto_mse_zero_of_coordNearest hm hy hinit hnear⟩
  rw [sse_eq_sum_diag_sq_of_diag_gram X hy hdiag, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have habs := T.abs_weight_sub_le_of_coordNearest hm hinit hnear i hk
  have hsq : (T.weight k i - wStar i) ^ 2 ≤
      intervalWidth l₀ u₀ i ^ 2 / contractionFactor m ^ (2 * k) := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs, div_pow, ← pow_mul, mul_comm k 2] at h1
    exact h1
  have hmul := mul_le_mul_of_nonneg_left hsq (le_of_lt (hpos i))
  simpa [mul_div_assoc] using hmul

/-- **Positive Convergence Theorem (One-Feature Case `d = 1`)**:
Every well-posed 1-feature linear least squares problem (`d = 1`) satisfies exponential
convergence of both SSE and MSE to `0` along every exact i-QLS trace for every bit precision
`m ≥ 1` (including `m = 1`). -/
theorem IQLSTrace.tendsto_mse_zero_one_dim {N m : ℕ} (hm : 1 ≤ m)
    {X : Matrix (Fin N) (Fin 1) ℝ} {y : Fin N → ℝ} {l₀ u₀ wStar : Fin 1 → ℝ}
    (T : IQLSTrace X y m l₀ u₀) (hwp : IsWellPosed X y wStar)
    (hinit : l₀ 0 ≤ wStar 0 ∧ wStar 0 ≤ u₀ 0) :
    (∀ k : ℕ, 1 ≤ k →
      sse X y (T.weight k) ≤
        ((Xᵀ * X) 0 0 * intervalWidth l₀ u₀ 0 ^ 2) / contractionFactor m ^ (2 * k)) ∧
    Tendsto (fun k ↦ sse X y (T.weight k)) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ mse X y (T.weight k)) atTop (𝓝 0) := by
  have ⟨hy, hG⟩ := (isWellPosed_iff_isUnit_gram X y wStar).mp hwp
  have hdiag : ∀ i j : Fin 1, i ≠ j → (Xᵀ * X) i j = 0 := by
    intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  have hpos : ∀ i : Fin 1, 0 < (Xᵀ * X) i i := by
    intro i
    rw [Fin.eq_zero i]
    have hdet : (Xᵀ * X).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (Xᵀ * X)).mp hG)
    have hdet_eq : (Xᵀ * X).det = (Xᵀ * X) 0 0 := Matrix.det_fin_one (Xᵀ * X)
    have hne : (Xᵀ * X) 0 0 ≠ 0 := hdet_eq ▸ hdet
    have hnonneg : 0 ≤ (Xᵀ * X) 0 0 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_nonneg fun n _ ↦ mul_self_nonneg (X n 0)
    exact lt_of_le_of_ne hnonneg hne.symm
  have hinit' : ∀ i : Fin 1, l₀ i ≤ wStar i ∧ wStar i ≤ u₀ i := fun i ↦ by
    rw [Fin.eq_zero i]
    exact hinit
  have hres := T.tendsto_mse_zero_of_diag_gram hm hy hdiag hpos hinit'
  refine ⟨fun k hk ↦ ?_, hres.2⟩
  simpa [Fin.sum_univ_one] using hres.1 k hk

/-! ### Part 3: Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Non-degenerate joint-hypothesis witness showing that the standing assumptions of Lemma 1
(`IsWellPosed`, strictly interior initial bounds, `1 ≤ m`, `Nonempty (IQLSTrace ...)`) are
simultaneously satisfied on a non-trivial 2-feature system. -/
theorem wellPosed_nonvacuity_witness :
    ∃ (X : Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 2 → ℝ) (wStar l₀ u₀ : Fin 2 → ℝ),
      IsWellPosed X y wStar ∧
      (∀ i : Fin 2, l₀ i < wStar i ∧ wStar i < u₀ i) ∧
      Nonempty (IQLSTrace X y 2 l₀ u₀) :=
  ⟨counterexampleX, counterexampleY, counterexampleWStar, counterexampleLower,
    counterexampleUpper 2, counterexample_wellPosed, counterexample_mem_Ioo (by norm_num),
    exists_iqlsTrace _ _ _ _ _⟩

/-- Non-degenerate joint-hypothesis witness for `IQLSTrace.tendsto_mse_zero_of_diag_gram` on a
non-diagonal orthogonal-column matrix `X = [[1, 1], [1, -1]]` (`Xᵀ * X = diag(2, 2)`),
nontrivial `w* = (3/4, -1/2)`, strictly interior bounds `[-2, 2]^2`, and `m = 2`. -/
theorem diag_gram_convergence_nonvacuity_witness :
    ∃ (X : Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 2 → ℝ) (wStar l₀ u₀ : Fin 2 → ℝ),
      X *ᵥ wStar = y ∧
      (∀ i j : Fin 2, i ≠ j → (Xᵀ * X) i j = 0) ∧
      (∀ i : Fin 2, 0 < (Xᵀ * X) i i) ∧
      (∀ i : Fin 2, l₀ i < wStar i ∧ wStar i < u₀ i) ∧
      Nonempty (IQLSTrace X y 2 l₀ u₀) := by
  let X : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 0 => 1
      | 0, 1 => 1
      | 1, 0 => 1
      | _, _ => -1
  let wStar : Fin 2 → ℝ := fun i ↦ if i.1 = 0 then (3 : ℝ) / 4 else -(1 : ℝ) / 2
  let y : Fin 2 → ℝ := X *ᵥ wStar
  let l₀ : Fin 2 → ℝ := fun _ ↦ -2
  let u₀ : Fin 2 → ℝ := fun _ ↦ 2
  refine ⟨X, y, wStar, l₀, u₀, rfl, ?_, ?_, ?_, exists_iqlsTrace _ _ _ _ _⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
      norm_num [X]
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
      norm_num [X]
    · exact absurd rfl hij
  · intro i
    fin_cases i
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
      norm_num [X]
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
      norm_num [X]
  · intro i
    fin_cases i <;> simp [l₀, u₀, wStar] <;> constructor <;> norm_num

end Papers.arxiv_2505_02788
