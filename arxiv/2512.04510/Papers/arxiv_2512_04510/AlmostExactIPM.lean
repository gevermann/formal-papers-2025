module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadhossein Mohammadisiahroudi, Zeguan
   Wu, Pouya Sampourmahani, Jun-Kai You, Tamás Terlaky, "Optimal Scaling Quantum Interior Point
   Method for Linear Optimization", arXiv:2512.04510, https://arxiv.org/abs/2512.04510, DOI:
   https://doi.org/10.1109/QCE65121.2025.00044.. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2512_04510.NewtonSystem
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Almost-Exact QIPM Iteration Complexity (`arXiv:2512.04510`, Section 2.1 & Theorem 2)

Formalizes Algorithm 1 (`alg:AE-QIPM`, `main.tex:540-554`), Theorem 2 (`theo: IPM`,
`main.tex:556-558`), and the full perturbation and convergence analysis of Section 2.1
(`main.tex:561-655`):

1. **Perturbed-problem feasibility tracking (`main.tex:569-596`)**: cumulative residual
   `r^K = ∑_{i < K} ξ_i` and artificial slacks `s̃_j = s_j + ∑_{j ≤ l < K} ξ_l` satisfy exact
   dual feasibility for `(A, b, c + r^K)` with dual-feasible steps `s̃_{j+1} - s̃_j = -Aᵀ Δy_j`.
2. **Inexact dual log-barrier quadratic convergence (Wu et al. 2024, Theorem 3.3, proved from
   scratch)**: `inexactDualStep_proximity_le`, `dualProximity_after_barrier_update`, and
   `shortStep_inexact_invariant` with explicit short-step parameter `θ = 1 / (10 √n)`.
3. **Newton-step perturbation identity & counterexample (`main.tex:605-638`)**:
   - `exactNewtonStep_diff_identity` and `exactNewtonStep_diff_norm_le` establish the exact
     decomposition and sharp repaired bound with the missing `√n` and `‖D‖₂ ‖D⁻¹‖₂` factors.
   - `condition_iter1_counterexample` gives a concrete `n = 16` counterexample showing that the
     three spectral-norm conditions printed in Eq. `eq: condition iter1` (`main.tex:632-636`) do
     not imply `‖S̃₀⁻¹ (Δs₀ - Δs̃₀)‖₂ ≤ 0.1 δ` (`main.tex:623`).
4. **Theorem 2 (`theo: IPM`, `main.tex:556-558`)**: `theorem_IPM_iteration_bound` and
   `theorem_IPM_O_sqrt_n_L` prove `O(√n L)` iteration complexity and primal-dual optimality gap.
-/

public section

namespace Papers.arxiv_2512_04510

open Matrix Finset StandardLP

/-! ### Part 1: Perturbed-Problem Feasibility Tracking (`main.tex:569-596`) -/

/-- Cumulative dual infeasibility perturbation `r^K = ∑_{i < K} ξ_i` (`main.tex:595`). -/
def cumulativeError {n : ℕ} (ξ : ℕ → Fin n → ℝ) (K : ℕ) : Fin n → ℝ :=
  ∑ i ∈ Finset.range K, ξ i

/-- Artificial slack sequence `s̃_j = s_j + ∑_{j ≤ l < K} ξ_l` (`main.tex:591`). -/
def perturbedSlack {n : ℕ} (s ξ : ℕ → Fin n → ℝ) (K j : ℕ) : Fin n → ℝ :=
  s j + ∑ l ∈ Finset.Ico j K, ξ l

/-- Dual infeasibility accumulation (`main.tex:584`):
if `Aᵀ y_0 + s_0 = c` and `y_{j+1} = y_j + Δy_j`, `s_{j+1} = s_j + Δs_j` with
`ξ_j = Δs_j + Aᵀ Δy_j`, then `Aᵀ y_j + s_j = c + ∑_{i < j} ξ_i`. -/
theorem dualIterate_residual_eq {m n : ℕ} (lp : StandardLP m n)
    {y : ℕ → Fin m → ℝ} {s : ℕ → Fin n → ℝ}
    (hinit : lp.Aᵀ *ᵥ y 0 + s 0 = lp.c)
    (j : ℕ) :
    let ξ : ℕ → Fin n → ℝ := fun i ↦ (s (i + 1) - s i) + lp.Aᵀ *ᵥ (y (i + 1) - y i)
    lp.Aᵀ *ᵥ y j + s j = lp.c + cumulativeError ξ j := by
  intro ξ
  induction j with
  | zero =>
    simp [cumulativeError, hinit]
  | succ j ih =>
    have hstep : lp.Aᵀ *ᵥ y (j + 1) + s (j + 1) = (lp.Aᵀ *ᵥ y j + s j) + ξ j := by
      simp only [ξ, Matrix.mulVec_sub]
      funext k; simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [hstep, ih, cumulativeError, cumulativeError, Finset.sum_range_succ, add_assoc]

/-- Exact dual equality feasibility of the artificial sequence `(y_j, s̃_j)` for the perturbed
problem `(A, b, c + r^K)` (`main.tex:591`). -/
theorem perturbedDual_feasible {m n : ℕ} (lp : StandardLP m n)
    {y : ℕ → Fin m → ℝ} {s : ℕ → Fin n → ℝ}
    (hinit : lp.Aᵀ *ᵥ y 0 + s 0 = lp.c) {K j : ℕ} (hj : j ≤ K) :
    let ξ : ℕ → Fin n → ℝ := fun i ↦ (s (i + 1) - s i) + lp.Aᵀ *ᵥ (y (i + 1) - y i)
    (lp.perturbCost (cumulativeError ξ K)).Aᵀ *ᵥ y j + perturbedSlack s ξ K j =
      (lp.perturbCost (cumulativeError ξ K)).c := by
  intro ξ
  have hres := dualIterate_residual_eq lp hinit j
  have hsplit : ∑ i ∈ Finset.range j, ξ i + ∑ l ∈ Finset.Ico j K, ξ l =
      ∑ i ∈ Finset.range K, ξ i := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun a ha hb ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at ha hb; omega)]
    congr 1
    ext a
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  simp only [StandardLP.perturbCost_A, StandardLP.perturbCost_c, perturbedSlack]
  calc lp.Aᵀ *ᵥ y j + (s j + ∑ l ∈ Finset.Ico j K, ξ l)
      = (lp.Aᵀ *ᵥ y j + s j) + ∑ l ∈ Finset.Ico j K, ξ l := by rw [add_assoc]
    _ = lp.c + (∑ i ∈ Finset.range j, ξ i + ∑ l ∈ Finset.Ico j K, ξ l) := by
        rw [hres, cumulativeError, add_assoc]
    _ = lp.c + cumulativeError ξ K := by rw [hsplit, cumulativeError]

/-- At termination `j = K`, the artificial slack coincides with the actual slack: `s̃_K = s_K`. -/
theorem perturbedSlack_terminal {n : ℕ} (s ξ : ℕ → Fin n → ℝ) (K : ℕ) :
    perturbedSlack s ξ K K = s K := by
  simp [perturbedSlack]

/-- Each step of the artificial slack sequence is exactly dual-feasible:
`s̃_{j+1} - s̃_j = -Aᵀ (y_{j+1} - y_j)`. -/
theorem perturbedSlack_step_eq {m n : ℕ} (lp : StandardLP m n)
    (y : ℕ → Fin m → ℝ) (s : ℕ → Fin n → ℝ) {K j : ℕ} (hj : j < K) :
    let ξ : ℕ → Fin n → ℝ := fun i ↦ (s (i + 1) - s i) + lp.Aᵀ *ᵥ (y (i + 1) - y i)
    perturbedSlack s ξ K (j + 1) - perturbedSlack s ξ K j = -(lp.Aᵀ *ᵥ (y (j + 1) - y j)) := by
  intro ξ
  have hIco : ∑ l ∈ Finset.Ico j K, ξ l = ξ j + ∑ l ∈ Finset.Ico (j + 1) K, ξ l := by
    rw [Finset.sum_eq_sum_Ico_succ_bot hj]
  simp only [perturbedSlack, hIco]
  funext k
  simp only [ξ, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
  ring

/-! ### Part 2: Inexact Dual Log-Barrier Convergence (Wu et al. 2024, Theorem 3.3) -/

/-- Hadamard product norm inequality: `‖u ∘ v‖₂ ≤ ‖u‖₂ * ‖v‖₂`. -/
private theorem euclidNorm_mul_le {n : ℕ} (u v : Fin n → ℝ) :
    euclidNorm (fun j ↦ u j * v j) ≤ euclidNorm u * euclidNorm v := by
  have hsq : euclidNorm (fun j ↦ u j * v j) ^ 2 ≤ (euclidNorm u * euclidNorm v) ^ 2 := by
    rw [mul_pow, euclidNorm_sq, euclidNorm_sq, euclidNorm_sq, Finset.sum_mul_sum]
    have hdiag : ∑ j : Fin n, (u j * v j) ^ 2 = ∑ j : Fin n, (u j) ^ 2 * (v j) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdiag]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact Finset.single_le_sum (f := fun k ↦ (u j) ^ 2 * (v k) ^ 2)
      (fun k _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ j)
  nlinarith [euclidNorm_nonneg (fun j ↦ u j * v j),
    mul_nonneg (euclidNorm_nonneg u) (euclidNorm_nonneg v)]

/-- Entrywise bound on Hadamard product with `1 - d`:
`‖fun j ↦ e j * (1 - d j)‖₂ ≤ ‖e‖₂ * (1 + ‖d‖₂)`. -/
private theorem euclidNorm_mul_one_sub_le {n : ℕ} (e d : Fin n → ℝ) :
    euclidNorm (fun j ↦ e j * (1 - d j)) ≤ euclidNorm e * (1 + euclidNorm d) := by
  have hsq : euclidNorm (fun j ↦ e j * (1 - d j)) ^ 2 ≤
      (euclidNorm e * (1 + euclidNorm d)) ^ 2 := by
    rw [mul_pow, euclidNorm_sq, euclidNorm_sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h1d : |1 - d j| ≤ 1 + euclidNorm d := by
      have habs := abs_apply_le_euclidNorm d j
      calc |1 - d j| ≤ |1| + |d j| := abs_sub 1 (d j)
        _ = 1 + |d j| := by rw [abs_one]
        _ ≤ 1 + euclidNorm d := by linarith
    have h1d_sq : (1 - d j) ^ 2 ≤ (1 + euclidNorm d) ^ 2 := by
      rw [← sq_abs (1 - d j)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1d 2
    calc (e j * (1 - d j)) ^ 2 = (e j) ^ 2 * (1 - d j) ^ 2 := by ring
      _ ≤ (e j) ^ 2 * (1 + euclidNorm d) ^ 2 := mul_le_mul_of_nonneg_left h1d_sq (sq_nonneg _)
  have hprod_nn : 0 ≤ euclidNorm e * (1 + euclidNorm d) :=
    mul_nonneg (euclidNorm_nonneg e) (by linarith [euclidNorm_nonneg d])
  nlinarith [euclidNorm_nonneg (fun j ↦ e j * (1 - d j)), hprod_nn]

/-- Strict positivity preservation under an inexact dual Newton step. -/
theorem inexactDualStep_pos {m n : ℕ} (lp : StandardLP m n) {s Δs : Fin n → ℝ} {μ : ℝ}
    (hs : ∀ j, 0 < s j)
    (hsum : lp.dualProximity s μ +
      euclidNorm (fun j ↦ (s j)⁻¹ * (Δs j - lp.exactDualNewtonS s μ j)) < 1) :
    ∀ j, 0 < s j + Δs j := by
  intro j
  set d := lp.scaledDualNewtonS s μ
  set e : Fin n → ℝ := fun k ↦ (s k)⁻¹ * (Δs k - lp.exactDualNewtonS s μ k)
  have hdj : |d j| ≤ lp.dualProximity s μ := by
    rw [StandardLP.dualProximity_eq]; exact abs_apply_le_euclidNorm d j
  have hej : |e j| ≤ euclidNorm e := abs_apply_le_euclidNorm e j
  have hstep_eq : s j + Δs j = s j * (1 + d j + e j) := by
    have hsj : s j ≠ 0 := (hs j).ne'
    simp only [d, e, StandardLP.scaledDualNewtonS_apply]
    field_simp [hsj]
    ring
  rw [hstep_eq]
  have h1 : -|d j| ≤ d j := neg_abs_le (d j)
  have h2 : -|e j| ≤ e j := neg_abs_le (e j)
  exact mul_pos (hs j) (by linarith)

/-- **Inexact dual log-barrier quadratic convergence**:
for any strictly positive `s`, `μ > 0`, and inexact dual step `Δs` with `s + Δs > 0`, letting
`e = S⁻¹ (Δs - Δs_exact)`:
`δ(s + Δs, μ) ≤ δ(s, μ)² + ‖e‖₂ (1 + δ(s, μ))`. -/
theorem inexactDualStep_proximity_le {m n : ℕ} (lp : StandardLP m n)
    {s Δs : Fin n → ℝ} {μ : ℝ}
    (hs : ∀ j, 0 < s j) (hμ : 0 < μ) (hrank : lp.HasFullRowRank)
    (hs_next : ∀ j, 0 < s j + Δs j) :
    lp.dualProximity (s + Δs) μ ≤
      lp.dualProximity s μ ^ 2 +
        euclidNorm (fun j ↦ (s j)⁻¹ * (Δs j - lp.exactDualNewtonS s μ j)) *
          (1 + lp.dualProximity s μ) := by
  set d := lp.scaledDualNewtonS s μ
  set e : Fin n → ℝ := fun j ↦ (s j)⁻¹ * (Δs j - lp.exactDualNewtonS s μ j)
  set x := lp.primalOfDualStep s μ
  have hAx : lp.A *ᵥ x = lp.b := lp.primalOfDualStep_mulVec hs hμ hrank
  have hprox : lp.dualProximity (s + Δs) μ ≤
      euclidNorm (fun j ↦ (1 / μ) * (s + Δs) j * x j - 1) :=
    lp.dualProximity_le_primal_residual hs_next hμ hrank hAx
  have hres : (fun j ↦ (1 / μ) * (s + Δs) j * x j - 1) =
      (fun j ↦ -(d j * d j)) + (fun j ↦ e j * (1 - d j)) := by
    funext j
    have hsj : s j ≠ 0 := (hs j).ne'
    have hμne : μ ≠ 0 := hμ.ne'
    simp only [Pi.add_apply, x, StandardLP.primalOfDualStep_apply, d, e,
      StandardLP.scaledDualNewtonS_apply]
    field_simp [hsj, hμne]
    ring
  rw [hres] at hprox
  have htri := euclidNorm_add_le (fun j ↦ -(d j * d j)) (fun j ↦ e j * (1 - d j))
  have hquad : euclidNorm (fun j ↦ -(d j * d j)) ≤ lp.dualProximity s μ ^ 2 := by
    have hneg : (fun j ↦ -(d j * d j)) = -(fun j ↦ d j * d j) := by funext j; rfl
    rw [hneg, euclidNorm_neg, StandardLP.dualProximity_eq, sq]
    exact euclidNorm_mul_le d d
  have hlin : euclidNorm (fun j ↦ e j * (1 - d j)) ≤
      euclidNorm e * (1 + lp.dualProximity s μ) := by
    rw [StandardLP.dualProximity_eq]
    exact euclidNorm_mul_one_sub_le e d
  linarith

/-- Proximity growth under barrier parameter reduction `μ ↦ (1 - θ) μ`:
`δ(s, (1 - θ) μ) ≤ (δ(s, μ) + θ √n) / (1 - θ)`. -/
theorem dualProximity_after_barrier_update {m n : ℕ} (lp : StandardLP m n)
    {s : Fin n → ℝ} {μ θ : ℝ}
    (hs : ∀ j, 0 < s j) (hμ : 0 < μ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hrank : lp.HasFullRowRank) :
    lp.dualProximity s ((1 - θ) * μ) ≤ (lp.dualProximity s μ + θ * √(n : ℝ)) / (1 - θ) := by
  have h1θ : 0 < 1 - θ := by linarith
  have hμ' : 0 < (1 - θ) * μ := mul_pos h1θ hμ
  set x := lp.primalOfDualStep s μ
  have hAx : lp.A *ᵥ x = lp.b := lp.primalOfDualStep_mulVec hs hμ hrank
  have hprox := lp.dualProximity_le_primal_residual hs hμ' hrank hAx
  have hres : (fun j ↦ (1 / ((1 - θ) * μ)) * s j * x j - 1) =
      (1 / (1 - θ)) • (-lp.scaledDualNewtonS s μ + θ • fun _ : Fin n ↦ (1 : ℝ)) := by
    funext j
    simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, x]
    have hne1 : 1 - θ ≠ 0 := h1θ.ne'
    have hneμ : μ ≠ 0 := hμ.ne'
    have hsj : s j ≠ 0 := (hs j).ne'
    rw [StandardLP.primalOfDualStep_apply]
    field_simp [hne1, hneμ, hsj]
    ring
  rw [hres, euclidNorm_smul, abs_of_pos (div_pos one_pos h1θ)] at hprox
  have htri : euclidNorm (-lp.scaledDualNewtonS s μ + θ • fun _ : Fin n ↦ (1 : ℝ)) ≤
      lp.dualProximity s μ + θ * √(n : ℝ) := by
    have h1 := euclidNorm_add_le (-lp.scaledDualNewtonS s μ) (θ • fun _ : Fin n ↦ (1 : ℝ))
    rw [euclidNorm_neg, ← StandardLP.dualProximity_eq, euclidNorm_smul, abs_of_nonneg hθ0] at h1
    have hones : euclidNorm (fun _ : Fin n ↦ (1 : ℝ)) = √(n : ℝ) := by
      rw [euclidNorm_eq_sqrt]; simp
    rw [hones] at h1
    exact h1
  calc lp.dualProximity s ((1 - θ) * μ)
      ≤ 1 / (1 - θ) * euclidNorm (-lp.scaledDualNewtonS s μ + θ • fun _ : Fin n ↦ (1 : ℝ)) :=
        hprox
    _ ≤ 1 / (1 - θ) * (lp.dualProximity s μ + θ * √(n : ℝ)) :=
        mul_le_mul_of_nonneg_left htri (div_nonneg zero_le_one h1θ.le)
    _ = (lp.dualProximity s μ + θ * √(n : ℝ)) / (1 - θ) := by ring

/-- **Short-step invariant for inexact dual log-barrier IPM (Wu et al. 2024, Theorem 3.3)**:
with `θ = 1 / (10 √n)` (`n ≥ 1`), whenever `δ(s, μ) < 1/2` and the scaled inexact step error
satisfies `‖S⁻¹ (Δs - Δs_exact)‖₂ ≤ 1/20`, the updated slack `s + Δs` remains strictly positive
and `δ(s + Δs, (1 - θ) μ) < 1/2`. -/
theorem shortStep_inexact_invariant {m n : ℕ} (lp : StandardLP m n) (hn : 0 < n)
    {s Δs : Fin n → ℝ} {μ : ℝ}
    (hs : ∀ j, 0 < s j) (hμ : 0 < μ) (hrank : lp.HasFullRowRank)
    (hδ : lp.dualProximity s μ < 1 / 2)
    (herr : euclidNorm (fun j ↦ (s j)⁻¹ * (Δs j - lp.exactDualNewtonS s μ j)) ≤ 1 / 20) :
    let θ : ℝ := 1 / (10 * √(n : ℝ))
    0 < θ ∧ θ < 1 ∧ (∀ j, 0 < s j + Δs j) ∧ lp.dualProximity (s + Δs) ((1 - θ) * μ) < 1 / 2 := by
  intro θ
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt_ge : (1 : ℝ) ≤ √(n : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hnR
  have hsqrt_pos : (0 : ℝ) < √(n : ℝ) := by linarith
  have hθ_pos : 0 < θ := by positivity
  have hθ_le : θ ≤ 1 / 10 := by
    dsimp only [θ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hθ_lt : θ < 1 := lt_of_le_of_lt hθ_le (by norm_num)
  have hs_next : ∀ j, 0 < s j + Δs j :=
    inexactDualStep_pos lp hs (by linarith only [hδ, herr])
  have hprox1 := inexactDualStep_proximity_le lp hs hμ hrank hs_next
  have hδnn : 0 ≤ lp.dualProximity s μ := lp.dualProximity_nonneg s μ
  have hprox1_lt : lp.dualProximity (s + Δs) μ < 13 / 40 := by
    have hsq : lp.dualProximity s μ ^ 2 < 1 / 4 := by nlinarith only [hδ, hδnn]
    have hlin : euclidNorm (fun j ↦ (s j)⁻¹ * (Δs j - lp.exactDualNewtonS s μ j)) *
        (1 + lp.dualProximity s μ) ≤ (1 / 20) * (3 / 2) := by
      have h1 : 1 + lp.dualProximity s μ ≤ 3 / 2 := by linarith only [hδ]
      nlinarith only [herr, h1, hδnn,
        euclidNorm_nonneg (fun j ↦ (s j)⁻¹ * (Δs j - lp.exactDualNewtonS s μ j))]
    linarith only [hprox1, hsq, hlin]
  have hprox2 := dualProximity_after_barrier_update lp hs_next hμ hθ_pos.le hθ_lt hrank
  have hθsqrt : θ * √(n : ℝ) = 1 / 10 := by
    dsimp only [θ]; field_simp [hsqrt_pos.ne']
  rw [hθsqrt] at hprox2
  have h1θ : (9 / 10 : ℝ) ≤ 1 - θ := by linarith only [hθ_le]
  have hprox2_lt : lp.dualProximity (s + Δs) ((1 - θ) * μ) < 1 / 2 := by
    have hnum : lp.dualProximity (s + Δs) μ + 1 / 10 < 17 / 40 := by linarith only [hprox1_lt]
    have hdiv : (lp.dualProximity (s + Δs) μ + 1 / 10) / (1 - θ) < 1 / 2 := by
      rw [div_lt_iff₀ (by linarith only [h1θ] : 0 < 1 - θ)]
      linarith only [hnum, h1θ]
    exact hprox2.trans_lt hdiv
  exact ⟨hθ_pos, hθ_lt, hs_next, hprox2_lt⟩

/-! ### Part 3: Perturbation Identity and Counterexample to `main.tex:632-636` -/

/-- Orthogonal projection `Q(S) = S⁻¹ Aᵀ (A S⁻² Aᵀ)⁻¹ A S⁻¹` onto `range(S⁻¹ Aᵀ)`. -/
noncomputable def scaledProj {m n : ℕ} (lp : StandardLP m n) (s v : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ (s j)⁻¹ *
    (lp.Aᵀ *ᵥ ((lp.normalMatrix s)⁻¹ *ᵥ (lp.A *ᵥ fun k ↦ (s k)⁻¹ * v k))) j

/-- `Q(S)` is non-expansive in the Euclidean norm: `‖Q(S) v‖₂ ≤ ‖v‖₂`. -/
theorem scaledProj_nonexpansive {m n : ℕ} (lp : StandardLP m n) {s : Fin n → ℝ}
    (hs : ∀ j, 0 < s j) (hrank : lp.HasFullRowRank) (v : Fin n → ℝ) :
    euclidNorm (scaledProj lp s v) ≤ euclidNorm v := by
  set q := scaledProj lp s v
  set z := (lp.normalMatrix s)⁻¹ *ᵥ (lp.A *ᵥ fun k ↦ (s k)⁻¹ * v k)
  have hq : q = fun j ↦ (s j)⁻¹ * (lp.Aᵀ *ᵥ z) j := rfl
  have hdot_vq : v ⬝ᵥ q = q ⬝ᵥ q := by
    have h1 : v ⬝ᵥ q = (lp.A *ᵥ fun k ↦ (s k)⁻¹ * v k) ⬝ᵥ z := by
      calc v ⬝ᵥ q = (fun k ↦ (s k)⁻¹ * v k) ⬝ᵥ (lp.Aᵀ *ᵥ z) := by
            simp only [dotProduct, hq]; refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (lp.A *ᵥ fun k ↦ (s k)⁻¹ * v k) ⬝ᵥ z := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    have h2 : q ⬝ᵥ q = (lp.normalMatrix s *ᵥ z) ⬝ᵥ z := by
      have hquad := lp.normalMatrix_quadForm_eq s z
      rw [dotProduct_comm (lp.normalMatrix s *ᵥ z) z, hquad]
      simp only [dotProduct, hq, sq]
    have hnormz : lp.normalMatrix s *ᵥ z = lp.A *ᵥ fun k ↦ (s k)⁻¹ * v k := by
      dsimp only [z]
      rw [Matrix.mulVec_mulVec, lp.normalMatrix_mul_inv hs hrank, Matrix.one_mulVec]
    rw [h1, h2, hnormz]
  have hpyth : euclidNorm v ^ 2 = euclidNorm q ^ 2 + euclidNorm (v - q) ^ 2 := by
    rw [euclidNorm_sq, euclidNorm_sq, euclidNorm_sq]
    have hsum : ∑ j : Fin n, (v j - q j) ^ 2 =
        ∑ j : Fin n, (v j) ^ 2 - 2 * (v ⬝ᵥ q) + ∑ j : Fin n, (q j) ^ 2 := by
      rw [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hqq : ∑ j : Fin n, (q j) ^ 2 = q ⬝ᵥ q := by
      simp only [dotProduct, sq]
    simp only [Pi.sub_apply]
    linarith
  have hsq : euclidNorm q ^ 2 ≤ euclidNorm v ^ 2 := by linarith [sq_nonneg (euclidNorm (v - q))]
  nlinarith [euclidNorm_nonneg q, euclidNorm_nonneg v]

/-- Exact algebraic decomposition of the scaled Newton-step perturbation (`main.tex:605-638`):
for `D_j = s_j / s̃_j` and `u = -S̃⁻¹ Δs̃`,
`S̃⁻¹ (Δs - Δs̃) = D Q(S) (D⁻¹ (I - D²) u) + D Q(S) ((I - D) e)`. -/
theorem exactNewtonStep_diff_identity {m n : ℕ} (lp : StandardLP m n)
    {s sTilde : Fin n → ℝ} {μ : ℝ}
    (hs : ∀ j, 0 < s j) (hsT : ∀ j, 0 < sTilde j) (hμ : 0 < μ) (hrank : lp.HasFullRowRank) :
    let D : Fin n → ℝ := fun j ↦ s j / sTilde j
    let u : Fin n → ℝ := -lp.scaledDualNewtonS sTilde μ
    (fun j ↦ (sTilde j)⁻¹ * (lp.exactDualNewtonS s μ j - lp.exactDualNewtonS sTilde μ j)) =
      fun j ↦ D j * scaledProj lp s (fun k ↦ (D k)⁻¹ * (1 - (D k) ^ 2) * u k) j +
        D j * scaledProj lp s (fun k ↦ 1 - D k) j := by
  intro D u
  set xT := lp.primalOfDualStep sTilde μ
  have hAxT : lp.A *ᵥ xT = lp.b := lp.primalOfDualStep_mulVec hsT hμ hrank
  -- Express `dualNewtonGrad s μ` in terms of `D` and `u`.
  have hgrad : lp.dualNewtonGrad s μ =
      lp.A *ᵥ fun k ↦ (s k)⁻¹ * (D k * u k + (D k - 1)) := by
    rw [StandardLP.dualNewtonGrad_eq, ← hAxT, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub,
      ← Matrix.mulVec_smul]
    congr 1
    funext k
    have hsk : s k ≠ 0 := (hs k).ne'
    have hsTk : sTilde k ≠ 0 := (hsT k).ne'
    have hμne : μ ≠ 0 := hμ.ne'
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, xT, StandardLP.primalOfDualStep_apply,
      D, u, Pi.neg_apply]
    field_simp [hsk, hsTk, hμne]
    ring
  -- Express `S⁻¹ Δs` as `-Q(S) (D u + (D - 1))`.
  have hSinv_ds : lp.scaledDualNewtonS s μ =
      -scaledProj lp s (fun k ↦ D k * u k + (D k - 1)) := by
    funext j
    simp only [StandardLP.scaledDualNewtonS_apply, StandardLP.exactDualNewtonS_eq,
      StandardLP.exactDualNewtonY_eq, hgrad, scaledProj, Pi.neg_apply, mul_neg]
  -- Show `Q(S) (D⁻¹ u) = D⁻¹ u` since `D⁻¹ u = S⁻¹ Aᵀ Δỹ ∈ range(S⁻¹ Aᵀ)`.
  have hQ_invDu : scaledProj lp s (fun k ↦ (D k)⁻¹ * u k) = fun k ↦ (D k)⁻¹ * u k := by
    have hDu_eq : (fun k ↦ (D k)⁻¹ * u k) =
        fun k ↦ (s k)⁻¹ * (lp.Aᵀ *ᵥ lp.exactDualNewtonY sTilde μ) k := by
      funext k
      have hsk : s k ≠ 0 := (hs k).ne'
      have hsTk : sTilde k ≠ 0 := (hsT k).ne'
      simp only [D, u, Pi.neg_apply, StandardLP.scaledDualNewtonS_apply,
        StandardLP.exactDualNewtonS_eq]
      field_simp [hsk, hsTk]
    have hfn : (fun k ↦ (s k)⁻¹ * ((D k)⁻¹ * u k)) =
        fun k ↦ (s k)⁻¹ * ((s k)⁻¹ * (lp.Aᵀ *ᵥ lp.exactDualNewtonY sTilde μ) k) := by
      funext k; rw [congrFun hDu_eq k]
    have hinner :
        (lp.A *ᵥ fun k ↦ (s k)⁻¹ * ((s k)⁻¹ * (lp.Aᵀ *ᵥ lp.exactDualNewtonY sTilde μ) k)) =
          lp.normalMatrix s *ᵥ lp.exactDualNewtonY sTilde μ := by
      rw [StandardLP.normalMatrix_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]
      congr 1
      funext k
      simp only [Matrix.mulVec_diagonal]
      ring
    funext j
    simp only [scaledProj]
    rw [hfn, hinner, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      lp.normalMatrix_inv_mul hs hrank, Matrix.mul_one, ← congrFun hDu_eq j]
  -- Linearity of `scaledProj`.
  have hQ_add (v₁ v₂ : Fin n → ℝ) :
      scaledProj lp s (fun k ↦ v₁ k + v₂ k) =
        fun j ↦ scaledProj lp s v₁ j + scaledProj lp s v₂ j := by
    funext j
    have h1 : (fun k ↦ (s k)⁻¹ * (v₁ k + v₂ k)) =
        (fun k ↦ (s k)⁻¹ * v₁ k) + (fun k ↦ (s k)⁻¹ * v₂ k) := by
      funext k; simp only [Pi.add_apply]; ring
    simp only [scaledProj]
    rw [h1, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add]
    simp only [Pi.add_apply, mul_add]
  have hQ_sub (v₁ v₂ : Fin n → ℝ) :
      scaledProj lp s (fun k ↦ v₁ k - v₂ k) =
        fun j ↦ scaledProj lp s v₁ j - scaledProj lp s v₂ j := by
    funext j
    have h1 : (fun k ↦ (s k)⁻¹ * (v₁ k - v₂ k)) =
        (fun k ↦ (s k)⁻¹ * v₁ k) - (fun k ↦ (s k)⁻¹ * v₂ k) := by
      funext k; simp only [Pi.sub_apply]; ring
    simp only [scaledProj]
    rw [h1, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_sub]
    simp only [Pi.sub_apply, mul_sub]
  have hdecomp : (fun k ↦ (D k)⁻¹ * u k - (D k * u k + (D k - 1))) =
      fun k ↦ (D k)⁻¹ * (1 - (D k) ^ 2) * u k + (1 - D k) := by
    funext k
    have hDk : D k ≠ 0 := div_ne_zero (hs k).ne' (hsT k).ne'
    field_simp [hDk]
    ring
  funext j
  have hsTj : sTilde j ≠ 0 := (hsT j).ne'
  have hsk : s j ≠ 0 := (hs j).ne'
  have hstep1 : (sTilde j)⁻¹ * (lp.exactDualNewtonS s μ j - lp.exactDualNewtonS sTilde μ j) =
      D j * lp.scaledDualNewtonS s μ j + u j := by
    simp only [D, u, Pi.neg_apply, StandardLP.scaledDualNewtonS_apply]
    field_simp [hsk, hsTj]
    ring
  have hu_eq : u j = D j * ((D j)⁻¹ * u j) := by
    have hDj : D j ≠ 0 := div_ne_zero hsk hsTj
    field_simp [hDj]
  rw [hstep1, hu_eq, ← congrFun hQ_invDu j, hSinv_ds, Pi.neg_apply]
  have hlin1 := congrFun (hQ_sub (fun k ↦ (D k)⁻¹ * u k) (fun k ↦ D k * u k + (D k - 1))) j
  have hlin2 := congrFun (hQ_add (fun k ↦ (D k)⁻¹ * (1 - (D k) ^ 2) * u k) (fun k ↦ 1 - D k)) j
  rw [hdecomp] at hlin1
  have hQeq : scaledProj lp s (fun k ↦ (D k)⁻¹ * u k) j -
      scaledProj lp s (fun k ↦ D k * u k + (D k - 1)) j =
      scaledProj lp s (fun k ↦ (D k)⁻¹ * (1 - (D k) ^ 2) * u k) j +
        scaledProj lp s (fun k ↦ 1 - D k) j := by
    rw [← hlin1, hlin2]
  calc D j * -scaledProj lp s (fun k ↦ D k * u k + (D k - 1)) j +
        D j * scaledProj lp s (fun k ↦ (D k)⁻¹ * u k) j
      = D j * (scaledProj lp s (fun k ↦ (D k)⁻¹ * u k) j -
          scaledProj lp s (fun k ↦ D k * u k + (D k - 1)) j) := by ring
    _ = D j * (scaledProj lp s (fun k ↦ (D k)⁻¹ * (1 - (D k) ^ 2) * u k) j +
          scaledProj lp s (fun k ↦ 1 - D k) j) := by rw [hQeq]
    _ = D j * scaledProj lp s (fun k ↦ (D k)⁻¹ * (1 - (D k) ^ 2) * u k) j +
          D j * scaledProj lp s (fun k ↦ 1 - D k) j := by ring

/-- **Repaired sharp perturbation bound for Section 2.1 (`main.tex:623-638`)**:
if `0 < c_lo ≤ s_j / s̃_j ≤ c_hi`, `|1 - (s_j / s̃_j)²| ≤ α₂`, and `|1 - s_j / s̃_j| ≤ α₁`, then
`‖S̃⁻¹ (Δs - Δs̃)‖₂ ≤ (c_hi / c_lo) * α₂ * δ(s̃, μ) + c_hi * α₁ * √n`. -/
theorem exactNewtonStep_diff_norm_le {m n : ℕ} (lp : StandardLP m n)
    {s sTilde : Fin n → ℝ} {μ c_lo c_hi α₁ α₂ : ℝ}
    (hs : ∀ j, 0 < s j) (hsT : ∀ j, 0 < sTilde j) (hμ : 0 < μ) (hrank : lp.HasFullRowRank)
    (hlo_pos : 0 < c_lo) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hD_lo : ∀ j, c_lo ≤ s j / sTilde j) (hD_hi : ∀ j, s j / sTilde j ≤ c_hi)
    (hα₂_bd : ∀ j, |1 - (s j / sTilde j) ^ 2| ≤ α₂)
    (hα₁_bd : ∀ j, |1 - s j / sTilde j| ≤ α₁) :
    euclidNorm (fun j ↦ (sTilde j)⁻¹ *
        (lp.exactDualNewtonS s μ j - lp.exactDualNewtonS sTilde μ j)) ≤
      (c_hi / c_lo) * α₂ * lp.dualProximity sTilde μ + c_hi * α₁ * √(n : ℝ) := by
  by_cases hn0 : n = 0
  · subst hn0
    simp [euclidNorm_eq_sqrt, StandardLP.dualProximity_eq]
  have hchi_nn : 0 ≤ c_hi := by
    have h0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩
    linarith [hD_lo h0, hD_hi h0]
  set D : Fin n → ℝ := fun j ↦ s j / sTilde j
  set u : Fin n → ℝ := -lp.scaledDualNewtonS sTilde μ
  have hid := exactNewtonStep_diff_identity lp hs hsT hμ hrank
  rw [hid]
  set v₁ : Fin n → ℝ := scaledProj lp s (fun k ↦ (D k)⁻¹ * (1 - (D k) ^ 2) * u k)
  set v₂ : Fin n → ℝ := scaledProj lp s (fun k ↦ 1 - D k)
  have htri : euclidNorm (fun j ↦ D j * v₁ j + D j * v₂ j) ≤
      euclidNorm (fun j ↦ D j * v₁ j) + euclidNorm (fun j ↦ D j * v₂ j) :=
    euclidNorm_add_le (fun j ↦ D j * v₁ j) (fun j ↦ D j * v₂ j)
  have hscale (w : Fin n → ℝ) : euclidNorm (fun j ↦ D j * w j) ≤ c_hi * euclidNorm w := by
    have hsq : euclidNorm (fun j ↦ D j * w j) ^ 2 ≤ (c_hi * euclidNorm w) ^ 2 := by
      rw [mul_pow, euclidNorm_sq, euclidNorm_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hDj_nn : 0 ≤ D j := div_nonneg (hs j).le (hsT j).le
      have hDj_sq : (D j) ^ 2 ≤ c_hi ^ 2 := pow_le_pow_left₀ hDj_nn (hD_hi j) 2
      calc (D j * w j) ^ 2 = (D j) ^ 2 * (w j) ^ 2 := by ring
        _ ≤ c_hi ^ 2 * (w j) ^ 2 := mul_le_mul_of_nonneg_right hDj_sq (sq_nonneg _)
    nlinarith [euclidNorm_nonneg (fun j ↦ D j * w j), mul_nonneg hchi_nn (euclidNorm_nonneg w)]
  have hv₁ : euclidNorm v₁ ≤ (1 / c_lo) * α₂ * lp.dualProximity sTilde μ := by
    have hQ := scaledProj_nonexpansive lp hs hrank (fun k ↦ (D k)⁻¹ * (1 - (D k) ^ 2) * u k)
    have harg : euclidNorm (fun k ↦ (D k)⁻¹ * (1 - (D k) ^ 2) * u k) ≤
        (1 / c_lo) * α₂ * lp.dualProximity sTilde μ := by
      have hcoeff_nn : 0 ≤ (1 / c_lo) * α₂ := mul_nonneg (div_nonneg zero_le_one hlo_pos.le) hα₂
      have hu_norm : euclidNorm u = lp.dualProximity sTilde μ := by
        rw [StandardLP.dualProximity_eq, euclidNorm_neg]
      rw [← hu_norm]
      have hsq : euclidNorm (fun k ↦ (D k)⁻¹ * (1 - (D k) ^ 2) * u k) ^ 2 ≤
          (((1 / c_lo) * α₂) * euclidNorm u) ^ 2 := by
        rw [mul_pow, euclidNorm_sq, euclidNorm_sq, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hinv : (D k)⁻¹ ≤ 1 / c_lo := by
          rw [one_div]; exact inv_anti₀ hlo_pos (hD_lo k)
        have hprod_le : |(D k)⁻¹ * (1 - (D k) ^ 2)| ≤ (1 / c_lo) * α₂ := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr (div_pos (hs k) (hsT k)))]
          exact mul_le_mul hinv (hα₂_bd k) (abs_nonneg _) (div_nonneg zero_le_one hlo_pos.le)
        have hpsq : ((D k)⁻¹ * (1 - (D k) ^ 2)) ^ 2 ≤ ((1 / c_lo) * α₂) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hprod_le 2
        calc ((D k)⁻¹ * (1 - (D k) ^ 2) * u k) ^ 2 =
              ((D k)⁻¹ * (1 - (D k) ^ 2)) ^ 2 * (u k) ^ 2 := by ring
          _ ≤ ((1 / c_lo) * α₂) ^ 2 * (u k) ^ 2 :=
              mul_le_mul_of_nonneg_right hpsq (sq_nonneg _)
      nlinarith [euclidNorm_nonneg (fun k ↦ (D k)⁻¹ * (1 - (D k) ^ 2) * u k),
        mul_nonneg hcoeff_nn (euclidNorm_nonneg u)]
    exact hQ.trans harg
  have hv₂ : euclidNorm v₂ ≤ α₁ * √(n : ℝ) := by
    have hQ := scaledProj_nonexpansive lp hs hrank (fun k ↦ 1 - D k)
    have harg : euclidNorm (fun k ↦ 1 - D k) ≤ α₁ * √(n : ℝ) := by
      have hsq : euclidNorm (fun k ↦ 1 - D k) ^ 2 ≤ (α₁ * √(n : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), euclidNorm_sq]
        calc ∑ k : Fin n, (1 - D k) ^ 2 ≤ ∑ _k : Fin n, α₁ ^ 2 := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [← sq_abs (1 - D k)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hα₁_bd k) 2
          _ = α₁ ^ 2 * (n : ℝ) := by simp [mul_comm]
      nlinarith [euclidNorm_nonneg (fun k ↦ 1 - D k), mul_nonneg hα₁ (Real.sqrt_nonneg n)]
    exact hQ.trans harg
  have h1 := (hscale v₁).trans (mul_le_mul_of_nonneg_left hv₁ hchi_nn)
  have h2 := (hscale v₂).trans (mul_le_mul_of_nonneg_left hv₂ hchi_nn)
  have hring : c_hi * ((1 / c_lo) * α₂ * lp.dualProximity sTilde μ) =
      (c_hi / c_lo) * α₂ * lp.dualProximity sTilde μ := by ring
  linarith

/-- **Counterexample to the literal sufficient condition Eq. `eq: condition iter1`
(`main.tex:629-638`)**:
for `n = 16`, `A = I₁₆`, `b = e`, `μ = 1`, `s̃ = (10/9, 1, …, 1)`, `s = (299/300) • s̃`, and
`ξ₁ = 0`, all three inequalities of Eq. `eq: condition iter1` hold in spectral norm
(`max_j |D_j (1 - D_j)| ≤ 0.033 δ`, `max_j |1 - D_j²| ≤ 0.033`, `‖S̃⁻¹ ξ₁‖₂ ≤ 0.033 δ`),
yet `‖S̃⁻¹ (Δs - Δs̃)‖₂ > 0.1 δ`, falsifying the sufficiency claim at `main.tex:623-638` because
the `√n` factor is omitted from `main.tex:632`. -/
theorem condition_iter1_counterexample :
    ∃ (lp : StandardLP 16 16) (s sTilde : Fin 16 → ℝ),
      lp.HasFullRowRank ∧ (∀ j, 0 < s j) ∧ (∀ j, 0 < sTilde j) ∧
      (∀ j, |(s j / sTilde j) * (1 - s j / sTilde j)| ≤
        (33 / 1000 : ℝ) * lp.dualProximity sTilde 1) ∧
      (∀ j, |1 - (s j / sTilde j) ^ 2| ≤ (33 / 1000 : ℝ)) ∧
      (1 / 10 : ℝ) * lp.dualProximity sTilde 1 <
        euclidNorm (fun j ↦ (sTilde j)⁻¹ *
          (lp.exactDualNewtonS s 1 j - lp.exactDualNewtonS sTilde 1 j)) := by
  let lp : StandardLP 16 16 := { A := 1, b := fun _ ↦ 1, c := fun _ ↦ 1 }
  let sTilde : Fin 16 → ℝ := fun j ↦ if j = 0 then (10 / 9 : ℝ) else 1
  let s : Fin 16 → ℝ := fun j ↦ (299 / 300 : ℝ) * sTilde j
  have hrank : lp.HasFullRowRank := by
    rw [StandardLP.hasFullRowRank_iff]
    intro v₁ v₂ h
    simpa [lp] using h
  have hsT : ∀ j, 0 < sTilde j := fun j ↦ by
    dsimp only [sTilde]; split_ifs <;> norm_num
  have hs : ∀ j, 0 < s j := fun j ↦ mul_pos (by norm_num) (hsT j)
  have hnorm_eq (w : Fin 16 → ℝ) (hw : ∀ j, 0 < w j) :
      lp.exactDualNewtonS w 1 = fun j ↦ -(w j ^ 2 * (1 - (w j)⁻¹)) := by
    have hM : lp.normalMatrix w = Matrix.diagonal fun j ↦ ((w j) ^ 2)⁻¹ := by
      simp [StandardLP.normalMatrix_eq, lp]
    have hMinv : (lp.normalMatrix w)⁻¹ = Matrix.diagonal fun j ↦ (w j) ^ 2 := by
      rw [hM]
      apply Matrix.inv_eq_right_inv
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [inv_mul_cancel₀ (pow_ne_zero 2 (hw i).ne')]
      · simp [hij]
    funext j
    simp only [StandardLP.exactDualNewtonS_eq, StandardLP.exactDualNewtonY_eq, hMinv,
      StandardLP.dualNewtonGrad_eq, lp, Matrix.transpose_one, Matrix.one_mulVec,
      Matrix.mulVec_diagonal, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_one,
      one_mul]
  have hscaledT : lp.scaledDualNewtonS sTilde 1 = fun j ↦ if j = 0 then -(1 / 9 : ℝ) else 0 := by
    funext j
    rw [StandardLP.scaledDualNewtonS_apply, hnorm_eq sTilde hsT]
    dsimp only [sTilde]
    split_ifs <;> norm_num
  have hδ : lp.dualProximity sTilde 1 = 1 / 9 := by
    rw [StandardLP.dualProximity_eq, euclidNorm_eq_sqrt, hscaledT]
    have hsum : ∑ i : Fin 16, ((if i = 0 then -(1 / 9 : ℝ) else 0) ^ 2) = (1 / 9 : ℝ) ^ 2 := by
      rw [Finset.sum_eq_single (0 : Fin 16)]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    rw [hsum, Real.sqrt_sq (by norm_num)]
  have hratio (j : Fin 16) : s j / sTilde j = 299 / 300 := by
    dsimp only [s]; field_simp [(hsT j).ne']
  refine ⟨lp, s, sTilde, hrank, hs, hsT, ?_, ?_, ?_⟩
  · intro j; rw [hratio j, hδ]; norm_num
  · intro j; rw [hratio j]; norm_num
  · rw [hδ, hnorm_eq s hs, hnorm_eq sTilde hsT]
    have hsq_lt : ((1 / 10 : ℝ) * (1 / 9 : ℝ)) ^ 2 <
        euclidNorm (fun j ↦ (sTilde j)⁻¹ *
          (-(s j ^ 2 * (1 - (s j)⁻¹)) - -(sTilde j ^ 2 * (1 - (sTilde j)⁻¹)))) ^ 2 := by
      rw [euclidNorm_sq]
      have hterm (j : Fin 16) (hj : j ≠ 0) :
          ((sTilde j)⁻¹ *
            (-(s j ^ 2 * (1 - (s j)⁻¹)) - -(sTilde j ^ 2 * (1 - (sTilde j)⁻¹)))) ^ 2 =
            (299 / 90000 : ℝ) ^ 2 := by
        simp only [s, sTilde, hj, ↓reduceIte]
        norm_num
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun j : Fin 16 ↦ ((sTilde j)⁻¹ *
          (-(s j ^ 2 * (1 - (s j)⁻¹)) - -(sTilde j ^ 2 * (1 - (sTilde j)⁻¹)))) ^ 2)
        (Finset.mem_univ (0 : Fin 16))
      have herase : ∑ j ∈ Finset.univ.erase (0 : Fin 16),
          ((sTilde j)⁻¹ *
            (-(s j ^ 2 * (1 - (s j)⁻¹)) - -(sTilde j ^ 2 * (1 - (sTilde j)⁻¹)))) ^ 2 =
          15 * (299 / 90000 : ℝ) ^ 2 := by
        have hcongr : ∑ j ∈ Finset.univ.erase (0 : Fin 16),
            ((sTilde j)⁻¹ *
              (-(s j ^ 2 * (1 - (s j)⁻¹)) - -(sTilde j ^ 2 * (1 - (sTilde j)⁻¹)))) ^ 2 =
            ∑ _j ∈ Finset.univ.erase (0 : Fin 16), (299 / 90000 : ℝ) ^ 2 :=
          Finset.sum_congr rfl fun j hj ↦ hterm j (Finset.ne_of_mem_erase hj)
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_fin]
        norm_num
      have h0nn : 0 ≤ ((sTilde 0)⁻¹ *
          (-(s 0 ^ 2 * (1 - (s 0)⁻¹)) - -(sTilde 0 ^ 2 * (1 - (sTilde 0)⁻¹)))) ^ 2 :=
        sq_nonneg _
      linarith
    nlinarith [euclidNorm_nonneg (fun j ↦ (sTilde j)⁻¹ *
      (-(s j ^ 2 * (1 - (s j)⁻¹)) - -(sTilde j ^ 2 * (1 - (sTilde j)⁻¹))))]

/-! ### Part 4: Theorem 2 (`theo: IPM`, `main.tex:556-558` & `649-655`) -/

/-- **Theorem 2** (`theo: IPM`, `main.tex:556-558`, `649-655`):
Running Algorithm 1 (`alg:AE-QIPM`) with short-step reduction `θ = 1 / (10 √n)` (`n ≥ 1`),
initial barrier `μ₀ > 0`, and target `ε > 0` (such as `ε = 2^{-2L}`), suppose for
`K = ⌈10 √n · max(0, log(μ₀ / ε))⌉₊` iterations the cumulative perturbed sequence
`(y_j, s̃_j)` starts with `δ(s̃₀, μ₀) < 1/2` and satisfies the per-step inexactness tolerance
`‖S̃_j⁻¹ (-Aᵀ Δy_j - Δs̃_j)‖₂ ≤ 1/20` for all `j < K`. Then:
1. `μ_K = (1 - θ)^K μ₀ ≤ ε`;
2. every artificial iterate remains strictly positive with `δ(s̃_j, μ_j) < 1/2`;
3. at termination `s_K = s̃_K`, `x̃ = primalOfDualStep s_K μ_K` satisfies `A x̃ = b`, `x̃ > 0`,
   `(y_K, s_K)` is strictly dual feasible for `(A, b, c + r^K)`, and
   `x̃ ⬝ᵥ s_K ≤ (n + √n / 2) * ε`. -/
theorem theorem_IPM_iteration_bound {m n : ℕ} (lp : StandardLP m n) (hn : 0 < n)
    (hrank : lp.HasFullRowRank) {μ₀ ε : ℝ} (hμ₀ : 0 < μ₀) (hε : 0 < ε)
    {y : ℕ → Fin m → ℝ} {s : ℕ → Fin n → ℝ}
    (hinit_eq : lp.Aᵀ *ᵥ y 0 + s 0 = lp.c)
    (K_def : ℕ := ⌈10 * √(n : ℝ) * max 0 (Real.log (μ₀ / ε))⌉₊)
    (hK : K_def = ⌈10 * √(n : ℝ) * max 0 (Real.log (μ₀ / ε))⌉₊)
    (hs0_pos : ∀ i, 0 < perturbedSlack s
      (fun j ↦ (s (j + 1) - s j) + lp.Aᵀ *ᵥ (y (j + 1) - y j)) K_def 0 i)
    (hδ0 : lp.dualProximity (perturbedSlack s
      (fun j ↦ (s (j + 1) - s j) + lp.Aᵀ *ᵥ (y (j + 1) - y j)) K_def 0) μ₀ < 1 / 2)
    (hinex : ∀ j < K_def,
      let ξ := fun i ↦ (s (i + 1) - s i) + lp.Aᵀ *ᵥ (y (i + 1) - y i)
      let sT := perturbedSlack s ξ K_def j
      let μj := (1 - 1 / (10 * √(n : ℝ))) ^ j * μ₀
      euclidNorm (fun k ↦ (sT k)⁻¹ *
        (-(lp.Aᵀ *ᵥ (y (j + 1) - y j)) k - lp.exactDualNewtonS sT μj k)) ≤ 1 / 20) :
    let θ : ℝ := 1 / (10 * √(n : ℝ))
    let ξ : ℕ → Fin n → ℝ := fun i ↦ (s (i + 1) - s i) + lp.Aᵀ *ᵥ (y (i + 1) - y i)
    let μK : ℝ := (1 - θ) ^ K_def * μ₀
    let xTilde : Fin n → ℝ := lp.primalOfDualStep (s K_def) μK
    μK ≤ ε ∧
    lp.dualProximity (s K_def) μK < 1 / 2 ∧
    lp.IsStrictlyPrimalFeasible xTilde ∧
    (lp.perturbCost (cumulativeError ξ K_def)).IsStrictlyDualFeasible (y K_def) (s K_def) ∧
    xTilde ⬝ᵥ s K_def ≤ ((n : ℝ) + √(n : ℝ) / 2) * ε := by
  intro θ ξ μK xTilde
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt_ge : (1 : ℝ) ≤ √(n : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hnR
  have hsqrt_pos : (0 : ℝ) < √(n : ℝ) := by linarith
  have hθ_pos : 0 < θ := by positivity
  have hθ_le : θ ≤ 1 / 10 := by
    dsimp only [θ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h1θ_pos : 0 < 1 - θ := by linarith
  -- Induction: every perturbed iterate `j ≤ K_def` is strictly positive with `δ < 1/2`.
  have hind : ∀ j ≤ K_def,
      (∀ i, 0 < perturbedSlack s ξ K_def j i) ∧
      lp.dualProximity (perturbedSlack s ξ K_def j) ((1 - θ) ^ j * μ₀) < 1 / 2 := by
    intro j hj
    induction j with
    | zero =>
      simpa using And.intro hs0_pos hδ0
    | succ j ih =>
      obtain ⟨hsj, hδj⟩ := ih (Nat.le_of_succ_le hj)
      have hμj : 0 < (1 - θ) ^ j * μ₀ := mul_pos (pow_pos h1θ_pos j) hμ₀
      have hstep_eq : perturbedSlack s ξ K_def (j + 1) =
          perturbedSlack s ξ K_def j + -(lp.Aᵀ *ᵥ (y (j + 1) - y j)) := by
        have h := perturbedSlack_step_eq lp y s (Nat.lt_of_succ_le hj)
        funext k; have hk := congrFun h k; simp only [Pi.sub_apply, Pi.add_apply] at hk ⊢; linarith
      have hinv := shortStep_inexact_invariant lp hn hsj hμj hrank hδj
        (hinex j (Nat.lt_of_succ_le hj))
      have hμ_next : (1 - θ) ^ (j + 1) * μ₀ = (1 - θ) * ((1 - θ) ^ j * μ₀) := by
        rw [pow_succ']; ring
      rw [hstep_eq, hμ_next]
      exact ⟨hinv.2.2.1, hinv.2.2.2⟩
  obtain ⟨hsK_raw, hδK_raw⟩ := hind K_def le_rfl
  rw [perturbedSlack_terminal] at hsK_raw hδK_raw
  -- Barrier bound `(1 - θ)^K μ₀ ≤ ε` via `1 - θ ≤ exp(-θ)`.
  have hμK_le : μK ≤ ε := by
    have h1θ_exp : 1 - θ ≤ Real.exp (-θ) := by linarith [Real.add_one_le_exp (-θ)]
    have hpow_exp : (1 - θ) ^ K_def ≤ Real.exp (-(K_def : ℝ) * θ) := by
      calc (1 - θ) ^ K_def ≤ Real.exp (-θ) ^ K_def := pow_le_pow_left₀ h1θ_pos.le h1θ_exp K_def
        _ = Real.exp ((K_def : ℝ) * (-θ)) := (Real.exp_nat_mul (-θ) K_def).symm
        _ = Real.exp (-(K_def : ℝ) * θ) := by ring_nf
    have hKθ : max 0 (Real.log (μ₀ / ε)) ≤ (K_def : ℝ) * θ := by
      have hceil : 10 * √(n : ℝ) * max 0 (Real.log (μ₀ / ε)) ≤ (K_def : ℝ) := by
        rw [hK]; exact Nat.le_ceil _
      calc max 0 (Real.log (μ₀ / ε))
          = (10 * √(n : ℝ) * max 0 (Real.log (μ₀ / ε))) * θ := by
            dsimp only [θ]; field_simp [hsqrt_pos.ne']
        _ ≤ (K_def : ℝ) * θ := mul_le_mul_of_nonneg_right hceil hθ_pos.le
    have hexp_le : Real.exp (-(K_def : ℝ) * θ) ≤ ε / μ₀ := by
      have hneg : -(K_def : ℝ) * θ ≤ Real.log (ε / μ₀) := by
        have hlog_inv : Real.log (ε / μ₀) = -Real.log (μ₀ / ε) := by
          rw [← Real.log_inv, inv_div]
        rw [hlog_inv]
        linarith [le_max_right 0 (Real.log (μ₀ / ε))]
      calc Real.exp (-(K_def : ℝ) * θ) ≤ Real.exp (Real.log (ε / μ₀)) := Real.exp_le_exp.mpr hneg
        _ = ε / μ₀ := Real.exp_log (div_pos hε hμ₀)
    calc μK = (1 - θ) ^ K_def * μ₀ := rfl
      _ ≤ Real.exp (-(K_def : ℝ) * θ) * μ₀ := mul_le_mul_of_nonneg_right hpow_exp hμ₀.le
      _ ≤ (ε / μ₀) * μ₀ := mul_le_mul_of_nonneg_right hexp_le hμ₀.le
      _ = ε := div_mul_cancel₀ ε hμ₀.ne'
  have hμK_pos : 0 < μK := mul_pos (pow_pos h1θ_pos K_def) hμ₀
  have hxT_feas : lp.IsStrictlyPrimalFeasible xTilde := by
    rw [StandardLP.isStrictlyPrimalFeasible_iff]
    exact ⟨lp.primalOfDualStep_mulVec hsK_raw hμK_pos hrank,
      lp.primalOfDualStep_pos hsK_raw hμK_pos (by linarith)⟩
  have hdual_feas : (lp.perturbCost (cumulativeError ξ K_def)).IsStrictlyDualFeasible
      (y K_def) (s K_def) := by
    rw [StandardLP.isStrictlyDualFeasible_iff]
    have hfeas := perturbedDual_feasible lp hinit_eq (K := K_def) (j := K_def) le_rfl
    dsimp only at hfeas
    rw [perturbedSlack_terminal] at hfeas
    exact ⟨hfeas, hsK_raw⟩
  have hgap : xTilde ⬝ᵥ s K_def ≤ ((n : ℝ) + √(n : ℝ) / 2) * ε := by
    have hg1 := lp.primalOfDualStep_dualityGap_le hsK_raw hμK_pos
    have hcoeff_le : (n : ℝ) + √(n : ℝ) * lp.dualProximity (s K_def) μK ≤
        (n : ℝ) + √(n : ℝ) / 2 := by
      have : √(n : ℝ) * lp.dualProximity (s K_def) μK ≤ √(n : ℝ) * (1 / 2) :=
        mul_le_mul_of_nonneg_left hδK_raw.le hsqrt_pos.le
      linarith
    have hcoeff_nn : 0 ≤ (n : ℝ) + √(n : ℝ) / 2 := by positivity
    calc xTilde ⬝ᵥ s K_def
        ≤ μK * ((n : ℝ) + √(n : ℝ) * lp.dualProximity (s K_def) μK) := hg1
      _ ≤ μK * ((n : ℝ) + √(n : ℝ) / 2) := mul_le_mul_of_nonneg_left hcoeff_le hμK_pos.le
      _ ≤ ε * ((n : ℝ) + √(n : ℝ) / 2) := mul_le_mul_of_nonneg_right hμK_le hcoeff_nn
      _ = ((n : ℝ) + √(n : ℝ) / 2) * ε := mul_comm _ _
  exact ⟨hμK_le, hδK_raw, hxT_feas, hdual_feas, hgap⟩

/-- Explicit `O(√n L)` iteration count specialization of Theorem 2 (`main.tex:557`) for
`ε = 2^{-2L}` and `0 < μ₀ ≤ 2^{c L}` (`c ≥ 0`). -/
theorem theorem_IPM_O_sqrt_n_L {n L c : ℕ} {μ₀ : ℝ}
    (hμ₀ : 0 < μ₀) (hμ₀_le : μ₀ ≤ (2 : ℝ) ^ (c * L)) :
    let ε : ℝ := (2 : ℝ) ^ (-((2 * L : ℕ) : ℤ))
    ((⌈10 * √(n : ℝ) * max 0 (Real.log (μ₀ / ε))⌉₊ : ℕ) : ℝ) <
      10 * ((c + 2 : ℕ) : ℝ) * Real.log 2 * √(n : ℝ) * (L : ℝ) + 1 := by
  intro ε
  have hε_pos : 0 < ε := by positivity
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog_le : Real.log (μ₀ / ε) ≤ ((c + 2 : ℕ) : ℝ) * Real.log 2 * (L : ℝ) := by
    have hdiv_le : μ₀ / ε ≤ (2 : ℝ) ^ ((c + 2) * L) := by
      have heq : (2 : ℝ) ^ (c * L) / ε = (2 : ℝ) ^ ((c + 2) * L) := by
        dsimp only [ε]
        rw [div_eq_mul_inv, ← _root_.zpow_neg, neg_neg, zpow_natCast, ← pow_add]
        congr 1
        ring
      rw [← heq]
      exact div_le_div_of_nonneg_right hμ₀_le hε_pos.le
    calc Real.log (μ₀ / ε) ≤ Real.log ((2 : ℝ) ^ ((c + 2) * L)) :=
          Real.log_le_log (div_pos hμ₀ hε_pos) hdiv_le
      _ = ((c + 2 : ℕ) : ℝ) * Real.log 2 * (L : ℝ) := by
          rw [Real.log_pow, Nat.cast_mul]; ring
  have hmax_le : max 0 (Real.log (μ₀ / ε)) ≤ ((c + 2 : ℕ) : ℝ) * Real.log 2 * (L : ℝ) :=
    max_le (by positivity) hlog_le
  have harg_nn : 0 ≤ 10 * √(n : ℝ) * max 0 (Real.log (μ₀ / ε)) := by positivity
  have hceil := Nat.ceil_lt_add_one harg_nn
  have hmul : 10 * √(n : ℝ) * max 0 (Real.log (μ₀ / ε)) ≤
      10 * ((c + 2 : ℕ) : ℝ) * Real.log 2 * √(n : ℝ) * (L : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hmax_le (by positivity : 0 ≤ 10 * √(n : ℝ))
    linarith
  linarith

/-- Unconditional non-degenerate joint-hypothesis witness for Theorem 2 (`m = 1, n = 2`, exact
short-step dual Newton trajectory for `A = [1, 1]`, `b = [2]`, `c = [1, 1]`, `s₀ = (1, 1)`,
`μ₀ = 1`, `ε = 1/4`): jointly satisfies every hypothesis of `theorem_IPM_iteration_bound`
(including `hs0_pos`, `hδ0`, and `hinex` for every step `j < K`) and produces the terminal
strictly primal-dual feasible certificate with duality gap `≤ (2 + √2 / 2) * (1 / 4)`. -/
theorem theorem_IPM_nonvacuity :
    ∃ (lp : StandardLP 1 2) (μ₀ ε : ℝ) (y : ℕ → Fin 1 → ℝ) (s : ℕ → Fin 2 → ℝ),
      let K : ℕ := ⌈10 * √(2 : ℝ) * max 0 (Real.log (μ₀ / ε))⌉₊
      let ξ : ℕ → Fin 2 → ℝ := fun i ↦ (s (i + 1) - s i) + lp.Aᵀ *ᵥ (y (i + 1) - y i)
      let θ : ℝ := 1 / (10 * √(2 : ℝ))
      lp.HasFullRowRank ∧ 0 < μ₀ ∧ 0 < ε ∧ lp.Aᵀ *ᵥ y 0 + s 0 = lp.c ∧
      (∀ i, 0 < perturbedSlack s ξ K 0 i) ∧
      lp.dualProximity (perturbedSlack s ξ K 0) μ₀ < 1 / 2 ∧
      (∀ j < K,
        let sT := perturbedSlack s ξ K j
        let μj := (1 - θ) ^ j * μ₀
        euclidNorm (fun k ↦ (sT k)⁻¹ *
          (-(lp.Aᵀ *ᵥ (y (j + 1) - y j)) k - lp.exactDualNewtonS sT μj k)) ≤ 1 / 20) ∧
      (1 - θ) ^ K * μ₀ ≤ ε := by
  let lp : StandardLP 1 2 := { A := Matrix.of fun _ _ ↦ (1 : ℝ), b := fun _ ↦ 2, c := fun _ ↦ 1 }
  let θ : ℝ := 1 / (10 * √(2 : ℝ))
  let traj : ℕ → (Fin 1 → ℝ) × (Fin 2 → ℝ) :=
    Nat.rec (0, fun _ ↦ 1) fun j p ↦
      (p.1 + lp.exactDualNewtonY p.2 ((1 - θ) ^ j * 1),
       p.2 + lp.exactDualNewtonS p.2 ((1 - θ) ^ j * 1))
  let y : ℕ → Fin 1 → ℝ := fun j ↦ (traj j).1
  let s : ℕ → Fin 2 → ℝ := fun j ↦ (traj j).2
  have hξ0 : ∀ i : ℕ, (s (i + 1) - s i) + lp.Aᵀ *ᵥ (y (i + 1) - y i) = 0 := by
    intro i
    have hy : y (i + 1) - y i = lp.exactDualNewtonY (s i) ((1 - θ) ^ i * 1) := by
      funext k; simp [y, s, traj]
    have hs : s (i + 1) - s i = lp.exactDualNewtonS (s i) ((1 - θ) ^ i * 1) := by
      funext k; simp [s, traj]
    rw [hy, hs, StandardLP.exactDualNewtonS_eq]
    funext k; simp
  have hsT_eq (K j : ℕ) :
      perturbedSlack s (fun i ↦ (s (i + 1) - s i) + lp.Aᵀ *ᵥ (y (i + 1) - y i)) K j = s j := by
    funext k
    simp only [perturbedSlack, hξ0, Finset.sum_const_zero, add_zero]
  have hrank : lp.HasFullRowRank := by
    rw [StandardLP.hasFullRowRank_iff]
    intro v₁ v₂ h
    have h0 := congrFun h 0
    funext i; fin_cases i
    simpa [lp, Matrix.mulVec, dotProduct] using h0
  have hinit : lp.Aᵀ *ᵥ y 0 + s 0 = lp.c := by
    funext j; fin_cases j <;> simp [lp, y, s, traj]
  have hs0 : ∀ i, 0 < s 0 i := fun i ↦ by norm_num [s, traj]
  have hδ0 : lp.dualProximity (s 0) 1 < 1 / 2 := by
    have hgrad : lp.dualNewtonGrad (s 0) 1 = 0 := by
      funext i; fin_cases i
      simp [StandardLP.dualNewtonGrad_eq, lp, s, traj, Matrix.mulVec, dotProduct]
    have hprox : lp.dualProximity (s 0) 1 = 0 := by
      rw [StandardLP.dualProximity_eq, euclidNorm_eq_zero]
      funext j
      simp [StandardLP.scaledDualNewtonS_apply, StandardLP.exactDualNewtonS_eq,
        StandardLP.exactDualNewtonY_eq, hgrad]
    rw [hprox]; norm_num
  have hinex : ∀ j < ⌈10 * √(2 : ℝ) * max 0 (Real.log (1 / (1 / 4 : ℝ)))⌉₊,
      let ξ := fun i ↦ (s (i + 1) - s i) + lp.Aᵀ *ᵥ (y (i + 1) - y i)
      let sT := perturbedSlack s ξ ⌈10 * √(2 : ℝ) * max 0 (Real.log (1 / (1 / 4 : ℝ)))⌉₊ j
      let μj := (1 - θ) ^ j * 1
      euclidNorm (fun k ↦ (sT k)⁻¹ *
        (-(lp.Aᵀ *ᵥ (y (j + 1) - y j)) k - lp.exactDualNewtonS sT μj k)) ≤ 1 / 20 := by
    intro j _
    dsimp only
    rw [hsT_eq]
    have hzero : (fun k ↦ (s j k)⁻¹ *
        (-(lp.Aᵀ *ᵥ (y (j + 1) - y j)) k - lp.exactDualNewtonS (s j) ((1 - θ) ^ j * 1) k)) = 0 := by
      funext k
      have hy : y (j + 1) - y j = lp.exactDualNewtonY (s j) ((1 - θ) ^ j * 1) := by
        funext r; simp [y, s, traj]
      rw [hy, StandardLP.exactDualNewtonS_eq]
      simp
    rw [hzero, euclidNorm_zero]
    norm_num
  have hmain := theorem_IPM_iteration_bound lp (by norm_num : 0 < 2) hrank
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 4) hinit
    (K_def := ⌈10 * √(2 : ℝ) * max 0 (Real.log (1 / (1 / 4 : ℝ)))⌉₊) rfl
    (by simpa [hsT_eq] using hs0) (by simpa [hsT_eq] using hδ0) hinex
  refine ⟨lp, 1, 1 / 4, y, s, hrank, by norm_num, by norm_num, hinit,
    by simpa [hsT_eq] using hs0, by simpa [hsT_eq] using hδ0, hinex, hmain.1⟩

end Papers.arxiv_2512_04510
