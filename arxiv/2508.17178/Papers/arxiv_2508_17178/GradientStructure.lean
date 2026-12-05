module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shipeng Li, Hengfei Ding, "A Relaxed
   Step-Ratio Constraint for Time-Fractional Cahn--Hilliard Equations: Analysis and
   Computation", arXiv:2508.17178, https://arxiv.org/abs/2508.17178v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17178.KernelConvexity
public import Papers.arxiv_2508_17178.CaputoIdentities

/-!
# Discrete Gradient Structure and Caputo Gradient Inequality

This module completes the discrete gradient structure analysis of `arXiv:2508.17178v1`
(Section 2). Re-exporting `GradientIdentity`, `KernelConvexity`, and `CaputoIdentities`, it
establishes the nonnegativity of the discrete gradient energy functional
$\mathcal{G}[\nabla_\tau w^n]$ under $\rho_k \ge 1$ and proves the discrete Caputo gradient
dissipation inequalities under the relaxed step-ratio constraint
$1 \le \rho_k \le \rho^*(\alpha)$, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_17178.discreteGradFunctionalG_nonneg`: nonnegativity
  $\mathcal{G}[\nabla_\tau w^n] \ge 0$ for $n \ge 1$, $\alpha \in (0, 1)$, and $\rho_k \ge 1$.
* `Papers.arxiv_2508_17178.discrete_caputo_gradient_inequality`: discrete Caputo gradient
  inequality retaining the two-step dissipation term $q(\rho_n, \rho_{n+1}, \alpha)$.
* `Papers.arxiv_2508_17178.discrete_caputo_gradient_inequality_of_ratio_le`: discrete Caputo
  gradient inequality under $1 \le \rho_k \le \rho^*(\alpha)$, establishing strict positivity of
  $q(\rho_n, \rho_{n+1}, \alpha)$ and pure telescoping dissipation of $\mathcal{G}$.

## Source correspondence

* `JCP.tex` (`arXiv:2508.17178v1`):
  * `\label{Le.2.4}` (L503--529): general discrete gradient structure (re-exported from
    `GradientIdentity`).
  * `\label{Th.2.5}` (L533--549): positivity, monotonicity, convexity, and dominance of
    $J_{n-k}^{(n)}$ under $\rho_n \ge 1$ (re-exported from `GradientIdentity` and
    `KernelConvexity`).
  * `\label{Th.2.6}` (L553--568): nonnegativity of $\mathcal{G}[\nabla_\tau w^n]$ and discrete
    Caputo gradient inequality under $1 \le \rho_n \le \rho^*(\alpha)$.

## Formalization Notes

* In `\label{eq.2.7}` (L371) and `\label{Th.2.6}` (L566) of `arXiv:2508.17178v1`, the discrete L2
  Caputo approximation $\mathcal{D}_\tau^\alpha w^n$ (denoted $\mathcal{D}_t^\alpha w^n$ in
  equation (2.5)) is written with the symbol $\partial_t^\alpha w(t_n)$; the formalized theorems
  state the exact discrete operator `discreteCaputoL2 M α w n` used in Sections 3--4, and in
  `discrete_caputo_gradient_inequality_of_ratio_le` include $1 \le \rho_{n+1} \le \rho^*(\alpha)$
  (automatic for $n \le N$ under the mesh-wide hypothesis $\rho_k \in [1, \rho^*(\alpha)]$ for all
  $k \ge 2$).
-/

public section

namespace Papers.arxiv_2508_17178

/-! ### Nonnegativity of $\mathcal{G}$ and Discrete Caputo Gradient Inequality -/

section CaputoGradientInequality

variable {N : ℕ} {T : ℝ}

/-- Nonnegativity $\mathcal{G}[\nabla_\tau w^n] \ge 0$ of the discrete gradient energy functional
for $n \ge 1$, $\alpha \in (0, 1)$, and $\rho_k \ge 1$. -/
theorem discreteGradFunctionalG_nonneg (M : TemporalMesh N T) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn : 1 ≤ n)
    (hrat : ∀ k, 2 ≤ k → k ≤ n → 1 ≤ M.ratio k) (w : ℕ → ℝ) :
    0 ≤ discreteGradFunctionalG M α w n := by
  rw [discreteGradFunctionalG_def]
  have h1 : 0 ≤ (α * M.ratio (n + 1) ^ (2 - α / 2) * (backDiff w n) ^ 2) /
      (2 * (1 + M.ratio (n + 1)) * M.step n ^ α * Real.Gamma (3 - α)) := by
    have hr_nn : 0 ≤ M.ratio (n + 1) ^ (2 - α / 2) :=
      Real.rpow_nonneg (M.ratio_pos (by omega)).le _
    have h1r : 0 < 1 + M.ratio (n + 1) := M.one_add_ratio_pos (n + 1)
    have hstep : 0 < M.step n ^ α := Real.rpow_pos_of_pos (M.step_pos hn) α
    have hgam : 0 < Real.Gamma (3 - α) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  have h2 : 0 ≤ (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc 1 (n - 1),
      (auxKernelJ M α n (n - j - 1) - auxKernelJ M α n (n - j)) * (w n - w j) ^ 2 := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j hj ↦ ?_)
    rw [Finset.mem_Icc] at hj
    exact mul_nonneg (sub_nonneg.mpr (auxKernelJ_mono M hα0 hα1 (by omega) hj.1 hj.2 hrat))
      (sq_nonneg _)
  have h3 : 0 ≤ (1 / 2 : ℝ) * auxKernelJ M α n (n - 1) * (w n - w 0) ^ 2 := by
    have hJ : 0 < auxKernelJ M α n (n - 1) := auxKernelJ_pos M hα0 hα1 hn le_rfl hn
    positivity
  linarith

private lemma sum_backDiff_Icc (w : ℕ → ℝ) {j m : ℕ} (hjm : j < m) :
    (∑ l ∈ Finset.Icc (j + 1) m, backDiff w l) = w m - w j := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hjm) with rfl | hlt
    · rw [Finset.Icc_self, Finset.sum_singleton, backDiff_apply, Nat.add_sub_cancel]
    · rw [Finset.sum_Icc_succ_top (by omega), ih hlt, backDiff_apply, Nat.add_sub_cancel]
      ring

private lemma auxGradKernelA_zero_kernelCTilde (M : TemporalMesh N T) (α : ℝ) :
    auxGradKernelA 0 (kernelCTilde M α) = auxKernelJ M α := by
  ext n m
  rw [auxGradKernelA_def, auxKernelJ_def]
  split_ifs <;> ring

private lemma discreteGradFunctionalG_eq_lead_add_half_gradQuadY (M : TemporalMesh N T)
    (α : ℝ) (w : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    discreteGradFunctionalG M α w m =
      (α * M.ratio (m + 1) ^ (2 - α / 2) * (backDiff w m) ^ 2) /
          (2 * (1 + M.ratio (m + 1)) * M.step m ^ α * Real.Gamma (3 - α)) +
        (1 / 2 : ℝ) * gradQuadY (auxKernelJ M α) (backDiff w) m := by
  rw [discreteGradFunctionalG_def, gradQuadY_def]
  have hm0 : m ≠ 0 := by omega
  simp only [hm0, ↓reduceIte]
  have hs0 : (∑ l ∈ Finset.Icc 1 m, backDiff w l) = w m - w 0 :=
    sum_backDiff_Icc w (j := 0) (by omega)
  have hsum : (∑ j ∈ Finset.Icc 1 (m - 1),
        (auxKernelJ M α m (m - j - 1) - auxKernelJ M α m (m - j)) *
          (∑ l ∈ Finset.Icc (j + 1) m, backDiff w l) ^ 2) =
      ∑ j ∈ Finset.Icc 1 (m - 1),
        (auxKernelJ M α m (m - j - 1) - auxKernelJ M α m (m - j)) * (w m - w j) ^ 2 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [sum_backDiff_Icc w (by omega)]
  rw [hs0, hsum]
  ring

/-- Discrete Caputo gradient inequality for $\alpha \in (0, 1)$, $n \ge 2$, and $\rho_k \ge 1$
($2 \le k \le n$), retaining the exact two-step dissipation term involving
$q(\rho_n, \rho_{n+1}, \alpha)$. -/
theorem discrete_caputo_gradient_inequality (M : TemporalMesh N T) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn : 2 ≤ n)
    (hrat : ∀ k, 2 ≤ k → k ≤ n → 1 ≤ M.ratio k) (w : ℕ → ℝ) :
    discreteCaputoL2 M α w n * backDiff w n ≥
      discreteGradFunctionalG M α w n - discreteGradFunctionalG M α w (n - 1) +
        (stepRatioQ (M.ratio n) (M.ratio (n + 1)) α * (backDiff w n) ^ 2) /
          (2 * M.step n ^ α * Real.Gamma (3 - α)) := by
  rw [discreteCaputoL2_real_eq_splitting M α w hn, add_mul]
  have hlead := two_step_splitting_lower_bound M hα0 hα1 hn w
  have hid := discrete_gradient_identity 0 (kernelCTilde M α) (backDiff w) (n := n) (by omega)
  rw [auxGradKernelA_zero_kernelCTilde, zero_mul, zero_mul, add_zero] at hid
  have hconv_id : (∑ k ∈ Finset.Icc 1 n, kernelCTilde M α n (n - k) * backDiff w k) *
      backDiff w n =
      (1 / 2 : ℝ) * gradQuadY (auxKernelJ M α) (backDiff w) n -
        (1 / 2 : ℝ) * gradQuadY (auxKernelJ M α) (backDiff w) (n - 1) +
        (1 / 2 : ℝ) * gradQuadYR (auxKernelJ M α) (backDiff w) n := by
    linarith [hid]
  have hYR_nn : 0 ≤ gradQuadYR (auxKernelJ M α) (backDiff w) n := by
    refine gradQuadYR_nonneg (fun _ ↦ ?_) (fun j hj1 hj2 ↦ ?_) (backDiff w)
    · have hd := auxKernelJ_dominance M hα0 hα1 hn (k := 1) le_rfl (by omega) hrat
      rwa [show n - 1 - 1 = n - 2 by omega] at hd
    · exact auxKernelJ_convex M hα0 hα1 (by omega) hj1 hj2 hrat
  rw [discreteGradFunctionalG_eq_lead_add_half_gradQuadY M α w (by omega),
    discreteGradFunctionalG_eq_lead_add_half_gradQuadY M α w (by omega),
    show n - 1 + 1 = n by omega, hconv_id]
  linarith

/-- Discrete Caputo gradient inequality under the relaxed step-ratio constraint
$1 \le \rho_k \le \rho^*(\alpha)$ ($2 \le k \le n + 1$), yielding strict positivity of
$q(\rho_n, \rho_{n+1}, \alpha)$ and pure telescoping dissipation of $\mathcal{G}$. -/
theorem discrete_caputo_gradient_inequality_of_ratio_le (M : TemporalMesh N T) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn : 2 ≤ n)
    (hrat : ∀ k, 2 ≤ k → k ≤ n + 1 → 1 ≤ M.ratio k ∧ M.ratio k ≤ stepRatioStar α)
    (w : ℕ → ℝ) :
    discreteCaputoL2 M α w n * backDiff w n ≥
        discreteGradFunctionalG M α w n - discreteGradFunctionalG M α w (n - 1) +
          (stepRatioQ (M.ratio n) (M.ratio (n + 1)) α * (backDiff w n) ^ 2) /
            (2 * M.step n ^ α * Real.Gamma (3 - α)) ∧
      0 < stepRatioQ (M.ratio n) (M.ratio (n + 1)) α ∧
      discreteCaputoL2 M α w n * backDiff w n ≥
        discreteGradFunctionalG M α w n - discreteGradFunctionalG M α w (n - 1) := by
  have hbase := discrete_caputo_gradient_inequality M hα0 hα1 hn
    (fun k hk2 hkn ↦ (hrat k hk2 (by omega)).1) w
  obtain ⟨hrn1, hrn2⟩ := hrat n hn (by omega)
  obtain ⟨hrn1_1, hrn1_2⟩ := hrat (n + 1) (by omega) le_rfl
  have hq_pos := stepRatioQ_pos_of_le hα0 hα1 hrn1 hrn2 hrn1_1 hrn1_2
  have hstep : 0 < M.step n ^ α := Real.rpow_pos_of_pos (M.step_pos (by omega)) α
  have hgam : 0 < Real.Gamma (3 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hq_term : 0 ≤ (stepRatioQ (M.ratio n) (M.ratio (n + 1)) α * (backDiff w n) ^ 2) /
      (2 * M.step n ^ α * Real.Gamma (3 - α)) := by positivity
  exact ⟨hbase, hq_pos, by linarith⟩

end CaputoGradientInequality

end Papers.arxiv_2508_17178
