module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ibrahim Arzuka, Parin Chaipunya, and Poom Kumam,
"A self-adaptive subgradient extragradient method with conjugate gradient-type direction for
pseudomonotone variational inequalities", arXiv:2505.03614 (v1), https://arxiv.org/abs/2505.03614v1.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2505_03614.Preliminaries

import Mathlib.Analysis.PSeries

/-!
# Self-Adaptive Subgradient Extragradient CG Algorithm and Boundedness

This module formalizes Section 3 (`The Algorithm`, , Assumption 1, Algorithm 1, and
Lemmas 3.1–3.3) of Arzuka, Chaipunya, and Kumam, *A self-adaptive subgradient extragradient method
with conjugate gradient-type direction for pseudomonotone variational inequalities*
(`arXiv:2505.03614v1`).

Specifically, we define the coupled state recursion generating the main iterates `algoX` ($x_j$),
conjugate-gradient directions `algoDir` ($d_j$), safeguarded CG scalars `algoTheta` ($\Theta_j$),
self-adaptive step sizes `algoStepSize` ($\lambda_j$), predictor projections `algoW` ($w_j$),
subgradient half-spaces `segmHalfSpace` ($T_j$), and extragradient projections `algoY` ($y_j$);
establish step-size monotonicity, sharp lower bounds, and strict positivity of the limit
$\lim_{j\to\infty} \lambda_j$ (Lemma 3.1); prove boundedness of $\{x_j\}$, $\{w_j\}$, and
$\{y_j\}$ (Lemma 3.2, ); and derive both the descent inequality `\eqref{strg2}` and
repaired Xu-type inequality `\eqref{strg1}` with its additive-perturbation variant (Lemma 3.3,
). Three statement discrepancies in Section 3 are recorded under `Source discrepancies` with
machine-checked counterexamples on $\mathbb{R}$.

## Main declarations

- `Papers.arxiv_2505_03614.algoState`, `Papers.arxiv_2505_03614.algoX`,
  `Papers.arxiv_2505_03614.algoDir`, `Papers.arxiv_2505_03614.algoStepSize`,
  `Papers.arxiv_2505_03614.algoTheta`, `Papers.arxiv_2505_03614.algoW`,
  `Papers.arxiv_2505_03614.segmHalfSpace`, `Papers.arxiv_2505_03614.algoY`: Algorithm 1
  sequences and half-spaces, with `_def`, `_zero`, `_succ`, and `mem_segmHalfSpace_iff` API.
- `Papers.arxiv_2505_03614.printedHalfSpace`, `Papers.arxiv_2505_03614.printedAlgoState`,
  `Papers.arxiv_2505_03614.printedAlgoX`, `Papers.arxiv_2505_03614.printedAlgoDir`,
  `Papers.arxiv_2505_03614.printedAlgoStepSize`, `Papers.arxiv_2505_03614.printedAlgoX_def`,
  `Papers.arxiv_2505_03614.printedAlgoX_zero`, `Papers.arxiv_2505_03614.printedAlgoX_succ`,
  `Papers.arxiv_2505_03614.printedAlgoDir_zero`, `Papers.arxiv_2505_03614.printedAlgoDir_succ`,
  `Papers.arxiv_2505_03614.printedAlgoStepSize_zero`,
  `Papers.arxiv_2505_03614.printedAlgoStepSize_succ`,
  `Papers.arxiv_2505_03614.printedAlgoX_const_one_real_assumptions`,
  `Papers.arxiv_2505_03614.printedAlgoX_const_one_real_eq`,
  `Papers.arxiv_2505_03614.not_bddAbove_norm_printedAlgoX_const_one_real`,
  `Papers.arxiv_2505_03614.not_tendsto_printedAlgoX_const_one_real`: Erratum 4 recurrence and
  counterexample for the printed half-space formula.
- `Papers.arxiv_2505_03614.antitone_algoStepSize`,
  `Papers.arxiv_2505_03614.algoStepSize_le_init`,
  `Papers.arxiv_2505_03614.min_div_le_algoStepSize`, `Papers.arxiv_2505_03614.algoStepSize_pos`,
  `Papers.arxiv_2505_03614.div_le_algoStepSize_of_le`,
  `Papers.arxiv_2505_03614.exists_pos_tendsto_algoStepSize`,
  `Papers.arxiv_2505_03614.norm_sub_apply_le_div_algoStepSize_succ`,
  `Papers.arxiv_2505_03614.exists_algoStepSize_lt_div_real`: Lemma 3.1 and Erratum 5
  counterexample.
- `Papers.arxiv_2505_03614.algoQ`, `Papers.arxiv_2505_03614.tendsto_algoQ`,
  `Papers.arxiv_2505_03614.eventually_ge_half_one_sub_algoQ`,
  `Papers.arxiv_2505_03614.eventually_pos_algoQ`, `Papers.arxiv_2505_03614.algoW_mem`,
  `Papers.arxiv_2505_03614.mem_segmHalfSpace_of_mem`,
  `Papers.arxiv_2505_03614.algoY_mem_segmHalfSpace`,
  `Papers.arxiv_2505_03614.norm_algoY_sub_sq_le_inner`,
  `Papers.arxiv_2505_03614.two_inner_algoY_sub_algoW_le`,
  `Papers.arxiv_2505_03614.norm_algoY_sub_sq_le`,
  `Papers.arxiv_2505_03614.norm_algoX_succ_sub_sq_le`,
  `Papers.arxiv_2505_03614.bddAbove_norm_algoX_sub`,
  `Papers.arxiv_2505_03614.exists_norm_algoX_sub_le`,
  `Papers.arxiv_2505_03614.exists_norm_algoX_le`,
  `Papers.arxiv_2505_03614.exists_norm_algoY_le`,
  `Papers.arxiv_2505_03614.exists_norm_algoW_le`,
  `Papers.arxiv_2505_03614.isBounded_range_algoX`,
  `Papers.arxiv_2505_03614.isBounded_range_algoW`,
  `Papers.arxiv_2505_03614.isBounded_range_algoY`: Lemma 3.2 geometry, one-step
  estimates, and iterate boundedness.
- `Papers.arxiv_2505_03614.algoPhi`, `Papers.arxiv_2505_03614.algoV`,
  `Papers.arxiv_2505_03614.algoXi`, `Papers.arxiv_2505_03614.tendsto_algoPhi_zero`,
  `Papers.arxiv_2505_03614.norm_algoX_succ_sub_sq_le_sub_xi_add_phi`,
  `Papers.arxiv_2505_03614.eventually_algoXi_nonneg`,
  `Papers.arxiv_2505_03614.norm_algoX_succ_sub_sq_le_one_sub_add_mul_V_of_algoQ_nonneg`,
  `Papers.arxiv_2505_03614.eventually_norm_algoX_succ_sub_sq_le_one_sub_add_mul_V`,
  `Papers.arxiv_2505_03614.eventually_norm_algoX_succ_sub_sq_le_summable_add`,
  `Papers.arxiv_2505_03614.summable_one_sub_mul_algoStepSize_mul_gamma`,
  `exists_norm_algoX_succ_sub_sq_gt_strg1_zero_real`: Lemma 3.3 and Erratum 6 counterexample.

## Source correspondence

Anchored to `subgrad-extragrad-cg-draft1.tex` (`arXiv:2505.03614v1`):

- Section 3 (, line 345), Assumption 1 (lines 347–357), and Algorithm 1
  (, lines 359–389, equations `\eqref{T0}`, `\eqref{M22}`, `\eqref{lam}`):
  `Papers.arxiv_2505_03614.algoState`, `Papers.arxiv_2505_03614.algoX`,
  `Papers.arxiv_2505_03614.algoDir`, `Papers.arxiv_2505_03614.algoStepSize`,
  `Papers.arxiv_2505_03614.algoTheta`, `Papers.arxiv_2505_03614.algoW`,
  `Papers.arxiv_2505_03614.segmHalfSpace`, `Papers.arxiv_2505_03614.algoY`,
  `Papers.arxiv_2505_03614.printedHalfSpace`, `Papers.arxiv_2505_03614.printedAlgoState`,
  `Papers.arxiv_2505_03614.printedAlgoX`, `Papers.arxiv_2505_03614.printedAlgoDir`,
  `Papers.arxiv_2505_03614.printedAlgoStepSize`.
- Lemma 3.1 (lines 392–403): `Papers.arxiv_2505_03614.antitone_algoStepSize`,
  `Papers.arxiv_2505_03614.min_div_le_algoStepSize`, `Papers.arxiv_2505_03614.algoStepSize_pos`,
  `Papers.arxiv_2505_03614.div_le_algoStepSize_of_le`,
  `Papers.arxiv_2505_03614.exists_pos_tendsto_algoStepSize`.
- Lemma 3.2 (, lines 406–489, equations `\eqref{T}`–`\eqref{T7}`):
  `Papers.arxiv_2505_03614.algoQ`, `Papers.arxiv_2505_03614.tendsto_algoQ`,
  `Papers.arxiv_2505_03614.norm_algoY_sub_sq_le_inner`,
  `Papers.arxiv_2505_03614.two_inner_algoY_sub_algoW_le`,
  `Papers.arxiv_2505_03614.norm_algoY_sub_sq_le`,
  `Papers.arxiv_2505_03614.norm_algoX_succ_sub_sq_le`,
  `Papers.arxiv_2505_03614.bddAbove_norm_algoX_sub`,
  `Papers.arxiv_2505_03614.isBounded_range_algoX`,
  `Papers.arxiv_2505_03614.isBounded_range_algoW`,
  `Papers.arxiv_2505_03614.isBounded_range_algoY`.
- Lemma 3.3 (, lines 491–527, equations `\eqref{strg2}`–`\eqref{p9}`):
  `Papers.arxiv_2505_03614.algoPhi`, `Papers.arxiv_2505_03614.algoV`,
  `Papers.arxiv_2505_03614.algoXi`, `Papers.arxiv_2505_03614.tendsto_algoPhi_zero`,
  `Papers.arxiv_2505_03614.norm_algoX_succ_sub_sq_le_sub_xi_add_phi`,
  `Papers.arxiv_2505_03614.norm_algoX_succ_sub_sq_le_one_sub_add_mul_V_of_algoQ_nonneg`,
  `Papers.arxiv_2505_03614.eventually_norm_algoX_succ_sub_sq_le_one_sub_add_mul_V`,
  `Papers.arxiv_2505_03614.eventually_norm_algoX_succ_sub_sq_le_summable_add`,
  `Papers.arxiv_2505_03614.summable_one_sub_mul_algoStepSize_mul_gamma`.

## Formalization Notes

1. **Algorithm 1, Step 2 (, lines 369–371)**: the printed half-space
   $T_j := \{z \in H \mid \langle x_j - \lambda_j B(w_j) - y_j, z - y_j \rangle \ge 0\}$ is
   circular in $y_j = P_{T_j}(x_j - \lambda_j B(w_j))$ and collapses to
   $y_j = x_j - \lambda_j B(w_j)$ unconditionally (`eq_of_eq_nearestPointProj_printedHalfSpace`),
   causing non-convergence on $C = [0, \infty) \subseteq \mathbb{R}$ with $B \equiv 1$
   (`not_tendsto_printedAlgoX_const_one_real`). Repaired to the subgradient extragradient
   half-space `Papers.arxiv_2505_03614.segmHalfSpace`.
2. **Lemma 3.1 (lines 394, 400–402)**: prints $\lambda_j \ge \mu / L$ unconditionally without
   assuming $\lambda_0 \ge \mu / L$ (`exists_algoStepSize_lt_div_real`). Repaired to
   $\min\{\mu / L, \lambda_0\} \le \lambda_j$ (`min_div_le_algoStepSize`) and
   $\mu / L \le \lambda_j$ under $\mu / L \le \lambda_0$ (`div_le_algoStepSize_of_le`).
3. **Lemma 3.3 (, lines 491–527) and Lemma 3.2 (lines 465–488)**: `\eqref{strg1}`
   omits the threshold $j \ge \bar N$ where $q_j \ge 0$, failing at $j = 0$ when $q_0 < 0$
   (`exists_norm_algoX_succ_sub_sq_gt_strg1_zero_real`), and boundedness of
   $(\lambda_j / \alpha_j) \Gamma_j$ is not implied by Assumption 1($A_4$). Repaired via
   `eventually_norm_algoX_succ_sub_sq_le_one_sub_add_mul_V` and the additive-perturbation
   variant `eventually_norm_algoX_succ_sub_sq_le_summable_add`.
-/

@[expose] public section

namespace Papers.arxiv_2505_03614

open Filter Finset Set Topology

/-! ### 1. Algorithm 1 definition and basic recurrence API -/

section AlgorithmDef

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Coupled state sequence $(x_j, d_j, \lambda_j)$ for the self-adaptive subgradient
extragradient conjugate-gradient algorithm. -/
noncomputable def algoState (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ)
    (α Γ : ℕ → ℝ) (x₀ ρ : H) : ℕ → H × H × ℝ
  | 0 => (x₀, -B x₀, lam₀)
  | j + 1 =>
    let st := algoState C B μ ψ lam₀ α Γ x₀ ρ j
    let xj := st.1; let dj := st.2.1; let lj := st.2.2
    let dj1 := -B xj + (Γ j / max ‖dj‖ ψ) • dj
    let wj := Metric.nearestPointProj C (xj + lj • dj1)
    let yj := Metric.nearestPointProj (halfSpace (xj + lj • dj1 - wj) wj) (xj - lj • B wj)
    (α j • ρ + (1 - α j) • yj, dj1,
      @ite ℝ (B wj - B xj ≠ 0) (Classical.propDecidable _)
        (min (μ * ‖wj - xj‖ / ‖B wj - B xj‖) lj) lj)

/-- Main iterate sequence $x_j$ generated by the self-adaptive subgradient extragradient
conjugate-gradient algorithm. -/
noncomputable def algoX (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ) (x₀ ρ : H)
    (j : ℕ) : H := (algoState C B μ ψ lam₀ α Γ x₀ ρ j).1

/-- Conjugate-gradient search direction sequence $d_j$ generated by the algorithm. -/
noncomputable def algoDir (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ) (x₀ ρ : H)
    (j : ℕ) : H := (algoState C B μ ψ lam₀ α Γ x₀ ρ j).2.1

/-- Self-adaptive step-size sequence $\lambda_j$ generated by the algorithm. -/
noncomputable def algoStepSize (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ)
    (x₀ ρ : H) (j : ℕ) : ℝ := (algoState C B μ ψ lam₀ α Γ x₀ ρ j).2.2

/-- Safeguarded conjugate-gradient scalar coefficient
$\Theta_j = \Gamma_j / \max\{\|d_j\|, \psi\}$. -/
noncomputable def algoTheta (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ)
    (x₀ ρ : H) (j : ℕ) : ℝ := Γ j / max ‖algoDir C B μ ψ lam₀ α Γ x₀ ρ j‖ ψ

/-- Definitional formula for `Papers.arxiv_2505_03614.algoTheta`. -/
lemma algoTheta_def (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ) (x₀ ρ : H) :
    algoTheta C B μ ψ lam₀ α Γ x₀ ρ =
      fun j ↦ Γ j / max ‖algoDir C B μ ψ lam₀ α Γ x₀ ρ j‖ ψ := rfl

/-- Pointwise formula for `Papers.arxiv_2505_03614.algoTheta`. -/
lemma algoTheta_eq (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ) (x₀ ρ : H) (j : ℕ) :
    algoTheta C B μ ψ lam₀ α Γ x₀ ρ j = Γ j / max ‖algoDir C B μ ψ lam₀ α Γ x₀ ρ j‖ ψ := rfl

/-- Predictor point $w_j = P_C(x_j + \lambda_j d_{j+1})$ generated by the algorithm. -/
noncomputable def algoW (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ)
    (x₀ ρ : H) (j : ℕ) : H :=
  Metric.nearestPointProj C (algoX C B μ ψ lam₀ α Γ x₀ ρ j +
    algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j • algoDir C B μ ψ lam₀ α Γ x₀ ρ (j + 1))

/-- Definitional formula for `Papers.arxiv_2505_03614.algoW`. -/
lemma algoW_def (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ) (x₀ ρ : H) :
    algoW C B μ ψ lam₀ α Γ x₀ ρ = fun j ↦ Metric.nearestPointProj C
      (algoX C B μ ψ lam₀ α Γ x₀ ρ j +
        algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j • algoDir C B μ ψ lam₀ α Γ x₀ ρ (j + 1)) := rfl

/-- Pointwise formula for `Papers.arxiv_2505_03614.algoW`. -/
lemma algoW_eq (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ) (x₀ ρ : H) (j : ℕ) :
    algoW C B μ ψ lam₀ α Γ x₀ ρ j = Metric.nearestPointProj C
      (algoX C B μ ψ lam₀ α Γ x₀ ρ j +
        algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j • algoDir C B μ ψ lam₀ α Γ x₀ ρ (j + 1)) := rfl

/-- Subgradient half-space
$T_j = \{z \in H \mid \langle x_j + \lambda_j d_{j+1} - w_j, z - w_j \rangle \le 0\}$. -/
noncomputable def segmHalfSpace (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ)
    (α Γ : ℕ → ℝ) (x₀ ρ : H) (j : ℕ) : Set H :=
  halfSpace (algoX C B μ ψ lam₀ α Γ x₀ ρ j +
    algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j • algoDir C B μ ψ lam₀ α Γ x₀ ρ (j + 1) -
    algoW C B μ ψ lam₀ α Γ x₀ ρ j) (algoW C B μ ψ lam₀ α Γ x₀ ρ j)

/-- Definitional formula for `Papers.arxiv_2505_03614.segmHalfSpace`. -/
lemma segmHalfSpace_def (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ) (x₀ ρ : H) :
    segmHalfSpace C B μ ψ lam₀ α Γ x₀ ρ = fun j ↦ halfSpace
      (algoX C B μ ψ lam₀ α Γ x₀ ρ j +
        algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j • algoDir C B μ ψ lam₀ α Γ x₀ ρ (j + 1) -
        algoW C B μ ψ lam₀ α Γ x₀ ρ j) (algoW C B μ ψ lam₀ α Γ x₀ ρ j) := rfl

/-- Pointwise half-space formula for `Papers.arxiv_2505_03614.segmHalfSpace`. -/
lemma segmHalfSpace_eq (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ) (x₀ ρ : H) (j : ℕ) :
    segmHalfSpace C B μ ψ lam₀ α Γ x₀ ρ j = halfSpace
      (algoX C B μ ψ lam₀ α Γ x₀ ρ j +
        algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j • algoDir C B μ ψ lam₀ α Γ x₀ ρ (j + 1) -
        algoW C B μ ψ lam₀ α Γ x₀ ρ j) (algoW C B μ ψ lam₀ α Γ x₀ ρ j) := rfl

/-- Pointwise membership characterization of `Papers.arxiv_2505_03614.segmHalfSpace`. -/
@[simp, grind =]
lemma mem_segmHalfSpace_iff {C : Set H} {B : H → H} {μ ψ lam₀ : ℝ} {α Γ : ℕ → ℝ}
    {x₀ ρ : H} {j : ℕ} {z : H} :
    z ∈ segmHalfSpace C B μ ψ lam₀ α Γ x₀ ρ j ↔ inner ℝ (algoX C B μ ψ lam₀ α Γ x₀ ρ j +
      algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j • algoDir C B μ ψ lam₀ α Γ x₀ ρ (j + 1) -
      algoW C B μ ψ lam₀ α Γ x₀ ρ j) (z - algoW C B μ ψ lam₀ α Γ x₀ ρ j) ≤ 0 := by
  rw [segmHalfSpace_eq, mem_halfSpace_iff]

/-- Extragradient projection point $y_j = P_{T_j}(x_j - \lambda_j B(w_j))$. -/
noncomputable def algoY (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ)
    (x₀ ρ : H) (j : ℕ) : H :=
  Metric.nearestPointProj (segmHalfSpace C B μ ψ lam₀ α Γ x₀ ρ j)
    (algoX C B μ ψ lam₀ α Γ x₀ ρ j -
      algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j • B (algoW C B μ ψ lam₀ α Γ x₀ ρ j))

/-- Definitional formula for `Papers.arxiv_2505_03614.algoY`. -/
lemma algoY_def (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ) (x₀ ρ : H) :
    algoY C B μ ψ lam₀ α Γ x₀ ρ = fun j ↦
      Metric.nearestPointProj (segmHalfSpace C B μ ψ lam₀ α Γ x₀ ρ j)
        (algoX C B μ ψ lam₀ α Γ x₀ ρ j -
          algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j • B (algoW C B μ ψ lam₀ α Γ x₀ ρ j)) := rfl

/-- Pointwise projection formula for `Papers.arxiv_2505_03614.algoY`. -/
lemma algoY_eq (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ) (x₀ ρ : H) (j : ℕ) :
    algoY C B μ ψ lam₀ α Γ x₀ ρ j =
      Metric.nearestPointProj (segmHalfSpace C B μ ψ lam₀ α Γ x₀ ρ j)
        (algoX C B μ ψ lam₀ α Γ x₀ ρ j -
          algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j • B (algoW C B μ ψ lam₀ α Γ x₀ ρ j)) := rfl

/-- Initial iterate $x_0$. -/
@[simp, grind =]
lemma algoX_zero (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ) (x₀ ρ : H) :
    algoX C B μ ψ lam₀ α Γ x₀ ρ 0 = x₀ := rfl

/-- Initial conjugate-gradient direction $d_0 = -B(x_0)$. -/
@[simp, grind =]
lemma algoDir_zero (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ) (x₀ ρ : H) :
    algoDir C B μ ψ lam₀ α Γ x₀ ρ 0 = -B x₀ := rfl

/-- Initial step size $\lambda_0$. -/
@[simp, grind =]
lemma algoStepSize_zero (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ) (x₀ ρ : H) :
    algoStepSize C B μ ψ lam₀ α Γ x₀ ρ 0 = lam₀ := rfl

/-- Recursive update for the conjugate-gradient direction $d_{j+1}$. -/
@[simp, grind =]
lemma algoDir_succ (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ) (x₀ ρ : H) (j : ℕ) :
    algoDir C B μ ψ lam₀ α Γ x₀ ρ (j + 1) = -B (algoX C B μ ψ lam₀ α Γ x₀ ρ j) +
      algoTheta C B μ ψ lam₀ α Γ x₀ ρ j • algoDir C B μ ψ lam₀ α Γ x₀ ρ j := rfl

/-- Recursive update for the main iterate $x_{j+1}$. -/
@[simp, grind =]
lemma algoX_succ (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ) (x₀ ρ : H) (j : ℕ) :
    algoX C B μ ψ lam₀ α Γ x₀ ρ (j + 1) =
      α j • ρ + (1 - α j) • algoY C B μ ψ lam₀ α Γ x₀ ρ j := rfl

/-- Stepwise definitional equation for `Papers.arxiv_2505_03614.algoX`. -/
lemma algoX_def (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ) (x₀ ρ : H) (j : ℕ) :
    algoX C B μ ψ lam₀ α Γ x₀ ρ j = match j with
      | 0 => x₀
      | m + 1 => α m • ρ + (1 - α m) • algoY C B μ ψ lam₀ α Γ x₀ ρ m := by
  cases j <;> rfl

/-- Stepwise definitional equation for `Papers.arxiv_2505_03614.algoDir`. -/
lemma algoDir_def (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ) (x₀ ρ : H) (j : ℕ) :
    algoDir C B μ ψ lam₀ α Γ x₀ ρ j = match j with
      | 0 => -B x₀
      | m + 1 => -B (algoX C B μ ψ lam₀ α Γ x₀ ρ m) +
          algoTheta C B μ ψ lam₀ α Γ x₀ ρ m • algoDir C B μ ψ lam₀ α Γ x₀ ρ m := by
  cases j <;> rfl

/-- Recursive update for the self-adaptive step size $\lambda_{j+1}$. -/
lemma algoStepSize_succ (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ) (x₀ ρ : H) (j : ℕ) :
    algoStepSize C B μ ψ lam₀ α Γ x₀ ρ (j + 1) =
      @ite ℝ (B (algoW C B μ ψ lam₀ α Γ x₀ ρ j) - B (algoX C B μ ψ lam₀ α Γ x₀ ρ j) ≠ 0)
        (Classical.propDecidable _)
        (min (μ * ‖algoW C B μ ψ lam₀ α Γ x₀ ρ j - algoX C B μ ψ lam₀ α Γ x₀ ρ j‖ /
          ‖B (algoW C B μ ψ lam₀ α Γ x₀ ρ j) - B (algoX C B μ ψ lam₀ α Γ x₀ ρ j)‖)
          (algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j))
        (algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j) := rfl

/-- Stepwise definitional equation for `Papers.arxiv_2505_03614.algoStepSize`. -/
lemma algoStepSize_def (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ) (x₀ ρ : H) (j : ℕ) :
    algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j = match j with
      | 0 => lam₀
      | m + 1 =>
        @ite ℝ (B (algoW C B μ ψ lam₀ α Γ x₀ ρ m) - B (algoX C B μ ψ lam₀ α Γ x₀ ρ m) ≠ 0)
          (Classical.propDecidable _)
          (min (μ * ‖algoW C B μ ψ lam₀ α Γ x₀ ρ m - algoX C B μ ψ lam₀ α Γ x₀ ρ m‖ /
            ‖B (algoW C B μ ψ lam₀ α Γ x₀ ρ m) - B (algoX C B μ ψ lam₀ α Γ x₀ ρ m)‖)
            (algoStepSize C B μ ψ lam₀ α Γ x₀ ρ m))
          (algoStepSize C B μ ψ lam₀ α Γ x₀ ρ m) := by
  cases j <;> rfl

/-- Branch formula for $\lambda_{j+1}$ when $B(w_j) - B(x_j) \ne 0$. -/
lemma algoStepSize_succ_of_ne (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ)
    (x₀ ρ : H) {j : ℕ}
    (hne : B (algoW C B μ ψ lam₀ α Γ x₀ ρ j) - B (algoX C B μ ψ lam₀ α Γ x₀ ρ j) ≠ 0) :
    algoStepSize C B μ ψ lam₀ α Γ x₀ ρ (j + 1) =
      min (μ * ‖algoW C B μ ψ lam₀ α Γ x₀ ρ j - algoX C B μ ψ lam₀ α Γ x₀ ρ j‖ /
        ‖B (algoW C B μ ψ lam₀ α Γ x₀ ρ j) - B (algoX C B μ ψ lam₀ α Γ x₀ ρ j)‖)
        (algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j) := by
  rw [algoStepSize_succ]; split_ifs; rfl

/-- Branch formula for $\lambda_{j+1}$ when $B(w_j) - B(x_j) = 0$. -/
lemma algoStepSize_succ_of_eq (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ)
    (x₀ ρ : H) {j : ℕ}
    (heq : B (algoW C B μ ψ lam₀ α Γ x₀ ρ j) - B (algoX C B μ ψ lam₀ α Γ x₀ ρ j) = 0) :
    algoStepSize C B μ ψ lam₀ α Γ x₀ ρ (j + 1) = algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j := by
  rw [algoStepSize_succ]; split_ifs with h <;> first | exact absurd heq h | rfl

/-- Nonnegativity of $\Theta_j$ when $\Gamma_j \ge 0$ and $\psi > 0$. -/
lemma algoTheta_nonneg (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ) (x₀ ρ : H)
    {j : ℕ} (hΓ : 0 ≤ Γ j) (hψ : 0 < ψ) :
    0 ≤ algoTheta C B μ ψ lam₀ α Γ x₀ ρ j := by
  rw [algoTheta_eq]; exact div_nonneg hΓ (le_trans hψ.le (le_max_right _ _))

/-- Safeguard bound $\Theta_j \|d_j\| \le \Gamma_j$ when $\Gamma_j \ge 0$ and $\psi > 0$. -/
lemma algoTheta_mul_norm_algoDir_le (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ)
    (x₀ ρ : H) {j : ℕ} (hΓ : 0 ≤ Γ j) (hψ : 0 < ψ) :
    algoTheta C B μ ψ lam₀ α Γ x₀ ρ j * ‖algoDir C B μ ψ lam₀ α Γ x₀ ρ j‖ ≤ Γ j := by
  rw [algoTheta_eq]
  have hmax_pos : 0 < max ‖algoDir C B μ ψ lam₀ α Γ x₀ ρ j‖ ψ :=
    lt_of_lt_of_le hψ (le_max_right _ _)
  rw [div_mul_eq_mul_div, div_le_iff₀ hmax_pos]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) hΓ

/-- Nonnegativity of $\lambda_j$ whenever $\mu \ge 0$ and $\lambda_0 \ge 0$. -/
lemma algoStepSize_nonneg (C : Set H) (B : H → H) {μ : ℝ} (hμ : 0 ≤ μ) (ψ : ℝ)
    {lam₀ : ℝ} (hlam₀ : 0 ≤ lam₀) (α Γ : ℕ → ℝ) (x₀ ρ : H) :
    ∀ j : ℕ, 0 ≤ algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j
  | 0 => by simpa [algoStepSize_zero] using hlam₀
  | j + 1 => by
    have ih := algoStepSize_nonneg C B hμ ψ hlam₀ α Γ x₀ ρ j
    rw [algoStepSize_succ]; split_ifs
    · exact le_min (div_nonneg (mul_nonneg hμ (norm_nonneg _)) (norm_nonneg _)) ih
    · exact ih

end AlgorithmDef

/-! ### 2. Counterexample for the printed half-space formula -/

section PrintedHalfSpaceCounterexample

section PrintedHalfSpaceDef

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The printed half-space $\{z \in H \mid 0 \le \langle u - y, z - y \rangle\}$ anchored at
`y` with normal `u - y`. -/
def printedHalfSpace (u y : H) : Set H := {z : H | 0 ≤ inner ℝ (u - y) (z - y)}

/-- Definitional set-builder formula for `Papers.arxiv_2505_03614.printedHalfSpace`. -/
lemma printedHalfSpace_def (u y : H) :
    printedHalfSpace u y = {z : H | 0 ≤ inner ℝ (u - y) (z - y)} := rfl

/-- Pointwise membership characterization of `Papers.arxiv_2505_03614.printedHalfSpace`. -/
@[simp, grind =]
lemma mem_printedHalfSpace_iff {u y z : H} :
    z ∈ printedHalfSpace u y ↔ 0 ≤ inner ℝ (u - y) (z - y) := Iff.rfl

/-- The query point `u` always belongs to `printedHalfSpace u y`. -/
theorem self_mem_printedHalfSpace (u y : H) : u ∈ printedHalfSpace u y := by
  rw [mem_printedHalfSpace_iff, real_inner_self_eq_norm_sq]; exact sq_nonneg _

/-- Any fixed point `y = Metric.nearestPointProj (printedHalfSpace u y) u` must equal `u`. -/
theorem eq_of_eq_nearestPointProj_printedHalfSpace {u y : H}
    (hy : y = Metric.nearestPointProj (printedHalfSpace u y) u) : y = u := by
  rw [nearestPointProj_eq_self_of_mem (self_mem_printedHalfSpace u y)] at hy; exact hy

/-- Coupled state sequence $(x_j, d_j, \lambda_j)$ generated by the variant using
$y_j = x_j - \lambda_j B(w_j)$ forced by the printed half-space definition. -/
noncomputable def printedAlgoState (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ)
    (α Γ : ℕ → ℝ) (x₀ ρ : H) : ℕ → H × H × ℝ
  | 0 => (x₀, -B x₀, lam₀)
  | j + 1 =>
    let st := printedAlgoState C B μ ψ lam₀ α Γ x₀ ρ j
    let xj := st.1; let dj := st.2.1; let lj := st.2.2
    let dj1 := -B xj + (Γ j / max ‖dj‖ ψ) • dj
    let wj := Metric.nearestPointProj C (xj + lj • dj1)
    (α j • ρ + (1 - α j) • (xj - lj • B wj), dj1,
      @ite ℝ (B wj - B xj ≠ 0) (Classical.propDecidable _)
        (min (μ * ‖wj - xj‖ / ‖B wj - B xj‖) lj) lj)

/-- Main iterate sequence generated by the variant of the algorithm using `y_j = x_j - λ_j B(w_j)`
forced by the printed half-space definition. -/
noncomputable def printedAlgoX (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ)
    (α Γ : ℕ → ℝ) (x₀ ρ : H) (j : ℕ) : H := (printedAlgoState C B μ ψ lam₀ α Γ x₀ ρ j).1

/-- Conjugate-gradient search direction sequence generated alongside `printedAlgoX`. -/
noncomputable def printedAlgoDir (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ)
    (α Γ : ℕ → ℝ) (x₀ ρ : H) (j : ℕ) : H := (printedAlgoState C B μ ψ lam₀ α Γ x₀ ρ j).2.1

/-- Self-adaptive step-size sequence generated alongside `printedAlgoX`. -/
noncomputable def printedAlgoStepSize (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ)
    (α Γ : ℕ → ℝ) (x₀ ρ : H) (j : ℕ) : ℝ := (printedAlgoState C B μ ψ lam₀ α Γ x₀ ρ j).2.2

/-- Initial iterate of `Papers.arxiv_2505_03614.printedAlgoX`. -/
@[simp, grind =]
lemma printedAlgoX_zero (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ) (x₀ ρ : H) :
    printedAlgoX C B μ ψ lam₀ α Γ x₀ ρ 0 = x₀ := rfl

/-- Initial direction of `Papers.arxiv_2505_03614.printedAlgoDir`. -/
@[simp, grind =]
lemma printedAlgoDir_zero (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ) (x₀ ρ : H) :
    printedAlgoDir C B μ ψ lam₀ α Γ x₀ ρ 0 = -B x₀ := rfl

/-- Initial step size of `Papers.arxiv_2505_03614.printedAlgoStepSize`. -/
@[simp, grind =]
lemma printedAlgoStepSize_zero (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ) (x₀ ρ : H) :
    printedAlgoStepSize C B μ ψ lam₀ α Γ x₀ ρ 0 = lam₀ := rfl

/-- Recursive direction update for `Papers.arxiv_2505_03614.printedAlgoDir`. -/
@[simp, grind =]
lemma printedAlgoDir_succ (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ) (x₀ ρ : H) (j : ℕ) :
    printedAlgoDir C B μ ψ lam₀ α Γ x₀ ρ (j + 1) = -B (printedAlgoX C B μ ψ lam₀ α Γ x₀ ρ j) +
      (Γ j / max ‖printedAlgoDir C B μ ψ lam₀ α Γ x₀ ρ j‖ ψ) •
        printedAlgoDir C B μ ψ lam₀ α Γ x₀ ρ j := rfl

/-- Recursive iterate update for `Papers.arxiv_2505_03614.printedAlgoX` using
$y_j = x_j - \lambda_j B(w_j)$ with $w_j = P_C(x_j + \lambda_j d_{j+1})$. -/
@[simp, grind =]
lemma printedAlgoX_succ (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ) (x₀ ρ : H) (j : ℕ) :
    printedAlgoX C B μ ψ lam₀ α Γ x₀ ρ (j + 1) =
      α j • ρ + (1 - α j) • (printedAlgoX C B μ ψ lam₀ α Γ x₀ ρ j -
        printedAlgoStepSize C B μ ψ lam₀ α Γ x₀ ρ j •
          B (Metric.nearestPointProj C (printedAlgoX C B μ ψ lam₀ α Γ x₀ ρ j +
            printedAlgoStepSize C B μ ψ lam₀ α Γ x₀ ρ j •
              printedAlgoDir C B μ ψ lam₀ α Γ x₀ ρ (j + 1)))) := rfl

/-- Stepwise definitional equation for `Papers.arxiv_2505_03614.printedAlgoX`. -/
lemma printedAlgoX_def (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ) (x₀ ρ : H) (j : ℕ) :
    printedAlgoX C B μ ψ lam₀ α Γ x₀ ρ j = match j with
      | 0 => x₀
      | m + 1 => α m • ρ + (1 - α m) • (printedAlgoX C B μ ψ lam₀ α Γ x₀ ρ m -
          printedAlgoStepSize C B μ ψ lam₀ α Γ x₀ ρ m •
            B (Metric.nearestPointProj C (printedAlgoX C B μ ψ lam₀ α Γ x₀ ρ m +
              printedAlgoStepSize C B μ ψ lam₀ α Γ x₀ ρ m •
                printedAlgoDir C B μ ψ lam₀ α Γ x₀ ρ (m + 1)))) := by
  cases j <;> rfl

/-- Recursive step-size update for `Papers.arxiv_2505_03614.printedAlgoStepSize`. -/
lemma printedAlgoStepSize_succ (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ)
    (x₀ ρ : H) (j : ℕ) :
    printedAlgoStepSize C B μ ψ lam₀ α Γ x₀ ρ (j + 1) =
      @ite ℝ (B (Metric.nearestPointProj C (printedAlgoX C B μ ψ lam₀ α Γ x₀ ρ j +
          printedAlgoStepSize C B μ ψ lam₀ α Γ x₀ ρ j •
            printedAlgoDir C B μ ψ lam₀ α Γ x₀ ρ (j + 1))) -
          B (printedAlgoX C B μ ψ lam₀ α Γ x₀ ρ j) ≠ 0) (Classical.propDecidable _)
        (min (μ * ‖Metric.nearestPointProj C (printedAlgoX C B μ ψ lam₀ α Γ x₀ ρ j +
            printedAlgoStepSize C B μ ψ lam₀ α Γ x₀ ρ j •
              printedAlgoDir C B μ ψ lam₀ α Γ x₀ ρ (j + 1)) -
            printedAlgoX C B μ ψ lam₀ α Γ x₀ ρ j‖ /
          ‖B (Metric.nearestPointProj C (printedAlgoX C B μ ψ lam₀ α Γ x₀ ρ j +
            printedAlgoStepSize C B μ ψ lam₀ α Γ x₀ ρ j •
              printedAlgoDir C B μ ψ lam₀ α Γ x₀ ρ (j + 1))) -
            B (printedAlgoX C B μ ψ lam₀ α Γ x₀ ρ j)‖)
          (printedAlgoStepSize C B μ ψ lam₀ α Γ x₀ ρ j))
        (printedAlgoStepSize C B μ ψ lam₀ α Γ x₀ ρ j) := rfl

end PrintedHalfSpaceDef

private lemma harm_alpha_prop :
    let α : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 2)
    (∀ j, α j ∈ Set.Ioo 0 1) ∧
      Tendsto (fun n ↦ ∑ j ∈ range n, α j) atTop atTop ∧ Tendsto α atTop (𝓝 0) := by
  intro α
  have hmem : ∀ j, α j ∈ Set.Ioo 0 1 := fun j ↦ ⟨by dsimp only [α]; positivity, by
    dsimp only [α]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) j]⟩
  have hdiv : Tendsto (fun n ↦ ∑ j ∈ range n, α j) atTop atTop := by
    have hnsum : ¬ Summable α := by
      have heq : α = fun j ↦ (((j + 2 : ℕ) : ℝ))⁻¹ := by
        ext j; simp only [α, one_div, Nat.cast_add, Nat.cast_ofNat]
      rw [heq, summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)⁻¹) 2]
      exact Real.not_summable_natCast_inv
    exact (not_summable_iff_tendsto_nat_atTop_of_nonneg fun j ↦ (hmem j).1.le).mp hnsum
  have hlim : Tendsto α atTop (𝓝 0) := by
    have hshift : Tendsto (fun j : ℕ ↦ (1 : ℝ) / (((j + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    refine hshift.congr fun j ↦ ?_
    simp only [α, Nat.cast_add, Nat.cast_one]; ring
  exact ⟨hmem, hdiv, hlim⟩

private lemma vipSet_univ_id_real : vipSet (Set.univ : Set ℝ) id = {0} := by
  ext z
  simp only [mem_vipSet_iff, Set.mem_univ, true_and, Set.mem_singleton_iff, id_eq,
    RCLike.inner_apply, conj_trivial]
  exact ⟨fun h ↦ by linarith [h (z - 1) (Set.mem_univ (z - 1)), h (z + 1) (Set.mem_univ (z + 1))],
    by rintro rfl x; simp⟩

/-- All standing assumptions hold for the constant unit operator `B = fun _ ↦ 1` on
`C = [0, ∞) ⊆ ℝ` with `μ = 1 / 2`, `α j = 1 / (j + 2)`, `Γ = 0`, `ψ = 1`, `λ₀ = 1`, and
`ρ = 0`. -/
theorem printedAlgoX_const_one_real_assumptions :
    let C : Set ℝ := Set.Ici 0; let B : ℝ → ℝ := fun _ ↦ 1; let μ : ℝ := 1 / 2
    let α : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 2); let Γ : ℕ → ℝ := 0
    C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
      vipSet C B = {0} ∧ (vipSet C B).Nonempty ∧
      IsMonotoneOperator B ∧ IsPseudoMonotoneOperator B ∧ LipschitzWith 1 B ∧
      IsSeqWeakContinuousOn C B ∧
      μ ∈ Set.Ioo 0 1 ∧ (∀ j, α j ∈ Set.Ioo 0 1) ∧
      Tendsto (fun n ↦ ∑ j ∈ range n, α j) atTop atTop ∧ Tendsto α atTop (𝓝 0) ∧
      (∀ j, 0 ≤ Γ j) ∧ Summable Γ := by
  intro C B μ α Γ
  have hvip : vipSet C B = {0} := by
    ext z
    simp only [mem_vipSet_iff, Set.mem_Ici, Set.mem_singleton_iff, B, C,
      RCLike.inner_apply, conj_trivial]
    exact ⟨fun ⟨_, hle⟩ ↦ by linarith [hle 0 le_rfl],
      by rintro rfl; exact ⟨le_rfl, fun x hx ↦ by linarith⟩⟩
  have hmono : IsMonotoneOperator B := isMonotoneOperator_iff.mpr fun _ _ ↦ by simp [B]
  have hweak : IsSeqWeakContinuousOn C B := by
    rw [isSeqWeakContinuousOn_iff]; intro _ _ _ _ _; exact tendsto_const_nhds
  obtain ⟨hα_mem, hα_div, hα_lim⟩ := harm_alpha_prop
  refine ⟨⟨0, Set.mem_Ici.mpr le_rfl⟩, isClosed_Ici, convex_Ici 0, hvip, ⟨0, hvip ▸ rfl⟩,
    hmono, IsMonotoneOperator.isPseudoMonotoneOperator hmono,
    (LipschitzWith.const (1 : ℝ)).weaken (by norm_num), hweak,
    ⟨by norm_num, by norm_num⟩, hα_mem, hα_div, hα_lim, fun _ ↦ le_rfl, summable_zero⟩

private lemma exists_norm_le_of_tail_sq {E : Type*} [NormedAddCommGroup E] (f : ℕ → E)
    (N : ℕ) {Bsq : ℝ} (hBsq : 0 ≤ Bsq) (hf : ∀ j ≥ N, ‖f j‖ ^ 2 ≤ Bsq) :
    ∃ M : ℝ, ∀ j : ℕ, ‖f j‖ ≤ M := by
  let R : ℝ := Real.sqrt Bsq
  refine ⟨max R (∑ k ∈ range N, ‖f k‖), fun j ↦ ?_⟩
  by_cases hj : N ≤ j
  · have hsq : ‖f j‖ ^ 2 ≤ R ^ 2 := by rw [Real.sq_sqrt hBsq]; exact hf j hj
    exact le_trans (by nlinarith [norm_nonneg (f j), show (0 : ℝ) ≤ R from Real.sqrt_nonneg _])
      (le_max_left _ _)
  · have hj_lt : j ∈ range N := Finset.mem_range.mpr (Nat.lt_of_not_le hj)
    exact le_trans (Finset.single_le_sum (f := fun k ↦ ‖f k‖) (fun _ _ ↦ norm_nonneg _) hj_lt)
      (le_max_right _ _)

/-- Under `y_j = x_j - λ_j B(w_j)` on `C = [0, ∞) ⊆ ℝ` with `B ≡ 1`, `μ = 1/2`, `ψ = 1`, `λ₀ = 1`,
`α_j = 1 / (j + 2)`, `Γ = 0`, `x₀ = 0`, `ρ = 0`, the generated sequence equals `-j / 2`. -/
theorem printedAlgoX_const_one_real_eq :
    ∀ j : ℕ, printedAlgoX (Set.Ici (0 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) (1 / 2) 1 1
      (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) 0 0 0 j = -(j : ℝ) / 2 := by
  let C : Set ℝ := Set.Ici 0; let B : ℝ → ℝ := fun _ ↦ 1
  let α : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  have hstep : ∀ j : ℕ, printedAlgoStepSize C B (1 / 2) 1 1 α 0 0 0 j = 1 ∧
      printedAlgoX C B (1 / 2) 1 1 α 0 0 0 j = -(j : ℝ) / 2 := fun j ↦ by
    induction j with
    | zero => simp
    | succ k ih =>
      rcases ih with ⟨hl, hx⟩
      refine ⟨by rw [printedAlgoStepSize_succ, ite_eq_right (by simp [B]), hl], ?_⟩
      rw [printedAlgoX_succ, hx, hl]; dsimp only [α, B]; push_cast
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one]
      have hk : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp; ring
  exact fun j ↦ (hstep j).2

/-- Unboundedness of `printedAlgoX` in the counterexample for the printed half-space formula. -/
theorem not_bddAbove_norm_printedAlgoX_const_one_real :
    ¬ BddAbove (Set.range fun j : ℕ ↦
      ‖printedAlgoX (Set.Ici (0 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) (1 / 2) 1 1
        (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) 0 0 0 j‖) := by
  rintro ⟨M, hM⟩; obtain ⟨j, hj⟩ := exists_nat_gt (2 * M); have hle := hM ⟨j, rfl⟩
  dsimp only at hle; rw [printedAlgoX_const_one_real_eq j, Real.norm_eq_abs, abs_div, abs_neg,
    abs_of_nonneg (Nat.cast_nonneg j), abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hle; linarith

/-- Non-convergence of `printedAlgoX` in the counterexample for the printed half-space formula. -/
theorem not_tendsto_printedAlgoX_const_one_real :
    ¬ ∃ z : ℝ, Tendsto
      (printedAlgoX (Set.Ici (0 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) (1 / 2) 1 1
        (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) 0 0 0) atTop (𝓝 z) := by
  rintro ⟨z, hz⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hz.norm).2 (‖z‖ + 1) (by linarith))
  obtain ⟨M, hM⟩ := exists_norm_le_of_tail_sq (printedAlgoX (Set.Ici (0 : ℝ))
      (fun _ : ℝ ↦ (1 : ℝ)) (1 / 2) 1 1 (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) 0 0 0) N
    (sq_nonneg _) (fun j hj ↦ pow_le_pow_left₀ (norm_nonneg _) (hN j hj).le 2)
  exact not_bddAbove_norm_printedAlgoX_const_one_real ⟨M, by rintro _ ⟨j, rfl⟩; exact hM j⟩

end PrintedHalfSpaceCounterexample

/-! ### 3. Step-size monotonicity, lower bound, and convergence -/

section StepSizeProperties

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The self-adaptive step-size sequence $\lambda_j$ is nonincreasing. -/
theorem antitone_algoStepSize (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ) (x₀ ρ : H) :
    Antitone (algoStepSize C B μ ψ lam₀ α Γ x₀ ρ) := by
  refine antitone_nat_of_succ_le fun j ↦ ?_
  rw [algoStepSize_succ]; split_ifs <;> first | exact min_le_right _ _ | exact le_rfl

/-- Every step size $\lambda_j$ is bounded above by the initial step size $\lambda_0$. -/
theorem algoStepSize_le_init (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ)
    (x₀ ρ : H) (j : ℕ) : algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j ≤ lam₀ := by
  simpa [algoStepSize_zero] using antitone_algoStepSize C B μ ψ lam₀ α Γ x₀ ρ (Nat.zero_le j)

/-- Sharp uniform lower bound $\min\{\mu / L, \lambda_0\} \le \lambda_j$ for all $j$ when
$\mu > 0$ and $B$ is $L$-Lipschitz with $L > 0$. -/
theorem min_div_le_algoStepSize (C : Set H) (B : H → H) {μ : ℝ} (ψ lam₀ : ℝ)
    (hμ : 0 < μ) {L : NNReal} (hL : 0 < L) (hB : LipschitzWith L B)
    (α Γ : ℕ → ℝ) (x₀ ρ : H) :
    ∀ j : ℕ, min (μ / (L : ℝ)) lam₀ ≤ algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j := by
  intro j; induction j with
  | zero => rw [algoStepSize_zero]; exact min_le_right _ _
  | succ k ih =>
    rw [algoStepSize_succ]; split_ifs with hne
    · refine le_min (le_trans (min_le_left _ _) ?_) ih
      have hBw_pos : 0 < ‖B (algoW C B μ ψ lam₀ α Γ x₀ ρ k) -
          B (algoX C B μ ψ lam₀ α Γ x₀ ρ k)‖ := norm_sub_pos_iff.mpr (sub_ne_zero.mp hne)
      have hLip : ‖B (algoW C B μ ψ lam₀ α Γ x₀ ρ k) - B (algoX C B μ ψ lam₀ α Γ x₀ ρ k)‖ ≤
          (L : ℝ) * ‖algoW C B μ ψ lam₀ α Γ x₀ ρ k - algoX C B μ ψ lam₀ α Γ x₀ ρ k‖ := by
        simpa only [dist_eq_norm] using
          hB.dist_le_mul (algoW C B μ ψ lam₀ α Γ x₀ ρ k) (algoX C B μ ψ lam₀ α Γ x₀ ρ k)
      rw [div_le_div_iff₀ (NNReal.coe_pos.mpr hL) hBw_pos]
      calc μ * ‖B (algoW C B μ ψ lam₀ α Γ x₀ ρ k) - B (algoX C B μ ψ lam₀ α Γ x₀ ρ k)‖
          ≤ μ * ((L : ℝ) * ‖algoW C B μ ψ lam₀ α Γ x₀ ρ k - algoX C B μ ψ lam₀ α Γ x₀ ρ k‖) :=
            mul_le_mul_of_nonneg_left hLip hμ.le
        _ = μ * ‖algoW C B μ ψ lam₀ α Γ x₀ ρ k - algoX C B μ ψ lam₀ α Γ x₀ ρ k‖ * (L : ℝ) := by
            ring
    · exact ih

/-- Positivity $\lambda_j > 0$ for all $j$ when $\mu > 0$, $\lambda_0 > 0$, and $B$ is
$L$-Lipschitz with $L > 0$. -/
theorem algoStepSize_pos (C : Set H) (B : H → H) {μ : ℝ} (ψ : ℝ) {lam₀ : ℝ} (hμ : 0 < μ)
    {L : NNReal} (hL : 0 < L) (hlam₀ : 0 < lam₀) (hB : LipschitzWith L B)
    (α Γ : ℕ → ℝ) (x₀ ρ : H) (j : ℕ) :
    0 < algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j :=
  lt_of_lt_of_le (lt_min (div_pos hμ (NNReal.coe_pos.mpr hL)) hlam₀)
    (min_div_le_algoStepSize C B ψ lam₀ hμ hL hB α Γ x₀ ρ j)

/-- Uniform lower bound $\mu / L \le \lambda_j$ when $\mu > 0$, $B$ is $L$-Lipschitz with
$L > 0$, and $\mu / L \le \lambda_0$. -/
theorem div_le_algoStepSize_of_le (C : Set H) (B : H → H) {μ : ℝ} (ψ : ℝ) {lam₀ : ℝ}
    (hμ : 0 < μ) {L : NNReal} (hL : 0 < L) (hB : LipschitzWith L B)
    (hle : μ / (L : ℝ) ≤ lam₀) (α Γ : ℕ → ℝ) (x₀ ρ : H) (j : ℕ) :
    μ / (L : ℝ) ≤ algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j :=
  le_trans (min_eq_left hle).ge (min_div_le_algoStepSize C B ψ lam₀ hμ hL hB α Γ x₀ ρ j)

/-- Convergence of the step-size sequence $\{\lambda_j\}$ to a strictly positive limit
$\lambda \ge \min\{\mu / L, \lambda_0\}$. -/
theorem exists_pos_tendsto_algoStepSize (C : Set H) (B : H → H) {μ : ℝ} (ψ : ℝ) {lam₀ : ℝ}
    (hμ : 0 < μ) {L : NNReal} (hL : 0 < L) (hlam₀ : 0 < lam₀) (hB : LipschitzWith L B)
    (α Γ : ℕ → ℝ) (x₀ ρ : H) :
    ∃ lam : ℝ, min (μ / (L : ℝ)) lam₀ ≤ lam ∧ 0 < lam ∧
      Tendsto (algoStepSize C B μ ψ lam₀ α Γ x₀ ρ) atTop (𝓝 lam) := by
  let lam : ℝ := ⨅ j : ℕ, algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j
  have hge : min (μ / (L : ℝ)) lam₀ ≤ lam :=
    le_ciInf fun j ↦ min_div_le_algoStepSize C B ψ lam₀ hμ hL hB α Γ x₀ ρ j
  exact ⟨lam, hge, lt_of_lt_of_le (lt_min (div_pos hμ (NNReal.coe_pos.mpr hL)) hlam₀) hge,
    tendsto_atTop_ciInf (antitone_algoStepSize C B μ ψ lam₀ α Γ x₀ ρ) ⟨min (μ / (L : ℝ)) lam₀,
      by rintro _ ⟨j, rfl⟩; exact min_div_le_algoStepSize C B ψ lam₀ hμ hL hB α Γ x₀ ρ j⟩⟩

/-- Lipschitz-free step-size inequality
$\|B(w_j) - B(x_j)\| \le (\mu / \lambda_{j+1}) \|w_j - x_j\|$ whenever $\mu \ge 0$ and
$\lambda_{j+1} > 0$. -/
theorem norm_sub_apply_le_div_algoStepSize_succ_of_pos (C : Set H) (B : H → H) {μ : ℝ}
    (hμ : 0 ≤ μ) (ψ lam₀ : ℝ) (α Γ : ℕ → ℝ) (x₀ ρ : H) {j : ℕ}
    (hpos : 0 < algoStepSize C B μ ψ lam₀ α Γ x₀ ρ (j + 1)) :
    ‖B (algoW C B μ ψ lam₀ α Γ x₀ ρ j) - B (algoX C B μ ψ lam₀ α Γ x₀ ρ j)‖ ≤
      (μ / algoStepSize C B μ ψ lam₀ α Γ x₀ ρ (j + 1)) *
        ‖algoW C B μ ψ lam₀ α Γ x₀ ρ j - algoX C B μ ψ lam₀ α Γ x₀ ρ j‖ := by
  by_cases hne : B (algoW C B μ ψ lam₀ α Γ x₀ ρ j) - B (algoX C B μ ψ lam₀ α Γ x₀ ρ j) = 0
  · rw [hne, norm_zero]; exact mul_nonneg (div_nonneg hμ hpos.le) (norm_nonneg _)
  · have hle : algoStepSize C B μ ψ lam₀ α Γ x₀ ρ (j + 1) ≤
        μ * ‖algoW C B μ ψ lam₀ α Γ x₀ ρ j - algoX C B μ ψ lam₀ α Γ x₀ ρ j‖ /
          ‖B (algoW C B μ ψ lam₀ α Γ x₀ ρ j) - B (algoX C B μ ψ lam₀ α Γ x₀ ρ j)‖ := by
      rw [algoStepSize_succ_of_ne C B μ ψ lam₀ α Γ x₀ ρ hne]; exact min_le_left _ _
    rw [le_div_iff₀ (norm_sub_pos_iff.mpr (sub_ne_zero.mp hne))] at hle
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]; linarith

/-- Step-size inequality $\|B(w_j) - B(x_j)\| \le (\mu / \lambda_{j+1}) \|w_j - x_j\|$ under
positive Lipschitz parameters. -/
theorem norm_sub_apply_le_div_algoStepSize_succ (C : Set H) (B : H → H) {μ : ℝ} (ψ : ℝ)
    {lam₀ : ℝ} (hμ : 0 < μ) {L : NNReal} (hL : 0 < L) (hlam₀ : 0 < lam₀)
    (hB : LipschitzWith L B) (α Γ : ℕ → ℝ) (x₀ ρ : H) (j : ℕ) :
    ‖B (algoW C B μ ψ lam₀ α Γ x₀ ρ j) - B (algoX C B μ ψ lam₀ α Γ x₀ ρ j)‖ ≤
      (μ / algoStepSize C B μ ψ lam₀ α Γ x₀ ρ (j + 1)) *
        ‖algoW C B μ ψ lam₀ α Γ x₀ ρ j - algoX C B μ ψ lam₀ α Γ x₀ ρ j‖ :=
  norm_sub_apply_le_div_algoStepSize_succ_of_pos C B hμ.le ψ lam₀ α Γ x₀ ρ
    (algoStepSize_pos C B ψ hμ hL hlam₀ hB α Γ x₀ ρ (j + 1))

/-- Counterexample showing that $\lambda_0 < \mu / L$ can occur when the initial step size is
chosen below $\mu / L$: on `ℝ` with `C = Set.univ`, `B = id` (`LipschitzWith 1`), `L = 1`,
`μ = 1 / 2`, and `λ₀ = 1 / 4`, all standing assumptions hold while `algoStepSize ... 0 < μ / L`. -/
theorem exists_algoStepSize_lt_div_real :
    let C : Set ℝ := Set.univ; let B : ℝ → ℝ := id; let L : NNReal := 1; let μ : ℝ := 1 / 2
    let lam₀ : ℝ := 1 / 4; let α : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 2); let Γ : ℕ → ℝ := 0
    C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
      vipSet C B = {0} ∧ (vipSet C B).Nonempty ∧
      IsPseudoMonotoneOperator B ∧ LipschitzWith L B ∧ (0 : NNReal) < L ∧
      μ ∈ Set.Ioo 0 1 ∧ 0 < lam₀ ∧
      algoStepSize C B μ 1 lam₀ α Γ 0 0 0 < μ / (L : ℝ) := by
  intro C B L μ lam₀ α Γ
  have hstrong : IsStronglyMonotoneOperator 1 B :=
    isStronglyMonotoneOperator_iff_on_univ.mpr (GameTheory.isStronglyMonotoneOperatorOn_one_id _)
  refine ⟨⟨0, Set.mem_univ 0⟩, isClosed_univ, convex_univ, vipSet_univ_id_real,
    ⟨0, vipSet_univ_id_real ▸ rfl⟩,
    IsStronglyMonotoneOperator.isPseudoMonotoneOperator hstrong zero_le_one,
    LipschitzWith.id, by positivity, ⟨by norm_num, by norm_num⟩, by norm_num, ?_⟩
  rw [algoStepSize_zero]; norm_num [L, μ, lam₀]

end StepSizeProperties

/-! ### 4. Half-space geometry, one-step estimates, and iterate boundedness -/

section BoundednessSection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Auxiliary coefficient
$q_j = 1 - (\mu \lambda_j / \lambda_{j+1} + \lambda_j \Gamma_j)$. -/
noncomputable def algoQ (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ)
    (α Γ : ℕ → ℝ) (x₀ ρ : H) (j : ℕ) : ℝ :=
  1 - (μ * algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j /
    algoStepSize C B μ ψ lam₀ α Γ x₀ ρ (j + 1) +
    algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j * Γ j)

/-- Definitional formula for `Papers.arxiv_2505_03614.algoQ`. -/
lemma algoQ_def (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ) (x₀ ρ : H) (j : ℕ) :
    algoQ C B μ ψ lam₀ α Γ x₀ ρ j = 1 - (μ * algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j /
      algoStepSize C B μ ψ lam₀ α Γ x₀ ρ (j + 1) +
      algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j * Γ j) := rfl

/-- Asymptotic limit $q_j \to 1 - \mu$ when $\Gamma_j \to 0$ and the step sizes converge to a
positive limit. -/
theorem tendsto_algoQ (C : Set H) (B : H → H) {μ : ℝ} (ψ : ℝ) {lam₀ : ℝ} (hμ : 0 < μ)
    {L : NNReal} (hL : 0 < L) (hlam₀ : 0 < lam₀) (hB : LipschitzWith L B)
    (α : ℕ → ℝ) {Γ : ℕ → ℝ} (hΓ : Tendsto Γ atTop (𝓝 0)) (x₀ ρ : H) :
    Tendsto (algoQ C B μ ψ lam₀ α Γ x₀ ρ) atTop (𝓝 (1 - μ)) := by
  obtain ⟨lam, -, hlam_pos, hlam_lim⟩ :=
    exists_pos_tendsto_algoStepSize C B ψ hμ hL hlam₀ hB α Γ x₀ ρ
  have hratio : Tendsto (fun j ↦ μ * algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j /
      algoStepSize C B μ ψ lam₀ α Γ x₀ ρ (j + 1)) atTop (𝓝 (μ * lam / lam)) :=
    (tendsto_const_nhds.mul hlam_lim).div (hlam_lim.comp (tendsto_add_atTop_nat 1)) hlam_pos.ne'
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub (hratio.add (hlam_lim.mul hΓ))
  rw [mul_div_cancel_right₀ μ hlam_pos.ne', mul_zero, add_zero] at hlim
  exact hlim.congr fun j ↦ (algoQ_def C B μ ψ lam₀ α Γ x₀ ρ j).symm

/-- Eventually $(1 - \mu) / 2 \le q_j$ when $\mu \in (0, 1)$ and $\Gamma_j \to 0$. -/
theorem eventually_ge_half_one_sub_algoQ (C : Set H) (B : H → H) {μ : ℝ} (ψ : ℝ) {lam₀ : ℝ}
    (hμ : μ ∈ Set.Ioo 0 1) {L : NNReal} (hL : 0 < L) (hlam₀ : 0 < lam₀)
    (hB : LipschitzWith L B) (α : ℕ → ℝ) {Γ : ℕ → ℝ} (hΓ : Tendsto Γ atTop (𝓝 0)) (x₀ ρ : H) :
    ∀ᶠ j in atTop, (1 - μ) / 2 ≤ algoQ C B μ ψ lam₀ α Γ x₀ ρ j :=
  ((tendsto_order.mp (tendsto_algoQ C B ψ hμ.1 hL hlam₀ hB α hΓ x₀ ρ)).1 ((1 - μ) / 2)
    (by linarith [hμ.2])).mono fun _ hj ↦ hj.le

/-- Eventually $0 < q_j$ when $\mu \in (0, 1)$ and $\Gamma_j \to 0$. -/
theorem eventually_pos_algoQ (C : Set H) (B : H → H) {μ : ℝ} (ψ : ℝ) {lam₀ : ℝ}
    (hμ : μ ∈ Set.Ioo 0 1) {L : NNReal} (hL : 0 < L) (hlam₀ : 0 < lam₀)
    (hB : LipschitzWith L B) (α : ℕ → ℝ) {Γ : ℕ → ℝ} (hΓ : Tendsto Γ atTop (𝓝 0)) (x₀ ρ : H) :
    ∀ᶠ j in atTop, 0 < algoQ C B μ ψ lam₀ α Γ x₀ ρ j :=
  (eventually_ge_half_one_sub_algoQ C B ψ hμ hL hlam₀ hB α hΓ x₀ ρ).mono
    fun _ hj ↦ lt_of_lt_of_le (by linarith [hμ.2]) hj

/-- Every subgradient half-space `segmHalfSpace ... j` is nonempty. -/
lemma nonempty_segmHalfSpace (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ)
    (x₀ ρ : H) (j : ℕ) : (segmHalfSpace C B μ ψ lam₀ α Γ x₀ ρ j).Nonempty := by
  rw [segmHalfSpace_eq]; exact nonempty_halfSpace _ _

/-- Every subgradient half-space `segmHalfSpace ... j` is norm-closed. -/
lemma isClosed_segmHalfSpace (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ)
    (x₀ ρ : H) (j : ℕ) : IsClosed (segmHalfSpace C B μ ψ lam₀ α Γ x₀ ρ j) := by
  rw [segmHalfSpace_eq]; exact isClosed_halfSpace _ _

/-- Every subgradient half-space `segmHalfSpace ... j` is convex. -/
lemma convex_segmHalfSpace (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ)
    (x₀ ρ : H) (j : ℕ) : Convex ℝ (segmHalfSpace C B μ ψ lam₀ α Γ x₀ ρ j) := by
  rw [segmHalfSpace_eq]; exact convex_halfSpace _ _

/-- For a nonempty closed convex set $C$ in a complete real inner product space, every predictor
point $w_j$ belongs to $C$. -/
theorem algoW_mem [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ) (x₀ ρ : H) (j : ℕ) :
    algoW C B μ ψ lam₀ α Γ x₀ ρ j ∈ C := by
  rw [algoW_eq]; exact nearestPointProj_mem_of_closed_convex hC_ne hC_closed hC_conv _

/-- For a nonempty closed convex set $C$ in a complete real inner product space, every point of $C$
belongs to the subgradient half-space $T_j$. -/
theorem mem_segmHalfSpace_of_mem [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ)
    (x₀ ρ : H) (j : ℕ) :
    ∀ s ∈ C, s ∈ segmHalfSpace C B μ ψ lam₀ α Γ x₀ ρ j := by
  intro s hs; rw [mem_segmHalfSpace_iff, algoW_eq]
  exact inner_sub_nearestPointProj_le_zero hC_ne hC_closed hC_conv _ hs

/-- Every extragradient projection point $y_j$ belongs to the subgradient half-space $T_j$. -/
theorem algoY_mem_segmHalfSpace [CompleteSpace H] (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ)
    (α Γ : ℕ → ℝ) (x₀ ρ : H) (j : ℕ) :
    algoY C B μ ψ lam₀ α Γ x₀ ρ j ∈ segmHalfSpace C B μ ψ lam₀ α Γ x₀ ρ j := by
  rw [algoY_eq]; exact nearestPointProj_mem_of_closed_convex
    (nonempty_segmHalfSpace C B μ ψ lam₀ α Γ x₀ ρ j)
    (isClosed_segmHalfSpace C B μ ψ lam₀ α Γ x₀ ρ j)
    (convex_segmHalfSpace C B μ ψ lam₀ α Γ x₀ ρ j) _

/-- Intermediate squared-distance inequality for $y_j - z$ with the residual inner-product term. -/
theorem norm_algoY_sub_sq_le_inner [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {B : H → H}
    (hpseudo : GameTheory.IsPseudoMonotoneOperatorOn C B) {μ : ℝ} (ψ : ℝ) {lam₀ : ℝ}
    (hμ₀ : 0 ≤ μ) (hlam₀ : 0 ≤ lam₀) (α Γ : ℕ → ℝ) (x₀ ρ : H) {z : H}
    (hz : z ∈ vipSet C B) (j : ℕ) :
    ‖algoY C B μ ψ lam₀ α Γ x₀ ρ j - z‖ ^ 2 ≤
      ‖algoX C B μ ψ lam₀ α Γ x₀ ρ j - z‖ ^ 2 -
        ‖algoX C B μ ψ lam₀ α Γ x₀ ρ j - algoW C B μ ψ lam₀ α Γ x₀ ρ j‖ ^ 2 -
        ‖algoW C B μ ψ lam₀ α Γ x₀ ρ j - algoY C B μ ψ lam₀ α Γ x₀ ρ j‖ ^ 2 +
        2 * inner ℝ (algoX C B μ ψ lam₀ α Γ x₀ ρ j -
          algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j • B (algoW C B μ ψ lam₀ α Γ x₀ ρ j) -
          algoW C B μ ψ lam₀ α Γ x₀ ρ j)
          (algoY C B μ ψ lam₀ α Γ x₀ ρ j - algoW C B μ ψ lam₀ α Γ x₀ ρ j) := by
  set xj := algoX C B μ ψ lam₀ α Γ x₀ ρ j; set lj := algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j
  set wj := algoW C B μ ψ lam₀ α Γ x₀ ρ j; set yj := algoY C B μ ψ lam₀ α Γ x₀ ρ j
  have hw_mem : wj ∈ C := algoW_mem hC_ne hC_closed hC_conv B μ ψ lam₀ α Γ x₀ ρ j
  have hz_sol : GameTheory.IsVariationalInequalitySol C B z := by
    rw [vipSet_def, Set.mem_ofPred_eq] at hz; exact hz
  have hz_Tj : z ∈ segmHalfSpace C B μ ψ lam₀ α Γ x₀ ρ j :=
    mem_segmHalfSpace_of_mem hC_ne hC_closed hC_conv B μ ψ lam₀ α Γ x₀ ρ j z hz_sol.mem
  have hproj : ‖yj - z‖ ^ 2 ≤ ‖(xj - lj • B wj) - z‖ ^ 2 - ‖yj - (xj - lj • B wj)‖ ^ 2 := by
    simpa only [yj, algoY_eq] using norm_nearestPointProj_sub_sq_le
      (nonempty_segmHalfSpace C B μ ψ lam₀ α Γ x₀ ρ j)
      (isClosed_segmHalfSpace C B μ ψ lam₀ α Γ x₀ ρ j)
      (convex_segmHalfSpace C B μ ψ lam₀ α Γ x₀ ρ j) (xj - lj • B wj) hz_Tj
  have h1 : ‖(xj - lj • B wj) - z‖ ^ 2 =
      ‖xj - z‖ ^ 2 + lj ^ 2 * ‖B wj‖ ^ 2 - 2 * lj * inner ℝ (xj - z) (B wj) := by
    rw [show (xj - lj • B wj) - z = (xj - z) - lj • B wj by abel, norm_sub_sq_real,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]; ring
  have h2 : ‖yj - (xj - lj • B wj)‖ ^ 2 =
      ‖xj - yj‖ ^ 2 + lj ^ 2 * ‖B wj‖ ^ 2 - 2 * lj * inner ℝ (xj - yj) (B wj) := by
    rw [show yj - (xj - lj • B wj) = -((xj - yj) - lj • B wj) by abel, norm_neg,
      norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]; ring
  have hBw_nonneg : 0 ≤ inner ℝ (B wj) (wj - z) :=
    hpseudo.minty_of_isVariationalInequalitySol hz_sol hw_mem
  have hlj_nonneg : 0 ≤ lj := algoStepSize_nonneg C B hμ₀ ψ hlam₀ α Γ x₀ ρ j
  have hBw_zy : inner ℝ (B wj) (z - yj) ≤ inner ℝ (B wj) (wj - yj) := by
    rw [show z - yj = -(wj - z) + (wj - yj) by abel, inner_add_right, inner_neg_right]; linarith
  have hxy_exp : ‖xj - yj‖ ^ 2 =
      ‖xj - wj‖ ^ 2 - 2 * inner ℝ (xj - wj) (yj - wj) + ‖wj - yj‖ ^ 2 := by
    rw [show xj - yj = (xj - wj) - (yj - wj) by abel, norm_sub_sq_real,
      show ‖yj - wj‖ = ‖wj - yj‖ from norm_sub_rev _ _]
  have hinner_diff : 2 * lj * inner ℝ (B wj) (wj - yj) + 2 * inner ℝ (xj - wj) (yj - wj) =
      2 * inner ℝ (xj - lj • B wj - wj) (yj - wj) := by
    have hrhs : inner ℝ (xj - lj • B wj - wj) (yj - wj) =
        inner ℝ (xj - wj) (yj - wj) - lj * inner ℝ (B wj) (yj - wj) := by
      rw [show xj - lj • B wj - wj = (xj - wj) - lj • B wj by abel, inner_sub_left,
        real_inner_smul_left]
    rw [hrhs, show wj - yj = -(yj - wj) by abel, inner_neg_right]; ring
  have hmul_comm : 2 * lj * inner ℝ (xj - z) (B wj) - 2 * lj * inner ℝ (xj - yj) (B wj) =
      -(2 * lj * inner ℝ (B wj) (z - yj)) := by
    have hic : inner ℝ (xj - z) (B wj) - inner ℝ (xj - yj) (B wj) = -inner ℝ (B wj) (z - yj) := by
      rw [← inner_sub_left, real_inner_comm, show (xj - z) - (xj - yj) = -(z - yj) by abel,
        inner_neg_right]
    rw [← mul_sub, hic]; ring
  have hmul_zy := mul_le_mul_of_nonneg_left hBw_zy (by linarith : 0 ≤ 2 * lj)
  linarith

/-- Upper bound for the residual inner-product term `2 * ⟪x_j - λ_j B(w_j) - w_j, y_j - w_j⟫`. -/
theorem two_inner_algoY_sub_algoW_le [CompleteSpace H] (C : Set H) (B : H → H) {μ ψ lam₀ : ℝ}
    (hμ : 0 < μ) (hψ : 0 < ψ) {L : NNReal} (hL : 0 < L) (hlam₀ : 0 < lam₀)
    (hB : LipschitzWith L B) (α : ℕ → ℝ) {Γ : ℕ → ℝ} (x₀ ρ : H) {j : ℕ}
    (hΓ : 0 ≤ Γ j) :
    2 * inner ℝ (algoX C B μ ψ lam₀ α Γ x₀ ρ j -
        algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j • B (algoW C B μ ψ lam₀ α Γ x₀ ρ j) -
        algoW C B μ ψ lam₀ α Γ x₀ ρ j)
        (algoY C B μ ψ lam₀ α Γ x₀ ρ j - algoW C B μ ψ lam₀ α Γ x₀ ρ j) ≤
      (μ * algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j /
          algoStepSize C B μ ψ lam₀ α Γ x₀ ρ (j + 1)) *
        (‖algoX C B μ ψ lam₀ α Γ x₀ ρ j - algoW C B μ ψ lam₀ α Γ x₀ ρ j‖ ^ 2 +
          ‖algoY C B μ ψ lam₀ α Γ x₀ ρ j - algoW C B μ ψ lam₀ α Γ x₀ ρ j‖ ^ 2) +
        algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j * Γ j *
          ‖algoY C B μ ψ lam₀ α Γ x₀ ρ j - algoW C B μ ψ lam₀ α Γ x₀ ρ j‖ ^ 2 +
        algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j * Γ j := by
  set xj := algoX C B μ ψ lam₀ α Γ x₀ ρ j; set dj := algoDir C B μ ψ lam₀ α Γ x₀ ρ j
  set dj1 := algoDir C B μ ψ lam₀ α Γ x₀ ρ (j + 1)
  set lj := algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j
  set lj1 := algoStepSize C B μ ψ lam₀ α Γ x₀ ρ (j + 1)
  set θj := algoTheta C B μ ψ lam₀ α Γ x₀ ρ j
  set wj := algoW C B μ ψ lam₀ α Γ x₀ ρ j; set yj := algoY C B μ ψ lam₀ α Γ x₀ ρ j
  have hlj_nonneg : 0 ≤ lj := (algoStepSize_pos C B ψ hμ hL hlam₀ hB α Γ x₀ ρ j).le
  have hlj1_pos : 0 < lj1 := algoStepSize_pos C B ψ hμ hL hlam₀ hB α Γ x₀ ρ (j + 1)
  have hy_mem : inner ℝ (xj + lj • dj1 - wj) (yj - wj) ≤ 0 := by
    simpa only [xj, lj, dj1, wj, yj, mem_segmHalfSpace_iff] using
      algoY_mem_segmHalfSpace C B μ ψ lam₀ α Γ x₀ ρ j
  have hdecomp : xj - lj • B wj - wj =
      (xj + lj • dj1 - wj) + lj • (B xj - B wj) - (lj * θj) • dj := by
    rw [show dj1 = -B xj + θj • dj from algoDir_succ C B μ ψ lam₀ α Γ x₀ ρ j,
      smul_add, smul_neg, smul_sub, smul_smul]; abel
  have hinner_eq : 2 * inner ℝ (xj - lj • B wj - wj) (yj - wj) =
      2 * inner ℝ (xj + lj • dj1 - wj) (yj - wj) +
        2 * lj * inner ℝ (B xj - B wj) (yj - wj) - 2 * (lj * θj) * inner ℝ dj (yj - wj) := by
    rw [hdecomp, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
  have hθ_nonneg : 0 ≤ θj := algoTheta_nonneg C B μ ψ lam₀ α Γ x₀ ρ hΓ hψ
  have hcs1 : inner ℝ (B xj - B wj) (yj - wj) ≤ ‖B wj - B xj‖ * ‖yj - wj‖ := by
    rw [← norm_sub_rev (B xj) (B wj)]; exact real_inner_le_norm _ _
  have hcs2 : -inner ℝ dj (yj - wj) ≤ ‖dj‖ * ‖yj - wj‖ := by
    rw [← inner_neg_left]; exact (real_inner_le_norm _ _).trans (by rw [norm_neg])
  have hB_est : ‖B wj - B xj‖ ≤ (μ / lj1) * ‖xj - wj‖ := by
    simpa only [wj, xj, lj1, norm_sub_rev] using
      norm_sub_apply_le_div_algoStepSize_succ C B ψ hμ hL hlam₀ hB α Γ x₀ ρ j
  have hθ_est : θj * ‖dj‖ ≤ Γ j := algoTheta_mul_norm_algoDir_le C B μ ψ lam₀ α Γ x₀ ρ hΓ hψ
  have ham1 : 2 * ‖xj - wj‖ * ‖yj - wj‖ ≤ ‖xj - wj‖ ^ 2 + ‖yj - wj‖ ^ 2 := by
    nlinarith [sq_nonneg (‖xj - wj‖ - ‖yj - wj‖)]
  have ham2 : 2 * ‖yj - wj‖ ≤ ‖yj - wj‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖yj - wj‖ - 1)]
  have hb1 : 2 * lj * inner ℝ (B xj - B wj) (yj - wj) ≤
      (μ * lj / lj1) * (‖xj - wj‖ ^ 2 + ‖yj - wj‖ ^ 2) := by
    calc 2 * lj * inner ℝ (B xj - B wj) (yj - wj)
        ≤ 2 * lj * (‖B wj - B xj‖ * ‖yj - wj‖) := mul_le_mul_of_nonneg_left hcs1 (by linarith)
      _ ≤ 2 * lj * (((μ / lj1) * ‖xj - wj‖) * ‖yj - wj‖) := by gcongr
      _ = (μ * lj / lj1) * (2 * ‖xj - wj‖ * ‖yj - wj‖) := by ring
      _ ≤ (μ * lj / lj1) * (‖xj - wj‖ ^ 2 + ‖yj - wj‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ham1 (div_nonneg (mul_nonneg hμ.le hlj_nonneg) hlj1_pos.le)
  have hb2 : -(2 * (lj * θj) * inner ℝ dj (yj - wj)) ≤
      lj * Γ j * ‖yj - wj‖ ^ 2 + lj * Γ j := by
    calc -(2 * (lj * θj) * inner ℝ dj (yj - wj))
        = 2 * (lj * θj) * (-inner ℝ dj (yj - wj)) := by ring
      _ ≤ 2 * (lj * θj) * (‖dj‖ * ‖yj - wj‖) :=
          mul_le_mul_of_nonneg_left hcs2 (mul_nonneg zero_le_two (mul_nonneg hlj_nonneg hθ_nonneg))
      _ = lj * (θj * ‖dj‖) * (2 * ‖yj - wj‖) := by ring
      _ ≤ lj * Γ j * (2 * ‖yj - wj‖) := by gcongr
      _ ≤ lj * Γ j * (‖yj - wj‖ ^ 2 + 1) :=
          mul_le_mul_of_nonneg_left ham2 (mul_nonneg hlj_nonneg hΓ)
      _ = lj * Γ j * ‖yj - wj‖ ^ 2 + lj * Γ j := by ring
  linarith

/-- One-step estimate for $\|y_j - z\|^2$ in terms of $\|x_j - z\|^2$ and $q_j$. -/
theorem norm_algoY_sub_sq_le [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {B : H → H}
    (hpseudo : GameTheory.IsPseudoMonotoneOperatorOn C B) {μ ψ lam₀ : ℝ} (hμ : 0 < μ)
    (hψ : 0 < ψ) {L : NNReal} (hL : 0 < L) (hlam₀ : 0 < lam₀) (hB : LipschitzWith L B)
    (α : ℕ → ℝ) {Γ : ℕ → ℝ} (x₀ ρ : H) {j : ℕ} (hΓ : 0 ≤ Γ j) {z : H}
    (hz : z ∈ vipSet C B) :
    ‖algoY C B μ ψ lam₀ α Γ x₀ ρ j - z‖ ^ 2 ≤
      ‖algoX C B μ ψ lam₀ α Γ x₀ ρ j - z‖ ^ 2 -
        algoQ C B μ ψ lam₀ α Γ x₀ ρ j *
          (‖algoX C B μ ψ lam₀ α Γ x₀ ρ j - algoW C B μ ψ lam₀ α Γ x₀ ρ j‖ ^ 2 +
            ‖algoW C B μ ψ lam₀ α Γ x₀ ρ j - algoY C B μ ψ lam₀ α Γ x₀ ρ j‖ ^ 2) +
        algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j * Γ j := by
  have h1 := norm_algoY_sub_sq_le_inner hC_ne hC_closed hC_conv hpseudo ψ hμ.le hlam₀.le
    α Γ x₀ ρ hz j
  have h2 := two_inner_algoY_sub_algoW_le C B hμ hψ hL hlam₀ hB α x₀ ρ hΓ
  rw [norm_sub_rev (algoY C B μ ψ lam₀ α Γ x₀ ρ j)] at h2
  rw [algoQ_def]
  set A := ‖algoX C B μ ψ lam₀ α Γ x₀ ρ j - algoW C B μ ψ lam₀ α Γ x₀ ρ j‖ ^ 2
  set D := ‖algoW C B μ ψ lam₀ α Γ x₀ ρ j - algoY C B μ ψ lam₀ α Γ x₀ ρ j‖ ^ 2
  have hpad : 0 ≤ algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j * Γ j * A :=
    mul_nonneg (mul_nonneg (algoStepSize_pos C B ψ hμ hL hlam₀ hB α Γ x₀ ρ j).le hΓ) (sq_nonneg _)
  have hsplit : (1 - (μ * algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j /
      algoStepSize C B μ ψ lam₀ α Γ x₀ ρ (j + 1) +
      algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j * Γ j)) * (A + D) =
      A + D - (μ * algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j /
        algoStepSize C B μ ψ lam₀ α Γ x₀ ρ (j + 1)) * (A + D) -
        algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j * Γ j * D -
        algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j * Γ j * A := by ring
  linarith

/-- One-step squared-distance inequality for $x_{j+1} - z$ retaining the $- (1 - \alpha_j) q_j$
dissipation term. -/
theorem norm_algoX_succ_sub_sq_le [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {B : H → H}
    (hpseudo : GameTheory.IsPseudoMonotoneOperatorOn C B) {μ ψ lam₀ : ℝ} (hμ : 0 < μ)
    (hψ : 0 < ψ) {L : NNReal} (hL : 0 < L) (hlam₀ : 0 < lam₀) (hB : LipschitzWith L B)
    {α Γ : ℕ → ℝ} (x₀ ρ : H) {j : ℕ} (hα : α j ∈ Set.Ioo 0 1) (hΓ : 0 ≤ Γ j)
    {z : H} (hz : z ∈ vipSet C B) :
    ‖algoX C B μ ψ lam₀ α Γ x₀ ρ (j + 1) - z‖ ^ 2 ≤
      (1 - α j) * ‖algoX C B μ ψ lam₀ α Γ x₀ ρ j - z‖ ^ 2 + α j * ‖ρ - z‖ ^ 2 +
        algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j * Γ j -
        (1 - α j) * algoQ C B μ ψ lam₀ α Γ x₀ ρ j *
          (‖algoX C B μ ψ lam₀ α Γ x₀ ρ j - algoW C B μ ψ lam₀ α Γ x₀ ρ j‖ ^ 2 +
            ‖algoW C B μ ψ lam₀ α Γ x₀ ρ j - algoY C B μ ψ lam₀ α Γ x₀ ρ j‖ ^ 2) := by
  have hsub : algoX C B μ ψ lam₀ α Γ x₀ ρ (j + 1) - z =
      α j • (ρ - z) + (1 - α j) • (algoY C B μ ψ lam₀ α Γ x₀ ρ j - z) := by rw [algoX_succ]; module
  have hnorm_id : ‖algoX C B μ ψ lam₀ α Γ x₀ ρ (j + 1) - z‖ ^ 2 =
      α j * ‖ρ - z‖ ^ 2 + (1 - α j) * ‖algoY C B μ ψ lam₀ α Γ x₀ ρ j - z‖ ^ 2 -
        α j * (1 - α j) * ‖(ρ - z) - (algoY C B μ ψ lam₀ α Γ x₀ ρ j - z)‖ ^ 2 := by
    rw [hsub, norm_smul_add_one_sub_smul_sq]
  have hrem_nonneg : 0 ≤ α j * (1 - α j) *
      ‖(ρ - z) - (algoY C B μ ψ lam₀ α Γ x₀ ρ j - z)‖ ^ 2 :=
    mul_nonneg (mul_nonneg hα.1.le (sub_nonneg.mpr hα.2.le)) (sq_nonneg _)
  have hy := norm_algoY_sub_sq_le hC_ne hC_closed hC_conv hpseudo hμ hψ hL hlam₀ hB α x₀ ρ hΓ hz
  have hmul_y := mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hα.2.le)
  have hdrop : (1 - α j) * (algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j * Γ j) ≤
      algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j * Γ j :=
    mul_le_of_le_one_left (mul_nonneg (algoStepSize_pos C B ψ hμ hL hlam₀ hB α Γ x₀ ρ j).le hΓ)
      (by linarith [hα.1])
  linarith

/-- Dropped-dissipation form of the one-step squared-distance inequality when $q_j \ge 0$. -/
theorem norm_algoX_succ_sub_sq_le_of_algoQ_nonneg [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {B : H → H}
    (hpseudo : GameTheory.IsPseudoMonotoneOperatorOn C B) {μ ψ lam₀ : ℝ} (hμ : 0 < μ)
    (hψ : 0 < ψ) {L : NNReal} (hL : 0 < L) (hlam₀ : 0 < lam₀) (hB : LipschitzWith L B)
    {α Γ : ℕ → ℝ} (x₀ ρ : H) {j : ℕ} (hα : α j ∈ Set.Ioo 0 1) (hΓ : 0 ≤ Γ j)
    {z : H} (hz : z ∈ vipSet C B) (hq : 0 ≤ algoQ C B μ ψ lam₀ α Γ x₀ ρ j) :
    ‖algoX C B μ ψ lam₀ α Γ x₀ ρ (j + 1) - z‖ ^ 2 ≤
      (1 - α j) * ‖algoX C B μ ψ lam₀ α Γ x₀ ρ j - z‖ ^ 2 + α j * ‖ρ - z‖ ^ 2 +
        algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j * Γ j := by
  have h := norm_algoX_succ_sub_sq_le hC_ne hC_closed hC_conv hpseudo hμ hψ hL hlam₀ hB
    x₀ ρ hα hΓ hz
  have hdrop : 0 ≤ (1 - α j) * algoQ C B μ ψ lam₀ α Γ x₀ ρ j *
      (‖algoX C B μ ψ lam₀ α Γ x₀ ρ j - algoW C B μ ψ lam₀ α Γ x₀ ρ j‖ ^ 2 +
        ‖algoW C B μ ψ lam₀ α Γ x₀ ρ j - algoY C B μ ψ lam₀ α Γ x₀ ρ j‖ ^ 2) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hα.2.le) hq) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  linarith

private lemma tail_norm_algoX_sub_sq_le [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {B : H → H}
    (hpseudo : GameTheory.IsPseudoMonotoneOperatorOn C B) {μ ψ lam₀ : ℝ} (hμ : 0 < μ)
    (hψ : 0 < ψ) {L : NNReal} (hL : 0 < L) (hlam₀ : 0 < lam₀) (hB : LipschitzWith L B)
    {α Γ : ℕ → ℝ} (hα : ∀ j, α j ∈ Set.Ioo 0 1) (hΓ₀ : ∀ j, 0 ≤ Γ j) (hΓ_sum : Summable Γ)
    (x₀ ρ : H) {z : H} (hz : z ∈ vipSet C B) {N : ℕ}
    (hN : ∀ j ≥ N, 0 ≤ algoQ C B μ ψ lam₀ α Γ x₀ ρ j) :
    ∀ j ≥ N, ‖algoX C B μ ψ lam₀ α Γ x₀ ρ j - z‖ ^ 2 ≤
      max (‖algoX C B μ ψ lam₀ α Γ x₀ ρ N - z‖ ^ 2) (‖ρ - z‖ ^ 2) + lam₀ * ∑' m, Γ m := by
  let M : ℝ := max (‖algoX C B μ ψ lam₀ α Γ x₀ ρ N - z‖ ^ 2) (‖ρ - z‖ ^ 2)
  have hbound : ∀ k : ℕ, ‖algoX C B μ ψ lam₀ α Γ x₀ ρ (N + k) - z‖ ^ 2 ≤
      M + lam₀ * ∑ m ∈ range k, Γ (N + m) := by
    intro k; induction k with
    | zero => simp only [range_zero, sum_empty, mul_zero, add_zero]; exact le_max_left _ _
    | succ k ih =>
      have hrec := norm_algoX_succ_sub_sq_le_of_algoQ_nonneg hC_ne hC_closed hC_conv hpseudo
        hμ hψ hL hlam₀ hB x₀ ρ (hα (N + k)) (hΓ₀ (N + k)) hz (hN (N + k) (Nat.le_add_right N k))
      have hΓ_le := mul_le_mul_of_nonneg_right
        (algoStepSize_le_init C B μ ψ lam₀ α Γ x₀ ρ (N + k)) (hΓ₀ (N + k))
      have hmul_ih := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hα (N + k)).2.le)
      have hmul_rho : α (N + k) * ‖ρ - z‖ ^ 2 ≤ α (N + k) * M :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (hα (N + k)).1.le
      have hdrop_alpha : (1 - α (N + k)) * (lam₀ * ∑ m ∈ range k, Γ (N + m)) ≤
          lam₀ * ∑ m ∈ range k, Γ (N + m) :=
        mul_le_of_le_one_left (mul_nonneg hlam₀.le (sum_nonneg fun m _ ↦ hΓ₀ (N + m)))
          (by linarith [(hα (N + k)).1])
      rw [← Nat.add_assoc, sum_range_succ]; linarith
  intro j hj; have hk := hbound (j - N); rw [Nat.add_sub_of_le hj] at hk
  have hsum_le : ∑ m ∈ range (j - N), Γ (N + m) ≤ ∑' m, Γ m := by
    have hsplit := sum_range_add Γ N (j - N)
    have hN_nonneg : 0 ≤ ∑ m ∈ range N, Γ m := sum_nonneg fun m _ ↦ hΓ₀ m
    have htot := hΓ_sum.sum_le_tsum (range (N + (j - N))) (fun m _ ↦ hΓ₀ m)
    linarith
  have hmul_sum := mul_le_mul_of_nonneg_left hsum_le hlam₀.le
  linarith

/-- **Iterate residual boundedness**: for every solution $z \in \mathrm{VIP}(B, C)$, the set of
norms $\{\|x_j - z\| \mid j \in \mathbb{N}\}$ is bounded above. -/
theorem bddAbove_norm_algoX_sub [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {B : H → H}
    (hpseudo : GameTheory.IsPseudoMonotoneOperatorOn C B) {μ : ℝ} (ψ : ℝ) {lam₀ : ℝ}
    (hμ : μ ∈ Set.Ioo 0 1) (hψ : 0 < ψ) {L : NNReal} (hL : 0 < L) (hlam₀ : 0 < lam₀)
    (hB : LipschitzWith L B) {α Γ : ℕ → ℝ} (hα : ∀ j, α j ∈ Set.Ioo 0 1)
    (hΓ₀ : ∀ j, 0 ≤ Γ j) (hΓ_sum : Summable Γ) (x₀ ρ : H) {z : H} (hz : z ∈ vipSet C B) :
    BddAbove (Set.range fun j : ℕ ↦ ‖algoX C B μ ψ lam₀ α Γ x₀ ρ j - z‖) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_pos_algoQ C B ψ hμ hL hlam₀ hB α hΓ_sum.tendsto_atTop_zero x₀ ρ)
  have hR_nonneg : 0 ≤ max (‖algoX C B μ ψ lam₀ α Γ x₀ ρ N - z‖ ^ 2) (‖ρ - z‖ ^ 2) +
      lam₀ * ∑' m, Γ m :=
    add_nonneg (le_trans (sq_nonneg _) (le_max_right _ _)) (mul_nonneg hlam₀.le (tsum_nonneg hΓ₀))
  obtain ⟨M, hM⟩ := exists_norm_le_of_tail_sq (fun j ↦ algoX C B μ ψ lam₀ α Γ x₀ ρ j - z) N
    hR_nonneg (tail_norm_algoX_sub_sq_le hC_ne hC_closed hC_conv hpseudo hμ.1 hψ hL hlam₀ hB
      hα hΓ₀ hΓ_sum x₀ ρ hz fun j hj ↦ (hN j hj).le)
  exact ⟨M, by rintro _ ⟨j, rfl⟩; exact hM j⟩

/-- Uniform upper bound on $\{\|x_j - z\|\}$ for any solution $z \in \mathrm{VIP}(B, C)$. -/
theorem exists_norm_algoX_sub_le [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {B : H → H}
    (hpseudo : GameTheory.IsPseudoMonotoneOperatorOn C B) {μ : ℝ} (ψ : ℝ) {lam₀ : ℝ}
    (hμ : μ ∈ Set.Ioo 0 1) (hψ : 0 < ψ) {L : NNReal} (hL : 0 < L) (hlam₀ : 0 < lam₀)
    (hB : LipschitzWith L B) {α Γ : ℕ → ℝ} (hα : ∀ j, α j ∈ Set.Ioo 0 1)
    (hΓ₀ : ∀ j, 0 ≤ Γ j) (hΓ_sum : Summable Γ) (x₀ ρ : H) {z : H} (hz : z ∈ vipSet C B) :
    ∃ M : ℝ, ∀ j : ℕ, ‖algoX C B μ ψ lam₀ α Γ x₀ ρ j - z‖ ≤ M := by
  obtain ⟨M, hM⟩ := bddAbove_norm_algoX_sub hC_ne hC_closed hC_conv hpseudo ψ hμ hψ hL hlam₀ hB
    hα hΓ₀ hΓ_sum x₀ ρ hz
  exact ⟨M, fun j ↦ hM ⟨j, rfl⟩⟩

private lemma tail_algoY_add_algoQ_le [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {B : H → H}
    (hpseudo : GameTheory.IsPseudoMonotoneOperatorOn C B) {μ : ℝ} (ψ : ℝ) {lam₀ : ℝ}
    (hμ : μ ∈ Set.Ioo 0 1) (hψ : 0 < ψ) {L : NNReal} (hL : 0 < L) (hlam₀ : 0 < lam₀)
    (hB : LipschitzWith L B) {α Γ : ℕ → ℝ} (hα : ∀ j, α j ∈ Set.Ioo 0 1)
    (hΓ₀ : ∀ j, 0 ≤ Γ j) (hΓ_sum : Summable Γ) (x₀ ρ : H) {z : H} (hz : z ∈ vipSet C B) :
    ∃ Mx : ℝ, 0 ≤ Mx ∧ ∀ j : ℕ,
      ‖algoY C B μ ψ lam₀ α Γ x₀ ρ j - z‖ ^ 2 + algoQ C B μ ψ lam₀ α Γ x₀ ρ j *
        (‖algoX C B μ ψ lam₀ α Γ x₀ ρ j - algoW C B μ ψ lam₀ α Γ x₀ ρ j‖ ^ 2 +
          ‖algoW C B μ ψ lam₀ α Γ x₀ ρ j - algoY C B μ ψ lam₀ α Γ x₀ ρ j‖ ^ 2) ≤
        Mx ^ 2 + lam₀ * ∑' m, Γ m := by
  obtain ⟨Mx, hMx⟩ := exists_norm_algoX_sub_le hC_ne hC_closed hC_conv hpseudo ψ hμ hψ hL hlam₀ hB
    hα hΓ₀ hΓ_sum x₀ ρ hz
  refine ⟨Mx, le_trans (norm_nonneg _) (hMx 0), fun j ↦ ?_⟩
  have hy := norm_algoY_sub_sq_le hC_ne hC_closed hC_conv hpseudo hμ.1 hψ hL hlam₀ hB
    α x₀ ρ (hΓ₀ j) hz
  have hx_sq : ‖algoX C B μ ψ lam₀ α Γ x₀ ρ j - z‖ ^ 2 ≤ Mx ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hMx j) 2
  have hprod := mul_le_mul (algoStepSize_le_init C B μ ψ lam₀ α Γ x₀ ρ j)
    (hΓ_sum.le_tsum j fun m _ ↦ hΓ₀ m) (hΓ₀ j) hlam₀.le
  linarith

/-- Uniform norm bound for the main iterate sequence $\{x_j\}$. -/
theorem exists_norm_algoX_le [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {B : H → H}
    (hpseudo : GameTheory.IsPseudoMonotoneOperatorOn C B) (hvip : (vipSet C B).Nonempty)
    {μ : ℝ} (ψ : ℝ) {lam₀ : ℝ} (hμ : μ ∈ Set.Ioo 0 1) (hψ : 0 < ψ) {L : NNReal}
    (hL : 0 < L) (hlam₀ : 0 < lam₀) (hB : LipschitzWith L B) {α Γ : ℕ → ℝ}
    (hα : ∀ j, α j ∈ Set.Ioo 0 1) (hΓ₀ : ∀ j, 0 ≤ Γ j) (hΓ_sum : Summable Γ) (x₀ ρ : H) :
    ∃ M : ℝ, ∀ j : ℕ, ‖algoX C B μ ψ lam₀ α Γ x₀ ρ j‖ ≤ M := by
  obtain ⟨z, hz⟩ := hvip
  obtain ⟨M₀, hM₀⟩ := exists_norm_algoX_sub_le hC_ne hC_closed hC_conv hpseudo ψ hμ hψ hL hlam₀ hB
    hα hΓ₀ hΓ_sum x₀ ρ hz
  refine ⟨M₀ + ‖z‖, fun j ↦ ?_⟩
  rw [← sub_add_cancel (algoX C B μ ψ lam₀ α Γ x₀ ρ j) z]
  exact (norm_add_le _ _).trans (add_le_add (hM₀ j) le_rfl)

/-- Uniform norm bound for the extragradient sequence $\{y_j\}$. -/
theorem exists_norm_algoY_le [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {B : H → H}
    (hpseudo : GameTheory.IsPseudoMonotoneOperatorOn C B) (hvip : (vipSet C B).Nonempty)
    {μ : ℝ} (ψ : ℝ) {lam₀ : ℝ} (hμ : μ ∈ Set.Ioo 0 1) (hψ : 0 < ψ) {L : NNReal}
    (hL : 0 < L) (hlam₀ : 0 < lam₀) (hB : LipschitzWith L B) {α Γ : ℕ → ℝ}
    (hα : ∀ j, α j ∈ Set.Ioo 0 1) (hΓ₀ : ∀ j, 0 ≤ Γ j) (hΓ_sum : Summable Γ) (x₀ ρ : H) :
    ∃ M : ℝ, ∀ j : ℕ, ‖algoY C B μ ψ lam₀ α Γ x₀ ρ j‖ ≤ M := by
  obtain ⟨z, hz⟩ := hvip
  obtain ⟨Mx, -, hxy⟩ := tail_algoY_add_algoQ_le hC_ne hC_closed hC_conv hpseudo ψ hμ hψ hL
    hlam₀ hB hα hΓ₀ hΓ_sum x₀ ρ hz
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_pos_algoQ C B ψ hμ hL hlam₀ hB α hΓ_sum.tendsto_atTop_zero x₀ ρ)
  obtain ⟨My, hMy⟩ := exists_norm_le_of_tail_sq (fun j ↦ algoY C B μ ψ lam₀ α Γ x₀ ρ j - z) N
    (Bsq := Mx ^ 2 + lam₀ * ∑' m, Γ m)
    (add_nonneg (sq_nonneg _) (mul_nonneg hlam₀.le (tsum_nonneg hΓ₀))) fun j hj ↦ by
      have hqd := mul_nonneg (hN j hj).le (add_nonneg (sq_nonneg _) (sq_nonneg _) : 0 ≤
        ‖algoX C B μ ψ lam₀ α Γ x₀ ρ j - algoW C B μ ψ lam₀ α Γ x₀ ρ j‖ ^ 2 +
        ‖algoW C B μ ψ lam₀ α Γ x₀ ρ j - algoY C B μ ψ lam₀ α Γ x₀ ρ j‖ ^ 2)
      linarith [hxy j]
  refine ⟨My + ‖z‖, fun j ↦ ?_⟩
  rw [← sub_add_cancel (algoY C B μ ψ lam₀ α Γ x₀ ρ j) z]
  exact (norm_add_le _ _).trans (add_le_add (hMy j) le_rfl)

/-- Uniform norm bound for the predictor sequence $\{w_j\}$. -/
theorem exists_norm_algoW_le [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {B : H → H}
    (hpseudo : GameTheory.IsPseudoMonotoneOperatorOn C B) (hvip : (vipSet C B).Nonempty)
    {μ : ℝ} (ψ : ℝ) {lam₀ : ℝ} (hμ : μ ∈ Set.Ioo 0 1) (hψ : 0 < ψ) {L : NNReal}
    (hL : 0 < L) (hlam₀ : 0 < lam₀) (hB : LipschitzWith L B) {α Γ : ℕ → ℝ}
    (hα : ∀ j, α j ∈ Set.Ioo 0 1) (hΓ₀ : ∀ j, 0 ≤ Γ j) (hΓ_sum : Summable Γ) (x₀ ρ : H) :
    ∃ M : ℝ, ∀ j : ℕ, ‖algoW C B μ ψ lam₀ α Γ x₀ ρ j‖ ≤ M := by
  obtain ⟨z, hz⟩ := hvip
  obtain ⟨Mx, -, hxy⟩ := tail_algoY_add_algoQ_le hC_ne hC_closed hC_conv hpseudo ψ hμ hψ hL
    hlam₀ hB hα hΓ₀ hΓ_sum x₀ ρ hz
  obtain ⟨Mx_abs, hMx_abs⟩ := exists_norm_algoX_le hC_ne hC_closed hC_conv hpseudo ⟨z, hz⟩ ψ hμ
    hψ hL hlam₀ hB hα hΓ₀ hΓ_sum x₀ ρ
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_ge_half_one_sub_algoQ C B ψ hμ hL hlam₀ hB α hΓ_sum.tendsto_atTop_zero x₀ ρ)
  have hhalf_pos : 0 < (1 - μ) / 2 := by linarith [hμ.2]
  obtain ⟨Mw, hMw⟩ := exists_norm_le_of_tail_sq
    (fun j ↦ algoX C B μ ψ lam₀ α Γ x₀ ρ j - algoW C B μ ψ lam₀ α Γ x₀ ρ j) N
    (Bsq := (Mx ^ 2 + lam₀ * ∑' m, Γ m) / ((1 - μ) / 2))
    (div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hlam₀.le (tsum_nonneg hΓ₀))) hhalf_pos.le)
    fun j hj ↦ by
      have hq_ge := hN j hj
      have hmul_ge := mul_le_mul hq_ge (le_add_of_nonneg_right (sq_nonneg _) :
          ‖algoX C B μ ψ lam₀ α Γ x₀ ρ j - algoW C B μ ψ lam₀ α Γ x₀ ρ j‖ ^ 2 ≤
          ‖algoX C B μ ψ lam₀ α Γ x₀ ρ j - algoW C B μ ψ lam₀ α Γ x₀ ρ j‖ ^ 2 +
            ‖algoW C B μ ψ lam₀ α Γ x₀ ρ j - algoY C B μ ψ lam₀ α Γ x₀ ρ j‖ ^ 2)
        (sq_nonneg _) (lt_of_lt_of_le hhalf_pos hq_ge).le
      have hy_nonneg : 0 ≤ ‖algoY C B μ ψ lam₀ α Γ x₀ ρ j - z‖ ^ 2 := sq_nonneg _
      rw [le_div_iff₀ hhalf_pos, mul_comm]; linarith [hxy j]
  refine ⟨Mw + Mx_abs, fun j ↦ ?_⟩
  rw [← sub_sub_cancel (algoX C B μ ψ lam₀ α Γ x₀ ρ j) (algoW C B μ ψ lam₀ α Γ x₀ ρ j)]
  exact (norm_sub_le _ _).trans (by linarith [hMx_abs j, hMw j])

/-- Boundedness of the range of the main iterate sequence $\{x_j\}$. -/
theorem isBounded_range_algoX [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {B : H → H}
    (hpseudo : GameTheory.IsPseudoMonotoneOperatorOn C B) (hvip : (vipSet C B).Nonempty)
    {μ : ℝ} (ψ : ℝ) {lam₀ : ℝ} (hμ : μ ∈ Set.Ioo 0 1) (hψ : 0 < ψ) {L : NNReal}
    (hL : 0 < L) (hlam₀ : 0 < lam₀) (hB : LipschitzWith L B) {α Γ : ℕ → ℝ}
    (hα : ∀ j, α j ∈ Set.Ioo 0 1) (hΓ₀ : ∀ j, 0 ≤ Γ j) (hΓ_sum : Summable Γ) (x₀ ρ : H) :
    Bornology.IsBounded (Set.range (algoX C B μ ψ lam₀ α Γ x₀ ρ)) :=
  let ⟨M, hM⟩ := exists_norm_algoX_le hC_ne hC_closed hC_conv hpseudo hvip ψ hμ hψ hL hlam₀ hB
    hα hΓ₀ hΓ_sum x₀ ρ
  isBounded_iff_forall_norm_le.mpr ⟨M, by rintro _ ⟨j, rfl⟩; exact hM j⟩

/-- Boundedness of the range of the predictor sequence $\{w_j\}$. -/
theorem isBounded_range_algoW [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {B : H → H}
    (hpseudo : GameTheory.IsPseudoMonotoneOperatorOn C B) (hvip : (vipSet C B).Nonempty)
    {μ : ℝ} (ψ : ℝ) {lam₀ : ℝ} (hμ : μ ∈ Set.Ioo 0 1) (hψ : 0 < ψ) {L : NNReal}
    (hL : 0 < L) (hlam₀ : 0 < lam₀) (hB : LipschitzWith L B) {α Γ : ℕ → ℝ}
    (hα : ∀ j, α j ∈ Set.Ioo 0 1) (hΓ₀ : ∀ j, 0 ≤ Γ j) (hΓ_sum : Summable Γ) (x₀ ρ : H) :
    Bornology.IsBounded (Set.range (algoW C B μ ψ lam₀ α Γ x₀ ρ)) :=
  let ⟨M, hM⟩ := exists_norm_algoW_le hC_ne hC_closed hC_conv hpseudo hvip ψ hμ hψ hL hlam₀ hB
    hα hΓ₀ hΓ_sum x₀ ρ
  isBounded_iff_forall_norm_le.mpr ⟨M, by rintro _ ⟨j, rfl⟩; exact hM j⟩

/-- Boundedness of the range of the extragradient sequence $\{y_j\}$. -/
theorem isBounded_range_algoY [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {B : H → H}
    (hpseudo : GameTheory.IsPseudoMonotoneOperatorOn C B) (hvip : (vipSet C B).Nonempty)
    {μ : ℝ} (ψ : ℝ) {lam₀ : ℝ} (hμ : μ ∈ Set.Ioo 0 1) (hψ : 0 < ψ) {L : NNReal}
    (hL : 0 < L) (hlam₀ : 0 < lam₀) (hB : LipschitzWith L B) {α Γ : ℕ → ℝ}
    (hα : ∀ j, α j ∈ Set.Ioo 0 1) (hΓ₀ : ∀ j, 0 ≤ Γ j) (hΓ_sum : Summable Γ) (x₀ ρ : H) :
    Bornology.IsBounded (Set.range (algoY C B μ ψ lam₀ α Γ x₀ ρ)) :=
  let ⟨M, hM⟩ := exists_norm_algoY_le hC_ne hC_closed hC_conv hpseudo hvip ψ hμ hψ hL hlam₀ hB
    hα hΓ₀ hΓ_sum x₀ ρ
  isBounded_iff_forall_norm_le.mpr ⟨M, by rintro _ ⟨j, rfl⟩; exact hM j⟩

end BoundednessSection

/-! ### 5. Descent and Xu-type inequalities with additive perturbation -/

section DescentInequalities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Perturbation sequence $\Phi_j = \alpha_j \|\rho - z\|^2 + \lambda_j \Gamma_j$. -/
noncomputable def algoPhi (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ)
    (x₀ ρ z : H) (j : ℕ) : ℝ :=
  α j * ‖ρ - z‖ ^ 2 + algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j * Γ j

/-- Definitional formula for `Papers.arxiv_2505_03614.algoPhi`. -/
lemma algoPhi_def (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ) (x₀ ρ z : H) (j : ℕ) :
    algoPhi C B μ ψ lam₀ α Γ x₀ ρ z j =
      α j * ‖ρ - z‖ ^ 2 + algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j * Γ j := rfl

/-- Auxiliary sequence
$V_j = (1 - \alpha_j)(\lambda_j / \alpha_j) \Gamma_j +
2(\alpha_j \|\rho - z\|^2 + (1 - \alpha_j)\langle \rho - z, y_j - z \rangle)$. -/
noncomputable def algoV (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ)
    (x₀ ρ z : H) (j : ℕ) : ℝ :=
  (1 - α j) * (algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j / α j) * Γ j +
    2 * (α j * ‖ρ - z‖ ^ 2 +
      (1 - α j) * inner ℝ (ρ - z) (algoY C B μ ψ lam₀ α Γ x₀ ρ j - z))

/-- Definitional formula for `Papers.arxiv_2505_03614.algoV`. -/
lemma algoV_def (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ) (x₀ ρ z : H) (j : ℕ) :
    algoV C B μ ψ lam₀ α Γ x₀ ρ z j =
      (1 - α j) * (algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j / α j) * Γ j +
        2 * (α j * ‖ρ - z‖ ^ 2 +
          (1 - α j) * inner ℝ (ρ - z) (algoY C B μ ψ lam₀ α Γ x₀ ρ j - z)) := rfl

/-- Dissipation sequence
$\xi_j = (1 - \alpha_j) q_j (\|x_j - w_j\|^2 + \|w_j - y_j\|^2)$. -/
noncomputable def algoXi (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ)
    (x₀ ρ : H) (j : ℕ) : ℝ :=
  (1 - α j) * algoQ C B μ ψ lam₀ α Γ x₀ ρ j *
    (‖algoX C B μ ψ lam₀ α Γ x₀ ρ j - algoW C B μ ψ lam₀ α Γ x₀ ρ j‖ ^ 2 +
      ‖algoW C B μ ψ lam₀ α Γ x₀ ρ j - algoY C B μ ψ lam₀ α Γ x₀ ρ j‖ ^ 2)

/-- Definitional formula for `Papers.arxiv_2505_03614.algoXi`. -/
lemma algoXi_def (C : Set H) (B : H → H) (μ ψ lam₀ : ℝ) (α Γ : ℕ → ℝ) (x₀ ρ : H) (j : ℕ) :
    algoXi C B μ ψ lam₀ α Γ x₀ ρ j = (1 - α j) * algoQ C B μ ψ lam₀ α Γ x₀ ρ j *
      (‖algoX C B μ ψ lam₀ α Γ x₀ ρ j - algoW C B μ ψ lam₀ α Γ x₀ ρ j‖ ^ 2 +
        ‖algoW C B μ ψ lam₀ α Γ x₀ ρ j - algoY C B μ ψ lam₀ α Γ x₀ ρ j‖ ^ 2) := rfl

/-- Vanishing of the perturbation sequence $\Phi_j \to 0$ when $\alpha_j \to 0$, $\Gamma_j \to 0$,
$\mu \ge 0$, and $\lambda_0 \ge 0$. -/
theorem tendsto_algoPhi_zero (C : Set H) (B : H → H) {μ : ℝ} (ψ : ℝ) {lam₀ : ℝ}
    (hμ : 0 ≤ μ) (hlam₀ : 0 ≤ lam₀) {α Γ : ℕ → ℝ} (hα : Tendsto α atTop (𝓝 0))
    (hΓ : Tendsto Γ atTop (𝓝 0)) (x₀ ρ z : H) :
    Tendsto (algoPhi C B μ ψ lam₀ α Γ x₀ ρ z) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j ↦ α j * ‖ρ - z‖ ^ 2) atTop (𝓝 0) := by simpa using hα.mul_const _
  have h2_norm : Tendsto (fun j ↦ ‖algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j * Γ j‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      (by simpa using hΓ.norm.const_mul lam₀)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (algoStepSize_nonneg C B hμ ψ hlam₀ α Γ x₀ ρ j)]
    exact mul_le_mul_of_nonneg_right (algoStepSize_le_init C B μ ψ lam₀ α Γ x₀ ρ j) (abs_nonneg _)
  have hsum := h1.add (tendsto_zero_iff_norm_tendsto_zero.mpr h2_norm); rw [add_zero] at hsum
  exact hsum.congr fun j ↦ (algoPhi_def C B μ ψ lam₀ α Γ x₀ ρ z j).symm

/-- Descent inequality $\|x_{j+1} - z\|^2 \le \|x_j - z\|^2 - \xi_j + \Phi_j$ valid for all
$j \in \mathbb{N}$. -/
theorem norm_algoX_succ_sub_sq_le_sub_xi_add_phi [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {B : H → H}
    (hpseudo : GameTheory.IsPseudoMonotoneOperatorOn C B) {μ ψ lam₀ : ℝ} (hμ : 0 < μ)
    (hψ : 0 < ψ) {L : NNReal} (hL : 0 < L) (hlam₀ : 0 < lam₀) (hB : LipschitzWith L B)
    {α Γ : ℕ → ℝ} (x₀ ρ : H) {j : ℕ} (hα : α j ∈ Set.Ioo 0 1) (hΓ : 0 ≤ Γ j)
    {z : H} (hz : z ∈ vipSet C B) :
    ‖algoX C B μ ψ lam₀ α Γ x₀ ρ (j + 1) - z‖ ^ 2 ≤
      ‖algoX C B μ ψ lam₀ α Γ x₀ ρ j - z‖ ^ 2 - algoXi C B μ ψ lam₀ α Γ x₀ ρ j +
        algoPhi C B μ ψ lam₀ α Γ x₀ ρ z j := by
  have h := norm_algoX_succ_sub_sq_le hC_ne hC_closed hC_conv hpseudo hμ hψ hL hlam₀ hB
    x₀ ρ hα hΓ hz
  have hdrop : (1 - α j) * ‖algoX C B μ ψ lam₀ α Γ x₀ ρ j - z‖ ^ 2 ≤
      ‖algoX C B μ ψ lam₀ α Γ x₀ ρ j - z‖ ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) (by linarith [hα.1])
  rw [algoXi_def, algoPhi_def]; linarith

/-- Eventual nonnegativity of the dissipation sequence $\xi_j$ under $\mu \in (0, 1)$,
$\alpha_j \in (0, 1)$, and $\Gamma_j \to 0$. -/
theorem eventually_algoXi_nonneg (C : Set H) (B : H → H) {μ : ℝ} (ψ : ℝ) {lam₀ : ℝ}
    (hμ : μ ∈ Set.Ioo 0 1) {L : NNReal} (hL : 0 < L) (hlam₀ : 0 < lam₀)
    (hB : LipschitzWith L B) {α Γ : ℕ → ℝ} (hα : ∀ j, α j ∈ Set.Ioo 0 1)
    (hΓ : Tendsto Γ atTop (𝓝 0)) (x₀ ρ : H) :
    ∀ᶠ j in atTop, 0 ≤ algoXi C B μ ψ lam₀ α Γ x₀ ρ j :=
  (eventually_pos_algoQ C B ψ hμ hL hlam₀ hB α hΓ x₀ ρ).mono fun j hq ↦ by
    rw [algoXi_def]; exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (hα j).2.le) hq.le)
      (add_nonneg (sq_nonneg _) (sq_nonneg _))

private lemma norm_algoX_succ_sub_sq_le_one_sub_add_pert_of_algoQ_nonneg [CompleteSpace H]
    {C : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {B : H → H} (hpseudo : GameTheory.IsPseudoMonotoneOperatorOn C B) {μ ψ lam₀ : ℝ}
    (hμ : 0 < μ) (hψ : 0 < ψ) {L : NNReal} (hL : 0 < L) (hlam₀ : 0 < lam₀)
    (hB : LipschitzWith L B) {α Γ : ℕ → ℝ} (x₀ ρ : H) {j : ℕ} (hα : α j ∈ Set.Ioo 0 1)
    (hΓ : 0 ≤ Γ j) {z : H} (hz : z ∈ vipSet C B)
    (hq : 0 ≤ algoQ C B μ ψ lam₀ α Γ x₀ ρ j) :
    ‖algoX C B μ ψ lam₀ α Γ x₀ ρ (j + 1) - z‖ ^ 2 ≤
      (1 - α j) * ‖algoX C B μ ψ lam₀ α Γ x₀ ρ j - z‖ ^ 2 +
        α j * (2 * (α j * ‖ρ - z‖ ^ 2 +
          (1 - α j) * inner ℝ (ρ - z) (algoY C B μ ψ lam₀ α Γ x₀ ρ j - z))) +
        (1 - α j) * algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j * Γ j := by
  have hsub : (1 - α j) • (algoY C B μ ψ lam₀ α Γ x₀ ρ j - z) + α j • (ρ - z) =
      algoX C B μ ψ lam₀ α Γ x₀ ρ (j + 1) - z := by rw [algoX_succ]; module
  have hineq := norm_add_sq_le_norm_sq_add_two_inner
    ((1 - α j) • (algoY C B μ ψ lam₀ α Γ x₀ ρ j - z)) (α j • (ρ - z))
  rw [hsub] at hineq
  have hleft_norm : ‖(1 - α j) • (algoY C B μ ψ lam₀ α Γ x₀ ρ j - z)‖ ^ 2 =
      (1 - α j) ^ 2 * ‖algoY C B μ ψ lam₀ α Γ x₀ ρ j - z‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hα.2.le), mul_pow]
  have hinner_eq : inner ℝ (algoX C B μ ψ lam₀ α Γ x₀ ρ (j + 1) - z) (α j • (ρ - z)) =
      α j * (α j * ‖ρ - z‖ ^ 2 +
        (1 - α j) * inner ℝ (ρ - z) (algoY C B μ ψ lam₀ α Γ x₀ ρ j - z)) := by
    rw [← hsub, real_inner_smul_right, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm (algoY C B μ ψ lam₀ α Γ x₀ ρ j - z) (ρ - z)]; ring
  have hsq_le : (1 - α j) ^ 2 * ‖algoY C B μ ψ lam₀ α Γ x₀ ρ j - z‖ ^ 2 ≤
      (1 - α j) * ‖algoY C B μ ψ lam₀ α Γ x₀ ρ j - z‖ ^ 2 :=
    mul_le_mul_of_nonneg_right
      (by nlinarith [sub_nonneg.mpr hα.2.le, show 1 - α j ≤ 1 by linarith [hα.1]]) (sq_nonneg _)
  have hy := norm_algoY_sub_sq_le hC_ne hC_closed hC_conv hpseudo hμ hψ hL hlam₀ hB α x₀ ρ hΓ hz
  have hqd_nonneg : 0 ≤ algoQ C B μ ψ lam₀ α Γ x₀ ρ j *
      (‖algoX C B μ ψ lam₀ α Γ x₀ ρ j - algoW C B μ ψ lam₀ α Γ x₀ ρ j‖ ^ 2 +
        ‖algoW C B μ ψ lam₀ α Γ x₀ ρ j - algoY C B μ ψ lam₀ α Γ x₀ ρ j‖ ^ 2) :=
    mul_nonneg hq (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hmul_y : (1 - α j) * ‖algoY C B μ ψ lam₀ α Γ x₀ ρ j - z‖ ^ 2 ≤
      (1 - α j) * ‖algoX C B μ ψ lam₀ α Γ x₀ ρ j - z‖ ^ 2 +
        (1 - α j) * algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j * Γ j := by
    have h := mul_le_mul_of_nonneg_left (show ‖algoY C B μ ψ lam₀ α Γ x₀ ρ j - z‖ ^ 2 ≤
        ‖algoX C B μ ψ lam₀ α Γ x₀ ρ j - z‖ ^ 2 + algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j * Γ j by
      linarith) (sub_nonneg.mpr hα.2.le)
    linarith
  linarith

/-- One-step inequality $\|x_{j+1} - z\|^2 \le (1 - \alpha_j)\|x_j - z\|^2 + \alpha_j V_j$
whenever $q_j \ge 0$ and $\alpha_j \in (0, 1)$. -/
theorem norm_algoX_succ_sub_sq_le_one_sub_add_mul_V_of_algoQ_nonneg [CompleteSpace H]
    {C : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {B : H → H} (hpseudo : GameTheory.IsPseudoMonotoneOperatorOn C B) {μ ψ lam₀ : ℝ}
    (hμ : 0 < μ) (hψ : 0 < ψ) {L : NNReal} (hL : 0 < L) (hlam₀ : 0 < lam₀)
    (hB : LipschitzWith L B) {α Γ : ℕ → ℝ} (x₀ ρ : H) {j : ℕ} (hα : α j ∈ Set.Ioo 0 1)
    (hΓ : 0 ≤ Γ j) {z : H} (hz : z ∈ vipSet C B)
    (hq : 0 ≤ algoQ C B μ ψ lam₀ α Γ x₀ ρ j) :
    ‖algoX C B μ ψ lam₀ α Γ x₀ ρ (j + 1) - z‖ ^ 2 ≤
      (1 - α j) * ‖algoX C B μ ψ lam₀ α Γ x₀ ρ j - z‖ ^ 2 +
        α j * algoV C B μ ψ lam₀ α Γ x₀ ρ z j := by
  have h := norm_algoX_succ_sub_sq_le_one_sub_add_pert_of_algoQ_nonneg hC_ne hC_closed hC_conv
    hpseudo hμ hψ hL hlam₀ hB x₀ ρ hα hΓ hz hq
  have hcancel : α j * ((1 - α j) * (algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j / α j) * Γ j) =
      (1 - α j) * algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j * Γ j := by
    have hα_ne : α j ≠ 0 := hα.1.ne'; field_simp
  rw [algoV_def]; linarith

/-- Eventual inequality $\|x_{j+1} - z\|^2 \le (1 - \alpha_j)\|x_j - z\|^2 + \alpha_j V_j$
for large $j$ when $\sum_{j=0}^\infty \Gamma_j < \infty$. -/
theorem eventually_norm_algoX_succ_sub_sq_le_one_sub_add_mul_V [CompleteSpace H]
    {C : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {B : H → H} (hpseudo : GameTheory.IsPseudoMonotoneOperatorOn C B) {μ : ℝ} (ψ : ℝ)
    {lam₀ : ℝ} (hμ : μ ∈ Set.Ioo 0 1) (hψ : 0 < ψ) {L : NNReal} (hL : 0 < L)
    (hlam₀ : 0 < lam₀) (hB : LipschitzWith L B) {α Γ : ℕ → ℝ}
    (hα : ∀ j, α j ∈ Set.Ioo 0 1) (hΓ₀ : ∀ j, 0 ≤ Γ j) (hΓ_sum : Summable Γ)
    (x₀ ρ : H) {z : H} (hz : z ∈ vipSet C B) :
    ∀ᶠ j in atTop, ‖algoX C B μ ψ lam₀ α Γ x₀ ρ (j + 1) - z‖ ^ 2 ≤
      (1 - α j) * ‖algoX C B μ ψ lam₀ α Γ x₀ ρ j - z‖ ^ 2 +
        α j * algoV C B μ ψ lam₀ α Γ x₀ ρ z j :=
  (eventually_pos_algoQ C B ψ hμ hL hlam₀ hB α hΓ_sum.tendsto_atTop_zero x₀ ρ).mono fun j hq ↦
    norm_algoX_succ_sub_sq_le_one_sub_add_mul_V_of_algoQ_nonneg hC_ne hC_closed hC_conv
      hpseudo hμ.1 hψ hL hlam₀ hB x₀ ρ (hα j) (hΓ₀ j) hz hq.le

/-- Eventual additive-perturbation Xu-type inequality avoiding division by $\alpha_j$. -/
theorem eventually_norm_algoX_succ_sub_sq_le_summable_add [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {B : H → H}
    (hpseudo : GameTheory.IsPseudoMonotoneOperatorOn C B) {μ : ℝ} (ψ : ℝ) {lam₀ : ℝ}
    (hμ : μ ∈ Set.Ioo 0 1) (hψ : 0 < ψ) {L : NNReal} (hL : 0 < L) (hlam₀ : 0 < lam₀)
    (hB : LipschitzWith L B) {α Γ : ℕ → ℝ} (hα : ∀ j, α j ∈ Set.Ioo 0 1)
    (hΓ₀ : ∀ j, 0 ≤ Γ j) (hΓ_sum : Summable Γ) (x₀ ρ : H) {z : H} (hz : z ∈ vipSet C B) :
    ∀ᶠ j in atTop, ‖algoX C B μ ψ lam₀ α Γ x₀ ρ (j + 1) - z‖ ^ 2 ≤
      (1 - α j) * ‖algoX C B μ ψ lam₀ α Γ x₀ ρ j - z‖ ^ 2 +
        α j * (2 * (α j * ‖ρ - z‖ ^ 2 +
          (1 - α j) * inner ℝ (ρ - z) (algoY C B μ ψ lam₀ α Γ x₀ ρ j - z))) +
        (1 - α j) * algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j * Γ j :=
  (eventually_pos_algoQ C B ψ hμ hL hlam₀ hB α hΓ_sum.tendsto_atTop_zero x₀ ρ).mono fun j hq ↦
    norm_algoX_succ_sub_sq_le_one_sub_add_pert_of_algoQ_nonneg hC_ne hC_closed hC_conv
      hpseudo hμ.1 hψ hL hlam₀ hB x₀ ρ (hα j) (hΓ₀ j) hz hq.le

/-- Summability of the additive perturbation term $(1 - \alpha_j) \lambda_j \Gamma_j$. -/
theorem summable_one_sub_mul_algoStepSize_mul_gamma (C : Set H) (B : H → H) {μ : ℝ}
    (ψ : ℝ) {lam₀ : ℝ} (hμ : 0 ≤ μ) (hlam₀ : 0 ≤ lam₀) {α Γ : ℕ → ℝ}
    (hα : ∀ j, α j ∈ Set.Ioo 0 1) (hΓ₀ : ∀ j, 0 ≤ Γ j) (hΓ_sum : Summable Γ) (x₀ ρ : H) :
    Summable (fun j ↦ (1 - α j) * algoStepSize C B μ ψ lam₀ α Γ x₀ ρ j * Γ j) := by
  refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (mul_nonneg (sub_nonneg.mpr (hα j).2.le)
    (algoStepSize_nonneg C B hμ ψ hlam₀ α Γ x₀ ρ j)) (hΓ₀ j)) (fun j ↦ ?_) (hΓ_sum.mul_left lam₀)
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left
    (algoStepSize_nonneg C B hμ ψ hlam₀ α Γ x₀ ρ j) (by linarith [(hα j).1])) (hΓ₀ j)).trans
    (mul_le_mul_of_nonneg_right (algoStepSize_le_init C B μ ψ lam₀ α Γ x₀ ρ j) (hΓ₀ j))

/-- Counterexample showing that the unguarded one-step inequality at $j = 0$ can fail when
$q_0 < 0$: on `ℝ` with `C = Set.univ`, `B = id`, `z = 0`, `ρ = 0`, `Γ = 0`, `μ = 1 / 2`,
`ψ = 1`, `λ₀ = 10`, `α_j = 1 / (j + 2)`, and `x₀ = 1`, all standing assumptions hold while
`‖x₁ - z‖ ^ 2 > (1 - α 0) * ‖x₀ - z‖ ^ 2 + α 0 * V₀`. -/
theorem exists_norm_algoX_succ_sub_sq_gt_strg1_zero_real :
    let C : Set ℝ := Set.univ; let B : ℝ → ℝ := id; let μ : ℝ := 1 / 2
    let ψ : ℝ := 1; let lam₀ : ℝ := 10; let α : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 2)
    let Γ : ℕ → ℝ := 0; let x₀ : ℝ := 1; let ρ : ℝ := 0; let z : ℝ := 0
    C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
      vipSet C B = {0} ∧ z ∈ vipSet C B ∧
      IsPseudoMonotoneOperator B ∧ LipschitzWith 1 B ∧ IsSeqWeakContinuousOn C B ∧
      μ ∈ Set.Ioo 0 1 ∧ (∀ j, α j ∈ Set.Ioo 0 1) ∧
      Tendsto (fun n ↦ ∑ j ∈ range n, α j) atTop atTop ∧ Tendsto α atTop (𝓝 0) ∧
      (∀ j, 0 ≤ Γ j) ∧ Summable Γ ∧ 0 < ψ ∧ 0 < lam₀ ∧
      (1 - α 0) * ‖algoX C B μ ψ lam₀ α Γ x₀ ρ 0 - z‖ ^ 2 +
        α 0 * algoV C B μ ψ lam₀ α Γ x₀ ρ z 0 <
        ‖algoX C B μ ψ lam₀ α Γ x₀ ρ 1 - z‖ ^ 2 := by
  intro C B μ ψ lam₀ α Γ x₀ ρ z
  have hstrong : IsStronglyMonotoneOperator 1 B :=
    isStronglyMonotoneOperator_iff_on_univ.mpr (GameTheory.isStronglyMonotoneOperatorOn_one_id _)
  have hweak : IsSeqWeakContinuousOn C B := by
    rw [isSeqWeakContinuousOn_iff]; intro _ _ _ _ hw; exact hw
  obtain ⟨hα_mem, hα_div, hα_lim⟩ := harm_alpha_prop
  have hθ0 : algoTheta C B μ ψ lam₀ α Γ x₀ ρ 0 = 0 := by rw [algoTheta_eq]; simp [Γ]
  have hd1 : algoDir C B μ ψ lam₀ α Γ x₀ ρ 1 = -1 := by
    rw [algoDir_succ, algoX_zero, hθ0, zero_smul, add_zero]; simp [B, x₀]
  have hw0 : algoW C B μ ψ lam₀ α Γ x₀ ρ 0 = -9 := by
    rw [algoW_eq, algoX_zero, algoStepSize_zero, hd1,
      nearestPointProj_eq_self_of_mem (Set.mem_univ _)]; norm_num [x₀, lam₀]
  have hT0 : segmHalfSpace C B μ ψ lam₀ α Γ x₀ ρ 0 = Set.univ := by
    ext u; rw [mem_segmHalfSpace_iff, algoX_zero, algoStepSize_zero, hd1, hw0]
    simp only [x₀, lam₀, smul_eq_mul, RCLike.inner_apply, conj_trivial, Set.mem_univ, iff_true]
    linarith
  have hy0 : algoY C B μ ψ lam₀ α Γ x₀ ρ 0 = 91 := by
    rw [algoY_eq, hT0, algoX_zero, algoStepSize_zero, hw0,
      nearestPointProj_eq_self_of_mem (Set.mem_univ _)]; norm_num [B, x₀, lam₀]
  have hx1 : algoX C B μ ψ lam₀ α Γ x₀ ρ 1 = 91 / 2 := by rw [algoX_succ, hy0]; norm_num [α, ρ]
  have hV0 : algoV C B μ ψ lam₀ α Γ x₀ ρ z 0 = 0 := by rw [algoV_def]; simp [Γ, ρ, z]
  refine ⟨⟨0, Set.mem_univ 0⟩, isClosed_univ, convex_univ, vipSet_univ_id_real,
    by dsimp only [C, B, z]; rw [vipSet_univ_id_real]; rfl,
    IsStronglyMonotoneOperator.isPseudoMonotoneOperator hstrong zero_le_one,
    LipschitzWith.id, hweak, ⟨by norm_num, by norm_num⟩, hα_mem, hα_div, hα_lim,
    fun _ ↦ le_rfl, summable_zero, by norm_num, by norm_num, ?_⟩
  rw [algoX_zero, hx1, hV0]; norm_num [α, x₀, z]

end DescentInequalities

end Papers.arxiv_2505_03614
