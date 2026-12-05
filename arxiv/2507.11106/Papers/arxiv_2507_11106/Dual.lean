module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Inmaculada Espejo, Raúl
   Páez, Antonio M. Rodríguez-Chía, "A Mathematical Optimization Approach to Multisphere
   Support Vector Data Description", arXiv:2507.11106, https://arxiv.org/abs/2507.11106.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11106.Primal

import PaperLib.Optimization.Minimax.SionMinimax

/-!
# Kernelized Dual MSVDD Reformulation, Strong Equivalence, and Single-Sphere SVDD

Formalization of Section 3.1 ("Dual Reformulation") of Blanco, Espejo, Páez, and
Rodríguez-Chía (`arXiv:2507.11106`):

1. **Feature-space and kernelized dual MSVDD formulations**:
   - Feature-space formulation $\mathrm{(F^{\Phi}_{MSVDD})}$ (`IsFeatureMSVDDFeasible`,
     `IsFeatureMSVDDOptimal`) with cluster-size constraints $\sum_{i \in N} C z_{ij} \ge 1$.
   - Kernel quadratic form `kernelQuadForm` representing
     $\|\Phi(\mathbf{y}) - \sum_{k \in N} \alpha_k \Phi(\mathbf{x}_k)\|^2$ via a kernel
     $\mathcal{K}(\mathbf{x}, \mathbf{y}) = \langle \Phi(\mathbf{x}), \Phi(\mathbf{y}) \rangle$,
     together with the sign-corrected big-$M$ constant `kernelBigM` $\Delta_i$
     (`kernelQuadForm_le_kernelBigM`) and kernelized dual formulation
     $\mathrm{(F^{\mathcal{K}}_{MSVDD})}$ (`IsKernelMSVDDFeasible`, `IsKernelMSVDDOptimal`).
2. **Strong primal-dual equivalence (Theorem 3.1)**:
   - Explicit primal-to-dual and dual-to-primal optimal solution reconstructions
     (`isFeatureMSVDDOptimal_of_isKernelMSVDDOptimal`,
     `isKernelMSVDDOptimal_of_isFeatureMSVDDOptimal`) and exact optimal-value equality
     (`feature_msvdd_dual_equivalence`), proved via Sion's minimax theorem on the compact
     box-simplex multiplier set.
3. **Kernelized decision rule (Remark 3.2)**:
   - Equivalence of the primal feature-space outlier rule and the kernelized dual decision rule
     (`kernelMsvddDecisionRule`, `kernelMsvddDecisionRule_eq_primal`).
4. **Equivalence with classical dual SVDD for $p = 1$ (Proposition 3.4)**:
   - Equivalence between single-sphere $\mathrm{(F_1^{\mathcal{K}}_{MSVDD})}$ and Tax–Duin's
     classical dual SVDD formulation $\mathrm{(F^{\mathcal{K}}_{DSVDD})}$
     (`IsClassicalDualSVDDFeasible`, `classicalDualSVDDObj`, `IsClassicalDualSVDDOptimal`,
     `single_sphere_kernel_msvdd_equiv_classical_dual`).

## Main declarations

- `Papers.«arxiv-2507.11106».IsFeatureMSVDDFeasible`,
  `Papers.«arxiv-2507.11106».IsFeatureMSVDDOptimal`.
- `Papers.«arxiv-2507.11106».kernelQuadForm`,
  `Papers.«arxiv-2507.11106».norm_sub_weightedSum_sq_eq_kernelQuadForm`,
  `Papers.«arxiv-2507.11106».kernelPi`,
  `Papers.«arxiv-2507.11106».kernelBigM`,
  `Papers.«arxiv-2507.11106».paperKernelBigM`,
  `Papers.«arxiv-2507.11106».kernelQuadForm_le_kernelBigM`.
- `Papers.«arxiv-2507.11106».IsKernelMSVDDFeasible`,
  `Papers.«arxiv-2507.11106».IsKernelMSVDDOptimal`,
  `Papers.«arxiv-2507.11106».kernelMsvddDecisionRule`,
  `Papers.«arxiv-2507.11106».kernelMsvddDecisionRule_eq_primal`.
- `Papers.«arxiv-2507.11106».isFeatureMSVDDOptimal_of_isKernelMSVDDOptimal`,
  `Papers.«arxiv-2507.11106».isKernelMSVDDOptimal_of_isFeatureMSVDDOptimal`,
  `Papers.«arxiv-2507.11106».feature_msvdd_dual_equivalence`,
  `Papers.«arxiv-2507.11106».feature_msvdd_dual_equivalence_kernelBigM`,
  `Papers.«arxiv-2507.11106».feature_msvdd_exists_optimal_iff_kernel_exists_optimal`,
  `Papers.«arxiv-2507.11106».feature_msvdd_exists_optimal_iff_kernel_exists_optimal_kernelBigM`,
  `Papers.«arxiv-2507.11106».msvddPrimalObj_eq_of_isFeatureMSVDDOptimal_of_isKernelMSVDDOptimal`,
  `Papers.«arxiv-2507.11106».radius_nonneg_of_isFeatureMSVDDOptimal_of_gt`,
  `Papers.«arxiv-2507.11106».exists_isFeatureMSVDDOptimal_radius_nonneg`,
  `Papers.«arxiv-2507.11106».exists_isKernelMSVDDOptimal_radius_nonneg`.
- `Papers.«arxiv-2507.11106».IsClassicalDualSVDDFeasible`,
  `Papers.«arxiv-2507.11106».classicalDualSVDDObj`,
  `Papers.«arxiv-2507.11106».IsClassicalDualSVDDOptimal`,
  `Papers.«arxiv-2507.11106».classicalDualSVDDObj_le_msvddPrimalObj_fin1`,
  `Papers.«arxiv-2507.11106».single_sphere_kernel_msvdd_equiv_classical_dual`,
  `Papers.«arxiv-2507.11106».not_isClassicalDualSVDDFeasible_of_sum_C_lt_one`,
  `Papers.«arxiv-2507.11106».not_isKernelMSVDDFeasible_fin1_of_sum_C_lt_one`.

## Source correspondence

Anchored to `MSVDD_arxiv.tex` (`arXiv:2507.11106`, Section 3.1):
- Feature-space formulation $\mathrm{(F^{\Phi}_{MSVDD})}$ (`\label{msvdd:p2}`–`\label{msvdd:36}`):
  `IsFeatureMSVDDFeasible`, `IsFeatureMSVDDOptimal`.
- Kernel dual formulation $\mathrm{(F^{\mathcal{K}}_{MSVDD})}$
  (`\label{dual_ctr}`–`\label{sumalpha}`): `kernelQuadForm`, `kernelPi`, `kernelBigM`,
  `IsKernelMSVDDFeasible`, `IsKernelMSVDDOptimal`.
- Theorem 3.1: `isFeatureMSVDDOptimal_of_isKernelMSVDDOptimal`,
  `isKernelMSVDDOptimal_of_isFeatureMSVDDOptimal`, `feature_msvdd_dual_equivalence`,
  `feature_msvdd_dual_equivalence_kernelBigM`,
  `feature_msvdd_exists_optimal_iff_kernel_exists_optimal`,
  `feature_msvdd_exists_optimal_iff_kernel_exists_optimal_kernelBigM`,
  `msvddPrimalObj_eq_of_isFeatureMSVDDOptimal_of_isKernelMSVDDOptimal`,
  `radius_nonneg_of_isFeatureMSVDDOptimal_of_gt`, `exists_isFeatureMSVDDOptimal_radius_nonneg`,
  `exists_isKernelMSVDDOptimal_radius_nonneg`.
- Remark 3.2: `kernelMsvddDecisionRule`, `kernelMsvddDecisionRule_eq_primal`.
- Proposition 3.4 (`\label{unajdual_ctr}`–`\label{unajalphaC}`):
  `IsClassicalDualSVDDFeasible`, `classicalDualSVDDObj`, `IsClassicalDualSVDDOptimal`,
  `classicalDualSVDDObj_le_msvddPrimalObj_fin1`, `single_sphere_kernel_msvdd_equiv_classical_dual`,
  `not_isClassicalDualSVDDFeasible_of_sum_C_lt_one`,
  `not_isKernelMSVDDFeasible_fin1_of_sum_C_lt_one`.

## Formalization notes

In `MSVDD_arxiv.tex` Section 3.1, the display formula for $\Delta_i$ in Theorem 3.1 writes
`+ 2 \sum_{k \in N} \pi_{ik} \K(\x_i, \x_k)` instead of
`- 2 \sum_{k \in N} \pi_{ik} \K(\x_i, \x_k)` (where $\pi_{ik} = C$ if $\K(\x_i, \x_k) < 0$ and
$0$ otherwise). We define both `paperKernelBigM` (verbatim source formula) and `kernelBigM`
(sign-corrected formula), prove `kernelQuadForm_le_kernelBigM`, and document the counterexample
for `paperKernelBigM` in `Witnesses.lean` and `Papers/arxiv-2507.11106/README.md`
(`## Formalization Notes`).
-/

@[expose] public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2507_11106

/-! ### Feature-Space Formulation $\mathrm{(F^{\Phi}_{MSVDD})}$ and Kernel Quadratic Form -/

section Formulations

variable {X H ι κ : Type*}

/-- Feasibility predicate for the feature-space MSVDD formulation $\mathrm{(F^{\Phi}_{MSVDD})}$
with feature map $\Phi : X \to H$, big-$M$ bounds $\Delta_i$, and cluster-size constraints
$\sum_{i \in N} C z_{ij} \ge 1$. -/
def IsFeatureMSVDDFeasible [NormedAddCommGroup H] [Fintype ι] [Fintype κ]
    (Φ : X → H) (x : ι → X) (Δ : ι → ℝ) (C : ℝ)
    (R : κ → ℝ) (c : κ → H) (ξ : ι → ℝ) (z : ι → κ → ℝ) : Prop :=
  (∀ i : ι, 0 ≤ ξ i) ∧
  (∀ i : ι, ∀ j : κ, z i j = 0 ∨ z i j = 1) ∧
  (∀ i : ι, ∑ j : κ, z i j = 1) ∧
  (∀ i : ι, ∀ j : κ, ‖Φ (x i) - c j‖ ^ 2 ≤ R j + ξ i + Δ i * (1 - z i j)) ∧
  (∀ j : κ, 1 ≤ ∑ i : ι, C * z i j)

lemma isFeatureMSVDDFeasible_def [NormedAddCommGroup H] [Fintype ι] [Fintype κ]
    (Φ : X → H) (x : ι → X) (Δ : ι → ℝ) (C : ℝ)
    (R : κ → ℝ) (c : κ → H) (ξ : ι → ℝ) (z : ι → κ → ℝ) :
    IsFeatureMSVDDFeasible Φ x Δ C R c ξ z =
      ((∀ i : ι, 0 ≤ ξ i) ∧ (∀ i : ι, ∀ j : κ, z i j = 0 ∨ z i j = 1) ∧
        (∀ i : ι, ∑ j : κ, z i j = 1) ∧
        (∀ i : ι, ∀ j : κ, ‖Φ (x i) - c j‖ ^ 2 ≤ R j + ξ i + Δ i * (1 - z i j)) ∧
        (∀ j : κ, 1 ≤ ∑ i : ι, C * z i j)) := rfl

/-- Optimality predicate for the feature-space formulation $\mathrm{(F^{\Phi}_{MSVDD})}$. -/
def IsFeatureMSVDDOptimal [NormedAddCommGroup H] [Fintype ι] [Fintype κ]
    (Φ : X → H) (x : ι → X) (Δ : ι → ℝ) (C : ℝ)
    (R : κ → ℝ) (c : κ → H) (ξ : ι → ℝ) (z : ι → κ → ℝ) : Prop :=
  IsFeatureMSVDDFeasible Φ x Δ C R c ξ z ∧
    ∀ (R' : κ → ℝ) (c' : κ → H) (ξ' : ι → ℝ) (z' : ι → κ → ℝ),
      IsFeatureMSVDDFeasible Φ x Δ C R' c' ξ' z' →
        msvddPrimalObj C R ξ ≤ msvddPrimalObj C R' ξ'

/-- Equation lemma unfolding `IsFeatureMSVDDOptimal`. -/
lemma isFeatureMSVDDOptimal_def [NormedAddCommGroup H] [Fintype ι] [Fintype κ]
    (Φ : X → H) (x : ι → X) (Δ : ι → ℝ) (C : ℝ)
    (R : κ → ℝ) (c : κ → H) (ξ : ι → ℝ) (z : ι → κ → ℝ) :
    IsFeatureMSVDDOptimal Φ x Δ C R c ξ z =
      (IsFeatureMSVDDFeasible Φ x Δ C R c ξ z ∧
        ∀ (R' : κ → ℝ) (c' : κ → H) (ξ' : ι → ℝ) (z' : ι → κ → ℝ),
          IsFeatureMSVDDFeasible Φ x Δ C R' c' ξ' z' →
            msvddPrimalObj C R ξ ≤ msvddPrimalObj C R' ξ') := rfl

/-- Kernelized squared distance
$\mathcal{K}(\mathbf{y}, \mathbf{y}) - 2 \sum_{k \in N} \alpha_k \mathcal{K}(\mathbf{y},
\mathbf{x}_k) + \sum_{k \in N} \sum_{l \in N} \alpha_k \alpha_l
\mathcal{K}(\mathbf{x}_k, \mathbf{x}_l)$. -/
def kernelQuadForm [Fintype ι] (K : X → X → ℝ) (x : ι → X) (α : ι → ℝ) (y : X) : ℝ :=
  K y y - 2 * ∑ k : ι, α k * K y (x k) + ∑ k : ι, ∑ l : ι, α k * α l * K (x k) (x l)

lemma kernelQuadForm_def [Fintype ι] (K : X → X → ℝ) (x : ι → X) (α : ι → ℝ) (y : X) :
    kernelQuadForm K x α y =
      K y y - 2 * ∑ k : ι, α k * K y (x k) +
        ∑ k : ι, ∑ l : ι, α k * α l * K (x k) (x l) := rfl

/-- Exact inner-product expansion identifying $\|\Phi(\mathbf{y}) - \sum_{k \in N} \alpha_k
\Phi(\mathbf{x}_k)\|^2$ with `kernelQuadForm K x α y` whenever $\mathcal{K}(\mathbf{a},
\mathbf{b}) = \langle \Phi(\mathbf{a}), \Phi(\mathbf{b}) \rangle$. -/
theorem norm_sub_weightedSum_sq_eq_kernelQuadForm [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype ι] {Φ : X → H} {K : X → X → ℝ}
    (hK : ∀ a b : X, K a b = ⟪Φ a, Φ b⟫_ℝ) (x : ι → X) (α : ι → ℝ) (y : X) :
    ‖Φ y - ∑ k : ι, α k • Φ (x k)‖ ^ 2 = kernelQuadForm K x α y := by
  rw [norm_sub_sq_real, kernelQuadForm_def, hK y y, real_inner_self_eq_norm_sq]
  have h1 : ⟪Φ y, ∑ k : ι, α k • Φ (x k)⟫_ℝ = ∑ k : ι, α k * K y (x k) := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_smul_right, hK y (x k)]
  have h2 :
      ⟪∑ k : ι, α k • Φ (x k), ∑ l : ι, α l • Φ (x l)⟫_ℝ =
        ∑ k : ι, ∑ l : ι, α k * α l * K (x k) (x l) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, hK (x k) (x l)]
    ring
  rw [← real_inner_self_eq_norm_sq (∑ k : ι, α k • Φ (x k)), h1, h2]

/-- Auxiliary sign indicator $\pi_{ik} = C$ if $\mathcal{K}(\mathbf{x}_i, \mathbf{x}_k) < 0$ and
$0$ otherwise. -/
noncomputable def kernelPi (K : X → X → ℝ) (C : ℝ) (x : ι → X) (i k : ι) : ℝ :=
  if K (x i) (x k) < 0 then C else 0

/-- Equation lemma unfolding `kernelPi`. -/
lemma kernelPi_def (K : X → X → ℝ) (C : ℝ) (x : ι → X) (i k : ι) :
    kernelPi K C x i k = if K (x i) (x k) < 0 then C else 0 := rfl

/-- Sign-corrected kernel big-$M$ constant
$\Delta_i := \mathcal{K}(\mathbf{x}_i, \mathbf{x}_i) - 2 \sum_{k \in N} \pi_{ik}
\mathcal{K}(\mathbf{x}_i, \mathbf{x}_k) + \sum_{k \in N} \sum_{l \in N} (C - \pi_{kl})^2
\mathcal{K}(\mathbf{x}_k, \mathbf{x}_l)$. -/
noncomputable def kernelBigM [Fintype ι] (K : X → X → ℝ) (C : ℝ) (x : ι → X) (i : ι) : ℝ :=
  K (x i) (x i) - 2 * ∑ k : ι, kernelPi K C x i k * K (x i) (x k) +
    ∑ k : ι, ∑ l : ι, (C - kernelPi K C x k l) ^ 2 * K (x k) (x l)

/-- Equation lemma unfolding `kernelBigM`. -/
lemma kernelBigM_def [Fintype ι] (K : X → X → ℝ) (C : ℝ) (x : ι → X) (i : ι) :
    kernelBigM K C x i =
      K (x i) (x i) - 2 * ∑ k : ι, kernelPi K C x i k * K (x i) (x k) +
        ∑ k : ι, ∑ l : ι, (C - kernelPi K C x k l) ^ 2 * K (x k) (x l) := rfl

/-- Uncorrected kernel big-$M$ formula with `+ 2 * ∑ k, π_{ik} K(x_i, x_k)` instead of
`- 2 * ∑ k, π_{ik} K(x_i, x_k)`. -/
noncomputable def paperKernelBigM [Fintype ι] (K : X → X → ℝ) (C : ℝ) (x : ι → X) (i : ι) : ℝ :=
  K (x i) (x i) + 2 * ∑ k : ι, kernelPi K C x i k * K (x i) (x k) +
    ∑ k : ι, ∑ l : ι, (C - kernelPi K C x k l) ^ 2 * K (x k) (x l)

/-- Equation lemma unfolding `paperKernelBigM`. -/
lemma paperKernelBigM_def [Fintype ι] (K : X → X → ℝ) (C : ℝ) (x : ι → X) (i : ι) :
    paperKernelBigM K C x i =
      K (x i) (x i) + 2 * ∑ k : ι, kernelPi K C x i k * K (x i) (x k) +
        ∑ k : ι, ∑ l : ι, (C - kernelPi K C x k l) ^ 2 * K (x k) (x l) := rfl

/-- For any box-constrained multipliers $0 \le \alpha_k \le C$ ($C \ge 0$),
`kernelQuadForm K x α (x i)` is bounded above by `kernelBigM K C x i`. -/
theorem kernelQuadForm_le_kernelBigM [Fintype ι] (K : X → X → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (x : ι → X) {α : ι → ℝ} (hα : ∀ k : ι, 0 ≤ α k ∧ α k ≤ C) (i : ι) :
    kernelQuadForm K x α (x i) ≤ kernelBigM K C x i := by
  rw [kernelQuadForm_def, kernelBigM_def]
  refine add_le_add ?_ (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_)
  · have hlin : ∑ k : ι, -(α k * K (x i) (x k)) ≤
        ∑ k : ι, -(kernelPi K C x i k * K (x i) (x k)) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      simp only [kernelPi]
      split_ifs with hneg
      · nlinarith [(hα k).2]
      · nlinarith [(hα k).1]
    rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib] at hlin
    linarith
  · simp only [kernelPi]
    split_ifs with hneg
    · have h0 : (C - C) ^ 2 * K (x k) (x l) = 0 := by ring
      rw [h0]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (hα k).1 (hα l).1) hneg.le
    · rw [sub_zero]
      have hprod : α k * α l ≤ C ^ 2 := by nlinarith [(hα k).1, (hα k).2, (hα l).1, (hα l).2]
      exact mul_le_mul_of_nonneg_right hprod (not_lt.mp hneg)

/-- Feasibility predicate for the kernelized dual MSVDD formulation
$\mathrm{(F^{\mathcal{K}}_{MSVDD})}$. -/
def IsKernelMSVDDFeasible [Fintype ι] [Fintype κ] (K : X → X → ℝ) (x : ι → X)
    (Δ : ι → ℝ) (C : ℝ) (R : κ → ℝ) (ξ : ι → ℝ) (α : ι → κ → ℝ) (z : ι → κ → ℝ) : Prop :=
  (∀ i : ι, 0 ≤ ξ i) ∧
  (∀ i : ι, ∀ j : κ, z i j = 0 ∨ z i j = 1) ∧
  (∀ i : ι, ∑ j : κ, z i j = 1) ∧
  (∀ i : ι, ∀ j : κ, kernelQuadForm K x (fun k ↦ α k j) (x i) ≤ R j + ξ i + Δ i * (1 - z i j)) ∧
  (∀ i : ι, ∀ j : κ, 0 ≤ α i j ∧ α i j ≤ C * z i j) ∧
  (∀ j : κ, ∑ i : ι, α i j = 1)

/-- Equation lemma unfolding `IsKernelMSVDDFeasible`. -/
lemma isKernelMSVDDFeasible_def [Fintype ι] [Fintype κ] (K : X → X → ℝ) (x : ι → X)
    (Δ : ι → ℝ) (C : ℝ) (R : κ → ℝ) (ξ : ι → ℝ) (α : ι → κ → ℝ) (z : ι → κ → ℝ) :
    IsKernelMSVDDFeasible K x Δ C R ξ α z =
      ((∀ i : ι, 0 ≤ ξ i) ∧
        (∀ i : ι, ∀ j : κ, z i j = 0 ∨ z i j = 1) ∧
        (∀ i : ι, ∑ j : κ, z i j = 1) ∧
        (∀ i : ι, ∀ j : κ,
          kernelQuadForm K x (fun k ↦ α k j) (x i) ≤ R j + ξ i + Δ i * (1 - z i j)) ∧
        (∀ i : ι, ∀ j : κ, 0 ≤ α i j ∧ α i j ≤ C * z i j) ∧
        (∀ j : κ, ∑ i : ι, α i j = 1)) := rfl

/-- Optimality predicate for the kernelized dual MSVDD formulation
$\mathrm{(F^{\mathcal{K}}_{MSVDD})}$. -/
def IsKernelMSVDDOptimal [Fintype ι] [Fintype κ] (K : X → X → ℝ) (x : ι → X)
    (Δ : ι → ℝ) (C : ℝ) (R : κ → ℝ) (ξ : ι → ℝ) (α : ι → κ → ℝ) (z : ι → κ → ℝ) : Prop :=
  IsKernelMSVDDFeasible K x Δ C R ξ α z ∧
    ∀ (R' : κ → ℝ) (ξ' : ι → ℝ) (α' : ι → κ → ℝ) (z' : ι → κ → ℝ),
      IsKernelMSVDDFeasible K x Δ C R' ξ' α' z' →
        msvddPrimalObj C R ξ ≤ msvddPrimalObj C R' ξ'

/-- Equation lemma unfolding `IsKernelMSVDDOptimal`. -/
lemma isKernelMSVDDOptimal_def [Fintype ι] [Fintype κ] (K : X → X → ℝ) (x : ι → X)
    (Δ : ι → ℝ) (C : ℝ) (R : κ → ℝ) (ξ : ι → ℝ) (α : ι → κ → ℝ) (z : ι → κ → ℝ) :
    IsKernelMSVDDOptimal K x Δ C R ξ α z =
      (IsKernelMSVDDFeasible K x Δ C R ξ α z ∧
        ∀ (R' : κ → ℝ) (ξ' : ι → ℝ) (α' : ι → κ → ℝ) (z' : ι → κ → ℝ),
          IsKernelMSVDDFeasible K x Δ C R' ξ' α' z' →
            msvddPrimalObj C R ξ ≤ msvddPrimalObj C R' ξ') := rfl

/-- Kernelized dual outlier decision rule, evaluating membership in the induced feature
hyperspheres exclusively via the kernel $\mathcal{K}$. -/
noncomputable def kernelMsvddDecisionRule [Fintype ι] (K : X → X → ℝ) (x : ι → X)
    (α : ι → κ → ℝ) (R : κ → ℝ) (y : X) : DetectionLabel := by
  classical
  exact if ∃ j : κ, kernelQuadForm K x (fun k ↦ α k j) y ≤ R j then DetectionLabel.regular
    else DetectionLabel.outlier

/-- Equation lemma unfolding `kernelMsvddDecisionRule`. -/
lemma kernelMsvddDecisionRule_def [Fintype ι] (K : X → X → ℝ) (x : ι → X)
    (α : ι → κ → ℝ) (R : κ → ℝ) (y : X) :
    kernelMsvddDecisionRule K x α R y =
      @ite _ (∃ j : κ, kernelQuadForm K x (fun k ↦ α k j) y ≤ R j) (Classical.propDecidable _)
        DetectionLabel.regular DetectionLabel.outlier := by
  unfold kernelMsvddDecisionRule
  congr 1

/-- When $\mathcal{K}(\mathbf{a}, \mathbf{b}) = \langle \Phi(\mathbf{a}), \Phi(\mathbf{b})
\rangle$ and $\bar{\mathbf{c}}_j = \sum_{i \in N} \bar{\alpha}_{ij} \Phi(\mathbf{x}_i)$, the
kernelized dual decision rule agrees identically with the primal feature-space decision rule on
every observation $\mathbf{y} \in X$. -/
theorem kernelMsvddDecisionRule_eq_primal [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype ι] {Φ : X → H} {K : X → X → ℝ}
    (hK : ∀ a b : X, K a b = ⟪Φ a, Φ b⟫_ℝ) (x : ι → X) (α : ι → κ → ℝ) (R : κ → ℝ) (y : X) :
    kernelMsvddDecisionRule K x α R y =
      msvddDecisionRule (fun j : κ ↦ ∑ i : ι, α i j • Φ (x i)) R (Φ y) := by
  unfold kernelMsvddDecisionRule
  rw [msvddDecisionRule_def]
  have heq : (∃ j : κ, kernelQuadForm K x (fun k ↦ α k j) y ≤ R j) ↔
      ∃ j : κ, ‖Φ y - ∑ i : ι, α i j • Φ (x i)‖ ^ 2 ≤ R j := by
    refine exists_congr fun j ↦ ?_
    rw [norm_sub_weightedSum_sq_eq_kernelQuadForm hK]
  by_cases h : ∃ j : κ, kernelQuadForm K x (fun k ↦ α k j) y ≤ R j
  · have h' := heq.mp h
    simp [h, h']
  · have h' : ¬ ∃ j : κ, ‖Φ y - ∑ i : ι, α i j • Φ (x i)‖ ^ 2 ≤ R j := fun hc ↦ h (heq.mpr hc)
    simp [h, h']

end Formulations

/-! ### Strong Primal-Dual Duality and Theorem 3.1 -/

section Theorem31

variable {X H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma weighted_variance_identity [Fintype ι] (v : ι → H) (α : ι → ℝ)
    (hsum : ∑ i : ι, α i = 1) (c : H) :
    ∑ i : ι, α i * ‖v i - c‖ ^ 2 =
      ‖c - ∑ i : ι, α i • v i‖ ^ 2 +
        (∑ i : ι, α i * ‖v i‖ ^ 2 - ‖∑ i : ι, α i • v i‖ ^ 2) := by
  set cbar : H := ∑ i : ι, α i • v i
  have h1 : ∑ i : ι, α i * ‖v i - c‖ ^ 2 =
      ∑ i : ι, α i * ‖v i‖ ^ 2 - 2 * ⟪cbar, c⟫_ℝ + ‖c‖ ^ 2 := by
    have hterm : ∀ i : ι, α i * ‖v i - c‖ ^ 2 =
        α i * ‖v i‖ ^ 2 - 2 * ⟪α i • v i, c⟫_ℝ + α i * ‖c‖ ^ 2 := by
      intro i
      rw [norm_sub_sq_real, real_inner_smul_left]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, ← sum_inner, hsum, one_mul]
    rfl
  have h2 : ‖c - cbar‖ ^ 2 = ‖c‖ ^ 2 - 2 * ⟪cbar, c⟫_ℝ + ‖cbar‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  linarith

private lemma single_cluster_weak_duality [Fintype ι] (v : ι → H) {C : ℝ} (hC : 0 ≤ C)
    {w : ι → ℝ} (hw : ∀ i : ι, w i = 0 ∨ w i = 1)
    {R : ℝ} {c : H} {ξ : ι → ℝ} (hξ : ∀ i : ι, 0 ≤ ξ i)
    (hball : ∀ i : ι, w i = 1 → ‖v i - c‖ ^ 2 ≤ R + ξ i)
    {α : ι → ℝ} (hα : ∀ i : ι, 0 ≤ α i ∧ α i ≤ C * w i) (hαsum : ∑ i : ι, α i = 1) :
    ∑ i : ι, α i * ‖v i‖ ^ 2 - ‖∑ i : ι, α i • v i‖ ^ 2 ≤ R + C * ∑ i : ι, ξ i := by
  have hvar := weighted_variance_identity v α hαsum c
  have hnonneg : 0 ≤ ‖c - ∑ i : ι, α i • v i‖ ^ 2 := sq_nonneg _
  have hbound : ∑ i : ι, α i * ‖v i - c‖ ^ 2 ≤ R + C * ∑ i : ι, ξ i := by
    have hterm : ∀ i : ι, α i * ‖v i - c‖ ^ 2 ≤ α i * R + C * ξ i := by
      intro i
      rcases hw i with hw0 | hw1
      · have hα0 : α i = 0 := by
          have := (hα i).2
          rw [hw0, mul_zero] at this
          linarith [(hα i).1]
        rw [hα0, zero_mul, zero_mul, zero_add]
        exact mul_nonneg hC (hξ i)
      · have hb : ‖v i - c‖ ^ 2 ≤ R + ξ i := hball i hw1
        have h1 : α i * ‖v i - c‖ ^ 2 ≤ α i * (R + ξ i) :=
          mul_le_mul_of_nonneg_left hb (hα i).1
        have h2 : α i ≤ C := by
          have := (hα i).2
          rw [hw1, mul_one] at this
          exact this
        have h3 : α i * ξ i ≤ C * ξ i := mul_le_mul_of_nonneg_right h2 (hξ i)
        linarith
    calc
      ∑ i : ι, α i * ‖v i - c‖ ^ 2 ≤ ∑ i : ι, (α i * R + C * ξ i) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (∑ i : ι, α i) * R + C * ∑ i : ι, ξ i := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      _ = R + C * ∑ i : ι, ξ i := by rw [hαsum, one_mul]
  linarith

private lemma single_cluster_inner_minimax [Fintype ι] (d : ι → ℝ) {C : ℝ} (hC : 0 < C)
    {w : ι → ℝ} (hw : ∀ i : ι, w i = 0 ∨ w i = 1)
    {L_val : ℝ} (hL_le : ∀ (R : ℝ) (ξ : ι → ℝ), (∀ i : ι, 0 ≤ ξ i) →
      (∀ i : ι, w i = 1 → d i ≤ R + ξ i) → L_val ≤ R + C * ∑ i : ι, ξ i) :
    ∃ α : ι → ℝ, (∀ i : ι, 0 ≤ α i ∧ α i ≤ C * w i) ∧ ∑ i : ι, α i = 1 ∧
      L_val ≤ ∑ i : ι, α i * d i := by
  let Ybox : Set (ι → ℝ) := {α : ι → ℝ | ∀ i : ι, 0 ≤ α i ∧ α i ≤ C * w i}
  have hw_nn : ∀ i : ι, 0 ≤ w i := fun i ↦ by rcases hw i with h0 | h1 <;> linarith
  have hYbox_ne : Ybox.Nonempty := ⟨0, fun i ↦ ⟨le_rfl, mul_nonneg hC.le (hw_nn i)⟩⟩
  have hYbox_conv : Convex ℝ Ybox := by
    intro α₁ hα₁ α₂ hα₂ a b ha hb hab i
    refine ⟨add_nonneg (mul_nonneg ha (hα₁ i).1) (mul_nonneg hb (hα₂ i).1), ?_⟩
    calc
      a * α₁ i + b * α₂ i ≤ a * (C * w i) + b * (C * w i) :=
        add_le_add (mul_le_mul_of_nonneg_left (hα₁ i).2 ha) (mul_le_mul_of_nonneg_left (hα₂ i).2 hb)
      _ = (a + b) * (C * w i) := by ring
      _ = C * w i := by rw [hab, one_mul]
  have hYbox_comp : IsCompact Ybox := by
    have heq : Ybox = Set.pi Set.univ fun i : ι ↦ Set.Icc (0 : ℝ) (C * w i) := by
      ext α
      simp only [Ybox, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc]
    rw [heq]
    exact isCompact_univ_pi fun i ↦ isCompact_Icc
  let M : ℝ → (ι → ℝ) → ℝ := fun R α ↦ R + ∑ i : ι, α i * (d i - R)
  have hcont_R : ∀ α ∈ Ybox, ContinuousOn (fun R : ℝ ↦ M R α) Set.univ := fun _ _ ↦ by
    dsimp [M]; fun_prop
  have hconv_R : ∀ α ∈ Ybox, ConvexOn ℝ Set.univ (fun R : ℝ ↦ M R α) := by
    intro α _
    refine ⟨convex_univ, fun R₁ _ R₂ _ a b _ _ hab ↦ ?_⟩
    have hlin : M (a * R₁ + b * R₂) α = a * M R₁ α + b * M R₂ α := by
      dsimp [M]
      simp_rw [mul_add, Finset.mul_sum]
      rw [add_add_add_comm, ← Finset.sum_add_distrib]
      have hsum_eq : ∑ i : ι, α i * (d i - (a * R₁ + b * R₂)) =
          ∑ i : ι, (a * (α i * (d i - R₁)) + b * (α i * (d i - R₂))) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hd : d i = (a + b) * d i := by rw [hab, one_mul]
        calc
          α i * (d i - (a * R₁ + b * R₂)) = α i * ((a + b) * d i - (a * R₁ + b * R₂)) := by
            rw [← hd]
          _ = a * (α i * (d i - R₁)) + b * (α i * (d i - R₂)) := by ring
      rw [hsum_eq]
    exact hlin.le
  have hcont_α : ∀ R ∈ (Set.univ : Set ℝ), ContinuousOn (fun α : ι → ℝ ↦ M R α) Ybox :=
    fun _ _ ↦ by dsimp [M]; fun_prop
  have hconc_α : ∀ R ∈ (Set.univ : Set ℝ), ConcaveOn ℝ Ybox (fun α : ι → ℝ ↦ M R α) := by
    intro R _
    refine ⟨hYbox_conv, fun α₁ _ α₂ _ a b _ _ hab ↦ ?_⟩
    have hlin : M R (a • α₁ + b • α₂) = a * M R α₁ + b * M R α₂ := by
      dsimp [M]
      have hconst : R = a * R + b * R := by linear_combination R * hab.symm
      calc
        R + ∑ i : ι, (a * α₁ i + b * α₂ i) * (d i - R) =
            (a * R + b * R) + ∑ i : ι, (a * (α₁ i * (d i - R)) + b * (α₂ i * (d i - R))) := by
          rw [← hconst]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = a * (R + ∑ i : ι, α₁ i * (d i - R)) + b * (R + ∑ i : ι, α₂ i * (d i - R)) := by
          simp_rw [mul_add, Finset.mul_sum]
          rw [add_add_add_comm, ← Finset.sum_add_distrib]
    exact hlin.ge
  obtain ⟨α, hαmem, hminimax⟩ :=
    Optimization.exists_iInf_eq_iInf_iSup_of_convexOn_concaveOn
      hYbox_ne hYbox_conv hYbox_comp hcont_R hconv_R hcont_α hconc_α
  have hrhs_ge : (L_val : EReal) ≤ ⨅ R ∈ (Set.univ : Set ℝ), ⨆ β ∈ Ybox, (M R β : EReal) := by
    refine le_iInf₂ fun R _ ↦ ?_
    let ξ : ι → ℝ := fun i ↦ if w i = 1 then max 0 (d i - R) else 0
    have hξ_nn : ∀ i : ι, 0 ≤ ξ i := fun i ↦ by
      dsimp [ξ]; split_ifs
      · exact le_max_left _ _
      · exact le_rfl
    have hball : ∀ i : ι, w i = 1 → d i ≤ R + ξ i := by
      intro i hw1
      simp only [ξ, hw1, ↓reduceIte]
      linarith [le_max_right (0 : ℝ) (d i - R)]
    have hL := hL_le R ξ hξ_nn hball
    let β₀ : ι → ℝ := fun i ↦ if w i = 1 ∧ 0 ≤ d i - R then C else 0
    have hβ₀_mem : β₀ ∈ Ybox := by
      intro i
      dsimp [β₀]
      split_ifs with hcond
      · rw [hcond.1, mul_one]; exact ⟨hC.le, le_rfl⟩
      · exact ⟨le_rfl, mul_nonneg hC.le (hw_nn i)⟩
    have hM_eq : M R β₀ = R + C * ∑ i : ι, ξ i := by
      dsimp [M]
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases hw i with hw0 | hw1
      · simp [β₀, ξ, hw0]
      · by_cases hpos : 0 ≤ d i - R
        · simp only [β₀, ξ, hw1, hpos, and_self, ↓reduceIte, max_eq_right hpos]
        · push Not at hpos
          simp only [β₀, ξ, hw1, not_le.mpr hpos, and_false, ↓reduceIte, max_eq_left hpos.le,
            mul_zero, zero_mul]
    exact (EReal.coe_le_coe_iff.mpr (hL.trans hM_eq.symm.le)).trans
      (le_iSup₂_of_le β₀ hβ₀_mem le_rfl)
  have hlhs_ge : (L_val : EReal) ≤ ⨅ R ∈ (Set.univ : Set ℝ), (M R α : EReal) :=
    hrhs_ge.trans hminimax.symm.le
  have hsum1 : ∑ i : ι, α i = 1 := by
    by_contra! hne
    have hdiff_ne : 1 - ∑ i : ι, α i ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    let R₀ : ℝ := (L_val - 1 - ∑ i : ι, α i * d i) / (1 - ∑ i : ι, α i)
    have hM_val : M R₀ α = L_val - 1 := by
      have hrewrite : M R₀ α = (1 - ∑ i : ι, α i) * R₀ + ∑ i : ι, α i * d i := by
        dsimp [M]
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        ring
      rw [hrewrite]
      dsimp [R₀]
      rw [mul_div_cancel₀ _ hdiff_ne]
      ring
    have hle_R₀ : (L_val : EReal) ≤ (M R₀ α : EReal) :=
      hlhs_ge.trans (iInf₂_le R₀ (Set.mem_univ R₀))
    have hreal := EReal.coe_le_coe_iff.mp hle_R₀
    linarith
  have h0_le : (L_val : EReal) ≤ (M 0 α : EReal) :=
    hlhs_ge.trans (iInf₂_le (0 : ℝ) (Set.mem_univ (0 : ℝ)))
  have hM0 : M 0 α = ∑ i : ι, α i * d i := by dsimp [M]; simp
  exact ⟨α, hαmem, hsum1, hM0 ▸ EReal.coe_le_coe_iff.mp h0_le⟩

private lemma exists_primal_envelope_of_dual_maximizer [Fintype ι] (v : ι → H) {C : ℝ} (hC : 0 < C)
    {w : ι → ℝ} (hw : ∀ i : ι, w i = 0 ∨ w i = 1) (hwC : 1 ≤ ∑ i : ι, C * w i)
    {αstar : ι → ℝ}
    (hαstar_box : ∀ i : ι, 0 ≤ αstar i ∧ αstar i ≤ C * w i) (hαstar_sum : ∑ i : ι, αstar i = 1)
    (hαstar_max : ∀ (β : ι → ℝ), (∀ i : ι, 0 ≤ β i ∧ β i ≤ C * w i) → ∑ i : ι, β i = 1 →
      ∑ i : ι, β i * ‖v i‖ ^ 2 - ‖∑ i : ι, β i • v i‖ ^ 2 ≤
        ∑ i : ι, αstar i * ‖v i‖ ^ 2 - ‖∑ i : ι, αstar i • v i‖ ^ 2) :
    ∃ (R₀ : ℝ) (ξ₀ : ι → ℝ),
      0 ≤ R₀ ∧ (∀ i : ι, 0 ≤ ξ₀ i) ∧
      (∀ i : ι, w i = 1 → ‖v i - ∑ k : ι, αstar k • v k‖ ^ 2 ≤ R₀ + ξ₀ i) ∧
      R₀ + C * ∑ i : ι, ξ₀ i ≤ ∑ i : ι, αstar i * ‖v i‖ ^ 2 - ‖∑ i : ι, αstar i • v i‖ ^ 2 := by
  classical
  let Y : Set (ι → ℝ) := {α : ι → ℝ | (∀ i : ι, 0 ≤ α i ∧ α i ≤ C * w i) ∧ ∑ i : ι, α i = 1}
  have hαstar_mem : αstar ∈ Y := ⟨hαstar_box, hαstar_sum⟩
  have hY_conv : Convex ℝ Y := by
    intro α₁ hα₁ α₂ hα₂ a b ha hb hab
    refine ⟨fun i ↦ ⟨add_nonneg (mul_nonneg ha (hα₁.1 i).1) (mul_nonneg hb (hα₂.1 i).1), ?_⟩, ?_⟩
    · calc
        a * α₁ i + b * α₂ i ≤ a * (C * w i) + b * (C * w i) :=
          add_le_add (mul_le_mul_of_nonneg_left (hα₁.1 i).2 ha)
            (mul_le_mul_of_nonneg_left (hα₂.1 i).2 hb)
        _ = C * w i := by linear_combination (C * w i) * hab
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hα₁.2, hα₂.2]; linarith
  let f : (ι → ℝ) → ℝ := fun α ↦ ∑ i : ι, α i * ‖v i‖ ^ 2 - ‖∑ i : ι, α i • v i‖ ^ 2
  set cbar : H := ∑ i : ι, αstar i • v i
  have hfirst_order : ∀ β ∈ Y, ∑ i : ι, β i * ‖v i - cbar‖ ^ 2 ≤ f αstar := by
    intro β hβ
    let d : H := ∑ i : ι, (β i - αstar i) • v i
    have hgrad_nonpos : ∑ i : ι, (β i - αstar i) * (‖v i‖ ^ 2 - 2 * ⟪cbar, v i⟫_ℝ) ≤ 0 := by
      by_contra! hpos
      have hquad_le : ∀ t : ℝ, 0 < t → t ≤ 1 →
          t * ∑ i : ι, (β i - αstar i) * (‖v i‖ ^ 2 - 2 * ⟪cbar, v i⟫_ℝ) ≤ t ^ 2 * ‖d‖ ^ 2 := by
        intro t ht0 ht1
        have hcomb : (1 - t) • αstar + t • β ∈ Y :=
          hY_conv hαstar_mem hβ (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
        have hle := hαstar_max _ hcomb.1 hcomb.2
        have hsum_vec : ∑ i : ι, ((1 - t) * αstar i + t * β i) • v i = cbar + t • d := by
          calc
            ∑ i : ι, ((1 - t) * αstar i + t * β i) • v i =
                ∑ i : ι, (αstar i • v i + t • ((β i - αstar i) • v i)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [smul_smul, ← add_smul]
              congr 1; ring
            _ = cbar + t • d := by
              rw [Finset.sum_add_distrib, ← Finset.smul_sum]
        have hnorm_exp : ‖cbar + t • d‖ ^ 2 =
            ‖cbar‖ ^ 2 + 2 * t * ∑ i : ι, (β i - αstar i) * ⟪cbar, v i⟫_ℝ + t ^ 2 * ‖d‖ ^ 2 := by
          rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le,
            mul_pow]
          have hdot : ⟪cbar, d⟫_ℝ = ∑ i : ι, (β i - αstar i) * ⟪cbar, v i⟫_ℝ := by
            dsimp [d]; rw [inner_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_right]
          rw [hdot]; ring
        have hf_exp : f ((1 - t) • αstar + t • β) - f αstar =
            t * ∑ i : ι, (β i - αstar i) * (‖v i‖ ^ 2 - 2 * ⟪cbar, v i⟫_ℝ) - t ^ 2 * ‖d‖ ^ 2 := by
          dsimp [f]
          rw [hsum_vec, hnorm_exp]
          have hsum_diff :
              ∑ i : ι, ((1 - t) * αstar i + t * β i) * ‖v i‖ ^ 2 - ∑ i : ι, αstar i * ‖v i‖ ^ 2 =
                t * ∑ i : ι, (β i - αstar i) * ‖v i‖ ^ 2 := by
            rw [← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
          calc
            (∑ i : ι, ((1 - t) * αstar i + t * β i) * ‖v i‖ ^ 2 -
                (‖cbar‖ ^ 2 + 2 * t * ∑ i : ι, (β i - αstar i) * ⟪cbar, v i⟫_ℝ +
                  t ^ 2 * ‖d‖ ^ 2)) -
                (∑ i : ι, αstar i * ‖v i‖ ^ 2 - ‖cbar‖ ^ 2) =
              (∑ i : ι, ((1 - t) * αstar i + t * β i) * ‖v i‖ ^ 2 - ∑ i : ι, αstar i * ‖v i‖ ^ 2) -
                2 * t * ∑ i : ι, (β i - αstar i) * ⟪cbar, v i⟫_ℝ - t ^ 2 * ‖d‖ ^ 2 := by ring
            _ = t * ∑ i : ι, (β i - αstar i) * ‖v i‖ ^ 2 -
                2 * t * ∑ i : ι, (β i - αstar i) * ⟪cbar, v i⟫_ℝ - t ^ 2 * ‖d‖ ^ 2 := by
              rw [hsum_diff]
            _ = t * ∑ i : ι, (β i - αstar i) * (‖v i‖ ^ 2 - 2 * ⟪cbar, v i⟫_ℝ) -
                t ^ 2 * ‖d‖ ^ 2 := by
              have hmid :
                  2 * t * ∑ i : ι, (β i - αstar i) * ⟪cbar, v i⟫_ℝ =
                    t * ∑ i : ι, (β i - αstar i) * (2 * ⟪cbar, v i⟫_ℝ) := by
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ by ring
              rw [hmid]
              simp only [mul_sub, Finset.sum_sub_distrib]
        linarith
      set A : ℝ := ∑ i : ι, (β i - αstar i) * (‖v i‖ ^ 2 - 2 * ⟪cbar, v i⟫_ℝ)
      set t : ℝ := min (1 / 2) (A / (2 * (‖d‖ ^ 2 + 1)))
      have ht0 : 0 < t := lt_min (by norm_num) (div_pos hpos (by positivity))
      have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
      have ht_le : t ≤ A / (2 * (‖d‖ ^ 2 + 1)) := min_le_right _ _
      have ht_mul : t * (2 * (‖d‖ ^ 2 + 1)) ≤ A := (le_div_iff₀ (by positivity)).mp ht_le
      have hq := hquad_le t ht0 ht1
      nlinarith [sq_nonneg ‖d‖]
    have hvar_star : ∑ i : ι, αstar i * ‖v i - cbar‖ ^ 2 = f αstar := by
      have hv := weighted_variance_identity v αstar hαstar_mem.2 cbar
      rw [sub_self, norm_zero, sq, zero_mul, zero_add] at hv
      exact hv
    have hdiff_eq : ∑ i : ι, (β i - αstar i) * ‖v i - cbar‖ ^ 2 =
        ∑ i : ι, (β i - αstar i) * (‖v i‖ ^ 2 - 2 * ⟪cbar, v i⟫_ℝ) := by
      have hterm : ∀ i : ι, (β i - αstar i) * ‖v i - cbar‖ ^ 2 =
          (β i - αstar i) * (‖v i‖ ^ 2 - 2 * ⟪cbar, v i⟫_ℝ) + (β i - αstar i) * ‖cbar‖ ^ 2 := by
        intro i
        rw [norm_sub_sq_real, real_inner_comm]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
        hβ.2, hαstar_mem.2]
      ring
    have hsub : ∑ i : ι, β i * ‖v i - cbar‖ ^ 2 - ∑ i : ι, αstar i * ‖v i - cbar‖ ^ 2 ≤ 0 := by
      rw [← Finset.sum_sub_distrib]
      have h1 : ∑ i : ι, (β i * ‖v i - cbar‖ ^ 2 - αstar i * ‖v i - cbar‖ ^ 2) =
          ∑ i : ι, (β i - αstar i) * ‖v i - cbar‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1, hdiff_eq]
      exact hgrad_nonpos
    linarith
  have hex_R₀ : ∃ R₀ : ℝ, 0 ≤ R₀ ∧
      R₀ + C * ∑ i : ι, (if w i = 1 then max 0 (‖v i - cbar‖ ^ 2 - R₀) else 0) ≤ f αstar := by
    have hι_ne : Nonempty ι := by
      by_contra hempty
      have : IsEmpty ι := not_nonempty_iff.mp hempty
      have hs := hαstar_sum
      simp at hs
    obtain ⟨i₀⟩ := hι_ne
    let Dmax : ℝ := Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩ fun i ↦ ‖v i - cbar‖ ^ 2
    have hDmax_nn : 0 ≤ Dmax :=
      (sq_nonneg _).trans (Finset.le_sup' (fun i ↦ ‖v i - cbar‖ ^ 2) (Finset.mem_univ i₀))
    let g : ℝ → ℝ := fun R ↦
      R + C * ∑ i : ι, (if w i = 1 then max 0 (‖v i - cbar‖ ^ 2 - R) else 0)
    have hg_cont : Continuous g := by
      refine continuous_id.add (continuous_const.mul ?_)
      induction (Finset.univ : Finset ι) using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        have hstep : Continuous fun R : ℝ ↦
            (if w a = 1 then max 0 (‖v a - cbar‖ ^ 2 - R) else 0) +
              ∑ i ∈ s, (if w i = 1 then max 0 (‖v i - cbar‖ ^ 2 - R) else 0) :=
          (by split_ifs <;> fun_prop : Continuous fun R : ℝ ↦
              if w a = 1 then max 0 (‖v a - cbar‖ ^ 2 - R) else 0).add ih
        simpa only [Finset.sum_insert ha] using hstep
    obtain ⟨R₀, hR₀_mem, hR₀_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hDmax_nn⟩ hg_cont.continuousOn
    have hg_all : ∀ R : ℝ, g R₀ ≤ g R := by
      intro R
      rcases le_total R 0 with hRle0 | hRge0
      · have hg0 : g 0 ≤ g R := by
          dsimp [g]
          have hsum_ge : ∑ i : ι, (if w i = 1 then max 0 (‖v i - cbar‖ ^ 2 - 0) else 0) +
              (∑ i : ι, w i) * (-R) ≤
              ∑ i : ι, (if w i = 1 then max 0 (‖v i - cbar‖ ^ 2 - R) else 0) := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rcases hw i with hw0 | hw1
            · simp [hw0]
            · simp only [hw1, ↓reduceIte, sub_zero, one_mul]
              rcases le_total 0 (‖v i - cbar‖ ^ 2 - R) with hp | hn
              · rw [max_eq_right (sq_nonneg ‖v i - cbar‖), max_eq_right hp]
                linarith
              · rw [max_eq_right (sq_nonneg ‖v i - cbar‖), max_eq_left hn]
                linarith [sq_nonneg ‖v i - cbar‖]
          have hCw : 1 ≤ C * ∑ i : ι, w i := by simpa [Finset.mul_sum] using hwC
          have hmul_le : 1 * (-R) ≤ (C * ∑ i : ι, w i) * (-R) :=
            mul_le_mul_of_nonneg_right hCw (by linarith)
          nlinarith [Finset.mul_sum (s := Finset.univ) (f := w) (a := C)]
        exact (hR₀_min ⟨le_rfl, hDmax_nn⟩).trans hg0
      · rcases le_total R Dmax with hRleD | hRgeD
        · exact hR₀_min ⟨hRge0, hRleD⟩
        · have hgD : g Dmax ≤ g R := by
            dsimp [g]
            have h0D : ∑ i : ι, (if w i = 1 then max 0 (‖v i - cbar‖ ^ 2 - Dmax) else 0) = 0 := by
              refine Finset.sum_eq_zero fun i _ ↦ ?_
              split_ifs
              · exact max_eq_left (sub_nonpos.mpr
                  (Finset.le_sup' (fun k ↦ ‖v k - cbar‖ ^ 2) (Finset.mem_univ i)))
              · rfl
            have h0R : ∑ i : ι, (if w i = 1 then max 0 (‖v i - cbar‖ ^ 2 - R) else 0) = 0 := by
              refine Finset.sum_eq_zero fun i _ ↦ ?_
              split_ifs
              · exact max_eq_left (sub_nonpos.mpr
                  ((Finset.le_sup' (fun k ↦ ‖v k - cbar‖ ^ 2) (Finset.mem_univ i)).trans hRgeD))
              · rfl
            rw [h0D, h0R]; linarith
          exact (hR₀_min ⟨hDmax_nn, le_rfl⟩).trans hgD
    have hf_ge : g R₀ ≤ f αstar := by
      by_contra! hlt
      obtain ⟨β, hβ_box, hβ_sum1, hβ_ge⟩ :=
        single_cluster_inner_minimax (L_val := g R₀) (fun i ↦ ‖v i - cbar‖ ^ 2) hC hw
          (fun R ξ hξ hball ↦ by
            have hsum_le :
                ∑ i : ι, (if w i = 1 then max 0 (‖v i - cbar‖ ^ 2 - R) else 0) ≤
                  ∑ i : ι, ξ i := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              split_ifs with hw1
              · exact max_le (hξ i) (by linarith [hball i hw1])
              · exact hξ i
            have hgR : g R₀ ≤ R + C * ∑ i : ι, ξ i := by
              refine (hg_all R).trans ?_
              dsimp [g]
              linarith [mul_le_mul_of_nonneg_left hsum_le hC.le]
            linarith)
      linarith [hfirst_order β ⟨hβ_box, hβ_sum1⟩]
    exact ⟨R₀, hR₀_mem.1, hf_ge⟩
  obtain ⟨R₀, hR₀_nn, hR₀_le⟩ := hex_R₀
  let ξ₀ : ι → ℝ := fun i ↦ if w i = 1 then max 0 (‖v i - cbar‖ ^ 2 - R₀) else 0
  refine ⟨R₀, ξ₀, hR₀_nn, fun i ↦ ?_, fun i hw1 ↦ ?_, hR₀_le⟩
  · dsimp [ξ₀]; split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  · simp only [ξ₀, hw1, ↓reduceIte]
    linarith [le_max_right (0 : ℝ) (‖v i - cbar‖ ^ 2 - R₀)]

private lemma exists_dual_maximizer_and_primal_envelope [Fintype ι] (v : ι → H) {C : ℝ} (hC : 0 < C)
    {w : ι → ℝ} (hw : ∀ i : ι, w i = 0 ∨ w i = 1) (hwC : 1 ≤ ∑ i : ι, C * w i) :
    ∃ (αstar : ι → ℝ) (R₀ : ℝ) (ξ₀ : ι → ℝ),
      (∀ i : ι, 0 ≤ αstar i ∧ αstar i ≤ C * w i) ∧ ∑ i : ι, αstar i = 1 ∧
      0 ≤ R₀ ∧ (∀ i : ι, 0 ≤ ξ₀ i) ∧
      (∀ i : ι, w i = 1 → ‖v i - ∑ k : ι, αstar k • v k‖ ^ 2 ≤ R₀ + ξ₀ i) ∧
      R₀ + C * ∑ i : ι, ξ₀ i ≤ ∑ i : ι, αstar i * ‖v i‖ ^ 2 - ‖∑ i : ι, αstar i • v i‖ ^ 2 ∧
      ∀ (β : ι → ℝ), (∀ i : ι, 0 ≤ β i ∧ β i ≤ C * w i) → ∑ i : ι, β i = 1 →
        ∑ i : ι, β i * ‖v i‖ ^ 2 - ‖∑ i : ι, β i • v i‖ ^ 2 ≤
          ∑ i : ι, αstar i * ‖v i‖ ^ 2 - ‖∑ i : ι, αstar i • v i‖ ^ 2 := by
  let Y : Set (ι → ℝ) := {α : ι → ℝ | (∀ i : ι, 0 ≤ α i ∧ α i ≤ C * w i) ∧ ∑ i : ι, α i = 1}
  have hw_nn : ∀ i : ι, 0 ≤ w i := fun i ↦ by rcases hw i with h0 | h1 <;> linarith
  have hY_ne : Y.Nonempty := by
    let S : ℝ := ∑ i : ι, C * w i
    have hSpos : 0 < S := zero_lt_one.trans_le hwC
    refine ⟨fun i ↦ (C * w i) / S, fun i ↦ ⟨div_nonneg (mul_nonneg hC.le (hw_nn i)) hSpos.le,
      div_le_self (mul_nonneg hC.le (hw_nn i)) hwC⟩, ?_⟩
    rw [← Finset.sum_div, div_self hSpos.ne']
  have hY_comp : IsCompact Y := by
    have heq : Y = (Set.pi Set.univ fun i : ι ↦ Set.Icc (0 : ℝ) (C * w i)) ∩
        {α : ι → ℝ | ∑ i : ι, α i = 1} := by
      ext α
      simp only [Y, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
        forall_true_left, Set.mem_Icc]
    rw [heq]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
      (isClosed_eq (by fun_prop) continuous_const)
  let f : (ι → ℝ) → ℝ := fun α ↦ ∑ i : ι, α i * ‖v i‖ ^ 2 - ‖∑ i : ι, α i • v i‖ ^ 2
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  obtain ⟨αstar, hαstar_mem, hαstar_max⟩ := hY_comp.exists_isMaxOn hY_ne hf_cont.continuousOn
  obtain ⟨R₀, ξ₀, hR₀_nn, hξ₀_nn, hball, hle⟩ :=
    exists_primal_envelope_of_dual_maximizer v hC hw hwC hαstar_mem.1 hαstar_mem.2
      fun β hβ_box hβ_sum ↦ hαstar_max ⟨hβ_box, hβ_sum⟩
  exact ⟨αstar, R₀, ξ₀, hαstar_mem.1, hαstar_mem.2, hR₀_nn, hξ₀_nn, hball, hle,
    fun β hβ_box hβ_sum ↦ hαstar_max ⟨hβ_box, hβ_sum⟩⟩

/-- When $\mathcal{K}(\mathbf{a}, \mathbf{b}) = \langle \Phi(\mathbf{a}), \Phi(\mathbf{b})
\rangle$ and $0 < C$, every optimal solution $(\mathbf{R}^*, \boldsymbol{\xi}^*,
\boldsymbol{\alpha}^*, \mathbf{z}^*)$ of $\mathrm{(F^{\mathcal{K}}_{MSVDD})}$ induces an
optimal solution $(\mathbf{R}^*, \mathbf{c}^*, \boldsymbol{\xi}^*, \mathbf{z}^*)$ of
$\mathrm{(F^{\Phi}_{MSVDD})}$ with centers $\mathbf{c}^*_j = \sum_{i \in N} \alpha^*_{ij}
\Phi(\mathbf{x}_i)$ and identical objective value. -/
theorem isFeatureMSVDDOptimal_of_isKernelMSVDDOptimal [Fintype ι] [Fintype κ]
    {Φ : X → H} {K : X → X → ℝ} (hK : ∀ a b : X, K a b = ⟪Φ a, Φ b⟫_ℝ)
    {x : ι → X} {Δ : ι → ℝ} {C : ℝ} (hC : 0 < C)
    {R : κ → ℝ} {ξ : ι → ℝ} {α : ι → κ → ℝ} {z : ι → κ → ℝ}
    (hopt : IsKernelMSVDDOptimal K x Δ C R ξ α z)
    (hbigM : ∀ (i : ι) (αj : ι → ℝ), (∀ k : ι, 0 ≤ αj k ∧ αj k ≤ C) →
      kernelQuadForm K x αj (x i) ≤ Δ i) :
    IsFeatureMSVDDOptimal Φ x Δ C R (fun j : κ ↦ ∑ i : ι, α i j • Φ (x i)) ξ z := by
  classical
  rcases hopt with ⟨⟨hξ, hzbin, hzsum, hdual, hαbox, hαsum⟩, hmin⟩
  have hfeas : IsFeatureMSVDDFeasible Φ x Δ C R (fun j : κ ↦ ∑ i : ι, α i j • Φ (x i)) ξ z := by
    refine ⟨hξ, hzbin, hzsum, fun i j ↦ ?_, fun j ↦ ?_⟩
    · rw [norm_sub_weightedSum_sq_eq_kernelQuadForm hK]
      exact hdual i j
    · calc
        (1 : ℝ) = ∑ i : ι, α i j := (hαsum j).symm
        _ ≤ ∑ i : ι, C * z i j := Finset.sum_le_sum fun i _ ↦ (hαbox i j).2
  refine ⟨hfeas, fun R' c' ξ' z' hfeas' ↦ ?_⟩
  rcases hfeas' with ⟨hξ', hzbin', hzsum', hball', hzC'⟩
  have hex_cluster : ∀ j : κ, ∃ (αj : ι → ℝ) (Rj : ℝ) (ξj : ι → ℝ),
      (∀ i : ι, 0 ≤ αj i ∧ αj i ≤ C * z' i j) ∧ ∑ i : ι, αj i = 1 ∧
      0 ≤ Rj ∧ (∀ i : ι, 0 ≤ ξj i) ∧
      (∀ i : ι, z' i j = 1 → kernelQuadForm K x αj (x i) ≤ Rj + ξj i) ∧
      Rj + C * ∑ i : ι, ξj i ≤ R' j + C * ∑ i : ι, z' i j * ξ' i := by
    intro j
    obtain ⟨αj, Rj, ξj, hαj_box, hαj_sum1, hRj_nn, hξj_nn, hball_j, hle_dual, _⟩ :=
      exists_dual_maximizer_and_primal_envelope (fun i ↦ Φ (x i)) hC (fun i ↦ hzbin' i j) (hzC' j)
    have hweak := single_cluster_weak_duality (fun i ↦ Φ (x i)) hC.le (fun i ↦ hzbin' i j)
      (fun i ↦ mul_nonneg (by rcases hzbin' i j with h0 | h1 <;> linarith) (hξ' i))
      (fun i hw1 ↦ by
        rw [hw1, one_mul]
        have hb := hball' i j
        rw [hw1, sub_self, mul_zero, add_zero] at hb
        exact hb)
      hαj_box hαj_sum1
    refine ⟨αj, Rj, ξj, hαj_box, hαj_sum1, hRj_nn, hξj_nn, fun i hw1 ↦ ?_, hle_dual.trans hweak⟩
    rw [← norm_sub_weightedSum_sq_eq_kernelQuadForm hK]
    exact hball_j i hw1
  choose α'' R'' ξ'' hα''_box hα''_sum1 hR''_nn hξ''_nn hball'' hobj'' using hex_cluster
  let ξtot : ι → ℝ := fun i ↦ ∑ j : κ, z' i j * ξ'' j i
  have hξtot_nn : ∀ i : ι, 0 ≤ ξtot i := fun i ↦
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (by rcases hzbin' i j with h0 | h1 <;> linarith) (hξ''_nn j i)
  have hfeas_dual' : IsKernelMSVDDFeasible K x Δ C R'' ξtot (fun i j ↦ α'' j i) z' := by
    refine ⟨hξtot_nn, hzbin', hzsum', fun i j ↦ ?_, fun i j ↦ hα''_box j i, hα''_sum1⟩
    rcases hzbin' i j with hz0 | hz1
    · rw [hz0, sub_zero, mul_one]
      have hbox_C : ∀ k : ι, 0 ≤ α'' j k ∧ α'' j k ≤ C := fun k ↦
        ⟨(hα''_box j k).1, (hα''_box j k).2.trans
          (mul_le_of_le_one_right hC.le (by rcases hzbin' k j with h0 | h1 <;> linarith))⟩
      have h0 : 0 ≤ R'' j := hR''_nn j
      have h1 : 0 ≤ ξtot i := hξtot_nn i
      linarith [hbigM i (α'' j) hbox_C]
    · rw [hz1, sub_self, mul_zero, add_zero]
      have hξ_ge : ξ'' j i ≤ ξtot i := by
        dsimp [ξtot]
        have hle : z' i j * ξ'' j i ≤ ∑ k ∈ (Finset.univ : Finset κ), z' i k * ξ'' k i :=
          Finset.single_le_sum (f := fun k : κ ↦ z' i k * ξ'' k i)
            (fun k _ ↦ mul_nonneg (by rcases hzbin' i k with h0 | h1 <;> linarith) (hξ''_nn k i))
            (Finset.mem_univ j)
        rw [hz1, one_mul] at hle
        exact hle
      linarith [hball'' j i hz1]
  have hobj_tot : msvddPrimalObj C R'' ξtot ≤ msvddPrimalObj C R' ξ' := by
    rw [msvddPrimalObj_def, msvddPrimalObj_def]
    have hξ_swap : ∑ i : ι, C * ξtot i ≤ ∑ j : κ, C * ∑ i : ι, ξ'' j i := by
      dsimp [ξtot]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
      have hle1 : z' i j ≤ 1 := by rcases hzbin' i j with h0 | h1 <;> linarith
      calc
        C * (z' i j * ξ'' j i) = z' i j * (C * ξ'' j i) := by ring
        _ ≤ 1 * (C * ξ'' j i) :=
          mul_le_mul_of_nonneg_right hle1 (mul_nonneg hC.le (hξ''_nn j i))
        _ = C * ξ'' j i := one_mul _
    have hξ'_swap : ∑ i : ι, C * ξ' i = ∑ j : κ, C * ∑ i : ι, z' i j * ξ' i := by
      have h1 : ∀ i : ι, C * ξ' i = ∑ j : κ, C * (z' i j * ξ' i) := by
        intro i
        rw [← Finset.mul_sum, ← Finset.sum_mul, hzsum' i, one_mul]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum]
    have hsum1 : ∑ j : κ, R'' j + ∑ i : ι, C * ξtot i ≤
        ∑ j : κ, (R'' j + C * ∑ i : ι, ξ'' j i) := by
      rw [Finset.sum_add_distrib]
      exact add_le_add_right hξ_swap _
    have hsum2 : ∑ j : κ, (R'' j + C * ∑ i : ι, ξ'' j i) ≤
        ∑ j : κ, (R' j + C * ∑ i : ι, z' i j * ξ' i) :=
      Finset.sum_le_sum fun j _ ↦ hobj'' j
    have hsum3 : ∑ j : κ, (R' j + C * ∑ i : ι, z' i j * ξ' i) =
        ∑ j : κ, R' j + ∑ i : ι, C * ξ' i := by
      rw [Finset.sum_add_distrib, ← hξ'_swap]
    exact (hsum1.trans hsum2).trans_eq hsum3
  exact (hmin R'' ξtot (fun i j ↦ α'' j i) z' hfeas_dual').trans hobj_tot

/-- When $\mathcal{K}(\mathbf{a}, \mathbf{b}) = \langle \Phi(\mathbf{a}), \Phi(\mathbf{b})
\rangle$ and $0 < C$, every optimal solution $(\mathbf{R}^*, \mathbf{c}^*, \boldsymbol{\xi}^*,
\mathbf{z}^*)$ of $\mathrm{(F^{\Phi}_{MSVDD})}$ induces an optimal solution
$(\mathbf{R}^*, \boldsymbol{\xi}^*, \boldsymbol{\alpha}^*, \mathbf{z}^*)$ of
$\mathrm{(F^{\mathcal{K}}_{MSVDD})}$ with $\mathbf{c}^*_j = \sum_{i \in N} \alpha^*_{ij}
\Phi(\mathbf{x}_i)$ and identical objective value. -/
theorem isKernelMSVDDOptimal_of_isFeatureMSVDDOptimal [Fintype ι] [Fintype κ]
    {Φ : X → H} {K : X → X → ℝ} (hK : ∀ a b : X, K a b = ⟪Φ a, Φ b⟫_ℝ)
    {x : ι → X} {Δ : ι → ℝ} {C : ℝ} (hC : 0 < C)
    {R : κ → ℝ} {c : κ → H} {ξ : ι → ℝ} {z : ι → κ → ℝ}
    (hopt : IsFeatureMSVDDOptimal Φ x Δ C R c ξ z)
    (hbigM : ∀ (i : ι) (αj : ι → ℝ), (∀ k : ι, 0 ≤ αj k ∧ αj k ≤ C) →
      kernelQuadForm K x αj (x i) ≤ Δ i) :
    ∃ α : ι → κ → ℝ,
      (∀ j : κ, c j = ∑ i : ι, α i j • Φ (x i)) ∧
      IsKernelMSVDDOptimal K x Δ C R ξ α z := by
  classical
  rcases hopt with ⟨⟨hξ, hzbin, hzsum, hball, hzC⟩, hmin⟩
  have hex_cluster : ∀ j : κ, ∃ (αj : ι → ℝ) (Rj : ℝ) (ξj : ι → ℝ),
      (∀ i : ι, 0 ≤ αj i ∧ αj i ≤ C * z i j) ∧ ∑ i : ι, αj i = 1 ∧
      0 ≤ Rj ∧ (∀ i : ι, 0 ≤ ξj i) ∧
      (∀ i : ι, z i j = 1 → ‖Φ (x i) - ∑ k : ι, αj k • Φ (x k)‖ ^ 2 ≤ Rj + ξj i) ∧
      Rj + C * ∑ i : ι, ξj i ≤ ∑ i : ι, αj i * ‖Φ (x i)‖ ^ 2 - ‖∑ i : ι, αj i • Φ (x i)‖ ^ 2 := by
    intro j
    obtain ⟨αj, Rj, ξj, hαj_box, hαj_sum1, hRj_nn, hξj_nn, hball_j, hle_dual, _⟩ :=
      exists_dual_maximizer_and_primal_envelope (fun i ↦ Φ (x i)) hC (fun i ↦ hzbin i j) (hzC j)
    exact ⟨αj, Rj, ξj, hαj_box, hαj_sum1, hRj_nn, hξj_nn, hball_j, hle_dual⟩
  choose αstar R₀ ξ₀ hα_box hα_sum1 hR₀_nn hξ₀_nn hball₀ hle_dual using hex_cluster
  let c₀ : κ → H := fun j ↦ ∑ i : ι, αstar j i • Φ (x i)
  let ξtot₀ : ι → ℝ := fun i ↦ ∑ j : κ, z i j * ξ₀ j i
  have hξtot₀_nn : ∀ i : ι, 0 ≤ ξtot₀ i := fun i ↦
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (by rcases hzbin i j with h0 | h1 <;> linarith) (hξ₀_nn j i)
  have hfeas₀ : IsFeatureMSVDDFeasible Φ x Δ C R₀ c₀ ξtot₀ z := by
    refine ⟨hξtot₀_nn, hzbin, hzsum, fun i j ↦ ?_, hzC⟩
    rcases hzbin i j with hz0 | hz1
    · rw [hz0, sub_zero, mul_one]
      have hbox_C : ∀ k : ι, 0 ≤ αstar j k ∧ αstar j k ≤ C := fun k ↦
        ⟨(hα_box j k).1, (hα_box j k).2.trans
          (mul_le_of_le_one_right hC.le (by rcases hzbin k j with h0 | h1 <;> linarith))⟩
      have hq := hbigM i (αstar j) hbox_C
      rw [← norm_sub_weightedSum_sq_eq_kernelQuadForm hK] at hq
      have h0 : 0 ≤ R₀ j := hR₀_nn j
      have h1 : 0 ≤ ξtot₀ i := hξtot₀_nn i
      linarith
    · rw [hz1, sub_self, mul_zero, add_zero]
      have hξ_ge : ξ₀ j i ≤ ξtot₀ i := by
        dsimp [ξtot₀]
        have hle : z i j * ξ₀ j i ≤ ∑ k ∈ (Finset.univ : Finset κ), z i k * ξ₀ k i :=
          Finset.single_le_sum (f := fun k : κ ↦ z i k * ξ₀ k i)
            (fun k _ ↦ mul_nonneg (by rcases hzbin i k with h0 | h1 <;> linarith) (hξ₀_nn k i))
            (Finset.mem_univ j)
        rw [hz1, one_mul] at hle
        exact hle
      linarith [hball₀ j i hz1]
  have hweak_j : ∀ j : κ,
      ∑ i : ι, αstar j i * ‖Φ (x i)‖ ^ 2 - ‖c₀ j‖ ^ 2 ≤ R j + C * ∑ i : ι, z i j * ξ i := by
    intro j
    exact single_cluster_weak_duality (fun i ↦ Φ (x i)) hC.le (fun i ↦ hzbin i j)
      (fun i ↦ mul_nonneg (by rcases hzbin i j with h0 | h1 <;> linarith) (hξ i))
      (fun i hw1 ↦ by
        rw [hw1, one_mul]
        have hb := hball i j
        rw [hw1, sub_self, mul_zero, add_zero] at hb
        exact hb)
      (hα_box j) (hα_sum1 j)
  have hsum_eq :
      ∑ j : κ, (∑ i : ι, αstar j i * ‖Φ (x i)‖ ^ 2 - ‖c₀ j‖ ^ 2) =
        ∑ j : κ, (R j + C * ∑ i : ι, z i j * ξ i) := by
    have hle1 : ∑ j : κ, (∑ i : ι, αstar j i * ‖Φ (x i)‖ ^ 2 - ‖c₀ j‖ ^ 2) ≤
        ∑ j : κ, (R j + C * ∑ i : ι, z i j * ξ i) :=
      Finset.sum_le_sum fun j _ ↦ hweak_j j
    have hle2 : ∑ j : κ, (R j + C * ∑ i : ι, z i j * ξ i) ≤
        ∑ j : κ, (∑ i : ι, αstar j i * ‖Φ (x i)‖ ^ 2 - ‖c₀ j‖ ^ 2) := by
      have hprimal_eq : ∑ j : κ, (R j + C * ∑ i : ι, z i j * ξ i) = msvddPrimalObj C R ξ := by
        rw [msvddPrimalObj_def, Finset.sum_add_distrib]
        congr 1
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 : ∑ j : κ, C * (z i j * ξ i) = (∑ j : κ, z i j) * (C * ξ i) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [h1, hzsum i, one_mul]
      have h₀_le : msvddPrimalObj C R₀ ξtot₀ ≤ ∑ j : κ, (R₀ j + C * ∑ i : ι, ξ₀ j i) := by
        rw [msvddPrimalObj_def, Finset.sum_add_distrib]
        refine add_le_add_right ?_ _
        dsimp [ξtot₀]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
        have hle1 : z i j ≤ 1 := by rcases hzbin i j with h0 | h1 <;> linarith
        calc
          C * (z i j * ξ₀ j i) = z i j * (C * ξ₀ j i) := by ring
          _ ≤ 1 * (C * ξ₀ j i) :=
            mul_le_mul_of_nonneg_right hle1 (mul_nonneg hC.le (hξ₀_nn j i))
          _ = C * ξ₀ j i := one_mul _
      calc
        ∑ j : κ, (R j + C * ∑ i : ι, z i j * ξ i) = msvddPrimalObj C R ξ := hprimal_eq
        _ ≤ msvddPrimalObj C R₀ ξtot₀ := hmin R₀ c₀ ξtot₀ z hfeas₀
        _ ≤ ∑ j : κ, (R₀ j + C * ∑ i : ι, ξ₀ j i) := h₀_le
        _ ≤ ∑ j : κ, (∑ i : ι, αstar j i * ‖Φ (x i)‖ ^ 2 - ‖c₀ j‖ ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ hle_dual j
    exact le_antisymm hle1 hle2
  have hterm_eq : ∀ j : κ,
      ∑ i : ι, αstar j i * ‖Φ (x i)‖ ^ 2 - ‖c₀ j‖ ^ 2 = R j + C * ∑ i : ι, z i j * ξ i := by
    have h0 : ∑ j ∈ (Finset.univ : Finset κ),
        ((R j + C * ∑ i : ι, z i j * ξ i) -
          (∑ i : ι, αstar j i * ‖Φ (x i)‖ ^ 2 - ‖c₀ j‖ ^ 2)) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (fun j _ ↦ sub_nonneg.mpr (hweak_j j))).mp h0
    intro j
    have hj0 := hall j (Finset.mem_univ j)
    linarith
  have hc_eq : ∀ j : κ, c j = ∑ i : ι, αstar j i • Φ (x i) := by
    intro j
    have hvar := weighted_variance_identity (fun i ↦ Φ (x i)) (αstar j) (hα_sum1 j) (c j)
    have hbound : ∑ i : ι, αstar j i * ‖Φ (x i) - c j‖ ^ 2 ≤ R j + C * ∑ i : ι, z i j * ξ i := by
      have hterm : ∀ i : ι, αstar j i * ‖Φ (x i) - c j‖ ^ 2 ≤
          αstar j i * R j + C * (z i j * ξ i) := by
        intro i
        rcases hzbin i j with hw0 | hw1
        · have hα0 : αstar j i = 0 := by
            have := (hα_box j i).2
            rw [hw0, mul_zero] at this
            linarith [(hα_box j i).1]
          rw [hα0, zero_mul, zero_mul, hw0, zero_mul, mul_zero, add_zero]
        · have hb := hball i j
          rw [hw1, sub_self, mul_zero, add_zero] at hb
          have h1 : αstar j i * ‖Φ (x i) - c j‖ ^ 2 ≤ αstar j i * (R j + ξ i) :=
            mul_le_mul_of_nonneg_left hb (hα_box j i).1
          have h2 : αstar j i ≤ C := by
            have := (hα_box j i).2
            rw [hw1, mul_one] at this
            exact this
          have h3 : αstar j i * ξ i ≤ C * ξ i := mul_le_mul_of_nonneg_right h2 (hξ i)
          rw [hw1, one_mul]
          linarith
      calc
        ∑ i : ι, αstar j i * ‖Φ (x i) - c j‖ ^ 2 ≤
            ∑ i : ι, (αstar j i * R j + C * (z i j * ξ i)) := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (∑ i : ι, αstar j i) * R j + C * ∑ i : ι, z i j * ξ i := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        _ = R j + C * ∑ i : ι, z i j * ξ i := by rw [hα_sum1 j, one_mul]
    have hnorm0 : ‖c j - c₀ j‖ ^ 2 ≤ 0 := by
      have ht := hterm_eq j
      dsimp [c₀] at ht ⊢
      linarith
    have hnorm_eq0 : ‖c j - c₀ j‖ = 0 := by nlinarith [sq_nonneg ‖c j - c₀ j‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_eq0)
  have hfeas_dual : IsKernelMSVDDFeasible K x Δ C R ξ (fun i j ↦ αstar j i) z := by
    refine ⟨hξ, hzbin, hzsum, fun i j ↦ ?_, fun i j ↦ hα_box j i, hα_sum1⟩
    rw [← norm_sub_weightedSum_sq_eq_kernelQuadForm hK, ← hc_eq j]
    exact hball i j
  refine ⟨fun i j ↦ αstar j i, hc_eq, hfeas_dual, fun R' ξ' α' z' hfeas' ↦ ?_⟩
  have hfeat' :
      IsFeatureMSVDDFeasible Φ x Δ C R' (fun j : κ ↦ ∑ i : ι, α' i j • Φ (x i)) ξ' z' := by
    rcases hfeas' with ⟨hξ', hzbin', hzsum', hdual', hαbox', hαsum'⟩
    refine ⟨hξ', hzbin', hzsum', fun i j ↦ ?_, fun j ↦ ?_⟩
    · rw [norm_sub_weightedSum_sq_eq_kernelQuadForm hK]; exact hdual' i j
    · calc
        (1 : ℝ) = ∑ i : ι, α' i j := (hαsum' j).symm
        _ ≤ ∑ i : ι, C * z' i j := Finset.sum_le_sum fun i _ ↦ (hαbox' i j).2
  exact hmin R' _ ξ' z' hfeat'

/-- When $\mathcal{K}(\mathbf{a}, \mathbf{b}) = \langle \Phi(\mathbf{a}), \Phi(\mathbf{b})
\rangle$, $0 < C$, and $\Delta_i$ satisfies the kernel big-$M$ bound,
$\mathrm{(F^{\Phi}_{MSVDD})}$ and $\mathrm{(F^{\mathcal{K}}_{MSVDD})}$ share the exact same set
of achievable optimal objective values, with explicit optimal-solution constructions in both
directions. -/
theorem feature_msvdd_dual_equivalence [Fintype ι] [Fintype κ]
    {Φ : X → H} {K : X → X → ℝ} (hK : ∀ a b : X, K a b = ⟪Φ a, Φ b⟫_ℝ)
    {x : ι → X} {Δ : ι → ℝ} {C : ℝ} (hC : 0 < C)
    (hbigM : ∀ (i : ι) (αj : ι → ℝ), (∀ k : ι, 0 ≤ αj k ∧ αj k ≤ C) →
      kernelQuadForm K x αj (x i) ≤ Δ i) :
    (∀ R c ξ z, IsFeatureMSVDDOptimal Φ x Δ C R c ξ z →
      ∃ α : ι → κ → ℝ, IsKernelMSVDDOptimal K x Δ C R ξ α z) ∧
    (∀ R ξ α z, IsKernelMSVDDOptimal K x Δ C R ξ α z →
      IsFeatureMSVDDOptimal Φ x Δ C R (fun j : κ ↦ ∑ i : ι, α i j • Φ (x i)) ξ z) :=
  ⟨fun _ _ _ _ hopt ↦
      let ⟨α, _, hdual⟩ := isKernelMSVDDOptimal_of_isFeatureMSVDDOptimal hK hC hopt hbigM
      ⟨α, hdual⟩,
    fun _ _ _ _ hopt ↦ isFeatureMSVDDOptimal_of_isKernelMSVDDOptimal hK hC hopt hbigM⟩

/-- **Theorem 3.1 (kernel big-$M$ instantiation)**: when
$\mathcal{K}(\mathbf{a}, \mathbf{b}) = \langle \Phi(\mathbf{a}), \Phi(\mathbf{b}) \rangle$ and
$0 < C$, instantiating $\Delta_i$ with the sign-corrected big-$M$ constant `kernelBigM K C x`
discharges the big-$M$ hypothesis via `kernelQuadForm_le_kernelBigM`, yielding full
optimal-solution equivalence between $\mathrm{(F^{\Phi}_{MSVDD})}$ and
$\mathrm{(F^{\mathcal{K}}_{MSVDD})}$. -/
theorem feature_msvdd_dual_equivalence_kernelBigM [Fintype ι] [Fintype κ]
    {Φ : X → H} {K : X → X → ℝ} (hK : ∀ a b : X, K a b = ⟪Φ a, Φ b⟫_ℝ)
    {x : ι → X} {C : ℝ} (hC : 0 < C) :
    (∀ R c ξ z, IsFeatureMSVDDOptimal Φ x (kernelBigM K C x) C R c ξ z →
      ∃ α : ι → κ → ℝ, IsKernelMSVDDOptimal K x (kernelBigM K C x) C R ξ α z) ∧
    (∀ R ξ α z, IsKernelMSVDDOptimal K x (kernelBigM K C x) C R ξ α z →
      IsFeatureMSVDDOptimal Φ x (kernelBigM K C x) C R
        (fun j : κ ↦ ∑ i : ι, α i j • Φ (x i)) ξ z) :=
  feature_msvdd_dual_equivalence hK hC
    fun i _ hαj ↦ kernelQuadForm_le_kernelBigM K hC.le x hαj i

/-- **Theorem 3.1 (existence equivalence)**: under
$\mathcal{K}(\mathbf{a}, \mathbf{b}) = \langle \Phi(\mathbf{a}), \Phi(\mathbf{b}) \rangle$,
$0 < C$, and the big-$M$ bound `hbigM`, $\mathrm{(F^{\Phi}_{MSVDD})}$ admits a global optimal
solution if and only if $\mathrm{(F^{\mathcal{K}}_{MSVDD})}$ admits a global optimal
solution. -/
theorem feature_msvdd_exists_optimal_iff_kernel_exists_optimal [Fintype ι] [Fintype κ]
    {Φ : X → H} {K : X → X → ℝ} (hK : ∀ a b : X, K a b = ⟪Φ a, Φ b⟫_ℝ)
    {x : ι → X} {Δ : ι → ℝ} {C : ℝ} (hC : 0 < C)
    (hbigM : ∀ (i : ι) (αj : ι → ℝ), (∀ k : ι, 0 ≤ αj k ∧ αj k ≤ C) →
      kernelQuadForm K x αj (x i) ≤ Δ i) :
    (∃ R c ξ z, IsFeatureMSVDDOptimal (κ := κ) Φ x Δ C R c ξ z) ↔
      (∃ R ξ α z, IsKernelMSVDDOptimal (κ := κ) K x Δ C R ξ α z) := by
  constructor
  · rintro ⟨R, c, ξ, z, hopt⟩
    obtain ⟨α, _, hdual⟩ := isKernelMSVDDOptimal_of_isFeatureMSVDDOptimal hK hC hopt hbigM
    exact ⟨R, ξ, α, z, hdual⟩
  · rintro ⟨R, ξ, α, z, hopt⟩
    exact ⟨R, _, ξ, z, isFeatureMSVDDOptimal_of_isKernelMSVDDOptimal hK hC hopt hbigM⟩

/-- **Theorem 3.1 (existence equivalence at `kernelBigM`)**: instantiation of
`feature_msvdd_exists_optimal_iff_kernel_exists_optimal` at the sign-corrected big-$M$ constant
$\Delta_i = \mathrm{kernelBigM}\;\mathcal{K}\;C\;\mathbf{x}\;i$. -/
theorem feature_msvdd_exists_optimal_iff_kernel_exists_optimal_kernelBigM [Fintype ι] [Fintype κ]
    {Φ : X → H} {K : X → X → ℝ} (hK : ∀ a b : X, K a b = ⟪Φ a, Φ b⟫_ℝ)
    {x : ι → X} {C : ℝ} (hC : 0 < C) :
    (∃ R c ξ z, IsFeatureMSVDDOptimal (κ := κ) Φ x (kernelBigM K C x) C R c ξ z) ↔
      (∃ R ξ α z, IsKernelMSVDDOptimal (κ := κ) K x (kernelBigM K C x) C R ξ α z) :=
  feature_msvdd_exists_optimal_iff_kernel_exists_optimal hK hC
    fun i _ hαj ↦ kernelQuadForm_le_kernelBigM K hC.le x hαj i

/-- Any global optimal solution of $\mathrm{(F^{\Phi}_{MSVDD})}$ and any global optimal solution
of $\mathrm{(F^{\mathcal{K}}_{MSVDD})}$ attain the exact same optimal objective value. -/
theorem msvddPrimalObj_eq_of_isFeatureMSVDDOptimal_of_isKernelMSVDDOptimal
    [Fintype ι] [Fintype κ]
    {Φ : X → H} {K : X → X → ℝ} (hK : ∀ a b : X, K a b = ⟪Φ a, Φ b⟫_ℝ)
    {x : ι → X} {Δ : ι → ℝ} {C : ℝ} (hC : 0 < C)
    (hbigM : ∀ (i : ι) (αj : ι → ℝ), (∀ k : ι, 0 ≤ αj k ∧ αj k ≤ C) →
      kernelQuadForm K x αj (x i) ≤ Δ i)
    {R₁ : κ → ℝ} {c₁ : κ → H} {ξ₁ : ι → ℝ} {z₁ : ι → κ → ℝ}
    (hopt₁ : IsFeatureMSVDDOptimal Φ x Δ C R₁ c₁ ξ₁ z₁)
    {R₂ : κ → ℝ} {ξ₂ : ι → ℝ} {α₂ : ι → κ → ℝ} {z₂ : ι → κ → ℝ}
    (hopt₂ : IsKernelMSVDDOptimal K x Δ C R₂ ξ₂ α₂ z₂) :
    msvddPrimalObj C R₁ ξ₁ = msvddPrimalObj C R₂ ξ₂ := by
  obtain ⟨α₁, _, hdual₁⟩ := isKernelMSVDDOptimal_of_isFeatureMSVDDOptimal hK hC hopt₁ hbigM
  exact le_antisymm (hdual₁.2 R₂ ξ₂ α₂ z₂ hopt₂.1) (hopt₂.2 R₁ ξ₁ α₁ z₁ hdual₁.1)

private lemma shift_radius_nonneg [Fintype ι] [Fintype κ] {C : ℝ} (hC : 0 < C)
    {Δ : ι → ℝ} (d : ι → κ → ℝ) (hd_nn : ∀ i j, 0 ≤ d i j) (hd_le : ∀ i j, d i j ≤ Δ i)
    {R : κ → ℝ} {ξ : ι → ℝ} {z : ι → κ → ℝ}
    (hξ : ∀ i, 0 ≤ ξ i) (hzbin : ∀ i j, z i j = 0 ∨ z i j = 1) (hzsum : ∀ i, ∑ j, z i j = 1)
    (hball : ∀ i j, d i j ≤ R j + ξ i + Δ i * (1 - z i j)) (hzC : ∀ j, 1 / C ≤ ∑ i, z i j) :
    let R' : κ → ℝ := fun j ↦ max 0 (R j)
    let ξ' : ι → ℝ := fun i ↦ ξ i + ∑ j : κ, min 0 (R j) * z i j
    (∀ j, 0 ≤ R' j) ∧ (∀ i, 0 ≤ ξ' i) ∧ (∀ i j, d i j ≤ R' j + ξ' i + Δ i * (1 - z i j)) ∧
      msvddPrimalObj C R' ξ' + ∑ j : κ, min 0 (R j) * (1 - C * ∑ i : ι, z i j) =
        msvddPrimalObj C R ξ ∧
      msvddPrimalObj C R' ξ' ≤ msvddPrimalObj C R ξ := by
  classical
  dsimp only
  have hsum_single : ∀ i : ι, ∀ j₂ : κ, z i j₂ = 1 →
      ∑ j : κ, min 0 (R j) * z i j = min 0 (R j₂) := fun i j₂ hz1 ↦ by
    refine (Finset.sum_eq_single (f := fun j : κ ↦ min 0 (R j) * z i j) j₂
      (fun j _ hjne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ j₂) h)).trans
      (by rw [hz1, mul_one])
    rcases hzbin i j with h0 | h1
    · rw [h0, mul_zero]
    · have hle := Finset.add_le_sum (f := fun k : κ ↦ z i k)
        (fun k _ ↦ by { rcases hzbin i k with hk0 | hk1 <;> linarith })
        (Finset.mem_univ j₂) (Finset.mem_univ j) (Ne.symm hjne)
      linarith [hzsum i]
  have hξ'_nn : ∀ i : ι, 0 ≤ ξ i + ∑ j : κ, min 0 (R j) * z i j := fun i ↦ by
    have hex : ∃ j₁ : κ, z i j₁ = 1 := by
      by_contra! hall
      linarith [Finset.sum_eq_zero (s := Finset.univ)
        fun j _ ↦ (hzbin i j).resolve_right (hall j), hzsum i]
    obtain ⟨j₁, hz1⟩ := hex
    rw [hsum_single i j₁ hz1]
    rcases le_total 0 (R j₁) with hR0 | hR0
    · rw [min_eq_left hR0, add_zero]; exact hξ i
    · rw [min_eq_right hR0]
      have hb := hball i j₁; rw [hz1, sub_self, mul_zero, add_zero] at hb
      linarith [hd_nn i j₁]
  have hball' : ∀ i j,
      d i j ≤ max 0 (R j) + (ξ i + ∑ k : κ, min 0 (R k) * z i k) + Δ i * (1 - z i j) := by
    intro i j
    rcases hzbin i j with hz0 | hz1
    · rw [hz0, sub_zero, mul_one]; linarith [le_max_left (0 : ℝ) (R j), hξ'_nn i, hd_le i j]
    · rw [hz1, sub_self, mul_zero, add_zero, hsum_single i j hz1]
      have hmm := max_add_min 0 (R j)
      have hb := hball i j; rw [hz1, sub_self, mul_zero, add_zero] at hb; linarith
  have hid : msvddPrimalObj C (fun j ↦ max 0 (R j))
      (fun i ↦ ξ i + ∑ j : κ, min 0 (R j) * z i j) +
      ∑ j : κ, min 0 (R j) * (1 - C * ∑ i : ι, z i j) = msvddPrimalObj C R ξ := by
    rw [msvddPrimalObj_def, msvddPrimalObj_def]
    have hR : ∑ j : κ, max 0 (R j) + ∑ j : κ, min 0 (R j) = ∑ j : κ, R j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [max_add_min, zero_add]
    have hξ_eq : ∑ i : ι, C * (ξ i + ∑ j : κ, min 0 (R j) * z i j) =
        ∑ i : ι, C * ξ i + ∑ j : κ, ∑ i : ι, C * (min 0 (R j) * z i j) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
    have hrem : ∑ j : κ, min 0 (R j) * (1 - C * ∑ i : ι, z i j) =
        ∑ j : κ, min 0 (R j) - ∑ j : κ, ∑ i : ι, C * (min 0 (R j) * z i j) := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hξ_eq, hrem]
    linarith
  have hle : msvddPrimalObj C (fun j ↦ max 0 (R j))
      (fun i ↦ ξ i + ∑ j : κ, min 0 (R j) * z i j) ≤ msvddPrimalObj C R ξ := by
    have hsp : 0 ≤ ∑ j : κ, min 0 (R j) * (1 - C * ∑ i : ι, z i j) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg_of_nonpos_of_nonpos (min_le_left _ _)
        (by linarith [(div_le_iff₀' hC).mp (hzC j)])
    linarith
  exact ⟨fun _ ↦ le_max_left _ _, hξ'_nn, hball', hid, hle⟩

omit [InnerProductSpace ℝ H] in
/-- If $C > 0$ and $\Delta_i$ bounds $\|\Phi(\mathbf{x}_i) - \mathbf{c}_j\|^2$ in an optimal
solution of $\mathrm{(F^{\Phi}_{MSVDD})}$, then any sphere $j_0$ with $\sum_{i \in N} z_{i j_0} >
1/C$ satisfies $R_{j_0} \ge 0$. -/
theorem radius_nonneg_of_isFeatureMSVDDOptimal_of_gt [Fintype ι] [Fintype κ]
    {Φ : X → H} {x : ι → X} {Δ : ι → ℝ} {C : ℝ} (hC : 0 < C)
    {R : κ → ℝ} {c : κ → H} {ξ : ι → ℝ} {z : ι → κ → ℝ}
    (hopt : IsFeatureMSVDDOptimal Φ x Δ C R c ξ z)
    (hbigM : ∀ i : ι, ∀ j : κ, ‖Φ (x i) - c j‖ ^ 2 ≤ Δ i)
    {j₀ : κ} (hgt : 1 / C < ∑ i : ι, z i j₀) :
    0 ≤ R j₀ := by
  by_contra! hRneg
  rcases hopt with ⟨⟨hξ, hzbin, hzsum, hball, hzC⟩, hmin⟩
  have hzC' : ∀ j : κ, 1 / C ≤ ∑ i : ι, z i j :=
    fun j ↦ (div_le_iff₀' hC).mpr (by simpa [Finset.mul_sum] using hzC j)
  obtain ⟨_, hξ', hball', hid, _⟩ := shift_radius_nonneg hC
    (fun i j ↦ ‖Φ (x i) - c j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hbigM hξ hzbin hzsum hball hzC'
  have hpos : 0 < ∑ j : κ, min 0 (R j) * (1 - C * ∑ i : ι, z i j) :=
    Finset.sum_pos' (fun j _ ↦ mul_nonneg_of_nonpos_of_nonpos (min_le_left _ _)
        (by linarith [(div_le_iff₀' hC).mp (hzC' j)]))
      ⟨j₀, Finset.mem_univ j₀, mul_pos_of_neg_of_neg (by rwa [min_eq_right hRneg.le])
        (by linarith [(div_lt_iff₀' hC).mp hgt])⟩
  linarith [hmin _ c _ z ⟨hξ', hzbin, hzsum, hball', hzC⟩]

omit [InnerProductSpace ℝ H] in
/-- Whenever $C > 0$ and $\Delta_i$ bounds $\|\Phi(\mathbf{x}_i) - \mathbf{c}_j\|^2$ in an optimal
solution of $\mathrm{(F^{\Phi}_{MSVDD})}$, there exists an optimal solution with $\hat{R}_j \ge 0$
for all $j \in P$. -/
theorem exists_isFeatureMSVDDOptimal_radius_nonneg [Fintype ι] [Fintype κ]
    {Φ : X → H} {x : ι → X} {Δ : ι → ℝ} {C : ℝ} (hC : 0 < C)
    {R : κ → ℝ} {c : κ → H} {ξ : ι → ℝ} {z : ι → κ → ℝ}
    (hopt : IsFeatureMSVDDOptimal Φ x Δ C R c ξ z)
    (hbigM : ∀ i : ι, ∀ j : κ, ‖Φ (x i) - c j‖ ^ 2 ≤ Δ i) :
    ∃ (R' : κ → ℝ) (ξ' : ι → ℝ),
      IsFeatureMSVDDOptimal Φ x Δ C R' c ξ' z ∧ ∀ j : κ, 0 ≤ R' j := by
  rcases hopt with ⟨⟨hξ, hzbin, hzsum, hball, hzC⟩, hmin⟩
  obtain ⟨hR', hξ', hball', _, hle⟩ := shift_radius_nonneg hC
    (fun i j ↦ ‖Φ (x i) - c j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hbigM hξ hzbin hzsum hball
    fun j ↦ (div_le_iff₀' hC).mpr (by simpa [Finset.mul_sum] using hzC j)
  exact ⟨_, _, ⟨⟨hξ', hzbin, hzsum, hball', hzC⟩,
    fun R'' c'' ξ'' z'' hfeas'' ↦ hle.trans (hmin R'' c'' ξ'' z'' hfeas'')⟩, hR'⟩

/-- Whenever $C > 0$, $\mathcal{K}(\mathbf{a}, \mathbf{b}) = \langle \Phi(\mathbf{a}),
\Phi(\mathbf{b}) \rangle$, and $\Delta_i$ bounds the kernel quadratic forms of an optimal
solution of $\mathrm{(F^{\mathcal{K}}_{MSVDD})}$, there exists an optimal solution with
$\hat{R}_j \ge 0$ for all $j \in P$. -/
theorem exists_isKernelMSVDDOptimal_radius_nonneg [Fintype ι] [Fintype κ]
    {Φ : X → H} {K : X → X → ℝ} (hK : ∀ a b : X, K a b = ⟪Φ a, Φ b⟫_ℝ)
    {x : ι → X} {Δ : ι → ℝ} {C : ℝ} (hC : 0 < C)
    {R : κ → ℝ} {ξ : ι → ℝ} {α : ι → κ → ℝ} {z : ι → κ → ℝ}
    (hopt : IsKernelMSVDDOptimal K x Δ C R ξ α z)
    (hbigM : ∀ i : ι, ∀ j : κ, kernelQuadForm K x (fun k ↦ α k j) (x i) ≤ Δ i) :
    ∃ (R' : κ → ℝ) (ξ' : ι → ℝ),
      IsKernelMSVDDOptimal K x Δ C R' ξ' α z ∧ ∀ j : κ, 0 ≤ R' j := by
  rcases hopt with ⟨⟨hξ, hzbin, hzsum, hdual, hαbox, hαsum⟩, hmin⟩
  obtain ⟨hR', hξ', hball', _, hle⟩ := shift_radius_nonneg hC
    (fun i j ↦ kernelQuadForm K x (fun k ↦ α k j) (x i))
    (fun i j ↦ by rw [← norm_sub_weightedSum_sq_eq_kernelQuadForm hK]; exact sq_nonneg _)
    hbigM hξ hzbin hzsum hdual fun j ↦ (div_le_iff₀' hC).mpr (by
      have h1 : (1 : ℝ) = ∑ i : ι, α i j := (hαsum j).symm
      have h2 : ∑ i : ι, α i j ≤ ∑ i : ι, C * z i j :=
        Finset.sum_le_sum fun i _ ↦ (hαbox i j).2
      simpa [Finset.mul_sum] using h1.trans_le h2)
  exact ⟨_, _, ⟨⟨hξ', hzbin, hzsum, hball', hαbox, hαsum⟩,
    fun R'' ξ'' α'' z'' hfeas'' ↦ hle.trans (hmin R'' ξ'' α'' z'' hfeas'')⟩, hR'⟩

end Theorem31

/-! ### Proposition 3.4: Equivalence with Classical Dual SVDD for $p = 1$ -/

section SingleSphereEquivalence

variable {X H ι : Type*}

/-- Feasibility predicate for Tax and Duin's classical dual SVDD formulation
$\mathrm{(F^{\mathcal{K}}_{DSVDD})}$: $0 \le \hat{\alpha}_k \le C$ and
$\sum_{k \in N} \hat{\alpha}_k = 1$. -/
def IsClassicalDualSVDDFeasible [Fintype ι] (C : ℝ) (α : ι → ℝ) : Prop :=
  (∀ k : ι, 0 ≤ α k ∧ α k ≤ C) ∧ ∑ k : ι, α k = 1

/-- Equation lemma unfolding `IsClassicalDualSVDDFeasible`. -/
lemma isClassicalDualSVDDFeasible_def [Fintype ι] (C : ℝ) (α : ι → ℝ) :
    IsClassicalDualSVDDFeasible C α =
      ((∀ k : ι, 0 ≤ α k ∧ α k ≤ C) ∧ ∑ k : ι, α k = 1) := rfl

/-- Objective function
$\sum_{k \in N} \hat{\alpha}_k \mathcal{K}(\mathbf{x}_k, \mathbf{x}_k) -
\sum_{k \in N} \sum_{l \in N} \hat{\alpha}_k \hat{\alpha}_l \mathcal{K}(\mathbf{x}_k,
\mathbf{x}_l)$ of the classical dual SVDD maximization problem
$\mathrm{(F^{\mathcal{K}}_{DSVDD})}$. -/
def classicalDualSVDDObj [Fintype ι] (K : X → X → ℝ) (x : ι → X) (α : ι → ℝ) : ℝ :=
  ∑ k : ι, α k * K (x k) (x k) - ∑ k : ι, ∑ l : ι, α k * α l * K (x k) (x l)

/-- Equation lemma unfolding `classicalDualSVDDObj`. -/
lemma classicalDualSVDDObj_def [Fintype ι] (K : X → X → ℝ) (x : ι → X) (α : ι → ℝ) :
    classicalDualSVDDObj K x α =
      ∑ k : ι, α k * K (x k) (x k) - ∑ k : ι, ∑ l : ι, α k * α l * K (x k) (x l) := rfl

/-- Global optimality predicate for the classical dual SVDD maximization problem
$\mathrm{(F^{\mathcal{K}}_{DSVDD})}$. -/
def IsClassicalDualSVDDOptimal [Fintype ι] (K : X → X → ℝ) (x : ι → X) (C : ℝ)
    (α : ι → ℝ) : Prop :=
  IsClassicalDualSVDDFeasible C α ∧
    ∀ α' : ι → ℝ, IsClassicalDualSVDDFeasible C α' →
      classicalDualSVDDObj K x α' ≤ classicalDualSVDDObj K x α

/-- Equation lemma unfolding `IsClassicalDualSVDDOptimal`. -/
lemma isClassicalDualSVDDOptimal_def [Fintype ι] (K : X → X → ℝ) (x : ι → X) (C : ℝ)
    (α : ι → ℝ) :
    IsClassicalDualSVDDOptimal K x C α =
      (IsClassicalDualSVDDFeasible C α ∧
        ∀ α' : ι → ℝ, IsClassicalDualSVDDFeasible C α' →
          classicalDualSVDDObj K x α' ≤ classicalDualSVDDObj K x α) := rfl

/-- For $p = 1$ (`κ = Fin 1`), every feasible solution
$(R, \boldsymbol{\xi}, \boldsymbol{\alpha}, \mathbf{z})$ of
$\mathrm{(F_1^{\mathcal{K}}_{MSVDD})}$ yields a feasible vector $\hat{\alpha}_i = \alpha_{i,0}$
for $\mathrm{(F^{\mathcal{K}}_{DSVDD})}$ satisfying
$\mathrm{obj_{DSVDD}}(\hat{\alpha}) \le R_0 + \sum_{i \in N} C \xi_i$. -/
theorem classicalDualSVDDObj_le_msvddPrimalObj_fin1 [Fintype ι]
    {K : X → X → ℝ} {x : ι → X} {Δ : ι → ℝ} {C : ℝ}
    {R : Fin 1 → ℝ} {ξ : ι → ℝ} {α : ι → Fin 1 → ℝ} {z : ι → Fin 1 → ℝ}
    (hfeas : IsKernelMSVDDFeasible K x Δ C R ξ α z) :
    IsClassicalDualSVDDFeasible C (fun i ↦ α i 0) ∧
      classicalDualSVDDObj K x (fun i ↦ α i 0) ≤ msvddPrimalObj C R ξ := by
  rcases hfeas with ⟨hξ, _, hzsum, hdual, hαbox, hαsum⟩
  have hz1 : ∀ i : ι, z i 0 = 1 := fun i ↦ by
    simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] using hzsum i
  refine ⟨⟨fun i ↦ ⟨(hαbox i 0).1, by simpa [hz1 i] using (hαbox i 0).2⟩, hαsum 0⟩, ?_⟩
  have hweighted : ∑ i : ι, α i 0 * kernelQuadForm K x (fun k ↦ α k 0) (x i) ≤
      ∑ i : ι, α i 0 * (R 0 + ξ i) := by
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hαbox i 0).1
    have hd := hdual i 0; rw [hz1 i, sub_self, mul_zero, add_zero] at hd; exact hd
  have hlhs : ∑ i : ι, α i 0 * kernelQuadForm K x (fun k ↦ α k 0) (x i) =
      classicalDualSVDDObj K x (fun i ↦ α i 0) := by
    simp only [kernelQuadForm_def, classicalDualSVDDObj, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    have hmid : ∑ i : ι, α i 0 * (2 * ∑ k : ι, α k 0 * K (x i) (x k)) =
        2 * ∑ k : ι, ∑ l : ι, α k 0 * α l 0 * K (x k) (x l) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have hlast : ∑ i : ι, α i 0 * ∑ k : ι, ∑ l : ι, α k 0 * α l 0 * K (x k) (x l) =
        ∑ k : ι, ∑ l : ι, α k 0 * α l 0 * K (x k) (x l) := by
      rw [← Finset.sum_mul, hαsum 0, one_mul]
    rw [hmid, hlast]; ring
  have hrhs : ∑ i : ι, α i 0 * (R 0 + ξ i) ≤ msvddPrimalObj C R ξ := by
    rw [msvddPrimalObj_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have h1 : ∑ i : ι, α i 0 * (R 0 + ξ i) = (∑ i : ι, α i 0) * R 0 + ∑ i : ι, α i 0 * ξ i := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [h1, hαsum 0, one_mul]
    have hsum_le : ∑ i : ι, α i 0 * ξ i ≤ ∑ i : ι, C * ξ i := Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (by simpa [hz1 i] using (hαbox i 0).2) (hξ i)
    linarith
  linarith

/-- For a Mercer/inner-product kernel $\mathcal{K}(\mathbf{a}, \mathbf{b}) =
\langle \Phi(\mathbf{a}), \Phi(\mathbf{b}) \rangle$ with $0 < C$ and $1 \le \sum_{i \in N} C$,
the single-sphere formulation $\mathrm{(F_1^{\mathcal{K}}_{MSVDD})}$ (`κ = Fin 1`) and the
classical dual SVDD problem $\mathrm{(F^{\mathcal{K}}_{DSVDD})}$ have the exact same optimal
objective value:
1. Any optimal solution $(R^*, \boldsymbol{\xi}^*, \boldsymbol{\alpha}^*, \mathbf{z}^*)$ of
   $\mathrm{(F_1^{\mathcal{K}}_{MSVDD})}$ restricts to a feasible vector $\hat{\alpha}^*_i =
   \alpha^*_{i,0}$ of $\mathrm{(F^{\mathcal{K}}_{DSVDD})}$ whose primal objective equals the
   global maximum of $\mathrm{obj_{DSVDD}}$ over all feasible $\alpha'$, and $\hat{\alpha}^*$ is
   optimal for $\mathrm{(F^{\mathcal{K}}_{DSVDD})}$ if and only if complementary slackness
   $\mathrm{obj_{DSVDD}}(\hat{\alpha}^*) = R^*_0 + \sum_{i \in N} C \xi^*_i$ holds.
2. Any optimal solution $\hat{\alpha}^*$ of $\mathrm{(F^{\mathcal{K}}_{DSVDD})}$ extends to an
   optimal solution $(\hat{R}^*, \hat{\boldsymbol{\xi}}^*, \hat{\alpha}^*, \mathbf{1})$ of
   $\mathrm{(F_1^{\mathcal{K}}_{MSVDD})}$ with $\hat{R}^*_0 \ge 0$ and equal objective value. -/
theorem single_sphere_kernel_msvdd_equiv_classical_dual [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Fintype ι]
    {Φ : X → H} {K : X → X → ℝ} (hK : ∀ a b : X, K a b = ⟪Φ a, Φ b⟫_ℝ)
    {x : ι → X} {Δ : ι → ℝ} {C : ℝ} (hC : 0 < C) (hwC : 1 ≤ ∑ _i : ι, C * (1 : ℝ)) :
    (∀ (R : Fin 1 → ℝ) (ξ : ι → ℝ) (α : ι → Fin 1 → ℝ) (z : ι → Fin 1 → ℝ),
      IsKernelMSVDDOptimal K x Δ C R ξ α z →
        IsClassicalDualSVDDFeasible C (fun i ↦ α i 0) ∧
          (∀ α' : ι → ℝ, IsClassicalDualSVDDFeasible C α' →
            classicalDualSVDDObj K x α' ≤ msvddPrimalObj C R ξ) ∧
          (IsClassicalDualSVDDOptimal K x C (fun i ↦ α i 0) ↔
            classicalDualSVDDObj K x (fun i ↦ α i 0) = msvddPrimalObj C R ξ)) ∧
    (∀ αhat : ι → ℝ, IsClassicalDualSVDDOptimal K x C αhat →
      ∃ (Rhat : Fin 1 → ℝ) (ξhat : ι → ℝ),
        IsKernelMSVDDOptimal K x Δ C Rhat ξhat (fun i _ ↦ αhat i) (fun _ _ ↦ 1) ∧
          msvddPrimalObj C Rhat ξhat = classicalDualSVDDObj K x αhat ∧ 0 ≤ Rhat 0) := by
  have hobj_inner : ∀ β : ι → ℝ,
      classicalDualSVDDObj K x β = ∑ i : ι, β i * ‖Φ (x i)‖ ^ 2 - ‖∑ i : ι, β i • Φ (x i)‖ ^ 2 := by
    intro β; dsimp [classicalDualSVDDObj]; simp_rw [hK, real_inner_self_eq_norm_sq]; congr 1
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_sum]; exact Finset.sum_congr rfl fun l _ ↦ by
      rw [real_inner_smul_left, real_inner_smul_right]; ring
  obtain ⟨αstar, R₀, ξ₀, hα_box, hα_sum1, _, hξ₀_nn, hball₀, hle_dual, hmax_dual⟩ :=
    exists_dual_maximizer_and_primal_envelope (fun i ↦ Φ (x i)) hC (w := fun _ ↦ 1)
      (fun _ ↦ Or.inr rfl) hwC
  have hfeas₀ : IsKernelMSVDDFeasible (κ := Fin 1) K x Δ C
      (fun _ ↦ R₀) ξ₀ (fun i _ ↦ αstar i) (fun _ _ ↦ 1) := by
    refine ⟨hξ₀_nn, fun _ _ ↦ Or.inr rfl, fun _ ↦ by simp, fun i _ ↦ ?_,
      fun i _ ↦ ⟨(hα_box i).1, (hα_box i).2⟩, fun _ ↦ hα_sum1⟩
    rw [sub_self, mul_zero, add_zero, ← norm_sub_weightedSum_sq_eq_kernelQuadForm hK]
    exact hball₀ i rfl
  have hval₀ : msvddPrimalObj (κ := Fin 1) C (fun _ ↦ R₀) ξ₀ ≤ classicalDualSVDDObj K x αstar := by
    rw [msvddPrimalObj_def, hobj_inner]
    simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ← Finset.mul_sum]
      using hle_dual
  refine ⟨?_, ?_⟩
  · intro R ξ α z ⟨hfeas, hmin⟩
    obtain ⟨hcfeas, hle⟩ := classicalDualSVDDObj_le_msvddPrimalObj_fin1 hfeas
    have hz1 : ∀ i : ι, z i 0 = 1 := fun i ↦ by
      simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] using hfeas.2.2.1 i
    have hweak_star : classicalDualSVDDObj K x αstar ≤ msvddPrimalObj C R ξ := by
      rw [hobj_inner, msvddPrimalObj_def]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ← Finset.mul_sum]
      exact single_cluster_weak_duality (fun i ↦ Φ (x i)) hC.le (fun _ ↦ Or.inr rfl)
        hfeas.1 (fun i _ ↦ by
          have hd := hfeas.2.2.2.1 i 0
          rw [hz1 i, sub_self, mul_zero, add_zero,
            ← norm_sub_weightedSum_sq_eq_kernelQuadForm hK] at hd
          exact hd)
        hα_box hα_sum1
    have hall : ∀ α' : ι → ℝ, IsClassicalDualSVDDFeasible C α' →
        classicalDualSVDDObj K x α' ≤ msvddPrimalObj C R ξ := fun α' hα' ↦ by
      have h1 : classicalDualSVDDObj K x α' ≤ classicalDualSVDDObj K x αstar := by
        rw [hobj_inner, hobj_inner]
        exact hmax_dual α'
          (fun i ↦ ⟨(hα'.1 i).1, by simpa only [mul_one] using (hα'.1 i).2⟩) hα'.2
      linarith
    refine ⟨hcfeas, hall,
      ⟨fun hopt' ↦ le_antisymm hle
        (((hmin (fun _ ↦ R₀) ξ₀ (fun i _ ↦ αstar i) (fun _ _ ↦ 1) hfeas₀).trans hval₀).trans
          (hopt'.2 αstar ⟨fun i ↦ ⟨(hα_box i).1,
            by simpa only [mul_one] using (hα_box i).2⟩, hα_sum1⟩)),
      fun heq ↦ ⟨hcfeas, fun α' hα' ↦ heq ▸ hall α' hα'⟩⟩⟩
  · intro αhat ⟨hαhat_feas, hαhat_max⟩
    obtain ⟨Rhat0, ξhat0, hRhat_nn, hξhat_nn, hballhat, hle_hat⟩ :=
      exists_primal_envelope_of_dual_maximizer (fun i ↦ Φ (x i)) hC (w := fun _ ↦ 1)
        (fun _ ↦ Or.inr rfl) hwC
        (fun i ↦ ⟨(hαhat_feas.1 i).1, by simpa only [mul_one] using (hαhat_feas.1 i).2⟩)
        hαhat_feas.2 (fun β hβ_box hβ_sum1 ↦ by
          rw [← hobj_inner, ← hobj_inner]
          exact hαhat_max β ⟨fun i ↦ ⟨(hβ_box i).1, by simpa only [mul_one] using (hβ_box i).2⟩,
            hβ_sum1⟩)
    have hfeas_hat : IsKernelMSVDDFeasible (κ := Fin 1) K x Δ C (fun _ ↦ Rhat0) ξhat0
        (fun i _ ↦ αhat i) (fun _ _ ↦ 1) := by
      refine ⟨hξhat_nn, fun _ _ ↦ Or.inr rfl, fun _ ↦ by simp, fun i _ ↦ ?_,
        fun i _ ↦ ⟨(hαhat_feas.1 i).1, by simpa only [mul_one] using (hαhat_feas.1 i).2⟩,
        fun _ ↦ hαhat_feas.2⟩
      rw [sub_self, mul_zero, add_zero, ← norm_sub_weightedSum_sq_eq_kernelQuadForm hK]
      exact hballhat i rfl
    obtain ⟨_, hweak_hat⟩ := classicalDualSVDDObj_le_msvddPrimalObj_fin1 hfeas_hat
    have hval_hat :
        msvddPrimalObj (κ := Fin 1) C (fun _ ↦ Rhat0) ξhat0 = classicalDualSVDDObj K x αhat := by
      refine le_antisymm ?_ hweak_hat
      rw [msvddPrimalObj_def, hobj_inner]
      simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ← Finset.mul_sum]
        using hle_hat
    refine ⟨fun _ ↦ Rhat0, ξhat0, ⟨hfeas_hat, fun R' ξ' α' z' hfeas' ↦ ?_⟩, hval_hat, hRhat_nn⟩
    have hz1' : ∀ i : ι, z' i 0 = 1 := fun i ↦ by
      simpa only [Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton] using hfeas'.2.2.1 i
    have hweak_hat' : classicalDualSVDDObj K x αhat ≤ msvddPrimalObj C R' ξ' := by
      rw [hobj_inner, msvddPrimalObj_def]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ← Finset.mul_sum]
      exact single_cluster_weak_duality (fun i ↦ Φ (x i)) hC.le (fun _ ↦ Or.inr rfl)
        hfeas'.1 (fun i _ ↦ by
          have hd := hfeas'.2.2.2.1 i 0
          rw [hz1' i, sub_self, mul_zero, add_zero,
            ← norm_sub_weightedSum_sq_eq_kernelQuadForm hK] at hd
          exact hd)
        (fun i ↦ ⟨(hαhat_feas.1 i).1, by simpa only [mul_one] using (hαhat_feas.1 i).2⟩)
        hαhat_feas.2
    linarith

/-- If $\sum_{i \in N} C < 1$, the classical dual SVDD problem $\mathrm{(F^{\mathcal{K}}_{DSVDD})}$
is infeasible. -/
theorem not_isClassicalDualSVDDFeasible_of_sum_C_lt_one [Fintype ι]
    {C : ℝ} (hlt : ∑ _i : ι, C < 1) (α : ι → ℝ) :
    ¬ IsClassicalDualSVDDFeasible C α := by
  rintro ⟨hα, hsum⟩
  have hle : ∑ i : ι, α i ≤ ∑ _i : ι, C := Finset.sum_le_sum fun i _ ↦ (hα i).2
  linarith

/-- If $\sum_{i \in N} C < 1$, the single-sphere kernelized dual MSVDD formulation
$\mathrm{(F_1^{\mathcal{K}}_{MSVDD})}$ (`κ = Fin 1`) is infeasible. -/
theorem not_isKernelMSVDDFeasible_fin1_of_sum_C_lt_one [Fintype ι]
    (K : X → X → ℝ) (x : ι → X) (Δ : ι → ℝ) {C : ℝ} (hlt : ∑ _i : ι, C < 1)
    (R : Fin 1 → ℝ) (ξ : ι → ℝ) (α : ι → Fin 1 → ℝ) (z : ι → Fin 1 → ℝ) :
    ¬ IsKernelMSVDDFeasible K x Δ C R ξ α z :=
  fun hfeas ↦ not_isClassicalDualSVDDFeasible_of_sum_C_lt_one hlt (fun i ↦ α i 0)
    (classicalDualSVDDObj_le_msvddPrimalObj_fin1 hfeas).1

end SingleSphereEquivalence

end Papers.arxiv_2507_11106

