module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. M. Fedin, A. A. Morozov, "Mathematical
   aspects of the decomposition of diagonal U(N) operators", arXiv:2510.11735 (v1),
   https://arxiv.org/abs/2510.11735. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2510_11735.SignMatrix
public import «Papers».arxiv_2510_11735.Appendix

/-!
# Recurrent Decomposition of Diagonal $\mathbf{U}(2^n)$ and $\mathbf{U}(N)$ Operators

Completes the central recurrent decomposition (`th:reccurent`, `eq:certralreccurentformula`), the
explicit forward and inverse linear parameter formulas of Section `sec:fullproof`, the multi-level
recursive reduction to $\mathbf{U}(1)$, $\mathbf{SU}(2)$, and two-qubit $L(k)$ gates, and the
block-unitary $\mathbf{U}(N)$ diagonal reduction from M. M. Fedin and A. A. Morozov,
*"Mathematical aspects of the decomposition of diagonal U(N) operators"*, `arXiv:2510.11735v1`:
- Specialization `pbtParamLinearEquiv` of $\mathcal{L}$ to `pbtSeq`, forward component identities,
  `evenParams` and `oddParams`, column-vector, row-vector, and component formulas for
  $\mathcal{L}^{-1}$, and counterexamples on $n = 3$ qubits for `sec:fullproof`.
- Single-step recurrent decomposition of $D_n(\alpha)$, unified equivalence
  `recurrent_decomposition_equiv`, base-level $n = 1$ decompositions
  `diagUnitary_one_eq_smul_diagSU2` and `diagUnitary_one_eq_recurrent`, multi-level circuit
  `recurrentFullCircuit`, elementary unitary gate list `recurrentGateFactors` ($2^n - 2$
  non-diagonal $L(k)$ gates for $n \ge 1$), and two-qubit non-vacuity witness.
- Explicit decomposition of any diagonal unitary matrix in $\mathbf{U}(N)$ ($N < 2^{m+1}$) as the
  leading $N \times N$ submatrix of a recurrent circuit in `unitarySubgroup (m + 1) N hN` and
  under `unitaryEmbedHom (m + 1) N hN`, plus a $3 \times 3$ non-vacuity witness.

## Main declarations

- `Papers.«arxiv-2510.11735».pbtParamLinearEquiv`, `paramLinearEquiv_apply_split_zero`,
  `paramLinearEquiv_apply_split_one`, `evenParams`,
  `oddParams`: forward parameter map $\mathcal{L}$.
- `Papers.«arxiv-2510.11735».paramLinearEquiv_symm_fst_eq`, `paramLinearEquiv_symm_snd_eq`,
  `paramLinearEquiv_symm_snd_row_eq`, `paramLinearEquiv_symm_snd_apply`: column-vector, row-vector,
  and component formulas for $\mathcal{L}^{-1}$.
- `Papers.«arxiv-2510.11735».counterexample_printed_inverse_beta_component`,
  `Papers.«arxiv-2510.11735».counterexample_printed_inverse_beta_row_mul`: $n = 3$ counterexamples.
- `Papers.«arxiv-2510.11735».diagUnitary_succ_eq_recurrent_pbt`, `diagUnitary_eq_recurrent_pbt`,
  `recurrent_decomposition_equiv`, `diagUnitary_one_eq_smul_diagSU2`,
  `diagUnitary_one_eq_recurrent`: single-step, unified, and $n = 1$ decompositions (`th:reccurent`).
- `Papers.«arxiv-2510.11735».recurrentFullCircuit`, `diagUnitary_eq_recurrentFullCircuit`,
  `recurrentGateFactors`, `nonDiagGateCount_recurrentGateFactors`: multi-level circuit and count.
- `Papers.«arxiv-2510.11735».exists_diag_unitaryN_recurrent_submatrix`,
  `Papers.«arxiv-2510.11735».exists_diag_unitaryGroup_recurrent_submatrix`: $\mathbf{U}(N)$ diagonal
  operator decompositions inside `unitarySubgroup` and via `unitaryEmbedHom`.
- `Papers.«arxiv-2510.11735».witness_recurrent_decomposition_two_qubit`,
  `Papers.«arxiv-2510.11735».witness_unitary3_recurrent_submatrix`: unconditional witnesses.

## Source correspondence

- `sec:fullproof` (`parts/Chapter5.tex:841-879`): `pbtParamLinearEquiv`,
  `paramLinearEquiv_apply_split_zero`, `paramLinearEquiv_apply_split_one`, `evenParams`,
  `oddParams`, `paramLinearEquiv_symm_fst_eq`, `paramLinearEquiv_symm_fst_apply`,
  `paramLinearEquiv_symm_snd_eq`, `paramLinearEquiv_symm_snd_row_eq`,
  `paramLinearEquiv_symm_snd_apply`.
- `th:reccurent`, `eq:certralreccurentformula` (`parts/Chapter0.tex:5-6, 28-47, 56-60`,
  `parts/Chapter5.tex:834-879`): `diagUnitary_pbtParamLinearEquiv_eq_recurrent`,
  `diagUnitary_succ_eq_recurrent_pbt`, `diagUnitary_succ_eq_recurrent_pbt_prod`,
  `diagUnitary_eq_recurrent_pbt`, `recurrent_decomposition_equiv`,
  `diagUnitary_one_eq_smul_diagSU2`, `diagUnitary_one_eq_recurrent`, `recurrentFullCircuit`,
  `diagUnitary_eq_recurrentFullCircuit`, `recurrentGateFactors`,
  `diagUnitary_eq_prod_recurrentGateFactors`, `recurrentGateFactors_mem_unitaryGroup`,
  `nonDiagGateCount_recurrentGateFactors`, `nonDiagGateCount_recurrentGateFactors_add_two`,
  `witness_recurrent_decomposition_two_qubit`.
- $\mathbf{U}(N) \hookrightarrow \mathbf{U}(2^n)$ reduction (`parts/Chapter0.tex:21-22`,
  `parts/Appendix.tex:8-72`): `padPhases`, `diag_unitaryN_recurrent_submatrix`,
  `exists_diag_unitaryN_recurrent_submatrix`, `exists_diag_unitaryGroup_recurrent_submatrix`,
  `witness_unitary3_recurrent_submatrix`.

## Formalization notes

In `parts/Chapter5.tex:861`, the component formula for $\beta_i$ in $\mathcal{L}^{-1}$ is printed
as $\beta_i = \frac{\alpha_{2i-1} + \alpha_{2i}}{2^n} r_{j,n}^i$ (with a plus sign and unsummed
indices $2i - 1, 2i$ rather than $\sum_j \frac{\alpha_{2j-1} - \alpha_{2j}}{2^n} r_{j,n}^i$). In
`parts/Chapter5.tex:869`, the row-vector inverse formula is printed as
$\vec{\beta} = \frac{1}{2^n}(\vec{A}_1 - \vec{A}_2) r^{\mathsf{T}}$ (multiplying on the right by
$r_n^{\mathsf{T}}$, or equivalently on the left by un-transposed $r_n$ in column-vector form,
whereas $r_3 \ne r_3^{\mathsf{T}}$ and the exact inverse multiplies by $r_n$ on the right in
row-vector form or by $r_n^{\mathsf{T}}$ on the left in column-vector form). Both printed
expressions disagree with $\beta$ at $n = 3$, `pbtSeq 3`, $\bar{\alpha} = 0$, $\beta = (0, 1, 0, 0)$
(`counterexample_printed_inverse_beta_component`, `counterexample_printed_inverse_beta_row_mul`);
the repaired inverse formulas are proved in `paramLinearEquiv_symm_snd_apply`,
`paramLinearEquiv_symm_snd_row_eq`, and `paramLinearEquiv_symm_snd_eq`.
-/

public section

namespace Papers.arxiv_2510_11735

open Matrix Complex
open scoped BigOperators Matrix

/-! ### Explicit forward and inverse parameter formulas (`sec:fullproof`) -/

/-- Specialization of the linear parameter bijection $\mathcal{L}$ (`paramLinearEquiv`) to the
Perfect Binary Tree control sequence `pbtSeq (m + 1)` for $m \ge 1$
(`parts/Chapter0.tex:36-39`, `parts/Chapter5.tex:855-875`). -/
noncomputable def pbtParamLinearEquiv (m : ℕ) (hm : 1 ≤ m) :
    ((Fin (2 ^ m) → ℝ) × (Fin (2 ^ m) → ℝ)) ≃ₗ[ℝ] (Fin (2 ^ (m + 1)) → ℝ) :=
  paramLinearEquiv (pbtSeq (m + 1) (by omega)) (prefixParity_pbtSeq_bijective m hm)

theorem pbtParamLinearEquiv_def (m : ℕ) (hm : 1 ≤ m) :
    pbtParamLinearEquiv m hm =
      paramLinearEquiv (pbtSeq (m + 1) (by omega)) (prefixParity_pbtSeq_bijective m hm) := by
  rfl

@[simp]
theorem pbtParamLinearEquiv_apply (m : ℕ) (hm : 1 ≤ m)
    (p : (Fin (2 ^ m) → ℝ) × (Fin (2 ^ m) → ℝ)) :
    pbtParamLinearEquiv m hm p =
      paramLinearEquiv (pbtSeq (m + 1) (by omega)) (prefixParity_pbtSeq_bijective m hm) p := by
  rfl

@[simp]
theorem pbtParamLinearEquiv_symm_apply (m : ℕ) (hm : 1 ≤ m) (α : Fin (2 ^ (m + 1)) → ℝ) :
    (pbtParamLinearEquiv m hm).symm α =
      (paramLinearEquiv (pbtSeq (m + 1) (by omega))
        (prefixParity_pbtSeq_bijective m hm)).symm α := by
  rfl

/-- Explicit forward formula for $\mathcal{L}$ on 0-based even indices `2 * j` (1-based odd
indices $2i - 1$): $\alpha_{2i - 1} = \bar{\alpha}_i + \sum_j r_{i, n}^j \beta_j$
(`parts/Chapter5.tex:844`). -/
theorem paramLinearEquiv_apply_split_zero {m : ℕ} (A : ControlSeq (m + 1))
    (hbij : Function.Bijective (prefixParity A)) (αBar β : Fin (2 ^ m) → ℝ) (j : Fin (2 ^ m)) :
    paramLinearEquiv A hbij (αBar, β) (qubitSplitEquiv m (j, 0)) =
      αBar j + ∑ i : Fin (2 ^ m), rMatrix (m + 1) A j i * β i := by
  rw [paramLinearEquiv_apply, halfSumDiffEquiv_apply_split]
  simp [Matrix.mulVec, dotProduct]

/-- Explicit forward formula for $\mathcal{L}$ on 0-based odd indices `2 * j + 1` (1-based even
indices $2i$): $\alpha_{2i} = \bar{\alpha}_i - \sum_j r_{i, n}^j \beta_j$
(`parts/Chapter5.tex:845`). -/
theorem paramLinearEquiv_apply_split_one {m : ℕ} (A : ControlSeq (m + 1))
    (hbij : Function.Bijective (prefixParity A)) (αBar β : Fin (2 ^ m) → ℝ) (j : Fin (2 ^ m)) :
    paramLinearEquiv A hbij (αBar, β) (qubitSplitEquiv m (j, 1)) =
      αBar j - ∑ i : Fin (2 ^ m), rMatrix (m + 1) A j i * β i := by
  rw [paramLinearEquiv_apply, halfSumDiffEquiv_apply_split]
  simp [Matrix.mulVec, dotProduct, sub_eq_add_neg]

/-- Subvector $\vec{A}_1$ of phases at 0-based even indices `qubitSplitEquiv m (j, 0)`
(corresponding to 1-based odd indices $2i - 1$, `parts/Chapter5.tex:865`). -/
def evenParams {m : ℕ} (α : Fin (2 ^ (m + 1)) → ℝ) : Fin (2 ^ m) → ℝ :=
  fun j ↦ α (qubitSplitEquiv m (j, 0))

theorem evenParams_def {m : ℕ} (α : Fin (2 ^ (m + 1)) → ℝ) :
    evenParams α = fun j ↦ α (qubitSplitEquiv m (j, 0)) := by
  rfl

@[simp]
theorem evenParams_apply {m : ℕ} (α : Fin (2 ^ (m + 1)) → ℝ) (j : Fin (2 ^ m)) :
    evenParams α j = α (qubitSplitEquiv m (j, 0)) := by
  rfl

/-- Subvector $\vec{A}_2$ of phases at 0-based odd indices `qubitSplitEquiv m (j, 1)`
(corresponding to 1-based even indices $2i$, `parts/Chapter5.tex:865`). -/
def oddParams {m : ℕ} (α : Fin (2 ^ (m + 1)) → ℝ) : Fin (2 ^ m) → ℝ :=
  fun j ↦ α (qubitSplitEquiv m (j, 1))

theorem oddParams_def {m : ℕ} (α : Fin (2 ^ (m + 1)) → ℝ) :
    oddParams α = fun j ↦ α (qubitSplitEquiv m (j, 1)) := by
  rfl

@[simp]
theorem oddParams_apply {m : ℕ} (α : Fin (2 ^ (m + 1)) → ℝ) (j : Fin (2 ^ m)) :
    oddParams α j = α (qubitSplitEquiv m (j, 1)) := by
  rfl

/-- Vector inverse formula for the $\bar{\alpha}$ block of $\mathcal{L}^{-1}$:
$\vec{\bar{\alpha}} = \frac{1}{2}(\vec{A}_1 + \vec{A}_2)$ (`parts/Chapter5.tex:868`). -/
theorem paramLinearEquiv_symm_fst_eq {m : ℕ} (A : ControlSeq (m + 1))
    (hbij : Function.Bijective (prefixParity A)) (α : Fin (2 ^ (m + 1)) → ℝ) :
    ((paramLinearEquiv A hbij).symm α).1 = (1 / 2 : ℝ) • (evenParams α + oddParams α) := by
  ext j
  rw [paramLinearEquiv_symm_apply, halfSumDiffEquiv_symm_fst_apply]
  simp only [Pi.smul_apply, Pi.add_apply, evenParams_apply, oddParams_apply, smul_eq_mul]
  ring

/-- Component inverse formula $\bar{\alpha}_i = \frac{1}{2}(\alpha_{2i-1} + \alpha_{2i})$
(`parts/Chapter5.tex:860`). -/
theorem paramLinearEquiv_symm_fst_apply {m : ℕ} (A : ControlSeq (m + 1))
    (hbij : Function.Bijective (prefixParity A)) (α : Fin (2 ^ (m + 1)) → ℝ) (i : Fin (2 ^ m)) :
    ((paramLinearEquiv A hbij).symm α).1 i = (evenParams α i + oddParams α i) / 2 := by
  rw [paramLinearEquiv_symm_fst_eq]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- Column-vector inverse formula for the $\beta$ block of $\mathcal{L}^{-1}$:
$\vec{\beta} = 2^{-(m+1)} r_{m+1}^{\mathsf{T}} (\vec{A}_1 - \vec{A}_2)$
(`parts/Chapter5.tex:869`). -/
theorem paramLinearEquiv_symm_snd_eq {m : ℕ} (A : ControlSeq (m + 1))
    (hbij : Function.Bijective (prefixParity A)) (α : Fin (2 ^ (m + 1)) → ℝ) :
    ((paramLinearEquiv A hbij).symm α).2 =
      (1 / 2 ^ (m + 1) : ℝ) • ((rMatrix (m + 1) A)ᵀ *ᵥ (evenParams α - oddParams α)) := by
  have hdiff : ((halfSumDiffEquiv m).symm α).2 = (1 / 2 : ℝ) • (evenParams α - oddParams α) := by
    ext j
    rw [halfSumDiffEquiv_symm_snd_apply]
    simp only [Pi.smul_apply, Pi.sub_apply, evenParams_apply, oddParams_apply, smul_eq_mul]
    ring
  rw [paramLinearEquiv_symm_apply, hdiff, Matrix.mulVec_smul, smul_smul]
  dsimp only
  congr 1
  rw [pow_succ]
  ring

/-- Repaired row-vector inverse formula for the $\beta$ block of $\mathcal{L}^{-1}$:
$\vec{\beta} = \frac{1}{2^{m+1}} (\vec{A}_1 - \vec{A}_2) r_{m+1}$
(`parts/Chapter5.tex:869`). -/
theorem paramLinearEquiv_symm_snd_row_eq {m : ℕ} (A : ControlSeq (m + 1))
    (hbij : Function.Bijective (prefixParity A)) (α : Fin (2 ^ (m + 1)) → ℝ) :
    ((paramLinearEquiv A hbij).symm α).2 =
      (1 / 2 ^ (m + 1) : ℝ) • ((evenParams α - oddParams α) ᵥ* rMatrix (m + 1) A) := by
  rw [paramLinearEquiv_symm_snd_eq, Matrix.mulVec_transpose]

/-- Repaired component formula for the $\beta$ block of $\mathcal{L}^{-1}$:
$\beta_i = \sum_j \frac{\alpha_{2j-1} - \alpha_{2j}}{2^{m+1}} r_{j, m+1}^i$
(`parts/Chapter5.tex:861`). -/
theorem paramLinearEquiv_symm_snd_apply {m : ℕ} (A : ControlSeq (m + 1))
    (hbij : Function.Bijective (prefixParity A)) (α : Fin (2 ^ (m + 1)) → ℝ) (i : Fin (2 ^ m)) :
    ((paramLinearEquiv A hbij).symm α).2 i =
      ∑ j : Fin (2 ^ m),
        ((evenParams α j - oddParams α j) / 2 ^ (m + 1)) * rMatrix (m + 1) A j i := by
  rw [paramLinearEquiv_symm_snd_eq]
  simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, transpose_apply, Pi.sub_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Counterexample on $n = 3$ qubits (`m = 2`) with $A = \mathrm{pbtSeq}\, 3$,
$\bar{\alpha} = 0$, and $\beta = (0, 1, 0, 0)$ to `parts/Chapter5.tex:861`: at index $i = 1$
($\beta_1 = 1$), both the unsummed expression $\frac{\alpha_{2i-1} + \alpha_{2i}}{8} r_{j,3}^i$
and the summed `+` expression $\sum_j \frac{\alpha_{2j-1} + \alpha_{2j}}{8} r_{j,3}^i$ equal
$0 \ne \beta_1$. -/
theorem counterexample_printed_inverse_beta_component :
    let A : ControlSeq 3 := pbtSeq 3 (by decide)
    let αBar : Fin (2 ^ 2) → ℝ := 0
    let β : Fin (2 ^ 2) → ℝ := ![0, 1, 0, 0]
    let α : Fin (2 ^ 3) → ℝ := pbtParamLinearEquiv 2 (by decide) (αBar, β)
    β 1 = 1 ∧
      (∀ j : Fin (2 ^ 2),
        ((evenParams α 1 + oddParams α 1) / 8) * rMatrix 3 A j 1 = 0 ∧
          ((evenParams α 1 + oddParams α 1) / 8) * rMatrix 3 A j 1 ≠ β 1) ∧
      (∑ j : Fin (2 ^ 2), ((evenParams α j + oddParams α j) / 8) * rMatrix 3 A j 1) = 0 ∧
      (∑ j : Fin (2 ^ 2), ((evenParams α j + oddParams α j) / 8) * rMatrix 3 A j 1) ≠ β 1 := by
  let A : ControlSeq 3 := pbtSeq 3 (by decide)
  let β : Fin (2 ^ 2) → ℝ := ![0, 1, 0, 0]
  let α : Fin (2 ^ 3) → ℝ := pbtParamLinearEquiv 2 (by decide) (0, β)
  have hβ1 : β 1 = 1 := rfl
  have hsum_zero : ∀ k : Fin (2 ^ 2), evenParams α k + oddParams α k = 0 := fun k ↦ by
    have he : evenParams α k =
        (0 : Fin (2 ^ 2) → ℝ) k + ∑ i : Fin (2 ^ 2), rMatrix 3 A k i * β i :=
      paramLinearEquiv_apply_split_zero A (prefixParity_pbtSeq_bijective 2 (by decide)) 0 β k
    have ho : oddParams α k =
        (0 : Fin (2 ^ 2) → ℝ) k - ∑ i : Fin (2 ^ 2), rMatrix 3 A k i * β i :=
      paramLinearEquiv_apply_split_one A (prefixParity_pbtSeq_bijective 2 (by decide)) 0 β k
    rw [he, ho]; simp
  have hsum_all : (∑ j : Fin (2 ^ 2), ((evenParams α j + oddParams α j) / 8) *
      rMatrix 3 A j 1) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hsum_zero j]; norm_num
  refine ⟨hβ1, fun j ↦ ⟨?_, ?_⟩, hsum_all, ?_⟩
  · change ((evenParams α 1 + oddParams α 1) / 8) * rMatrix 3 A j 1 = 0
    rw [hsum_zero 1]; norm_num
  · change ((evenParams α 1 + oddParams α 1) / 8) * rMatrix 3 A j 1 ≠ β 1
    rw [hsum_zero 1, hβ1]; norm_num
  · change (∑ j : Fin (2 ^ 2), ((evenParams α j + oddParams α j) / 8) * rMatrix 3 A j 1) ≠ β 1
    rw [hsum_all, hβ1]; norm_num

/-- Counterexample on $n = 3$ qubits (`m = 2`) with $A = \mathrm{pbtSeq}\, 3$,
$\bar{\alpha} = 0$, and $\beta = (0, 1, 0, 0)$ to `parts/Chapter5.tex:869`: $r_3 \ne
r_3^{\mathsf{T}}$, and multiplying $\vec{A}_1 - \vec{A}_2$ by un-transposed $r_3$ in column-vector
form (equivalently by $r_3^{\mathsf{T}}$ on the right in row-vector form) does not yield $\beta$. -/
theorem counterexample_printed_inverse_beta_row_mul :
    let A : ControlSeq 3 := pbtSeq 3 (by decide)
    let αBar : Fin (2 ^ 2) → ℝ := 0
    let β : Fin (2 ^ 2) → ℝ := ![0, 1, 0, 0]
    let α : Fin (2 ^ 3) → ℝ := pbtParamLinearEquiv 2 (by decide) (αBar, β)
    rMatrix 3 A ≠ (rMatrix 3 A)ᵀ ∧
      (1 / 8 : ℝ) • (rMatrix 3 A *ᵥ (evenParams α - oddParams α)) ≠ β ∧
      (1 / 8 : ℝ) • ((evenParams α - oddParams α) ᵥ* (rMatrix 3 A)ᵀ) ≠ β := by
  let A : ControlSeq 3 := pbtSeq 3 (by decide)
  let β : Fin (2 ^ 2) → ℝ := ![0, 1, 0, 0]
  let α : Fin (2 ^ 3) → ℝ := pbtParamLinearEquiv 2 (by decide) (0, β)
  have hr3 : rMatrix 3 A =
      Matrix.of ![![1, 1, 1, 1], ![1, -1, -1, 1], ![1, 1, -1, -1], ![1, -1, 1, -1]] :=
    rMatrix_three_pbtSeq
  have hnsym : rMatrix 3 A ≠ (rMatrix 3 A)ᵀ := fun heq ↦ by
    have h12 := congr_fun (congr_fun heq 1) 2
    rw [hr3] at h12; norm_num [Matrix.transpose_apply] at h12
  have hdiff : ∀ k : Fin (2 ^ 2), (evenParams α - oddParams α) k = 2 * rMatrix 3 A k 1 := fun k ↦ by
    have he : evenParams α k =
        (0 : Fin (2 ^ 2) → ℝ) k + ∑ i : Fin (2 ^ 2), rMatrix 3 A k i * β i :=
      paramLinearEquiv_apply_split_zero A (prefixParity_pbtSeq_bijective 2 (by decide)) 0 β k
    have ho : oddParams α k =
        (0 : Fin (2 ^ 2) → ℝ) k - ∑ i : Fin (2 ^ 2), rMatrix 3 A k i * β i :=
      paramLinearEquiv_apply_split_one A (prefixParity_pbtSeq_bijective 2 (by decide)) 0 β k
    have hsum : (∑ i : Fin (2 ^ 2), rMatrix 3 A k i * β i) = rMatrix 3 A k 1 := by
      change (∑ i : Fin 4, rMatrix 3 A k i * β i) = rMatrix 3 A k 1
      rw [Fin.sum_univ_four]; simp [β]
    simp only [Pi.sub_apply, he, ho, Pi.zero_apply, zero_add, zero_sub, hsum]; ring
  have hbad : (1 / 8 : ℝ) • (rMatrix 3 A *ᵥ (evenParams α - oddParams α)) ≠ β := fun heq ↦ by
    have h1 : ((1 / 8 : ℝ) • (rMatrix 3 A *ᵥ (evenParams α - oddParams α))) 1 = β 1 :=
      congr_fun heq 1
    change (1 / 8 : ℝ) * (∑ x : Fin (2 ^ 2), rMatrix 3 A 1 x * (evenParams α - oddParams α) x) =
      β 1 at h1
    simp_rw [hdiff] at h1
    change (1 / 8 : ℝ) * (∑ x : Fin 4, rMatrix 3 A 1 x * (2 * rMatrix 3 A x 1)) = β 1 at h1
    rw [Fin.sum_univ_four, hr3] at h1; norm_num [β] at h1
  refine ⟨hnsym, hbad, ?_⟩
  change (1 / 8 : ℝ) • ((evenParams α - oddParams α) ᵥ* (rMatrix 3 A)ᵀ) ≠ β
  rwa [Matrix.vecMul_transpose]

/-! ### Central recurrent decomposition and full multi-level circuit (`th:reccurent`) -/

/-- Forward recurrent decomposition for the Perfect Binary Tree control sequence `pbtSeq (m + 1)`
(`th:reccurent`, `eq:certralreccurentformula`, `parts/Chapter0.tex:28-42`). -/
theorem diagUnitary_pbtParamLinearEquiv_eq_recurrent {m : ℕ} (hm : 1 ≤ m)
    {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsXMatrix X) (αBar β : Fin (2 ^ m) → ℝ) :
    diagUnitary (m + 1) (pbtParamLinearEquiv m hm (αBar, β)) =
      qubitKronecker (diagUnitary m αBar) 1 *
        uTail (m + 1) X (pbtSeq (m + 1) (by omega)) β :=
  diagUnitary_paramLinearEquiv_eq_recurrent hX (pbtSeq_isEvenControlSeq (m + 1) (by omega))
    (prefixParity_pbtSeq_bijective m hm) αBar β

/-- Recurrent decomposition of any diagonal unitary matrix $D_{m+1}(\alpha) \in
\mathbf{U}(2^{m+1})$ ($m \ge 1$) along `pbtSeq (m + 1)` via $(\bar{\alpha}, \beta) =
\mathcal{L}^{-1}(\alpha)$ (`th:reccurent`, `eq:certralreccurentformula`,
`parts/Chapter0.tex:28-42`). -/
theorem diagUnitary_succ_eq_recurrent_pbt {m : ℕ} (hm : 1 ≤ m)
    {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsXMatrix X) (α : Fin (2 ^ (m + 1)) → ℝ) :
    let p := (pbtParamLinearEquiv m hm).symm α
    diagUnitary (m + 1) α =
      qubitKronecker (diagUnitary m p.1) 1 *
        uTail (m + 1) X (pbtSeq (m + 1) (by omega)) p.2 :=
  diagUnitary_succ_eq_recurrent_of_valid hX (pbtSeq_isEvenControlSeq (m + 1) (by omega))
    (prefixParity_pbtSeq_bijective m hm) α

/-- Expanded factor-by-factor form of `diagUnitary_succ_eq_recurrent_pbt` matching equation
`eq:certralreccurentformula` (`parts/Chapter0.tex:31-32`). -/
theorem diagUnitary_succ_eq_recurrent_pbt_prod {m : ℕ} (hm : 1 ≤ m)
    {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsXMatrix X) (α : Fin (2 ^ (m + 1)) → ℝ) :
    let p := (pbtParamLinearEquiv m hm).symm α
    diagUnitary (m + 1) α =
      qubitKronecker (diagUnitary m p.1) 1 *
        (List.ofFn fun i : Fin (2 ^ m) ↦
          qubitKronecker (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (diagSU2 (p.2 i)) *
            controlMatrix (m + 1) X (pbtSeq (m + 1) (by omega) i)).prod := by
  dsimp only
  rw [diagUnitary_succ_eq_recurrent_pbt hm hX α, uTail_def]
  simp_rw [uTailStep_succ]
  rfl

/-- Arbitrary-$n$ wrapper of `diagUnitary_succ_eq_recurrent_pbt` decomposing $D_n(\alpha)$ for
every $n \ge 2$ (`th:reccurent`, `parts/Chapter0.tex:28-42`). -/
theorem diagUnitary_eq_recurrent_pbt {n : ℕ} (hn : 2 ≤ n)
    {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsXMatrix X) (α : Fin (2 ^ n) → ℝ) :
    let e : Fin (2 ^ n) ≃ Fin (2 ^ ((n - 1) + 1)) :=
      finCongr (congr_arg (2 ^ ·) (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm)
    let p := (pbtParamLinearEquiv (n - 1) (by omega)).symm (α ∘ e.symm)
    diagUnitary n α =
      (qubitKronecker (diagUnitary (n - 1) p.1) 1).submatrix e e *
        uTail n X (pbtSeq n hn) p.2 := by
  rcases n with _ | m
  · omega
  · have hm : 1 ≤ m := by omega
    simpa using diagUnitary_succ_eq_recurrent_pbt hm hX α

/-- Unified Theorem `th:reccurent` equivalence (`parts/Chapter0.tex:28-42`,
`parts/Chapter5.tex:834-879`): for every $m \ge 1$ and every gate $X$ satisfying `IsXMatrix X`,
there exists an $\mathbb{R}$-linear equivalence $\mathcal{L}$ between parameter pairs
$(\bar{\alpha}, \beta)$ and $D_{m+1}$-phases $\alpha$ realizing the forward and inverse recurrent
decompositions. -/
theorem recurrent_decomposition_equiv (m : ℕ) (hm : 1 ≤ m)
    {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsXMatrix X) :
    ∃ L : ((Fin (2 ^ m) → ℝ) × (Fin (2 ^ m) → ℝ)) ≃ₗ[ℝ] (Fin (2 ^ (m + 1)) → ℝ),
      (∀ αBar β, diagUnitary (m + 1) (L (αBar, β)) =
        qubitKronecker (diagUnitary m αBar) 1 *
          uTail (m + 1) X (pbtSeq (m + 1) (by omega)) β) ∧
      (∀ α, diagUnitary (m + 1) α =
        qubitKronecker (diagUnitary m (L.symm α).1) 1 *
          uTail (m + 1) X (pbtSeq (m + 1) (by omega)) (L.symm α).2) :=
  ⟨pbtParamLinearEquiv m hm,
    diagUnitary_pbtParamLinearEquiv_eq_recurrent hm hX,
    diagUnitary_succ_eq_recurrent_pbt hm hX⟩

/-- Single-qubit $\mathbf{U}(1) \cdot \mathbf{SU}(2)$ factorization (`parts/Chapter0.tex:5-6,
56-60`): every $1$-qubit diagonal unitary $D_1(\alpha_0, \alpha_1)$ factors as a global
$\mathbf{U}(1)$ phase $e^{i(\alpha_0 + \alpha_1)/2}$ times $D_1((\alpha_0 - \alpha_1)/2) \in
\mathbf{SU}(2)$. -/
theorem diagUnitary_one_eq_smul_diagSU2 (α : Fin (2 ^ 1) → ℝ) :
    diagUnitary 1 α =
      Complex.exp (Complex.I * (((α 0 + α 1) / 2 : ℝ) : ℂ)) •
        diagSU2 ((α 0 - α 1) / 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagUnitary_apply_self, diagUnitary_apply_ne, Matrix.smul_apply, smul_eq_mul,
      ← Complex.exp_add] <;>
    congr 1 <;> ring

/-- Base-level $n = 1$ recurrent decomposition: every $1$-qubit diagonal unitary $D_1(\alpha)$
factors into $D_0(\bar{\alpha}) \otimes I_2$ and $I_1 \otimes D_1(\gamma_0)$ via
`halfSumDiffEquiv 0`, using zero $L(k)$ gates (`parts/Chapter0.tex:5-6, 56-60`). -/
theorem diagUnitary_one_eq_recurrent (α : Fin (2 ^ 1) → ℝ) :
    let p := (halfSumDiffEquiv 0).symm α
    diagUnitary 1 α =
      qubitKronecker (diagUnitary 0 p.1) 1 *
        qubitKronecker (1 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ) (diagSU2 (p.2 0)) := by
  intro p
  have hp : halfSumDiffEquiv 0 (p.1, p.2) = α := (halfSumDiffEquiv 0).apply_symm_apply α
  rw [← blockDiagSU2_zero_eq_qubitKronecker p.2, qubitKronecker_diagUnitary_mul_blockDiagSU2, hp]

/-- Complete multi-level recursive circuit decomposing an $n$-qubit diagonal unitary operator
down to $D_0$ ($\mathbf{U}(1)$ global phase), $D_1$ ($\mathbf{SU}(2)$ single-qubit rotations), and
two-qubit controlled-$X$ gates $L(k)$ along `pbtSeq` (`parts/Chapter0.tex:5, 31`). -/
noncomputable def recurrentFullCircuit :
    (n : ℕ) → Matrix (Fin 2) (Fin 2) ℂ → (Fin (2 ^ n) → ℝ) →
      Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | 0, _, α => diagUnitary 0 α
  | 1, X, α =>
    let p := (halfSumDiffEquiv 0).symm α
    qubitKronecker (recurrentFullCircuit 0 X p.1) 1 *
      qubitKronecker (1 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ) (diagSU2 (p.2 0))
  | d + 2, X, α =>
    let p := (pbtParamLinearEquiv (d + 1) (Nat.succ_le_succ (Nat.zero_le d))).symm α
    qubitKronecker (recurrentFullCircuit (d + 1) X p.1) 1 *
      uTail (d + 2) X (pbtSeq (d + 2) (by omega)) p.2

@[simp]
theorem recurrentFullCircuit_zero (X : Matrix (Fin 2) (Fin 2) ℂ) (α : Fin (2 ^ 0) → ℝ) :
    recurrentFullCircuit 0 X α = diagUnitary 0 α := by
  rfl

/-- Full multi-level recurrent decomposition theorem: for every gate $X$ satisfying `IsXMatrix X`
and every $n \in \mathbb{N}$, `recurrentFullCircuit n X α` reconstructs $D_n(\alpha)$ exactly
(`th:reccurent`, `parts/Chapter0.tex:5, 28-42`). -/
theorem diagUnitary_eq_recurrentFullCircuit {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsXMatrix X) :
    ∀ (n : ℕ) (α : Fin (2 ^ n) → ℝ), diagUnitary n α = recurrentFullCircuit n X α
  | 0, α => rfl
  | 1, α => diagUnitary_one_eq_recurrent α
  | d + 2, α => by
    let hm : 1 ≤ d + 1 := Nat.succ_le_succ (Nat.zero_le d)
    let p := (pbtParamLinearEquiv (d + 1) hm).symm α
    calc
      diagUnitary (d + 2) α
          = qubitKronecker (diagUnitary (d + 1) p.1) 1 *
              uTail (d + 2) X (pbtSeq (d + 2) (by omega)) p.2 :=
            diagUnitary_succ_eq_recurrent_pbt hm hX α
      _ = qubitKronecker (recurrentFullCircuit (d + 1) X p.1) 1 *
            uTail (d + 2) X (pbtSeq (d + 2) (by omega)) p.2 := by
            rw [diagUnitary_eq_recurrentFullCircuit hX (d + 1) p.1]
      _ = recurrentFullCircuit (d + 2) X α := rfl

/-- Ordered list of elementary $n$-qubit unitary matrices ($\mathbf{U}(1)$ global phase,
single-qubit $\mathbf{SU}(2)$ rotations, and lifted $L(k)$ controlled-$X$ gates) multiplying to
`recurrentFullCircuit n X α`. -/
noncomputable def recurrentGateFactors :
    (n : ℕ) → Matrix (Fin 2) (Fin 2) ℂ → (Fin (2 ^ n) → ℝ) →
      List (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
  | 0, _, α => [diagUnitary 0 α]
  | 1, X, α =>
    let p := (halfSumDiffEquiv 0).symm α
    (recurrentGateFactors 0 X p.1).map (fun M ↦ qubitKronecker M 1) ++
      [qubitKronecker (1 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ) (diagSU2 (p.2 0))]
  | d + 2, X, α =>
    let p := (pbtParamLinearEquiv (d + 1) (Nat.succ_le_succ (Nat.zero_le d))).symm α
    (recurrentGateFactors (d + 1) X p.1).map (fun M ↦ qubitKronecker M 1) ++
      (List.finRange (2 ^ (d + 1))).flatMap fun i ↦
        [qubitKronecker (1 : Matrix (Fin (2 ^ (d + 1))) (Fin (2 ^ (d + 1))) ℂ) (diagSU2 (p.2 i)),
         controlMatrix (d + 2) X (pbtSeq (d + 2) (by omega) i)]

private theorem qubitKronecker_list_prod_one {m : ℕ}
    (L : List (Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)) :
    qubitKronecker L.prod (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (L.map fun M ↦ qubitKronecker M 1).prod := by
  induction L with
  | nil => simp
  | cons M Ms ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih, qubitKronecker_mul, mul_one]

private theorem flatMap_tail_factors_prod {m : ℕ} (X : Matrix (Fin 2) (Fin 2) ℂ)
    (A : ControlSeq (m + 1)) (β : Fin (2 ^ m) → ℝ) :
    ((List.finRange (2 ^ m)).flatMap fun i ↦
      [qubitKronecker (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (diagSU2 (β i)),
       controlMatrix (m + 1) X (A i)]).prod = uTail (m + 1) X A β := by
  have hAux : ∀ L : List (Fin (2 ^ m)),
      (L.flatMap fun i ↦
        [qubitKronecker (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (diagSU2 (β i)),
         controlMatrix (m + 1) X (A i)]).prod =
        (L.map fun i ↦ uTailStep (m + 1) X (A i) (β i)).prod := fun L ↦ by
    induction L with
    | nil => rfl
    | cons i is ih =>
      rw [List.flatMap_cons, List.prod_append, ih]
      simp
  rw [hAux, uTail_def, List.ofFn_eq_map]; rfl

/-- The ordered product of `recurrentGateFactors n X α` equals `recurrentFullCircuit n X α`. -/
theorem recurrentGateFactors_prod (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ (n : ℕ) (α : Fin (2 ^ n) → ℝ),
      (recurrentGateFactors n X α).prod = recurrentFullCircuit n X α
  | 0, α => by simp [recurrentGateFactors]
  | 1, α => by simp [recurrentGateFactors, recurrentFullCircuit]
  | d + 2, α => by
    dsimp only [recurrentGateFactors, recurrentFullCircuit]
    let p := (pbtParamLinearEquiv (d + 1) (Nat.succ_le_succ (Nat.zero_le d))).symm α
    rw [List.prod_append, ← qubitKronecker_list_prod_one,
      recurrentGateFactors_prod X (d + 1) p.1, flatMap_tail_factors_prod]

/-- For every gate $X$ satisfying `IsXMatrix X`, $D_n(\alpha)$ equals the product of the
elementary unitary gate factors in `recurrentGateFactors n X α`. -/
theorem diagUnitary_eq_prod_recurrentGateFactors {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsXMatrix X)
    (n : ℕ) (α : Fin (2 ^ n) → ℝ) :
    diagUnitary n α = (recurrentGateFactors n X α).prod := by
  rw [recurrentGateFactors_prod, ← diagUnitary_eq_recurrentFullCircuit hX]

/-- Every matrix factor in `recurrentGateFactors n X α` lies in $\mathbf{U}(2^n)$ whenever
`IsXMatrix X` holds (`parts/Chapter0.tex:5`). -/
theorem recurrentGateFactors_mem_unitaryGroup {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsXMatrix X) :
    ∀ (n : ℕ) (α : Fin (2 ^ n) → ℝ) {G : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ},
      G ∈ recurrentGateFactors n X α → G ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ
  | 0, α, _, hG => by
    simp only [recurrentGateFactors, List.mem_singleton] at hG
    rw [hG]
    exact diagUnitary_mem_unitaryGroup 0 α
  | 1, α, _, hG => by
    simp only [recurrentGateFactors, List.mem_append, List.mem_map, List.mem_singleton] at hG
    rcases hG with ⟨_, rfl, rfl⟩ | rfl
    · exact qubitKronecker_mem_unitaryGroup
        (diagUnitary_mem_unitaryGroup 0 _) (OneMemClass.one_mem _)
    · exact qubitKronecker_mem_unitaryGroup (OneMemClass.one_mem _)
        (diagSU2_mem_unitaryGroup _)
  | d + 2, α, _, hG => by
    simp only [recurrentGateFactors, List.mem_append, List.mem_map, List.mem_flatMap,
      List.mem_finRange, true_and] at hG
    rcases hG with ⟨M, hM, rfl⟩ | ⟨i, hpair⟩
    · exact qubitKronecker_mem_unitaryGroup
        (recurrentGateFactors_mem_unitaryGroup hX (d + 1) _ hM) (OneMemClass.one_mem _)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
      rcases hpair with rfl | rfl
      · exact qubitKronecker_mem_unitaryGroup (OneMemClass.one_mem _)
          (diagSU2_mem_unitaryGroup _)
      · exact controlMatrix_mem_unitaryGroup (d + 2) hX _

private theorem isDiag_qubitKronecker_one_iff {m : ℕ}
    (M : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    (qubitKronecker M (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsDiag ↔ M.IsDiag := by
  constructor
  · intro h j₁ j₂ hj
    have hne : qubitSplitEquiv m (j₁, 0) ≠ qubitSplitEquiv m (j₂, 0) :=
      fun heq ↦ hj (Prod.mk.inj ((qubitSplitEquiv m).injective heq)).1
    simpa using h hne
  · intro h p q hpq
    obtain ⟨⟨j₁, b₁⟩, rfl⟩ := (qubitSplitEquiv m).surjective p
    obtain ⟨⟨j₂, b₂⟩, rfl⟩ := (qubitSplitEquiv m).surjective q
    rw [qubitKronecker_apply_split]
    by_cases hj : j₁ = j₂
    · subst hj
      have hb : b₁ ≠ b₂ := fun hb ↦ hpq (congr_arg (qubitSplitEquiv m) (Prod.ext rfl hb))
      simp [Matrix.one_apply_ne hb]
    · simp [h hj]

private theorem isDiag_one_qubitKronecker_diagSU2 (m : ℕ) (φ : ℝ) :
    (qubitKronecker (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (diagSU2 φ)).IsDiag := by
  intro p q hpq
  obtain ⟨⟨j₁, b₁⟩, rfl⟩ := (qubitSplitEquiv m).surjective p
  obtain ⟨⟨j₂, b₂⟩, rfl⟩ := (qubitSplitEquiv m).surjective q
  rw [qubitKronecker_apply_split]
  by_cases hj : j₁ = j₂
  · subst hj
    have hb : b₁ ≠ b₂ := fun hb ↦ hpq (congr_arg (qubitSplitEquiv m) (Prod.ext rfl hb))
    simp [diagSU2_isDiag φ hb]
  · simp [Matrix.one_apply_ne hj]

private theorem not_isDiag_controlMatrix_succ {m : ℕ} {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : IsXMatrix X) (k : Fin m) :
    ¬ (controlMatrix (m + 1) X k).IsDiag := by
  intro hdiag
  let ρ : Fin m → Fin 2 := fun _ ↦ 1
  have hpq : qubitSplitEquiv m (bitsEquiv m ρ, 0) ≠ qubitSplitEquiv m (bitsEquiv m ρ, 1) :=
    fun heq ↦ absurd (Prod.mk.inj ((qubitSplitEquiv m).injective heq)).2 (by decide)
  have hentry : controlMatrix (m + 1) X k
      (qubitSplitEquiv m (bitsEquiv m ρ, 0)) (qubitSplitEquiv m (bitsEquiv m ρ, 1)) = 0 :=
    hdiag hpq
  rw [controlMatrix_succ_apply_split] at hentry
  simp only [↓reduceIte, one_mul, ρ, Fin.val_one, pow_one] at hentry
  exact (isXMatrix_entries hX).2.2.2.1 hentry

/-- Number of non-diagonal matrix factors in a list of $n$-qubit operators, counting the
two-qubit controlled-$X$ gates $L(k)$ in `recurrentGateFactors`. -/
noncomputable def nonDiagGateCount {n : ℕ}
    (L : List (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) : ℕ := by
  classical
  exact L.countP (fun G ↦ ¬ G.IsDiag)

private theorem nonDiagGateCount_append {n : ℕ}
    (L₁ L₂ : List (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) :
    nonDiagGateCount (L₁ ++ L₂) = nonDiagGateCount L₁ + nonDiagGateCount L₂ := by
  classical
  simp [nonDiagGateCount, List.countP_append]

private theorem nonDiagGateCount_map_lift {m : ℕ}
    (L : List (Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)) :
    nonDiagGateCount (L.map fun M ↦ qubitKronecker M 1) = nonDiagGateCount L := by
  classical
  simp only [nonDiagGateCount, List.countP_map]
  refine List.countP_congr fun M _ ↦ ?_
  simp [isDiag_qubitKronecker_one_iff]

private theorem nonDiagGateCount_singleton_of_isDiag {n : ℕ}
    {G : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (h : G.IsDiag) :
    nonDiagGateCount [G] = 0 := by
  classical
  simp [nonDiagGateCount, h]

private theorem nonDiagGateCount_singleton_of_not_isDiag {n : ℕ}
    {G : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (h : ¬ G.IsDiag) :
    nonDiagGateCount [G] = 1 := by
  classical
  simp [nonDiagGateCount, h]

private theorem nonDiagGateCount_flatMap_tail {m : ℕ} {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : IsXMatrix X) (A : ControlSeq (m + 1)) (β : Fin (2 ^ m) → ℝ) :
    nonDiagGateCount ((List.finRange (2 ^ m)).flatMap fun i ↦
      [qubitKronecker (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (diagSU2 (β i)),
       controlMatrix (m + 1) X (A i)]) = 2 ^ m := by
  have hAux : ∀ L : List (Fin (2 ^ m)),
      nonDiagGateCount (L.flatMap fun i ↦
        [qubitKronecker (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (diagSU2 (β i)),
         controlMatrix (m + 1) X (A i)]) = L.length := fun L ↦ by
    induction L with
    | nil => simp [nonDiagGateCount]
    | cons i is ih =>
      have hpair :
          [qubitKronecker (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (diagSU2 (β i)),
           controlMatrix (m + 1) X (A i)] =
            [qubitKronecker (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (diagSU2 (β i))] ++
              [controlMatrix (m + 1) X (A i)] := rfl
      rw [List.flatMap_cons, nonDiagGateCount_append, hpair, nonDiagGateCount_append,
        nonDiagGateCount_singleton_of_isDiag (isDiag_one_qubitKronecker_diagSU2 m (β i)),
        nonDiagGateCount_singleton_of_not_isDiag (not_isDiag_controlMatrix_succ (m := m) hX (A i)),
        ih, List.length_cons]
      omega
  rw [hAux, List.length_finRange]

/-- Across all recursion levels, `recurrentGateFactors n X α` contains $2^n - 2$ non-diagonal
two-qubit controlled-$X$ gates $L(k)$ for every `IsXMatrix X` and $n \ge 1$
(`parts/Chapter0.tex:6, 45`). -/
theorem nonDiagGateCount_recurrentGateFactors {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsXMatrix X) :
    ∀ {n : ℕ}, 1 ≤ n → ∀ α : Fin (2 ^ n) → ℝ,
      nonDiagGateCount (recurrentGateFactors n X α) = 2 ^ n - 2
  | 0, hn, _ => by omega
  | 1, _, α => by
    dsimp only [recurrentGateFactors]
    rw [nonDiagGateCount_append, nonDiagGateCount_map_lift,
      nonDiagGateCount_singleton_of_isDiag (diagUnitary_isDiag _ _),
      nonDiagGateCount_singleton_of_isDiag (isDiag_one_qubitKronecker_diagSU2 _ _)]
    rfl
  | d + 2, _, α => by
    dsimp only [recurrentGateFactors]
    let p := (pbtParamLinearEquiv (d + 1) (Nat.succ_le_succ (Nat.zero_le d))).symm α
    rw [nonDiagGateCount_append, nonDiagGateCount_map_lift,
      nonDiagGateCount_recurrentGateFactors hX (Nat.succ_le_succ (Nat.zero_le d)) p.1,
      nonDiagGateCount_flatMap_tail hX]
    have hge : 2 ≤ 2 ^ (d + 1) := by
      have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      rw [pow_succ]; omega
    have hpow : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by ring
    omega

/-- Subtraction-free form of `nonDiagGateCount_recurrentGateFactors`: for every `IsXMatrix X` and
$n \ge 1$, `nonDiagGateCount (recurrentGateFactors n X α) + 2 = 2 ^ n`. -/
theorem nonDiagGateCount_recurrentGateFactors_add_two {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : IsXMatrix X) {n : ℕ} (hn : 1 ≤ n) (α : Fin (2 ^ n) → ℝ) :
    nonDiagGateCount (recurrentGateFactors n X α) + 2 = 2 ^ n := by
  rw [nonDiagGateCount_recurrentGateFactors hX hn α]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [pow_succ]
  omega

/-- Unconditional non-vacuity witness for two-qubit recurrent decomposition (`n = 2`, `m = 1`):
with `X = pauliX` and $\alpha = (0, \pi / 2, \pi, 3\pi / 2)$, the recurrent product reconstructs
$D_2(\alpha) \ne I_4$ with $2^2 - 2 = 2$ non-diagonal $L(k)$ gates. -/
theorem witness_recurrent_decomposition_two_qubit :
    let α : Fin (2 ^ 2) → ℝ := ![0, Real.pi / 2, Real.pi, 3 * Real.pi / 2]
    let p := (pbtParamLinearEquiv 1 (by decide)).symm α
    IsXMatrix pauliX ∧
      diagUnitary 2 α =
        qubitKronecker (diagUnitary 1 p.1) 1 *
          uTail 2 pauliX (pbtSeq 2 (by decide)) p.2 ∧
      nonDiagGateCount (recurrentGateFactors 2 pauliX α) = 2 ∧
      diagUnitary 2 α ≠ 1 := by
  intro α p
  refine ⟨pauliX_isXMatrix, diagUnitary_succ_eq_recurrent_pbt (m :=
    1) (by decide) pauliX_isXMatrix α,
    nonDiagGateCount_recurrentGateFactors pauliX_isXMatrix (by decide) α, ?_⟩
  intro h1
  have h22 := congr_fun (congr_fun h1 2) 2
  have hpi : diagUnitary 2 α 2 2 = -1 := by
    rw [diagUnitary_apply_self]
    have hα2 : α 2 = Real.pi := rfl
    rw [hα2, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
  rw [hpi, Matrix.one_apply_eq] at h22
  norm_num at h22

/-! ### $\mathbf{U}(N)$ diagonal operator decomposition (`sec:suNtosu2n`) -/

/-- Zero-padded $n$-qubit phase vector extending $\theta : \mathrm{Fin}\, N \to \mathbb{R}$ by $0$
on basis indices $\ge N$ (`parts/Appendix.tex:16-21`). -/
def padPhases (n N : ℕ) (θ : Fin N → ℝ) (p : Fin (2 ^ n)) : ℝ :=
  if hp : p.1 < N then θ ⟨p.1, hp⟩ else 0

theorem padPhases_def (n N : ℕ) (θ : Fin N → ℝ) :
    padPhases n N θ = fun p ↦ if hp : p.1 < N then θ ⟨p.1, hp⟩ else 0 := by
  rfl

@[simp]
theorem padPhases_apply (n N : ℕ) (θ : Fin N → ℝ) (p : Fin (2 ^ n)) :
    padPhases n N θ p = if hp : p.1 < N then θ ⟨p.1, hp⟩ else 0 := by
  rfl

/-- Every recurrent product $(D_m(\bar{\alpha}) \otimes I_2) \cdot
U_{\mathrm{tail}}(\mathrm{pbtSeq}(m+1), \beta)$ is unitary when `IsXMatrix X` holds. -/
theorem recurrent_pbt_mem_unitaryGroup {m : ℕ} (hm : 1 ≤ m)
    {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsXMatrix X) (αBar β : Fin (2 ^ m) → ℝ) :
    qubitKronecker (diagUnitary m αBar) 1 *
      uTail (m + 1) X (pbtSeq (m + 1) (by omega)) β ∈
      Matrix.unitaryGroup (Fin (2 ^ (m + 1))) ℂ := by
  rw [← diagUnitary_pbtParamLinearEquiv_eq_recurrent hm hX αBar β]
  exact diagUnitary_mem_unitaryGroup (m + 1) _

/-- Explicit $\mathbf{U}(N)$ diagonal reduction (`parts/Chapter0.tex:21-22`,
`parts/Appendix.tex:8-72`): evaluating the recurrent circuit at
$p = \mathcal{L}^{-1}(\mathrm{padPhases}\,(m+1)\,N\,\theta)$ produces a unitary operator in
`unitarySubgroup (m + 1) N hN` whose upper-left $N \times N$ submatrix equals
$\mathrm{diag}(e^{i\theta_1}, \dots, e^{i\theta_N})$. -/
theorem diag_unitaryN_recurrent_submatrix {m N : ℕ} (hm : 1 ≤ m) (hN : N < 2 ^ (m + 1))
    {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsXMatrix X) (θ : Fin N → ℝ) :
    let p := (pbtParamLinearEquiv m hm).symm (padPhases (m + 1) N θ)
    let M := qubitKronecker (diagUnitary m p.1) 1 *
      uTail (m + 1) X (pbtSeq (m + 1) (by omega)) p.2
    (⟨M, recurrent_pbt_mem_unitaryGroup hm hX p.1 p.2⟩ :
        Matrix.unitaryGroup (Fin (2 ^ (m + 1))) ℂ) ∈ unitarySubgroup (m + 1) N hN ∧
      M.submatrix (Fin.castLE hN.le) (Fin.castLE hN.le) =
        Matrix.diagonal (fun j : Fin N ↦ Complex.exp (Complex.I * (θ j : ℂ))) := by
  intro p M
  have hM_diag : M = diagUnitary (m + 1) (padPhases (m + 1) N θ) :=
    (diagUnitary_succ_eq_recurrent_pbt hm hX (padPhases (m + 1) N θ)).symm
  have hM_embed :
      M = embedBlockMatrix (m + 1) N hN.le
        (Matrix.diagonal (fun j : Fin N ↦ Complex.exp (Complex.I * (θ j : ℂ)))) :=
    hM_diag.trans (embedBlockMatrix_diagonal_exp (m + 1) N hN.le θ).symm
  refine ⟨?_, ?_⟩
  · have hsub :
        (⟨M, recurrent_pbt_mem_unitaryGroup hm hX p.1 p.2⟩ :
            Matrix.unitaryGroup (Fin (2 ^ (m + 1))) ℂ) =
          ⟨diagUnitary (m + 1) (fun q ↦ if hq : q.1 < N then θ ⟨q.1, hq⟩ else 0),
            diagUnitary_mem_unitaryGroup (m + 1) _⟩ :=
      Subtype.ext hM_diag
    rw [hsub]
    exact diagUnitary_pad_mem_unitarySubgroup (m + 1) N hN θ
  · rw [hM_embed, embedBlockMatrix_submatrix_castLE]

/-- Existence and parameter uniqueness for the $\mathbf{U}(N)$ diagonal operator decomposition
(`parts/Chapter0.tex:21-22`, `parts/Appendix.tex:8-72`): for $m \ge 1$ and $N < 2^{m+1}$, there
exists a unique parameter pair $(\bar{\alpha}, \beta)$ realizing the zero-padded phase vector
`padPhases (m + 1) N θ` under `pbtParamLinearEquiv m hm`, and its recurrent circuit belongs to
`unitarySubgroup (m + 1) N hN` with upper-left $N \times N$ submatrix
$\mathrm{diag}(e^{i\theta_1}, \dots, e^{i\theta_N})$. -/
theorem exists_diag_unitaryN_recurrent_submatrix {m N : ℕ} (hm : 1 ≤ m) (hN : N < 2 ^ (m + 1))
    {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsXMatrix X) (θ : Fin N → ℝ) :
    ∃! p : (Fin (2 ^ m) → ℝ) × (Fin (2 ^ m) → ℝ),
      pbtParamLinearEquiv m hm p = padPhases (m + 1) N θ ∧
        (⟨qubitKronecker (diagUnitary m p.1) 1 *
            uTail (m + 1) X (pbtSeq (m + 1) (by omega)) p.2,
          recurrent_pbt_mem_unitaryGroup hm hX p.1 p.2⟩ :
          Matrix.unitaryGroup (Fin (2 ^ (m + 1))) ℂ) ∈ unitarySubgroup (m + 1) N hN ∧
        (qubitKronecker (diagUnitary m p.1) 1 *
          uTail (m + 1) X (pbtSeq (m + 1) (by omega)) p.2).submatrix
            (Fin.castLE hN.le) (Fin.castLE hN.le) =
          Matrix.diagonal (fun j : Fin N ↦ Complex.exp (Complex.I * (θ j : ℂ))) := by
  let p₀ := (pbtParamLinearEquiv m hm).symm (padPhases (m + 1) N θ)
  refine ⟨p₀, ⟨(pbtParamLinearEquiv m hm).apply_symm_apply _,
    diag_unitaryN_recurrent_submatrix hm hN hX θ⟩, ?_⟩
  rintro p ⟨hp, _, _⟩
  exact (pbtParamLinearEquiv m hm).injective
    (hp.trans ((pbtParamLinearEquiv m hm).apply_symm_apply _).symm)

/-- General diagonal unitary group submatrix decomposition (`parts/Chapter0.tex:21-22`,
`parts/Appendix.tex:8-72`): for $m \ge 1$, $N < 2^{m+1}$, any gate $X$ satisfying `IsXMatrix X`,
and any diagonal unitary matrix $U \in \mathbf{U}(N)$ (`hU : U.1.IsDiag`), there exists a
parameter pair $p = (\bar{\alpha}, \beta)$ whose recurrent circuit equals
`unitaryEmbedHom (m + 1) N hN U` in $\mathbf{U}(2^{m+1})$ and has leading $N \times N$ principal
submatrix equal to `U.1`. -/
theorem exists_diag_unitaryGroup_recurrent_submatrix {m N : ℕ} (hm : 1 ≤ m) (hN : N < 2 ^ (m + 1))
    {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsXMatrix X) (U : Matrix.unitaryGroup (Fin N) ℂ)
    (hU : U.1.IsDiag) :
    ∃ p : (Fin (2 ^ m) → ℝ) × (Fin (2 ^ m) → ℝ),
      (⟨qubitKronecker (diagUnitary m p.1) 1 * uTail (m + 1) X (pbtSeq (m + 1) (by omega)) p.2,
        recurrent_pbt_mem_unitaryGroup hm hX p.1 p.2⟩ :
        Matrix.unitaryGroup (Fin (2 ^ (m + 1))) ℂ) = unitaryEmbedHom (m + 1) N hN U ∧
      (qubitKronecker (diagUnitary m p.1) 1 *
        uTail (m + 1) X (pbtSeq (m + 1) (by omega)) p.2).submatrix
          (Fin.castLE hN.le) (Fin.castLE hN.le) = U.1 := by
  have hunit : ∀ j : Fin N, U.1 j j ∈ Submonoid.unitSphere ℂ := fun j ↦ by
    refine mem_sphere_zero_iff_norm.mpr ?_
    have hUU := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff.mp U.2) j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single j] at hUU
    · simp only [Matrix.star_apply, star_def] at hUU
      have hn2 : ‖U.1 j j‖ * ‖U.1 j j‖ = 1 := by
        simpa [norm_mul, norm_star] using congr_arg norm hUU
      nlinarith [norm_nonneg (U.1 j j)]
    · intro k _ hjk
      simp only [Matrix.star_apply]
      rw [hU (Ne.symm hjk), zero_mul]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  choose θ hθ using fun j ↦ Circle.exp_surjective ⟨U.1 j j, hunit j⟩
  have hU_diag : U.1 = Matrix.diagonal (fun j : Fin N ↦ Complex.exp (Complex.I * (θ j : ℂ))) := by
    ext i j; by_cases hij : i = j
    · subst hij; rw [Matrix.diagonal_apply_eq]
      simpa [Circle.coe_exp, mul_comm] using (congr_arg Subtype.val (hθ i)).symm
    · rw [hU hij, Matrix.diagonal_apply_ne _ hij]
  let p₀ := (pbtParamLinearEquiv m hm).symm (padPhases (m + 1) N θ)
  have hp₀_circ :
      qubitKronecker (diagUnitary m p₀.1) 1 * uTail (m + 1) X (pbtSeq (m + 1) (by omega)) p₀.2 =
        diagUnitary (m + 1) (padPhases (m + 1) N θ) :=
    (diagUnitary_succ_eq_recurrent_pbt hm hX (padPhases (m + 1) N θ)).symm
  have hp₀_embed :
      (⟨qubitKronecker (diagUnitary m p₀.1) 1 *
          uTail (m + 1) X (pbtSeq (m + 1) (by omega)) p₀.2,
        recurrent_pbt_mem_unitaryGroup hm hX p₀.1 p₀.2⟩ :
        Matrix.unitaryGroup (Fin (2 ^ (m + 1))) ℂ) = unitaryEmbedHom (m + 1) N hN U := by
    apply Subtype.ext
    change qubitKronecker (diagUnitary m p₀.1) 1 *
      uTail (m + 1) X (pbtSeq (m + 1) (by omega)) p₀.2 = (unitaryEmbedHom (m + 1) N hN U).1
    rw [hp₀_circ, unitaryEmbedHom_val, hU_diag]
    exact (embedBlockMatrix_diagonal_exp (m + 1) N hN.le θ).symm
  refine ⟨p₀, hp₀_embed, ?_⟩
  have hsub := congrArg (fun M : Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) ℂ ↦
    M.submatrix (Fin.castLE hN.le) (Fin.castLE hN.le)) (congrArg Subtype.val hp₀_embed)
  simpa [unitaryEmbedHom_val] using hsub

/-- Unconditional non-vacuity witness for $\mathbf{U}(3) \hookrightarrow \mathbf{U}(4)$ diagonal
recurrent decomposition (`N = 3 < 4`, `m = 1`): with `X = pauliX` and phases
$\theta = (0, \pi / 3, \pi / 2)$, the recurrent circuit lies in `unitarySubgroup 2 3`, recovers
$\mathrm{diag}(1, e^{i\pi/3}, e^{i\pi/2})$ as its $3 \times 3$ leading submatrix, and equals `1`
on the padding entry `(3, 3)`. -/
theorem witness_unitary3_recurrent_submatrix :
    let θ : Fin 3 → ℝ := ![0, Real.pi / 3, Real.pi / 2]
    let p := (pbtParamLinearEquiv 1 (by decide)).symm (padPhases 2 3 θ)
    let M := qubitKronecker (diagUnitary 1 p.1) 1 *
      uTail 2 pauliX (pbtSeq 2 (by decide)) p.2
    (⟨M, recurrent_pbt_mem_unitaryGroup (m := 1) (by decide) pauliX_isXMatrix p.1 p.2⟩ :
        Matrix.unitaryGroup (Fin (2 ^ 2)) ℂ) ∈ unitarySubgroup 2 3 (by decide) ∧
      M.submatrix (Fin.castLE (by decide : 3 ≤ 2 ^ 2))
        (Fin.castLE (by decide : 3 ≤ 2 ^ 2)) =
        Matrix.diagonal (fun j : Fin 3 ↦ Complex.exp (Complex.I * (θ j : ℂ))) ∧
      M 3 3 = 1 := by
  intro θ p M
  obtain ⟨hmem, hsub⟩ :=
    diag_unitaryN_recurrent_submatrix (m := 1) (N := 3) (by decide) (by decide) pauliX_isXMatrix θ
  refine ⟨hmem, hsub, ?_⟩
  have hM : M = diagUnitary 2 (padPhases 2 3 θ) :=
    (diagUnitary_succ_eq_recurrent_pbt (m := 1) (by decide) pauliX_isXMatrix
      (padPhases 2 3 θ)).symm
  rw [hM, diagUnitary_apply_self]
  simp [padPhases]

end Papers.arxiv_2510_11735
