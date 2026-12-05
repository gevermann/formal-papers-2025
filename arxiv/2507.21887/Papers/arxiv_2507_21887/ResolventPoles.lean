module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konrad Kolesko, Matthias Meiners, Ivana
   Tomic, "Convergence of complex martingales in supercritical multi-type general branching
   processes in $L^q$ for $1 < q \leq 2$", arXiv:2507.21887, https://arxiv.org/abs/2507.21887.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronPrimitive
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Kronecker Block Operators, Resolvent Pole Fixed Points, and Remark 2.2 Perron Projection

This module formalizes the Kronecker product block operators, Laurent–Taylor resolvent pole
identities, and Remark 2.2 primitive Perron–Frobenius simple-pole projection of Kolesko, Meiners,
and Tomic (`arXiv:2507.21887v1`, Subsection 2.3, Remark 2.2, and Appendix A):

1. **Canonical basis vectors, Kronecker block operators, and Laurent–Taylor pole fixed points
   (Subsection 2.3 & Appendix A)**:
   - Canonical row basis vectors $\mathsf{e}_i$ (`rowBasis`) and $\mathsf{f}_l$ (`poleBasis`),
     stacked pole-coefficient matrix $\vec{\mathbf{A}}_\lambda = \sum_{l=1}^{\mathtt{k}_\lambda}
     \mathsf{f}_l^\mathsf{T} \otimes A_{\lambda, l}$ (`stackPoleMatrices`), selection-Kronecker
     operator $E \otimes \mathsf{e}_i$ (`kroneckerRow`), and block-Toeplitz Laplace derivative
     matrix $\int \exp(\lambda, -s) \otimes \boldsymbol{\mu}(\mathrm{d}s)$ (`blockLaplaceMatrix`).
   - Resolvent adjugate formula (2.1) (`inv_one_sub_eq_det_inv_smul_adjugate`), Laurent–Taylor
     coefficient identity (2.5) $\implies$ (2.6) (`laurent_taylor_coeff_eq_zero`), equivalence
     (2.6) $\iff$ (2.7) (`pole_coeff_fixed_point_iff`), and block-Kronecker fixed-point equivalence
     (2.7) $\iff$ (2.8)/(2.12) (`stackPoleMatrices_fixed_point_iff`).
2. **Remark 2.2 Perron–Frobenius simple-pole projection**:
   - In the primitive case at $\lambda = \alpha$ with
     $\rho(\mathcal{L}\boldsymbol{\mu}(\alpha)) = 1$, any $A_{\alpha, 1}$ satisfying
     $A_{\alpha, 1} = \mathcal{L}\boldsymbol{\mu}(\alpha) A_{\alpha, 1}
     = A_{\alpha, 1} \mathcal{L}\boldsymbol{\mu}(\alpha)$ is a scalar multiple
     $a\,\pi_{\mathbf{v}} = a\,\mathbf{v}\mathbf{w}$ of the rank-one Perron projection
     (`perron_pole_eq_smul_vecMulVec`, `perron_pole_eq_smul_vecMulVec_complex`).

## Main declarations

* `Papers.«arxiv-2507.21887».rowBasis`, `Papers.«arxiv-2507.21887».poleBasis`,
  `Papers.«arxiv-2507.21887».stackPoleMatrices`, `Papers.«arxiv-2507.21887».kroneckerRow`,
  `Papers.«arxiv-2507.21887».blockLaplaceMatrix`.
* `Papers.«arxiv-2507.21887».inv_one_sub_eq_det_inv_smul_adjugate`,
  `Papers.«arxiv-2507.21887».laurent_taylor_coeff_eq_zero`,
  `Papers.«arxiv-2507.21887».pole_coeff_fixed_point_iff`,
  `Papers.«arxiv-2507.21887».stackPoleMatrices_fixed_point_iff`.
* `Papers.«arxiv-2507.21887».eq_smul_vecMulVec_of_eq_mul_of_eq_mul`,
  `Papers.«arxiv-2507.21887».perron_pole_eq_smul_vecMulVec`,
  `Papers.«arxiv-2507.21887».perron_pole_eq_smul_vecMulVec_complex`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2507_21887

open Complex Filter Finset Matrix
open scoped BigOperators Kronecker Matrix Real Topology

/-! ### 1. Canonical basis vectors, Kronecker block operators, and pole fixed-point identities -/

/-- Canonical row basis vector $\mathsf{e}_i \in \mathbb{C}^{1 \times p}$ (Subsection 2.1). -/
def rowBasis (p : ℕ) (i : Fin p) : Matrix (Fin 1) (Fin p) ℂ :=
  Matrix.of fun _ j ↦ if j = i then 1 else 0

theorem rowBasis_def (p : ℕ) (i : Fin p) :
    rowBasis p i = Matrix.of fun _ j ↦ if j = i then 1 else 0 := rfl

@[simp, grind =]
theorem rowBasis_apply (p : ℕ) (i : Fin p) (r : Fin 1) (j : Fin p) :
    rowBasis p i r j = if j = i then 1 else 0 := rfl

/-- Canonical row basis vector $\mathsf{f}_l \in \mathbb{C}^{1 \times k}$ (Subsection 2.3). -/
def poleBasis (k : ℕ) (l : Fin k) : Matrix (Fin 1) (Fin k) ℂ :=
  Matrix.of fun _ m ↦ if m = l then 1 else 0

theorem poleBasis_def (k : ℕ) (l : Fin k) :
    poleBasis k l = Matrix.of fun _ m ↦ if m = l then 1 else 0 := rfl

@[simp, grind =]
theorem poleBasis_apply (k : ℕ) (l : Fin k) (r : Fin 1) (m : Fin k) :
    poleBasis k l r m = if m = l then 1 else 0 := rfl

/-- Stacked pole-coefficient matrix $\vec{\mathbf{A}}_\lambda = \sum_{l=1}^{\mathtt{k}_\lambda}
\mathsf{f}_l^\mathsf{T} \otimes A_{\lambda, l} \in \mathbb{C}^{(k \times p) \times p}$
(Subsection 2.3, line 630). -/
def stackPoleMatrices {k p : ℕ} (A : Fin k → Matrix (Fin p) (Fin p) ℂ) :
    Matrix (Fin k × Fin p) (Fin p) ℂ :=
  Matrix.of fun li j ↦ A li.1 li.2 j

theorem stackPoleMatrices_def {k p : ℕ} (A : Fin k → Matrix (Fin p) (Fin p) ℂ) :
    stackPoleMatrices A = Matrix.of fun li j ↦ A li.1 li.2 j := rfl

@[simp, grind =]
theorem stackPoleMatrices_apply {k p : ℕ} (A : Fin k → Matrix (Fin p) (Fin p) ℂ)
    (l : Fin k) (i j : Fin p) :
    stackPoleMatrices A (l, i) j = A l i j := rfl

/-- Equivalence of `stackPoleMatrices` with the Kronecker sum $\sum_{l=1}^{\mathtt{k}_\lambda}
\mathsf{f}_l^\mathsf{T} \otimes A_{\lambda, l}$ under the canonical right-unit reindexing
`(Fin 1 × Fin p) ≃ Fin p`. -/
theorem stackPoleMatrices_eq_sum_kronecker {k p : ℕ} (A : Fin k → Matrix (Fin p) (Fin p) ℂ) :
    stackPoleMatrices A =
      ∑ l : Fin k, ((poleBasis k l)ᵀ ⊗ₖ A l).submatrix id (fun j ↦ (0, j)) := by
  ext ⟨l, i⟩ j
  simp [Matrix.sum_apply, kroneckerMap_apply]

/-- Selection-Kronecker matrix $E \otimes \mathsf{e}_i \in \mathbb{C}^{k \times (k \times p)}$
for $E \in \mathbb{C}^{k \times k}$ and type $i \in [p]$ (Subsection 2.3, lines 653, 665, 685,
700). -/
def kroneckerRow {k p : ℕ} (E : Matrix (Fin k) (Fin k) ℂ) (i : Fin p) :
    Matrix (Fin k) (Fin k × Fin p) ℂ :=
  Matrix.of fun r lm ↦ if lm.2 = i then E r lm.1 else 0

theorem kroneckerRow_def {k p : ℕ} (E : Matrix (Fin k) (Fin k) ℂ) (i : Fin p) :
    kroneckerRow E i = Matrix.of fun r lm ↦ if lm.2 = i then E r lm.1 else 0 := rfl

@[simp, grind =]
theorem kroneckerRow_apply {k p : ℕ} (E : Matrix (Fin k) (Fin k) ℂ) (i : Fin p)
    (r : Fin k) (lm : Fin k × Fin p) :
    kroneckerRow E i r lm = if lm.2 = i then E r lm.1 else 0 := rfl

/-- Bridge between `kroneckerRow E i` and Mathlib's Kronecker product `E ⊗ₖ rowBasis p i`. -/
theorem kroneckerRow_eq_submatrix_kronecker {k p : ℕ} (E : Matrix (Fin k) (Fin k) ℂ) (i : Fin p) :
    kroneckerRow E i = (E ⊗ₖ rowBasis p i).submatrix (fun r ↦ (r, 0)) id := by
  ext r ⟨l, m⟩
  simp [kroneckerRow_apply, kroneckerMap_apply]

/-- Left multiplication by $E_1$ on $E_2 \otimes \mathsf{e}_i$ yields
$(E_1 E_2) \otimes \mathsf{e}_i$. -/
@[simp, grind =]
theorem mul_kroneckerRow {k p : ℕ} (E₁ E₂ : Matrix (Fin k) (Fin k) ℂ) (i : Fin p) :
    E₁ * kroneckerRow E₂ i = kroneckerRow (E₁ * E₂) i := by
  ext r ⟨l, m⟩
  simp only [Matrix.mul_apply, kroneckerRow_apply]
  by_cases hm : m = i
  · simp [hm]
  · simp [hm]

/-- Action of $E \otimes \mathsf{e}_i$ on any block matrix
$M \in \mathbb{C}^{(k \times p) \times p}$. -/
theorem kroneckerRow_mul_apply {k p : ℕ} (E : Matrix (Fin k) (Fin k) ℂ) (i : Fin p)
    (M : Matrix (Fin k × Fin p) (Fin p) ℂ) (r : Fin k) (j : Fin p) :
    (kroneckerRow E i * M) r j = ∑ l : Fin k, E r l * M (l, i) j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [sum_eq_single i]
  · simp [kroneckerRow_apply]
  · intro m _ hm; simp [kroneckerRow_apply, hm]
  · intro hmem; exact (hmem (mem_univ i)).elim

/-- Action of $(\mathbf{I}_k \otimes \mathsf{e}_i)$ on a block matrix extracts the $i$-th row in
each of the $k$ blocks. -/
@[simp, grind =]
theorem kroneckerRow_one_mul_apply {k p : ℕ} (i : Fin p)
    (M : Matrix (Fin k × Fin p) (Fin p) ℂ) (l : Fin k) (j : Fin p) :
    (kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) i * M) l j = M (l, i) j := by
  rw [kroneckerRow_mul_apply, sum_eq_single l]
  · simp
  · intro m _ hm; simp [Ne.symm hm]
  · intro hmem; exact (hmem (mem_univ l)).elim

/-- Block-Toeplitz matrix of scaled Laplace transform derivatives
$D_m = \frac{\mathcal{L}\boldsymbol{\mu}^{(m)}(\lambda)}{m!}$ from Equation (2.8), with block
$(r, c)$ equal to $D_{c - r}$ for $r \le c$ and $0$ for $r > c$. -/
def blockLaplaceMatrix (k : ℕ) {p : ℕ} (D : ℕ → Matrix (Fin p) (Fin p) ℂ) :
    Matrix (Fin k × Fin p) (Fin k × Fin p) ℂ :=
  Matrix.of fun (ri cj : Fin k × Fin p) ↦
    if (ri.1 : ℕ) ≤ (cj.1 : ℕ) then D ((cj.1 : ℕ) - (ri.1 : ℕ)) ri.2 cj.2 else 0

theorem blockLaplaceMatrix_def (k : ℕ) {p : ℕ} (D : ℕ → Matrix (Fin p) (Fin p) ℂ) :
    blockLaplaceMatrix k D = Matrix.of fun (ri cj : Fin k × Fin p) ↦
      if (ri.1 : ℕ) ≤ (cj.1 : ℕ) then D ((cj.1 : ℕ) - (ri.1 : ℕ)) ri.2 cj.2 else 0 := rfl

@[simp, grind =]
theorem blockLaplaceMatrix_apply (k : ℕ) {p : ℕ} (D : ℕ → Matrix (Fin p) (Fin p) ℂ)
    (ri cj : Fin k × Fin p) :
    blockLaplaceMatrix k D ri cj =
      if (ri.1 : ℕ) ≤ (cj.1 : ℕ) then D ((cj.1 : ℕ) - (ri.1 : ℕ)) ri.2 cj.2 else 0 := rfl

/-- Adjugate formula for the resolvent $(\mathbf{I}_p - L)^{-1}$ (Equation (2.1), line 541):
$(\mathbf{I}_p - L)^{-1} = (\det(\mathbf{I}_p - L))^{-1} \mathrm{adj}(\mathbf{I}_p - L)$. -/
theorem inv_one_sub_eq_det_inv_smul_adjugate {p : ℕ} (L : Matrix (Fin p) (Fin p) ℂ) :
    (1 - L)⁻¹ = (1 - L).det⁻¹ • (1 - L).adjugate := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv']

/-- **Cauchy product coefficient extraction for the Laurent–Taylor product (Equations (2.4)–(2.6),
lines 566–573)**:
when multiplying the truncated Taylor polynomial $\sum_{m=0}^{k-1} T_m (z - \lambda)^m$ of
$\mathbf{I}_p - \mathcal{L}\boldsymbol{\mu}(z)$ by the shifted Laurent principal part
$\sum_{n=0}^{k-1} A_n (z - \lambda)^{k - 1 - n}$ of
$(z - \lambda)^k (\mathbf{I}_p - \mathcal{L}\boldsymbol{\mu}(z))^{-1}$, collecting all pairs
$(m, n) \in \mathrm{Fin}\;k \times \mathrm{Fin}\;k$ of total degree
$m + (k - 1 - n) = k - 1 - j$ (corresponding to $(z - \lambda)^{-(j+1)}$ before multiplying by
$(z - \lambda)^k$) yields $\sum_{m=0}^{k-1-j} T_m A_{m+j}$. -/
theorem laurent_taylor_cauchy_coeff_eq {k p : ℕ}
    (T : ℕ → Matrix (Fin p) (Fin p) ℂ) (A : Fin k → Matrix (Fin p) (Fin p) ℂ) (j : Fin k) :
    (∑ m : Fin k, ∑ n : Fin k,
      if (m : ℕ) + (k - 1 - (n : ℕ)) = k - 1 - (j : ℕ) then T m * A n else 0) =
    ∑ m : Fin k,
      (if h : (j : ℕ) + (m : ℕ) < k then T m * A ⟨(j : ℕ) + (m : ℕ), h⟩ else 0) := by
  refine sum_congr rfl fun m _ ↦ ?_
  have hj : (j : ℕ) < k := j.2
  by_cases h : (j : ℕ) + (m : ℕ) < k
  · simp only [h, ↓reduceDIte]
    rw [sum_eq_single ⟨(j : ℕ) + (m : ℕ), h⟩]
    · have heq : (m : ℕ) + (k - 1 - ((j : ℕ) + (m : ℕ))) = k - 1 - (j : ℕ) := by omega
      simp [heq]
    · intro n _ hne
      have hval : (n : ℕ) ≠ (j : ℕ) + (m : ℕ) := fun hn ↦ hne (Fin.ext hn)
      have hn : (n : ℕ) < k := n.2
      have hneq : (m : ℕ) + (k - 1 - (n : ℕ)) ≠ k - 1 - (j : ℕ) := by omega
      simp [hneq]
    · intro hnot
      exact (hnot (mem_univ _)).elim
  · simp only [h, ↓reduceDIte]
    refine sum_eq_zero fun n _ ↦ ?_
    have hn : (n : ℕ) < k := n.2
    have hneq : (m : ℕ) + (k - 1 - (n : ℕ)) ≠ k - 1 - (j : ℕ) := by omega
    simp [hneq]

/-- **Algebraic decomposition of the Laurent–Taylor product (Equation (2.5), lines 566–570)**:
for any $w = z - \lambda \in \mathbb{C}$, multiplying the degree-$(k-1)$ Taylor polynomial
$\sum_{m=0}^{k-1} w^m T_m$ by the shifted Laurent principal part
$\sum_{n=0}^{k-1} w^{k-1-n} A_n$ decomposes into the singular principal part (degrees
$k - 1 - j < k$, corresponding to negative powers $w^{-(j+1)}$) plus the holomorphic part of degree
$\ge k$ ($n < m$). -/
theorem laurent_taylor_cauchy_product_eq {k p : ℕ}
    (T : ℕ → Matrix (Fin p) (Fin p) ℂ) (A : Fin k → Matrix (Fin p) (Fin p) ℂ) (w : ℂ) :
    (∑ m : Fin k, w ^ (m : ℕ) • T m) * (∑ n : Fin k, w ^ (k - 1 - (n : ℕ)) • A n) =
      (∑ j : Fin k, w ^ (k - 1 - (j : ℕ)) •
        ∑ m : Fin k,
          (if h : (j : ℕ) + (m : ℕ) < k then T m * A ⟨(j : ℕ) + (m : ℕ), h⟩ else 0)) +
      ∑ m : Fin k, ∑ n : Fin k,
        if (n : ℕ) < (m : ℕ) then w ^ ((m : ℕ) + (k - 1 - (n : ℕ))) • (T m * A n) else 0 := by
  have hexpand :
      (∑ m : Fin k, w ^ (m : ℕ) • T m) * (∑ n : Fin k, w ^ (k - 1 - (n : ℕ)) • A n) =
        ∑ m : Fin k, ∑ n : Fin k, w ^ ((m : ℕ) + (k - 1 - (n : ℕ))) • (T m * A n) := by
    rw [Matrix.sum_mul]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [Matrix.mul_sum]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add]
  have hsplit : ∀ (m n : Fin k),
      w ^ ((m : ℕ) + (k - 1 - (n : ℕ))) • (T m * A n) =
        (∑ j : Fin k,
          if (m : ℕ) + (k - 1 - (n : ℕ)) = k - 1 - (j : ℕ) then
            w ^ (k - 1 - (j : ℕ)) • (T m * A n)
          else 0) +
        (if (n : ℕ) < (m : ℕ) then
          w ^ ((m : ℕ) + (k - 1 - (n : ℕ))) • (T m * A n)
        else 0) := by
    intro m n
    have hm : (m : ℕ) < k := m.2
    have hn : (n : ℕ) < k := n.2
    by_cases hlt : (n : ℕ) < (m : ℕ)
    · have hsum0 : (∑ j : Fin k,
          if (m : ℕ) + (k - 1 - (n : ℕ)) = k - 1 - (j : ℕ) then
            w ^ (k - 1 - (j : ℕ)) • (T m * A n)
          else 0) = 0 := by
        refine sum_eq_zero fun j _ ↦ ?_
        have hj : (j : ℕ) < k := j.2
        have hneq : (m : ℕ) + (k - 1 - (n : ℕ)) ≠ k - 1 - (j : ℕ) := by omega
        simp [hneq]
      simp [hlt, hsum0]
    · simp only [hlt, ↓reduceIte, add_zero]
      have hle : (m : ℕ) ≤ (n : ℕ) := le_of_not_gt hlt
      have hj_lt : (n : ℕ) - (m : ℕ) < k := by omega
      rw [sum_eq_single ⟨(n : ℕ) - (m : ℕ), hj_lt⟩]
      · have heq : (m : ℕ) + (k - 1 - (n : ℕ)) = k - 1 - ((n : ℕ) - (m : ℕ)) := by omega
        simp [heq]
      · intro j _ hne
        have hj : (j : ℕ) < k := j.2
        have hval : (j : ℕ) ≠ (n : ℕ) - (m : ℕ) := fun h ↦ hne (Fin.ext h)
        have hneq : (m : ℕ) + (k - 1 - (n : ℕ)) ≠ k - 1 - (j : ℕ) := by omega
        simp [hneq]
      · intro hnot
        exact (hnot (mem_univ _)).elim
  rw [hexpand, sum_congr rfl fun m _ ↦ sum_congr rfl fun n _ ↦ hsplit m n]
  simp_rw [sum_add_distrib]
  congr 1
  trans ∑ m : Fin k, ∑ j : Fin k, ∑ n : Fin k,
    if (m : ℕ) + (k - 1 - (n : ℕ)) = k - 1 - (j : ℕ) then
      w ^ (k - 1 - (j : ℕ)) • (T m * A n)
    else 0
  · exact sum_congr rfl fun m _ ↦ sum_comm
  · rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← laurent_taylor_cauchy_coeff_eq T A j, smul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [smul_sum]
    refine sum_congr rfl fun n _ ↦ ?_
    split_ifs <;> simp

/-- **Laurent–Taylor product coefficient identity (Equations (2.5)–(2.6), lines 566–573)**:
when the degree-$(k - 1 - j)$ Cauchy coefficient collecting all pairs $(m, n)$ with
$m + (k - 1 - n) = k - 1 - j$ in the product of the truncated Taylor series and shifted Laurent
principal part vanishes (matching $(z - \lambda)^k \mathbf{I}_p$, which has zero coefficients in
degrees $< k$), Equation (2.6) holds:
$\sum_{m=0}^{k-1-j} T_m A_{m+j} = 0$. -/
theorem laurent_taylor_coeff_eq_zero {k p : ℕ}
    (T : ℕ → Matrix (Fin p) (Fin p) ℂ) (A : Fin k → Matrix (Fin p) (Fin p) ℂ) (j : Fin k)
    (hcauchy :
      (∑ m : Fin k, ∑ n : Fin k,
        if (m : ℕ) + (k - 1 - (n : ℕ)) = k - 1 - (j : ℕ) then T m * A n else 0) = 0) :
    ∑ m : Fin k,
      (if h : (j : ℕ) + (m : ℕ) < k then T m * A ⟨(j : ℕ) + (m : ℕ), h⟩ else 0) = 0 := by
  rwa [← laurent_taylor_cauchy_coeff_eq T A j]

/-- **Equivalence between Equations (2.6) and (2.7)**:
for Taylor coefficients $T_0 = \mathbf{I}_p - D_0$ and $T_m = -D_m$ ($m \ge 1$) where
$D_m = \frac{\mathcal{L}\boldsymbol{\mu}^{(m)}(\lambda)}{m!}$, the Laurent–Taylor relation
$\sum_{m=0}^{k-1-j} T_m A_{m+j} = 0$ holds if and only if
$A_j = \sum_{m=0}^{k-1-j} D_m A_{m+j}$. -/
theorem pole_coeff_fixed_point_iff {k p : ℕ}
    (D : ℕ → Matrix (Fin p) (Fin p) ℂ) (A : Fin k → Matrix (Fin p) (Fin p) ℂ) (j : Fin k) :
    (∑ m : Fin k,
      (if h : (j : ℕ) + (m : ℕ) < k then
        ((if (m : ℕ) = 0 then (1 : Matrix (Fin p) (Fin p) ℂ) else 0) - D m) *
          A ⟨(j : ℕ) + (m : ℕ), h⟩
      else 0)) = 0 ↔
    A j = ∑ m : Fin k,
      (if h : (j : ℕ) + (m : ℕ) < k then D m * A ⟨(j : ℕ) + (m : ℕ), h⟩ else 0) := by
  have hsplit :
      (∑ m : Fin k,
        (if h : (j : ℕ) + (m : ℕ) < k then
          ((if (m : ℕ) = 0 then (1 : Matrix (Fin p) (Fin p) ℂ) else 0) - D m) *
            A ⟨(j : ℕ) + (m : ℕ), h⟩
        else 0)) =
      A j - ∑ m : Fin k,
        (if h : (j : ℕ) + (m : ℕ) < k then D m * A ⟨(j : ℕ) + (m : ℕ), h⟩ else 0) := by
    have h1 :
        (∑ m : Fin k,
          (if h : (j : ℕ) + (m : ℕ) < k then
            ((if (m : ℕ) = 0 then (1 : Matrix (Fin p) (Fin p) ℂ) else 0) - D m) *
              A ⟨(j : ℕ) + (m : ℕ), h⟩
          else 0)) =
        (∑ m : Fin k,
          (if h : (j : ℕ) + (m : ℕ) < k then
            (if (m : ℕ) = 0 then (1 : Matrix (Fin p) (Fin p) ℂ) else 0) *
              A ⟨(j : ℕ) + (m : ℕ), h⟩
          else 0)) -
        ∑ m : Fin k,
          (if h : (j : ℕ) + (m : ℕ) < k then D m * A ⟨(j : ℕ) + (m : ℕ), h⟩ else 0) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun m _ ↦ ?_
      by_cases h : (j : ℕ) + (m : ℕ) < k
      · simp [h, Matrix.sub_mul]
      · simp [h]
    rw [h1]
    congr 1
    have hk : 0 < k := Nat.zero_lt_of_lt j.2
    let z0 : Fin k := ⟨0, hk⟩
    rw [sum_eq_single z0]
    · simp [z0]
    · intro m _ hm
      have hne : (m : ℕ) ≠ 0 := fun hv ↦ hm (Fin.ext hv)
      by_cases h : (j : ℕ) + (m : ℕ) < k
      · simp [h, hne]
      · simp [h]
    · intro hmem; exact (hmem (mem_univ z0)).elim
  rw [hsplit, sub_eq_zero]

/-- **Equivalence between the pole identities (2.7) and the block-Kronecker fixed-point equation
(2.8) / (2.12)**:
$\vec{\mathbf{A}}_\lambda = \left(\int \exp(\lambda, -s) \otimes
\boldsymbol{\mu}(\mathrm{d}s)\right) \vec{\mathbf{A}}_\lambda$ holds if and only if
$A_{\lambda, j} = \sum_{m=0}^{\mathtt{k}_\lambda - j}
\frac{\mathcal{L}\boldsymbol{\mu}^{(m)}(\lambda)}{m!} A_{\lambda, m+j}$ for all
$j \in \{1, \ldots, \mathtt{k}_\lambda\}$. -/
theorem stackPoleMatrices_fixed_point_iff {k p : ℕ}
    (D : ℕ → Matrix (Fin p) (Fin p) ℂ) (A : Fin k → Matrix (Fin p) (Fin p) ℂ) :
    blockLaplaceMatrix k D * stackPoleMatrices A = stackPoleMatrices A ↔
      ∀ j : Fin k, A j = ∑ m : Fin k,
        (if h : (j : ℕ) + (m : ℕ) < k then D m * A ⟨(j : ℕ) + (m : ℕ), h⟩ else 0) := by
  have hrow : ∀ (j : Fin k) (i r : Fin p),
      (blockLaplaceMatrix k D * stackPoleMatrices A) (j, i) r =
        (∑ m : Fin k,
          (if h : (j : ℕ) + (m : ℕ) < k then D m * A ⟨(j : ℕ) + (m : ℕ), h⟩ else 0)) i r := by
    intro j i r
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
    let S₁ : Finset (Fin k) := univ.filter fun c : Fin k ↦ (j : ℕ) ≤ (c : ℕ)
    let S₂ : Finset (Fin k) := univ.filter fun m : Fin k ↦ (j : ℕ) + (m : ℕ) < k
    have h1 :
        (∑ c : Fin k, ∑ s : Fin p,
          blockLaplaceMatrix k D (j, i) (c, s) * stackPoleMatrices A (c, s) r) =
        ∑ c ∈ S₁, ∑ s : Fin p,
          blockLaplaceMatrix k D (j, i) (c, s) * stackPoleMatrices A (c, s) r := by
      symm
      refine sum_subset (subset_univ S₁) fun c _ hc ↦ ?_
      simp only [S₁, mem_filter, mem_univ, true_and] at hc
      refine sum_eq_zero fun s _ ↦ ?_
      simp [blockLaplaceMatrix_apply, hc]
    have h2 :
        (∑ m : Fin k,
          (if h : (j : ℕ) + (m : ℕ) < k then D m * A ⟨(j : ℕ) + (m : ℕ), h⟩ else 0) i r) =
        ∑ m ∈ S₂,
          (if h : (j : ℕ) + (m : ℕ) < k then D m * A ⟨(j : ℕ) + (m : ℕ), h⟩ else 0) i r := by
      symm
      refine sum_subset (subset_univ S₂) fun m _ hm ↦ ?_
      simp only [S₂, mem_filter, mem_univ, true_and] at hm
      simp [hm]
    rw [h1, h2]
    refine sum_bij'
      (fun c _ ↦ ⟨(c : ℕ) - (j : ℕ), by omega⟩)
      (fun m _ ↦ ⟨if (j : ℕ) + (m : ℕ) < k then (j : ℕ) + (m : ℕ) else (j : ℕ), by
        split_ifs with hlt
        · exact hlt
        · exact j.2⟩)
      (fun c hc ↦ by
        simp only [S₁, mem_filter, mem_univ, true_and] at hc
        simp only [S₂, mem_filter, mem_univ, true_and]
        omega)
      (fun m hm ↦ by
        simp only [S₂, mem_filter, mem_univ, true_and] at hm
        simp only [S₁, mem_filter, mem_univ, true_and, hm, ↓reduceIte]
        omega)
      (fun c hc ↦ Fin.ext (by
        simp only [S₁, mem_filter, mem_univ, true_and] at hc
        have hlt : (j : ℕ) + ((c : ℕ) - (j : ℕ)) < k := by omega
        simp only [hlt, ↓reduceIte]
        omega))
      (fun m hm ↦ Fin.ext (by
        simp only [S₂, mem_filter, mem_univ, true_and] at hm
        simp only [hm, ↓reduceIte]
        omega))
      (fun c hc ↦ by
        simp only [S₁, mem_filter, mem_univ, true_and] at hc
        have hlt : (j : ℕ) + ((c : ℕ) - (j : ℕ)) < k := by omega
        simp only [hlt, ↓reduceDIte]
        have hce : (⟨(j : ℕ) + ((c : ℕ) - (j : ℕ)), hlt⟩ : Fin k) = c :=
          Fin.ext (Nat.add_sub_of_le hc)
        rw [hce, Matrix.mul_apply]
        refine sum_congr rfl fun s _ ↦ ?_
        simp [blockLaplaceMatrix_apply, hc])
  constructor
  · intro h j
    ext i r
    have hentry := congrFun (congrFun h (j, i)) r
    rw [stackPoleMatrices_apply, hrow j i r] at hentry
    exact hentry.symm
  · intro h
    ext ⟨j, i⟩ r
    rw [hrow j i r, stackPoleMatrices_apply, ← h j]

/-! ### 2. Remark 2.2: Primitive Perron–Frobenius simple-pole projection -/

/-- **Remark 2.2 algebraic projection identity**: if $\pi_{\mathbf{v}} = \mathbf{v}\mathbf{w}$ is
the rank-one projection formed by vectors $\mathbf{v}, \mathbf{w} \in \mathbb{R}^p$ and a matrix
$A \in \mathbb{R}^{p \times p}$ satisfies $A = \pi_{\mathbf{v}} A$ and $A = A \pi_{\mathbf{v}}$,
then $A = a\,\pi_{\mathbf{v}}$ where $a = \mathbf{w} A \mathbf{v}$. -/
theorem eq_smul_vecMulVec_of_eq_mul_of_eq_mul {p : ℕ}
    (v w : Fin p → ℝ) (A : Matrix (Fin p) (Fin p) ℝ)
    (hL : A = vecMulVec v w * A) (hR : A = A * vecMulVec v w) :
    A = (w ⬝ᵥ (A *ᵥ v)) • vecMulVec v w := by
  ext i j
  have hLR : A i j = ((vecMulVec v w * A) * vecMulVec v w) i j := by
    rw [← hL, ← hR]
  rw [hLR]
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    mulVec_apply, Matrix.row_apply, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun k _ ↦ by ring

/-- **Remark 2.2 Perron–Frobenius simple-pole theorem** (`arXiv:2507.21887v1`, lines 719–777):
if $M = \mathcal{L}\boldsymbol{\mu}(\alpha) \in \mathbb{R}^{p \times p}$ is primitive with spectral
radius $\rho(M) = 1$, and $A_{\alpha, 1}$ satisfies the $\mathtt{k}_\alpha = 1$ pole equations
$A_{\alpha, 1} = M A_{\alpha, 1}$ and $A_{\alpha, 1} = A_{\alpha, 1} M$, then there exist
strictly positive right and left Perron–Frobenius eigenvectors $\mathbf{v}, \mathbf{w} \in
\mathbb{R}^p$ with $\mathbf{w}\mathbf{v} = 1$ and $a \in \mathbb{R}$ such that
$A_{\alpha, 1} = a\,\mathbf{v}\mathbf{w}$. -/
theorem perron_pole_eq_smul_vecMulVec {p : ℕ} [NeZero p]
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsPrimitive) (hr : M.perronRoot = 1)
    (A : Matrix (Fin p) (Fin p) ℝ) (hL : A = M * A) (hR : A = A * M) :
    ∃ (v w : Fin p → ℝ) (a : ℝ),
      (∀ i, 0 < v i) ∧ (∀ i, 0 < w i) ∧ w ⬝ᵥ v = 1 ∧
      M *ᵥ v = v ∧ w ᵥ* M = w ∧ A = a • vecMulVec v w := by
  obtain ⟨v, w, _, hv_pos, hw_pos, hdot, hMv, hwM, hlim⟩ :=
    Matrix.exists_perronProjection_of_isPrimitive hM
  rw [hr, one_smul] at hMv hwM
  have hpowL : ∀ n : ℕ, ((M.perronRoot)⁻¹ ^ n • M ^ n) * A = A := fun n ↦ by
    rw [hr, inv_one, one_pow, one_smul]
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Matrix.mul_assoc, ih, ← hL]
  have hpowR : ∀ n : ℕ, A * ((M.perronRoot)⁻¹ ^ n • M ^ n) = A := fun n ↦ by
    rw [hr, inv_one, one_pow, one_smul]
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← Matrix.mul_assoc, ih, ← hR]
  have hlimL : Tendsto (fun n : ℕ ↦ ((M.perronRoot)⁻¹ ^ n • M ^ n) * A)
      atTop (𝓝 (vecMulVec v w * A)) :=
    hlim.mul_const A
  have hlimR : Tendsto (fun n : ℕ ↦ A * ((M.perronRoot)⁻¹ ^ n • M ^ n))
      atTop (𝓝 (A * vecMulVec v w)) :=
    hlim.const_mul A
  simp_rw [hpowL] at hlimL
  simp_rw [hpowR] at hlimR
  have hprojL : A = vecMulVec v w * A := tendsto_nhds_unique tendsto_const_nhds hlimL
  have hprojR : A = A * vecMulVec v w := tendsto_nhds_unique tendsto_const_nhds hlimR
  exact ⟨v, w, w ⬝ᵥ (A *ᵥ v), hv_pos, hw_pos, hdot, hMv, hwM,
    eq_smul_vecMulVec_of_eq_mul_of_eq_mul v w A hprojL hprojR⟩

/-- **Complex Remark 2.2 Perron–Frobenius simple-pole theorem**:
for a complex matrix $A \in \mathbb{C}^{p \times p}$ satisfying $A = M A = A M$ with
$M \in \mathbb{R}^{p \times p}$ primitive of spectral radius $1$, there exist strictly positive
real Perron eigenvectors $\mathbf{v}, \mathbf{w}$ ($\mathbf{w} \cdot \mathbf{v} = 1$) and
$a \in \mathbb{C}$ such that $A = a\,\mathbf{v}\mathbf{w}$. -/
theorem perron_pole_eq_smul_vecMulVec_complex {p : ℕ} [NeZero p]
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsPrimitive) (hr : M.perronRoot = 1)
    (A : Matrix (Fin p) (Fin p) ℂ)
    (hL : A = M.map Complex.ofReal * A) (hR : A = A * M.map Complex.ofReal) :
    ∃ (v w : Fin p → ℝ) (a : ℂ),
      (∀ i, 0 < v i) ∧ (∀ i, 0 < w i) ∧ w ⬝ᵥ v = 1 ∧
      M *ᵥ v = v ∧ w ᵥ* M = w ∧ A = a • (vecMulVec v w).map Complex.ofReal := by
  let Are : Matrix (Fin p) (Fin p) ℝ := A.map Complex.re
  let Aim : Matrix (Fin p) (Fin p) ℝ := A.map Complex.im
  have hLre : Are = M * Are := by
    ext i j
    have h := congrArg Complex.re (congrFun (congrFun hL i) j)
    simpa [Are, Matrix.mul_apply] using h
  have hRre : Are = Are * M := by
    ext i j
    have h := congrArg Complex.re (congrFun (congrFun hR i) j)
    simpa [Are, Matrix.mul_apply] using h
  have hLim : Aim = M * Aim := by
    ext i j
    have h := congrArg Complex.im (congrFun (congrFun hL i) j)
    simpa [Aim, Matrix.mul_apply] using h
  have hRim : Aim = Aim * M := by
    ext i j
    have h := congrArg Complex.im (congrFun (congrFun hR i) j)
    simpa [Aim, Matrix.mul_apply] using h
  obtain ⟨v, w, _, hv_pos, hw_pos, hdot, hMv, hwM, hlim⟩ :=
    Matrix.exists_perronProjection_of_isPrimitive hM
  rw [hr, one_smul] at hMv hwM
  have hproj_of : ∀ B : Matrix (Fin p) (Fin p) ℝ, B = M * B → B = B * M →
      B = (w ⬝ᵥ (B *ᵥ v)) • vecMulVec v w := fun B hBL hBR ↦ by
    have hpowL : ∀ n : ℕ, ((M.perronRoot)⁻¹ ^ n • M ^ n) * B = B := fun n ↦ by
      rw [hr, inv_one, one_pow, one_smul]
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', Matrix.mul_assoc, ih, ← hBL]
    have hpowR : ∀ n : ℕ, B * ((M.perronRoot)⁻¹ ^ n • M ^ n) = B := fun n ↦ by
      rw [hr, inv_one, one_pow, one_smul]
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ← Matrix.mul_assoc, ih, ← hBR]
    have hlimL : Tendsto (fun n : ℕ ↦ ((M.perronRoot)⁻¹ ^ n • M ^ n) * B)
        atTop (𝓝 (vecMulVec v w * B)) := hlim.mul_const B
    have hlimR : Tendsto (fun n : ℕ ↦ B * ((M.perronRoot)⁻¹ ^ n • M ^ n))
        atTop (𝓝 (B * vecMulVec v w)) := hlim.const_mul B
    simp_rw [hpowL] at hlimL
    simp_rw [hpowR] at hlimR
    exact eq_smul_vecMulVec_of_eq_mul_of_eq_mul v w B
      (tendsto_nhds_unique tendsto_const_nhds hlimL)
      (tendsto_nhds_unique tendsto_const_nhds hlimR)
  have hAre := hproj_of Are hLre hRre
  have hAim := hproj_of Aim hLim hRim
  let a : ℂ := ((w ⬝ᵥ (Are *ᵥ v) : ℝ) : ℂ) + Complex.I * ((w ⬝ᵥ (Aim *ᵥ v) : ℝ) : ℂ)
  refine ⟨v, w, a, hv_pos, hw_pos, hdot, hMv, hwM, ?_⟩
  ext i j
  have h1 : (A i j).re = (w ⬝ᵥ (Are *ᵥ v)) * vecMulVec v w i j := by
    simpa [Are] using congrFun (congrFun hAre i) j
  have h2 : (A i j).im = (w ⬝ᵥ (Aim *ᵥ v)) * vecMulVec v w i j := by
    simpa [Aim] using congrFun (congrFun hAim i) j
  apply Complex.ext
  · simp [a, h1]
  · simp [a, h2]

end Papers.arxiv_2507_21887
