module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lena Schadt, "Stable Spectral-Volume
   Methods", arXiv:2502.07055, https://arxiv.org/abs/2502.07055. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Tridiagonal
public import Papers.arxiv_2502_07055.EntropyFilters
public import Papers.arxiv_2502_07055.SpectralVolume

/-!
# Finite-Volume Heat Filter Generator, Correction Size, and Stabilized Spectral-Volume Scheme

Formalizes Sections 2.3 (finite-volume heat discretization), 2.4, and 2.5 of Lena Schadt,
*"Stable Spectral-Volume Methods"* (`arXiv:2502.07055`, `main.tex`,
lines 728–956):

1. **Finite-volume heat equation and filter generator $\mathbf{H}$**
   (`main.tex:728-794`, `\eqref{eq:heat equation semidiscrete}`–`\eqref{eq:H entries}`):
   - `discreteHeatFlux`: homogeneous-Neumann finite-volume heat flux $f^h_{j+1/2}$.
   - `heatGeneratorMatrix`: tridiagonal matrix $\mathbf{H} \in \mathbb{R}^{k \times k}$ built via
     `Matrix.tridiag` from `PaperLib.NumericalAnalysis.LinearAlgebra.Tridiagonal`.
   - `heatGeneratorMatrix_isFilterGenerator`,
     `heatGeneratorMatrix_isConservativeFilterGenerator`, and
     `heatGeneratorMatrix_isPositiveFilterGenerator`.
2. **Gauss elimination, nullspace of $\mathbf{H}$, and strict entropy dissipation**
   (`main.tex:797-854`):
   - `heatGenerator_gauss_elimination`: forward row-reduction $\tilde{r}_{j+1} = r_{j+1} +
     \frac{h_j}{h_{j+1}}\tilde{r}_j$ reducing $\mathbf{H}$ to the bidiagonal difference matrix
     $\tilde{\mathbf{A}}$.
   - `heatGenerator_dirichlet_energy` and `ker_heatGenerator_eq_const`: $\mathbf{H}\mathbf{u} = 0$
     if and only if $\mathbf{u}$ is constant.
   - `svDiscreteInner_deriv_heatGenerator_le_zero` and
     `svDiscreteInner_deriv_heatGenerator_lt_zero`: discrete entropy dissipation
     $\langle dU/du, \mathbf{H}\mathbf{u}_i \rangle_{S_i} \le 0$ for convex $U$ and strict
     inequality $< 0$ for strictly convex $U$ on non-constant states.
3. **Correction size $\lambda^i$ and stabilized SV scheme**
   (`main.tex:858-956`, `\eqref{eq:lambda_ED}`–`\eqref{eq:lambda_final}`):
   - `svCorrectionED`, `svCorrectionERLeft`, `svCorrectionERRight`, `svCorrectionSum`, and
     `svCorrectionSize`.
   - `adaptedSVSemiDiscreteOp`, `adaptedEulerStep`, and `adaptedSVRK3Step`.
   - `sum_adaptedSVSemiDiscreteOp_periodic_eq_zero`: periodic conservation of total mass.
   - `adaptedSV_perSV_entropy_ineq` and `adaptedSV_global_entropy_dissipation_le`: per-SV and
     global periodic entropy dissipation inequalities.
   - `stabilizedSV_nonvacuity_witness`: explicit non-constant 2-SV, 2-CV witness under
     $U(u) = \frac{1}{2}u^2$.

## Main declarations

- `Papers.arxiv_2502_07055`: `discreteHeatFlux`, `heatGeneratorMatrix`,
  `heatGeneratorMatrix_isFilterGenerator`, `heatGeneratorMatrix_isConservativeFilterGenerator`,
  `heatGeneratorMatrix_isPositiveFilterGenerator`, `heatGenerator_gauss_elimination`,
  `heatGenerator_dirichlet_energy`, `ker_heatGenerator_eq_const`,
  `svDiscreteInner_deriv_heatGenerator_le_zero`, `svDiscreteInner_deriv_heatGenerator_lt_zero`,
  `svCorrectionED`, `svCorrectionERLeft`, `svCorrectionERRight`, `svCorrectionSum`,
  `svCorrectionSize`, `adaptedSVSemiDiscreteOp`, `adaptedEulerStep`, `adaptedSVRK3Step`,
  `sum_adaptedSVSemiDiscreteOp_periodic_eq_zero`, `adaptedSV_perSV_entropy_ineq`,
  `adaptedSV_global_entropy_dissipation_le`, `stabilizedSV_nonvacuity_witness`.

## Source correspondence

- `main.tex` (`arXiv:2502.07055`, Sections 2.3–2.5):
  - Section 2.3 (`\eqref{eq:heat equation semidiscrete}`–`\eqref{eq:H entries}`, lines 728–794):
    `discreteHeatFlux`, `heatGeneratorMatrix`, `heatGeneratorMatrix_isFilterGenerator`,
    `heatGeneratorMatrix_isConservativeFilterGenerator`,
    `heatGeneratorMatrix_isPositiveFilterGenerator`.
  - Section 2.3 (`\label{th:nullspace of H}`, lines 797–854):
    `heatGenerator_gauss_elimination`, `heatGenerator_dirichlet_energy`,
    `ker_heatGenerator_eq_const`, `svDiscreteInner_deriv_heatGenerator_le_zero`,
    `svDiscreteInner_deriv_heatGenerator_lt_zero`.
  - Section 2.4 (`\eqref{eq:lambda_ED}`–`\eqref{eq:lambda_final}`, lines 858–899):
    `svCorrectionED`, `svCorrectionERLeft`, `svCorrectionERRight`, `svCorrectionSum`,
    `svCorrectionSize`, `adaptedSV_perSV_entropy_ineq`, `adaptedSV_global_entropy_dissipation_le`.
  - Section 2.5 (`main.tex:901-956`): `adaptedSVSemiDiscreteOp`, `adaptedEulerStep`,
    `adaptedSVRK3Step`, `sum_adaptedSVSemiDiscreteOp_periodic_eq_zero`.

## Formalization Notes

None in Sections 2.3–2.5 (the entropy-flux sign discrepancy in Section 2.2 `\eqref{eq:sigma}` is
documented in `Papers/arxiv_2502_07055/EntropyFilters.lean` and
`README.md#formalization-notes`).
-/

@[expose] public section

open scoped BigOperators
open NumericalAnalysis.FiniteVolume NumericalAnalysis.DiscontinuousGalerkin

namespace Papers.arxiv_2502_07055

/-! ### 1. Finite-Volume Heat Discretization and Filter Generator $\mathbf{H}$ -/

section HeatGenerator

/-- Homogeneous-Neumann finite-volume discrete heat flux $f^h_{m}$ at CV interface
$m \in \mathrm{Fin}\;(k + 1)$ (`main.tex:745`): $f^h_0 = f^h_k = 0$ and
$f^h_m = -2 \frac{u_m - u_{m-1}}{h_m + h_{m-1}}$ for $1 \le m \le k - 1$. -/
noncomputable def discreteHeatFlux {k : ℕ} (h : Fin k → ℝ) (u : Fin k → ℝ)
    (m : Fin (k + 1)) : ℝ :=
  if h0 : m.1 = 0 then 0
  else if hk : m.1 = k then 0
  else -2 * (u ⟨m.1, by omega⟩ - u ⟨m.1 - 1, by omega⟩) /
    (h ⟨m.1, by omega⟩ + h ⟨m.1 - 1, by omega⟩)

@[simp]
theorem discreteHeatFlux_zero {k : ℕ} (h : Fin k → ℝ) (u : Fin k → ℝ) :
    discreteHeatFlux h u 0 = 0 := by
  simp [discreteHeatFlux]

@[simp]
theorem discreteHeatFlux_last {k : ℕ} (h : Fin k → ℝ) (u : Fin k → ℝ) :
    discreteHeatFlux h u (Fin.last k) = 0 := by
  simp [discreteHeatFlux]

theorem discreteHeatFlux_interior {k : ℕ} (h : Fin k → ℝ) (u : Fin k → ℝ)
    (m : Fin (k - 1)) :
    discreteHeatFlux h u ⟨m.1 + 1, by omega⟩ =
      -2 * (u ⟨m.1 + 1, by omega⟩ - u ⟨m.1, by omega⟩) /
        (h ⟨m.1 + 1, by omega⟩ + h ⟨m.1, by omega⟩) := by
  have h1 : m.1 + 1 ≠ 0 := by omega
  have h2 : m.1 + 1 ≠ k := by omega
  simp only [discreteHeatFlux, h1, h2, ↓reduceDIte, Nat.add_sub_cancel]

/-- Subdiagonal entries $H_{m+1, m} = \frac{2}{h_{m+1}(h_m + h_{m+1})}$ of $\mathbf{H}$. -/
noncomputable def heatGeneratorSubdiag {k : ℕ} (h : Fin k → ℝ) (m : Fin (k - 1)) : ℝ :=
  2 / (h ⟨m.1 + 1, by omega⟩ * (h ⟨m.1, by omega⟩ + h ⟨m.1 + 1, by omega⟩))

/-- Superdiagonal entries $H_{m, m+1} = \frac{2}{h_m(h_m + h_{m+1})}$ of $\mathbf{H}$. -/
noncomputable def heatGeneratorSuperdiag {k : ℕ} (h : Fin k → ℝ) (m : Fin (k - 1)) : ℝ :=
  2 / (h ⟨m.1, by omega⟩ * (h ⟨m.1, by omega⟩ + h ⟨m.1 + 1, by omega⟩))

/-- Diagonal entries $H_{j,j}$ of the finite-volume heat generator $\mathbf{H}$
(`\eqref{eq:H boundary entries}`, `\eqref{eq:H entries}`). -/
noncomputable def heatGeneratorDiag {k : ℕ} (h : Fin k → ℝ) (j : Fin k) : ℝ :=
  -(if h1 : 0 < j.1 then 2 / (h j * (h ⟨j.1 - 1, by omega⟩ + h j)) else 0) -
    (if h2 : j.1 + 1 < k then 2 / (h j * (h j + h ⟨j.1 + 1, by omega⟩)) else 0)

/-- Tridiagonal finite-volume heat filter generator $\mathbf{H} \in \mathbb{R}^{k \times k}$
(`\eqref{eq:heat equation semidiscrete}`, `\eqref{eq:H}`). -/
noncomputable def heatGeneratorMatrix {k : ℕ} (h : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.tridiag k (heatGeneratorDiag h) (heatGeneratorSubdiag h) (heatGeneratorSuperdiag h)

theorem heatGeneratorMatrix_apply_self {k : ℕ} (h : Fin k → ℝ) (j : Fin k) :
    heatGeneratorMatrix h j j = heatGeneratorDiag h j :=
  Matrix.tridiag_apply_self _ _ _ j

theorem heatGeneratorMatrix_apply_sub {k : ℕ} (h : Fin k → ℝ) (m : Fin (k - 1)) :
    heatGeneratorMatrix h ⟨m.1 + 1, by omega⟩ ⟨m.1, by omega⟩ =
      2 / (h ⟨m.1 + 1, by omega⟩ * (h ⟨m.1, by omega⟩ + h ⟨m.1 + 1, by omega⟩)) :=
  Matrix.tridiag_subdiag _ _ _ m

theorem heatGeneratorMatrix_apply_super {k : ℕ} (h : Fin k → ℝ) (m : Fin (k - 1)) :
    heatGeneratorMatrix h ⟨m.1, by omega⟩ ⟨m.1 + 1, by omega⟩ =
      2 / (h ⟨m.1, by omega⟩ * (h ⟨m.1, by omega⟩ + h ⟨m.1 + 1, by omega⟩)) :=
  Matrix.tridiag_superdiag _ _ _ m

theorem heatGeneratorMatrix_apply_of_not_adj {k : ℕ} (h : Fin k → ℝ) {j l : Fin k}
    (hjl : j ≠ l) (h1 : j.1 + 1 ≠ l.1) (h2 : l.1 + 1 ≠ j.1) :
    heatGeneratorMatrix h j l = 0 :=
  Matrix.tridiag_apply_of_not_adj _ _ _ hjl h1 h2

private lemma sum_fin_tridiag_neighbors {k : ℕ} (j : Fin k) (f : Fin k → ℝ)
    (hf : ∀ l : Fin k, j ≠ l → j.1 + 1 ≠ l.1 → l.1 + 1 ≠ j.1 → f l = 0) :
    ∑ l : Fin k, f l =
      f j + (if h1 : 0 < j.1 then f ⟨j.1 - 1, by omega⟩ else 0) +
        (if h2 : j.1 + 1 < k then f ⟨j.1 + 1, h2⟩ else 0) := by
  let S : Finset (Fin k) :=
    {j} ∪ (if h1 : 0 < j.1 then {⟨j.1 - 1, by omega⟩} else ∅) ∪
      (if h2 : j.1 + 1 < k then {⟨j.1 + 1, h2⟩} else ∅)
  have hsub : ∑ l : Fin k, f l = ∑ l ∈ S, f l := by
    refine (Finset.sum_subset (Finset.subset_univ S) fun l _ hlS ↦ ?_).symm
    apply hf l
    · intro hjl
      apply hlS
      simp [S, hjl]
    · intro h1
      apply hlS
      have hk : j.1 + 1 < k := by omega
      have hleq : (⟨j.1 + 1, hk⟩ : Fin k) = l := Fin.ext (by dsimp; omega)
      simp [S, hk, hleq]
    · intro h2
      apply hlS
      have hpos : 0 < j.1 := by omega
      have hleq : (⟨j.1 - 1, by omega⟩ : Fin k) = l := Fin.ext (by dsimp; omega)
      simp [S, hpos, hleq]
  rw [hsub]
  dsimp only [S]
  rw [Finset.sum_union, Finset.sum_union]
  · simp only [Finset.sum_singleton]
    split_ifs <;> simp
  · rw [Finset.disjoint_singleton_left]
    split_ifs with h1
    · simp only [Finset.mem_singleton, Fin.ext_iff]
      omega
    · exact Finset.notMem_empty _
  · rw [Finset.disjoint_union_left]
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_singleton_left]
      split_ifs with h2
      · simp only [Finset.mem_singleton, Fin.ext_iff]
        omega
      · exact Finset.notMem_empty _
    · split_ifs with h1 h2
      · rw [Finset.disjoint_singleton]
        simp only [ne_eq, Fin.ext_iff]
        omega
      · exact Finset.disjoint_empty_right _
      · exact Finset.disjoint_empty_left _
      · exact Finset.disjoint_empty_left _

/-- The finite-volume heat matrix $\mathbf{H}$ is a discrete filter generator
(`main.tex:777-780`): every row sums to zero. -/
theorem heatGeneratorMatrix_isFilterGenerator {k : ℕ} (h : Fin k → ℝ) :
    IsFilterGenerator (heatGeneratorMatrix h) := by
  intro j
  rw [sum_fin_tridiag_neighbors j _ fun l hjl h1 h2 ↦
    heatGeneratorMatrix_apply_of_not_adj h hjl h1 h2]
  rw [heatGeneratorMatrix_apply_self, heatGeneratorDiag]
  have hprev : (if h1 : 0 < j.1 then heatGeneratorMatrix h j ⟨j.1 - 1, by omega⟩ else 0) =
      if h1 : 0 < j.1 then 2 / (h j * (h ⟨j.1 - 1, by omega⟩ + h j)) else 0 := by
    split_ifs with h1
    · have hm : (⟨j.1 - 1, by omega⟩ : Fin (k - 1)).1 + 1 = j.1 := by dsimp; omega
      have hrow : (⟨(⟨j.1 - 1, by omega⟩ : Fin (k - 1)).1 + 1, by omega⟩ : Fin k) = j :=
        Fin.ext hm
      have hcol : (⟨(⟨j.1 - 1, by omega⟩ : Fin (k - 1)).1, by omega⟩ : Fin k) =
          ⟨j.1 - 1, by omega⟩ := Fin.ext rfl
      have hsub := heatGeneratorMatrix_apply_sub h ⟨j.1 - 1, by omega⟩
      rw [hrow, hcol] at hsub
      exact hsub
    · rfl
  have hnext : (if h2 : j.1 + 1 < k then heatGeneratorMatrix h j ⟨j.1 + 1, h2⟩ else 0) =
      if h2 : j.1 + 1 < k then 2 / (h j * (h j + h ⟨j.1 + 1, by omega⟩)) else 0 := by
    split_ifs with h2
    · have hrow : (⟨(⟨j.1, by omega⟩ : Fin (k - 1)).1, by omega⟩ : Fin k) = j := Fin.ext rfl
      have hcol : (⟨(⟨j.1, by omega⟩ : Fin (k - 1)).1 + 1, by omega⟩ : Fin k) =
          ⟨j.1 + 1, h2⟩ := Fin.ext rfl
      have hsup := heatGeneratorMatrix_apply_super h ⟨j.1, by omega⟩
      rw [hrow, hcol] at hsup
      exact hsup
    · rfl
  rw [hprev, hnext]
  ring

/-- The finite-volume heat matrix $\mathbf{H}$ is a conservative filter generator
(`main.tex:781-788`): $\sum_{j=1}^k h_j H_{j,l} = 0$ for every column $l$ whenever $h_l \ne 0$. -/
theorem heatGeneratorMatrix_isConservativeFilterGenerator {k : ℕ}
    {h : Fin k → ℝ} (hh : ∀ l : Fin k, h l ≠ 0) :
    IsConservativeFilterGenerator h (heatGeneratorMatrix h) := by
  refine ⟨heatGeneratorMatrix_isFilterGenerator h, fun l ↦ ?_⟩
  rw [sum_fin_tridiag_neighbors l _ fun j hlj h1 h2 ↦ by
    rw [heatGeneratorMatrix_apply_of_not_adj h hlj.symm h2 h1, mul_zero]]
  rw [heatGeneratorMatrix_apply_self, heatGeneratorDiag]
  have hprev : (if h1 : 0 < l.1 then
      h ⟨l.1 - 1, by omega⟩ * heatGeneratorMatrix h ⟨l.1 - 1, by omega⟩ l else 0) =
      if h1 : 0 < l.1 then 2 / (h ⟨l.1 - 1, by omega⟩ + h l) else 0 := by
    split_ifs with h1
    · have hrow : (⟨(⟨l.1 - 1, by omega⟩ : Fin (k - 1)).1, by omega⟩ : Fin k) =
          ⟨l.1 - 1, by omega⟩ := Fin.ext rfl
      have hcol_lt : (⟨l.1 - 1, by omega⟩ : Fin (k - 1)).1 + 1 < k := by dsimp; omega
      have hcol : (⟨(⟨l.1 - 1, by omega⟩ : Fin (k - 1)).1 + 1, hcol_lt⟩ : Fin k) = l := by
        ext; dsimp; omega
      have hsup := heatGeneratorMatrix_apply_super h ⟨l.1 - 1, by omega⟩
      rw [hrow, hcol] at hsup
      rw [hsup]
      have hne : h ⟨l.1 - 1, by omega⟩ ≠ 0 := hh _
      field_simp [hne]
    · rfl
  have hnext : (if h2 : l.1 + 1 < k then
      h ⟨l.1 + 1, h2⟩ * heatGeneratorMatrix h ⟨l.1 + 1, h2⟩ l else 0) =
      if h2 : l.1 + 1 < k then 2 / (h l + h ⟨l.1 + 1, h2⟩) else 0 := by
    split_ifs with h2
    · have hrow : (⟨(⟨l.1, by omega⟩ : Fin (k - 1)).1 + 1, by omega⟩ : Fin k) =
          ⟨l.1 + 1, h2⟩ := Fin.ext rfl
      have hcol : (⟨(⟨l.1, by omega⟩ : Fin (k - 1)).1, by omega⟩ : Fin k) = l := Fin.ext rfl
      have hsub := heatGeneratorMatrix_apply_sub h ⟨l.1, by omega⟩
      rw [hrow, hcol] at hsub
      rw [hsub]
      have hne : h ⟨l.1 + 1, h2⟩ ≠ 0 := hh _
      field_simp [hne]
    · rfl
  rw [hprev, hnext]
  have hhl : h l ≠ 0 := hh l
  split_ifs with h1 h2
  · field_simp [hhl]; ring
  · field_simp [hhl]; ring
  · field_simp [hhl]; ring
  · simp

/-- The finite-volume heat matrix $\mathbf{H}$ is a positive filter generator
(`main.tex:789-793`): all off-diagonal entries satisfy $H_{j,l} \ge 0$ when $h_m > 0$. -/
theorem heatGeneratorMatrix_isPositiveFilterGenerator {k : ℕ}
    {h : Fin k → ℝ} (hh : ∀ m : Fin k, 0 < h m) :
    IsPositiveFilterGenerator (heatGeneratorMatrix h) := by
  refine ⟨heatGeneratorMatrix_isFilterGenerator h, fun j l hjl ↦ ?_⟩
  by_cases h1 : j.1 + 1 = l.1
  · have hrow : (⟨(⟨j.1, by omega⟩ : Fin (k - 1)).1, by omega⟩ : Fin k) = j := Fin.ext rfl
    have hcol : (⟨(⟨j.1, by omega⟩ : Fin (k - 1)).1 + 1, by omega⟩ : Fin k) = l := Fin.ext h1
    have hsup := heatGeneratorMatrix_apply_super h ⟨j.1, by omega⟩
    rw [hrow, hcol] at hsup
    rw [hsup]
    exact div_nonneg zero_le_two
      (mul_nonneg (hh _).le (add_nonneg (hh _).le (hh _).le))
  · by_cases h2 : l.1 + 1 = j.1
    · have hrow : (⟨(⟨l.1, by omega⟩ : Fin (k - 1)).1 + 1, by omega⟩ : Fin k) = j := Fin.ext h2
      have hcol : (⟨(⟨l.1, by omega⟩ : Fin (k - 1)).1, by omega⟩ : Fin k) = l := Fin.ext rfl
      have hsub := heatGeneratorMatrix_apply_sub h ⟨l.1, by omega⟩
      rw [hrow, hcol] at hsub
      rw [hsub]
      exact div_nonneg zero_le_two
        (mul_nonneg (hh _).le (add_nonneg (hh _).le (hh _).le))
    · rw [heatGeneratorMatrix_apply_of_not_adj h hjl h1 h2]

/-- Entrywise finite-volume flux form of $\mathbf{H}\mathbf{u}$
(`\eqref{eq:heat equation semidiscrete}`, `\eqref{eq:H}`):
$(\mathbf{H}\mathbf{u})_j = \frac{f^h_{j-1/2} - f^h_{j+1/2}}{h_j}$. -/
theorem heatGeneratorMatrix_mulVec_apply {k : ℕ}
    {h : Fin k → ℝ} (hh : ∀ m : Fin k, h m ≠ 0) (u : Fin k → ℝ) (j : Fin k) :
    ((heatGeneratorMatrix h).mulVec u) j =
      (discreteHeatFlux h u j.castSucc - discreteHeatFlux h u j.succ) / h j := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_fin_tridiag_neighbors j _ fun l hjl h1 h2 ↦ by
    rw [heatGeneratorMatrix_apply_of_not_adj h hjl h1 h2, zero_mul]]
  rw [heatGeneratorMatrix_apply_self, heatGeneratorDiag]
  have hprev : (if h1 : 0 < j.1 then
      heatGeneratorMatrix h j ⟨j.1 - 1, by omega⟩ * u ⟨j.1 - 1, by omega⟩ else 0) =
      if h1 : 0 < j.1 then 2 / (h j * (h ⟨j.1 - 1, by omega⟩ + h j)) *
        u ⟨j.1 - 1, by omega⟩ else 0 := by
    split_ifs with h1
    · have hrow : (⟨(⟨j.1 - 1, by omega⟩ : Fin (k - 1)).1 + 1, by omega⟩ : Fin k) = j := by
        ext; dsimp; omega
      have hcol : (⟨(⟨j.1 - 1, by omega⟩ : Fin (k - 1)).1, by omega⟩ : Fin k) =
          ⟨j.1 - 1, by omega⟩ := Fin.ext rfl
      have hsub := heatGeneratorMatrix_apply_sub h ⟨j.1 - 1, by omega⟩
      rw [hrow, hcol] at hsub
      rw [hsub]
    · rfl
  have hnext : (if h2 : j.1 + 1 < k then
      heatGeneratorMatrix h j ⟨j.1 + 1, h2⟩ * u ⟨j.1 + 1, h2⟩ else 0) =
      if h2 : j.1 + 1 < k then 2 / (h j * (h j + h ⟨j.1 + 1, by omega⟩)) *
        u ⟨j.1 + 1, by omega⟩ else 0 := by
    split_ifs with h2
    · have hrow : (⟨(⟨j.1, by omega⟩ : Fin (k - 1)).1, by omega⟩ : Fin k) = j := Fin.ext rfl
      have hcol : (⟨(⟨j.1, by omega⟩ : Fin (k - 1)).1 + 1, by omega⟩ : Fin k) =
          ⟨j.1 + 1, h2⟩ := Fin.ext rfl
      have hsup := heatGeneratorMatrix_apply_super h ⟨j.1, by omega⟩
      rw [hrow, hcol] at hsup
      rw [hsup]
    · rfl
  have hfl_left : discreteHeatFlux h u j.castSucc =
      if h1 : 0 < j.1 then -2 * (u j - u ⟨j.1 - 1, by omega⟩) /
        (h j + h ⟨j.1 - 1, by omega⟩) else 0 := by
    split_ifs with h1
    · have hidx : j.castSucc = ⟨(⟨j.1 - 1, by omega⟩ : Fin (k - 1)).1 + 1, by omega⟩ := by
        ext; dsimp; omega
      rw [hidx, discreteHeatFlux_interior]
      have hj_eq : (⟨(⟨j.1 - 1, by omega⟩ : Fin (k - 1)).1 + 1, by omega⟩ : Fin k) = j := by
        ext; dsimp; omega
      rw [hj_eq]
    · have hj0 : j = ⟨0, by omega⟩ := by ext; dsimp; omega
      rw [hj0]
      exact discreteHeatFlux_zero h u
  have hfl_right : discreteHeatFlux h u j.succ =
      if h2 : j.1 + 1 < k then -2 * (u ⟨j.1 + 1, h2⟩ - u j) /
        (h ⟨j.1 + 1, h2⟩ + h j) else 0 := by
    split_ifs with h2
    · have hidx : j.succ = ⟨(⟨j.1, by omega⟩ : Fin (k - 1)).1 + 1, by omega⟩ := Fin.ext rfl
      rw [hidx, discreteHeatFlux_interior]
    · have hjk : j.succ = Fin.last k := by ext; dsimp; omega
      rw [hjk]
      exact discreteHeatFlux_last h u
  rw [hprev, hnext, hfl_left, hfl_right]
  have hhj : h j ≠ 0 := hh j
  split_ifs with h1 h2
  · field_simp [hhj]; ring
  · field_simp [hhj]; ring
  · field_simp [hhj]; ring
  · simp

end HeatGenerator

/-! ### 2. Gauss Elimination, Nullspace of $\mathbf{H}$, and Entropy Dissipation -/

section NullspaceAndDissipation

/-- Recursive forward-eliminated rows $\tilde{r}_j$ of the Gauss algorithm (`main.tex:802-809`):
$\tilde{r}_0 = r_0$ and $\tilde{r}_{j+1} = r_{j+1} + \frac{h_j}{h_{j+1}} \tilde{r}_j$. -/
noncomputable def heatGaussForwardRow {k : ℕ} (h : Fin k → ℝ) : ℕ → Fin k → ℝ
  | 0 => fun l ↦ if hk : 0 < k then heatGeneratorMatrix h ⟨0, hk⟩ l else 0
  | j + 1 => fun l ↦
      if hj : j + 1 < k then
        heatGeneratorMatrix h ⟨j + 1, hj⟩ l +
          (h ⟨j, by omega⟩ / h ⟨j + 1, hj⟩) * heatGaussForwardRow h j l
      else 0

/-- Exact formula for the forward Gauss elimination rows (`main.tex:802-821`):
for every $j < k$,
$$-\tilde{r}_j = \begin{cases}
\frac{2}{h_j(h_j + h_{j+1})}(e_j - e_{j+1}) & \text{if } j + 1 < k,\\
0 & \text{if } j + 1 = k.
\end{cases}$$ -/
theorem heatGenerator_gauss_elimination {k : ℕ} {h : Fin k → ℝ} (hh : ∀ m : Fin k, h m ≠ 0) :
    ∀ (j : ℕ) (hj : j < k) (l : Fin k),
      -heatGaussForwardRow h j l =
        if hnext : j + 1 < k then
          (2 / (h ⟨j, hj⟩ * (h ⟨j, hj⟩ + h ⟨j + 1, hnext⟩))) *
            ((if l = ⟨j, hj⟩ then 1 else 0) - (if l = ⟨j + 1, hnext⟩ then 1 else 0))
        else 0 := by
  intro j
  induction j with
  | zero =>
    intro hj l
    simp only [heatGaussForwardRow, hj, ↓reduceDIte]
    by_cases hnext : 1 < k
    · simp only [hnext, ↓reduceDIte]
      by_cases hl0 : l = ⟨0, hj⟩
      · subst hl0
        have hne1 : (⟨0, hj⟩ : Fin k) ≠ ⟨1, hnext⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        rw [heatGeneratorMatrix_apply_self, heatGeneratorDiag]
        simp [hne1, hnext]
      · by_cases hl1 : l = ⟨1, hnext⟩
        · subst hl1
          have hrow : (⟨(⟨0, by omega⟩ : Fin (k - 1)).1, by omega⟩ : Fin k) = ⟨0, hj⟩ :=
            Fin.ext rfl
          have hcol : (⟨(⟨0, by omega⟩ : Fin (k - 1)).1 + 1, by omega⟩ : Fin k) = ⟨1, hnext⟩ :=
            Fin.ext rfl
          have hsup := heatGeneratorMatrix_apply_super h ⟨0, by omega⟩
          rw [hrow, hcol] at hsup
          rw [hsup]
          simp only [hl0, ↓reduceIte, zero_sub, mul_neg, mul_one]
        · rw [heatGeneratorMatrix_apply_of_not_adj h (fun h0 ↦ hl0 h0.symm)
            (fun h1 ↦ hl1 (by ext; dsimp at h1 ⊢; omega))
            (fun h2 ↦ by dsimp at h2; omega)]
          simp [hl0, hl1]
    · simp only [hnext, ↓reduceDIte]
      have hk1 : k = 1 := by omega
      subst hk1
      have hl0 : l = ⟨0, hj⟩ := by ext; dsimp; omega
      subst hl0
      rw [heatGeneratorMatrix_apply_self, heatGeneratorDiag]
      simp
  | succ m ih =>
    intro hj l
    have hm : m < k := by omega
    simp only [heatGaussForwardRow, hj, ↓reduceDIte]
    have ihm := ih hm l
    simp only [hj, ↓reduceDIte] at ihm
    have hprev_eq : heatGaussForwardRow h m l =
        -(2 / (h ⟨m, hm⟩ * (h ⟨m, hm⟩ + h ⟨m + 1, hj⟩))) *
          ((if l = ⟨m, hm⟩ then 1 else 0) - (if l = ⟨m + 1, hj⟩ then 1 else 0)) := by
      linarith
    rw [hprev_eq]
    have hhm : h ⟨m, hm⟩ ≠ 0 := hh _
    have hhm1 : h ⟨m + 1, hj⟩ ≠ 0 := hh _
    have hne_m_m1 : (⟨m + 1, hj⟩ : Fin k) ≠ ⟨m, hm⟩ := Fin.ne_of_val_ne (by dsimp; omega)
    by_cases hnext : m + 1 + 1 < k
    · simp only [hnext, ↓reduceDIte]
      by_cases hlm1 : l = ⟨m + 1, hj⟩
      · subst hlm1
        have hne_m2 : (⟨m + 1, hj⟩ : Fin k) ≠ ⟨m + 2, hnext⟩ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        rw [heatGeneratorMatrix_apply_self, heatGeneratorDiag]
        simp only [hne_m_m1, hne_m2, ↓reduceIte, zero_sub, sub_zero,
          show 0 < m + 1 by omega, ↓reduceDIte, hnext]
        have hsub_idx : (⟨m + 1 - 1, by omega⟩ : Fin k) = ⟨m, hm⟩ := Fin.ext rfl
        rw [hsub_idx]
        field_simp [hhm, hhm1]
        ring
      · by_cases hlm2 : l = ⟨m + 2, hnext⟩
        · subst hlm2
          have hne_m0 : (⟨m + 2, hnext⟩ : Fin k) ≠ ⟨m, hm⟩ :=
            Fin.ne_of_val_ne (by dsimp; omega)
          have hrow : (⟨(⟨m + 1, by omega⟩ : Fin (k - 1)).1, by omega⟩ : Fin k) = ⟨m + 1, hj⟩ :=
            Fin.ext rfl
          have hcol : (⟨(⟨m + 1, by omega⟩ : Fin (k - 1)).1 + 1, by omega⟩ : Fin k) =
              ⟨m + 2, hnext⟩ := Fin.ext rfl
          have hsup := heatGeneratorMatrix_apply_super h ⟨m + 1, by omega⟩
          rw [hrow, hcol] at hsup
          rw [hsup]
          simp only [hne_m0, hlm1, ↓reduceIte, sub_self, mul_zero, add_zero, zero_sub]
          ring
        · by_cases hlm : l = ⟨m, hm⟩
          · subst hlm
            have hrow : (⟨(⟨m, by omega⟩ : Fin (k - 1)).1 + 1, by omega⟩ : Fin k) =
                ⟨m + 1, hj⟩ := Fin.ext rfl
            have hcol : (⟨(⟨m, by omega⟩ : Fin (k - 1)).1, by omega⟩ : Fin k) = ⟨m, hm⟩ :=
              Fin.ext rfl
            have hsub := heatGeneratorMatrix_apply_sub h ⟨m, by omega⟩
            rw [hrow, hcol] at hsub
            rw [hsub]
            simp only [↓reduceIte, hlm1, hlm2, sub_zero, mul_one]
            field_simp [hhm, hhm1]
            ring
          · rw [heatGeneratorMatrix_apply_of_not_adj h (fun h0 ↦ hlm1 h0.symm)
              (fun h1 ↦ hlm2 (by ext; dsimp at h1 ⊢; omega))
              (fun h2 ↦ hlm (by ext; dsimp at h2 ⊢; omega))]
            simp only [hlm, hlm1, hlm2, ↓reduceIte, sub_self, mul_zero, add_zero, neg_zero]
    · simp only [hnext, ↓reduceDIte]
      by_cases hlm1 : l = ⟨m + 1, hj⟩
      · subst hlm1
        rw [heatGeneratorMatrix_apply_self, heatGeneratorDiag]
        simp only [hne_m_m1, ↓reduceIte, zero_sub, show 0 < m + 1 by omega, ↓reduceDIte, hnext]
        have hsub_idx : (⟨m + 1 - 1, by omega⟩ : Fin k) = ⟨m, hm⟩ := Fin.ext rfl
        rw [hsub_idx]
        field_simp [hhm, hhm1]
        ring
      · by_cases hlm : l = ⟨m, hm⟩
        · subst hlm
          have hrow : (⟨(⟨m, by omega⟩ : Fin (k - 1)).1 + 1, by omega⟩ : Fin k) = ⟨m + 1, hj⟩ :=
            Fin.ext rfl
          have hcol : (⟨(⟨m, by omega⟩ : Fin (k - 1)).1, by omega⟩ : Fin k) = ⟨m, hm⟩ :=
            Fin.ext rfl
          have hsub := heatGeneratorMatrix_apply_sub h ⟨m, by omega⟩
          rw [hrow, hcol] at hsub
          rw [hsub]
          simp only [↓reduceIte, hlm1, sub_zero, mul_one]
          field_simp [hhm, hhm1]
          ring
        · rw [heatGeneratorMatrix_apply_of_not_adj h (fun h0 ↦ hlm1 h0.symm)
            (fun h1 ↦ by dsimp at h1; omega)
            (fun h2 ↦ hlm (by ext; dsimp at h2 ⊢; omega))]
          simp only [hlm, hlm1, ↓reduceIte, sub_self, mul_zero, add_zero, neg_zero]

private lemma sum_by_parts_fin_succ :
    ∀ (n : ℕ) (f : Fin (n + 2) → ℝ) (w : Fin (n + 1) → ℝ)
      (_ : f 0 = 0) (_ : f (Fin.last (n + 1)) = 0),
      ∑ j : Fin (n + 1), w j * (f j.castSucc - f j.succ) =
        ∑ m : Fin n, (w m.succ - w m.castSucc) * f m.succ.castSucc
  | 0, f, w, hf0, hfk => by
    rw [Fin.sum_univ_one]
    have h0 : (0 : Fin 1).castSucc = 0 := rfl
    have h1 : (0 : Fin 1).succ = Fin.last 1 := rfl
    rw [h0, h1, hf0, hfk]
    simp
  | r + 1, f, w, hf0, hfk => by
    rw [Fin.sum_univ_castSucc]
    have hlast_eq : (Fin.last (r + 1)).succ = Fin.last (r + 2) := rfl
    rw [hlast_eq, hfk, sub_zero]
    let f' : Fin (r + 2) → ℝ := fun i ↦
      if i = Fin.last (r + 1) then 0 else f i.castSucc
    have hf'0 : f' 0 = 0 := by
      simp [f', hf0]
    have hf'last : f' (Fin.last (r + 1)) = 0 := by simp [f']
    have hcongr : ∑ i : Fin (r + 1), w i.castSucc * (f i.castSucc.castSucc - f i.castSucc.succ) =
        (∑ i : Fin (r + 1), w i.castSucc * (f' i.castSucc - f' i.succ)) -
          w (Fin.last r).castSucc * f (Fin.last (r + 1)).castSucc := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hhead : ∑ i : Fin r, w i.castSucc.castSucc *
            (f i.castSucc.castSucc.castSucc - f i.castSucc.castSucc.succ) =
          ∑ i : Fin r, w i.castSucc.castSucc *
            (f' i.castSucc.castSucc - f' i.castSucc.succ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hne1 : i.castSucc.castSucc ≠ Fin.last (r + 1) :=
          Fin.ne_of_val_ne (by dsimp; omega)
        have hne2 : i.castSucc.succ ≠ Fin.last (r + 1) :=
          Fin.ne_of_val_ne (by dsimp; omega)
        simp only [f', hne1, hne2, ↓reduceIte]
        rfl
      rw [hhead]
      have htail_ne : (Fin.last r).castSucc ≠ Fin.last (r + 1) :=
        Fin.ne_of_val_ne (by dsimp; omega)
      have htail_eq : (Fin.last r).succ = Fin.last (r + 1) := rfl
      simp only [f', htail_ne, htail_eq, ↓reduceIte]
      have hcast : (Fin.last r).castSucc.succ = (Fin.last (r + 1)).castSucc := rfl
      rw [hcast]
      ring
    rw [hcongr, sum_by_parts_fin_succ r f' (fun i ↦ w i.castSucc) hf'0 hf'last,
      Fin.sum_univ_castSucc]
    have hmid : ∑ i : Fin r,
          (w i.succ.castSucc - w i.castSucc.castSucc) * f' i.succ.castSucc =
        ∑ i : Fin r,
          (w i.succ.castSucc - w i.castSucc.castSucc) * f i.succ.castSucc.castSucc := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hne : i.succ.castSucc ≠ Fin.last (r + 1) := Fin.ne_of_val_ne (by dsimp; omega)
      simp only [f', hne, ↓reduceIte]
    rw [hmid]
    have hsum_eq : ∑ i : Fin r,
          (w i.succ.castSucc - w i.castSucc.castSucc) * f i.succ.castSucc.castSucc =
        ∑ i : Fin r,
          (w i.castSucc.succ - w i.castSucc.castSucc) * f i.castSucc.succ.castSucc := rfl
    have hlast_succ : (Fin.last r : Fin (r + 1)).succ = Fin.last (r + 1) := rfl
    rw [hsum_eq, hlast_succ]
    ring

private lemma sum_by_parts_fin {k : ℕ} (f : Fin (k + 1) → ℝ) (w : Fin k → ℝ)
    (hf0 : f 0 = 0) (hfk : f (Fin.last k) = 0) :
    ∑ j : Fin k, w j * (f j.castSucc - f j.succ) =
      ∑ m : Fin (k - 1), (w ⟨m.1 + 1, by omega⟩ - w ⟨m.1, by omega⟩) *
        f ⟨m.1 + 1, by omega⟩ := by
  cases k with
  | zero => simp
  | succ n =>
    rw [sum_by_parts_fin_succ n f w hf0 hfk]
    rfl

/-- Summation-by-parts identity for the discrete SV inner product against $\mathbf{H}\mathbf{u}$:
$$\sum_{j=1}^k h_j w_j (\mathbf{H}\mathbf{u})_j = -\sum_{m=1}^{k-1} \frac{2}{h_m + h_{m+1}}
(w_{m+1} - w_m)(u_{m+1} - u_m).$$ -/
theorem sum_cvWidth_mul_heatGenerator_mulVec {k : ℕ}
    {h : Fin k → ℝ} (hh : ∀ m : Fin k, h m ≠ 0) (w u : Fin k → ℝ) :
    ∑ j : Fin k, h j * w j * ((heatGeneratorMatrix h).mulVec u) j =
      -∑ m : Fin (k - 1),
        (2 / (h ⟨m.1, by omega⟩ + h ⟨m.1 + 1, by omega⟩)) *
          (w ⟨m.1 + 1, by omega⟩ - w ⟨m.1, by omega⟩) *
            (u ⟨m.1 + 1, by omega⟩ - u ⟨m.1, by omega⟩) := by
  have hterm : ∀ j : Fin k,
      h j * w j * ((heatGeneratorMatrix h).mulVec u) j =
        w j * (discreteHeatFlux h u j.castSucc - discreteHeatFlux h u j.succ) := by
    intro j
    rw [heatGeneratorMatrix_mulVec_apply hh u j]
    have hhj : h j ≠ 0 := hh j
    field_simp [hhj]
  simp_rw [hterm]
  rw [sum_by_parts_fin (discreteHeatFlux h u) w
    (discreteHeatFlux_zero h u) (discreteHeatFlux_last h u), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [discreteHeatFlux_interior h u m]
  ring

/-- Discrete Dirichlet energy identity for $\mathbf{H}$:
$$\sum_{j=1}^k h_j u_j (\mathbf{H}\mathbf{u})_j = -\sum_{m=1}^{k-1} \frac{2}{h_m + h_{m+1}}
(u_{m+1} - u_m)^2.$$ -/
theorem heatGenerator_dirichlet_energy {k : ℕ}
    {h : Fin k → ℝ} (hh : ∀ m : Fin k, h m ≠ 0) (u : Fin k → ℝ) :
    ∑ j : Fin k, h j * u j * ((heatGeneratorMatrix h).mulVec u) j =
      -∑ m : Fin (k - 1),
        (2 / (h ⟨m.1, by omega⟩ + h ⟨m.1 + 1, by omega⟩)) *
          (u ⟨m.1 + 1, by omega⟩ - u ⟨m.1, by omega⟩) ^ 2 := by
  rw [sum_cvWidth_mul_heatGenerator_mulVec hh u u]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ by ring

private lemma const_of_adj_eq {k : ℕ} (u : Fin k → ℝ)
    (hadj : ∀ m : Fin (k - 1), u ⟨m.1 + 1, by omega⟩ = u ⟨m.1, by omega⟩) :
    ∃ c : ℝ, u = fun _ ↦ c := by
  rcases eq_or_ne k 0 with rfl | hk
  · exact ⟨0, funext fun i ↦ Fin.elim0 i⟩
  · refine ⟨u ⟨0, Nat.pos_of_ne_zero hk⟩, funext fun j ↦ ?_⟩
    rcases j with ⟨jv, hjv⟩
    induction jv with
    | zero => rfl
    | succ m ih =>
      have hm : m < k := by omega
      calc u ⟨m + 1, hjv⟩ = u ⟨(⟨m, by omega⟩ : Fin (k - 1)).1 + 1, by omega⟩ := rfl
        _ = u ⟨m, hm⟩ := hadj ⟨m, by omega⟩
        _ = u ⟨0, Nat.pos_of_ne_zero hk⟩ := ih hm

/-- Nullspace characterization of $\mathbf{H}$ (`\label{th:nullspace of H}`, `main.tex:797-844`):
for positive control-volume widths $h_m > 0$, $\mathbf{H}\mathbf{u} = 0$ if and only if
$\mathbf{u}$ is constant. -/
theorem ker_heatGenerator_eq_const {k : ℕ} {h : Fin k → ℝ} (hh : ∀ m : Fin k, 0 < h m)
    (u : Fin k → ℝ) :
    (heatGeneratorMatrix h).mulVec u = 0 ↔ ∃ c : ℝ, u = fun _ ↦ c := by
  constructor
  · intro hHu
    have henergy := heatGenerator_dirichlet_energy (fun m ↦ (hh m).ne') u
    have hzero : ∑ j : Fin k, h j * u j * ((heatGeneratorMatrix h).mulVec u) j = 0 := by
      simp [hHu]
    rw [henergy, neg_eq_zero] at hzero
    have hnonneg : ∀ m ∈ (Finset.univ : Finset (Fin (k - 1))),
        0 ≤ (2 / (h ⟨m.1, by omega⟩ + h ⟨m.1 + 1, by omega⟩)) *
          (u ⟨m.1 + 1, by omega⟩ - u ⟨m.1, by omega⟩) ^ 2 := by
      intro m _
      exact mul_nonneg
        (div_nonneg zero_le_two (add_nonneg (hh _).le (hh _).le))
        (sq_nonneg _)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero
    refine const_of_adj_eq u fun m ↦ ?_
    have hm0 := hall m (Finset.mem_univ m)
    have hden : 0 < h ⟨m.1, by omega⟩ + h ⟨m.1 + 1, by omega⟩ := add_pos (hh _) (hh _)
    have hcoeff : 2 / (h ⟨m.1, by omega⟩ + h ⟨m.1 + 1, by omega⟩) ≠ 0 := by positivity
    have hsq : (u ⟨m.1 + 1, by omega⟩ - u ⟨m.1, by omega⟩) ^ 2 = 0 :=
      (mul_eq_zero.mp hm0).resolve_left hcoeff
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro ⟨c, rfl⟩
    ext j
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hrow := heatGeneratorMatrix_isFilterGenerator h j
    calc ∑ l : Fin k, heatGeneratorMatrix h j l * c
        = (∑ l : Fin k, heatGeneratorMatrix h j l) * c := by rw [Finset.sum_mul]
      _ = 0 * c := by rw [hrow]
      _ = 0 := zero_mul c

private lemma hasDerivAt_le_secant_of_convexOn {U U' : ℝ → ℝ}
    (hU : ConvexOn ℝ Set.univ U) (hU' : ∀ x : ℝ, HasDerivAt U (U' x) x)
    (x y : ℝ) :
    U' x * (y - x) ≤ U y - U x := by
  have hd : HasDerivAt (fun t : ℝ ↦ U (x + t * (y - x))) (U' x * (y - x)) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ x + t * (y - x)) (1 * (y - x)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).mul_const (y - x)).const_add x
    have hc : HasDerivAt (fun t : ℝ ↦ U (x + t * (y - x)))
        (U' (x + 0 * (y - x)) * (1 * (y - x))) 0 :=
      (hU' (x + 0 * (y - x))).comp (0 : ℝ) hlin
    simpa [mul_comm] using hc
  have hsl : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (U (x + t * (y - x)) - U x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (U' x * (y - x))) := by
    have h0 : U (x + 0 * (y - x)) = U x := by simp
    simpa [h0, smul_eq_mul] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
        (nhdsWithin_mono 0 fun t ht ↦ ne_of_gt ht)
  refine le_of_tendsto hsl ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hconv := hU.2 (Set.mem_univ x) (Set.mem_univ y)
    (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
  have hx_eq : (1 - t) • x + t • y = x + t * (y - x) := by
    simp only [smul_eq_mul]; ring
  rw [hx_eq] at hconv
  have hdiff : U (x + t * (y - x)) - U x ≤ t * (U y - U x) := by
    simp only [smul_eq_mul] at hconv
    linarith
  calc t⁻¹ * (U (x + t * (y - x)) - U x)
      ≤ t⁻¹ * (t * (U y - U x)) :=
        mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr ht.1.le)
    _ = U y - U x := inv_mul_cancel_left₀ ht.1.ne' _

private lemma secant_le_hasDerivAt_of_convexOn {U U' : ℝ → ℝ}
    (hU : ConvexOn ℝ Set.univ U) (hU' : ∀ x : ℝ, HasDerivAt U (U' x) x)
    (x y : ℝ) :
    U y - U x ≤ U' y * (y - x) := by
  have hU_neg : ConvexOn ℝ Set.univ (fun t : ℝ ↦ U (-t)) := by
    refine ⟨convex_univ, fun a _ b _ c d hc hd hcd ↦ ?_⟩
    have hconv := hU.2 (Set.mem_univ (-a)) (Set.mem_univ (-b)) hc hd hcd
    simpa [smul_eq_mul, neg_add_rev, add_comm] using hconv
  have hU'_neg : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ U (-s)) (-U' (-t)) t := by
    intro t
    have hc : HasDerivAt (fun s : ℝ ↦ U (-s)) (U' (-t) * (-1)) t :=
      (hU' (-t)).comp t (hasDerivAt_neg t)
    simpa using hc
  have hbound := hasDerivAt_le_secant_of_convexOn hU_neg hU'_neg (-y) (-x)
  simp only [neg_neg] at hbound
  linarith

private lemma monotone_of_convexOn_hasDerivAt {U U' : ℝ → ℝ}
    (hU : ConvexOn ℝ Set.univ U) (hU' : ∀ x : ℝ, HasDerivAt U (U' x) x) :
    Monotone U' := by
  intro x y hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have h1 := hasDerivAt_le_secant_of_convexOn hU hU' x y
    have h2 := secant_le_hasDerivAt_of_convexOn hU hU' x y
    have hsub : 0 < y - x := sub_pos.mpr hlt
    nlinarith

private lemma strictMono_of_strictConvexOn_hasDerivAt {U U' : ℝ → ℝ}
    (hU : StrictConvexOn ℝ Set.univ U) (hU' : ∀ x : ℝ, HasDerivAt U (U' x) x) :
    StrictMono U' := by
  intro x y hxy
  let z := (x + y) / 2
  have h1 := hasDerivAt_le_secant_of_convexOn hU.convexOn hU' x z
  have h2 := secant_le_hasDerivAt_of_convexOn hU.convexOn hU' z y
  have hstrict := hU.2 (Set.mem_univ x) (Set.mem_univ y) hxy.ne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hz_eq : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = z := by
    dsimp [z]; ring
  rw [hz_eq, smul_eq_mul, smul_eq_mul] at hstrict
  have hzx : z - x = (y - x) / 2 := by dsimp [z]; ring
  have hyz : y - z = (y - x) / 2 := by dsimp [z]; ring
  rw [hzx] at h1
  rw [hyz] at h2
  have hpos : 0 < (y - x) / 2 := by linarith
  have hprod : 0 < (U' y - U' x) * ((y - x) / 2) := by linarith
  exact sub_pos.mp (pos_of_mul_pos_left hprod hpos.le)

/-- Entropy dissipation of $\mathbf{H}\mathbf{u}_i$ for a convex differentiable entropy
$U : \mathbb{R} \to \mathbb{R}$ (`main.tex:847-853`):
$\left\langle \frac{dU}{du}, \mathbf{H}\mathbf{u}_i \right\rangle_{S_i} \le 0$. -/
theorem svDiscreteInner_deriv_heatGenerator_le_zero {k : ℕ}
    {h : Fin k → ℝ} (hh : ∀ m : Fin k, 0 < h m)
    {U U' : ℝ → ℝ} (hU : ConvexOn ℝ Set.univ U)
    (hU' : ∀ x : ℝ, HasDerivAt U (U' x) x) (u : Fin k → ℝ) :
    svDiscreteInner h (fun x ↦ ((heatGeneratorMatrix h).mulVec u) x)
      (fun x ↦ U' (u x)) (fun j ↦ j) ≤ 0 := by
  rw [svDiscreteInner_def, sum_cvWidth_mul_heatGenerator_mulVec (fun m ↦ (hh m).ne')]
  rw [neg_nonpos]
  refine Finset.sum_nonneg fun m _ ↦ ?_
  have hmono : Monotone U' := monotone_of_convexOn_hasDerivAt hU hU'
  have hcoeff : 0 ≤ 2 / (h ⟨m.1, by omega⟩ + h ⟨m.1 + 1, by omega⟩) :=
    div_nonneg zero_le_two (add_nonneg (hh _).le (hh _).le)
  have hprod : 0 ≤ (U' (u ⟨m.1 + 1, by omega⟩) - U' (u ⟨m.1, by omega⟩)) *
      (u ⟨m.1 + 1, by omega⟩ - u ⟨m.1, by omega⟩) := by
    rcases le_total (u ⟨m.1, by omega⟩) (u ⟨m.1 + 1, by omega⟩) with hle | hge
    · exact mul_nonneg (sub_nonneg.mpr (hmono hle)) (sub_nonneg.mpr hle)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmono hge)) (sub_nonpos.mpr hge)
  rw [mul_assoc]
  exact mul_nonneg hcoeff hprod

/-- Strict entropy dissipation of $\mathbf{H}\mathbf{u}_i$ for a strictly convex differentiable
entropy $U : \mathbb{R} \to \mathbb{R}$ and non-constant state $\mathbf{u}$ (`main.tex:847-851`):
$\left\langle \frac{dU}{du}, \mathbf{H}\mathbf{u}_i \right\rangle_{S_i} < 0$. -/
theorem svDiscreteInner_deriv_heatGenerator_lt_zero {k : ℕ}
    {h : Fin k → ℝ} (hh : ∀ m : Fin k, 0 < h m)
    {U U' : ℝ → ℝ} (hU : StrictConvexOn ℝ Set.univ U)
    (hU' : ∀ x : ℝ, HasDerivAt U (U' x) x)
    {u : Fin k → ℝ} (hnonconst : ¬∃ c : ℝ, u = fun _ ↦ c) :
    svDiscreteInner h (fun x ↦ ((heatGeneratorMatrix h).mulVec u) x)
      (fun x ↦ U' (u x)) (fun j ↦ j) < 0 := by
  rw [svDiscreteInner_def, sum_cvWidth_mul_heatGenerator_mulVec (fun m ↦ (hh m).ne')]
  rw [neg_lt_zero]
  have hsmono : StrictMono U' := strictMono_of_strictConvexOn_hasDerivAt hU hU'
  have hnonneg : ∀ m ∈ (Finset.univ : Finset (Fin (k - 1))),
      0 ≤ (2 / (h ⟨m.1, by omega⟩ + h ⟨m.1 + 1, by omega⟩)) *
        (U' (u ⟨m.1 + 1, by omega⟩) - U' (u ⟨m.1, by omega⟩)) *
          (u ⟨m.1 + 1, by omega⟩ - u ⟨m.1, by omega⟩) := by
    intro m _
    have hcoeff : 0 ≤ 2 / (h ⟨m.1, by omega⟩ + h ⟨m.1 + 1, by omega⟩) :=
      div_nonneg zero_le_two (add_nonneg (hh _).le (hh _).le)
    have hprod : 0 ≤ (U' (u ⟨m.1 + 1, by omega⟩) - U' (u ⟨m.1, by omega⟩)) *
        (u ⟨m.1 + 1, by omega⟩ - u ⟨m.1, by omega⟩) := by
      rcases le_total (u ⟨m.1, by omega⟩) (u ⟨m.1 + 1, by omega⟩) with hle | hge
      · exact mul_nonneg (sub_nonneg.mpr (hsmono.monotone hle)) (sub_nonneg.mpr hle)
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (hsmono.monotone hge)) (sub_nonpos.mpr hge)
    rw [mul_assoc]
    exact mul_nonneg hcoeff hprod
  have hex : ∃ m : Fin (k - 1), u ⟨m.1 + 1, by omega⟩ ≠ u ⟨m.1, by omega⟩ := by
    by_contra hall
    push Not at hall
    exact hnonconst (const_of_adj_eq u hall)
  obtain ⟨m0, hm0⟩ := hex
  refine Finset.sum_pos' hnonneg ⟨m0, Finset.mem_univ m0, ?_⟩
  have hcoeff : 0 < 2 / (h ⟨m0.1, by omega⟩ + h ⟨m0.1 + 1, by omega⟩) :=
    div_pos zero_lt_two (add_pos (hh _) (hh _))
  have hprod : 0 < (U' (u ⟨m0.1 + 1, by omega⟩) - U' (u ⟨m0.1, by omega⟩)) *
      (u ⟨m0.1 + 1, by omega⟩ - u ⟨m0.1, by omega⟩) := by
    rcases lt_or_gt_of_ne hm0 with hlt | hgt
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hsmono hlt)) (sub_neg.mpr hlt)
    · exact mul_pos (sub_pos.mpr (hsmono hgt)) (sub_pos.mpr hgt)
  rw [mul_assoc]
  exact mul_pos hcoeff hprod

end NullspaceAndDissipation

/-! ### 3. Correction Size $\lambda^i$ and Stabilized Spectral-Volume Scheme -/

section StabilizedSV

/-- Entropy-dissipation correction size $\lambda^i_{\mathrm{ED}}$ enforcing the per-SV entropy
inequality (`\eqref{eq:lambda_ED}`, `main.tex:862-864`). -/
noncomputable def svCorrectionED (dU_dudt dU_v F_left F_right : ℝ) : ℝ :=
  max 0 (-((dU_dudt - (F_left - F_right)) / dU_v))

theorem svCorrectionED_nonneg (dU_dudt dU_v F_left F_right : ℝ) :
    0 ≤ svCorrectionED dU_dudt dU_v F_left F_right :=
  le_max_left _ _

/-- Left Riemann entropy-rate correction size $\lambda^i_{\mathrm{ER},l}$
(`\eqref{eq:lambda_ER}`, `main.tex:874-875`). -/
noncomputable def svCorrectionERLeft (sigma_left dU_v_prev dU_v : ℝ) : ℝ :=
  max 0 (sigma_left / (dU_v_prev + dU_v))

theorem svCorrectionERLeft_nonneg (sigma_left dU_v_prev dU_v : ℝ) :
    0 ≤ svCorrectionERLeft sigma_left dU_v_prev dU_v :=
  le_max_left _ _

/-- Right Riemann entropy-rate correction size $\lambda^i_{\mathrm{ER},r}$
(`\eqref{eq:lambda_ER}`, `main.tex:876-877`). -/
noncomputable def svCorrectionERRight (sigma_right dU_v dU_v_next : ℝ) : ℝ :=
  max 0 (sigma_right / (dU_v + dU_v_next))

theorem svCorrectionERRight_nonneg (sigma_right dU_v dU_v_next : ℝ) :
    0 ≤ svCorrectionERRight sigma_right dU_v dU_v_next :=
  le_max_left _ _

/-- Total unclipped correction size
$\lambda^i_{\mathrm{sum}} = \lambda^i_{\mathrm{ED}} + \lambda^i_{\mathrm{ER},l} +
\lambda^i_{\mathrm{ER},r}$ (`\eqref{eq:lambda_sum}`, `main.tex:882-884`). -/
def svCorrectionSum (lamED lamERl lamERr : ℝ) : ℝ :=
  lamED + lamERl + lamERr

/-- Clipped final correction size $\lambda^i = \min(\lambda_{\max}, \lambda^i_{\mathrm{sum}})$
(`\eqref{eq:lambda_final}`, `main.tex:887-889`). -/
def svCorrectionSize (lamMax lamSum : ℝ) : ℝ :=
  min lamMax lamSum

theorem svCorrectionSize_le_max (lamMax lamSum : ℝ) :
    svCorrectionSize lamMax lamSum ≤ lamMax :=
  min_le_left _ _

/-- Per-spectral-volume entropy inequality (`main.tex:867-869`): whenever
$\langle \frac{dU}{du}, \mathbf{v}_i \rangle_{S_i} < 0$ and $\lambda^i \ge \lambda^i_{\mathrm{ED}}$,
$$\left\langle \frac{dU}{du}, \frac{du}{dt} + \lambda^i \mathbf{v}_i \right\rangle_{S_i} \le
F^*_{i-1/2} - F^*_{i+1/2}.$$ -/
theorem adaptedSV_perSV_entropy_ineq {dU_dudt dU_v F_left F_right lam : ℝ}
    (hdUv : dU_v < 0) (hlam : svCorrectionED dU_dudt dU_v F_left F_right ≤ lam) :
    dU_dudt + lam * dU_v ≤ F_left - F_right := by
  have hge : -((dU_dudt - (F_left - F_right)) / dU_v) ≤ lam :=
    (le_max_right _ _).trans hlam
  have hmul : lam * dU_v ≤ (-((dU_dudt - (F_left - F_right)) / dU_v)) * dU_v :=
    mul_le_mul_of_nonpos_right hge hdUv.le
  have hcancel : (-((dU_dudt - (F_left - F_right)) / dU_v)) * dU_v =
      -(dU_dudt - (F_left - F_right)) := by
    rw [neg_mul, div_mul_cancel₀ _ hdUv.ne]
  linarith

/-- Global periodic entropy dissipation theorem for the stabilized spectral-volume scheme
(`main.tex:862-889`): when $\langle \frac{dU}{du}, \mathbf{v}_i \rangle_{S_i} < 0$,
$\sigma_{i+1/2} \le 0$, and $\lambda^i = \lambda^i_{\mathrm{sum}}$ (unclipped by $\lambda_{\max}$),
summing over all $N$ spectral volumes yields
$$\sum_{i=1}^N \left\langle \frac{dU}{du}, \frac{du}{dt} + \lambda^i \mathbf{v}_i
\right\rangle_{S_i} \le \sum_{i=1}^N \sigma_{i+1/2} \le 0.$$ -/
theorem adaptedSV_global_entropy_dissipation_le {N : ℕ} [NeZero N]
    {dU_dudt dU_v F_face sigma_face : Fin N → ℝ}
    (hdUv : ∀ i : Fin N, dU_v i < 0)
    (hsigma : ∀ i : Fin N, sigma_face i ≤ 0) :
    let lam : Fin N → ℝ := fun i ↦
      svCorrectionSum
        (svCorrectionED (dU_dudt i) (dU_v i) (F_face (periodicPrev i)) (F_face i))
        (svCorrectionERLeft (sigma_face (periodicPrev i)) (dU_v (periodicPrev i)) (dU_v i))
        (svCorrectionERRight (sigma_face i) (dU_v i) (dU_v (periodicNext i)))
    (∑ i : Fin N, (dU_dudt i + lam i * dU_v i)) ≤ ∑ i : Fin N, sigma_face i ∧
      ∑ i : Fin N, sigma_face i ≤ 0 := by
  intro lam
  have hbij : Function.Bijective (periodicNext (N := N)) :=
    ⟨fun a b hab ↦ by
      calc a = periodicPrev (periodicNext a) := (periodicPrev_periodicNext a).symm
        _ = periodicPrev (periodicNext b) := congrArg periodicPrev hab
        _ = b := periodicPrev_periodicNext b,
     fun a ↦ ⟨periodicPrev a, periodicNext_periodicPrev a⟩⟩
  have hcell : ∀ i : Fin N,
      dU_dudt i + lam i * dU_v i ≤
        (F_face (periodicPrev i) - F_face i) +
          (sigma_face (periodicPrev i) / (dU_v (periodicPrev i) + dU_v i)) * dU_v i +
          (sigma_face i / (dU_v i + dU_v (periodicNext i))) * dU_v i := by
    intro i
    let lamED := svCorrectionED (dU_dudt i) (dU_v i) (F_face (periodicPrev i)) (F_face i)
    let lamERl := svCorrectionERLeft (sigma_face (periodicPrev i))
      (dU_v (periodicPrev i)) (dU_v i)
    let lamERr := svCorrectionERRight (sigma_face i) (dU_v i) (dU_v (periodicNext i))
    have hED : dU_dudt i + lamED * dU_v i ≤ F_face (periodicPrev i) - F_face i :=
      adaptedSV_perSV_entropy_ineq (hdUv i) le_rfl
    have hERl : lamERl * dU_v i ≤
        (sigma_face (periodicPrev i) / (dU_v (periodicPrev i) + dU_v i)) * dU_v i :=
      mul_le_mul_of_nonpos_right (le_max_right _ _) (hdUv i).le
    have hERr : lamERr * dU_v i ≤
        (sigma_face i / (dU_v i + dU_v (periodicNext i))) * dU_v i :=
      mul_le_mul_of_nonpos_right (le_max_right _ _) (hdUv i).le
    have hsplit : dU_dudt i + lam i * dU_v i =
        (dU_dudt i + lamED * dU_v i) + lamERl * dU_v i + lamERr * dU_v i := by
      dsimp only [lam, svCorrectionSum]
      ring
    linarith
  have hflux_zero : ∑ i : Fin N, (F_face (periodicPrev i) - F_face i) = 0 := by
    have hshift : ∑ i : Fin N, F_face (periodicPrev i) =
        ∑ i : Fin N, F_face (periodicPrev (periodicNext i)) :=
      (Fintype.sum_bijective periodicNext hbij
        (fun i ↦ F_face (periodicPrev (periodicNext i)))
        (fun i ↦ F_face (periodicPrev i)) (fun _ ↦ rfl)).symm
    rw [Finset.sum_sub_distrib, hshift]
    simp_rw [periodicPrev_periodicNext]
    exact sub_self _
  have hface_pair : ∑ i : Fin N,
      ((sigma_face (periodicPrev i) / (dU_v (periodicPrev i) + dU_v i)) * dU_v i +
        (sigma_face i / (dU_v i + dU_v (periodicNext i))) * dU_v i) =
      ∑ i : Fin N, sigma_face i := by
    rw [Finset.sum_add_distrib]
    have hshift : ∑ i : Fin N,
          (sigma_face (periodicPrev i) / (dU_v (periodicPrev i) + dU_v i)) * dU_v i =
        ∑ i : Fin N,
          (sigma_face (periodicPrev (periodicNext i)) /
            (dU_v (periodicPrev (periodicNext i)) + dU_v (periodicNext i))) *
            dU_v (periodicNext i) :=
      (Fintype.sum_bijective periodicNext hbij _ _ (fun _ ↦ rfl)).symm
    rw [hshift, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [periodicPrev_periodicNext]
    have hden : dU_v i + dU_v (periodicNext i) ≠ 0 := by
      linarith [hdUv i, hdUv (periodicNext i)]
    calc (sigma_face i / (dU_v i + dU_v (periodicNext i))) * dU_v (periodicNext i) +
          (sigma_face i / (dU_v i + dU_v (periodicNext i))) * dU_v i
        = sigma_face i * ((dU_v i + dU_v (periodicNext i)) /
            (dU_v i + dU_v (periodicNext i))) := by ring
      _ = sigma_face i := by rw [div_self hden, mul_one]
  refine ⟨?_, Finset.sum_nonpos fun i _ ↦ hsigma i⟩
  calc ∑ i : Fin N, (dU_dudt i + lam i * dU_v i)
      ≤ ∑ i : Fin N,
          ((F_face (periodicPrev i) - F_face i) +
            (sigma_face (periodicPrev i) / (dU_v (periodicPrev i) + dU_v i)) * dU_v i +
            (sigma_face i / (dU_v i + dU_v (periodicNext i))) * dU_v i) :=
        Finset.sum_le_sum fun i _ ↦ hcell i
    _ = (∑ i : Fin N, (F_face (periodicPrev i) - F_face i)) +
          ∑ i : Fin N,
            ((sigma_face (periodicPrev i) / (dU_v (periodicPrev i) + dU_v i)) * dU_v i +
              (sigma_face i / (dU_v i + dU_v (periodicNext i))) * dU_v i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i : Fin N, sigma_face i := by rw [hflux_zero, zero_add, hface_pair]

/-- Semidiscrete spatial operator of the stabilized spectral-volume scheme
(`\eqref{eq:922}`, `main.tex:920-927`):
$$\bar{u}_{i,j}' = D_{i,j}(\bar{\mathbf{u}}) + \lambda^i (\mathbf{H}\bar{\mathbf{u}}_i)_j.$$ -/
noncomputable def adaptedSVSemiDiscreteOp {N k : ℕ} [NeZero N]
    (h : Fin k → ℝ) (reconstruct : (Fin k → ℝ) → Fin (k + 1) → ℝ)
    (f : ℝ → ℝ) (cMax : ℝ) (lam : (Fin N → Fin k → ℝ) → Fin N → ℝ)
    (uBar : Fin N → Fin k → ℝ) (i : Fin N) (j : Fin k) : ℝ :=
  svSemiDiscreteOp h reconstruct f cMax uBar i j +
    lam uBar i * ((heatGeneratorMatrix h).mulVec (uBar i)) j

/-- Adapted explicit Euler step (`\eqref{eq:922}`, `main.tex:905-928`):
$$\bar{u}^{n+1}_{i,j} = \bar{u}^n_{i,j} - \frac{\Delta t}{h_j}(f^{*,n}_{i,j+1/2} -
f^{*,n}_{i,j-1/2}) + \Delta t \lambda^i v_{i,j}$$
with $\mathbf{v}_i = \mathbf{H}\bar{\mathbf{u}}^n_i$. -/
noncomputable def adaptedEulerStep {N k : ℕ} [NeZero N]
    (h : Fin k → ℝ) (reconstruct : (Fin k → ℝ) → Fin (k + 1) → ℝ)
    (f : ℝ → ℝ) (cMax : ℝ) (lam : (Fin N → Fin k → ℝ) → Fin N → ℝ)
    (dt : ℝ) (uBar : Fin N → Fin k → ℝ) : Fin N → Fin k → ℝ :=
  uBar + dt • adaptedSVSemiDiscreteOp h reconstruct f cMax lam uBar

/-- One 3-stage, 3rd-order Shu–Osher RK3 step of the stabilized spectral-volume scheme
(`main.tex:948-955`). -/
noncomputable def adaptedSVRK3Step {N k : ℕ} [NeZero N]
    (h : Fin k → ℝ) (reconstruct : (Fin k → ℝ) → Fin (k + 1) → ℝ)
    (f : ℝ → ℝ) (cMax : ℝ) (lam : (Fin N → Fin k → ℝ) → Fin N → ℝ)
    (dt : ℝ) (uBar : Fin N → Fin k → ℝ) : Fin N → Fin k → ℝ :=
  svRK3Step (adaptedSVSemiDiscreteOp h reconstruct f cMax lam) dt uBar

/-- Exact global mass conservation of the stabilized spectral-volume semidiscrete operator on a
periodic domain:
$$\sum_{i=1}^N \sum_{j=1}^k h_j \left(D_{i,j}(\bar{\mathbf{u}}) + \lambda^i
(\mathbf{H}\bar{\mathbf{u}}_i)_j\right) = 0.$$ -/
theorem sum_adaptedSVSemiDiscreteOp_periodic_eq_zero {N k : ℕ} [NeZero N] (hk : 1 ≤ k)
    {h : Fin k → ℝ} (hh : ∀ j : Fin k, h j ≠ 0)
    (reconstruct : (Fin k → ℝ) → Fin (k + 1) → ℝ)
    (f : ℝ → ℝ) (cMax : ℝ) (lam : (Fin N → Fin k → ℝ) → Fin N → ℝ)
    (uBar : Fin N → Fin k → ℝ) :
    ∑ i : Fin N, ∑ j : Fin k,
      h j * adaptedSVSemiDiscreteOp h reconstruct f cMax lam uBar i j = 0 := by
  have hH_zero : ∀ i : Fin N,
      ∑ j : Fin k, h j * ((heatGeneratorMatrix h).mulVec (uBar i)) j = 0 := by
    intro i
    have hcons := (heatGeneratorMatrix_isConservativeFilterGenerator hh).2
    simp only [Matrix.mulVec, dotProduct]
    calc ∑ j : Fin k, h j * ∑ l : Fin k, heatGeneratorMatrix h j l * uBar i l
        = ∑ j : Fin k, ∑ l : Fin k, (h j * heatGeneratorMatrix h j l) * uBar i l := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ = ∑ l : Fin k, (∑ j : Fin k, h j * heatGeneratorMatrix h j l) * uBar i l := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_mul]
      _ = 0 := by
          simp_rw [hcons, zero_mul, Finset.sum_const_zero]
  have hSV := sum_svSemiDiscreteOp_periodic_eq_zero hk hh reconstruct f cMax uBar
  simp only [smul_eq_mul] at hSV
  calc ∑ i : Fin N, ∑ j : Fin k,
        h j * adaptedSVSemiDiscreteOp h reconstruct f cMax lam uBar i j
      = (∑ i : Fin N, ∑ j : Fin k, h j * svSemiDiscreteOp h reconstruct f cMax uBar i j) +
          ∑ i : Fin N, lam uBar i *
            ∑ j : Fin k, h j * ((heatGeneratorMatrix h).mulVec (uBar i)) j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [adaptedSVSemiDiscreteOp]
        ring
    _ = 0 := by
        rw [hSV, zero_add]
        simp_rw [hH_zero, mul_zero, Finset.sum_const_zero]

/-- Concrete intended-domain non-vacuity witness on $N = 2$ spectral volumes with $k = 2$ control
volumes of unit width $h_0 = h_1 = 1$, strictly convex quadratic entropy $U(u) = \frac{1}{2}u^2$,
and non-constant state $\bar{\mathbf{u}}_0 = (1, 0)$, $\bar{\mathbf{u}}_1 = (0, 1)$:
both the discrete inner product $\langle dU/du, \mathbf{H}\bar{\mathbf{u}}_i \rangle_{S_i} < 0$
and the global periodic entropy dissipation bound hold non-trivially. -/
theorem stabilizedSV_nonvacuity_witness :
    let h : Fin 2 → ℝ := fun _ ↦ 1
    let u0 : Fin 2 → ℝ := ![1, 0]
    let U' : ℝ → ℝ := fun x ↦ x
    svDiscreteInner h (fun j ↦ ((heatGeneratorMatrix h).mulVec u0) j)
      (fun j ↦ U' (u0 j)) (fun j ↦ j) < 0 ∧
      0 < svCorrectionED 1 (-1) 0 0 := by
  dsimp only
  have hnonconst : ¬∃ c : ℝ, (![1, 0] : Fin 2 → ℝ) = fun _ ↦ c := by
    rintro ⟨c, hc⟩
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp at h0 h1
    linarith
  have hU_sconv : StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2 / 2) := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hsq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
    have ha_eq : a = 1 - b := by linarith
    subst ha_eq
    have hid : ((1 - b) * x + b * y) ^ 2 / 2 -
        ((1 - b) * (x ^ 2 / 2) + b * (y ^ 2 / 2)) =
        -(1 - b) * b * (x - y) ^ 2 / 2 := by ring
    nlinarith [mul_pos ha hb]
  have hdiss := svDiscreteInner_deriv_heatGenerator_lt_zero
    (h := fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
    (U := fun x ↦ x ^ 2 / 2) (U' := fun x ↦ x)
    hU_sconv
    (fun x ↦ by
      simpa using (hasDerivAt_pow 2 x).div_const 2)
    hnonconst
  refine ⟨hdiss, ?_⟩
  simp [svCorrectionED]

end StabilizedSV

end Papers.arxiv_2502_07055
