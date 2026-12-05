module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Kuang, Alexis Montoison, Vishwas Rao,
   François Pacaud, Mihai Anitescu, "Recovering sparse DFT from missing signals via interior
   point method on GPU", arXiv:2502.04217 (v1), https://arxiv.org/abs/2502.04217v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2502_04217.CentralPathSpeed
public import Papers.arxiv_2502_04217.KKTPreconditioner

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Asymptotic Limit and Eigenvalue Structure of the Preconditioned KKT Matrix

This module formalizes the diagonal scaling speeds of $\Sigma_1$, $\Sigma_2$, $\Lambda_1$, and
$\Sigma_1 \Sigma_2$, the $O(\mu)$ convergence of $\Lambda_1 D^{-1}$ and $\Lambda_2 D^{-1}$, the
blockwise asymptotic limit of the preconditioned condensed KKT matrix $P^{-1} K$ as $\mu \to 0$,
and the active Gram matrix $Q^\star$ together with the characteristic polynomial, algebraic
multiplicity of the unit eigenvalue, and spectrum of the limiting preconditioned operator from
Wei Kuang, Alexis Montoison, Vishwas Rao, François Pacaud, and Mihai Anitescu, *Recovering sparse
DFT from missing signals via interior point method on GPU* (`arXiv:2502.04217v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_04217.centralPath_sigma_lambda_scaling_bounds`,
  `Papers.arxiv_2502_04217.centralPath_sigma_mul_scaling_bounds`: uniform two-sided $\Theta(\mu)$,
  $\Theta(1/\mu)$, $\Theta(1)$, and $\Theta(1/\mu^2)$ diagonal matrix scaling bounds for
  $\Sigma_1$, $\Sigma_2$, $\Lambda_1$, and $\Sigma_1 \Sigma_2$ along central-path iterates.
* `Papers.arxiv_2502_04217.activeIndVec`, `Papers.arxiv_2502_04217.signedActiveIndVec`,
  `Papers.arxiv_2502_04217.centralPath_precondDiag_error_bounds`,
  `Papers.arxiv_2502_04217.tendsto_lambdaOne_mul_precondDiagD_inv`,
  `Papers.arxiv_2502_04217.tendsto_lambdaTwo_mul_precondDiagD_inv`,
  `Papers.arxiv_2502_04217.tendsto_sqrt_lambdaOne_mul_precondDiagD_inv`,
  `Papers.arxiv_2502_04217.tendsto_precondDiag_entries_on_signVarSets`: indicator and signed
  indicator vectors on $(\mathcal{I}_+, \mathcal{I}_-, \mathcal{I}_0)$, quantitative $O(\mu)$ and
  $O(\sqrt{\mu})$ diagonal error bounds, and filter convergence of $\Lambda_1 D^{-1}$ and
  $\Lambda_2 D^{-1}$ as $\mu \to 0$.
* `Papers.arxiv_2502_04217.limitPrecondBlock11`, `Papers.arxiv_2502_04217.limitPrecondBlock21`,
  `Papers.arxiv_2502_04217.limitPrecondMatrix`,
  `Papers.arxiv_2502_04217.limitPrecondBlock11_entries`,
  `Papers.arxiv_2502_04217.limitPrecondBlock21_entries`,
  `Papers.arxiv_2502_04217.centralPath_precondKKT_entry_error_bound`,
  `Papers.arxiv_2502_04217.tendsto_precondKKT_blocks`,
  `Papers.arxiv_2502_04217.tendsto_precondKKTMatrix`: limiting $(1, 1)$ and $(2, 1)$ blocks,
  exact 9-cell $(\mathcal{I}_+, \mathcal{I}_-, \mathcal{I}_0) \times
  (\mathcal{I}_+, \mathcal{I}_-, \mathcal{I}_0)$ subblock formulas, uniform $O(\mu)$ entrywise
  approximation, and convergence of $P^{-1} K$ as $\mu \to 0$.
* `Papers.arxiv_2502_04217.activeGramMatrix`,
  `Papers.arxiv_2502_04217.posDef_activeGramMatrix`,
  `Papers.arxiv_2502_04217.charpoly_limitPrecondBlock11`,
  `Papers.arxiv_2502_04217.charpoly_limitPrecondMatrix`,
  `Papers.arxiv_2502_04217.rootMultiplicity_one_limitPrecondMatrix`,
  `Papers.arxiv_2502_04217.two_mul_sub_card_le_rootMultiplicity_one_limitPrecondMatrix`,
  `Papers.arxiv_2502_04217.rootMultiplicity_one_limitPrecondMatrix_eq_iff`,
  `Papers.arxiv_2502_04217.spectrum_limitPrecondMatrix_eq`,
  `Papers.arxiv_2502_04217.errata_sec35_rootMultiplicity_one_counterexample`,
  `Papers.arxiv_2502_04217.errata_sec34_kktNewtonRHS_r6_counterexample`: active Gram matrix
  $Q^\star$, characteristic polynomial factorization $\chi_{L}(X) = \chi_{Q^\star}(X) (X - 1)^{2n -
  \ell}$, algebraic multiplicity of eigenvalue $1$, spectral decomposition $\mathrm{spec}(L) = \{1\}
  \cup \mathrm{spec}(Q^\star)$, and sparse-DFT multiplicity and $r_6$-residual witnesses.

## Source correspondence

* Section 3.5, Corollary 3.7 (`\label{prop:convergencespeed}`, lines 833–846) and Eq. (3.44)
  (lines 990–994): `centralPath_sigma_lambda_scaling_bounds`,
  `centralPath_sigma_mul_scaling_bounds`.
* Section 3.5, Proposition 3.11 (`\label{prop:limitprecond}`, Eqs. (3.43a)–(3.43b),
  lines 962–1003): `activeIndVec`, `signedActiveIndVec`, `centralPath_precondDiag_error_bounds`,
  `tendsto_lambdaOne_mul_precondDiagD_inv`, `tendsto_lambdaTwo_mul_precondDiagD_inv`,
  `tendsto_precondDiag_entries_on_signVarSets`, `limitPrecondBlock11`, `limitPrecondBlock21`,
  `limitPrecondMatrix`, `limitPrecondBlock11_entries`, `limitPrecondBlock21_entries`,
  `centralPath_precondKKT_entry_error_bound`, `tendsto_precondKKT_blocks`,
  `tendsto_precondKKTMatrix`.
* Section 3.5, Eq. (3.45) and eigenvalue multiplicity / spectral structure of the limiting
  preconditioned operator (lines 1005–1018, 1042–1043): `activeGramMatrix`,
  `activeGramMatrix_apply`, `isSymm_activeGramMatrix`, `isHermitian_activeGramMatrix`,
  `posDef_activeGramMatrix`, `charpoly_limitPrecondBlock11`, `charpoly_limitPrecondMatrix`,
  `rootMultiplicity_one_limitPrecondMatrix`,
  `two_mul_sub_card_le_rootMultiplicity_one_limitPrecondMatrix`,
  `rootMultiplicity_one_limitPrecondMatrix_eq_iff`, `spectrum_limitPrecondMatrix_eq`.

## Formalization Notes

* In `arXiv:2502.04217v1`, Corollary 3.7 (line 837) and Proposition 3.11 (line 966) inherit the
  phrasing "full row rank" for the active submatrix $N_{\mathcal{A}}$ from Proposition 3.4 and
  Proposition 3.6; as documented in `KKTWellPosedness.lean` and `CentralPathSpeed.lean`
  (`errata_prop34_observedSubmatrix_four_fullRowRank`,
  `errata_def35_swapped_signs_counterexample`), the theorems here assume full column rank
  `Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin` and the repaired
  centrality predicate `SatisfiesCentrality`.
* In Section 3.4 (line 706), the sixth Newton right-hand side is written $r_6 = z + \beta - s_2$
  instead of $z - \beta - s_2$; `errata_sec34_kktNewtonRHS_r6_counterexample` exhibits a strictly
  complementary KKT solution on `observedSubmatrix 4 (by decide) {3}` where $z^\star - \beta^\star -
  s_2^\star = 0$ while $z^\star + \beta^\star - s_2^\star \neq 0$.
* In Section 3.5 (lines 1006–1008), the prose states that eigenvalue $1$ has multiplicity
  $2n - \ell$ where $\ell = |\mathcal{A}|$. Because the limiting operator factors with
  characteristic polynomial $\chi_{Q^\star}(X) (X - 1)^{2n - \ell}$
  (`charpoly_limitPrecondMatrix`), the algebraic multiplicity of $1$ is
  $\mathrm{mult}_1(\chi_{Q^\star}) + (2n - \ell)$ (`rootMultiplicity_one_limitPrecondMatrix`),
  so $2n - \ell$ is always a lower bound
  (`two_mul_sub_card_le_rootMultiplicity_one_limitPrecondMatrix`) and equals the exact
  multiplicity if and only if $1 \notin \mathrm{spec}(Q^\star)$
  (`rootMultiplicity_one_limitPrecondMatrix_eq_iff`). On the 4-point missing-signal DFT submatrix
  `observedSubmatrix 4 (by decide) {3}`, the strictly complementary KKT solution
  $\boldsymbol{\beta}^\star = [0, 0, 1, 0]^\top$ ($\ell = 1$, full-column-rank $N_{\mathcal{A}}$)
  has $Q^\star = [1]$, giving multiplicity $8$ rather than $2n - \ell = 7$
  (`errata_sec35_rootMultiplicity_one_counterexample`).
-/

public section

open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2502_04217

/-! ### Part 1: Diagonal Matrix Scaling Bounds for $\Sigma_1, \Sigma_2, \Lambda_1$, and
$\Sigma_1 \Sigma_2$ -/

/-- Diagonal entry of the product $\Sigma_1 \Sigma_2$ at index `i`. -/
@[simp, grind =]
theorem sigmaDiag_mul_sigmaDiag_apply_same {n : ℕ} (s₁ ν₁ s₂ ν₂ : Fin n → ℝ) (i : Fin n) :
    (sigmaDiag s₁ ν₁ * sigmaDiag s₂ ν₂) i i = (ν₁ i / s₁ i) * (ν₂ i / s₂ i) := by
  rw [sigmaDiag_def, sigmaDiag_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]

/-- Off-diagonal entries of the product $\Sigma_1 \Sigma_2$ vanish. -/
theorem sigmaDiag_mul_sigmaDiag_apply_of_ne {n : ℕ} (s₁ ν₁ s₂ ν₂ : Fin n → ℝ)
    {i j : Fin n} (hij : i ≠ j) :
    (sigmaDiag s₁ ν₁ * sigmaDiag s₂ ν₂) i j = 0 := by
  rw [sigmaDiag_def, sigmaDiag_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_ne _ hij]

/-- Uniform two-sided $\Theta(\mu)$ and $\Theta(1/\mu)$ scaling bounds for the diagonal entries of
`sigmaDiag s₁ ν₁`, `sigmaDiag s₂ ν₂`, and `lambdaOneDiag s₁ ν₁ s₂ ν₂` across `posVarSet βStar`,
`negVarSet βStar`, `zeroVarSet βStar`, and all coordinates $i \in \mathrm{Fin}\, n$ along iterates
satisfying `SatisfiesCentrality`. -/
theorem centralPath_sigma_lambda_scaling_bounds {obs : Type*} [Fintype obs] {n : ℕ} [NeZero n]
    {Mperp : Matrix obs (Fin n) ℝ} {b : obs → ℝ} {lam C γ : ℝ}
    (hlam : 0 < lam) (hC : 0 < C) (hγ : γ ∈ Set.Ioo 0 1)
    {βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star : Fin n → ℝ}
    (hKKT : IsKKTSolution Mperp b lam βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star)
    (hSCS : HoldsSCS s₁Star s₂Star ν₁Star ν₂Star)
    (hRank : Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin) :
    ∃ (μBar d₁ d₂ : ℝ), 0 < μBar ∧ 0 < d₁ ∧ 0 < d₂ ∧ d₁ ≤ d₂ ∧
      ∀ (β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ),
        SatisfiesCentrality Mperp b lam C γ β z s₁ s₂ y₁ y₂ ν₁ ν₂ →
        dualityMeasure s₁ s₂ ν₁ ν₂ ≤ μBar →
        let μ := dualityMeasure s₁ s₂ ν₁ ν₂
        (∀ i ∈ posVarSet βStar,
          (d₁ * μ ≤ sigmaDiag s₁ ν₁ i i ∧ sigmaDiag s₁ ν₁ i i ≤ d₂ * μ) ∧
          (d₁ / μ ≤ sigmaDiag s₂ ν₂ i i ∧ sigmaDiag s₂ ν₂ i i ≤ d₂ / μ)) ∧
        (∀ i ∈ negVarSet βStar,
          (d₁ / μ ≤ sigmaDiag s₁ ν₁ i i ∧ sigmaDiag s₁ ν₁ i i ≤ d₂ / μ) ∧
          (d₁ * μ ≤ sigmaDiag s₂ ν₂ i i ∧ sigmaDiag s₂ ν₂ i i ≤ d₂ * μ)) ∧
        (∀ i ∈ zeroVarSet βStar,
          (d₁ / μ ≤ sigmaDiag s₁ ν₁ i i ∧ sigmaDiag s₁ ν₁ i i ≤ d₂ / μ) ∧
          (d₁ / μ ≤ sigmaDiag s₂ ν₂ i i ∧ sigmaDiag s₂ ν₂ i i ≤ d₂ / μ)) ∧
        (∀ i : Fin n,
          d₁ / μ ≤ lambdaOneDiag s₁ ν₁ s₂ ν₂ i i ∧
            lambdaOneDiag s₁ ν₁ s₂ ν₂ i i ≤ d₂ / μ) := by
  obtain ⟨μBar, d₁, d₂, hμBar, hd₁, hd₂, hd_le, hRat⟩ :=
    centralPath_ratio_scaling_bounds hlam hC hγ hKKT hSCS hRank
  refine ⟨μBar, d₁, d₂, hμBar, hd₁, hd₂, hd_le, ?_⟩
  intro β z s₁ s₂ y₁ y₂ ν₁ ν₂ hCent hμ_le
  obtain ⟨hPos, hNeg, hZero, hAll⟩ := hRat β z s₁ s₂ y₁ y₂ ν₁ ν₂ hCent hμ_le
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i ↦ ?_⟩
  · simpa only [sigmaDiag_apply_same] using hPos i hi
  · simpa only [sigmaDiag_apply_same] using hNeg i hi
  · simpa only [sigmaDiag_apply_same] using hZero i hi
  · simpa only [lambdaOneDiag_apply_same] using hAll i

private lemma mul_mixed_scaling_bounds {d₁ d₂ μ a b : ℝ}
    (hd₁ : 0 < d₁) (hμ : 0 < μ)
    (ha : d₁ * μ ≤ a ∧ a ≤ d₂ * μ) (hb : d₁ / μ ≤ b ∧ b ≤ d₂ / μ) :
    d₁ ^ 2 ≤ a * b ∧ a * b ≤ d₂ ^ 2 := by
  have ha_nn : 0 ≤ a := (mul_pos hd₁ hμ).le.trans ha.1
  have hb_nn : 0 ≤ b := (div_pos hd₁ hμ).le.trans hb.1
  have hL : (d₁ * μ) * (d₁ / μ) = d₁ ^ 2 := by field_simp [hμ.ne']
  have hU : (d₂ * μ) * (d₂ / μ) = d₂ ^ 2 := by field_simp [hμ.ne']
  exact ⟨hL ▸ mul_le_mul ha.1 hb.1 (div_pos hd₁ hμ).le ha_nn,
    hU ▸ mul_le_mul ha.2 hb.2 hb_nn (ha_nn.trans ha.2)⟩

private lemma mul_inv_scaling_bounds {d₁ d₂ μ a b : ℝ}
    (hd₁ : 0 < d₁) (hμ : 0 < μ)
    (ha : d₁ / μ ≤ a ∧ a ≤ d₂ / μ) (hb : d₁ / μ ≤ b ∧ b ≤ d₂ / μ) :
    d₁ ^ 2 / μ ^ 2 ≤ a * b ∧ a * b ≤ d₂ ^ 2 / μ ^ 2 := by
  have ha_nn : 0 ≤ a := (div_pos hd₁ hμ).le.trans ha.1
  have hb_nn : 0 ≤ b := (div_pos hd₁ hμ).le.trans hb.1
  have hL : (d₁ / μ) * (d₁ / μ) = d₁ ^ 2 / μ ^ 2 := by ring
  have hU : (d₂ / μ) * (d₂ / μ) = d₂ ^ 2 / μ ^ 2 := by ring
  exact ⟨hL ▸ mul_le_mul ha.1 hb.1 (div_pos hd₁ hμ).le ha_nn,
    hU ▸ mul_le_mul ha.2 hb.2 hb_nn (ha_nn.trans ha.2)⟩

/-- Uniform two-sided $\Theta(1)$ bounds on `posVarSet βStar` and `negVarSet βStar` and
$\Theta(1/\mu^2)$ bounds on `zeroVarSet βStar` for the diagonal product
`sigmaDiag s₁ ν₁ * sigmaDiag s₂ ν₂` along iterates satisfying `SatisfiesCentrality`. -/
theorem centralPath_sigma_mul_scaling_bounds {obs : Type*} [Fintype obs] {n : ℕ} [NeZero n]
    {Mperp : Matrix obs (Fin n) ℝ} {b : obs → ℝ} {lam C γ : ℝ}
    (hlam : 0 < lam) (hC : 0 < C) (hγ : γ ∈ Set.Ioo 0 1)
    {βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star : Fin n → ℝ}
    (hKKT : IsKKTSolution Mperp b lam βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star)
    (hSCS : HoldsSCS s₁Star s₂Star ν₁Star ν₂Star)
    (hRank : Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin) :
    ∃ (μBar p₁ p₂ : ℝ), 0 < μBar ∧ 0 < p₁ ∧ 0 < p₂ ∧ p₁ ≤ p₂ ∧
      ∀ (β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ),
        SatisfiesCentrality Mperp b lam C γ β z s₁ s₂ y₁ y₂ ν₁ ν₂ →
        dualityMeasure s₁ s₂ ν₁ ν₂ ≤ μBar →
        let μ := dualityMeasure s₁ s₂ ν₁ ν₂
        (∀ i ∈ posVarSet βStar,
          p₁ ≤ (sigmaDiag s₁ ν₁ * sigmaDiag s₂ ν₂) i i ∧
            (sigmaDiag s₁ ν₁ * sigmaDiag s₂ ν₂) i i ≤ p₂) ∧
        (∀ i ∈ negVarSet βStar,
          p₁ ≤ (sigmaDiag s₁ ν₁ * sigmaDiag s₂ ν₂) i i ∧
            (sigmaDiag s₁ ν₁ * sigmaDiag s₂ ν₂) i i ≤ p₂) ∧
        (∀ i ∈ zeroVarSet βStar,
          p₁ / μ ^ 2 ≤ (sigmaDiag s₁ ν₁ * sigmaDiag s₂ ν₂) i i ∧
            (sigmaDiag s₁ ν₁ * sigmaDiag s₂ ν₂) i i ≤ p₂ / μ ^ 2) := by
  obtain ⟨μBar, d₁, d₂, hμBar, hd₁, hd₂, hd_le, hSig⟩ :=
    centralPath_sigma_lambda_scaling_bounds hlam hC hγ hKKT hSCS hRank
  refine ⟨μBar, d₁ ^ 2, d₂ ^ 2, hμBar, sq_pos_of_pos hd₁, sq_pos_of_pos hd₂,
    pow_le_pow_left₀ hd₁.le hd_le 2, ?_⟩
  intro β z s₁ s₂ y₁ y₂ ν₁ ν₂ hCent hμ_le
  have hμ_pos : 0 < dualityMeasure s₁ s₂ ν₁ ν₂ := hCent.dualityMeasure_pos
  obtain ⟨hPos, hNeg, hZero, -⟩ := hSig β z s₁ s₂ y₁ y₂ ν₁ ν₂ hCent hμ_le
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := hPos i hi
    rw [sigmaDiag_apply_same] at h1 h2
    rw [sigmaDiag_mul_sigmaDiag_apply_same]
    exact mul_mixed_scaling_bounds hd₁ hμ_pos h1 h2
  · obtain ⟨h1, h2⟩ := hNeg i hi
    rw [sigmaDiag_apply_same] at h1 h2
    rw [sigmaDiag_mul_sigmaDiag_apply_same, mul_comm]
    exact mul_mixed_scaling_bounds hd₁ hμ_pos h2 h1
  · obtain ⟨h1, h2⟩ := hZero i hi
    rw [sigmaDiag_apply_same] at h1 h2
    rw [sigmaDiag_mul_sigmaDiag_apply_same]
    exact mul_inv_scaling_bounds hd₁ hμ_pos h1 h2

/-! ### Part 2: Limiting Diagonal Indicator Vectors and $O(\mu)$ Convergence of $\Lambda_1 D^{-1}$
and $\Lambda_2 D^{-1}$ -/

/-- Indicator vector of the active primal variable set $\mathcal{A} = \mathcal{I}_+ \cup
\mathcal{I}_-$, taking value $1$ on `activeVarSet βStar` and $0$ on `zeroVarSet βStar`. -/
noncomputable def activeIndVec {n : ℕ} (βStar : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if i ∈ activeVarSet βStar then 1 else 0

/-- Unfolding equation for `activeIndVec`. -/
theorem activeIndVec_def {n : ℕ} (βStar : Fin n → ℝ) :
    activeIndVec βStar = fun i ↦ if i ∈ activeVarSet βStar then 1 else 0 := by rfl

/-- Coordinatewise evaluation of `activeIndVec`. -/
@[simp, grind =]
theorem activeIndVec_apply {n : ℕ} (βStar : Fin n → ℝ) (i : Fin n) :
    activeIndVec βStar i = if i ∈ activeVarSet βStar then 1 else 0 := by rfl

/-- On `activeVarSet βStar`, `activeIndVec βStar` evaluates to $1$. -/
theorem activeIndVec_of_mem_activeVarSet {n : ℕ} {βStar : Fin n → ℝ} {i : Fin n}
    (hi : i ∈ activeVarSet βStar) : activeIndVec βStar i = 1 := by
  simp [hi]

/-- On `posVarSet βStar`, `activeIndVec βStar` evaluates to $1$. -/
theorem activeIndVec_of_mem_posVarSet {n : ℕ} {βStar : Fin n → ℝ} {i : Fin n}
    (hi : i ∈ posVarSet βStar) : activeIndVec βStar i = 1 := by
  apply activeIndVec_of_mem_activeVarSet
  rw [← posVarSet_union_negVarSet]
  exact Finset.mem_union_left _ hi

/-- On `negVarSet βStar`, `activeIndVec βStar` evaluates to $1$. -/
theorem activeIndVec_of_mem_negVarSet {n : ℕ} {βStar : Fin n → ℝ} {i : Fin n}
    (hi : i ∈ negVarSet βStar) : activeIndVec βStar i = 1 := by
  apply activeIndVec_of_mem_activeVarSet
  rw [← posVarSet_union_negVarSet]
  exact Finset.mem_union_right _ hi

/-- On `zeroVarSet βStar`, `activeIndVec βStar` evaluates to $0$. -/
theorem activeIndVec_of_mem_zeroVarSet {n : ℕ} {βStar : Fin n → ℝ} {i : Fin n}
    (hi : i ∈ zeroVarSet βStar) : activeIndVec βStar i = 0 := by
  have hna : i ∉ activeVarSet βStar := notMem_activeVarSet_iff.2 hi
  simp [hna]

/-- Signed indicator vector on the primal sign partition $(\mathcal{I}_+, \mathcal{I}_-,
\mathcal{I}_0)$, taking value $-1$ on `posVarSet βStar`, $1$ on `negVarSet βStar`, and $0$ on
`zeroVarSet βStar`. -/
noncomputable def signedActiveIndVec {n : ℕ} (βStar : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if i ∈ posVarSet βStar then -1 else if i ∈ negVarSet βStar then 1 else 0

/-- Unfolding equation for `signedActiveIndVec`. -/
theorem signedActiveIndVec_def {n : ℕ} (βStar : Fin n → ℝ) :
    signedActiveIndVec βStar =
      fun i ↦ if i ∈ posVarSet βStar then -1 else if i ∈ negVarSet βStar then 1 else 0 := by rfl

/-- Coordinatewise evaluation of `signedActiveIndVec`. -/
@[simp, grind =]
theorem signedActiveIndVec_apply {n : ℕ} (βStar : Fin n → ℝ) (i : Fin n) :
    signedActiveIndVec βStar i =
      if i ∈ posVarSet βStar then -1 else if i ∈ negVarSet βStar then 1 else 0 := by rfl

/-- On `posVarSet βStar`, `signedActiveIndVec βStar` evaluates to $-1$. -/
theorem signedActiveIndVec_of_mem_posVarSet {n : ℕ} {βStar : Fin n → ℝ} {i : Fin n}
    (hi : i ∈ posVarSet βStar) : signedActiveIndVec βStar i = -1 := by
  simp [hi]

/-- On `negVarSet βStar`, `signedActiveIndVec βStar` evaluates to $1$. -/
theorem signedActiveIndVec_of_mem_negVarSet {n : ℕ} {βStar : Fin n → ℝ} {i : Fin n}
    (hi : i ∈ negVarSet βStar) : signedActiveIndVec βStar i = 1 := by
  have hnot_pos : i ∉ posVarSet βStar :=
    Finset.disjoint_right.1 (signVarSets_disjoint βStar).1 hi
  simp [hnot_pos, hi]

/-- On `zeroVarSet βStar`, `signedActiveIndVec βStar` evaluates to $0$. -/
theorem signedActiveIndVec_of_mem_zeroVarSet {n : ℕ} {βStar : Fin n → ℝ} {i : Fin n}
    (hi : i ∈ zeroVarSet βStar) : signedActiveIndVec βStar i = 0 := by
  obtain ⟨-, hd13, hd23⟩ := signVarSets_disjoint βStar
  have hnot_pos : i ∉ posVarSet βStar := Finset.disjoint_right.1 hd13 hi
  have hnot_neg : i ∉ negVarSet βStar := Finset.disjoint_right.1 hd23 hi
  simp [hnot_pos, hnot_neg]

private lemma precond_ratio_error_mixed {d₁ d₂ μ a b : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (ha : d₁ * μ ≤ a ∧ a ≤ d₂ * μ) (hb : d₁ / μ ≤ b ∧ b ≤ d₂ / μ) :
    |(a + b) / (a + b + 4 * a * b) - 1| ≤ ((2 * d₂ + 4 * d₂ ^ 2) / d₁) * μ ∧
      |(a - b) / (a + b + 4 * a * b) - (-1)| ≤ ((2 * d₂ + 4 * d₂ ^ 2) / d₁) * μ := by
  have ha_pos : 0 < a := (mul_pos hd₁ hμ).trans_le ha.1
  have hb_pos : 0 < b := (div_pos hd₁ hμ).trans_le hb.1
  have hD_pos : 0 < a + b + 4 * a * b := by positivity
  have hab_le : a * b ≤ d₂ ^ 2 := (mul_mixed_scaling_bounds hd₁ hμ ha hb).2
  have ha_le_d₂ : a ≤ d₂ := ha.2.trans (mul_le_of_le_one_right hd₂.le hμ1)
  have hD_ge : d₁ / μ ≤ a + b + 4 * a * b := by linarith [hb.1, mul_pos ha_pos hb_pos]
  have hd₁_div_pos : 0 < d₁ / μ := div_pos hd₁ hμ
  have hdiff1 :
      (a + b) / (a + b + 4 * a * b) - 1 = -(4 * (a * b) / (a + b + 4 * a * b)) := by
    field_simp [hD_pos.ne']; ring
  have hdiff2 :
      (a - b) / (a + b + 4 * a * b) - (-1) = (2 * a + 4 * (a * b)) / (a + b + 4 * a * b) := by
    field_simp [hD_pos.ne']; ring
  have hbd1 : 4 * (a * b) / (a + b + 4 * a * b) ≤ ((2 * d₂ + 4 * d₂ ^ 2) / d₁) * μ := by
    calc 4 * (a * b) / (a + b + 4 * a * b)
        ≤ (2 * d₂ + 4 * d₂ ^ 2) / (a + b + 4 * a * b) :=
          div_le_div_of_nonneg_right (by linarith) hD_pos.le
      _ ≤ (2 * d₂ + 4 * d₂ ^ 2) / (d₁ / μ) :=
          div_le_div_of_nonneg_left (by positivity) hd₁_div_pos hD_ge
      _ = ((2 * d₂ + 4 * d₂ ^ 2) / d₁) * μ := by rw [div_div_eq_mul_div, div_mul_eq_mul_div]
  have hbd2 : (2 * a + 4 * (a * b)) / (a + b + 4 * a * b) ≤ ((2 * d₂ + 4 * d₂ ^ 2) / d₁) * μ := by
    calc (2 * a + 4 * (a * b)) / (a + b + 4 * a * b)
        ≤ (2 * d₂ + 4 * d₂ ^ 2) / (a + b + 4 * a * b) :=
          div_le_div_of_nonneg_right (by linarith) hD_pos.le
      _ ≤ (2 * d₂ + 4 * d₂ ^ 2) / (d₁ / μ) :=
          div_le_div_of_nonneg_left (by positivity) hd₁_div_pos hD_ge
      _ = ((2 * d₂ + 4 * d₂ ^ 2) / d₁) * μ := by rw [div_div_eq_mul_div, div_mul_eq_mul_div]
  refine ⟨?_, ?_⟩
  · rw [hdiff1, abs_neg, abs_of_nonneg (by positivity)]
    exact hbd1
  · rw [hdiff2, abs_of_nonneg (by positivity)]
    exact hbd2

private lemma precond_ratio_error_zero {d₁ d₂ μ a b : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hμ : 0 < μ)
    (ha : d₁ / μ ≤ a ∧ a ≤ d₂ / μ) (hb : d₁ / μ ≤ b ∧ b ≤ d₂ / μ) :
    |(a + b) / (a + b + 4 * a * b) - 0| ≤ (d₂ / (2 * d₁ ^ 2)) * μ ∧
      |(a - b) / (a + b + 4 * a * b) - 0| ≤ (d₂ / (2 * d₁ ^ 2)) * μ := by
  have ha_pos : 0 < a := (div_pos hd₁ hμ).trans_le ha.1
  have hb_pos : 0 < b := (div_pos hd₁ hμ).trans_le hb.1
  have hD_pos : 0 < a + b + 4 * a * b := by positivity
  have hab_ge : d₁ ^ 2 / μ ^ 2 ≤ a * b := (mul_inv_scaling_bounds hd₁ hμ ha hb).1
  have hD_ge : 4 * (d₁ ^ 2 / μ ^ 2) ≤ a + b + 4 * a * b := by linarith
  have hden_pos : 0 < 4 * (d₁ ^ 2 / μ ^ 2) := by positivity
  have hsum_le : a + b ≤ 2 * d₂ / μ := by rw [mul_div_assoc]; linarith [ha.2, hb.2]
  have hmain : (a + b) / (a + b + 4 * a * b) ≤ (d₂ / (2 * d₁ ^ 2)) * μ := by
    calc (a + b) / (a + b + 4 * a * b)
        ≤ (2 * d₂ / μ) / (a + b + 4 * a * b) :=
          div_le_div_of_nonneg_right hsum_le hD_pos.le
      _ ≤ (2 * d₂ / μ) / (4 * (d₁ ^ 2 / μ ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hD_ge
      _ = (d₂ / (2 * d₁ ^ 2)) * μ := by field_simp [hd₁.ne', hμ.ne']; ring
  refine ⟨?_, ?_⟩
  · rw [sub_zero, abs_of_nonneg (by positivity)]
    exact hmain
  · rw [sub_zero, abs_div, abs_of_pos hD_pos]
    have habs_diff : |a - b| ≤ a + b := abs_le.2 ⟨by linarith, by linarith⟩
    exact (div_le_div_of_nonneg_right habs_diff hD_pos.le).trans hmain

/-- Quantitative $O(\mu)$ and $O(\sqrt{\mu})$ diagonal convergence bounds for
`lambdaOneDiag s₁ ν₁ s₂ ν₂ * (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹`, its entrywise square root, and
`lambdaTwoDiag s₁ ν₁ s₂ ν₂ * (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹` toward `activeIndVec βStar` and
`signedActiveIndVec βStar` along central-path iterates. -/
theorem centralPath_precondDiag_error_bounds {obs : Type*} [Fintype obs] {n : ℕ} [NeZero n]
    {Mperp : Matrix obs (Fin n) ℝ} {b : obs → ℝ} {lam C γ : ℝ}
    (hlam : 0 < lam) (hC : 0 < C) (hγ : γ ∈ Set.Ioo 0 1)
    {βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star : Fin n → ℝ}
    (hKKT : IsKKTSolution Mperp b lam βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star)
    (hSCS : HoldsSCS s₁Star s₂Star ν₁Star ν₂Star)
    (hRank : Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin) :
    ∃ (μBar K_diag : ℝ), 0 < μBar ∧ 0 < K_diag ∧
      ∀ (β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ),
        SatisfiesCentrality Mperp b lam C γ β z s₁ s₂ y₁ y₂ ν₁ ν₂ →
        dualityMeasure s₁ s₂ ν₁ ν₂ ≤ μBar →
        let μ := dualityMeasure s₁ s₂ ν₁ ν₂
        ∀ i : Fin n,
          |(lambdaOneDiag s₁ ν₁ s₂ ν₂ * (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹) i i -
              activeIndVec βStar i| ≤ K_diag * μ ∧
          |(lambdaTwoDiag s₁ ν₁ s₂ ν₂ * (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹) i i -
              signedActiveIndVec βStar i| ≤ K_diag * μ ∧
          |Real.sqrt ((lambdaOneDiag s₁ ν₁ s₂ ν₂ * (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹) i i) -
              activeIndVec βStar i| ≤ K_diag * Real.sqrt μ := by
  obtain ⟨μBar₀, d₁, d₂, hμBar₀, hd₁, hd₂, -, hSig⟩ :=
    centralPath_sigma_lambda_scaling_bounds hlam hC hγ hKKT hSCS hRank
  let μBar : ℝ := min μBar₀ 1
  let K₀ : ℝ := max ((2 * d₂ + 4 * d₂ ^ 2) / d₁) (d₂ / (2 * d₁ ^ 2))
  let K_diag : ℝ := K₀ + 1
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hsqrt_K₀_le : Real.sqrt K₀ ≤ K_diag := by
    rw [Real.sqrt_le_left (by positivity)]
    simp only [K_diag]; nlinarith [hK₀_pos]
  refine ⟨μBar, K_diag, lt_min hμBar₀ zero_lt_one, by positivity, ?_⟩
  intro β z s₁ s₂ y₁ y₂ ν₁ ν₂ hCent hμ_le
  dsimp only
  intro i
  have hμ_pos : 0 < dualityMeasure s₁ s₂ ν₁ ν₂ := hCent.dualityMeasure_pos
  set μ : ℝ := dualityMeasure s₁ s₂ ν₁ ν₂
  have hμ1 : μ ≤ 1 := hμ_le.trans (min_le_right _ _)
  have hpos_all := ((satisfiesCentrality_def _ _ _ _ _ _ _ _ _ _ _ _ _).1 hCent).2.2.2.1
  have hs₁ : ∀ j, 0 < s₁ j := fun j ↦ (hpos_all j).1
  have hs₂ : ∀ j, 0 < s₂ j := fun j ↦ (hpos_all j).2.1
  have hν₁ : ∀ j, 0 < ν₁ j := fun j ↦ (hpos_all j).2.2.1
  have hν₂ : ∀ j, 0 < ν₂ j := fun j ↦ (hpos_all j).2.2.2
  obtain ⟨hPos, hNeg, hZero, -⟩ :=
    hSig β z s₁ s₂ y₁ y₂ ν₁ ν₂ hCent (hμ_le.trans (min_le_left _ _))
  have hw1_pos : 0 < (lambdaOneDiag s₁ ν₁ s₂ ν₂ * (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹) i i :=
    (lambdaOne_mul_precondDiagD_inv_diag_mem_Ioo hs₁ hν₁ hs₂ hν₂ i).1
  have hlin :
      |(lambdaOneDiag s₁ ν₁ s₂ ν₂ * (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹) i i -
          activeIndVec βStar i| ≤ K₀ * μ ∧
      |(lambdaTwoDiag s₁ ν₁ s₂ ν₂ * (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹) i i -
          signedActiveIndVec βStar i| ≤ K₀ * μ := by
    rw [lambdaOne_mul_precondDiagD_inv_apply_same hs₁ hν₁ hs₂ hν₂,
      lambdaTwo_mul_precondDiagD_inv_apply_same hs₁ hν₁ hs₂ hν₂]
    rcases lt_trichotomy (βStar i) 0 with hlt | heq | hgt
    · have hi : i ∈ negVarSet βStar := mem_negVarSet.2 hlt
      rw [activeIndVec_of_mem_negVarSet hi, signedActiveIndVec_of_mem_negVarSet hi]
      obtain ⟨h1, h2⟩ := hNeg i hi
      rw [sigmaDiag_apply_same] at h1 h2
      obtain ⟨e1, e2⟩ := precond_ratio_error_mixed hd₁ hd₂ hμ_pos hμ1 h2 h1
      have hcommD :
          ν₂ i / s₂ i + ν₁ i / s₁ i + 4 * (ν₂ i / s₂ i) * (ν₁ i / s₁ i) =
            ν₁ i / s₁ i + ν₂ i / s₂ i + 4 * (ν₁ i / s₁ i) * (ν₂ i / s₂ i) := by ring
      have he1' :
          |(ν₁ i / s₁ i + ν₂ i / s₂ i) /
              (ν₁ i / s₁ i + ν₂ i / s₂ i + 4 * (ν₁ i / s₁ i) * (ν₂ i / s₂ i)) - 1| ≤
            ((2 * d₂ + 4 * d₂ ^ 2) / d₁) * μ := by
        have hnum : ν₂ i / s₂ i + ν₁ i / s₁ i = ν₁ i / s₁ i + ν₂ i / s₂ i := add_comm _ _
        rwa [hcommD, hnum] at e1
      have he2' :
          |(ν₁ i / s₁ i - ν₂ i / s₂ i) /
              (ν₁ i / s₁ i + ν₂ i / s₂ i + 4 * (ν₁ i / s₁ i) * (ν₂ i / s₂ i)) - 1| ≤
            ((2 * d₂ + 4 * d₂ ^ 2) / d₁) * μ := by
        have hflip :
            (ν₁ i / s₁ i - ν₂ i / s₂ i) /
                (ν₁ i / s₁ i + ν₂ i / s₂ i + 4 * (ν₁ i / s₁ i) * (ν₂ i / s₂ i)) - 1 =
              -((ν₂ i / s₂ i - ν₁ i / s₁ i) /
                (ν₂ i / s₂ i + ν₁ i / s₁ i + 4 * (ν₂ i / s₂ i) * (ν₁ i / s₁ i)) - (-1)) := by
          rw [hcommD]; ring
        rw [hflip, abs_neg]
        exact e2
      exact ⟨he1'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hμ_pos.le),
        he2'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hμ_pos.le)⟩
    · have hi : i ∈ zeroVarSet βStar := mem_zeroVarSet.2 heq
      rw [activeIndVec_of_mem_zeroVarSet hi, signedActiveIndVec_of_mem_zeroVarSet hi]
      obtain ⟨h1, h2⟩ := hZero i hi
      rw [sigmaDiag_apply_same] at h1 h2
      obtain ⟨e1, e2⟩ := precond_ratio_error_zero hd₁ hd₂ hμ_pos h1 h2
      exact ⟨e1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hμ_pos.le),
        e2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hμ_pos.le)⟩
    · have hi : i ∈ posVarSet βStar := mem_posVarSet.2 hgt
      rw [activeIndVec_of_mem_posVarSet hi, signedActiveIndVec_of_mem_posVarSet hi]
      obtain ⟨h1, h2⟩ := hPos i hi
      rw [sigmaDiag_apply_same] at h1 h2
      obtain ⟨e1, e2⟩ := precond_ratio_error_mixed hd₁ hd₂ hμ_pos hμ1 h1 h2
      exact ⟨e1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hμ_pos.le),
        e2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hμ_pos.le)⟩
  have hK₀_le_K : K₀ * μ ≤ K_diag * μ :=
    mul_le_mul_of_nonneg_right (by simp only [K_diag]; linarith) hμ_pos.le
  refine ⟨hlin.1.trans hK₀_le_K, hlin.2.trans hK₀_le_K, ?_⟩
  set w := (lambdaOneDiag s₁ ν₁ s₂ ν₂ * (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹) i i
  by_cases hact : i ∈ activeVarSet βStar
  · rw [activeIndVec_of_mem_activeVarSet hact]
    have hw_err : |w - 1| ≤ K₀ * μ := by
      simpa only [activeIndVec_of_mem_activeVarSet hact] using hlin.1
    have hprod : (Real.sqrt w - 1) * (Real.sqrt w + 1) = w - 1 := by
      nlinarith [Real.sq_sqrt hw1_pos.le]
    have hge1 : 1 ≤ |Real.sqrt w + 1| := by
      rw [abs_of_nonneg (by positivity)]
      linarith [Real.sqrt_nonneg w]
    have hsq_le : |Real.sqrt w - 1| ≤ |w - 1| := by
      calc |Real.sqrt w - 1|
          ≤ |Real.sqrt w - 1| * |Real.sqrt w + 1| := le_mul_of_one_le_right (abs_nonneg _) hge1
        _ = |w - 1| := by rw [← abs_mul, hprod]
    have hμ_le_sqrt : μ ≤ Real.sqrt μ := by
      have h1 : Real.sqrt μ ≤ 1 := Real.sqrt_le_one.2 hμ1
      calc μ = Real.sqrt μ * Real.sqrt μ := (Real.mul_self_sqrt hμ_pos.le).symm
        _ ≤ 1 * Real.sqrt μ := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg μ)
        _ = Real.sqrt μ := one_mul _
    calc |Real.sqrt w - 1|
        ≤ K₀ * μ := hsq_le.trans hw_err
      _ ≤ K₀ * Real.sqrt μ := mul_le_mul_of_nonneg_left hμ_le_sqrt hK₀_pos.le
      _ ≤ K_diag * Real.sqrt μ :=
          mul_le_mul_of_nonneg_right (by simp only [K_diag]; linarith) (Real.sqrt_nonneg μ)
  · have hzero : i ∈ zeroVarSet βStar := notMem_activeVarSet_iff.1 hact
    rw [activeIndVec_of_mem_zeroVarSet hzero, sub_zero, abs_of_nonneg (Real.sqrt_nonneg w)]
    have hw_le : w ≤ K₀ * μ := by
      have h0 := hlin.1
      rw [activeIndVec_of_mem_zeroVarSet hzero, sub_zero, abs_of_pos hw1_pos] at h0
      exact h0
    calc Real.sqrt w
        ≤ Real.sqrt (K₀ * μ) := Real.sqrt_le_sqrt hw_le
      _ = Real.sqrt K₀ * Real.sqrt μ := Real.sqrt_mul hK₀_pos.le μ
      _ ≤ K_diag * Real.sqrt μ :=
          mul_le_mul_of_nonneg_right hsqrt_K₀_le (Real.sqrt_nonneg μ)

private lemma tendsto_matrix_iff {ι α β : Type*} {F : Filter ι}
    {f : ι → Matrix α β ℝ} {M : Matrix α β ℝ} :
    Filter.Tendsto f F (𝓝 M) ↔ ∀ i j, Filter.Tendsto (fun t ↦ f t i j) F (𝓝 (M i j)) := by
  refine ⟨fun h i j ↦ ((continuous_id.matrix_elem i j).tendsto M).comp h, fun h ↦ ?_⟩
  have hpi : Filter.Tendsto (fun t i j ↦ f t i j) F (𝓝 fun i j ↦ M i j) :=
    tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ h i j
  exact ((continuous_matrixOf.2 continuous_id).tendsto _).comp hpi

private lemma tendsto_of_eventually_abs_sub_le {ι : Type*} {F : Filter ι}
    {f μ : ι → ℝ} {L K : ℝ}
    (hμ : Filter.Tendsto μ F (𝓝 0))
    (hbd : ∀ᶠ t in F, |f t - L| ≤ K * μ t) :
    Filter.Tendsto f F (𝓝 L) := by
  have hzero : Filter.Tendsto (fun t ↦ |f t - L|) F (𝓝 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hbd
      (by simpa only [mul_zero] using hμ.const_mul K)
  have hsub : Filter.Tendsto (fun t ↦ f t - L) F (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 hzero
  simpa only [zero_add, sub_add_cancel] using hsub.add_const L

/-- Along any filter `F` of iterates eventually satisfying `SatisfiesCentrality` whose
`dualityMeasure` tends to $0$, the diagonal matrix
`lambdaOneDiag (s₁ t) (ν₁ t) (s₂ t) (ν₂ t) * (precondDiagD (s₁ t) (ν₁ t) (s₂ t) (ν₂ t))⁻¹`
converges to `Matrix.diagonal (activeIndVec βStar)`. -/
theorem tendsto_lambdaOne_mul_precondDiagD_inv {ι obs : Type*} [Fintype obs] {n : ℕ} [NeZero n]
    {F : Filter ι} {Mperp : Matrix obs (Fin n) ℝ} {b : obs → ℝ} {lam C γ : ℝ}
    (hlam : 0 < lam) (hC : 0 < C) (hγ : γ ∈ Set.Ioo 0 1)
    {βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star : Fin n → ℝ}
    (hKKT : IsKKTSolution Mperp b lam βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star)
    (hSCS : HoldsSCS s₁Star s₂Star ν₁Star ν₂Star)
    (hRank : Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin)
    {β z s₁ s₂ y₁ y₂ ν₁ ν₂ : ι → Fin n → ℝ}
    (hCent : ∀ᶠ t in F,
      SatisfiesCentrality Mperp b lam C γ (β t) (z t) (s₁ t) (s₂ t) (y₁ t) (y₂ t) (ν₁ t) (ν₂ t))
    (hμ : Filter.Tendsto (fun t ↦ dualityMeasure (s₁ t) (s₂ t) (ν₁ t) (ν₂ t)) F (𝓝 0)) :
    Filter.Tendsto
      (fun t ↦ lambdaOneDiag (s₁ t) (ν₁ t) (s₂ t) (ν₂ t) *
        (precondDiagD (s₁ t) (ν₁ t) (s₂ t) (ν₂ t))⁻¹)
      F (𝓝 (Matrix.diagonal (activeIndVec βStar))) := by
  obtain ⟨μBar, K_diag, hμBar, -, hErr⟩ :=
    centralPath_precondDiag_error_bounds hlam hC hγ hKKT hSCS hRank
  have hμ_ev : ∀ᶠ t in F, dualityMeasure (s₁ t) (s₂ t) (ν₁ t) (ν₂ t) ≤ μBar :=
    (hμ.eventually (gt_mem_nhds hμBar)).mono fun _ ht ↦ ht.le
  rw [tendsto_matrix_iff]; intro i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq]
    exact tendsto_of_eventually_abs_sub_le hμ ((hCent.and hμ_ev).mono fun t ⟨hc, hm⟩ ↦
      (hErr (β t) (z t) (s₁ t) (s₂ t) (y₁ t) (y₂ t) (ν₁ t) (ν₂ t) hc hm i).1)
  · rw [Matrix.diagonal_apply_ne _ hij]
    refine tendsto_const_nhds.congr' (hCent.mono fun t hc ↦ ?_)
    have hp := ((satisfiesCentrality_def _ _ _ _ _ _ _ _ _ _ _ _ _).1 hc).2.2.2.1
    exact (lambdaOne_mul_precondDiagD_inv_apply_of_ne
      (fun k ↦ (hp k).1) (fun k ↦ (hp k).2.2.1)
      (fun k ↦ (hp k).2.1) (fun k ↦ (hp k).2.2.2) hij).symm

/-- Along any filter `F` of iterates eventually satisfying `SatisfiesCentrality` whose
`dualityMeasure` tends to $0$, the diagonal matrix
`lambdaTwoDiag (s₁ t) (ν₁ t) (s₂ t) (ν₂ t) * (precondDiagD (s₁ t) (ν₁ t) (s₂ t) (ν₂ t))⁻¹`
converges to `Matrix.diagonal (signedActiveIndVec βStar)`. -/
theorem tendsto_lambdaTwo_mul_precondDiagD_inv {ι obs : Type*} [Fintype obs] {n : ℕ} [NeZero n]
    {F : Filter ι} {Mperp : Matrix obs (Fin n) ℝ} {b : obs → ℝ} {lam C γ : ℝ}
    (hlam : 0 < lam) (hC : 0 < C) (hγ : γ ∈ Set.Ioo 0 1)
    {βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star : Fin n → ℝ}
    (hKKT : IsKKTSolution Mperp b lam βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star)
    (hSCS : HoldsSCS s₁Star s₂Star ν₁Star ν₂Star)
    (hRank : Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin)
    {β z s₁ s₂ y₁ y₂ ν₁ ν₂ : ι → Fin n → ℝ}
    (hCent : ∀ᶠ t in F,
      SatisfiesCentrality Mperp b lam C γ (β t) (z t) (s₁ t) (s₂ t) (y₁ t) (y₂ t) (ν₁ t) (ν₂ t))
    (hμ : Filter.Tendsto (fun t ↦ dualityMeasure (s₁ t) (s₂ t) (ν₁ t) (ν₂ t)) F (𝓝 0)) :
    Filter.Tendsto
      (fun t ↦ lambdaTwoDiag (s₁ t) (ν₁ t) (s₂ t) (ν₂ t) *
        (precondDiagD (s₁ t) (ν₁ t) (s₂ t) (ν₂ t))⁻¹)
      F (𝓝 (Matrix.diagonal (signedActiveIndVec βStar))) := by
  obtain ⟨μBar, K_diag, hμBar, -, hErr⟩ :=
    centralPath_precondDiag_error_bounds hlam hC hγ hKKT hSCS hRank
  have hμ_ev : ∀ᶠ t in F, dualityMeasure (s₁ t) (s₂ t) (ν₁ t) (ν₂ t) ≤ μBar :=
    (hμ.eventually (gt_mem_nhds hμBar)).mono fun _ ht ↦ ht.le
  rw [tendsto_matrix_iff]; intro i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq]
    exact tendsto_of_eventually_abs_sub_le hμ ((hCent.and hμ_ev).mono fun t ⟨hc, hm⟩ ↦
      (hErr (β t) (z t) (s₁ t) (s₂ t) (y₁ t) (y₂ t) (ν₁ t) (ν₂ t) hc hm i).2.1)
  · rw [Matrix.diagonal_apply_ne _ hij]
    refine tendsto_const_nhds.congr' (hCent.mono fun t hc ↦ ?_)
    have hp := ((satisfiesCentrality_def _ _ _ _ _ _ _ _ _ _ _ _ _).1 hc).2.2.2.1
    exact (lambdaTwo_mul_precondDiagD_inv_apply_of_ne
      (fun k ↦ (hp k).1) (fun k ↦ (hp k).2.2.1)
      (fun k ↦ (hp k).2.1) (fun k ↦ (hp k).2.2.2) hij).symm

/-- Along any filter `F` of iterates eventually satisfying `SatisfiesCentrality` whose
`dualityMeasure` tends to $0$, the diagonal square-root matrix
$\mathrm{diag}(\sqrt{(\Lambda_1 D^{-1})_{ii}})$ converges to `Matrix.diagonal (activeIndVec βStar)`.
-/
theorem tendsto_sqrt_lambdaOne_mul_precondDiagD_inv {ι obs : Type*} [Fintype obs] {n : ℕ}
    [NeZero n] {F : Filter ι} {Mperp : Matrix obs (Fin n) ℝ} {b : obs → ℝ} {lam C γ : ℝ}
    (hlam : 0 < lam) (hC : 0 < C) (hγ : γ ∈ Set.Ioo 0 1)
    {βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star : Fin n → ℝ}
    (hKKT : IsKKTSolution Mperp b lam βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star)
    (hSCS : HoldsSCS s₁Star s₂Star ν₁Star ν₂Star)
    (hRank : Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin)
    {β z s₁ s₂ y₁ y₂ ν₁ ν₂ : ι → Fin n → ℝ}
    (hCent : ∀ᶠ t in F,
      SatisfiesCentrality Mperp b lam C γ (β t) (z t) (s₁ t) (s₂ t) (y₁ t) (y₂ t) (ν₁ t) (ν₂ t))
    (hμ : Filter.Tendsto (fun t ↦ dualityMeasure (s₁ t) (s₂ t) (ν₁ t) (ν₂ t)) F (𝓝 0)) :
    Filter.Tendsto
      (fun t ↦ Matrix.diagonal fun i ↦
        Real.sqrt ((lambdaOneDiag (s₁ t) (ν₁ t) (s₂ t) (ν₂ t) *
          (precondDiagD (s₁ t) (ν₁ t) (s₂ t) (ν₂ t))⁻¹) i i))
      F (𝓝 (Matrix.diagonal (activeIndVec βStar))) := by
  have hL1 := tendsto_lambdaOne_mul_precondDiagD_inv hlam hC hγ hKKT hSCS hRank hCent hμ
  rw [tendsto_matrix_iff]; intro i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq]
    have hdiag : Filter.Tendsto
        (fun t ↦ (lambdaOneDiag (s₁ t) (ν₁ t) (s₂ t) (ν₂ t) *
          (precondDiagD (s₁ t) (ν₁ t) (s₂ t) (ν₂ t))⁻¹) i i)
        F (𝓝 (activeIndVec βStar i)) := by
      simpa only [Matrix.diagonal_apply_eq] using (tendsto_matrix_iff.1 hL1) i i
    have hsq_id : Real.sqrt (activeIndVec βStar i) = activeIndVec βStar i := by
      rw [activeIndVec_apply]; split_ifs <;> simp
    rw [← hsq_id]
    exact (Real.continuous_sqrt.tendsto _).comp hdiag
  · simp [Matrix.diagonal_apply_ne _ hij, tendsto_const_nhds]

/-- Explicit coordinatewise limits of the diagonal entries of $\Lambda_1 D^{-1}$ and
$\Lambda_2 D^{-1}$ across `posVarSet βStar` ($\to 1$ and $\to -1$), `negVarSet βStar` ($\to 1$ and
$\to 1$), and `zeroVarSet βStar` ($\to 0$ and $\to 0$) as $\mu \to 0$. -/
theorem tendsto_precondDiag_entries_on_signVarSets {ι obs : Type*} [Fintype obs] {n : ℕ} [NeZero n]
    {F : Filter ι} {Mperp : Matrix obs (Fin n) ℝ} {b : obs → ℝ} {lam C γ : ℝ}
    (hlam : 0 < lam) (hC : 0 < C) (hγ : γ ∈ Set.Ioo 0 1)
    {βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star : Fin n → ℝ}
    (hKKT : IsKKTSolution Mperp b lam βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star)
    (hSCS : HoldsSCS s₁Star s₂Star ν₁Star ν₂Star)
    (hRank : Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin)
    {β z s₁ s₂ y₁ y₂ ν₁ ν₂ : ι → Fin n → ℝ}
    (hCent : ∀ᶠ t in F,
      SatisfiesCentrality Mperp b lam C γ (β t) (z t) (s₁ t) (s₂ t) (y₁ t) (y₂ t) (ν₁ t) (ν₂ t))
    (hμ : Filter.Tendsto (fun t ↦ dualityMeasure (s₁ t) (s₂ t) (ν₁ t) (ν₂ t)) F (𝓝 0)) :
    (∀ i ∈ posVarSet βStar,
      Filter.Tendsto
        (fun t ↦ (lambdaOneDiag (s₁ t) (ν₁ t) (s₂ t) (ν₂ t) *
          (precondDiagD (s₁ t) (ν₁ t) (s₂ t) (ν₂ t))⁻¹) i i) F (𝓝 1) ∧
      Filter.Tendsto
        (fun t ↦ (lambdaTwoDiag (s₁ t) (ν₁ t) (s₂ t) (ν₂ t) *
          (precondDiagD (s₁ t) (ν₁ t) (s₂ t) (ν₂ t))⁻¹) i i) F (𝓝 (-1))) ∧
    (∀ i ∈ negVarSet βStar,
      Filter.Tendsto
        (fun t ↦ (lambdaOneDiag (s₁ t) (ν₁ t) (s₂ t) (ν₂ t) *
          (precondDiagD (s₁ t) (ν₁ t) (s₂ t) (ν₂ t))⁻¹) i i) F (𝓝 1) ∧
      Filter.Tendsto
        (fun t ↦ (lambdaTwoDiag (s₁ t) (ν₁ t) (s₂ t) (ν₂ t) *
          (precondDiagD (s₁ t) (ν₁ t) (s₂ t) (ν₂ t))⁻¹) i i) F (𝓝 1)) ∧
    (∀ i ∈ zeroVarSet βStar,
      Filter.Tendsto
        (fun t ↦ (lambdaOneDiag (s₁ t) (ν₁ t) (s₂ t) (ν₂ t) *
          (precondDiagD (s₁ t) (ν₁ t) (s₂ t) (ν₂ t))⁻¹) i i) F (𝓝 0) ∧
      Filter.Tendsto
        (fun t ↦ (lambdaTwoDiag (s₁ t) (ν₁ t) (s₂ t) (ν₂ t) *
          (precondDiagD (s₁ t) (ν₁ t) (s₂ t) (ν₂ t))⁻¹) i i) F (𝓝 0)) := by
  have hL1 := tendsto_lambdaOne_mul_precondDiagD_inv hlam hC hγ hKKT hSCS hRank hCent hμ
  have hL2 := tendsto_lambdaTwo_mul_precondDiagD_inv hlam hC hγ hKKT hSCS hRank hCent hμ
  have hd1 : ∀ i : Fin n, Filter.Tendsto
      (fun t ↦ (lambdaOneDiag (s₁ t) (ν₁ t) (s₂ t) (ν₂ t) *
        (precondDiagD (s₁ t) (ν₁ t) (s₂ t) (ν₂ t))⁻¹) i i)
      F (𝓝 (activeIndVec βStar i)) := fun i ↦ by
    simpa only [Matrix.diagonal_apply_eq] using (tendsto_matrix_iff.1 hL1) i i
  have hd2 : ∀ i : Fin n, Filter.Tendsto
      (fun t ↦ (lambdaTwoDiag (s₁ t) (ν₁ t) (s₂ t) (ν₂ t) *
        (precondDiagD (s₁ t) (ν₁ t) (s₂ t) (ν₂ t))⁻¹) i i)
      F (𝓝 (signedActiveIndVec βStar i)) := fun i ↦ by
    simpa only [Matrix.diagonal_apply_eq] using (tendsto_matrix_iff.1 hL2) i i
  refine ⟨fun i hi ↦ ⟨?_, ?_⟩, fun i hi ↦ ⟨?_, ?_⟩, fun i hi ↦ ⟨?_, ?_⟩⟩
  · simpa only [activeIndVec_of_mem_posVarSet hi] using hd1 i
  · simpa only [signedActiveIndVec_of_mem_posVarSet hi] using hd2 i
  · simpa only [activeIndVec_of_mem_negVarSet hi] using hd1 i
  · simpa only [signedActiveIndVec_of_mem_negVarSet hi] using hd2 i
  · simpa only [activeIndVec_of_mem_zeroVarSet hi] using hd1 i
  · simpa only [signedActiveIndVec_of_mem_zeroVarSet hi] using hd2 i

/-! ### Part 3: Asymptotic Limit Blocks and Block Convergence of $P^{-1} K$ -/

/-- Limiting $(1, 1)$ block $I + \mathrm{diag}(\mathbf{1}_{\mathcal{A}})(M_\perp^\top M_\perp - I)$
of the preconditioned condensed KKT matrix $P^{-1} K$ as $\mu \to 0$. -/
noncomputable def limitPrecondBlock11 {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (βStar : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + Matrix.diagonal (activeIndVec βStar) * (Mperpᵀ * Mperp - 1)

/-- Unfolding equation for `limitPrecondBlock11`. -/
theorem limitPrecondBlock11_def {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (βStar : Fin n → ℝ) :
    limitPrecondBlock11 Mperp βStar =
      1 + Matrix.diagonal (activeIndVec βStar) * (Mperpᵀ * Mperp - 1) := by rfl

/-- Entrywise evaluation of `limitPrecondBlock11`. -/
@[simp, grind =]
theorem limitPrecondBlock11_apply {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (βStar : Fin n → ℝ) (i j : Fin n) :
    limitPrecondBlock11 Mperp βStar i j =
      (1 : Matrix (Fin n) (Fin n) ℝ) i j +
        activeIndVec βStar i * (Mperpᵀ * Mperp - (1 : Matrix (Fin n) (Fin n) ℝ)) i j := by
  rw [limitPrecondBlock11_def, Matrix.add_apply, Matrix.diagonal_mul]

/-- Limiting $(2, 1)$ block
$-\mathrm{diag}(\boldsymbol{\sigma}_{\mathcal{A}})(M_\perp^\top M_\perp - I)$ of the preconditioned
condensed KKT matrix $P^{-1} K$ as $\mu \to 0$. -/
noncomputable def limitPrecondBlock21 {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (βStar : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  -Matrix.diagonal (signedActiveIndVec βStar) * (Mperpᵀ * Mperp - 1)

/-- Unfolding equation for `limitPrecondBlock21`. -/
theorem limitPrecondBlock21_def {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (βStar : Fin n → ℝ) :
    limitPrecondBlock21 Mperp βStar =
      -Matrix.diagonal (signedActiveIndVec βStar) * (Mperpᵀ * Mperp - 1) := by rfl

/-- Entrywise evaluation of `limitPrecondBlock21`. -/
@[simp, grind =]
theorem limitPrecondBlock21_apply {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (βStar : Fin n → ℝ) (i j : Fin n) :
    limitPrecondBlock21 Mperp βStar i j =
      -signedActiveIndVec βStar i *
        (Mperpᵀ * Mperp - (1 : Matrix (Fin n) (Fin n) ℝ)) i j := by
  rw [limitPrecondBlock21_def, neg_mul, Matrix.neg_apply, Matrix.diagonal_mul, neg_mul]

/-- Full $2n \times 2n$ limiting preconditioned KKT matrix
$\begin{bmatrix} L_{11} & 0 \\ L_{21} & I \end{bmatrix}$ on `Fin n ⊕ Fin n` as $\mu \to 0$. -/
noncomputable def limitPrecondMatrix {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (βStar : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (limitPrecondBlock11 Mperp βStar) 0 (limitPrecondBlock21 Mperp βStar) 1

/-- Unfolding equation for `limitPrecondMatrix`. -/
theorem limitPrecondMatrix_def {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (βStar : Fin n → ℝ) :
    limitPrecondMatrix Mperp βStar =
      Matrix.fromBlocks (limitPrecondBlock11 Mperp βStar) 0 (limitPrecondBlock21 Mperp βStar) 1 :=
  by rfl

/-- Top-left $(1, 1)$ block entry of `limitPrecondMatrix`. -/
@[simp, grind =]
theorem limitPrecondMatrix_inl_inl {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (βStar : Fin n → ℝ) (i j : Fin n) :
    limitPrecondMatrix Mperp βStar (Sum.inl i) (Sum.inl j) =
      limitPrecondBlock11 Mperp βStar i j := by
  rw [limitPrecondMatrix_def]; rfl

/-- Top-right $(1, 2)$ block entry of `limitPrecondMatrix`. -/
@[simp, grind =]
theorem limitPrecondMatrix_inl_inr {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (βStar : Fin n → ℝ) (i j : Fin n) :
    limitPrecondMatrix Mperp βStar (Sum.inl i) (Sum.inr j) = 0 := by
  rw [limitPrecondMatrix_def]; rfl

/-- Bottom-left $(2, 1)$ block entry of `limitPrecondMatrix`. -/
@[simp, grind =]
theorem limitPrecondMatrix_inr_inl {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (βStar : Fin n → ℝ) (i j : Fin n) :
    limitPrecondMatrix Mperp βStar (Sum.inr i) (Sum.inl j) =
      limitPrecondBlock21 Mperp βStar i j := by
  rw [limitPrecondMatrix_def]; rfl

/-- Bottom-right $(2, 2)$ block entry of `limitPrecondMatrix`. -/
@[simp, grind =]
theorem limitPrecondMatrix_inr_inr {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (βStar : Fin n → ℝ) (i j : Fin n) :
    limitPrecondMatrix Mperp βStar (Sum.inr i) (Sum.inr j) =
      (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
  rw [limitPrecondMatrix_def]; rfl

/-- On active rows $i \in \mathcal{A}$, `(limitPrecondBlock11 Mperp βStar) i j` equals
`(Mperpᵀ * Mperp) i j`. -/
theorem limitPrecondBlock11_apply_of_mem_activeVarSet {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) {βStar : Fin n → ℝ} {i : Fin n}
    (hi : i ∈ activeVarSet βStar) (j : Fin n) :
    limitPrecondBlock11 Mperp βStar i j = (Mperpᵀ * Mperp) i j := by
  rw [limitPrecondBlock11_apply, activeIndVec_of_mem_activeVarSet hi, one_mul, Matrix.sub_apply]
  ring

/-- On inactive rows $i \in \mathcal{I}_0$, `(limitPrecondBlock11 Mperp βStar) i j` equals the
identity entry `(1 : Matrix (Fin n) (Fin n) ℝ) i j`. -/
theorem limitPrecondBlock11_apply_of_mem_zeroVarSet {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) {βStar : Fin n → ℝ} {i : Fin n}
    (hi : i ∈ zeroVarSet βStar) (j : Fin n) :
    limitPrecondBlock11 Mperp βStar i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
  rw [limitPrecondBlock11_apply, activeIndVec_of_mem_zeroVarSet hi, zero_mul, add_zero]

/-- Complete 9-cell $(\mathcal{I}_+, \mathcal{I}_-, \mathcal{I}_0) \times
(\mathcal{I}_+, \mathcal{I}_-, \mathcal{I}_0)$ subblock characterization of `limitPrecondBlock11`:
rows in $\mathcal{I}_+ \cup \mathcal{I}_-$ coincide with $M_\perp^\top M_\perp$, while rows in
$\mathcal{I}_0$ vanish on columns in $\mathcal{I}_+ \cup \mathcal{I}_-$ and equal the identity on
$\mathcal{I}_0 \times \mathcal{I}_0$. -/
theorem limitPrecondBlock11_entries {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (βStar : Fin n → ℝ) :
    (∀ i ∈ posVarSet βStar ∪ negVarSet βStar, ∀ j : Fin n,
      limitPrecondBlock11 Mperp βStar i j = (Mperpᵀ * Mperp) i j) ∧
    (∀ i ∈ zeroVarSet βStar, ∀ j : Fin n,
      limitPrecondBlock11 Mperp βStar i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j) ∧
    (∀ i ∈ zeroVarSet βStar, ∀ j ∈ posVarSet βStar ∪ negVarSet βStar,
      limitPrecondBlock11 Mperp βStar i j = 0) ∧
    (∀ i ∈ zeroVarSet βStar, ∀ j ∈ zeroVarSet βStar,
      limitPrecondBlock11 Mperp βStar i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j) := by
  refine ⟨fun i hi j ↦ ?_, fun i hi j ↦ limitPrecondBlock11_apply_of_mem_zeroVarSet Mperp hi j,
    fun i hi j hj ↦ ?_, fun i hi j _ ↦ limitPrecondBlock11_apply_of_mem_zeroVarSet Mperp hi j⟩
  · rw [posVarSet_union_negVarSet] at hi
    exact limitPrecondBlock11_apply_of_mem_activeVarSet Mperp hi j
  · rw [posVarSet_union_negVarSet] at hj
    rw [limitPrecondBlock11_apply_of_mem_zeroVarSet Mperp hi j]
    have hij : i ≠ j := fun h ↦ notMem_activeVarSet_iff.2 hi (h ▸ hj)
    exact Matrix.one_apply_ne hij

/-- On positive rows $i \in \mathcal{I}_+$, `(limitPrecondBlock21 Mperp βStar) i j` equals
`(Mperpᵀ * Mperp - 1) i j`. -/
theorem limitPrecondBlock21_apply_of_mem_posVarSet {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) {βStar : Fin n → ℝ} {i : Fin n}
    (hi : i ∈ posVarSet βStar) (j : Fin n) :
    limitPrecondBlock21 Mperp βStar i j =
      (Mperpᵀ * Mperp - (1 : Matrix (Fin n) (Fin n) ℝ)) i j := by
  rw [limitPrecondBlock21_apply, signedActiveIndVec_of_mem_posVarSet hi, neg_neg, one_mul]

/-- On negative rows $i \in \mathcal{I}_-$, `(limitPrecondBlock21 Mperp βStar) i j` equals
`(1 - Mperpᵀ * Mperp) i j`. -/
theorem limitPrecondBlock21_apply_of_mem_negVarSet {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) {βStar : Fin n → ℝ} {i : Fin n}
    (hi : i ∈ negVarSet βStar) (j : Fin n) :
    limitPrecondBlock21 Mperp βStar i j =
      ((1 : Matrix (Fin n) (Fin n) ℝ) - Mperpᵀ * Mperp) i j := by
  rw [limitPrecondBlock21_apply, signedActiveIndVec_of_mem_negVarSet hi, Matrix.sub_apply,
    Matrix.sub_apply]
  ring

/-- On inactive rows $i \in \mathcal{I}_0$, `(limitPrecondBlock21 Mperp βStar) i j` vanishes. -/
theorem limitPrecondBlock21_apply_of_mem_zeroVarSet {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) {βStar : Fin n → ℝ} {i : Fin n}
    (hi : i ∈ zeroVarSet βStar) (j : Fin n) :
    limitPrecondBlock21 Mperp βStar i j = 0 := by
  rw [limitPrecondBlock21_apply, signedActiveIndVec_of_mem_zeroVarSet hi, neg_zero, zero_mul]

/-- Complete 9-cell $(\mathcal{I}_+, \mathcal{I}_-, \mathcal{I}_0) \times
(\mathcal{I}_+, \mathcal{I}_-, \mathcal{I}_0)$ subblock characterization of `limitPrecondBlock21`:
row $\mathcal{I}_+$ equals $M_\perp^\top M_\perp - I$ on $\mathcal{I}_+$ and $M_\perp^\top M_\perp$
on $\mathcal{I}_- \cup \mathcal{I}_0$; row $\mathcal{I}_-$ equals $-M_\perp^\top M_\perp$ on
$\mathcal{I}_+ \cup \mathcal{I}_0$ and $I - M_\perp^\top M_\perp$ on $\mathcal{I}_-$; and row
$\mathcal{I}_0$ vanishes identically. -/
theorem limitPrecondBlock21_entries {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (βStar : Fin n → ℝ) :
    (∀ i ∈ posVarSet βStar, ∀ j : Fin n,
      limitPrecondBlock21 Mperp βStar i j =
        (Mperpᵀ * Mperp - (1 : Matrix (Fin n) (Fin n) ℝ)) i j) ∧
    (∀ i ∈ posVarSet βStar, ∀ j ∈ negVarSet βStar ∪ zeroVarSet βStar,
      limitPrecondBlock21 Mperp βStar i j = (Mperpᵀ * Mperp) i j) ∧
    (∀ i ∈ negVarSet βStar, ∀ j : Fin n,
      limitPrecondBlock21 Mperp βStar i j =
        ((1 : Matrix (Fin n) (Fin n) ℝ) - Mperpᵀ * Mperp) i j) ∧
    (∀ i ∈ negVarSet βStar, ∀ j ∈ posVarSet βStar ∪ zeroVarSet βStar,
      limitPrecondBlock21 Mperp βStar i j = (-Mperpᵀ * Mperp) i j) ∧
    (∀ i ∈ zeroVarSet βStar, ∀ j : Fin n,
      limitPrecondBlock21 Mperp βStar i j = 0) := by
  obtain ⟨hd12, hd13, hd23⟩ := signVarSets_disjoint βStar
  refine ⟨fun i hi j ↦ limitPrecondBlock21_apply_of_mem_posVarSet Mperp hi j,
    fun i hi j hj ↦ ?_,
    fun i hi j ↦ limitPrecondBlock21_apply_of_mem_negVarSet Mperp hi j,
    fun i hi j hj ↦ ?_,
    fun i hi j ↦ limitPrecondBlock21_apply_of_mem_zeroVarSet Mperp hi j⟩
  · rw [limitPrecondBlock21_apply_of_mem_posVarSet Mperp hi j, Matrix.sub_apply]
    have hij : i ≠ j := by
      rcases Finset.mem_union.1 hj with hjn | hjz
      · exact fun h ↦ Finset.disjoint_left.1 hd12 hi (h ▸ hjn)
      · exact fun h ↦ Finset.disjoint_left.1 hd13 hi (h ▸ hjz)
    rw [Matrix.one_apply_ne hij, sub_zero]
  · rw [limitPrecondBlock21_apply_of_mem_negVarSet Mperp hi j, Matrix.sub_apply,
      Matrix.neg_mul, Matrix.neg_apply]
    have hij : i ≠ j := by
      rcases Finset.mem_union.1 hj with hjp | hjz
      · exact fun h ↦ Finset.disjoint_right.1 hd12 hi (h ▸ hjp)
      · exact fun h ↦ Finset.disjoint_left.1 hd23 hi (h ▸ hjz)
    rw [Matrix.one_apply_ne hij, zero_sub]

/-- Uniform $O(\mu)$ entrywise error bound between `precondKKTMatrix` (and its $(1, 1)$ and $(2, 1)$
blocks) and `limitPrecondMatrix` (and `limitPrecondBlock11`, `limitPrecondBlock21`) along iterates
satisfying `SatisfiesCentrality`. -/
theorem centralPath_precondKKT_entry_error_bound {obs : Type*} [Fintype obs] {n : ℕ} [NeZero n]
    {Mperp : Matrix obs (Fin n) ℝ} {b : obs → ℝ} {lam C γ : ℝ}
    (hlam : 0 < lam) (hC : 0 < C) (hγ : γ ∈ Set.Ioo 0 1)
    {βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star : Fin n → ℝ}
    (hKKT : IsKKTSolution Mperp b lam βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star)
    (hSCS : HoldsSCS s₁Star s₂Star ν₁Star ν₂Star)
    (hRank : Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin) :
    ∃ (μBar K_mat : ℝ), 0 < μBar ∧ 0 < K_mat ∧
      ∀ (β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ),
        SatisfiesCentrality Mperp b lam C γ β z s₁ s₂ y₁ y₂ ν₁ ν₂ →
        dualityMeasure s₁ s₂ ν₁ ν₂ ≤ μBar →
        let μ := dualityMeasure s₁ s₂ ν₁ ν₂
        (∀ i j : Fin n,
          |((1 : Matrix (Fin n) (Fin n) ℝ) +
              lambdaOneDiag s₁ ν₁ s₂ ν₂ * (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹ *
                (Mperpᵀ * Mperp - (1 : Matrix (Fin n) (Fin n) ℝ))) i j -
              limitPrecondBlock11 Mperp βStar i j| ≤ K_mat * μ) ∧
        (∀ i j : Fin n,
          |(-(precondDiagD s₁ ν₁ s₂ ν₂)⁻¹ * lambdaTwoDiag s₁ ν₁ s₂ ν₂ *
              (Mperpᵀ * Mperp - (1 : Matrix (Fin n) (Fin n) ℝ))) i j -
              limitPrecondBlock21 Mperp βStar i j| ≤ K_mat * μ) ∧
        (∀ p q : Fin n ⊕ Fin n,
          |precondKKTMatrix Mperp s₁ ν₁ s₂ ν₂ p q -
              limitPrecondMatrix Mperp βStar p q| ≤ K_mat * μ) := by
  obtain ⟨μBar, K_diag, hμBar, hK_diag, hErr⟩ :=
    centralPath_precondDiag_error_bounds hlam hC hγ hKKT hSCS hRank
  let G : Matrix (Fin n) (Fin n) ℝ := Mperpᵀ * Mperp - 1
  let G_max : ℝ := (∑ i : Fin n, ∑ j : Fin n, |G i j|) + 1
  have hG_pos : 0 < G_max := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_lt_one
  have hG_bound : ∀ i j : Fin n, |G i j| ≤ G_max := fun i j ↦ by
    have h1 : |G i j| ≤ ∑ j' : Fin n, |G i j'| :=
      Finset.single_le_sum (fun j' _ ↦ abs_nonneg (G i j')) (Finset.mem_univ j)
    have h2 : (∑ j' : Fin n, |G i j'|) ≤ ∑ i' : Fin n, ∑ j' : Fin n, |G i' j'| :=
      Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ abs_nonneg (G i' j'))
        (Finset.mem_univ i)
    simp only [G_max]; linarith
  let K_mat : ℝ := K_diag * G_max
  refine ⟨μBar, K_mat, hμBar, mul_pos hK_diag hG_pos, ?_⟩
  intro β z s₁ s₂ y₁ y₂ ν₁ ν₂ hCent hμ_le
  set μ : ℝ := dualityMeasure s₁ s₂ ν₁ ν₂
  have hμ_nn : 0 ≤ μ := hCent.dualityMeasure_pos.le
  have hp := ((satisfiesCentrality_def _ _ _ _ _ _ _ _ _ _ _ _ _).1 hCent).2.2.2.1
  have hs₁ : ∀ k, 0 < s₁ k := fun k ↦ (hp k).1
  have hs₂ : ∀ k, 0 < s₂ k := fun k ↦ (hp k).2.1
  have hν₁ : ∀ k, 0 < ν₁ k := fun k ↦ (hp k).2.2.1
  have hν₂ : ∀ k, 0 < ν₂ k := fun k ↦ (hp k).2.2.2
  have hB11 : ∀ i j : Fin n,
      |((1 : Matrix (Fin n) (Fin n) ℝ) +
          lambdaOneDiag s₁ ν₁ s₂ ν₂ * (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹ * G) i j -
          limitPrecondBlock11 Mperp βStar i j| ≤ K_mat * μ := by
    intro i j
    have heq :
        ((1 : Matrix (Fin n) (Fin n) ℝ) +
            lambdaOneDiag s₁ ν₁ s₂ ν₂ * (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹ * G) i j -
          limitPrecondBlock11 Mperp βStar i j =
          ((lambdaOneDiag s₁ ν₁ s₂ ν₂ * (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹) i i -
            activeIndVec βStar i) * G i j := by
      rw [Matrix.add_apply, limitPrecondBlock11_apply,
        lambdaOne_mul_precondDiagD_inv_eq_diagonal hs₁ hν₁ hs₂ hν₂, Matrix.diagonal_mul,
        Matrix.diagonal_apply_eq]
      dsimp only [G]; ring
    rw [heq, abs_mul]
    have hd := (hErr β z s₁ s₂ y₁ y₂ ν₁ ν₂ hCent hμ_le i).1
    calc |(lambdaOneDiag s₁ ν₁ s₂ ν₂ * (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹) i i - activeIndVec βStar i| *
            |G i j|
        ≤ (K_diag * μ) * G_max :=
          mul_le_mul hd (hG_bound i j) (abs_nonneg _) (mul_nonneg hK_diag.le hμ_nn)
      _ = K_mat * μ := by simp only [K_mat]; ring
  have hB21 : ∀ i j : Fin n,
      |(-(precondDiagD s₁ ν₁ s₂ ν₂)⁻¹ * lambdaTwoDiag s₁ ν₁ s₂ ν₂ * G) i j -
          limitPrecondBlock21 Mperp βStar i j| ≤ K_mat * μ := by
    intro i j
    have heq :
        (-(precondDiagD s₁ ν₁ s₂ ν₂)⁻¹ * lambdaTwoDiag s₁ ν₁ s₂ ν₂ * G) i j -
          limitPrecondBlock21 Mperp βStar i j =
          -(((lambdaTwoDiag s₁ ν₁ s₂ ν₂ * (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹) i i -
            signedActiveIndVec βStar i) * G i j) := by
      rw [neg_mul, precondDiagD_inv_mul_lambdaTwo_eq, neg_mul, Matrix.neg_apply,
        limitPrecondBlock21_apply,
        lambdaTwo_mul_precondDiagD_inv_eq_diagonal hs₁ hν₁ hs₂ hν₂, Matrix.diagonal_mul,
        Matrix.diagonal_apply_eq]
      dsimp only [G]; ring
    rw [heq, abs_neg, abs_mul]
    have hd := (hErr β z s₁ s₂ y₁ y₂ ν₁ ν₂ hCent hμ_le i).2.1
    calc |(lambdaTwoDiag s₁ ν₁ s₂ ν₂ * (precondDiagD s₁ ν₁ s₂ ν₂)⁻¹) i i -
            signedActiveIndVec βStar i| * |G i j|
        ≤ (K_diag * μ) * G_max :=
          mul_le_mul hd (hG_bound i j) (abs_nonneg _) (mul_nonneg hK_diag.le hμ_nn)
      _ = K_mat * μ := by simp only [K_mat]; ring
  refine ⟨hB11, hB21, fun p q ↦ ?_⟩
  rw [precondKKT_eq_fromBlocks Mperp hs₁ hν₁ hs₂ hν₂, limitPrecondMatrix_def]
  rcases p with i | i <;> rcases q with j | j
  · exact hB11 i j
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, sub_self, abs_zero]
    exact mul_nonneg (mul_pos hK_diag hG_pos).le hμ_nn
  · exact hB21 i j
  · simp only [Matrix.fromBlocks_apply₂₂, sub_self, abs_zero]
    exact mul_nonneg (mul_pos hK_diag hG_pos).le hμ_nn

/-- Asymptotic convergence of the $(1, 1)$ and $(2, 1)$ blocks of the preconditioned KKT matrix
$P^{-1} K$ to `limitPrecondBlock11 Mperp βStar` and `limitPrecondBlock21 Mperp βStar` along any
filter `F` of central-path iterates with `dualityMeasure → 0`. -/
theorem tendsto_precondKKT_blocks {ι obs : Type*} [Fintype obs] {n : ℕ} [NeZero n]
    {F : Filter ι} {Mperp : Matrix obs (Fin n) ℝ} {b : obs → ℝ} {lam C γ : ℝ}
    (hlam : 0 < lam) (hC : 0 < C) (hγ : γ ∈ Set.Ioo 0 1)
    {βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star : Fin n → ℝ}
    (hKKT : IsKKTSolution Mperp b lam βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star)
    (hSCS : HoldsSCS s₁Star s₂Star ν₁Star ν₂Star)
    (hRank : Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin)
    {β z s₁ s₂ y₁ y₂ ν₁ ν₂ : ι → Fin n → ℝ}
    (hCent : ∀ᶠ t in F,
      SatisfiesCentrality Mperp b lam C γ (β t) (z t) (s₁ t) (s₂ t) (y₁ t) (y₂ t) (ν₁ t) (ν₂ t))
    (hμ : Filter.Tendsto (fun t ↦ dualityMeasure (s₁ t) (s₂ t) (ν₁ t) (ν₂ t)) F (𝓝 0)) :
    Filter.Tendsto
      (fun t ↦ (1 : Matrix (Fin n) (Fin n) ℝ) + lambdaOneDiag (s₁ t) (ν₁ t) (s₂ t) (ν₂ t) *
        (precondDiagD (s₁ t) (ν₁ t) (s₂ t) (ν₂ t))⁻¹ *
        (Mperpᵀ * Mperp - (1 : Matrix (Fin n) (Fin n) ℝ)))
      F (𝓝 (limitPrecondBlock11 Mperp βStar)) ∧
    Filter.Tendsto
      (fun t ↦ -(precondDiagD (s₁ t) (ν₁ t) (s₂ t) (ν₂ t))⁻¹ *
        lambdaTwoDiag (s₁ t) (ν₁ t) (s₂ t) (ν₂ t) *
        (Mperpᵀ * Mperp - (1 : Matrix (Fin n) (Fin n) ℝ)))
      F (𝓝 (limitPrecondBlock21 Mperp βStar)) := by
  obtain ⟨μBar, K_mat, hμBar, -, hErr⟩ :=
    centralPath_precondKKT_entry_error_bound hlam hC hγ hKKT hSCS hRank
  have hμ_ev : ∀ᶠ t in F, dualityMeasure (s₁ t) (s₂ t) (ν₁ t) (ν₂ t) ≤ μBar :=
    (hμ.eventually (gt_mem_nhds hμBar)).mono fun _ ht ↦ ht.le
  refine ⟨?_, ?_⟩
  · rw [tendsto_matrix_iff]; intro i j
    exact tendsto_of_eventually_abs_sub_le hμ ((hCent.and hμ_ev).mono fun t ⟨hc, hm⟩ ↦
      (hErr (β t) (z t) (s₁ t) (s₂ t) (y₁ t) (y₂ t) (ν₁ t) (ν₂ t) hc hm).1 i j)
  · rw [tendsto_matrix_iff]; intro i j
    exact tendsto_of_eventually_abs_sub_le hμ ((hCent.and hμ_ev).mono fun t ⟨hc, hm⟩ ↦
      (hErr (β t) (z t) (s₁ t) (s₂ t) (y₁ t) (y₂ t) (ν₁ t) (ν₂ t) hc hm).2.1 i j)

/-- Asymptotic convergence of the full $2n \times 2n$ preconditioned KKT matrix
`precondKKTMatrix Mperp (s₁ t) (ν₁ t) (s₂ t) (ν₂ t)` to `limitPrecondMatrix Mperp βStar` along any
filter `F` of central-path iterates with `dualityMeasure → 0`. -/
theorem tendsto_precondKKTMatrix {ι obs : Type*} [Fintype obs] {n : ℕ} [NeZero n]
    {F : Filter ι} {Mperp : Matrix obs (Fin n) ℝ} {b : obs → ℝ} {lam C γ : ℝ}
    (hlam : 0 < lam) (hC : 0 < C) (hγ : γ ∈ Set.Ioo 0 1)
    {βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star : Fin n → ℝ}
    (hKKT : IsKKTSolution Mperp b lam βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star)
    (hSCS : HoldsSCS s₁Star s₂Star ν₁Star ν₂Star)
    (hRank : Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin)
    {β z s₁ s₂ y₁ y₂ ν₁ ν₂ : ι → Fin n → ℝ}
    (hCent : ∀ᶠ t in F,
      SatisfiesCentrality Mperp b lam C γ (β t) (z t) (s₁ t) (s₂ t) (y₁ t) (y₂ t) (ν₁ t) (ν₂ t))
    (hμ : Filter.Tendsto (fun t ↦ dualityMeasure (s₁ t) (s₂ t) (ν₁ t) (ν₂ t)) F (𝓝 0)) :
    Filter.Tendsto
      (fun t ↦ precondKKTMatrix Mperp (s₁ t) (ν₁ t) (s₂ t) (ν₂ t))
      F (𝓝 (limitPrecondMatrix Mperp βStar)) := by
  obtain ⟨μBar, K_mat, hμBar, -, hErr⟩ :=
    centralPath_precondKKT_entry_error_bound hlam hC hγ hKKT hSCS hRank
  have hμ_ev : ∀ᶠ t in F, dualityMeasure (s₁ t) (s₂ t) (ν₁ t) (ν₂ t) ≤ μBar :=
    (hμ.eventually (gt_mem_nhds hμBar)).mono fun _ ht ↦ ht.le
  rw [tendsto_matrix_iff]; intro p q
  exact tendsto_of_eventually_abs_sub_le hμ ((hCent.and hμ_ev).mono fun t ⟨hc, hm⟩ ↦
    (hErr (β t) (z t) (s₁ t) (s₂ t) (y₁ t) (y₂ t) (ν₁ t) (ν₂ t) hc hm).2.2 p q)

/-! ### Part 4: Active Gram Matrix $Q^\star$, Characteristic Polynomial, Multiplicity of $1$, and
Limiting Spectrum -/

/-- Active Gram matrix $Q^\star = N_{\mathcal{A}}^\top N_{\mathcal{A}} =
(M_\perp^\top M_\perp)_{\mathcal{A} \times \mathcal{A}}$ indexed by
`{j : Fin n // j ∈ activeVarSet βStar}`. -/
noncomputable def activeGramMatrix {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (βStar : Fin n → ℝ) :
    Matrix {j : Fin n // j ∈ activeVarSet βStar} {j : Fin n // j ∈ activeVarSet βStar} ℝ :=
  (activeSubmatrix Mperp (activeVarSet βStar))ᵀ * activeSubmatrix Mperp (activeVarSet βStar)

/-- Unfolding equation for `activeGramMatrix`. -/
theorem activeGramMatrix_def {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (βStar : Fin n → ℝ) :
    activeGramMatrix Mperp βStar =
      (activeSubmatrix Mperp (activeVarSet βStar))ᵀ *
        activeSubmatrix Mperp (activeVarSet βStar) := by rfl

/-- Entrywise evaluation of `activeGramMatrix` as the principal submatrix
$(M_\perp^\top M_\perp)_{\mathcal{A} \times \mathcal{A}}$. -/
@[simp, grind =]
theorem activeGramMatrix_apply {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (βStar : Fin n → ℝ)
    (j k : {i : Fin n // i ∈ activeVarSet βStar}) :
    activeGramMatrix Mperp βStar j k = (Mperpᵀ * Mperp) j.1 k.1 := by
  rw [activeGramMatrix_def]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, activeSubmatrix_apply]

/-- Symmetry of `activeGramMatrix`. -/
theorem isSymm_activeGramMatrix {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (βStar : Fin n → ℝ) :
    (activeGramMatrix Mperp βStar).IsSymm := by
  rw [activeGramMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Real Hermitian property of `activeGramMatrix`. -/
theorem isHermitian_activeGramMatrix {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (βStar : Fin n → ℝ) :
    (activeGramMatrix Mperp βStar).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.2 (isSymm_activeGramMatrix Mperp βStar)

/-- Quadratic form identity $v^\top Q^\star v = \|N_{\mathcal{A}} v\|_2^2$ for `activeGramMatrix`.
-/
theorem dotProduct_activeGramMatrix_mulVec {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (βStar : Fin n → ℝ)
    (v : {j : Fin n // j ∈ activeVarSet βStar} → ℝ) :
    v ⬝ᵥ (activeGramMatrix Mperp βStar *ᵥ v) =
      ∑ r : obs, ((activeSubmatrix Mperp (activeVarSet βStar) *ᵥ v) r) ^ 2 := by
  rw [activeGramMatrix_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]
  simp [dotProduct, sq]

/-- Positive semidefiniteness of `activeGramMatrix`. -/
theorem posSemidef_activeGramMatrix {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (βStar : Fin n → ℝ) :
    (activeGramMatrix Mperp βStar).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_activeGramMatrix Mperp βStar)
    fun v ↦ ?_
  rw [star_trivial, dotProduct_activeGramMatrix_mulVec]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Strict positive definiteness of `activeGramMatrix` whenever `activeSubmatrix Mperp
(activeVarSet βStar)` has full column rank (`Function.Injective .mulVecLin`). -/
theorem posDef_activeGramMatrix {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (βStar : Fin n → ℝ)
    (hRank : Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin) :
    (activeGramMatrix Mperp βStar).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_activeGramMatrix Mperp βStar)
    fun v hv ↦ ?_
  rw [star_trivial, dotProduct_activeGramMatrix_mulVec]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun h0 ↦ hv ?_
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
    sq_nonneg ((activeSubmatrix Mperp (activeVarSet βStar) *ᵥ v) r)).1 h0.symm
  apply hRank
  ext r
  simpa only [Matrix.mulVecLin_apply, Pi.zero_apply, map_zero] using
    sq_eq_zero_iff.1 (hall r (Finset.mem_univ r))

private lemma activeVarSet_card_le {n : ℕ} (βStar : Fin n → ℝ) :
    (activeVarSet βStar).card ≤ n :=
  (Finset.card_le_univ (activeVarSet βStar)).trans_eq (Fintype.card_fin n)

/-- Characteristic polynomial factorization of the limiting $(1, 1)$ block:
`(limitPrecondBlock11 Mperp βStar).charpoly = (activeGramMatrix Mperp βStar).charpoly *
(Polynomial.X - 1) ^ (n - (activeVarSet βStar).card)`. -/
theorem charpoly_limitPrecondBlock11 {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (βStar : Fin n → ℝ) :
    (limitPrecondBlock11 Mperp βStar).charpoly =
      (activeGramMatrix Mperp βStar).charpoly *
        (Polynomial.X - 1) ^ (n - (activeVarSet βStar).card) := by
  let e : {i : Fin n // i ∈ activeVarSet βStar} ⊕ {i : Fin n // i ∉ activeVarSet βStar} ≃ Fin n :=
    Equiv.sumCompl (· ∈ activeVarSet βStar)
  let B₁₂ : Matrix {i : Fin n // i ∈ activeVarSet βStar}
      {i : Fin n // i ∉ activeVarSet βStar} ℝ :=
    fun j k ↦ (Mperpᵀ * Mperp) j.1 k.1
  have hreind :
      Matrix.reindex e.symm e.symm (limitPrecondBlock11 Mperp βStar) =
        Matrix.fromBlocks (activeGramMatrix Mperp βStar) B₁₂ 0
          (1 : Matrix {i : Fin n // i ∉ activeVarSet βStar}
            {i : Fin n // i ∉ activeVarSet βStar} ℝ) := by
    ext (j | j) (k | k)
    · change limitPrecondBlock11 Mperp βStar j.1 k.1 = activeGramMatrix Mperp βStar j k
      rw [limitPrecondBlock11_apply_of_mem_activeVarSet Mperp j.2, activeGramMatrix_apply]
    · change limitPrecondBlock11 Mperp βStar j.1 k.1 = (Mperpᵀ * Mperp) j.1 k.1
      exact limitPrecondBlock11_apply_of_mem_activeVarSet Mperp j.2 k.1
    · change limitPrecondBlock11 Mperp βStar j.1 k.1 = 0
      have hj0 : j.1 ∈ zeroVarSet βStar := notMem_activeVarSet_iff.1 j.2
      rw [limitPrecondBlock11_apply_of_mem_zeroVarSet Mperp hj0]
      exact Matrix.one_apply_ne fun hjk ↦ j.2 (hjk ▸ k.2)
    · change limitPrecondBlock11 Mperp βStar j.1 k.1 =
        (1 : Matrix {i : Fin n // i ∉ activeVarSet βStar}
          {i : Fin n // i ∉ activeVarSet βStar} ℝ) j k
      have hj0 : j.1 ∈ zeroVarSet βStar := notMem_activeVarSet_iff.1 j.2
      rw [limitPrecondBlock11_apply_of_mem_zeroVarSet Mperp hj0]
      simp [Matrix.one_apply, Subtype.ext_iff]
  have hcard : Fintype.card {i : Fin n // i ∉ activeVarSet βStar} =
      n - (activeVarSet βStar).card := by
    have hsum := Fintype.card_congr e
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at hsum
    omega
  rw [← Matrix.charpoly_reindex e.symm (limitPrecondBlock11 Mperp βStar), hreind,
    Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_one, hcard]

/-- Exact characteristic polynomial factorization of the $2n \times 2n$ limiting preconditioned KKT
matrix:
`(limitPrecondMatrix Mperp βStar).charpoly = (activeGramMatrix Mperp βStar).charpoly *
(Polynomial.X - 1) ^ (2 * n - (activeVarSet βStar).card)`. -/
theorem charpoly_limitPrecondMatrix {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (βStar : Fin n → ℝ) :
    (limitPrecondMatrix Mperp βStar).charpoly =
      (activeGramMatrix Mperp βStar).charpoly *
        (Polynomial.X - 1) ^ (2 * n - (activeVarSet βStar).card) := by
  have hle := activeVarSet_card_le βStar
  rw [limitPrecondMatrix_def, Matrix.charpoly_fromBlocks_zero₁₂,
    charpoly_limitPrecondBlock11, Matrix.charpoly_one, Fintype.card_fin, mul_assoc, ← pow_add]
  congr 2
  omega

/-- Exact algebraic multiplicity formula for eigenvalue $1$ of `limitPrecondMatrix`:
`(limitPrecondMatrix Mperp βStar).charpoly.rootMultiplicity 1 =
(activeGramMatrix Mperp βStar).charpoly.rootMultiplicity 1 +
(2 * n - (activeVarSet βStar).card)`. -/
theorem rootMultiplicity_one_limitPrecondMatrix {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (βStar : Fin n → ℝ) :
    (limitPrecondMatrix Mperp βStar).charpoly.rootMultiplicity 1 =
      (activeGramMatrix Mperp βStar).charpoly.rootMultiplicity 1 +
        (2 * n - (activeVarSet βStar).card) := by
  rw [charpoly_limitPrecondMatrix, ← Polynomial.C_1,
    Polynomial.rootMultiplicity_mul_X_sub_C_pow (Matrix.charpoly_monic _).ne_zero]

/-- Eigenvalue $1$ of `limitPrecondMatrix` has algebraic multiplicity at least
`2 * n - (activeVarSet βStar).card`. -/
theorem two_mul_sub_card_le_rootMultiplicity_one_limitPrecondMatrix
    {obs : Type*} [Fintype obs] {n : ℕ} (Mperp : Matrix obs (Fin n) ℝ) (βStar : Fin n → ℝ) :
    2 * n - (activeVarSet βStar).card ≤
      (limitPrecondMatrix Mperp βStar).charpoly.rootMultiplicity 1 := by
  rw [rootMultiplicity_one_limitPrecondMatrix]
  omega

/-- The algebraic multiplicity of eigenvalue $1$ in `limitPrecondMatrix` equals
`2 * n - (activeVarSet βStar).card` if and only if $1$ is not in the spectrum of
`activeGramMatrix Mperp βStar`. -/
theorem rootMultiplicity_one_limitPrecondMatrix_eq_iff
    {obs : Type*} [Fintype obs] {n : ℕ} (Mperp : Matrix obs (Fin n) ℝ) (βStar : Fin n → ℝ) :
    (limitPrecondMatrix Mperp βStar).charpoly.rootMultiplicity 1 =
        2 * n - (activeVarSet βStar).card ↔
      (1 : ℝ) ∉ spectrum ℝ (activeGramMatrix Mperp βStar) := by
  have hne : (activeGramMatrix Mperp βStar).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  rw [rootMultiplicity_one_limitPrecondMatrix, add_eq_right,
    Polynomial.rootMultiplicity_eq_zero_iff, Matrix.mem_spectrum_iff_isRoot_charpoly]
  exact ⟨fun h hroot ↦ hne (h hroot), fun hnot hroot ↦ (hnot hroot).elim⟩

/-- In positive dimension (`[NeZero n]`), the spectrum of `limitPrecondMatrix` decomposes as
`spectrum ℝ (limitPrecondMatrix Mperp βStar) = {1} ∪ spectrum ℝ (activeGramMatrix Mperp βStar)`. -/
theorem spectrum_limitPrecondMatrix_eq {obs : Type*} [Fintype obs] {n : ℕ} [NeZero n]
    (Mperp : Matrix obs (Fin n) ℝ) (βStar : Fin n → ℝ) :
    spectrum ℝ (limitPrecondMatrix Mperp βStar) =
      {1} ∪ spectrum ℝ (activeGramMatrix Mperp βStar) := by
  have hn_pos : 0 < n := NeZero.pos n
  have hle := activeVarSet_card_le βStar
  have hexp_ne : 2 * n - (activeVarSet βStar).card ≠ 0 := by omega
  ext μ
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    charpoly_limitPrecondMatrix, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one, mul_eq_zero, pow_eq_zero_iff hexp_ne, sub_eq_zero,
    Set.mem_union, Set.mem_singleton_iff]
  exact or_comm

/-- Under full column rank of `activeSubmatrix Mperp (activeVarSet βStar)`, every eigenvalue in
`spectrum ℝ (activeGramMatrix Mperp βStar)` is strictly positive. -/
theorem pos_of_mem_spectrum_activeGramMatrix {obs : Type*} [Fintype obs] {n : ℕ}
    {Mperp : Matrix obs (Fin n) ℝ} {βStar : Fin n → ℝ}
    (hRank : Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ (activeGramMatrix Mperp βStar)) :
    0 < μ := by
  by_contra! hle
  rw [spectrum.mem_iff] at hμ
  apply hμ
  have hPD := posDef_activeGramMatrix Mperp βStar hRank
  have heq :
      algebraMap ℝ
          (Matrix {j : Fin n // j ∈ activeVarSet βStar}
            {j : Fin n // j ∈ activeVarSet βStar} ℝ) μ -
        activeGramMatrix Mperp βStar =
      -(activeGramMatrix Mperp βStar + (-μ) • 1) := by
    rw [Algebra.algebraMap_eq_smul_one]
    ext j k
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [heq]
  refine IsUnit.neg ?_
  rcases isEmpty_or_nonempty {j : Fin n // j ∈ activeVarSet βStar} with hEmp | _
  · exact isUnit_of_subsingleton _
  · rcases hle.eq_or_lt with rfl | hneg
    · simpa using hPD.isUnit
    · exact (hPD.add (Matrix.PosDef.one.smul (neg_pos.2 hneg))).isUnit

/-- In positive dimension under full column rank of `activeSubmatrix Mperp (activeVarSet βStar)`,
every eigenvalue in `spectrum ℝ (limitPrecondMatrix Mperp βStar)` is strictly positive. -/
theorem pos_of_mem_spectrum_limitPrecondMatrix {obs : Type*} [Fintype obs] {n : ℕ} [NeZero n]
    {Mperp : Matrix obs (Fin n) ℝ} {βStar : Fin n → ℝ}
    (hRank : Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ (limitPrecondMatrix Mperp βStar)) :
    0 < μ := by
  rw [spectrum_limitPrecondMatrix_eq] at hμ
  rcases hμ with rfl | hQ
  · exact zero_lt_one
  · exact pos_of_mem_spectrum_activeGramMatrix hRank hQ

/-- Sparse-DFT witness on `observedSubmatrix 4 (by decide) {3}` (nonempty missing set `{3}`,
`lam = 1 / 2 > 0`) showing that a strictly complementary KKT solution `βStar = ![0, 0, 1, 0]`
with full-column-rank active submatrix `N_𝒜` and `(activeVarSet βStar).card = 1` can have
`1 ∈ spectrum ℝ (activeGramMatrix Mperp βStar)`, so the algebraic multiplicity of eigenvalue `1` in
`limitPrecondMatrix Mperp βStar` equals `8` rather than `2 * 4 - (activeVarSet βStar).card = 7`. -/
theorem errata_sec35_rootMultiplicity_one_counterexample :
    let hn : Even 4 := by decide
    let ℳ : Finset (Fin 4) := {3}
    let Mperp := observedSubmatrix 4 hn ℳ
    let βStar : Fin 4 → ℝ := ![0, 0, 1, 0]
    let b : {i : Fin 4 // i ∉ ℳ} → ℝ := Mperp *ᵥ ![0, 0, 3 / 2, 0]
    let ν₁Star : Fin 4 → ℝ := ![1 / 4, 1 / 4, 0, 1 / 4]
    let ν₂Star : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 2, 1 / 4]
    ℳ.Nonempty ∧
    IsKKTSolution Mperp b (1 / 2) βStar ![0, 0, 1, 0] ![0, 0, 2, 0] 0 ν₁Star ν₂Star ν₁Star ν₂Star ∧
    HoldsSCS ![0, 0, 2, 0] 0 ν₁Star ν₂Star ∧
    Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin ∧
    (activeVarSet βStar).card = 1 ∧
    (limitPrecondMatrix Mperp βStar).charpoly.rootMultiplicity 1 = 8 ∧
    (limitPrecondMatrix Mperp βStar).charpoly.rootMultiplicity 1 ≠
      2 * 4 - (activeVarSet βStar).card := by
  dsimp only
  set hn : Even 4 := by decide
  set ℳ : Finset (Fin 4) := {3}
  set Mperp := observedSubmatrix 4 hn ℳ
  set βStar : Fin 4 → ℝ := ![0, 0, 1, 0]
  set b : {i : Fin 4 // i ∉ ℳ} → ℝ := Mperp *ᵥ ![0, 0, 3 / 2, 0]
  set ν₁Star : Fin 4 → ℝ := ![1 / 4, 1 / 4, 0, 1 / 4]
  set ν₂Star : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 2, 1 / 4]
  have hmiss : ∀ c : ℝ, missingSubmatrix 4 hn ℳ *ᵥ (![0, 0, c, 0] : Fin 4 → ℝ) = 0 := fun c ↦ by
    ext r
    have hr : r.1 = 3 := Finset.mem_singleton.mp r.2
    simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      missingSubmatrix_apply, hr, realIdftMatrix_four_eq hn]
    norm_num
  have hgram_col2 : ∀ c : ℝ,
      (Mperpᵀ * Mperp) *ᵥ (![0, 0, c, 0] : Fin 4 → ℝ) = ![0, 0, c, 0] := fun c ↦ by
    have hpart := congr_arg (· *ᵥ (![0, 0, c, 0] : Fin 4 → ℝ))
      (transpose_observedSubmatrix_mul_add_transpose_missingSubmatrix_mul 4 hn ℳ)
    simpa only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hmiss c, Matrix.mulVec_zero, add_zero,
      Matrix.one_mulVec] using hpart
  have hAct : activeVarSet βStar = {2} := by
    ext j; fin_cases j <;> simp [βStar, mem_activeVarSet]
  have hcard : (activeVarSet βStar).card = 1 := by rw [hAct]; rfl
  have hg : Mperpᵀ *ᵥ (Mperp *ᵥ βStar - b) = ![0, 0, -(1 / 2 : ℝ), 0] := by
    have hsub : Mperp *ᵥ βStar - b = Mperp *ᵥ (![0, 0, -(1 / 2 : ℝ), 0] : Fin 4 → ℝ) := by
      rw [← Matrix.mulVec_sub]; congr 1; ext j; fin_cases j <;> simp [βStar]; norm_num
    rw [hsub, Matrix.mulVec_mulVec, hgram_col2]
  have hKKT : IsKKTSolution Mperp b (1 / 2) βStar ![0, 0, 1, 0] ![0, 0, 2, 0] 0
      ν₁Star ν₂Star ν₁Star ν₂Star := by
    rw [isKKTSolution_def, hg]
    refine ⟨?_, ?_, sub_self _, sub_self _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
      fin_cases j <;> simp [ν₁Star, ν₂Star]
    · ext j; simp only [Pi.sub_apply, Pi.zero_apply]
      fin_cases j <;> simp [ν₁Star, ν₂Star] <;> norm_num
    · ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
      fin_cases j <;> simp [βStar]; norm_num
    · ext j; simp only [Pi.sub_apply, Pi.zero_apply]; fin_cases j <;> simp [βStar]
    · intro j; fin_cases j <;> simp
    · intro j; fin_cases j <;> simp [ν₁Star]
    · simp [dotProduct, Fin.sum_univ_four, ν₁Star]
    · intro j; simp
    · intro j; fin_cases j <;> simp [ν₂Star]
    · simp [dotProduct, ν₂Star]
  have hSCS : HoldsSCS (![0, 0, 2, 0] : Fin 4 → ℝ) 0 ν₁Star ν₂Star := by
    rw [holdsSCS_def]; intro j; fin_cases j <;> simp [ν₁Star, ν₂Star]
  have hRank : Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin := by
    intro v₁ v₂ hv
    have hv0 : activeSubmatrix Mperp (activeVarSet βStar) *ᵥ (v₁ - v₂) = 0 := by
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_sub] using sub_eq_zero.2 hv
    have h2 : (2 : Fin 4) ∈ activeVarSet βStar := by rw [hAct]; simp
    set c : ℝ := (v₁ - v₂) ⟨2, h2⟩
    have huniv : (Finset.univ : Finset {j : Fin 4 // j ∈ activeVarSet βStar}) = {⟨2, h2⟩} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subtype.ext (Finset.mem_singleton.mp (hAct ▸ x.2))
    have hMc : Mperp *ᵥ (![0, 0, c, 0] : Fin 4 → ℝ) = 0 := by
      rw [← hv0]; ext r
      have hsum : ∑ j : {j : Fin 4 // j ∈ activeVarSet βStar}, Mperp r j.1 * (v₁ - v₂) j =
          Mperp r 2 * c := by rw [huniv, Finset.sum_singleton]
      simp only [Matrix.mulVec, dotProduct, activeSubmatrix_apply, Fin.sum_univ_four, hsum]
      norm_num
    have hc0 : (![0, 0, c, 0] : Fin 4 → ℝ) 2 = 0 := by
      have h0 := hgram_col2 c
      rw [← Matrix.mulVec_mulVec, hMc, Matrix.mulVec_zero] at h0
      exact congr_fun h0.symm 2
    ext x
    rw [show x = ⟨2, h2⟩ from Subtype.ext (Finset.mem_singleton.mp (hAct ▸ x.2))]
    exact sub_eq_zero.1 (by simpa [c, Pi.sub_apply] using hc0)
  have hQ_one : activeGramMatrix Mperp βStar = 1 := by
    ext j k
    have hj : j.1 = 2 := Finset.mem_singleton.mp (hAct ▸ j.2)
    have hk : k.1 = 2 := Finset.mem_singleton.mp (hAct ▸ k.2)
    have hjk : j = k := Subtype.ext (hj.trans hk.symm)
    subst hjk
    rw [activeGramMatrix_apply, Matrix.one_apply_eq, hj]
    have h2 := congr_fun (hgram_col2 1) 2
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h2
  have hcard_sub : Fintype.card {j : Fin 4 // j ∈ activeVarSet βStar} = 1 := by
    rw [Fintype.card_coe, hcard]
  have hmultQ : (activeGramMatrix Mperp βStar).charpoly.rootMultiplicity 1 = 1 := by
    rw [hQ_one, Matrix.charpoly_one, hcard_sub, pow_one,
      show (1 : Polynomial ℝ) = Polynomial.C 1 from rfl, Polynomial.rootMultiplicity_X_sub_C]
    simp
  have hmult : (limitPrecondMatrix Mperp βStar).charpoly.rootMultiplicity 1 = 8 := by
    rw [rootMultiplicity_one_limitPrecondMatrix, hmultQ, hcard]
  exact ⟨⟨3, by simp [ℳ]⟩, hKKT, hSCS, hRank, hcard, hmult, by omega⟩

/-- Sparse-DFT witness on `observedSubmatrix 4 (by decide) {3}` (nonempty missing set `{3}`,
`lam = 1 / 2 > 0`) exhibiting a strictly complementary KKT solution `βStar = ![0, 0, 1, 0]` with
full-column-rank active submatrix `N_𝒜` at which the sixth Newton equality residual
`(kktNewtonRHS ...).2.2.2.2.2 = zStar - βStar - s₂Star` vanishes whereas `zStar + βStar - s₂Star`
is nonzero. -/
theorem errata_sec34_kktNewtonRHS_r6_counterexample :
    let hn : Even 4 := by decide
    let ℳ : Finset (Fin 4) := {3}
    let Mperp := observedSubmatrix 4 hn ℳ
    let lam : ℝ := 1 / 2
    let βStar : Fin 4 → ℝ := ![0, 0, 1, 0]
    let zStar : Fin 4 → ℝ := ![0, 0, 1, 0]
    let s₁Star : Fin 4 → ℝ := ![0, 0, 2, 0]
    let s₂Star : Fin 4 → ℝ := 0
    let b : {i : Fin 4 // i ∉ ℳ} → ℝ := Mperp *ᵥ ![0, 0, 3 / 2, 0]
    let ν₁Star : Fin 4 → ℝ := ![1 / 4, 1 / 4, 0, 1 / 4]
    let ν₂Star : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 2, 1 / 4]
    0 < lam ∧ ℳ.Nonempty ∧ Mperp * Mperpᵀ = 1 ∧
    IsKKTSolution Mperp b lam βStar zStar s₁Star s₂Star ν₁Star ν₂Star ν₁Star ν₂Star ∧
    HoldsSCS s₁Star s₂Star ν₁Star ν₂Star ∧
    Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin ∧
    (kktNewtonRHS Mperp b lam βStar zStar s₁Star s₂Star ν₁Star ν₂Star ν₁Star ν₂Star).2.2.2.2.2 =
      0 ∧
    zStar + βStar - s₂Star ≠ 0 := by
  dsimp only
  obtain ⟨hMne, hKKT, hSCS, hRank, -, -, -⟩ := errata_sec35_rootMultiplicity_one_counterexample
  refine ⟨by norm_num, hMne, observedSubmatrix_mul_transpose 4 (by decide) {3},
    hKKT, hSCS, hRank, ?_, ?_⟩
  · rw [kktNewtonRHS_def]; ext j; fin_cases j <;> simp
  · intro h; have h2 := congr_fun h 2; simp at h2

end Papers.arxiv_2502_04217
