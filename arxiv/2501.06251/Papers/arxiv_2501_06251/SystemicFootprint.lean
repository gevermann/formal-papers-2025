module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indira Chatterji, Ariadna Fossas Tenas,
   Elise Raphael, "Under the hood of a carbon footprint calculator", arXiv:2501.06251,
   https://arxiv.org/abs/2501.06251. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2501_06251.InputOutput

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.MetricSpace.Basic

/-!
# Inverse Sensitivity and Added-Value Footprint Attribution

This module formalizes the topological genericity of Leontief matrix invertibility, the numerical
instability of Leontief inverses near unit eigenvalues, and added-value carbon footprint
attribution studied by Indira Chatterji, Ariadna Fossas Tenas, and Elise Raphael in
*Under the hood of a carbon footprint calculator* (`arXiv:2501.06251`), proved using
standard Lean axioms.

Building on `Papers.arxiv_2501_06251.InputOutput`, we establish:

* **Generic invertibility**: in the entrywise Euclidean topology on $M_n(\mathbb{R})$, both the set
  of invertible matrices and the set of matrices $A$ for which $I - A$ is invertible are open and
  dense.
* **Instability of Leontief inverses near eigenvalue $1$**: for every $n \ge 1$, $\varepsilon > 0$,
  and threshold $M \in \mathbb{R}$, there exist matrices $A, B \in M_n(\mathbb{R})$ with common
  nonzero eigenvector, eigenvalues $\mu_1, \mu_2 \in (1 - \varepsilon, 1)$, entrywise distance
  $|A_{ij} - B_{ij}| < \varepsilon$, and Leontief inverse separation
  $|((I - A)^{-1})_{ij} - ((I - B)^{-1})_{ij}| > M$ for all $i, j$. Moreover, this phenomenon is
  realized by strictly positive closed Input-Output economies whose total consumer intensities also
  separate by more than $M$ in every sector.
* **Total systemic vector and commutator identity**: the literal row vector
  $Y = F (I - A^t)^{-1}$ satisfies the exact discrepancy identity
  $\langle Y, V \rangle - |E| = \langle Y, (A^t D_T - D_T A^t) \mathbf{1} \rangle$, which vanishes
  whenever $D_T$ commutes with $A^t$ (in particular when all sector totals $T_i$ coincide or when
  $n \le 1$), and differs from $|E|$ on strictly positive closed economies for every $n \ge 2$.
* **Supply-side allocation matrix and repaired added-value intensity**: the Ghosh allocation matrix
  $B = C^t D_T^{-1} = D_T A^t D_T^{-1}$ satisfies $V = (I - B) T$, and the value-added intensity
  vector $\widetilde{Y} = F (I - B)^{-1} = E (I - A^t)^{-1} D_T^{-1}$ satisfies
  $\langle \widetilde{Y}, V \rangle = |E|$ for every $n$ and all nonzero sector totals $T$,
  together with unconditional productive-economy corollaries and Neumann series expansions.

## Main declarations

* `Papers.arxiv_2501_06251.isOpen_setOf_isUnit_one_sub`,
  `Papers.arxiv_2501_06251.dense_setOf_isUnit_one_sub`,
  `Papers.arxiv_2501_06251.isOpen_setOf_isUnit_matrix`,
  `Papers.arxiv_2501_06251.dense_setOf_isUnit_matrix`: openness and density of invertible
  matrices and Leontief-invertible matrices $I - A$ in $M_n(\mathbb{R})$.
* `Papers.arxiv_2501_06251.isUnit_one_sub_transpose_iff`: transpose invariance
  $\mathrm{IsUnit}(I - A^t) \iff \mathrm{IsUnit}(I - A)$.
* `Papers.arxiv_2501_06251.exists_close_matrices_large_leontief_inv_dist`,
  `Papers.arxiv_2501_06251.exists_close_closed_economies_large_inv_and_intensity_dist`:
  arbitrarily large sensitivity of $(I - A)^{-1}$ and total carbon intensity under
  $\varepsilon$-small perturbations near eigenvalue $1$.
* `Papers.arxiv_2501_06251.systemicVector`: literal systemic row vector
  $Y = F (I - A^t)^{-1}$.
* `Papers.arxiv_2501_06251.addedValue_eq_diagonal_mul_one_sub_transpose_mulVec`: input-balance
  identity $V = D_T (I - A^t) \mathbf{1}$.
* `Papers.arxiv_2501_06251.dotProduct_systemicVector_addedValue_sub_totalFootprint`: exact
  commutator discrepancy $\langle Y, V \rangle - |E| =
  \langle Y, (A^t D_T - D_T A^t) \mathbf{1} \rangle$.
* `Papers.arxiv_2501_06251.dotProduct_systemicVector_addedValue_of_comm`,
  `Papers.arxiv_2501_06251.dotProduct_systemicVector_addedValue_of_const_total`,
  `Papers.arxiv_2501_06251.dotProduct_systemicVector_addedValue_of_le_one`: sufficiency
  conditions under which $\langle Y, V \rangle = |E|$.
* `Papers.arxiv_2501_06251.counterexampleTransactions`,
  `Papers.arxiv_2501_06251.counterexampleDemand`,
  `Papers.arxiv_2501_06251.counterexampleAddedValue`,
  `Papers.arxiv_2501_06251.counterexampleTotal`,
  `Papers.arxiv_2501_06251.counterexampleEmissions`,
  `Papers.arxiv_2501_06251.dotProduct_systemicVector_counterexample_ne`,
  `Papers.arxiv_2501_06251.exists_pos_closed_economy_systemicVector_ne_totalFootprint`,
  `Papers.arxiv_2501_06251.exists_pos_closed_economy_systemicVector_ne_totalFootprint_of_two_le`:
  strictly positive closed-economy counterexamples with $\langle Y, V \rangle \ne |E|$.
* `Papers.arxiv_2501_06251.allocationMatrix`: Ghosh supply-side allocation matrix
  $B_{ij} = C_{ji} / T_j$.
* `Papers.arxiv_2501_06251.valueAddedIntensity`: repaired value-added intensity vector
  $\widetilde{Y} = F (I - B)^{-1}$.
* `Papers.arxiv_2501_06251.valueAddedIntensity_eq_vecMul_transpose_inv`: explicit formula
  $\widetilde{Y} = E (I - A^t)^{-1} D_T^{-1}$.
* `Papers.arxiv_2501_06251.dotProduct_valueAddedIntensity_addedValue`,
  `Papers.arxiv_2501_06251.dotProduct_valueAddedIntensity_addedValue_of_pos_addedValue`,
  `Papers.arxiv_2501_06251.dotProduct_valueAddedIntensity_addedValue_of_pos_demand`:
  added-value footprint consistency $\langle \widetilde{Y}, V \rangle = |E|$.
* `Papers.arxiv_2501_06251.valueAddedIntensity_eq_tsum_of_pos_addedValue`,
  `Papers.arxiv_2501_06251.valueAddedIntensity_eq_tsum_of_pos_demand`: Neumann series expansions
  $\widetilde{Y} = \sum_{k=0}^\infty F B^k$.

## Source correspondence

Corresponds to the invertibility remark on line 95, subsection *Inverses* (line 115), and
subsection *Added value* (lines 117--123) of `SympaCO2.tex` (`arXiv:2501.06251`). See `README.md`
for formalization notes on the added-value formulation.
-/

public section

namespace Papers.arxiv_2501_06251

open scoped Matrix

/-! ### Generic invertibility of matrices and of $I - A$ -/

/-- In `Matrix (Fin n) (Fin n) ℝ`, the set of matrices `A` for which the Leontief matrix `1 - A` is
invertible is open. -/
theorem isOpen_setOf_isUnit_one_sub {n : ℕ} :
    IsOpen {A : Matrix (Fin n) (Fin n) ℝ | IsUnit (1 - A)} := by
  have hset : {A : Matrix (Fin n) (Fin n) ℝ | IsUnit (1 - A)} =
      (fun A : Matrix (Fin n) (Fin n) ℝ ↦ (1 - A).det) ⁻¹' ({0}ᶜ : Set ℝ) := by
    ext A
    simp [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [hset]
  exact isOpen_compl_singleton.preimage ((continuous_const.sub continuous_id).matrix_det)

/-- In `Matrix (Fin n) (Fin n) ℝ`, the set of matrices `A` for which the Leontief matrix `1 - A` is
invertible is dense. -/
theorem dense_setOf_isUnit_one_sub {n : ℕ} :
    Dense {A : Matrix (Fin n) (Fin n) ℝ | IsUnit (1 - A)} := by
  rw [dense_iff_inter_open]
  intro U hU ⟨A, hAU⟩
  let γ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ A - t • 1
  have hγ : Continuous γ :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have h0 : (0 : ℝ) ∈ γ ⁻¹' U := by
    simpa [γ] using hAU
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hU.preimage hγ) 0 h0
  have hfin : {t : ℝ | (A - 1).charpoly.IsRoot t}.Finite :=
    Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic (A - 1)).ne_zero
  obtain ⟨t, htIoo, htroot⟩ := ((Set.Ioo_infinite hδ).sdiff hfin).nonempty
  refine ⟨γ t, ?_, ?_⟩
  · apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos htIoo.1]
    exact htIoo.2
  · rw [Set.mem_ofPred_eq, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have heval : (A - 1).charpoly.eval t ≠ 0 := htroot
    rw [Matrix.eval_charpoly] at heval
    have hmat : Matrix.scalar (Fin n) t - (A - 1) = 1 - γ t := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [γ]
        ring
      · simp [γ, hij]
    rwa [hmat] at heval

/-- In `Matrix (Fin n) (Fin n) ℝ`, the set of invertible matrices is open. -/
theorem isOpen_setOf_isUnit_matrix {n : ℕ} :
    IsOpen {M : Matrix (Fin n) (Fin n) ℝ | IsUnit M} := by
  have hset : {M : Matrix (Fin n) (Fin n) ℝ | IsUnit M} =
      (fun M : Matrix (Fin n) (Fin n) ℝ ↦ 1 - M) ⁻¹'
        {A : Matrix (Fin n) (Fin n) ℝ | IsUnit (1 - A)} := by
    ext M
    simp
  rw [hset]
  exact isOpen_setOf_isUnit_one_sub.preimage (continuous_const.sub continuous_id)

/-- In `Matrix (Fin n) (Fin n) ℝ`, the set of invertible matrices is dense. -/
theorem dense_setOf_isUnit_matrix {n : ℕ} :
    Dense {M : Matrix (Fin n) (Fin n) ℝ | IsUnit M} := by
  rw [dense_iff_inter_open]
  intro U hU ⟨M, hMU⟩
  have hopen : IsOpen ((fun A : Matrix (Fin n) (Fin n) ℝ ↦ 1 - A) ⁻¹' U) :=
    hU.preimage (continuous_const.sub continuous_id)
  have hne : ((fun A : Matrix (Fin n) (Fin n) ℝ ↦ 1 - A) ⁻¹' U).Nonempty :=
    ⟨1 - M, by simpa using hMU⟩
  obtain ⟨A, hAU, hA⟩ := dense_iff_inter_open.mp dense_setOf_isUnit_one_sub _ hopen hne
  exact ⟨1 - A, hAU, hA⟩

/-! ### Instability of Leontief inverses near eigenvalue $1$ -/

/-- Private rank-one idempotent matrix with all entries equal to `1 / n`. -/
private noncomputable def uniformProjection (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun _ _ ↦ (1 : ℝ) / n

/-- Entrywise evaluation of `uniformProjection`. -/
private lemma uniformProjection_apply {n : ℕ} (i j : Fin n) :
    uniformProjection n i j = (1 : ℝ) / n := by
  rfl

/-- Idempotence $P^2 = P$ of `uniformProjection n` for `0 < n`. -/
private lemma uniformProjection_mul_self {n : ℕ} (hn : 0 < n) :
    uniformProjection n * uniformProjection n = uniformProjection n := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext i k
  simp only [Matrix.mul_apply, uniformProjection_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The all-ones vector is a unit eigenvector of `uniformProjection n` for `0 < n`. -/
private lemma uniformProjection_mulVec_one {n : ℕ} (hn : 0 < n) :
    (uniformProjection n).mulVec 1 = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext i
  simp only [Matrix.mulVec, dotProduct, uniformProjection_apply, Pi.one_apply, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_one_div_cancel hn0

/-- Explicit right-inverse identity `(1 - (1 - δ) • P) * (1 + ((1 - δ) / δ) • P) = 1` for the
rank-one projection `P = uniformProjection n` whenever `0 < n` and `δ ≠ 0`. -/
private lemma one_sub_smul_uniformProjection_mul_inv {n : ℕ} (hn : 0 < n)
    {δ : ℝ} (hδ : δ ≠ 0) :
    (1 - (1 - δ) • uniformProjection n) *
        (1 + ((1 - δ) / δ) • uniformProjection n) = 1 := by
  let P := uniformProjection n
  have hPP : P * P = P := uniformProjection_mul_self hn
  have hcalc : (1 - (1 - δ) • P) * (1 + ((1 - δ) / δ) • P) =
      1 + (((1 - δ) / δ - (1 - δ) - (1 - δ) * ((1 - δ) / δ)) • P) := by
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hPP]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hcoeff : (1 - δ) / δ - (1 - δ) - (1 - δ) * ((1 - δ) / δ) = 0 := by
    field_simp
    ring
  rw [hcalc, hcoeff, zero_smul, add_zero]

/-- Invertibility and closed-form Leontief inverse `(1 - (1 - δ) • P)⁻¹ = 1 + ((1 - δ) / δ) • P`
for `P = uniformProjection n` whenever `0 < n` and `δ ≠ 0`. -/
private lemma isUnit_and_inv_one_sub_smul_uniformProjection {n : ℕ} (hn : 0 < n)
    {δ : ℝ} (hδ : δ ≠ 0) :
    IsUnit (1 - (1 - δ) • uniformProjection n) ∧
      (1 - (1 - δ) • uniformProjection n)⁻¹ =
        1 + ((1 - δ) / δ) • uniformProjection n := by
  have hmul := one_sub_smul_uniformProjection_mul_inv hn hδ
  refine ⟨IsUnit.of_mul_eq_one _ hmul, Matrix.inv_eq_right_inv hmul⟩

/-- Shared perturbation parameter `δ > 0` for `uniformProjection n` simultaneously ensuring
entrywise closeness `< ε` and Leontief inverse entry separation `> M`. -/
private lemma exists_perturbation_uniformProjection {n : ℕ} (hn : 0 < n)
    (ε M : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ δ ≤ ε / 2 ∧ M < 1 / (n * δ) ∧
      (∀ i j : Fin n,
        |((1 - δ) • uniformProjection n) i j -
          ((1 - δ / 2) • uniformProjection n) i j| < ε) ∧
      (∀ i j : Fin n,
        M < |(1 - (1 - δ) • uniformProjection n)⁻¹ i j -
          (1 - (1 - δ / 2) • uniformProjection n)⁻¹ i j|) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge_one : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  let K : ℝ := max (|M| + 1) 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_lt_K : M < K :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_abs_self M) (lt_add_one |M|)) (le_max_left _ _)
  let δ : ℝ := min (1 / 4) (min (ε / 2) (1 / (2 * n * K)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (half_pos hε) (by positivity))
  have hδ_le_qtr : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le_eps : δ ≤ ε / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_le_inv : δ ≤ 1 / (2 * n * K) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hK_lt : K < 1 / (n * δ) := by
    have hnδ_le : n * δ ≤ 1 / (2 * K) := by
      calc
        n * δ ≤ n * (1 / (2 * n * K)) :=
          mul_le_mul_of_nonneg_left hδ_le_inv hn_pos.le
        _ = 1 / (2 * K) := by field_simp
    have hrec : 2 * K ≤ 1 / (n * δ) := by
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hnδ_le (by positivity : 0 ≤ 2 * K)
      rwa [mul_one_div_cancel (by positivity : 2 * K ≠ 0)] at this
    exact lt_of_lt_of_le (by linarith) hrec
  have hM_lt : M < 1 / (n * δ) := lt_trans hM_lt_K hK_lt
  obtain ⟨_, hinv₁⟩ := isUnit_and_inv_one_sub_smul_uniformProjection hn hδ_pos.ne'
  obtain ⟨_, hinv₂⟩ := isUnit_and_inv_one_sub_smul_uniformProjection hn (half_pos hδ_pos).ne'
  refine ⟨δ, hδ_pos, hδ_le_qtr, hδ_le_eps, hM_lt, ?_, ?_⟩
  · intro i j
    have hdiff : ((1 - δ) • uniformProjection n) i j -
        ((1 - δ / 2) • uniformProjection n) i j = -(δ / (2 * n)) := by
      simp only [Matrix.smul_apply, uniformProjection_apply, smul_eq_mul]
      ring
    rw [hdiff, abs_neg, abs_of_pos (by positivity)]
    have hle : δ / (2 * n) ≤ δ / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  · intro i j
    have hdiff : (1 - (1 - δ) • uniformProjection n)⁻¹ i j -
        (1 - (1 - δ / 2) • uniformProjection n)⁻¹ i j = -(1 / (n * δ)) := by
      rw [hinv₁, hinv₂]
      simp only [Matrix.add_apply, Matrix.smul_apply, uniformProjection_apply, smul_eq_mul]
      have hδ0 : δ ≠ 0 := hδ_pos.ne'
      field_simp
      ring
    rw [hdiff, abs_neg, abs_of_pos (by positivity)]
    exact hM_lt

/-- Sensitivity of Leontief inverses near eigenvalue `1`: for any positive dimension `n > 0`,
tolerance `ε > 0`, and bound `M : ℝ`, there exist matrices `A, B : Matrix (Fin n) (Fin n) ℝ`,
eigenvalues `μ₁, μ₂ ∈ (1 - ε, 1)` sharing a common nonzero eigenvector `v`, such that `1 - A` and
`1 - B` are invertible, every entry satisfies `|A i j - B i j| < ε`, and every entry of the
Leontief inverses satisfies `M < |(1 - A)⁻¹ i j - (1 - B)⁻¹ i j|`. -/
theorem exists_close_matrices_large_leontief_inv_dist {n : ℕ} (hn : 0 < n)
    (ε M : ℝ) (hε : 0 < ε) :
    ∃ (A B : Matrix (Fin n) (Fin n) ℝ) (μ₁ μ₂ : ℝ) (v : Fin n → ℝ),
      v ≠ 0 ∧
      1 - ε < μ₁ ∧ μ₁ < 1 ∧
      1 - ε < μ₂ ∧ μ₂ < 1 ∧
      A.mulVec v = μ₁ • v ∧
      B.mulVec v = μ₂ • v ∧
      IsUnit (1 - A) ∧ IsUnit (1 - B) ∧
      (∀ i j, |A i j - B i j| < ε) ∧
      (∀ i j, M < |(1 - A)⁻¹ i j - (1 - B)⁻¹ i j|) := by
  obtain ⟨δ, hδ_pos, _, hδ_le_eps, _, hAB_close, hinv_far⟩ :=
    exists_perturbation_uniformProjection hn ε M hε
  obtain ⟨huA, _⟩ := isUnit_and_inv_one_sub_smul_uniformProjection hn hδ_pos.ne'
  obtain ⟨huB, _⟩ := isUnit_and_inv_one_sub_smul_uniformProjection hn (half_pos hδ_pos).ne'
  have hv_ne : (1 : Fin n → ℝ) ≠ 0 := fun h0 ↦ by
    have := congr_fun h0 ⟨0, hn⟩
    norm_num at this
  have hP1 : (uniformProjection n).mulVec 1 = 1 := uniformProjection_mulVec_one hn
  refine ⟨(1 - δ) • uniformProjection n, (1 - δ / 2) • uniformProjection n,
    1 - δ, 1 - δ / 2, 1, hv_ne, by linarith, by linarith, by linarith, by linarith,
    by simp [Matrix.smul_mulVec, hP1], by simp [Matrix.smul_mulVec, hP1],
    huA, huB, hAB_close, hinv_far⟩

/-- Economic instability near eigenvalue `1`: for every `n > 0`, tolerance `ε > 0`, and threshold
`M : ℝ`, there exist two strictly positive closed Input-Output economies
`(C₁, D₁, V₁, T₁)` and `(C₂, D₂, V₂, T₂)` with common strictly positive direct emissions `E` such
that all observable economic entries and technical coefficients are within `ε`, while every entry
of the Leontief inverses and every sector's total carbon intensity differ by more than `M`. -/
theorem exists_close_closed_economies_large_inv_and_intensity_dist {n : ℕ} (hn : 0 < n)
    (ε M : ℝ) (hε : 0 < ε) :
    ∃ (C₁ C₂ : Matrix (Fin n) (Fin n) ℝ) (D₁ D₂ V₁ V₂ T₁ T₂ E : Fin n → ℝ),
      (∀ i j, 0 < C₁ i j) ∧ (∀ i j, 0 < C₂ i j) ∧
      (∀ i, 0 < D₁ i) ∧ (∀ i, 0 < D₂ i) ∧
      (∀ i, 0 < V₁ i) ∧ (∀ i, 0 < V₂ i) ∧
      (∀ i, 0 < T₁ i) ∧ (∀ i, 0 < T₂ i) ∧
      (∀ i, 0 < E i) ∧
      (∀ i, T₁ i = ∑ j, C₁ i j + D₁ i) ∧
      (∀ i, T₁ i = V₁ i + ∑ j, C₁ j i) ∧
      (∀ i, T₂ i = ∑ j, C₂ i j + D₂ i) ∧
      (∀ i, T₂ i = V₂ i + ∑ j, C₂ j i) ∧
      (∀ i j, |C₁ i j - C₂ i j| < ε) ∧
      (∀ i, |D₁ i - D₂ i| < ε) ∧
      (∀ i, |V₁ i - V₂ i| < ε) ∧
      (∀ i, |T₁ i - T₂ i| < ε) ∧
      (∀ i j, |technicalMatrix C₁ T₁ i j - technicalMatrix C₂ T₂ i j| < ε) ∧
      (∀ i j, M < |(1 - technicalMatrix C₁ T₁)⁻¹ i j - (1 - technicalMatrix C₂ T₂)⁻¹ i j|) ∧
      (∀ i, M < |totalIntensity (directIntensity E T₁) (technicalMatrix C₁ T₁) i -
        totalIntensity (directIntensity E T₂) (technicalMatrix C₂ T₂) i|) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge_one : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  obtain ⟨δ, hδ_pos, hδ_le_qtr, hδ_le_eps, hM_lt, hCdiff, hinv_far⟩ :=
    exists_perturbation_uniformProjection hn ε M hε
  obtain ⟨_, hinv₁⟩ := isUnit_and_inv_one_sub_smul_uniformProjection hn hδ_pos.ne'
  obtain ⟨_, hinv₂⟩ := isUnit_and_inv_one_sub_smul_uniformProjection hn (half_pos hδ_pos).ne'
  let P := uniformProjection n
  let C₁ : Matrix (Fin n) (Fin n) ℝ := (1 - δ) • P
  let C₂ : Matrix (Fin n) (Fin n) ℝ := (1 - δ / 2) • P
  let D₁ : Fin n → ℝ := fun _ ↦ δ
  let D₂ : Fin n → ℝ := fun _ ↦ δ / 2
  let T : Fin n → ℝ := 1
  let E : Fin n → ℝ := 1
  have htech₁ : technicalMatrix C₁ T = C₁ := by ext i j; simp [T]
  have htech₂ : technicalMatrix C₂ T = C₂ := by ext i j; simp [T]
  have hbal₁ : ∀ i, T i = ∑ j, C₁ i j + D₁ i := by
    intro i
    simp only [T, D₁, C₁, P, Pi.one_apply, Matrix.smul_apply, uniformProjection_apply,
      smul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hbal₂ : ∀ i, T i = ∑ j, C₂ i j + D₂ i := by
    intro i
    simp only [T, D₂, C₂, P, Pi.one_apply, Matrix.smul_apply, uniformProjection_apply,
      smul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hDdiff : ∀ i, |D₁ i - D₂ i| < ε := fun _ ↦ by
    rw [(by ring : δ - δ / 2 = δ / 2), abs_of_pos (half_pos hδ_pos)]
    linarith
  refine ⟨C₁, C₂, D₁, D₂, D₁, D₂, T, T, E,
    ?_, ?_, fun _ ↦ hδ_pos, fun _ ↦ half_pos hδ_pos, fun _ ↦ hδ_pos, fun _ ↦ half_pos hδ_pos,
    fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one,
    hbal₁, fun i ↦ by rw [add_comm]; exact hbal₁ i,
    hbal₂, fun i ↦ by rw [add_comm]; exact hbal₂ i,
    hCdiff, hDdiff, hDdiff, fun _ ↦ by simpa using hε,
    fun i j ↦ by rw [htech₁, htech₂]; exact hCdiff i j,
    fun i j ↦ by rw [htech₁, htech₂]; exact hinv_far i j, ?_⟩
  · intro i j
    simp only [C₁, P, Matrix.smul_apply, uniformProjection_apply, smul_eq_mul]
    exact mul_pos (by linarith) (div_pos zero_lt_one hn_pos)
  · intro i j
    simp only [C₂, P, Matrix.smul_apply, uniformProjection_apply, smul_eq_mul]
    exact mul_pos (by linarith) (div_pos zero_lt_one hn_pos)
  · intro i
    rw [htech₁, htech₂, totalIntensity_apply, totalIntensity_apply]
    have hX₁ : (∑ j, directIntensity E T j * (1 - C₁)⁻¹ j i) = 1 / δ := by
      rw [hinv₁]
      simp only [directIntensity_apply, E, T, Pi.one_apply, div_one, one_mul, Matrix.add_apply,
        Finset.sum_add_distrib, Matrix.one_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Matrix.smul_apply, uniformProjection_apply, smul_eq_mul, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hδ0 : δ ≠ 0 := hδ_pos.ne'
      field_simp
      ring
    have hX₂ : (∑ j, directIntensity E T j * (1 - C₂)⁻¹ j i) = 2 / δ := by
      rw [hinv₂]
      simp only [directIntensity_apply, E, T, Pi.one_apply, div_one, one_mul, Matrix.add_apply,
        Finset.sum_add_distrib, Matrix.one_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Matrix.smul_apply, uniformProjection_apply, smul_eq_mul, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hδ0 : δ ≠ 0 := hδ_pos.ne'
      field_simp
      ring
    rw [hX₁, hX₂, (by ring : 1 / δ - 2 / δ = -(1 / δ)), abs_neg, abs_of_pos (by positivity)]
    have hle : 1 / (n * δ) ≤ 1 / δ := by
      rw [div_le_div_iff₀ (by positivity) hδ_pos]
      nlinarith
    exact lt_of_lt_of_le hM_lt hle

/-! ### Literal systemic vector $Y = F (I - A^t)^{-1}$ and commutator discrepancy -/

/-- The literal total systemic row vector $Y = F (I - A^t)^{-1}$ defined using the transpose of
the technical matrix `A`. -/
noncomputable def systemicVector {n : ℕ}
    (F : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  Matrix.vecMul F (1 - Aᵀ)⁻¹

/-- Definitional unfolding of `systemicVector`. -/
lemma systemicVector_def {n : ℕ} (F : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    systemicVector F A = Matrix.vecMul F (1 - Aᵀ)⁻¹ := by
  rfl

/-- Coordinatewise formula $Y_i = \sum_j F_j ((I - A^t)^{-1})_{ji}$ for `systemicVector`. -/
@[simp, grind =]
lemma systemicVector_apply {n : ℕ} (F : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    systemicVector F A i = ∑ j, F j * (1 - Aᵀ)⁻¹ j i := by
  rfl

/-- `systemicVector F A` equals `totalIntensity F Aᵀ`. -/
lemma systemicVector_eq_totalIntensity_transpose {n : ℕ}
    (F : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    systemicVector F A = totalIntensity F Aᵀ := by
  rw [systemicVector_def, totalIntensity_def]

/-- For any square real matrix `A`, `1 - Aᵀ` is invertible if and only if `1 - A` is invertible. -/
theorem isUnit_one_sub_transpose_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsUnit (1 - Aᵀ) ↔ IsUnit (1 - A) := by
  have htr : 1 - Aᵀ = (1 - A)ᵀ := by simp
  rw [htr, Matrix.isUnit_transpose]

/-- Closed-economy input-balance matrix identity: when $T_i = V_i + \sum_j C_{ji}$ and all sector
totals `T i` are nonzero, the added-value vector satisfies
$V = (D_T (I - A^t)) \mathbf{1}$ where $A = C D_T^{-1}$ is `technicalMatrix C T`. -/
theorem addedValue_eq_diagonal_mul_one_sub_transpose_mulVec {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (V T : Fin n → ℝ)
    (hVT : ∀ i, T i = V i + ∑ j, C j i)
    (hT : ∀ i, T i ≠ 0) :
    V = (Matrix.diagonal T * (1 - (technicalMatrix C T)ᵀ)).mulVec 1 := by
  have hDA : Matrix.diagonal T * (technicalMatrix C T)ᵀ = Cᵀ := by
    calc
      Matrix.diagonal T * (technicalMatrix C T)ᵀ
        = (technicalMatrix C T * Matrix.diagonal T)ᵀ := by
            rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
      _ = Cᵀ := by rw [technicalMatrix_mul_diagonal C T hT]
  have hmat : Matrix.diagonal T * (1 - (technicalMatrix C T)ᵀ) = Matrix.diagonal T - Cᵀ := by
    rw [Matrix.mul_sub, Matrix.mul_one, hDA]
  rw [hmat, Matrix.sub_mulVec]
  ext i
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Pi.one_apply, mul_one,
    Matrix.diagonal_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Matrix.transpose_apply, hVT i]
  ring

/-- Exact commutator discrepancy formula for the literal systemic vector
$Y = F (I - A^t)^{-1}$: in any closed economy with input balance $T_i = V_i + \sum_j C_{ji}$,
nonzero sector totals $T_i \ne 0$, and invertible Leontief matrix $I - A$, the difference
$\langle Y, V \rangle - |E|$ equals $\langle Y, (A^t D_T - D_T A^t) \mathbf{1} \rangle$. -/
theorem dotProduct_systemicVector_addedValue_sub_totalFootprint {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (V T E : Fin n → ℝ)
    (hVT : ∀ i, T i = V i + ∑ j, C j i)
    (hT : ∀ i, T i ≠ 0)
    (hA : IsUnit (1 - technicalMatrix C T)) :
    dotProduct (systemicVector (directIntensity E T) (technicalMatrix C T)) V -
        totalFootprint E =
      dotProduct (systemicVector (directIntensity E T) (technicalMatrix C T))
        (((technicalMatrix C T)ᵀ * Matrix.diagonal T -
          Matrix.diagonal T * (technicalMatrix C T)ᵀ).mulVec 1) := by
  let A := technicalMatrix C T
  let F := directIntensity E T
  let Y := systemicVector F A
  let DT := Matrix.diagonal T
  have huAT : IsUnit (1 - Aᵀ) := (isUnit_one_sub_transpose_iff A).mpr hA
  have hdetAT : IsUnit (1 - Aᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp huAT
  have hDT1 : DT.mulVec 1 = T := by
    ext i
    simp [DT, Matrix.mulVec_diagonal]
  have hYF : Matrix.vecMul Y (1 - Aᵀ) = F := by
    change Matrix.vecMul (Matrix.vecMul F (1 - Aᵀ)⁻¹) (1 - Aᵀ) = F
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hdetAT, Matrix.vecMul_one]
  have hE : totalFootprint E = dotProduct Y (((1 - Aᵀ) * DT).mulVec 1) := by
    calc
      totalFootprint E = dotProduct F T := (dotProduct_directIntensity_total E T hT).symm
      _ = dotProduct (Matrix.vecMul Y (1 - Aᵀ)) (DT.mulVec 1) := by rw [hYF, hDT1]
      _ = dotProduct Y (((1 - Aᵀ) * DT).mulVec 1) := by
            rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  have hV : V = (DT * (1 - Aᵀ)).mulVec 1 :=
    addedValue_eq_diagonal_mul_one_sub_transpose_mulVec C V T hVT hT
  have hcomm_mat : DT * (1 - Aᵀ) - (1 - Aᵀ) * DT = Aᵀ * DT - DT * Aᵀ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
    abel
  change dotProduct Y V - totalFootprint E = dotProduct Y ((Aᵀ * DT - DT * Aᵀ).mulVec 1)
  rw [hV, hE, ← dotProduct_sub, ← Matrix.sub_mulVec, hcomm_mat]

/-- When `Matrix.diagonal T` commutes with `(technicalMatrix C T)ᵀ`, the literal systemic vector
$Y = F (I - A^t)^{-1}$ attributes the exact total footprint to added value:
$\langle Y, V \rangle = |E|$. -/
theorem dotProduct_systemicVector_addedValue_of_comm {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (V T E : Fin n → ℝ)
    (hVT : ∀ i, T i = V i + ∑ j, C j i)
    (hT : ∀ i, T i ≠ 0)
    (hA : IsUnit (1 - technicalMatrix C T))
    (hcomm : Matrix.diagonal T * (technicalMatrix C T)ᵀ =
      (technicalMatrix C T)ᵀ * Matrix.diagonal T) :
    dotProduct (systemicVector (directIntensity E T) (technicalMatrix C T)) V =
      totalFootprint E := by
  apply sub_eq_zero.mp
  rw [dotProduct_systemicVector_addedValue_sub_totalFootprint C V T E hVT hT hA,
    ← hcomm, sub_self, Matrix.zero_mulVec, dotProduct_zero]

/-- When all economic sectors have equal nonzero total output (`∀ i j, T i = T j`), the literal
systemic vector $Y = F (I - A^t)^{-1}$ satisfies $\langle Y, V \rangle = |E|$. -/
theorem dotProduct_systemicVector_addedValue_of_const_total {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (V T E : Fin n → ℝ)
    (hVT : ∀ i, T i = V i + ∑ j, C j i)
    (hT : ∀ i, T i ≠ 0)
    (hA : IsUnit (1 - technicalMatrix C T))
    (hconst : ∀ i j, T i = T j) :
    dotProduct (systemicVector (directIntensity E T) (technicalMatrix C T)) V =
      totalFootprint E := by
  refine dotProduct_systemicVector_addedValue_of_comm C V T E hVT hT hA ?_
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [hconst i j, mul_comm]

/-- In any economy with at most one sector (`n ≤ 1`), the literal systemic vector
$Y = F (I - A^t)^{-1}$ satisfies $\langle Y, V \rangle = |E|$. -/
theorem dotProduct_systemicVector_addedValue_of_le_one {n : ℕ} (hn : n ≤ 1)
    (C : Matrix (Fin n) (Fin n) ℝ) (V T E : Fin n → ℝ)
    (hVT : ∀ i, T i = V i + ∑ j, C j i)
    (hT : ∀ i, T i ≠ 0)
    (hA : IsUnit (1 - technicalMatrix C T)) :
    dotProduct (systemicVector (directIntensity E T) (technicalMatrix C T)) V =
      totalFootprint E := by
  refine dotProduct_systemicVector_addedValue_of_const_total C V T E hVT hT hA fun i j ↦ ?_
  have hij : i = j := Fin.ext (by omega)
  rw [hij]

/-! ### Concrete strictly positive closed-economy counterexamples for $Y = F (I - A^t)^{-1}$ -/

/-- Two-sector inter-sector transaction matrix
$C = \begin{pmatrix} 1 & 2 \\ 1 & 1 \end{pmatrix}$ witnessing $\langle Y, V \rangle \ne |E|$ when
sector totals differ. -/
def counterexampleTransactions : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 2], ![1, 1]]

/-- Definitional unfolding of `counterexampleTransactions`. -/
lemma counterexampleTransactions_def :
    counterexampleTransactions = Matrix.of ![![1, 2], ![1, 1]] := by
  rfl

/-- Two-sector final consumer demand vector $D = (1, 6)$ paired with
`counterexampleTransactions`. -/
def counterexampleDemand : Fin 2 → ℝ :=
  ![1, 6]

/-- Definitional unfolding of `counterexampleDemand`. -/
lemma counterexampleDemand_def :
    counterexampleDemand = ![1, 6] := by
  rfl

/-- Two-sector added-value vector $V = (2, 5)$ paired with `counterexampleTransactions`. -/
def counterexampleAddedValue : Fin 2 → ℝ :=
  ![2, 5]

/-- Definitional unfolding of `counterexampleAddedValue`. -/
lemma counterexampleAddedValue_def :
    counterexampleAddedValue = ![2, 5] := by
  rfl

/-- Two-sector total output/input vector $T = (4, 8)$ paired with `counterexampleTransactions`. -/
def counterexampleTotal : Fin 2 → ℝ :=
  ![4, 8]

/-- Definitional unfolding of `counterexampleTotal`. -/
lemma counterexampleTotal_def :
    counterexampleTotal = ![4, 8] := by
  rfl

/-- Two-sector direct emission vector $E = (4, 16)$ paired with `counterexampleTransactions`. -/
def counterexampleEmissions : Fin 2 → ℝ :=
  ![4, 16]

/-- Definitional unfolding of `counterexampleEmissions`. -/
lemma counterexampleEmissions_def :
    counterexampleEmissions = ![4, 16] := by
  rfl

/-- Every transaction entry of `counterexampleTransactions` is strictly positive. -/
theorem counterexampleTransactions_pos (i j : Fin 2) :
    0 < counterexampleTransactions i j := by
  fin_cases i <;> fin_cases j <;> norm_num [counterexampleTransactions]

/-- Every entry of `counterexampleDemand` is strictly positive. -/
theorem counterexampleDemand_pos (i : Fin 2) :
    0 < counterexampleDemand i := by
  fin_cases i <;> norm_num [counterexampleDemand]

/-- Every entry of `counterexampleAddedValue` is strictly positive. -/
theorem counterexampleAddedValue_pos (i : Fin 2) :
    0 < counterexampleAddedValue i := by
  fin_cases i <;> norm_num [counterexampleAddedValue]

/-- Every entry of `counterexampleTotal` is strictly positive. -/
theorem counterexampleTotal_pos (i : Fin 2) :
    0 < counterexampleTotal i := by
  fin_cases i <;> norm_num [counterexampleTotal]

/-- Every entry of `counterexampleEmissions` is strictly positive. -/
theorem counterexampleEmissions_pos (i : Fin 2) :
    0 < counterexampleEmissions i := by
  fin_cases i <;> norm_num [counterexampleEmissions]

/-- Closed-economy row output balance $T_i = \sum_j C_{ij} + D_i$ for the two-sector
counterexample. -/
theorem counterexample_output_balance (i : Fin 2) :
    counterexampleTotal i = ∑ j, counterexampleTransactions i j + counterexampleDemand i := by
  fin_cases i <;>
    norm_num [counterexampleTransactions, counterexampleDemand, counterexampleTotal,
      Fin.sum_univ_two]

/-- Closed-economy column input balance $T_i = V_i + \sum_j C_{ji}$ for the two-sector
counterexample. -/
theorem counterexample_input_balance (i : Fin 2) :
    counterexampleTotal i = counterexampleAddedValue i + ∑ j, counterexampleTransactions j i := by
  fin_cases i <;>
    norm_num [counterexampleTransactions, counterexampleAddedValue, counterexampleTotal,
      Fin.sum_univ_two]

/-- Every row of `technicalMatrix counterexampleTransactions counterexampleTotal` has absolute
entry sum strictly less than `1`. -/
theorem counterexample_row_sum_lt_one (i : Fin 2) :
    ∑ j, |technicalMatrix counterexampleTransactions counterexampleTotal i j| < 1 := by
  fin_cases i <;>
    norm_num [technicalMatrix_apply, counterexampleTransactions, counterexampleTotal,
      Fin.sum_univ_two]

/-- Every column of `technicalMatrix counterexampleTransactions counterexampleTotal` has absolute
entry sum strictly less than `1`. -/
theorem counterexample_col_sum_lt_one (j : Fin 2) :
    ∑ i, |technicalMatrix counterexampleTransactions counterexampleTotal i j| < 1 := by
  fin_cases j <;>
    norm_num [technicalMatrix_apply, counterexampleTransactions, counterexampleTotal,
      Fin.sum_univ_two]

/-- The Leontief matrix `1 - technicalMatrix counterexampleTransactions counterexampleTotal` is
invertible. -/
theorem isUnit_one_sub_counterexample_technicalMatrix :
    IsUnit (1 - technicalMatrix counterexampleTransactions counterexampleTotal) :=
  isUnit_one_sub_of_row_sum_lt_one counterexample_row_sum_lt_one

/-- The transposed Leontief matrix
`1 - (technicalMatrix counterexampleTransactions counterexampleTotal)ᵀ` is invertible. -/
theorem isUnit_one_sub_counterexample_technicalMatrix_transpose :
    IsUnit (1 - (technicalMatrix counterexampleTransactions counterexampleTotal)ᵀ) :=
  (isUnit_one_sub_transpose_iff _).mpr isUnit_one_sub_counterexample_technicalMatrix

/-- The aggregate economy-wide emission of `counterexampleEmissions` equals `20`. -/
theorem totalFootprint_counterexampleEmissions :
    totalFootprint counterexampleEmissions = 20 := by
  rw [totalFootprint_def]
  norm_num [counterexampleEmissions, Fin.sum_univ_two]

/-- Consumer footprint attribution holds on the two-sector counterexample economy:
$\langle X, D \rangle = |E| = 20$. -/
theorem dotProduct_totalIntensity_counterexampleDemand :
    dotProduct
        (totalIntensity (directIntensity counterexampleEmissions counterexampleTotal)
          (technicalMatrix counterexampleTransactions counterexampleTotal))
        counterexampleDemand =
      totalFootprint counterexampleEmissions :=
  dotProduct_totalIntensity_demand_of_pos_demand
    counterexampleTransactions counterexampleDemand counterexampleTotal counterexampleEmissions
    (fun i j ↦ (counterexampleTransactions_pos i j).le)
    counterexample_output_balance counterexampleDemand_pos

/-- Exact evaluation $\langle Y, V \rangle = 368 / 19$ for the literal systemic vector
$Y = F (I - A^t)^{-1}$ on the two-sector `counterexampleTransactions` economy. -/
theorem dotProduct_systemicVector_counterexampleAddedValue :
    dotProduct
        (systemicVector (directIntensity counterexampleEmissions counterexampleTotal)
          (technicalMatrix counterexampleTransactions counterexampleTotal))
        counterexampleAddedValue = 368 / 19 := by
  have hinv : (1 - (technicalMatrix counterexampleTransactions counterexampleTotal)ᵀ)⁻¹ =
      Matrix.of ![![28 / 19, 8 / 19], ![8 / 19, 24 / 19]] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, technicalMatrix_apply,
        counterexampleTransactions, counterexampleTotal]
  rw [systemicVector_def, hinv]
  norm_num [dotProduct, Matrix.vecMul, Fin.sum_univ_two, directIntensity_apply,
    counterexampleEmissions, counterexampleTotal, counterexampleAddedValue]

/-- On the strictly positive closed two-sector `counterexampleTransactions` economy, the literal
systemic vector $Y = F (I - A^t)^{-1}$ satisfies $\langle Y, V \rangle \ne |E|$
($368 / 19 \ne 20$). -/
theorem dotProduct_systemicVector_counterexample_ne :
    dotProduct
        (systemicVector (directIntensity counterexampleEmissions counterexampleTotal)
          (technicalMatrix counterexampleTransactions counterexampleTotal))
        counterexampleAddedValue ≠
      totalFootprint counterexampleEmissions := by
  rw [dotProduct_systemicVector_counterexampleAddedValue, totalFootprint_counterexampleEmissions]
  norm_num

/-- Existential counterexample in dimension `2`: there exists a strictly positive closed economy
satisfying both closed-economy balances, strict row-sum and column-sum contraction (`< 1`),
invertibility of `1 - A` and `1 - Aᵀ`, and consumer consistency $\langle X, D \rangle = |E|$, for
which the literal systemic vector $Y = F (I - A^t)^{-1}$ has $\langle Y, V \rangle \ne |E|$. -/
theorem exists_pos_closed_economy_systemicVector_ne_totalFootprint :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℝ) (D V T E : Fin 2 → ℝ),
      (∀ i j, 0 < C i j) ∧
      (∀ i, 0 < D i) ∧
      (∀ i, 0 < V i) ∧
      (∀ i, 0 < T i) ∧
      (∀ i, 0 < E i) ∧
      (∀ i, T i = ∑ j, C i j + D i) ∧
      (∀ i, T i = V i + ∑ j, C j i) ∧
      (∀ i, ∑ j, |technicalMatrix C T i j| < 1) ∧
      (∀ j, ∑ i, |technicalMatrix C T i j| < 1) ∧
      IsUnit (1 - technicalMatrix C T) ∧
      IsUnit (1 - (technicalMatrix C T)ᵀ) ∧
      dotProduct (totalIntensity (directIntensity E T) (technicalMatrix C T)) D =
        totalFootprint E ∧
      dotProduct (systemicVector (directIntensity E T) (technicalMatrix C T)) V ≠
        totalFootprint E :=
  ⟨counterexampleTransactions, counterexampleDemand, counterexampleAddedValue,
    counterexampleTotal, counterexampleEmissions,
    counterexampleTransactions_pos, counterexampleDemand_pos, counterexampleAddedValue_pos,
    counterexampleTotal_pos, counterexampleEmissions_pos,
    counterexample_output_balance, counterexample_input_balance,
    counterexample_row_sum_lt_one, counterexample_col_sum_lt_one,
    isUnit_one_sub_counterexample_technicalMatrix,
    isUnit_one_sub_counterexample_technicalMatrix_transpose,
    dotProduct_totalIntensity_counterexampleDemand,
    dotProduct_systemicVector_counterexample_ne⟩

/-- In every dimension `n ≥ 2` (complementing `dotProduct_systemicVector_addedValue_of_le_one` for
`n ≤ 1`), there exists a strictly positive closed `n`-sector economy with row and column sums of
`technicalMatrix C T` strictly `< 1` for which $\langle Y, V \rangle \ne |E|$. -/
theorem exists_pos_closed_economy_systemicVector_ne_totalFootprint_of_two_le {n : ℕ}
    (hn : 2 ≤ n) :
    ∃ (C : Matrix (Fin n) (Fin n) ℝ) (D V T E : Fin n → ℝ),
      (∀ i j, 0 < C i j) ∧
      (∀ i, 0 < D i) ∧
      (∀ i, 0 < V i) ∧
      (∀ i, 0 < T i) ∧
      (∀ i, 0 < E i) ∧
      (∀ i, T i = ∑ j, C i j + D i) ∧
      (∀ i, T i = V i + ∑ j, C j i) ∧
      (∀ i, ∑ j, |technicalMatrix C T i j| < 1) ∧
      (∀ j, ∑ i, |technicalMatrix C T i j| < 1) ∧
      IsUnit (1 - technicalMatrix C T) ∧
      dotProduct (systemicVector (directIntensity E T) (technicalMatrix C T)) V ≠
        totalFootprint E := by
  have hn_pos : 0 < n := by omega
  have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hnR_ne : (n : ℝ) ≠ 0 := hnR_pos.ne'
  let i₀ : Fin n := ⟨0, hn_pos⟩
  let c : ℝ := 1 / (4 * (n : ℝ))
  have hc_pos : 0 < c := by positivity
  have hnc : (n : ℝ) * c = 1 / 4 := by
    simp only [c]
    field_simp
  let C : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ c
  let T : Fin n → ℝ := fun i ↦ if i = i₀ then 1 else 2
  let D : Fin n → ℝ := fun i ↦ T i - 1 / 4
  let Y : Fin n → ℝ := fun i ↦ if i = i₀ then 2 else 1
  have hT_ge_one : ∀ i, 1 ≤ T i := by
    intro i
    simp only [T]
    split_ifs <;> norm_num
  have hT_pos : ∀ i, 0 < T i := fun i ↦ lt_of_lt_of_le zero_lt_one (hT_ge_one i)
  have hT_ne : ∀ i, T i ≠ 0 := fun i ↦ (hT_pos i).ne'
  have hD_pos : ∀ i, 0 < D i := fun i ↦ by
    simp only [D]
    linarith [hT_ge_one i]
  have hbal_out : ∀ i, T i = ∑ j, C i j + D i := by
    intro i
    simp only [C, D, Matrix.of_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hnc]
    ring
  have hbal_in : ∀ i, T i = D i + ∑ j, C j i := by
    intro i
    simp only [C, D, Matrix.of_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hnc]
    ring
  let A := technicalMatrix C T
  have hAij : ∀ i j, A i j = c / T j := fun i j ↦ by simp [A, C]
  have hA_le_c : ∀ i j, |A i j| ≤ c := by
    intro i j
    rw [hAij i j, abs_of_pos (div_pos hc_pos (hT_pos j))]
    exact div_le_self hc_pos.le (hT_ge_one j)
  have hrow : ∀ i, ∑ j, |A i j| < 1 := by
    intro i
    calc
      ∑ j, |A i j| ≤ ∑ _j : Fin n, c := Finset.sum_le_sum fun j _ ↦ hA_le_c i j
      _ = (n : ℝ) * c := by simp
      _ = 1 / 4 := hnc
      _ < 1 := by norm_num
  have hcol : ∀ j, ∑ i, |A i j| < 1 := by
    intro j
    calc
      ∑ i, |A i j| ≤ ∑ _i : Fin n, c := Finset.sum_le_sum fun i _ ↦ hA_le_c i j
      _ = (n : ℝ) * c := by simp
      _ = 1 / 4 := hnc
      _ < 1 := by norm_num
  have huA : IsUnit (1 - A) := isUnit_one_sub_of_row_sum_lt_one hrow
  have huAT : IsUnit (1 - Aᵀ) := (isUnit_one_sub_transpose_iff A).mpr huA
  have hdetAT : IsUnit (1 - Aᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp huAT
  let F : Fin n → ℝ := Matrix.vecMul Y (1 - Aᵀ)
  have hF_pos : ∀ i, 0 < F i := by
    intro i
    have hFi : F i = Y i - ∑ j, Y j * A i j := by
      simp [F, Matrix.vecMul_sub, Matrix.vecMul_one, Matrix.vecMul, dotProduct]
    have hY_le_two : ∀ j, Y j ≤ 2 := fun j ↦ by
      simp only [Y]
      split_ifs <;> norm_num
    have hsum_le : ∑ j, Y j * A i j ≤ 1 / 2 := by
      calc
        ∑ j, Y j * A i j ≤ ∑ _j : Fin n, 2 * c := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hAj : 0 ≤ A i j := by
            rw [hAij i j]
            exact le_of_lt (div_pos hc_pos (hT_pos j))
          have hAj_le : A i j ≤ c := by
            simpa [abs_of_nonneg hAj] using hA_le_c i j
          nlinarith [hY_le_two j]
        _ = (n : ℝ) * (2 * c) := by simp
        _ = 2 * ((n : ℝ) * c) := by ring
        _ = 1 / 2 := by linarith [hnc]
    have hYi : 1 ≤ Y i := by
      simp only [Y]
      split_ifs <;> norm_num
    linarith
  let E : Fin n → ℝ := fun i ↦ F i * T i
  have hE_pos : ∀ i, 0 < E i := fun i ↦ mul_pos (hF_pos i) (hT_pos i)
  have hFE : directIntensity E T = F := by
    ext i
    simp [directIntensity_apply, E, mul_div_cancel_right₀ _ (hT_ne i)]
  have hsys : systemicVector (directIntensity E T) A = Y := by
    rw [hFE, systemicVector_def]
    change Matrix.vecMul (Matrix.vecMul Y (1 - Aᵀ)) (1 - Aᵀ)⁻¹ = Y
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdetAT, Matrix.vecMul_one]
  refine ⟨C, D, D, T, E, fun _ _ ↦ hc_pos, hD_pos, hD_pos, hT_pos, hE_pos,
    hbal_out, hbal_in, hrow, hcol, huA, ?_⟩
  intro hEq
  have hsub := dotProduct_systemicVector_addedValue_sub_totalFootprint C D T E hbal_in hT_ne huA
  rw [hEq, sub_self, hsys] at hsub
  let m : ℝ := ((n - 1 : ℕ) : ℝ)
  have hm_pos : 0 < m := Nat.cast_pos.mpr (by omega)
  have hcard_erase : ((Finset.univ.erase i₀).card : ℝ) = m := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  have hsumT : ∑ j, T j = 1 + 2 * m := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have herase : ∀ j ∈ Finset.univ.erase i₀, T j = 2 := fun j hj ↦ by
      simp [T, Finset.ne_of_mem_erase hj]
    rw [Finset.sum_congr rfl herase, Finset.sum_const, nsmul_eq_mul, hcard_erase]
    simp only [T, ite_true]
    ring
  have hDA : Matrix.diagonal T * Aᵀ = Cᵀ := by
    calc
      Matrix.diagonal T * Aᵀ = (A * Matrix.diagonal T)ᵀ := by
        rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
      _ = Cᵀ := by rw [technicalMatrix_mul_diagonal C T hT_ne]
  let w : Fin n → ℝ := ((Aᵀ * Matrix.diagonal T - Matrix.diagonal T * Aᵀ).mulVec 1)
  have hw : ∀ i, w i = c * ((1 + 2 * m) / T i - (m + 1)) := by
    intro i
    have hm1 : (n : ℝ) = m + 1 := by
      simp only [m]
      rw [Nat.cast_sub (by omega)]
      simp
    have hwi : w i = (∑ j, (c / T i) * T j) - ∑ _j : Fin n, c := by
      simp only [w, hDA, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec, dotProduct,
        Pi.one_apply, mul_one, Matrix.mul_diagonal, Matrix.transpose_apply, hAij, C,
        Matrix.of_apply]
    rw [hwi, ← Finset.mul_sum, hsumT, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hm1]
    ring
  have hdot : dotProduct Y w = (3 / 2) * c * m := by
    change ∑ i, Y i * w i = (3 / 2) * c * m
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have h0 : Y i₀ * w i₀ = 2 * (c * m) := by
      rw [hw i₀]
      simp only [Y, T, ite_true, div_one]
      ring
    have herase : ∀ i ∈ Finset.univ.erase i₀, Y i * w i = -(c / 2) := by
      intro i hi
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      rw [hw i]
      simp only [Y, T, hne, ite_false]
      ring
    rw [h0, Finset.sum_congr rfl herase, Finset.sum_const, nsmul_eq_mul, hcard_erase]
    ring
  have hpos : 0 < dotProduct Y w := by
    rw [hdot]
    positivity
  linarith [hsub]

/-! ### Ghosh supply-side allocation matrix and repaired added-value intensity -/

/-- The Ghosh supply-side allocation matrix $B = (b_{ij})$ associated to an inter-sector
transaction matrix `C` and total sector vector `T`, defined as `technicalMatrix Cᵀ T` so that
$b_{ij} = c_{ji} / t_j$ and $B = C^t D_T^{-1}$. -/
noncomputable def allocationMatrix {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (T : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  technicalMatrix Cᵀ T

/-- Definitional unfolding of `allocationMatrix`. -/
lemma allocationMatrix_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (T : Fin n → ℝ) :
    allocationMatrix C T = technicalMatrix Cᵀ T := by
  rfl

/-- Entrywise formula $(B)_{ij} = C_{ji} / T_j$ for `allocationMatrix`. -/
@[simp, grind =]
lemma allocationMatrix_apply {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (T : Fin n → ℝ)
    (i j : Fin n) :
    allocationMatrix C T i j = C j i / T j := by
  rw [allocationMatrix_def, technicalMatrix_apply, Matrix.transpose_apply]

/-- When all sector totals `T i` are nonzero, the Ghosh allocation matrix factors as
$B = C^t D_T^{-1}$. -/
theorem allocationMatrix_eq_transpose_mul_diagonal_inv {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (T : Fin n → ℝ) (hT : ∀ i, T i ≠ 0) :
    allocationMatrix C T = Cᵀ * (Matrix.diagonal T)⁻¹ := by
  rw [allocationMatrix_def, technicalMatrix_eq_mul_diagonal_inv Cᵀ T hT]

/-- Diagonal similarity $B = D_T A^t D_T^{-1}$ relating the Ghosh supply-side allocation matrix
`allocationMatrix C T` to the transpose of `technicalMatrix C T` whenever all sector totals `T i`
are nonzero. -/
theorem allocationMatrix_eq_conj_technicalMatrix_transpose {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (T : Fin n → ℝ) (hT : ∀ i, T i ≠ 0) :
    allocationMatrix C T =
      Matrix.diagonal T * (technicalMatrix C T)ᵀ * (Matrix.diagonal T)⁻¹ := by
  have hDA : Matrix.diagonal T * (technicalMatrix C T)ᵀ = Cᵀ := by
    calc
      Matrix.diagonal T * (technicalMatrix C T)ᵀ
        = (technicalMatrix C T * Matrix.diagonal T)ᵀ := by
            rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
      _ = Cᵀ := by rw [technicalMatrix_mul_diagonal C T hT]
  rw [hDA, allocationMatrix_eq_transpose_mul_diagonal_inv C T hT]

/-- Closed-economy supply-side balance $V = (I - B) T$: when $T_i = V_i + \sum_j C_{ji}$ and all
sector totals `T i` are nonzero, the added-value vector equals
`(1 - allocationMatrix C T).mulVec T`. -/
theorem addedValue_eq_one_sub_allocationMatrix_mulVec {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (V T : Fin n → ℝ)
    (hVT : ∀ i, T i = V i + ∑ j, C j i)
    (hT : ∀ i, T i ≠ 0) :
    V = (1 - allocationMatrix C T).mulVec T := by
  rw [allocationMatrix_def]
  exact demand_eq_one_sub_technicalMatrix_mulVec Cᵀ V T
    (fun i ↦ by rw [add_comm]; exact hVT i) hT

/-- Private diagonal conjugation identity
$I - B = D_T (I - A^t) D_T^{-1}$ for `allocationMatrix C T` when all `T i ≠ 0`. -/
private lemma one_sub_allocationMatrix_eq_conj {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (T : Fin n → ℝ) (hT : ∀ i, T i ≠ 0) :
    1 - allocationMatrix C T =
      Matrix.diagonal T * (1 - (technicalMatrix C T)ᵀ) * (Matrix.diagonal T)⁻¹ := by
  have hdetD : IsUnit (Matrix.diagonal T).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_diagonal_of_ne_zero T hT)
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_nonsing_inv _ hdetD,
    allocationMatrix_eq_conj_technicalMatrix_transpose C T hT]

/-- When all sector totals `T i` are nonzero, `1 - allocationMatrix C T` is invertible if and only
if `1 - technicalMatrix C T` is invertible. -/
theorem isUnit_one_sub_allocationMatrix_iff {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (T : Fin n → ℝ) (hT : ∀ i, T i ≠ 0) :
    IsUnit (1 - allocationMatrix C T) ↔ IsUnit (1 - technicalMatrix C T) := by
  let DT := Matrix.diagonal T
  have huD : IsUnit DT := isUnit_diagonal_of_ne_zero T hT
  have hdetD : IsUnit DT.det := (Matrix.isUnit_iff_isUnit_det _).mp huD
  have huDinv : IsUnit DT⁻¹ :=
    IsUnit.of_mul_eq_one DT (Matrix.nonsing_inv_mul _ hdetD)
  rw [one_sub_allocationMatrix_eq_conj C T hT, ← isUnit_one_sub_transpose_iff]
  change IsUnit (DT * (1 - (technicalMatrix C T)ᵀ) * DT⁻¹) ↔ IsUnit (1 - (technicalMatrix C T)ᵀ)
  constructor
  · intro h
    have h1 : IsUnit (DT⁻¹ * (DT * (1 - (technicalMatrix C T)ᵀ) * DT⁻¹) * DT) :=
      (huDinv.mul h).mul huD
    have heq : DT⁻¹ * (DT * (1 - (technicalMatrix C T)ᵀ) * DT⁻¹) * DT =
        1 - (technicalMatrix C T)ᵀ := by
      calc
        DT⁻¹ * (DT * (1 - (technicalMatrix C T)ᵀ) * DT⁻¹) * DT
          = (DT⁻¹ * DT) * (1 - (technicalMatrix C T)ᵀ) * (DT⁻¹ * DT) := by
              simp only [Matrix.mul_assoc]
        _ = 1 - (technicalMatrix C T)ᵀ := by
              rw [Matrix.nonsing_inv_mul _ hdetD, Matrix.one_mul, Matrix.mul_one]
    rwa [heq] at h1
  · intro h
    exact (huD.mul h).mul huDinv

/-- Inverse conjugation formula $(I - B)^{-1} = D_T (I - A^t)^{-1} D_T^{-1}$ when all sector
totals `T i` are nonzero and `1 - technicalMatrix C T` is invertible. -/
theorem inv_one_sub_allocationMatrix_eq {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (T : Fin n → ℝ)
    (hT : ∀ i, T i ≠ 0)
    (hA : IsUnit (1 - technicalMatrix C T)) :
    (1 - allocationMatrix C T)⁻¹ =
      Matrix.diagonal T * (1 - (technicalMatrix C T)ᵀ)⁻¹ * (Matrix.diagonal T)⁻¹ := by
  let DT := Matrix.diagonal T
  let A := technicalMatrix C T
  have hdetD : IsUnit DT.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_diagonal_of_ne_zero T hT)
  have hdetAT : IsUnit (1 - Aᵀ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_one_sub_transpose_iff A).mpr hA)
  apply Matrix.inv_eq_right_inv
  rw [one_sub_allocationMatrix_eq_conj C T hT]
  change (DT * (1 - Aᵀ) * DT⁻¹) * (DT * (1 - Aᵀ)⁻¹ * DT⁻¹) = 1
  calc
    (DT * (1 - Aᵀ) * DT⁻¹) * (DT * (1 - Aᵀ)⁻¹ * DT⁻¹)
      = DT * (1 - Aᵀ) * (DT⁻¹ * DT) * (1 - Aᵀ)⁻¹ * DT⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = DT * ((1 - Aᵀ) * (1 - Aᵀ)⁻¹) * DT⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hdetD, Matrix.mul_one, Matrix.mul_assoc]
          simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [Matrix.mul_nonsing_inv _ hdetAT, Matrix.mul_one, Matrix.mul_nonsing_inv _ hdetD]

/-- The repaired value-added carbon intensity vector $\widetilde{Y} = F (I - B)^{-1}$, defined as
`totalIntensity F (allocationMatrix C T)`, giving the systemic footprint per monetary unit of
sector added value. -/
noncomputable def valueAddedIntensity {n : ℕ}
    (F : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) (T : Fin n → ℝ) : Fin n → ℝ :=
  totalIntensity F (allocationMatrix C T)

/-- Definitional unfolding of `valueAddedIntensity`. -/
lemma valueAddedIntensity_def {n : ℕ}
    (F : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) (T : Fin n → ℝ) :
    valueAddedIntensity F C T = totalIntensity F (allocationMatrix C T) := by
  rfl

/-- Coordinatewise formula $\widetilde{Y}_i = \sum_j F_j ((I - B)^{-1})_{ji}$ for
`valueAddedIntensity`. -/
@[simp, grind =]
lemma valueAddedIntensity_apply {n : ℕ}
    (F : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) (T : Fin n → ℝ) (i : Fin n) :
    valueAddedIntensity F C T i = ∑ j, F j * (1 - allocationMatrix C T)⁻¹ j i := by
  rw [valueAddedIntensity_def, totalIntensity_apply]

/-- Transpose-similarity formula $\widetilde{Y} = E (I - A^t)^{-1} D_T^{-1}$ expressing the
repaired value-added intensity directly in terms of `(1 - (technicalMatrix C T)ᵀ)⁻¹` when all
sector totals `T i` are nonzero and `1 - technicalMatrix C T` is invertible. -/
theorem valueAddedIntensity_eq_vecMul_transpose_inv {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (T E : Fin n → ℝ)
    (hT : ∀ i, T i ≠ 0)
    (hA : IsUnit (1 - technicalMatrix C T)) :
    valueAddedIntensity (directIntensity E T) C T =
      Matrix.vecMul (Matrix.vecMul E (1 - (technicalMatrix C T)ᵀ)⁻¹)
        (Matrix.diagonal T)⁻¹ := by
  let DT := Matrix.diagonal T
  have hdetD : IsUnit DT.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_diagonal_of_ne_zero T hT)
  rw [valueAddedIntensity_def, totalIntensity_def,
    directIntensity_eq_vecMul_diagonal_inv E T hT,
    inv_one_sub_allocationMatrix_eq C T hT hA]
  change Matrix.vecMul (Matrix.vecMul E DT⁻¹) (DT * (1 - (technicalMatrix C T)ᵀ)⁻¹ * DT⁻¹) =
    Matrix.vecMul (Matrix.vecMul E (1 - (technicalMatrix C T)ᵀ)⁻¹) DT⁻¹
  rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdetD, Matrix.one_mul]

/-- When `Matrix.diagonal T` commutes with `(technicalMatrix C T)ᵀ` and all `T i` are nonzero,
`valueAddedIntensity F C T` coincides identically with `systemicVector F (technicalMatrix C T)`. -/
theorem valueAddedIntensity_eq_systemicVector_of_comm {n : ℕ}
    (F : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) (T : Fin n → ℝ)
    (hT : ∀ i, T i ≠ 0)
    (hcomm : Matrix.diagonal T * (technicalMatrix C T)ᵀ =
      (technicalMatrix C T)ᵀ * Matrix.diagonal T) :
    valueAddedIntensity F C T = systemicVector F (technicalMatrix C T) := by
  have hdetD : IsUnit (Matrix.diagonal T).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_diagonal_of_ne_zero T hT)
  have hB : allocationMatrix C T = (technicalMatrix C T)ᵀ := by
    rw [allocationMatrix_eq_conj_technicalMatrix_transpose C T hT, hcomm, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hdetD, Matrix.mul_one]
  rw [valueAddedIntensity_def, hB, systemicVector_eq_totalIntensity_transpose]

/-! #### Repaired added-value footprint consistency and Neumann series -/

/-- Repaired added-value footprint consistency: in any closed economy satisfying input balance
$T_i = V_i + \sum_j C_{ji}$ with nonzero sector totals $T_i \ne 0$ and invertible Leontief matrix
$I - A$, the inner product $\langle \widetilde{Y}, V \rangle$ of the value-added intensity
$\widetilde{Y} = F (I - B)^{-1}$ with the added-value vector `V` equals the total economy-wide
footprint $|E| = \sum_i E_i$. -/
theorem dotProduct_valueAddedIntensity_addedValue {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (V T E : Fin n → ℝ)
    (hVT : ∀ i, T i = V i + ∑ j, C j i)
    (hT : ∀ i, T i ≠ 0)
    (hA : IsUnit (1 - technicalMatrix C T)) :
    dotProduct (valueAddedIntensity (directIntensity E T) C T) V =
      totalFootprint E := by
  have hB : IsUnit (1 - technicalMatrix Cᵀ T) := by
    rw [← allocationMatrix_def]
    exact (isUnit_one_sub_allocationMatrix_iff C T hT).mpr hA
  rw [valueAddedIntensity_def, allocationMatrix_def]
  exact dotProduct_totalIntensity_demand Cᵀ V T E
    (fun i ↦ by rw [add_comm]; exact hVT i) hT hB

/-- Unconditional added-value footprint attribution under positive added value: in a closed
economy with nonnegative transactions `C` and strictly positive sector added values `V i > 0`
satisfying $T_i = V_i + \sum_j C_{ji}$, both $T_i > 0$ and invertibility of $I - B$ hold
automatically, and $\langle \widetilde{Y}, V \rangle = |E|$. -/
theorem dotProduct_valueAddedIntensity_addedValue_of_pos_addedValue {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (V T E : Fin n → ℝ)
    (hC : ∀ i j, 0 ≤ C i j)
    (hVT : ∀ i, T i = V i + ∑ j, C j i)
    (hV : ∀ i, 0 < V i) :
    dotProduct (valueAddedIntensity (directIntensity E T) C T) V =
      totalFootprint E := by
  rw [valueAddedIntensity_def, allocationMatrix_def]
  exact dotProduct_totalIntensity_demand_of_pos_demand Cᵀ V T E
    (fun i j ↦ hC j i) (fun i ↦ by rw [add_comm]; exact hVT i) hV

/-- Unconditional added-value footprint attribution under positive final demand: in a closed
economy with nonnegative transactions `C`, output balance $T_i = \sum_j C_{ij} + D_i$, input
balance $T_i = V_i + \sum_j C_{ji}$, and strictly positive final demand `D i > 0`, both $T_i > 0$
and invertibility of $I - B$ hold automatically, and $\langle \widetilde{Y}, V \rangle = |E|$. -/
theorem dotProduct_valueAddedIntensity_addedValue_of_pos_demand {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (D V T E : Fin n → ℝ)
    (hC : ∀ i j, 0 ≤ C i j)
    (hDT : ∀ i, T i = ∑ j, C i j + D i)
    (hVT : ∀ i, T i = V i + ∑ j, C j i)
    (hD : ∀ i, 0 < D i) :
    dotProduct (valueAddedIntensity (directIntensity E T) C T) V =
      totalFootprint E := by
  rw [valueAddedIntensity_def, allocationMatrix_def]
  exact dotProduct_totalIntensity_demand_of_pos_addedValue Cᵀ V D T E
    (fun i j ↦ hC j i)
    (fun i ↦ by rw [add_comm]; exact hVT i)
    (fun i ↦ by rw [add_comm]; exact hDT i)
    hD

/-- Neumann series expansion $\widetilde{Y} = \sum_{k=0}^\infty F B^k$ for `valueAddedIntensity`
in a closed economy with nonnegative transactions `C` and strictly positive added values
`V i > 0`. -/
theorem valueAddedIntensity_eq_tsum_of_pos_addedValue {n : ℕ}
    (F : Fin n → ℝ) {C : Matrix (Fin n) (Fin n) ℝ} {V T : Fin n → ℝ}
    (hC : ∀ i j, 0 ≤ C i j)
    (hVT : ∀ i, T i = V i + ∑ j, C j i)
    (hV : ∀ i, 0 < V i) :
    valueAddedIntensity F C T =
      ∑' k : ℕ, Matrix.vecMul F (allocationMatrix C T ^ k) := by
  rw [valueAddedIntensity_def, allocationMatrix_def]
  exact totalIntensity_technicalMatrix_eq_tsum_of_pos_demand F
    (fun i j ↦ hC j i) (fun i ↦ by rw [add_comm]; exact hVT i) hV

/-- Neumann series expansion $\widetilde{Y} = \sum_{k=0}^\infty F B^k$ for `valueAddedIntensity`
in a closed economy with nonnegative transactions `C` and strictly positive final consumer demand
`D i > 0`. -/
theorem valueAddedIntensity_eq_tsum_of_pos_demand {n : ℕ}
    (F : Fin n → ℝ) {C : Matrix (Fin n) (Fin n) ℝ} {D T : Fin n → ℝ}
    (hC : ∀ i j, 0 ≤ C i j)
    (hDT : ∀ i, T i = ∑ j, C i j + D i)
    (hD : ∀ i, 0 < D i) :
    valueAddedIntensity F C T =
      ∑' k : ℕ, Matrix.vecMul F (allocationMatrix C T ^ k) := by
  rw [valueAddedIntensity_def, allocationMatrix_def]
  exact totalIntensity_technicalMatrix_eq_tsum_of_pos_addedValue F
    (fun i j ↦ hC j i) (fun i ↦ by rw [add_comm]; exact hDT i) hD

/-- In a closed economy with nonnegative transactions `C`, nonnegative direct emissions `E`, and
strictly positive added values `V i > 0`, every coordinate of `valueAddedIntensity` is
nonnegative. -/
theorem valueAddedIntensity_nonneg_of_pos_addedValue {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {V T E : Fin n → ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (hE : ∀ i, 0 ≤ E i)
    (hVT : ∀ i, T i = V i + ∑ j, C j i)
    (hV : ∀ i, 0 < V i) (i : Fin n) :
    0 ≤ valueAddedIntensity (directIntensity E T) C T i := by
  rw [valueAddedIntensity_def, allocationMatrix_def]
  exact totalIntensity_technicalMatrix_nonneg_of_pos_demand
    (fun r s ↦ hC s r) hE (fun r ↦ by rw [add_comm]; exact hVT r) hV i

/-- In a closed economy with nonnegative transactions `C`, nonnegative direct emissions `E`, and
strictly positive final demand `D i > 0`, every coordinate of `valueAddedIntensity` is
nonnegative. -/
theorem valueAddedIntensity_nonneg_of_pos_demand {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {D T E : Fin n → ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (hE : ∀ i, 0 ≤ E i)
    (hDT : ∀ i, T i = ∑ j, C i j + D i)
    (hD : ∀ i, 0 < D i) (i : Fin n) :
    0 ≤ valueAddedIntensity (directIntensity E T) C T i := by
  rw [valueAddedIntensity_def, allocationMatrix_def]
  exact totalIntensity_technicalMatrix_nonneg_of_pos_addedValue
    (fun r s ↦ hC s r) hE (fun r ↦ by rw [add_comm]; exact hDT r) hD i

/-- On the two-sector `counterexampleTransactions` economy where the literal systemic vector gives
$\langle Y, V \rangle = 368 / 19 \ne 20$, the repaired value-added intensity restores exact
footprint attribution $\langle \widetilde{Y}, V \rangle = 20 = |E|$. -/
theorem dotProduct_valueAddedIntensity_counterexampleAddedValue :
    dotProduct
        (valueAddedIntensity
          (directIntensity counterexampleEmissions counterexampleTotal)
          counterexampleTransactions counterexampleTotal)
        counterexampleAddedValue = 20 := by
  rw [dotProduct_valueAddedIntensity_addedValue_of_pos_addedValue
      counterexampleTransactions counterexampleAddedValue counterexampleTotal
      counterexampleEmissions (fun i j ↦ (counterexampleTransactions_pos i j).le)
      counterexample_input_balance counterexampleAddedValue_pos,
    totalFootprint_counterexampleEmissions]

end Papers.arxiv_2501_06251

end
