module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zbigniew Palmowski, Lewis Ramsden,
   Apostolos D. Papaioannou, "Finite-Time Ruin for the Compound Markov Binomial Risk Model",
   arXiv:2507.16448, https://arxiv.org/abs/2507.16448. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16448.Lundberg

import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Time Reversal, Left Lundberg Matrix `R_v`, and Trajectory Survival-Hitting Dualities

Formalization under standard Lean axioms of the time-reversed compound Markov binomial risk
process, the left Lundberg matrix `R_v`, and the finite-horizon trajectory reversal dualities from
`arXiv:2507.16448v1` (`BallotV5-Submitted.tex`):

1. **Diagonal stationary conjugation and time-reversed claim kernel**: `diagStat`, `invDiagStat`,
   bilinear-form invariance `π (Δ_π⁻¹ Mᵀ Δ_π) e = π M e`, `revKernel`, `claimMat_revKernel`,
   `claimMatConv_revKernel`, `transMat_revKernel`, and `isStationary_revKernel`.
2. **Finite-horizon reversed trajectory `(X̃, J̃)` and path-law equivalence**: `revSurplus`,
   `revEnvState`, `revClaimSize`, `revTrajectory`, `pathMeasure_revTrajectory_prefix_eq`, and
   `statePathMeasure_revTrajectory_toReal`.
3. **Left Lundberg matrix `R_v` and scalar specialization**: `lundbergR`, `lundbergR_pow`,
   `exists_pow_bound_lundbergR`, `lundbergR_eq_smul_leftGenMat`, `lundbergR_eq_lundbergG_of_unique`.
4. **Forward-survival to reversed-hitting trajectory dualities**: pathwise and measure-level
   dualities bridging positive-surplus survival events to reversed upper hitting-time events.

## Main declarations

* `Papers.arxiv_2507_16448.diagStat`, `Papers.arxiv_2507_16448.invDiagStat`,
  `Papers.arxiv_2507_16448.vecMul_invDiagStat_transpose_diagStat_dotProduct_one`.
* `Papers.arxiv_2507_16448.revKernel`, `Papers.arxiv_2507_16448.claimMat_revKernel`,
  `Papers.arxiv_2507_16448.claimMatConv_revKernel`,
  `Papers.arxiv_2507_16448.isStationary_revKernel`.
* `Papers.arxiv_2507_16448.revSurplus`, `Papers.arxiv_2507_16448.revEnvState`,
  `Papers.arxiv_2507_16448.revClaimSize`, `Papers.arxiv_2507_16448.revTrajectory`,
  `Papers.arxiv_2507_16448.pathMeasure_revTrajectory_prefix_eq`,
  `Papers.arxiv_2507_16448.statePathMeasure_revTrajectory_toReal`.
* `Papers.arxiv_2507_16448.lundbergR`, `Papers.arxiv_2507_16448.lundbergR_pow`,
  `Papers.arxiv_2507_16448.exists_pow_bound_lundbergR`,
  `Papers.arxiv_2507_16448.lundbergR_eq_smul_leftGenMat`,
  `Papers.arxiv_2507_16448.lundbergR_eq_lundbergG_of_unique`.
* `Papers.arxiv_2507_16448.pathMeasure_survival_surplus_eq_revKernel_upperHitTime`,
  `Papers.arxiv_2507_16448.statePathMeasure_ruinTime_surplus_eq_conj_upperHitProb`.

## Source correspondence

Section 2.1 (`\subsection{Time reversal}`, lines 179–208) and trajectory reversal in Sections 4.2
and 5 of `BallotV5-Submitted.tex`:
* Time-reversed kernel and Eq. `\eqref{eq:TRP}` (lines 181–193): `diagStat`, `invDiagStat`,
  `revKernel`, `claimMat_revKernel`, `claimMatConv_revKernel`, `isStationary_revKernel`,
  `revTrajectory`, `pathMeasure_revTrajectory_prefix_eq`, `statePathMeasure_revTrajectory_toReal`.
* Eqs. `\eqref{eq:Grev}`, `\eqref{eqn:R}`, left Lundberg equation, and Remark 2 (lines 195–207):
  `lundbergR`, `lundbergR_pow`, `lundbergR_eq_smul_leftGenMat`, `lundbergR_eq_lundbergG_of_unique`.
* Trajectory survival-hitting dualities (Section 4.2 and Section 5 lines 482, 499):
  `pathMeasure_survival_surplus_eq_revKernel_upperHitTime`,
  `statePathMeasure_ruinTime_surplus_eq_conj_upperHitProb`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2507_16448

/-! ### 1. Diagonal stationary matrix and time-reversed claim kernel -/

section ReversedKernel

/-- Diagonal matrix `Δ_π = diag(π)` with stationary probabilities `pmfVec π` along the diagonal. -/
noncomputable def diagStat {E : Type*} [DecidableEq E] (π : PMF E) : Matrix E E ℝ :=
  Matrix.diagonal (pmfVec π)

/-- Unfolding identity for `diagStat`. -/
theorem diagStat_def {E : Type*} [DecidableEq E] (π : PMF E) :
    diagStat π = Matrix.diagonal (pmfVec π) := rfl

/-- Entry evaluation for `diagStat`. -/
@[simp, grind =]
theorem diagStat_apply {E : Type*} [DecidableEq E] (π : PMF E) (i j : E) :
    diagStat π i j = if i = j then pmfVec π i else 0 := Matrix.diagonal_apply (pmfVec π) i j

/-- Explicit diagonal inverse `Δ_π⁻¹ = diag(π_i⁻¹)` of `diagStat π`. -/
noncomputable def invDiagStat {E : Type*} [DecidableEq E] (π : PMF E) : Matrix E E ℝ :=
  Matrix.diagonal fun i ↦ (pmfVec π i)⁻¹

/-- Unfolding identity for `invDiagStat`. -/
theorem invDiagStat_def {E : Type*} [DecidableEq E] (π : PMF E) :
    invDiagStat π = Matrix.diagonal fun i ↦ (pmfVec π i)⁻¹ := rfl

/-- Entry evaluation for `invDiagStat`. -/
@[simp, grind =]
theorem invDiagStat_apply {E : Type*} [DecidableEq E] (π : PMF E) (i j : E) :
    invDiagStat π i j = if i = j then (pmfVec π i)⁻¹ else 0 :=
  Matrix.diagonal_apply (fun k ↦ (pmfVec π k)⁻¹) i j

/-- Right inverse identity `Δ_π * Δ_π⁻¹ = 1` when `π` is strictly positive on every state. -/
theorem diagStat_mul_invDiagStat {E : Type*} [Fintype E] [DecidableEq E] {π : PMF E}
    (hπ_pos : ∀ i : E, 0 < pmfVec π i) : diagStat π * invDiagStat π = 1 := by
  rw [diagStat_def, invDiagStat_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (α := ℝ) (n := E) with i; exact mul_inv_cancel₀ (hπ_pos i).ne'

/-- Left inverse identity `Δ_π⁻¹ * Δ_π = 1` when `π` is strictly positive on every state. -/
theorem invDiagStat_mul_diagStat {E : Type*} [Fintype E] [DecidableEq E] {π : PMF E}
    (hπ_pos : ∀ i : E, 0 < pmfVec π i) : invDiagStat π * diagStat π = 1 := by
  rw [diagStat_def, invDiagStat_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (α := ℝ) (n := E) with i; exact inv_mul_cancel₀ (hπ_pos i).ne'

/-- `diagStat π` is an invertible matrix whenever `∀ i, 0 < pmfVec π i`. -/
theorem isUnit_diagStat {E : Type*} [Fintype E] [DecidableEq E] {π : PMF E}
    (hπ_pos : ∀ i : E, 0 < pmfVec π i) : IsUnit (diagStat π) :=
  ⟨⟨diagStat π, invDiagStat π, diagStat_mul_invDiagStat hπ_pos, invDiagStat_mul_diagStat hπ_pos⟩,
    rfl⟩

/-- Matrix inverse equality `(diagStat π)⁻¹ = invDiagStat π` for strictly positive `π`. -/
theorem diagStat_inv_eq_invDiagStat {E : Type*} [Fintype E] [DecidableEq E] {π : PMF E}
    (hπ_pos : ∀ i : E, 0 < pmfVec π i) : (diagStat π)⁻¹ = invDiagStat π :=
  Matrix.inv_eq_right_inv (diagStat_mul_invDiagStat hπ_pos)

/-- Entrywise formula for similarity conjugation `invDiagStat π * M * diagStat π`. -/
theorem invDiagStat_mul_mul_diagStat_apply {E : Type*} [Fintype E] [DecidableEq E]
    (π : PMF E) (M : Matrix E E ℝ) (i j : E) :
    (invDiagStat π * M * diagStat π) i j = (pmfVec π j / pmfVec π i) * M i j := by
  rw [invDiagStat_def, diagStat_def, Matrix.mul_diagonal, Matrix.diagonal_mul]; ring

/-- Entrywise formula for `(diagStat π)⁻¹ * M * diagStat π` when `∀ k, 0 < pmfVec π k`. -/
theorem diagStat_inv_mul_mul_diagStat_apply {E : Type*} [Fintype E] [DecidableEq E]
    {π : PMF E} (hπ_pos : ∀ k : E, 0 < pmfVec π k) (M : Matrix E E ℝ) (i j : E) :
    ((diagStat π)⁻¹ * M * diagStat π) i j = (pmfVec π j / pmfVec π i) * M i j := by
  rw [diagStat_inv_eq_invDiagStat hπ_pos, invDiagStat_mul_mul_diagStat_apply]

/-- Multiplicativity of similarity conjugation by `diagStat π` when `∀ i, 0 < pmfVec π i`. -/
theorem invDiagStat_conj_mul {E : Type*} [Fintype E] [DecidableEq E] {π : PMF E}
    (hπ_pos : ∀ i : E, 0 < pmfVec π i) (A B : Matrix E E ℝ) :
    (invDiagStat π * A * diagStat π) * (invDiagStat π * B * diagStat π) =
      invDiagStat π * (A * B) * diagStat π := by
  calc (invDiagStat π * A * diagStat π) * (invDiagStat π * B * diagStat π)
      = invDiagStat π * A * (diagStat π * invDiagStat π) * B * diagStat π := by
          simp only [Matrix.mul_assoc]
    _ = invDiagStat π * (A * B) * diagStat π := by
          rw [diagStat_mul_invDiagStat hπ_pos, Matrix.mul_one, Matrix.mul_assoc _ A B]

/-- Power compatibility `(invDiagStat π * M * diagStat π) ^ a = invDiagStat π * M ^ a * diagStat π`
under strict positivity of `π`. -/
theorem invDiagStat_conj_pow {E : Type*} [Fintype E] [DecidableEq E] {π : PMF E}
    (hπ_pos : ∀ i : E, 0 < pmfVec π i) (M : Matrix E E ℝ) : ∀ a : ℕ,
    (invDiagStat π * M * diagStat π) ^ a = invDiagStat π * M ^ a * diagStat π
  | 0 => by rw [pow_zero, pow_zero, Matrix.mul_one, invDiagStat_mul_diagStat hπ_pos]
  | a + 1 => by rw [pow_succ, invDiagStat_conj_pow hπ_pos M a, invDiagStat_conj_mul hπ_pos,
      ← pow_succ]

/-- Scalar bilinear-form invariance `π (invDiagStat π * Mᵀ * diagStat π) e = π M e` for every
square matrix `M` when `∀ i, 0 < pmfVec π i`. -/
theorem vecMul_invDiagStat_transpose_diagStat_dotProduct_one {E : Type*} [Fintype E]
    [DecidableEq E] {π : PMF E} (hπ_pos : ∀ i : E, 0 < pmfVec π i) (M : Matrix E E ℝ) :
    pmfVec π ᵥ* (invDiagStat π * Mᵀ * diagStat π) ⬝ᵥ 1 = pmfVec π ᵥ* M ⬝ᵥ 1 := by
  simp only [dotProduct, Matrix.vecMul, Pi.one_apply, mul_one,
    invDiagStat_mul_mul_diagStat_apply, Matrix.transpose_apply]
  refine (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_).trans Finset.sum_comm
  have hne : pmfVec π i ≠ 0 := (hπ_pos i).ne'; field_simp [hne]

/-- Scalar bilinear-form invariance with `(diagStat π)⁻¹`:
`π ((diagStat π)⁻¹ * Mᵀ * diagStat π) e = π M e`. -/
theorem vecMul_diagStat_inv_transpose_diagStat_dotProduct_one {E : Type*} [Fintype E]
    [DecidableEq E] {π : PMF E} (hπ_pos : ∀ i : E, 0 < pmfVec π i) (M : Matrix E E ℝ) :
    pmfVec π ᵥ* ((diagStat π)⁻¹ * Mᵀ * diagStat π) ⬝ᵥ 1 = pmfVec π ᵥ* M ⬝ᵥ 1 := by
  rw [diagStat_inv_eq_invDiagStat hπ_pos]
  exact vecMul_invDiagStat_transpose_diagStat_dotProduct_one hπ_pos M

/-- Scalar bilinear-form product identity
`π ((Δ_π⁻¹ Bᵀ Δ_π) (Δ_π⁻¹ Aᵀ Δ_π)) e = π (A B) e` under strict positivity of `π`. -/
theorem vecMul_diagStat_inv_conj_mul_dotProduct_one {E : Type*} [Fintype E] [DecidableEq E]
    {π : PMF E} (hπ_pos : ∀ i : E, 0 < pmfVec π i) (A B : Matrix E E ℝ) :
    pmfVec π ᵥ* (((diagStat π)⁻¹ * Bᵀ * diagStat π) * ((diagStat π)⁻¹ * Aᵀ * diagStat π)) ⬝ᵥ 1 =
      pmfVec π ᵥ* (A * B) ⬝ᵥ 1 := by
  rw [diagStat_inv_eq_invDiagStat hπ_pos, invDiagStat_conj_mul hπ_pos, ← Matrix.transpose_mul]
  exact vecMul_invDiagStat_transpose_diagStat_dotProduct_one hπ_pos (A * B)

private lemma pi_ne_zero_of_pos {E : Type*} {π : PMF E} (hπ_pos : ∀ i : E, 0 < pmfVec π i)
    (i : E) : π i ≠ 0 := fun h0 ↦ by
  have := hπ_pos i; rw [pmfVec_apply, h0, ENNReal.toReal_zero] at this; exact lt_irrefl 0 this

private lemma hasSum_revKernel_weights {E : Type*} [Fintype E] (κ : E → PMF (ℕ × E))
    (π : PMF E) (hπ : IsStationary κ π) (hπ_pos : ∀ k : E, 0 < pmfVec π k) (i : E) :
    HasSum (fun p : ℕ × E ↦ (π p.2 * κ p.2 (p.1, i)) / π i) 1 := by
  have hpi_ne0 : π i ≠ 0 := pi_ne_zero_of_pos hπ_pos i
  have hreal_eq : ∀ (m : ℕ) (j : E), (π j * κ j (m, i)) / π i =
      ENNReal.ofReal ((pmfVec π j / pmfVec π i) * claimMat κ m j i) := fun m j ↦ by
    have hfin : (π j * κ j (m, i)) / π i ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.mul_ne_top (π.apply_ne_top j) ((κ j).apply_ne_top (m, i))) hpi_ne0
    rw [← ENNReal.ofReal_toReal hfin, ENNReal.toReal_div, ENNReal.toReal_mul]
    congr 1; simp only [pmfVec_apply, claimMat_apply]; ring
  have htsum : (∑' p : ℕ × E, (π p.2 * κ p.2 (p.1, i)) / π i) = 1 := by
    rw [tsum_prod', tsum_comm]; simp_rw [tsum_fintype, hreal_eq]
    have hcol : ∀ j : E,
        (∑' m : ℕ, ENNReal.ofReal ((pmfVec π j / pmfVec π i) * claimMat κ m j i)) =
          ENNReal.ofReal ((pmfVec π j / pmfVec π i) * transMat κ j i) := fun j ↦ by
      rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun m ↦ mul_nonneg (div_nonneg (pmfVec_nonneg π j) (hπ_pos i).le)
            (claimMat_nonneg κ m j i)) ((summable_claimMat κ j i).mul_left _),
        tsum_mul_left, ← transMat_apply]
    simp_rw [hcol]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦
        mul_nonneg (div_nonneg (pmfVec_nonneg π j) (hπ_pos i).le) (transMat_nonneg κ j i)]
    have hrow : ∑ j : E, pmfVec π j * transMat κ j i = pmfVec π i := by
      simpa [Matrix.vecMul, dotProduct] using congrFun hπ i
    have htot : ∑ j : E, (pmfVec π j / pmfVec π i) * transMat κ j i = 1 := by
      calc ∑ j : E, (pmfVec π j / pmfVec π i) * transMat κ j i
          = (∑ j : E, pmfVec π j * transMat κ j i) / pmfVec π i := by
              rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 1 := by rw [hrow, div_self (hπ_pos i).ne']
    rw [htot, ENNReal.ofReal_one]
  rw [← htsum]; exact CompleteLattice.summable.hasSum

/-- Time-reversed joint claim-and-environment transition kernel `κ̃` sending state `i : E` to the
probability mass function on `ℕ × E` with mass `(π j * κ j (m, i)) / π i` at `(m, j)`. -/
noncomputable def revKernel {E : Type*} [Fintype E] (κ : E → PMF (ℕ × E)) (π : PMF E)
    (hπ : IsStationary κ π) (hπ_pos : ∀ i : E, 0 < pmfVec π i) (i : E) : PMF (ℕ × E) :=
  ⟨fun p ↦ (π p.2 * κ p.2 (p.1, i)) / π i, by exact hasSum_revKernel_weights κ π hπ hπ_pos i⟩

/-- Point-mass evaluation for `revKernel`. -/
@[simp, grind =]
theorem revKernel_apply {E : Type*} [Fintype E] (κ : E → PMF (ℕ × E)) (π : PMF E)
    (hπ : IsStationary κ π) (hπ_pos : ∀ k : E, 0 < pmfVec π k) (i : E) (p : ℕ × E) :
    revKernel κ π hπ hπ_pos i p = (π p.2 * κ p.2 (p.1, i)) / π i := rfl

/-- Entrywise time-reversed claim matrix formula `Λ̃(m)_{i, j} = (π_j / π_i) * Λ(m)_{j, i}`. -/
theorem claimMat_revKernel_apply {E : Type*} [Fintype E] (κ : E → PMF (ℕ × E)) (π : PMF E)
    (hπ : IsStationary κ π) (hπ_pos : ∀ k : E, 0 < pmfVec π k) (m : ℕ) (i j : E) :
    claimMat (revKernel κ π hπ hπ_pos) m i j = (pmfVec π j / pmfVec π i) * claimMat κ m j i := by
  rw [claimMat_apply, revKernel_apply, ENNReal.toReal_div, ENNReal.toReal_mul, pmfVec_apply,
    pmfVec_apply, claimMat_apply]; ring

/-- Similarity form `Λ̃(m) = invDiagStat π * Λ(m)ᵀ * diagStat π` of the time-reversed claim
matrix. -/
theorem claimMat_revKernel_eq_invDiagStat {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (π : PMF E) (hπ : IsStationary κ π)
    (hπ_pos : ∀ k : E, 0 < pmfVec π k) (m : ℕ) :
    claimMat (revKernel κ π hπ hπ_pos) m = invDiagStat π * (claimMat κ m)ᵀ * diagStat π := by
  ext i j; rw [claimMat_revKernel_apply, invDiagStat_mul_mul_diagStat_apply, Matrix.transpose_apply]

/-- **Time-reversed claim matrix identity (`Λ̃(m) = Δ_π⁻¹ Λ(m)ᵀ Δ_π`)**: the jump distribution
matrix of `revKernel` is obtained from `claimMat κ m` by transpose and stationary diagonal
conjugation. -/
theorem claimMat_revKernel {E : Type*} [Fintype E] [DecidableEq E] (κ : E → PMF (ℕ × E))
    (π : PMF E) (hπ : IsStationary κ π) (hπ_pos : ∀ k : E, 0 < pmfVec π k) (m : ℕ) :
    claimMat (revKernel κ π hπ hπ_pos) m = (diagStat π)⁻¹ * (claimMat κ m)ᵀ * diagStat π := by
  rw [diagStat_inv_eq_invDiagStat hπ_pos, claimMat_revKernel_eq_invDiagStat]

/-- `n`-fold matrix convolution identity `Λ̃^{*n}(m) = Δ_π⁻¹ (Λ^{*n}(m))ᵀ Δ_π` for the
time-reversed claim kernel. -/
theorem claimMatConv_revKernel {E : Type*} [Fintype E] [DecidableEq E] (κ : E → PMF (ℕ × E))
    (π : PMF E) (hπ : IsStationary κ π) (hπ_pos : ∀ k : E, 0 < pmfVec π k) (n m : ℕ) :
    claimMatConv (revKernel κ π hπ hπ_pos) n m =
      (diagStat π)⁻¹ * (claimMatConv κ n m)ᵀ * diagStat π := by
  rw [diagStat_inv_eq_invDiagStat hπ_pos]
  induction n generalizing m with
  | zero =>
    rw [claimMatConv_zero, claimMatConv_zero]
    split_ifs <;> [rw [Matrix.transpose_one, Matrix.mul_one, invDiagStat_mul_diagStat hπ_pos]; simp]
  | succ n ih =>
    rw [claimMatConv_succ, claimMatConv_succ_left κ n m, Matrix.transpose_sum, Finset.mul_sum,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [ih (m - k), claimMat_revKernel_eq_invDiagStat, invDiagStat_conj_mul hπ_pos,
        Matrix.transpose_mul]

/-- Entrywise time-reversed transition matrix formula `P̃_{i, j} = (π_j / π_i) * P_{j, i}`. -/
theorem transMat_revKernel_apply {E : Type*} [Fintype E] (κ : E → PMF (ℕ × E)) (π : PMF E)
    (hπ : IsStationary κ π) (hπ_pos : ∀ k : E, 0 < pmfVec π k) (i j : E) :
    transMat (revKernel κ π hπ hπ_pos) i j = (pmfVec π j / pmfVec π i) * transMat κ j i := by
  rw [transMat_apply]; simp_rw [claimMat_revKernel_apply]; rw [tsum_mul_left, ← transMat_apply]

/-- Time-reversed marginal transition matrix `P̃ = Δ_π⁻¹ Pᵀ Δ_π`. -/
theorem transMat_revKernel {E : Type*} [Fintype E] [DecidableEq E] (κ : E → PMF (ℕ × E))
    (π : PMF E) (hπ : IsStationary κ π) (hπ_pos : ∀ k : E, 0 < pmfVec π k) :
    transMat (revKernel κ π hπ hπ_pos) = (diagStat π)⁻¹ * (transMat κ)ᵀ * diagStat π := by
  ext i j
  rw [transMat_revKernel_apply, diagStat_inv_mul_mul_diagStat_apply hπ_pos, Matrix.transpose_apply]

/-- The stationary distribution `π` of `κ` is also stationary for `revKernel κ π hπ hπ_pos`. -/
theorem isStationary_revKernel {E : Type*} [Fintype E] (κ : E → PMF (ℕ × E)) (π : PMF E)
    (hπ : IsStationary κ π) (hπ_pos : ∀ k : E, 0 < pmfVec π k) :
    IsStationary (revKernel κ π hπ hπ_pos) π := by
  ext j
  simp only [Matrix.vecMul, dotProduct, transMat_revKernel_apply]
  have hterm : ∀ i : E, pmfVec π i * (pmfVec π j / pmfVec π i * transMat κ j i) =
      pmfVec π j * transMat κ j i := fun i ↦ by
    have hne : pmfVec π i ≠ 0 := (hπ_pos i).ne'; field_simp [hne]
  simp_rw [hterm]; rw [← Finset.mul_sum]
  have hrow1 : ∑ i : E, transMat κ j i = 1 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun (transMat_mulVec_one κ) j
  rw [hrow1, mul_one]

end ReversedKernel

/-! ### 2. Finite-horizon reversed trajectory `(X̃, J̃)` and path-law equivalence -/

section ReversedTrajectory

/-- Time-reversed surplus process `X̃_k := X_n - X_{n-k}` on horizon `n : ℕ`. -/
def revSurplus {E : Type*} (x : ℤ) (n : ℕ) (ω : ℕ → ℕ × E) (k : ℕ) : ℤ :=
  surplus x ω n - surplus x ω (n - k)

/-- Unfolding identity for `revSurplus`. -/
theorem revSurplus_def {E : Type*} (x : ℤ) (n : ℕ) (ω : ℕ → ℕ × E) (k : ℕ) :
    revSurplus x n ω k = surplus x ω n - surplus x ω (n - k) := rfl

/-- `revSurplus x n ω k` is independent of the initial surplus `x`. -/
theorem revSurplus_indep_x {E : Type*} (x : ℤ) (n : ℕ) (ω : ℕ → ℕ × E) (k : ℕ) :
    revSurplus x n ω k = revSurplus 0 n ω k := by simp only [revSurplus_def, surplus_def]; ring

/-- Initial value `X̃_0 = 0` of the time-reversed surplus process. -/
@[simp, grind =]
theorem revSurplus_zero {E : Type*} (x : ℤ) (n : ℕ) (ω : ℕ → ℕ × E) :
    revSurplus x n ω 0 = 0 := by simp [revSurplus_def]

/-- Terminal value `X̃_n = X_n - x` of the time-reversed surplus process. -/
theorem revSurplus_self {E : Type*} (x : ℤ) (n : ℕ) (ω : ℕ → ℕ × E) :
    revSurplus x n ω n = surplus x ω n - x := by simp [revSurplus_def]

/-- Explicit claim-sum representation `X̃_k = k - ∑_{r=1}^k C_{n-r+1}` for `k ≤ n`. -/
theorem revSurplus_eq_sub_sum {E : Type*} (x : ℤ) {n k : ℕ} (ω : ℕ → ℕ × E) (hk : k ≤ n) :
    revSurplus x n ω k = (k : ℤ) - ∑ r ∈ Finset.Icc 1 k, (claimSize ω (n - r + 1) : ℤ) := by
  have hpart : Finset.Icc 1 n = Finset.Icc 1 (n - k) ∪ Finset.Icc (n - k + 1) n := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (n - k)) (Finset.Icc (n - k + 1) n) :=
    Finset.disjoint_left.mpr fun s h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
  have hagg : aggClaim ω n =
      aggClaim ω (n - k) + ∑ s ∈ Finset.Icc (n - k + 1) n, claimSize ω s := by
    rw [aggClaim_def, aggClaim_def, hpart, Finset.sum_union hdisj]
  have hbij : (∑ r ∈ Finset.Icc 1 k, claimSize ω (n - r + 1)) =
      ∑ s ∈ Finset.Icc (n - k + 1) n, claimSize ω s := by
    refine Finset.sum_bij (fun r _ ↦ n - r + 1) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
    · intro r₁ hr₁ r₂ hr₂ _; simp only [Finset.mem_Icc] at hr₁ hr₂; omega
    · intro s hs; simp only [Finset.mem_Icc] at hs
      exact ⟨n - s + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
  rw [revSurplus_def, surplus_def, surplus_def, hagg, ← hbij]
  push_cast [Nat.cast_sub hk]; ring

/-- Time-reversed environment state `J̃_k := J_{n-k}` on horizon `n : ℕ`. -/
def revEnvState {E : Type*} (n : ℕ) (ω : ℕ → ℕ × E) (k : ℕ) : E := envState ω (n - k)

/-- Unfolding identity for `revEnvState`. -/
theorem revEnvState_def {E : Type*} (n : ℕ) (ω : ℕ → ℕ × E) (k : ℕ) :
    revEnvState n ω k = envState ω (n - k) := rfl

/-- Initial value `J̃_0 = J_n` of the time-reversed environment state. -/
@[simp]
theorem revEnvState_zero {E : Type*} (n : ℕ) (ω : ℕ → ℕ × E) :
    revEnvState n ω 0 = envState ω n := by simp [revEnvState_def]

/-- Terminal value `J̃_n = J_0` of the time-reversed environment state. -/
theorem revEnvState_self {E : Type*} (n : ℕ) (ω : ℕ → ℕ × E) :
    revEnvState n ω n = envState ω 0 := by simp [revEnvState_def]

/-- Time-reversed period-`k` claim size `C̃_k := C_{n-k+1}` on horizon `n : ℕ`. -/
def revClaimSize {E : Type*} (n : ℕ) (ω : ℕ → ℕ × E) (k : ℕ) : ℕ := claimSize ω (n + 1 - k)

/-- Unfolding identity for `revClaimSize`. -/
theorem revClaimSize_def {E : Type*} (n : ℕ) (ω : ℕ → ℕ × E) (k : ℕ) :
    revClaimSize n ω k = claimSize ω (n + 1 - k) := rfl

/-- Canonical finite-horizon reversed trajectory `revTrajectory n ω` on path space `ℕ → ℕ × E`. -/
def revTrajectory {E : Type*} (n : ℕ) (ω : ℕ → ℕ × E) : ℕ → ℕ × E := fun k ↦
  if k = 0 then (0, envState ω n)
  else if k ≤ n then (claimSize ω (n + 1 - k), envState ω (n - k))
  else ω k

/-- Unfolding identity for `revTrajectory`. -/
theorem revTrajectory_def {E : Type*} (n : ℕ) (ω : ℕ → ℕ × E) :
    revTrajectory n ω = fun k ↦
      if k = 0 then (0, envState ω n)
      else if k ≤ n then (claimSize ω (n + 1 - k), envState ω (n - k))
      else ω k := rfl

/-- Time-`0` value `revTrajectory n ω 0 = (0, envState ω n)`. -/
@[simp]
theorem revTrajectory_zero {E : Type*} (n : ℕ) (ω : ℕ → ℕ × E) :
    revTrajectory n ω 0 = (0, envState ω n) := rfl

/-- Environment states along `revTrajectory n ω` agree with `revEnvState n ω` for `k ≤ n`. -/
theorem envState_revTrajectory {E : Type*} {n k : ℕ} (ω : ℕ → ℕ × E) (hk : k ≤ n) :
    envState (revTrajectory n ω) k = revEnvState n ω k := by
  cases k <;> [rfl; simp [revTrajectory_def, revEnvState_def, hk]]

/-- Claim sizes along `revTrajectory n ω` agree with `revClaimSize n ω` for `1 ≤ k ≤ n`. -/
theorem claimSize_revTrajectory {E : Type*} {n k : ℕ} (ω : ℕ → ℕ × E)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    claimSize (revTrajectory n ω) k = revClaimSize n ω k := by
  have hk0 : k ≠ 0 := by omega
  simp [revTrajectory_def, revClaimSize_def, hk0, hkn]

/-- Aggregate claims along `revTrajectory n ω` satisfy
`S_k(revTrajectory n ω) = ∑_{r=1}^k C_{n-r+1}(ω)` for `k ≤ n`. -/
theorem aggClaim_revTrajectory {E : Type*} {n k : ℕ} (ω : ℕ → ℕ × E) (hk : k ≤ n) :
    aggClaim (revTrajectory n ω) k = ∑ r ∈ Finset.Icc 1 k, claimSize ω (n - r + 1) := by
  rw [aggClaim_def]; refine Finset.sum_congr rfl fun r hr ↦ ?_
  obtain ⟨hr1, hrk⟩ := Finset.mem_Icc.mp hr
  rw [claimSize_revTrajectory ω hr1 (hrk.trans hk), revClaimSize_def,
    show n + 1 - r = n - r + 1 by omega]

/-- Surplus along `revTrajectory n ω` from zero initial surplus equals `revSurplus x n ω k` for all
`k ≤ n`. -/
theorem surplus_revTrajectory {E : Type*} (x : ℤ) {n k : ℕ} (ω : ℕ → ℕ × E) (hk : k ≤ n) :
    surplus 0 (revTrajectory n ω) k = revSurplus x n ω k := by
  rw [surplus_def, zero_add, aggClaim_revTrajectory ω hk, revSurplus_eq_sub_sum x ω hk,
    Nat.cast_sum]

/-- Measurability of `revTrajectory n` on `ℕ → ℕ × E`. -/
@[fun_prop]
theorem measurable_revTrajectory {E : Type*} [MeasurableSpace E] (n : ℕ) :
    Measurable (revTrajectory (E := E) n) :=
  measurable_pi_iff.mpr fun k ↦ by
    by_cases hk0 : k = 0
    · subst hk0; exact measurable_const.prodMk (measurable_envState n)
    · by_cases hkn : k ≤ n
      · have heq : (fun ω : ℕ → ℕ × E ↦ revTrajectory n ω k) =
            fun ω ↦ (claimSize ω (n + 1 - k), envState ω (n - k)) :=
          funext fun ω ↦ by simp [revTrajectory_def, hk0, hkn]
        rw [heq]; exact (measurable_claimSize (n + 1 - k)).prodMk (measurable_envState (n - k))
      · have heq : (fun ω : ℕ → ℕ × E ↦ revTrajectory n ω k) = fun ω ↦ ω k :=
          funext fun ω ↦ by simp [revTrajectory_def, hk0, hkn]
        rw [heq]; exact measurable_pi_apply k

/-- If `A` depends only on `(ω 0, …, ω n)`, then `revTrajectory n ⁻¹' A` also depends only on
`(ω 0, …, ω n)`. -/
theorem depends_on_prefix_preimage_revTrajectory {E : Type*} {n : ℕ} {A : Set (ℕ → ℕ × E)}
    (hA : ∀ ω₁ ω₂ : ℕ → ℕ × E, (∀ k ≤ n, ω₁ k = ω₂ k) → (ω₁ ∈ A ↔ ω₂ ∈ A)) :
    ∀ ω₁ ω₂ : ℕ → ℕ × E, (∀ k ≤ n, ω₁ k = ω₂ k) →
      (ω₁ ∈ revTrajectory n ⁻¹' A ↔ ω₂ ∈ revTrajectory n ⁻¹' A) := fun ω₁ ω₂ h ↦
  hA (revTrajectory n ω₁) (revTrajectory n ω₂) fun k hk ↦ by
    by_cases hk0 : k = 0
    · subst hk0; simp [envState_apply, h n le_rfl]
    · simp only [revTrajectory_def, hk0, ↓reduceIte, hk, claimSize_apply, envState_apply,
        h (n + 1 - k) (by omega), h (n - k) (by omega)]

private def cylZero {E : Type*} (n : ℕ) (u : Fin (n + 1) → E) (c : Fin n → ℕ) :
    Set (ℕ → ℕ × E) :=
  {ω | claimSize ω 0 = 0 ∧ envState ω 0 = u 0 ∧
    ∀ k : Fin n, claimSize ω (k.1 + 1) = c k ∧ envState ω (k.1 + 1) = u k.succ}

private def cylRaw {E : Type*} (n : ℕ) (u : Fin (n + 1) → E) (c : Fin n → ℕ) :
    Set (ℕ → ℕ × E) :=
  {ω | envState ω 0 = u 0 ∧
    ∀ k : Fin n, claimSize ω (k.1 + 1) = c k ∧ envState ω (k.1 + 1) = u k.succ}

private def mkCylPath {E : Type*} (n : ℕ) (u : Fin (n + 1) → E) (c : Fin n → ℕ) :
    ℕ → ℕ × E := fun k ↦
  if _ : k = 0 then (0, u 0)
  else if hkn : k ≤ n then (c ⟨k - 1, by omega⟩, u ⟨k, by omega⟩)
  else (0, u 0)

private lemma eq_mkCylPath_on_prefix {E : Type*} {n : ℕ} {u : Fin (n + 1) → E} {c : Fin n → ℕ}
    {ω : ℕ → ℕ × E} (hω : ω ∈ cylZero n u c) : ∀ k ≤ n, ω k = mkCylPath n u c k := by
  obtain ⟨hc0, hu0, hstep⟩ := hω; intro k hk
  by_cases hk0 : k = 0
  · subst hk0; exact Prod.ext hc0 hu0
  · obtain ⟨hc, hu⟩ := hstep ⟨k - 1, by omega⟩
    simp only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0)] at hc hu
    have hsucc : (⟨k - 1, by omega⟩ : Fin n).succ = ⟨k, by omega⟩ := Fin.ext (by simp; omega)
    rw [hsucc] at hu; simp only [mkCylPath, hk0, hk, ↓reduceDIte]; exact Prod.ext hc hu

private lemma envState_mkCylPath_last {E : Type*} (n : ℕ) (u : Fin (n + 1) → E) (c : Fin n → ℕ) :
    envState (mkCylPath n u c) n = u (Fin.last n) := by
  by_cases hn : n = 0 <;> [(subst hn; rfl); simp [mkCylPath, hn, envState_apply, Fin.last]]

private lemma preimage_revTrajectory_cylZero {E : Type*} (n : ℕ)
    (u : Fin (n + 1) → E) (c : Fin n → ℕ) :
    revTrajectory n ⁻¹' cylZero n u c = cylRaw n (fun s ↦ u s.rev) (fun r ↦ c r.rev) := by
  ext ω; simp only [Set.mem_preimage, cylZero, cylRaw, Set.mem_ofPred_eq]
  have hc0 : claimSize (revTrajectory n ω) 0 = 0 := rfl
  have he0 : envState (revTrajectory n ω) 0 = envState ω n := rfl
  rw [hc0, he0, eq_self, true_and]
  refine ⟨fun ⟨hn_eq, hstep⟩ ↦ ⟨?_, fun r ↦ ?_⟩, fun ⟨h0_eq, hstep⟩ ↦ ?_⟩
  · cases n with
    | zero => simpa using hn_eq
    | succ m =>
      have hm := (hstep (Fin.last m)).2
      rw [envState_revTrajectory ω (by simp [Fin.last]), revEnvState_def] at hm
      have hsub : m + 1 - ((Fin.last m).1 + 1) = 0 := by simp [Fin.last]
      have hlast : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext (by simp [Fin.last])
      rwa [hsub, hlast, ← Fin.rev_zero] at hm
  · obtain ⟨hcr, _⟩ := hstep r.rev
    have hrn : r.rev.1 + 1 ≤ n := by have := r.rev.2; omega
    rw [claimSize_revTrajectory ω (Nat.succ_le_succ (Nat.zero_le _)) hrn, revClaimSize_def,
      show n + 1 - (r.rev.1 + 1) = r.1 + 1 by simp [Fin.val_rev]; omega] at hcr
    refine ⟨hcr, ?_⟩
    by_cases hlast_r : r.1 + 1 = n
    · rwa [show r.succ = Fin.last n from Fin.ext (by simpa [Fin.last] using hlast_r),
        Fin.rev_last, hlast_r]
    · let r' : Fin n := ⟨r.1 + 1, by omega⟩
      have her' := (hstep r'.rev).2
      rw [envState_revTrajectory ω (by have := r'.rev.2; omega), revEnvState_def,
        show n - (r'.rev.1 + 1) = r.1 + 1 by simp [r', Fin.val_rev]; omega,
        show r'.rev.succ = r.succ.rev from Fin.ext (by simp [r', Fin.val_rev]; omega)] at her'
      exact her'
  · have hall_env : ∀ s : Fin (n + 1), envState ω s.1 = u s.rev := fun s ↦
      Fin.cases (by simpa using h0_eq) (fun r ↦ (hstep r).2) s
    refine ⟨by simpa [Fin.rev_last] using hall_env (Fin.last n), fun k ↦ ?_⟩
    have hkn : k.1 + 1 ≤ n := by have := k.2; omega
    rw [claimSize_revTrajectory ω (Nat.succ_le_succ (Nat.zero_le _)) hkn, revClaimSize_def,
      envState_revTrajectory ω hkn, revEnvState_def]
    have hck := (hstep k.rev).1
    rw [show k.rev.1 + 1 = n + 1 - (k.1 + 1) by simp [Fin.val_rev]; omega, Fin.rev_rev] at hck
    have hek := hall_env ⟨n - (k.1 + 1), by omega⟩
    rw [show (⟨n - (k.1 + 1), by omega⟩ : Fin (n + 1)).rev = k.succ from
      Fin.ext (by simp [Fin.val_rev]; omega)] at hek
    exact ⟨hck, hek⟩

private lemma telescope_pmfVec_prod {E : Type*} (π : PMF E) (hπ_pos : ∀ k : E, 0 < pmfVec π k) :
    ∀ (n : ℕ) (u : Fin (n + 1) → E) (f : Fin n → ℝ),
      pmfVec π (u 0) * ∏ k : Fin n, ((pmfVec π (u k.succ) / pmfVec π (u k.castSucc)) * f k) =
        pmfVec π (u (Fin.last n)) * ∏ k : Fin n, f k
  | 0, _, _ => by simp [Fin.last]
  | n + 1, u, f => by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, ← mul_assoc]
    have hih := telescope_pmfVec_prod π hπ_pos n (fun s ↦ u s.castSucc) (fun k ↦ f k.castSucc)
    simp only [Fin.castSucc_zero, ← Fin.succ_castSucc] at hih
    rw [hih, show (Fin.last n).succ = Fin.last (n + 1) from Fin.ext (by simp [Fin.last])]
    have hne : pmfVec π (u (Fin.last n).castSucc) ≠ 0 := (hπ_pos _).ne'
    field_simp [hne]

private lemma measure_eq_of_subset_of_diff_null {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {S T : Set Ω} (hsub : S ⊆ T) (hnull : μ (T \ S) = 0) : μ S = μ T := by
  have hcov : T ⊆ S ∪ (T \ S) := fun ω hT ↦ by
    by_cases hS : ω ∈ S <;> [exact Or.inl hS; exact Or.inr ⟨hT, hS⟩]
  exact le_antisymm (measure_mono hsub)
    ((measure_mono hcov).trans ((measure_union_le _ _).trans (by rw [hnull, add_zero])))

private lemma statePathMeasure_ae_zero_ne {E : Type*} [Fintype E] [MeasurableSpace E]
    [DiscreteMeasurableSpace E] (κ : E → PMF (ℕ × E)) (i : E) :
    statePathMeasure κ i {ω | ω 0 ≠ (0, i)} = 0 := by
  rw [statePathMeasure_eq_markovChainLaw_dirac]
  exact ae_iff.mp (TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (stepKernel κ) (0, i))

private lemma statePathMeasure_cylRaw_toReal {E : Type*} [Fintype E] [MeasurableSpace E]
    [DiscreteMeasurableSpace E] (κ : E → PMF (ℕ × E)) (n : ℕ)
    (u : Fin (n + 1) → E) (c : Fin n → ℕ) :
    (statePathMeasure κ (u 0) (cylRaw n u c)).toReal =
      ∏ k : Fin n, claimMat κ (c k) (u k.castSucc) (u k.succ) := by
  let T : Set (ℕ → ℕ × E) :=
    {ω | ∀ k : Fin n, claimSize ω (k.1 + 1) = c k ∧ envState ω (k.1 + 1) = u k.succ}
  have hdiff : T \ cylRaw n u c ⊆ {ω | ω 0 ≠ (0, u 0)} :=
    fun ω ⟨hT, hnot⟩ h0 ↦ hnot ⟨congrArg Prod.snd h0, hT⟩
  have hmeas_eq : statePathMeasure κ (u 0) (cylRaw n u c) = statePathMeasure κ (u 0) T :=
    measure_eq_of_subset_of_diff_null _ (fun _ hω ↦ hω.2)
      (measure_mono_null hdiff (statePathMeasure_ae_zero_ne κ (u 0)))
  have hcons : Fin.cons (α := fun _ ↦ E) (u 0) (fun k : Fin n ↦ u k.succ) = u := by
    ext s; refine Fin.cases rfl (fun _ ↦ rfl) s
  rw [hmeas_eq]; simp only [T, statePathMeasure_cylinder_toReal, hcons]

private lemma statePathMeasure_cylZero_toReal {E : Type*} [Fintype E] [MeasurableSpace E]
    [DiscreteMeasurableSpace E] (κ : E → PMF (ℕ × E)) (n : ℕ)
    (u : Fin (n + 1) → E) (c : Fin n → ℕ) :
    (statePathMeasure κ (u 0) (cylZero n u c)).toReal =
      ∏ k : Fin n, claimMat κ (c k) (u k.castSucc) (u k.succ) := by
  have hdiff : cylRaw n u c \ cylZero n u c ⊆ {ω | ω 0 ≠ (0, u 0)} :=
    fun ω ⟨hraw, hnot⟩ h0 ↦ hnot ⟨congrArg Prod.fst h0, hraw⟩
  rw [measure_eq_of_subset_of_diff_null _ (S := cylZero n u c) (T := cylRaw n u c) (fun _ hω ↦ hω.2)
      (measure_mono_null hdiff (statePathMeasure_ae_zero_ne κ (u 0))),
    statePathMeasure_cylRaw_toReal]

/-- **Fixed-endpoint trajectory reversal identity**: for any event `A` depending only on
`(ω 0, …, ω n)` on which `J_n = i`,
`π_i * ℙ_i(J_n = j, revTrajectory n ω ∈ A) = π_j * ℙ̃_j(A)`. -/
theorem statePathMeasure_revTrajectory_toReal {E : Type*} [Fintype E] [MeasurableSpace E]
    [DiscreteMeasurableSpace E] (κ : E → PMF (ℕ × E)) (π : PMF E) (hπ : IsStationary κ π)
    (hπ_pos : ∀ k : E, 0 < pmfVec π k) (n : ℕ) (i j : E) {A : Set (ℕ → ℕ × E)}
    (hA : ∀ ω₁ ω₂ : ℕ → ℕ × E, (∀ k ≤ n, ω₁ k = ω₂ k) → (ω₁ ∈ A ↔ ω₂ ∈ A))
    (hi : ∀ ω ∈ A, envState ω n = i) :
    pmfVec π i * (statePathMeasure κ i {ω | envState ω n = j ∧ revTrajectory n ω ∈ A}).toReal =
      pmfVec π j * (statePathMeasure (revKernel κ π hπ hπ_pos) j A).toReal := by
  let Idx := {p : (Fin (n + 1) → E) × (Fin n → ℕ) // p.1 0 = j ∧ mkCylPath n p.1 p.2 ∈ A}
  let C : Idx → Set (ℕ → ℕ × E) := fun p ↦ cylZero n p.1.1 p.1.2
  have hC_meas : ∀ p : Idx, MeasurableSet (C p) := fun p ↦
    measurableSet_of_depends_on_prefix (k := n) fun ω₁ ω₂ h ↦ by
      simp only [C, cylZero, Set.mem_ofPred_eq, claimSize_apply, envState_apply,
        h 0 (Nat.zero_le n)]
      exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun k ↦ by
        rw [h (k.1 + 1) (Nat.succ_le_of_lt k.2)]
  have hC_disj : Pairwise (Function.onFun Disjoint C) := fun p₁ p₂ hne ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ hne <| Subtype.ext <| Prod.ext
      (funext fun s ↦ Fin.cases (h1.2.1.symm.trans h2.2.1)
        (fun k ↦ (h1.2.2 k).2.symm.trans (h2.2.2 k).2) s)
      (funext fun k ↦ (h1.2.2 k).1.symm.trans (h2.2.2 k).1)
  have hU_eq : (⋃ p : Idx, C p) = A ∩ {ω | claimSize ω 0 = 0 ∧ envState ω 0 = j} := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, C]
    refine ⟨fun ⟨p, hω⟩ ↦ ⟨(hA _ _ (eq_mkCylPath_on_prefix hω)).mpr p.2.2,
      hω.1, hω.2.1.trans p.2.1⟩, fun ⟨hωA, hc0, he0⟩ ↦ ?_⟩
    have hmem : ω ∈ cylZero n (fun s ↦ envState ω s.1) (fun k ↦ claimSize ω (k.1 + 1)) :=
      ⟨hc0, rfl, fun _ ↦ ⟨rfl, rfl⟩⟩
    exact ⟨⟨(_, _), he0, (hA _ _ (eq_mkCylPath_on_prefix hmem)).mp hωA⟩, hmem⟩
  have hpre_union : {ω | envState ω n = j ∧ revTrajectory n ω ∈ A} =
      ⋃ p : Idx, revTrajectory n ⁻¹' C p := by
    rw [← Set.preimage_iUnion, hU_eq]; ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff]
    have hc0 : claimSize (revTrajectory n ω) 0 = 0 := rfl
    have he0 : envState (revTrajectory n ω) 0 = envState ω n := rfl
    rw [hc0, he0]; tauto
  have hpre_disj : Pairwise (Function.onFun Disjoint fun p : Idx ↦ revTrajectory n ⁻¹' C p) :=
    fun _ _ hne ↦ (hC_disj hne).preimage (revTrajectory n)
  have hrhs_ae : statePathMeasure (revKernel κ π hπ hπ_pos) j A =
      statePathMeasure (revKernel κ π hπ hπ_pos) j (⋃ p : Idx, C p) := by
    rw [hU_eq]
    have hdiff : A \ (A ∩ {ω | claimSize ω 0 = 0 ∧ envState ω 0 = j}) ⊆ {ω | ω 0 ≠ (0, j)} :=
      fun ω ⟨hωA, hnot⟩ h0 ↦ hnot ⟨hωA, congrArg Prod.fst h0, congrArg Prod.snd h0⟩
    exact (measure_eq_of_subset_of_diff_null _ Set.inter_subset_left
      (measure_mono_null hdiff (statePathMeasure_ae_zero_ne _ j))).symm
  have hterm_enn : ∀ p : Idx, π i * statePathMeasure κ i (revTrajectory n ⁻¹' C p) =
      π j * statePathMeasure (revKernel κ π hπ hπ_pos) j (C p) := fun p ↦ by
    let u := p.1.1; let c := p.1.2
    have hu0 : u 0 = j := p.2.1
    have hulast : u (Fin.last n) = i := (envState_mkCylPath_last n u c).symm.trans (hi _ p.2.2)
    have hreal : pmfVec π i * (statePathMeasure κ i (revTrajectory n ⁻¹' C p)).toReal =
        pmfVec π j * (statePathMeasure (revKernel κ π hπ hπ_pos) j (C p)).toReal := by
      change pmfVec π i * (statePathMeasure κ i (revTrajectory n ⁻¹' cylZero n u c)).toReal =
        pmfVec π j * (statePathMeasure (revKernel κ π hπ hπ_pos) j (cylZero n u c)).toReal
      rw [preimage_revTrajectory_cylZero]
      have hraw := statePathMeasure_cylRaw_toReal κ n (fun s ↦ u s.rev) (fun r ↦ c r.rev)
      rw [Fin.rev_zero, hulast] at hraw
      have hzero := statePathMeasure_cylZero_toReal (revKernel κ π hπ hπ_pos) n u c
      rw [hu0] at hzero; rw [hraw, hzero]
      have hprod_rev : (∏ r : Fin n, claimMat κ (c r.rev) (u r.castSucc.rev) (u r.succ.rev)) =
          ∏ k : Fin n, claimMat κ (c k) (u k.succ) (u k.castSucc) := by
        rw [← Equiv.prod_comp Fin.revPerm
          (fun k : Fin n ↦ claimMat κ (c k) (u k.succ) (u k.castSucc))]
        exact Finset.prod_congr rfl fun r _ ↦ by
          simp only [Fin.revPerm_apply, Fin.rev_castSucc, Fin.rev_succ]
      rw [hprod_rev]; simp_rw [claimMat_revKernel_apply]; rw [← hu0, ← hulast]
      exact (telescope_pmfVec_prod π hπ_pos n u
        (fun k ↦ claimMat κ (c k) (u k.succ) (u k.castSucc))).symm
    have hfinL := ENNReal.mul_ne_top (π.apply_ne_top i)
      (measure_ne_top (statePathMeasure κ i) (revTrajectory n ⁻¹' C p))
    have hfinR := ENNReal.mul_ne_top (π.apply_ne_top j)
      (measure_ne_top (statePathMeasure (revKernel κ π hπ hπ_pos) j) (C p))
    rw [← ENNReal.ofReal_toReal hfinL, ← ENNReal.ofReal_toReal hfinR, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ← pmfVec_apply, ← pmfVec_apply, hreal]
  have henn : π i * statePathMeasure κ i {ω | envState ω n = j ∧ revTrajectory n ω ∈ A} =
      π j * statePathMeasure (revKernel κ π hπ hπ_pos) j A := by
    rw [hpre_union, measure_iUnion hpre_disj fun p ↦ (measurable_revTrajectory n) (hC_meas p),
      hrhs_ae, measure_iUnion hC_disj hC_meas, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    exact tsum_congr hterm_enn
  simpa only [ENNReal.toReal_mul, pmfVec_apply] using congrArg ENNReal.toReal henn

/-- **Finite-horizon reversed path-law equivalence**: under a strictly positive stationary
distribution `π`, for every horizon `n : ℕ` and every event `A` depending only on `(ω 0, …, ω n)`,
`ℙ_π(revTrajectory n ω ∈ A) = ℙ̃_π(A)`. -/
theorem pathMeasure_revTrajectory_prefix_eq {E : Type*} [Fintype E] [MeasurableSpace E]
    [DiscreteMeasurableSpace E] (κ : E → PMF (ℕ × E)) (π : PMF E) (hπ : IsStationary κ π)
    (hπ_pos : ∀ k : E, 0 < pmfVec π k) (n : ℕ) {A : Set (ℕ → ℕ × E)}
    (hA : ∀ ω₁ ω₂ : ℕ → ℕ × E, (∀ k ≤ n, ω₁ k = ω₂ k) → (ω₁ ∈ A ↔ ω₂ ∈ A)) :
    (pathMeasure κ π (revTrajectory n ⁻¹' A)).toReal =
      (pathMeasure (revKernel κ π hπ hπ_pos) π A).toReal := by
  classical
  let A_end : E → Set (ℕ → ℕ × E) := fun i ↦ A ∩ {ω | envState ω n = i}
  have hA_end : ∀ i : E, ∀ ω₁ ω₂ : ℕ → ℕ × E, (∀ k ≤ n, ω₁ k = ω₂ k) →
      (ω₁ ∈ A_end i ↔ ω₂ ∈ A_end i) := fun i ω₁ ω₂ h ↦ by
    simp only [A_end, Set.mem_inter_iff, Set.mem_ofPred_eq, envState_apply, h n le_rfl]
    exact and_congr_left' (hA ω₁ ω₂ h)
  have hlhs_i : ∀ i : E, (statePathMeasure κ i (revTrajectory n ⁻¹' A)).toReal =
      ∑ j : E, (statePathMeasure κ i
        {ω | envState ω n = j ∧ revTrajectory n ω ∈ A_end i}).toReal := fun i ↦ by
    have hdiff : (revTrajectory n ⁻¹' A) \ (revTrajectory n ⁻¹' A_end i) ⊆
        {ω | ω 0 ≠ (0, i)} := fun ω ⟨hωA, hnot⟩ h0 ↦ hnot <| by
      refine ⟨hωA, ?_⟩
      simp only [Set.mem_ofPred_eq, envState_revTrajectory ω le_rfl, revEnvState_self]
      exact congrArg Prod.snd h0
    have hae := (measure_eq_of_subset_of_diff_null _ (Set.preimage_mono Set.inter_subset_left)
      (measure_mono_null hdiff (statePathMeasure_ae_zero_ne κ i))).symm
    have hunion : revTrajectory n ⁻¹' A_end i = ⋃ j ∈ (Finset.univ : Finset E),
        {ω | envState ω n = j ∧ revTrajectory n ω ∈ A_end i} := by ext ω; simp [Set.mem_preimage]
    have hdisj : ((Finset.univ : Finset E) : Set E).PairwiseDisjoint
        (fun j ↦ {ω | envState ω n = j ∧ revTrajectory n ω ∈ A_end i}) :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
    have hmeas : ∀ j ∈ (Finset.univ : Finset E),
        MeasurableSet {ω | envState ω n = j ∧ revTrajectory n ω ∈ A_end i} := fun j _ ↦
      (measurable_envState n (measurableSet_singleton j)).inter
        ((measurable_revTrajectory n) (measurableSet_of_depends_on_prefix (hA_end i)))
    rw [hae, hunion, measure_biUnion_finset hdisj hmeas,
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
  have hrhs_j : ∀ j : E, (statePathMeasure (revKernel κ π hπ hπ_pos) j A).toReal =
      ∑ i : E, (statePathMeasure (revKernel κ π hπ hπ_pos) j (A_end i)).toReal := fun j ↦ by
    have hunion : A = ⋃ i ∈ (Finset.univ : Finset E), A_end i := by ext ω; simp [A_end]
    have hdisj : ((Finset.univ : Finset E) : Set E).PairwiseDisjoint A_end :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.2.symm.trans h2.2)
    have hmeas : ∀ i ∈ (Finset.univ : Finset E), MeasurableSet (A_end i) := fun i _ ↦
      measurableSet_of_depends_on_prefix (hA_end i)
    rw [hunion, measure_biUnion_finset hdisj hmeas, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
  rw [pathMeasure_eq_sum_statePathMeasure, pathMeasure_eq_sum_statePathMeasure]
  simp_rw [hlhs_i, hrhs_j, Finset.mul_sum]
  exact (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    statePathMeasure_revTrajectory_toReal κ π hπ hπ_pos n i j (hA_end i)
      (fun _ h ↦ h.2)).trans Finset.sum_comm

end ReversedTrajectory

/-! ### 3. Left Lundberg matrix `R_v`, left fundamental equation, and scalar coincidence -/

section LeftLundberg

/-- **Scalar (`[Unique E]`) time-reversal invariance**: on a one-element modulating state space,
the time-reversed kernel `revKernel` coincides with the forward kernel `κ`. -/
theorem revKernel_eq_self_of_unique {E : Type*} [Fintype E] [Unique E] (κ : E → PMF (ℕ × E))
    (π : PMF E) (hπ : IsStationary κ π) (hπ_pos : ∀ i : E, 0 < pmfVec π i) :
    revKernel κ π hπ hπ_pos = κ := by
  ext i ⟨m, j⟩
  have hij : j = i := Subsingleton.elim j i
  subst hij; rw [revKernel_apply]; dsimp only
  rw [div_eq_mul_inv, mul_comm (π j), mul_assoc,
    ENNReal.mul_inv_cancel (pi_ne_zero_of_pos hπ_pos j) (π.apply_ne_top j), mul_one]

variable {E : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace E] [DiscreteMeasurableSpace E]

/-- Fundamental left Lundberg matrix `R_v := Δ_π⁻¹ G̃_vᵀ Δ_π` constructed by stationary diagonal
conjugation of the transposed right Lundberg matrix of `revKernel`. -/
noncomputable def lundbergR (κ : E → PMF (ℕ × E)) (π : PMF E) (hπ : IsStationary κ π)
    (hπ_pos : ∀ i : E, 0 < pmfVec π i) (v : ℝ) : Matrix E E ℝ :=
  (diagStat π)⁻¹ * (lundbergG (revKernel κ π hπ hπ_pos) v)ᵀ * diagStat π

/-- Unfolding identity for `lundbergR`. -/
theorem lundbergR_def (κ : E → PMF (ℕ × E)) (π : PMF E) (hπ : IsStationary κ π)
    (hπ_pos : ∀ i : E, 0 < pmfVec π i) (v : ℝ) :
    lundbergR κ π hπ hπ_pos v =
      (diagStat π)⁻¹ * (lundbergG (revKernel κ π hπ hπ_pos) v)ᵀ * diagStat π := rfl

/-- Entrywise evaluation `R_v(i, j) = (π_j / π_i) * G̃_v(j, i)`. -/
theorem lundbergR_apply (κ : E → PMF (ℕ × E)) (π : PMF E) (hπ : IsStationary κ π)
    (hπ_pos : ∀ k : E, 0 < pmfVec π k) (v : ℝ) (i j : E) :
    lundbergR κ π hπ hπ_pos v i j =
      (pmfVec π j / pmfVec π i) * lundbergG (revKernel κ π hπ hπ_pos) v j i := by
  rw [lundbergR_def, diagStat_inv_mul_mul_diagStat_apply hπ_pos, Matrix.transpose_apply]

/-- At `v = 0`, `R_0 = 0`. -/
@[simp]
theorem lundbergR_zero (κ : E → PMF (ℕ × E)) (π : PMF E) (hπ : IsStationary κ π)
    (hπ_pos : ∀ i : E, 0 < pmfVec π i) :
    lundbergR κ π hπ hπ_pos 0 = 0 := by simp [lundbergR_def]

/-- Power identity `R_v^a = Δ_π⁻¹ (G̃_v(a))ᵀ Δ_π` connecting powers of `lundbergR` to the
time-reversed upper hitting transform for `v ∈ [0, 1]`. -/
theorem lundbergR_pow (κ : E → PMF (ℕ × E)) (π : PMF E) (hπ : IsStationary κ π)
    (hπ_pos : ∀ i : E, 0 < pmfVec π i) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) (a : ℕ) :
    lundbergR κ π hπ hπ_pos v ^ a =
      (diagStat π)⁻¹ * (upperHitTransform (revKernel κ π hπ hπ_pos) v a)ᵀ * diagStat π := by
  rw [lundbergR_def, diagStat_inv_eq_invDiagStat hπ_pos, invDiagStat_conj_pow hπ_pos,
    ← Matrix.transpose_pow, ← upperHitTransform_eq_lundbergG_pow _ hv]

/-- Entrywise power formula `(R_v^a)_{i, j} = (π_j / π_i) * G̃_v(a)_{j, i}` for `v ∈ [0, 1]`. -/
theorem lundbergR_pow_apply (κ : E → PMF (ℕ × E)) (π : PMF E) (hπ : IsStationary κ π)
    (hπ_pos : ∀ k : E, 0 < pmfVec π k) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) (a : ℕ) (i j : E) :
    (lundbergR κ π hπ hπ_pos v ^ a) i j =
      (pmfVec π j / pmfVec π i) * upperHitTransform (revKernel κ π hπ hπ_pos) v a j i := by
  rw [lundbergR_pow κ π hπ hπ_pos hv a, diagStat_inv_mul_mul_diagStat_apply hπ_pos,
    Matrix.transpose_apply]

/-- Every entry of `lundbergR κ π hπ hπ_pos v` is nonnegative for `v ∈ [0, 1]`. -/
theorem lundbergR_nonneg (κ : E → PMF (ℕ × E)) (π : PMF E) (hπ : IsStationary κ π)
    (hπ_pos : ∀ k : E, 0 < pmfVec π k) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) (i j : E) :
    0 ≤ lundbergR κ π hπ hπ_pos v i j := by
  rw [lundbergR_apply]
  exact mul_nonneg (div_nonneg (pmfVec_nonneg π j) (hπ_pos i).le)
    (upperHitTransform_nonneg _ hv 1 j i)

/-- Column-weighted sub-invariance `(π R_v)_j ≤ π_j` for `v ∈ [0, 1]`. -/
theorem vecMul_lundbergR_le (κ : E → PMF (ℕ × E)) (π : PMF E) (hπ : IsStationary κ π)
    (hπ_pos : ∀ k : E, 0 < pmfVec π k) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) (j : E) :
    (pmfVec π ᵥ* lundbergR κ π hπ hπ_pos v) j ≤ pmfVec π j := by
  simp only [Matrix.vecMul, dotProduct, lundbergR_apply]
  have hterm : ∀ i : E,
      pmfVec π i * (pmfVec π j / pmfVec π i * lundbergG (revKernel κ π hπ hπ_pos) v j i) =
        pmfVec π j * lundbergG (revKernel κ π hπ hπ_pos) v j i := fun i ↦ by
    have hne : pmfVec π i ≠ 0 := (hπ_pos i).ne'; field_simp [hne]
  simp_rw [hterm]; rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (pmfVec_nonneg π j)
    (sum_upperHitTransform_le_one (revKernel κ π hπ hπ_pos) hv 1 j)

/-- Uniform entrywise bound on all powers `lundbergR κ π hπ hπ_pos v ^ m` for `v ∈ [0, 1]`. -/
theorem exists_pow_bound_lundbergR (κ : E → PMF (ℕ × E)) (π : PMF E) (hπ : IsStationary κ π)
    (hπ_pos : ∀ k : E, 0 < pmfVec π k) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    ∃ C : ℝ, ∀ (m : ℕ) (i j : E), |(lundbergR κ π hπ hπ_pos v ^ m) i j| ≤ C := by
  refine ⟨∑ p : E × E, pmfVec π p.2 / pmfVec π p.1, fun m i j ↦ ?_⟩
  have hsub := isRowSubstochastic_upperHitTransform (revKernel κ π hπ hπ_pos) hv m
  have hnn : 0 ≤ (lundbergR κ π hπ hπ_pos v ^ m) i j := by
    rw [lundbergR_pow_apply κ π hπ hπ_pos hv m i j]
    exact mul_nonneg (div_nonneg (pmfVec_nonneg π j) (hπ_pos i).le) (hsub.nonneg j i)
  rw [abs_of_nonneg hnn, lundbergR_pow_apply κ π hπ hπ_pos hv m i j]
  exact (mul_le_of_le_one_right (div_nonneg (pmfVec_nonneg π j) (hπ_pos i).le)
    (hsub.le_one j i)).trans
    (Finset.single_le_sum (f := fun p : E × E ↦ pmfVec π p.2 / pmfVec π p.1)
      (fun p _ ↦ div_nonneg (pmfVec_nonneg π p.2) (hπ_pos p.1).le) (Finset.mem_univ (i, j)))

/-- Entrywise summability of `leftGenMat κ (lundbergR κ π hπ hπ_pos v)` for `v ∈ [0, 1]`. -/
theorem summable_leftGenMat_lundbergR (κ : E → PMF (ℕ × E)) (π : PMF E) (hπ : IsStationary κ π)
    (hπ_pos : ∀ k : E, 0 < pmfVec π k) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) (i j : E) :
    Summable fun m : ℕ ↦ (lundbergR κ π hπ hπ_pos v ^ m * claimMat κ m) i j :=
  summable_leftGenMat_of_pow_bounded κ (exists_pow_bound_lundbergR κ π hπ hπ_pos hv) i j

/-- **Lundberg's left fundamental equation (`R_v = v • Λ̂^→(R_v)`)**: for all `v ∈ [0, 1]`, the
left Lundberg matrix `lundbergR κ π hπ hπ_pos v` satisfies the left matrix power-series
fixed-point equation. -/
theorem lundbergR_eq_smul_leftGenMat (κ : E → PMF (ℕ × E)) (π : PMF E) (hπ : IsStationary κ π)
    (hπ_pos : ∀ k : E, 0 < pmfVec π k) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    lundbergR κ π hπ hπ_pos v = v • leftGenMat κ (lundbergR κ π hπ hπ_pos v) := by
  ext i j
  have hG := congrFun₂ (lundbergG_eq_smul_rightGenMat (revKernel κ π hπ hπ_pos) hv) j i
  simp only [Matrix.smul_apply, smul_eq_mul, rightGenMat_apply] at hG
  have hterm : ∀ m : ℕ,
      (pmfVec π j / pmfVec π i) *
          (claimMat (revKernel κ π hπ hπ_pos) m * lundbergG (revKernel κ π hπ hπ_pos) v ^ m) j i =
        (lundbergR κ π hπ hπ_pos v ^ m * claimMat κ m) i j := fun m ↦ by
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [claimMat_revKernel_apply, ← upperHitTransform_eq_lundbergG_pow _ hv m,
      lundbergR_pow_apply κ π hπ hπ_pos hv m i l]
    have hnej : pmfVec π j ≠ 0 := (hπ_pos j).ne'
    have hnei : pmfVec π i ≠ 0 := (hπ_pos i).ne'
    field_simp [hnej, hnei]
  rw [lundbergR_apply, hG, ← mul_assoc, mul_comm (pmfVec π j / pmfVec π i) v, mul_assoc,
    ← tsum_mul_left]
  simp_rw [hterm]
  rw [Matrix.smul_apply, smul_eq_mul, leftGenMat_apply]

/-- Entrywise `HasSum` expansion `∑_{m=0}^∞ v (R_v^m Λ(m))_{i, j} = (R_v)_{i, j}` for
`v ∈ [0, 1]`. -/
theorem hasSum_lundbergR_apply (κ : E → PMF (ℕ × E)) (π : PMF E) (hπ : IsStationary κ π)
    (hπ_pos : ∀ k : E, 0 < pmfVec π k) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) (i j : E) :
    HasSum (fun m : ℕ ↦ v * (lundbergR κ π hπ hπ_pos v ^ m * claimMat κ m) i j)
      (lundbergR κ π hπ hπ_pos v i j) := by
  have hs := ((summable_leftGenMat_lundbergR κ π hπ hπ_pos hv i j).hasSum).mul_left v
  rw [← leftGenMat_apply] at hs
  have heq : v * leftGenMat κ (lundbergR κ π hπ hπ_pos v) i j = lundbergR κ π hπ hπ_pos v i j := by
    simpa [Matrix.smul_apply, smul_eq_mul] using
      (congrFun₂ (lundbergR_eq_smul_leftGenMat κ π hπ hπ_pos hv) i j).symm
  rwa [heq] at hs

/-- Matrix-level `HasSum` expansion `∑_{m=0}^∞ v • (R_v^m Λ(m)) = R_v` for `v ∈ [0, 1]`. -/
theorem hasSum_lundbergR (κ : E → PMF (ℕ × E)) (π : PMF E) (hπ : IsStationary κ π)
    (hπ_pos : ∀ k : E, 0 < pmfVec π k) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun m : ℕ ↦ v • (lundbergR κ π hπ hπ_pos v ^ m * claimMat κ m))
      (lundbergR κ π hπ hπ_pos v) :=
  Pi.hasSum.mpr fun i ↦ Pi.hasSum.mpr fun j ↦ by
    simpa only [Matrix.smul_apply, smul_eq_mul] using
      hasSum_lundbergR_apply κ π hπ hπ_pos hv i j

/-- **Scalar (`[Unique E]`) Lundberg coincidence**: on a one-element modulating state space, the
left and right Lundberg matrices coincide (`lundbergR = lundbergG`). -/
theorem lundbergR_eq_lundbergG_of_unique [Unique E] (κ : E → PMF (ℕ × E)) (π : PMF E)
    (hπ : IsStationary κ π) (hπ_pos : ∀ i : E, 0 < pmfVec π i) (v : ℝ) :
    lundbergR κ π hπ hπ_pos v = lundbergG κ v := by
  ext i j
  have hij : j = i := Subsingleton.elim j i
  subst hij
  rw [lundbergR_apply, revKernel_eq_self_of_unique, div_self (hπ_pos j).ne', one_mul]

end LeftLundberg

/-! ### 4. Forward-survival to reversed-hitting trajectory dualities -/

section TrajectoryDualities

/-- Upward skip-free terminal hitting equivalence: from zero initial surplus at level `m ≥ 0`,
`(n : ℕ∞) ≤ upperHitTime 0 m ω ∧ surplus 0 ω n = m` holds if and only if
`upperHitTime 0 m ω = (n : ℕ∞)`. -/
theorem le_upperHitTime_and_surplus_eq_iff_upperHitTime_eq {E : Type*} {m : ℤ} (hm : 0 ≤ m)
    (n : ℕ) (ω : ℕ → ℕ × E) :
    ((n : ℕ∞) ≤ upperHitTime 0 m ω ∧ surplus 0 ω n = m) ↔
      upperHitTime 0 m ω = (n : ℕ∞) := by
  rw [le_upperHitTime_iff, upperHitTime_eq_coe_iff]
  exact ⟨fun ⟨hlt, heq⟩ ↦ ⟨heq.ge, hlt⟩,
    fun h ↦ ⟨h.2, surplus_eq_of_upperHitTime_eq_coe hm (upperHitTime_eq_coe_iff.mpr h)⟩⟩

/-- **Pathwise forward-survival to reversed-hitting duality**: for any `x n m : ℕ` with `1 ≤ m`
and any trajectory `ω`, strict positivity of the forward surplus on `(0, n)` with terminal value
`X_n = m` is equivalent to `n ≤ τ̃^+_m` and `X̃_n = m - x` along `revTrajectory n ω`. -/
theorem surplus_pos_and_eq_iff_revTrajectory_upperHitTime {E : Type*} (x n : ℕ) {m : ℕ}
    (hm : 1 ≤ m) (ω : ℕ → ℕ × E) :
    ((∀ k, 0 < k → k < n → 0 < surplus (x : ℤ) ω k) ∧ surplus (x : ℤ) ω n = (m : ℤ)) ↔
      ((n : ℕ∞) ≤ upperHitTime 0 (m : ℤ) (revTrajectory n ω) ∧
        surplus 0 (revTrajectory n ω) n = (m : ℤ) - (x : ℤ)) := by
  rw [le_upperHitTime_iff, surplus_revTrajectory (x : ℤ) ω le_rfl, revSurplus_self]
  constructor
  · rintro ⟨hpos, hxn⟩
    refine ⟨fun r hr ↦ ?_, by omega⟩
    rw [surplus_revTrajectory (x : ℤ) ω hr.le, revSurplus_def, hxn]
    by_cases hr0 : r = 0
    · subst hr0; rw [Nat.sub_zero, hxn]; omega
    · have := hpos (n - r) (by omega) (by omega); omega
  · rintro ⟨hlt, hxn_sub⟩
    have hxn : surplus (x : ℤ) ω n = (m : ℤ) := by omega
    refine ⟨fun k hk0 hkn ↦ ?_, hxn⟩
    have hr := hlt (n - k) (by omega)
    rw [surplus_revTrajectory (x : ℤ) ω (by omega), revSurplus_def,
      show n - (n - k) = k by omega, hxn] at hr
    omega

/-- **Stationary survival-to-reversed-hitting probability duality**: under a strictly positive
stationary distribution `π`, for all `x n m : ℕ` with `1 ≤ m`,
`ℙ_π(∀ 0 < k < n, X^x_k > 0, X^x_n = m) = ℙ̃_π(τ^+_m ≥ n, X^0_n = m - x)`. -/
theorem pathMeasure_survival_surplus_eq_revKernel_upperHitTime {E : Type*} [Fintype E]
    [MeasurableSpace E] [DiscreteMeasurableSpace E] (κ : E → PMF (ℕ × E)) (π : PMF E)
    (hπ : IsStationary κ π) (hπ_pos : ∀ k : E, 0 < pmfVec π k) (x n : ℕ) {m : ℕ}
    (hm : 1 ≤ m) :
    (pathMeasure κ π
        {ω | (∀ k, 0 < k → k < n → 0 < surplus (x : ℤ) ω k) ∧
          surplus (x : ℤ) ω n = (m : ℤ)}).toReal =
      (pathMeasure (revKernel κ π hπ hπ_pos) π
        {ω | (n : ℕ∞) ≤ upperHitTime 0 (m : ℤ) ω ∧
          surplus 0 ω n = (m : ℤ) - (x : ℤ)}).toReal := by
  let A : Set (ℕ → ℕ × E) :=
    {ω | (n : ℕ∞) ≤ upperHitTime 0 (m : ℤ) ω ∧ surplus 0 ω n = (m : ℤ) - (x : ℤ)}
  have hpre : {ω | (∀ k, 0 < k → k < n → 0 < surplus (x : ℤ) ω k) ∧
      surplus (x : ℤ) ω n = (m : ℤ)} = revTrajectory n ⁻¹' A :=
    Set.ext fun ω ↦ surplus_pos_and_eq_iff_revTrajectory_upperHitTime x n hm ω
  have hdep : ∀ ω₁ ω₂ : ℕ → ℕ × E, (∀ k ≤ n, ω₁ k = ω₂ k) → (ω₁ ∈ A ↔ ω₂ ∈ A) :=
    fun ω₁ ω₂ h ↦ by
      simp only [A, Set.mem_ofPred_eq, le_upperHitTime_iff,
        surplus_eq_of_eq_on_prefix 0 h le_rfl]
      exact and_congr_left fun _ ↦ forall₂_congr fun r hr ↦ by
        rw [surplus_eq_of_eq_on_prefix 0 h hr.le]
  rw [hpre]
  exact pathMeasure_revTrajectory_prefix_eq κ π hπ hπ_pos n hdep

/-- **Fixed-state zero-surplus survival-to-reversed-hitting matrix duality**: for all `k x : ℕ`
with `1 ≤ x` and all states `i j : E`,
`ℙ_i(τ^-_0 ≥ k + 1, X^0_k = x, J_k = j) = (Δ_π⁻¹ P̃(τ^+_x = k, J_k)ᵀ Δ_π)_{i, j}`. -/
theorem statePathMeasure_ruinTime_surplus_eq_conj_upperHitProb {E : Type*} [Fintype E]
    [DecidableEq E] [MeasurableSpace E] [DiscreteMeasurableSpace E] (κ : E → PMF (ℕ × E))
    (π : PMF E) (hπ : IsStationary κ π) (hπ_pos : ∀ l : E, 0 < pmfVec π l) (k : ℕ) {x : ℕ}
    (hx : 1 ≤ x) (i j : E) :
    (statePathMeasure κ i
        {ω | ((k + 1 : ℕ) : ℕ∞) ≤ ruinTime 0 ω ∧ surplus 0 ω k = (x : ℤ) ∧
          envState ω k = j}).toReal =
      ((diagStat π)⁻¹ * (upperHitProb (revKernel κ π hπ hπ_pos) k x)ᵀ * diagStat π) i j := by
  let S : Set (ℕ → ℕ × E) :=
    {ω | ((k + 1 : ℕ) : ℕ∞) ≤ ruinTime 0 ω ∧ surplus 0 ω k = (x : ℤ) ∧ envState ω k = j}
  let A : Set (ℕ → ℕ × E) :=
    {ω | upperHitTime 0 (x : ℤ) ω = (k : ℕ∞) ∧ envState ω k = i}
  let S₀ : Set (ℕ → ℕ × E) := {ω | envState ω k = j ∧ revTrajectory k ω ∈ A}
  have hpath : ∀ ω : ℕ → ℕ × E,
      (((k + 1 : ℕ) : ℕ∞) ≤ ruinTime 0 ω ∧ surplus 0 ω k = (x : ℤ)) ↔
        upperHitTime 0 (x : ℤ) (revTrajectory k ω) = (k : ℕ∞) := fun ω ↦ by
    rw [ruinTime_ge_succ_iff, ← le_upperHitTime_and_surplus_eq_iff_upperHitTime_eq
      (Nat.cast_nonneg x) k (revTrajectory k ω)]
    have hiff := surplus_pos_and_eq_iff_revTrajectory_upperHitTime 0 k hx ω
    simp only [Nat.cast_zero, sub_zero] at hiff
    refine Iff.trans ⟨fun ⟨hge, hxk⟩ ↦ ⟨fun r hr0 hrk ↦ hge r hr0 hrk.le, hxk⟩,
      fun ⟨hpos, hxk⟩ ↦ ⟨fun r hr0 hrle ↦ ?_, hxk⟩⟩ hiff
    rcases hrle.eq_or_lt with rfl | hrlt <;> [omega; exact hpos r hr0 hrlt]
  have hS_eq : S ∩ {ω | envState ω 0 = i} = S₀ := by
    ext ω; simp only [S, S₀, A, Set.mem_inter_iff, Set.mem_ofPred_eq, ← and_assoc, hpath ω,
      envState_revTrajectory ω le_rfl, revEnvState_self]; tauto
  have hae : statePathMeasure κ i S = statePathMeasure κ i S₀ := by
    rw [← hS_eq]
    have hdiff : S \ (S ∩ {ω | envState ω 0 = i}) ⊆ {ω | ω 0 ≠ (0, i)} :=
      fun ω ⟨hS, hnot⟩ h0 ↦ hnot ⟨hS, congrArg Prod.snd h0⟩
    exact (measure_eq_of_subset_of_diff_null _ Set.inter_subset_left
      (measure_mono_null hdiff (statePathMeasure_ae_zero_ne κ i))).symm
  have hdep : ∀ ω₁ ω₂ : ℕ → ℕ × E, (∀ r ≤ k, ω₁ r = ω₂ r) → (ω₁ ∈ A ↔ ω₂ ∈ A) := fun ω₁ ω₂ h ↦ by
    simp only [A, Set.mem_ofPred_eq, upperHitTime_eq_coe_iff, envState_apply, h k le_rfl,
      surplus_eq_of_eq_on_prefix 0 h le_rfl]
    exact and_congr_left fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun r hr ↦ by
      rw [surplus_eq_of_eq_on_prefix 0 h hr.le]
  have hrev := statePathMeasure_revTrajectory_toReal κ π hπ hπ_pos k i j hdep (fun _ h ↦ h.2)
  have hnei : pmfVec π i ≠ 0 := (hπ_pos i).ne'
  change (statePathMeasure κ i S).toReal = _
  rw [hae, diagStat_inv_mul_mul_diagStat_apply hπ_pos, Matrix.transpose_apply, upperHitProb_apply]
  exact mul_left_cancel₀ hnei (by rw [hrev]; dsimp only [A]; field_simp [hnei])

/-- Joint non-vacuity witness on `Fin 2`: `twoStateClaimLaw` admits a strictly positive stationary
distribution instantiating `revKernel`, `lundbergR`, and the survival-hitting dualities. -/
theorem twoStateClaimLaw_timeReversal_witness :
    ∃ (π : PMF (Fin 2)) (hπ : IsStationary twoStateClaimLaw π)
      (hπ_pos : ∀ i : Fin 2, 0 < pmfVec π i),
      IsStationary (revKernel twoStateClaimLaw π hπ hπ_pos) π ∧
        ∀ v ∈ Set.Icc (0 : ℝ) 1,
          lundbergR twoStateClaimLaw π hπ hπ_pos v =
            v • leftGenMat twoStateClaimLaw (lundbergR twoStateClaimLaw π hπ hπ_pos v) := by
  have hpos := twoStateClaimLaw_properties.1
  refine ⟨stationaryPMF twoStateClaimLaw hpos, isStationary_stationaryPMF twoStateClaimLaw hpos,
    pmfVec_pos_of_isStationary hpos (isStationary_stationaryPMF twoStateClaimLaw hpos),
    isStationary_revKernel _ _ _ _, fun _ hv ↦ lundbergR_eq_smul_leftGenMat _ _ _ _ hv⟩

end TrajectoryDualities

end Papers.arxiv_2507_16448
