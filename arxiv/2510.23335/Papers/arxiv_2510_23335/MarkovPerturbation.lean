module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhairya Kantawala, "Epsilon-Optimal
   Policies for Average-Cost Separable MDPs with Perturbations", arXiv:2510.23335 (v1),
   https://arxiv.org/abs/2510.23335v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GroupInverse
public import PaperLib.LinearAlgebra.Matrix.PerronSensitivity
public import PaperLib.Probability.MarkovChain.FundamentalMatrix

/-!
# Group-Inverse Stationary Perturbation Theory for Finite Unichain Markov Chains

This module formalizes the group-inverse stationary distribution perturbation theory (Meyer 1980;
Seneta 1981) and single-chain perturbed average-reward bounds underlying Section 4 of
Dhairya Kantawala, *"Epsilon-Optimal Policies for Average-Cost Separable MDPs with Perturbations"*,
`arXiv:2510.23335v1`, under standard Lean axioms:

1. **Group inverse `(1 - P)^# = drazinInverse (1 - P)` for finite unichains**:
   for any finite unichain `P : Matrix S S ℝ` (`hP : P.IsUnichain`), the deviation matrix
   `hP.deviationMatrix` satisfies Ben-Israel and Greville's index-`1` Drazin / group inverse
   equations for `1 - P`, identifying `drazinInverse (1 - P) = hP.deviationMatrix`. We establish
   `drazinInverse (1 - P) *ᵥ 1 = 0`, `hP.stationary ᵥ* drazinInverse (1 - P) = 0`, and for any
   zero-row-sum perturbation `Q`, `Q * hP.stationaryMatrix = 0` and
   `Q * hP.fundamentalMatrix = Q * drazinInverse (1 - P)`.
2. **Exact Meyer resolvent identity, second-order expansion, and norm bounds**:
   we define the first-order stationary correction
   `stationaryFirstOrderCorrection hP₀ Q := (hP₀.stationary ᵥ* Q) ᵥ* drazinInverse (1 - P₀)`,
   prove its zero-sum normalization and unique Poisson-equation characterization, prove the exact
   first-order identity
   `hPε.stationary - hP₀.stationary = ε • ((hPε.stationary ᵥ* Q) ᵥ* drazinInverse (1 - P₀))`
   and exact second-order expansion `stationary_eq_add_firstOrder_add_sq_rem`, and derive
   non-asymptotic `ℓ¹` / `ℓ_∞` bounds (`l1VecNorm_stationary_sub_le`,
   `l1VecNorm_stationary_secondOrder_rem_le`) together with the exact expansion and Lipschitz bound
   for the perturbed steady-state reward (`stationary_dotProduct_perturbed_eq`,
   `abs_stationary_dotProduct_perturbed_sub_le`).
3. **Positivity / irreducibility stability and differentiability at `ε = 0`**:
   for row-stochastic `P₀` with strictly positive entries and zero-row-sum `Q`, we show that
   `P₀ + ε • Q` remains entrywise strictly positive, row-stochastic, primitive, irreducible, and
   unichain whenever `∀ i j, |ε| * Matrix.linftyOpNorm Q < P₀ i j` (and on a uniform open interval
   `(-δ, δ)`), and we also establish right-sided irreducibility stability for general irreducible
   `P₀` when `P₀ i j = 0 → 0 ≤ Q i j`. From the quadratic remainder bound we deduce exact
   differentiability
   `HasDerivAt (perturbedStationary P₀ Q) (stationaryFirstOrderCorrection hP₀ Q) 0`.
4. **Two-state witness for the display (258) sign discrepancy**:
   concrete `Fin 2` matrices `errataBaseMatrix` and `errataPerturbMatrix` satisfying all standing
   positivity, stochasticity, irreducibility, unichain, and zero-row-sum assumptions, verifying
   that the negated first-order term cannot satisfy a quadratic `O(ε ^ 2)` remainder bound.

## Main declarations

* `Papers.arxiv_2510_23335.isDrazinInverseOf_one_sub_deviationMatrix`,
  `Papers.arxiv_2510_23335.isGroupInvertible_one_sub_of_isUnichain`,
  `Papers.arxiv_2510_23335.drazinInverse_one_sub_eq_deviationMatrix`,
  `Papers.arxiv_2510_23335.drazinInverse_one_sub_mulVec_one`,
  `Papers.arxiv_2510_23335.stationary_vecMul_drazinInverse_one_sub`,
  `Papers.arxiv_2510_23335.mul_stationaryMatrix_eq_zero_of_rowSum_zero`,
  `Papers.arxiv_2510_23335.mul_fundamentalMatrix_eq_mul_drazinInverse_of_rowSum_zero`.
* `Papers.arxiv_2510_23335.stationaryFirstOrderCorrection`,
  `Papers.arxiv_2510_23335.sum_stationaryFirstOrderCorrection_eq_zero`,
  `Papers.arxiv_2510_23335.existsUnique_stationaryFirstOrderCorrection`,
  `Papers.arxiv_2510_23335.stationary_sub_eq_smul_vecMul_drazinInverse`,
  `Papers.arxiv_2510_23335.stationary_eq_add_firstOrder_add_sq_rem`.
* `Papers.arxiv_2510_23335.l1VecNorm_vecMul_le_mul_linftyOpNorm`,
  `Papers.arxiv_2510_23335.abs_dotProduct_le_l1VecNorm_mul_linftyVecNorm`,
  `Papers.arxiv_2510_23335.l1VecNorm_stationary_sub_le`,
  `Papers.arxiv_2510_23335.l1VecNorm_stationary_secondOrder_rem_le`,
  `Papers.arxiv_2510_23335.stationary_dotProduct_perturbed_eq`,
  `Papers.arxiv_2510_23335.abs_stationary_dotProduct_perturbed_sub_le`.
* `Papers.arxiv_2510_23335.perturbedStationary`,
  `Papers.arxiv_2510_23335.exists_pos_radius_unichain_of_pos`,
  `Papers.arxiv_2510_23335.exists_pos_radius_unichain_of_isIrreducible`,
  `Papers.arxiv_2510_23335.hasDerivAt_perturbedStationary_of_pos`.
* `Papers.arxiv_2510_23335.errataBaseMatrix`,
  `Papers.arxiv_2510_23335.errataPerturbMatrix`,
  `Papers.arxiv_2510_23335.not_exists_sq_bound_neg_stationaryFirstOrderCorrection`.

## Source correspondence

* `template.tex` (`arXiv:2510.23335v1`):
  - Section 2.1, zero-row-sum transition perturbations:
    `mul_stationaryMatrix_eq_zero_of_rowSum_zero`,
    `mul_fundamentalMatrix_eq_mul_drazinInverse_of_rowSum_zero`,
    `exists_pos_radius_unichain_of_pos`, `exists_pos_radius_unichain_of_isIrreducible`.
  - Section 4, Proof of Theorem 2, Step 1 (stationary distribution expansion via the group inverse
    `(I - P_π^0)^#`): `drazinInverse_one_sub_eq_deviationMatrix`, `stationaryFirstOrderCorrection`,
    `stationary_sub_eq_smul_vecMul_drazinInverse`, `stationary_eq_add_firstOrder_add_sq_rem`,
    `l1VecNorm_stationary_sub_le`, `l1VecNorm_stationary_secondOrder_rem_le`,
    `hasDerivAt_perturbedStationary_of_pos`.
  - Section 4, Proof of Theorem 2, Step 2 (expansion and linear bound for `g_π^ε - g_π^0`):
    `stationary_dotProduct_perturbed_eq`, `abs_stationary_dotProduct_perturbed_sub_le`.

## Formalization Notes

In `arXiv:2510.23335v1`, Section 4, Proof of Theorem 2, Step 1, display (258) writes the
first-order stationary perturbation coefficient of `P_π^ε = P_π^0 + ε Q_π` as
`π^1 = -π^0 Q_π (I - P_π^0)^#`. Since `π^ε (P_π^0 + ε Q_π) = π^ε` rearranges to
`π^ε (I - P_π^0) = ε π^ε Q_π`, multiplying on the right by `(I - P_π^0)^#` yields the plus sign
`π^1 = +π^0 Q_π (I - P_π^0)^#` (`stationaryFirstOrderCorrection`,
`stationary_eq_add_firstOrder_add_sq_rem`). Section 4 below (`errataBaseMatrix`,
`errataPerturbMatrix`, `not_exists_sq_bound_neg_stationaryFirstOrderCorrection`) verifies on a
strictly positive `Fin 2` chain that the negated coefficient does not give an `O(ε ^ 2)` remainder.
This sign affects only the intermediate formula (258); the Lipschitz bound `|g_π^ε - g_π^0| ≤ C_π ε`
(`abs_stationary_dotProduct_perturbed_sub_le`) and the main result of Section 4 hold unchanged.
-/

@[expose] public section

namespace Papers.arxiv_2510_23335

open Filter ProbabilityTheory
open scoped BigOperators Matrix Topology

/-! ### 1. Group Inverse `(1 - P)^# = drazinInverse (1 - P)` for Finite Unichains -/

section GroupInverseUnichain

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- For a finite unichain Markov matrix `P`, its deviation matrix `hP.deviationMatrix` is an
index-`1` Drazin (group) inverse of `1 - P`. -/
theorem isDrazinInverseOf_one_sub_deviationMatrix {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    IsDrazinInverseOf (1 - P) hP.deviationMatrix 1 := by
  rw [Matrix.isDrazinInverseOf_one_iff_mul_and_comm]
  refine ⟨hP.one_sub_mul_deviationMatrix_mul_one_sub,
    hP.deviationMatrix_mul_one_sub_mul_deviationMatrix, ?_⟩
  rw [hP.one_sub_mul_deviationMatrix, hP.deviationMatrix_mul_one_sub]

/-- For any finite unichain Markov matrix `P`, the Laplacian `1 - P` is group invertible. -/
theorem isGroupInvertible_one_sub_of_isUnichain {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    IsGroupInvertible (1 - P) :=
  ⟨hP.deviationMatrix, isDrazinInverseOf_one_sub_deviationMatrix hP⟩

/-- For any finite unichain Markov matrix `P`, the canonical Drazin / group inverse
`drazinInverse (1 - P)` coincides with the deviation matrix `hP.deviationMatrix`. -/
theorem drazinInverse_one_sub_eq_deviationMatrix {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    drazinInverse (1 - P) = hP.deviationMatrix :=
  (isDrazinInverseOf_one_sub_deviationMatrix hP).eq_drazinInverse.symm

/-- Right-projection identity `(1 - P) * drazinInverse (1 - P) = 1 - hP.stationaryMatrix` for a
finite unichain `P`. -/
theorem one_sub_mul_drazinInverse_one_sub {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    (1 - P) * drazinInverse (1 - P) = 1 - hP.stationaryMatrix := by
  rw [drazinInverse_one_sub_eq_deviationMatrix hP, hP.one_sub_mul_deviationMatrix]

/-- Left-projection identity `drazinInverse (1 - P) * (1 - P) = 1 - hP.stationaryMatrix` for a
finite unichain `P`. -/
theorem drazinInverse_one_sub_mul_one_sub {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    drazinInverse (1 - P) * (1 - P) = 1 - hP.stationaryMatrix := by
  rw [drazinInverse_one_sub_eq_deviationMatrix hP, hP.deviationMatrix_mul_one_sub]

/-- Every row of the group inverse `drazinInverse (1 - P)` of a finite unichain `P` annihilates the
all-ones vector: `drazinInverse (1 - P) *ᵥ 1 = 0`. -/
theorem drazinInverse_one_sub_mulVec_one {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    drazinInverse (1 - P) *ᵥ (1 : S → ℝ) = 0 := by
  rw [drazinInverse_one_sub_eq_deviationMatrix hP, hP.deviationMatrix_mulVec_one]

/-- Every row of `drazinInverse (1 - P)` has zero sum for a finite unichain `P`. -/
theorem sum_drazinInverse_one_sub_row {P : Matrix S S ℝ} (hP : P.IsUnichain) (i : S) :
    ∑ j : S, drazinInverse (1 - P) i j = 0 := by
  rw [drazinInverse_one_sub_eq_deviationMatrix hP]
  exact hP.sum_deviationMatrix_row i

/-- The stationary distribution of a finite unichain `P` lies in the left nullspace of the group
inverse `drazinInverse (1 - P)`: `hP.stationary ᵥ* drazinInverse (1 - P) = 0`. -/
theorem stationary_vecMul_drazinInverse_one_sub {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    hP.stationary ᵥ* drazinInverse (1 - P) = 0 := by
  rw [drazinInverse_one_sub_eq_deviationMatrix hP, hP.stationary_vecMul_deviationMatrix]

/-- Any matrix `Q` with zero row sums annihilates the rank-one stationary matrix
`hP.stationaryMatrix` on the right: `Q * hP.stationaryMatrix = 0`. -/
theorem mul_stationaryMatrix_eq_zero_of_rowSum_zero {P Q : Matrix S S ℝ} (hP : P.IsUnichain)
    (hQ : ∀ s : S, ∑ s' : S, Q s s' = 0) :
    Q * hP.stationaryMatrix = 0 := by
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [Matrix.IsUnichain.stationaryMatrix_apply, ← Finset.sum_mul, hQ i, zero_mul,
    Matrix.zero_apply]

/-- For any zero-row-sum perturbation `Q`, right-multiplying by the Kemeny–Snell fundamental matrix
`hP.fundamentalMatrix` agrees with right-multiplying by the group inverse
`drazinInverse (1 - P)`. -/
theorem mul_fundamentalMatrix_eq_mul_drazinInverse_of_rowSum_zero {P Q : Matrix S S ℝ}
    (hP : P.IsUnichain) (hQ : ∀ s : S, ∑ s' : S, Q s s' = 0) :
    Q * hP.fundamentalMatrix = Q * drazinInverse (1 - P) := by
  rw [drazinInverse_one_sub_eq_deviationMatrix hP, Matrix.IsUnichain.deviationMatrix_def,
    Matrix.mul_sub, mul_stationaryMatrix_eq_zero_of_rowSum_zero hP hQ, sub_zero]

end GroupInverseUnichain

/-! ### 2. Meyer Exact Stationary Perturbation, Second-Order Expansion, and Norm Bounds -/

section MeyerPerturbation

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The **Meyer first-order stationary perturbation vector**
`π₁ = (π₀ ᵥ* Q) ᵥ* drazinInverse (1 - P₀)` associated with a finite unichain `P₀` and perturbation
matrix `Q`. -/
noncomputable def stationaryFirstOrderCorrection {P₀ : Matrix S S ℝ} (hP₀ : P₀.IsUnichain)
    (Q : Matrix S S ℝ) : S → ℝ :=
  (hP₀.stationary ᵥ* Q) ᵥ* drazinInverse (1 - P₀)

/-- Definitional equality for `stationaryFirstOrderCorrection`. -/
theorem stationaryFirstOrderCorrection_def {P₀ : Matrix S S ℝ} (hP₀ : P₀.IsUnichain)
    (Q : Matrix S S ℝ) :
    stationaryFirstOrderCorrection hP₀ Q = (hP₀.stationary ᵥ* Q) ᵥ* drazinInverse (1 - P₀) :=
  rfl

/-- Pointwise evaluation of `stationaryFirstOrderCorrection` at state `s`. -/
@[simp, grind =]
theorem stationaryFirstOrderCorrection_apply {P₀ : Matrix S S ℝ} (hP₀ : P₀.IsUnichain)
    (Q : Matrix S S ℝ) (s : S) :
    stationaryFirstOrderCorrection hP₀ Q s =
      ((hP₀.stationary ᵥ* Q) ᵥ* drazinInverse (1 - P₀)) s :=
  rfl

/-- For every perturbation matrix `Q`, the coordinates of `stationaryFirstOrderCorrection hP₀ Q`
sum to zero. -/
theorem sum_stationaryFirstOrderCorrection_eq_zero {P₀ : Matrix S S ℝ} (hP₀ : P₀.IsUnichain)
    (Q : Matrix S S ℝ) :
    ∑ s : S, stationaryFirstOrderCorrection hP₀ Q s = 0 := by
  calc ∑ s : S, stationaryFirstOrderCorrection hP₀ Q s
      = ((hP₀.stationary ᵥ* Q) ᵥ* drazinInverse (1 - P₀)) ⬝ᵥ (1 : S → ℝ) := by
          simp [dotProduct]
    _ = (hP₀.stationary ᵥ* Q) ⬝ᵥ (drazinInverse (1 - P₀) *ᵥ (1 : S → ℝ)) :=
          (Matrix.dotProduct_mulVec _ _ _).symm
    _ = 0 := by rw [drazinInverse_one_sub_mulVec_one hP₀, dotProduct_zero]

private lemma vecMul_stationaryMatrix_eq_sum_smul {P : Matrix S S ℝ} (hP : P.IsUnichain)
    (v : S → ℝ) :
    v ᵥ* hP.stationaryMatrix = (∑ s : S, v s) • hP.stationary := by
  ext j
  simp [Matrix.vecMul, dotProduct, ← Finset.sum_mul]

/-- When `Q` has zero row sums, `stationaryFirstOrderCorrection hP₀ Q` solves the first-order
Poisson equation `π₁ ᵥ* (1 - P₀) = hP₀.stationary ᵥ* Q`. -/
theorem stationaryFirstOrderCorrection_vecMul_one_sub {P₀ Q : Matrix S S ℝ} (hP₀ : P₀.IsUnichain)
    (hQ : ∀ s : S, ∑ s' : S, Q s s' = 0) :
    stationaryFirstOrderCorrection hP₀ Q ᵥ* (1 - P₀) = hP₀.stationary ᵥ* Q := by
  rw [stationaryFirstOrderCorrection_def, Matrix.vecMul_vecMul,
    drazinInverse_one_sub_mul_one_sub hP₀, Matrix.vecMul_sub, Matrix.vecMul_one,
    Matrix.vecMul_vecMul, mul_stationaryMatrix_eq_zero_of_rowSum_zero hP₀ hQ,
    Matrix.vecMul_zero, sub_zero]

/-- Any zero-sum vector `π₁ : S → ℝ` satisfying `π₁ ᵥ* (1 - P₀) = hP₀.stationary ᵥ* Q` equals
`stationaryFirstOrderCorrection hP₀ Q`. -/
theorem eq_stationaryFirstOrderCorrection_of_sum_zero {P₀ Q : Matrix S S ℝ} (hP₀ : P₀.IsUnichain)
    {π₁ : S → ℝ} (hsum : ∑ s : S, π₁ s = 0) (heq : π₁ ᵥ* (1 - P₀) = hP₀.stationary ᵥ* Q) :
    π₁ = stationaryFirstOrderCorrection hP₀ Q := by
  have hmul := congrArg (· ᵥ* drazinInverse (1 - P₀)) heq
  rw [Matrix.vecMul_vecMul, one_sub_mul_drazinInverse_one_sub hP₀, Matrix.vecMul_sub,
    Matrix.vecMul_one, vecMul_stationaryMatrix_eq_sum_smul hP₀ π₁, hsum, zero_smul,
    sub_zero] at hmul
  exact hmul

/-- When `Q` has zero row sums, `stationaryFirstOrderCorrection hP₀ Q` is the unique vector
`π₁ : S → ℝ` satisfying `∑ s, π₁ s = 0` and `π₁ ᵥ* (1 - P₀) = hP₀.stationary ᵥ* Q`. -/
theorem existsUnique_stationaryFirstOrderCorrection {P₀ Q : Matrix S S ℝ} (hP₀ : P₀.IsUnichain)
    (hQ : ∀ s : S, ∑ s' : S, Q s s' = 0) :
    ∃! π₁ : S → ℝ,
      (∑ s : S, π₁ s = 0) ∧ π₁ ᵥ* (1 - P₀) = hP₀.stationary ᵥ* Q :=
  ⟨stationaryFirstOrderCorrection hP₀ Q,
    ⟨sum_stationaryFirstOrderCorrection_eq_zero hP₀ Q,
      stationaryFirstOrderCorrection_vecMul_one_sub hP₀ hQ⟩,
    fun _ ⟨hsum, heq⟩ ↦ eq_stationaryFirstOrderCorrection_of_sum_zero hP₀ hsum heq⟩

/-- **Meyer exact first-order stationary resolvent identity**: if `P₀` and `P₀ + ε • Q` are both
unichain, then
`hPε.stationary - hP₀.stationary = ε • ((hPε.stationary ᵥ* Q) ᵥ* drazinInverse (1 - P₀))`. -/
theorem stationary_sub_eq_smul_vecMul_drazinInverse {P₀ Q : Matrix S S ℝ} (hP₀ : P₀.IsUnichain)
    {ε : ℝ} (hPε : (P₀ + ε • Q).IsUnichain) :
    hPε.stationary - hP₀.stationary =
      ε • ((hPε.stationary ᵥ* Q) ᵥ* drazinInverse (1 - P₀)) := by
  have hstat_ε : hPε.stationary ᵥ* (P₀ + ε • Q) = hPε.stationary :=
    hPε.isStationaryMeasure_stationary
  have hstat_0 : hP₀.stationary ᵥ* P₀ = hP₀.stationary :=
    hP₀.isStationaryMeasure_stationary
  have hdiff_one_sub : (hPε.stationary - hP₀.stationary) ᵥ* (1 - P₀) =
      ε • (hPε.stationary ᵥ* Q) := by
    rw [Matrix.sub_vecMul, Matrix.vecMul_sub, Matrix.vecMul_sub, Matrix.vecMul_one,
      Matrix.vecMul_one, hstat_0, sub_self, sub_zero]
    rw [Matrix.vecMul_add, Matrix.vecMul_smul] at hstat_ε
    exact sub_eq_of_eq_add' hstat_ε.symm
  have hsum_diff : ∑ s : S, (hPε.stationary - hP₀.stationary) s = 0 := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, hPε.isProbDist_stationary.sum_eq_one,
      hP₀.isProbDist_stationary.sum_eq_one, sub_self]
  have hmul := congrArg (· ᵥ* drazinInverse (1 - P₀)) hdiff_one_sub
  rw [Matrix.vecMul_vecMul, one_sub_mul_drazinInverse_one_sub hP₀, Matrix.vecMul_sub,
    Matrix.vecMul_one, vecMul_stationaryMatrix_eq_sum_smul hP₀, hsum_diff, zero_smul, sub_zero,
    Matrix.smul_vecMul] at hmul
  exact hmul

/-- **Exact second-order stationary perturbation identity**: for unichains `P₀` and `P₀ + ε • Q`,
`hPε.stationary` decomposes into `hP₀.stationary + ε • stationaryFirstOrderCorrection hP₀ Q` plus
the exact quadratic remainder
`(ε ^ 2) • ((((hPε.stationary ᵥ* Q) ᵥ* drazinInverse (1 - P₀)) ᵥ* Q) ᵥ* drazinInverse (1 - P₀))`. -/
theorem stationary_eq_add_firstOrder_add_sq_rem {P₀ Q : Matrix S S ℝ} (hP₀ : P₀.IsUnichain)
    {ε : ℝ} (hPε : (P₀ + ε • Q).IsUnichain) :
    hPε.stationary =
      hP₀.stationary + ε • stationaryFirstOrderCorrection hP₀ Q +
        (ε ^ 2) • ((((hPε.stationary ᵥ* Q) ᵥ* drazinInverse (1 - P₀)) ᵥ* Q) ᵥ*
          drazinInverse (1 - P₀)) := by
  let D := drazinInverse (1 - P₀)
  have h1 := stationary_sub_eq_smul_vecMul_drazinInverse hP₀ hPε
  have hπ_eq : hPε.stationary = hP₀.stationary + (hPε.stationary - hP₀.stationary) := by abel
  have hexp : (hPε.stationary ᵥ* Q) ᵥ* D =
      stationaryFirstOrderCorrection hP₀ Q +
        ε • ((((hPε.stationary ᵥ* Q) ᵥ* D) ᵥ* Q) ᵥ* D) := by
    conv_lhs => rw [hπ_eq, Matrix.add_vecMul, Matrix.add_vecMul, h1]
    rw [Matrix.smul_vecMul, Matrix.smul_vecMul, stationaryFirstOrderCorrection_def]
  have hsub := h1
  rw [hexp, smul_add, smul_smul, ← sq] at hsub
  calc hPε.stationary
      = hP₀.stationary + (hPε.stationary - hP₀.stationary) := hπ_eq
    _ = hP₀.stationary + ε • stationaryFirstOrderCorrection hP₀ Q +
          (ε ^ 2) • ((((hPε.stationary ᵥ* Q) ᵥ* D) ᵥ* Q) ᵥ* D) := by
          rw [hsub, add_assoc]

end MeyerPerturbation

/-! ### 2b. Non-Asymptotic `ℓ¹` / `ℓ_∞` Bounds and Perturbed Average-Reward Expansion -/

section NormAndRewardBounds

/-- Submultiplicativity of vector-matrix multiplication with respect to `Matrix.l1VecNorm` and the
induced row-sum norm `Matrix.linftyOpNorm`. -/
theorem l1VecNorm_vecMul_le_mul_linftyOpNorm {S : Type*} [Fintype S] (v : S → ℝ)
    (M : Matrix S S ℝ) :
    Matrix.l1VecNorm (v ᵥ* M) ≤ Matrix.l1VecNorm v * Matrix.linftyOpNorm M := by
  rcases isEmpty_or_nonempty S with _ | _
  · simp [Matrix.l1VecNorm_def]
  · calc Matrix.l1VecNorm (v ᵥ* M)
        = ∑ j : S, |∑ i : S, v i * M i j| := rfl
      _ ≤ ∑ j : S, ∑ i : S, |v i * M i j| :=
          Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : S, |v i| * ∑ j : S, |M i j| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [abs_mul, ← Finset.mul_sum]
      _ ≤ ∑ i : S, |v i| * Matrix.linftyOpNorm M := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg (v i))
          rw [Matrix.linftyOpNorm_eq_sup'_rowSum]
          exact Finset.le_sup' (fun k : S ↦ ∑ j : S, |M k j|) (Finset.mem_univ i)
      _ = Matrix.l1VecNorm v * Matrix.linftyOpNorm M := by
          rw [← Finset.sum_mul, Matrix.l1VecNorm_def]

private lemma abs_apply_le_linftyVecNorm {S : Type*} [Fintype S] (v : S → ℝ) (i : S) :
    |v i| ≤ Matrix.linftyVecNorm v := by
  have : Nonempty S := ⟨i⟩
  rw [Matrix.linftyVecNorm_eq_sup'_of_nonempty]
  exact Finset.le_sup' (fun k : S ↦ |v k|) (Finset.mem_univ i)

private lemma l1VecNorm_smul {S : Type*} [Fintype S] (c : ℝ) (v : S → ℝ) :
    Matrix.l1VecNorm (c • v) = |c| * Matrix.l1VecNorm v := by
  simp only [Matrix.l1VecNorm_def, Pi.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]

private lemma l1VecNorm_stationary {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    (hP : P.IsUnichain) :
    Matrix.l1VecNorm hP.stationary = 1 := by
  rw [Matrix.l1VecNorm_eq_sum_of_nonneg hP.isProbDist_stationary.nonneg,
    hP.isProbDist_stationary.sum_eq_one]

/-- Hölder duality bound `|u ⬝ᵥ v| ≤ Matrix.l1VecNorm u * Matrix.linftyVecNorm v` on finite state
spaces. -/
theorem abs_dotProduct_le_l1VecNorm_mul_linftyVecNorm {S : Type*} [Fintype S] (u v : S → ℝ) :
    |u ⬝ᵥ v| ≤ Matrix.l1VecNorm u * Matrix.linftyVecNorm v := by
  calc |u ⬝ᵥ v|
      = |∑ i : S, u i * v i| := rfl
    _ ≤ ∑ i : S, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : S, |u i| * |v i| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
    _ ≤ ∑ i : S, |u i| * Matrix.linftyVecNorm v :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (abs_apply_le_linftyVecNorm v i) (abs_nonneg (u i))
    _ = Matrix.l1VecNorm u * Matrix.linftyVecNorm v := by
        rw [← Finset.sum_mul, Matrix.l1VecNorm_def]

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **First-order `ℓ¹` perturbation bound for stationary distributions**:
`‖π^ε - π^0‖₁ ≤ |ε| * (‖Q‖_∞ * ‖(1 - P₀)^#‖_∞)`. -/
theorem l1VecNorm_stationary_sub_le {P₀ Q : Matrix S S ℝ} (hP₀ : P₀.IsUnichain) {ε : ℝ}
    (hPε : (P₀ + ε • Q).IsUnichain) :
    Matrix.l1VecNorm (hPε.stationary - hP₀.stationary) ≤
      |ε| * (Matrix.linftyOpNorm Q * Matrix.linftyOpNorm (drazinInverse (1 - P₀))) := by
  let D := drazinInverse (1 - P₀)
  rw [stationary_sub_eq_smul_vecMul_drazinInverse hP₀ hPε, l1VecNorm_smul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg ε)
  calc Matrix.l1VecNorm ((hPε.stationary ᵥ* Q) ᵥ* D)
      ≤ Matrix.l1VecNorm (hPε.stationary ᵥ* Q) * Matrix.linftyOpNorm D :=
        l1VecNorm_vecMul_le_mul_linftyOpNorm _ D
    _ ≤ (Matrix.l1VecNorm hPε.stationary * Matrix.linftyOpNorm Q) * Matrix.linftyOpNorm D :=
        mul_le_mul_of_nonneg_right (l1VecNorm_vecMul_le_mul_linftyOpNorm _ Q)
          (Matrix.linftyOpNorm_nonneg D)
    _ = Matrix.linftyOpNorm Q * Matrix.linftyOpNorm D := by
        rw [l1VecNorm_stationary hPε, one_mul]

/-- **Second-order `ℓ¹` remainder bound for stationary distributions**:
`‖π^ε - (π^0 + ε π₁)‖₁ ≤ ε ^ 2 * (‖Q‖_∞ * ‖(1 - P₀)^#‖_∞) ^ 2`. -/
theorem l1VecNorm_stationary_secondOrder_rem_le {P₀ Q : Matrix S S ℝ} (hP₀ : P₀.IsUnichain)
    {ε : ℝ} (hPε : (P₀ + ε • Q).IsUnichain) :
    Matrix.l1VecNorm
        (hPε.stationary - (hP₀.stationary + ε • stationaryFirstOrderCorrection hP₀ Q)) ≤
      ε ^ 2 * (Matrix.linftyOpNorm Q * Matrix.linftyOpNorm (drazinInverse (1 - P₀))) ^ 2 := by
  let D := drazinInverse (1 - P₀)
  have hrem : hPε.stationary - (hP₀.stationary + ε • stationaryFirstOrderCorrection hP₀ Q) =
      (ε ^ 2) • ((((hPε.stationary ᵥ* Q) ᵥ* D) ᵥ* Q) ᵥ* D) :=
    sub_eq_of_eq_add' (stationary_eq_add_firstOrder_add_sq_rem hP₀ hPε)
  rw [hrem, l1VecNorm_smul, abs_of_nonneg (sq_nonneg ε)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ε)
  have h1 : Matrix.l1VecNorm ((hPε.stationary ᵥ* Q) ᵥ* D) ≤
      Matrix.linftyOpNorm Q * Matrix.linftyOpNorm D := by
    calc Matrix.l1VecNorm ((hPε.stationary ᵥ* Q) ᵥ* D)
        ≤ Matrix.l1VecNorm (hPε.stationary ᵥ* Q) * Matrix.linftyOpNorm D :=
          l1VecNorm_vecMul_le_mul_linftyOpNorm _ D
      _ ≤ (Matrix.l1VecNorm hPε.stationary * Matrix.linftyOpNorm Q) * Matrix.linftyOpNorm D :=
          mul_le_mul_of_nonneg_right (l1VecNorm_vecMul_le_mul_linftyOpNorm _ Q)
            (Matrix.linftyOpNorm_nonneg D)
      _ = Matrix.linftyOpNorm Q * Matrix.linftyOpNorm D := by
          rw [l1VecNorm_stationary hPε, one_mul]
  calc Matrix.l1VecNorm ((((hPε.stationary ᵥ* Q) ᵥ* D) ᵥ* Q) ᵥ* D)
      ≤ Matrix.l1VecNorm (((hPε.stationary ᵥ* Q) ᵥ* D) ᵥ* Q) * Matrix.linftyOpNorm D :=
        l1VecNorm_vecMul_le_mul_linftyOpNorm _ D
    _ ≤ (Matrix.l1VecNorm ((hPε.stationary ᵥ* Q) ᵥ* D) * Matrix.linftyOpNorm Q) *
          Matrix.linftyOpNorm D :=
        mul_le_mul_of_nonneg_right (l1VecNorm_vecMul_le_mul_linftyOpNorm _ Q)
          (Matrix.linftyOpNorm_nonneg D)
    _ ≤ ((Matrix.linftyOpNorm Q * Matrix.linftyOpNorm D) * Matrix.linftyOpNorm Q) *
          Matrix.linftyOpNorm D :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Matrix.linftyOpNorm_nonneg Q))
          (Matrix.linftyOpNorm_nonneg D)
    _ = (Matrix.linftyOpNorm Q * Matrix.linftyOpNorm D) ^ 2 := by ring

/-- **Exact expansion of the perturbed steady-state expected reward**
`hPε.stationary ⬝ᵥ (r₀ + ε • r_pert)` into baseline reward, explicit `O(ε)` derivative term, and
exact quadratic remainder terms. -/
theorem stationary_dotProduct_perturbed_eq {P₀ Q : Matrix S S ℝ} (hP₀ : P₀.IsUnichain) {ε : ℝ}
    (hPε : (P₀ + ε • Q).IsUnichain) (r₀ r_pert : S → ℝ) :
    hPε.stationary ⬝ᵥ (r₀ + ε • r_pert) =
      hP₀.stationary ⬝ᵥ r₀ +
        ε * (hP₀.stationary ⬝ᵥ r_pert + stationaryFirstOrderCorrection hP₀ Q ⬝ᵥ r₀) +
        (hPε.stationary - hP₀.stationary) ⬝ᵥ (ε • r_pert) +
        (hPε.stationary - (hP₀.stationary + ε • stationaryFirstOrderCorrection hP₀ Q)) ⬝ᵥ r₀ := by
  simp only [dotProduct_add, add_dotProduct, sub_dotProduct, dotProduct_smul, smul_dotProduct,
    smul_eq_mul]
  ring

/-- **Two-sided non-asymptotic Lipschitz bound for the perturbed steady-state reward** valid for
every `ε : ℝ` such that `P₀ + ε • Q` is unichain. -/
theorem abs_stationary_dotProduct_perturbed_sub_le_abs {P₀ Q : Matrix S S ℝ} (hP₀ : P₀.IsUnichain)
    {ε : ℝ} (hPε : (P₀ + ε • Q).IsUnichain) (r₀ r_pert : S → ℝ) :
    |(hPε.stationary ⬝ᵥ (r₀ + ε • r_pert)) - (hP₀.stationary ⬝ᵥ r₀)| ≤
      |ε| * (Matrix.linftyVecNorm r_pert +
        Matrix.linftyOpNorm Q * Matrix.linftyOpNorm (drazinInverse (1 - P₀)) *
          Matrix.linftyVecNorm r₀) := by
  have hid : (hPε.stationary ⬝ᵥ (r₀ + ε • r_pert)) - (hP₀.stationary ⬝ᵥ r₀) =
      ε * (hPε.stationary ⬝ᵥ r_pert) + (hPε.stationary - hP₀.stationary) ⬝ᵥ r₀ := by
    simp only [dotProduct_add, sub_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have h1 : |ε * (hPε.stationary ⬝ᵥ r_pert)| ≤ |ε| * Matrix.linftyVecNorm r_pert := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg ε)
    calc |hPε.stationary ⬝ᵥ r_pert|
        ≤ Matrix.l1VecNorm hPε.stationary * Matrix.linftyVecNorm r_pert :=
          abs_dotProduct_le_l1VecNorm_mul_linftyVecNorm _ _
      _ = Matrix.linftyVecNorm r_pert := by rw [l1VecNorm_stationary hPε, one_mul]
  have h2 : |(hPε.stationary - hP₀.stationary) ⬝ᵥ r₀| ≤
      |ε| * (Matrix.linftyOpNorm Q * Matrix.linftyOpNorm (drazinInverse (1 - P₀)) *
        Matrix.linftyVecNorm r₀) := by
    calc |(hPε.stationary - hP₀.stationary) ⬝ᵥ r₀|
        ≤ Matrix.l1VecNorm (hPε.stationary - hP₀.stationary) * Matrix.linftyVecNorm r₀ :=
          abs_dotProduct_le_l1VecNorm_mul_linftyVecNorm _ _
      _ ≤ (|ε| * (Matrix.linftyOpNorm Q * Matrix.linftyOpNorm (drazinInverse (1 - P₀)))) *
            Matrix.linftyVecNorm r₀ :=
          mul_le_mul_of_nonneg_right (l1VecNorm_stationary_sub_le hP₀ hPε)
            (Matrix.linftyVecNorm_nonneg r₀)
      _ = |ε| * (Matrix.linftyOpNorm Q * Matrix.linftyOpNorm (drazinInverse (1 - P₀)) *
            Matrix.linftyVecNorm r₀) := by ring
  rw [hid]
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- **Non-asymptotic linear perturbation bound for the steady-state expected reward** when
`0 ≤ ε`:
`|(π^ε ⬝ᵥ (r₀ + ε • r_pert)) - (π^0 ⬝ᵥ r₀)| ≤ ε * (‖r_pert‖_∞ + ‖Q‖_∞ * ‖(1 - P₀)^#‖_∞ * ‖r₀‖_∞)`.
-/
theorem abs_stationary_dotProduct_perturbed_sub_le {P₀ Q : Matrix S S ℝ} (hP₀ : P₀.IsUnichain)
    {ε : ℝ} (hε : 0 ≤ ε) (hPε : (P₀ + ε • Q).IsUnichain) (r₀ r_pert : S → ℝ) :
    |(hPε.stationary ⬝ᵥ (r₀ + ε • r_pert)) - (hP₀.stationary ⬝ᵥ r₀)| ≤
      ε * (Matrix.linftyVecNorm r_pert +
        Matrix.linftyOpNorm Q * Matrix.linftyOpNorm (drazinInverse (1 - P₀)) *
          Matrix.linftyVecNorm r₀) := by
  simpa only [abs_of_nonneg hε] using
    abs_stationary_dotProduct_perturbed_sub_le_abs hP₀ hPε r₀ r_pert

end NormAndRewardBounds

/-! ### 3. Strict-Positivity / Irreducibility Stability and Differentiability at `ε = 0` -/

section IrreducibleOfPos

/-- Any entrywise strictly positive square matrix is irreducible. -/
theorem isIrreducible_of_pos {S : Type*} {A : Matrix S S ℝ} (hpos : ∀ i j : S, 0 < A i j) :
    A.IsIrreducible := by
  let _ : Quiver S := A.toQuiver
  refine ⟨fun i j ↦ (hpos i j).le, fun i j ↦ ?_⟩
  exact ⟨Quiver.Hom.toPath (PLift.up (hpos i j)), by simp⟩

end IrreducibleOfPos

section StabilityFintype

variable {S : Type*} [Fintype S]

private lemma abs_apply_le_linftyOpNorm (M : Matrix S S ℝ) (i j : S) :
    |M i j| ≤ Matrix.linftyOpNorm M := by
  have : Nonempty S := ⟨i⟩
  calc |M i j|
      ≤ ∑ k : S, |M i k| :=
        Finset.single_le_sum (fun k _ ↦ abs_nonneg (M i k)) (Finset.mem_univ j)
    _ ≤ Matrix.linftyOpNorm M := by
        rw [Matrix.linftyOpNorm_eq_sup'_rowSum]
        exact Finset.le_sup' (fun r : S ↦ ∑ k : S, |M r k|) (Finset.mem_univ i)

/-- If `|ε| * Matrix.linftyOpNorm Q < P₀ i j`, then `(P₀ + ε • Q) i j` remains strictly
positive. -/
theorem add_smul_apply_pos_of_norm_lt {P₀ Q : Matrix S S ℝ} {ε : ℝ} {i j : S}
    (h : |ε| * Matrix.linftyOpNorm Q < P₀ i j) :
    0 < (P₀ + ε • Q) i j := by
  have habs : |ε * Q i j| < P₀ i j := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_apply_le_linftyOpNorm Q i j) (abs_nonneg ε)).trans_lt h
  have hneg := (abs_lt.mp habs).1
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linarith

/-- If `P₀` is row-stochastic, `Q` has zero row sums, and `P₀ + ε • Q` is entrywise nonnegative,
then `P₀ + ε • Q` is row-stochastic. -/
theorem isStochasticMatrix_add_smul_of_nonneg {P₀ Q : Matrix S S ℝ}
    (hStoch : IsStochasticMatrix P₀) (hQ : ∀ i : S, ∑ j : S, Q i j = 0) {ε : ℝ}
    (hnn : ∀ i j : S, 0 ≤ (P₀ + ε • Q) i j) :
    IsStochasticMatrix (P₀ + ε • Q) := by
  refine (isStochasticMatrix_iff (P₀ + ε • Q)).mpr ⟨hnn, fun i ↦ ?_⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hStoch.row_sum i, hQ i, mul_zero, add_zero]

private lemma pi_norm_le_l1VecNorm (v : S → ℝ) : ‖v‖ ≤ Matrix.l1VecNorm v := by
  refine (pi_norm_le_iff_of_nonneg (Matrix.l1VecNorm_nonneg v)).mpr fun s ↦ ?_
  rw [Real.norm_eq_abs, Matrix.l1VecNorm_def]
  exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (v i)) (Finset.mem_univ s)

end StabilityFintype

section StabilityAndDerivative

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Any entrywise strictly positive square matrix is primitive (`k = 1`). -/
theorem isPrimitive_of_pos {A : Matrix S S ℝ} (hpos : ∀ i j : S, 0 < A i j) :
    A.IsPrimitive :=
  ⟨fun i j ↦ (hpos i j).le, 1, Nat.zero_lt_one, fun i j ↦ by simpa only [pow_one] using hpos i j⟩

/-- **Explicit-threshold strict-positivity, primitivity, irreducibility, and unichain stability**:
if `P₀` is row-stochastic on a nonempty finite state space, `Q` has zero row sums, and
`∀ i j, |ε| * Matrix.linftyOpNorm Q < P₀ i j`, then `P₀ + ε • Q` has strictly positive entries
everywhere and is row-stochastic, primitive, irreducible, and unichain. -/
theorem perturbation_pos_primitive_irreducible_unichain_of_norm_lt [Nonempty S]
    {P₀ Q : Matrix S S ℝ} (hStoch : IsStochasticMatrix P₀)
    (hQ : ∀ i : S, ∑ j : S, Q i j = 0) {ε : ℝ}
    (hε : ∀ i j : S, |ε| * Matrix.linftyOpNorm Q < P₀ i j) :
    (∀ i j : S, 0 < (P₀ + ε • Q) i j) ∧
      IsStochasticMatrix (P₀ + ε • Q) ∧
      (P₀ + ε • Q).IsPrimitive ∧
      (P₀ + ε • Q).IsIrreducible ∧
      (P₀ + ε • Q).IsUnichain := by
  have hpos : ∀ i j : S, 0 < (P₀ + ε • Q) i j := fun i j ↦ add_smul_apply_pos_of_norm_lt (hε i j)
  have hSt : IsStochasticMatrix (P₀ + ε • Q) :=
    isStochasticMatrix_add_smul_of_nonneg hStoch hQ (fun i j ↦ (hpos i j).le)
  have hPrim : (P₀ + ε • Q).IsPrimitive := isPrimitive_of_pos hpos
  have hIrr : (P₀ + ε • Q).IsIrreducible := hPrim.isIrreducible
  exact ⟨hpos, hSt, hPrim, hIrr, hIrr.isUnichain hSt⟩

/-- **Uniform open-interval stability for strictly positive chains**: if `P₀` is row-stochastic and
entrywise strictly positive on a nonempty finite state space and `Q` has zero row sums, then there
exists `δ > 0` such that for every `ε ∈ Set.Ioo (-δ) δ`, `P₀ + ε • Q` is entrywise strictly
positive, row-stochastic, primitive, irreducible, and unichain. -/
theorem exists_pos_radius_unichain_of_pos [Nonempty S] {P₀ Q : Matrix S S ℝ}
    (hStoch : IsStochasticMatrix P₀) (hpos : ∀ i j : S, 0 < P₀ i j)
    (hQ : ∀ i : S, ∑ j : S, Q i j = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Set.Ioo (-δ) δ,
      (∀ i j : S, 0 < (P₀ + ε • Q) i j) ∧
        IsStochasticMatrix (P₀ + ε • Q) ∧
        (P₀ + ε • Q).IsPrimitive ∧
        (P₀ + ε • Q).IsIrreducible ∧
        (P₀ + ε • Q).IsUnichain := by
  let U : Finset (S × S) := Finset.univ
  have hne : U.Nonempty := Finset.univ_nonempty
  let m : ℝ := U.inf' hne (fun p : S × S ↦ P₀ p.1 p.2)
  have hm_pos : 0 < m := (Finset.lt_inf'_iff hne).mpr fun p _ ↦ hpos p.1 p.2
  have hden_pos : 0 < Matrix.linftyOpNorm Q + 1 :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left (Matrix.linftyOpNorm_nonneg Q))
  refine ⟨m / (Matrix.linftyOpNorm Q + 1), div_pos hm_pos hden_pos, fun ε hε ↦ ?_⟩
  refine perturbation_pos_primitive_irreducible_unichain_of_norm_lt hStoch hQ fun i j ↦ ?_
  have habs : |ε| < m / (Matrix.linftyOpNorm Q + 1) := abs_lt.mpr hε
  have hm_le : m ≤ P₀ i j := by
    change m ≤ (fun p : S × S ↦ P₀ p.1 p.2) (i, j)
    exact Finset.inf'_le (fun p : S × S ↦ P₀ p.1 p.2) (Finset.mem_univ (i, j))
  calc |ε| * Matrix.linftyOpNorm Q
      ≤ |ε| * (Matrix.linftyOpNorm Q + 1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg ε)
    _ < (m / (Matrix.linftyOpNorm Q + 1)) * (Matrix.linftyOpNorm Q + 1) :=
        mul_lt_mul_of_pos_right habs hden_pos
    _ = m := div_mul_cancel₀ m hden_pos.ne'
    _ ≤ P₀ i j := hm_le

private lemma pow_pos_mono_of_pos_imp {A B : Matrix S S ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hB : ∀ i j, 0 ≤ B i j) (himp : ∀ i j, 0 < A i j → 0 < B i j) :
    ∀ (k : ℕ) (i j : S), 0 < (A ^ k) i j → 0 < (B ^ k) i j
  | 0, i, j, h => by
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij] at h
  | k + 1, i, j, h => by
    rw [pow_succ, Matrix.mul_apply] at h ⊢
    have hnnA : ∀ x ∈ (Finset.univ : Finset S), 0 ≤ (A ^ k) i x * A x j := fun x _ ↦
      mul_nonneg (Matrix.pow_apply_nonneg hA k i x) (hA x j)
    obtain ⟨x, _, hx_pos⟩ := (Finset.sum_pos_iff_of_nonneg hnnA).mp h
    have hAk_pos : 0 < (A ^ k) i x := by
      by_contra! hc
      have h0 : (A ^ k) i x = 0 := le_antisymm hc (Matrix.pow_apply_nonneg hA k i x)
      simp [h0] at hx_pos
    have hAxj_pos : 0 < A x j := by
      by_contra! hc
      have h0 : A x j = 0 := le_antisymm hc (hA x j)
      simp [h0] at hx_pos
    have hnnB : ∀ y ∈ (Finset.univ : Finset S), 0 ≤ (B ^ k) i y * B y j := fun y _ ↦
      mul_nonneg (Matrix.pow_apply_nonneg hB k i y) (hB y j)
    exact (Finset.sum_pos_iff_of_nonneg hnnB).mpr
      ⟨x, Finset.mem_univ x, mul_pos (pow_pos_mono_of_pos_imp hA hB himp k i x hAk_pos)
        (himp x j hAxj_pos)⟩

/-- **Right-sided irreducibility and unichain stability for general irreducible chains**: if `P₀`
is irreducible and row-stochastic on a nonempty finite state space, `Q` has zero row sums, and `Q`
is nonnegative wherever `P₀` vanishes (`P₀ i j = 0 → 0 ≤ Q i j`, necessary and sufficient for
nonnegativity of `P₀ + ε • Q` for small `ε ≥ 0`), then there exists `δ > 0` such that for every
`ε ∈ Set.Ico 0 δ`, `P₀ + ε • Q` is row-stochastic, irreducible, and unichain. -/
theorem exists_pos_radius_unichain_of_isIrreducible [Nonempty S] {P₀ Q : Matrix S S ℝ}
    (hIrr : P₀.IsIrreducible) (hStoch : IsStochasticMatrix P₀)
    (hQ : ∀ i : S, ∑ j : S, Q i j = 0) (hAdm : ∀ i j : S, P₀ i j = 0 → 0 ≤ Q i j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Set.Ico (0 : ℝ) δ,
      IsStochasticMatrix (P₀ + ε • Q) ∧
        (P₀ + ε • Q).IsIrreducible ∧
        (P₀ + ε • Q).IsUnichain := by
  let S_pos : Finset (S × S) := Finset.univ.filter (fun p : S × S ↦ 0 < P₀ p.1 p.2)
  have hS_pos_ne : S_pos.Nonempty := by
    obtain ⟨i₀⟩ := ‹Nonempty S›
    have hrow : 0 < ∑ j : S, P₀ i₀ j := by rw [hStoch.row_sum i₀]; exact zero_lt_one
    obtain ⟨j₀, _, hj₀⟩ :=
      (Finset.sum_pos_iff_of_nonneg fun j _ ↦ hStoch.nonneg i₀ j).mp hrow
    exact ⟨(i₀, j₀), Finset.mem_filter.mpr ⟨Finset.mem_univ (i₀, j₀), hj₀⟩⟩
  let m : ℝ := S_pos.inf' hS_pos_ne (fun p : S × S ↦ P₀ p.1 p.2)
  have hm_pos : 0 < m :=
    (Finset.lt_inf'_iff hS_pos_ne).mpr fun p hp ↦ (Finset.mem_filter.mp hp).2
  have hden_pos : 0 < Matrix.linftyOpNorm Q + 1 :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left (Matrix.linftyOpNorm_nonneg Q))
  refine ⟨m / (Matrix.linftyOpNorm Q + 1), div_pos hm_pos hden_pos, fun ε hε ↦ ?_⟩
  have hε_nn : 0 ≤ ε := hε.1
  have hε_lt : |ε| < m / (Matrix.linftyOpNorm Q + 1) := by
    rw [abs_of_nonneg hε_nn]
    exact hε.2
  have hedge : ∀ i j : S, 0 < P₀ i j → 0 < (P₀ + ε • Q) i j := fun i j hij ↦ by
    refine add_smul_apply_pos_of_norm_lt ?_
    have hm_le : m ≤ P₀ i j := by
      change m ≤ (fun p : S × S ↦ P₀ p.1 p.2) (i, j)
      exact Finset.inf'_le (fun p : S × S ↦ P₀ p.1 p.2)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)
    calc |ε| * Matrix.linftyOpNorm Q
        ≤ |ε| * (Matrix.linftyOpNorm Q + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg ε)
      _ < (m / (Matrix.linftyOpNorm Q + 1)) * (Matrix.linftyOpNorm Q + 1) :=
          mul_lt_mul_of_pos_right hε_lt hden_pos
      _ = m := div_mul_cancel₀ m hden_pos.ne'
      _ ≤ P₀ i j := hm_le
  have hnn : ∀ i j : S, 0 ≤ (P₀ + ε • Q) i j := fun i j ↦ by
    rcases (hStoch.nonneg i j).lt_or_eq with hpos | hzero
    · exact (hedge i j hpos).le
    · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← hzero, zero_add]
      exact mul_nonneg hε_nn (hAdm i j hzero.symm)
  have hSt : IsStochasticMatrix (P₀ + ε • Q) := isStochasticMatrix_add_smul_of_nonneg hStoch hQ hnn
  have hIrr_ε : (P₀ + ε • Q).IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos hnn]
    intro i j
    obtain ⟨k, hk_pos, hk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hIrr.nonneg).mp hIrr i j
    exact ⟨k, hk_pos, pow_pos_mono_of_pos_imp hIrr.nonneg hnn hedge k i j hk⟩
  exact ⟨hSt, hIrr_ε, hIrr_ε.isUnichain hSt⟩

/-- Totalized perturbed stationary distribution map `ε ↦ perturbedStationary P₀ Q ε`, returning the
unique stationary distribution `(hPε).stationary` whenever `P₀ + ε • Q` is unichain and `0`
otherwise. -/
noncomputable def perturbedStationary (P₀ Q : Matrix S S ℝ) (ε : ℝ) : S → ℝ := by
  classical exact if h : (P₀ + ε • Q).IsUnichain then h.stationary else 0

/-- Definitional equality for `perturbedStationary`. -/
theorem perturbedStationary_def (P₀ Q : Matrix S S ℝ) (ε : ℝ) :
    perturbedStationary P₀ Q ε =
      @dite _ (P₀ + ε • Q).IsUnichain (Classical.propDecidable _)
        (fun h ↦ h.stationary) (fun _ ↦ 0) :=
  rfl

/-- Whenever `P₀ + ε • Q` is unichain, `perturbedStationary P₀ Q ε` equals `hPε.stationary`. -/
theorem perturbedStationary_of_isUnichain {P₀ Q : Matrix S S ℝ} {ε : ℝ}
    (hPε : (P₀ + ε • Q).IsUnichain) :
    perturbedStationary P₀ Q ε = hPε.stationary := by
  rw [perturbedStationary_def]
  split_ifs
  rfl

/-- Whenever `P₀ + ε • Q` is not unichain, `perturbedStationary P₀ Q ε` returns `0`. -/
theorem perturbedStationary_of_not_isUnichain {P₀ Q : Matrix S S ℝ} {ε : ℝ}
    (hPε : ¬ (P₀ + ε • Q).IsUnichain) :
    perturbedStationary P₀ Q ε = 0 := by
  rw [perturbedStationary_def]
  split_ifs
  rfl

/-- At `ε = 0`, `perturbedStationary P₀ Q 0` equals `hP₀.stationary`. -/
theorem perturbedStationary_zero {P₀ : Matrix S S ℝ} (hP₀ : P₀.IsUnichain) (Q : Matrix S S ℝ) :
    perturbedStationary P₀ Q 0 = hP₀.stationary := by
  have h0 : (P₀ + (0 : ℝ) • Q).IsUnichain := by simpa using hP₀
  rw [perturbedStationary_of_isUnichain h0]
  symm
  refine h0.eq_stationary hP₀.isProbDist_stationary ?_
  simpa using hP₀.isStationaryMeasure_stationary

/-- **Exact Gateaux / Fréchet derivative of the stationary distribution at `ε = 0`**: whenever
`P₀ + ε • Q` remains unichain in a neighborhood of `0`, `perturbedStationary P₀ Q` is
differentiable at `0` with derivative `stationaryFirstOrderCorrection hP₀ Q`. -/
theorem hasDerivAt_perturbedStationary_of_eventually_isUnichain {P₀ Q : Matrix S S ℝ}
    (hP₀ : P₀.IsUnichain) (hev : ∀ᶠ ε in 𝓝 (0 : ℝ), (P₀ + ε • Q).IsUnichain) :
    HasDerivAt (perturbedStationary P₀ Q) (stationaryFirstOrderCorrection hP₀ Q) 0 := by
  rw [hasDerivAt_iff_tendsto]
  let C : ℝ := (Matrix.linftyOpNorm Q * Matrix.linftyOpNorm (drazinInverse (1 - P₀))) ^ 2
  have hlim : Tendsto (fun ε : ℝ ↦ |ε| * C) (𝓝 (0 : ℝ)) (𝓝 0) := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ |ε| * C) 0 :=
      continuous_abs.continuousAt.mul continuousAt_const
    simpa using hcont.tendsto
  refine squeeze_zero'
    (Eventually.of_forall fun ε ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
    ?_ hlim
  filter_upwards [hev] with ε hPε
  by_cases hε0 : ε = 0
  · simp [hε0]
  · rw [perturbedStationary_of_isUnichain hPε, perturbedStationary_zero hP₀ Q, sub_zero,
      Real.norm_eq_abs, ← sub_add_eq_sub_sub]
    have hnorm : ‖hPε.stationary - (hP₀.stationary + ε • stationaryFirstOrderCorrection hP₀ Q)‖ ≤
        ε ^ 2 * C :=
      (pi_norm_le_l1VecNorm _).trans (l1VecNorm_stationary_secondOrder_rem_le hP₀ hPε)
    have habs_pos : 0 < |ε| := abs_pos.mpr hε0
    calc |ε|⁻¹ * ‖hPε.stationary - (hP₀.stationary + ε • stationaryFirstOrderCorrection hP₀ Q)‖
        ≤ |ε|⁻¹ * (ε ^ 2 * C) := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr habs_pos.le)
      _ = |ε|⁻¹ * (|ε| ^ 2 * C) := by rw [sq_abs]
      _ = |ε| * C := by
          rw [sq, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ habs_pos.ne', one_mul]

/-- **Differentiability of the stationary distribution for strictly positive chains**: if `P₀` is
unichain and entrywise strictly positive and `Q` has zero row sums, then `perturbedStationary P₀ Q`
has exact derivative `stationaryFirstOrderCorrection hP₀ Q` at `0`. -/
theorem hasDerivAt_perturbedStationary_of_pos {P₀ Q : Matrix S S ℝ} (hP₀ : P₀.IsUnichain)
    (hpos : ∀ i j : S, 0 < P₀ i j) (hQ : ∀ i : S, ∑ j : S, Q i j = 0) :
    HasDerivAt (perturbedStationary P₀ Q) (stationaryFirstOrderCorrection hP₀ Q) 0 := by
  have : Nonempty S := hP₀.nonempty
  obtain ⟨δ, hδ, hrad⟩ := exists_pos_radius_unichain_of_pos hP₀.isStochasticMatrix hpos hQ
  refine hasDerivAt_perturbedStationary_of_eventually_isUnichain hP₀ ?_
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ] with ε hε
  exact (hrad ε hε).2.2.2.2

/-- **Fréchet derivative of the stationary distribution at `ε = 0`** for strictly positive finite
Markov chains. -/
theorem hasFDerivAt_perturbedStationary_of_pos {P₀ Q : Matrix S S ℝ} (hP₀ : P₀.IsUnichain)
    (hpos : ∀ i j : S, 0 < P₀ i j) (hQ : ∀ i : S, ∑ j : S, Q i j = 0) :
    HasFDerivAt (perturbedStationary P₀ Q)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (stationaryFirstOrderCorrection hP₀ Q)) 0 :=
  (hasDerivAt_perturbedStationary_of_pos hP₀ hpos hQ).hasFDerivAt

end StabilityAndDerivative

/-! ### 4. Concrete `Fin 2` Counterexample for the Display (258) Sign Discrepancy -/

section ErrataCounterexample

/-- Uniform strictly positive `2 × 2` baseline transition matrix with all entries `1 / 2`. -/
noncomputable def errataBaseMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ _ ↦ (1 / 2 : ℝ)

/-- Definitional equality for `errataBaseMatrix`. -/
theorem errataBaseMatrix_def :
    errataBaseMatrix = Matrix.of fun _ _ : Fin 2 ↦ (1 / 2 : ℝ) :=
  rfl

/-- Entrywise evaluation of `errataBaseMatrix`. -/
@[simp, grind =]
theorem errataBaseMatrix_apply (i j : Fin 2) :
    errataBaseMatrix i j = (1 / 2 : ℝ) :=
  rfl

/-- Zero-row-sum `2 × 2` perturbation matrix with rows `(-1, 1)`. -/
def errataPerturbMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then (-1 : ℝ) else 1

/-- Definitional equality for `errataPerturbMatrix`. -/
theorem errataPerturbMatrix_def :
    errataPerturbMatrix = Matrix.of fun _ j : Fin 2 ↦ if j = 0 then (-1 : ℝ) else 1 :=
  rfl

/-- Entrywise evaluation of `errataPerturbMatrix`. -/
@[simp, grind =]
theorem errataPerturbMatrix_apply (i j : Fin 2) :
    errataPerturbMatrix i j = if j = 0 then (-1 : ℝ) else 1 :=
  rfl

/-- `errataBaseMatrix` has strictly positive entries everywhere. -/
theorem errataBaseMatrix_pos (i j : Fin 2) : 0 < errataBaseMatrix i j := by
  norm_num

/-- `errataBaseMatrix` is row-stochastic. -/
theorem isStochasticMatrix_errataBaseMatrix : IsStochasticMatrix errataBaseMatrix :=
  (isStochasticMatrix_iff errataBaseMatrix).mpr
    ⟨fun _ _ ↦ by norm_num, fun _ ↦ by norm_num [Fin.sum_univ_two]⟩

/-- `errataBaseMatrix` is irreducible. -/
theorem isIrreducible_errataBaseMatrix : errataBaseMatrix.IsIrreducible :=
  isIrreducible_of_pos errataBaseMatrix_pos

/-- `errataBaseMatrix` is unichain. -/
theorem isUnichain_errataBaseMatrix : errataBaseMatrix.IsUnichain :=
  isIrreducible_errataBaseMatrix.isUnichain isStochasticMatrix_errataBaseMatrix

/-- Every row of `errataPerturbMatrix` sums to `0`. -/
theorem rowSum_errataPerturbMatrix (i : Fin 2) :
    ∑ j : Fin 2, errataPerturbMatrix i j = 0 := by
  norm_num [Fin.sum_univ_two]

/-- For every `ε ∈ Set.Ico (0 : ℝ) (1 / 2)`, `errataBaseMatrix + ε • errataPerturbMatrix` has
strictly positive entries everywhere and is row-stochastic, primitive, irreducible, and unichain. -/
theorem errataPerturbed_pos_stochastic_irreducible_unichain {ε : ℝ}
    (hε : ε ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    (∀ i j : Fin 2, 0 < (errataBaseMatrix + ε • errataPerturbMatrix) i j) ∧
      IsStochasticMatrix (errataBaseMatrix + ε • errataPerturbMatrix) ∧
      (errataBaseMatrix + ε • errataPerturbMatrix).IsPrimitive ∧
      (errataBaseMatrix + ε • errataPerturbMatrix).IsIrreducible ∧
      (errataBaseMatrix + ε • errataPerturbMatrix).IsUnichain := by
  have hpos : ∀ i j : Fin 2, 0 < (errataBaseMatrix + ε • errataPerturbMatrix) i j := fun i j ↦ by
    fin_cases j <;>
      norm_num [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] <;>
      linarith [hε.1, hε.2]
  have hSt : IsStochasticMatrix (errataBaseMatrix + ε • errataPerturbMatrix) :=
    isStochasticMatrix_add_smul_of_nonneg isStochasticMatrix_errataBaseMatrix
      rowSum_errataPerturbMatrix (fun i j ↦ (hpos i j).le)
  have hPrim := isPrimitive_of_pos hpos
  have hIrr := hPrim.isIrreducible
  exact ⟨hpos, hSt, hPrim, hIrr, hIrr.isUnichain hSt⟩

/-- The unique stationary distribution of `errataBaseMatrix` is `(1 / 2, 1 / 2)`. -/
theorem stationary_errataBaseMatrix :
    isUnichain_errataBaseMatrix.stationary = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
  symm
  refine isUnichain_errataBaseMatrix.eq_stationary ?_ ?_
  · exact isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩
  · ext j
    norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private lemma drazinInverse_one_sub_errataBaseMatrix :
    drazinInverse (1 - errataBaseMatrix) = 1 - errataBaseMatrix := by
  have hidem : IsIdempotentElem (1 - errataBaseMatrix) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply]
  exact hidem.drazinInverse_eq_self

/-- Exact evaluation of `stationaryFirstOrderCorrection` on
`(errataBaseMatrix, errataPerturbMatrix)`: `π₁ = (-1, 1)`. -/
theorem stationaryFirstOrderCorrection_errata :
    stationaryFirstOrderCorrection isUnichain_errataBaseMatrix errataPerturbMatrix =
      fun j : Fin 2 ↦ if j = 0 then (-1 : ℝ) else 1 := by
  rw [stationaryFirstOrderCorrection_def, stationary_errataBaseMatrix,
    drazinInverse_one_sub_errataBaseMatrix]
  ext j
  fin_cases j <;>
    norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply]

/-- `stationaryFirstOrderCorrection isUnichain_errataBaseMatrix errataPerturbMatrix` is nonzero. -/
theorem stationaryFirstOrderCorrection_errata_ne_zero :
    stationaryFirstOrderCorrection isUnichain_errataBaseMatrix errataPerturbMatrix ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  rw [stationaryFirstOrderCorrection_errata] at h0
  norm_num at h0

/-- For every `ε ∈ Set.Ico (0 : ℝ) (1 / 2)`, the unique stationary distribution of
`errataBaseMatrix + ε • errataPerturbMatrix` equals
`isUnichain_errataBaseMatrix.stationary + ε • stationaryFirstOrderCorrection ...` identically
(with zero higher-order remainder). -/
theorem stationary_errataPerturbed_eq {ε : ℝ} (hε : ε ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    (errataPerturbed_pos_stochastic_irreducible_unichain hε).2.2.2.2.stationary =
      isUnichain_errataBaseMatrix.stationary +
        ε • stationaryFirstOrderCorrection isUnichain_errataBaseMatrix errataPerturbMatrix := by
  let hPε := (errataPerturbed_pos_stochastic_irreducible_unichain hε).2.2.2.2
  symm
  refine hPε.eq_stationary ?_ ?_
  · rw [isProbDist_iff]
    refine ⟨fun j ↦ ?_, ?_⟩
    · rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stationary_errataBaseMatrix,
        stationaryFirstOrderCorrection_errata]
      fin_cases j <;> norm_num <;> linarith [hε.1, hε.2]
    · rw [Fin.sum_univ_two]
      norm_num [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stationary_errataBaseMatrix,
        stationaryFirstOrderCorrection_errata]
      ring
  · ext j
    fin_cases j <;>
      norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.add_apply, Matrix.smul_apply, stationary_errataBaseMatrix,
        stationaryFirstOrderCorrection_errata, errataBaseMatrix_apply,
        errataPerturbMatrix_apply] <;>
      ring

/-- Using the negated first-order vector `negPi1 = -stationaryFirstOrderCorrection ...`, the `ℓ¹`
error at `ε ∈ Set.Ico (0 : ℝ) (1 / 2)` equals `4 * ε` (linear rather than quadratic in `ε`). -/
theorem l1VecNorm_errata_neg_firstOrder_eq {ε : ℝ} (hε : ε ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    let hBase := isUnichain_errataBaseMatrix
    let hPε := (errataPerturbed_pos_stochastic_irreducible_unichain hε).2.2.2.2
    let negPi1 := -stationaryFirstOrderCorrection hBase errataPerturbMatrix
    Matrix.l1VecNorm (hPε.stationary - (hBase.stationary + ε • negPi1)) = 4 * ε := by
  dsimp only
  rw [stationary_errataPerturbed_eq hε]
  have hdiff : isUnichain_errataBaseMatrix.stationary +
        ε • stationaryFirstOrderCorrection isUnichain_errataBaseMatrix errataPerturbMatrix -
        (isUnichain_errataBaseMatrix.stationary +
          ε • -stationaryFirstOrderCorrection isUnichain_errataBaseMatrix errataPerturbMatrix) =
      (2 * ε) • stationaryFirstOrderCorrection isUnichain_errataBaseMatrix errataPerturbMatrix := by
    ext j
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  rw [hdiff, l1VecNorm_smul, abs_of_nonneg (by linarith [hε.1])]
  have hnorm : Matrix.l1VecNorm
      (stationaryFirstOrderCorrection isUnichain_errataBaseMatrix errataPerturbMatrix) = 2 := by
    rw [Matrix.l1VecNorm_def, stationaryFirstOrderCorrection_errata]
    norm_num [Fin.sum_univ_two]
  rw [hnorm]
  ring

/-- **Non-existence of a quadratic remainder bound for the negated first-order correction**: for
the strictly positive two-state chain `errataBaseMatrix` and zero-row-sum perturbation
`errataPerturbMatrix`, the negated vector `negPi1 := -stationaryFirstOrderCorrection hBase
errataPerturbMatrix` admits no constant `K : ℝ` and radius `δ > 0` bounding
`‖π^ε - (π^0 + ε • negPi1)‖₁ ≤ K * ε ^ 2` on `(0, min δ (1 / 2))`. -/
theorem not_exists_sq_bound_neg_stationaryFirstOrderCorrection :
    let hBase := isUnichain_errataBaseMatrix
    let negPi1 := -stationaryFirstOrderCorrection hBase errataPerturbMatrix
    ¬ ∃ (K : ℝ) (δ : ℝ), 0 < δ ∧
      ∀ (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) (min δ (1 / 2))),
        let hPε := (errataPerturbed_pos_stochastic_irreducible_unichain
          ⟨hε.1.le, hε.2.trans_le (min_le_right δ (1 / 2))⟩).2.2.2.2
        Matrix.l1VecNorm (hPε.stationary - (hBase.stationary + ε • negPi1)) ≤ K * ε ^ 2 := by
  dsimp only
  rintro ⟨K, δ, hδ, hbound⟩
  have hK1_pos : 0 < |K| + 1 := by positivity
  let m : ℝ := min (min δ (1 / 2)) (1 / (|K| + 1))
  have hm_pos : 0 < m := lt_min (lt_min hδ (by norm_num)) (div_pos zero_lt_one hK1_pos)
  let ε : ℝ := m / 2
  have hε_pos : 0 < ε := half_pos hm_pos
  have hε_lt_m : ε < m := half_lt_self hm_pos
  have hε_mem : ε ∈ Set.Ioo (0 : ℝ) (min δ (1 / 2)) :=
    ⟨hε_pos, hε_lt_m.trans_le (min_le_left _ _)⟩
  have hle := hbound ε hε_mem
  have hε_ico : ε ∈ Set.Ico (0 : ℝ) (1 / 2) :=
    ⟨hε_pos.le, hε_mem.2.trans_le (min_le_right δ (1 / 2))⟩
  rw [l1VecNorm_errata_neg_firstOrder_eq hε_ico] at hle
  have hε_inv : ε ≤ 1 / (|K| + 1) := hε_lt_m.le.trans (min_le_right _ _)
  have hKε_le_one : K * ε ≤ 1 := by
    calc K * ε
        ≤ (|K| + 1) * ε :=
          mul_le_mul_of_nonneg_right ((le_abs_self K).trans (le_add_of_nonneg_right zero_le_one))
            hε_pos.le
      _ ≤ (|K| + 1) * (1 / (|K| + 1)) := mul_le_mul_of_nonneg_left hε_inv hK1_pos.le
      _ = 1 := mul_one_div_cancel hK1_pos.ne'
  have hsq_le : K * ε ^ 2 ≤ ε := by
    calc K * ε ^ 2
        = (K * ε) * ε := by ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hKε_le_one hε_pos.le
      _ = ε := one_mul ε
  linarith

/-- The negated vector `-stationaryFirstOrderCorrection ...` is also not the derivative at `0` of
`perturbedStationary errataBaseMatrix errataPerturbMatrix`. -/
theorem not_hasDerivAt_perturbedStationary_neg_errata :
    ¬ HasDerivAt (perturbedStationary errataBaseMatrix errataPerturbMatrix)
        (-stationaryFirstOrderCorrection isUnichain_errataBaseMatrix errataPerturbMatrix) 0 := by
  intro hneg
  have hpos := hasDerivAt_perturbedStationary_of_pos isUnichain_errataBaseMatrix
    errataBaseMatrix_pos rowSum_errataPerturbMatrix
  have heq := hpos.unique hneg
  have h0 := congrFun heq 0
  rw [Pi.neg_apply, stationaryFirstOrderCorrection_errata] at h0
  norm_num at h0

end ErrataCounterexample

end Papers.arxiv_2510_23335
