module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Narahari
   Kasagatta Ramesh, Alireza Aghasi, "Delay-Tolerant Augmented-Consensus-based Distributed
   Directed Optimization", arXiv:2510.02889 (v1), https://arxiv.org/abs/2510.02889. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02889.AugmentedBlockMatrix
public import Papers.arxiv_2510_02889.GainMatrix
public import Papers.arxiv_2510_02889.NodewiseConvergence

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Counterexamples for Compiled Source Discrepancies in `arXiv:2510.02889v1`

Formal counterexamples on genuine carriers satisfying all standing assumptions of
`arXiv:2510.02889v1` (`elsarticle-delayopt_rev3_nocolor.tex`) for the six internal notation,
equivalence, and bound discrepancies recorded in `README.md#formalization-notes`:

1. **Gain matrix `G` entry `(3, 3)` (`\eqref{eq_G}` vs `\eqref{eq:characteristic_polynomial}` and
   `\eqref{eq_step3_final}`)**: on a `2`-agent column-stochastic network with stationary vector
   `(3/4, 1/4)` and `τ̄ = 0`, `y = 3/2 < 2 = y_`, so `σ + α c d ε l y` strictly underestimates
   the Step-III diagonal entry `σ + α c d ε l y_`.
2. **Contraction factor `η` missing step size `α` (Section 3 vs Lemma `lem_rhoG` and Lemma
   `lem_bubeck`)**: for `n = 2`, `τ̄ = 1`, `s = l = 1`,
   `max (1 - n(τ̄ + 1)l) (1 - n(τ̄ + 1)s) = -3`, whereas with step size `α = 1/8 < 1/(n(τ̄ + 1)l)`,
   `1 - α n(τ̄ + 1)s = 1/2 ∈ (0, 1)`.
3. **Perturbation vector `s_k` using unaugmented `‖x_k‖₂` instead of `‖x̂_k‖₂` (Section 3 vs
   Section `sec_conv`)**: when slot `0` vanishes (`projBlock0 x̂ = 0`) and delayed slot `1` is
   nonzero, `‖projBlock0 x̂‖₂ = 0 < 1/2 = ‖augSumAvg x̂‖₂`, refuting `‖x̄_{k-1}‖₂ ≤ ‖x_{k-1}‖₂` for
   unaugmented `x_{k-1}`.
4. **Spectral-radius delay exponent (Lemma `lem_nedic` proof vs Lemma `lem_rho_tau`)**: for
   `γ = 1/2 ∈ (0, 1)` and `τ̄ = 1`, `γ ^ (τ̄ + 1) = 1/4 < (1/2) ^ (1 / (τ̄ + 1))` and falls strictly
   below `Matrix.perronRoot` of the augmented `1 × 1` delay matrix for `A = (1/4)`.
5. **Non-equivalence of literal Algorithm 1 (`\eqref{eq_main_mat_x1}`–`\eqref{eq_main_mat_g1}`)
   and augmented form (`\eqref{eq_main_mat_x2}`–`\eqref{eq_main_mat_g2}`), and failure of literal
   Lemma 7 Eq. `\eqref{eq_xhk}`**: on a strongly connected `2`-agent network with `τ̄ = 1` and
   strongly convex `2`-smooth quadratics, for every `α > 0`, the observed slot-`0` iterates diverge
   at step `k = 3`, and `augSumAvg (dtacNodeAugX ... 2)` differs from
   `augSumAvg (dtacNodeAugX ... 1) - α • nodeAvgGrad g (projBlock0 (dtacNodeAugZ ... 1))`.
6. **Singularity of full augmented diagonal matrix `Y_k = diag(ŷ_k)` under heterogeneous delays
   (lines 312, 433, 807–808)**: on a strongly connected `2`-agent network with heterogeneous delays
   `τ 0 1 = 0, τ 1 0 = 1`, `Matrix.det (Matrix.diagonal (dtacAugY ... k)) = 0` for every `k : ℕ`
   and `Matrix.det (Matrix.diagonal (dtacAugYInf ...)) = 0`, whereas slot-`0` weights remain
   strictly positive (`0 < dtacAugY ... k (0, i)` and `0 < dtacAugYInf ... (0, i)`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2510_02889

@[expose] public section

noncomputable section

open Matrix

/-! ### 1. Gain matrix `G` entry `(3, 3)` (`y` vs `y_`) -/

section GainMatrixEntry

/-- Strictly positive column-stochastic `2 × 2` consensus matrix with stationary probability
vector `(3/4, 1/4)`. -/
def erratumConsensusMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i _ ↦ if i.1 = 0 then 3 / 4 else 1 / 4

/-- `erratumConsensusMatrix` is column-stochastic on `Fin 2`. -/
theorem erratumConsensusMatrix_mem_colStochastic :
    erratumConsensusMatrix ∈ Matrix.colStochastic ℝ (Fin 2) := by
  rw [Matrix.mem_colStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> simp [erratumConsensusMatrix]; norm_num
  · simp [erratumConsensusMatrix, Fin.sum_univ_two]; norm_num

/-- `![3 / 4, 1 / 4]` is the stationary probability vector of `erratumConsensusMatrix`. -/
theorem erratumConsensusMatrix_mulVec_stationary :
    erratumConsensusMatrix *ᵥ ![3 / 4, 1 / 4] = ![3 / 4, 1 / 4] := by
  ext i
  fin_cases i <;>
    simp [erratumConsensusMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    norm_num

/-- The zero-delay augmented matrix `augConsensusMatrix (τbar := 0) erratumConsensusMatrix 0` is
column-stochastic on `Fin 1 × Fin 2`. -/
theorem augConsensusMatrix_erratum_mem_colStochastic :
    augConsensusMatrix (τbar := 0) erratumConsensusMatrix (fun _ _ ↦ 0) ∈
      Matrix.colStochastic ℝ (Fin 1 × Fin 2) :=
  augConsensusMatrix_mem_colStochastic erratumConsensusMatrix_mem_colStochastic fun _ _ ↦ le_rfl

/-- Stationary scaling entries `y_∞ = 2 • π` on `Fin 1 × Fin 2` for `π = (3/4, 1/4)`. -/
def erratumStatDiag : Fin 1 × Fin 2 → ℝ :=
  fun a ↦ (2 : ℝ) * ![3 / 4, 1 / 4] a.2

/-- Upper bound `y = sup_i y_∞(i)` for `erratumStatDiag`. -/
def erratumSupY : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty erratumStatDiag

/-- Inverse upper bound `y_ = sup_i y_∞(i)⁻¹` for `erratumStatDiag`. -/
def erratumSupYInv : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun a ↦ (erratumStatDiag a)⁻¹

/-- Exact value `erratumSupY = 3 / 2`. -/
theorem erratumSupY_eq : erratumSupY = 3 / 2 := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun a _ ↦ ?_
    rcases a with ⟨r, i⟩
    fin_cases r; fin_cases i <;> simp [erratumStatDiag] <;> norm_num
  · have hle : erratumStatDiag ((0 : Fin 1), (0 : Fin 2)) ≤ erratumSupY :=
      Finset.le_sup' erratumStatDiag (Finset.mem_univ ((0 : Fin 1), (0 : Fin 2)))
    simp only [erratumStatDiag, Fin.isValue, Matrix.cons_val_zero] at hle
    linarith

/-- Exact value `erratumSupYInv = 2`. -/
theorem erratumSupYInv_eq : erratumSupYInv = 2 := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun a _ ↦ ?_
    rcases a with ⟨r, i⟩
    fin_cases r; fin_cases i <;> simp [erratumStatDiag] <;> norm_num
  · have hle : (erratumStatDiag ((0 : Fin 1), (1 : Fin 2)))⁻¹ ≤ erratumSupYInv :=
      Finset.le_sup' (fun a ↦ (erratumStatDiag a)⁻¹)
        (Finset.mem_univ ((0 : Fin 1), (1 : Fin 2)))
    simp only [erratumStatDiag, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hle
    linarith

/-- Strict separation `y < y_` for the non-uniform stationary distribution `(3/4, 1/4)`. -/
theorem erratumSupY_lt_erratumSupYInv : erratumSupY < erratumSupYInv := by
  rw [erratumSupY_eq, erratumSupYInv_eq]
  norm_num

/-- **Counterexample 1 (`\eqref{eq_G}` vs `\eqref{eq:characteristic_polynomial}` and
`\eqref{eq_step3_final}`)**: for any positive parameters `α, c, d, ε, l > 0`, the `(3, 3)`
formula `σ + α * c * d * ε * l * y` strictly underestimates `gainMatrixG ... 2 2`, which uses
`y_`. -/
theorem gainMatrixG_entry22_underestimates_step3 {σ α c d ε l η κ : ℝ}
    (hα : 0 < α) (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε) (hl : 0 < l) :
    σ + α * c * d * ε * l * erratumSupY <
      gainMatrixG σ α c d ε l erratumSupY erratumSupYInv η κ 2 2 := by
  rw [gainMatrixG_apply]
  norm_num [Fin.isValue]
  have hpos : 0 < α * c * d * ε * l := by positivity
  linarith [mul_lt_mul_of_pos_left erratumSupY_lt_erratumSupYInv hpos]

end GainMatrixEntry

/-! ### 2. Contraction factor `η` missing step size `α` -/

section ContractionFactorEta

/-- Unscaled contraction expression `max (1 - n(τ̄ + 1)l) (1 - n(τ̄ + 1)s)` written in Section 3. -/
def unscaledEta (n τbar : ℕ) (s l : ℝ) : ℝ :=
  max (1 - (n : ℝ) * ((τbar : ℝ) + 1) * l) (1 - (n : ℝ) * ((τbar : ℝ) + 1) * s)

/-- **Counterexample 2 (Section 3 vs Lemma `lem_rhoG` and Lemma `lem_bubeck`)**: for `n = 2`,
`τ̄ = 1`, and `s = l = 1`, the unscaled formula equals `-3 < 0` (violating nonnegativity of
`gainMatrixG`), whereas with admissible step size `α = 1/8 < 1/(n(τ̄ + 1)l) = 1/4`, the true
contraction factor equals `1/2 ∈ (0, 1)`. -/
theorem unscaledEta_neg_and_stepScaledEta_mem_Ioo (σ c d ε y y_ κ : ℝ) :
    let n : ℕ := 2
    let τbar : ℕ := 1
    let s : ℝ := 1
    let l : ℝ := 1
    let α : ℝ := 1 / 8
    unscaledEta n τbar s l = -3 ∧
      unscaledEta n τbar s l < 0 ∧
      0 < α ∧
      α < 1 / ((n : ℝ) * ((τbar : ℝ) + 1) * l) ∧
      max |1 - α * ((n : ℝ) * ((τbar : ℝ) + 1) * l)|
        |1 - α * ((n : ℝ) * ((τbar : ℝ) + 1) * s)| = 1 / 2 ∧
      (1 : ℝ) / 2 ∈ Set.Ioo (0 : ℝ) 1 ∧
      gainMatrixG σ α c d ε l y y_ (unscaledEta n τbar s l) κ 1 1 < 0 := by
  dsimp only
  have hunscaled : unscaledEta 2 1 1 1 = -3 := by
    simp only [unscaledEta]
    norm_num
  refine ⟨hunscaled, ?_, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · linarith
  · norm_num
  · exact ⟨by norm_num, by norm_num⟩
  · simp [gainMatrixG_apply, hunscaled]

end ContractionFactorEta

/-! ### 3. Perturbation vector `s_k` using unaugmented `‖x_k‖₂` instead of `‖x̂_k‖₂` -/

section AugmentedStateNorm

/-- Augmented iterate `x̂ : Fin 2 × Fin 2 → EuclideanSpace ℝ (Fin 1)` (`n = 2`, `τ̄ = 1`, `p = 1`)
whose non-delayed slot `0` vanishes while delayed slot `1` is nonzero at agent `0`. -/
def erratumAugIterate : Fin 2 × Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  fun a ↦ if a = (1, 0) then EuclideanSpace.single 0 1 else 0

/-- The unaugmented projection `projBlock0 erratumAugIterate` is identically zero. -/
@[simp]
theorem projBlock0_erratumAugIterate : projBlock0 erratumAugIterate = 0 := by
  ext i k
  fin_cases i
  all_goals simp [projBlock0_apply, erratumAugIterate]

/-- The unaugmented Euclidean norm `augEuclidNorm (projBlock0 erratumAugIterate)` is `0`. -/
theorem augEuclidNorm_projBlock0_erratumAugIterate :
    augEuclidNorm (projBlock0 erratumAugIterate) = 0 := by
  simp

/-- The consensus average `augSumAvg erratumAugIterate` has Euclidean norm `1 / 2`. -/
theorem norm_augSumAvg_erratumAugIterate :
    ‖augSumAvg erratumAugIterate‖ = 1 / 2 := by
  have hsum : (∑ a : Fin 2 × Fin 2, erratumAugIterate a) = EuclideanSpace.single 0 1 := by
    rw [Finset.sum_eq_single ((1 : Fin 2), (0 : Fin 2))]
    · simp [erratumAugIterate]
    · intro a _ ha
      simp [erratumAugIterate, ha]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [augSumAvg_def, hsum, norm_smul, PiLp.norm_single, Real.norm_eq_abs]
  norm_num

/-- The augmented Euclidean norm `augEuclidNorm erratumAugIterate` is `1`. -/
theorem augEuclidNorm_erratumAugIterate :
    augEuclidNorm erratumAugIterate = 1 := by
  rw [augEuclidNorm_def, Finset.sum_eq_single ((1 : Fin 2), (0 : Fin 2))]
  · simp [erratumAugIterate, PiLp.norm_single]
  · intro a _ ha
    simp [erratumAugIterate, ha]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- **Counterexample 3 (Section 3 vs Section `sec_conv` Step-II and Step-III)**: with `x_k = 0` in
slot `0` and nonzero delayed history in slot `1`, `‖projBlock0 x̂‖₂ = 0 < 1/2 = ‖augSumAvg x̂‖₂`
(and `< 1 = augEuclidNorm (fun _ ↦ augSumAvg x̂)`), refuting `‖x̄_{k-1}‖₂ ≤ ‖x_{k-1}‖₂` for
unaugmented `x_{k-1}`, while `‖x̄_{k-1}‖₂ ≤ ‖x̂_{k-1}‖₂` holds with the augmented norm. -/
theorem unaugmented_norm_lt_augSumAvg_norm :
    let xbar : Fin 2 × Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ augSumAvg erratumAugIterate
    augEuclidNorm (projBlock0 erratumAugIterate) < ‖augSumAvg erratumAugIterate‖ ∧
      augEuclidNorm (projBlock0 erratumAugIterate) < augEuclidNorm xbar ∧
      augEuclidNorm xbar ≤ augEuclidNorm erratumAugIterate := by
  intro xbar
  have hxbar_norm : augEuclidNorm xbar = 1 := by
    rw [augEuclidNorm_def]
    simp only [xbar, norm_augSumAvg_erratumAugIterate, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    rw [show (2 * 2 : ℕ) = (4 : ℕ) by norm_num, Nat.cast_ofNat,
      show (4 : ℝ) * (1 / 2) ^ 2 = 1 ^ 2 by norm_num, Real.sqrt_sq zero_le_one]
  rw [augEuclidNorm_projBlock0_erratumAugIterate, norm_augSumAvg_erratumAugIterate, hxbar_norm,
    augEuclidNorm_erratumAugIterate]
  exact ⟨by norm_num, by norm_num, le_rfl⟩

end AugmentedStateNorm

/-! ### 4. Spectral-radius delay exponent (`lem_nedic` proof vs `lem_rho_tau`) -/

section SpectralDelayExponent

/-- Scalar `1 × 1` nonnegative matrix `A = (1 / 4)` with spectral radius `1 / 4 < 1 / 2`. -/
def erratumScalarMatrix : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 1 / 4

/-- Uniform unit delay `τ ≡ 1` (`τ̄ = 1`) on `Fin 1`. -/
def erratumUnitDelay : Fin 1 → Fin 1 → ℕ :=
  fun _ _ ↦ 1

/-- Augmented `2 × 2` delay matrix `augConsensusMatrix (τbar := 1) erratumScalarMatrix 1`. -/
def erratumAugScalarMatrix : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ :=
  augConsensusMatrix (τbar := 1) erratumScalarMatrix erratumUnitDelay

/-- `Matrix.perronRoot erratumScalarMatrix = 1 / 4`. -/
theorem perronRoot_erratumScalarMatrix :
    Matrix.perronRoot erratumScalarMatrix = 1 / 4 := by
  have hnn : erratumScalarMatrix.IsEntrywiseNonneg := fun i j ↦ by
    simp [erratumScalarMatrix]
  have htri : erratumScalarMatrix.IsLowerTriangular := fun i j hij ↦ by
    fin_cases i; fin_cases j; exact False.elim (lt_irrefl _ hij)
  rw [Matrix.perronRoot_of_isLowerTriangular hnn htri]
  simp [erratumScalarMatrix]

/-- `1 / 2 ≤ Matrix.perronRoot erratumAugScalarMatrix` via the positive eigenvector `(2, 1)`. -/
theorem half_le_perronRoot_erratumAugScalarMatrix :
    (1 : ℝ) / 2 ≤ Matrix.perronRoot erratumAugScalarMatrix := by
  by_contra hlt
  push Not at hlt
  set M : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ :=
    ((1 : ℝ) / 2) • (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) - erratumAugScalarMatrix
  have hunit : IsUnit M := Matrix.isUnit_smul_one_sub_of_perronRoot_lt hlt
  let w : Fin 2 × Fin 1 → ℝ := fun a ↦ if a.1.1 = 0 then 2 else 1
  have hw_eq : M *ᵥ w = 0 := by
    ext a
    rcases a with ⟨r, i⟩
    fin_cases r <;>
      (fin_cases i;
        simp [M, erratumAugScalarMatrix, erratumScalarMatrix, erratumUnitDelay, w, Matrix.mulVec,
          dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two])
    norm_num
  have hw_zero : w = 0 := by
    have hmul := congrArg (fun v ↦ M⁻¹ *ᵥ v) hw_eq
    simpa [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)] using hmul
  have h2 : w ((0 : Fin 2), (0 : Fin 1)) = 2 := by simp [w]
  rw [hw_zero] at h2
  norm_num at h2

/-- **Counterexample 4 (Lemma `lem_nedic` proof vs Lemma `lem_rho_tau`)**: for `γ = 1/2 ∈ (0, 1)`
and `τ̄ = 1`, `γ ^ (τ̄ + 1) = 1/4 < (1/2) ^ (1 / (τ̄ + 1))` and `γ ^ (τ̄ + 1) < ρ(Ā)` for the
augmented matrix `Ā` of `A = (1/4)` (which satisfies `ρ(A) = 1/4 < γ`). -/
theorem delay_exponent_power_violates_spectral_bound :
    let γ : ℝ := 1 / 2
    let τbar : ℕ := 1
    γ ∈ Set.Ioo (0 : ℝ) 1 ∧
      Matrix.perronRoot erratumScalarMatrix < γ ∧
      γ ^ (τbar + 1) = 1 / 4 ∧
      γ ^ (τbar + 1) < ((1 : ℝ) / 2) ^ ((1 : ℝ) / ((τbar : ℝ) + 1)) ∧
      γ ^ (τbar + 1) < Matrix.perronRoot erratumAugScalarMatrix := by
  dsimp only
  have hpow : ((1 : ℝ) / 2) ^ (1 + 1) = 1 / 4 := by norm_num
  have hrpow : (1 : ℝ) / 4 < ((1 : ℝ) / 2) ^ ((1 : ℝ) / ((1 : ℝ) + 1)) := by
    have hsq : ((1 : ℝ) / 4) ^ (2 : ℕ) < (((1 : ℝ) / 2) ^ ((1 : ℝ) / ((1 : ℝ) + 1))) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast (((1 : ℝ) / 2) ^ ((1 : ℝ) / ((1 : ℝ) + 1))) 2,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) ((1 : ℝ) / ((1 : ℝ) + 1))]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, hpow, ?_, ?_⟩
  · rw [perronRoot_erratumScalarMatrix]
    norm_num
  · linarith
  · linarith [half_le_perronRoot_erratumAugScalarMatrix]

end SpectralDelayExponent

/-! ### 5. Literal Algorithm 1 vs augmented form and Lemma 7 (`\eqref{eq_xhk}`) -/

section NodewiseVsAugmented

open scoped InnerProductSpace

/-- Uniform `2 × 2` column-stochastic consensus matrix with all entries `1 / 2`. -/
def erratumUnifMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ _ ↦ 1 / 2

/-- Symmetric unit cross-delay map `τ i j = if i = j then 0 else 1`. -/
def erratumCrossDelay : Fin 2 → Fin 2 → ℕ :=
  fun i j ↦ if i = j then 0 else 1

/-- Two-agent quadratic targets `0` and `2` in `EuclideanSpace ℝ (Fin 1)`. -/
def erratumQuadTarget : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  fun i ↦ if i = 0 then 0 else WithLp.toLp 2 fun _ ↦ (2 : ℝ)

/-- Two-agent strongly convex `2`-smooth quadratic objectives `f_i(z) = ‖z - target i‖²`. -/
def erratumQuadObj : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun i z ↦ ‖z - erratumQuadTarget i‖ ^ 2

/-- Exact gradients `g_i(z) = 2 • (z - target i)` of `erratumQuadObj`. -/
def erratumQuadGrad : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun i z ↦ (2 : ℝ) • (z - erratumQuadTarget i)

/-- Standing-assumption witness: `erratumUnifMatrix` is irreducible and column-stochastic,
`erratumCrossDelay ≤ 1` with positive self-weights, and `erratumQuadObj` is `2`-strongly convex
and `2`-smooth with gradient `erratumQuadGrad`. -/
theorem erratumUnif_assumptions :
    erratumUnifMatrix ∈ Matrix.colStochastic ℝ (Fin 2) ∧
      erratumUnifMatrix.IsIrreducible ∧
      (∀ i j : Fin 2, erratumCrossDelay i j ≤ 1) ∧
      (∀ i : Fin 2, 0 < delayBlock erratumUnifMatrix erratumCrossDelay 0 i i) ∧
      (∀ i : Fin 2, StrongConvexOn Set.univ (2 : ℝ) (erratumQuadObj i)) ∧
      (∀ i : Fin 2, TauCeti.HasLipschitzGrad (2 : ℝ) (erratumQuadObj i) (erratumQuadGrad i)) := by
  have hC : erratumUnifMatrix ∈ Matrix.colStochastic ℝ (Fin 2) := by
    rw [Matrix.mem_colStochastic_iff_sum]
    refine ⟨fun i j ↦ by simp [erratumUnifMatrix], fun j ↦ ?_⟩
    simp [erratumUnifMatrix]
  have hC_irr : erratumUnifMatrix.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos hC.1]
    intro i j; refine ⟨1, zero_lt_one, ?_⟩; rw [pow_one]
    simp [erratumUnifMatrix]
  have hτ : ∀ i j : Fin 2, erratumCrossDelay i j ≤ 1 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [erratumCrossDelay]
  have hself : ∀ i : Fin 2, 0 < delayBlock erratumUnifMatrix erratumCrossDelay 0 i i := fun i ↦ by
    fin_cases i <;> simp [delayBlock_apply, erratumUnifMatrix, erratumCrossDelay]
  have hconv : ∀ i : Fin 2, StrongConvexOn Set.univ (2 : ℝ) (erratumQuadObj i) := fun i ↦ by
    rw [strongConvexOn_iff_convex]
    have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ erratumQuadObj i z - 2 / 2 * ‖z‖ ^ 2) =
        fun z ↦ (-2 : ℝ) * ⟪erratumQuadTarget i, z⟫_ℝ + ‖erratumQuadTarget i‖ ^ 2 := by
      ext z; dsimp only [erratumQuadObj]
      rw [norm_sub_sq_real, real_inner_comm z (erratumQuadTarget i)]; ring
    rw [heq]; refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, inner_add_right, inner_smul_right]
    nlinarith [sq_nonneg ‖erratumQuadTarget i‖]
  have hsmooth : ∀ i : Fin 2,
      TauCeti.HasLipschitzGrad (2 : ℝ) (erratumQuadObj i) (erratumQuadGrad i) := fun i ↦ by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨by norm_num, fun z ↦ ?_, fun x y ↦ ?_⟩
    · refine (((hasStrictFDerivAt_norm_sq (z - erratumQuadTarget i)).hasFDerivAt).comp z
        ((hasFDerivAt_id z).sub_const (erratumQuadTarget i))).congr_fderiv ?_
      ext v; simp [erratumQuadGrad, nsmul_eq_mul, smul_eq_mul]
    · have hsub : erratumQuadGrad i x - erratumQuadGrad i y = (2 : ℝ) • (x - y) := by
        dsimp only [erratumQuadGrad]; rw [← smul_sub]; congr 1; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num)]
  exact ⟨hC, hC_irr, hτ, hself, hconv, hsmooth⟩

private lemma erratumUnif_augMulVec_apply (w : Fin 2 × Fin 2 → EuclideanSpace ℝ (Fin 1))
    (r i : Fin 2) :
    (augMulVec (augConsensusMatrix (τbar := 1) erratumUnifMatrix erratumCrossDelay) w (r, i)).ofLp
      0 =
    if r = 0 then
      (1 / 2 : ℝ) * (w (0, i)).ofLp 0 + (w (1, i)).ofLp 0
    else
      (1 / 2 : ℝ) * (w (0, if i = 0 then 1 else 0)).ofLp 0 := by
  rw [augMulVec_apply_coord, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  fin_cases r <;> fin_cases i <;>
    simp [Fin.sum_univ_two, augConsensusMatrix_apply, delayBlock_apply,
      erratumUnifMatrix, erratumCrossDelay]

private lemma erratumUnif_mulVec_apply (v : Fin 2 × Fin 2 → ℝ) (r i : Fin 2) :
    (augConsensusMatrix (τbar := 1) erratumUnifMatrix erratumCrossDelay *ᵥ v) (r, i) =
    if r = 0 then
      (1 / 2 : ℝ) * v (0, i) + v (1, i)
    else
      (1 / 2 : ℝ) * v (0, if i = 0 then 1 else 0) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  fin_cases r <;> fin_cases i <;>
    simp [Fin.sum_univ_two, augConsensusMatrix_apply, delayBlock_apply,
      erratumUnifMatrix, erratumCrossDelay]

/-- **Counterexample 5 (Section 3, line 355 and Lemma 7 `\eqref{eq_xhk}`, line 684)**: on the
strongly connected `2`-agent delayed network `(erratumUnifMatrix, erratumCrossDelay)` with
`2`-strongly convex `2`-smooth quadratics `erratumQuadObj` and `x₀ = 0`, for every step size
`α ≠ 0`:
1. Literal nodewise Algorithm 1 (`dtacNodeAugX`) and the full augmented form (`dtacAugX`) disagree
   at step `k = 3` already on the observed nodewise slot-`0` primal state `projBlock0 ... 0` (and
   ratio estimate `z_{3,0}`), refuting the claimed equivalence on line 355.
2. Literal Lemma 7 Eq. `\eqref{eq_xhk}` (`x̄_{k+1} = x̄_k - α h_k`) fails for literal nodewise
   Algorithm 1 at `k = 1`. -/
theorem dtacNode_ne_dtacAug_and_lemma7_fails_nodewise {α : ℝ} (hα : α ≠ 0) :
    let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    projBlock0 (dtacNodeAugX (τbar := 1) erratumUnifMatrix erratumCrossDelay erratumQuadGrad x₀ α 3)
        0 ≠
      projBlock0 (dtacAugX (τbar := 1) erratumUnifMatrix erratumCrossDelay erratumQuadGrad x₀ α 3)
        0 ∧
    dtacNodeAugZ (τbar := 1) erratumUnifMatrix erratumCrossDelay erratumQuadGrad x₀ α 3 (0, 0) ≠
      dtacAugZ (τbar := 1) erratumUnifMatrix erratumCrossDelay erratumQuadGrad x₀ α 3 (0, 0) ∧
    augSumAvg (dtacNodeAugX (τbar := 1) erratumUnifMatrix erratumCrossDelay erratumQuadGrad x₀ α 2)
      ≠ augSumAvg
          (dtacNodeAugX (τbar := 1) erratumUnifMatrix erratumCrossDelay erratumQuadGrad x₀ α 1) -
        α • nodeAvgGrad erratumQuadGrad
          (projBlock0
            (dtacNodeAugZ (τbar := 1) erratumUnifMatrix erratumCrossDelay erratumQuadGrad x₀ α 1))
    := by
  intro x₀
  set C := erratumUnifMatrix
  set τ := erratumCrossDelay
  set g := erratumQuadGrad
  have hg_eval : ∀ (i : Fin 2) (v : EuclideanSpace ℝ (Fin 1)),
      (g i v).ofLp 0 = if i = 0 then 2 * v.ofLp 0 else 2 * (v.ofLp 0 - 2) := fun i v ↦ by
    fin_cases i <;> simp [g, erratumQuadGrad, erratumQuadTarget]
  -- Step 0 values
  have hx0_a : ∀ r i, (dtacAugX (τbar := 1) C τ g x₀ α 0 (r, i)).ofLp 0 = 0 := fun r i ↦ by
    rw [dtacAugX_zero]; fin_cases r <;> simp [x₀]
  have hy0 : ∀ r i, dtacAugY (τbar := 1) C τ g x₀ α 0 (r, i) = if r = 0 then 1 else 0 :=
    fun r i ↦ by rw [dtacAugY_zero]; fin_cases r <;> simp
  have hg0_a : ∀ r i, (dtacAugG (τbar := 1) C τ g x₀ α 0 (r, i)).ofLp 0 =
      if r = 0 then (if i = 0 then 0 else -4) else 0 := fun r i ↦ by
    rw [dtacAugG_zero]; fin_cases r <;> fin_cases i <;> simp [hg_eval, x₀]; norm_num
  -- Step 1 values
  have hy1 : ∀ r i, dtacAugY (τbar := 1) C τ g x₀ α 1 (r, i) = 1 / 2 := fun r i ↦ by
    rw [dtacAugY_succ, erratumUnif_mulVec_apply]; fin_cases r <;> fin_cases i <;> simp [hy0]
  have hx1_n : ∀ r i, (dtacNodeAugX (τbar := 1) C τ g x₀ α 1 (r, i)).ofLp 0 =
      if r = 0 then (if i = 0 then 0 else 4 * α) else 0 := fun r i ↦ by
    rw [dtacNodeAugX_succ, Pi.sub_apply, PiLp.sub_apply, erratumUnif_augMulVec_apply]
    fin_cases r <;> fin_cases i <;> simp [hg_eval, x₀]; ring
  have hx1_a : ∀ r i, (dtacAugX (τbar := 1) C τ g x₀ α 1 (r, i)).ofLp 0 =
      if r = 0 then (if i = 0 then 0 else 4 * α) else 0 := fun r i ↦ by
    rw [dtacAugX_succ, Pi.sub_apply, PiLp.sub_apply, erratumUnif_augMulVec_apply]
    fin_cases r <;> fin_cases i <;> simp [hx0_a, hg0_a]; ring
  have hz1_n : ∀ i, (dtacNodeAugZ (τbar := 1) C τ g x₀ α 1 (0, i)).ofLp 0 =
      if i = 0 then 0 else 8 * α := fun i ↦ by
    rw [dtacNodeAugZ_apply, dtacNodeAugY_eq_dtacAugY, PiLp.smul_apply, smul_eq_mul, hy1, hx1_n]
    fin_cases i <;> simp; ring
  have hg1_n : ∀ r i, (dtacNodeAugG (τbar := 1) C τ g x₀ α 1 (r, i)).ofLp 0 =
      if r = 0 then (if i = 0 then 0 else 16 * α - 2)
      else (if i = 0 then -2 else 0) := fun r i ↦ by
    rw [dtacNodeAugG_succ, Pi.add_apply, PiLp.add_apply, erratumUnif_augMulVec_apply]
    have hz0_n : ∀ j, (dtacNodeAugZ (τbar := 1) C τ g x₀ α 0 (0, j)).ofLp 0 = 0 := fun j ↦ by
      rw [dtacNodeAugZ_apply, dtacNodeAugY_eq_dtacAugY, PiLp.smul_apply, smul_eq_mul, hy0]
      simp [x₀]
    fin_cases r <;> fin_cases i <;> simp [hg_eval, hz1_n, hz0_n, x₀]; ring
  have hg1_a : ∀ r i, (dtacAugG (τbar := 1) C τ g x₀ α 1 (r, i)).ofLp 0 =
      if r = 0 then (if i = 0 then 0 else 16 * α - 2)
      else (if i = 0 then -2 else 0) := fun r i ↦ by
    have hstep : dtacAugG (τbar := 1) C τ g x₀ α 1 =
        augMulVec (augConsensusMatrix (τbar := 1) C τ) (dtacAugG (τbar := 1) C τ g x₀ α 0) +
        injBlock0 (τbar := 1) fun j ↦
          g j (dtacAugZ (τbar := 1) C τ g x₀ α 1 (0, j)) -
            g j (dtacAugZ (τbar := 1) C τ g x₀ α 0 (0, j)) :=
      congrArg DtacState.g (dtacAugOrbit_succ C τ g x₀ α 0)
    have hz0_a : ∀ j, (dtacAugZ (τbar := 1) C τ g x₀ α 0 (0, j)).ofLp 0 = 0 := fun j ↦ by
      rw [dtacAugZ_apply, PiLp.smul_apply, smul_eq_mul, hy0, hx0_a]; simp
    have hz1_a : ∀ j, (dtacAugZ (τbar := 1) C τ g x₀ α 1 (0, j)).ofLp 0 =
        if j = 0 then 0 else 8 * α := fun j ↦ by
      rw [dtacAugZ_apply, PiLp.smul_apply, smul_eq_mul, hy1, hx1_a]; fin_cases j <;> simp; ring
    rw [hstep, Pi.add_apply, PiLp.add_apply, erratumUnif_augMulVec_apply]
    fin_cases r <;> fin_cases i <;> simp [hg0_a, hg_eval, hz1_a, hz0_a] <;> ring
  -- Step 2 values
  have hy2 : ∀ r i, dtacAugY (τbar := 1) C τ g x₀ α 2 (r, i) =
      if r = 0 then 3 / 4 else 1 / 4 := fun r i ↦ by
    rw [dtacAugY_succ, erratumUnif_mulVec_apply]; fin_cases r <;> fin_cases i <;> simp [hy1] <;>
      norm_num
  have hx2_n : ∀ r i, (dtacNodeAugX (τbar := 1) C τ g x₀ α 2 (r, i)).ofLp 0 =
      if r = 0 then (if i = 0 then 0 else 4 * α - 16 * α ^ 2)
      else (if i = 0 then 2 * α else 0) := fun r i ↦ by
    rw [dtacNodeAugX_succ, Pi.sub_apply, PiLp.sub_apply, erratumUnif_augMulVec_apply]
    fin_cases r <;> fin_cases i <;> simp [hx1_n, projBlock0_apply, hg1_n] <;> ring
  have hx2_a : ∀ r i, (dtacAugX (τbar := 1) C τ g x₀ α 2 (r, i)).ofLp 0 =
      if r = 0 then (if i = 0 then 0 else 4 * α - 16 * α ^ 2)
      else (if i = 0 then 4 * α else 0) := fun r i ↦ by
    rw [dtacAugX_succ, Pi.sub_apply, PiLp.sub_apply, erratumUnif_augMulVec_apply]
    fin_cases r <;> fin_cases i <;> simp [hx1_a, hg1_a] <;> ring
  have hg2_00_eq : (dtacNodeAugG (τbar := 1) C τ g x₀ α 2 (0, 0)).ofLp 0 =
      (dtacAugG (τbar := 1) C τ g x₀ α 2 (0, 0)).ofLp 0 := by
    have hz2_n : (dtacNodeAugZ (τbar := 1) C τ g x₀ α 2 (0, 0)).ofLp 0 = 0 := by
      rw [dtacNodeAugZ_apply, dtacNodeAugY_eq_dtacAugY, PiLp.smul_apply, smul_eq_mul, hx2_n]; simp
    have hz2_a : (dtacAugZ (τbar := 1) C τ g x₀ α 2 (0, 0)).ofLp 0 = 0 := by
      rw [dtacAugZ_apply, PiLp.smul_apply, smul_eq_mul, hx2_a]; simp
    have hz1_a : (dtacAugZ (τbar := 1) C τ g x₀ α 1 (0, 0)).ofLp 0 = 0 := by
      rw [dtacAugZ_apply, PiLp.smul_apply, smul_eq_mul, hx1_a]; simp
    have hstep_a : dtacAugG (τbar := 1) C τ g x₀ α 2 =
        augMulVec (augConsensusMatrix (τbar := 1) C τ) (dtacAugG (τbar := 1) C τ g x₀ α 1) +
        injBlock0 (τbar := 1) fun j ↦
          g j (dtacAugZ (τbar := 1) C τ g x₀ α 2 (0, j)) -
            g j (dtacAugZ (τbar := 1) C τ g x₀ α 1 (0, j)) :=
      congrArg DtacState.g (dtacAugOrbit_succ C τ g x₀ α 1)
    rw [dtacNodeAugG_succ, hstep_a, Pi.add_apply, Pi.add_apply, PiLp.add_apply, PiLp.add_apply,
      erratumUnif_augMulVec_apply, erratumUnif_augMulVec_apply]
    simp [hg1_n, hg1_a, hg_eval, hz2_n, hz2_a, hz1_n, hz1_a]
  -- Step 3 slot-0 comparison at agent 0
  have hy3_00 : dtacAugY (τbar := 1) C τ g x₀ α 3 (0, 0) = 5 / 8 := by
    rw [dtacAugY_succ, erratumUnif_mulVec_apply]; simp [hy2]; norm_num
  have hx3_diff : (dtacAugX (τbar := 1) C τ g x₀ α 3 (0, 0)).ofLp 0 -
      (dtacNodeAugX (τbar := 1) C τ g x₀ α 3 (0, 0)).ofLp 0 = 2 * α := by
    rw [dtacAugX_succ, dtacNodeAugX_succ, Pi.sub_apply, Pi.sub_apply, PiLp.sub_apply,
      PiLp.sub_apply, erratumUnif_augMulVec_apply, erratumUnif_augMulVec_apply]
    simp [hx2_a, hx2_n, projBlock0_apply, hg2_00_eq]; ring
  have hneq_x : projBlock0 (dtacNodeAugX (τbar := 1) C τ g x₀ α 3) 0 ≠
      projBlock0 (dtacAugX (τbar := 1) C τ g x₀ α 3) 0 := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) heq
    rw [projBlock0_apply, projBlock0_apply] at h0
    rw [h0, sub_self] at hx3_diff
    exact hα (by linarith)
  have hneq_z : dtacNodeAugZ (τbar := 1) C τ g x₀ α 3 (0, 0) ≠
      dtacAugZ (τbar := 1) C τ g x₀ α 3 (0, 0) := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) heq
    rw [dtacNodeAugZ_apply, dtacNodeAugY_eq_dtacAugY, dtacAugZ_apply, PiLp.smul_apply,
      PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hy3_00] at h0
    have hxeq : (dtacNodeAugX (τbar := 1) C τ g x₀ α 3 (0, 0)).ofLp 0 =
        (dtacAugX (τbar := 1) C τ g x₀ α 3 (0, 0)).ofLp 0 := by linarith
    rw [hxeq, sub_self] at hx3_diff
    exact hα (by linarith)
  -- Failure of Lemma 7 eq_xhk at k = 1 for literal nodewise Algorithm 1
  have hneq_lem7 : augSumAvg (dtacNodeAugX (τbar := 1) C τ g x₀ α 2) ≠
      augSumAvg (dtacNodeAugX (τbar := 1) C τ g x₀ α 1) -
        α • nodeAvgGrad g (projBlock0 (dtacNodeAugZ (τbar := 1) C τ g x₀ α 1)) := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) heq
    rw [augSumAvg_def, augSumAvg_def, nodeAvgGrad_def] at h0
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
      Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, PiLp.add_apply, projBlock0_apply,
      Nat.cast_ofNat] at h0
    have h200 : (dtacNodeAugX (τbar := 1) C τ g x₀ α 2 (0, 0)).ofLp 0 = 0 := by simp [hx2_n]
    have h201 : (dtacNodeAugX (τbar := 1) C τ g x₀ α 2 (0, 1)).ofLp 0 = 4 * α - 16 * α ^ 2 := by
      simp [hx2_n]
    have h210 : (dtacNodeAugX (τbar := 1) C τ g x₀ α 2 (1, 0)).ofLp 0 = 2 * α := by simp [hx2_n]
    have h211 : (dtacNodeAugX (τbar := 1) C τ g x₀ α 2 (1, 1)).ofLp 0 = 0 := by simp [hx2_n]
    have h100 : (dtacNodeAugX (τbar := 1) C τ g x₀ α 1 (0, 0)).ofLp 0 = 0 := by simp [hx1_n]
    have h101 : (dtacNodeAugX (τbar := 1) C τ g x₀ α 1 (0, 1)).ofLp 0 = 4 * α := by simp [hx1_n]
    have h110 : (dtacNodeAugX (τbar := 1) C τ g x₀ α 1 (1, 0)).ofLp 0 = 0 := by simp [hx1_n]
    have h111 : (dtacNodeAugX (τbar := 1) C τ g x₀ α 1 (1, 1)).ofLp 0 = 0 := by simp [hx1_n]
    have hgz0 : (g 0 (dtacNodeAugZ (τbar := 1) C τ g x₀ α 1 (0, 0))).ofLp 0 = 0 := by
      rw [hg_eval, hz1_n]; simp
    have hgz1 : (g 1 (dtacNodeAugZ (τbar := 1) C τ g x₀ α 1 (0, 1))).ofLp 0 = 16 * α - 4 := by
      rw [hg_eval, hz1_n]; simp; ring
    simp only [Fin.isValue, Fin.succ_zero_eq_one, h200, h201, h210, h211, h100, h101, h110, h111,
      hgz0, hgz1] at h0
    exact hα (by linarith)
  exact ⟨hneq_x, hneq_z, hneq_lem7⟩

end NodewiseVsAugmented

/-! ### 6. Singularity of full augmented `Y_k = diag(ŷ_k)` under heterogeneous delays -/

section AugmentedDiagYSingularity

/-- Heterogeneous delay map on `Fin 2`: `τ 0 1 = 0`, `τ 1 0 = 1`, and zero self-delays. -/
def erratumHeteroDelay : Fin 2 → Fin 2 → ℕ :=
  fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0

/-- **Counterexample 6 (Section 3, lines 312 and 433; Section 4, lines 807–808)**: on the strongly
connected `2`-agent column-stochastic network `erratumUnifMatrix` with heterogeneous delays
`erratumHeteroDelay` (`τ 0 1 = 0, τ 1 0 = 1, τ 0 0 = τ 1 1 = 0`, `τbar = 1`), the full augmented
diagonal matrix `Matrix.diagonal (dtacAugY ... k)` is singular (`det = 0`) for every `k : ℕ`, and
its stationary limit `Matrix.diagonal (dtacAugYInf ...)` is likewise singular (`det = 0`), because
the delayed buffer coordinate `(1, 0)` vanishes identically. By contrast, all slot-`0` weights
remain strictly positive for every `k : ℕ` and in the stationary limit. -/
theorem augDiagY_det_eq_zero_of_heterogeneous_delay
    (g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (x₀ : Fin 2 → EuclideanSpace ℝ (Fin 1)) (α : ℝ) :
    erratumUnifMatrix ∈ Matrix.colStochastic ℝ (Fin 2) ∧
      erratumUnifMatrix.IsIrreducible ∧
      (∀ i j : Fin 2, erratumHeteroDelay i j ≤ 1) ∧
      (∀ i : Fin 2, 0 < delayBlock erratumUnifMatrix erratumHeteroDelay 0 i i) ∧
      (∀ k : ℕ, Matrix.det (Matrix.diagonal
        (dtacAugY (τbar := 1) erratumUnifMatrix erratumHeteroDelay g x₀ α k)) = 0) ∧
      Matrix.det (Matrix.diagonal
        (dtacAugYInf erratumUnifMatrix erratumHeteroDelay 1)) = 0 ∧
      (∀ (k : ℕ) (i : Fin 2),
        0 < dtacAugY (τbar := 1) erratumUnifMatrix erratumHeteroDelay g x₀ α k (0, i)) ∧
      (∀ i : Fin 2,
        0 < dtacAugYInf erratumUnifMatrix erratumHeteroDelay 1 (0, i)) := by
  have ⟨hC, hC_irr, _, _, _, _⟩ := erratumUnif_assumptions
  have hτ : ∀ i j : Fin 2, erratumHeteroDelay i j ≤ 1 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [erratumHeteroDelay]
  have hself : ∀ i : Fin 2, 0 < delayBlock erratumUnifMatrix erratumHeteroDelay 0 i i := fun i ↦ by
    fin_cases i <;> simp [delayBlock_apply, erratumUnifMatrix, erratumHeteroDelay]
  have hrow10 : ∀ b : Fin 2 × Fin 2,
      augConsensusMatrix (τbar := 1) erratumUnifMatrix erratumHeteroDelay (1, 0) b = 0 := by
    intro ⟨r, j⟩
    fin_cases r <;> fin_cases j <;>
      simp [augConsensusMatrix_apply, delayBlock_apply, erratumUnifMatrix, erratumHeteroDelay]
  have hy10_zero : ∀ k : ℕ,
      dtacAugY (τbar := 1) erratumUnifMatrix erratumHeteroDelay g x₀ α k (1, 0) = 0 := by
    intro k; cases k with
    | zero => rw [dtacAugY_zero]; simp
    | succ k =>
      rw [dtacAugY_succ, Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun b _ ↦ by rw [hrow10 b, zero_mul]
  have hdet_k : ∀ k : ℕ, Matrix.det (Matrix.diagonal
      (dtacAugY (τbar := 1) erratumUnifMatrix erratumHeteroDelay g x₀ α k)) = 0 := fun k ↦ by
    rw [Matrix.det_diagonal]
    exact Finset.prod_eq_zero (Finset.mem_univ ((1 : Fin 2), (0 : Fin 2))) (hy10_zero k)
  have hyinf10_zero :
      dtacAugYInf erratumUnifMatrix erratumHeteroDelay 1 (1, 0) = 0 := by
    have hfix := congrFun (dtacAugYInf_mulVec_eq hC hC_irr hτ) ((1 : Fin 2), (0 : Fin 2))
    rw [← hfix, Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_zero fun b _ ↦ by rw [hrow10 b, zero_mul]
  have hdet_inf : Matrix.det (Matrix.diagonal
      (dtacAugYInf erratumUnifMatrix erratumHeteroDelay 1)) = 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_eq_zero (Finset.mem_univ ((1 : Fin 2), (0 : Fin 2))) hyinf10_zero
  have hslot0_k : ∀ (k : ℕ) (i : Fin 2),
      0 < dtacAugY (τbar := 1) erratumUnifMatrix erratumHeteroDelay g x₀ α k (0, i) :=
    dtacAugY_slot0_pos hC hself g x₀ α
  have hslot0_inf : ∀ i : Fin 2,
      0 < dtacAugYInf erratumUnifMatrix erratumHeteroDelay 1 (0, i) := fun i ↦ by
    rw [dtacAugYInf_def, Pi.smul_apply, smul_eq_mul]
    exact mul_pos (by norm_num)
      ((augStationaryVec_pos_iff_mem hC hC_irr hτ (0, i)).mpr
        (zero_mem_essentialClass erratumUnifMatrix erratumHeteroDelay 1 i))
  exact ⟨hC, hC_irr, hτ, hself, hdet_k, hdet_inf, hslot0_k, hslot0_inf⟩

end AugmentedDiagYSingularity

end

end

end Papers.arxiv_2510_02889
