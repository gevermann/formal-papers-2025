module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis F. Abanto-Leon, Setareh Maghsudi,
   "Hierarchical Functionality Prioritization in Multicast ISAC: Optimal Admission Control and
   Discrete-Phase Beamforming", arXiv:2501.00201 (v1), https://arxiv.org/abs/2501.00201v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00201.SystemModel
public import PaperLib.Optimization.IntegerProgramming.UnitCommitment.MatrixSum
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MILP Reformulation of Joint Multicast ISAC Admission Control and Beamforming

Exact mixed-integer linear programming (MILP) reformulation of the nonconvex discrete-phase
multicast ISAC problem `\mathcal{P}` via rank-one matrix lifting (`\mathcal{P}'`), binary
one-hot phase selection, Hermitian upper-triangular reduction, continuous `[0, 1]` outer-product
relaxation, and placeholder elimination of `\mathbf{W}` (`\mathcal{P}''`).

## Main declarations

- **Rank-one lifted formulation (`\mathcal{P}'`)**: `ConstraintC6`, `ConstraintC3Trace`,
  `ConstraintC5Trace`, `trace_mul_rankOne`, `trace_commChannelMatrix_rankOne`,
  `trace_normTargetResponseMatrix_rankOne`, `IsFeasiblePPrime`, `IsOptimalPPrime`,
  `isFeasiblePPrime_iff_constraintC6_and_isFeasibleP`, `isFeasibleP_iff_isFeasiblePPrime_rankOne`,
  `isOptimalP_iff_isOptimalPPrime_rankOne`.
- **One-hot discrete-phase encoding (`D_1`–`D_3`)**: `ConstraintD1`, `ConstraintD2`,
  `ConstraintD3`, `existsUnique_index_of_isBinaryVec_sum_one`, `proposition1`.
- **Entrywise rank-one representation (`E_1`)**: `ConstraintE1`, `proposition2`.
- **Upper-triangular Hermitian reduction (`F_1`–`F_3`)**: `constellationOuterMatrix`,
  `upperTriIndices`, `ConstraintF1`, `ConstraintF2`, `ConstraintF3`,
  `trace_constellationOuterMatrix_mul_outer`, `proposition3`.
- **Outer-product variable substitution (`G_1`–`G_3`)**: `ConstraintG1`, `ConstraintG2`,
  `ConstraintG3`, `proposition4`.
- **Simplex outer-product linearization (`H_1`–`H_2`)**: `simplex_outer_product_eq_iff`,
  `isBinaryMatrix_of_simplex_marginals`, `ConstraintH1`, `ConstraintH2`, `proposition5`.
- **MILP reformulation (`\mathcal{P}''`), placeholder elimination, and complexity**:
  `IsFeasiblePDP`, `IsOptimalPDP`, `matrixWOfY`, `constraintF2_F3_G2_iff_eq_matrixWOfY`,
  `matrixWOfY_zero_add`, `matrixWOfY_zero_smul`, `exists_isFeasibleP_iff_exists_isFeasiblePDP`,
  `exists_isFeasiblePPrime_iff_exists_isFeasiblePDP`, `isOptimalP_iff_exists_isOptimalPDP`,
  `exists_isOptimalP_iff_exists_isOptimalPDP`, `isOptimalPDP_implies_isOptimalP`,
  `exists_isOptimalPDP`, `exhaustiveSearchComplexity`, `exhaustiveSearchComplexity_eq`,
  `card_searchSpace_eq`.
- **Benchmark witness and sharpness counterexamples**: `exists_isOptimalPDP_benchmark_witness`,
  `not_proposition5_without_nonneg`, `not_proposition3_without_constraintD1`,
  `not_proposition3_without_constraintD2`.

## Source correspondence

Corresponds to Section III (`sections/proposed-approach.tex`) of `arXiv:2501.00201v1`:
- `\label{sec:proposed-approach}`: rank-one lifted problem `\mathcal{P}'` via `\mathrm{C}_6`,
  MILP `\mathcal{P}''`, placeholder elimination of `\mathbf{W}`, and exhaustive-search complexity.
- `\label{thm:proposition-1}` through `\label{thm:proposition-5}`: exact equivalence chain from
  `\mathcal{P}` and `\mathcal{P}'` to `\mathcal{P}''`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_00201

open scoped Matrix
open PaperLib

/-! ### Rank-one matrix lifting and lifted problem `\mathcal{P}'` -/

section RankOneLifting

/-- Rank-one outer-product constraint `W = w w^H` linking the lifted matrix `W` to the
beamforming vector `w`. -/
def ConstraintC6 {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (w : Fin N → ℂ) : Prop :=
  W = Matrix.of fun i j ↦ w i * star (w j)

lemma constraintC6_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (w : Fin N → ℂ) :
    ConstraintC6 W w = (W = Matrix.of fun i j ↦ w i * star (w j)) := rfl

@[simp, grind =]
lemma constraintC6_iff {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (w : Fin N → ℂ) :
    ConstraintC6 W w ↔ W = Matrix.of fun i j ↦ w i * star (w j) :=
  Iff.rfl

/-- Trace-form communication SNR constraint `μ u * Γ_th ≤ Re(Tr(H̃_u W))` for all users
`u : Fin U`. -/
def ConstraintC3Trace {N U : ℕ} (h : Fin U → Fin N → ℂ) (σComSq Γth : ℝ)
    (W : Matrix (Fin N) (Fin N) ℂ) (μ : Fin U → ℝ) : Prop :=
  ∀ u : Fin U, μ u * Γth ≤ (Matrix.trace (commChannelMatrix (h u) σComSq * W)).re

lemma constraintC3Trace_def {N U : ℕ} (h : Fin U → Fin N → ℂ) (σComSq Γth : ℝ)
    (W : Matrix (Fin N) (Fin N) ℂ) (μ : Fin U → ℝ) :
    ConstraintC3Trace h σComSq Γth W μ =
      ∀ u : Fin U, μ u * Γth ≤ (Matrix.trace (commChannelMatrix (h u) σComSq * W)).re := rfl

@[simp, grind =]
lemma constraintC3Trace_iff {N U : ℕ} (h : Fin U → Fin N → ℂ) (σComSq Γth : ℝ)
    (W : Matrix (Fin N) (Fin N) ℂ) (μ : Fin U → ℝ) :
    ConstraintC3Trace h σComSq Γth W μ ↔
      ∀ u : Fin U, μ u * Γth ≤ (Matrix.trace (commChannelMatrix (h u) σComSq * W)).re :=
  Iff.rfl

/-- Trace-form worst-case sensing SNR constraint `τ ≤ Re(Tr(G̃(θ) W))` across all `θ ∈ Θ`. -/
def ConstraintC5Trace {N : ℕ} (α σSenSq : ℝ) (Θ : Set ℝ)
    (W : Matrix (Fin N) (Fin N) ℂ) (τ : ℝ) : Prop :=
  ∀ θ ∈ Θ, τ ≤ (Matrix.trace (normTargetResponseMatrix N α σSenSq θ * W)).re

lemma constraintC5Trace_def {N : ℕ} (α σSenSq : ℝ) (Θ : Set ℝ)
    (W : Matrix (Fin N) (Fin N) ℂ) (τ : ℝ) :
    ConstraintC5Trace α σSenSq Θ W τ =
      ∀ θ ∈ Θ, τ ≤ (Matrix.trace (normTargetResponseMatrix N α σSenSq θ * W)).re := rfl

@[simp, grind =]
lemma constraintC5Trace_iff {N : ℕ} (α σSenSq : ℝ) (Θ : Set ℝ)
    (W : Matrix (Fin N) (Fin N) ℂ) (τ : ℝ) :
    ConstraintC5Trace α σSenSq Θ W τ ↔
      ∀ θ ∈ Θ, τ ≤ (Matrix.trace (normTargetResponseMatrix N α σSenSq θ * W)).re :=
  Iff.rfl

/-- Trace identity `Tr(A (w w^H)) = w^H A w` for any `N × N` complex matrix `A` and vector `w`. -/
theorem trace_mul_rankOne {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (w : Fin N → ℂ) :
    Matrix.trace (A * Matrix.of fun i j ↦ w i * star (w j)) = star w ⬝ᵥ (A *ᵥ w) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Trace identity for the normalized user channel matrix on rank-one outer products:
`Tr(H̃_u (w w^H)) = commSNR h w σ_com^2`. -/
theorem trace_commChannelMatrix_rankOne {N : ℕ} (h : Fin N → ℂ) (σComSq : ℝ) (w : Fin N → ℂ) :
    Matrix.trace (commChannelMatrix h σComSq * Matrix.of fun i j ↦ w i * star (w j)) =
      (commSNR h w σComSq : ℂ) := by
  rw [trace_mul_rankOne]
  exact Complex.ext (commSNR_def h w σComSq).symm (commSNR_im_eq_zero h w σComSq)

/-- Trace identity for the normalized target response matrix on rank-one outer products:
`Tr(G̃(θ) (w w^H)) = sensingSNR α σ_sen^2 θ w`. -/
theorem trace_normTargetResponseMatrix_rankOne {N : ℕ} (α σSenSq θ : ℝ) (w : Fin N → ℂ) :
    Matrix.trace
        (normTargetResponseMatrix N α σSenSq θ * Matrix.of fun i j ↦ w i * star (w j)) =
      (sensingSNR α σSenSq θ w : ℂ) := by
  rw [trace_mul_rankOne]
  exact Complex.ext (sensingSNR_def α σSenSq θ w).symm (sensingSNR_im_eq_zero α σSenSq θ w)

/-- Feasibility of `(W, w, μ, τ)` for the rank-one lifted multicast ISAC problem `\mathcal{P}'`
subject to `C_1`–`C_6`. -/
def IsFeasiblePPrime {N U L : ℕ} (Ptx : ℝ) (φ : Fin L → ℝ) (h : Fin U → Fin N → ℂ)
    (σComSq Γth α σSenSq : ℝ) (Θ : Set ℝ)
    (W : Matrix (Fin N) (Fin N) ℂ) (w : Fin N → ℂ) (μ : Fin U → ℝ) (τ : ℝ) : Prop :=
  ConstraintC1 (phaseMagnitude Ptx N) φ w ∧
  ConstraintC2 μ ∧
  ConstraintC3Trace h σComSq Γth W μ ∧
  ConstraintC4 τ ∧
  ConstraintC5Trace α σSenSq Θ W τ ∧
  ConstraintC6 W w

lemma isFeasiblePPrime_def {N U L : ℕ} (Ptx : ℝ) (φ : Fin L → ℝ) (h : Fin U → Fin N → ℂ)
    (σComSq Γth α σSenSq : ℝ) (Θ : Set ℝ)
    (W : Matrix (Fin N) (Fin N) ℂ) (w : Fin N → ℂ) (μ : Fin U → ℝ) (τ : ℝ) :
    IsFeasiblePPrime Ptx φ h σComSq Γth α σSenSq Θ W w μ τ =
      (ConstraintC1 (phaseMagnitude Ptx N) φ w ∧
      ConstraintC2 μ ∧
      ConstraintC3Trace h σComSq Γth W μ ∧
      ConstraintC4 τ ∧
      ConstraintC5Trace α σSenSq Θ W τ ∧
      ConstraintC6 W w) := rfl

@[simp, grind =]
lemma isFeasiblePPrime_iff {N U L : ℕ} (Ptx : ℝ) (φ : Fin L → ℝ) (h : Fin U → Fin N → ℂ)
    (σComSq Γth α σSenSq : ℝ) (Θ : Set ℝ)
    (W : Matrix (Fin N) (Fin N) ℂ) (w : Fin N → ℂ) (μ : Fin U → ℝ) (τ : ℝ) :
    IsFeasiblePPrime Ptx φ h σComSq Γth α σSenSq Θ W w μ τ ↔
      ConstraintC1 (phaseMagnitude Ptx N) φ w ∧
      ConstraintC2 μ ∧
      ConstraintC3Trace h σComSq Γth W μ ∧
      ConstraintC4 τ ∧
      ConstraintC5Trace α σSenSq Θ W τ ∧
      ConstraintC6 W w :=
  Iff.rfl

/-- Global optimality of `(W, w, μ, τ)` for the rank-one lifted problem `\mathcal{P}'`. -/
def IsOptimalPPrime {N U L : ℕ} (Ptx : ℝ) (φ : Fin L → ℝ) (h : Fin U → Fin N → ℂ)
    (σComSq Γth α σSenSq : ℝ) (Θ : Set ℝ) (ρCom ρSen : ℝ)
    (W : Matrix (Fin N) (Fin N) ℂ) (w : Fin N → ℂ) (μ : Fin U → ℝ) (τ : ℝ) : Prop :=
  IsFeasiblePPrime Ptx φ h σComSq Γth α σSenSq Θ W w μ τ ∧
  ∀ W' w' μ' τ', IsFeasiblePPrime Ptx φ h σComSq Γth α σSenSq Θ W' w' μ' τ' →
    tradeoffObj ρCom ρSen μ' τ' ≤ tradeoffObj ρCom ρSen μ τ

lemma isOptimalPPrime_def {N U L : ℕ} (Ptx : ℝ) (φ : Fin L → ℝ) (h : Fin U → Fin N → ℂ)
    (σComSq Γth α σSenSq : ℝ) (Θ : Set ℝ) (ρCom ρSen : ℝ)
    (W : Matrix (Fin N) (Fin N) ℂ) (w : Fin N → ℂ) (μ : Fin U → ℝ) (τ : ℝ) :
    IsOptimalPPrime Ptx φ h σComSq Γth α σSenSq Θ ρCom ρSen W w μ τ =
      (IsFeasiblePPrime Ptx φ h σComSq Γth α σSenSq Θ W w μ τ ∧
      ∀ W' w' μ' τ', IsFeasiblePPrime Ptx φ h σComSq Γth α σSenSq Θ W' w' μ' τ' →
        tradeoffObj ρCom ρSen μ' τ' ≤ tradeoffObj ρCom ρSen μ τ) := rfl

@[simp, grind =]
lemma isOptimalPPrime_iff {N U L : ℕ} (Ptx : ℝ) (φ : Fin L → ℝ) (h : Fin U → Fin N → ℂ)
    (σComSq Γth α σSenSq : ℝ) (Θ : Set ℝ) (ρCom ρSen : ℝ)
    (W : Matrix (Fin N) (Fin N) ℂ) (w : Fin N → ℂ) (μ : Fin U → ℝ) (τ : ℝ) :
    IsOptimalPPrime Ptx φ h σComSq Γth α σSenSq Θ ρCom ρSen W w μ τ ↔
      IsFeasiblePPrime Ptx φ h σComSq Γth α σSenSq Θ W w μ τ ∧
      ∀ W' w' μ' τ', IsFeasiblePPrime Ptx φ h σComSq Γth α σSenSq Θ W' w' μ' τ' →
        tradeoffObj ρCom ρSen μ' τ' ≤ tradeoffObj ρCom ρSen μ τ :=
  Iff.rfl

/-- Feasibility in the rank-one lifted problem `\mathcal{P}'` is equivalent to `W = w w^H`
together with feasibility of `(w, μ, τ)` in `\mathcal{P}`. -/
theorem isFeasiblePPrime_iff_constraintC6_and_isFeasibleP {N U L : ℕ}
    (Ptx : ℝ) (φ : Fin L → ℝ) (h : Fin U → Fin N → ℂ)
    (σComSq Γth α σSenSq : ℝ) (Θ : Set ℝ)
    (W : Matrix (Fin N) (Fin N) ℂ) (w : Fin N → ℂ) (μ : Fin U → ℝ) (τ : ℝ) :
    IsFeasiblePPrime Ptx φ h σComSq Γth α σSenSq Θ W w μ τ ↔
      ConstraintC6 W w ∧ IsFeasibleP Ptx φ h σComSq Γth α σSenSq Θ w μ τ := by
  rw [isFeasiblePPrime_iff, isFeasibleP_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    rw [constraintC6_iff] at h6
    refine ⟨h6, h1, h2, ?_, h4, ?_⟩
    · rw [constraintC3_iff]
      intro u
      have hu := (constraintC3Trace_iff h σComSq Γth W μ).mp h3 u
      rwa [h6, trace_commChannelMatrix_rankOne, Complex.ofReal_re] at hu
    · rw [constraintC5_iff]
      intro θ hθ
      have hθ' := (constraintC5Trace_iff α σSenSq Θ W τ).mp h5 θ hθ
      rwa [h6, trace_normTargetResponseMatrix_rankOne, Complex.ofReal_re] at hθ'
  · rintro ⟨h6, h1, h2, h3, h4, h5⟩
    rw [constraintC6_iff] at h6
    refine ⟨h1, h2, ?_, h4, ?_, h6⟩
    · rw [constraintC3Trace_iff]
      intro u
      have hu := (constraintC3_iff h σComSq Γth w μ).mp h3 u
      rwa [h6, trace_commChannelMatrix_rankOne, Complex.ofReal_re]
    · rw [constraintC5Trace_iff]
      intro θ hθ
      have hθ' := (constraintC5_iff α σSenSq Θ w τ).mp h5 θ hθ
      rwa [h6, trace_normTargetResponseMatrix_rankOne, Complex.ofReal_re]

/-- A triple `(w, μ, τ)` is feasible in `\mathcal{P}` if and only if `(w w^H, w, μ, τ)` is
feasible in `\mathcal{P}'`. -/
theorem isFeasibleP_iff_isFeasiblePPrime_rankOne {N U L : ℕ}
    (Ptx : ℝ) (φ : Fin L → ℝ) (h : Fin U → Fin N → ℂ)
    (σComSq Γth α σSenSq : ℝ) (Θ : Set ℝ)
    (w : Fin N → ℂ) (μ : Fin U → ℝ) (τ : ℝ) :
    IsFeasibleP Ptx φ h σComSq Γth α σSenSq Θ w μ τ ↔
      IsFeasiblePPrime Ptx φ h σComSq Γth α σSenSq Θ
        (Matrix.of fun i j ↦ w i * star (w j)) w μ τ := by
  rw [isFeasiblePPrime_iff_constraintC6_and_isFeasibleP]
  simp only [constraintC6_iff, true_and]

/-- A triple `(w, μ, τ)` is globally optimal in `\mathcal{P}` if and only if
`(w w^H, w, μ, τ)` is globally optimal in `\mathcal{P}'`. -/
theorem isOptimalP_iff_isOptimalPPrime_rankOne {N U L : ℕ}
    (Ptx : ℝ) (φ : Fin L → ℝ) (h : Fin U → Fin N → ℂ)
    (σComSq Γth α σSenSq : ℝ) (Θ : Set ℝ) (ρCom ρSen : ℝ)
    (w : Fin N → ℂ) (μ : Fin U → ℝ) (τ : ℝ) :
    IsOptimalP Ptx φ h σComSq Γth α σSenSq Θ ρCom ρSen w μ τ ↔
      IsOptimalPPrime Ptx φ h σComSq Γth α σSenSq Θ ρCom ρSen
        (Matrix.of fun i j ↦ w i * star (w j)) w μ τ := by
  rw [isOptimalP_iff, isOptimalPPrime_iff, ← isFeasibleP_iff_isFeasiblePPrime_rankOne]
  refine and_congr_right fun _ ↦ ⟨fun hOpt W' w' μ' τ' hFeas' ↦ ?_, fun hOpt w' μ' τ' hFeas' ↦ ?_⟩
  · exact hOpt w' μ' τ' ((isFeasiblePPrime_iff_constraintC6_and_isFeasibleP
      Ptx φ h σComSq Γth α σSenSq Θ W' w' μ' τ').mp hFeas').2
  · exact hOpt _ w' μ' τ' ((isFeasibleP_iff_isFeasiblePPrime_rankOne
      Ptx φ h σComSq Γth α σSenSq Θ w' μ' τ').mp hFeas')

end RankOneLifting

/-! ### Binary one-hot phase selection (`D_1`, `D_2`, `D_3`) and entrywise lifting (`E_1`) -/

section OneHotAndEntrywise

/-- Binary phase-selection constraint `X n l ∈ {0, 1}` for every antenna `n` and phase index
`l`. -/
def ConstraintD1 {N L : ℕ} (X : Fin N → Fin L → ℝ) : Prop :=
  ∀ n : Fin N, Optimization.IsBinaryVec (X n)

lemma constraintD1_def {N L : ℕ} (X : Fin N → Fin L → ℝ) :
    ConstraintD1 X = ∀ n : Fin N, Optimization.IsBinaryVec (X n) := rfl

@[simp, grind =]
lemma constraintD1_iff {N L : ℕ} (X : Fin N → Fin L → ℝ) :
    ConstraintD1 X ↔ ∀ n : Fin N, ∀ l : Fin L, X n l = 0 ∨ X n l = 1 := by
  rw [constraintD1_def]
  simp only [Optimization.isBinaryVec_iff, Optimization.isBinary_iff]

/-- Single-phase-per-antenna simplex constraint `∑ l, X n l = 1` for every antenna `n`. -/
def ConstraintD2 {N L : ℕ} (X : Fin N → Fin L → ℝ) : Prop :=
  ∀ n : Fin N, ∑ l : Fin L, X n l = 1

lemma constraintD2_def {N L : ℕ} (X : Fin N → Fin L → ℝ) :
    ConstraintD2 X = ∀ n : Fin N, ∑ l : Fin L, X n l = 1 := rfl

@[simp, grind =]
lemma constraintD2_iff {N L : ℕ} (X : Fin N → Fin L → ℝ) :
    ConstraintD2 X ↔ ∀ n : Fin N, ∑ l : Fin L, X n l = 1 :=
  Iff.rfl

/-- Linear phase-selection representation `w n = ∑ l, s l * X n l` for every antenna `n`. -/
def ConstraintD3 {N L : ℕ} (s : Fin L → ℂ) (w : Fin N → ℂ) (X : Fin N → Fin L → ℝ) : Prop :=
  ∀ n : Fin N, w n = ∑ l : Fin L, s l * (X n l : ℂ)

lemma constraintD3_def {N L : ℕ} (s : Fin L → ℂ) (w : Fin N → ℂ) (X : Fin N → Fin L → ℝ) :
    ConstraintD3 s w X = ∀ n : Fin N, w n = ∑ l : Fin L, s l * (X n l : ℂ) := rfl

@[simp, grind =]
lemma constraintD3_iff {N L : ℕ} (s : Fin L → ℂ) (w : Fin N → ℂ) (X : Fin N → Fin L → ℝ) :
    ConstraintD3 s w X ↔ ∀ n : Fin N, w n = ∑ l : Fin L, s l * (X n l : ℂ) :=
  Iff.rfl

/-- Any binary vector summing to `1` over a finite index type has a unique coordinate equal to
`1`, with all other coordinates equal to `0`. -/
theorem existsUnique_index_of_isBinaryVec_sum_one {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hx : Optimization.IsBinaryVec x) (hsum : ∑ i : ι, x i = 1) :
    ∃! i₀ : ι, x i₀ = 1 ∧ ∀ i ≠ i₀, x i = 0 := by
  classical
  have hex : ∃ i₀ : ι, x i₀ = 1 := by
    by_contra! hne
    have hzero : ∀ i : ι, x i = 0 := fun i ↦
      ((Optimization.isBinaryVec_iff.mp hx) i).resolve_right (hne i)
    have hsum0 : ∑ i : ι, x i = 0 := Finset.sum_eq_zero fun i _ ↦ hzero i
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  have hother : ∀ i ≠ i₀, x i = 0 := by
    intro i hi
    have hsplit : x i₀ + ∑ j ∈ Finset.univ.erase i₀, x j = 1 := by
      rw [Finset.add_sum_erase Finset.univ x (Finset.mem_univ i₀)]
      exact hsum
    have herase0 : ∑ j ∈ Finset.univ.erase i₀, x j = 0 := by linarith
    have hnonneg : ∀ j ∈ Finset.univ.erase i₀, 0 ≤ x j := fun j _ ↦
      (Optimization.isBinaryVec_iff.mp hx j).nonneg
    exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp herase0 i
      (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
  refine ⟨i₀, ⟨hi₀, hother⟩, fun i₁ ⟨hi₁, _⟩ ↦ ?_⟩
  by_contra hne
  have := hother i₁ hne
  linarith

/-- Equivalence between the discrete constant-modulus constraint `C_1` and the binary one-hot
phase encoding `D_1`, `D_2`, `D_3`. -/
theorem proposition1 {N L : ℕ} (δ : ℝ) (φ : Fin L → ℝ) (w : Fin N → ℂ) :
    ConstraintC1 δ φ w ↔
      ∃ X : Fin N → Fin L → ℝ,
        ConstraintD1 X ∧ ConstraintD2 X ∧ ConstraintD3 (constellationVec δ φ) w X := by
  classical
  constructor
  · intro hw
    rw [constraintC1_iff] at hw
    let idx : Fin N → Fin L := fun n ↦ Classical.choose (hw n)
    have hidx : ∀ n : Fin N, constellationVec δ φ (idx n) = w n :=
      fun n ↦ Classical.choose_spec (hw n)
    refine ⟨fun n l ↦ if l = idx n then 1 else 0, ?_, ?_, ?_⟩
    · rw [constraintD1_iff]
      intro n l
      by_cases hl : l = idx n <;> simp [hl]
    · rw [constraintD2_iff]
      intro n
      simp
    · rw [constraintD3_iff]
      intro n
      symm
      rw [Finset.sum_eq_single (idx n)]
      · simp only [↓reduceIte, Complex.ofReal_one, mul_one, hidx n]
      · intro l _ hl
        simp [hl]
      · intro hmem
        exact absurd (Finset.mem_univ (idx n)) hmem
  · rintro ⟨X, hD1, hD2, hD3⟩
    rw [constraintC1_iff]
    intro n
    have hBin : Optimization.IsBinaryVec (X n) := fun l ↦ (constraintD1_iff X).mp hD1 n l
    have hSum : ∑ l : Fin L, X n l = 1 := (constraintD2_iff X).mp hD2 n
    obtain ⟨l₀, ⟨hl₀, hother⟩, _⟩ := existsUnique_index_of_isBinaryVec_sum_one hBin hSum
    refine ⟨l₀, ?_⟩
    rw [(constraintD3_iff (constellationVec δ φ) w X).mp hD3 n]
    symm
    rw [Finset.sum_eq_single l₀]
    · rw [hl₀, Complex.ofReal_one, mul_one]
    · intro l _ hl
      rw [hother l hl, Complex.ofReal_zero, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ l₀) hmem

/-- Entrywise rank-one constraint `W n m = w n * star (w m)` for all `n, m : Fin N`. -/
def ConstraintE1 {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (w : Fin N → ℂ) : Prop :=
  ∀ n m : Fin N, W n m = w n * star (w m)

lemma constraintE1_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (w : Fin N → ℂ) :
    ConstraintE1 W w = ∀ n m : Fin N, W n m = w n * star (w m) := rfl

@[simp, grind =]
lemma constraintE1_iff {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (w : Fin N → ℂ) :
    ConstraintE1 W w ↔ ∀ n m : Fin N, W n m = w n * star (w m) :=
  Iff.rfl

/-- Equivalence between matrix rank-one equality `C_6` and entrywise rank-one equality `E_1`. -/
theorem proposition2 {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (w : Fin N → ℂ) :
    ConstraintC6 W w ↔ ConstraintE1 W w := by
  constructor
  · intro h n m
    rw [(constraintC6_iff W w).mp h, Matrix.of_apply]
  · intro h
    rw [constraintC6_iff]
    ext n m
    exact (constraintE1_iff W w).mp h n m

end OneHotAndEntrywise

/-! ### Hermitian upper-triangular reduction (`F_1`, `F_2`, `F_3`) -/

section UpperTriangularReduction

/-- Constellation outer-product matrix `S = s^* s^T` with `(l, i)`-entry `star (s l) * s i`. -/
def constellationOuterMatrix {L : ℕ} (s : Fin L → ℂ) : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.of fun l i ↦ star (s l) * s i

lemma constellationOuterMatrix_def {L : ℕ} (s : Fin L → ℂ) :
    constellationOuterMatrix s = Matrix.of fun l i ↦ star (s l) * s i := rfl

@[simp, grind =]
lemma constellationOuterMatrix_apply {L : ℕ} (s : Fin L → ℂ) (l i : Fin L) :
    constellationOuterMatrix s l i = star (s l) * s i := rfl

/-- Strict upper-triangular column index set `{m : Fin N | n < m}` for row `n`. -/
def upperTriIndices (N : ℕ) (n : Fin N) : Set (Fin N) :=
  {m : Fin N | n < m}

lemma upperTriIndices_def (N : ℕ) (n : Fin N) :
    upperTriIndices N n = {m : Fin N | n < m} := rfl

@[simp, grind =]
lemma mem_upperTriIndices_iff (N : ℕ) (n m : Fin N) :
    m ∈ upperTriIndices N n ↔ n < m :=
  Iff.rfl

/-- Strict upper-triangular trace representation `W n m = Tr(S (x_n x_m^T))` for `n < m`. -/
def ConstraintF1 {N L : ℕ} (S : Matrix (Fin L) (Fin L) ℂ)
    (W : Matrix (Fin N) (Fin N) ℂ) (X : Fin N → Fin L → ℝ) : Prop :=
  ∀ n : Fin N, ∀ m ∈ upperTriIndices N n,
    W n m = Matrix.trace (S * Matrix.of fun l i ↦ (X n l : ℂ) * (X m i : ℂ))

lemma constraintF1_def {N L : ℕ} (S : Matrix (Fin L) (Fin L) ℂ)
    (W : Matrix (Fin N) (Fin N) ℂ) (X : Fin N → Fin L → ℝ) :
    ConstraintF1 S W X =
      ∀ n : Fin N, ∀ m ∈ upperTriIndices N n,
        W n m = Matrix.trace (S * Matrix.of fun l i ↦ (X n l : ℂ) * (X m i : ℂ)) := rfl

@[simp, grind =]
lemma constraintF1_iff {N L : ℕ} (S : Matrix (Fin L) (Fin L) ℂ)
    (W : Matrix (Fin N) (Fin N) ℂ) (X : Fin N → Fin L → ℝ) :
    ConstraintF1 S W X ↔
      ∀ n : Fin N, ∀ m ∈ upperTriIndices N n,
        W n m = Matrix.trace (S * Matrix.of fun l i ↦ (X n l : ℂ) * (X m i : ℂ)) :=
  Iff.rfl

/-- Hermitian conjugate-symmetry constraint `W m n = star (W n m)` for strict upper-triangular
pairs `n < m`. -/
def ConstraintF2 {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ n : Fin N, ∀ m ∈ upperTriIndices N n, W m n = star (W n m)

lemma constraintF2_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) :
    ConstraintF2 W = ∀ n : Fin N, ∀ m ∈ upperTriIndices N n, W m n = star (W n m) := rfl

@[simp, grind =]
lemma constraintF2_iff {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) :
    ConstraintF2 W ↔ ∀ n : Fin N, ∀ m ∈ upperTriIndices N n, W m n = star (W n m) :=
  Iff.rfl

/-- Constant-modulus diagonal constraint `W n n = δ^2` for all antennas `n`. -/
def ConstraintF3 {N : ℕ} (δ : ℝ) (W : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ n : Fin N, W n n = ((δ ^ 2 : ℝ) : ℂ)

lemma constraintF3_def {N : ℕ} (δ : ℝ) (W : Matrix (Fin N) (Fin N) ℂ) :
    ConstraintF3 δ W = ∀ n : Fin N, W n n = ((δ ^ 2 : ℝ) : ℂ) := rfl

@[simp, grind =]
lemma constraintF3_iff {N : ℕ} (δ : ℝ) (W : Matrix (Fin N) (Fin N) ℂ) :
    ConstraintF3 δ W ↔ ∀ n : Fin N, W n n = ((δ ^ 2 : ℝ) : ℂ) :=
  Iff.rfl

/-- Trace identity `Tr((s^* s^T) (x z^T)) = (∑ l, s l * x l) * star (∑ i, s i * z i)` for real
vectors `x, z : Fin L → ℝ`. -/
theorem trace_constellationOuterMatrix_mul_outer {L : ℕ} (s : Fin L → ℂ) (x z : Fin L → ℝ) :
    Matrix.trace (constellationOuterMatrix s * Matrix.of fun l i ↦ (x l : ℂ) * (z i : ℂ)) =
      (∑ l : Fin L, s l * (x l : ℂ)) * star (∑ i : Fin L, s i * (z i : ℂ)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, constellationOuterMatrix_apply,
    Matrix.of_apply, star_sum, star_mul, Complex.star_def, Complex.conj_ofReal,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma oneHot_constellation_mul_conj {L : ℕ} (δ : ℝ) (φ : Fin L → ℝ)
    {x : Fin L → ℝ} (hxBin : Optimization.IsBinaryVec x) (hxSum : ∑ l : Fin L, x l = 1) :
    (∑ l : Fin L, constellationVec δ φ l * (x l : ℂ)) *
        star (∑ i : Fin L, constellationVec δ φ i * (x i : ℂ)) =
      ((δ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨l₀, ⟨hl₀, hother⟩, _⟩ := existsUnique_index_of_isBinaryVec_sum_one hxBin hxSum
  have hsum : (∑ l : Fin L, constellationVec δ φ l * (x l : ℂ)) = constellationVec δ φ l₀ := by
    rw [Finset.sum_eq_single l₀]
    · rw [hl₀, Complex.ofReal_one, mul_one]
    · intro l _ hl
      rw [hother l hl, Complex.ofReal_zero, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ l₀) hmem
  rw [hsum, mul_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    normSq_constellationVec]

/-- Under the binary simplex constraints `D_1` and `D_2`, eliminating `w` from `D_3` and `E_1`
is equivalent to the upper-triangular trace, Hermitian symmetry, and diagonal constraints
`F_1`, `F_2`, `F_3`. -/
theorem proposition3 {N L : ℕ} (δ : ℝ) (φ : Fin L → ℝ)
    (W : Matrix (Fin N) (Fin N) ℂ) (X : Fin N → Fin L → ℝ)
    (hD1 : ConstraintD1 X) (hD2 : ConstraintD2 X) :
    (∃ w : Fin N → ℂ, ConstraintD3 (constellationVec δ φ) w X ∧ ConstraintE1 W w) ↔
      (ConstraintF1 (constellationOuterMatrix (constellationVec δ φ)) W X ∧
        ConstraintF2 W ∧ ConstraintF3 δ W) := by
  let s := constellationVec δ φ
  let w₀ : Fin N → ℂ := fun n ↦ ∑ l : Fin L, s l * (X n l : ℂ)
  have hBin : ∀ n : Fin N, Optimization.IsBinaryVec (X n) :=
    fun n l ↦ (constraintD1_iff X).mp hD1 n l
  have hSum : ∀ n : Fin N, ∑ l : Fin L, X n l = 1 := (constraintD2_iff X).mp hD2
  constructor
  · rintro ⟨w, hD3, hE1⟩
    have hw : w = w₀ := funext ((constraintD3_iff s w X).mp hD3)
    subst hw
    have hEntry : ∀ n m : Fin N, W n m = w₀ n * star (w₀ m) := (constraintE1_iff W w₀).mp hE1
    refine ⟨?_, ?_, ?_⟩
    · rw [constraintF1_iff]
      intro n m _
      rw [hEntry n m, trace_constellationOuterMatrix_mul_outer]
    · rw [constraintF2_iff]
      intro n m _
      rw [hEntry m n, hEntry n m, star_mul, star_star]
    · rw [constraintF3_iff]
      intro n
      rw [hEntry n n]
      exact oneHot_constellation_mul_conj δ φ (hBin n) (hSum n)
  · rintro ⟨hF1, hF2, hF3⟩
    refine ⟨w₀, (constraintD3_iff s w₀ X).mpr fun _ ↦ rfl, (constraintE1_iff W w₀).mpr ?_⟩
    intro n m
    rcases lt_trichotomy n m with hlt | rfl | hgt
    · rw [(constraintF1_iff (constellationOuterMatrix s) W X).mp hF1 n m hlt,
        trace_constellationOuterMatrix_mul_outer]
    · rw [(constraintF3_iff δ W).mp hF3 n]
      exact (oneHot_constellation_mul_conj δ φ (hBin n) (hSum n)).symm
    · rw [(constraintF2_iff W).mp hF2 m n hgt,
        (constraintF1_iff (constellationOuterMatrix s) W X).mp hF1 m n hgt,
        trace_constellationOuterMatrix_mul_outer, star_mul, star_star]

end UpperTriangularReduction

/-! ### Outer-product substitution (`G_1`, `G_2`, `G_3`) and simplex linearization (`H_1`, `H_2`) -/

section OuterProductAndSimplexLinearization

/-- Outer-product substitution `Y n m = x_n x_m^T` for strict upper-triangular pairs `n < m`. -/
def ConstraintG1 {N L : ℕ} (Y : Fin N → Fin N → Matrix (Fin L) (Fin L) ℝ)
    (X : Fin N → Fin L → ℝ) : Prop :=
  ∀ n : Fin N, ∀ m ∈ upperTriIndices N n,
    Y n m = Matrix.of fun l i ↦ X n l * X m i

lemma constraintG1_def {N L : ℕ} (Y : Fin N → Fin N → Matrix (Fin L) (Fin L) ℝ)
    (X : Fin N → Fin L → ℝ) :
    ConstraintG1 Y X =
      ∀ n : Fin N, ∀ m ∈ upperTriIndices N n,
        Y n m = Matrix.of fun l i ↦ X n l * X m i := rfl

@[simp, grind =]
lemma constraintG1_iff {N L : ℕ} (Y : Fin N → Fin N → Matrix (Fin L) (Fin L) ℝ)
    (X : Fin N → Fin L → ℝ) :
    ConstraintG1 Y X ↔
      ∀ n : Fin N, ∀ m ∈ upperTriIndices N n,
        Y n m = Matrix.of fun l i ↦ X n l * X m i :=
  Iff.rfl

/-- Linear trace coupling `W n m = Tr(S Y_{n,m})` for strict upper-triangular pairs `n < m`. -/
def ConstraintG2 {N L : ℕ} (S : Matrix (Fin L) (Fin L) ℂ)
    (W : Matrix (Fin N) (Fin N) ℂ) (Y : Fin N → Fin N → Matrix (Fin L) (Fin L) ℝ) : Prop :=
  ∀ n : Fin N, ∀ m ∈ upperTriIndices N n,
    W n m = Matrix.trace (S * Matrix.of fun l i ↦ (Y n m l i : ℂ))

lemma constraintG2_def {N L : ℕ} (S : Matrix (Fin L) (Fin L) ℂ)
    (W : Matrix (Fin N) (Fin N) ℂ) (Y : Fin N → Fin N → Matrix (Fin L) (Fin L) ℝ) :
    ConstraintG2 S W Y =
      ∀ n : Fin N, ∀ m ∈ upperTriIndices N n,
        W n m = Matrix.trace (S * Matrix.of fun l i ↦ (Y n m l i : ℂ)) := rfl

@[simp, grind =]
lemma constraintG2_iff {N L : ℕ} (S : Matrix (Fin L) (Fin L) ℂ)
    (W : Matrix (Fin N) (Fin N) ℂ) (Y : Fin N → Fin N → Matrix (Fin L) (Fin L) ℝ) :
    ConstraintG2 S W Y ↔
      ∀ n : Fin N, ∀ m ∈ upperTriIndices N n,
        W n m = Matrix.trace (S * Matrix.of fun l i ↦ (Y n m l i : ℂ)) :=
  Iff.rfl

/-- Unit-interval relaxation constraint `Y_{n,m} ∈ [0, 1]^{L × L}` for strict upper-triangular
pairs `n < m`. -/
def ConstraintG3 {N L : ℕ} (Y : Fin N → Fin N → Matrix (Fin L) (Fin L) ℝ) : Prop :=
  ∀ n : Fin N, ∀ m ∈ upperTriIndices N n, UnitCommitment.IsUnitBoxMatrix (Y n m)

lemma constraintG3_def {N L : ℕ} (Y : Fin N → Fin N → Matrix (Fin L) (Fin L) ℝ) :
    ConstraintG3 Y =
      ∀ n : Fin N, ∀ m ∈ upperTriIndices N n, UnitCommitment.IsUnitBoxMatrix (Y n m) := rfl

@[simp, grind =]
lemma constraintG3_iff {N L : ℕ} (Y : Fin N → Fin N → Matrix (Fin L) (Fin L) ℝ) :
    ConstraintG3 Y ↔
      ∀ n : Fin N, ∀ m ∈ upperTriIndices N n, UnitCommitment.IsUnitBoxMatrix (Y n m) :=
  Iff.rfl

private lemma matrixOfComplex_outer_eq {L : ℕ} (u v : Fin L → ℝ) :
    (Matrix.of fun l i ↦ ((Matrix.of (fun r c ↦ u r * v c) l i : ℝ) : ℂ)) =
      Matrix.of fun l i ↦ (u l : ℂ) * (v i : ℂ) := by
  ext l i
  simp only [Matrix.of_apply, Complex.ofReal_mul]

/-- Under binary constraint `D_1`, `F_1` is equivalent to the existence of auxiliary matrices `Y`
satisfying `G_1`, `G_2`, and `G_3`. -/
theorem proposition4 {N L : ℕ} (S : Matrix (Fin L) (Fin L) ℂ)
    (W : Matrix (Fin N) (Fin N) ℂ) (X : Fin N → Fin L → ℝ)
    (hD1 : ConstraintD1 X) :
    ConstraintF1 S W X ↔
      ∃ Y : Fin N → Fin N → Matrix (Fin L) (Fin L) ℝ,
        ConstraintG1 Y X ∧ ConstraintG2 S W Y ∧ ConstraintG3 Y := by
  constructor
  · intro hF1
    refine ⟨fun n m ↦ Matrix.of fun l i ↦ X n l * X m i, ?_, ?_, ?_⟩
    · rw [constraintG1_iff]
      intro _ _ _
      rfl
    · rw [constraintG2_iff]
      intro n m hm
      rw [(constraintF1_iff S W X).mp hF1 n m hm, matrixOfComplex_outer_eq]
    · rw [constraintG3_iff]
      intro n m _
      rw [UnitCommitment.isUnitBoxMatrix_iff]
      intro l i
      have hnl : Optimization.IsBinary (X n l) := (constraintD1_iff X).mp hD1 n l
      have hmi : Optimization.IsBinary (X m i) := (constraintD1_iff X).mp hD1 m i
      exact (hnl.mul hmi).mem_Icc
  · rintro ⟨Y, hG1, hG2, _⟩
    rw [constraintF1_iff]
    intro n m hm
    rw [(constraintG2_iff S W Y).mp hG2 n m hm, (constraintG1_iff Y X).mp hG1 n m hm,
      matrixOfComplex_outer_eq]

private lemma simplex_outer_product_eq_iff_of_nonneg {α β : Type*} [Fintype α] [Fintype β]
    {x : α → ℝ} {z : β → ℝ} {Y : Matrix α β ℝ}
    (hxBin : Optimization.IsBinaryVec x) (hxSum : ∑ a : α, x a = 1)
    (hzBin : Optimization.IsBinaryVec z) (hzSum : ∑ b : β, z b = 1)
    (hYNonneg : ∀ a b, 0 ≤ Y a b) :
    ((∀ b : β, ∑ a : α, Y a b = z b) ∧ (∀ a : α, ∑ b : β, Y a b = x a)) ↔
      Y = Matrix.of fun a b ↦ x a * z b := by
  classical
  constructor
  · rintro ⟨hCol, hRow⟩
    have entry_eq_zero_of_left : ∀ a b, x a = 0 → Y a b = 0 := by
      intro a b hxa
      have hle : Y a b ≤ ∑ b' : β, Y a b' :=
        Finset.single_le_sum (fun b' _ ↦ hYNonneg a b') (Finset.mem_univ b)
      rw [hRow a, hxa] at hle
      linarith [hYNonneg a b]
    have entry_eq_zero_of_right : ∀ a b, z b = 0 → Y a b = 0 := by
      intro a b hzb
      have hle : Y a b ≤ ∑ a' : α, Y a' b :=
        Finset.single_le_sum (fun a' _ ↦ hYNonneg a' b) (Finset.mem_univ a)
      rw [hCol b, hzb] at hle
      linarith [hYNonneg a b]
    ext a b
    rw [Matrix.of_apply]
    rcases Optimization.isBinaryVec_iff.mp hxBin a with hxa0 | hxa1
    · rw [hxa0, zero_mul]
      exact entry_eq_zero_of_left a b hxa0
    · rcases Optimization.isBinaryVec_iff.mp hzBin b with hzb0 | hzb1
      · rw [hzb0, mul_zero]
        exact entry_eq_zero_of_right a b hzb0
      · rw [hxa1, hzb1, one_mul]
        have haOther : ∀ a' : α, a' ≠ a → x a' = 0 := fun a' ha' ↦
          (Optimization.isBinaryVec_iff.mp hxBin a').resolve_right fun h1 ↦ by
            have hsplit : x a + x a' ≤ ∑ i : α, x i :=
              Finset.add_le_sum (fun i _ ↦ (Optimization.isBinaryVec_iff.mp hxBin i).nonneg)
                (Finset.mem_univ a) (Finset.mem_univ a') ha'.symm
            linarith
        have hcolSum : ∑ a' : α, Y a' b = Y a b := by
          refine Finset.sum_eq_single a ?_ ?_
          · intro a' _ ha'
            exact entry_eq_zero_of_left a' b (haOther a' ha')
          · intro hmem
            exact absurd (Finset.mem_univ a) hmem
        rw [← hcolSum, hCol b, hzb1]
  · rintro rfl
    refine ⟨fun b ↦ ?_, fun a ↦ ?_⟩
    · simp only [Matrix.of_apply, ← Finset.sum_mul, hxSum, one_mul]
    · simp only [Matrix.of_apply, ← Finset.mul_sum, hzSum, mul_one]

/-- Exact McCormick/simplex outer-product linearization: for binary simplex vectors `x` and `z`
and a unit-box matrix `Y ∈ [0, 1]^{α × β}`, matching column and row marginals is equivalent to
`Y = x z^T`. -/
theorem simplex_outer_product_eq_iff {α β : Type*} [Fintype α] [Fintype β]
    {x : α → ℝ} {z : β → ℝ} {Y : Matrix α β ℝ}
    (hxBin : Optimization.IsBinaryVec x) (hxSum : ∑ a : α, x a = 1)
    (hzBin : Optimization.IsBinaryVec z) (hzSum : ∑ b : β, z b = 1)
    (hYBox : UnitCommitment.IsUnitBoxMatrix Y) :
    ((∀ b : β, ∑ a : α, Y a b = z b) ∧ (∀ a : α, ∑ b : β, Y a b = x a)) ↔
      Y = Matrix.of fun a b ↦ x a * z b :=
  simplex_outer_product_eq_iff_of_nonneg hxBin hxSum hzBin hzSum
    fun a b ↦ ((UnitCommitment.isUnitBoxMatrix_iff Y).mp hYBox a b).1

/-- Automatic integrality of `Y ∈ [0, 1]^{α × β}` when its column and row marginals match
binary simplex vectors `x` and `z`. -/
theorem isBinaryMatrix_of_simplex_marginals {α β : Type*} [Fintype α] [Fintype β]
    {x : α → ℝ} {z : β → ℝ} {Y : Matrix α β ℝ}
    (hxBin : Optimization.IsBinaryVec x) (hxSum : ∑ a : α, x a = 1)
    (hzBin : Optimization.IsBinaryVec z) (hzSum : ∑ b : β, z b = 1)
    (hYBox : UnitCommitment.IsUnitBoxMatrix Y)
    (hCol : ∀ b : β, ∑ a : α, Y a b = z b) (hRow : ∀ a : α, ∑ b : β, Y a b = x a) :
    UnitCommitment.IsBinaryMatrix Y := by
  have hEq : Y = Matrix.of fun a b ↦ x a * z b :=
    (simplex_outer_product_eq_iff hxBin hxSum hzBin hzSum hYBox).mp ⟨hCol, hRow⟩
  rw [UnitCommitment.isBinaryMatrix_iff, hEq]
  intro a b
  rw [Matrix.of_apply, ← Optimization.isBinary_iff]
  exact (Optimization.isBinaryVec_iff.mp hxBin a).mul (Optimization.isBinaryVec_iff.mp hzBin b)

/-- Column-sum marginal constraint `∑ l, Y_{n,m,l,i} = X m i` for strict upper-triangular pairs
`n < m` and phase indices `i`. -/
def ConstraintH1 {N L : ℕ} (Y : Fin N → Fin N → Matrix (Fin L) (Fin L) ℝ)
    (X : Fin N → Fin L → ℝ) : Prop :=
  ∀ n : Fin N, ∀ m ∈ upperTriIndices N n, ∀ i : Fin L, ∑ l : Fin L, Y n m l i = X m i

lemma constraintH1_def {N L : ℕ} (Y : Fin N → Fin N → Matrix (Fin L) (Fin L) ℝ)
    (X : Fin N → Fin L → ℝ) :
    ConstraintH1 Y X =
      ∀ n : Fin N, ∀ m ∈ upperTriIndices N n, ∀ i : Fin L, ∑ l : Fin L, Y n m l i = X m i := rfl

@[simp, grind =]
lemma constraintH1_iff {N L : ℕ} (Y : Fin N → Fin N → Matrix (Fin L) (Fin L) ℝ)
    (X : Fin N → Fin L → ℝ) :
    ConstraintH1 Y X ↔
      ∀ n : Fin N, ∀ m ∈ upperTriIndices N n, ∀ i : Fin L, ∑ l : Fin L, Y n m l i = X m i :=
  Iff.rfl

/-- Row-sum marginal constraint `∑ i, Y_{n,m,l,i} = X n l` for strict upper-triangular pairs
`n < m` and phase indices `l`. -/
def ConstraintH2 {N L : ℕ} (Y : Fin N → Fin N → Matrix (Fin L) (Fin L) ℝ)
    (X : Fin N → Fin L → ℝ) : Prop :=
  ∀ n : Fin N, ∀ m ∈ upperTriIndices N n, ∀ l : Fin L, ∑ i : Fin L, Y n m l i = X n l

lemma constraintH2_def {N L : ℕ} (Y : Fin N → Fin N → Matrix (Fin L) (Fin L) ℝ)
    (X : Fin N → Fin L → ℝ) :
    ConstraintH2 Y X =
      ∀ n : Fin N, ∀ m ∈ upperTriIndices N n, ∀ l : Fin L, ∑ i : Fin L, Y n m l i = X n l := rfl

@[simp, grind =]
lemma constraintH2_iff {N L : ℕ} (Y : Fin N → Fin N → Matrix (Fin L) (Fin L) ℝ)
    (X : Fin N → Fin L → ℝ) :
    ConstraintH2 Y X ↔
      ∀ n : Fin N, ∀ m ∈ upperTriIndices N n, ∀ l : Fin L, ∑ i : Fin L, Y n m l i = X n l :=
  Iff.rfl

/-- Under `D_1`, `D_2`, and `G_3`, the bilinear outer-product constraint `G_1` is equivalent to
the linear marginal constraints `H_1` and `H_2`. -/
theorem proposition5 {N L : ℕ} (Y : Fin N → Fin N → Matrix (Fin L) (Fin L) ℝ)
    (X : Fin N → Fin L → ℝ)
    (hD1 : ConstraintD1 X) (hD2 : ConstraintD2 X) (hG3 : ConstraintG3 Y) :
    ConstraintG1 Y X ↔ ConstraintH1 Y X ∧ ConstraintH2 Y X := by
  rw [constraintG1_iff, constraintH1_iff, constraintH2_iff]
  have hBin : ∀ n : Fin N, Optimization.IsBinaryVec (X n) :=
    fun n l ↦ (constraintD1_iff X).mp hD1 n l
  have hSum : ∀ n : Fin N, ∑ l : Fin L, X n l = 1 := (constraintD2_iff X).mp hD2
  have hEntry : ∀ n : Fin N, ∀ m ∈ upperTriIndices N n,
      Y n m = Matrix.of (fun l i ↦ X n l * X m i) ↔
        ((∀ i : Fin L, ∑ l : Fin L, Y n m l i = X m i) ∧
          (∀ l : Fin L, ∑ i : Fin L, Y n m l i = X n l)) := fun n m hm ↦
    (simplex_outer_product_eq_iff (hBin n) (hSum n) (hBin m) (hSum m)
      ((constraintG3_iff Y).mp hG3 n m hm)).symm
  constructor
  · intro hG1
    exact ⟨fun n m hm ↦ ((hEntry n m hm).mp (hG1 n m hm)).1,
      fun n m hm ↦ ((hEntry n m hm).mp (hG1 n m hm)).2⟩
  · rintro ⟨hH1, hH2⟩ n m hm
    exact (hEntry n m hm).mpr ⟨hH1 n m hm, hH2 n m hm⟩

end OuterProductAndSimplexLinearization

/-! ### MILP reformulation `\mathcal{P}''`, placeholder elimination, and complexity -/

section MILPReformulationAndComplexity

/-- Feasibility of `(W, X, Y, μ, τ)` for the MILP reformulation `\mathcal{P}''` subject to
`C_2`, `C_3`, `C_4`, `C_5`, `D_1`, `D_2`, `F_2`, `F_3`, `G_2`, `G_3`, `H_1`, and `H_2`. -/
def IsFeasiblePDP {N U L : ℕ} (Ptx : ℝ) (φ : Fin L → ℝ) (h : Fin U → Fin N → ℂ)
    (σComSq Γth α σSenSq : ℝ) (Θ : Set ℝ)
    (W : Matrix (Fin N) (Fin N) ℂ) (X : Fin N → Fin L → ℝ)
    (Y : Fin N → Fin N → Matrix (Fin L) (Fin L) ℝ) (μ : Fin U → ℝ) (τ : ℝ) : Prop :=
  ConstraintC2 μ ∧
  ConstraintC3Trace h σComSq Γth W μ ∧
  ConstraintC4 τ ∧
  ConstraintC5Trace α σSenSq Θ W τ ∧
  ConstraintD1 X ∧
  ConstraintD2 X ∧
  ConstraintF2 W ∧
  ConstraintF3 (phaseMagnitude Ptx N) W ∧
  ConstraintG2 (constellationOuterMatrix (constellationVec (phaseMagnitude Ptx N) φ)) W Y ∧
  ConstraintG3 Y ∧
  ConstraintH1 Y X ∧
  ConstraintH2 Y X

lemma isFeasiblePDP_def {N U L : ℕ} (Ptx : ℝ) (φ : Fin L → ℝ) (h : Fin U → Fin N → ℂ)
    (σComSq Γth α σSenSq : ℝ) (Θ : Set ℝ)
    (W : Matrix (Fin N) (Fin N) ℂ) (X : Fin N → Fin L → ℝ)
    (Y : Fin N → Fin N → Matrix (Fin L) (Fin L) ℝ) (μ : Fin U → ℝ) (τ : ℝ) :
    IsFeasiblePDP Ptx φ h σComSq Γth α σSenSq Θ W X Y μ τ =
      (ConstraintC2 μ ∧
      ConstraintC3Trace h σComSq Γth W μ ∧
      ConstraintC4 τ ∧
      ConstraintC5Trace α σSenSq Θ W τ ∧
      ConstraintD1 X ∧
      ConstraintD2 X ∧
      ConstraintF2 W ∧
      ConstraintF3 (phaseMagnitude Ptx N) W ∧
      ConstraintG2 (constellationOuterMatrix (constellationVec (phaseMagnitude Ptx N) φ)) W Y ∧
      ConstraintG3 Y ∧
      ConstraintH1 Y X ∧
      ConstraintH2 Y X) := rfl

@[simp, grind =]
lemma isFeasiblePDP_iff {N U L : ℕ} (Ptx : ℝ) (φ : Fin L → ℝ) (h : Fin U → Fin N → ℂ)
    (σComSq Γth α σSenSq : ℝ) (Θ : Set ℝ)
    (W : Matrix (Fin N) (Fin N) ℂ) (X : Fin N → Fin L → ℝ)
    (Y : Fin N → Fin N → Matrix (Fin L) (Fin L) ℝ) (μ : Fin U → ℝ) (τ : ℝ) :
    IsFeasiblePDP Ptx φ h σComSq Γth α σSenSq Θ W X Y μ τ ↔
      ConstraintC2 μ ∧
      ConstraintC3Trace h σComSq Γth W μ ∧
      ConstraintC4 τ ∧
      ConstraintC5Trace α σSenSq Θ W τ ∧
      ConstraintD1 X ∧
      ConstraintD2 X ∧
      ConstraintF2 W ∧
      ConstraintF3 (phaseMagnitude Ptx N) W ∧
      ConstraintG2 (constellationOuterMatrix (constellationVec (phaseMagnitude Ptx N) φ)) W Y ∧
      ConstraintG3 Y ∧
      ConstraintH1 Y X ∧
      ConstraintH2 Y X :=
  Iff.rfl

/-- Global optimality of `(W, X, Y, μ, τ)` for the MILP reformulation `\mathcal{P}''`. -/
def IsOptimalPDP {N U L : ℕ} (Ptx : ℝ) (φ : Fin L → ℝ) (h : Fin U → Fin N → ℂ)
    (σComSq Γth α σSenSq : ℝ) (Θ : Set ℝ) (ρCom ρSen : ℝ)
    (W : Matrix (Fin N) (Fin N) ℂ) (X : Fin N → Fin L → ℝ)
    (Y : Fin N → Fin N → Matrix (Fin L) (Fin L) ℝ) (μ : Fin U → ℝ) (τ : ℝ) : Prop :=
  IsFeasiblePDP Ptx φ h σComSq Γth α σSenSq Θ W X Y μ τ ∧
  ∀ W' X' Y' μ' τ', IsFeasiblePDP Ptx φ h σComSq Γth α σSenSq Θ W' X' Y' μ' τ' →
    tradeoffObj ρCom ρSen μ' τ' ≤ tradeoffObj ρCom ρSen μ τ

lemma isOptimalPDP_def {N U L : ℕ} (Ptx : ℝ) (φ : Fin L → ℝ) (h : Fin U → Fin N → ℂ)
    (σComSq Γth α σSenSq : ℝ) (Θ : Set ℝ) (ρCom ρSen : ℝ)
    (W : Matrix (Fin N) (Fin N) ℂ) (X : Fin N → Fin L → ℝ)
    (Y : Fin N → Fin N → Matrix (Fin L) (Fin L) ℝ) (μ : Fin U → ℝ) (τ : ℝ) :
    IsOptimalPDP Ptx φ h σComSq Γth α σSenSq Θ ρCom ρSen W X Y μ τ =
      (IsFeasiblePDP Ptx φ h σComSq Γth α σSenSq Θ W X Y μ τ ∧
      ∀ W' X' Y' μ' τ', IsFeasiblePDP Ptx φ h σComSq Γth α σSenSq Θ W' X' Y' μ' τ' →
        tradeoffObj ρCom ρSen μ' τ' ≤ tradeoffObj ρCom ρSen μ τ) := rfl

@[simp, grind =]
lemma isOptimalPDP_iff {N U L : ℕ} (Ptx : ℝ) (φ : Fin L → ℝ) (h : Fin U → Fin N → ℂ)
    (σComSq Γth α σSenSq : ℝ) (Θ : Set ℝ) (ρCom ρSen : ℝ)
    (W : Matrix (Fin N) (Fin N) ℂ) (X : Fin N → Fin L → ℝ)
    (Y : Fin N → Fin N → Matrix (Fin L) (Fin L) ℝ) (μ : Fin U → ℝ) (τ : ℝ) :
    IsOptimalPDP Ptx φ h σComSq Γth α σSenSq Θ ρCom ρSen W X Y μ τ ↔
      IsFeasiblePDP Ptx φ h σComSq Γth α σSenSq Θ W X Y μ τ ∧
      ∀ W' X' Y' μ' τ', IsFeasiblePDP Ptx φ h σComSq Γth α σSenSq Θ W' X' Y' μ' τ' →
        tradeoffObj ρCom ρSen μ' τ' ≤ tradeoffObj ρCom ρSen μ τ :=
  Iff.rfl

/-- Explicit placeholder reconstruction of the Hermitian matrix `W` from the upper-triangular
auxiliary matrices `Y` via `F_2`, `F_3`, and `G_2`. -/
noncomputable def matrixWOfY {N L : ℕ} (δ : ℝ) (S : Matrix (Fin L) (Fin L) ℂ)
    (Y : Fin N → Fin N → Matrix (Fin L) (Fin L) ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun n m ↦
    if n < m then Matrix.trace (S * Matrix.of fun l i ↦ (Y n m l i : ℂ))
    else if m < n then star (Matrix.trace (S * Matrix.of fun l i ↦ (Y m n l i : ℂ)))
    else ((δ ^ 2 : ℝ) : ℂ)

lemma matrixWOfY_def {N L : ℕ} (δ : ℝ) (S : Matrix (Fin L) (Fin L) ℂ)
    (Y : Fin N → Fin N → Matrix (Fin L) (Fin L) ℝ) :
    matrixWOfY δ S Y = Matrix.of fun n m ↦
      if n < m then Matrix.trace (S * Matrix.of fun l i ↦ (Y n m l i : ℂ))
      else if m < n then star (Matrix.trace (S * Matrix.of fun l i ↦ (Y m n l i : ℂ)))
      else ((δ ^ 2 : ℝ) : ℂ) := rfl

@[simp, grind =]
lemma matrixWOfY_apply {N L : ℕ} (δ : ℝ) (S : Matrix (Fin L) (Fin L) ℂ)
    (Y : Fin N → Fin N → Matrix (Fin L) (Fin L) ℝ) (n m : Fin N) :
    matrixWOfY δ S Y n m =
      if n < m then Matrix.trace (S * Matrix.of fun l i ↦ (Y n m l i : ℂ))
      else if m < n then star (Matrix.trace (S * Matrix.of fun l i ↦ (Y m n l i : ℂ)))
      else ((δ ^ 2 : ℝ) : ℂ) := rfl

/-- Placeholder uniqueness of `W`: constraints `F_2`, `F_3`, and `G_2` hold if and only if
`W = matrixWOfY δ S Y`. -/
theorem constraintF2_F3_G2_iff_eq_matrixWOfY {N L : ℕ} (δ : ℝ)
    (S : Matrix (Fin L) (Fin L) ℂ) (W : Matrix (Fin N) (Fin N) ℂ)
    (Y : Fin N → Fin N → Matrix (Fin L) (Fin L) ℝ) :
    (ConstraintF2 W ∧ ConstraintF3 δ W ∧ ConstraintG2 S W Y) ↔
      W = matrixWOfY δ S Y := by
  constructor
  · rintro ⟨hF2, hF3, hG2⟩
    ext n m
    rw [matrixWOfY_apply]
    rcases lt_trichotomy n m with hlt | rfl | hgt
    · simp only [hlt, ↓reduceIte]
      exact (constraintG2_iff S W Y).mp hG2 n m hlt
    · simp only [lt_self_iff_false, ↓reduceIte]
      exact (constraintF3_iff δ W).mp hF3 n
    · have hnot : ¬ (n < m) := not_lt.mpr hgt.le
      simp only [hnot, hgt, ↓reduceIte]
      rw [(constraintF2_iff W).mp hF2 m n hgt, (constraintG2_iff S W Y).mp hG2 m n hgt]
  · rintro rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [constraintF2_iff]
      intro n m hm
      rw [mem_upperTriIndices_iff] at hm
      have hnot : ¬ (m < n) := not_lt.mpr hm.le
      simp only [matrixWOfY_apply, hnot, hm, ↓reduceIte]
    · rw [constraintF3_iff]
      intro n
      simp only [matrixWOfY_apply, lt_self_iff_false, ↓reduceIte]
    · rw [constraintG2_iff]
      intro n m hm
      rw [mem_upperTriIndices_iff] at hm
      simp only [matrixWOfY_apply, hm, ↓reduceIte]

private lemma trace_mul_ofReal_add {L : ℕ} (S : Matrix (Fin L) (Fin L) ℂ)
    (A B : Matrix (Fin L) (Fin L) ℝ) :
    Matrix.trace (S * Matrix.of fun l i ↦ ((A l i + B l i : ℝ) : ℂ)) =
      Matrix.trace (S * Matrix.of fun l i ↦ (A l i : ℂ)) +
        Matrix.trace (S * Matrix.of fun l i ↦ (B l i : ℂ)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply,
    Complex.ofReal_add, mul_add, Finset.sum_add_distrib]

private lemma trace_mul_ofReal_smul {L : ℕ} (S : Matrix (Fin L) (Fin L) ℂ) (c : ℝ)
    (A : Matrix (Fin L) (Fin L) ℝ) :
    Matrix.trace (S * Matrix.of fun l i ↦ ((c * A l i : ℝ) : ℂ)) =
      (c : ℂ) * Matrix.trace (S * Matrix.of fun l i ↦ (A l i : ℂ)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply,
    Complex.ofReal_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Additivity of the linear part `matrixWOfY 0 S` with respect to `Y`. -/
theorem matrixWOfY_zero_add {N L : ℕ} (S : Matrix (Fin L) (Fin L) ℂ)
    (Y₁ Y₂ : Fin N → Fin N → Matrix (Fin L) (Fin L) ℝ) :
    matrixWOfY 0 S (Y₁ + Y₂) = matrixWOfY 0 S Y₁ + matrixWOfY 0 S Y₂ := by
  ext n m
  simp only [matrixWOfY_apply, Matrix.add_apply, Pi.add_apply]
  split_ifs with h1 h2
  · exact trace_mul_ofReal_add S (Y₁ n m) (Y₂ n m)
  · rw [trace_mul_ofReal_add S (Y₁ m n) (Y₂ m n), star_add]
  · simp

/-- Real homogeneity of the linear part `matrixWOfY 0 S` with respect to `Y`. -/
theorem matrixWOfY_zero_smul {N L : ℕ} (S : Matrix (Fin L) (Fin L) ℂ) (c : ℝ)
    (Y : Fin N → Fin N → Matrix (Fin L) (Fin L) ℝ) :
    matrixWOfY 0 S (c • Y) = (c : ℂ) • matrixWOfY 0 S Y := by
  ext n m
  simp only [matrixWOfY_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with h1 h2
  · exact trace_mul_ofReal_smul S c (Y n m)
  · rw [trace_mul_ofReal_smul S c (Y m n), star_mul, Complex.star_def, Complex.conj_ofReal,
      mul_comm]
  · simp

private lemma isFeasiblePDP_of_isFeasibleP_and_D3 {N U L : ℕ}
    (Ptx : ℝ) (φ : Fin L → ℝ) (h : Fin U → Fin N → ℂ)
    (σComSq Γth α σSenSq : ℝ) (Θ : Set ℝ)
    {w : Fin N → ℂ} {μ : Fin U → ℝ} {τ : ℝ}
    (hFeas : IsFeasibleP Ptx φ h σComSq Γth α σSenSq Θ w μ τ)
    {X : Fin N → Fin L → ℝ} (hD1 : ConstraintD1 X) (hD2 : ConstraintD2 X)
    (hD3 : ConstraintD3 (constellationVec (phaseMagnitude Ptx N) φ) w X) :
    IsFeasiblePDP Ptx φ h σComSq Γth α σSenSq Θ
      (Matrix.of fun i j ↦ w i * star (w j)) X
      (fun n m ↦ Matrix.of fun l i ↦ X n l * X m i) μ τ := by
  let δ := phaseMagnitude Ptx N
  let s := constellationVec δ φ
  let W : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j ↦ w i * star (w j)
  let Y : Fin N → Fin N → Matrix (Fin L) (Fin L) ℝ :=
    fun n m ↦ Matrix.of fun l i ↦ X n l * X m i
  have hPPrime : IsFeasiblePPrime Ptx φ h σComSq Γth α σSenSq Θ W w μ τ :=
    (isFeasibleP_iff_isFeasiblePPrime_rankOne Ptx φ h σComSq Γth α σSenSq Θ w μ τ).mp hFeas
  rcases (isFeasiblePPrime_iff Ptx φ h σComSq Γth α σSenSq Θ W w μ τ).mp hPPrime with
    ⟨_, hC2, hC3, hC4, hC5, hC6⟩
  have hE1 : ConstraintE1 W w := (proposition2 W w).mp hC6
  obtain ⟨hF1, hF2, hF3⟩ := (proposition3 δ φ W X hD1 hD2).mp ⟨w, hD3, hE1⟩
  have hG1 : ConstraintG1 Y X := (constraintG1_iff Y X).mpr fun _ _ _ ↦ rfl
  have hG2 : ConstraintG2 (constellationOuterMatrix s) W Y :=
    (constraintG2_iff (constellationOuterMatrix s) W Y).mpr fun n m hm ↦ by
      rw [(constraintF1_iff (constellationOuterMatrix s) W X).mp hF1 n m hm,
        matrixOfComplex_outer_eq]
  have hG3 : ConstraintG3 Y := (constraintG3_iff Y).mpr fun n m _ ↦
    (UnitCommitment.isUnitBoxMatrix_iff (Y n m)).mpr fun l i ↦
      ((Optimization.isBinary_iff (X n l)).mpr ((constraintD1_iff X).mp hD1 n l)).mul
        ((Optimization.isBinary_iff (X m i)).mpr ((constraintD1_iff X).mp hD1 m i)) |>.mem_Icc
  obtain ⟨hH1, hH2⟩ := (proposition5 Y X hD1 hD2 hG3).mp hG1
  exact (isFeasiblePDP_iff Ptx φ h σComSq Γth α σSenSq Θ W X Y μ τ).mpr
    ⟨hC2, hC3, hC4, hC5, hD1, hD2, hF2, hF3, hG2, hG3, hH1, hH2⟩

private lemma isFeasiblePPrime_of_isFeasiblePDP {N U L : ℕ}
    (Ptx : ℝ) (φ : Fin L → ℝ) (h : Fin U → Fin N → ℂ)
    (σComSq Γth α σSenSq : ℝ) (Θ : Set ℝ)
    {W : Matrix (Fin N) (Fin N) ℂ} {X : Fin N → Fin L → ℝ}
    {Y : Fin N → Fin N → Matrix (Fin L) (Fin L) ℝ} {μ : Fin U → ℝ} {τ : ℝ}
    (hFeas : IsFeasiblePDP Ptx φ h σComSq Γth α σSenSq Θ W X Y μ τ) :
    ∃ w : Fin N → ℂ,
      ConstraintD3 (constellationVec (phaseMagnitude Ptx N) φ) w X ∧
        IsFeasiblePPrime Ptx φ h σComSq Γth α σSenSq Θ W w μ τ := by
  let δ := phaseMagnitude Ptx N
  let s := constellationVec δ φ
  rcases (isFeasiblePDP_iff Ptx φ h σComSq Γth α σSenSq Θ W X Y μ τ).mp hFeas with
    ⟨hC2, hC3, hC4, hC5, hD1, hD2, hF2, hF3, hG2, hG3, hH1, hH2⟩
  have hG1 : ConstraintG1 Y X := (proposition5 Y X hD1 hD2 hG3).mpr ⟨hH1, hH2⟩
  have hF1 : ConstraintF1 (constellationOuterMatrix s) W X :=
    (proposition4 (constellationOuterMatrix s) W X hD1).mpr ⟨Y, hG1, hG2, hG3⟩
  obtain ⟨w, hD3, hE1⟩ := (proposition3 δ φ W X hD1 hD2).mpr ⟨hF1, hF2, hF3⟩
  have hC6 : ConstraintC6 W w := (proposition2 W w).mpr hE1
  have hC1 : ConstraintC1 δ φ w := (proposition1 δ φ w).mpr ⟨X, hD1, hD2, hD3⟩
  exact ⟨w, hD3, (isFeasiblePPrime_iff Ptx φ h σComSq Γth α σSenSq Θ W w μ τ).mpr
    ⟨hC1, hC2, hC3, hC4, hC5, hC6⟩⟩

/-- Feasibility equivalence between `\mathcal{P}` and `\mathcal{P}''` for any `(μ, τ)`. -/
theorem exists_isFeasibleP_iff_exists_isFeasiblePDP {N U L : ℕ}
    (Ptx : ℝ) (φ : Fin L → ℝ) (h : Fin U → Fin N → ℂ)
    (σComSq Γth α σSenSq : ℝ) (Θ : Set ℝ) (μ : Fin U → ℝ) (τ : ℝ) :
    (∃ w : Fin N → ℂ, IsFeasibleP Ptx φ h σComSq Γth α σSenSq Θ w μ τ) ↔
      ∃ (W : Matrix (Fin N) (Fin N) ℂ) (X : Fin N → Fin L → ℝ)
        (Y : Fin N → Fin N → Matrix (Fin L) (Fin L) ℝ),
        IsFeasiblePDP Ptx φ h σComSq Γth α σSenSq Θ W X Y μ τ := by
  constructor
  · rintro ⟨w, hFeas⟩
    have hC1 : ConstraintC1 (phaseMagnitude Ptx N) φ w :=
      ((isFeasibleP_iff Ptx φ h σComSq Γth α σSenSq Θ w μ τ).mp hFeas).1
    obtain ⟨X, hD1, hD2, hD3⟩ := (proposition1 (phaseMagnitude Ptx N) φ w).mp hC1
    exact ⟨_, X, _, isFeasiblePDP_of_isFeasibleP_and_D3
      Ptx φ h σComSq Γth α σSenSq Θ hFeas hD1 hD2 hD3⟩
  · rintro ⟨W, X, Y, hPDP⟩
    obtain ⟨w, _, hPPrime⟩ := isFeasiblePPrime_of_isFeasiblePDP
      Ptx φ h σComSq Γth α σSenSq Θ hPDP
    exact ⟨w, ((isFeasiblePPrime_iff_constraintC6_and_isFeasibleP
      Ptx φ h σComSq Γth α σSenSq Θ W w μ τ).mp hPPrime).2⟩

/-- Feasibility equivalence between `\mathcal{P}'` and `\mathcal{P}''` for any `(μ, τ)`. -/
theorem exists_isFeasiblePPrime_iff_exists_isFeasiblePDP {N U L : ℕ}
    (Ptx : ℝ) (φ : Fin L → ℝ) (h : Fin U → Fin N → ℂ)
    (σComSq Γth α σSenSq : ℝ) (Θ : Set ℝ) (μ : Fin U → ℝ) (τ : ℝ) :
    (∃ (W : Matrix (Fin N) (Fin N) ℂ) (w : Fin N → ℂ),
        IsFeasiblePPrime Ptx φ h σComSq Γth α σSenSq Θ W w μ τ) ↔
      ∃ (W : Matrix (Fin N) (Fin N) ℂ) (X : Fin N → Fin L → ℝ)
        (Y : Fin N → Fin N → Matrix (Fin L) (Fin L) ℝ),
        IsFeasiblePDP Ptx φ h σComSq Γth α σSenSq Θ W X Y μ τ := by
  rw [← exists_isFeasibleP_iff_exists_isFeasiblePDP]
  constructor
  · rintro ⟨W, w, hPPrime⟩
    exact ⟨w, ((isFeasiblePPrime_iff_constraintC6_and_isFeasibleP
      Ptx φ h σComSq Γth α σSenSq Θ W w μ τ).mp hPPrime).2⟩
  · rintro ⟨w, hP⟩
    exact ⟨_, w, (isFeasibleP_iff_isFeasiblePPrime_rankOne
      Ptx φ h σComSq Γth α σSenSq Θ w μ τ).mp hP⟩

/-- Global optimality equivalence between `(w, μ, τ)` in `\mathcal{P}` and `(w w^H, X, Y, μ, τ)`
in `\mathcal{P}''` with `D_3` linking `w` and `X`. -/
theorem isOptimalP_iff_exists_isOptimalPDP {N U L : ℕ}
    (Ptx : ℝ) (φ : Fin L → ℝ) (h : Fin U → Fin N → ℂ)
    (σComSq Γth α σSenSq : ℝ) (Θ : Set ℝ) (ρCom ρSen : ℝ)
    (w : Fin N → ℂ) (μ : Fin U → ℝ) (τ : ℝ) :
    IsOptimalP Ptx φ h σComSq Γth α σSenSq Θ ρCom ρSen w μ τ ↔
      ∃ (X : Fin N → Fin L → ℝ) (Y : Fin N → Fin N → Matrix (Fin L) (Fin L) ℝ),
        ConstraintD3 (constellationVec (phaseMagnitude Ptx N) φ) w X ∧
        IsOptimalPDP Ptx φ h σComSq Γth α σSenSq Θ ρCom ρSen
          (Matrix.of fun i j ↦ w i * star (w j)) X Y μ τ := by
  let δ := phaseMagnitude Ptx N
  let s := constellationVec δ φ
  let W : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j ↦ w i * star (w j)
  constructor
  · intro hOptP
    have hFeasP := (isOptimalP_iff Ptx φ h σComSq Γth α σSenSq Θ ρCom ρSen w μ τ).mp hOptP |>.1
    have hMaxP := (isOptimalP_iff Ptx φ h σComSq Γth α σSenSq Θ ρCom ρSen w μ τ).mp hOptP |>.2
    have hC1 : ConstraintC1 δ φ w :=
      ((isFeasibleP_iff Ptx φ h σComSq Γth α σSenSq Θ w μ τ).mp hFeasP).1
    obtain ⟨X, hD1, hD2, hD3⟩ := (proposition1 δ φ w).mp hC1
    have hFeasPDP := isFeasiblePDP_of_isFeasibleP_and_D3
      Ptx φ h σComSq Γth α σSenSq Θ hFeasP hD1 hD2 hD3
    refine ⟨X, _, hD3, (isOptimalPDP_iff
      Ptx φ h σComSq Γth α σSenSq Θ ρCom ρSen W X _ μ τ).mpr ⟨hFeasPDP, ?_⟩⟩
    intro W' X' Y' μ' τ' hFeasPDP'
    obtain ⟨w', hFeasP'⟩ := (exists_isFeasibleP_iff_exists_isFeasiblePDP
      Ptx φ h σComSq Γth α σSenSq Θ μ' τ').mpr ⟨W', X', Y', hFeasPDP'⟩
    exact hMaxP w' μ' τ' hFeasP'
  · rintro ⟨X, Y, hD3, hOptPDP⟩
    have hFeasPDP :=
      (isOptimalPDP_iff Ptx φ h σComSq Γth α σSenSq Θ ρCom ρSen W X Y μ τ).mp hOptPDP |>.1
    have hMaxPDP :=
      (isOptimalPDP_iff Ptx φ h σComSq Γth α σSenSq Θ ρCom ρSen W X Y μ τ).mp hOptPDP |>.2
    obtain ⟨w₀, hD3₀, hPPrime⟩ := isFeasiblePPrime_of_isFeasiblePDP
      Ptx φ h σComSq Γth α σSenSq Θ hFeasPDP
    have hwEq : w = w₀ := funext fun n ↦ by
      rw [(constraintD3_iff s w X).mp hD3 n, (constraintD3_iff s w₀ X).mp hD3₀ n]
    have hFeasP : IsFeasibleP Ptx φ h σComSq Γth α σSenSq Θ w μ τ := by
      rw [hwEq]
      exact ((isFeasiblePPrime_iff_constraintC6_and_isFeasibleP
        Ptx φ h σComSq Γth α σSenSq Θ W w₀ μ τ).mp hPPrime).2
    refine (isOptimalP_iff Ptx φ h σComSq Γth α σSenSq Θ ρCom ρSen w μ τ).mpr ⟨hFeasP, ?_⟩
    intro w' μ' τ' hFeasP'
    obtain ⟨W', X', Y', hFeasPDP'⟩ := (exists_isFeasibleP_iff_exists_isFeasiblePDP
      Ptx φ h σComSq Γth α σSenSq Θ μ' τ').mp ⟨w', hFeasP'⟩
    exact hMaxPDP W' X' Y' μ' τ' hFeasPDP'

/-- Any globally optimal tuple `(W, X, Y, μ, τ)` of `\mathcal{P}''` yields a globally optimal
triple `(w, μ, τ)` of `\mathcal{P}` via `w n = ∑ l, s l * X n l`. -/
theorem isOptimalPDP_implies_isOptimalP {N U L : ℕ}
    (Ptx : ℝ) (φ : Fin L → ℝ) (h : Fin U → Fin N → ℂ)
    (σComSq Γth α σSenSq : ℝ) (Θ : Set ℝ) (ρCom ρSen : ℝ)
    {W : Matrix (Fin N) (Fin N) ℂ} {X : Fin N → Fin L → ℝ}
    {Y : Fin N → Fin N → Matrix (Fin L) (Fin L) ℝ} {μ : Fin U → ℝ} {τ : ℝ}
    (hOpt : IsOptimalPDP Ptx φ h σComSq Γth α σSenSq Θ ρCom ρSen W X Y μ τ) :
    IsOptimalP Ptx φ h σComSq Γth α σSenSq Θ ρCom ρSen
      (fun n ↦ ∑ l : Fin L,
        constellationVec (phaseMagnitude Ptx N) φ l * (X n l : ℂ)) μ τ := by
  let δ := phaseMagnitude Ptx N
  let s := constellationVec δ φ
  let w : Fin N → ℂ := fun n ↦ ∑ l : Fin L, s l * (X n l : ℂ)
  have hFeas := (isOptimalPDP_iff Ptx φ h σComSq Γth α σSenSq Θ ρCom ρSen W X Y μ τ).mp hOpt |>.1
  obtain ⟨w₀, hD3₀, hPPrime⟩ := isFeasiblePPrime_of_isFeasiblePDP
    Ptx φ h σComSq Γth α σSenSq Θ hFeas
  have hwEq : w = w₀ := funext fun n ↦ ((constraintD3_iff s w₀ X).mp hD3₀ n).symm
  have hC6 : ConstraintC6 W w₀ :=
    ((isFeasiblePPrime_iff_constraintC6_and_isFeasibleP
      Ptx φ h σComSq Γth α σSenSq Θ W w₀ μ τ).mp hPPrime).1
  have hWEq : W = Matrix.of fun i j ↦ w i * star (w j) := by
    rw [hwEq]
    exact (constraintC6_iff W w₀).mp hC6
  rw [hWEq] at hOpt
  exact (isOptimalP_iff_exists_isOptimalPDP
    Ptx φ h σComSq Γth α σSenSq Θ ρCom ρSen w μ τ).mpr
    ⟨X, Y, (constraintD3_iff s w X).mpr fun _ ↦ rfl, hOpt⟩

/-- Existential global optimality equivalence between `\mathcal{P}` and `\mathcal{P}''` for
any `(μ, τ)`. -/
theorem exists_isOptimalP_iff_exists_isOptimalPDP {N U L : ℕ}
    (Ptx : ℝ) (φ : Fin L → ℝ) (h : Fin U → Fin N → ℂ)
    (σComSq Γth α σSenSq : ℝ) (Θ : Set ℝ) (ρCom ρSen : ℝ)
    (μ : Fin U → ℝ) (τ : ℝ) :
    (∃ w : Fin N → ℂ, IsOptimalP Ptx φ h σComSq Γth α σSenSq Θ ρCom ρSen w μ τ) ↔
      ∃ (W : Matrix (Fin N) (Fin N) ℂ) (X : Fin N → Fin L → ℝ)
        (Y : Fin N → Fin N → Matrix (Fin L) (Fin L) ℝ),
        IsOptimalPDP Ptx φ h σComSq Γth α σSenSq Θ ρCom ρSen W X Y μ τ := by
  constructor
  · rintro ⟨w, hOptP⟩
    obtain ⟨X, Y, _, hOptPDP⟩ := (isOptimalP_iff_exists_isOptimalPDP
      Ptx φ h σComSq Γth α σSenSq Θ ρCom ρSen w μ τ).mp hOptP
    exact ⟨_, X, Y, hOptPDP⟩
  · rintro ⟨_, _, _, hOptPDP⟩
    exact ⟨_, isOptimalPDP_implies_isOptimalP Ptx φ h σComSq Γth α σSenSq Θ ρCom ρSen hOptPDP⟩

/-- Global attainment for the MILP reformulation `\mathcal{P}''` under the same standard
assumptions as `\mathcal{P}`. -/
theorem exists_isOptimalPDP {N U L : ℕ} (Ptx : ℝ) (φ : Fin L → ℝ)
    (h : Fin U → Fin N → ℂ) (σComSq Γth α σSenSq : ℝ) (Θ : Set ℝ)
    (ρCom ρSen : ℝ)
    (hL : 0 < L) (hΘne : Θ.Nonempty) (hΘfin : Θ.Finite)
    (hσCom : 0 ≤ σComSq) (hα : 0 ≤ α) (hσSen : 0 ≤ σSenSq) (hρSen : 0 ≤ ρSen) :
    ∃ W X Y μ τ, IsOptimalPDP Ptx φ h σComSq Γth α σSenSq Θ ρCom ρSen W X Y μ τ := by
  obtain ⟨w, μ, τ, hOptP⟩ := exists_isOptimalP Ptx φ h σComSq Γth α σSenSq Θ ρCom ρSen
    hL hΘne hΘfin hσCom hα hσSen hρSen
  obtain ⟨X, Y, _, hOptPDP⟩ := (isOptimalP_iff_exists_isOptimalPDP
    Ptx φ h σComSq Γth α σSenSq Θ ρCom ρSen w μ τ).mp hOptP
  exact ⟨_, X, Y, μ, τ, hOptPDP⟩

/-- Worst-case exhaustive-search candidate count
`C_ES = 2^(Q N) * ∑ i ∈ range (U + 1), choose U (U - i)` for `Q`-bit phase quantization across `N`
antennas and `U` users. -/
def exhaustiveSearchComplexity (Q N U : ℕ) : ℕ :=
  2 ^ (Q * N) * ∑ i ∈ Finset.range (U + 1), Nat.choose U (U - i)

lemma exhaustiveSearchComplexity_def (Q N U : ℕ) :
    exhaustiveSearchComplexity Q N U =
      2 ^ (Q * N) * ∑ i ∈ Finset.range (U + 1), Nat.choose U (U - i) := rfl

@[simp, grind =]
lemma exhaustiveSearchComplexity_apply (Q N U : ℕ) :
    exhaustiveSearchComplexity Q N U =
      2 ^ (Q * N) * ∑ i ∈ Finset.range (U + 1), Nat.choose U (U - i) := rfl

/-- Closed-form simplification `exhaustiveSearchComplexity Q N U = 2 ^ (Q * N + U)`. -/
theorem exhaustiveSearchComplexity_eq (Q N U : ℕ) :
    exhaustiveSearchComplexity Q N U = 2 ^ (Q * N + U) := by
  rw [exhaustiveSearchComplexity_apply]
  have hSymm : ∑ i ∈ Finset.range (U + 1), Nat.choose U (U - i) =
      ∑ i ∈ Finset.range (U + 1), Nat.choose U i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [hSymm, Nat.sum_range_choose, ← pow_add]

/-- Combinatorial identity equating the cardinality of the discrete search space
`(Fin N → Fin (2 ^ Q)) × (Fin U → Bool)` to `exhaustiveSearchComplexity Q N U`. -/
theorem card_searchSpace_eq (Q N U : ℕ) :
    Fintype.card ((Fin N → Fin (2 ^ Q)) × (Fin U → Bool)) =
      exhaustiveSearchComplexity Q N U := by
  rw [exhaustiveSearchComplexity_eq, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun]
  simp only [Fintype.card_fin, Fintype.card_bool, ← pow_mul, ← pow_add]

end MILPReformulationAndComplexity

/-! ### Benchmark witness and sharpness counterexamples -/

section WitnessesAndCounterexamples

/-- Concrete non-degenerate global optimality witness for the MILP reformulation `\mathcal{P}''`
on a 2-antenna, 2-user, 2-phase, 3-angle-sample ISAC instance with one admitted user
(`f_com(μ) = 1`) and strictly positive sensing SNR (`τ = 4`). -/
theorem exists_isOptimalPDP_benchmark_witness :
    let Θ : Set ℝ := angleUncertaintySet (Real.pi / 2) 0 3
    let φ : Fin 2 → ℝ := ![0, Real.pi]
    let h : Fin 2 → Fin 2 → ℂ := ![ ![1, 1], ![1, -1] ]
    let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![1, 1]]
    let X : Fin 2 → Fin 2 → ℝ := ![ ![1, 0], ![1, 0] ]
    let Y : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ _ ↦ Matrix.of ![![1, 0], ![0, 0]]
    let μ : Fin 2 → ℝ := ![1, 0]
    let τ : ℝ := 4
    IsOptimalPDP (2 : ℝ) φ h 1 4 1 1 Θ
      hierarchicalCommWeight (hierarchicalSenWeight 1 1 2 2) W X Y μ τ ∧
      commObj μ = 1 ∧ τ = 4 := by
  intro Θ φ h W X Y μ τ
  obtain ⟨_, _, _, _, _, wStar, μStar, τStar, hOptStar, hCommStar, hTauStar⟩ :=
    exists_isOptimalP_benchmark_witness
  let w : Fin 2 → ℂ := ![1, 1]
  have hDelta : phaseMagnitude 2 2 = 1 := by
    rw [phaseMagnitude_def]
    norm_num
  have hWOf : W = Matrix.of fun i j ↦ w i * star (w j) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W, w]
  have hwC1 : ConstraintC1 (phaseMagnitude 2 2) φ w := by
    rw [constraintC1_iff, hDelta]
    intro n
    refine ⟨0, ?_⟩
    fin_cases n <;> simp [constellationVec_apply, φ, w]
  have hμC2 : ConstraintC2 μ := by
    rw [constraintC2_iff]
    intro u
    fin_cases u <;> simp [μ]
  have hwC3 : ConstraintC3 h 1 4 w μ := by
    rw [constraintC3_iff]
    intro u
    rw [commSNR_eq_normSq_div, dotProduct, Fin.sum_univ_two]
    fin_cases u <;> dsimp only [Pi.star_apply]
    · have hdot : star (h 0 0) * w 0 + star (h 0 1) * w 1 = (2 : ℂ) := by
        simp [h, w]
        norm_num
      change μ 0 * 4 ≤ ‖star (h 0 0) * w 0 + star (h 0 1) * w 1‖ ^ 2 / 1
      rw [hdot]
      norm_num [μ]
    · have hdot : star (h 1 0) * w 0 + star (h 1 1) * w 1 = 0 := by
        simp [h, w]
      change μ 1 * 4 ≤ ‖star (h 1 0) * w 0 + star (h 1 1) * w 1‖ ^ 2 / 1
      rw [hdot]
      norm_num [μ]
  have hτC5 : ConstraintC5 1 1 Θ w τ := by
    rw [constraintC5_iff]
    dsimp only [Θ]
    rw [angleUncertaintySet_zero_delta (Real.pi / 2) (by decide)]
    intro θ' hθ'
    rw [Set.mem_singleton_iff] at hθ'
    subst hθ'
    rw [sensingSNR_eq_mul_normSq, dotProduct, Fin.sum_univ_two]
    dsimp only [Pi.star_apply]
    have hdot : star (steeringVec 2 (Real.pi / 2) 0) * w 0 +
        star (steeringVec 2 (Real.pi / 2) 1) * w 1 = (2 : ℂ) := by
      simp [steeringVec_apply, Real.cos_pi_div_two, w]
      norm_num
    rw [hdot]
    norm_num [τ]
  have hFeasP : IsFeasibleP 2 φ h 1 4 1 1 Θ w μ τ :=
    ⟨hwC1, hμC2, hwC3, (constraintC4_iff τ).mpr (by norm_num [τ]), hτC5⟩
  have hD1 : ConstraintD1 X := by
    rw [constraintD1_iff]
    intro n l
    fin_cases n <;> fin_cases l <;> simp [X]
  have hD2 : ConstraintD2 X := by
    rw [constraintD2_iff]
    intro n
    fin_cases n <;> simp [Fin.sum_univ_two, X]
  have hD3 : ConstraintD3 (constellationVec (phaseMagnitude 2 2) φ) w X := by
    rw [constraintD3_iff, hDelta]
    intro n
    fin_cases n <;> simp [Fin.sum_univ_two, constellationVec_apply, φ, w, X]
  have hFeasPDP₀ := isFeasiblePDP_of_isFeasibleP_and_D3
    2 φ h 1 4 1 1 Θ hFeasP hD1 hD2 hD3
  have hYEq : Y = fun n m ↦ Matrix.of fun l i ↦ X n l * X m i := by
    ext n m l i
    fin_cases n <;> fin_cases m <;> fin_cases l <;> fin_cases i <;> simp [Y, X]
  rw [← hWOf, ← hYEq] at hFeasPDP₀
  have hCommEq : commObj μ = 1 := by
    rw [commObj_eq, Fin.sum_univ_two]
    norm_num [μ]
  refine ⟨(isOptimalPDP_iff 2 φ h 1 4 1 1 Θ hierarchicalCommWeight
      (hierarchicalSenWeight 1 1 2 2) W X Y μ τ).mpr ⟨hFeasPDP₀, ?_⟩, hCommEq, rfl⟩
  intro W' X' Y' μ' τ' hFeasPDP'
  obtain ⟨w', hFeasP'⟩ := (exists_isFeasibleP_iff_exists_isFeasiblePDP
    2 φ h 1 4 1 1 Θ μ' τ').mpr ⟨W', X', Y', hFeasPDP'⟩
  have hLe := ((isOptimalP_iff 2 φ h 1 4 1 1 Θ hierarchicalCommWeight
    (hierarchicalSenWeight 1 1 2 2) wStar μStar τStar).mp hOptStar).2 w' μ' τ' hFeasP'
  have hObjEq :
      tradeoffObj hierarchicalCommWeight (hierarchicalSenWeight 1 1 2 2) μStar τStar =
        tradeoffObj hierarchicalCommWeight (hierarchicalSenWeight 1 1 2 2) μ τ := by
    rw [tradeoffObj_eq, senObj_eq, hCommStar, hTauStar,
      tradeoffObj_eq, senObj_eq, hCommEq]
  exact hLe.trans_eq hObjEq

/-- Sharpness counterexample for the simplex outer-product linearization (`G_1` vs. `H_1`, `H_2`):
omitting entrywise nonnegativity from `G_3` allows a matrix `Y` with entries in `[-1, 1]` to
satisfy `D_1`, `D_2`, `H_1`, and `H_2` while violating `G_1`. -/
theorem not_proposition5_without_nonneg :
    ∃ (X : Fin 2 → Fin 2 → ℝ) (Y : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      ConstraintD1 X ∧ ConstraintD2 X ∧ ConstraintH1 Y X ∧ ConstraintH2 Y X ∧
        ¬ ConstraintG1 Y X ∧ ¬ ConstraintG3 Y := by
  let X : Fin 2 → Fin 2 → ℝ := ![ ![1, 0], ![1, 0] ]
  let Y : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ _ ↦ Matrix.of ![![0, 1], ![1, -1]]
  refine ⟨X, Y, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [constraintD1_iff]
    intro n l
    fin_cases n <;> fin_cases l <;> simp [X]
  · rw [constraintD2_iff]
    intro n
    fin_cases n <;> simp [Fin.sum_univ_two, X]
  · rw [constraintH1_iff]
    intro n m _ i
    fin_cases n <;> fin_cases m <;> fin_cases i <;> simp [Fin.sum_univ_two, Y, X]
  · rw [constraintH2_iff]
    intro n m _ l
    fin_cases n <;> fin_cases m <;> fin_cases l <;> simp [Fin.sum_univ_two, Y, X]
  · intro hG1
    have h01 := (constraintG1_iff Y X).mp hG1 0 1 (show (0 : Fin 2) < 1 from by decide)
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h01
    norm_num [Y, X] at h00
  · intro hG3
    have h01 := (UnitCommitment.isUnitBoxMatrix_iff (Y 0 1)).mp
      ((constraintG3_iff Y).mp hG3 0 1 (show (0 : Fin 2) < 1 from by decide)) 1 1
    norm_num [Y] at h01

private lemma finOne_F1_F2_F3 (φ : Fin 2 → ℝ) (X : Fin 1 → Fin 2 → ℝ) :
    let W : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![1]]
    ConstraintF1 (constellationOuterMatrix (constellationVec 1 φ)) W X ∧
      ConstraintF2 W ∧ ConstraintF3 1 W := by
  intro W
  refine ⟨?_, ?_, ?_⟩
  · rw [constraintF1_iff]
    intro n m hm
    fin_cases n
    fin_cases m
    exact absurd hm (lt_irrefl 0)
  · rw [constraintF2_iff]
    intro n m hm
    fin_cases n
    fin_cases m
    exact absurd hm (lt_irrefl 0)
  · rw [constraintF3_iff]
    intro n
    fin_cases n
    simp [W]

/-- Sharpness counterexample for the upper-triangular reduction (`D_1` necessary): when `D_2`,
`F_1`, `F_2`, and `F_3` hold on a fractional matrix `X` violating `D_1`, no `w` satisfies `D_3` and
`E_1`. -/
theorem not_proposition3_without_constraintD1 :
    let φ : Fin 2 → ℝ := ![0, Real.pi]
    let W : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![1]]
    let X : Fin 1 → Fin 2 → ℝ := ![ ![1 / 2, 1 / 2] ]
    ¬ ConstraintD1 X ∧ ConstraintD2 X ∧
      ConstraintF1 (constellationOuterMatrix (constellationVec 1 φ)) W X ∧
      ConstraintF2 W ∧ ConstraintF3 1 W ∧
      ¬ ∃ w : Fin 1 → ℂ, ConstraintD3 (constellationVec 1 φ) w X ∧ ConstraintE1 W w := by
  intro φ W X
  obtain ⟨hF1, hF2, hF3⟩ := finOne_F1_F2_F3 φ X
  refine ⟨?_, ?_, hF1, hF2, hF3, ?_⟩
  · intro hD1
    rcases (constraintD1_iff X).mp hD1 0 0 with h0 | h1 <;> norm_num [X] at *
  · rw [constraintD2_iff]
    intro n
    fin_cases n
    norm_num [Fin.sum_univ_two, X]
  · rintro ⟨w, hD3, hE1⟩
    have hw0 := (constraintD3_iff (constellationVec 1 φ) w X).mp hD3 0
    have hexp : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [mul_comm]
      exact Complex.exp_pi_mul_I
    have hwZero : w 0 = 0 := by
      rw [hw0, Fin.sum_univ_two]
      simp [constellationVec_apply, φ, X, hexp]
    have hW00 := (constraintE1_iff W w).mp hE1 0 0
    rw [hwZero, zero_mul] at hW00
    simp [W] at hW00

/-- Sharpness counterexample for the upper-triangular reduction (`D_2` necessary): when `D_1`,
`F_1`, `F_2`, and `F_3` hold on the zero matrix `X` violating `D_2`, no `w` satisfies `D_3` and
`E_1`. -/
theorem not_proposition3_without_constraintD2 :
    let φ : Fin 2 → ℝ := ![0, Real.pi]
    let W : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![1]]
    let X : Fin 1 → Fin 2 → ℝ := ![ ![0, 0] ]
    ConstraintD1 X ∧ ¬ ConstraintD2 X ∧
      ConstraintF1 (constellationOuterMatrix (constellationVec 1 φ)) W X ∧
      ConstraintF2 W ∧ ConstraintF3 1 W ∧
      ¬ ∃ w : Fin 1 → ℂ, ConstraintD3 (constellationVec 1 φ) w X ∧ ConstraintE1 W w := by
  intro φ W X
  obtain ⟨hF1, hF2, hF3⟩ := finOne_F1_F2_F3 φ X
  refine ⟨?_, ?_, hF1, hF2, hF3, ?_⟩
  · rw [constraintD1_iff]
    intro n l
    (fin_cases n; fin_cases l) <;> simp [X]
  · intro hD2
    have h0 := (constraintD2_iff X).mp hD2 0
    norm_num [Fin.sum_univ_two, X] at h0
  · rintro ⟨w, hD3, hE1⟩
    have hw0 := (constraintD3_iff (constellationVec 1 φ) w X).mp hD3 0
    have hwZero : w 0 = 0 := by
      rw [hw0, Fin.sum_univ_two]
      simp [X]
    have hW00 := (constraintE1_iff W w).mp hE1 0 0
    rw [hwZero, zero_mul] at hW00
    simp [W] at hW00

end WitnessesAndCounterexamples

end Papers.arxiv_2501_00201
