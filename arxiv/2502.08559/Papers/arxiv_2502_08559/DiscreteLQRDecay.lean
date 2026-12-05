module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Sperl, Luca Saluzzi, Dante Kalise,
   Lars Grüne, "Separable Approximations of Optimal Value Functions and Their Representation by
   Neural Networks", arXiv:2502.08559, https://arxiv.org/abs/2502.08559v2, DOI:
   https://doi.org/10.1137/25m173346x. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Optimization.Control.Riccati.SpatialDecay
public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2502_08559.TrigonometricBenchmarks
import PaperLib.Optimization.Control.DiscreteLyapunov.Detectable
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.Topology.Instances.Matrix
/-!
# Discrete-Time Linear Quadratic Regulation, DARE Spatial Decay, and S-NN Value Approximation

This module formalizes Subsection 4.1 (`sections/DARE.tex`) and the
discrete-time LQR bandwidth and singular-value results of Section 6 (`sections/NN_ocp.tex`,
lines 122–166) of *Separable approximations of high-dimensional functions with decaying
sensitivity* (`arXiv:2502.08559`):

1. **Schur power decay `\eqref{eq:expdecay}` and PSD DARE uniqueness (`DARE.tex` lines 6–23)**:
   spectral characterization of discrete-time stability, quantitative operator-norm power decay
   `‖C ^ k‖ ≤ κ * μ ^ k` and its converse, Discrete Algebraic Riccati Equation (`IsDARE`,
   `\eqref{eq_dare}`), equivalence with `Matrix.IsStabilizingDARE`, and
   `existsUnique_posSemidef_isDARE` under detectability of `(A, CFC.sqrt Q)`.
2. **Uniform discrete LQR families `(i)–(iv)` and Proposition 4.1 (`\label{prop.DecayP}`,
   `DARE.tex` lines 12–45)**: `hasSpatialExpDecay_iff_isSED`, `IsUniformDiscreteLQR` (zero
   bandedness assumption on `CFC.sqrt Q`), and network-size-independent spatial exponential decay
   for `P` and `Matrix.lqrGain A B R P` on bounded-ball-degree symmetric digraphs and
   `pathDigraph s`.
3. **`p`-banded digraphs (`DARE.tex` lines 44–45 & `NN_ocp.tex` lines 122–145, Figure 7)**:
   `bandwidthDigraph s p`, `bandwidthDigraph s 1 = pathDigraph s`, unit-ball bound `≤ 2 * p + 1`,
   and `maxNeighborhoodDim ≤ l * p + 1` with exact attainment `d = 4` (`p = 1, l = 3, 4 ≤ s`) and
   `d = 10` (`p = 3, l = 3, 10 ≤ s`).
4. **End-to-end discrete LQR S-NN representation and Remark 6.1 (`NN_ocp.tex` lines 146–166,
   Figure 8)**: quadratic decaying sensitivity, polynomial-size
   `logisticSigmoid` `SeparableNetParams` approximation, and a coupled
   tridiagonal discrete LQR family whose unique stabilizing DARE solution `P` is uniformly SED and
   strictly non-diagonal (`s ≥ 2`), yet satisfies `(P - 1).PosSemidef`,
   `∀ v, ‖v‖ ≤ ‖P.toEuclideanLin v‖`, and `P.rank = s` (no singular-value decay).

## Main declarations

- **Section 1**: `DecayingSensitivity.isSchurStable_iff_spectrum_norm_lt_one`,
  `DecayingSensitivity.exists_l2_opNorm_pow_le_of_spectrum_lt`,
  `DecayingSensitivity.forall_mem_spectrum_norm_le_of_l2_opNorm_pow_le`,
  `DecayingSensitivity.IsDARE`, `DecayingSensitivity.isDARE_def`, `DecayingSensitivity.isDARE_iff`,
  `DecayingSensitivity.isDARE_iff_riccatiStep_eq`,
  `DecayingSensitivity.isStabilizingDARE_iff_posSemidef_and_isDARE`,
  `DecayingSensitivity.existsUnique_posSemidef_isDARE`.
- **Section 2**: `DecayingSensitivity.sigmaBlock_eq_matrixBlock`,
  `DecayingSensitivity.hasSpatialExpDecay_iff_isSED`, `DecayingSensitivity.IsUniformDiscreteLQR`,
  `DecayingSensitivity.isUniformDiscreteLQR_def`, `DecayingSensitivity.isUniformDiscreteLQR_iff`,
  `DecayingSensitivity.posDef_of_posSemidef_sub_smul_one`,
  `DecayingSensitivity.exists_dare_isSED_of_boundedDegree`,
  `DecayingSensitivity.exists_dare_isSED_pathDigraph`.
- **Section 3**: `DecayingSensitivity.bandwidthDigraph`, `DecayingSensitivity.bandwidthDigraph_def`,
  `DecayingSensitivity.bandwidthDigraph_adj`, `DecayingSensitivity.bandwidthDigraph_one_eq`,
  `DecayingSensitivity.card_closedBall_one_bandwidthDigraph_le`,
  `DecayingSensitivity.maxNeighborhoodDim_bandwidthDigraph_le`,
  `DecayingSensitivity.maxNeighborhoodDim_bandwidthDigraph_eq`,
  `DecayingSensitivity.maxNeighborhoodDim_bandwidthDigraph_one_three`,
  `DecayingSensitivity.maxNeighborhoodDim_bandwidthDigraph_three_three`.
- **Section 4**: `DecayingSensitivity.c1NormOn_quadValue_le`,
  `DecayingSensitivity.exists_dare_decayingSensitivity_pathDigraph`,
  `DecayingSensitivity.exists_snn_logisticSigmoid_discreteLQR_pathDigraph`,
  `DecayingSensitivity.coupledTridiagStateMatrix`,
  `DecayingSensitivity.exists_coupled_tridiag_dare_no_svd_decay`,
  `DecayingSensitivity.witnesses_isDARE_and_isUniformDiscreteLQR`.

## Source correspondence

- `sections/DARE.tex`:
  `\eqref{eq:expdecay}` (`exists_l2_opNorm_pow_le_of_spectrum_lt`),
  `\eqref{eq_dare}` (`IsDARE`, `existsUnique_posSemidef_isDARE`, `IsUniformDiscreteLQR`),
  `\label{prop.DecayP}` (`exists_dare_isSED_pathDigraph`, `exists_dare_isSED_of_boundedDegree`).
- `sections/NN_ocp.tex`:
  `\label{fig:bandwidth3}` (`bandwidthDigraph`, `maxNeighborhoodDim_bandwidthDigraph_one_three`,
  `maxNeighborhoodDim_bandwidthDigraph_three_three`), `\label{fig:SVD}`
  (`coupledTridiagStateMatrix`, `exists_coupled_tridiag_dare_no_svd_decay`).

## Formalization Notes

None in `sections/DARE.tex` (for `V(x) = xᵀ P x`, the factor of `2` from `\label{cor:decay_P}`
documented in `DecayingSensitivity.lean` yields `τ ↦ (2 * C_P) * ρ ^ τ`).
-/

@[expose] public section
namespace Papers.arxiv_2502_08559
open Filter Finset Function Matrix Set Topology
open scoped ContDiff InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator NNReal Real
namespace DecayingSensitivity
/-! ### 1. Schur Stability, Power Bound `\eqref{eq:expdecay}`, and PSD DARE Uniqueness -/
section SchurAndDARE
private lemma l2_opNorm_tr_real {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]

/-- Spectral characterization of discrete-time (Schur) stability (`DARE.tex` Definition, lines 6–8):
a real square matrix `C` is Schur stable if and only if every complex eigenvalue of
`C.map (algebraMap ℝ ℂ)` has modulus strictly less than `1`. -/
theorem isSchurStable_iff_spectrum_norm_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) :
    C.IsSchurStable ↔ ∀ z ∈ spectrum ℂ (C.map (algebraMap ℝ ℂ)), ‖z‖ < 1 :=
  Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one

/-- **Quantitative exponential power bound `\eqref{eq:expdecay}`** (`DARE.tex` lines 9–11):
if `0 < μ` strictly exceeds the modulus of every complex eigenvalue of `C`, there exists `κ > 0`
such that `‖C ^ k‖ ≤ κ * μ ^ k` for all `k : ℕ` in the Euclidean spectral operator norm. -/
theorem exists_l2_opNorm_pow_le_of_spectrum_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hspec : ∀ z ∈ spectrum ℂ (C.map (algebraMap ℝ ℂ)), ‖z‖ < μ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ k : ℕ, ‖C ^ k‖ ≤ κ * μ ^ k := by
  let C_scaled : Matrix ι ι ℝ := μ⁻¹ • C
  have hscaled_schur : C_scaled.IsSchurStable := by
    rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
    intro w hw
    have hμc_ne : (((μ⁻¹ : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast inv_ne_zero hμ.ne'
    let u : ℂˣ := Units.mk0 (((μ⁻¹ : ℝ) : ℂ)) hμc_ne
    have hmap_eq : C_scaled.map Complex.ofRealHom = u • (C.map (algebraMap ℝ ℂ)) := by
      ext i j; simp [C_scaled, u, Units.smul_def]
    rw [hmap_eq, spectrum.unit_smul_eq_smul, Set.mem_smul_set] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    have hnorm_w : ‖u • z‖ = μ⁻¹ * ‖z‖ := by
      rw [Units.smul_def, norm_smul, show (u : ℂ) = ((μ⁻¹ : ℝ) : ℂ) from rfl,
        Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hμ.le)]
    rw [hnorm_w, inv_mul_lt_iff₀ hμ, mul_one]
    exact hspec z hz
  obtain ⟨κ, hκ1, ν, hν, hpow⟩ := hscaled_schur.exists_l2_opNorm_pow_bound
  refine ⟨κ, zero_lt_one.trans_le hκ1, fun k ↦ ?_⟩
  have hC_eq : C = μ • C_scaled := by
    dsimp [C_scaled]
    rw [smul_smul, mul_inv_cancel₀ hμ.ne', one_smul]
  have hCk : C ^ k = (μ ^ k) • (C_scaled ^ k) := by
    conv_lhs => rw [hC_eq]
    exact smul_pow μ C_scaled k
  rw [hCk, norm_smul, Real.norm_of_nonneg (pow_nonneg hμ.le k)]
  calc
    μ ^ k * ‖C_scaled ^ k‖ ≤ μ ^ k * (κ * ν ^ k) :=
      mul_le_mul_of_nonneg_left (hpow k) (pow_nonneg hμ.le k)
    _ ≤ μ ^ k * (κ * 1 ^ k) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hν.1.le hν.2.le k) (zero_le_one.trans hκ1))
        (pow_nonneg hμ.le k)
    _ = κ * μ ^ k := by ring

/-- Converse spectral bound to `\eqref{eq:expdecay}`: if `0 ≤ μ` and `‖C ^ k‖ ≤ κ * μ ^ k` for all
`k : ℕ`, then every complex eigenvalue of `C` has modulus at most `μ`; in particular, if
`μ ∈ Set.Ioo 0 1`, then `C` is Schur stable. -/
theorem forall_mem_spectrum_norm_le_of_l2_opNorm_pow_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) {κ μ : ℝ} (hμ : 0 ≤ μ) (hpow : ∀ k : ℕ, ‖C ^ k‖ ≤ κ * μ ^ k) :
    ∀ z ∈ spectrum ℂ (C.map (algebraMap ℝ ℂ)), ‖z‖ ≤ μ := by
  intro z hz
  by_contra! hgt
  let ν : ℝ := (μ + ‖z‖) / 2
  have hν_pos : 0 < ν := by dsimp [ν]; linarith
  have hμ_lt_ν : μ < ν := by dsimp [ν]; linarith
  have hν_lt_z : ν < ‖z‖ := by dsimp [ν]; linarith
  let C_scaled : Matrix ι ι ℝ := ν⁻¹ • C
  have hscaled_schur : C_scaled.IsSchurStable := by
    rw [Matrix.isSchurStable_iff_exists_mulVec_norm_bound]
    refine ⟨max 1 κ, zero_lt_one.trans_le (le_max_left 1 κ), (μ / ν + 1) / 2, ?_, fun k x ↦ ?_⟩
    · have hdiv_lt : μ / ν < 1 := (div_lt_one hν_pos).mpr hμ_lt_ν
      have hdiv_nn : 0 ≤ μ / ν := div_nonneg hμ hν_pos.le
      exact ⟨by linarith, by linarith⟩
    · have hpow_sc : ‖C_scaled ^ k‖ ≤ max 1 κ * ((μ / ν + 1) / 2) ^ k := by
        have hdiv_lt : μ / ν < 1 := (div_lt_one hν_pos).mpr hμ_lt_ν
        have hdiv_nn : 0 ≤ μ / ν := div_nonneg hμ hν_pos.le
        have hdiv_le : μ / ν ≤ (μ / ν + 1) / 2 := by linarith
        have hcs : C_scaled ^ k = (ν⁻¹ ^ k) • (C ^ k) := smul_pow ν⁻¹ C k
        rw [hcs, norm_smul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hν_pos.le) k)]
        calc
          (ν⁻¹) ^ k * ‖C ^ k‖ ≤ (ν⁻¹) ^ k * (κ * μ ^ k) :=
            mul_le_mul_of_nonneg_left (hpow k) (pow_nonneg (inv_nonneg.mpr hν_pos.le) k)
          _ = κ * (μ / ν) ^ k := by rw [div_eq_mul_inv, mul_pow]; ring
          _ ≤ max 1 κ * ((μ / ν + 1) / 2) ^ k := by
            have hκ_nn : 0 ≤ κ := by
              have h0 : ‖C ^ 0‖ ≤ κ * μ ^ 0 := hpow 0
              rw [pow_zero, pow_zero, mul_one] at h0
              exact (norm_nonneg _).trans h0
            exact mul_le_mul (le_max_right 1 κ) (pow_le_pow_left₀ hdiv_nn hdiv_le k)
              (pow_nonneg hdiv_nn k) (zero_le_one.trans (le_max_left 1 κ))
      exact ((C_scaled ^ k).l2_opNorm_mulVec (WithLp.toLp 2 x)).trans
        (mul_le_mul_of_nonneg_right hpow_sc (norm_nonneg (WithLp.toLp 2 x)))
  have hνc_ne : (((ν⁻¹ : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast inv_ne_zero hν_pos.ne'
  let u : ℂˣ := Units.mk0 (((ν⁻¹ : ℝ) : ℂ)) hνc_ne
  have hmem_sc : (u • z) ∈ spectrum ℂ (C_scaled.map Complex.ofRealHom) := by
    have hmap_eq : C_scaled.map Complex.ofRealHom = u • (C.map (algebraMap ℝ ℂ)) := by
      ext i j; simp [C_scaled, u, Units.smul_def]
    rw [hmap_eq, spectrum.unit_smul_eq_smul, Set.mem_smul_set]
    exact ⟨z, hz, rfl⟩
  have hlt1 :=
    (Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hscaled_schur) _ hmem_sc
  rw [Units.smul_def, norm_smul, show (u : ℂ) = ((ν⁻¹ : ℝ) : ℂ) from rfl,
    Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hν_pos.le),
    inv_mul_lt_iff₀ hν_pos, mul_one] at hlt1
  linarith

/-- Corollary of `\eqref{eq:expdecay}` converse: if `μ ∈ (0, 1)` and `‖C ^ k‖ ≤ κ * μ ^ k` for all
`k : ℕ`, then `C` is Schur stable (`C.IsSchurStable`). -/
theorem isSchurStable_of_l2_opNorm_pow_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} {κ μ : ℝ} (hμ : μ ∈ Set.Ioo 0 1) (hpow : ∀ k : ℕ, ‖C ^ k‖ ≤ κ * μ ^ k) :
    C.IsSchurStable := by
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  intro z hz
  exact (forall_mem_spectrum_norm_le_of_l2_opNorm_pow_le C hμ.1.le hpow z hz).trans_lt hμ.2

/-- Verbatim **Discrete Algebraic Riccati Equation (`DARE`, `\eqref{eq_dare}`)**:
`P = Aᵀ * P * A - Aᵀ * P * B * (R + Bᵀ * P * B)⁻¹ * Bᵀ * P * A + Q`. -/
def IsDARE {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) : Prop :=
  P = Aᵀ * P * A - Aᵀ * P * B * (R + Bᵀ * P * B)⁻¹ * Bᵀ * P * A + Q

lemma isDARE_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) :
    IsDARE A B Q R P = (P = Aᵀ * P * A - Aᵀ * P * B * (R + Bᵀ * P * B)⁻¹ * Bᵀ * P * A + Q) := rfl
@[simp, grind =] theorem isDARE_iff {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P : Matrix n n ℝ} :
    IsDARE A B Q R P ↔ P = Aᵀ * P * A - Aᵀ * P * B * (R + Bᵀ * P * B)⁻¹ * Bᵀ * P * A + Q := .rfl
/-- Exact bridge between `IsDARE` (`\eqref{eq_dare}`) and `Matrix.riccatiStep A B Q R P = P`. -/
theorem isDARE_iff_riccatiStep_eq {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P : Matrix n n ℝ} :
    IsDARE A B Q R P ↔ Matrix.riccatiStep A B Q R P = P := by
  rw [isDARE_iff, Matrix.riccatiStep_def, Matrix.lqrControlHessian_def]
  have halg : Q + Aᵀ * P * A - Aᵀ * P * B * (R + Bᵀ * P * B)⁻¹ * (Bᵀ * P * A) =
      Aᵀ * P * A - Aᵀ * P * B * (R + Bᵀ * P * B)⁻¹ * Bᵀ * P * A + Q := by
    simp only [Matrix.mul_assoc]; abel
  rw [halg, eq_comm]
/-- For any positive-semidefinite real matrix `Q`, its continuous-functional-calculus square root
`CFC.sqrt Q` is symmetric and satisfies `(CFC.sqrt Q)ᵀ * CFC.sqrt Q = Q` and
`‖CFC.sqrt Q‖ = √‖Q‖`. -/
theorem transpose_cfcSqrt_mul_self_and_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) :
    (CFC.sqrt Q).IsSymm ∧ (CFC.sqrt Q)ᵀ * CFC.sqrt Q = Q ∧ ‖CFC.sqrt Q‖ = √‖Q‖ := by
  have hsymm : (CFC.sqrt Q).IsSymm :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian.isSymm
  exact ⟨hsymm, by rw [hsymm.eq]; exact CFC.sqrt_mul_sqrt_self Q hQ.nonneg,
    CFC.norm_sqrt Q hQ.nonneg⟩
private lemma exists_augmented_output_stein_aux {n m p : Type*} [Fintype n] [Fintype m]
    [Fintype p] (A : Matrix n n ℝ) (C : Matrix p n ℝ) (K : Matrix m n ℝ)
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} (hR : R.PosDef)
    (hstein : Matrix.steinLinearMap A P = Cᵀ * C + Kᵀ * R * K) :
    ∃ μ : ℝ, 0 < μ ∧ √μ ≠ 0 ∧
      (Matrix.steinLinearMap A P -
        (Matrix.fromRows C (√μ • K))ᵀ * Matrix.fromRows C (√μ • K)).PosSemidef := by
  classical
  obtain ⟨μ, _, hμ_pos, _, hbds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ R) continuous_const fun _ ↦ hR
  have hRμ : (R - μ • (1 : Matrix m m ℝ)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (hR.isHermitian.isSymm.sub (Matrix.isSymm_one.smul μ)))
      fun x ↦ ?_
    have hnorm_sq : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ m)‖ ^ 2 = x ⬝ᵥ x := by
      simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
    have hlo : μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (R *ᵥ x) := by
      simpa [hnorm_sq, Matrix.toQuadraticForm'_apply] using (hbds () (WithLp.toLp 2 x)).1
    simpa [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, sub_nonneg] using hlo
  refine ⟨μ, hμ_pos, (Real.sqrt_pos.mpr hμ_pos).ne', ?_⟩
  have hDTD :
      (Matrix.fromRows C (√μ • K))ᵀ * Matrix.fromRows C (√μ • K) = Cᵀ * C + μ • (Kᵀ * K) := by
    rw [Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows, Matrix.transpose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hμ_pos.le]
  have hdiff :
      Matrix.steinLinearMap A P - (Matrix.fromRows C (√μ • K))ᵀ * Matrix.fromRows C (√μ • K) =
        Kᵀ * (R - μ • 1) * K := by
    rw [hstein, hDTD, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul]; abel
  rw [hdiff, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hRμ.conjTranspose_mul_mul_same K
/-- **Equivalence between stabilizing DARE solutions and positive-semidefinite DARE solutions under
detectability of `(A, CFC.sqrt Q)`**: if `Q.PosSemidef`, `R.PosDef`, and `(A, CFC.sqrt Q)` is
detectable (`DARE.tex` condition iii), then every positive-semidefinite solution `P` of
`IsDARE A B Q R P` automatically stabilizes `A - B * Matrix.lqrGain A B R P`. -/
theorem isStabilizingDARE_iff_posSemidef_and_isDARE {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hdet : Matrix.IsDetectable A (CFC.sqrt Q)) :
    Matrix.IsStabilizingDARE A B Q R P ↔ P.PosSemidef ∧ IsDARE A B Q R P := by
  rw [Matrix.isStabilizingDARE_iff, isDARE_iff_riccatiStep_eq]
  refine ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨hP_psd, hdare⟩ ↦ ⟨hP_psd, hdare, ?_⟩⟩
  obtain ⟨-, hQ_fac, -⟩ := transpose_cfcSqrt_mul_self_and_norm hQ
  let C : Matrix n n ℝ := CFC.sqrt Q
  let Kstar := Matrix.lqrGain A B R P
  let Astar := A - B * Kstar
  have hstein := Matrix.steinLinearMap_of_dare hQ hR hP_psd hdare
  rw [← hQ_fac] at hstein
  obtain ⟨μ, -, hsqrt_ne, hsteinD⟩ := exists_augmented_output_stein_aux Astar C Kstar hR hstein
  obtain ⟨L, hL⟩ := Matrix.isDetectable_iff.mp hdet
  have hdetD : Matrix.IsDetectable Astar (Matrix.fromRows C (√μ • Kstar)) := by
    rw [Matrix.isDetectable_iff]
    refine ⟨Matrix.fromCols L (-(√μ)⁻¹ • B), ?_⟩
    have hLD :
        Matrix.fromCols L (-(√μ)⁻¹ • B) * Matrix.fromRows C (√μ • Kstar) = L * C - B * Kstar := by
      rw [Matrix.fromCols_mul_fromRows, Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul,
        inv_mul_cancel₀ hsqrt_ne, neg_one_smul, sub_eq_add_neg]
    have hcl : Astar - Matrix.fromCols L (-(√μ)⁻¹ • B) * Matrix.fromRows C (√μ • Kstar) =
        A - L * C := by
      rw [hLD]; dsimp only [Astar]; abel
    rwa [hcl]
  exact Matrix.isSchurStable_of_posSemidef_steinLinearMap_sub_of_isDetectable
    hP_psd hsteinD hdetD

/-- **Existence and uniqueness of the positive-semidefinite DARE solution**: under `Q.PosSemidef`,
`R.PosDef`, `Matrix.IsStabilizable A B`, and `Matrix.IsDetectable A (CFC.sqrt Q)`, there exists a
unique positive-semidefinite matrix `P` solving `\eqref{eq_dare}` (`IsDARE A B Q R P`), and it
coincides with the unique stabilizing DARE solution. -/
theorem existsUnique_posSemidef_isDARE {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hstab : Matrix.IsStabilizable A B)
    (hdet : Matrix.IsDetectable A (CFC.sqrt Q)) :
    ∃! P : Matrix n n ℝ, P.PosSemidef ∧ IsDARE A B Q R P := by
  obtain ⟨-, hQ_fac, -⟩ := transpose_cfcSqrt_mul_self_and_norm hQ
  obtain ⟨P, hP_stab, hP_uniq⟩ := Matrix.existsUnique_isStabilizingDARE hR hstab hdet
  rw [hQ_fac] at hP_stab hP_uniq
  exact ⟨P, (isStabilizingDARE_iff_posSemidef_and_isDARE hQ hR hdet).mp hP_stab, fun P' hP' ↦
    hP_uniq P' ((isStabilizingDARE_iff_posSemidef_and_isDARE hQ hR hdet).mpr hP')⟩

end SchurAndDARE

/-! ### 2. Uniform Discrete LQR Families `(i)–(iv)`, Feedback Gain SED, and Proposition 4.1 -/

section UniformDiscreteLQR

/-- Exact equality between `Matrix.sigmaBlock P i j` and `matrixBlock P i j` on multi-agent
sigma-indexed matrices. -/
@[simp, grind =] theorem sigmaBlock_eq_matrixBlock {s : ℕ} {n : Fin s → ℕ}
    (P : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ) (i j : Fin s) :
    Matrix.sigmaBlock P i j = matrixBlock P i j := rfl

/-- Exact bridge between `Matrix.HasSpatialExpDecay G C ρ P` and `IsSED G C ρ P` whenever
`0 < C` and `ρ ∈ Set.Ioo 0 1`. -/
theorem hasSpatialExpDecay_iff_isSED {s : ℕ} {n : Fin s → ℕ} {G : Digraph (Fin s)}
    {C ρ : ℝ} (hC : 0 < C) (hρ : ρ ∈ Set.Ioo 0 1)
    (P : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ) :
    Matrix.HasSpatialExpDecay G C ρ P ↔ IsSED G C ρ P := by
  rw [Matrix.hasSpatialExpDecay_iff, isSED_iff]
  refine ⟨fun ⟨_, _, htop, hfin⟩ ↦ ⟨hC, hρ, fun i j ↦ ?_⟩,
    fun ⟨_, _, hall⟩ ↦ ⟨hC.le, hρ, fun i j hij ↦ ?_, fun i j d hed ↦ ?_⟩⟩
  · cases hed : G.edist i j with
    | top =>
      have h0 : matrixBlock P i j = 0 := sigmaBlock_eq_matrixBlock P i j ▸ htop i j hed
      rw [h0, norm_zero, evalClassLENat_top]
    | coe d =>
      rw [evalClassLENat_coe, Real.rpow_natCast]
      exact sigmaBlock_eq_matrixBlock P i j ▸ hfin i j d hed
  · have hle := hall i j
    rw [hij, evalClassLENat_top] at hle
    exact norm_le_zero_iff.mp (sigmaBlock_eq_matrixBlock P i j ▸ hle)
  · have hle := hall i j
    rw [hed, evalClassLENat_coe, Real.rpow_natCast] at hle
    exact sigmaBlock_eq_matrixBlock P i j ▸ hle

/-- Verbatim **Uniform Discrete-Time LQR Hypothesis Bundle (`DARE.tex` conditions `i)–iv)`,
lines 12–18)**:
- `(i)` `‖A‖ ≤ L ∧ ‖B‖ ≤ L ∧ ‖Q‖ ≤ L ∧ ‖R‖ ≤ L`,
- `(ii)` `∃ K_stab, ‖K_stab‖ ≤ L ∧ ∀ k : ℕ, ‖(A - B * K_stab) ^ k‖ ≤ κ * μ ^ k`,
- `(iii)` `Q.PosSemidef` and `∃ K_det, ‖K_det‖ ≤ L` with
  `∀ k : ℕ, ‖((A - K_det * CFC.sqrt Q)ᵀ) ^ k‖ ≤ κ * μ ^ k`,
- `(iv)` `(R - η • 1).PosSemidef`. -/
def IsUniformDiscreteLQR {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (L η κ μ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ) :
    Prop :=
  (‖A‖ ≤ L ∧ ‖B‖ ≤ L ∧ ‖Q‖ ≤ L ∧ ‖R‖ ≤ L) ∧
    (∃ K_stab : Matrix m n ℝ, ‖K_stab‖ ≤ L ∧ ∀ k : ℕ, ‖(A - B * K_stab) ^ k‖ ≤ κ * μ ^ k) ∧
    (Q.PosSemidef ∧
      ∃ K_det : Matrix n n ℝ, ‖K_det‖ ≤ L ∧
        ∀ k : ℕ, ‖((A - K_det * CFC.sqrt Q)ᵀ) ^ k‖ ≤ κ * μ ^ k) ∧
    (R - η • (1 : Matrix m m ℝ)).PosSemidef

lemma isUniformDiscreteLQR_def {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] (L η κ μ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) :
    IsUniformDiscreteLQR L η κ μ A B Q R =
      ((‖A‖ ≤ L ∧ ‖B‖ ≤ L ∧ ‖Q‖ ≤ L ∧ ‖R‖ ≤ L) ∧
        (∃ K_stab : Matrix m n ℝ, ‖K_stab‖ ≤ L ∧ ∀ k : ℕ, ‖(A - B * K_stab) ^ k‖ ≤ κ * μ ^ k) ∧
        (Q.PosSemidef ∧
          ∃ K_det : Matrix n n ℝ, ‖K_det‖ ≤ L ∧
            ∀ k : ℕ, ‖((A - K_det * CFC.sqrt Q)ᵀ) ^ k‖ ≤ κ * μ ^ k) ∧
        (R - η • (1 : Matrix m m ℝ)).PosSemidef) := rfl

@[simp, grind =] theorem isUniformDiscreteLQR_iff {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {L η κ μ : ℝ} {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} :
    IsUniformDiscreteLQR L η κ μ A B Q R ↔
      (‖A‖ ≤ L ∧ ‖B‖ ≤ L ∧ ‖Q‖ ≤ L ∧ ‖R‖ ≤ L) ∧
        (∃ K_stab : Matrix m n ℝ, ‖K_stab‖ ≤ L ∧ ∀ k : ℕ, ‖(A - B * K_stab) ^ k‖ ≤ κ * μ ^ k) ∧
        (Q.PosSemidef ∧
          ∃ K_det : Matrix n n ℝ, ‖K_det‖ ≤ L ∧
            ∀ k : ℕ, ‖((A - K_det * CFC.sqrt Q)ᵀ) ^ k‖ ≤ κ * μ ^ k) ∧
        (R - η • (1 : Matrix m m ℝ)).PosSemidef := .rfl

/-- Condition `(iv)` `(R - η • 1).PosSemidef` with `0 < η` automatically implies both `R.IsSymm`
and `R.PosDef`. -/
theorem posDef_of_posSemidef_sub_smul_one {m : Type*} [DecidableEq m]
    {R : Matrix m m ℝ} {η : ℝ} (hη : 0 < η) (hlo : (R - η • (1 : Matrix m m ℝ)).PosSemidef) :
    R.IsSymm ∧ R.PosDef := by
  have hpd_eta : (η • (1 : Matrix m m ℝ)).PosDef := Matrix.PosDef.one.smul hη
  have hReq : R = η • (1 : Matrix m m ℝ) + (R - η • (1 : Matrix m m ℝ)) := by abel
  have hR_pd : R.PosDef := hReq ▸ hpd_eta.add_posSemidef hlo
  exact ⟨hR_pd.isHermitian.isSymm, hR_pd⟩

/-- Every system satisfying `IsUniformDiscreteLQR L η κ μ A B Q R` with `0 < η` and
`μ ∈ Set.Ioo 0 1` admits a **unique** positive-semidefinite DARE solution `P`. -/
theorem IsUniformDiscreteLQR.existsUnique_posSemidef_isDARE {n m : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] {L η κ μ : ℝ} {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hη : 0 < η)
    (hμ : μ ∈ Set.Ioo 0 1) (hunif : IsUniformDiscreteLQR L η κ μ A B Q R) :
    ∃! P : Matrix n n ℝ, P.PosSemidef ∧ IsDARE A B Q R P := by
  obtain ⟨_, ⟨K_stab, _, hstab_pow⟩, ⟨hQ, K_det, _, hdet_pow⟩, hR_lo⟩ :=
    isUniformDiscreteLQR_iff.mp hunif
  have hR_pd : R.PosDef := (posDef_of_posSemidef_sub_smul_one hη hR_lo).2
  have hstab : Matrix.IsStabilizable A B :=
    ⟨K_stab, isSchurStable_of_l2_opNorm_pow_le hμ hstab_pow⟩
  have hdet : Matrix.IsDetectable A (CFC.sqrt Q) := by
    rw [Matrix.isDetectable_iff]
    refine ⟨K_det, isSchurStable_of_l2_opNorm_pow_le (κ := κ) hμ fun k ↦ ?_⟩
    rw [← l2_opNorm_tr_real, Matrix.transpose_pow]
    exact hdet_pow k
  exact DecayingSensitivity.existsUnique_posSemidef_isDARE hQ hR_pd hstab hdet

private lemma outDegree_le_card_ball_one {s : ℕ} {G : Digraph (Fin s)} {Δ : ℕ}
    (hball : ∀ i : Fin s, (Matrix.digraphClosedBall G i 1).card ≤ Δ)
    (v : Fin s) : G.outDegree v ≤ Δ := by
  have hnc : (Set.toFinite (G.outNeighborSet v)).toFinset.card = G.outDegree v := by
    rw [G.outDegree_eq_ncard, ← Set.ncard_coe_finset]; congr 1; ext; simp
  rw [← hnc]
  have hsub : (Set.toFinite (G.outNeighborSet v)).toFinset ⊆ Matrix.digraphClosedBall G v 1 := by
    intro w hw
    rw [Set.Finite.mem_toFinset, Digraph.mem_outNeighborSet_iff] at hw
    exact Matrix.mem_digraphClosedBall_iff.mpr (Digraph.edist_le_of_adj hw)
  exact (Finset.card_le_card hsub).trans (hball v)

/-- **Uniform Network-Size-Independent Spatial Exponential Decay for Bounded-Degree Discrete LQR
Families (`DARE.tex` lines 24–45)**:
for any block bandwidth `b ≥ 1`, unit-ball degree bound `Δ : ℕ`, and uniform parameters `0 < L`,
`0 < η`, `0 < κ`, `μ ∈ (0, 1)`, there exist constants `0 < C_P`, `0 < C_K`, and `ρ ∈ (0, 1)`
**completely independent** of the number of subsystems `s` and subsystem dimensions `n, m` such
that for every symmetric digraph `G : Digraph (Fin s)` with
`(Matrix.digraphClosedBall G i 1).card ≤ Δ`, every `b`-block-banded tuple `(A, B, Q, R)`
satisfying `IsUniformDiscreteLQR L η κ μ A B Q R` (with **no** bandedness assumption on
`CFC.sqrt Q`), and every positive-semidefinite solution `P` of `\eqref{eq_dare}`, `P` satisfies
`IsSED G C_P ρ P` and the optimal feedback gain `Matrix.lqrGain A B R P` satisfies
`Matrix.HasSpatialExpDecay G C_K ρ`. -/
theorem exists_dare_isSED_of_boundedDegree {b : ℕ} (hb : 1 ≤ b) (Δ : ℕ)
    {L η κ μ : ℝ} (hL : 0 < L) (hη : 0 < η) (hκ : 0 < κ) (hμ : μ ∈ Set.Ioo 0 1) :
    ∃ (C_P C_K ρ : ℝ), 0 < C_P ∧ 0 < C_K ∧ ρ ∈ Set.Ioo 0 1 ∧
      ∀ (s : ℕ) (n m : Fin s → ℕ) (G : Digraph (Fin s)),
        G.IsSymmetric →
        (∀ i : Fin s, (Matrix.digraphClosedBall G i 1).card ≤ Δ) →
        ∀ (A : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ)
          (B : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (m j)) ℝ)
          (Q : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ)
          (R : Matrix (Σ j : Fin s, Fin (m j)) (Σ j : Fin s, Fin (m j)) ℝ)
          (P : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ),
          Matrix.IsGraphBlockBanded G b A →
          Matrix.IsGraphBlockBanded G b B →
          Matrix.IsGraphBlockBanded G b Q →
          Matrix.IsGraphBlockBanded G b R →
          IsUniformDiscreteLQR L η κ μ A B Q R →
          P.PosSemidef →
          IsDARE A B Q R P →
          IsSED G C_P ρ P ∧ Matrix.HasSpatialExpDecay G C_K ρ (Matrix.lqrGain A B R P) := by
  let L₁ : ℝ := max 1 L
  let κ₁ : ℝ := max 1 κ
  have hL₁_pos : 0 < L₁ := hL.trans_le (le_max_right 1 L)
  have hκ₁_pos : 0 < κ₁ := hκ.trans_le (le_max_right 1 κ)
  have hκ₁_ge : 1 ≤ κ₁ := le_max_left 1 κ
  let M_hi : ℝ := 3 * L₁ + 2
  let α : ℝ := Matrix.lqrKKTCoercivityAlpha L₁ η κ₁ μ
  obtain ⟨hα_pos, hα_le_3L⟩ := Matrix.lqrKKTCoercivityAlpha_pos hL₁_pos.le hη hκ₁_ge hμ
  have hα_le_M : α ≤ M_hi := by dsimp [M_hi]; linarith
  have hM_pos : 0 < M_hi := hα_pos.trans_le hα_le_M
  let μ_kkt : ℝ := M_hi ^ 2 / (M_hi ^ 2 + α ^ 2)
  have hμ_kkt : μ_kkt ∈ Set.Ioo 0 1 := by
    dsimp [μ_kkt]
    exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by nlinarith [sq_pos_of_pos hα_pos])⟩
  let ρ : ℝ := μ_kkt ^ ((1 : ℝ) / ((2 * b : ℕ) : ℝ))
  have hb_pos : (0 : ℝ) < ((2 * b : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * b)
  have hρ_mem : ρ ∈ Set.Ioo 0 1 :=
    ⟨Real.rpow_pos_of_pos hμ_kkt.1 _,
      Real.rpow_lt_one hμ_kkt.1.le hμ_kkt.2 (one_div_pos.mpr hb_pos)⟩
  let B_b : ℝ := ((Δ : ℝ) + 1) ^ b
  let C_Hinv : ℝ := B_b * (α ^ 2)⁻¹ * M_hi * (ρ⁻¹) ^ b
  let C_K : ℝ := B_b * C_Hinv * L₁ * (ρ⁻¹) ^ b
  let C_P : ℝ := L₁ * (ρ⁻¹) ^ b + B_b * L₁ * C_K * (ρ⁻¹) ^ b
  have hρ_pos : 0 < ρ := hρ_mem.1
  have hCK_pos : 0 < C_K := by dsimp [C_K, C_Hinv, B_b]; positivity
  have hCP_pos : 0 < C_P := by dsimp [C_P, B_b]; positivity
  refine ⟨C_P, C_K, ρ, hCP_pos, hCK_pos, hρ_mem,
    fun s n m G hsymm hball A B Q R P hA_band hB_band hQ_band hR_band hunif hP_psd hP_dare ↦ ?_⟩
  obtain ⟨⟨hA_n, hB_n, hQ_n, hR_n⟩, ⟨K_stab, hKs_n, hstab_pow⟩, ⟨hQ_psd, K_det, hKd_n, hdet_pow⟩,
    hR_lo⟩ := isUniformDiscreteLQR_iff.mp hunif
  have hR_pd : R.PosDef := (posDef_of_posSemidef_sub_smul_one hη hR_lo).2
  have hΔ : ∀ v : Fin s, G.outDegree v ≤ Δ := outDegree_le_card_ball_one hball
  have hrev : G.reverse = G := Digraph.isSymmetric_iff_reverse_eq.mp hsymm
  have hball_b : ∀ v : Fin s, ((Matrix.digraphClosedBall G v b).card : ℝ) ≤ B_b := fun v ↦ by
    dsimp [B_b]; exact_mod_cast Matrix.card_digraphClosedBall_le_pow hΔ v b
  have hball_in_b : ∀ v : Fin s, ((Matrix.digraphClosedBall G.reverse v b).card : ℝ) ≤ B_b :=
    fun v ↦ by rw [hrev]; exact hball_b v
  -- Properties of `C := CFC.sqrt Q`: `Cᵀ * C = Q` and `‖C‖ ≤ L₁` (no bandedness needed for `C`!)
  let C := CFC.sqrt Q
  obtain ⟨_, hC_fac, hC_norm_eq⟩ := transpose_cfcSqrt_mul_self_and_norm hQ_psd
  have hL_le_L₁ : L ≤ L₁ := le_max_right 1 L
  have hC_norm : ‖C‖ ≤ L₁ := by
    rw [hC_norm_eq]
    have hQ_le_L₁ : ‖Q‖ ≤ L₁ := hQ_n.trans hL_le_L₁
    have h1_le_L₁ : 1 ≤ L₁ := le_max_left 1 L
    calc
      √‖Q‖ ≤ √(L₁ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [norm_nonneg Q])
      _ = L₁ := Real.sqrt_sq hL₁_pos.le
  have hstab_pow₁ : ∀ k : ℕ, ‖(A - B * K_stab) ^ k‖ ≤ κ₁ * μ ^ k := fun k ↦
    (hstab_pow k).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 κ) (pow_nonneg hμ.1.le k))
  have hdet_pow₁ : ∀ k : ℕ, ‖(A - K_det * C) ^ k‖ ≤ κ₁ * μ ^ k := fun k ↦ by
    rw [← l2_opNorm_tr_real, Matrix.transpose_pow]
    exact (hdet_pow k).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 κ) (pow_nonneg hμ.1.le k))
  -- Finite-horizon KKT inverse spatial decay for every horizon `N + 1`:
  have hiter_sed : ∀ N : ℕ,
      Matrix.HasSpatialExpDecay G C_K ρ (Matrix.lqrGain A B R (Matrix.riccatiIter A B Q R 0 N)) ∧
        Matrix.HasSpatialExpDecay G C_P ρ (Matrix.riccatiIter A B Q R 0 (N + 1)) := fun N ↦ by
    let H := Matrix.lqrKKTMatrix A B Q R (N + 1)
    have hH_band : Matrix.IsGraphBlockBanded G b H :=
      Matrix.isGraphBlockBanded_lqrKKTMatrix hsymm hA_band hB_band hQ_band hR_band (N + 1)
    have hH_upper : ‖H‖ ≤ M_hi :=
      Matrix.lqrKKTMatrix_opNorm_le hL₁_pos.le (hA_n.trans hL_le_L₁) (hB_n.trans hL_le_L₁)
        (hQ_n.trans hL_le_L₁) (hR_n.trans hL_le_L₁) (N + 1)
    have hH_coerc : ∀ z, α * ‖z‖ ≤ ‖H.toEuclideanLin z‖ := fun z ↦ by
      have hc := Matrix.lqrKKTMatrix_coercive hL₁_pos.le hη hκ₁_ge hμ
        (hB_n.trans hL_le_L₁) hC_norm (hR_n.trans hL_le_L₁)
        (hKs_n.trans hL_le_L₁) (hKd_n.trans hL_le_L₁) hR_lo hstab_pow₁ hdet_pow₁ (N + 1) z
      have hH_eq : Matrix.lqrKKTMatrix A B (Cᵀ * C) R (N + 1) = H := by rw [hC_fac]
      rwa [hH_eq] at hc
    obtain ⟨hH_unit, hHinv_sed⟩ :=
      hH_band.hasSpatialExpDecay_inv_of_norm_bounds hsymm hΔ hb hα_pos hα_le_M hH_upper hH_coerc
    have hHinv_sed' : Matrix.HasSpatialExpDecay G C_Hinv ρ H⁻¹ := hHinv_sed
    let E_A := Matrix.lqrKKTInitCostateEmb
      (V := Fin s) (ι := fun j ↦ Fin (n j)) (κ := fun j ↦ Fin (m j)) N * A
    have hEA_band : Matrix.IsGraphBlockBanded G b E_A := by
      simpa using (Matrix.isGraphBlockBanded_lqrKKTInitCostateEmb G 0 N).mul hA_band
    have hEA_norm : ‖E_A‖ ≤ L₁ := by
      calc
        ‖E_A‖ ≤ ‖Matrix.lqrKKTInitCostateEmb
            (V := Fin s) (ι := fun j ↦ Fin (n j)) (κ := fun j ↦ Fin (m j)) N‖ * ‖A‖ :=
          Matrix.l2_opNorm_mul _ _
        _ ≤ 1 * L₁ := mul_le_mul (Matrix.l2_opNorm_lqrKKTInitCostateEmb_le_one N)
            (hA_n.trans hL_le_L₁) (norm_nonneg _) zero_le_one
        _ = L₁ := one_mul L₁
    have hprod_sed : Matrix.HasSpatialExpDecay G C_K ρ (H⁻¹ * E_A) :=
      hHinv_sed'.mul_isGraphBlockBanded hEA_band hL₁_pos.le hEA_norm (by positivity) hball_in_b
    obtain ⟨hK_eq, hP_eq⟩ :=
      Matrix.riccatiIter_and_lqrGain_eq_of_lqrKKTMatrix_inv hQ_psd hR_pd N hH_unit
    have hK_sed : Matrix.HasSpatialExpDecay G C_K ρ
        (Matrix.lqrGain A B R (Matrix.riccatiIter A B Q R 0 N)) := by
      rw [hK_eq, Matrix.mul_assoc]
      exact hprod_sed.lqrKKTInitControlProj_mul
    have hP_sed : Matrix.HasSpatialExpDecay G C_P ρ (Matrix.riccatiIter A B Q R 0 (N + 1)) := by
      rw [hP_eq, Matrix.mul_assoc (Matrix.lqrKKTInitCostateProj N)]
      have hcostate_sed := hprod_sed.lqrKKTInitCostateProj_mul
      have hAt_prod_sed : Matrix.HasSpatialExpDecay G (B_b * L₁ * C_K * (ρ⁻¹) ^ b) ρ
          (Aᵀ * (Matrix.lqrKKTInitCostateProj N * (H⁻¹ * E_A))) :=
        (hA_band.transpose hsymm).mul_hasSpatialExpDecay hL₁_pos.le
          ((l2_opNorm_tr_real A).trans_le (hA_n.trans hL_le_L₁)) hcostate_sed
          (by positivity) hball_b
      have hQ_sed : Matrix.HasSpatialExpDecay G (L₁ * (ρ⁻¹) ^ b) ρ Q :=
        hQ_band.hasSpatialExpDecay hL₁_pos.le (hQ_n.trans hL_le_L₁) hρ_mem
      have hsub_sed := hQ_sed.sub hAt_prod_sed
      rwa [max_self] at hsub_sed
    exact ⟨hK_sed, hP_sed⟩
  -- Infinite-horizon limit `N → ∞` and uniqueness of PSD DARE solution:
  have hstab_pair : Matrix.IsStabilizable A B :=
    ⟨K_stab, isSchurStable_of_l2_opNorm_pow_le hμ hstab_pow⟩
  have hdet_pair : Matrix.IsDetectable A C :=
    Matrix.isDetectable_iff.mpr ⟨K_det, isSchurStable_of_l2_opNorm_pow_le hμ hdet_pow₁⟩
  have hP_stab : Matrix.IsStabilizingDARE A B Q R P :=
    (isStabilizingDARE_iff_posSemidef_and_isDARE hQ_psd hR_pd hdet_pair).mpr ⟨hP_psd, hP_dare⟩
  have hPstar_stab :
      Matrix.IsStabilizingDARE A B Q R (Matrix.loewnerLim (Matrix.riccatiIter A B Q R 0)) := by
    have hs := Matrix.isStabilizingDARE_loewnerLim_riccatiIter hR_pd hstab_pair hdet_pair
    rwa [hC_fac] at hs
  have hP_eq_lim : P = Matrix.loewnerLim (Matrix.riccatiIter A B Q R 0) :=
    Matrix.eq_of_isStabilizingDARE hQ_psd hR_pd hP_stab hPstar_stab
  have htend_P : Tendsto (Matrix.riccatiIter A B Q R 0) atTop (𝓝 P) := by
    rw [hP_eq_lim]
    exact Matrix.tendsto_riccatiIter_zero hQ_psd hR_pd hstab_pair
  have htend_P_succ : Tendsto (fun N ↦ Matrix.riccatiIter A B Q R 0 (N + 1)) atTop (𝓝 P) :=
    htend_P.comp (tendsto_add_atTop_nat 1)
  have hP_sed : Matrix.HasSpatialExpDecay G C_P ρ P :=
    Matrix.HasSpatialExpDecay.of_tendsto htend_P_succ fun N ↦ (hiter_sed N).2
  have hSinv : ContinuousAt (fun M ↦ (Matrix.lqrControlHessian B R M)⁻¹) P := by
    simp only [Matrix.lqrControlHessian_def]
    exact (continuous_const.add ((continuous_const.matrix_mul continuous_id).matrix_mul
      continuous_const)).continuousAt.matrix_inv
      (Matrix.posDef_lqrControlHessian B hR_pd hP_psd).det_pos.ne'
  have hg_gain : Continuous fun p : Matrix (Σ i, Fin (m i)) (Σ j, Fin (m j)) ℝ ×
        Matrix (Σ i, Fin (n i)) (Σ j, Fin (n j)) ℝ ↦ p.1 * (Bᵀ * p.2 * A) :=
    continuous_fst.matrix_mul
      ((continuous_const.matrix_mul continuous_snd).matrix_mul continuous_const)
  have htend_K : Tendsto (fun N ↦ Matrix.lqrGain A B R (Matrix.riccatiIter A B Q R 0 N)) atTop
      (𝓝 (Matrix.lqrGain A B R P)) := by
    simpa only [Function.comp_def, Matrix.lqrGain_def] using
      (hg_gain.tendsto ((Matrix.lqrControlHessian B R P)⁻¹, P)).comp
        ((hSinv.tendsto.comp htend_P).prodMk_nhds htend_P)
  have hK_sed : Matrix.HasSpatialExpDecay G C_K ρ (Matrix.lqrGain A B R P) :=
    Matrix.HasSpatialExpDecay.of_tendsto htend_K fun N ↦ (hiter_sed N).1
  exact ⟨(hasSpatialExpDecay_iff_isSED hCP_pos hρ_mem P).mp hP_sed, hK_sed⟩

/-- Filter-cardinality formulation of `exists_dare_isSED_of_boundedDegree` matching `DARE.tex`
line 44 (`|{j | dist_G(i, j) ≤ 1}| ≤ Δ`). -/
theorem exists_dare_isSED_of_boundedDegree_filter {b : ℕ} (hb : 1 ≤ b) (Δ : ℕ)
    {L η κ μ : ℝ} (hL : 0 < L) (hη : 0 < η) (hκ : 0 < κ) (hμ : μ ∈ Set.Ioo 0 1) :
    ∃ (C_P C_K ρ : ℝ), 0 < C_P ∧ 0 < C_K ∧ ρ ∈ Set.Ioo 0 1 ∧
      ∀ (s : ℕ) (n m : Fin s → ℕ) (G : Digraph (Fin s))
        [∀ i : Fin s, DecidablePred fun j : Fin s ↦ G.edist i j ≤ 1],
        G.IsSymmetric →
        (∀ i : Fin s, (Finset.univ.filter fun j : Fin s ↦ G.edist i j ≤ 1).card ≤ Δ) →
        ∀ (A : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ)
          (B : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (m j)) ℝ)
          (Q : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ)
          (R : Matrix (Σ j : Fin s, Fin (m j)) (Σ j : Fin s, Fin (m j)) ℝ)
          (P : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ),
          Matrix.IsGraphBlockBanded G b A →
          Matrix.IsGraphBlockBanded G b B →
          Matrix.IsGraphBlockBanded G b Q →
          Matrix.IsGraphBlockBanded G b R →
          IsUniformDiscreteLQR L η κ μ A B Q R →
          P.PosSemidef →
          IsDARE A B Q R P →
          IsSED G C_P ρ P ∧ Matrix.HasSpatialExpDecay G C_K ρ (Matrix.lqrGain A B R P) := by
  obtain ⟨C_P, C_K, ρ, hCP, hCK, hρ, hgen⟩ :=
    exists_dare_isSED_of_boundedDegree hb Δ hL hη hκ hμ
  refine ⟨C_P, C_K, ρ, hCP, hCK, hρ,
    fun s n m G _ hsymm hball A B Q R P hA hB hQ hR hunif hP_psd hP_dare ↦ ?_⟩
  refine hgen s n m G hsymm (fun i ↦ ?_) A B Q R P hA hB hQ hR hunif hP_psd hP_dare
  have heq : Matrix.digraphClosedBall G i 1 =
      Finset.univ.filter fun j : Fin s ↦ G.edist i j ≤ 1 := by
    ext j; simp [Matrix.mem_digraphClosedBall_iff]
  rw [heq]; exact hball i

/-- Closed unit ball in `pathDigraph s` has cardinality at most `3`. -/
theorem card_closedBall_pathDigraph_one_le (s : ℕ) (i : Fin s) :
    (Matrix.digraphClosedBall (pathDigraph s) i 1).card ≤ 3 := by
  have hsub : Matrix.digraphClosedBall (pathDigraph s) i 1 ⊆
      Finset.univ.filter fun j : Fin s ↦ j.val + 1 ∈ Finset.Icc i.val (i.val + 2) := fun j hj ↦ by
    rw [Matrix.mem_digraphClosedBall_iff, edist_pathDigraph, Nat.cast_le] at hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  refine (Finset.card_le_card hsub).trans ?_
  have hinj : (Finset.univ.filter fun j : Fin s ↦
      j.val + 1 ∈ Finset.Icc i.val (i.val + 2)).card ≤ (Finset.Icc i.val (i.val + 2)).card :=
    Finset.card_le_card_of_injOn (fun j : Fin s ↦ j.val + 1)
      (fun _ hj ↦ (Finset.mem_filter.mp hj).2)
      (fun a _ b _ (h : a.val + 1 = b.val + 1) ↦ Fin.ext (by omega))
  exact hinj.trans (by rw [Nat.card_Icc]; omega)

/-- **Proposition 4.1 (`\label{prop.DecayP}`, `DARE.tex` lines 36–42)**:
for any block bandwidth `b ≥ 1` and uniform discrete LQR parameters `0 < L`, `0 < η`, `0 < κ`,
`μ ∈ (0, 1)`, there exist constants `0 < C_P`, `0 < C_K`, and `ρ ∈ (0, 1)` **independent of `s`,
`n`, and `m`** such that for every sequential LQR problem on `pathDigraph s` with `b`-block-banded
`(A, B, Q, R)` satisfying `IsUniformDiscreteLQR`, every positive-semidefinite DARE solution `P`
satisfies `IsSED (pathDigraph s) C_P ρ P` and `Matrix.lqrGain A B R P` satisfies
`Matrix.HasSpatialExpDecay (pathDigraph s) C_K ρ`. -/
theorem exists_dare_isSED_pathDigraph {b : ℕ} (hb : 1 ≤ b)
    {L η κ μ : ℝ} (hL : 0 < L) (hη : 0 < η) (hκ : 0 < κ) (hμ : μ ∈ Set.Ioo 0 1) :
    ∃ (C_P C_K ρ : ℝ), 0 < C_P ∧ 0 < C_K ∧ ρ ∈ Set.Ioo 0 1 ∧
      ∀ (s : ℕ) (n m : Fin s → ℕ)
        (A : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ)
        (B : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (m j)) ℝ)
        (Q : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ)
        (R : Matrix (Σ j : Fin s, Fin (m j)) (Σ j : Fin s, Fin (m j)) ℝ)
        (P : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ),
        Matrix.IsGraphBlockBanded (pathDigraph s) b A →
        Matrix.IsGraphBlockBanded (pathDigraph s) b B →
        Matrix.IsGraphBlockBanded (pathDigraph s) b Q →
        Matrix.IsGraphBlockBanded (pathDigraph s) b R →
        IsUniformDiscreteLQR L η κ μ A B Q R → P.PosSemidef → IsDARE A B Q R P →
        IsSED (pathDigraph s) C_P ρ P ∧
          Matrix.HasSpatialExpDecay (pathDigraph s) C_K ρ (Matrix.lqrGain A B R P) ∧
          (∀ i j : Fin s, ‖matrixBlock P i j‖ ≤ C_P * ρ ^ Int.natAbs ((i : ℤ) - (j : ℤ))) ∧
          (∀ i j : Fin s, ‖Matrix.sigmaBlock (Matrix.lqrGain A B R P) i j‖ ≤
            C_K * ρ ^ Int.natAbs ((i : ℤ) - (j : ℤ))) := by
  obtain ⟨C_P, C_K, ρ, hCP, hCK, hρ, hgen⟩ :=
    exists_dare_isSED_of_boundedDegree hb 3 hL hη hκ hμ
  refine ⟨C_P, C_K, ρ, hCP, hCK, hρ, fun s n m A B Q R P hA hB hQ hR hunif hP_psd hP_dare ↦ ?_⟩
  obtain ⟨hP_sed, hK_sed⟩ := hgen s n m (pathDigraph s) (isSymmetric_pathDigraph s)
    (card_closedBall_pathDigraph_one_le s) A B Q R P hA hB hQ hR hunif hP_psd hP_dare
  refine ⟨hP_sed, hK_sed, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · have h := hP_sed.2.2 i j
    rwa [edist_pathDigraph, evalClassLENat_coe, Real.rpow_natCast] at h
  · exact hK_sed.2.2.2 i j (Int.natAbs ((i : ℤ) - (j : ℤ))) (edist_pathDigraph i j)

end UniformDiscreteLQR

/-! ### 3. `p`-Banded Digraphs (`DARE.tex` lines 44–45 & `NN_ocp.tex` lines 122–145, Figure 7) -/

section BandwidthDigraph

/-- Decidability of adjacency in `pathDigraph s`. -/
instance instDecidableRelPathDigraphAdj (s : ℕ) : DecidableRel (pathDigraph s).Adj :=
  fun i j ↦ instDecidableOr (p := i.val + 1 = j.val) (q := j.val + 1 = i.val)

/-- Undirected `p`-bandwidth sequential digraph on `Fin s`: distinct nodes `i ≠ j` are adjacent
iff `|i - j| ≤ p` (`DARE.tex` line 44, `NN_ocp.tex` lines 122–145, Figure 7). -/
def bandwidthDigraph (s p : ℕ) : Digraph (Fin s) where
  Adj i j := i ≠ j ∧ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ p

/-- Decidability of adjacency in `bandwidthDigraph s p`. -/
instance instDecidableRelBandwidthDigraphAdj (s p : ℕ) : DecidableRel (bandwidthDigraph s p).Adj :=
  fun i j ↦ instDecidableAnd (p := i ≠ j) (q := Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ p)

lemma bandwidthDigraph_def (s p : ℕ) :
    bandwidthDigraph s p = ⟨fun i j ↦ i ≠ j ∧ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ p⟩ := rfl

@[simp, grind =] theorem bandwidthDigraph_adj {s p : ℕ} {i j : Fin s} :
    (bandwidthDigraph s p).Adj i j ↔ i ≠ j ∧ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ p := .rfl

/-- `bandwidthDigraph s p` is loopless. -/
theorem isLoopless_bandwidthDigraph (s p : ℕ) : (bandwidthDigraph s p).IsLoopless :=
  fun _ h ↦ h.1 rfl

/-- `bandwidthDigraph s p` is symmetric. -/
theorem isSymmetric_bandwidthDigraph (s p : ℕ) : (bandwidthDigraph s p).IsSymmetric := by
  intro i j ⟨hne, hle⟩
  refine ⟨hne.symm, ?_⟩
  rw [← Int.natAbs_neg ((j : ℤ) - (i : ℤ)), neg_sub]
  exact hle

/-- At bandwidth `p = 1`, `bandwidthDigraph s 1` coincides identically with `pathDigraph s`. -/
@[simp, grind =] theorem bandwidthDigraph_one_eq (s : ℕ) :
    bandwidthDigraph s 1 = pathDigraph s := by
  ext i j
  rw [bandwidthDigraph_adj, pathDigraph_adj]
  constructor
  · rintro ⟨hne, hle⟩
    have hval : i.val ≠ j.val := fun h ↦ hne (Fin.ext h)
    omega
  · rintro (h | h) <;> refine ⟨fun heq ↦ by have := congrArg Fin.val heq; omega, by omega⟩

/-- **Unit-ball cardinality bound for `p`-banded graphs (`DARE.tex` line 45)**:
for every dimension `s`, bandwidth `p : ℕ`, and node `i : Fin s`,
`(Matrix.digraphClosedBall (bandwidthDigraph s p) i 1).card ≤ 2 * p + 1` (and identically for
`Finset.univ.filter (fun j ↦ (bandwidthDigraph s p).edist i j ≤ 1)`). -/
theorem card_closedBall_one_bandwidthDigraph_le (s p : ℕ) (i : Fin s)
    [DecidablePred fun j : Fin s ↦ (bandwidthDigraph s p).edist i j ≤ 1] :
    (Finset.univ.filter fun j : Fin s ↦ (bandwidthDigraph s p).edist i j ≤ 1).card ≤
      2 * p + 1 := by
  have hsub : (Finset.univ.filter fun j : Fin s ↦ (bandwidthDigraph s p).edist i j ≤ 1) ⊆
      Finset.univ.filter fun j : Fin s ↦ j.val + p ∈ Finset.Icc i.val (i.val + 2 * p) := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ j, Finset.mem_Icc.mpr ?_⟩
    have hed : (bandwidthDigraph s p).edist i j ≤ ((1 : ℕ) : ℕ∞) := hj.2
    rw [Digraph.edist_le_iff_exists_arrowWalk] at hed
    obtain ⟨w, hw⟩ := hed
    cases w with
    | nil => omega
    | @cons u v q e =>
      cases q with
      | nil =>
        have hadj : (bandwidthDigraph s p).Adj i j := e.down
        rw [bandwidthDigraph_adj] at hadj
        omega
      | cons _ _ =>
        simp [TauCeti.ArrowWalk.length] at hw
  refine (Finset.card_le_card hsub).trans ?_
  have hinj : (Finset.univ.filter fun j : Fin s ↦
      j.val + p ∈ Finset.Icc i.val (i.val + 2 * p)).card ≤
      (Finset.Icc i.val (i.val + 2 * p)).card :=
    Finset.card_le_card_of_injOn (fun j : Fin s ↦ j.val + p)
      (fun _ hj ↦ (Finset.mem_filter.mp hj).2)
      (fun a _ b _ (h : a.val + p = b.val + p) ↦ Fin.ext (by omega))
  refine hinj.trans ?_
  rw [Nat.card_Icc]; omega

/-- Unit-ball bound for `Matrix.digraphClosedBall (bandwidthDigraph s p) i 1`. -/
theorem card_digraphClosedBall_one_bandwidthDigraph_le (s p : ℕ) (i : Fin s) :
    (Matrix.digraphClosedBall (bandwidthDigraph s p) i 1).card ≤ 2 * p + 1 := by
  classical
  have heq : Matrix.digraphClosedBall (bandwidthDigraph s p) i 1 =
      Finset.univ.filter fun j : Fin s ↦ (bandwidthDigraph s p).edist i j ≤ 1 := by
    ext j; simp [Matrix.mem_digraphClosedBall_iff]
  rw [heq]
  exact card_closedBall_one_bandwidthDigraph_le s p i

private lemma natAbs_le_mul_length_bandwidthDigraph {s p : ℕ} {u v : Fin s}
    (w : TauCeti.ArrowWalk (bandwidthDigraph s p).AdjHom u v) :
    Int.natAbs ((u : ℤ) - (v : ℤ)) ≤ TauCeti.ArrowWalk.length w * p := by
  induction w with
  | nil => simp [TauCeti.ArrowWalk.length]
  | @cons x y q e ih =>
    have hadj : (bandwidthDigraph s p).Adj x y := e.down
    rw [bandwidthDigraph_adj] at hadj
    have hstep : Int.natAbs ((x : ℤ) - (y : ℤ)) ≤ p := hadj.2
    have htri : Int.natAbs ((u : ℤ) - (y : ℤ)) ≤
        Int.natAbs ((u : ℤ) - (x : ℤ)) + Int.natAbs ((x : ℤ) - (y : ℤ)) := by omega
    change Int.natAbs ((u : ℤ) - (y : ℤ)) ≤ (TauCeti.ArrowWalk.length q + 1) * p
    rw [Nat.add_mul, Nat.one_mul]
    exact htri.trans (Nat.add_le_add ih hstep)

private lemma edist_bandwidthDigraph_le_of_natAbs_le {s p l : ℕ} {i j : Fin s}
    (hle : Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ l * p) :
    (bandwidthDigraph s p).edist i j ≤ (l : ℕ∞) := by
  induction l generalizing i with
  | zero =>
    have hij : i = j := Fin.ext (by omega)
    subst hij; simp
  | succ l ih =>
    by_cases hij_p : Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ p
    · rcases eq_or_ne i j with rfl | hne
      · simp
      · have hadj : (bandwidthDigraph s p).Adj i j := ⟨hne, hij_p⟩
        exact (Digraph.edist_le_of_adj hadj).trans (by exact_mod_cast Nat.succ_pos l)
    · have hp_lt : p < Int.natAbs ((i : ℤ) - (j : ℤ)) := Nat.lt_of_not_le hij_p
      have hle' : Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ l * p + p := by simpa [Nat.succ_mul] using hle
      rcases Nat.eq_zero_or_pos p with rfl | hp_pos
      · simp at hle'; omega
      rcases le_or_gt i.val j.val with hij | hji
      · have hdiff : Int.natAbs ((i : ℤ) - (j : ℤ)) = j.val - i.val := by omega
        let mid : Fin s := ⟨i.val + p, by omega⟩
        have hne_mid : i ≠ mid := fun h ↦ by have := congrArg Fin.val h; dsimp [mid] at this; omega
        have hadj : (bandwidthDigraph s p).Adj i mid :=
          ⟨hne_mid, by change Int.natAbs ((i.val : ℤ) - ((i.val + p : ℕ) : ℤ)) ≤ p; omega⟩
        have hrem : Int.natAbs ((mid : ℤ) - (j : ℤ)) ≤ l * p := by
          change Int.natAbs (((i.val + p : ℕ) : ℤ) - (j.val : ℤ)) ≤ l * p; omega
        exact ((bandwidthDigraph s p).edist_triangle i mid j).trans
          ((add_le_add (Digraph.edist_le_of_adj hadj) (ih hrem)).trans_eq
            (by norm_cast; omega))
      · have hdiff : Int.natAbs ((i : ℤ) - (j : ℤ)) = i.val - j.val := by omega
        let mid : Fin s := ⟨i.val - p, by omega⟩
        have hne_mid : i ≠ mid := fun h ↦ by have := congrArg Fin.val h; dsimp [mid] at this; omega
        have hadj : (bandwidthDigraph s p).Adj i mid :=
          ⟨hne_mid, by change Int.natAbs ((i.val : ℤ) - ((i.val - p : ℕ) : ℤ)) ≤ p; omega⟩
        have hrem : Int.natAbs ((mid : ℤ) - (j : ℤ)) ≤ l * p := by
          change Int.natAbs (((i.val - p : ℕ) : ℤ) - (j.val : ℤ)) ≤ l * p; omega
        exact ((bandwidthDigraph s p).edist_triangle i mid j).trans
          ((add_le_add (Digraph.edist_le_of_adj hadj) (ih hrem)).trans_eq
            (by norm_cast; omega))

/-- Exact distance-ball characterization in `bandwidthDigraph s p`:
`edist(i, j) ≤ l` iff `|i - j| ≤ l * p`. -/
theorem edist_bandwidthDigraph_le_iff {s p l : ℕ} {i j : Fin s} :
    (bandwidthDigraph s p).edist i j ≤ (l : ℕ∞) ↔
      Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ l * p := by
  refine ⟨fun h ↦ ?_, edist_bandwidthDigraph_le_of_natAbs_le⟩
  rw [Digraph.edist_le_iff_exists_arrowWalk] at h
  obtain ⟨w, hw⟩ := h
  exact (natAbs_le_mul_length_bandwidthDigraph w).trans (Nat.mul_le_mul_right p hw)

/-- Exact forward-neighborhood membership in `bandwidthDigraph s p`:
`i ∈ forwardNeighborhood (bandwidthDigraph s p) l j` iff `j.val ≤ i.val ∧ i.val ≤ j.val + l * p`. -/
@[grind =] theorem mem_forwardNeighborhood_bandwidthDigraph_iff {s p l : ℕ} {i j : Fin s} :
    i ∈ forwardNeighborhood (bandwidthDigraph s p) l j ↔
      j.val ≤ i.val ∧ i.val ≤ j.val + l * p := by
  rw [mem_forwardNeighborhood_iff, edist_bandwidthDigraph_le_iff]
  omega

/-- **Forward-neighborhood dimension bound for `p`-banded graphs (`NN_ocp.tex` lines 122–126,
Figure 7)**: for `1`-dimensional subsystems `n ≡ 1`,
`maxNeighborhoodDim (bandwidthDigraph s p) (fun _ ↦ 1) l ≤ l * p + 1` uniformly in `s`. -/
theorem maxNeighborhoodDim_bandwidthDigraph_le (s p l : ℕ) :
    maxNeighborhoodDim (bandwidthDigraph s p) (fun _ : Fin s ↦ 1) l ≤ l * p + 1 := by
  rw [maxNeighborhoodDim_def]
  refine Finset.sup_le fun j _ ↦ ?_
  rw [neighborhoodDim_def, Finset.sum_const, smul_eq_mul, mul_one]
  have hsub : forwardNeighborhood (bandwidthDigraph s p) l j ⊆
      Finset.univ.filter fun i : Fin s ↦ i.val ∈ Finset.Icc j.val (j.val + l * p) := by
    intro i hi
    rw [mem_forwardNeighborhood_bandwidthDigraph_iff] at hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, Finset.mem_Icc.mpr hi⟩
  refine (Finset.card_le_card hsub).trans ?_
  have hinj : (Finset.univ.filter fun i : Fin s ↦
      i.val ∈ Finset.Icc j.val (j.val + l * p)).card ≤
      (Finset.Icc j.val (j.val + l * p)).card :=
    Finset.card_le_card_of_injOn Fin.val (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
      (fun a _ b _ h ↦ Fin.ext h)
  refine hinj.trans ?_
  rw [Nat.card_Icc]; omega

/-- Exact attainment `maxNeighborhoodDim (bandwidthDigraph s p) (fun _ ↦ 1) l = l * p + 1`
whenever `l * p + 1 ≤ s` (`NN_ocp.tex` lines 125–126). -/
theorem maxNeighborhoodDim_bandwidthDigraph_eq {s p l : ℕ} (hs : l * p + 1 ≤ s) :
    maxNeighborhoodDim (bandwidthDigraph s p) (fun _ : Fin s ↦ 1) l = l * p + 1 := by
  refine le_antisymm (maxNeighborhoodDim_bandwidthDigraph_le s p l) ?_
  let j0 : Fin s := ⟨0, by omega⟩
  have hle := neighborhoodDim_le_maxNeighborhoodDim (bandwidthDigraph s p) (fun _ : Fin s ↦ 1) l j0
  refine le_trans ?_ hle
  rw [neighborhoodDim_def, Finset.sum_const, smul_eq_mul, mul_one]
  have hcard : (Finset.range (l * p + 1)).card ≤
      (forwardNeighborhood (bandwidthDigraph s p) l j0).card :=
    Finset.card_le_card_of_injOn
      (fun m ↦ if hm : m < l * p + 1 then (⟨m, by omega⟩ : Fin s) else j0)
      (fun m hm ↦ by
        have hm' : m < l * p + 1 := Finset.mem_range.mp hm
        simp only [hm', ↓reduceDIte, Finset.mem_coe]
        rw [mem_forwardNeighborhood_bandwidthDigraph_iff]
        exact ⟨Nat.zero_le _, by dsimp [j0]; omega⟩)
      (fun a ha b hb h ↦ by
        have ha' : a < l * p + 1 := Finset.mem_range.mp ha
        have hb' : b < l * p + 1 := Finset.mem_range.mp hb
        simp only [ha', hb', ↓reduceDIte] at h
        simpa using congrArg Fin.val h)
  simpa using hcard

/-- Exact neighborhood dimension `d = 4` for bandwidth `p = 1` and radius `l = 3` (`4 ≤ s`,
`NN_ocp.tex` line 125). -/
theorem maxNeighborhoodDim_bandwidthDigraph_one_three {s : ℕ} (hs : 4 ≤ s) :
    maxNeighborhoodDim (bandwidthDigraph s 1) (fun _ : Fin s ↦ 1) 3 = 4 :=
  maxNeighborhoodDim_bandwidthDigraph_eq (by omega)

/-- Exact neighborhood dimension `d = 10` for bandwidth `p = 3` and radius `l = 3` (`10 ≤ s`,
`NN_ocp.tex` line 125 & Figure 7 `\label{fig:bandwidth3}`). -/
theorem maxNeighborhoodDim_bandwidthDigraph_three_three {s : ℕ} (hs : 10 ≤ s) :
    maxNeighborhoodDim (bandwidthDigraph s 3) (fun _ : Fin s ↦ 1) 3 = 10 :=
  maxNeighborhoodDim_bandwidthDigraph_eq (by omega)

end BandwidthDigraph

/-! ### 4. Discrete LQR Decaying Sensitivity, S-NN Approximation, and Remark 6.1 -/

section DiscreteLQRSNNAndSVD

/-- Smoothness (`ContDiff ℝ ∞`) and Fréchet derivative of `quadValue P` on `AgentState n`. -/
theorem contDiff_quadValue_and_hasFDerivAt {s : ℕ} {n : Fin s → ℕ}
    (P : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ) :
    let e : AgentState n →L[ℝ] EuclideanSpace ℝ (Σ j : Fin s, Fin (n j)) :=
      agentStateSigmaEquiv.toLinearIsometry.toContinuousLinearMap
    let T : EuclideanSpace ℝ (Σ j : Fin s, Fin (n j)) →L[ℝ]
        EuclideanSpace ℝ (Σ j : Fin s, Fin (n j)) :=
      LinearMap.toContinuousLinearMap P.toEuclideanLin
    ContDiff ℝ ∞ (quadValue P) ∧
      ∀ x : AgentState n,
        HasFDerivAt (quadValue P)
          ((innerSL ℝ (T (e x))).comp e + (innerSL ℝ (e x)).comp (T.comp e)) x := by
  intro e T
  have heq : quadValue P = fun x ↦ ⟪e x, T (e x)⟫_ℝ := funext fun x ↦ by
    rw [quadValue_def, PiLp.inner_apply]
    simp only [e, T, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometry.coe_toContinuousLinearMap, LinearMap.coe_toContinuousLinearMap',
      toLpLin_apply, dotProduct, mulVec, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [heq]; exact e.contDiff.inner ℝ (T.contDiff.comp e.contDiff)
  · rw [heq]
    have hi : HasFDerivAt (fun t ↦ ⟪e t, T (e t)⟫_ℝ)
        ((fderivInnerCLM ℝ (e x, T (e x))).comp (e.prod (T.comp e))) x :=
      e.hasFDerivAt.inner ℝ (T.hasFDerivAt.comp x e.hasFDerivAt)
    have hclm : (fderivInnerCLM ℝ (e x, T (e x))).comp (e.prod (T.comp e)) =
        (innerSL ℝ (T (e x))).comp e + (innerSL ℝ (e x)).comp (T.comp e) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        fderivInnerCLM_apply, add_apply, innerSL_apply_apply]
      rw [real_inner_comm (e v) (T (e x)), add_comm]
    rwa [hclm] at hi

/-- Explicit `C¹`-norm bound for `quadValue P` on `agentCube n R_cube` (`0 < R_cube`). -/
theorem c1NormOn_quadValue_le {s : ℕ} {n : Fin s → ℕ}
    (P : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ)
    {R_cube : ℝ} (hR : 0 < R_cube) :
    let Ntot : ℝ := (∑ j : Fin s, n j : ℕ)
    ContDiffOn ℝ 1 (quadValue P) (agentCube n R_cube) ∧
      c1NormOn (agentCube n R_cube) (quadValue P) ≤
        ‖P‖ * (Ntot * R_cube ^ 2 + 2 * √Ntot * R_cube) := by
  intro Ntot
  obtain ⟨hsmooth, hfder⟩ := contDiff_quadValue_and_hasFDerivAt P
  refine ⟨(hsmooth.of_le (by simp)).contDiffOn, ?_⟩
  set Ω := agentCube n R_cube
  let e : AgentState n →L[ℝ] EuclideanSpace ℝ (Σ j : Fin s, Fin (n j)) :=
    agentStateSigmaEquiv.toLinearIsometry.toContinuousLinearMap
  let T : EuclideanSpace ℝ (Σ j : Fin s, Fin (n j)) →L[ℝ]
      EuclideanSpace ℝ (Σ j : Fin s, Fin (n j)) :=
    LinearMap.toContinuousLinearMap P.toEuclideanLin
  have hT_norm : ‖T‖ = ‖P‖ := rfl
  have hx_norm_sq : ∀ x ∈ Ω, ‖x‖ ^ 2 ≤ Ntot * R_cube ^ 2 := fun x hx ↦ by
    rw [agentState_norm_sq]
    calc
      (∑ j : Fin s, ‖x j‖ ^ 2) = ∑ j : Fin s, ∑ r : Fin (n j), ((x j).ofLp r) ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by simpa [sq] using EuclideanSpace.real_norm_sq_eq (x j)
      _ ≤ ∑ j : Fin s, ∑ _r : Fin (n j), R_cube ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun r _ ↦ by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hx j r)) 2
      _ = Ntot * R_cube ^ 2 := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.sum_mul, Ntot]
        push_cast; rfl
  have hx_norm : ∀ x ∈ Ω, ‖x‖ ≤ √Ntot * R_cube := fun x hx ↦ by
    have hsq := hx_norm_sq x hx
    rw [show Ntot * R_cube ^ 2 = (√Ntot * R_cube) ^ 2 by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]] at hsq
    exact le_of_sq_le_sq hsq (by positivity)
  have hval_le : ∀ x ∈ Ω, ‖quadValue P x‖ ≤ ‖P‖ * (Ntot * R_cube ^ 2) := fun x hx ↦ by
    rw [Real.norm_eq_abs, quadValue_def]
    let y : EuclideanSpace ℝ (Σ j : Fin s, Fin (n j)) := agentStateSigmaEquiv x
    have hy_norm : ‖y‖ = ‖x‖ := agentStateSigmaEquiv.norm_map x
    have hinner : y.ofLp ⬝ᵥ (P *ᵥ y.ofLp) = ⟪T y, y⟫_ℝ := by
      simp [PiLp.inner_apply, T, dotProduct, mulVec]
    calc
      |y.ofLp ⬝ᵥ (P *ᵥ y.ofLp)| = |⟪T y, y⟫_ℝ| := by rw [hinner]
      _ ≤ ‖T y‖ * ‖y‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖T‖ * ‖y‖) * ‖y‖ := mul_le_mul_of_nonneg_right (T.le_opNorm y) (norm_nonneg y)
      _ = ‖P‖ * ‖x‖ ^ 2 := by rw [hT_norm, hy_norm, sq]; ring
      _ ≤ ‖P‖ * (Ntot * R_cube ^ 2) :=
          mul_le_mul_of_nonneg_left (hx_norm_sq x hx) (norm_nonneg P)
  have hUQ : UniqueDiffOn ℝ Ω := uniqueDiffOn_agentCube hR
  have hder_le : ∀ x ∈ Ω,
      ‖fderivWithin ℝ (quadValue P) Ω x‖ ≤ ‖P‖ * (2 * √Ntot * R_cube) := fun x hx ↦ by
    rw [(hfder x).differentiableAt.fderivWithin (hUQ x hx), (hfder x).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    have he_x : ‖e x‖ = ‖x‖ := agentStateSigmaEquiv.norm_map x
    have he_v : ‖e v‖ = ‖v‖ := agentStateSigmaEquiv.norm_map v
    calc
      ‖⟪T (e x), e v⟫_ℝ + ⟪e x, T (e v)⟫_ℝ‖
        ≤ ‖T (e x)‖ * ‖e v‖ + ‖e x‖ * ‖T (e v)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
      _ ≤ (‖T‖ * ‖e x‖) * ‖e v‖ + ‖e x‖ * (‖T‖ * ‖e v‖) :=
          add_le_add (mul_le_mul_of_nonneg_right (T.le_opNorm (e x)) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (T.le_opNorm (e v)) (norm_nonneg _))
      _ = 2 * ‖P‖ * ‖x‖ * ‖v‖ := by rw [hT_norm, he_x, he_v]; ring
      _ ≤ ‖P‖ * (2 * √Ntot * R_cube) * ‖v‖ := by
          have := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hx_norm x hx) (by positivity : 0 ≤ 2 * ‖P‖))
            (norm_nonneg v)
          linarith
  exact (c1NormOn_le (by positivity) (by positivity) hval_le hder_le).trans_eq (by ring)

/-- **Corollary (`\label{cor:decay_P}` + Proposition 4.1)**:
for any block bandwidth `b ≥ 1` and uniform discrete LQR parameters `0 < L`, `0 < η`, `0 < κ`,
`μ ∈ (0, 1)`, there exist `0 < C_P` and `ρ ∈ (0, 1)` **independent of `s, n, m`** such that
for every `b`-block-banded sequential discrete LQR problem on `pathDigraph s`, the optimal
infinite-horizon quadratic value function `quadValue P` (`V(x) = xᵀ P x`) satisfies
`HasDecayingSensitivity (pathDigraph s) Ω (fun τ ↦ (2 * C_P) * ρ ^ τ) (quadValue P)` on **every**
domain `Ω ⊆ AgentState n` (and `(1/2) xᵀ P x` has exact `(C_P * ρ ^ τ)`-decaying sensitivity). -/
theorem exists_dare_decayingSensitivity_pathDigraph {b : ℕ} (hb : 1 ≤ b)
    {L η κ μ : ℝ} (hL : 0 < L) (hη : 0 < η) (hκ : 0 < κ) (hμ : μ ∈ Set.Ioo 0 1) :
    ∃ (C_P ρ : ℝ), 0 < C_P ∧ ρ ∈ Set.Ioo 0 1 ∧
      ∀ (s : ℕ) (n m : Fin s → ℕ) (Ω : Set (AgentState n))
        (A : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ)
        (B : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (m j)) ℝ)
        (Q : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ)
        (R : Matrix (Σ j : Fin s, Fin (m j)) (Σ j : Fin s, Fin (m j)) ℝ)
        (P : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ),
        Matrix.IsGraphBlockBanded (pathDigraph s) b A →
        Matrix.IsGraphBlockBanded (pathDigraph s) b B →
        Matrix.IsGraphBlockBanded (pathDigraph s) b Q →
        Matrix.IsGraphBlockBanded (pathDigraph s) b R →
        IsUniformDiscreteLQR L η κ μ A B Q R →
        P.PosSemidef →
        IsDARE A B Q R P →
        HasDecayingSensitivity (pathDigraph s) Ω (fun τ ↦ (2 * C_P) * ρ ^ τ) (quadValue P) ∧
          HasDecayingSensitivity (pathDigraph s) Ω (fun τ ↦ C_P * ρ ^ τ)
            (fun x ↦ (1 / 2 : ℝ) * quadValue P x) := by
  obtain ⟨C_P, _, ρ, hCP, _, hρ, hpath⟩ := exists_dare_isSED_pathDigraph hb hL hη hκ hμ
  refine ⟨C_P, ρ, hCP, hρ, fun s n m Ω A B Q R P hA hB hQ hR hunif hP_psd hP_dare ↦ ?_⟩
  obtain ⟨hP_sed, _, _, _⟩ := hpath s n m A B Q R P hA hB hQ hR hunif hP_psd hP_dare
  have hPsymm : P.IsSymm := hP_psd.isHermitian.isSymm
  exact ⟨hP_sed.hasDecayingSensitivity_quadValue_of_isSymm hPsymm Ω,
    hP_sed.hasDecayingSensitivity_half_quadValue_of_isSymm hPsymm Ω⟩

/-- **End-to-End Discrete-Time LQR S-NN Approximation (`\label{prop.DecayP}` + `\label{cor:decay_P}`
+ `\label{thm:separableNN}`)**:
for any block bandwidth `b ≥ 1`, uniform discrete LQR parameters `(L, η, κ, μ)`, cube radius
`R_cube > 0`, and accuracy `ε > 0`, the graph truncation radius `l : ℕ` is determined
**independently of `s, n, m`**, and for every `b`-block-banded discrete LQR problem on
`pathDigraph s` with subsystem dimension bound `∀ j, n j ≤ n_max`, there exists a `logisticSigmoid`
separable-structured neural network `W` achieving `|W.eval logisticSigmoid x - quadValue P x| ≤
ε * (1 + ‖x‖ ^ 2)` on `agentCube n R_cube` with `d ≤ max 1 ((l + 1) * n_max)` (independent of `s`)
and polynomial neuron and trainable parameter counts. -/
theorem exists_snn_logisticSigmoid_discreteLQR_pathDigraph {b : ℕ} (hb : 1 ≤ b)
    {L η κ μ R_cube ε : ℝ} (hL : 0 < L) (hη : 0 < η) (hκ : 0 < κ) (hμ : μ ∈ Set.Ioo 0 1)
    (hR_cube : 0 < R_cube) (hε : 0 < ε) :
    ∃ l : ℕ,
      ∀ (s n_max : ℕ) (n m : Fin s → ℕ),
        (∀ j : Fin s, n j ≤ n_max) →
        ∀ (A : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ)
          (B : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (m j)) ℝ)
          (Q : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ)
          (R : Matrix (Σ j : Fin s, Fin (m j)) (Σ j : Fin s, Fin (m j)) ℝ)
          (P : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ),
          Matrix.IsGraphBlockBanded (pathDigraph s) b A →
          Matrix.IsGraphBlockBanded (pathDigraph s) b B →
          Matrix.IsGraphBlockBanded (pathDigraph s) b Q →
          Matrix.IsGraphBlockBanded (pathDigraph s) b R →
          IsUniformDiscreteLQR L η κ μ A B Q R →
          P.PosSemidef →
          IsDARE A B Q R P →
          ∃ (d M K : ℕ) (W : SeparableNetParams (pathDigraph s) n l M),
            0 < d ∧ d ≤ max 1 ((l + 1) * n_max) ∧ 0 < K ∧ M = s ^ d * K ^ d ∧
            (∀ x ∈ agentCube n R_cube,
              |W.eval logisticSigmoid x - quadValue P x| ≤ ε * (1 + ‖x‖ ^ 2)) ∧
            SeparableNetParams.neuronCount n M ≤
              s ^ (d + 1) * K ^ d + (∑ j : Fin s, n j) + 1 ∧
            SeparableNetParams.trainableParamCount (pathDigraph s) n l M ≤
              s ^ (d + 1) * K ^ d * (d + s + 1) + 1 := by
  obtain ⟨C_P, ρ, hCP, hρ, hdecay_all⟩ :=
    exists_dare_decayingSensitivity_pathDigraph hb hL hη hκ hμ
  let C₂ : ℝ := 2 * C_P
  have hC₂ : 0 < C₂ := mul_pos zero_lt_two hCP
  let δ : ℝ := (ρ + 1) / 2
  have hδ_Ioo : δ ∈ Set.Ioo (ρ * 1) 1 :=
    ⟨by dsimp [δ]; linarith [hρ.2], by dsimp [δ]; linarith [hρ.2]⟩
  have hδ01 : δ ∈ Set.Ioo 0 1 := ⟨by dsimp [δ]; linarith [hρ.1], hδ_Ioo.2⟩
  let C_tilde : ℝ := expDecayConst C₂ ρ 2 1 δ
  have hCt_pos : 0 < C_tilde := expDecayConst_pos hC₂ hρ zero_lt_two le_rfl hδ_Ioo
  let l : ℕ := expDecayRadius C_tilde δ ε
  refine ⟨l, fun s n_max n m hn_le A B Q R P hA hB hQ hR hunif hP_psd hP_dare ↦ ?_⟩
  have hV_decay : HasDecayingSensitivity (pathDigraph s) (agentCube n R_cube)
      (fun τ ↦ C₂ * ρ ^ τ) (quadValue P) :=
    (hdecay_all s n m (agentCube n R_cube) A B Q R P hA hB hQ hR hunif hP_psd hP_dare).1
  obtain ⟨hV_c1, hV_c1_le⟩ := c1NormOn_quadValue_le P hR_cube
  let C_V : ℝ := max 1 (‖P‖ * (((∑ j : Fin s, n j : ℕ) : ℝ) * R_cube ^ 2 +
    2 * √((∑ j : Fin s, n j : ℕ) : ℝ) * R_cube))
  have hCV_pos : 0 < C_V := zero_lt_one.trans_le (le_max_left 1 _)
  have hV_norm : c1NormOn (agentCube n R_cube) (quadValue P) ≤ C_V :=
    hV_c1_le.trans (le_max_right 1 _)
  obtain ⟨l', d, M, K, W, hl_eq, hd_pos, hd_eq, hK_pos, hM_eq, happrox, hcnt1, hcnt2⟩ :=
    exists_separableNetParams_of_expDecay_bound hR_cube hCV_pos hCt_pos hδ01 hε hV_c1 hV_norm
      (fun l₀ x hx ↦ abs_sub_sepApprox_le_expDecay (isBlockZeroClosed_agentCube R_cube)
        hC₂ hρ zero_lt_two le_rfl hδ_Ioo (isGraphGrowthBound_pathDigraph s)
        (fun _ ↦ by norm_num) hV_decay l₀ hx)
      contDiff_logisticSigmoid logisticSigmoid_not_polynomial
  subst hl_eq
  have hd_le : d ≤ max 1 ((l + 1) * n_max) := by
    rw [hd_eq]
    refine max_le (le_max_left 1 _) ((?_ : maxNeighborhoodDim (pathDigraph s) n l ≤
      (l + 1) * n_max).trans (le_max_right 1 _))
    rw [maxNeighborhoodDim_def]
    refine Finset.sup_le fun j _ ↦ ?_
    rw [neighborhoodDim_def]
    calc
      (∑ i ∈ forwardNeighborhood (pathDigraph s) l j, n i)
        ≤ ∑ _i ∈ forwardNeighborhood (pathDigraph s) l j, n_max :=
          Finset.sum_le_sum fun i _ ↦ hn_le i
      _ = (forwardNeighborhood (pathDigraph s) l j).card * n_max := by simp
      _ ≤ (l + 1) * n_max :=
          Nat.mul_le_mul_right n_max (card_forwardNeighborhood_pathDigraph_le s l j)
  exact ⟨d, M, K, W, hd_pos, hd_le, hK_pos, hM_eq, happrox, hcnt1, hcnt2⟩

/-- Coupled symmetric tridiagonal state matrix on `s` scalar subsystems (`n ≡ 1`):
`A_{(i, 0), (i, 0)} = 1 / 4`, `A_{(i, 0), (j, 0)} = 1 / 8` when `(pathDigraph s).Adj i j`, and
`0` otherwise (`NN_ocp.tex` lines 9, 147: tridiagonal `A` with entries in `(0, 1)`). -/
noncomputable def coupledTridiagStateMatrix (s : ℕ) :
    Matrix (Σ _ : Fin s, Fin 1) (Σ _ : Fin s, Fin 1) ℝ :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then (1 / 4 : ℝ) else if (pathDigraph s).Adj p.1 q.1 then (1 / 8 : ℝ) else 0

lemma coupledTridiagStateMatrix_def (s : ℕ) :
    coupledTridiagStateMatrix s = Matrix.of fun p q ↦
      if p.1 = q.1 then (1 / 4 : ℝ)
      else if (pathDigraph s).Adj p.1 q.1 then (1 / 8 : ℝ) else 0 := rfl

@[simp, grind =] theorem coupledTridiagStateMatrix_apply {s : ℕ} (p q : Σ _ : Fin s, Fin 1) :
    coupledTridiagStateMatrix s p q =
      if p.1 = q.1 then (1 / 4 : ℝ)
      else if (pathDigraph s).Adj p.1 q.1 then (1 / 8 : ℝ) else 0 := rfl

private lemma coupledTridiagStateMatrix_banded (s : ℕ) :
    Matrix.IsGraphBlockBanded (pathDigraph s) 1 (coupledTridiagStateMatrix s) := by
  intro i j hgt; ext r c
  have hne : i ≠ j := fun h ↦ by subst h; simp at hgt
  have hnot_adj : ¬ (pathDigraph s).Adj i j :=
    fun hadj ↦ not_le_of_gt hgt (Digraph.edist_le_of_adj hadj)
  simp only [Matrix.sigmaBlock_apply, coupledTridiagStateMatrix_apply, Matrix.zero_apply, hne,
    ↓reduceIte, hnot_adj]

private lemma coupledTridiagOffDiag_opNorm_le_quarter (s : ℕ) :
    ‖Matrix.of (fun p q : Σ _ : Fin s, Fin 1 ↦
      if (pathDigraph s).Adj p.1 q.1 then (1 / 8 : ℝ) else 0)‖ ≤ 1 / 4 := by
  let A₀ : Matrix (Σ _ : Fin s, Fin 1) (Σ _ : Fin s, Fin 1) ℝ :=
    Matrix.of fun p q ↦ if (pathDigraph s).Adj p.1 q.1 then (1 / 8 : ℝ) else 0
  change ‖A₀‖ ≤ 1 / 4
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
  let Nbr : (Σ _ : Fin s, Fin 1) → Finset (Σ _ : Fin s, Fin 1) :=
    fun p ↦ Finset.univ.filter fun q ↦ (pathDigraph s).Adj p.1 q.1
  have hcard_nbr : ∀ p : Σ _ : Fin s, Fin 1, (Nbr p).card ≤ 2 := fun p ↦ by
    have hsub : Nbr p ⊆
        (Matrix.digraphClosedBall (pathDigraph s) p.1 1).sigma (fun _ ↦ Finset.univ) \ {p} :=
      fun q hq ↦ by
        have hqf := Finset.mem_filter.mp hq
        rw [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_sigma]
        refine ⟨⟨Matrix.mem_digraphClosedBall_iff.mpr (Digraph.edist_le_of_adj hqf.2),
          Finset.mem_univ _⟩, fun hqp ↦ ?_⟩
        exact isLoopless_pathDigraph s p.1 (hqp ▸ hqf.2)
    have hmem_self : p ∈
        (Matrix.digraphClosedBall (pathDigraph s) p.1 1).sigma (fun _ ↦ Finset.univ) :=
      Finset.mem_sigma.mpr ⟨by simp [Matrix.mem_digraphClosedBall_iff], Finset.mem_univ _⟩
    have hball_card : ((Matrix.digraphClosedBall (pathDigraph s) p.1 1).sigma
        (fun _ ↦ (Finset.univ : Finset (Fin 1)))).card ≤ 3 := by
      rw [Finset.card_sigma, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
      exact card_closedBall_pathDigraph_one_le s p.1
    have hsdiff := Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hmem_self)
    have hle := Finset.card_le_card hsub
    rw [hsdiff, Finset.card_singleton] at hle; omega
  have hpt : ∀ p : Σ _ : Fin s, Fin 1,
      ((A₀ *ᵥ x.ofLp) p) ^ 2 ≤ (1 / 32 : ℝ) * ∑ q ∈ Nbr p, (x.ofLp q) ^ 2 := fun p ↦ by
    have hsum : (A₀ *ᵥ x.ofLp) p = ∑ q ∈ Nbr p, (1 / 8 : ℝ) * x.ofLp q := by
      rw [mulVec, dotProduct]; simp [A₀, Nbr, Finset.sum_filter]
    rw [hsum]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Nbr p) (fun _ ↦ (1 / 8 : ℝ)) (fun q ↦ x.ofLp q)
    have hw_sum : (∑ _q ∈ Nbr p, (1 / 8 : ℝ) ^ 2) ≤ 1 / 32 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : ((Nbr p).card : ℝ) ≤ 2 := by exact_mod_cast hcard_nbr p
      nlinarith
    exact hcs.trans (mul_le_mul_of_nonneg_right hw_sum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hnorm_sq : ‖A₀.toEuclideanLin x‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 * ‖x‖ ^ 2 := by
    have hlhs : ‖A₀.toEuclideanLin x‖ ^ 2 = ∑ p : Σ _ : Fin s, Fin 1, ((A₀ *ᵥ x.ofLp) p) ^ 2 := by
      simpa [sq, toLpLin_apply] using EuclideanSpace.real_norm_sq_eq (A₀.toEuclideanLin x)
    have hrhs : ‖x‖ ^ 2 = ∑ q : Σ _ : Fin s, Fin 1, (x.ofLp q) ^ 2 := by
      simpa [sq] using EuclideanSpace.real_norm_sq_eq x
    rw [hlhs, hrhs]
    calc
      (∑ p : Σ _ : Fin s, Fin 1, ((A₀ *ᵥ x.ofLp) p) ^ 2)
        ≤ ∑ p : Σ _ : Fin s, Fin 1, (1 / 32 : ℝ) * ∑ q ∈ Nbr p, (x.ofLp q) ^ 2 :=
          Finset.sum_le_sum fun p _ ↦ hpt p
      _ = (1 / 32 : ℝ) * ∑ p : Σ _ : Fin s, Fin 1, ∑ q : Σ _ : Fin s, Fin 1,
            if (pathDigraph s).Adj p.1 q.1 then (x.ofLp q) ^ 2 else 0 := by
          rw [← Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun p _ ↦ by simp [Nbr, Finset.sum_filter]
      _ = (1 / 32 : ℝ) * ∑ q : Σ _ : Fin s, Fin 1, ((Nbr q).card : ℝ) * (x.ofLp q) ^ 2 := by
          rw [Finset.sum_comm]; congr 1
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          have hsymm_adj : ∀ p : Σ _ : Fin s, Fin 1,
              ((pathDigraph s).Adj p.1 q.1 ↔ (pathDigraph s).Adj q.1 p.1) :=
            fun _ ↦ ⟨fun h ↦ isSymmetric_pathDigraph s h, fun h ↦ isSymmetric_pathDigraph s h⟩
          simp_rw [hsymm_adj]; simp [Nbr, ← Finset.sum_filter]
      _ ≤ (1 / 32 : ℝ) * ∑ q : Σ _ : Fin s, Fin 1, (2 : ℝ) * (x.ofLp q) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ ↦
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_nbr q) (sq_nonneg _))
            (by norm_num)
      _ = (1 / 4 : ℝ) ^ 2 * ∑ q : Σ _ : Fin s, Fin 1, (x.ofLp q) ^ 2 := by
          rw [← Finset.mul_sum]; ring
  rw [← mul_pow] at hnorm_sq
  exact le_of_sq_le_sq hnorm_sq (by positivity)

private lemma coupledTridiagStateMatrix_opNorm_le_half (s : ℕ) :
    ‖coupledTridiagStateMatrix s‖ ≤ 1 / 2 := by
  let A₀ : Matrix (Σ _ : Fin s, Fin 1) (Σ _ : Fin s, Fin 1) ℝ :=
    Matrix.of fun p q ↦ if (pathDigraph s).Adj p.1 q.1 then (1 / 8 : ℝ) else 0
  have hdecomp : coupledTridiagStateMatrix s = (1 / 4 : ℝ) • 1 + A₀ := by
    ext ⟨i, r⟩ ⟨j, c⟩
    obtain rfl : r = 0 := Fin.eq_zero r
    obtain rfl : c = 0 := Fin.eq_zero c
    rcases eq_or_ne i j with rfl | hne
    · have hnadj : ¬ (pathDigraph s).Adj i i := isLoopless_pathDigraph s i
      simp only [coupledTridiagStateMatrix_apply, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one, A₀, Matrix.of_apply, hnadj, add_zero]
    · have hne_sig : (⟨i, (0 : Fin 1)⟩ : Σ _ : Fin s, Fin 1) ≠ ⟨j, 0⟩ :=
        fun h ↦ hne (congrArg Sigma.fst h)
      simp [coupledTridiagStateMatrix_apply, A₀, hne, Matrix.one_apply_ne hne_sig]
  rw [hdecomp]
  calc
    ‖(1 / 4 : ℝ) • (1 : Matrix (Σ _ : Fin s, Fin 1) (Σ _ : Fin s, Fin 1) ℝ) + A₀‖
      ≤ ‖(1 / 4 : ℝ) • (1 : Matrix (Σ _ : Fin s, Fin 1) (Σ _ : Fin s, Fin 1) ℝ)‖ + ‖A₀‖ :=
        norm_add_le _ _
    _ ≤ (1 / 4 : ℝ) + (1 / 4 : ℝ) := by
        refine add_le_add ?_ (coupledTridiagOffDiag_opNorm_le_quarter s)
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        exact mul_le_of_le_one_right (by norm_num) Matrix.l2_opNorm_one_le
    _ = 1 / 2 := by norm_num

/-- Coupled tridiagonal state matrix paired with `B = Q = R = 1` satisfies
`IsUniformDiscreteLQR 1 1 1 (1 / 2)` uniformly across all dimensions `s : ℕ`. -/
theorem isUniformDiscreteLQR_coupledTridiag (s : ℕ) :
    let n : Fin s → ℕ := fun _ ↦ 1
    let A := coupledTridiagStateMatrix s
    let I_s : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ := 1
    IsUniformDiscreteLQR 1 1 1 (1 / 2) A I_s I_s I_s := by
  intro n A I_s
  rw [isUniformDiscreteLQR_iff]
  have hA_le_half : ‖A‖ ≤ (1 / 2 : ℝ) := coupledTridiagStateMatrix_opNorm_le_half s
  have hA_le_one : ‖A‖ ≤ 1 := hA_le_half.trans (by norm_num)
  have hI_le_one : ‖I_s‖ ≤ 1 := Matrix.l2_opNorm_one_le
  have hA_symm : A.IsSymm := by
    ext p q
    simp only [Matrix.transpose_apply, A, coupledTridiagStateMatrix_apply]
    rcases eq_or_ne q.1 p.1 with hqp | hqp
    · simp [hqp]
    · have hpq : p.1 ≠ q.1 := ne_comm.mp hqp
      have hadj_iff : (pathDigraph s).Adj q.1 p.1 ↔ (pathDigraph s).Adj p.1 q.1 :=
        ⟨fun h ↦ isSymmetric_pathDigraph s h, fun h ↦ isSymmetric_pathDigraph s h⟩
      simp only [hqp, hpq, ↓reduceIte, hadj_iff]
  have hpow : ∀ k : ℕ, ‖A ^ k‖ ≤ 1 * (1 / 2 : ℝ) ^ k := fun k ↦ by
    cases k with
    | zero => simpa using Matrix.l2_opNorm_one_le
    | succ k =>
      rw [one_mul]
      exact (norm_pow_le' A (Nat.succ_pos k)).trans
        (pow_le_pow_left₀ (norm_nonneg A) hA_le_half (k + 1))
  refine ⟨⟨hA_le_one, hI_le_one, hI_le_one, hI_le_one⟩, ⟨0, by simp, by simpa using hpow⟩,
    ⟨Matrix.PosSemidef.one, 0, by simp, fun k ↦ ?_⟩, ?_⟩
  · simpa [hA_symm.eq] using hpow k
  · rw [one_smul]
    change (1 - (1 : Matrix (Σ j, Fin (n j)) (Σ j, Fin (n j)) ℝ)).PosSemidef
    rw [sub_self]; exact Matrix.PosSemidef.zero

/-- **Remark 6.1 — Coupled Tridiagonal Discrete LQR Family with Uniform Spatial Exponential Decay
and Full Singular Spectrum (`NN_ocp.tex` lines 146–166, Figure 8 `\label{fig:SVD}`)**:
there exist uniform constants `0 < C_P`, `0 < C_K`, and `ρ ∈ (0, 1)` **independent of `s`** such
that for every dimension `s : ℕ`, taking the coupled tridiagonal state matrix
`A = coupledTridiagStateMatrix s` (`‖A‖ ≤ 1 / 2`) and `B = Q = R = 1` on `pathDigraph s`:
1. There exists a unique positive-semidefinite DARE solution `P` (`IsDARE A 1 1 1 P`), which is
   uniformly `(C_P, ρ)`-SED (`IsSED (pathDigraph s) C_P ρ P`).
2. For every `s ≥ 2`, `P` is strictly non-diagonal (`∃ i j : Fin s, i ≠ j ∧ matrixBlock P i j ≠ 0`).
3. Yet `(P - 1).PosSemidef` holds in every dimension `s`, so **every** singular value / Rayleigh
   quotient of `P` is bounded below by `1`: `∀ v, ‖v‖ ≤ ‖P.toEuclideanLin v‖` and `P.rank = s`
   (full rank across all `s`, proving that decaying sensitivity does **not** imply singular-value
   decay). -/
theorem exists_coupled_tridiag_dare_no_svd_decay :
    ∃ (C_P C_K ρ : ℝ), 0 < C_P ∧ 0 < C_K ∧ ρ ∈ Set.Ioo 0 1 ∧
      ∀ s : ℕ,
        let n : Fin s → ℕ := fun _ ↦ 1
        let A := coupledTridiagStateMatrix s
        let I_s : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ := 1
        ∃! P : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ,
          P.PosSemidef ∧ IsDARE A I_s I_s I_s P ∧
          IsSED (pathDigraph s) C_P ρ P ∧
          Matrix.HasSpatialExpDecay (pathDigraph s) C_K ρ (Matrix.lqrGain A I_s I_s P) ∧
          (P - I_s).PosSemidef ∧
          (∀ v : EuclideanSpace ℝ (Σ j : Fin s, Fin (n j)), ‖v‖ ≤ ‖P.toEuclideanLin v‖) ∧
          P.rank = s ∧
          (2 ≤ s → ∃ i j : Fin s, i ≠ j ∧ matrixBlock P i j ≠ 0) := by
  obtain ⟨C_P, C_K, ρ, hCP, hCK, hρ, hpath⟩ :=
    exists_dare_isSED_pathDigraph (b := 1) le_rfl (L := 1) (η := 1) (κ := 1) (μ := 1 / 2)
      zero_lt_one zero_lt_one zero_lt_one ⟨by norm_num, by norm_num⟩
  refine ⟨C_P, C_K, ρ, hCP, hCK, hρ, fun s ↦ ?_⟩
  intro n A I_s
  have hunif : IsUniformDiscreteLQR 1 1 1 (1 / 2) A I_s I_s I_s :=
    isUniformDiscreteLQR_coupledTridiag s
  obtain ⟨P, ⟨hP_psd, hP_dare⟩, hP_uniq⟩ :=
    hunif.existsUnique_posSemidef_isDARE zero_lt_one ⟨by norm_num, by norm_num⟩
  have hI_band : Matrix.IsGraphBlockBanded (pathDigraph s) 1 I_s :=
    Matrix.isGraphBlockBanded_one (pathDigraph s) 1
  obtain ⟨hP_sed, hK_sed, _, _⟩ := hpath s n n A I_s I_s I_s P
    (coupledTridiagStateMatrix_banded s) hI_band hI_band hI_band hunif hP_psd hP_dare
  have hricc : Matrix.riccatiStep A I_s I_s I_s P = P := isDARE_iff_riccatiStep_eq.mp hP_dare
  have hjoseph := Matrix.riccatiStep_eq_joseph A I_s
    (Q := I_s) (R := I_s) Matrix.PosSemidef.one Matrix.PosDef.one hP_psd
  rw [hricc] at hjoseph
  let K := Matrix.lqrGain A I_s I_s P
  let Acl := A - I_s * K
  have hP_sub_I : P - I_s = Kᵀ * I_s * K + Aclᵀ * P * Acl := by
    have hj' : P = I_s + Kᵀ * I_s * K + Aclᵀ * P * Acl := hjoseph
    calc
      P - I_s = (I_s + Kᵀ * I_s * K + Aclᵀ * P * Acl) - I_s := congrArg (· - I_s) hj'
      _ = Kᵀ * I_s * K + Aclᵀ * P * Acl := by abel
  have hP_ge_I : (P - I_s).PosSemidef := by
    rw [hP_sub_I]
    have h1 : (Kᵀ * I_s * K).PosSemidef := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Matrix.PosSemidef.one.conjTranspose_mul_mul_same K
    have h2 : (Aclᵀ * P * Acl).PosSemidef := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hP_psd.conjTranspose_mul_mul_same Acl
    exact h1.add h2
  have hP_lower : ∀ v : EuclideanSpace ℝ (Σ j : Fin s, Fin (n j)),
      ‖v‖ ≤ ‖P.toEuclideanLin v‖ := fun v ↦ by
    rcases eq_or_ne v 0 with rfl | hv_ne
    · simp
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      have hdot_nonneg : 0 ≤ v.ofLp ⬝ᵥ ((P - I_s) *ᵥ v.ofLp) := by
        simpa only [star_trivial] using hP_ge_I.dotProduct_mulVec_nonneg v.ofLp
      rw [sub_mulVec, show I_s = 1 from rfl, one_mulVec, dotProduct_sub, sub_nonneg] at hdot_nonneg
      have hv_sq : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
        simpa [dotProduct, sq] using (EuclideanSpace.real_norm_sq_eq v).symm
      have hPv_inner : v.ofLp ⬝ᵥ (P *ᵥ v.ofLp) = ⟪v, P.toEuclideanLin v⟫_ℝ := by
        simp [PiLp.inner_apply, dotProduct, mulVec, mul_comm]
      have hcs : ‖v‖ ^ 2 ≤ ‖v‖ * ‖P.toEuclideanLin v‖ :=
        calc
          ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := hv_sq.symm
          _ ≤ v.ofLp ⬝ᵥ (P *ᵥ v.ofLp) := hdot_nonneg
          _ = ⟪v, P.toEuclideanLin v⟫_ℝ := hPv_inner
          _ ≤ ‖v‖ * ‖P.toEuclideanLin v‖ := real_inner_le_norm _ _
      rw [sq] at hcs; exact le_of_mul_le_mul_left hcs hv_pos
  have hP_pd : P.PosDef := by
    have hP_eq : P = I_s + (P - I_s) := by abel
    exact hP_eq ▸ Matrix.PosDef.one.add_posSemidef hP_ge_I
  have hP_rank : P.rank = s := by
    rw [Matrix.rank_of_isUnit P hP_pd.isUnit, Fintype.card_sigma]; simp
  have hP_coupled : 2 ≤ s → ∃ i j : Fin s, i ≠ j ∧ matrixBlock P i j ≠ 0 := fun hs2 ↦ by
    by_contra hdiag_all; push Not at hdiag_all
    let d : (Σ j : Fin s, Fin (n j)) → ℝ := fun p ↦ P p p
    have hP_diag : P = Matrix.diagonal d := by
      ext ⟨i, r⟩ ⟨j, c⟩; obtain rfl : r = 0 := Fin.eq_zero r; obtain rfl : c = 0 := Fin.eq_zero c
      rcases eq_or_ne i j with rfl | hij
      · simp [d]
      · have hne_sig : (⟨i, (0 : Fin 1)⟩ : Σ j : Fin s, Fin (n j)) ≠ ⟨j, 0⟩ :=
          fun h ↦ hij (congrArg Sigma.fst h)
        have hzero : P ⟨i, 0⟩ ⟨j, 0⟩ = 0 := by
          simpa [matrixBlock_apply] using congrFun (congrFun (hdiag_all i j hij) 0) 0
        rw [hzero, Matrix.diagonal_apply_ne _ hne_sig]
    have hd_ge_one : ∀ p : Σ j : Fin s, Fin (n j), 1 ≤ d p := fun p ↦ by
      let ep : (Σ j : Fin s, Fin (n j)) → ℝ := Pi.single p 1
      have hnn : 0 ≤ ep ⬝ᵥ ((P - I_s) *ᵥ ep) := by
        simpa only [star_trivial] using hP_ge_I.dotProduct_mulVec_nonneg ep
      have heval : ep ⬝ᵥ ((P - I_s) *ᵥ ep) = d p - 1 := by simp [ep, hP_diag, I_s]
      linarith
    have h1d_ne : ∀ p, 1 + d p ≠ 0 := fun p ↦ by linarith [hd_ge_one p]
    have hIP_inv : (I_s + Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun p ↦ (1 + d p)⁻¹) := by
      have hIP_eq : I_s + Matrix.diagonal d = Matrix.diagonal (fun p ↦ 1 + d p) := by
        change 1 + Matrix.diagonal d = Matrix.diagonal (fun p ↦ 1 + d p)
        rw [← Matrix.diagonal_one, Matrix.diagonal_add]
      rw [hIP_eq]; exact Matrix.inv_eq_right_inv (by
        rw [Matrix.diagonal_mul_diagonal]
        ext p q; rcases eq_or_ne p q with rfl | hpq
        · simp [mul_inv_cancel₀ (h1d_ne p)]
        · simp [Matrix.diagonal_apply_ne _ hpq, Matrix.one_apply_ne hpq])
    let m_diag : (Σ j : Fin s, Fin (n j)) → ℝ := fun p ↦ d p - d p * (1 + d p)⁻¹ * d p
    have hm_pos : ∀ p, 0 < m_diag p := fun p ↦ by
      have hp1 : 1 ≤ d p := hd_ge_one p; have hden : 0 < 1 + d p := by linarith
      rw [show m_diag p = d p / (1 + d p) by dsimp [m_diag]; field_simp [hden.ne']; ring]
      positivity
    have hM_eq : Aᵀ * P * A - Aᵀ * P * I_s * (I_s + I_sᵀ * P * I_s)⁻¹ * I_sᵀ * P * A =
        Aᵀ * Matrix.diagonal m_diag * A := by
      have hsimp : I_s + I_sᵀ * P * I_s = I_s + P := by simp [I_s]
      rw [hsimp, show Aᵀ * P * I_s = Aᵀ * P by simp [I_s],
        show Aᵀ * P * (I_s + P)⁻¹ * I_sᵀ * P * A = Aᵀ * (P * (I_s + P)⁻¹ * P) * A by
          simp [I_s, Matrix.mul_assoc], ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; rw [hP_diag, hIP_inv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
        ← Matrix.diagonal_sub]
    let p₀ : Σ j : Fin s, Fin (n j) := ⟨⟨0, by omega⟩, 0⟩
    let p₁ : Σ j : Fin s, Fin (n j) := ⟨⟨1, by omega⟩, 0⟩
    have hp01_ne : p₀ ≠ p₁ := fun h ↦ by
      have := congrArg (fun x ↦ x.1.val) h; dsimp [p₀, p₁] at this; omega
    have hentry := congrFun (congrFun (isDARE_iff.mp hP_dare) p₀) p₁
    rw [hM_eq, Matrix.add_apply,
      show P p₀ p₁ = 0 by rw [hP_diag, Matrix.diagonal_apply_ne _ hp01_ne],
      show I_s p₀ p₁ = 0 from Matrix.one_apply_ne hp01_ne, add_zero] at hentry
    have hsum_entry : (Aᵀ * Matrix.diagonal m_diag * A) p₀ p₁ =
        ∑ k : Σ j : Fin s, Fin (n j), A k p₀ * m_diag k * A k p₁ := by
      simp [Matrix.mul_apply, Matrix.diagonal_apply]
    rw [hsum_entry] at hentry
    have hA_nonneg : ∀ a b, 0 ≤ A a b := fun a b ↦ by
      change 0 ≤ coupledTridiagStateMatrix s a b; rw [coupledTridiagStateMatrix_apply]
      split_ifs <;> norm_num
    have hterm_nonneg : ∀ k, 0 ≤ A k p₀ * m_diag k * A k p₁ := fun k ↦
      mul_nonneg (mul_nonneg (hA_nonneg k p₀) (hm_pos k).le) (hA_nonneg k p₁)
    have hp0_pos : 0 < A p₀ p₀ * m_diag p₀ * A p₀ p₁ := by
      have hA00 : A p₀ p₀ = 1 / 4 := by
        change coupledTridiagStateMatrix s p₀ p₀ = 1 / 4; simp [p₀]
      have hA01 : A p₀ p₁ = 1 / 8 := by
        have hadj : (pathDigraph s).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := Or.inl rfl
        have hne01 : (⟨0, by omega⟩ : Fin s) ≠ ⟨1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        change coupledTridiagStateMatrix s p₀ p₁ = 1 / 8
        simp only [coupledTridiagStateMatrix_apply, p₀, p₁, hne01, ↓reduceIte, hadj]
      rw [hA00, hA01]; exact mul_pos (mul_pos (by norm_num) (hm_pos p₀)) (by norm_num)
    have hsum_pos : 0 < ∑ k : Σ j : Fin s, Fin (n j), A k p₀ * m_diag k * A k p₁ :=
      lt_of_lt_of_le hp0_pos
        (Finset.single_le_sum (fun k _ ↦ hterm_nonneg k) (Finset.mem_univ p₀))
    linarith
  exact ⟨P, ⟨hP_psd, hP_dare, hP_sed, hK_sed, hP_ge_I, hP_lower, hP_rank, hP_coupled⟩,
    fun P' hP' ↦ hP_uniq P' ⟨hP'.1, hP'.2.1⟩⟩

/-- Positive and negative witnesses for `IsDARE` and `IsUniformDiscreteLQR`. -/
theorem witnesses_isDARE_and_isUniformDiscreteLQR {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] :
    IsDARE (0 : Matrix ι ι ℝ) (1 : Matrix ι ι ℝ) 1 1 1 ∧
      ¬ IsDARE (0 : Matrix ι ι ℝ) (1 : Matrix ι ι ℝ) 1 1 0 ∧
      IsUniformDiscreteLQR 1 1 1 (1 / 2)
        (coupledTridiagStateMatrix 2) (1 : Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ)
        1 1 ∧
      ¬ IsUniformDiscreteLQR 1 1 1 (1 / 2)
        ((2 : ℝ) • (1 : Matrix ι ι ℝ)) (0 : Matrix ι ι ℝ) 1 1 := by
  refine ⟨by simp [isDARE_iff], by rw [isDARE_iff]; simp, isUniformDiscreteLQR_coupledTridiag 2, ?_⟩
  intro hunif
  obtain ⟨⟨hA_le, _, _, _⟩, _, _, _⟩ := isUniformDiscreteLQR_iff.mp hunif
  have h1_ge : (1 : ℝ) ≤ ‖(1 : Matrix ι ι ℝ)‖ := by
    obtain ⟨i₀⟩ : Nonempty ι := inferInstance
    let v : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ 1
    have hle := (1 : Matrix ι ι ℝ).l2_opNorm_mulVec v
    rw [Matrix.one_mulVec, show ‖v‖ = 1 by simp [v], mul_one] at hle
    exact hle.trans_eq' (by simp [v])
  rw [norm_smul, Real.norm_of_nonneg zero_le_two] at hA_le; linarith
end DiscreteLQRSNNAndSVD
end DecayingSensitivity
end Papers.arxiv_2502_08559
