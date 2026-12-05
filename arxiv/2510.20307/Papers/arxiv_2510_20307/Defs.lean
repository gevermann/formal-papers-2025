module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Pandelis
   Kourtessis, Dimitra I. Kaklamani, Iakovos S. Venieris, "Ergodic Mutual Information and Outage
   Probability for SIM-Assisted Holographic MIMO Communications", arXiv:2510.20307 (v1),
   https://arxiv.org/abs/2510.20307. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.WirtingerGradient
public import PaperLib.Probability.RandomMatrix.ComplexGaussianMatrix
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Order.LiminfLimsup
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.PosSemidef.Determinant
public import TauCeti.Analysis.Matrix.Sqrt
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Architecture and Channel Model for SIM-Assisted Holographic MIMO

This module formalizes the stacked intelligent metasurface (SIM) architecture, Kronecker
holographic MIMO (HMIMO) fading channel model, instantaneous mutual information carrier, unit
modulus phase-shift manifold with Euclidean projection, layerwise SIM matrix factorizations, and
large-dimensional random matrix standing assumptions.

## Main definitions

* `Papers.arxiv_2510_20307.phaseCoeff`, `Papers.arxiv_2510_20307.phaseCoeffVec`,
  `Papers.arxiv_2510_20307.layerPhaseMatrix`: unit-modulus complex transmission coefficients
  and diagonal per-layer metasurface matrices.
* `Papers.arxiv_2510_20307.unitModulusSet`, `Papers.arxiv_2510_20307.projUnitModulus`:
  feasible unit-modulus phase sets and generalized componentwise metric projection onto the
  complex unit torus (reusing `Complex.unitCircleProj` away from `0`).
* `Papers.arxiv_2510_20307.txSIMMatrix`, `Papers.arxiv_2510_20307.rxSIMMatrix`,
  `Papers.arxiv_2510_20307.SIMArchitecture`: multilayer transmitter and receiver wave-domain
  transfer matrices together with exact single-layer splittings `txLeftFactor` / `txRightFactor`
  and `rxLeftFactor` / `rxRightFactor`.
* `Papers.arxiv_2510_20307.sincCorrMatrix`, `Papers.arxiv_2510_20307.sincCorrMatrixC`,
  `Papers.arxiv_2510_20307.normSincCorrMatrix`,
  `Papers.arxiv_2510_20307.normSincCorrMatrixC`,
  `Papers.arxiv_2510_20307.freeSpacePathLossDB`, `Papers.arxiv_2510_20307.pathLossDB`:
  isotropic spatial correlation matrices and log-distance path-loss model.
* `Papers.arxiv_2510_20307.equivTxCorr`, `Papers.arxiv_2510_20307.equivRxCorr`,
  `Papers.arxiv_2510_20307.hmimoChannel`, `Papers.arxiv_2510_20307.totalChannel`,
  `Papers.arxiv_2510_20307.equivChannel`, `Papers.arxiv_2510_20307.receivedSignal`,
  `Papers.arxiv_2510_20307.snrParam`, `Papers.arxiv_2510_20307.mutualInfo`,
  `Papers.arxiv_2510_20307.rayleighChannelLaw`: effective spatial correlations, HMIMO channel
  factorizations, signal model, mutual information random variable, and Rayleigh fading law.
* `Papers.arxiv_2510_20307.SatisfiesAssumption1`,
  `Papers.arxiv_2510_20307.SatisfiesAssumption2`,
  `Papers.arxiv_2510_20307.SatisfiesAssumption3`: asymptotic dimension-ratio, spectral-norm,
  and normalized-trace regimes, accompanied by joint non-vacuity witnesses.

## Source correspondence

* `arXiv:2510.20307v1`, system and channel model.
* `arXiv:2510.20307v1`, asymptotic regime assumptions and mutual information.
* `arXiv:2510.20307v1`, feasible unit-modulus sets, unit-circle projection, and SIM layer
  differential splittings.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_20307

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-! ### Unit-modulus phase shifts, diagonal SIM layer matrices, and unit-circle projection -/

/-- Unit-modulus transmission coefficient `exp (I * θ)` associated with phase shift `θ`. -/
noncomputable def phaseCoeff (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (θ : ℂ))

/-- Explicit exponential formula for `phaseCoeff`. -/
theorem phaseCoeff_def (θ : ℝ) : phaseCoeff θ = Complex.exp (Complex.I * (θ : ℂ)) := by rfl

/-- At zero phase angle, the transmission coefficient is `1`. -/
@[simp]
theorem phaseCoeff_zero : phaseCoeff 0 = 1 := by simp [phaseCoeff]

/-- Every phase-shift transmission coefficient has unit modulus. -/
@[simp]
theorem norm_phaseCoeff (θ : ℝ) : ‖phaseCoeff θ‖ = 1 := by
  rw [phaseCoeff_def, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I θ

/-- Every phase-shift transmission coefficient is nonzero. -/
theorem phaseCoeff_ne_zero (θ : ℝ) : phaseCoeff θ ≠ 0 := by
  rw [phaseCoeff_def]
  exact Complex.exp_ne_zero _

/-- Complex conjugation negates the phase angle of `phaseCoeff`. -/
theorem star_phaseCoeff (θ : ℝ) : star (phaseCoeff θ) = phaseCoeff (-θ) := by
  simp [phaseCoeff, Complex.ext_iff, Complex.exp_re, Complex.exp_im]

/-- Vector of unit-modulus transmission coefficients generated from real phase angles. -/
noncomputable def phaseCoeffVec {d : ℕ} (θ : Fin d → ℝ) : Fin d → ℂ :=
  fun i ↦ phaseCoeff (θ i)

/-- Unapplied definition of `phaseCoeffVec`. -/
theorem phaseCoeffVec_def {d : ℕ} : phaseCoeffVec (d := d) = fun θ i ↦ phaseCoeff (θ i) := by rfl

/-- Coordinate evaluation of `phaseCoeffVec`. -/
@[simp]
theorem phaseCoeffVec_apply {d : ℕ} (θ : Fin d → ℝ) (i : Fin d) :
    phaseCoeffVec θ i = phaseCoeff (θ i) := by rfl

/-- Diagonal metasurface transmission matrix associated with a complex coefficient vector. -/
def layerPhaseMatrix {d : ℕ} (v : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal v

/-- Representation of `layerPhaseMatrix` as `Matrix.diagonal`. -/
theorem layerPhaseMatrix_def {d : ℕ} (v : Fin d → ℂ) :
    layerPhaseMatrix v = Matrix.diagonal v := by rfl

/-- Diagonal entry of `layerPhaseMatrix`. -/
@[simp]
theorem layerPhaseMatrix_apply_same {d : ℕ} (v : Fin d → ℂ) (i : Fin d) :
    layerPhaseMatrix v i i = v i := by
  simp [layerPhaseMatrix]

/-- Off-diagonal entry of `layerPhaseMatrix`. -/
@[simp]
theorem layerPhaseMatrix_apply_ne {d : ℕ} (v : Fin d → ℂ) {i j : Fin d} (h : i ≠ j) :
    layerPhaseMatrix v i j = 0 := by
  simp [layerPhaseMatrix, h]

/-- The all-ones coefficient vector gives the identity layer matrix. -/
@[simp]
theorem layerPhaseMatrix_one (d : ℕ) : layerPhaseMatrix (1 : Fin d → ℂ) = 1 := by
  simp [layerPhaseMatrix]

/-- The zero coefficient vector gives the zero layer matrix. -/
@[simp]
theorem layerPhaseMatrix_zero (d : ℕ) : layerPhaseMatrix (0 : Fin d → ℂ) = 0 := by
  simp [layerPhaseMatrix]

/-- Linearity of `layerPhaseMatrix` with respect to addition. -/
theorem layerPhaseMatrix_add {d : ℕ} (u v : Fin d → ℂ) :
    layerPhaseMatrix (u + v) = layerPhaseMatrix u + layerPhaseMatrix v := by
  ext i j; by_cases h : i = j <;> simp [h]

/-- Linearity of `layerPhaseMatrix` with respect to scalar multiplication. -/
theorem layerPhaseMatrix_smul {d : ℕ} (c : ℂ) (v : Fin d → ℂ) :
    layerPhaseMatrix (c • v) = c • layerPhaseMatrix v := by
  ext i j; by_cases h : i = j <;> simp [h]

/-- Conjugate transpose of a diagonal metasurface phase matrix. -/
theorem conjTranspose_layerPhaseMatrix {d : ℕ} (v : Fin d → ℂ) :
    (layerPhaseMatrix v)ᴴ = layerPhaseMatrix (star v) := by
  simp [layerPhaseMatrix]

/-- Product of two diagonal metasurface phase matrices. -/
theorem layerPhaseMatrix_mul_layerPhaseMatrix {d : ℕ} (u v : Fin d → ℂ) :
    layerPhaseMatrix u * layerPhaseMatrix v = layerPhaseMatrix (u * v) := by
  simp [layerPhaseMatrix, Matrix.diagonal_mul_diagonal]

/-- Cyclic trace expansion of a matrix product sandwiching a diagonal metasurface matrix. -/
theorem trace_mul_layerPhaseMatrix_mul {d m : ℕ}
    (A : Matrix (Fin m) (Fin d) ℂ) (v : Fin d → ℂ) (B : Matrix (Fin d) (Fin m) ℂ) :
    (A * layerPhaseMatrix v * B).trace = ∑ i : Fin d, (B * A) i i * v i := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp [Matrix.trace, layerPhaseMatrix, Matrix.mul_diagonal]

/-- Feasible set of `d`-dimensional complex vectors with unit-modulus coordinates. -/
def unitModulusSet (d : ℕ) : Set (Fin d → ℂ) :=
  {v | ∀ i, ‖v i‖ = 1}

/-- Explicit set-builder formula for `unitModulusSet`. -/
theorem unitModulusSet_def (d : ℕ) : unitModulusSet d = {v | ∀ i, ‖v i‖ = 1} := by rfl

/-- Membership characterization for `unitModulusSet`. -/
@[simp]
theorem mem_unitModulusSet_iff {d : ℕ} {v : Fin d → ℂ} :
    v ∈ unitModulusSet d ↔ ∀ i, ‖v i‖ = 1 := by rfl

/-- Every vector of phase coefficients belongs to `unitModulusSet`. -/
theorem phaseCoeffVec_mem_unitModulusSet {d : ℕ} (θ : Fin d → ℝ) :
    phaseCoeffVec θ ∈ unitModulusSet d := by simp

/-- The all-ones vector belongs to `unitModulusSet`. -/
theorem one_mem_unitModulusSet (d : ℕ) : (1 : Fin d → ℂ) ∈ unitModulusSet d := by simp

/-- The feasible unit-modulus set is nonempty in every dimension. -/
theorem unitModulusSet_nonempty (d : ℕ) : (unitModulusSet d).Nonempty :=
  ⟨1, one_mem_unitModulusSet d⟩

/-- The feasible unit-modulus torus is closed in `Fin d → ℂ`. -/
theorem isClosed_unitModulusSet (d : ℕ) : IsClosed (unitModulusSet d) := by
  have h_eq : unitModulusSet d = ⋂ i : Fin d, {v : Fin d → ℂ | ‖v i‖ = 1} := by ext v; simp
  rw [h_eq]
  exact isClosed_iInter fun i ↦
    isClosed_eq (continuous_norm.comp (continuous_apply i)) continuous_const

/-- The feasible unit-modulus torus is bounded in `Fin d → ℂ`. -/
theorem isBounded_unitModulusSet (d : ℕ) : Bornology.IsBounded (unitModulusSet d) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, fun v hv ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun i ↦ le_of_eq (hv i)

/-- The feasible unit-modulus torus is compact in `Fin d → ℂ`. -/
theorem isCompact_unitModulusSet (d : ℕ) : IsCompact (unitModulusSet d) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_unitModulusSet d) (isBounded_unitModulusSet d)

/-- Any unit-modulus coefficient vector defines a right-unitary diagonal layer matrix. -/
theorem layerPhaseMatrix_mul_conjTranspose {d : ℕ} {v : Fin d → ℂ}
    (hv : v ∈ unitModulusSet d) :
    layerPhaseMatrix v * (layerPhaseMatrix v)ᴴ = 1 := by
  rw [conjTranspose_layerPhaseMatrix, layerPhaseMatrix_mul_layerPhaseMatrix,
    ← layerPhaseMatrix_one]
  congr 1
  ext i
  have hsq : Complex.normSq (v i) = 1 := by rw [Complex.normSq_eq_norm_sq, hv i, one_pow]
  rw [Pi.mul_apply, Pi.star_apply, Complex.star_def, Complex.mul_conj, hsq]
  simp

/-- Any unit-modulus coefficient vector defines a left-unitary diagonal layer matrix. -/
theorem conjTranspose_mul_layerPhaseMatrix {d : ℕ} {v : Fin d → ℂ}
    (hv : v ∈ unitModulusSet d) :
    (layerPhaseMatrix v)ᴴ * layerPhaseMatrix v = 1 := by
  rw [conjTranspose_layerPhaseMatrix, layerPhaseMatrix_mul_layerPhaseMatrix,
    ← layerPhaseMatrix_one]
  congr 1
  ext i
  have hsq : Complex.normSq (v i) = 1 := by rw [Complex.normSq_eq_norm_sq, hv i, one_pow]
  rw [Pi.mul_apply, Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj, hsq]
  simp

/-- Coordinatewise projection onto `unitModulusSet d` with tie-breaking phases `θ₀` at `0`. -/
noncomputable def projUnitModulus {d : ℕ} (u : Fin d → ℂ) (θ₀ : Fin d → ℝ) : Fin d → ℂ :=
  fun i ↦ if u i = 0 then phaseCoeff (θ₀ i) else Complex.unitCircleProj (u i)

/-- Unapplied definition of `projUnitModulus`. -/
theorem projUnitModulus_def {d : ℕ} :
    projUnitModulus (d := d) =
      fun u θ₀ i ↦ if u i = 0 then phaseCoeff (θ₀ i) else Complex.unitCircleProj (u i) := by
  rfl

/-- Coordinate evaluation of `projUnitModulus`. -/
@[simp]
theorem projUnitModulus_apply {d : ℕ} (u : Fin d → ℂ) (θ₀ : Fin d → ℝ) (i : Fin d) :
    projUnitModulus u θ₀ i =
      if u i = 0 then phaseCoeff (θ₀ i) else Complex.unitCircleProj (u i) := by rfl

/-- The projection `projUnitModulus u θ₀` always lies in `unitModulusSet d`. -/
theorem projUnitModulus_mem_unitModulusSet {d : ℕ} (u : Fin d → ℂ) (θ₀ : Fin d → ℝ) :
    projUnitModulus u θ₀ ∈ unitModulusSet d := by
  intro i
  simp only [projUnitModulus_apply]
  split_ifs
  · exact norm_phaseCoeff (θ₀ i)
  · exact Complex.norm_unitCircleProj (u i)

/-- `projUnitModulus` fixes every vector that already belongs to `unitModulusSet d`. -/
theorem projUnitModulus_eq_self {d : ℕ} {u : Fin d → ℂ} (hu : u ∈ unitModulusSet d)
    (θ₀ : Fin d → ℝ) :
    projUnitModulus u θ₀ = u := by
  ext i
  have hi : ‖u i‖ = 1 := hu i
  have hne : u i ≠ 0 := by intro h0; simp [h0] at hi
  simp [hne, Complex.unitCircleProj_of_norm_eq_one hi]

/-- Nearest-point optimality of `projUnitModulus` in each coordinate over `unitModulusSet d`. -/
theorem norm_sub_projUnitModulus_le {d : ℕ} (u : Fin d → ℂ) (θ₀ : Fin d → ℝ)
    {w : Fin d → ℂ} (hw : w ∈ unitModulusSet d) (i : Fin d) :
    ‖u i - projUnitModulus u θ₀ i‖ ≤ ‖u i - w i‖ := by
  have hwi : ‖w i‖ = 1 := hw i
  simp only [projUnitModulus_apply]
  split_ifs with h
  · simp [h, hwi]
  · rw [Complex.unitCircleProj_eq_div_norm h]
    have hnorm_ne : (‖u i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
    have hrewrite : u i - u i / (‖u i‖ : ℂ) =
        (((‖u i‖ - 1 : ℝ) : ℂ) * (u i / (‖u i‖ : ℂ))) := by
      field_simp [hnorm_ne]; push_cast; ring
    have hunit : ‖u i / (‖u i‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h)]
    calc
      ‖u i - u i / (‖u i‖ : ℂ)‖ = ‖((‖u i‖ - 1 : ℝ) : ℂ) * (u i / (‖u i‖ : ℂ))‖ := by
        rw [hrewrite]
      _ = |‖u i‖ - 1| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hunit, mul_one]
      _ = |‖u i‖ - ‖w i‖| := by rw [hwi]
      _ ≤ ‖u i - w i‖ := abs_norm_sub_norm_le (u i) (w i)

/-- Euclidean sum-of-squares optimality of `projUnitModulus` on `unitModulusSet d`. -/
theorem sum_sq_norm_sub_projUnitModulus_le {d : ℕ} (u : Fin d → ℂ) (θ₀ : Fin d → ℝ)
    {w : Fin d → ℂ} (hw : w ∈ unitModulusSet d) :
    ∑ i : Fin d, ‖u i - projUnitModulus u θ₀ i‖ ^ 2 ≤ ∑ i : Fin d, ‖u i - w i‖ ^ 2 :=
  Finset.sum_le_sum fun i _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_projUnitModulus_le u θ₀ hw i) 2

/-! ### Multilayer transmitter and receiver SIM architectures and layer factorizations -/

private def txPartialAux {M Nt L : ℕ}
    (W₁ : Matrix (Fin M) (Fin Nt) ℂ) (W : Fin L → Matrix (Fin M) (Fin M) ℂ)
    (φ : Fin L → Fin M → ℂ) : (n : ℕ) → n < L → Matrix (Fin M) (Fin Nt) ℂ
  | 0, h0 => layerPhaseMatrix (φ ⟨0, h0⟩) * W₁
  | m + 1, hm =>
      layerPhaseMatrix (φ ⟨m + 1, hm⟩) * W ⟨m + 1, hm⟩ *
        txPartialAux W₁ W φ m (Nat.lt_of_succ_lt hm)

private def txLeftAux {M L : ℕ}
    (W : Fin L → Matrix (Fin M) (Fin M) ℂ) (φ : Fin L → Fin M → ℂ) (l : ℕ) :
    (n : ℕ) → n < L → Matrix (Fin M) (Fin M) ℂ
  | 0, _ => 1
  | m + 1, hm =>
      if l ≤ m then
        layerPhaseMatrix (φ ⟨m + 1, hm⟩) * W ⟨m + 1, hm⟩ *
          txLeftAux W φ l m (Nat.lt_of_succ_lt hm)
      else 1

/-- Cumulative transmitter SIM transfer matrix from the input antenna array through layer `l`. -/
def txPartial {M Nt L : ℕ}
    (W₁ : Matrix (Fin M) (Fin Nt) ℂ) (W : Fin L → Matrix (Fin M) (Fin M) ℂ)
    (φ : Fin L → Fin M → ℂ) (l : Fin L) : Matrix (Fin M) (Fin Nt) ℂ :=
  txPartialAux W₁ W φ l.1 l.2

/-- Total `L`-layer transmitter SIM wave-domain precoding matrix
`Φ^L W^L ⋯ Φ^2 W^2 Φ^1 W^1` (returning `0` when `L = 0`). -/
def txSIMMatrix {M Nt L : ℕ}
    (W₁ : Matrix (Fin M) (Fin Nt) ℂ) (W : Fin L → Matrix (Fin M) (Fin M) ℂ)
    (φ : Fin L → Fin M → ℂ) : Matrix (Fin M) (Fin Nt) ℂ :=
  if hL : 0 < L then txPartial W₁ W φ ⟨L - 1, Nat.sub_lt hL Nat.zero_lt_one⟩ else 0

/-- Explicit formula for `txSIMMatrix`. -/
theorem txSIMMatrix_def {M Nt L : ℕ}
    (W₁ : Matrix (Fin M) (Fin Nt) ℂ) (W : Fin L → Matrix (Fin M) (Fin M) ℂ)
    (φ : Fin L → Fin M → ℂ) :
    txSIMMatrix W₁ W φ =
      if hL : 0 < L then txPartial W₁ W φ ⟨L - 1, Nat.sub_lt hL Nat.zero_lt_one⟩ else 0 := by rfl

/-- Right-hand factor `W^l Φ^{l-1} W^{l-1} ⋯ Φ^1 W^1` preceding layer `l` in `txSIMMatrix`. -/
def txRightFactor {M Nt L : ℕ}
    (W₁ : Matrix (Fin M) (Fin Nt) ℂ) (W : Fin L → Matrix (Fin M) (Fin M) ℂ)
    (φ : Fin L → Fin M → ℂ) (l : Fin L) : Matrix (Fin M) (Fin Nt) ℂ :=
  match l with
  | ⟨0, _⟩ => W₁
  | ⟨m + 1, hm⟩ => W ⟨m + 1, hm⟩ * txPartial W₁ W φ ⟨m, Nat.lt_of_succ_lt hm⟩

/-- Left-hand factor `Φ^L W^L ⋯ Φ^{l+1} W^{l+1}` succeeding layer `l` in `txSIMMatrix`. -/
def txLeftFactor {M L : ℕ}
    (W : Fin L → Matrix (Fin M) (Fin M) ℂ) (φ : Fin L → Fin M → ℂ) (l : Fin L) :
    Matrix (Fin M) (Fin M) ℂ :=
  txLeftAux W φ l.1 (L - 1) (Nat.sub_lt (Nat.zero_lt_of_lt l.2) Nat.zero_lt_one)

/-- Single-layer transmitter SIM matrix equals `Φ^1 W^1`. -/
@[simp]
theorem txSIMMatrix_one_layer {M Nt : ℕ}
    (W₁ : Matrix (Fin M) (Fin Nt) ℂ) (W : Fin 1 → Matrix (Fin M) (Fin M) ℂ)
    (φ : Fin 1 → Fin M → ℂ) :
    txSIMMatrix W₁ W φ = layerPhaseMatrix (φ 0) * W₁ := by rfl

/-- Every cumulative transmitter SIM matrix splits as `layerPhaseMatrix (φ l) * txRightFactor`. -/
theorem txPartial_eq_mul_layerPhaseMatrix {M Nt L : ℕ}
    (W₁ : Matrix (Fin M) (Fin Nt) ℂ) (W : Fin L → Matrix (Fin M) (Fin M) ℂ)
    (φ : Fin L → Fin M → ℂ) (l : Fin L) :
    txPartial W₁ W φ l = layerPhaseMatrix (φ l) * txRightFactor W₁ W φ l := by
  rcases l with ⟨_ | m, hm⟩
  · rfl
  · simp [txPartial, txPartialAux, txRightFactor, Matrix.mul_assoc]

private theorem txPartialAux_eq_txLeftAux_mul {M Nt L : ℕ}
    (W₁ : Matrix (Fin M) (Fin Nt) ℂ) (W : Fin L → Matrix (Fin M) (Fin M) ℂ)
    (φ : Fin L → Fin M → ℂ) {l n : ℕ} (hl : l < L) (hn : n < L) (hln : l ≤ n) :
    txPartialAux W₁ W φ n hn = txLeftAux W φ l n hn * txPartialAux W₁ W φ l hl := by
  induction n with
  | zero =>
    obtain rfl : l = 0 := Nat.eq_zero_of_le_zero hln
    simp [txLeftAux]
  | succ m ih =>
    rcases Nat.of_le_succ hln with hlm | rfl
    · simp only [txPartialAux, txLeftAux, hlm, ↓reduceIte]
      rw [Matrix.mul_assoc _ (txLeftAux W φ l m _), ih (Nat.lt_of_succ_lt hn) hlm]
    · simp [txLeftAux, Nat.not_succ_le_self m]

/-- Exact splitting of `txSIMMatrix` isolating the `l`-th layer phase matrix `Φ^l`. -/
theorem txSIMMatrix_eq_mul_layerPhaseMatrix {M Nt L : ℕ}
    (W₁ : Matrix (Fin M) (Fin Nt) ℂ) (W : Fin L → Matrix (Fin M) (Fin M) ℂ)
    (φ : Fin L → Fin M → ℂ) (l : Fin L) :
    txSIMMatrix W₁ W φ =
      txLeftFactor W φ l * layerPhaseMatrix (φ l) * txRightFactor W₁ W φ l := by
  have hL : 0 < L := Nat.zero_lt_of_lt l.2
  have hle : l.1 ≤ L - 1 := Nat.le_sub_one_of_lt l.2
  simp only [txSIMMatrix, hL, ↓reduceDIte, txPartial, txLeftFactor]
  rw [txPartialAux_eq_txLeftAux_mul W₁ W φ l.2 (Nat.sub_lt hL Nat.zero_lt_one) hle]
  change txLeftAux W φ l.1 (L - 1) _ * txPartial W₁ W φ l = _
  rw [txPartial_eq_mul_layerPhaseMatrix, Matrix.mul_assoc]

private theorem txPartialAux_update_of_gt {M Nt L : ℕ}
    (W₁ : Matrix (Fin M) (Fin Nt) ℂ) (W : Fin L → Matrix (Fin M) (Fin M) ℂ)
    (φ : Fin L → Fin M → ℂ) (l : Fin L) (v : Fin M → ℂ) :
    ∀ {n : ℕ} (hn : n < L), n < l.1 →
      txPartialAux W₁ W (Function.update φ l v) n hn = txPartialAux W₁ W φ n hn
  | 0, h0, hlt => by
    have hne : (⟨0, h0⟩ : Fin L) ≠ l := Fin.ne_of_val_ne (Nat.ne_of_lt hlt)
    simp [txPartialAux, Function.update_of_ne hne]
  | m + 1, hm, hlt => by
    have hne : (⟨m + 1, hm⟩ : Fin L) ≠ l := Fin.ne_of_val_ne (Nat.ne_of_lt hlt)
    simp [txPartialAux, Function.update_of_ne hne,
      txPartialAux_update_of_gt W₁ W φ l v (Nat.lt_of_succ_lt hm) (Nat.lt_of_succ_lt hlt)]

private theorem txLeftAux_update_self {M L : ℕ}
    (W : Fin L → Matrix (Fin M) (Fin M) ℂ) (φ : Fin L → Fin M → ℂ)
    (l : Fin L) (v : Fin M → ℂ) :
    ∀ (n : ℕ) (hn : n < L),
      txLeftAux W (Function.update φ l v) l.1 n hn = txLeftAux W φ l.1 n hn
  | 0, _ => rfl
  | m + 1, hm => by
    simp only [txLeftAux]
    split_ifs with hlm
    · have hne : (⟨m + 1, hm⟩ : Fin L) ≠ l :=
        Fin.ne_of_val_ne (Nat.ne_of_gt (Nat.lt_succ_of_le hlm))
      simp [Function.update_of_ne hne, txLeftAux_update_self W φ l v m (Nat.lt_of_succ_lt hm)]
    · rfl

/-- `txLeftFactor` at layer `l` is independent of the phase vector at layer `l`. -/
@[simp]
theorem txLeftFactor_update_self {M L : ℕ}
    (W : Fin L → Matrix (Fin M) (Fin M) ℂ) (φ : Fin L → Fin M → ℂ)
    (l : Fin L) (v : Fin M → ℂ) :
    txLeftFactor W (Function.update φ l v) l = txLeftFactor W φ l :=
  txLeftAux_update_self W φ l v (L - 1) (Nat.sub_lt (Nat.zero_lt_of_lt l.2) Nat.zero_lt_one)

/-- `txRightFactor` at layer `l` is independent of the phase vector at layer `l`. -/
@[simp]
theorem txRightFactor_update_self {M Nt L : ℕ}
    (W₁ : Matrix (Fin M) (Fin Nt) ℂ) (W : Fin L → Matrix (Fin M) (Fin M) ℂ)
    (φ : Fin L → Fin M → ℂ) (l : Fin L) (v : Fin M → ℂ) :
    txRightFactor W₁ W (Function.update φ l v) l = txRightFactor W₁ W φ l := by
  rcases l with ⟨_ | m, hm⟩
  · rfl
  · simp only [txRightFactor, txPartial]
    rw [txPartialAux_update_of_gt W₁ W φ ⟨m + 1, hm⟩ v (Nat.lt_of_succ_lt hm)
      (Nat.lt_succ_self m)]

/-- Updating layer `l` of `txSIMMatrix` acts purely linearly on `layerPhaseMatrix v`. -/
theorem txSIMMatrix_update {M Nt L : ℕ}
    (W₁ : Matrix (Fin M) (Fin Nt) ℂ) (W : Fin L → Matrix (Fin M) (Fin M) ℂ)
    (φ : Fin L → Fin M → ℂ) (l : Fin L) (v : Fin M → ℂ) :
    txSIMMatrix W₁ W (Function.update φ l v) =
      txLeftFactor W φ l * layerPhaseMatrix v * txRightFactor W₁ W φ l := by
  rw [txSIMMatrix_eq_mul_layerPhaseMatrix W₁ W (Function.update φ l v) l]; simp

private def rxPartialAux {Nr N K : ℕ}
    (U₁ : Matrix (Fin Nr) (Fin N) ℂ) (U : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (ψ : Fin K → Fin N → ℂ) : (n : ℕ) → n < K → Matrix (Fin Nr) (Fin N) ℂ
  | 0, h0 => U₁ * layerPhaseMatrix (ψ ⟨0, h0⟩)
  | m + 1, hm =>
      rxPartialAux U₁ U ψ m (Nat.lt_of_succ_lt hm) *
        U ⟨m + 1, hm⟩ * layerPhaseMatrix (ψ ⟨m + 1, hm⟩)

private def rxRightAux {N K : ℕ}
    (U : Fin K → Matrix (Fin N) (Fin N) ℂ) (ψ : Fin K → Fin N → ℂ) (k : ℕ) :
    (n : ℕ) → n < K → Matrix (Fin N) (Fin N) ℂ
  | 0, _ => 1
  | m + 1, hm =>
      if k ≤ m then
        rxRightAux U ψ k m (Nat.lt_of_succ_lt hm) *
          U ⟨m + 1, hm⟩ * layerPhaseMatrix (ψ ⟨m + 1, hm⟩)
      else 1

/-- Cumulative receiver SIM transfer matrix from the output antenna array through layer `k`. -/
def rxPartial {Nr N K : ℕ}
    (U₁ : Matrix (Fin Nr) (Fin N) ℂ) (U : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (ψ : Fin K → Fin N → ℂ) (k : Fin K) : Matrix (Fin Nr) (Fin N) ℂ :=
  rxPartialAux U₁ U ψ k.1 k.2

/-- Total `K`-layer receiver SIM wave-domain combining matrix
`U^1 Ψ^1 U^2 Ψ^2 ⋯ U^K Ψ^K` (returning `0` when `K = 0`). -/
def rxSIMMatrix {Nr N K : ℕ}
    (U₁ : Matrix (Fin Nr) (Fin N) ℂ) (U : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (ψ : Fin K → Fin N → ℂ) : Matrix (Fin Nr) (Fin N) ℂ :=
  if hK : 0 < K then rxPartial U₁ U ψ ⟨K - 1, Nat.sub_lt hK Nat.zero_lt_one⟩ else 0

/-- Explicit formula for `rxSIMMatrix`. -/
theorem rxSIMMatrix_def {Nr N K : ℕ}
    (U₁ : Matrix (Fin Nr) (Fin N) ℂ) (U : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (ψ : Fin K → Fin N → ℂ) :
    rxSIMMatrix U₁ U ψ =
      if hK : 0 < K then rxPartial U₁ U ψ ⟨K - 1, Nat.sub_lt hK Nat.zero_lt_one⟩ else 0 := by rfl

/-- Left-hand factor `U^1 Ψ^1 ⋯ Ψ^{k-1} U^k` preceding layer `k` in `rxSIMMatrix`. -/
def rxLeftFactor {Nr N K : ℕ}
    (U₁ : Matrix (Fin Nr) (Fin N) ℂ) (U : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (ψ : Fin K → Fin N → ℂ) (k : Fin K) : Matrix (Fin Nr) (Fin N) ℂ :=
  match k with
  | ⟨0, _⟩ => U₁
  | ⟨m + 1, hm⟩ => rxPartial U₁ U ψ ⟨m, Nat.lt_of_succ_lt hm⟩ * U ⟨m + 1, hm⟩

/-- Right-hand factor `U^{k+1} Ψ^{k+1} ⋯ U^K Ψ^K` succeeding layer `k` in `rxSIMMatrix`. -/
def rxRightFactor {N K : ℕ}
    (U : Fin K → Matrix (Fin N) (Fin N) ℂ) (ψ : Fin K → Fin N → ℂ) (k : Fin K) :
    Matrix (Fin N) (Fin N) ℂ :=
  rxRightAux U ψ k.1 (K - 1) (Nat.sub_lt (Nat.zero_lt_of_lt k.2) Nat.zero_lt_one)

/-- Single-layer receiver SIM matrix equals `U^1 Ψ^1`. -/
@[simp]
theorem rxSIMMatrix_one_layer {Nr N : ℕ}
    (U₁ : Matrix (Fin Nr) (Fin N) ℂ) (U : Fin 1 → Matrix (Fin N) (Fin N) ℂ)
    (ψ : Fin 1 → Fin N → ℂ) :
    rxSIMMatrix U₁ U ψ = U₁ * layerPhaseMatrix (ψ 0) := by rfl

/-- Every cumulative receiver SIM matrix splits as `rxLeftFactor * layerPhaseMatrix (ψ k)`. -/
theorem rxPartial_eq_mul_layerPhaseMatrix {Nr N K : ℕ}
    (U₁ : Matrix (Fin Nr) (Fin N) ℂ) (U : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (ψ : Fin K → Fin N → ℂ) (k : Fin K) :
    rxPartial U₁ U ψ k = rxLeftFactor U₁ U ψ k * layerPhaseMatrix (ψ k) := by
  rcases k with ⟨_ | m, hm⟩ <;> rfl

private theorem rxPartialAux_eq_mul_rxRightAux {Nr N K : ℕ}
    (U₁ : Matrix (Fin Nr) (Fin N) ℂ) (U : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (ψ : Fin K → Fin N → ℂ) {k n : ℕ} (hk : k < K) (hn : n < K) (hkn : k ≤ n) :
    rxPartialAux U₁ U ψ n hn = rxPartialAux U₁ U ψ k hk * rxRightAux U ψ k n hn := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkn
    simp [rxRightAux]
  | succ m ih =>
    rcases Nat.of_le_succ hkn with hkm | rfl
    · simp only [rxPartialAux, rxRightAux, hkm, ↓reduceIte]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← ih (Nat.lt_of_succ_lt hn) hkm]
    · simp [rxRightAux, Nat.not_succ_le_self m]

/-- Exact splitting of `rxSIMMatrix` isolating the `k`-th layer phase matrix `Ψ^k`. -/
theorem rxSIMMatrix_eq_mul_layerPhaseMatrix {Nr N K : ℕ}
    (U₁ : Matrix (Fin Nr) (Fin N) ℂ) (U : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (ψ : Fin K → Fin N → ℂ) (k : Fin K) :
    rxSIMMatrix U₁ U ψ =
      rxLeftFactor U₁ U ψ k * layerPhaseMatrix (ψ k) * rxRightFactor U ψ k := by
  have hK : 0 < K := Nat.zero_lt_of_lt k.2
  have hle : k.1 ≤ K - 1 := Nat.le_sub_one_of_lt k.2
  simp only [rxSIMMatrix, hK, ↓reduceDIte, rxPartial, rxRightFactor]
  rw [rxPartialAux_eq_mul_rxRightAux U₁ U ψ k.2 (Nat.sub_lt hK Nat.zero_lt_one) hle]
  change rxPartial U₁ U ψ k * rxRightAux U ψ k.1 (K - 1) _ = _
  rw [rxPartial_eq_mul_layerPhaseMatrix]

private theorem rxPartialAux_update_of_gt {Nr N K : ℕ}
    (U₁ : Matrix (Fin Nr) (Fin N) ℂ) (U : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (ψ : Fin K → Fin N → ℂ) (k : Fin K) (v : Fin N → ℂ) :
    ∀ {n : ℕ} (hn : n < K), n < k.1 →
      rxPartialAux U₁ U (Function.update ψ k v) n hn = rxPartialAux U₁ U ψ n hn
  | 0, h0, hlt => by
    have hne : (⟨0, h0⟩ : Fin K) ≠ k := Fin.ne_of_val_ne (Nat.ne_of_lt hlt)
    simp [rxPartialAux, Function.update_of_ne hne]
  | m + 1, hm, hlt => by
    have hne : (⟨m + 1, hm⟩ : Fin K) ≠ k := Fin.ne_of_val_ne (Nat.ne_of_lt hlt)
    simp [rxPartialAux, Function.update_of_ne hne,
      rxPartialAux_update_of_gt U₁ U ψ k v (Nat.lt_of_succ_lt hm) (Nat.lt_of_succ_lt hlt)]

private theorem rxRightAux_update_self {N K : ℕ}
    (U : Fin K → Matrix (Fin N) (Fin N) ℂ) (ψ : Fin K → Fin N → ℂ)
    (k : Fin K) (v : Fin N → ℂ) :
    ∀ (n : ℕ) (hn : n < K),
      rxRightAux U (Function.update ψ k v) k.1 n hn = rxRightAux U ψ k.1 n hn
  | 0, _ => rfl
  | m + 1, hm => by
    simp only [rxRightAux]
    split_ifs with hkm
    · have hne : (⟨m + 1, hm⟩ : Fin K) ≠ k :=
        Fin.ne_of_val_ne (Nat.ne_of_gt (Nat.lt_succ_of_le hkm))
      simp [Function.update_of_ne hne, rxRightAux_update_self U ψ k v m (Nat.lt_of_succ_lt hm)]
    · rfl

/-- `rxLeftFactor` at layer `k` is independent of the phase vector at layer `k`. -/
@[simp]
theorem rxLeftFactor_update_self {Nr N K : ℕ}
    (U₁ : Matrix (Fin Nr) (Fin N) ℂ) (U : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (ψ : Fin K → Fin N → ℂ) (k : Fin K) (v : Fin N → ℂ) :
    rxLeftFactor U₁ U (Function.update ψ k v) k = rxLeftFactor U₁ U ψ k := by
  rcases k with ⟨_ | m, hm⟩
  · rfl
  · simp only [rxLeftFactor, rxPartial]
    rw [rxPartialAux_update_of_gt U₁ U ψ ⟨m + 1, hm⟩ v (Nat.lt_of_succ_lt hm)
      (Nat.lt_succ_self m)]

/-- `rxRightFactor` at layer `k` is independent of the phase vector at layer `k`. -/
@[simp]
theorem rxRightFactor_update_self {N K : ℕ}
    (U : Fin K → Matrix (Fin N) (Fin N) ℂ) (ψ : Fin K → Fin N → ℂ)
    (k : Fin K) (v : Fin N → ℂ) :
    rxRightFactor U (Function.update ψ k v) k = rxRightFactor U ψ k :=
  rxRightAux_update_self U ψ k v (K - 1) (Nat.sub_lt (Nat.zero_lt_of_lt k.2) Nat.zero_lt_one)

/-- Updating layer `k` of `rxSIMMatrix` acts purely linearly on `layerPhaseMatrix v`. -/
theorem rxSIMMatrix_update {Nr N K : ℕ}
    (U₁ : Matrix (Fin Nr) (Fin N) ℂ) (U : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (ψ : Fin K → Fin N → ℂ) (k : Fin K) (v : Fin N → ℂ) :
    rxSIMMatrix U₁ U (Function.update ψ k v) =
      rxLeftFactor U₁ U ψ k * layerPhaseMatrix v * rxRightFactor U ψ k := by
  rw [rxSIMMatrix_eq_mul_layerPhaseMatrix U₁ U (Function.update ψ k v) k]; simp

/-- Deterministic inter-layer Rayleigh-Sommerfeld diffraction matrices of a dual-SIM transceiver
with `Nt` transmit antennas, `Nr` receive antennas, `L` transmit layers of `M` meta-atoms, and
`K` receive layers of `N` meta-atoms. -/
structure SIMArchitecture (Nr Nt M N L K : ℕ) where
  /-- Input diffraction matrix from the `Nt` transmit antennas to the first transmit SIM layer. -/
  W₁ : Matrix (Fin M) (Fin Nt) ℂ
  /-- Inter-layer diffraction matrices across the `L` transmitter SIM layers. -/
  W : Fin L → Matrix (Fin M) (Fin M) ℂ
  /-- Output diffraction matrix from the first receiver SIM layer to the `Nr` receive antennas. -/
  U₁ : Matrix (Fin Nr) (Fin N) ℂ
  /-- Inter-layer diffraction matrices across the `K` receiver SIM layers. -/
  U : Fin K → Matrix (Fin N) (Fin N) ℂ

/-- Transmitter SIM precoding matrix induced by `arch` and phase-shift profile `φ`. -/
def SIMArchitecture.txMatrix {Nr Nt M N L K : ℕ}
    (arch : SIMArchitecture Nr Nt M N L K) (φ : Fin L → Fin M → ℂ) :
    Matrix (Fin M) (Fin Nt) ℂ :=
  txSIMMatrix arch.W₁ arch.W φ

/-- Explicit formula for `SIMArchitecture.txMatrix`. -/
theorem SIMArchitecture.txMatrix_def {Nr Nt M N L K : ℕ}
    (arch : SIMArchitecture Nr Nt M N L K) (φ : Fin L → Fin M → ℂ) :
    arch.txMatrix φ = txSIMMatrix arch.W₁ arch.W φ := by rfl

/-- Receiver SIM combining matrix induced by `arch` and phase-shift profile `ψ`. -/
def SIMArchitecture.rxMatrix {Nr Nt M N L K : ℕ}
    (arch : SIMArchitecture Nr Nt M N L K) (ψ : Fin K → Fin N → ℂ) :
    Matrix (Fin Nr) (Fin N) ℂ :=
  rxSIMMatrix arch.U₁ arch.U ψ

/-- Explicit formula for `SIMArchitecture.rxMatrix`. -/
theorem SIMArchitecture.rxMatrix_def {Nr Nt M N L K : ℕ}
    (arch : SIMArchitecture Nr Nt M N L K) (ψ : Fin K → Fin N → ℂ) :
    arch.rxMatrix ψ = rxSIMMatrix arch.U₁ arch.U ψ := by rfl

/-! ### Spatial correlation matrices, path loss, channel model, and mutual information -/

/-- Real isotropic spatial correlation matrix with entries `Real.sinc (2 * d_{i,j} / λ)`. -/
noncomputable def sincCorrMatrix {d : ℕ} (distMat : Fin d → Fin d → ℝ) (wavelength : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ Real.sinc (2 * distMat i j / wavelength)

/-- Unapplied definition of `sincCorrMatrix`. -/
theorem sincCorrMatrix_def {d : ℕ} :
    sincCorrMatrix (d := d) =
      fun distMat wavelength ↦ Matrix.of fun i j ↦ Real.sinc (2 * distMat i j / wavelength) := by
  rfl

/-- Entrywise evaluation of `sincCorrMatrix`. -/
@[simp]
theorem sincCorrMatrix_apply {d : ℕ} (distMat : Fin d → Fin d → ℝ) (wavelength : ℝ)
    (i j : Fin d) :
    sincCorrMatrix distMat wavelength i j = Real.sinc (2 * distMat i j / wavelength) := by rfl

/-- Complex-valued isotropic spatial correlation matrix obtained by coercing `sincCorrMatrix`. -/
noncomputable def sincCorrMatrixC {d : ℕ} (distMat : Fin d → Fin d → ℝ) (wavelength : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  (sincCorrMatrix distMat wavelength).map Complex.ofReal

/-- Unapplied definition of `sincCorrMatrixC`. -/
theorem sincCorrMatrixC_def {d : ℕ} :
    sincCorrMatrixC (d := d) =
      fun distMat wavelength ↦ (sincCorrMatrix distMat wavelength).map Complex.ofReal := by rfl

/-- Entrywise evaluation of `sincCorrMatrixC`. -/
@[simp]
theorem sincCorrMatrixC_apply {d : ℕ} (distMat : Fin d → Fin d → ℝ) (wavelength : ℝ)
    (i j : Fin d) :
    sincCorrMatrixC distMat wavelength i j = (Real.sinc (2 * distMat i j / wavelength) : ℂ) := by
  rfl

/-- Symmetry of `sincCorrMatrix` when the inter-element distance matrix is symmetric. -/
theorem isSymm_sincCorrMatrix {d : ℕ} {distMat : Fin d → Fin d → ℝ}
    (hSymm : ∀ i j, distMat i j = distMat j i) (wavelength : ℝ) :
    (sincCorrMatrix distMat wavelength).IsSymm := by
  ext i j; simp [Matrix.transpose_apply, hSymm j i]

/-- Hermitianness of `sincCorrMatrixC` when the inter-element distance matrix is symmetric. -/
theorem isHermitian_sincCorrMatrixC {d : ℕ} {distMat : Fin d → Fin d → ℝ}
    (hSymm : ∀ i j, distMat i j = distMat j i) (wavelength : ℝ) :
    (sincCorrMatrixC distMat wavelength).IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply, hSymm j i]

/-- Unit diagonal of `sincCorrMatrix` when self-distances vanish. -/
theorem sincCorrMatrix_diag_of_zero {d : ℕ} {distMat : Fin d → Fin d → ℝ}
    (hDiag : ∀ i, distMat i i = 0) (wavelength : ℝ) (i : Fin d) :
    sincCorrMatrix distMat wavelength i i = 1 := by simp [hDiag i]

/-- Unit diagonal of `sincCorrMatrixC` when self-distances vanish. -/
theorem sincCorrMatrixC_diag_of_zero {d : ℕ} {distMat : Fin d → Fin d → ℝ}
    (hDiag : ∀ i, distMat i i = 0) (wavelength : ℝ) (i : Fin d) :
    sincCorrMatrixC distMat wavelength i i = 1 := by simp [hDiag i]

/-- Trace of `sincCorrMatrixC` equals the array size `d` when self-distances vanish. -/
theorem trace_sincCorrMatrixC_of_zero {d : ℕ} {distMat : Fin d → Fin d → ℝ}
    (hDiag : ∀ i, distMat i i = 0) (wavelength : ℝ) :
    (sincCorrMatrixC distMat wavelength).trace = (d : ℂ) := by
  simp [Matrix.trace, hDiag]

/-- Normalized isotropic spatial correlation matrix using `Real.sinc (π * (2 * d_{i,j} / λ))`. -/
noncomputable def normSincCorrMatrix {d : ℕ} (distMat : Fin d → Fin d → ℝ) (wavelength : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ Real.sinc (Real.pi * (2 * distMat i j / wavelength))

/-- Complex coercion of `normSincCorrMatrix`. -/
noncomputable def normSincCorrMatrixC {d : ℕ} (distMat : Fin d → Fin d → ℝ) (wavelength : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  (normSincCorrMatrix distMat wavelength).map Complex.ofReal

/-- Entrywise evaluation of `normSincCorrMatrixC`. -/
@[simp]
theorem normSincCorrMatrixC_apply {d : ℕ} (distMat : Fin d → Fin d → ℝ) (wavelength : ℝ)
    (i j : Fin d) :
    normSincCorrMatrixC distMat wavelength i j =
      (Real.sinc (Real.pi * (2 * distMat i j / wavelength)) : ℂ) := by rfl

/-- Free-space reference path loss in decibels `20 log₁₀ (4 π d₀ / λ)`. -/
noncomputable def freeSpacePathLossDB (d₀ wavelength : ℝ) : ℝ :=
  20 * Real.logb 10 (4 * Real.pi * d₀ / wavelength)

/-- Explicit formula for `freeSpacePathLossDB`. -/
theorem freeSpacePathLossDB_def (d₀ wavelength : ℝ) :
    freeSpacePathLossDB d₀ wavelength = 20 * Real.logb 10 (4 * Real.pi * d₀ / wavelength) := by
  rfl

/-- Log-distance average path loss with shadow fading in decibels. -/
noncomputable def pathLossDB (d d₀ wavelength b X_δ : ℝ) : ℝ :=
  freeSpacePathLossDB d₀ wavelength + 10 * b * Real.logb 10 (d / d₀) + X_δ

/-- Explicit formula for `pathLossDB`. -/
theorem pathLossDB_def (d d₀ wavelength b X_δ : ℝ) :
    pathLossDB d d₀ wavelength b X_δ =
      freeSpacePathLossDB d₀ wavelength + 10 * b * Real.logb 10 (d / d₀) + X_δ := by rfl

/-- At the reference distance `d = d₀ ≠ 0`, the distance-dependent path-loss term vanishes. -/
@[simp]
theorem pathLossDB_at_ref {d₀ : ℝ} (hd₀ : d₀ ≠ 0) (wavelength b X_δ : ℝ) :
    pathLossDB d₀ d₀ wavelength b X_δ = freeSpacePathLossDB d₀ wavelength + X_δ := by
  simp [pathLossDB, div_self hd₀]

/-- Equivalent transmitter spatial correlation matrix `Pᴴ * RT * P`. -/
def equivTxCorr {M Nt : ℕ} (RT : Matrix (Fin M) (Fin M) ℂ) (P : Matrix (Fin M) (Fin Nt) ℂ) :
    Matrix (Fin Nt) (Fin Nt) ℂ :=
  Pᴴ * RT * P

/-- Explicit formula for `equivTxCorr`. -/
theorem equivTxCorr_def {M Nt : ℕ} (RT : Matrix (Fin M) (Fin M) ℂ)
    (P : Matrix (Fin M) (Fin Nt) ℂ) : equivTxCorr RT P = Pᴴ * RT * P := by rfl

/-- Equivalent receiver spatial correlation matrix `D * RR * Dᴴ`. -/
def equivRxCorr {Nr N : ℕ} (RR : Matrix (Fin N) (Fin N) ℂ) (D : Matrix (Fin Nr) (Fin N) ℂ) :
    Matrix (Fin Nr) (Fin Nr) ℂ :=
  D * RR * Dᴴ

/-- Explicit formula for `equivRxCorr`. -/
theorem equivRxCorr_def {Nr N : ℕ} (RR : Matrix (Fin N) (Fin N) ℂ)
    (D : Matrix (Fin Nr) (Fin N) ℂ) : equivRxCorr RR D = D * RR * Dᴴ := by rfl

/-- Hermitianness of `equivTxCorr` when `RT` is Hermitian. -/
theorem isHermitian_equivTxCorr {M Nt : ℕ} {RT : Matrix (Fin M) (Fin M) ℂ}
    (hRT : RT.IsHermitian) (P : Matrix (Fin M) (Fin Nt) ℂ) :
    (equivTxCorr RT P).IsHermitian := by
  simp [Matrix.IsHermitian, equivTxCorr, Matrix.conjTranspose_mul, hRT.eq, Matrix.mul_assoc]

/-- Hermitianness of `equivRxCorr` when `RR` is Hermitian. -/
theorem isHermitian_equivRxCorr {Nr N : ℕ} {RR : Matrix (Fin N) (Fin N) ℂ}
    (hRR : RR.IsHermitian) (D : Matrix (Fin Nr) (Fin N) ℂ) :
    (equivRxCorr RR D).IsHermitian := by
  simp [Matrix.IsHermitian, equivRxCorr, Matrix.conjTranspose_mul, hRR.eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of `equivTxCorr` when `RT` is positive semidefinite. -/
theorem posSemidef_equivTxCorr {M Nt : ℕ} {RT : Matrix (Fin M) (Fin M) ℂ}
    (hRT : RT.PosSemidef) (P : Matrix (Fin M) (Fin Nt) ℂ) :
    (equivTxCorr RT P).PosSemidef := by
  simpa [equivTxCorr] using hRT.conjTranspose_mul_mul_same P

/-- Positive semidefiniteness of `equivRxCorr` when `RR` is positive semidefinite. -/
theorem posSemidef_equivRxCorr {Nr N : ℕ} {RR : Matrix (Fin N) (Fin N) ℂ}
    (hRR : RR.PosSemidef) (D : Matrix (Fin Nr) (Fin N) ℂ) :
    (equivRxCorr RR D).PosSemidef := by
  simpa [equivRxCorr] using hRR.mul_mul_conjTranspose_same D

/-- Gram factorization `(RT^{1/2} P)ᴴ (RT^{1/2} P) = equivTxCorr RT P` for PSD `RT`. -/
theorem conjTranspose_sqrt_mul_self_eq_equivTxCorr {M Nt : ℕ} {RT : Matrix (Fin M) (Fin M) ℂ}
    (hRT : RT.PosSemidef) (P : Matrix (Fin M) (Fin Nt) ℂ) :
    (CFC.sqrt RT * P)ᴴ * (CFC.sqrt RT * P) = equivTxCorr RT P := by
  have hh : (CFC.sqrt RT).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg RT)).isHermitian
  calc
    (CFC.sqrt RT * P)ᴴ * (CFC.sqrt RT * P)
        = Pᴴ * ((CFC.sqrt RT)ᴴ * CFC.sqrt RT) * P := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = Pᴴ * RT * P := by rw [hh.eq, CFC.sqrt_mul_sqrt_self RT hRT.nonneg]
    _ = equivTxCorr RT P := by rfl

/-- Gram factorization `(D RR^{1/2}) (D RR^{1/2})ᴴ = equivRxCorr RR D` for PSD `RR`. -/
theorem mul_sqrt_mul_conjTranspose_self_eq_equivRxCorr {Nr N : ℕ}
    {RR : Matrix (Fin N) (Fin N) ℂ} (hRR : RR.PosSemidef) (D : Matrix (Fin Nr) (Fin N) ℂ) :
    (D * CFC.sqrt RR) * (D * CFC.sqrt RR)ᴴ = equivRxCorr RR D := by
  have hh : (CFC.sqrt RR).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg RR)).isHermitian
  calc
    (D * CFC.sqrt RR) * (D * CFC.sqrt RR)ᴴ
        = D * (CFC.sqrt RR * (CFC.sqrt RR)ᴴ) * Dᴴ := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = D * RR * Dᴴ := by rw [hh.eq, CFC.sqrt_mul_sqrt_self RR hRR.nonneg]
    _ = equivRxCorr RR D := by rfl

/-- Kronecker-correlated HMIMO channel `RR^{1/2} * G_tilde * RT^{1/2}` between SIMs. -/
noncomputable def hmimoChannel {N M : ℕ}
    (RR : Matrix (Fin N) (Fin N) ℂ) (RT : Matrix (Fin M) (Fin M) ℂ)
    (G_tilde : Matrix (Fin N) (Fin M) ℂ) : Matrix (Fin N) (Fin M) ℂ :=
  CFC.sqrt RR * G_tilde * CFC.sqrt RT

/-- Explicit formula for `hmimoChannel`. -/
theorem hmimoChannel_def {N M : ℕ}
    (RR : Matrix (Fin N) (Fin N) ℂ) (RT : Matrix (Fin M) (Fin M) ℂ)
    (G_tilde : Matrix (Fin N) (Fin M) ℂ) :
    hmimoChannel RR RT G_tilde = CFC.sqrt RR * G_tilde * CFC.sqrt RT := by rfl

/-- End-to-end SIM-assisted MIMO channel `D * G * P`. -/
noncomputable def totalChannel {Nr Nt N M : ℕ}
    (D : Matrix (Fin Nr) (Fin N) ℂ) (RR : Matrix (Fin N) (Fin N) ℂ)
    (RT : Matrix (Fin M) (Fin M) ℂ) (P : Matrix (Fin M) (Fin Nt) ℂ)
    (G_tilde : Matrix (Fin N) (Fin M) ℂ) : Matrix (Fin Nr) (Fin Nt) ℂ :=
  D * hmimoChannel RR RT G_tilde * P

/-- Explicit formula for `totalChannel`. -/
theorem totalChannel_def {Nr Nt N M : ℕ}
    (D : Matrix (Fin Nr) (Fin N) ℂ) (RR : Matrix (Fin N) (Fin N) ℂ)
    (RT : Matrix (Fin M) (Fin M) ℂ) (P : Matrix (Fin M) (Fin Nt) ℂ)
    (G_tilde : Matrix (Fin N) (Fin M) ℂ) :
    totalChannel D RR RT P G_tilde = D * hmimoChannel RR RT G_tilde * P := by rfl

/-- Equivalent Kronecker channel `(D * RR^{1/2}) * G_tilde * (RT^{1/2} * P)`. -/
noncomputable def equivChannel {Nr Nt N M : ℕ}
    (D : Matrix (Fin Nr) (Fin N) ℂ) (RR : Matrix (Fin N) (Fin N) ℂ)
    (RT : Matrix (Fin M) (Fin M) ℂ) (P : Matrix (Fin M) (Fin Nt) ℂ)
    (G_tilde : Matrix (Fin N) (Fin M) ℂ) : Matrix (Fin Nr) (Fin Nt) ℂ :=
  (D * CFC.sqrt RR) * G_tilde * (CFC.sqrt RT * P)

/-- Explicit formula for `equivChannel`. -/
theorem equivChannel_def {Nr Nt N M : ℕ}
    (D : Matrix (Fin Nr) (Fin N) ℂ) (RR : Matrix (Fin N) (Fin N) ℂ)
    (RT : Matrix (Fin M) (Fin M) ℂ) (P : Matrix (Fin M) (Fin Nt) ℂ)
    (G_tilde : Matrix (Fin N) (Fin M) ℂ) :
    equivChannel D RR RT P G_tilde = (D * CFC.sqrt RR) * G_tilde * (CFC.sqrt RT * P) := by rfl

/-- Identity between the end-to-end SIM channel `D * G * P` and the equivalent Kronecker channel
`D * RR^{1/2} * G_tilde * RT^{1/2} * P`. -/
theorem totalChannel_eq_equivChannel {Nr Nt N M : ℕ}
    (D : Matrix (Fin Nr) (Fin N) ℂ) (RR : Matrix (Fin N) (Fin N) ℂ)
    (RT : Matrix (Fin M) (Fin M) ℂ) (P : Matrix (Fin M) (Fin Nt) ℂ)
    (G_tilde : Matrix (Fin N) (Fin M) ℂ) :
    totalChannel D RR RT P G_tilde = equivChannel D RR RT P G_tilde := by
  simp [totalChannel, hmimoChannel, equivChannel, Matrix.mul_assoc]

/-- Baseband received signal vector `y = H *ᵥ s + n`. -/
def receivedSignal {Nr Nt : ℕ}
    (H : Matrix (Fin Nr) (Fin Nt) ℂ) (s : Fin Nt → ℂ) (n : Fin Nr → ℂ) : Fin Nr → ℂ :=
  H *ᵥ s + n

/-- Unapplied definition of `receivedSignal`. -/
theorem receivedSignal_def {Nr Nt : ℕ} :
    receivedSignal (Nr := Nr) (Nt := Nt) = fun H s n ↦ H *ᵥ s + n := by rfl

/-- Coordinate evaluation of `receivedSignal`. -/
@[simp]
theorem receivedSignal_apply {Nr Nt : ℕ}
    (H : Matrix (Fin Nr) (Fin Nt) ℂ) (s : Fin Nt → ℂ) (n : Fin Nr → ℂ) (i : Fin Nr) :
    receivedSignal H s n i = (H *ᵥ s) i + n i := by rfl

/-- Normalized per-transmit-antenna SNR parameter `ρ = P_pow / (Nt * σ_sq)`. -/
noncomputable def snrParam (P_pow : ℝ) (Nt : ℕ) (σ_sq : ℝ) : ℝ :=
  P_pow / ((Nt : ℝ) * σ_sq)

/-- Explicit formula for `snrParam`. -/
theorem snrParam_def (P_pow : ℝ) (Nt : ℕ) (σ_sq : ℝ) :
    snrParam P_pow Nt σ_sq = P_pow / ((Nt : ℝ) * σ_sq) := by rfl

/-- Nonnegativity of `snrParam` for nonnegative transmit power and noise variance. -/
theorem snrParam_nonneg {P_pow σ_sq : ℝ} (hP : 0 ≤ P_pow) (Nt : ℕ) (hσ : 0 ≤ σ_sq) :
    0 ≤ snrParam P_pow Nt σ_sq :=
  div_nonneg hP (mul_nonneg (Nat.cast_nonneg Nt) hσ)

/-- Strict positivity of `snrParam` for positive power, positive antenna count, and positive
noise variance. -/
theorem snrParam_pos {P_pow σ_sq : ℝ} (hP : 0 < P_pow) {Nt : ℕ} (hNt : 1 ≤ Nt)
    (hσ : 0 < σ_sq) :
    0 < snrParam P_pow Nt σ_sq :=
  div_pos hP (mul_pos (Nat.cast_pos.mpr hNt) hσ)

/-- Instantaneous mutual information `log det (I_{Nr} + ρ H Hᴴ)` in nats/s/Hz. -/
noncomputable def mutualInfo {Nr Nt : ℕ} (ρ : ℝ) (H : Matrix (Fin Nr) (Fin Nt) ℂ) : ℝ :=
  Real.log (1 + (ρ : ℂ) • (H * Hᴴ)).det.re

/-- Explicit formula for `mutualInfo`. -/
theorem mutualInfo_def {Nr Nt : ℕ} (ρ : ℝ) (H : Matrix (Fin Nr) (Fin Nt) ℂ) :
    mutualInfo ρ H = Real.log (1 + (ρ : ℂ) • (H * Hᴴ)).det.re := by rfl

/-- At zero SNR, the mutual information vanishes. -/
@[simp]
theorem mutualInfo_zero_snr {Nr Nt : ℕ} (H : Matrix (Fin Nr) (Fin Nt) ℂ) :
    mutualInfo 0 H = 0 := by simp [mutualInfo]

/-- For the zero channel matrix, the mutual information vanishes. -/
@[simp]
theorem mutualInfo_zero_channel {Nr Nt : ℕ} (ρ : ℝ) :
    mutualInfo ρ (0 : Matrix (Fin Nr) (Fin Nt) ℂ) = 0 := by simp [mutualInfo]

/-- Conjugating-transposing the channel matrix preserves `mutualInfo` by Sylvester's identity. -/
theorem mutualInfo_conjTranspose {Nr Nt : ℕ} (ρ : ℝ) (H : Matrix (Fin Nr) (Fin Nt) ℂ) :
    mutualInfo ρ Hᴴ = mutualInfo ρ H := by
  simp only [mutualInfo, Matrix.conjTranspose_conjTranspose]
  have hdet : (1 + ((ρ : ℂ) • Hᴴ) * H).det = (1 + H * ((ρ : ℂ) • Hᴴ)).det :=
    Matrix.det_one_add_mul_comm ((ρ : ℂ) • Hᴴ) H
  simpa [Matrix.smul_mul, Matrix.mul_smul] using congrArg Complex.re hdet |> congrArg Real.log

/-- For `0 ≤ ρ`, the Gram determinant `det (I + ρ H Hᴴ)` has real part at least `1`. -/
theorem one_le_det_re_one_add_smul_mul_conjTranspose {Nr Nt : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (H : Matrix (Fin Nr) (Fin Nt) ℂ) :
    1 ≤ (1 + (ρ : ℂ) • (H * Hᴴ)).det.re := by
  have hsmul : (ρ : ℂ) • (H * Hᴴ) = ρ • (H * Hᴴ) := by ext i j; simp [Complex.real_smul]
  have hpsd : ((ρ : ℂ) • (H * Hᴴ)).PosSemidef := by
    rw [hsmul]
    exact (Matrix.posSemidef_self_mul_conjTranspose H).smul hρ
  exact (Complex.le_def.mp hpsd.one_le_det_one_add).1

/-- Instantaneous mutual information is nonnegative whenever `0 ≤ ρ`. -/
theorem mutualInfo_nonneg {Nr Nt : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (H : Matrix (Fin Nr) (Fin Nt) ℂ) :
    0 ≤ mutualInfo ρ H := by
  rw [mutualInfo_def]
  exact Real.log_nonneg (one_le_det_re_one_add_smul_mul_conjTranspose hρ H)

/-- Expansion of `mutualInfo` for `totalChannel D RR RT P G_tilde` in terms of `D`, `RR^{1/2}`,
`G_tilde`, `RT^{1/2}`, and `P`. -/
theorem mutualInfo_totalChannel_eq {Nr Nt N M : ℕ} (ρ : ℝ)
    (D : Matrix (Fin Nr) (Fin N) ℂ) (RR : Matrix (Fin N) (Fin N) ℂ)
    (RT : Matrix (Fin M) (Fin M) ℂ) (P : Matrix (Fin M) (Fin Nt) ℂ)
    (G_tilde : Matrix (Fin N) (Fin M) ℂ) :
    mutualInfo ρ (totalChannel D RR RT P G_tilde) =
      Real.log
        (1 + (ρ : ℂ) • (D * CFC.sqrt RR * G_tilde * CFC.sqrt RT * P * Pᴴ *
          CFC.sqrt RT * G_tildeᴴ * CFC.sqrt RR * Dᴴ)).det.re := by
  have hRR : (CFC.sqrt RR).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg RR)).isHermitian
  have hRT : (CFC.sqrt RT).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg RT)).isHermitian
  simp only [mutualInfo, totalChannel, hmimoChannel, Matrix.conjTranspose_mul, hRR.eq, hRT.eq]
  simp only [Matrix.mul_assoc]

/-- Scaled Rayleigh fading channel law `CN(0, (β / M) I_N ⊗ I_M)` on `N × M` complex matrices. -/
noncomputable def rayleighChannelLaw (N M : ℕ) (β : ℝ) : Measure (Matrix (Fin N) (Fin M) ℂ) :=
  complexGaussianMatrix N M 0 (((β / (M : ℝ) : ℝ) : ℂ) • 1)

/-- Explicit definition of `rayleighChannelLaw`. -/
theorem rayleighChannelLaw_def (N M : ℕ) (β : ℝ) :
    rayleighChannelLaw N M β = complexGaussianMatrix N M 0 (((β / (M : ℝ) : ℝ) : ℂ) • 1) := by rfl

/-- `rayleighChannelLaw N M β` is a probability measure for all dimensions and parameters. -/
instance isProbabilityMeasure_rayleighChannelLaw (N M : ℕ) (β : ℝ) :
    IsProbabilityMeasure (rayleighChannelLaw N M β) := by
  rw [rayleighChannelLaw_def]
  infer_instance

/-- For `0 ≤ β`, scaling a standard complex Gaussian matrix `W ~ CN(0, I_N ⊗ I_M)` by
`√(β / M)` yields `rayleighChannelLaw N M β`. -/
theorem map_smul_stdComplexGaussianMatrix_eq_rayleighChannelLaw (N M : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    (stdComplexGaussianMatrix N M).map
        (fun W : Matrix (Fin N) (Fin M) ℂ ↦ (Real.sqrt (β / (M : ℝ)) : ℂ) • W) =
      rayleighChannelLaw N M β := by
  set c : ℝ := Real.sqrt (β / (M : ℝ))
  let R : Matrix (Fin M) (Fin M) ℂ := (c : ℂ) • 1
  have hfun : (fun W : Matrix (Fin N) (Fin M) ℂ ↦ (c : ℂ) • W) = fun W ↦ W * R := by
    ext W i j; simp [R]
  rw [hfun, stdComplexGaussianMatrix_def,
    map_mul_right_complexGaussianMatrix N M M 0 Matrix.PosSemidef.one R, rayleighChannelLaw_def]
  congr 1
  · simp
  · have hsq : c * c = β / (M : ℝ) := Real.mul_self_sqrt (div_nonneg hβ (Nat.cast_nonneg M))
    have hc : (c : ℂ) * (c : ℂ) = ((β / (M : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hsq]
    ext i j
    simp [R, Matrix.conjTranspose_smul, ← mul_assoc, hc]

/-- Second-moment identity `∫ Gᴴ * G ∂(rayleighChannelLaw N M β) = (N * β / M) • 1` when
`0 ≤ β`. -/
theorem integral_conjTranspose_mul_rayleighChannelLaw (N M : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    ∫ G : Matrix (Fin N) (Fin M) ℂ, Gᴴ * G ∂rayleighChannelLaw N M β =
      (((N : ℝ) * β / (M : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
  have hdiv : 0 ≤ β / (M : ℝ) := div_nonneg hβ (Nat.cast_nonneg M)
  have hsmul :
      (((β / (M : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) =
        (β / (M : ℝ)) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
    ext i j; simp [Complex.real_smul]
  have hpsd : ((((β / (M : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))).PosSemidef := by
    rw [hsmul]
    exact Matrix.PosSemidef.one.smul hdiv
  rw [rayleighChannelLaw_def, integral_conjTranspose_mul_complexGaussianMatrix_zero N M hpsd,
    smul_smul]
  congr 1
  push_cast
  ring

/-! ### Large-dimensional RMT standing assumptions and joint non-vacuity -/

/-- Uniform positive lower and upper bounds on the pairwise antenna and metasurface dimension
ratios `Nt / M`, `N / Nr`, and `Nt / Nr` across sequence index `k`. -/
def SatisfiesAssumption1 (Nt Nr M N : ℕ → ℕ) : Prop :=
  ∃ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ,
    0 < a₁ ∧ a₁ ≤ b₁ ∧ 0 < a₂ ∧ a₂ ≤ b₂ ∧ 0 < a₃ ∧ a₃ ≤ b₃ ∧
    ∀ k : ℕ,
      1 ≤ Nt k ∧ 1 ≤ Nr k ∧ 1 ≤ M k ∧ 1 ≤ N k ∧
      a₁ ≤ (Nt k : ℝ) / (M k : ℝ) ∧ (Nt k : ℝ) / (M k : ℝ) ≤ b₁ ∧
      a₂ ≤ (N k : ℝ) / (Nr k : ℝ) ∧ (N k : ℝ) / (Nr k : ℝ) ≤ b₂ ∧
      a₃ ≤ (Nt k : ℝ) / (Nr k : ℝ) ∧ (Nt k : ℝ) / (Nr k : ℝ) ≤ b₃

/-- Explicit characterization of `SatisfiesAssumption1`. -/
theorem SatisfiesAssumption1_iff {Nt Nr M N : ℕ → ℕ} :
    SatisfiesAssumption1 Nt Nr M N ↔
      ∃ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ,
        0 < a₁ ∧ a₁ ≤ b₁ ∧ 0 < a₂ ∧ a₂ ≤ b₂ ∧ 0 < a₃ ∧ a₃ ≤ b₃ ∧
        ∀ k : ℕ,
          1 ≤ Nt k ∧ 1 ≤ Nr k ∧ 1 ≤ M k ∧ 1 ≤ N k ∧
          a₁ ≤ (Nt k : ℝ) / (M k : ℝ) ∧ (Nt k : ℝ) / (M k : ℝ) ≤ b₁ ∧
          a₂ ≤ (N k : ℝ) / (Nr k : ℝ) ∧ (N k : ℝ) / (Nr k : ℝ) ≤ b₂ ∧
          a₃ ≤ (Nt k : ℝ) / (Nr k : ℝ) ∧ (Nt k : ℝ) / (Nr k : ℝ) ≤ b₃ := by rfl

/-- Uniform spectral-norm (`L2` operator-norm) boundedness of the receiver and transmitter
spatial correlation sequences `RR k` and `RT k`. -/
def SatisfiesAssumption2 {M N : ℕ → ℕ}
    (RR : ∀ k, Matrix (Fin (N k)) (Fin (N k)) ℂ)
    (RT : ∀ k, Matrix (Fin (M k)) (Fin (M k)) ℂ) : Prop :=
  (∃ C_R : ℝ, 0 < C_R ∧ ∀ k, ‖RR k‖ ≤ C_R) ∧
  (∃ C_T : ℝ, 0 < C_T ∧ ∀ k, ‖RT k‖ ≤ C_T)

/-- Explicit characterization of `SatisfiesAssumption2`. -/
theorem SatisfiesAssumption2_iff {M N : ℕ → ℕ}
    {RR : ∀ k, Matrix (Fin (N k)) (Fin (N k)) ℂ}
    {RT : ∀ k, Matrix (Fin (M k)) (Fin (M k)) ℂ} :
    SatisfiesAssumption2 RR RT ↔
      (∃ C_R : ℝ, 0 < C_R ∧ ∀ k, ‖RR k‖ ≤ C_R) ∧
      (∃ C_T : ℝ, 0 < C_T ∧ ∀ k, ‖RT k‖ ≤ C_T) := by rfl

/-- Uniform positive lower bounds on the normalized traces `Re(tr(RT k)) / M k` and
`Re(tr(RR k)) / N k`. -/
def SatisfiesAssumption3 {M N : ℕ → ℕ}
    (RR : ∀ k, Matrix (Fin (N k)) (Fin (N k)) ℂ)
    (RT : ∀ k, Matrix (Fin (M k)) (Fin (M k)) ℂ) : Prop :=
  (∃ c_T : ℝ, 0 < c_T ∧ ∀ k, c_T ≤ (RT k).trace.re / (M k : ℝ)) ∧
  (∃ c_R : ℝ, 0 < c_R ∧ ∀ k, c_R ≤ (RR k).trace.re / (N k : ℝ))

/-- Explicit characterization of `SatisfiesAssumption3`. -/
theorem SatisfiesAssumption3_iff {M N : ℕ → ℕ}
    {RR : ∀ k, Matrix (Fin (N k)) (Fin (N k)) ℂ}
    {RT : ∀ k, Matrix (Fin (M k)) (Fin (M k)) ℂ} :
    SatisfiesAssumption3 RR RT ↔
      (∃ c_T : ℝ, 0 < c_T ∧ ∀ k, c_T ≤ (RT k).trace.re / (M k : ℝ)) ∧
      (∃ c_R : ℝ, 0 < c_R ∧ ∀ k, c_R ≤ (RR k).trace.re / (N k : ℝ)) := by rfl

/-- Under `SatisfiesAssumption1`, all three dimension ratios have strictly positive `liminf` and
finite `limsup` along `Filter.atTop`. -/
theorem SatisfiesAssumption1.liminf_pos_and_limsup_le {Nt Nr M N : ℕ → ℕ}
    (h1 : SatisfiesAssumption1 Nt Nr M N) :
    ∃ B₁ B₂ B₃ : ℝ,
      0 < Filter.liminf (fun k ↦ (Nt k : ℝ) / (M k : ℝ)) atTop ∧
      Filter.limsup (fun k ↦ (Nt k : ℝ) / (M k : ℝ)) atTop ≤ B₁ ∧
      0 < Filter.liminf (fun k ↦ (N k : ℝ) / (Nr k : ℝ)) atTop ∧
      Filter.limsup (fun k ↦ (N k : ℝ) / (Nr k : ℝ)) atTop ≤ B₂ ∧
      0 < Filter.liminf (fun k ↦ (Nt k : ℝ) / (Nr k : ℝ)) atTop ∧
      Filter.limsup (fun k ↦ (Nt k : ℝ) / (Nr k : ℝ)) atTop ≤ B₃ := by
  rcases h1 with ⟨a₁, b₁, a₂, b₂, a₃, b₃, ha₁, _, ha₂, _, ha₃, _, hk⟩
  refine ⟨b₁, b₂, b₃, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le ha₁ (le_liminf_of_le
      (isCoboundedUnder_ge_of_le atTop fun k ↦ (hk k).2.2.2.2.2.1)
      (Eventually.of_forall fun k ↦ (hk k).2.2.2.2.1))
  · exact limsup_le_of_le
      (isCoboundedUnder_le_of_le atTop fun k ↦ (hk k).2.2.2.2.1)
      (Eventually.of_forall fun k ↦ (hk k).2.2.2.2.2.1)
  · exact lt_of_lt_of_le ha₂ (le_liminf_of_le
      (isCoboundedUnder_ge_of_le atTop fun k ↦ (hk k).2.2.2.2.2.2.2.1)
      (Eventually.of_forall fun k ↦ (hk k).2.2.2.2.2.2.1))
  · exact limsup_le_of_le
      (isCoboundedUnder_le_of_le atTop fun k ↦ (hk k).2.2.2.2.2.2.1)
      (Eventually.of_forall fun k ↦ (hk k).2.2.2.2.2.2.2.1)
  · exact lt_of_lt_of_le ha₃ (le_liminf_of_le
      (isCoboundedUnder_ge_of_le atTop fun k ↦ (hk k).2.2.2.2.2.2.2.2.2)
      (Eventually.of_forall fun k ↦ (hk k).2.2.2.2.2.2.2.2.1))
  · exact limsup_le_of_le
      (isCoboundedUnder_le_of_le atTop fun k ↦ (hk k).2.2.2.2.2.2.2.2.1)
      (Eventually.of_forall fun k ↦ (hk k).2.2.2.2.2.2.2.2.2)

/-- Under `SatisfiesAssumption2`, the asymptotic `limsup` of both spectral norms is finite. -/
theorem SatisfiesAssumption2.limsup_norm_le {M N : ℕ → ℕ}
    {RR : ∀ k, Matrix (Fin (N k)) (Fin (N k)) ℂ}
    {RT : ∀ k, Matrix (Fin (M k)) (Fin (M k)) ℂ}
    (h2 : SatisfiesAssumption2 RR RT) :
    ∃ C_R C_T : ℝ, 0 < C_R ∧ 0 < C_T ∧
      Filter.limsup (fun k ↦ ‖RR k‖) atTop ≤ C_R ∧
      Filter.limsup (fun k ↦ ‖RT k‖) atTop ≤ C_T := by
  rcases h2 with ⟨⟨C_R, hCR_pos, hCR⟩, ⟨C_T, hCT_pos, hCT⟩⟩
  refine ⟨C_R, C_T, hCR_pos, hCT_pos, ?_, ?_⟩
  · exact limsup_le_of_le
      (isCoboundedUnder_le_of_le atTop fun k ↦ norm_nonneg (RR k))
      (Eventually.of_forall hCR)
  · exact limsup_le_of_le
      (isCoboundedUnder_le_of_le atTop fun k ↦ norm_nonneg (RT k))
      (Eventually.of_forall hCT)

/-- Under `SatisfiesAssumption2` and `SatisfiesAssumption3`, both normalized correlation traces
have strictly positive `liminf` along `Filter.atTop`. -/
theorem SatisfiesAssumption3.liminf_pos {M N : ℕ → ℕ}
    {RR : ∀ k, Matrix (Fin (N k)) (Fin (N k)) ℂ}
    {RT : ∀ k, Matrix (Fin (M k)) (Fin (M k)) ℂ}
    (h2 : SatisfiesAssumption2 RR RT) (h3 : SatisfiesAssumption3 RR RT) :
    0 < Filter.liminf (fun k ↦ (RT k).trace.re / (M k : ℝ)) atTop ∧
      0 < Filter.liminf (fun k ↦ (RR k).trace.re / (N k : ℝ)) atTop := by
  rcases h2 with ⟨⟨C_R, _, hCR⟩, ⟨C_T, _, hCT⟩⟩
  rcases h3 with ⟨⟨c_T, hcT_pos, hcT⟩, ⟨c_R, hcR_pos, hcR⟩⟩
  have hupper_T : ∀ k, (RT k).trace.re / (M k : ℝ) ≤ C_T := by
    intro k
    by_cases hM0 : M k = 0
    · have hM0' : (M k : ℝ) = 0 := by simp [hM0]
      rw [hM0', div_zero]
      exact le_trans (norm_nonneg (RT k)) (hCT k)
    · have hMpos : (0 : ℝ) < (M k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
      have htr : (RT k).trace.re ≤ C_T * (M k : ℝ) := by
        calc
          (RT k).trace.re ≤ ‖(RT k).trace‖ := Complex.re_le_norm _
          _ ≤ (Fintype.card (Fin (M k)) : ℝ) * ‖RT k‖ :=
            Matrix.norm_trace_le_card_mul_l2_opNorm (RT k)
          _ = (M k : ℝ) * ‖RT k‖ := by simp
          _ ≤ (M k : ℝ) * C_T := mul_le_mul_of_nonneg_left (hCT k) (le_of_lt hMpos)
          _ = C_T * (M k : ℝ) := mul_comm _ _
      exact (div_le_iff₀ hMpos).mpr htr
  have hupper_R : ∀ k, (RR k).trace.re / (N k : ℝ) ≤ C_R := by
    intro k
    by_cases hN0 : N k = 0
    · have hN0' : (N k : ℝ) = 0 := by simp [hN0]
      rw [hN0', div_zero]
      exact le_trans (norm_nonneg (RR k)) (hCR k)
    · have hNpos : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
      have htr : (RR k).trace.re ≤ C_R * (N k : ℝ) := by
        calc
          (RR k).trace.re ≤ ‖(RR k).trace‖ := Complex.re_le_norm _
          _ ≤ (Fintype.card (Fin (N k)) : ℝ) * ‖RR k‖ :=
            Matrix.norm_trace_le_card_mul_l2_opNorm (RR k)
          _ = (N k : ℝ) * ‖RR k‖ := by simp
          _ ≤ (N k : ℝ) * C_R := mul_le_mul_of_nonneg_left (hCR k) (le_of_lt hNpos)
          _ = C_R * (N k : ℝ) := mul_comm _ _
      exact (div_le_iff₀ hNpos).mpr htr
  exact ⟨lt_of_lt_of_le hcT_pos
      (le_liminf_of_le (isCoboundedUnder_ge_of_le atTop hupper_T) (Eventually.of_forall hcT)),
    lt_of_lt_of_le hcR_pos
      (le_liminf_of_le (isCoboundedUnder_ge_of_le atTop hupper_R) (Eventually.of_forall hcR))⟩

/-- Uniform linear array distance metric with half-wavelength spacing `wavelength / 2` in
normalized `sinc` coordinates (`normSincCorrMatrixC`), giving the identity matrix. -/
theorem normSincCorrMatrixC_halfWavelength_eq_one (d : ℕ) {wavelength : ℝ}
    (hwl : wavelength ≠ 0) :
    normSincCorrMatrixC
        (fun i j : Fin d ↦ (wavelength / 2) * |(i.1 : ℝ) - (j.1 : ℝ)|) wavelength = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [normSincCorrMatrixC, normSincCorrMatrix]
  · set m_abs : ℕ := Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ))
    have hdiff_int : |(i.1 : ℝ) - (j.1 : ℝ)| = (m_abs : ℝ) := by
      have hcast : (i.1 : ℝ) - (j.1 : ℝ) = (((i.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) := by
        push_cast; ring
      rw [hcast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have harg :
        Real.pi * (2 * ((wavelength / 2) * |(i.1 : ℝ) - (j.1 : ℝ)|) / wavelength) =
          ((m_abs : ℤ) : ℝ) * Real.pi := by
      rw [hdiff_int]; push_cast; field_simp [hwl]
    have hnat_ne : m_abs ≠ 0 := by
      rw [Int.natAbs_ne_zero, sub_ne_zero]; exact mod_cast Fin.val_ne_of_ne hij
    have harg_ne : ((m_abs : ℤ) : ℝ) * Real.pi ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr (Nat.cast_ne_zero.mpr hnat_ne)) Real.pi_ne_zero
    simp only [normSincCorrMatrixC_apply, Matrix.one_apply_ne hij, Complex.ofReal_eq_zero]
    rw [harg, Real.sinc_of_ne_zero harg_ne, Real.sin_int_mul_pi, zero_div]

/-- Concrete joint non-vacuity witness: proportional growing array schedules
`Nt k = k + 1`, `Nr k = k + 1`, `M k = 2 * (k + 1)`, `N k = 2 * (k + 1)` with half-wavelength
isotropic `sinc` spatial correlation matrices are positive semidefinite and jointly satisfy
`SatisfiesAssumption1`, `SatisfiesAssumption2`, and `SatisfiesAssumption3`. -/
theorem proportional_sinc_schedule_satisfiesAssumptions :
    (∀ k : ℕ,
      (normSincCorrMatrixC
        (fun i j : Fin (2 * (k + 1)) ↦ (1 / 2 : ℝ) * |(i.1 : ℝ) - (j.1 : ℝ)|) 1).PosSemidef) ∧
    SatisfiesAssumption1 (fun k ↦ k + 1) (fun k ↦ k + 1)
      (fun k ↦ 2 * (k + 1)) (fun k ↦ 2 * (k + 1)) ∧
    SatisfiesAssumption2
      (fun k ↦ normSincCorrMatrixC
        (fun i j : Fin (2 * (k + 1)) ↦ (1 / 2 : ℝ) * |(i.1 : ℝ) - (j.1 : ℝ)|) 1)
      (fun k ↦ normSincCorrMatrixC
        (fun i j : Fin (2 * (k + 1)) ↦ (1 / 2 : ℝ) * |(i.1 : ℝ) - (j.1 : ℝ)|) 1) ∧
    SatisfiesAssumption3
      (fun k ↦ normSincCorrMatrixC
        (fun i j : Fin (2 * (k + 1)) ↦ (1 / 2 : ℝ) * |(i.1 : ℝ) - (j.1 : ℝ)|) 1)
      (fun k ↦ normSincCorrMatrixC
        (fun i j : Fin (2 * (k + 1)) ↦ (1 / 2 : ℝ) * |(i.1 : ℝ) - (j.1 : ℝ)|) 1) := by
  have h_one : ∀ k : ℕ,
      normSincCorrMatrixC
        (fun i j : Fin (2 * (k + 1)) ↦ (1 / 2 : ℝ) * |(i.1 : ℝ) - (j.1 : ℝ)|) 1 = 1 :=
    fun k ↦ normSincCorrMatrixC_halfWavelength_eq_one (2 * (k + 1)) (by norm_num)
  refine ⟨fun k ↦ ?_, ?_, ?_, ?_⟩
  · rw [h_one k]; exact Matrix.PosSemidef.one
  · rw [SatisfiesAssumption1_iff]
    refine ⟨1 / 2, 1 / 2, 2, 2, 1, 1, by norm_num, le_rfl, by norm_num, le_rfl,
      by norm_num, le_rfl, fun k ↦ ?_⟩
    have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · push_cast; field_simp [hk_ne]; linarith
    · push_cast; field_simp [hk_ne]; linarith
    · push_cast; field_simp [hk_ne]; linarith
    · push_cast; field_simp [hk_ne]; linarith
    · push_cast; field_simp [hk_ne]; linarith
    · push_cast; field_simp [hk_ne]; linarith
  · rw [SatisfiesAssumption2_iff]
    refine ⟨⟨1, zero_lt_one, fun k ↦ ?_⟩, ⟨1, zero_lt_one, fun k ↦ ?_⟩⟩
    · rw [h_one k]; exact Matrix.l2_opNorm_one_le
    · rw [h_one k]; exact Matrix.l2_opNorm_one_le
  · rw [SatisfiesAssumption3_iff]
    refine ⟨⟨1, zero_lt_one, fun k ↦ ?_⟩, ⟨1, zero_lt_one, fun k ↦ ?_⟩⟩
    · rw [h_one k]
      have hpos : (2 : ℝ) * ((k : ℝ) + 1) ≠ 0 := by positivity
      simp [Matrix.trace_one, div_self hpos]
    · rw [h_one k]
      have hpos : (2 : ℝ) * ((k : ℝ) + 1) ≠ 0 := by positivity
      simp [Matrix.trace_one, div_self hpos]

end Papers.arxiv_2510_20307
