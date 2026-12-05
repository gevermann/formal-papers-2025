module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingchao Li, Mohammed El-Hajjar, Chao Xu,
   Jiancheng An, Chau Yuen, Lajos Hanzo, "Stacked Intelligent Metasurface-Based Transceiver
   Design for Near-Field Wideband Systems", arXiv:2502.11182 (v1),
   https://arxiv.org/abs/2502.11182. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2502_11182.PhaseErrorModels
public import Papers.arxiv_2502_11182.SystemModel

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Baseband Equivalent Channel Statistics and Theorem 1

Formalization of the baseband equivalent channel mean and covariance matrix recursion (Theorem 1)
and Appendix A expectations of Qingchao Li, Mohammed El-Hajjar, Chao Xu, Jiancheng An, Chau Yuen,
and Lajos Hanzo, *"Stacked Intelligent Metasurface-Based Transceiver Design for Near-Field
Wideband Systems"* (`arXiv:2502.11182v1`).

## Main declarations

* `Papers.arxiv_2502_11182.basebandChannelVec`,
  `Papers.arxiv_2502_11182.detBasebandChannelVec`,
  `Papers.arxiv_2502_11182.phaseNoiseStep`,
  `Papers.arxiv_2502_11182.channelNoiseMatrix`,
  `Papers.arxiv_2502_11182.basebandChannelCov`: baseband equivalent channel
  $\mathbf{h}_u^{(k)}$, deterministic mean $\overline{\mathbf{h}}_u^{(k)}$, backward layer
  covariance recursion $\mathbf{\Phi}_k^{(l)}$ (eq. (16)), covariance matrix
  $\mathbf{C}_{\widetilde{\mathbf{h}}_u^{(k)} \widetilde{\mathbf{h}}_u^{(k)}}$ (eq. (15)), and
  positive semidefiniteness (`channelNoiseMatrix_posSemidef`, `basebandChannelCov_posSemidef`) for
  all $|\xi| \le 1$.
* `Papers.arxiv_2502_11182.theorem1_mean`, `Papers.arxiv_2502_11182.theorem1_row_mean`: exact
  expectation identities of Theorem 1 for independent phase tuning errors across SIM layers and
  elements, together with shared measurability and unit-modulus helpers `norm_exp_I_mul_ofReal` and
  `measurable_thetaSum` used in `Papers.arxiv_2502_11182.ChannelCovarianceProof`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Topology
open scoped BigOperators ComplexOrder Matrix

namespace Papers.arxiv_2502_11182

section BasebandStatistics

/-- Baseband equivalent channel column vector $\mathbf{h}_u^{(k)} = \mathbf{A}^{(k)\mathrm{H}}
\mathbf{g}_u^{(k)} \in \mathbb{C}^M$ (eq. (11)). -/
noncomputable def basebandChannelVec {L N M : ℕ}
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (Θ : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N → ℂ) : Fin M → ℂ :=
  (holographicBeamformer F0 F Θ)ᴴ *ᵥ g

lemma basebandChannelVec_def {L N M : ℕ}
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (Θ : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N → ℂ) :
    basebandChannelVec F0 F Θ g = (holographicBeamformer F0 F Θ)ᴴ *ᵥ g := rfl

@[simp]
lemma basebandChannelVec_apply {L N M : ℕ}
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (Θ : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N → ℂ) (m : Fin M) :
    basebandChannelVec F0 F Θ g m =
      ∑ n : Fin N, star (holographicBeamformer F0 F Θ n m) * g n := by
  simp [basebandChannelVec, Matrix.mulVec, dotProduct]

/-- Row vector $\mathbf{h}_u^{(k)\mathrm{H}} = \mathbf{g}_u^{(k)\mathrm{H}} \mathbf{A}^{(k)}$
expressed as `star (basebandChannelVec F0 F Θ g)`. -/
theorem star_basebandChannelVec_eq_vecMul {L N M : ℕ}
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (Θ : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N → ℂ) :
    star (basebandChannelVec F0 F Θ g) = (star g) ᵥ* holographicBeamformer F0 F Θ := by
  rw [basebandChannelVec_def, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]

/-- Deterministic mean baseband channel $\overline{\mathbf{h}}_u^{(k)} = \xi^{L+1}
\overline{\mathbf{A}}^{(k)\mathrm{H}} \mathbf{g}_u^{(k)}$ (eq. (14)). -/
noncomputable def detBasebandChannelVec {L N M : ℕ} (ξ : ℝ)
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N → ℂ) : Fin M → ℂ :=
  ((ξ ^ (L + 1) : ℝ) : ℂ) • basebandChannelVec F0 F ΘBar g

lemma detBasebandChannelVec_def {L N M : ℕ} (ξ : ℝ)
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N → ℂ) :
    detBasebandChannelVec ξ F0 F ΘBar g =
      ((ξ ^ (L + 1) : ℝ) : ℂ) • basebandChannelVec F0 F ΘBar g := rfl

@[simp]
lemma detBasebandChannelVec_apply {L N M : ℕ} (ξ : ℝ)
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N → ℂ) (m : Fin M) :
    detBasebandChannelVec ξ F0 F ΘBar g m =
      ((ξ ^ (L + 1) : ℝ) : ℂ) * basebandChannelVec F0 F ΘBar g m := rfl

/-- Conjugate row vector $\overline{\mathbf{h}}_u^{(k)\mathrm{H}} = \xi^{L+1}
\mathbf{g}_u^{(k)\mathrm{H}} \overline{\mathbf{A}}^{(k)}$ (Theorem 1, eq. (14)). -/
theorem star_detBasebandChannelVec {L N M : ℕ} (ξ : ℝ)
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N → ℂ) :
    star (detBasebandChannelVec ξ F0 F ΘBar g) =
      ((ξ ^ (L + 1) : ℝ) : ℂ) • ((star g) ᵥ* holographicBeamformer F0 F ΘBar) := by
  rw [detBasebandChannelVec_def, star_smul, Complex.star_def, Complex.conj_ofReal,
    star_basebandChannelVec_eq_vecMul]

/-- Single-layer phase-noise covariance update operator
$\mathcal{E}_{\xi}(\overline{\mathbf{\Theta}}, \mathbf{P}) =
\xi^2 \overline{\mathbf{\Theta}}^{\mathrm{H}} \mathbf{P} \overline{\mathbf{\Theta}} +
(1 - \xi^2)(\mathbf{P} \odot \mathbf{I}_N)$. -/
noncomputable def phaseNoiseStep {N : ℕ} (ξ : ℝ)
    (ΘBar P : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ((ξ ^ 2 : ℝ) : ℂ) • (ΘBarᴴ * P * ΘBar) +
    (((1 - ξ ^ 2 : ℝ) : ℂ) • (P ⊙ (1 : Matrix (Fin N) (Fin N) ℂ)))

lemma phaseNoiseStep_def {N : ℕ} (ξ : ℝ)
    (ΘBar P : Matrix (Fin N) (Fin N) ℂ) :
    phaseNoiseStep ξ ΘBar P =
      ((ξ ^ 2 : ℝ) : ℂ) • (ΘBarᴴ * P * ΘBar) +
        (((1 - ξ ^ 2 : ℝ) : ℂ) • (P ⊙ (1 : Matrix (Fin N) (Fin N) ℂ))) := rfl

/-- When $\overline{\mathbf{\Theta}} =
\mathbf{Diag}(\mathrm{e}^{\jmath \overline{\boldsymbol{\theta}}})$, the diagonal entries of
`phaseNoiseStep ξ ΘBar P` equal the diagonal entries of `P`. -/
@[simp]
lemma phaseNoiseStep_phaseShiftMatrix_apply_same {N : ℕ} (ξ : ℝ) (θBar : Fin N → ℝ)
    (P : Matrix (Fin N) (Fin N) ℂ) (n : Fin N) :
    phaseNoiseStep ξ (phaseShiftMatrix θBar) P n n = P n n := by
  rw [phaseNoiseStep_def, phaseShiftMatrix_conjTranspose, phaseShiftMatrix_def]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero,
    Finset.sum_ite_eq', Matrix.hadamard_apply, Matrix.one_apply_eq, mul_one, smul_eq_mul]
  have hexp : Complex.exp (-Complex.I * (θBar n : ℂ)) * P n n *
      Complex.exp (Complex.I * (θBar n : ℂ)) = P n n := by
    calc Complex.exp (-Complex.I * (θBar n : ℂ)) * P n n *
          Complex.exp (Complex.I * (θBar n : ℂ))
        = (Complex.exp (-Complex.I * (θBar n : ℂ)) * Complex.exp (Complex.I * (θBar n : ℂ))) *
            P n n := by ring
      _ = Complex.exp (-Complex.I * (θBar n : ℂ) + Complex.I * (θBar n : ℂ)) * P n n := by
            rw [← Complex.exp_add]
      _ = P n n := by simp
  rw [hexp]
  push_cast
  ring

/-- Off-diagonal entries (`n₁ ≠ n₂`) of `phaseNoiseStep ξ (phaseShiftMatrix θBar) P` are
$\xi^2 \mathrm{e}^{-\jmath \overline{\theta}_{n_1}} P_{n_1, n_2}
\mathrm{e}^{\jmath \overline{\theta}_{n_2}}$. -/
@[simp]
lemma phaseNoiseStep_phaseShiftMatrix_apply_ne {N : ℕ} (ξ : ℝ) (θBar : Fin N → ℝ)
    (P : Matrix (Fin N) (Fin N) ℂ) {n₁ n₂ : Fin N} (h : n₁ ≠ n₂) :
    phaseNoiseStep ξ (phaseShiftMatrix θBar) P n₁ n₂ =
      ((ξ ^ 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (θBar n₁ : ℂ)) * P n₁ n₂ *
        Complex.exp (Complex.I * (θBar n₂ : ℂ)) := by
  rw [phaseNoiseStep_def, phaseShiftMatrix_conjTranspose, phaseShiftMatrix_def]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero,
    Finset.sum_ite_eq', Matrix.hadamard_apply, Matrix.one_apply_ne h, smul_eq_mul, add_zero]
  ring

/-- `phaseNoiseStep` preserves Hermitian symmetry for any real `ξ`. -/
theorem phaseNoiseStep_hermitian {N : ℕ} (ξ : ℝ)
    (ΘBar : Matrix (Fin N) (Fin N) ℂ) {P : Matrix (Fin N) (Fin N) ℂ} (hP : P.IsHermitian) :
    (phaseNoiseStep ξ ΘBar P).IsHermitian := by
  rw [phaseNoiseStep_def]
  have hs1 : IsSelfAdjoint ((ξ ^ 2 : ℝ) : ℂ) := Complex.conj_ofReal _
  have hs2 : IsSelfAdjoint ((1 - ξ ^ 2 : ℝ) : ℂ) := Complex.conj_ofReal _
  exact (hs1.smul (Matrix.isHermitian_conjTranspose_mul_mul ΘBar hP)).add
    (hs2.smul (hP.hadamard Matrix.isHermitian_one))

/-- `phaseNoiseStep` preserves positive semidefiniteness whenever `P.PosSemidef` and
`ξ ^ 2 ≤ 1`. -/
theorem phaseNoiseStep_posSemidef {N : ℕ} {ξ : ℝ} (hξ : ξ ^ 2 ≤ 1)
    (ΘBar : Matrix (Fin N) (Fin N) ℂ) {P : Matrix (Fin N) (Fin N) ℂ} (hP : P.PosSemidef) :
    (phaseNoiseStep ξ ΘBar P).PosSemidef := by
  rw [phaseNoiseStep_def]
  have h1 : (((ξ ^ 2 : ℝ) : ℂ) • (ΘBarᴴ * P * ΘBar)).PosSemidef := by
    rw [← Complex.coe_algebraMap, algebraMap_smul]
    exact (hP.conjTranspose_mul_mul_same ΘBar).smul (sq_nonneg ξ)
  have h2 : ((((1 - ξ ^ 2 : ℝ) : ℂ) • (P ⊙ (1 : Matrix (Fin N) (Fin N) ℂ)))).PosSemidef := by
    rw [← Complex.coe_algebraMap, algebraMap_smul]
    exact (hP.hadamard Matrix.PosSemidef.one).smul (sub_nonneg.mpr hξ)
  exact h1.add h2

/-- Auxiliary recursion computing `channelNoiseMatrix` in `k` steps inward from layer `L`. -/
noncomputable def channelNoiseMatrixAux {L N : ℕ} (ξ : ℝ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N → ℂ) : (k : ℕ) → k ≤ L → Matrix (Fin N) (Fin N) ℂ
  | 0, _ =>
      phaseNoiseStep ξ (ΘBar ⟨L, Nat.lt_succ_self L⟩) (Matrix.vecMulVec g (star g))
  | k + 1, hk =>
      let prev := channelNoiseMatrixAux ξ F ΘBar g k (Nat.le_of_lt hk)
      let layerIdx : Fin (L + 1) := ⟨L - (k + 1), by omega⟩
      let fIdx : Fin L := ⟨L - (k + 1), by omega⟩
      phaseNoiseStep ξ (ΘBar layerIdx) ((F fIdx)ᴴ * prev * F fIdx)

/-- Backward layer noise covariance recursion $\mathbf{\Phi}_k^{(l)} \in \mathbb{C}^{N \times N}$
for $l \in \{0, \dots, L\}$ (Theorem 1, eq. (16)). -/
noncomputable def channelNoiseMatrix {L N : ℕ} (ξ : ℝ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N → ℂ) (l : Fin (L + 1)) : Matrix (Fin N) (Fin N) ℂ :=
  channelNoiseMatrixAux ξ F ΘBar g (L - l) (Nat.sub_le L l)

lemma channelNoiseMatrix_def {L N : ℕ} (ξ : ℝ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N → ℂ) (l : Fin (L + 1)) :
    channelNoiseMatrix ξ F ΘBar g l =
      channelNoiseMatrixAux ξ F ΘBar g (L - l) (Nat.sub_le L l) := rfl

private lemma channelNoiseMatrixAux_congr {L N : ℕ} (ξ : ℝ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N → ℂ) {k₁ k₂ : ℕ} (hk : k₁ = k₂) (h1 : k₁ ≤ L) (h2 : k₂ ≤ L) :
    channelNoiseMatrixAux ξ F ΘBar g k₁ h1 = channelNoiseMatrixAux ξ F ΘBar g k₂ h2 := by
  subst hk
  rfl

/-- Base step of `channelNoiseMatrix` at outermost layer `L` (eq. (16)):
$\mathbf{\Phi}_k^{(L)} = \xi^2 \overline{\mathbf{\Theta}}^{(L)\mathrm{H}} \mathbf{g}_u^{(k)}
\mathbf{g}_u^{(k)\mathrm{H}} \overline{\mathbf{\Theta}}^{(L)} + (1 - \xi^2)
(\mathbf{g}_u^{(k)} \mathbf{g}_u^{(k)\mathrm{H}} \odot \mathbf{I}_N)$. -/
theorem channelNoiseMatrix_last {L N : ℕ} (ξ : ℝ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N → ℂ) :
    channelNoiseMatrix ξ F ΘBar g ⟨L, Nat.lt_succ_self L⟩ =
      phaseNoiseStep ξ (ΘBar ⟨L, Nat.lt_succ_self L⟩) (Matrix.vecMulVec g (star g)) := by
  rw [channelNoiseMatrix_def,
    channelNoiseMatrixAux_congr ξ F ΘBar g (Nat.sub_self L) (Nat.sub_le L L) (Nat.zero_le L)]
  rfl

/-- Backward recursion step of `channelNoiseMatrix` for `l < L` (eq. (16)):
$\mathbf{\Phi}_k^{(l)} = \xi^2 \overline{\mathbf{\Theta}}^{(l)\mathrm{H}}
\mathbf{F}_k^{(l+1)\mathrm{H}} \mathbf{\Phi}_k^{(l+1)} \mathbf{F}_k^{(l+1)}
\overline{\mathbf{\Theta}}^{(l)} + (1 - \xi^2)
(\mathbf{F}_k^{(l+1)\mathrm{H}} \mathbf{\Phi}_k^{(l+1)}
\mathbf{F}_k^{(l+1)} \odot \mathbf{I}_N)$. -/
theorem channelNoiseMatrix_step {L N : ℕ} (ξ : ℝ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N → ℂ) (l : ℕ) (hl : l < L) :
    channelNoiseMatrix ξ F ΘBar g ⟨l, Nat.lt_succ_of_lt hl⟩ =
      phaseNoiseStep ξ (ΘBar ⟨l, Nat.lt_succ_of_lt hl⟩)
        ((F ⟨l, hl⟩)ᴴ * channelNoiseMatrix ξ F ΘBar g ⟨l + 1, Nat.succ_lt_succ hl⟩ *
          F ⟨l, hl⟩) := by
  have hsub : L - l = (L - (l + 1)) + 1 := by omega
  have hle : (L - (l + 1)) + 1 ≤ L := by omega
  rw [channelNoiseMatrix_def, channelNoiseMatrix_def,
    channelNoiseMatrixAux_congr ξ F ΘBar g hsub (Nat.sub_le L l) hle]
  dsimp [channelNoiseMatrixAux]
  have hidx1 : (⟨L - (L - (l + 1) + 1), by omega⟩ : Fin (L + 1)) =
      ⟨l, Nat.lt_succ_of_lt hl⟩ := by
    ext; simp; omega
  have hidx2 : (⟨L - (L - (l + 1) + 1), by omega⟩ : Fin L) = ⟨l, hl⟩ := Fin.ext (by omega)
  rw [hidx1, hidx2]

private lemma channelNoiseMatrixAux_posSemidef {L N : ℕ} {ξ : ℝ} (hξ : ξ ^ 2 ≤ 1)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N → ℂ) (k : ℕ) (hk : k ≤ L) :
    (channelNoiseMatrixAux ξ F ΘBar g k hk).PosSemidef := by
  induction k with
  | zero =>
      exact phaseNoiseStep_posSemidef hξ _ (Matrix.posSemidef_vecMulVec_self_star g)
  | succ k ih =>
      exact phaseNoiseStep_posSemidef hξ _
        ((ih (Nat.le_of_lt hk)).conjTranspose_mul_mul_same _)

/-- Every matrix `channelNoiseMatrix ξ F ΘBar g l` is positive semidefinite when `ξ ^ 2 ≤ 1`. -/
theorem channelNoiseMatrix_posSemidef {L N : ℕ} {ξ : ℝ} (hξ : ξ ^ 2 ≤ 1)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N → ℂ) (l : Fin (L + 1)) :
    (channelNoiseMatrix ξ F ΘBar g l).PosSemidef := by
  rw [channelNoiseMatrix_def]
  exact channelNoiseMatrixAux_posSemidef hξ F ΘBar g (L - l) (Nat.sub_le L l)

/-- Every matrix `channelNoiseMatrix ξ F ΘBar g l` is Hermitian when `ξ ^ 2 ≤ 1`. -/
theorem channelNoiseMatrix_hermitian {L N : ℕ} {ξ : ℝ} (hξ : ξ ^ 2 ≤ 1)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N → ℂ) (l : Fin (L + 1)) :
    (channelNoiseMatrix ξ F ΘBar g l).IsHermitian :=
  (channelNoiseMatrix_posSemidef hξ F ΘBar g l).isHermitian

/-- Baseband equivalent channel covariance matrix
$\mathbf{C}_{\widetilde{\mathbf{h}}_u^{(k)} \widetilde{\mathbf{h}}_u^{(k)}} =
\mathbf{F}_k^{(0)\mathrm{H}} \mathbf{\Phi}_k^{(0)} \mathbf{F}_k^{(0)} -
\xi^{2(L+1)} \overline{\mathbf{A}}^{(k)\mathrm{H}} \mathbf{g}_u^{(k)}
\mathbf{g}_u^{(k)\mathrm{H}} \overline{\mathbf{A}}^{(k)}$ (Theorem 1, eq. (15)). -/
noncomputable def basebandChannelCov {L N M : ℕ} (ξ : ℝ)
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N → ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  F0ᴴ * channelNoiseMatrix ξ F ΘBar g ⟨0, Nat.zero_lt_succ L⟩ * F0 -
    Matrix.vecMulVec (detBasebandChannelVec ξ F0 F ΘBar g)
      (star (detBasebandChannelVec ξ F0 F ΘBar g))

lemma basebandChannelCov_def {L N M : ℕ} (ξ : ℝ)
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N → ℂ) :
    basebandChannelCov ξ F0 F ΘBar g =
      F0ᴴ * channelNoiseMatrix ξ F ΘBar g ⟨0, Nat.zero_lt_succ L⟩ * F0 -
        Matrix.vecMulVec (detBasebandChannelVec ξ F0 F ΘBar g)
          (star (detBasebandChannelVec ξ F0 F ΘBar g)) := rfl

/-- Explicit $\xi^{2(L+1)}$ expansion of `basebandChannelCov` matching eq. (15). -/
theorem basebandChannelCov_eq {L N M : ℕ} (ξ : ℝ)
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N → ℂ) :
    basebandChannelCov ξ F0 F ΘBar g =
      F0ᴴ * channelNoiseMatrix ξ F ΘBar g ⟨0, Nat.zero_lt_succ L⟩ * F0 -
        ((ξ ^ (2 * (L + 1)) : ℝ) : ℂ) •
          ((holographicBeamformer F0 F ΘBar)ᴴ * Matrix.vecMulVec g (star g) *
            holographicBeamformer F0 F ΘBar) := by
  rw [basebandChannelCov_def]
  congr 1
  ext m₁ m₂
  have hpow : ((ξ ^ (L + 1) : ℝ) : ℂ) * ((ξ ^ (L + 1) : ℝ) : ℂ) =
      ((ξ ^ (2 * (L + 1)) : ℝ) : ℂ) := by
    push_cast
    ring
  simp only [Matrix.vecMulVec_apply, detBasebandChannelVec_apply, basebandChannelVec_apply,
    Pi.star_apply, star_mul, star_sum, Complex.star_def, starRingEnd_self_apply,
    Complex.conj_ofReal, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n₂ _ ↦ Finset.sum_congr rfl fun n₁ _ ↦ ?_
  rw [← hpow]
  ring

private noncomputable def suffixBeamformer {L N : ℕ}
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ) :
    (k : ℕ) → k ≤ L → Matrix (Fin N) (Fin N) ℂ
  | 0, _ => ΘBar ⟨L, Nat.lt_succ_self L⟩
  | k + 1, hk =>
      suffixBeamformer F ΘBar k (Nat.le_of_lt hk) * F ⟨L - (k + 1), by omega⟩ *
        ΘBar ⟨L - (k + 1), by omega⟩

private lemma suffixBeamformer_congr {L N : ℕ}
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    {k₁ k₂ : ℕ} (hk : k₁ = k₂) (h1 : k₁ ≤ L) (h2 : k₂ ≤ L) :
    suffixBeamformer F ΘBar k₁ h1 = suffixBeamformer F ΘBar k₂ h2 := by
  subst hk
  rfl

private lemma suffixBeamformer_mul_eq_holographicBeamformer {L N M : ℕ}
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ) :
    suffixBeamformer F ΘBar L le_rfl * F0 = holographicBeamformer F0 F ΘBar := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ L),
      (if hlt : k < L then
        suffixBeamformer F ΘBar k hk * F ⟨L - (k + 1), by omega⟩ *
          simCascadePrefix F0 F ΘBar (L - (k + 1)) (by omega)
      else suffixBeamformer F ΘBar k hk * F0) =
        holographicBeamformer F0 F ΘBar := by
    intro k hk
    induction k with
    | zero =>
        rcases Nat.eq_zero_or_pos L with rfl | hL_pos
        · simp [holographicBeamformer_def, suffixBeamformer, simCascadePrefix_zero]
        · simp only [hL_pos, ↓reduceDIte]
          dsimp [suffixBeamformer]
          rw [holographicBeamformer_def]
          rcases L with _ | L'
          · omega
          · simp [simCascadePrefix_succ]
    | succ k ih =>
        have hk_lt : k < L := Nat.lt_of_succ_le hk
        have hprev := ih (Nat.le_of_lt hk_lt)
        simp only [hk_lt, ↓reduceDIte] at hprev
        by_cases hlt : k + 1 < L
        · simp only [hlt, ↓reduceDIte]
          rcases hrem : L - (k + 1) with _ | r
          · omega
          · have hr_le : r + 1 ≤ L := by omega
            have h1 : simCascadePrefix F0 F ΘBar (L - (k + 1)) (by omega) =
                ΘBar ⟨r + 1, Nat.lt_succ_of_le hr_le⟩ * F ⟨r, hr_le⟩ *
                  simCascadePrefix F0 F ΘBar r (Nat.le_of_lt hr_le) := by
              have hcongr : ∀ (a b : ℕ) (h : a = b) (ha : a ≤ L) (hb : b ≤ L),
                  simCascadePrefix F0 F ΘBar a ha = simCascadePrefix F0 F ΘBar b hb := by
                intro a b hab _ _; subst hab; rfl
              rw [hcongr _ _ hrem _ hr_le, simCascadePrefix_succ]
            rw [h1] at hprev
            dsimp [suffixBeamformer]
            have hsub2 : L - (k + 2) = r := by omega
            have hidx_f : (⟨L - (k + 2), by omega⟩ : Fin L) = ⟨r, hr_le⟩ :=
              Fin.ext (by simp [hsub2])
            have hidx_t : (⟨L - (k + 1), by omega⟩ : Fin (L + 1)) =
                ⟨r + 1, Nat.lt_succ_of_le hr_le⟩ := Fin.ext (by simp [hrem])
            have hcongr : ∀ (a b : ℕ) (h : a = b) (ha : a ≤ L) (hb : b ≤ L),
                simCascadePrefix F0 F ΘBar a ha = simCascadePrefix F0 F ΘBar b hb := by
              intro a b hab _ _; subst hab; rfl
            rw [hidx_f, hidx_t, hcongr (L - (k + 2)) r hsub2 _ (Nat.le_of_lt hr_le)]
            simpa only [Matrix.mul_assoc] using hprev
        · simp only [hlt, ↓reduceDIte]
          have hk_eq : L - (k + 1) = 0 := by omega
          have hcongr : ∀ (a b : ℕ) (h : a = b) (ha : a ≤ L) (hb : b ≤ L),
              simCascadePrefix F0 F ΘBar a ha = simCascadePrefix F0 F ΘBar b hb := by
            intro a b hab _ _; subst hab; rfl
          rw [hcongr _ 0 hk_eq _ (Nat.zero_le L), simCascadePrefix_zero] at hprev
          dsimp [suffixBeamformer]
          have hidx_t : (⟨L - (k + 1), by omega⟩ : Fin (L + 1)) = 0 := Fin.ext (by simp [hk_eq])
          rw [hidx_t]
          simpa only [Matrix.mul_assoc] using hprev
  have hL := hgen L le_rfl
  simpa using hL

private lemma channelNoiseMatrixAux_sub_posSemidef {L N : ℕ} {ξ : ℝ} (hξ : ξ ^ 2 ≤ 1)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N → ℂ) (k : ℕ) (hk : k ≤ L) :
    (channelNoiseMatrixAux ξ F ΘBar g k hk -
      ((ξ ^ (2 * (k + 1)) : ℝ) : ℂ) •
        ((suffixBeamformer F ΘBar k hk)ᴴ * Matrix.vecMulVec g (star g) *
          suffixBeamformer F ΘBar k hk)).PosSemidef := by
  induction k with
  | zero =>
      dsimp [channelNoiseMatrixAux, suffixBeamformer]
      rw [phaseNoiseStep_def]
      have hpow0 : ((ξ ^ (2 * (0 + 1)) : ℝ) : ℂ) = ((ξ ^ 2 : ℝ) : ℂ) := by
        congr 1
      rw [hpow0]
      have hsub : ((ξ ^ 2 : ℝ) : ℂ) •
          ((ΘBar ⟨L, Nat.lt_succ_self L⟩)ᴴ * Matrix.vecMulVec g (star g) *
            ΘBar ⟨L, Nat.lt_succ_self L⟩) +
          (((1 - ξ ^ 2 : ℝ) : ℂ) •
            (Matrix.vecMulVec g (star g) ⊙ (1 : Matrix (Fin N) (Fin N) ℂ))) -
          ((ξ ^ 2 : ℝ) : ℂ) •
            ((ΘBar ⟨L, Nat.lt_succ_self L⟩)ᴴ * Matrix.vecMulVec g (star g) *
              ΘBar ⟨L, Nat.lt_succ_self L⟩) =
          (((1 - ξ ^ 2 : ℝ) : ℂ) •
            (Matrix.vecMulVec g (star g) ⊙ (1 : Matrix (Fin N) (Fin N) ℂ))) := by
        abel
      have hpos : ((((1 - ξ ^ 2 : ℝ) : ℂ) •
          (Matrix.vecMulVec g (star g) ⊙ (1 : Matrix (Fin N) (Fin N) ℂ)))).PosSemidef := by
        rw [← Complex.coe_algebraMap, algebraMap_smul]
        exact ((Matrix.posSemidef_vecMulVec_self_star g).hadamard Matrix.PosSemidef.one).smul
          (sub_nonneg.mpr hξ)
      rwa [← hsub] at hpos
  | succ k ih =>
      dsimp [channelNoiseMatrixAux, suffixBeamformer]
      let prev := channelNoiseMatrixAux ξ F ΘBar g k (Nat.le_of_lt hk)
      let suf := suffixBeamformer F ΘBar k (Nat.le_of_lt hk)
      let fIdx : Fin L := ⟨L - (k + 1), by omega⟩
      let layerIdx : Fin (L + 1) := ⟨L - (k + 1), by omega⟩
      let P := (F fIdx)ᴴ * prev * F fIdx
      have hP_pos : P.PosSemidef := by
        have hprev := channelNoiseMatrixAux_posSemidef hξ F ΘBar g k (Nat.le_of_lt hk)
        exact hprev.conjTranspose_mul_mul_same (F fIdx)
      have hih_conj : (P - ((ξ ^ (2 * (k + 1)) : ℝ) : ℂ) •
          ((suf * F fIdx)ᴴ * Matrix.vecMulVec g (star g) * (suf * F fIdx))).PosSemidef := by
        have h1 := (ih (Nat.le_of_lt hk)).conjTranspose_mul_mul_same (F fIdx)
        have heq1 : (F fIdx)ᴴ * (prev - ((ξ ^ (2 * (k + 1)) : ℝ) : ℂ) •
              (sufᴴ * Matrix.vecMulVec g (star g) * suf)) * F fIdx =
            P - ((ξ ^ (2 * (k + 1)) : ℝ) : ℂ) •
              ((suf * F fIdx)ᴴ * Matrix.vecMulVec g (star g) * (suf * F fIdx)) := by
          simp only [P, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rwa [heq1] at h1
      have hstep1 : (((ξ ^ 2 : ℝ) : ℂ) • ((ΘBar layerIdx)ᴴ * P * ΘBar layerIdx) -
          ((ξ ^ (2 * (k + 1 + 1)) : ℝ) : ℂ) •
            ((suf * F fIdx * ΘBar layerIdx)ᴴ * Matrix.vecMulVec g (star g) *
              (suf * F fIdx * ΘBar layerIdx))).PosSemidef := by
        have h2 := hih_conj.conjTranspose_mul_mul_same (ΘBar layerIdx)
        have h3 : (((ξ ^ 2 : ℝ) : ℂ) • ((ΘBar layerIdx)ᴴ *
            (P - ((ξ ^ (2 * (k + 1)) : ℝ) : ℂ) •
              ((suf * F fIdx)ᴴ * Matrix.vecMulVec g (star g) * (suf * F fIdx))) *
            ΘBar layerIdx)).PosSemidef := by
          rw [← Complex.coe_algebraMap, algebraMap_smul]
          exact h2.smul (sq_nonneg ξ)
        have hpow : ((ξ ^ 2 : ℝ) : ℂ) * ((ξ ^ (2 * (k + 1)) : ℝ) : ℂ) =
            ((ξ ^ (2 * (k + 1 + 1)) : ℝ) : ℂ) := by
          push_cast
          ring
        have heq2 : ((ξ ^ 2 : ℝ) : ℂ) • ((ΘBar layerIdx)ᴴ *
              (P - ((ξ ^ (2 * (k + 1)) : ℝ) : ℂ) •
                ((suf * F fIdx)ᴴ * Matrix.vecMulVec g (star g) * (suf * F fIdx))) *
              ΘBar layerIdx) =
            ((ξ ^ 2 : ℝ) : ℂ) • ((ΘBar layerIdx)ᴴ * P * ΘBar layerIdx) -
              ((ξ ^ (2 * (k + 1 + 1)) : ℝ) : ℂ) •
                ((suf * F fIdx * ΘBar layerIdx)ᴴ * Matrix.vecMulVec g (star g) *
                  (suf * F fIdx * ΘBar layerIdx)) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
            smul_sub, smul_smul, hpow, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rwa [heq2] at h3
      have hstep2 : (((1 - ξ ^ 2 : ℝ) : ℂ) • (P ⊙ (1 : Matrix (Fin N) (Fin N) ℂ))).PosSemidef := by
        rw [← Complex.coe_algebraMap, algebraMap_smul]
        exact (hP_pos.hadamard Matrix.PosSemidef.one).smul (sub_nonneg.mpr hξ)
      rw [phaseNoiseStep_def]
      have heq3 : (((ξ ^ 2 : ℝ) : ℂ) • ((ΘBar layerIdx)ᴴ * P * ΘBar layerIdx) -
            ((ξ ^ (2 * (k + 1 + 1)) : ℝ) : ℂ) •
              ((suf * F fIdx * ΘBar layerIdx)ᴴ * Matrix.vecMulVec g (star g) *
                (suf * F fIdx * ΘBar layerIdx))) +
            (((1 - ξ ^ 2 : ℝ) : ℂ) • (P ⊙ (1 : Matrix (Fin N) (Fin N) ℂ))) =
          ((ξ ^ 2 : ℝ) : ℂ) • ((ΘBar layerIdx)ᴴ * P * ΘBar layerIdx) +
            (((1 - ξ ^ 2 : ℝ) : ℂ) • (P ⊙ (1 : Matrix (Fin N) (Fin N) ℂ))) -
            ((ξ ^ (2 * (k + 1 + 1)) : ℝ) : ℂ) •
              ((suf * F fIdx * ΘBar layerIdx)ᴴ * Matrix.vecMulVec g (star g) *
                (suf * F fIdx * ΘBar layerIdx)) := by
        abel
      have hsum := hstep1.add hstep2
      rwa [heq3] at hsum

/-- Positive semidefiniteness of `basebandChannelCov` for all `|ξ| ≤ 1` (`ξ ^ 2 ≤ 1`). -/
theorem basebandChannelCov_posSemidef {L N M : ℕ} {ξ : ℝ} (hξ : ξ ^ 2 ≤ 1)
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N → ℂ) :
    (basebandChannelCov ξ F0 F ΘBar g).PosSemidef := by
  rw [basebandChannelCov_eq]
  have h0 : channelNoiseMatrix ξ F ΘBar g ⟨0, Nat.zero_lt_succ L⟩ =
      channelNoiseMatrixAux ξ F ΘBar g L le_rfl := by
    rw [channelNoiseMatrix_def,
      channelNoiseMatrixAux_congr ξ F ΘBar g (Nat.sub_zero L) (Nat.sub_le L 0) le_rfl]
  rw [h0, ← suffixBeamformer_mul_eq_holographicBeamformer F0 F ΘBar]
  have hsub := channelNoiseMatrixAux_sub_posSemidef hξ F ΘBar g L le_rfl
  have haux := hsub.conjTranspose_mul_mul_same F0
  have heq : F0ᴴ * (channelNoiseMatrixAux ξ F ΘBar g L le_rfl -
        ((ξ ^ (2 * (L + 1)) : ℝ) : ℂ) •
          ((suffixBeamformer F ΘBar L le_rfl)ᴴ * Matrix.vecMulVec g (star g) *
            suffixBeamformer F ΘBar L le_rfl)) * F0 =
      F0ᴴ * channelNoiseMatrixAux ξ F ΘBar g L le_rfl * F0 -
        ((ξ ^ (2 * (L + 1)) : ℝ) : ℂ) •
          ((suffixBeamformer F ΘBar L le_rfl * F0)ᴴ * Matrix.vecMulVec g (star g) *
            (suffixBeamformer F ΘBar L le_rfl * F0)) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rwa [heq] at haux

/-- Hermitian symmetry of `basebandChannelCov` for all `ξ ^ 2 ≤ 1`. -/
theorem basebandChannelCov_hermitian {L N M : ℕ} {ξ : ℝ} (hξ : ξ ^ 2 ≤ 1)
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (ΘBar : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin N → ℂ) :
    (basebandChannelCov ξ F0 F ΘBar g).IsHermitian :=
  (basebandChannelCov_posSemidef hξ F0 F ΘBar g).isHermitian

lemma simCascadePrefix_congr {L N M : ℕ}
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    {Θ₁ Θ₂ : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ}
    (l : ℕ) (hl : l ≤ L) (hΘ : ∀ j : Fin (L + 1), (j : ℕ) ≤ l → Θ₁ j = Θ₂ j) :
    simCascadePrefix F0 F Θ₁ l hl = simCascadePrefix F0 F Θ₂ l hl := by
  induction l with
  | zero =>
      rw [simCascadePrefix_zero, simCascadePrefix_zero, hΘ 0 (by simp)]
  | succ l ih =>
      rw [simCascadePrefix_succ, simCascadePrefix_succ, hΘ ⟨l + 1, Nat.lt_succ_of_le hl⟩ (by simp),
        ih (Nat.le_of_lt hl) (fun j hj ↦ hΘ j (Nat.le_succ_of_le hj))]

lemma norm_exp_I_mul_ofReal (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

lemma abs_simCascadePrefix_le {L N M : ℕ}
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (l : ℕ) (hl : l ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (θ : Fin (L + 1) → Fin N → ℝ) (n : Fin N) (m : Fin M),
      ‖simCascadePrefix F0 F (fun j ↦ phaseShiftMatrix (θ j)) l hl n m‖ ≤ C := by
  induction l with
  | zero =>
      let C : ℝ := ∑ p : Fin N × Fin M, ‖F0 p.1 p.2‖
      refine ⟨C, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun θ n m ↦ ?_⟩
      simp only [simCascadePrefix_zero, Matrix.mul_apply, phaseShiftMatrix_def,
        Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        norm_mul, norm_exp_I_mul_ofReal, one_mul]
      exact Finset.single_le_sum (fun p _ ↦ norm_nonneg (F0 p.1 p.2)) (Finset.mem_univ (n, m))
  | succ l ih =>
      obtain ⟨C₀, hC₀_nn, hC₀⟩ := ih (Nat.le_of_lt hl)
      let CF : ℝ := ∑ p : Fin N × Fin N, ‖F ⟨l, hl⟩ p.1 p.2‖
      have hCF_nn : 0 ≤ CF := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      refine ⟨N * CF * C₀, by positivity, fun θ n m ↦ ?_⟩
      rw [simCascadePrefix_succ, Matrix.mul_apply]
      calc ‖∑ x : Fin N, (phaseShiftMatrix (θ ⟨l + 1, Nat.lt_succ_of_le hl⟩) * F ⟨l, hl⟩) n x *
              simCascadePrefix F0 F (fun j ↦ phaseShiftMatrix (θ j)) l (Nat.le_of_lt hl) x m‖
          ≤ ∑ x : Fin N,
              ‖(phaseShiftMatrix (θ ⟨l + 1, Nat.lt_succ_of_le hl⟩) * F ⟨l, hl⟩) n x‖ *
              ‖simCascadePrefix F0 F (fun j ↦ phaseShiftMatrix (θ j)) l
                (Nat.le_of_lt hl) x m‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
            rw [norm_mul]
        _ ≤ ∑ _ : Fin N, CF * C₀ := by
            refine Finset.sum_le_sum fun x _ ↦
              mul_le_mul ?_ (hC₀ θ x m) (norm_nonneg _) hCF_nn
            simp only [Matrix.mul_apply, phaseShiftMatrix_def, Matrix.diagonal_apply, ite_mul,
              zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, norm_mul,
              norm_exp_I_mul_ofReal, one_mul]
            exact Finset.single_le_sum (fun p _ ↦ norm_nonneg (F ⟨l, hl⟩ p.1 p.2))
              (Finset.mem_univ (n, x))
        _ = N * CF * C₀ := by
            simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring

private lemma continuous_finset_sum_aux {ι X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma continuous_simCascadePrefix {L N M : ℕ}
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (l : ℕ) (hl : l ≤ L) (n : Fin N) (m : Fin M) :
    Continuous (fun θ : Fin (L + 1) → Fin N → ℝ ↦
      simCascadePrefix F0 F (fun j ↦ phaseShiftMatrix (θ j)) l hl n m) := by
  induction l generalizing n with
  | zero =>
      simp only [simCascadePrefix_zero, Matrix.mul_apply, phaseShiftMatrix_def,
        Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      fun_prop
  | succ l ih =>
      simp only [simCascadePrefix_succ, Matrix.mul_apply]
      refine continuous_finset_sum_aux Finset.univ fun x _ ↦
        Continuous.mul ?_ (ih (Nat.le_of_lt hl) x)
      refine continuous_finset_sum_aux Finset.univ fun y _ ↦ ?_
      simp only [phaseShiftMatrix_def, Matrix.diagonal_apply]
      split_ifs <;> fun_prop

lemma integral_phaseShift_conj_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (θBar : Fin N → ℝ) (θTilde : Fin N → Ω → ℝ)
    (hMeas : ∀ n, Measurable (θTilde n))
    (hIndep : iIndepFun θTilde μ)
    {ξ : ℝ} (hChar : ∀ n, ∫ ω, Complex.exp (Complex.I * (θTilde n ω : ℂ)) ∂μ = (ξ : ℂ))
    (P : Matrix (Fin N) (Fin N) ℂ) (n₁ n₂ : Fin N) :
    (∫ ω, star (phaseShiftMatrix (fun n ↦ θBar n + θTilde n ω) n₁ n₁) * P n₁ n₂ *
        phaseShiftMatrix (fun n ↦ θBar n + θTilde n ω) n₂ n₂ ∂μ) =
      phaseNoiseStep ξ (phaseShiftMatrix θBar) P n₁ n₂ := by
  have hchar_neg : ∀ n, ∫ ω, Complex.exp (-Complex.I * (θTilde n ω : ℂ)) ∂μ = (ξ : ℂ) := by
    intro n
    have h1 : (fun ω ↦ Complex.exp (-Complex.I * (θTilde n ω : ℂ))) =
        fun ω ↦ starRingEnd ℂ (Complex.exp (Complex.I * (θTilde n ω : ℂ))) := by
      ext ω
      rw [← Complex.exp_conj]
      simp [mul_comm]
    rw [h1, integral_conj, hChar n, Complex.conj_ofReal]
  rcases eq_or_ne n₁ n₂ with rfl | hne
  · rw [phaseNoiseStep_phaseShiftMatrix_apply_same]
    have hconst : (fun ω ↦ star (phaseShiftMatrix (fun n ↦ θBar n + θTilde n ω) n₁ n₁) * P n₁ n₁ *
          phaseShiftMatrix (fun n ↦ θBar n + θTilde n ω) n₁ n₁) =
        fun _ ↦ P n₁ n₁ := by
      ext ω
      simp only [phaseShiftMatrix_apply_same, Complex.star_def, ← Complex.exp_conj, map_mul,
        Complex.conj_I, Complex.conj_ofReal]
      calc Complex.exp (-Complex.I * ((θBar n₁ + θTilde n₁ ω : ℝ) : ℂ)) * P n₁ n₁ *
            Complex.exp (Complex.I * ((θBar n₁ + θTilde n₁ ω : ℝ) : ℂ))
          = (Complex.exp (-Complex.I * ((θBar n₁ + θTilde n₁ ω : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((θBar n₁ + θTilde n₁ ω : ℝ) : ℂ))) *
              P n₁ n₁ := by ring
        _ = Complex.exp (-Complex.I * ((θBar n₁ + θTilde n₁ ω : ℝ) : ℂ) +
              Complex.I * ((θBar n₁ + θTilde n₁ ω : ℝ) : ℂ)) * P n₁ n₁ := by
              rw [← Complex.exp_add]
        _ = P n₁ n₁ := by
              have hzero : -Complex.I * ((θBar n₁ + θTilde n₁ ω : ℝ) : ℂ) +
                  Complex.I * ((θBar n₁ + θTilde n₁ ω : ℝ) : ℂ) = 0 := by ring
              rw [hzero, Complex.exp_zero, one_mul]
    rw [hconst]
    simp
  · rw [phaseNoiseStep_phaseShiftMatrix_apply_ne ξ θBar P hne]
    have hfac : (fun ω ↦ star (phaseShiftMatrix (fun n ↦ θBar n + θTilde n ω) n₁ n₁) * P n₁ n₂ *
          phaseShiftMatrix (fun n ↦ θBar n + θTilde n ω) n₂ n₂) =
        fun ω ↦ (Complex.exp (-Complex.I * (θBar n₁ : ℂ)) * P n₁ n₂ *
          Complex.exp (Complex.I * (θBar n₂ : ℂ))) *
          (Complex.exp (-Complex.I * (θTilde n₁ ω : ℂ)) *
            Complex.exp (Complex.I * (θTilde n₂ ω : ℂ))) := by
      ext ω
      simp only [phaseShiftMatrix_apply_same, Complex.ofReal_add, Complex.star_def,
        ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, map_add]
      have ha : -Complex.I * ((θBar n₁ : ℂ) + (θTilde n₁ ω : ℂ)) =
          (-Complex.I * (θBar n₁ : ℂ)) + (-Complex.I * (θTilde n₁ ω : ℂ)) := by ring
      have hb : Complex.I * ((θBar n₂ : ℂ) + (θTilde n₂ ω : ℂ)) =
          (Complex.I * (θBar n₂ : ℂ)) + (Complex.I * (θTilde n₂ ω : ℂ)) := by ring
      rw [ha, hb, Complex.exp_add, Complex.exp_add]
      ring
    rw [hfac, integral_const_mul]
    have hind : (fun ω ↦ Complex.exp (-Complex.I * (θTilde n₁ ω : ℂ))) ⟂ᵢ[μ]
        (fun ω ↦ Complex.exp (Complex.I * (θTilde n₂ ω : ℂ))) :=
      (hIndep.indepFun hne).comp
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable
    have hm1 : AEStronglyMeasurable (fun ω ↦ Complex.exp (-Complex.I * (θTilde n₁ ω : ℂ))) μ :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).measurable.comp (hMeas n₁)
        |>.aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun ω ↦ Complex.exp (Complex.I * (θTilde n₂ ω : ℂ))) μ :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).measurable.comp (hMeas n₂)
        |>.aestronglyMeasurable
    rw [hind.integral_fun_mul_eq_mul_integral hm1 hm2, hchar_neg n₁, hChar n₂]
    push_cast
    ring

lemma measurable_thetaSum {Ω : Type*} [MeasurableSpace Ω] {L N : ℕ}
    (θBar : Fin (L + 1) → Fin N → ℝ) (θTilde : Fin (L + 1) → Fin N → Ω → ℝ)
    (hMeas : ∀ l n, Measurable (θTilde l n)) :
    Measurable (fun ω (j : Fin (L + 1)) (r : Fin N) ↦ θBar j r + θTilde j r ω) :=
  Measurable.of_eval fun j ↦ Measurable.of_eval fun r ↦ measurable_const.add (hMeas j r)

private lemma integral_simCascadePrefix_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L N M : ℕ}
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (θBar : Fin (L + 1) → Fin N → ℝ)
    (θTilde : Fin (L + 1) → Fin N → Ω → ℝ)
    (hMeas : ∀ l n, Measurable (θTilde l n))
    (hIndep : iIndepFun (fun p : Fin (L + 1) × Fin N ↦ θTilde p.1 p.2) μ)
    {ξ : ℝ} (hChar : ∀ l n, ∫ ω, Complex.exp (Complex.I * (θTilde l n ω : ℂ)) ∂μ = (ξ : ℂ))
    (l : ℕ) (hl : l ≤ L) (n : Fin N) (m : Fin M) :
    (∫ ω, simCascadePrefix F0 F (fun j ↦ phaseShiftMatrix (fun r ↦ θBar j r + θTilde j r ω))
        l hl n m ∂μ) =
      ((ξ ^ (l + 1) : ℝ) : ℂ) *
        simCascadePrefix F0 F (fun j ↦ phaseShiftMatrix (θBar j)) l hl n m := by
  induction l generalizing n with
  | zero =>
      simp only [simCascadePrefix_zero, Matrix.mul_apply, phaseShiftMatrix_def,
        Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hfac : (fun ω ↦ Complex.exp (Complex.I * ((θBar 0 n + θTilde 0 n ω : ℝ) : ℂ)) * F0 n m) =
          fun ω ↦ (Complex.exp (Complex.I * (θBar 0 n : ℂ)) * F0 n m) *
            Complex.exp (Complex.I * (θTilde 0 n ω : ℂ)) := by
        ext ω
        push_cast
        rw [mul_add, Complex.exp_add]
        ring
      rw [hfac, integral_const_mul, hChar 0 n]
      push_cast
      ring
  | succ l ih =>
      have hrow_mul : ∀ (θ : Fin N → ℝ) (A : Matrix (Fin N) (Fin N) ℂ) (r x : Fin N),
          (phaseShiftMatrix θ * A) r x = Complex.exp (Complex.I * (θ r : ℂ)) * A r x := by
        intro θ A r x
        simp [Matrix.mul_apply, phaseShiftMatrix_def, Matrix.diagonal_apply]
      have hlhs_eq : (fun ω ↦ simCascadePrefix F0 F
            (fun j ↦ phaseShiftMatrix (fun r ↦ θBar j r + θTilde j r ω)) (l + 1) hl n m) =
          fun ω ↦ ∑ x : Fin N,
            Complex.exp (Complex.I * ((θBar ⟨l + 1, Nat.lt_succ_of_le hl⟩ n +
              θTilde ⟨l + 1, Nat.lt_succ_of_le hl⟩ n ω : ℝ) : ℂ)) *
              F ⟨l, hl⟩ n x *
              simCascadePrefix F0 F (fun j ↦ phaseShiftMatrix (fun r ↦ θBar j r + θTilde j r ω))
                l (Nat.le_of_lt hl) x m := by
        ext ω
        rw [simCascadePrefix_succ, Matrix.mul_apply]
        simp_rw [hrow_mul]
      have hrhs_eq : simCascadePrefix F0 F (fun j ↦ phaseShiftMatrix (θBar j)) (l + 1) hl n m =
          ∑ x : Fin N, Complex.exp (Complex.I * (θBar ⟨l + 1, Nat.lt_succ_of_le hl⟩ n : ℂ)) *
            F ⟨l, hl⟩ n x *
            simCascadePrefix F0 F (fun j ↦ phaseShiftMatrix (θBar j)) l (Nat.le_of_lt hl) x m := by
        rw [simCascadePrefix_succ, Matrix.mul_apply]
        simp_rw [hrow_mul]
      rw [hlhs_eq, hrhs_eq]
      obtain ⟨C, _, hC⟩ := abs_simCascadePrefix_le F0 F l (Nat.le_of_lt hl)
      have hint_sum : ∀ x ∈ (Finset.univ : Finset (Fin N)),
          Integrable (fun ω ↦
            Complex.exp (Complex.I * ((θBar ⟨l + 1, Nat.lt_succ_of_le hl⟩ n +
              θTilde ⟨l + 1, Nat.lt_succ_of_le hl⟩ n ω : ℝ) : ℂ)) *
              F ⟨l, hl⟩ n x *
              simCascadePrefix F0 F (fun j ↦ phaseShiftMatrix (fun r ↦ θBar j r + θTilde j r ω))
                l (Nat.le_of_lt hl) x m) μ := by
        intro x _
        refine Integrable.of_bound ?_ (‖F ⟨l, hl⟩ n x‖ * C) (ae_of_all _ fun ω ↦ ?_)
        · have hmA : Measurable (fun ω ↦
              simCascadePrefix F0 F (fun j ↦ phaseShiftMatrix (fun r ↦ θBar j r + θTilde j r ω))
                l (Nat.le_of_lt hl) x m) :=
            (continuous_simCascadePrefix F0 F l (Nat.le_of_lt hl) x m).measurable.comp
              (measurable_thetaSum θBar θTilde hMeas)
          have hmE : Measurable (fun ω ↦
              Complex.exp (Complex.I * ((θBar ⟨l + 1, Nat.lt_succ_of_le hl⟩ n +
                θTilde ⟨l + 1, Nat.lt_succ_of_le hl⟩ n ω : ℝ) : ℂ))) :=
            (Complex.continuous_exp.comp
              (continuous_const.mul Complex.continuous_ofReal)).measurable.comp
              (measurable_const.add (hMeas ⟨l + 1, Nat.lt_succ_of_le hl⟩ n))
          exact (hmE.mul measurable_const |>.mul hmA).aestronglyMeasurable
        · rw [norm_mul, norm_mul, norm_exp_I_mul_ofReal, one_mul]
          exact mul_le_mul_of_nonneg_left (hC (fun j r ↦ θBar j r + θTilde j r ω) x m)
            (norm_nonneg _)
      rw [MeasureTheory.integral_finsetSum Finset.univ hint_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      let S : Set (Fin (L + 1) × Fin N) := {p | (p.1 : ℕ) ≤ l}
      let T : Set (Fin (L + 1) × Fin N) := {p | p = (⟨l + 1, Nat.lt_succ_of_le hl⟩, n)}
      have hdisj : Disjoint S T := by
        rw [Set.disjoint_left]
        rintro p hpS rfl
        change (l + 1 : ℕ) ≤ l at hpS
        omega
      have hind_ST := hIndep.indepFun_set S T hdisj (fun p ↦ hMeas p.1 p.2)
      let fS : (S → ℝ) → ℂ := fun u ↦
        simCascadePrefix F0 F
          (fun j ↦ phaseShiftMatrix (fun r' ↦ θBar j r' +
            if h : (j : ℕ) ≤ l then u ⟨(j, r'), h⟩ else 0))
          l (Nat.le_of_lt hl) x m
      let gT : (T → ℝ) → ℂ := fun v ↦
        Complex.exp (Complex.I * (v ⟨(⟨l + 1, Nat.lt_succ_of_le hl⟩, n), rfl⟩ : ℂ))
      have hfS_meas : Measurable fS := by
        refine (continuous_simCascadePrefix F0 F l (Nat.le_of_lt hl) x m).measurable.comp ?_
        refine Measurable.of_eval fun j ↦ Measurable.of_eval fun r ↦ ?_
        by_cases hj : (j : ℕ) ≤ l
        · simp only [hj, ↓reduceDIte]
          exact measurable_const.add (measurable_pi_apply _)
        · simp only [hj, ↓reduceDIte]
          exact measurable_const
      have hgT_meas : Measurable gT := by
        dsimp [gT]
        fun_prop
      have hind_fg : (fun ω ↦ fS (fun p : S ↦ θTilde p.1.1 p.1.2 ω)) ⟂ᵢ[μ]
          (fun ω ↦ gT (fun p : T ↦ θTilde p.1.1 p.1.2 ω)) :=
        hind_ST.comp hfS_meas hgT_meas
      have hfS_eq : (fun ω ↦ fS (fun p : S ↦ θTilde p.1.1 p.1.2 ω)) =
          fun ω ↦ simCascadePrefix F0 F
            (fun j ↦ phaseShiftMatrix (fun r ↦ θBar j r + θTilde j r ω))
            l (Nat.le_of_lt hl) x m := by
        ext ω
        refine congrFun (congrFun (simCascadePrefix_congr F0 F l (Nat.le_of_lt hl) ?_) x) m
        intro j hj
        congr 1
        ext r
        simp only [hj, ↓reduceDIte]
      have hgT_eq : (fun ω ↦ gT (fun p : T ↦ θTilde p.1.1 p.1.2 ω)) =
          fun ω ↦ Complex.exp (Complex.I * (θTilde ⟨l + 1, Nat.lt_succ_of_le hl⟩ n ω : ℂ)) := rfl
      rw [hfS_eq, hgT_eq] at hind_fg
      have hfac : (fun ω ↦
          Complex.exp (Complex.I * ((θBar ⟨l + 1, Nat.lt_succ_of_le hl⟩ n +
            θTilde ⟨l + 1, Nat.lt_succ_of_le hl⟩ n ω : ℝ) : ℂ)) *
            F ⟨l, hl⟩ n x *
            simCascadePrefix F0 F (fun j ↦ phaseShiftMatrix (fun r ↦ θBar j r + θTilde j r ω))
              l (Nat.le_of_lt hl) x m) =
          fun ω ↦ (Complex.exp (Complex.I * (θBar ⟨l + 1, Nat.lt_succ_of_le hl⟩ n : ℂ)) *
            F ⟨l, hl⟩ n x) *
            (simCascadePrefix F0 F (fun j ↦ phaseShiftMatrix (fun r ↦ θBar j r + θTilde j r ω))
              l (Nat.le_of_lt hl) x m *
              Complex.exp (Complex.I * (θTilde ⟨l + 1, Nat.lt_succ_of_le hl⟩ n ω : ℂ))) := by
        ext ω
        push_cast
        rw [mul_add, Complex.exp_add]
        ring
      have hm_lhs : AEStronglyMeasurable
          (fun ω ↦ simCascadePrefix F0 F
            (fun j ↦ phaseShiftMatrix (fun r ↦ θBar j r + θTilde j r ω))
            l (Nat.le_of_lt hl) x m) μ :=
        hfS_eq ▸ (hfS_meas.comp (Measurable.of_eval fun p ↦ hMeas p.1.1 p.1.2)).aestronglyMeasurable
      have hm_rhs : AEStronglyMeasurable
          (fun ω ↦ Complex.exp (Complex.I * (θTilde ⟨l + 1, Nat.lt_succ_of_le hl⟩ n ω : ℂ))) μ :=
        hgT_eq ▸ (hgT_meas.comp (Measurable.of_eval fun p ↦ hMeas p.1.1 p.1.2)).aestronglyMeasurable
      rw [hfac, integral_const_mul,
        hind_fg.integral_fun_mul_eq_mul_integral hm_lhs hm_rhs,
        ih (Nat.le_of_lt hl) x, hChar ⟨l + 1, Nat.lt_succ_of_le hl⟩ n]
      push_cast
      ring

/-- **Theorem 1 (Mean of the Baseband Equivalent Channel, eq. (14))**:
For independent SIM phase tuning errors $\widetilde{\theta}_n^{(l)}$ with characteristic factor
$\mathbb{E}[\mathrm{e}^{\jmath \widetilde{\theta}_n^{(l)}}] = \xi \in \mathbb{R}$, the expectation
of the baseband equivalent channel column vector $\mathbf{h}_u^{(k)}$ equals
$\overline{\mathbf{h}}_u^{(k)} = \xi^{L+1} \overline{\mathbf{A}}^{(k)\mathrm{H}}
\mathbf{g}_u^{(k)}$. -/
theorem theorem1_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L N M : ℕ}
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (θBar : Fin (L + 1) → Fin N → ℝ)
    (θTilde : Fin (L + 1) → Fin N → Ω → ℝ)
    (hMeas : ∀ l n, Measurable (θTilde l n))
    (hIndep : iIndepFun (fun p : Fin (L + 1) × Fin N ↦ θTilde p.1 p.2) μ)
    {ξ : ℝ} (hChar : ∀ l n, ∫ ω, Complex.exp (Complex.I * (θTilde l n ω : ℂ)) ∂μ = (ξ : ℂ))
    (g : Fin N → ℂ) (m : Fin M) :
    (∫ ω, basebandChannelVec F0 F
        (fun l ↦ phaseShiftMatrix (fun n ↦ θBar l n + θTilde l n ω)) g m ∂μ) =
      detBasebandChannelVec ξ F0 F (fun l ↦ phaseShiftMatrix (θBar l)) g m := by
  simp only [basebandChannelVec_apply, holographicBeamformer_def, detBasebandChannelVec_apply]
  obtain ⟨C, _, hC⟩ := abs_simCascadePrefix_le F0 F L le_rfl
  have hint : ∀ n ∈ (Finset.univ : Finset (Fin N)), Integrable (fun ω ↦
      star (simCascadePrefix F0 F (fun j ↦ phaseShiftMatrix (fun r ↦ θBar j r + θTilde j r ω))
        L le_rfl n m) * g n) μ := by
    intro n _
    refine Integrable.of_bound ?_ (C * ‖g n‖) (ae_of_all _ fun ω ↦ ?_)
    · have hm := continuous_star.measurable.comp
        ((continuous_simCascadePrefix F0 F L le_rfl n m).measurable.comp
          (measurable_thetaSum θBar θTilde hMeas))
      exact (hm.mul measurable_const).aestronglyMeasurable
    · rw [norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_right (hC (fun j r ↦ θBar j r + θTilde j r ω) n m) (norm_nonneg _)
  rw [MeasureTheory.integral_finsetSum Finset.univ hint]
  have hterm : ∀ n ∈ (Finset.univ : Finset (Fin N)),
      (∫ ω, star (simCascadePrefix F0 F
          (fun j ↦ phaseShiftMatrix (fun r ↦ θBar j r + θTilde j r ω)) L le_rfl n m) * g n ∂μ) =
        ((ξ ^ (L + 1) : ℝ) : ℂ) *
          (star (simCascadePrefix F0 F (fun j ↦ phaseShiftMatrix (θBar j)) L le_rfl n m) *
            g n) := by
    intro n _
    simp only [Complex.star_def]
    rw [integral_mul_const, integral_conj,
      integral_simCascadePrefix_eq F0 F θBar θTilde hMeas hIndep hChar L le_rfl n m,
      map_mul, Complex.conj_ofReal]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]

/-- **Theorem 1 (Row Mean, eq. (14))**:
$\mathbb{E}[\mathbf{h}_u^{(k)\mathrm{H}}] = \xi^{L+1} \mathbf{g}_u^{(k)\mathrm{H}}
\overline{\mathbf{A}}^{(k)}$. -/
theorem theorem1_row_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L N M : ℕ}
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (θBar : Fin (L + 1) → Fin N → ℝ)
    (θTilde : Fin (L + 1) → Fin N → Ω → ℝ)
    (hMeas : ∀ l n, Measurable (θTilde l n))
    (hIndep : iIndepFun (fun p : Fin (L + 1) × Fin N ↦ θTilde p.1 p.2) μ)
    {ξ : ℝ} (hChar : ∀ l n, ∫ ω, Complex.exp (Complex.I * (θTilde l n ω : ℂ)) ∂μ = (ξ : ℂ))
    (g : Fin N → ℂ) (m : Fin M) :
    (∫ ω, star (basebandChannelVec F0 F
        (fun l ↦ phaseShiftMatrix (fun n ↦ θBar l n + θTilde l n ω)) g) m ∂μ) =
      star (detBasebandChannelVec ξ F0 F (fun l ↦ phaseShiftMatrix (θBar l)) g) m := by
  simp only [Pi.star_apply, Complex.star_def, integral_conj,
    theorem1_mean F0 F θBar θTilde hMeas hIndep hChar g m]

end BasebandStatistics

end Papers.arxiv_2502_11182
