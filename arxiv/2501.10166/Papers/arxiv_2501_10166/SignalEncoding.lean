module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aishwarya Majumdar, Bojko N. Bakalov, Dror
   Baron, Yuan Liu, "Implementing Finite Impulse Response Filters on Quantum Computers",
   arXiv:2501.10166 (v1), https://arxiv.org/abs/2501.10166v1, DOI:
   https://doi.org/10.1109/ICASSP49660.2025.10887919. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.Basic
public import PaperLib.LinearAlgebra.QuantumInformation.MultiQubitGates
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Classical Digital to Quantum Digital Signal Encoding

Formalizes Section II.A and the sliding-window input
update (`FIR_on_QC.tex:247–257`) of *Implementing Finite Impulse Response Filters on Quantum
Computers* (`arXiv:2501.10166v1`).

## Main declarations

- `Papers.arxiv_2501_10166.normalizeSignalSample`, `norm_normalizeSignalSample_le`,
  `norm_normalizeSignalSample_lt_one`, `normalizeSignalSample_smul`: uniform amplitude scaling
  $x_k = x[k] / (M \sqrt{d})$, per-sample bounds, and scaling equivariance.
- `Papers.arxiv_2501_10166.signalWindowNormSq`, `windowNormSq_le_one_of_bound`,
  `windowNormSq_le_one_of_global_bound`: squared $\ell^2$-energy $\sum_{i=0}^{d-1} \|x_{n-i}\|^2$
  and its $\le 1$ bounds under local and global $|x[k]| \le M$ hypotheses.
- `Papers.arxiv_2501_10166.singleSampleState`, `isNormalizedState_singleSampleState`,
  `isNormalizedState_singleSampleState_iff`, `singleSampleState_real_eq_rotY`,
  `singleSampleState_complex_eq_phaseZ_rotY`: single-qubit encoding
  $|X_n\rangle = [x_n, \sqrt{1 - |x_n|^2}]^T \in \mathbb{C}^2$, exact unit-norm iff, and
  explicit rotation-gate state preparation via $R_y$ and $Z$-phase gates.
- `Papers.arxiv_2501_10166.qubitCount_sufficient`: minimum qubit count equivalence
  $\lceil \log_2(d + 1) \rceil \le m \iff d + 1 \le 2^m$ (`FIR_on_QC.tex:157, 173, 210`).
- `Papers.arxiv_2501_10166.encodeSignalState`, `isNormalizedState_encodeSignalState`,
  `isNormalizedState_encodeSignalState_iff`, `encodeSignalState_succ_tap`,
  `encodeSignalState_succ_last_tap`, `encodeSignalState_succ_pad`: $m$-qubit encoding
  $|X_n\rangle \in \mathbb{C}^{2^m}$, exact unit-norm iff characterization, and full input update.
- `Papers.arxiv_2501_10166.qubitSpaceEquiv`, `encodeQubitState`,
  `isNormalizedState_encodeQubitState`, `isNormalizedState_encodeQubitState_iff`,
  `isNormalizedState_unitary_mulVec`: isometric identification
  $(\mathbb{C}^2)^{\otimes m} \simeq_{\mathrm{li}} \mathbb{C}^{2^m}$ (`QubitSpace m`), encoded
  multi-qubit register state, and norm invariance under unitary matrix action.
- `Papers.arxiv_2501_10166.signalEncoding_nonvacuity_witness`: unconditional non-degenerate
  joint-hypothesis witness.

## Source correspondence

- `FIR_on_QC.tex` (`arXiv:2501.10166v1`):
  - Multi-qubit register identification (`FIR_on_QC.tex:146`):
    `qubitSpaceEquiv`, `encodeQubitState`, `isNormalizedState_encodeQubitState`,
    `isNormalizedState_encodeQubitState_iff`, `isNormalizedState_unitary_mulVec`
  - Section II.A (`\label{ssec:classical-quantum-encoding}`, lines 149–156):
    `normalizeSignalSample`, `norm_normalizeSignalSample_le`, `norm_normalizeSignalSample_lt_one`,
    `normalizeSignalSample_smul`, `signalWindowNormSq`, `windowNormSq_le_one_of_bound`,
    `windowNormSq_le_one_of_global_bound`, `singleSampleState`,
    `isNormalizedState_singleSampleState`, `isNormalizedState_singleSampleState_iff`,
    `singleSampleState_real_eq_rotY`, `singleSampleState_complex_eq_phaseZ_rotY`
  - Equation `\eqref{input-state-xn}` (lines 157–175, 210):
    `qubitCount_sufficient`, `residualAmplitude`, `encodeSignalState`,
    `encodeSignalState_apply_tap`, `encodeSignalState_apply_pad`,
    `encodeSignalState_apply_last`, `isNormalizedState_encodeSignalState`,
    `isNormalizedState_encodeSignalState_iff`
  - Input Update (lines 247–257): `encodeSignalState_succ_tap`,
    `encodeSignalState_succ_last_tap`, `encodeSignalState_succ_pad`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_10166

open scoped BigOperators Matrix

/-- Uniformly normalized discrete-time sample $x_k = x[k] / (M \sqrt{d})$ when signal amplitudes
are bounded by $M > 0$ across a $d$-tap window. -/
noncomputable def normalizeSignalSample (M : ℝ) (d : ℕ) (z : ℂ) : ℂ :=
  z / ((M * Real.sqrt d : ℝ) : ℂ)

/-- Definitional unfolding of `normalizeSignalSample`. -/
lemma normalizeSignalSample_def (M : ℝ) (d : ℕ) (z : ℂ) :
    normalizeSignalSample M d z = z / ((M * Real.sqrt d : ℝ) : ℂ) :=
  rfl

/-- Per-sample amplitude bound (`FIR_on_QC.tex:151`): when $|z| \le M$ with $M > 0$ and $d \ge 1$,
the normalized sample satisfies $\|z / (M\sqrt{d})\| \le 1 / \sqrt{d}$. -/
theorem norm_normalizeSignalSample_le {M : ℝ} (hM : 0 < M) {d : ℕ} (hd : 1 ≤ d) {z : ℂ}
    (hz : ‖z‖ ≤ M) : ‖normalizeSignalSample M d z‖ ≤ 1 / Real.sqrt d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hden_pos : 0 < M * Real.sqrt d := mul_pos hM hsqrt_pos
  rw [normalizeSignalSample_def, norm_div, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
  calc
    ‖z‖ / (M * Real.sqrt d) ≤ M / (M * Real.sqrt d) := div_le_div_of_nonneg_right hz hden_pos.le
    _ = (M / M) / Real.sqrt d := (div_div M M (Real.sqrt d)).symm
    _ = 1 / Real.sqrt d := by rw [div_self hM.ne']

/-- Strict unit-amplitude bound (`FIR_on_QC.tex:151`): for any multi-sample window ($d \ge 2$) and
$|z| \le M$ with $M > 0$, each normalized basis coefficient has amplitude strictly less than $1$. -/
theorem norm_normalizeSignalSample_lt_one {M : ℝ} (hM : 0 < M) {d : ℕ} (hd : 2 ≤ d) {z : ℂ}
    (hz : ‖z‖ ≤ M) : ‖normalizeSignalSample M d z‖ < 1 := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hsqrt1 : 1 < Real.sqrt d := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hd1
  have hdiv1 : 1 / Real.sqrt d < 1 := by
    rw [div_lt_one (zero_lt_one.trans hsqrt1)]
    exact hsqrt1
  exact lt_of_le_of_lt (norm_normalizeSignalSample_le hM (by omega) hz) hdiv1

/-- Shape preservation under uniform scaling (`FIR_on_QC.tex:151`): `normalizeSignalSample M d`
commutes with left scalar multiplication. -/
lemma normalizeSignalSample_smul (M : ℝ) (d : ℕ) (c z : ℂ) :
    normalizeSignalSample M d (c * z) = c * normalizeSignalSample M d z := by
  rw [normalizeSignalSample_def, normalizeSignalSample_def, mul_div_assoc]

/-- Squared Euclidean norm $\sum_{i=0}^{d-1} \|x_{n-i}\|^2$ of the $d$ normalized samples ending
at discrete time $n \ge d - 1$. -/
noncomputable def signalWindowNormSq (x : ℕ → ℂ) (d n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range d, ‖x (n - i)‖ ^ 2

/-- Definitional unfolding of `signalWindowNormSq`. -/
lemma signalWindowNormSq_def (x : ℕ → ℂ) (d n : ℕ) :
    signalWindowNormSq x d n = ∑ i ∈ Finset.range d, ‖x (n - i)‖ ^ 2 :=
  rfl

/-- Every term of `signalWindowNormSq` is nonnegative, hence so is the window energy. -/
lemma signalWindowNormSq_nonneg (x : ℕ → ℂ) (d n : ℕ) :
    0 ≤ signalWindowNormSq x d n := by
  unfold signalWindowNormSq
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Scaling a signal bounded by $M > 0$ by $1 / (M \sqrt{d})$ ensures that every $d$-sample window
has squared $\ell^2$-norm at most $1$. -/
theorem windowNormSq_le_one_of_bound {raw : ℕ → ℂ} {M : ℝ} (hM : 0 < M) {d : ℕ} (hd : 1 ≤ d)
    {n : ℕ} (hbound : ∀ i < d, ‖raw (n - i)‖ ≤ M) :
    signalWindowNormSq (fun k ↦ normalizeSignalSample M d (raw k)) d n ≤ 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hden_pos : 0 < M * Real.sqrt d := mul_pos hM hsqrt_pos
  have hterm : ∀ i ∈ Finset.range d,
      ‖normalizeSignalSample M d (raw (n - i))‖ ^ 2 ≤ (1 : ℝ) / d := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [normalizeSignalSample_def, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hden_pos.le, div_pow, mul_pow, Real.sq_sqrt hd_pos.le]
    have hnum : ‖raw (n - i)‖ ^ 2 ≤ M ^ 2 := by
      nlinarith [norm_nonneg (raw (n - i)), hbound i hi]
    rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hM) hd_pos) hd_pos]
    nlinarith [sq_pos_of_pos hM]
  calc
    signalWindowNormSq (fun k ↦ normalizeSignalSample M d (raw k)) d n
      = ∑ i ∈ Finset.range d, ‖normalizeSignalSample M d (raw (n - i))‖ ^ 2 := rfl
    _ ≤ ∑ _i ∈ Finset.range d, ((1 : ℝ) / d) := Finset.sum_le_sum hterm
    _ = (d : ℝ) * ((1 : ℝ) / d) := by simp
    _ = 1 := mul_one_div_cancel hd_pos.ne'

/-- Scaling a globally bounded signal ($\|raw[k]\| \le M$ for all $k$) by $1 / (M \sqrt{d})$
ensures that every $d$-sample window has squared $\ell^2$-norm at most $1$. -/
theorem windowNormSq_le_one_of_global_bound {raw : ℕ → ℂ} {M : ℝ} (hM : 0 < M) {d : ℕ}
    (hd : 1 ≤ d) (hbound : ∀ k, ‖raw k‖ ≤ M) (n : ℕ) :
    signalWindowNormSq (fun k ↦ normalizeSignalSample M d (raw k)) d n ≤ 1 :=
  windowNormSq_le_one_of_bound hM hd fun i _ ↦ hbound (n - i)

/-- Single-qubit amplitude encoding $|X_n\rangle = [x_n, \sqrt{1 - |x_n|^2}]^T \in \mathbb{C}^2$
for a system processing one normalized sample at a time. -/
noncomputable def singleSampleState (z : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![z, ((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ)]

/-- Coordinate evaluation of `singleSampleState` at index `0`. -/
@[simp]
lemma singleSampleState_apply_zero (z : ℂ) :
    (singleSampleState z).ofLp 0 = z :=
  rfl

/-- Coordinate evaluation of `singleSampleState` at index `1`. -/
@[simp]
lemma singleSampleState_apply_one (z : ℂ) :
    (singleSampleState z).ofLp 1 = ((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ) :=
  rfl

/-- When $\|x_n\| \le 1$, the single-qubit encoded state $|X_n\rangle \in \mathbb{C}^2$ is a
normalized quantum state ($\||X_n\rangle\| = 1$). -/
theorem isNormalizedState_singleSampleState {z : ℂ} (hz : ‖z‖ ≤ 1) :
    QuantumInformation.IsNormalizedState (singleSampleState z) := by
  rw [QuantumInformation.isNormalizedState_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [singleSampleState_apply_zero, singleSampleState_apply_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  have hsub : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [Real.sq_sqrt hsub, add_sub_cancel, Real.sqrt_one]

/-- Exact unit-norm characterization for `singleSampleState` (`FIR_on_QC.tex:151–156`):
`singleSampleState z` is normalized if and only if $\|z\| \le 1$. -/
theorem isNormalizedState_singleSampleState_iff (z : ℂ) :
    QuantumInformation.IsNormalizedState (singleSampleState z) ↔ ‖z‖ ≤ 1 := by
  refine ⟨fun h ↦ ?_, isNormalizedState_singleSampleState⟩
  have hsq : ∑ j : Fin 2, ‖(singleSampleState z).ofLp j‖ ^ 2 = 1 := by
    have h1 : (√(∑ j : Fin 2, ‖(singleSampleState z).ofLp j‖ ^ 2)) ^ 2 = 1 ^ 2 := by
      rw [← EuclideanSpace.norm_eq, h.norm_eq_one]
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at h1
  rw [Fin.sum_univ_two, singleSampleState_apply_zero] at hsq
  have hnorm_sq : ‖z‖ ^ 2 ≤ 1 := by
    linarith [sq_nonneg ‖(singleSampleState z).ofLp 1‖]
  nlinarith [norm_nonneg z]

/-- Real single-sample state preparation (`FIR_on_QC.tex:155–156`): for $r \in [-1, 1]$,
applying the single-qubit $Y$-rotation $R_y(2 \arccos r)$ to $|0\rangle$ produces the real-encoded
state $|X_n\rangle = [r, \sqrt{1 - r^2}]^T$. -/
theorem singleSampleState_real_eq_rotY {r : ℝ} (hr₁ : -1 ≤ r) (hr₂ : r ≤ 1) :
    (QuantumInformation.rotYBool (2 * Real.arccos r) *ᵥ Pi.single false 1) false =
        (singleSampleState (r : ℂ)).ofLp 0 ∧
      (QuantumInformation.rotYBool (2 * Real.arccos r) *ᵥ Pi.single false 1) true =
        (singleSampleState (r : ℂ)).ofLp 1 := by
  rw [QuantumInformation.rotYBool_two_arccos_mulVec_zero hr₁ hr₂]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Bool.false_eq_true,
    ↓reduceIte, Bool.true_eq_false, mul_one, mul_zero, add_zero, zero_add,
    singleSampleState_apply_zero, singleSampleState_apply_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, and_self]

/-- Complex single-sample state preparation (`FIR_on_QC.tex:155–156`): for $\|z\| \le 1$ with
polar decomposition $z = \|z\| e^{i\theta}$, the unitary operator
$e^{i\theta/2} \cdot e^{i (\theta/2) Z} R_y(2\arccos \|z\|)$ maps $|0\rangle$ to
$[z, \sqrt{1 - \|z\|^2}]^T$. -/
theorem singleSampleState_complex_eq_phaseZ_rotY {z : ℂ} (hz : ‖z‖ ≤ 1) {θ : ℝ}
    (hθ : z = (‖z‖ : ℂ) * Complex.exp (Complex.I * θ)) :
    let U : Matrix Bool Bool ℂ :=
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) •
        (QuantumInformation.phaseZBool (θ / 2) *
          QuantumInformation.rotYBool (2 * Real.arccos ‖z‖))
    U ∈ Matrix.unitaryGroup Bool ℂ ∧
      (U *ᵥ Pi.single false 1) false = (singleSampleState z).ofLp 0 ∧
      (U *ᵥ Pi.single false 1) true = (singleSampleState z).ofLp 1 := by
  intro U
  have hV :
      QuantumInformation.phaseZBool (θ / 2) *
          QuantumInformation.rotYBool (2 * Real.arccos ‖z‖) ∈
        Matrix.unitaryGroup Bool ℂ :=
    Submonoid.mul_mem _ (QuantumInformation.phaseZBool_mem_unitaryGroup (θ / 2))
      (QuantumInformation.rotYBool_mem_unitaryGroup (2 * Real.arccos ‖z‖))
  have hc :
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
          star (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_add]
    have hzero :
        Complex.I * ((θ / 2 : ℝ) : ℂ) + -Complex.I * ((θ / 2 : ℝ) : ℂ) = 0 := by ring
    rw [hzero, Complex.exp_zero]
  have hU_mem : U ∈ Matrix.unitaryGroup Bool ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    dsimp [U]
    rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hc, one_smul]
    exact (Matrix.mem_unitaryGroup_iff.mp hV)
  have hrot :=
    QuantumInformation.rotYBool_two_arccos_mulVec_zero (v := ‖z‖)
      (by linarith [norm_nonneg z]) hz
  have hmul :
      U *ᵥ Pi.single false 1 =
        Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) •
          (QuantumInformation.phaseZBool (θ / 2) *ᵥ
            (QuantumInformation.rotYBool (2 * Real.arccos ‖z‖) *ᵥ Pi.single false 1)) := by
    dsimp [U]
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  have hexp_add :
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hexp_cancel :
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have hzero :
        Complex.I * ((θ / 2 : ℝ) : ℂ) + -Complex.I * ((θ / 2 : ℝ) : ℂ) = 0 := by ring
    rw [hzero, Complex.exp_zero]
  refine ⟨hU_mem, ?_, ?_⟩
  · rw [hmul, hrot]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fintype.sum_bool,
      QuantumInformation.phaseZBool_apply, Bool.false_eq_true, ↓reduceIte, Bool.true_eq_false,
      Pi.add_apply, Pi.single_apply, mul_one, mul_zero, zero_mul, add_zero, zero_add,
      singleSampleState_apply_zero]
    calc
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) * (‖z‖ : ℂ))
        = (‖z‖ : ℂ) * (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))) := by ring
      _ = (‖z‖ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by rw [hexp_add]
      _ = z := hθ.symm
  · rw [hmul, hrot]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fintype.sum_bool,
      QuantumInformation.phaseZBool_apply, Bool.true_eq_false, ↓reduceIte, Bool.false_eq_true,
      Pi.add_apply, Pi.single_apply, mul_one, mul_zero, zero_mul, add_zero, zero_add,
      singleSampleState_apply_one]
    calc
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
          (Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) *
            ((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ))
        = ((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))) := by ring
      _ = ((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ) := by rw [hexp_cancel, mul_one]

/-- Minimum qubit count characterization (`FIR_on_QC.tex:157, 173, 210`):
$m \ge \lceil \log_2(d + 1) \rceil$ holds if and only if $2^m \ge d + 1$. -/
lemma qubitCount_sufficient (d m : ℕ) : Nat.clog 2 (d + 1) ≤ m ↔ d + 1 ≤ 2 ^ m :=
  Nat.clog_le_iff_le_pow one_lt_two

/-- Residual normalization amplitude $\eta_n = \sqrt{1 - \sum_{i=0}^{d-1} \|x_{n-i}\|^2}$ placed in
the final basis component of the $m$-qubit input state. -/
noncomputable def residualAmplitude (x : ℕ → ℂ) (d n : ℕ) : ℝ :=
  Real.sqrt (1 - signalWindowNormSq x d n)

/-- Definitional unfolding of `residualAmplitude`. -/
lemma residualAmplitude_def (x : ℕ → ℂ) (d n : ℕ) :
    residualAmplitude x d n = Real.sqrt (1 - signalWindowNormSq x d n) :=
  rfl

/-- Multi-qubit input state $|X_n\rangle \in \mathbb{C}^{2^m}$ encoding the $d$-sample window
$[x_{n-(d-1)}, \dots, x_n, 0, \dots, 0, \eta_n]^T$ for $2^m \ge d + 1$. -/
noncomputable def encodeSignalState (x : ℕ → ℂ) (d m n : ℕ) :
    EuclideanSpace ℂ (Fin (2 ^ m)) :=
  WithLp.toLp 2 fun j : Fin (2 ^ m) ↦
    if j.1 < d then
      x (n - (d - 1 - j.1))
    else if j.1 = 2 ^ m - 1 then
      ((residualAmplitude x d n : ℝ) : ℂ)
    else
      0

/-- For $j < d$, the $j$-th coordinate of $|X_n\rangle$ is the delayed sample $x_{n-(d-1-j)}$. -/
@[simp]
lemma encodeSignalState_apply_tap (x : ℕ → ℂ) (d m n : ℕ) {j : Fin (2 ^ m)} (hj : j.1 < d) :
    (encodeSignalState x d m n).ofLp j = x (n - (d - 1 - j.1)) := by
  simp [encodeSignalState, hj]

/-- For $d \le j < 2^m - 1$, the $j$-th zero-padded coordinate of $|X_n\rangle$ vanishes. -/
@[simp]
lemma encodeSignalState_apply_pad (x : ℕ → ℂ) (d m n : ℕ) {j : Fin (2 ^ m)}
    (hlo : d ≤ j.1) (hhi : j.1 < 2 ^ m - 1) :
    (encodeSignalState x d m n).ofLp j = 0 := by
  have h1 : ¬ j.1 < d := Nat.not_lt.mpr hlo
  have h2 : j.1 ≠ 2 ^ m - 1 := Nat.ne_of_lt hhi
  simp [encodeSignalState, h1, h2]

/-- When $2^m \ge d + 1$, the last coordinate ($j = 2^m - 1$) of $|X_n\rangle$ equals the
residual normalization amplitude $\eta_n$. -/
@[simp]
lemma encodeSignalState_apply_last (x : ℕ → ℂ) {d m : ℕ} (hm : d + 1 ≤ 2 ^ m) (n : ℕ) :
    (encodeSignalState x d m n).ofLp ⟨2 ^ m - 1, Nat.sub_lt (by omega) zero_lt_one⟩ =
      ((residualAmplitude x d n : ℝ) : ℂ) := by
  have h1 : ¬ (2 ^ m - 1 < d) := by omega
  simp [encodeSignalState, h1]

private lemma sum_encodeSignalState_norm_sq (x : ℕ → ℂ) {d m : ℕ} (hm : d + 1 ≤ 2 ^ m) (n : ℕ) :
    ∑ j : Fin (2 ^ m), ‖(encodeSignalState x d m n).ofLp j‖ ^ 2 =
      signalWindowNormSq x d n + residualAmplitude x d n ^ 2 := by
  have h2m_pos : 0 < 2 ^ m := by omega
  let lastIdx : Fin (2 ^ m) := ⟨2 ^ m - 1, Nat.sub_lt h2m_pos zero_lt_one⟩
  have hsplit : ∑ j : Fin (2 ^ m), ‖(encodeSignalState x d m n).ofLp j‖ ^ 2 =
      (∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ m) ↦ j.1 < d),
        ‖(encodeSignalState x d m n).ofLp j‖ ^ 2) +
      ‖(encodeSignalState x d m n).ofLp lastIdx‖ ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (2 ^ m) ↦ j.1 < d)]
    congr 1
    rw [Finset.sum_eq_single lastIdx]
    · intro j hj hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
      have hne' : j.1 ≠ 2 ^ m - 1 := fun h ↦ hne (Fin.ext h)
      have hlt : j.1 < 2 ^ m - 1 := by omega
      simp [encodeSignalState_apply_pad x d m n hj hlt]
    · intro hnot
      exfalso
      apply hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, lastIdx]
      omega
  have htap_sum :
      (∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ m) ↦ j.1 < d),
        ‖(encodeSignalState x d m n).ofLp j‖ ^ 2) = signalWindowNormSq x d n := by
    refine Finset.sum_nbij' (fun j : Fin (2 ^ m) ↦ d - 1 - j.1)
      (fun i : ℕ ↦ ⟨d - 1 - i, by omega⟩) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [Finset.mem_range]
      omega
    · intro i hi
      rw [Finset.mem_range] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      ext
      dsimp
      omega
    · intro i hi
      rw [Finset.mem_range] at hi
      dsimp
      omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [encodeSignalState_apply_tap x d m n hj]
  have hlast_sq :
      ‖(encodeSignalState x d m n).ofLp lastIdx‖ ^ 2 = residualAmplitude x d n ^ 2 := by
    change ‖(encodeSignalState x d m n).ofLp ⟨2 ^ m - 1, _⟩‖ ^ 2 = _
    rw [encodeSignalState_apply_last x hm n]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hsplit, htap_sum, hlast_sq]

/-- For $2^m \ge d + 1$ and any normalized window satisfying $\sum_{i=0}^{d-1} \|x_{n-i}\|^2 \le 1$,
the $m$-qubit encoded input state $|X_n\rangle \in \mathbb{C}^{2^m}$ has unit norm. -/
theorem isNormalizedState_encodeSignalState {x : ℕ → ℂ} {d m n : ℕ}
    (hm : d + 1 ≤ 2 ^ m) (hnorm : signalWindowNormSq x d n ≤ 1) :
    QuantumInformation.IsNormalizedState (encodeSignalState x d m n) := by
  rw [QuantumInformation.isNormalizedState_iff, EuclideanSpace.norm_eq,
    sum_encodeSignalState_norm_sq x hm n, residualAmplitude_def,
    Real.sq_sqrt (sub_nonneg.mpr hnorm), add_sub_cancel, Real.sqrt_one]

/-- Exact unit-norm characterization (`\eqref{input-state-xn}`): for $2^m \ge d + 1$, the encoded
state $|X_n\rangle \in \mathbb{C}^{2^m}$ is normalized if and only if
$\sum_{i=0}^{d-1} \|x_{n-i}\|^2 \le 1$. -/
theorem isNormalizedState_encodeSignalState_iff {x : ℕ → ℂ} {d m n : ℕ}
    (hm : d + 1 ≤ 2 ^ m) :
    QuantumInformation.IsNormalizedState (encodeSignalState x d m n) ↔
      signalWindowNormSq x d n ≤ 1 := by
  refine ⟨fun h ↦ ?_, isNormalizedState_encodeSignalState hm⟩
  have hsq : ∑ j : Fin (2 ^ m), ‖(encodeSignalState x d m n).ofLp j‖ ^ 2 = 1 := by
    have h1 : (√(∑ j : Fin (2 ^ m), ‖(encodeSignalState x d m n).ofLp j‖ ^ 2)) ^ 2 = 1 ^ 2 := by
      rw [← EuclideanSpace.norm_eq, h.norm_eq_one]
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at h1
  rw [sum_encodeSignalState_norm_sq x hm n] at hsq
  linarith [sq_nonneg (residualAmplitude x d n)]

/-- Sliding-window update relation (`FIR_on_QC.tex:247–257`): for $n \ge d - 1$ and $j + 1 < d$,
the $j$-th coordinate of $|X_{n+1}\rangle$ equals the $(j + 1)$-st coordinate of $|X_n\rangle$. -/
theorem encodeSignalState_succ_tap (x : ℕ → ℂ) {d m n : ℕ} (hm : d + 1 ≤ 2 ^ m)
    (hn : d - 1 ≤ n) {j : ℕ} (hj : j + 1 < d) :
    (encodeSignalState x d m (n + 1)).ofLp ⟨j, by omega⟩ =
      (encodeSignalState x d m n).ofLp ⟨j + 1, by omega⟩ := by
  have hj_lt : (⟨j, by omega⟩ : Fin (2 ^ m)).1 < d := by dsimp; omega
  have hj1_lt : (⟨j + 1, by omega⟩ : Fin (2 ^ m)).1 < d := by dsimp; exact hj
  rw [encodeSignalState_apply_tap x d m (n + 1) hj_lt,
    encodeSignalState_apply_tap x d m n hj1_lt]
  congr 1
  have h1 : d - 1 - j ≤ n + 1 := by omega
  have h2 : d - 1 - (j + 1) ≤ n := by omega
  zify [h1, h2]
  have hd_le : j + 1 ≤ d - 1 := by omega
  zify [hd_le]
  omega

/-- Newest-sample entry in the input update (`FIR_on_QC.tex:247–257`): for $d \ge 1$ and
$2^m \ge d + 1$, the $(d - 1)$-st coordinate of $|X_{n+1}\rangle$ is the newly arrived sample
$x_{n+1}$. -/
theorem encodeSignalState_succ_last_tap (x : ℕ → ℂ) {d m : ℕ} (hd : 1 ≤ d) (hm : d + 1 ≤ 2 ^ m)
    (n : ℕ) : (encodeSignalState x d m (n + 1)).ofLp ⟨d - 1, by omega⟩ = x (n + 1) := by
  have hj : (⟨d - 1, by omega⟩ : Fin (2 ^ m)).1 < d := by dsimp; omega
  rw [encodeSignalState_apply_tap x d m (n + 1) hj]
  dsimp
  rw [Nat.sub_self, Nat.sub_zero]

/-- Zero-padding invariance under input update (`FIR_on_QC.tex:247–257`): for $2^m \ge d + 1$ and
$d \le j < 2^m - 1$, the $j$-th coordinate of $|X_{n+1}\rangle$ remains $0$. -/
theorem encodeSignalState_succ_pad (x : ℕ → ℂ) {d m : ℕ} (hm : d + 1 ≤ 2 ^ m) (n : ℕ)
    {j : ℕ} (hlo : d ≤ j) (hhi : j < 2 ^ m - 1) :
    (encodeSignalState x d m (n + 1)).ofLp ⟨j, by omega⟩ = 0 :=
  encodeSignalState_apply_pad x d m (n + 1) (j := ⟨j, by omega⟩) hlo hhi

/-- Canonical linear isometric equivalence $(\mathbb{C}^2)^{\otimes m} = \mathbb{C}^{2^m}$
(`FIR_on_QC.tex:146`) identifying `QuantumInformation.QubitSpace m` with
`EuclideanSpace ℂ (Fin (2 ^ m))` via little-endian binary indexing `bitsFinEquiv m`. -/
noncomputable def qubitSpaceEquiv (m : ℕ) :
    QuantumInformation.QubitSpace m ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (2 ^ m)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (QuantumInformation.bitsFinEquiv m)

/-- Multi-qubit register state $|X_n\rangle \in \mathrm{QubitSpace}(m)$ corresponding to
`encodeSignalState x d m n` under the canonical $(\mathbb{C}^2)^{\otimes m} \simeq \mathbb{C}^{2^m}$
isometry. -/
noncomputable def encodeQubitState (x : ℕ → ℂ) (d m n : ℕ) :
    QuantumInformation.QubitSpace m :=
  (qubitSpaceEquiv m).symm (encodeSignalState x d m n)

/-- Definitional unfolding of `encodeQubitState`. -/
lemma encodeQubitState_def (x : ℕ → ℂ) (d m n : ℕ) :
    encodeQubitState x d m n = (qubitSpaceEquiv m).symm (encodeSignalState x d m n) :=
  rfl

/-- For $2^m \ge d + 1$ and $\sum_{i=0}^{d-1} \|x_{n-i}\|^2 \le 1$, `encodeQubitState x d m n`
is a normalized state in `QuantumInformation.QubitSpace m`. -/
theorem isNormalizedState_encodeQubitState {x : ℕ → ℂ} {d m n : ℕ}
    (hm : d + 1 ≤ 2 ^ m) (hnorm : signalWindowNormSq x d n ≤ 1) :
    QuantumInformation.IsNormalizedState (encodeQubitState x d m n) :=
  (isNormalizedState_encodeSignalState hm hnorm).map_linearIsometryEquiv (qubitSpaceEquiv m).symm

/-- Exact unit-norm characterization on `QuantumInformation.QubitSpace m`: for $2^m \ge d + 1$,
`encodeQubitState x d m n` is normalized if and only if
$\sum_{i=0}^{d-1} \|x_{n-i}\|^2 \le 1$. -/
theorem isNormalizedState_encodeQubitState_iff {x : ℕ → ℂ} {d m n : ℕ}
    (hm : d + 1 ≤ 2 ^ m) :
    QuantumInformation.IsNormalizedState (encodeQubitState x d m n) ↔
      signalWindowNormSq x d n ≤ 1 := by
  rw [encodeQubitState_def, (qubitSpaceEquiv m).symm.isNormalizedState_iff,
    isNormalizedState_encodeSignalState_iff hm]

/-- Any unitary matrix $U \in U(\iota)$ preserves state normalization: if $\psi$ is a
normalized quantum state in $\mathbb{C}^{\iota}$, then $U \psi$ is also normalized. -/
theorem isNormalizedState_unitary_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) {ψ : EuclideanSpace ℂ ι}
    (hψ : QuantumInformation.IsNormalizedState ψ) :
    QuantumInformation.IsNormalizedState (WithLp.toLp 2 ((U : Matrix ι ι ℂ) *ᵥ ψ.ofLp)) := by
  rw [← Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  exact hψ.map_linearIsometryEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv U)

/-- Unconditional non-degenerate joint-hypothesis witness: for $M = 2$, $d = 3$, $m = 2$, $n = 5$,
and the oscillatory complex signal $x[k] = (1 + i)(-1)^k$, all window bounds, qubit-count
inequalities, unit-norm state conditions on both $\mathbb{C}^{2^m}$ and `QubitSpace m`, and
strictly nonzero tap amplitudes hold simultaneously. -/
theorem signalEncoding_nonvacuity_witness :
    let M : ℝ := 2
    let d : ℕ := 3
    let m : ℕ := 2
    let n : ℕ := 5
    let raw : ℕ → ℂ := fun k ↦ ((1 : ℝ) + Complex.I) * ((-1 : ℂ) ^ k)
    let x : ℕ → ℂ := fun k ↦ normalizeSignalSample M d (raw k)
    0 < M ∧
      1 ≤ d ∧
      Nat.clog 2 (d + 1) ≤ m ∧
      d - 1 ≤ n ∧
      (∀ i < d, ‖raw (n - i)‖ ≤ M) ∧
      signalWindowNormSq x d n ≤ 1 ∧
      QuantumInformation.IsNormalizedState (encodeSignalState x d m n) ∧
      QuantumInformation.IsNormalizedState (encodeQubitState x d m n) ∧
      (∀ j : Fin (2 ^ m), j.1 < d → (encodeSignalState x d m n).ofLp j ≠ 0) := by
  intro M d m n raw x
  have hM : 0 < M := by norm_num [M]
  have hd : 1 ≤ d := by omega
  have hm_pow : d + 1 ≤ 2 ^ m := by norm_num [d, m]
  have hm : Nat.clog 2 (d + 1) ≤ m := (qubitCount_sufficient d m).mpr hm_pow
  have hn : d - 1 ≤ n := by omega
  have h1i_ne : ((1 : ℂ) + Complex.I) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    norm_num at hre
  have h1i_norm : ‖(1 : ℂ) + Complex.I‖ ≤ M := by
    have hnsq : Complex.normSq ((1 : ℂ) + Complex.I) = 2 := by
      rw [Complex.normSq_apply]
      norm_num
    rw [Complex.norm_def, hnsq, Real.sqrt_le_iff]
    norm_num [M]
  have hbound : ∀ i < d, ‖raw (n - i)‖ ≤ M := by
    intro i _
    simp only [raw, Complex.ofReal_one, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one]
    exact h1i_norm
  have hwin : signalWindowNormSq x d n ≤ 1 :=
    windowNormSq_le_one_of_bound hM hd hbound
  have htap_ne : ∀ j : Fin (2 ^ m), j.1 < d → (encodeSignalState x d m n).ofLp j ≠ 0 := by
    intro j hj
    rw [encodeSignalState_apply_tap x d m n hj]
    simp only [x, raw, normalizeSignalSample_def, Complex.ofReal_one]
    refine div_ne_zero (mul_ne_zero h1i_ne (pow_ne_zero _ (by norm_num))) ?_
    have hden : 0 < M * Real.sqrt d := mul_pos hM (Real.sqrt_pos.mpr (by norm_num [d]))
    exact Complex.ofReal_ne_zero.mpr hden.ne'
  exact ⟨hM, hd, hm, hn, hbound, hwin,
    isNormalizedState_encodeSignalState hm_pow hwin,
    isNormalizedState_encodeQubitState hm_pow hwin,
    htap_ne⟩

end Papers.arxiv_2501_10166
