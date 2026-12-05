module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vignon Oussa, "Translation--Modulation
   Identities, Ergodic Log-Products and a Conditional Obstruction for Schwartz Functions",
   arXiv:2508.18529, https://arxiv.org/abs/2508.18529. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2508_18529.FourierReduction
public import Papers.arxiv_2508_18529.TorusLogIntegrability

import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Compact Rotation Model, Space Averages, and Birkhoff Bounds

This module connects the Fourier-side trigonometric polynomial `trigPoly c x` of Section 1 to the
compact monothetic torus dynamics of Section 2 via the diagonal generator matrix
$A = \mathrm{diag}(-2\pi i x_1, \dots, -2\pi i x_n)$:

- **Matrix-exponential representation (`\label{eq:p-A-representation}`)**: `diagGenerator x`
  and its exponential `expDiag x ξ = NormedSpace.exp ((ξ : ℂ) • diagGenerator x)` satisfy
  $p(\xi) = \langle e^{\xi A} c, \mathbf{1} \rangle$, and $u := e^{b A} = \mathrm{torusExpVec}
  (-b \cdot x) \in (S^1)^n$ generates the compact monothetic subgroup $H = \overline{\langle u
  \rangle}$.
- **Logarithmic observable `\label{eq:phi-def}` and space average `\label{eq:C-def}`**:
  $\varphi_\xi(h) := \log \lVert \langle e^{\xi A} h c, \mathbf{1} \rangle \rVert$ coincides with
  $\log \lVert \mathrm{torusLinearForm}\,(e^{\xi A} c)\, h \rVert$, is unconditionally integrable in
  $L^1(H, \mu)$, has $\mu$-null zero locus along nonvanishing progressions, and defines the
  space average $C(\xi) := \int_H \varphi_\xi(h)\, d\mu(h)$.
- **Orbit correspondence and Birkhoff limits (`\label{eq:Lyapunov}`)**: along the generator orbit
  $h_j = u^j$, $\log \lvert p(\xi + j b) \rvert = \varphi_\xi(T^j I)$. When $\varphi_\xi$ has no
  zeros on $H$, unique ergodicity yields $\lim_{m \to \infty} m^{-1} \log \lvert \widehat{f}
  (\xi + m b) \rvert = C(\xi)$; unconditionally, dominated convergence of lower truncations yields
  the forward upper bound and backward lower bound on $\Theta_{\widehat{f}}$, while Birkhoff's
  pointwise ergodic theorem gives $\mu$-a.e. convergence to $C(\xi)$ on `birkhoffConvSet`.

## Main declarations

* `Papers.«arxiv-2508.18529».diagGenerator`, `Papers.«arxiv-2508.18529».expDiag`,
  `Papers.«arxiv-2508.18529».onesVec`, `Papers.«arxiv-2508.18529».stdPairing`: matrix-exponential
  model objects $A$, $e^{\xi A}$, $\mathbf{1}$, and the pairing $\langle \cdot, \cdot \rangle$.
* `Papers.«arxiv-2508.18529».trigPoly_eq_stdPairing_expDiag`:
  $p(\xi) = \langle e^{\xi A} c, \mathbf{1} \rangle$.
* `Papers.«arxiv-2508.18529».rotationGenerator`, `Papers.«arxiv-2508.18529».rotatedCoeffVec`,
  `Papers.«arxiv-2508.18529».phiObservable`, `Papers.«arxiv-2508.18529».lyapunovExponent`:
  unitary generator $u = e^{b A}$, observable $\varphi_\xi$, and space average $C(\xi)$.
* `Papers.«arxiv-2508.18529».tendsto_average_log_norm_fourier_of_forall_ne_zero`: rigorous
  convergence `\label{eq:Lyapunov}` when $\varphi_\xi$ is zero-free (hence continuous) on $H$.
* `Papers.«arxiv-2508.18529».eventually_average_log_norm_fourier_add_lt`,
  `Papers.«arxiv-2508.18529».eventually_average_log_norm_fourier_sub_gt`,
  `Papers.«arxiv-2508.18529».birkhoffConvSet`,
  `Papers.«arxiv-2508.18529».haarProb_birkhoffConvSet_eq_one`: unconditional forward upper bound,
  backward lower bound, and full-measure Birkhoff convergence set.

## Source correspondence

* `hrt.tex` (`arXiv:2508.18529`, 2025-12-13 revision, Section 2,
  lines 109--193):
  - Diagonal matrix $A$, $c$, $\mathbf{1}$, and `\label{eq:p-A-representation}` (lines 111--126):
    `diagGenerator`, `expDiag`, `onesVec`, `stdPairing`, `trigPoly_eq_stdPairing_expDiag`.
  - Generator $u = e^{b A}$ and observable `\label{eq:phi-def}`, `\label{eq:C-def}` (lines
    128--181): `rotationGenerator`, `phiObservable`, `lyapunovExponent`,
    `phiObservable_zpow_gen`.
  - `\label{eq:Lyapunov}` (lines 183--193): `tendsto_average_log_norm_fourier_of_forall_ne_zero`,
    `eventually_average_log_norm_fourier_add_lt`, `eventually_average_log_norm_fourier_sub_gt`,
    `haarProb_birkhoffConvSet_eq_one`.

## Formalization notes

* Notice `\label{eq:Lyapunov}` requires continuity (for example no zeros on $H$) or Birkhoff
  typicality; see `LyapunovCounterexample.lean` for an explicit nonvanishing Liouville orbit
  with $C(\xi) = \log 2 > 0$ whose empirical averages diverge to $-\infty$ along a subsequence.
-/

@[expose] public section
noncomputable section

open Filter Set Function MeasureTheory
open scoped FourierTransform Matrix SchwartzMap Topology ENNReal

namespace Papers.arxiv_2508_18529

/-! ### Diagonal generator matrix, matrix exponential, and standard pairing -/

section MatrixModel

/-- The diagonal matrix $A = \mathrm{diag}(-2\pi i x_1, \dots, -2\pi i x_n)$ on $\mathbb{C}^n$.
-/
noncomputable def diagGenerator {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun k ↦ -2 * Real.pi * Complex.I * (x k : ℂ)

/-- Definitional formula for `diagGenerator`. -/
lemma diagGenerator_def {n : ℕ} (x : Fin n → ℝ) :
    diagGenerator x = Matrix.diagonal fun k ↦ -2 * Real.pi * Complex.I * (x k : ℂ) :=
  rfl

/-- Matrix exponential $e^{\xi A} = \exp(\xi A)$ for the diagonal generator $A$. -/
noncomputable def expDiag {n : ℕ} (x : Fin n → ℝ) (ξ : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  NormedSpace.exp ((ξ : ℂ) • diagGenerator x)

/-- Definitional formula for `expDiag`. -/
lemma expDiag_def {n : ℕ} (x : Fin n → ℝ) (ξ : ℝ) :
    expDiag x ξ = NormedSpace.exp ((ξ : ℂ) • diagGenerator x) :=
  rfl

/-- Explicit diagonal form of $e^{\xi A}$: its diagonal entries are $e^{-2\pi i x_k \xi}$. -/
theorem expDiag_eq_diagonal {n : ℕ} (x : Fin n → ℝ) (ξ : ℝ) :
    expDiag x ξ =
      Matrix.diagonal fun k ↦ Complex.exp (-2 * Real.pi * Complex.I * (x k : ℂ) * (ξ : ℂ)) := by
  rw [expDiag_def, diagGenerator_def, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  ext k
  rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ, Pi.smul_apply, smul_eq_mul]
  congr 1
  ring

/-- The all-ones vector $\mathbf{1} = (1, \dots, 1)^\top \in \mathbb{C}^n$. -/
def onesVec (n : ℕ) : Fin n → ℂ := fun _ ↦ 1

/-- Coordinatewise evaluation of `onesVec`. -/
@[simp, grind =]
lemma onesVec_apply (n : ℕ) (k : Fin n) : onesVec n k = 1 :=
  rfl

/-- Standard bilinear pairing $\langle v, w \rangle = \sum_{k=1}^n v_k w_k$ on $\mathbb{C}^n$. -/
def stdPairing {n : ℕ} (v w : Fin n → ℂ) : ℂ :=
  ∑ k, v k * w k

/-- Definitional formula for `stdPairing`. -/
lemma stdPairing_def {n : ℕ} (v w : Fin n → ℂ) :
    stdPairing v w = ∑ k, v k * w k :=
  rfl

/-- Pairing any vector $v \in \mathbb{C}^n$ against $\mathbf{1}$ sums its coordinates. -/
@[simp, grind =]
theorem stdPairing_onesVec {n : ℕ} (v : Fin n → ℂ) :
    stdPairing v (onesVec n) = ∑ k, v k := by
  simp [stdPairing_def]

/-- Matrix--pairing representation `\label{eq:p-A-representation}`:
$p(\xi) = \langle e^{\xi A} c, \mathbf{1} \rangle$. -/
theorem trigPoly_eq_stdPairing_expDiag {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) (ξ : ℝ) :
    trigPoly c x ξ = stdPairing ((expDiag x ξ).mulVec c) (onesVec n) := by
  rw [stdPairing_onesVec, expDiag_eq_diagonal, trigPoly_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mulVec_diagonal]
  ring

end MatrixModel

/-! ### Compact rotation generator, logarithmic observable, and space average -/

section RotationObservable

/-- The unitary torus generator $u := e^{b A} = \mathrm{diag}(e^{-2\pi i x_1 b}, \dots,
e^{-2\pi i x_n b}) \in (S^1)^n$. -/
noncomputable def rotationGenerator {n : ℕ} (x : Fin n → ℝ) (b : ℝ) : Fin n → Circle :=
  torusExpVec (-b • x)

/-- Definitional formula for `rotationGenerator`. -/
lemma rotationGenerator_def {n : ℕ} (x : Fin n → ℝ) (b : ℝ) :
    rotationGenerator x b = torusExpVec (-b • x) :=
  rfl

/-- Coordinatewise complex value of `rotationGenerator x b`: $u_k = e^{-2\pi i x_k b}$. -/
@[simp, grind =]
theorem coe_rotationGenerator_apply {n : ℕ} (x : Fin n → ℝ) (b : ℝ) (k : Fin n) :
    ((rotationGenerator x b k : Circle) : ℂ) =
      Complex.exp (-2 * Real.pi * Complex.I * (x k : ℂ) * (b : ℂ)) := by
  rw [rotationGenerator_def, torusExpVec_apply, Circle.coe_exp, Pi.smul_apply, smul_eq_mul]
  congr 1
  push_cast
  ring

/-- The diagonal matrix with entries `rotationGenerator x b` equals the matrix exponential
`expDiag x b`. -/
theorem diagonal_rotationGenerator_eq_expDiag {n : ℕ} (x : Fin n → ℝ) (b : ℝ) :
    Matrix.diagonal (fun k ↦ ((rotationGenerator x b k : Circle) : ℂ)) = expDiag x b := by
  rw [expDiag_eq_diagonal]
  congr 1
  ext k
  exact coe_rotationGenerator_apply x b k

/-- The frequency-shifted coefficient vector $e^{\xi A} c \in \mathbb{C}^n$. -/
noncomputable def rotatedCoeffVec {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) (ξ : ℝ) :
    Fin n → ℂ :=
  (expDiag x ξ).mulVec c

/-- Definitional formula for `rotatedCoeffVec`. -/
lemma rotatedCoeffVec_def {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) (ξ : ℝ) :
    rotatedCoeffVec c x ξ = (expDiag x ξ).mulVec c :=
  rfl

/-- Coordinatewise formula for $e^{\xi A} c$: $(e^{\xi A} c)_k = c_k e^{-2\pi i x_k \xi}$. -/
@[simp, grind =]
theorem rotatedCoeffVec_apply {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) (ξ : ℝ) (k : Fin n) :
    rotatedCoeffVec c x ξ k =
      c k * Complex.exp (-2 * Real.pi * Complex.I * (x k : ℂ) * (ξ : ℂ)) := by
  rw [rotatedCoeffVec_def, expDiag_eq_diagonal, Matrix.mulVec_diagonal, mul_comm]

/-- Diagonal action of $h \in (S^1)^n$ on a vector $c \in \mathbb{C}^n$. -/
def circleActVec {n : ℕ} (h : Fin n → Circle) (c : Fin n → ℂ) : Fin n → ℂ :=
  fun k ↦ (h k : ℂ) * c k

/-- Coordinatewise formula for `circleActVec`. -/
@[simp, grind =]
lemma circleActVec_apply {n : ℕ} (h : Fin n → Circle) (c : Fin n → ℂ) (k : Fin n) :
    circleActVec h c k = (h k : ℂ) * c k :=
  rfl

/-- Identity connecting $\langle e^{\xi A} h c, \mathbf{1} \rangle$ to the trigonometric linear
form `torusLinearForm (rotatedCoeffVec c x ξ) h`. -/
theorem stdPairing_expDiag_circleActVec {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) (ξ : ℝ)
    (h : Fin n → Circle) :
    stdPairing ((expDiag x ξ).mulVec (circleActVec h c)) (onesVec n) =
      torusLinearForm (rotatedCoeffVec c x ξ) h := by
  rw [stdPairing_onesVec, expDiag_eq_diagonal, torusLinearForm_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mulVec_diagonal, circleActVec_apply, rotatedCoeffVec_apply]
  ring

/-- The logarithmic observable `\label{eq:phi-def}` on $H = \overline{\langle u \rangle}$:
$\varphi_\xi(h) := \log \lVert \langle e^{\xi A} h c, \mathbf{1} \rangle \rVert$. -/
noncomputable def phiObservable {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) (b ξ : ℝ)
    (h : TauCeti.closedZpowers (rotationGenerator x b)) : ℝ :=
  Real.log ‖stdPairing ((expDiag x ξ).mulVec (circleActVec h.1 c)) (onesVec n)‖

/-- Definitional formula for `phiObservable`. -/
lemma phiObservable_def {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) (b ξ : ℝ)
    (h : TauCeti.closedZpowers (rotationGenerator x b)) :
    phiObservable c x b ξ h =
      Real.log ‖stdPairing ((expDiag x ξ).mulVec (circleActVec h.1 c)) (onesVec n)‖ :=
  rfl

/-- Reduction of `phiObservable c x b ξ` to `torusLinearForm (rotatedCoeffVec c x ξ)`. -/
@[simp, grind =]
theorem phiObservable_eq_torusLinearForm {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) (b ξ : ℝ)
    (h : TauCeti.closedZpowers (rotationGenerator x b)) :
    phiObservable c x b ξ h = Real.log ‖torusLinearForm (rotatedCoeffVec c x ξ) h.1‖ := by
  rw [phiObservable_def, stdPairing_expDiag_circleActVec]

/-- Unconditional $L^1(H, \mu)$ integrability of $\varphi_\xi$. -/
theorem integrable_phiObservable {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) (b ξ : ℝ) :
    Integrable (phiObservable c x b ξ)
      (TauCeti.haarProb (TauCeti.closedZpowers (rotationGenerator x b))) := by
  have hfun : phiObservable c x b ξ =
      fun h : TauCeti.closedZpowers (rotationGenerator x b) ↦
        Real.log ‖torusLinearForm (rotatedCoeffVec c x ξ) h.1‖ :=
    funext fun h ↦ phiObservable_eq_torusLinearForm c x b ξ h
  rw [hfun, rotationGenerator_def]
  exact integrable_log_norm_torusLinearForm (rotatedCoeffVec c x ξ) (-b • x)

/-- The space average `\label{eq:C-def}`:
$C(\xi) := \int_H \varphi_\xi(h)\, d\mu(h) = \int_H \log \lvert \langle e^{\xi A} h c, \mathbf{1}
\rangle \rvert\, d\mu(h)$. -/
noncomputable def lyapunovExponent {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) (b ξ : ℝ) : ℝ :=
  ∫ h, phiObservable c x b ξ h
    ∂TauCeti.haarProb (TauCeti.closedZpowers (rotationGenerator x b))

/-- Definitional formula for `lyapunovExponent`. -/
lemma lyapunovExponent_def {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) (b ξ : ℝ) :
    lyapunovExponent c x b ξ =
      ∫ h, phiObservable c x b ξ h
        ∂TauCeti.haarProb (TauCeti.closedZpowers (rotationGenerator x b)) :=
  rfl

/-- Integral representation of `lyapunovExponent` in terms of `torusLinearForm`. -/
theorem lyapunovExponent_eq_torusLinearForm {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) (b ξ : ℝ) :
    lyapunovExponent c x b ξ =
      ∫ h : TauCeti.closedZpowers (rotationGenerator x b),
        Real.log ‖torusLinearForm (rotatedCoeffVec c x ξ) h.1‖
        ∂TauCeti.haarProb (TauCeti.closedZpowers (rotationGenerator x b)) := by
  rw [lyapunovExponent_def]
  simp only [phiObservable_eq_torusLinearForm]

/-- Orbit evaluation connecting `torusLinearForm (rotatedCoeffVec c x ξ)` at `(e^{\tau A}) u^j` to
`trigPoly c x (ξ + τ + j * b)`. -/
theorem torusLinearForm_rotatedCoeffVec_torusExpVec_mul_zpow {n : ℕ} (c : Fin n → ℂ)
    (x : Fin n → ℝ) (b ξ τ : ℝ) (j : ℤ) :
    torusLinearForm (rotatedCoeffVec c x ξ)
        (torusExpVec (-τ • x) * (rotationGenerator x b) ^ j) =
      trigPoly c x (ξ + τ + (j : ℝ) * b) := by
  rw [torusLinearForm_def, trigPoly_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [rotatedCoeffVec_apply, Pi.mul_apply, Pi.pow_apply, Circle.coe_mul, Circle.coe_zpow,
    torusExpVec_apply, Circle.coe_exp, coe_rotationGenerator_apply, ← Complex.exp_int_mul]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_assoc, ← Complex.exp_add, mul_assoc, ← Complex.exp_add]
  congr 1
  congr 1
  push_cast
  ring

/-- Along the generator orbit $h_j = u^j$, $\langle e^{\xi A} u^j c, \mathbf{1} \rangle =
p(\xi + j b)$. -/
theorem torusLinearForm_rotatedCoeffVec_zpow {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ)
    (b ξ : ℝ) (j : ℤ) :
    torusLinearForm (rotatedCoeffVec c x ξ) ((rotationGenerator x b) ^ j) =
      trigPoly c x (ξ + (j : ℝ) * b) := by
  simpa using torusLinearForm_rotatedCoeffVec_torusExpVec_mul_zpow c x b ξ 0 j

/-- Along the orbit $h_j = u^j$ ($j \in \mathbb{Z}$), $\varphi_\xi(u^j) = \log \lvert p(\xi + j b)
\rvert$. -/
theorem phiObservable_zpow_gen {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ)
    (b ξ : ℝ) (j : ℤ) :
    phiObservable c x b ξ
        ((⟨rotationGenerator x b, TauCeti.mem_closedZpowers _⟩ :
          TauCeti.closedZpowers (rotationGenerator x b)) ^ j) =
      Real.log ‖trigPoly c x (ξ + (j : ℝ) * b)‖ := by
  rw [phiObservable_eq_torusLinearForm]
  have hval : (((⟨rotationGenerator x b, TauCeti.mem_closedZpowers _⟩ :
      TauCeti.closedZpowers (rotationGenerator x b)) ^ j :
      TauCeti.closedZpowers (rotationGenerator x b)) : Fin n → Circle) =
      (rotationGenerator x b) ^ j := by
    simp
  rw [hval, torusLinearForm_rotatedCoeffVec_zpow]

/-- Forward rotation iterates at the identity evaluate to $\varphi_\xi(T^k I) = \log \lvert
p(\xi + k b) \rvert$. -/
theorem phiObservable_iterate_monotheticRotation_one {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ)
    (b ξ : ℝ) (k : ℕ) :
    phiObservable c x b ξ ((monotheticRotation (rotationGenerator x b))^[k] 1) =
      Real.log ‖trigPoly c x (ξ + (k : ℝ) * b)‖ := by
  rw [monotheticRotation_iterate_apply, mul_one, ← zpow_natCast]
  exact phiObservable_zpow_gen c x b ξ (k : ℤ)

/-- Backward rotation iterates at the identity evaluate to $\varphi_\xi(T^{-k} I) = \log \lvert
p(\xi - k b) \rvert$. -/
theorem phiObservable_iterate_monotheticInvRotation_one {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ)
    (b ξ : ℝ) (k : ℕ) :
    phiObservable c x b ξ ((monotheticInvRotation (rotationGenerator x b))^[k] 1) =
      Real.log ‖trigPoly c x (ξ - (k : ℝ) * b)‖ := by
  rw [monotheticInvRotation_iterate_apply, mul_one, ← zpow_natCast, ← zpow_neg]
  simpa [sub_eq_add_neg, neg_mul] using phiObservable_zpow_gen c x b ξ (-(k : ℤ))

/-- Whenever $p(\xi + j b) \neq 0$ for all $j \in \mathbb{Z}$, the zero locus of
$\langle e^{\xi A} h c, \mathbf{1} \rangle$ in $H$ has `TauCeti.haarProb` measure zero. -/
theorem haarProb_zeroSet_phiObservable_eq_zero {n : ℕ} {c : Fin n → ℂ} {x : Fin n → ℝ}
    {b ξ : ℝ} (hnz : ∀ j : ℤ, trigPoly c x (ξ + (j : ℝ) * b) ≠ 0) :
    TauCeti.haarProb (TauCeti.closedZpowers (rotationGenerator x b))
      {h | torusLinearForm (rotatedCoeffVec c x ξ) h.1 = 0} = 0 := by
  rw [rotationGenerator_def]
  refine haarProb_setOf_torusLinearForm_eq_zero_of_forall_zpow_ne_zero fun j ↦ ?_
  rw [← rotationGenerator_def, torusLinearForm_rotatedCoeffVec_zpow]
  exact hnz j

end RotationObservable

/-! ### Continuous Lyapunov limit, unconditional Birkhoff bounds, and a.e. Birkhoff set -/

section BirkhoffAndLyapunov

/-- **Continuous case of `\label{eq:Lyapunov}`**: when $\langle e^{\xi A} h c, \mathbf{1} \rangle$
never vanishes on $H$, $\varphi_\xi$ is continuous on $H$, so unique ergodicity gives
$\lim_{m \to \infty} m^{-1} \log \lvert \widehat{f}(\xi + m b) \rvert = C(\xi)$ for every
$\xi \in \Theta_{\widehat{f}}$. -/
theorem tendsto_average_log_norm_fourier_of_forall_ne_zero {n : ℕ} {c : Fin n → ℂ}
    {x : Fin n → ℝ} {b : ℝ} {f : 𝓢(ℝ, ℂ)}
    (hTM : ∑ k, c k • f.compSubConstCLM ℂ (x k) = modulateCLM b f) {ξ : ℝ}
    (hξ : ξ ∈ nonvanishingProgSet b f)
    (hne : ∀ h : TauCeti.closedZpowers (rotationGenerator x b),
      torusLinearForm (rotatedCoeffVec c x ξ) h.1 ≠ 0) :
    Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * Real.log ‖𝓕 f (ξ + (m : ℝ) * b)‖) atTop
      (𝓝 (lyapunovExponent c x b ξ)) := by
  let u := rotationGenerator x b
  let φC : C(TauCeti.closedZpowers u, ℝ) :=
    { toFun := phiObservable c x b ξ
      continuous_toFun := by
        have hcont : Continuous (fun h : TauCeti.closedZpowers u ↦
            ‖torusLinearForm (rotatedCoeffVec c x ξ) h.1‖) :=
          ((continuous_torusLinearForm (rotatedCoeffVec c x ξ)).comp continuous_subtype_val).norm
        have hne' : ∀ h : TauCeti.closedZpowers u,
            ‖torusLinearForm (rotatedCoeffVec c x ξ) h.1‖ ≠ 0 :=
          fun h ↦ norm_ne_zero_iff.mpr (hne h)
        have hfun : phiObservable c x b ξ =
            fun h : TauCeti.closedZpowers u ↦
              Real.log ‖torusLinearForm (rotatedCoeffVec c x ξ) h.1‖ :=
          funext fun h ↦ phiObservable_eq_torusLinearForm c x b ξ h
        rw [hfun]
        exact hcont.log hne' }
  have hBirkhoff : Tendsto (fun m : ℕ ↦ birkhoffAverage ℝ (monotheticRotation u) φC m 1) atTop
      (𝓝 (lyapunovExponent c x b ξ)) := by
    simpa [lyapunovExponent_def, φC] using
      (tendstoUniformly_birkhoffAverage_monotheticRotation u φC).tendsto_at 1
  have htail : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * Real.log ‖𝓕 f ξ‖) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
      (Real.log ‖𝓕 f ξ‖)
  have hsum : Tendsto (fun m : ℕ ↦
      birkhoffAverage ℝ (monotheticRotation u) φC m 1 + (m : ℝ)⁻¹ * Real.log ‖𝓕 f ξ‖)
      atTop (𝓝 (lyapunovExponent c x b ξ + 0)) := hBirkhoff.add htail
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [average_log_norm_fourier_add_nat_mul hTM hξ hm]
  congr 1
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, φC, ContinuousMap.coe_mk]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact phiObservable_iterate_monotheticRotation_one c x b ξ j

/-- **Unconditional forward logarithmic upper bound**: for any Schwartz solution of
`\label{eq:TM-identity}`, $\xi \in \Theta_{\widehat{f}}$, and $\varepsilon > 0$, eventually
$m^{-1} \log \lvert \widehat{f}(\xi + m b) \rvert < C(\xi) + \varepsilon$. -/
theorem eventually_average_log_norm_fourier_add_lt {n : ℕ} {c : Fin n → ℂ} {x : Fin n → ℝ}
    {b : ℝ} {f : 𝓢(ℝ, ℂ)} (hTM : ∑ k, c k • f.compSubConstCLM ℂ (x k) = modulateCLM b f)
    {ξ : ℝ} (hξ : ξ ∈ nonvanishingProgSet b f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      (m : ℝ)⁻¹ * Real.log ‖𝓕 f (ξ + (m : ℝ) * b)‖ < lyapunovExponent c x b ξ + ε := by
  have hnz : ∀ j : ℤ, trigPoly c x (ξ + (j : ℝ) * b) ≠ 0 :=
    fun j ↦ trigPoly_ne_zero_of_mem_nonvanishingProgSet hTM hξ j
  have hnull : TauCeti.haarProb (TauCeti.closedZpowers (torusExpVec (-b • x)))
      {h | torusLinearForm (rotatedCoeffVec c x ξ) h.1 = 0} = 0 := by
    rw [← rotationGenerator_def]
    exact haarProb_zeroSet_phiObservable_eq_zero hnz
  have horb : ∀ j : ℕ, torusLinearForm (rotatedCoeffVec c x ξ)
      (((monotheticRotation (torusExpVec (-b • x)))^[j] 1).1) ≠ 0 := by
    intro j
    rw [← rotationGenerator_def, monotheticRotation_iterate_apply, mul_one,
      show (((⟨rotationGenerator x b, TauCeti.mem_closedZpowers _⟩ :
        TauCeti.closedZpowers (rotationGenerator x b)) ^ j :
        TauCeti.closedZpowers (rotationGenerator x b)) : Fin n → Circle) =
        (rotationGenerator x b) ^ (j : ℤ) by simp,
      torusLinearForm_rotatedCoeffVec_zpow]
    exact hnz (j : ℤ)
  have hBirk := eventually_birkhoffAverage_log_norm_torusLinearForm_lt (h₀ := (1 :
    TauCeti.closedZpowers (torusExpVec (-b • x)))) hnull horb (by positivity : 0 < ε / 2)
  have htail : ∀ᶠ m : ℕ in atTop, (m : ℝ)⁻¹ * Real.log ‖𝓕 f ξ‖ < ε / 2 := by
    have hlim : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * Real.log ‖𝓕 f ξ‖) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
        (Real.log ‖𝓕 f ξ‖)
    exact hlim.eventually (gt_mem_nhds (by linarith))
  filter_upwards [eventually_ge_atTop 1, hBirk, htail] with m hm hBm htm
  rw [average_log_norm_fourier_add_nat_mul hTM hξ hm]
  have hsum_eq : (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, Real.log ‖trigPoly c x (ξ + (j : ℝ) * b)‖ =
      birkhoffAverage ℝ (monotheticRotation (torusExpVec (-b • x)))
        (fun h ↦ Real.log ‖torusLinearForm (rotatedCoeffVec c x ξ) h.1‖) m 1 := by
    rw [← rotationGenerator_def]
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hphi := phiObservable_iterate_monotheticRotation_one c x b ξ j
    rw [phiObservable_eq_torusLinearForm] at hphi
    exact hphi.symm
  rw [hsum_eq]
  have hlyap : (∫ h : TauCeti.closedZpowers (torusExpVec (-b • x)),
      Real.log ‖torusLinearForm (rotatedCoeffVec c x ξ) h.1‖
      ∂TauCeti.haarProb (TauCeti.closedZpowers (torusExpVec (-b • x)))) =
      lyapunovExponent c x b ξ := by
    rw [← rotationGenerator_def, lyapunovExponent_eq_torusLinearForm]
  linarith [hBm, hlyap]

/-- **Unconditional backward logarithmic lower bound**: for any Schwartz solution of
`\label{eq:TM-identity}`, $\xi \in \Theta_{\widehat{f}}$, and $\varepsilon > 0$, eventually
$-C(\xi) - \varepsilon < m^{-1} \log \lvert \widehat{f}(\xi - m b) \rvert$. -/
theorem eventually_average_log_norm_fourier_sub_gt {n : ℕ} {c : Fin n → ℂ} {x : Fin n → ℝ}
    {b : ℝ} {f : 𝓢(ℝ, ℂ)} (hTM : ∑ k, c k • f.compSubConstCLM ℂ (x k) = modulateCLM b f)
    {ξ : ℝ} (hξ : ξ ∈ nonvanishingProgSet b f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      -lyapunovExponent c x b ξ - ε < (m : ℝ)⁻¹ * Real.log ‖𝓕 f (ξ - (m : ℝ) * b)‖ := by
  have hnz : ∀ j : ℤ, trigPoly c x (ξ + (j : ℝ) * b) ≠ 0 :=
    fun j ↦ trigPoly_ne_zero_of_mem_nonvanishingProgSet hTM hξ j
  have hnull : TauCeti.haarProb (TauCeti.closedZpowers (torusExpVec (-b • x)))
      {h | torusLinearForm (rotatedCoeffVec c x ξ) h.1 = 0} = 0 := by
    rw [← rotationGenerator_def]
    exact haarProb_zeroSet_phiObservable_eq_zero hnz
  let h₁ : TauCeti.closedZpowers (torusExpVec (-b • x)) :=
    (⟨torusExpVec (-b • x), TauCeti.mem_closedZpowers _⟩ :
      TauCeti.closedZpowers (torusExpVec (-b • x)))⁻¹
  have hstep_fn : ∀ j : ℕ, (monotheticInvRotation (torusExpVec (-b • x)))^[j] h₁ =
      (monotheticInvRotation (torusExpVec (-b • x)))^[j + 1] 1 := fun j ↦ by
    rw [Function.iterate_succ_apply]
    simp [h₁]
  have horb : ∀ j : ℕ, torusLinearForm (rotatedCoeffVec c x ξ)
      (((monotheticInvRotation (torusExpVec (-b • x)))^[j] h₁).1) ≠ 0 := by
    intro j
    rw [hstep_fn j, ← rotationGenerator_def, monotheticInvRotation_iterate_apply, mul_one,
      show ((((⟨rotationGenerator x b, TauCeti.mem_closedZpowers _⟩ :
        TauCeti.closedZpowers (rotationGenerator x b)) ^ (j + 1))⁻¹ :
        TauCeti.closedZpowers (rotationGenerator x b)) : Fin n → Circle) =
        (rotationGenerator x b) ^ (-((j + 1 : ℕ) : ℤ)) by
        simp [← zpow_natCast, ← zpow_neg],
      torusLinearForm_rotatedCoeffVec_zpow]
    exact hnz (-((j + 1 : ℕ) : ℤ))
  have hBirk := eventually_birkhoffAverage_invRotation_log_norm_torusLinearForm_lt
    (h₀ := h₁) hnull horb (by positivity : 0 < ε / 2)
  have htail : ∀ᶠ m : ℕ in atTop, -(ε / 2) < (m : ℝ)⁻¹ * Real.log ‖𝓕 f ξ‖ := by
    have hlim : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * Real.log ‖𝓕 f ξ‖) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
        (Real.log ‖𝓕 f ξ‖)
    exact hlim.eventually (lt_mem_nhds (by linarith))
  filter_upwards [eventually_ge_atTop 1, hBirk, htail] with m hm hBm htm
  rw [average_log_norm_fourier_sub_nat_mul hTM hξ hm]
  have hsum_eq : (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m,
        Real.log ‖trigPoly c x (ξ - ((j + 1 : ℕ) : ℝ) * b)‖ =
      birkhoffAverage ℝ (monotheticInvRotation (torusExpVec (-b • x)))
        (fun h ↦ Real.log ‖torusLinearForm (rotatedCoeffVec c x ξ) h.1‖) m h₁ := by
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hphi := phiObservable_iterate_monotheticInvRotation_one c x b ξ (j + 1)
    rw [phiObservable_eq_torusLinearForm, rotationGenerator_def, ← hstep_fn j] at hphi
    exact hphi.symm
  rw [hsum_eq]
  have hlyap : (∫ h : TauCeti.closedZpowers (torusExpVec (-b • x)),
      Real.log ‖torusLinearForm (rotatedCoeffVec c x ξ) h.1‖
      ∂TauCeti.haarProb (TauCeti.closedZpowers (torusExpVec (-b • x)))) =
      lyapunovExponent c x b ξ := by
    rw [← rotationGenerator_def, lyapunovExponent_eq_torusLinearForm]
  linarith [hBm, hlyap]

/-- The set of points $h \in H$ whose forward Birkhoff averages of $\varphi_\xi$ converge to
$C(\xi)$. -/
def birkhoffConvSet {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) (b ξ : ℝ) :
    Set (TauCeti.closedZpowers (rotationGenerator x b)) :=
  {h | Tendsto
    (fun N : ℕ ↦ birkhoffAverage ℝ (monotheticRotation (rotationGenerator x b))
      (phiObservable c x b ξ) N h)
    atTop (𝓝 (lyapunovExponent c x b ξ))}

/-- Membership characterization for `birkhoffConvSet`. -/
@[simp, grind =]
lemma mem_birkhoffConvSet_iff {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ) (b ξ : ℝ)
    (h : TauCeti.closedZpowers (rotationGenerator x b)) :
    h ∈ birkhoffConvSet c x b ξ ↔
      Tendsto
        (fun N : ℕ ↦ birkhoffAverage ℝ (monotheticRotation (rotationGenerator x b))
          (phiObservable c x b ξ) N h)
        atTop (𝓝 (lyapunovExponent c x b ξ)) :=
  Iff.rfl

private lemma measurableSet_birkhoffConvSet {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ)
    (b ξ : ℝ) : MeasurableSet (birkhoffConvSet c x b ξ) := by
  have hphi : Measurable (phiObservable c x b ξ) := by
    have hfn : phiObservable c x b ξ =
        fun h : TauCeti.closedZpowers (rotationGenerator x b) ↦
          Real.log ‖torusLinearForm (rotatedCoeffVec c x ξ) h.1‖ :=
      funext fun h ↦ phiObservable_eq_torusLinearForm c x b ξ h
    rw [hfn]
    exact Real.measurable_log.comp
      ((continuous_torusLinearForm (rotatedCoeffVec c x ξ)).comp
        continuous_subtype_val).norm.measurable
  have havg : ∀ N : ℕ, Measurable (fun h : TauCeti.closedZpowers (rotationGenerator x b) ↦
      birkhoffAverage ℝ (monotheticRotation (rotationGenerator x b))
        (phiObservable c x b ξ) N h) := fun N ↦ by
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
    exact measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
      hphi.comp ((continuous_monotheticRotation (rotationGenerator x b)).measurable.iterate j))
  exact measurableSet_tendsto (𝓝 (lyapunovExponent c x b ξ)) havg

/-- By Birkhoff's pointwise ergodic theorem and $L^1(H, \mu)$ integrability of $\varphi_\xi$,
`birkhoffConvSet c x b ξ` has full Haar probability measure `1`. -/
theorem haarProb_birkhoffConvSet_eq_one {n : ℕ} (c : Fin n → ℂ) (x : Fin n → ℝ)
    (b ξ : ℝ) :
    TauCeti.haarProb (TauCeti.closedZpowers (rotationGenerator x b))
      (birkhoffConvSet c x b ξ) = 1 := by
  have hae := ae_tendsto_birkhoffAverage_log_norm_torusLinearForm (rotatedCoeffVec c x ξ) (-b • x)
  have hphi : (fun h : TauCeti.closedZpowers (rotationGenerator x b) ↦
      Real.log ‖torusLinearForm (rotatedCoeffVec c x ξ) h.1‖) = phiObservable c x b ξ :=
    funext fun h ↦ (phiObservable_eq_torusLinearForm c x b ξ h).symm
  have hlyap : (∫ h : TauCeti.closedZpowers (rotationGenerator x b),
      Real.log ‖torusLinearForm (rotatedCoeffVec c x ξ) h.1‖
      ∂TauCeti.haarProb (TauCeti.closedZpowers (rotationGenerator x b))) =
      lyapunovExponent c x b ξ :=
    (lyapunovExponent_eq_torusLinearForm c x b ξ).symm
  have hae' : ∀ᵐ h ∂TauCeti.haarProb (TauCeti.closedZpowers (rotationGenerator x b)),
      h ∈ birkhoffConvSet c x b ξ := by
    rw [← rotationGenerator_def] at hae
    filter_upwards [hae] with h hh
    change Tendsto _ atTop _
    rwa [← hphi, ← hlyap]
  exact (mem_ae_iff_prob_eq_one (measurableSet_birkhoffConvSet c x b ξ)).mp hae'

end BirkhoffAndLyapunov

end Papers.arxiv_2508_18529

end
