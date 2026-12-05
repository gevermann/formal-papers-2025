module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiuhua Hu, Daniel Appelö, and Yingda Cheng,
   "Arbitrary High Order Low-rank Completely Positive and Trace Preserving (CPTP) Schemes for
   Lindblad Equations with Time-dependent Hamiltonian", arXiv:2511.12012 (v1),
   https://arxiv.org/abs/2511.12012. Original paper copyright (c) 2025 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/; legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2511_12012.SingleQubitDecay

/-!
# Single-Qubit Decay-Plus-Dephasing Amplification Matrices and Stability Analysis

This module formalizes Section 3.2 of Hu, Appelö, and Cheng (`arXiv:2511.12012v1`), deriving the
exact $4 \times 4$ vectorized amplification matrices and spectral stability conditions for first-
through fourth-order Nested Picard Iterative (NPI) schemes on the single-qubit decay-plus-dephasing
test equation with $H = \omega |1\rangle\langle 1|$, $L_1 = T_1^{-1/2} |0\rangle\langle 1|$, and
$L_2 = T_2^{-1/2} |1\rangle\langle 1|$ ($T_1, T_2 > 0$).

## Main declarations

- `qubitDephaseOp`, `qubitDephaseOp_def`, `decayDephaseAlphaJ`, `decayDephaseAlphaJ_def`,
  `re_mul_decayDephaseAlphaJ_nonpos`, `krausJumpMap_qubitDecayDephase_eq_qubitRateJumps`,
  `effectiveGenerator_qubitDecayDephase`, `superopMatrix_qubitDecayDephase_continuous`,
  `charpoly_superopMatrix_qubitDecayDephase_continuous`,
  `mem_roots_charpoly_qubitDecayDephase_continuous_iff`,
  `re_nonpos_of_mem_roots_qubitDecayDephase_continuous`
- `dephaseOrder1Superop`, `superopMatrix_dephaseOrder1`, `dephaseOrder1_stable_iff`,
  `dephaseOrder1_implicit_unconditionally_stable`
- `dephaseOrder2Superop`, `superopMatrix_dephaseOrder2`, `dephaseOrder2_stable_iff`,
  `dephaseOrder2_fullyImplicit_unconditionally_stable`,
  `not_dephaseOrder2_mixed_unconditionally_stable`
- `dephaseOrder3Superop`, `dephaseOrder3Y`, `superopMatrix_dephaseOrder3`,
  `dephaseOrder3_stable_iff`
- `dephaseOrder4Superop`, `dephaseOrder4X`, `dephaseOrder4Y`, `superopMatrix_dephaseOrder4`,
  `dephaseOrder4_stable_iff`, `not_fourthOrderDephasing_unsq_implies_stable`

## Source correspondence

Cites `KrausKing_NestedPicardIteration.tex`:
- Section 3.2 (lines 382–534): `qubitDephaseOp`, `decayDephaseAlphaJ`,
  `krausJumpMap_qubitDecayDephase_eq_qubitRateJumps`, `effectiveGenerator_qubitDecayDephase`,
  `superopMatrix_qubitDecayDephase_continuous`,
  `charpoly_superopMatrix_qubitDecayDephase_continuous`,
  `mem_roots_charpoly_qubitDecayDephase_continuous_iff`,
  `re_nonpos_of_mem_roots_qubitDecayDephase_continuous`, `superopMatrix_dephaseOrder1`,
  `dephaseOrder1_stable_iff`, `dephaseOrder1_implicit_unconditionally_stable`,
  `not_exists_dephaseOrder1_implicit_unstable`, `superopMatrix_dephaseOrder2`,
  `dephaseOrder2_stable_iff`, `dephaseOrder2_fullyImplicit_unconditionally_stable`,
  `not_dephaseOrder2_mixed_unconditionally_stable`, `superopMatrix_dephaseOrder3`,
  `dephaseOrder3_stable_iff`, `dephaseOrder4X`, `dephaseOrder4Y`, `superopMatrix_dephaseOrder4`,
  `dephaseOrder4_stable_iff`, and `not_fourthOrderDephasing_unsq_implies_stable`.

## Formalization notes

- Section 3.2 (line 414): right after deriving the first-order decay-plus-dephasing stability
  inequality $|\alpha_{i,1}| \le \sqrt{T_2 / (\Delta t + T_2)}$, the text asserts
  *"In particular, the implicit scheme is no longer unconditionally stable."* In fact, for the
  implicit scheme ($i = 1$),
  $|\alpha_{1,1}|^{-2} = (1 + \frac{\Delta t}{2T_1} + \frac{\Delta t}{2T_2})^2 + (\omega \Delta t)^2
  \ge 1 + \frac{\Delta t}{T_2} = \frac{\Delta t + T_2}{T_2}$ for all $\Delta t \ge 0$,
  $\omega \in \mathbb{R}$, and $T_1, T_2 > 0$, so `dephaseOrder1_implicit_unconditionally_stable`
  (and its explicit negation `not_exists_dephaseOrder1_implicit_unstable`) holds unconditionally.
  Likewise, the fully implicit second-order midpoint scheme ($i = j = l = 1$) is unconditionally
  stable (`dephaseOrder2_fullyImplicit_unconditionally_stable`), whereas mixed implicit-outer /
  explicit-inner schemes such as $(i, j, l) = (1, 0, 0)$ can fail unconditional stability due to
  explicit inner predictor amplification (`not_dephaseOrder2_mixed_unconditionally_stable`).
- Section 3.2 (line 531): the displayed fourth-order stability inequality writes
  $\left|\delta_{i,1}^2 + \frac{\Delta t}{24 T_2^2} Y^{(4)}\right| \le 1$ with unbarred complex
  square $\delta_{i,1}^2$ instead of the modulus squared $|\delta_{i,1}|^2$ appearing in the
  $(4,4)$ diagonal entry of the fourth-order amplification matrix on line 487. Theorem
  `dephaseOrder4_stable_iff` establishes the exact spectral condition
  $\left||\delta_{i,1}|^2 + \frac{\Delta t}{24 T_2^2} Y^{(4)}\right| \le 1$, and
  `not_fourthOrderDephasing_unsq_implies_stable` exhibits a concrete parameter witness where
  $|\delta_{0,1}^2 + \frac{\Delta t}{24 T_2^2} Y^{(4)}| \le 1$ holds while the amplification matrix
  has spectral radius $> 1$.
-/

@[expose] public section

noncomputable section

open Matrix Polynomial
open scoped Matrix ComplexConjugate

namespace Papers.arxiv_2511_12012

section SingleQubitDecayDephase

/-- Single-qubit dephasing jump operator $L_2 = \frac{1}{\sqrt{T_2}} \begin{pmatrix} 0 & 0 \\ 0 & 1
\end{pmatrix}$. -/
def qubitDephaseOp (T₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / Real.sqrt T₂ : ℝ) : ℂ) • Matrix.of ![![0, 0], ![0, 1]]

theorem qubitDephaseOp_def (T₂ : ℝ) :
    qubitDephaseOp T₂ = ((1 / Real.sqrt T₂ : ℝ) : ℂ) • Matrix.of ![![0, 0], ![0, 1]] := rfl

/-- Effective eigenvalue $\alpha_J = -\omega \mathrm{i} - \frac{1}{2T_1} - \frac{1}{2T_2}$ in
Section 3.2. -/
def decayDephaseAlphaJ (ω T₁ T₂ : ℝ) : ℂ :=
  -(ω : ℂ) * Complex.I - ((1 / (2 * T₁) : ℝ) : ℂ) - ((1 / (2 * T₂) : ℝ) : ℂ)

theorem decayDephaseAlphaJ_def (ω T₁ T₂ : ℝ) :
    decayDephaseAlphaJ ω T₁ T₂ =
      -(ω : ℂ) * Complex.I - ((1 / (2 * T₁) : ℝ) : ℂ) - ((1 / (2 * T₂) : ℝ) : ℂ) := rfl

/-- For $T_1, T_2 > 0$ and $\Delta t \ge 0$,
$\mathrm{Re}(\Delta t \, \alpha_J) = -\Delta t (\frac{1}{2T_1} + \frac{1}{2T_2}) \le 0$. -/
theorem re_mul_decayDephaseAlphaJ_nonpos (ω : ℝ) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    {dt : ℝ} (hdt : 0 ≤ dt) :
    (((dt : ℂ) * decayDephaseAlphaJ ω T₁ T₂).re) ≤ 0 := by
  simp only [decayDephaseAlphaJ, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, sub_zero]
  have hpos₁ : 0 ≤ dt * (1 / (2 * T₁)) := mul_nonneg hdt (by positivity)
  have hpos₂ : 0 ≤ dt * (1 / (2 * T₂)) := mul_nonneg hdt (by positivity)
  linarith

/-- For $T_1, T_2 > 0$, the Lindblad dissipator for `![qubitDecayOp T₁, qubitDephaseOp T₂]` agrees
with `krausJumpMap (qubitRateJumps (1 / T₁) (1 / T₂))`. -/
theorem krausJumpMap_qubitDecayDephase_eq_qubitRateJumps {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) :
    krausJumpMap ![qubitDecayOp T₁, qubitDephaseOp T₂] =
      krausJumpMap (qubitRateJumps (1 / T₁) (1 / T₂)) := by
  have hsqrt₁ : (1 / Real.sqrt T₁ : ℝ) = Real.sqrt (1 / T₁) := by
    symm
    rw [Real.sqrt_eq_iff_mul_self_eq (div_nonneg zero_le_one hT₁.le)
      (div_nonneg zero_le_one (Real.sqrt_nonneg T₁)),
      div_mul_div_comm, one_mul, Real.mul_self_sqrt hT₁.le]
  have hsqrt₂ : (1 / Real.sqrt T₂ : ℝ) = Real.sqrt (1 / T₂) := by
    symm
    rw [Real.sqrt_eq_iff_mul_self_eq (div_nonneg zero_le_one hT₂.le)
      (div_nonneg zero_le_one (Real.sqrt_nonneg T₂)),
      div_mul_div_comm, one_mul, Real.mul_self_sqrt hT₂.le]
  have hop : ![qubitDecayOp T₁, qubitDephaseOp T₂] = qubitRateJumps (1 / T₁) (1 / T₂) := by
    rw [qubitDecayOp_def, qubitDephaseOp_def, qubitRateJumps_def]
    ext k i j
    fin_cases k <;> simp [hsqrt₁, hsqrt₂]
  rw [hop]

/-- For $T_1, T_2 > 0$, `effectiveGenerator (qubitHam ω) ![qubitDecayOp T₁, qubitDephaseOp T₂]`
equals $\begin{pmatrix} 0 & 0 \\ 0 & \alpha_J \end{pmatrix}$ (Section 3.2, line 391). -/
theorem effectiveGenerator_qubitDecayDephase (ω : ℝ) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) :
    effectiveGenerator (qubitHam ω) ![qubitDecayOp T₁, qubitDephaseOp T₂] =
      Matrix.of ![![0, 0], ![0, decayDephaseAlphaJ ω T₁ T₂]] := by
  have hsq₁ : ((Real.sqrt T₁ : ℝ) : ℂ)⁻¹ * ((Real.sqrt T₁ : ℝ) : ℂ)⁻¹ = (T₁ : ℂ)⁻¹ := by
    rw [← mul_inv, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt hT₁.le]
  have hsq₂ : ((Real.sqrt T₂ : ℝ) : ℂ)⁻¹ * ((Real.sqrt T₂ : ℝ) : ℂ)⁻¹ = (T₂ : ℂ)⁻¹ := by
    rw [← mul_inv, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt hT₂.le]
  rw [qubitHam_def, qubitDecayOp_def, qubitDephaseOp_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [effectiveGenerator_eq, decayDephaseAlphaJ, Matrix.mul_apply, conjTranspose_apply,
      Fin.sum_univ_two, hsq₁, hsq₂]
  ring

/-- Continuous vectorized Lindblad superoperator matrix for the single-qubit decay-plus-dephasing
test equation in Section 3.2, with eigenvalues $0, \overline{\alpha_J}, \alpha_J, -1/T_1$. -/
theorem superopMatrix_qubitDecayDephase_continuous (ω : ℝ) {T₁ T₂ : ℝ}
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) :
    superopMatrix (gklsGenerator (qubitHam ω) ![qubitDecayOp T₁, qubitDephaseOp T₂]) =
      Matrix.of ![
        ![0, 0, 0, ((1 / T₁ : ℝ) : ℂ)],
        ![0, star (decayDephaseAlphaJ ω T₁ T₂), 0, 0],
        ![0, 0, decayDephaseAlphaJ ω T₁ T₂, 0],
        ![0, 0, 0, -((1 / T₁ : ℝ) : ℂ)]] := by
  have hsq₁ : ((Real.sqrt T₁ : ℝ) : ℂ)⁻¹ ^ 2 = (T₁ : ℂ)⁻¹ := by
    rw [inv_pow]
    exact_mod_cast congr_arg Inv.inv (Real.sq_sqrt hT₁.le)
  have hsq₂ : ((Real.sqrt T₂ : ℝ) : ℂ)⁻¹ ^ 2 = (T₂ : ℂ)⁻¹ := by
    rw [inv_pow]
    exact_mod_cast congr_arg Inv.inv (Real.sq_sqrt hT₂.le)
  refine superopMatrix_eq_of_apply fun ρ ↦ ?_
  ext i
  fin_cases i <;>
    (simp [vecMat_apply, gklsGenerator_apply, qubitHam_def, qubitDecayOp_def, qubitDephaseOp,
        decayDephaseAlphaJ, mulVec, vecMul, conjTranspose_apply, dotProduct, Fin.sum_univ_two,
        Fin.sum_univ_four, Matrix.mul_apply];
      ring_nf; simp only [hsq₁, hsq₂]) <;>
    ring

/-- Characteristic polynomial of the continuous decay-plus-dephasing superoperator matrix factors
into $X (X - \overline{\alpha_J}) (X - \alpha_J) (X + 1/T_1)$ (Section 3.2, line 397). -/
theorem charpoly_superopMatrix_qubitDecayDephase_continuous (ω : ℝ) {T₁ T₂ : ℝ}
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) :
    (superopMatrix (gklsGenerator (qubitHam ω) ![qubitDecayOp T₁, qubitDephaseOp T₂])).charpoly =
      X * (X - C (star (decayDephaseAlphaJ ω T₁ T₂))) * (X - C (decayDephaseAlphaJ ω T₁ T₂)) *
        (X + C ((1 / T₁ : ℝ) : ℂ)) := by
  rw [superopMatrix_qubitDecayDephase_continuous ω hT₁ hT₂]
  set M : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of ![
      ![0, 0, 0, ((1 / T₁ : ℝ) : ℂ)],
      ![0, star (decayDephaseAlphaJ ω T₁ T₂), 0, 0],
      ![0, 0, decayDephaseAlphaJ ω T₁ T₂, 0],
      ![0, 0, 0, -((1 / T₁ : ℝ) : ℂ)]]
  have htri : M.BlockTriangular id := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp [M]
  have huniq : ∀ k : Fin 4, Unique {x : Fin 4 // id x = k} := fun k ↦
    { default := ⟨k, rfl⟩, uniq := fun a ↦ Subtype.ext a.2 }
  have hblock : ∀ k : Fin 4,
      (M.toSquareBlock id k).charpoly = X - C (M k k) := by
    intro k
    let : Unique {x : Fin 4 // id x = k} := huniq k
    have hd : (default : {x : Fin 4 // id x = k}).1 = k := (huniq k).default.2
    rw [Matrix.charpoly, Matrix.det_unique]
    simp [Matrix.toSquareBlock, Matrix.toSquareBlockProp_def, hd]
  rw [htri.charpoly, Finset.image_id, Fin.prod_univ_four]
  simp only [hblock]
  simp [M, sub_neg_eq_add]

/-- The eigenvalues of the continuous decay-plus-dephasing Lindblad superoperator are precisely
$0, \overline{\alpha_J}, \alpha_J, -1/T_1$ (Section 3.2, line 397). -/
theorem mem_roots_charpoly_qubitDecayDephase_continuous_iff (ω : ℝ) {T₁ T₂ : ℝ}
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (lam : ℂ) :
    lam ∈ (superopMatrix
        (gklsGenerator (qubitHam ω) ![qubitDecayOp T₁, qubitDephaseOp T₂])).charpoly.aroots ℂ ↔
      lam = 0 ∨ lam = star (decayDephaseAlphaJ ω T₁ T₂) ∨
        lam = decayDephaseAlphaJ ω T₁ T₂ ∨ lam = -((1 / T₁ : ℝ) : ℂ) := by
  have hne :
      (X * (X - C (star (decayDephaseAlphaJ ω T₁ T₂))) * (X - C (decayDephaseAlphaJ ω T₁ T₂)) *
        (X + C ((1 / T₁ : ℝ) : ℂ)) : ℂ[X]) ≠ 0 := by
    rw [← charpoly_superopMatrix_qubitDecayDephase_continuous ω hT₁ hT₂]
    exact (superopMatrix
      (gklsGenerator (qubitHam ω) ![qubitDecayOp T₁, qubitDephaseOp T₂])).charpoly_monic.ne_zero
  rw [Polynomial.mem_aroots, charpoly_superopMatrix_qubitDecayDephase_continuous ω hT₁ hT₂]
  simp only [hne, ne_eq, not_false_eq_true, true_and, map_mul, map_sub, map_add, aeval_X, aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  tauto

/-- Every eigenvalue of the continuous decay-plus-dephasing Lindblad superoperator has nonpositive
real part for $T_1, T_2 > 0$. -/
theorem re_nonpos_of_mem_roots_qubitDecayDephase_continuous (ω : ℝ) {T₁ T₂ : ℝ}
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) {lam : ℂ}
    (hlam : lam ∈ (superopMatrix
        (gklsGenerator (qubitHam ω) ![qubitDecayOp T₁, qubitDephaseOp T₂])).charpoly.aroots ℂ) :
    lam.re ≤ 0 := by
  rw [mem_roots_charpoly_qubitDecayDephase_continuous_iff ω hT₁ hT₂] at hlam
  rcases hlam with rfl | rfl | rfl | rfl
  · simp
  · simp only [RCLike.star_def, Complex.conj_re, decayDephaseAlphaJ, Complex.sub_re,
      Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero]
    have hpos₁ : 0 ≤ (1 / (2 * T₁) : ℝ) := by positivity
    have hpos₂ : 0 ≤ (1 / (2 * T₂) : ℝ) := by positivity
    linarith
  · simp only [decayDephaseAlphaJ, Complex.sub_re, Complex.neg_re, Complex.neg_im,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero]
    have hpos₁ : 0 ≤ (1 / (2 * T₁) : ℝ) := by positivity
    have hpos₂ : 0 ≤ (1 / (2 * T₂) : ℝ) := by positivity
    linarith
  · simp only [Complex.neg_re, Complex.ofReal_re]
    have hpos : 0 ≤ (1 / T₁ : ℝ) := by positivity
    linarith

/-- First-order NPI superoperator for the decay-plus-dephasing test equation. -/
def dephaseOrder1Superop (ω T₁ T₂ dt : ℝ) (i : Fin 2) :
    Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
  npiOrder1Superop dt (qubitRateJumps (1 / T₁) (1 / T₂))
    (diagQubit (alphaAux i 1 dt (decayDephaseAlphaJ ω T₁ T₂)))

/-- Exact $4 \times 4$ amplification matrix for the first-order decay-plus-dephasing NPI
schemes (Section 3.2). -/
theorem superopMatrix_dephaseOrder1 (ω : ℝ) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (dt : ℝ) (i : Fin 2) :
    superopMatrix (dephaseOrder1Superop ω T₁ T₂ dt i) =
      ampMat (((dt / T₁ : ℝ) : ℂ))
        ((((dt + T₂) / T₂ * ‖alphaAux i 1 dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 : ℝ) : ℂ))
        (alphaAux i 1 dt (decayDephaseAlphaJ ω T₁ T₂)) := by
  have hr₁ : 0 ≤ (1 / T₁ : ℝ) := div_nonneg zero_le_one hT₁.le
  have hr₂ : 0 ≤ (1 / T₂ : ℝ) := div_nonneg zero_le_one hT₂.le
  have hstep := superopMatrix_npiStepSuperop_qubit dt leftEndpointQuad hr₁ hr₂
    (alphaAux i 1 dt (decayDephaseAlphaJ ω T₁ T₂))
    ![alphaAux i 1 dt (decayDephaseAlphaJ ω T₁ T₂)]
    ![LinearMap.id] ![0] ![1] ![1] fun j ↦ by
      fin_cases j
      refine superopMatrix_eq_of_apply fun ρ ↦ ?_
      ext k
      fin_cases k <;>
        simp [vecMat_apply, ampMat_def, mulVec, dotProduct, Fin.sum_univ_four]
  have hquad : (fun j : Fin 1 ↦ diagQubit (![alphaAux i 1 dt (decayDephaseAlphaJ ω T₁ T₂)] j)) =
      ![diagQubit (alphaAux i 1 dt (decayDephaseAlphaJ ω T₁ T₂))] := by
    ext j k l; fin_cases j; rfl
  rw [hquad] at hstep
  rw [dephaseOrder1Superop, npiOrder1Superop_def, hstep]
  congr 1 <;>
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      leftEndpointQuad_weights, Matrix.cons_val_zero, Complex.ofReal_one, one_mul, mul_one,
      ← Complex.ofReal_mul, ← Complex.ofReal_add] <;>
    refine congr_arg Complex.ofReal ?_ <;>
    field_simp [hT₁.ne', hT₂.ne']; ring

/-- **First-order decay-plus-dephasing stability condition**: for $\Delta t \ge 0$ and
$T_1, T_2 > 0$, spectral stability holds iff
$\|\alpha_{i,1}\| \le \sqrt{T_2 / (\Delta t + T_2)}$. -/
theorem dephaseOrder1_stable_iff (ω : ℝ) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    {dt : ℝ} (hdt : 0 ≤ dt) (i : Fin 2) :
    (∀ lam ∈ (superopMatrix (dephaseOrder1Superop ω T₁ T₂ dt i)).charpoly.aroots ℂ, ‖lam‖ ≤ 1) ↔
      ‖alphaAux i 1 dt (decayDephaseAlphaJ ω T₁ T₂)‖ ≤ Real.sqrt (T₂ / (dt + T₂)) := by
  rw [superopMatrix_dephaseOrder1 ω hT₁ hT₂ dt i, ampMat_spectral_stable_iff]
  have hden_pos : 0 < dt + T₂ := by linarith
  have hratio_nonneg : 0 ≤ (dt + T₂) / T₂ * ‖alphaAux i 1 dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 := by
    positivity
  have hsub_le : Real.sqrt (T₂ / (dt + T₂)) ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact (div_le_one hden_pos).mpr (by linarith)
  simp only [Complex.norm_real, Real.norm_of_nonneg hratio_nonneg]
  constructor
  · rintro ⟨_, h2⟩
    have hsq : ‖alphaAux i 1 dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 ≤ T₂ / (dt + T₂) := by
      rw [le_div_iff₀ hden_pos]
      have h2' : (dt + T₂) * ‖alphaAux i 1 dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 / T₂ ≤ 1 := by
        simpa only [div_mul_eq_mul_div] using h2
      have h2'' := (div_le_one hT₂).mp h2'
      linarith
    exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr hsq
  · intro hle
    refine ⟨hle.trans hsub_le, ?_⟩
    have hsq : ‖alphaAux i 1 dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 ≤ T₂ / (dt + T₂) :=
      (Real.le_sqrt (norm_nonneg _) (by positivity)).mp hle
    rw [div_mul_eq_mul_div, div_le_one hT₂]
    have hmul := (le_div_iff₀ hden_pos).mp hsq
    linarith

/-- **Refutation of Section 3.2 (line 414) claim**: the implicit first-order decay-plus-dephasing
scheme ($i = 1$) **is** unconditionally stable for all $\omega \in \mathbb{R}$, $T_1, T_2 > 0$,
and $\Delta t \ge 0$, because
$|1 - \Delta t \, \alpha_J|^2 = (1 + \frac{\Delta t}{2T_1} + \frac{\Delta t}{2T_2})^2 +
(\omega \Delta t)^2 \ge 1 + \frac{\Delta t}{T_2} = \frac{\Delta t + T_2}{T_2}$. -/
theorem dephaseOrder1_implicit_unconditionally_stable (ω : ℝ) {T₁ T₂ : ℝ}
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) {dt : ℝ} (hdt : 0 ≤ dt) :
    ∀ lam ∈ (superopMatrix (dephaseOrder1Superop ω T₁ T₂ dt 1)).charpoly.aroots ℂ, ‖lam‖ ≤ 1 := by
  rw [dephaseOrder1_stable_iff ω hT₁ hT₂ hdt 1]
  have hden_pos : 0 < dt + T₂ := by linarith
  refine (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr ?_
  have hnsq : Complex.normSq (1 - (dt : ℂ) * decayDephaseAlphaJ ω T₁ T₂) =
      (1 + dt / (2 * T₁) + dt / (2 * T₂)) ^ 2 + (ω * dt) ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [decayDephaseAlphaJ, Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.sub_im, Complex.one_im, Complex.mul_im]
    ring
  have hge : (dt + T₂) / T₂ ≤ Complex.normSq (1 - (dt : ℂ) * decayDephaseAlphaJ ω T₁ T₂) := by
    rw [hnsq]
    have hratio : (dt + T₂) / T₂ = 1 + dt / T₂ := by field_simp [hT₂.ne']; ring
    have hexp : (1 + dt / (2 * T₁) + dt / (2 * T₂)) ^ 2 =
        1 + dt / T₁ + dt / T₂ + (dt / (2 * T₁) + dt / (2 * T₂)) ^ 2 := by
      field_simp [hT₁.ne', hT₂.ne']; ring
    have hpos1 : 0 ≤ dt / T₁ := div_nonneg hdt hT₁.le
    have hpos2 : 0 ≤ (dt / (2 * T₁) + dt / (2 * T₂)) ^ 2 := sq_nonneg _
    have hpos3 : 0 ≤ (ω * dt) ^ 2 := sq_nonneg _
    linarith
  have hnorm_sq : ‖alphaAux 1 1 dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 =
      1 / Complex.normSq (1 - (dt : ℂ) * decayDephaseAlphaJ ω T₁ T₂) := by
    rw [alphaAux_one, one_mul, norm_inv, inv_pow, Complex.normSq_eq_norm_sq, one_div]
  rw [hnorm_sq]
  calc 1 / Complex.normSq (1 - (dt : ℂ) * decayDephaseAlphaJ ω T₁ T₂)
      ≤ 1 / ((dt + T₂) / T₂) := one_div_le_one_div_of_le (by positivity) hge
    _ = T₂ / (dt + T₂) := one_div_div (dt + T₂) T₂

/-- Explicit negation of the Section 3.2 (line 414) remark: no parameters
$\omega \in \mathbb{R}$, $T_1, T_2 > 0$, and $\Delta t \ge 0$ make the implicit first-order
decay-plus-dephasing scheme spectrally unstable. -/
theorem not_exists_dephaseOrder1_implicit_unstable :
    ¬ ∃ (ω T₁ T₂ dt : ℝ), 0 < T₁ ∧ 0 < T₂ ∧ 0 ≤ dt ∧
      ¬ (∀ lam ∈ (superopMatrix (dephaseOrder1Superop ω T₁ T₂ dt 1)).charpoly.aroots ℂ,
          ‖lam‖ ≤ 1) := by
  push Not
  exact fun ω T₁ T₂ dt hT₁ hT₂ hdt ↦
    dephaseOrder1_implicit_unconditionally_stable ω hT₁ hT₂ hdt

/-- Second-order midpoint NPI superoperator for the decay-plus-dephasing test equation across all
8 combinations $(i, j, l) \in \{0, 1\}^3$ (Section 3.2). -/
def dephaseOrder2Superop (ω T₁ T₂ dt : ℝ) (i j l : Fin 2) :
    Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
  npiOrder2MidSuperop dt (qubitRateJumps (1 / T₁) (1 / T₂))
    (diagQubit (betaAux i 1 dt (decayDephaseAlphaJ ω T₁ T₂)))
    (diagQubit (alphaAux j (1 / 2) dt (decayDephaseAlphaJ ω T₁ T₂)))
    (diagQubit (alphaAux l (1 / 2) dt (decayDephaseAlphaJ ω T₁ T₂)))

/-- Exact $4 \times 4$ amplification matrix for the second-order midpoint decay-plus-dephasing NPI
schemes (Section 3.2). -/
theorem superopMatrix_dephaseOrder2 (ω : ℝ) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (dt : ℝ) (i j l : Fin 2) :
    superopMatrix (dephaseOrder2Superop ω T₁ T₂ dt i j l) =
      ampMat
        (((dt * (dt + 2 * T₂) / (2 * T₁ * T₂) *
          ‖alphaAux j (1 / 2) dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 : ℝ) : ℂ))
        (((dt * (dt + 2 * T₂) / (2 * T₂ ^ 2) *
          ‖alphaAux j (1 / 2) dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 *
          ‖alphaAux l (1 / 2) dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 +
          ‖betaAux i 1 dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 : ℝ) : ℂ))
        (betaAux i 1 dt (decayDephaseAlphaJ ω T₁ T₂)) := by
  have hr₁ : 0 ≤ (1 / T₁ : ℝ) := div_nonneg zero_le_one hT₁.le
  have hr₂ : 0 ≤ (1 / T₂ : ℝ) := div_nonneg zero_le_one hT₂.le
  have hα : alphaAux j (1 / 2) dt (decayDephaseAlphaJ ω T₁ T₂) =
      alphaAux j 1 (dt / 2) (decayDephaseAlphaJ ω T₁ T₂) := by
    fin_cases j
    · change alphaAux 0 (1 / 2) dt (decayDephaseAlphaJ ω T₁ T₂) =
        alphaAux 0 1 (dt / 2) (decayDephaseAlphaJ ω T₁ T₂)
      rw [alphaAux_zero, alphaAux_zero]
      simp only [Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
      congr 2; ring
    · change alphaAux 1 (1 / 2) dt (decayDephaseAlphaJ ω T₁ T₂) =
        alphaAux 1 1 (dt / 2) (decayDephaseAlphaJ ω T₁ T₂)
      rw [alphaAux_one, alphaAux_one]
      simp only [Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
      congr 2; ring
  have hstage := superopMatrix_dephaseOrder1 ω hT₁ hT₂ (dt / 2) j
  rw [← hα] at hstage
  have hstep := superopMatrix_npiStepSuperop_qubit dt midpointQuad hr₁ hr₂
    (betaAux i 1 dt (decayDephaseAlphaJ ω T₁ T₂))
    ![alphaAux l (1 / 2) dt (decayDephaseAlphaJ ω T₁ T₂)]
    ![dephaseOrder1Superop ω T₁ T₂ (dt / 2) j]
    ![((dt / 2 / T₁ : ℝ) : ℂ)]
    ![(((dt / 2 + T₂) / T₂ * ‖alphaAux j (1 / 2) dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 : ℝ) : ℂ)]
    ![alphaAux j (1 / 2) dt (decayDephaseAlphaJ ω T₁ T₂)]
    (fun k ↦ by fin_cases k; exact hstage)
  have hquad : (fun j : Fin 1 ↦
      diagQubit (![alphaAux l (1 / 2) dt (decayDephaseAlphaJ ω T₁ T₂)] j)) =
      ![diagQubit (alphaAux l (1 / 2) dt (decayDephaseAlphaJ ω T₁ T₂))] := by
    ext j k m; fin_cases j; rfl
  rw [hquad] at hstep
  have hd1 : dephaseOrder1Superop ω T₁ T₂ (dt / 2) j =
      npiOrder1Superop (dt / 2) (qubitRateJumps (1 / T₁) (1 / T₂))
        (diagQubit (alphaAux j (1 / 2) dt (decayDephaseAlphaJ ω T₁ T₂))) := by
    simp only [dephaseOrder1Superop, hα]
  rw [hd1] at hstep
  rw [dephaseOrder2Superop, npiOrder2MidSuperop_def, hstep]
  congr 1 <;>
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, midpointQuad_weights,
      Matrix.cons_val_zero, Complex.ofReal_one, one_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_add] <;>
    refine congr_arg Complex.ofReal ?_ <;>
    field_simp [hT₁.ne', hT₂.ne']; ring

/-- **Second-order decay-plus-dephasing stability condition** (Section 3.2). -/
theorem dephaseOrder2_stable_iff (ω : ℝ) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    {dt : ℝ} (hdt : 0 ≤ dt) (i j l : Fin 2) :
    (∀ lam ∈ (superopMatrix (dephaseOrder2Superop ω T₁ T₂ dt i j l)).charpoly.aroots ℂ, ‖lam‖ ≤ 1) ↔
      ‖(((dt * (dt + 2 * T₂) / (2 * T₂ ^ 2) *
          ‖alphaAux j (1 / 2) dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 *
          ‖alphaAux l (1 / 2) dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 +
          ‖betaAux i 1 dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 : ℝ) : ℂ))‖ ≤ 1 := by
  rw [superopMatrix_dephaseOrder2 ω hT₁ hT₂ dt i j l, ampMat_spectral_stable_iff]
  have hnonneg : 0 ≤ dt * (dt + 2 * T₂) / (2 * T₂ ^ 2) *
      ‖alphaAux j (1 / 2) dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 *
      ‖alphaAux l (1 / 2) dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 := by positivity
  simp only [Complex.norm_real, Real.norm_of_nonneg (by positivity :
    0 ≤ dt * (dt + 2 * T₂) / (2 * T₂ ^ 2) *
      ‖alphaAux j (1 / 2) dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 *
      ‖alphaAux l (1 / 2) dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 +
      ‖betaAux i 1 dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2)]
  refine ⟨fun ⟨_, h2⟩ ↦ h2, fun h2 ↦ ⟨?_, h2⟩⟩
  have hβ_sq : ‖betaAux i 1 dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 ≤ 1 := by linarith
  nlinarith [norm_nonneg (betaAux i 1 dt (decayDephaseAlphaJ ω T₁ T₂))]

/-- **Unconditional stability of the fully implicit second-order decay-plus-dephasing scheme**:
when all three flow operators use implicit midpoint ($i = j = l = 1$), the amplification matrix
has spectral radius $\le 1$ for every $\omega \in \mathbb{R}$, $T_1, T_2 > 0$, and
$\Delta t \ge 0$. -/
theorem dephaseOrder2_fullyImplicit_unconditionally_stable (ω : ℝ) {T₁ T₂ : ℝ}
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) {dt : ℝ} (hdt : 0 ≤ dt) :
    ∀ lam ∈ (superopMatrix (dephaseOrder2Superop ω T₁ T₂ dt 1 1 1)).charpoly.aroots ℂ, ‖lam‖ ≤
      1 := by
  rw [dephaseOrder2_stable_iff ω hT₁ hT₂ hdt 1 1 1]
  have hnonneg : 0 ≤ dt * (dt + 2 * T₂) / (2 * T₂ ^ 2) *
      ‖alphaAux 1 (1 / 2) dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 *
      ‖alphaAux 1 (1 / 2) dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 +
      ‖betaAux 1 1 dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 := by positivity
  simp only [Complex.norm_real, Real.norm_of_nonneg hnonneg]
  set a : ℝ := dt / (4 * T₁)
  set b : ℝ := dt / (4 * T₂)
  set w : ℝ := ω * dt / 2
  set D : ℝ := (1 + a + b) ^ 2 + w ^ 2
  have ha : 0 ≤ a := div_nonneg hdt (by positivity)
  have hb : 0 ≤ b := div_nonneg hdt (by positivity)
  have hD_pos : 0 < D := by
    have : 0 ≤ (1 + a + b) ^ 2 := sq_nonneg _
    have : 0 ≤ w ^ 2 := sq_nonneg _
    nlinarith
  have hden_nsq : Complex.normSq (1 - ((1 / 2 : ℝ) : ℂ) * (dt : ℂ) * decayDephaseAlphaJ ω T₁ T₂) =
    D := by
    rw [Complex.normSq_apply]
    simp only [D, a, b, w, decayDephaseAlphaJ, Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.sub_im, Complex.one_im, Complex.mul_im]
    ring
  have hnum_nsq : Complex.normSq (1 + ((1 / 2 : ℝ) : ℂ) * (dt : ℂ) * decayDephaseAlphaJ ω T₁ T₂) =
      D - 4 * (a + b) := by
    rw [Complex.normSq_apply]
    simp only [D, a, b, w, decayDephaseAlphaJ, Complex.add_re, Complex.sub_re, Complex.one_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im, Complex.one_im, Complex.mul_im]
    ring
  have hα_sq : ‖alphaAux 1 (1 / 2) dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 = 1 / D := by
    rw [alphaAux_one, norm_inv, inv_pow, ← Complex.normSq_eq_norm_sq,
      show (1 : ℂ) - ((1 / 2 * dt : ℝ) : ℂ) * decayDephaseAlphaJ ω T₁ T₂ =
        1 - ((1 / 2 : ℝ) : ℂ) * (dt : ℂ) * decayDephaseAlphaJ ω T₁ T₂ by push_cast; ring,
      hden_nsq, one_div]
  have hβ_sq : ‖betaAux 1 1 dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 = 1 - 4 * (a + b) / D := by
    rw [betaAux_one, one_mul, norm_div, div_pow, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq,
      show (1 : ℂ) + ((dt / 2 : ℝ) : ℂ) * decayDephaseAlphaJ ω T₁ T₂ =
        1 + ((1 / 2 : ℝ) : ℂ) * (dt : ℂ) * decayDephaseAlphaJ ω T₁ T₂ by push_cast; ring,
      show (1 : ℂ) - ((dt / 2 : ℝ) : ℂ) * decayDephaseAlphaJ ω T₁ T₂ =
        1 - ((1 / 2 : ℝ) : ℂ) * (dt : ℂ) * decayDephaseAlphaJ ω T₁ T₂ by push_cast; ring,
      hnum_nsq, hden_nsq]
    field_simp [hD_pos.ne']
  have hcoeff : dt * (dt + 2 * T₂) / (2 * T₂ ^ 2) = 4 * b * (2 * b + 1) := by
    simp only [b]
    field_simp [hT₂.ne']
    ring
  rw [hα_sq, hβ_sq, hcoeff]
  have hnum_le : 4 * b * (2 * b + 1) - 4 * (a + b) * D ≤ 0 := by
    have hid : 4 * b * (2 * b + 1) - 4 * (a + b) * D =
        -4 * (a + 2 * a ^ 2 + 4 * a * b + (a + b) ^ 3 + (a + b) * w ^ 2) := by
      dsimp only [D]; ring
    rw [hid]
    have h1 : 0 ≤ a ^ 2 := sq_nonneg a
    have h2 : 0 ≤ (a + b) ^ 2 := sq_nonneg (a + b)
    have h3 : 0 ≤ (a + b) ^ 3 := by nlinarith
    have h4 : 0 ≤ w ^ 2 := sq_nonneg w
    have h5 : 0 ≤ (a + b) * w ^ 2 := mul_nonneg (by linarith) h4
    nlinarith
  have hrew : 4 * b * (2 * b + 1) * (1 / D) * (1 / D) + (1 - 4 * (a + b) / D) =
      1 + (4 * b * (2 * b + 1) - 4 * (a + b) * D) / D ^ 2 := by
    field_simp [hD_pos.ne']
    ring
  rw [hrew]
  have hdiv_nonpos : (4 * b * (2 * b + 1) - 4 * (a + b) * D) / D ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hnum_le (sq_nonneg D)
  linarith

/-- **Counterexample to unconditional stability for mixed implicit-outer / explicit-inner
second-order schemes**: taking $(i, j, l) = (1, 0, 0)$ (implicit midpoint outer flow with explicit
inner predictors) at $\omega = 0, T_1 = 1, T_2 = 1, \Delta t = 4$ yields $(4,4)$ entry
$109/9 > 1$, explaining why mixed schemes fail unconditional stability while fully implicit
schemes remain unconditionally stable. -/
theorem not_dephaseOrder2_mixed_unconditionally_stable :
    ∃ (ω T₁ T₂ dt : ℝ), 0 < T₁ ∧ 0 < T₂ ∧ 0 < dt ∧
      ¬ (∀ lam ∈ (superopMatrix (dephaseOrder2Superop ω T₁ T₂ dt 1 0 0)).charpoly.aroots ℂ,
          ‖lam‖ ≤ 1) := by
  refine ⟨0, 1, 1, 4, zero_lt_one, zero_lt_one, by norm_num, ?_⟩
  rw [dephaseOrder2_stable_iff 0 zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) ≤ 4) 1 0 0]
  have hαJ : decayDephaseAlphaJ 0 1 1 = -1 := by
    norm_num [decayDephaseAlphaJ]
  have hα0 : ‖alphaAux 0 (1 / 2) 4 (decayDephaseAlphaJ 0 1 1)‖ ^ 2 = 1 := by
    rw [hαJ, alphaAux_zero]
    norm_num
  have hβ1 : ‖betaAux 1 1 4 (decayDephaseAlphaJ 0 1 1)‖ ^ 2 = 1 / 9 := by
    rw [hαJ, betaAux_one]
    norm_num
  rw [hα0, hβ1]
  norm_num

/-- Third-order Gauss–Radau NPI superoperator for the decay-plus-dephasing test equation
(Section 3.2). -/
def dephaseOrder3Superop (ω T₁ T₂ dt : ℝ) (i : Fin 2) :
    Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
  npiOrder3RadauSuperop dt (qubitRateJumps (1 / T₁) (1 / T₂))
    (diagQubit (gammaAux i 1 dt (decayDephaseAlphaJ ω T₁ T₂)))
    (diagQubit (betaAux 0 1 dt (decayDephaseAlphaJ ω T₁ T₂)))
    (diagQubit (betaAux 0 (1 / 3) dt (decayDephaseAlphaJ ω T₁ T₂)))
    (dephaseOrder2Superop ω T₁ T₂ (2 / 3 * dt) 0 0 0)

/-- Auxiliary real quantity $Y^{(3)}$ in the third-order decay-plus-dephasing amplification matrix
(Section 3.2). -/
def dephaseOrder3Y (ω T₁ T₂ dt : ℝ) (i : Fin 2) : ℝ :=
  let αJ := decayDephaseAlphaJ ω T₁ T₂
  dt / (4 * T₂) * ‖betaAux 0 1 dt αJ‖ ^ 2 +
    dt ^ 2 * (dt + 3 * T₂) / (6 * T₂ ^ 3) *
      ‖alphaAux 0 (1 / 3) dt αJ‖ ^ 4 * ‖betaAux 0 (1 / 3) dt αJ‖ ^ 2 +
    3 * dt / (4 * T₂) * ‖betaAux 0 (1 / 3) dt αJ‖ ^ 2 * ‖betaAux 0 (2 / 3) dt αJ‖ ^ 2 +
    ‖gammaAux i 1 dt αJ‖ ^ 2

/-- Exact $4 \times 4$ amplification matrix for the third-order Gauss–Radau decay-plus-dephasing
NPI schemes (Section 3.2). -/
theorem superopMatrix_dephaseOrder3 (ω : ℝ) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (dt : ℝ) (i : Fin 2) :
    let αJ := decayDephaseAlphaJ ω T₁ T₂
    superopMatrix (dephaseOrder3Superop ω T₁ T₂ dt i) =
      ampMat
        (((2 * dt ^ 2 * (dt + 3 * T₂) / (12 * T₁ * T₂ ^ 2) *
          ‖alphaAux 0 (1 / 3) dt αJ‖ ^ 4 +
          dt / (4 * T₁) * (1 + 3 * ‖betaAux 0 (2 / 3) dt αJ‖ ^ 2) : ℝ) : ℂ))
        ((dephaseOrder3Y ω T₁ T₂ dt i : ℝ) : ℂ)
        (gammaAux i 1 dt αJ) := by
  dsimp only
  set αJ := decayDephaseAlphaJ ω T₁ T₂
  have hr₁ : 0 ≤ (1 / T₁ : ℝ) := div_nonneg zero_le_one hT₁.le
  have hr₂ : 0 ≤ (1 / T₂ : ℝ) := div_nonneg zero_le_one hT₂.le
  have hα13 : alphaAux 0 (1 / 2) (2 / 3 * dt) αJ = alphaAux 0 (1 / 3) dt αJ := by
    simp only [alphaAux_zero, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 2; ring
  have hβ23 : betaAux 0 1 (2 / 3 * dt) αJ = betaAux 0 (2 / 3) dt αJ := by
    simp only [betaAux_zero, show (1 : ℝ) * (2 / 3 * dt) = 2 / 3 * dt by ring]
  have hid : superopMatrix (LinearMap.id : Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ)) =
      ampMat 0 1 1 := by
    refine superopMatrix_eq_of_apply fun ρ ↦ ?_
    ext k
    fin_cases k <;>
      simp [vecMat_apply, ampMat_def, mulVec, dotProduct, Fin.sum_univ_four]
  have hstage2 := superopMatrix_dephaseOrder2 ω hT₁ hT₂ (2 / 3 * dt) 0 0 0
  rw [show alphaAux 0 (1 / 2) (2 / 3 * dt) (decayDephaseAlphaJ ω T₁ T₂) =
        alphaAux 0 (1 / 3) dt (decayDephaseAlphaJ ω T₁ T₂) from hα13,
      show betaAux 0 1 (2 / 3 * dt) (decayDephaseAlphaJ ω T₁ T₂) =
        betaAux 0 (2 / 3) dt (decayDephaseAlphaJ ω T₁ T₂) from hβ23] at hstage2
  have hstep := superopMatrix_npiStepSuperop_qubit dt gaussRadau3Quad hr₁ hr₂
    (gammaAux i 1 dt αJ)
    ![betaAux 0 1 dt αJ, betaAux 0 (1 / 3) dt αJ]
    ![LinearMap.id, dephaseOrder2Superop ω T₁ T₂ (2 / 3 * dt) 0 0 0]
    ![0, (((2 / 3 * dt) * (2 / 3 * dt + 2 * T₂) / (2 * T₁ * T₂) *
      ‖alphaAux 0 (1 / 3) dt αJ‖ ^ 2 : ℝ) : ℂ)]
    ![1, (((2 / 3 * dt) * (2 / 3 * dt + 2 * T₂) / (2 * T₂ ^ 2) *
      ‖alphaAux 0 (1 / 3) dt αJ‖ ^ 2 * ‖alphaAux 0 (1 / 3) dt αJ‖ ^ 2 +
      ‖betaAux 0 (2 / 3) dt αJ‖ ^ 2 : ℝ) : ℂ)]
    ![1, betaAux 0 (2 / 3) dt αJ]
    (fun k ↦ by
      fin_cases k
      · exact hid
      · exact hstage2)
  have hquad : (fun j : Fin 2 ↦
      diagQubit (![betaAux 0 1 dt αJ, betaAux 0 (1 / 3) dt αJ] j)) =
      ![diagQubit (betaAux 0 1 dt αJ), diagQubit (betaAux 0 (1 / 3) dt αJ)] := by
    ext j k l; fin_cases j <;> rfl
  rw [hquad] at hstep
  rw [dephaseOrder3Superop, npiOrder3RadauSuperop_def, hstep]
  congr 1 <;>
    simp only [αJ, dephaseOrder3Y, Fin.sum_univ_two, gaussRadau3Quad_weights_zero,
      gaussRadau3Quad_weights_one, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
      ← Complex.ofReal_mul, ← Complex.ofReal_add] <;>
    refine congr_arg Complex.ofReal ?_ <;>
    field_simp [hT₁.ne', hT₂.ne'] <;> ring

/-- **Third-order decay-plus-dephasing stability condition** (Section 3.2). -/
theorem dephaseOrder3_stable_iff (ω : ℝ) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    {dt : ℝ} (hdt : 0 ≤ dt) (i : Fin 2) :
    (∀ lam ∈ (superopMatrix (dephaseOrder3Superop ω T₁ T₂ dt i)).charpoly.aroots ℂ, ‖lam‖ ≤ 1) ↔
      ‖(dephaseOrder3Y ω T₁ T₂ dt i : ℂ)‖ ≤ 1 := by
  have hmat := superopMatrix_dephaseOrder3 ω hT₁ hT₂ dt i
  dsimp only at hmat
  rw [hmat, ampMat_spectral_stable_iff]
  have hY_nonneg : 0 ≤ dephaseOrder3Y ω T₁ T₂ dt i := by
    dsimp only [dephaseOrder3Y]
    have h1 : 0 ≤ dt + 3 * T₂ := by linarith
    positivity
  simp only [Complex.norm_real, Real.norm_of_nonneg hY_nonneg]
  refine ⟨fun ⟨_, h2⟩ ↦ h2, fun h2 ↦ ⟨?_, h2⟩⟩
  have hγ_sq : ‖gammaAux i 1 dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 ≤ 1 := by
    dsimp only [dephaseOrder3Y] at h2
    have h1 : 0 ≤ dt + 3 * T₂ := by linarith
    have hrest : 0 ≤ dt / (4 * T₂) * ‖betaAux 0 1 dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 +
        dt ^ 2 * (dt + 3 * T₂) / (6 * T₂ ^ 3) *
          ‖alphaAux 0 (1 / 3) dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 4 *
          ‖betaAux 0 (1 / 3) dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 +
        3 * dt / (4 * T₂) * ‖betaAux 0 (1 / 3) dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 *
          ‖betaAux 0 (2 / 3) dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 := by positivity
    linarith
  nlinarith [norm_nonneg (gammaAux i 1 dt (decayDephaseAlphaJ ω T₁ T₂))]

/-- Fourth-order 2-point Gauss–Legendre NPI superoperator for the decay-plus-dephasing test
equation (Section 3.2). -/
def dephaseOrder4Superop (ω T₁ T₂ dt : ℝ) (i : Fin 2) :
    Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
  let c₁ := gaussLegendre4Quad.nodes 0
  let c₂ := gaussLegendre4Quad.nodes 1
  npiOrder4GaussSuperop dt (qubitRateJumps (1 / T₁) (1 / T₂))
    (diagQubit (deltaAux i 1 dt (decayDephaseAlphaJ ω T₁ T₂)))
    (diagQubit (gammaAux 0 (1 - c₁) dt (decayDephaseAlphaJ ω T₁ T₂)))
    (diagQubit (gammaAux 0 (1 - c₂) dt (decayDephaseAlphaJ ω T₁ T₂)))
    (dephaseOrder3Superop ω T₁ T₂ (c₁ * dt) 0)
    (dephaseOrder3Superop ω T₁ T₂ (c₂ * dt) 0)

/-- Auxiliary real quantity $X$ in the $(1,4)$ entry of the fourth-order decay-plus-dephasing
amplification matrix (Section 3.2). -/
def dephaseOrder4X (ω T₁ T₂ dt : ℝ) : ℝ :=
  let αJ := decayDephaseAlphaJ ω T₁ T₂
  ∑ k : Fin 2,
    let ck := gaussLegendre4Quad.nodes k
    3 * dt * T₂ ^ 2 * ck * ‖betaAux 0 ck dt αJ‖ ^ 2 +
      2 * dt ^ 2 * ck ^ 2 * (dt * ck + 3 * T₂) *
        ‖alphaAux 0 (1 / 3 * ck) dt αJ‖ ^ 4 * ‖betaAux 0 (1 / 3 * ck) dt αJ‖ ^ 2 +
      9 * dt * T₂ ^ 2 * ck *
        ‖betaAux 0 (1 / 3 * ck) dt αJ‖ ^ 2 * ‖betaAux 0 (2 / 3 * ck) dt αJ‖ ^ 2 +
      12 * T₂ ^ 3 * ‖gammaAux 0 ck dt αJ‖ ^ 2

/-- Auxiliary real quantity $Y^{(4)}$ in the $(4,4)$ entry of the fourth-order
decay-plus-dephasing amplification matrix (Section 3.2). -/
def dephaseOrder4Y (ω T₁ T₂ dt : ℝ) : ℝ :=
  let αJ := decayDephaseAlphaJ ω T₁ T₂
  ∑ k : Fin 2,
    let ck := gaussLegendre4Quad.nodes k
    3 * dt * ck * ‖betaAux 0 ck dt αJ‖ ^ 2 * ‖gammaAux 0 (1 - ck) dt αJ‖ ^ 2 +
      2 * dt ^ 2 / T₂ ^ 2 * ck ^ 2 * (ck * dt + 3 * T₂) *
        ‖alphaAux 0 (1 / 3 * ck) dt αJ‖ ^ 4 * ‖betaAux 0 (1 / 3 * ck) dt αJ‖ ^ 2 *
        ‖gammaAux 0 (1 - ck) dt αJ‖ ^ 2 +
      9 * dt * ck * ‖betaAux 0 (1 / 3 * ck) dt αJ‖ ^ 2 * ‖betaAux 0 (2 / 3 * ck) dt αJ‖ ^ 2 *
        ‖gammaAux 0 (1 - ck) dt αJ‖ ^ 2 +
      12 * T₂ * ‖gammaAux 0 ck dt αJ‖ ^ 2 * ‖gammaAux 0 (1 - ck) dt αJ‖ ^ 2

/-- Exact $4 \times 4$ amplification matrix for the fourth-order Gauss–Legendre decay-plus-dephasing
NPI schemes (Section 3.2). -/
theorem superopMatrix_dephaseOrder4 (ω : ℝ) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (dt : ℝ) (i : Fin 2) :
    let αJ := decayDephaseAlphaJ ω T₁ T₂
    superopMatrix (dephaseOrder4Superop ω T₁ T₂ dt i) =
      ampMat
        (((dt / (24 * T₁ * T₂ ^ 3) * dephaseOrder4X ω T₁ T₂ dt : ℝ) : ℂ))
        (((‖deltaAux i 1 dt αJ‖ ^ 2 + dt / (24 * T₂ ^ 2) * dephaseOrder4Y ω T₁ T₂ dt : ℝ) : ℂ))
        (deltaAux i 1 dt αJ) := by
  dsimp only
  set αJ := decayDephaseAlphaJ ω T₁ T₂
  set c₁ := gaussLegendre4Quad.nodes 0
  set c₂ := gaussLegendre4Quad.nodes 1
  have hr₁ : 0 ≤ (1 / T₁ : ℝ) := div_nonneg zero_le_one hT₁.le
  have hr₂ : 0 ≤ (1 / T₂ : ℝ) := div_nonneg zero_le_one hT₂.le
  have hγ (c : ℝ) : gammaAux 0 1 (c * dt) αJ = gammaAux 0 c dt αJ := by
    simp only [gammaAux_zero, one_mul]
  have hα' (s c : ℝ) : alphaAux 0 s (dt * c) αJ = alphaAux 0 (s * c) dt αJ := by
    simp only [alphaAux_zero, show s * (dt * c) = s * c * dt by ring]
  have hβ' (s c : ℝ) : betaAux 0 s (dt * c) αJ = betaAux 0 (s * c) dt αJ := by
    simp only [betaAux_zero, show s * (dt * c) = s * c * dt by ring]
  have hγ' (c : ℝ) : gammaAux 0 1 (dt * c) αJ = gammaAux 0 c dt αJ := by
    simp only [gammaAux_zero, show (1 : ℝ) * (dt * c) = c * dt by ring]
  have hstage (c : ℝ) :
      superopMatrix (dephaseOrder3Superop ω T₁ T₂ (c * dt) 0) =
        ampMat
          (((2 * (c * dt) ^ 2 * (c * dt + 3 * T₂) / (12 * T₁ * T₂ ^ 2) *
            ‖alphaAux 0 (1 / 3) (c * dt) αJ‖ ^ 4 +
            (c * dt) / (4 * T₁) * (1 + 3 * ‖betaAux 0 (2 / 3) (c * dt) αJ‖ ^ 2) : ℝ) : ℂ))
          ((dephaseOrder3Y ω T₁ T₂ (c * dt) 0 : ℝ) : ℂ)
          (gammaAux 0 c dt αJ) := by
    rw [show gammaAux 0 c dt αJ = gammaAux 0 1 (c * dt) αJ from (hγ c).symm]
    exact superopMatrix_dephaseOrder3 ω hT₁ hT₂ (c * dt) 0
  have hstep := superopMatrix_npiStepSuperop_qubit dt gaussLegendre4Quad hr₁ hr₂
    (deltaAux i 1 dt αJ)
    ![gammaAux 0 (1 - c₁) dt αJ, gammaAux 0 (1 - c₂) dt αJ]
    ![dephaseOrder3Superop ω T₁ T₂ (c₁ * dt) 0, dephaseOrder3Superop ω T₁ T₂ (c₂ * dt) 0]
    ![_, _]
    ![((dephaseOrder3Y ω T₁ T₂ (c₁ * dt) 0 : ℝ) : ℂ),
      ((dephaseOrder3Y ω T₁ T₂ (c₂ * dt) 0 : ℝ) : ℂ)]
    ![gammaAux 0 c₁ dt αJ, gammaAux 0 c₂ dt αJ]
    (fun k ↦ by
      fin_cases k
      · exact hstage c₁
      · exact hstage c₂)
  have hquad : (fun j : Fin 2 ↦
      diagQubit (![gammaAux 0 (1 - c₁) dt αJ, gammaAux 0 (1 - c₂) dt αJ] j)) =
      ![diagQubit (gammaAux 0 (1 - c₁) dt αJ), diagQubit (gammaAux 0 (1 - c₂) dt αJ)] := by
    ext j k l; fin_cases j <;> rfl
  rw [hquad] at hstep
  rw [dephaseOrder4Superop, npiOrder4GaussSuperop_def, hstep]
  have hα'' (s c : ℝ) : alphaAux 0 s (c * dt) αJ = alphaAux 0 (s * c) dt αJ := by
    rw [mul_comm c dt]; exact hα' s c
  have hβ'' (s c : ℝ) : betaAux 0 s (c * dt) αJ = betaAux 0 (s * c) dt αJ := by
    rw [mul_comm c dt]; exact hβ' s c
  dsimp only [c₁, c₂]
  congr 1 <;>
    (simp only [dephaseOrder4X, dephaseOrder4Y, dephaseOrder3Y, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, ← Complex.ofReal_mul, ← Complex.ofReal_add];
      simp only [αJ, hα'', hβ'', hγ, gaussLegendre4Quad_weights, gaussLegendre4Quad_nodes_zero,
        gaussLegendre4Quad_nodes_one];
      refine congr_arg Complex.ofReal ?_;
      field_simp [hT₁.ne', hT₂.ne']; ring)

/-- **Fourth-order decay-plus-dephasing spectral stability condition** (Section 3.2):
spectral radius $\le 1$ holds iff
$\left\||\delta_{i,1}|^2 + \frac{\Delta t}{24 T_2^2} Y^{(4)}\right| \le 1$. -/
theorem dephaseOrder4_stable_iff (ω : ℝ) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    {dt : ℝ} (hdt : 0 ≤ dt) (i : Fin 2) :
    (∀ lam ∈ (superopMatrix (dephaseOrder4Superop ω T₁ T₂ dt i)).charpoly.aroots ℂ, ‖lam‖ ≤ 1) ↔
      ‖(((‖deltaAux i 1 dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 +
        dt / (24 * T₂ ^ 2) * dephaseOrder4Y ω T₁ T₂ dt : ℝ) : ℂ))‖ ≤ 1 := by
  have hmat := superopMatrix_dephaseOrder4 ω hT₁ hT₂ dt i
  dsimp only at hmat
  rw [hmat, ampMat_spectral_stable_iff]
  have hc0 : 0 ≤ gaussLegendre4Quad.nodes 0 := by
    have h3 : Real.sqrt 3 ≤ 3 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    rw [gaussLegendre4Quad_nodes_zero]
    linarith
  have hc1 : 0 ≤ gaussLegendre4Quad.nodes 1 := by
    have h3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    rw [gaussLegendre4Quad_nodes_one]
    linarith
  have hY4_nonneg : 0 ≤ dephaseOrder4Y ω T₁ T₂ dt := by
    dsimp only [dephaseOrder4Y]
    rw [Fin.sum_univ_two]
    have hpos0 : 0 ≤ gaussLegendre4Quad.nodes 0 * dt + 3 * T₂ := by nlinarith
    have hpos1 : 0 ≤ gaussLegendre4Quad.nodes 1 * dt + 3 * T₂ := by nlinarith
    have ht0 : 0 ≤ 3 * dt * gaussLegendre4Quad.nodes 0 *
          ‖betaAux 0 (gaussLegendre4Quad.nodes 0) dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 *
          ‖gammaAux 0 (1 - gaussLegendre4Quad.nodes 0) dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 +
        2 * dt ^ 2 / T₂ ^ 2 * gaussLegendre4Quad.nodes 0 ^ 2 *
          (gaussLegendre4Quad.nodes 0 * dt + 3 * T₂) *
          ‖alphaAux 0 (1 / 3 * gaussLegendre4Quad.nodes 0) dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 4 *
          ‖betaAux 0 (1 / 3 * gaussLegendre4Quad.nodes 0) dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 *
          ‖gammaAux 0 (1 - gaussLegendre4Quad.nodes 0) dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 +
        9 * dt * gaussLegendre4Quad.nodes 0 *
          ‖betaAux 0 (1 / 3 * gaussLegendre4Quad.nodes 0) dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 *
          ‖betaAux 0 (2 / 3 * gaussLegendre4Quad.nodes 0) dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 *
          ‖gammaAux 0 (1 - gaussLegendre4Quad.nodes 0) dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 +
        12 * T₂ * ‖gammaAux 0 (gaussLegendre4Quad.nodes 0) dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 *
          ‖gammaAux 0 (1 - gaussLegendre4Quad.nodes 0) dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 := by
      positivity
    have ht1 : 0 ≤ 3 * dt * gaussLegendre4Quad.nodes 1 *
          ‖betaAux 0 (gaussLegendre4Quad.nodes 1) dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 *
          ‖gammaAux 0 (1 - gaussLegendre4Quad.nodes 1) dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 +
        2 * dt ^ 2 / T₂ ^ 2 * gaussLegendre4Quad.nodes 1 ^ 2 *
          (gaussLegendre4Quad.nodes 1 * dt + 3 * T₂) *
          ‖alphaAux 0 (1 / 3 * gaussLegendre4Quad.nodes 1) dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 4 *
          ‖betaAux 0 (1 / 3 * gaussLegendre4Quad.nodes 1) dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 *
          ‖gammaAux 0 (1 - gaussLegendre4Quad.nodes 1) dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 +
        9 * dt * gaussLegendre4Quad.nodes 1 *
          ‖betaAux 0 (1 / 3 * gaussLegendre4Quad.nodes 1) dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 *
          ‖betaAux 0 (2 / 3 * gaussLegendre4Quad.nodes 1) dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 *
          ‖gammaAux 0 (1 - gaussLegendre4Quad.nodes 1) dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 +
        12 * T₂ * ‖gammaAux 0 (gaussLegendre4Quad.nodes 1) dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 *
          ‖gammaAux 0 (1 - gaussLegendre4Quad.nodes 1) dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 := by
      positivity
    linarith
  have htot_nonneg : 0 ≤ ‖deltaAux i 1 dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 +
      dt / (24 * T₂ ^ 2) * dephaseOrder4Y ω T₁ T₂ dt := by positivity
  simp only [Complex.norm_real, Real.norm_of_nonneg htot_nonneg]
  refine ⟨fun ⟨_, h2⟩ ↦ h2, fun h2 ↦ ⟨?_, h2⟩⟩
  have hδ_sq : ‖deltaAux i 1 dt (decayDephaseAlphaJ ω T₁ T₂)‖ ^ 2 ≤ 1 := by
    have hrem : 0 ≤ dt / (24 * T₂ ^ 2) * dephaseOrder4Y ω T₁ T₂ dt := by positivity
    linarith
  nlinarith [norm_nonneg (deltaAux i 1 dt (decayDephaseAlphaJ ω T₁ T₂))]

private lemma dephaseWitness_alphaJ :
    decayDephaseAlphaJ 2 100 (100 / 199) = -(1 : ℂ) - (2 : ℂ) * Complex.I := by
  norm_num [decayDephaseAlphaJ]
  ring

private lemma dephaseWitness_alpha_norm_sq (s : ℝ) :
    ‖alphaAux 0 s 1 (-1 - 2 * Complex.I)‖ ^ 2 = (1 - s) ^ 2 + (2 * s) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [alphaAux_zero, mul_one, Complex.add_re, Complex.one_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.neg_re, Complex.I_re,
    Complex.I_im, Complex.add_im, Complex.one_im, Complex.mul_im, Complex.sub_im, Complex.neg_im,
    Complex.re_ofNat, Complex.im_ofNat]
  ring

private lemma dephaseWitness_beta_norm_sq (s : ℝ) :
    ‖betaAux 0 s 1 (-1 - 2 * Complex.I)‖ ^ 2 =
      (1 - s - 3 / 2 * s ^ 2) ^ 2 + (2 * s - 2 * s ^ 2) ^ 2 := by
  have hβc : betaAux 0 s 1 (-1 - 2 * Complex.I) =
      ((1 - s - 3 / 2 * s ^ 2 : ℝ) : ℂ) + ((-2 * s + 2 * s ^ 2 : ℝ) : ℂ) * Complex.I := by
    simp only [betaAux_zero, mul_one, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat,
      Complex.ofReal_neg]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hβc, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]
  ring

private lemma dephaseWitness_gamma_norm_sq (s : ℝ) :
    ‖gammaAux 0 s 1 (-1 - 2 * Complex.I)‖ ^ 2 =
      (1 - s - 3 / 2 * s ^ 2 + 11 / 6 * s ^ 3) ^ 2 +
        (2 * s - 2 * s ^ 2 - 1 / 3 * s ^ 3) ^ 2 := by
  have hγc : gammaAux 0 s 1 (-1 - 2 * Complex.I) =
      ((1 - s - 3 / 2 * s ^ 2 + 11 / 6 * s ^ 3 : ℝ) : ℂ) +
        ((-2 * s + 2 * s ^ 2 + 1 / 3 * s ^ 3 : ℝ) : ℂ) * Complex.I := by
    simp only [gammaAux_zero, mul_one, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat,
      Complex.ofReal_neg]
    ring_nf
    rw [Complex.I_sq, show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
    ring
  rw [hγc, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]
  ring

private lemma dephaseWitness_nodes :
    (211 / 1000 : ℝ) ≤ gaussLegendre4Quad.nodes 0 ∧
      gaussLegendre4Quad.nodes 0 ≤ 212 / 1000 ∧
      (788 / 1000 : ℝ) ≤ gaussLegendre4Quad.nodes 1 ∧
      gaussLegendre4Quad.nodes 1 ≤ 789 / 1000 := by
  have h3_lo : (1732 / 1000 : ℝ) ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h3_hi : Real.sqrt 3 ≤ (1733 / 1000 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  rw [gaussLegendre4Quad_nodes_zero, gaussLegendre4Quad_nodes_one]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma dephaseWitness_gamma_lo_bounds {s : ℝ} (hs0 : 211 / 1000 ≤ s) (hs1 : s ≤ 212 / 1000) :
    (65 / 100 : ℝ) ≤ ‖gammaAux 0 s 1 (-1 - 2 * Complex.I)‖ ^ 2 ∧
      ‖gammaAux 0 s 1 (-1 - 2 * Complex.I)‖ ^ 2 ≤ 67 / 100 := by
  rw [dephaseWitness_gamma_norm_sq]
  have hs2 : (211 / 1000 : ℝ) ^ 2 ≤ s ^ 2 ∧ s ^ 2 ≤ (212 / 1000 : ℝ) ^ 2 :=
    ⟨by nlinarith, by nlinarith⟩
  have hs3 : (211 / 1000 : ℝ) ^ 3 ≤ s ^ 3 ∧ s ^ 3 ≤ (212 / 1000 : ℝ) ^ 3 :=
    ⟨by nlinarith, by nlinarith⟩
  have hre1 : (73 / 100 : ℝ) ≤ 1 - s - 3 / 2 * s ^ 2 + 11 / 6 * s ^ 3 := by linarith
  have hre2 : 1 - s - 3 / 2 * s ^ 2 + 11 / 6 * s ^ 3 ≤ 74 / 100 := by linarith
  have him1 : (32 / 100 : ℝ) ≤ 2 * s - 2 * s ^ 2 - 1 / 3 * s ^ 3 := by linarith
  have him2 : 2 * s - 2 * s ^ 2 - 1 / 3 * s ^ 3 ≤ 34 / 100 := by linarith
  constructor <;> nlinarith

private lemma dephaseWitness_gamma_hi_bounds {s : ℝ} (hs0 : 788 / 1000 ≤ s) (hs1 : s ≤ 789 / 1000) :
    (58 / 1000 : ℝ) ≤ ‖gammaAux 0 s 1 (-1 - 2 * Complex.I)‖ ^ 2 ∧
      ‖gammaAux 0 s 1 (-1 - 2 * Complex.I)‖ ^ 2 ≤ 65 / 1000 := by
  rw [dephaseWitness_gamma_norm_sq]
  have hs2 : (788 / 1000 : ℝ) ^ 2 ≤ s ^ 2 ∧ s ^ 2 ≤ (789 / 1000 : ℝ) ^ 2 :=
    ⟨by nlinarith, by nlinarith⟩
  have hs3 : (788 / 1000 : ℝ) ^ 3 ≤ s ^ 3 ∧ s ^ 3 ≤ (789 / 1000 : ℝ) ^ 3 :=
    ⟨by nlinarith, by nlinarith⟩
  have hre1 : (17 / 100 : ℝ) ≤ 1 - s - 3 / 2 * s ^ 2 + 11 / 6 * s ^ 3 := by linarith
  have hre2 : 1 - s - 3 / 2 * s ^ 2 + 11 / 6 * s ^ 3 ≤ 19 / 100 := by linarith
  have him1 : (16 / 100 : ℝ) ≤ 2 * s - 2 * s ^ 2 - 1 / 3 * s ^ 3 := by linarith
  have him2 : 2 * s - 2 * s ^ 2 - 1 / 3 * s ^ 3 ≤ 18 / 100 := by linarith
  constructor <;> nlinarith

private lemma dephaseWitness_beta_node_bounds {s : ℝ}
    (hs0 : 211 / 1000 ≤ s) (hs1 : s ≤ 789 / 1000) :
    (11 / 100 : ℝ) ≤ ‖betaAux 0 s 1 (-1 - 2 * Complex.I)‖ ^ 2 ∧
      ‖betaAux 0 s 1 (-1 - 2 * Complex.I)‖ ^ 2 ≤ 79 / 100 := by
  rw [dephaseWitness_beta_norm_sq]
  have hs2 : (211 / 1000 : ℝ) ^ 2 ≤ s ^ 2 ∧ s ^ 2 ≤ (789 / 1000 : ℝ) ^ 2 :=
    ⟨by nlinarith, by nlinarith⟩
  have hre : -(73 / 100 : ℝ) ≤ 1 - s - 3 / 2 * s ^ 2 ∧
      1 - s - 3 / 2 * s ^ 2 ≤ 73 / 100 := ⟨by linarith, by linarith⟩
  have him : (332 / 1000 : ℝ) ≤ 2 * s - 2 * s ^ 2 ∧
      2 * s - 2 * s ^ 2 ≤ 1 / 2 := by
    have hsq : 0 ≤ (s - 1 / 2) ^ 2 := sq_nonneg _
    refine ⟨?_, by linarith⟩
    have hprod : 2 * s - 2 * s ^ 2 = 2 * s * (1 - s) := by ring
    rw [hprod]
    nlinarith
  have hre_sq : 0 ≤ (1 - s - 3 / 2 * s ^ 2) ^ 2 ∧
      (1 - s - 3 / 2 * s ^ 2) ^ 2 ≤ (73 / 100 : ℝ) ^ 2 :=
    ⟨sq_nonneg _, by nlinarith⟩
  have him_sq : (332 / 1000 : ℝ) ^ 2 ≤ (2 * s - 2 * s ^ 2) ^ 2 ∧
      (2 * s - 2 * s ^ 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
    ⟨by nlinarith, by nlinarith⟩
  constructor <;> linarith

private lemma dephaseWitness_sub_bounds {s : ℝ} (hs0 : 262 / 1000 ≤ s) (hs1 : s ≤ 263 / 1000) :
    (8 / 10 : ℝ) ≤ ‖alphaAux 0 s 1 (-1 - 2 * Complex.I)‖ ^ 2 ∧
      ‖alphaAux 0 s 1 (-1 - 2 * Complex.I)‖ ^ 2 ≤ 85 / 100 ∧
      (54 / 100 : ℝ) ≤ ‖betaAux 0 s 1 (-1 - 2 * Complex.I)‖ ^ 2 ∧
      ‖betaAux 0 s 1 (-1 - 2 * Complex.I)‖ ^ 2 ≤ 57 / 100 ∧
      (24 / 100 : ℝ) ≤ ‖betaAux 0 (2 * s) 1 (-1 - 2 * Complex.I)‖ ^ 2 ∧
      ‖betaAux 0 (2 * s) 1 (-1 - 2 * Complex.I)‖ ^ 2 ≤ 27 / 100 := by
  rw [dephaseWitness_alpha_norm_sq, dephaseWitness_beta_norm_sq, dephaseWitness_beta_norm_sq]
  have hs2 : (262 / 1000 : ℝ) ^ 2 ≤ s ^ 2 ∧ s ^ 2 ≤ (263 / 1000 : ℝ) ^ 2 :=
    ⟨by nlinarith, by nlinarith⟩
  have h1s : (737 / 1000 : ℝ) ≤ 1 - s ∧ 1 - s ≤ 738 / 1000 := ⟨by linarith, by linarith⟩
  have hbre1 : (63 / 100 : ℝ) ≤ 1 - s - 3 / 2 * s ^ 2 := by linarith
  have hbre2 : 1 - s - 3 / 2 * s ^ 2 ≤ 64 / 100 := by linarith
  have hbim1 : (38 / 100 : ℝ) ≤ 2 * s - 2 * s ^ 2 := by linarith
  have hbim2 : 2 * s - 2 * s ^ 2 ≤ 39 / 100 := by linarith
  have hb2re1 : (58 / 1000 : ℝ) ≤ 1 - 2 * s - 3 / 2 * (2 * s) ^ 2 := by linarith
  have hb2re2 : 1 - 2 * s - 3 / 2 * (2 * s) ^ 2 ≤ 7 / 100 := by linarith
  have hb2im1 : (49 / 100 : ℝ) ≤ 2 * (2 * s) - 2 * (2 * s) ^ 2 := by linarith
  have hb2im2 : 2 * (2 * s) - 2 * (2 * s) ^ 2 ≤ 51 / 100 := by linarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private lemma dephaseWitness_k0_upper {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 71 / 1000) :
    ‖alphaAux 0 s 1 (-1 - 2 * Complex.I)‖ ^ 2 ≤ 1 ∧
      ‖betaAux 0 s 1 (-1 - 2 * Complex.I)‖ ^ 2 ≤ 1 ∧
      ‖betaAux 0 (2 * s) 1 (-1 - 2 * Complex.I)‖ ^ 2 ≤ 1 := by
  rw [dephaseWitness_alpha_norm_sq, dephaseWitness_beta_norm_sq, dephaseWitness_beta_norm_sq]
  have hs2 : 0 ≤ s ^ 2 ∧ s ^ 2 ≤ (71 / 1000 : ℝ) ^ 2 := ⟨sq_nonneg s, by nlinarith⟩
  have ha1 : (929 / 1000 : ℝ) ≤ 1 - s ∧ 1 - s ≤ 1 := ⟨by linarith, by linarith⟩
  have hb1 : (9 / 10 : ℝ) ≤ 1 - s - 3 / 2 * s ^ 2 ∧ 1 - s - 3 / 2 * s ^ 2 ≤ 1 :=
    ⟨by linarith, by linarith⟩
  have hb2 : (8 / 10 : ℝ) ≤ 1 - 2 * s - 3 / 2 * (2 * s) ^ 2 ∧
      1 - 2 * s - 3 / 2 * (2 * s) ^ 2 ≤ 1 := ⟨by linarith, by linarith⟩
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

private lemma mul2_nonneg_bounds {a b a₀ a₁ b₀ b₁ : ℝ}
    (ha₀ : 0 ≤ a₀) (ha : a₀ ≤ a ∧ a ≤ a₁)
    (hb₀ : 0 ≤ b₀) (hb : b₀ ≤ b ∧ b ≤ b₁) :
    a₀ * b₀ ≤ a * b ∧ a * b ≤ a₁ * b₁ :=
  ⟨mul_le_mul ha.1 hb.1 hb₀ (le_trans ha₀ ha.1),
   mul_le_mul ha.2 hb.2 (le_trans hb₀ hb.1) (le_trans ha₀ (le_trans ha.1 ha.2))⟩

private lemma mul3_nonneg_bounds {a b c a₀ a₁ b₀ b₁ c₀ c₁ : ℝ}
    (ha₀ : 0 ≤ a₀) (ha : a₀ ≤ a ∧ a ≤ a₁)
    (hb₀ : 0 ≤ b₀) (hb : b₀ ≤ b ∧ b ≤ b₁)
    (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c ∧ c ≤ c₁) :
    a₀ * b₀ * c₀ ≤ a * b * c ∧ a * b * c ≤ a₁ * b₁ * c₁ :=
  mul2_nonneg_bounds (mul_nonneg ha₀ hb₀) (mul2_nonneg_bounds ha₀ ha hb₀ hb) hc₀ hc

private lemma dephaseWitness_Y4_lower :
    (36 / 10 : ℝ) ≤ dephaseOrder4Y 2 100 (100 / 199) 1 := by
  dsimp only [dephaseOrder4Y]
  rw [dephaseWitness_alphaJ, Fin.sum_univ_two]
  obtain ⟨hc0_lo, hc0_hi, hc1_lo, hc1_hi⟩ := dephaseWitness_nodes
  generalize gaussLegendre4Quad.nodes 0 = c₀ at hc0_lo hc0_hi ⊢
  generalize gaussLegendre4Quad.nodes 1 = c₁ at hc1_lo hc1_hi ⊢
  have hg0 := dephaseWitness_gamma_lo_bounds hc0_lo hc0_hi
  have hg1 := dephaseWitness_gamma_hi_bounds hc1_lo hc1_hi
  have hg10 := dephaseWitness_gamma_hi_bounds (by linarith : 788 / 1000 ≤ 1 - c₀)
    (by linarith : 1 - c₀ ≤ 789 / 1000)
  have hg11 := dephaseWitness_gamma_lo_bounds (by linarith : 211 / 1000 ≤ 1 - c₁)
    (by linarith : 1 - c₁ ≤ 212 / 1000)
  have hb1 := dephaseWitness_beta_node_bounds (by linarith) hc1_hi
  have hsub1 := dephaseWitness_sub_bounds (by linarith : 262 / 1000 ≤ 1 / 3 * c₁)
    (by linarith : 1 / 3 * c₁ ≤ 263 / 1000)
  have h23c₁ : 2 / 3 * c₁ = 2 * (1 / 3 * c₁) := by ring
  rw [h23c₁]
  have ha1_4 : (64 / 100 : ℝ) ≤ ‖alphaAux 0 (1 / 3 * c₁) 1 (-1 - 2 * Complex.I)‖ ^ 4 ∧
      ‖alphaAux 0 (1 / 3 * c₁) 1 (-1 - 2 * Complex.I)‖ ^ 4 ≤ 1 := by
    have h4 : ‖alphaAux 0 (1 / 3 * c₁) 1 (-1 - 2 * Complex.I)‖ ^ 4 =
        (‖alphaAux 0 (1 / 3 * c₁) 1 (-1 - 2 * Complex.I)‖ ^ 2) ^ 2 := by ring
    rw [h4]
    have hp := mul2_nonneg_bounds (by norm_num) ⟨hsub1.1, hsub1.2.1⟩
      (by norm_num) ⟨hsub1.1, hsub1.2.1⟩
    exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have ht0_nonneg : 0 ≤ 3 * 1 * c₀ * ‖betaAux 0 c₀ 1 (-1 - 2 * Complex.I)‖ ^ 2 *
      ‖gammaAux 0 (1 - c₀) 1 (-1 - 2 * Complex.I)‖ ^ 2 +
    2 * 1 ^ 2 / (100 / 199) ^ 2 * c₀ ^ 2 * (c₀ * 1 + 3 * (100 / 199)) *
      ‖alphaAux 0 (1 / 3 * c₀) 1 (-1 - 2 * Complex.I)‖ ^ 4 *
      ‖betaAux 0 (1 / 3 * c₀) 1 (-1 - 2 * Complex.I)‖ ^ 2 *
      ‖gammaAux 0 (1 - c₀) 1 (-1 - 2 * Complex.I)‖ ^ 2 +
    9 * 1 * c₀ * ‖betaAux 0 (1 / 3 * c₀) 1 (-1 - 2 * Complex.I)‖ ^ 2 *
      ‖betaAux 0 (2 / 3 * c₀) 1 (-1 - 2 * Complex.I)‖ ^ 2 *
      ‖gammaAux 0 (1 - c₀) 1 (-1 - 2 * Complex.I)‖ ^ 2 := by
    have : 0 ≤ c₀ * 1 + 3 * (100 / 199 : ℝ) := by linarith
    positivity
  have ht1_1 : (16 / 100 : ℝ) ≤ 3 * 1 * c₁ * ‖betaAux 0 c₁ 1 (-1 - 2 * Complex.I)‖ ^ 2 *
      ‖gammaAux 0 (1 - c₁) 1 (-1 - 2 * Complex.I)‖ ^ 2 := by
    have hp := mul3_nonneg_bounds (by norm_num) ⟨hc1_lo, hc1_hi⟩ (by norm_num) hb1
      (by norm_num) hg11
    linarith [hp.1]
  have ht1_2 : (24 / 10 : ℝ) ≤ 2 * 1 ^ 2 / (100 / 199) ^ 2 * c₁ ^ 2 *
      (c₁ * 1 + 3 * (100 / 199)) *
      ‖alphaAux 0 (1 / 3 * c₁) 1 (-1 - 2 * Complex.I)‖ ^ 4 *
      ‖betaAux 0 (1 / 3 * c₁) 1 (-1 - 2 * Complex.I)‖ ^ 2 *
      ‖gammaAux 0 (1 - c₁) 1 (-1 - 2 * Complex.I)‖ ^ 2 := by
    have hc1_lin : (788 / 1000 + 3 * (100 / 199) : ℝ) ≤ c₁ * 1 + 3 * (100 / 199) ∧
        c₁ * 1 + 3 * (100 / 199) ≤ 789 / 1000 + 3 * (100 / 199) := ⟨by linarith, by linarith⟩
    have hp1 := mul3_nonneg_bounds (by norm_num) ⟨hc1_lo, hc1_hi⟩ (by norm_num) ⟨hc1_lo, hc1_hi⟩
      (by norm_num) hc1_lin
    have hp2 := mul3_nonneg_bounds (by norm_num) ha1_4
      (by norm_num) ⟨hsub1.2.2.1, hsub1.2.2.2.1⟩ (by norm_num) hg11
    have hp := mul2_nonneg_bounds (by norm_num) hp1 (by norm_num) hp2
    have hconst : (2 : ℝ) * 1 ^ 2 / (100 / 199) ^ 2 = 39601 / 5000 := by norm_num
    rw [hconst]
    linarith [hp.1]
  have ht1_3 : (59 / 100 : ℝ) ≤ 9 * 1 * c₁ *
      ‖betaAux 0 (1 / 3 * c₁) 1 (-1 - 2 * Complex.I)‖ ^ 2 *
      ‖betaAux 0 (2 * (1 / 3 * c₁)) 1 (-1 - 2 * Complex.I)‖ ^ 2 *
      ‖gammaAux 0 (1 - c₁) 1 (-1 - 2 * Complex.I)‖ ^ 2 := by
    have hp1 := mul2_nonneg_bounds (by norm_num) ⟨hc1_lo, hc1_hi⟩
      (by norm_num) ⟨hsub1.2.2.1, hsub1.2.2.2.1⟩
    have hp2 := mul2_nonneg_bounds (by norm_num) ⟨hsub1.2.2.2.2.1, hsub1.2.2.2.2.2⟩
      (by norm_num) hg11
    have hp := mul2_nonneg_bounds (by norm_num) hp1 (by norm_num) hp2
    linarith [hp.1]
  have ht4 : (45 / 100 : ℝ) ≤
      12 * (100 / 199) * ‖gammaAux 0 c₀ 1 (-1 - 2 * Complex.I)‖ ^ 2 *
        ‖gammaAux 0 (1 - c₀) 1 (-1 - 2 * Complex.I)‖ ^ 2 +
      12 * (100 / 199) * ‖gammaAux 0 c₁ 1 (-1 - 2 * Complex.I)‖ ^ 2 *
        ‖gammaAux 0 (1 - c₁) 1 (-1 - 2 * Complex.I)‖ ^ 2 := by
    have hp0 := mul2_nonneg_bounds (by norm_num) hg0 (by norm_num) hg10
    have hp1 := mul2_nonneg_bounds (by norm_num) hg1 (by norm_num) hg11
    linarith [hp0.1, hp1.1]
  linarith

private lemma dephaseWitness_Y4_upper :
    dephaseOrder4Y 2 100 (100 / 199) 1 ≤ 7 := by
  dsimp only [dephaseOrder4Y]
  rw [dephaseWitness_alphaJ, Fin.sum_univ_two]
  obtain ⟨hc0_lo, hc0_hi, hc1_lo, hc1_hi⟩ := dephaseWitness_nodes
  generalize gaussLegendre4Quad.nodes 0 = c₀ at hc0_lo hc0_hi ⊢
  generalize gaussLegendre4Quad.nodes 1 = c₁ at hc1_lo hc1_hi ⊢
  have hg0 := dephaseWitness_gamma_lo_bounds hc0_lo hc0_hi
  have hg1 := dephaseWitness_gamma_hi_bounds hc1_lo hc1_hi
  have hg10 := dephaseWitness_gamma_hi_bounds (by linarith : 788 / 1000 ≤ 1 - c₀)
    (by linarith : 1 - c₀ ≤ 789 / 1000)
  have hg11 := dephaseWitness_gamma_lo_bounds (by linarith : 211 / 1000 ≤ 1 - c₁)
    (by linarith : 1 - c₁ ≤ 212 / 1000)
  have hb0 := dephaseWitness_beta_node_bounds hc0_lo (by linarith)
  have hb1 := dephaseWitness_beta_node_bounds (by linarith) hc1_hi
  have hsub1 := dephaseWitness_sub_bounds (by linarith : 262 / 1000 ≤ 1 / 3 * c₁)
    (by linarith : 1 / 3 * c₁ ≤ 263 / 1000)
  have h23c₁ : 2 / 3 * c₁ = 2 * (1 / 3 * c₁) := by ring
  rw [h23c₁]
  have hsub0 := dephaseWitness_k0_upper (by linarith : 0 ≤ 1 / 3 * c₀)
    (by linarith : 1 / 3 * c₀ ≤ 71 / 1000)
  have h23c₀ : 2 / 3 * c₀ = 2 * (1 / 3 * c₀) := by ring
  rw [h23c₀]
  have ha1_4 : 0 ≤ ‖alphaAux 0 (1 / 3 * c₁) 1 (-1 - 2 * Complex.I)‖ ^ 4 ∧
      ‖alphaAux 0 (1 / 3 * c₁) 1 (-1 - 2 * Complex.I)‖ ^ 4 ≤ 73 / 100 := by
    have h4 : ‖alphaAux 0 (1 / 3 * c₁) 1 (-1 - 2 * Complex.I)‖ ^ 4 =
        (‖alphaAux 0 (1 / 3 * c₁) 1 (-1 - 2 * Complex.I)‖ ^ 2) ^ 2 := by ring
    rw [h4]
    have hp := mul2_nonneg_bounds (by norm_num) ⟨hsub1.1, hsub1.2.1⟩
      (by norm_num) ⟨hsub1.1, hsub1.2.1⟩
    exact ⟨sq_nonneg _, by linarith [hp.2]⟩
  have ha0_4 : 0 ≤ ‖alphaAux 0 (1 / 3 * c₀) 1 (-1 - 2 * Complex.I)‖ ^ 4 ∧
      ‖alphaAux 0 (1 / 3 * c₀) 1 (-1 - 2 * Complex.I)‖ ^ 4 ≤ 1 := by
    have h4 : ‖alphaAux 0 (1 / 3 * c₀) 1 (-1 - 2 * Complex.I)‖ ^ 4 =
        (‖alphaAux 0 (1 / 3 * c₀) 1 (-1 - 2 * Complex.I)‖ ^ 2) ^ 2 := by ring
    rw [h4]
    have hp := mul2_nonneg_bounds (by norm_num) ⟨sq_nonneg _, hsub0.1⟩
      (by norm_num) ⟨sq_nonneg _, hsub0.1⟩
    exact ⟨sq_nonneg _, by linarith [hp.2]⟩
  have hc0_lin : (211 / 1000 + 3 * (100 / 199) : ℝ) ≤ c₀ * 1 + 3 * (100 / 199) ∧
      c₀ * 1 + 3 * (100 / 199) ≤ 212 / 1000 + 3 * (100 / 199) := ⟨by linarith, by linarith⟩
  have hc1_lin : (788 / 1000 + 3 * (100 / 199) : ℝ) ≤ c₁ * 1 + 3 * (100 / 199) ∧
      c₁ * 1 + 3 * (100 / 199) ≤ 789 / 1000 + 3 * (100 / 199) := ⟨by linarith, by linarith⟩
  have ht0_1 : 3 * 1 * c₀ * ‖betaAux 0 c₀ 1 (-1 - 2 * Complex.I)‖ ^ 2 *
      ‖gammaAux 0 (1 - c₀) 1 (-1 - 2 * Complex.I)‖ ^ 2 ≤ 1 / 10 := by
    have hp := mul3_nonneg_bounds (by norm_num) ⟨hc0_lo, hc0_hi⟩ (by norm_num) hb0
      (by norm_num) hg10
    linarith [hp.2]
  have ht1_1 : 3 * 1 * c₁ * ‖betaAux 0 c₁ 1 (-1 - 2 * Complex.I)‖ ^ 2 *
      ‖gammaAux 0 (1 - c₁) 1 (-1 - 2 * Complex.I)‖ ^ 2 ≤ 13 / 10 := by
    have hp := mul3_nonneg_bounds (by norm_num) ⟨hc1_lo, hc1_hi⟩ (by norm_num) hb1
      (by norm_num) hg11
    linarith [hp.2]
  have ht0_2 : 2 * 1 ^ 2 / (100 / 199) ^ 2 * c₀ ^ 2 * (c₀ * 1 + 3 * (100 / 199)) *
      ‖alphaAux 0 (1 / 3 * c₀) 1 (-1 - 2 * Complex.I)‖ ^ 4 *
      ‖betaAux 0 (1 / 3 * c₀) 1 (-1 - 2 * Complex.I)‖ ^ 2 *
      ‖gammaAux 0 (1 - c₀) 1 (-1 - 2 * Complex.I)‖ ^ 2 ≤ 1 / 10 := by
    have hp1 := mul3_nonneg_bounds (by norm_num) ⟨hc0_lo, hc0_hi⟩ (by norm_num) ⟨hc0_lo, hc0_hi⟩
      (by norm_num) hc0_lin
    have hp2 := mul3_nonneg_bounds (by norm_num) ha0_4
      (by norm_num) ⟨sq_nonneg _, hsub0.2.1⟩ (by norm_num) hg10
    have hp := mul2_nonneg_bounds (by norm_num) hp1 (by norm_num) hp2
    have hconst : (2 : ℝ) * 1 ^ 2 / (100 / 199) ^ 2 = 39601 / 5000 := by norm_num
    rw [hconst]
    linarith [hp.2]
  have ht1_2 : 2 * 1 ^ 2 / (100 / 199) ^ 2 * c₁ ^ 2 * (c₁ * 1 + 3 * (100 / 199)) *
      ‖alphaAux 0 (1 / 3 * c₁) 1 (-1 - 2 * Complex.I)‖ ^ 4 *
      ‖betaAux 0 (1 / 3 * c₁) 1 (-1 - 2 * Complex.I)‖ ^ 2 *
      ‖gammaAux 0 (1 - c₁) 1 (-1 - 2 * Complex.I)‖ ^ 2 ≤ 32 / 10 := by
    have hp1 := mul3_nonneg_bounds (by norm_num) ⟨hc1_lo, hc1_hi⟩ (by norm_num) ⟨hc1_lo, hc1_hi⟩
      (by norm_num) hc1_lin
    have hp2 := mul3_nonneg_bounds (by norm_num) ha1_4
      (by norm_num) ⟨hsub1.2.2.1, hsub1.2.2.2.1⟩ (by norm_num) hg11
    have hp := mul2_nonneg_bounds (by norm_num) hp1 (by norm_num) hp2
    have hconst : (2 : ℝ) * 1 ^ 2 / (100 / 199) ^ 2 = 39601 / 5000 := by norm_num
    rw [hconst]
    linarith [hp.2]
  have ht0_3 : 9 * 1 * c₀ * ‖betaAux 0 (1 / 3 * c₀) 1 (-1 - 2 * Complex.I)‖ ^ 2 *
      ‖betaAux 0 (2 * (1 / 3 * c₀)) 1 (-1 - 2 * Complex.I)‖ ^ 2 *
      ‖gammaAux 0 (1 - c₀) 1 (-1 - 2 * Complex.I)‖ ^ 2 ≤ 2 / 10 := by
    have hp1 := mul2_nonneg_bounds (by norm_num) ⟨hc0_lo, hc0_hi⟩
      (by norm_num) ⟨sq_nonneg _, hsub0.2.1⟩
    have hp2 := mul2_nonneg_bounds (by norm_num) ⟨sq_nonneg _, hsub0.2.2⟩
      (by norm_num) hg10
    have hp := mul2_nonneg_bounds (by norm_num) hp1 (by norm_num) hp2
    linarith [hp.2]
  have ht1_3 : 9 * 1 * c₁ * ‖betaAux 0 (1 / 3 * c₁) 1 (-1 - 2 * Complex.I)‖ ^ 2 *
      ‖betaAux 0 (2 * (1 / 3 * c₁)) 1 (-1 - 2 * Complex.I)‖ ^ 2 *
      ‖gammaAux 0 (1 - c₁) 1 (-1 - 2 * Complex.I)‖ ^ 2 ≤ 8 / 10 := by
    have hp1 := mul2_nonneg_bounds (by norm_num) ⟨hc1_lo, hc1_hi⟩
      (by norm_num) ⟨hsub1.2.2.1, hsub1.2.2.2.1⟩
    have hp2 := mul2_nonneg_bounds (by norm_num) ⟨hsub1.2.2.2.2.1, hsub1.2.2.2.2.2⟩
      (by norm_num) hg11
    have hp := mul2_nonneg_bounds (by norm_num) hp1 (by norm_num) hp2
    linarith [hp.2]
  have ht4 : 12 * (100 / 199) * ‖gammaAux 0 c₀ 1 (-1 - 2 * Complex.I)‖ ^ 2 *
      ‖gammaAux 0 (1 - c₀) 1 (-1 - 2 * Complex.I)‖ ^ 2 +
    12 * (100 / 199) * ‖gammaAux 0 c₁ 1 (-1 - 2 * Complex.I)‖ ^ 2 *
      ‖gammaAux 0 (1 - c₁) 1 (-1 - 2 * Complex.I)‖ ^ 2 ≤ 6 / 10 := by
    have hp0 := mul2_nonneg_bounds (by norm_num) hg0 (by norm_num) hg10
    have hp1 := mul2_nonneg_bounds (by norm_num) hg1 (by norm_num) hg11
    linarith [hp0.2, hp1.2]
  linarith

/-- **Counterexample to unbarred complex square in Section 3.2 (line 531)**: when
$\omega = 2, T_1 = 100, T_2 = 100/199, \Delta t = 1$ and $i = 0$ (explicit RK4), we have
$\alpha_J = -1 - 2\mathrm{i}$ and $\delta_{0,1} = \frac{1}{24} - \frac{2}{3}\mathrm{i}$, so
$\left\|\delta_{0,1}^2 + \frac{\Delta t}{24 T_2^2} Y^{(4)}\right\| \le 1$ due to phase cancellation,
yet the fourth-order amplification matrix has eigenvalue
$|\delta_{0,1}|^2 + \frac{\Delta t}{24 T_2^2} Y^{(4)} > 1$ and is therefore unstable. -/
theorem not_fourthOrderDephasing_unsq_implies_stable :
    ∃ (ω T₁ T₂ dt : ℝ), 0 < T₁ ∧ 0 < T₂ ∧ 0 < dt ∧
      ‖deltaAux 0 1 dt (decayDephaseAlphaJ ω T₁ T₂) ^ 2 +
        (((dt / (24 * T₂ ^ 2) * dephaseOrder4Y ω T₁ T₂ dt : ℝ) : ℂ))‖ ≤ 1 ∧
      ¬ (∀ lam ∈ (superopMatrix (dephaseOrder4Superop ω T₁ T₂ dt 0)).charpoly.aroots ℂ,
          ‖lam‖ ≤ 1) := by
  have hδ : deltaAux 0 1 1 (decayDephaseAlphaJ 2 100 (100 / 199)) =
      (1 / 24 : ℂ) - (2 / 3 : ℂ) * Complex.I := by
    rw [dephaseWitness_alphaJ, deltaAux_zero]
    push_cast
    have hI4 : Complex.I ^ 4 = 1 := by
      calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = 1 := by rw [Complex.I_sq]; norm_num
    ring_nf
    rw [Complex.I_sq, hI4]
    ring
  have hδ_norm_sq : ‖deltaAux 0 1 1 (decayDephaseAlphaJ 2 100 (100 / 199))‖ ^ 2 = 257 / 576 := by
    rw [hδ, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.div_ofNat, Complex.one_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.sub_im, Complex.one_im, Complex.mul_im]
    norm_num
  have hδ_sq : deltaAux 0 1 1 (decayDephaseAlphaJ 2 100 (100 / 199)) ^ 2 =
      -(255 / 576 : ℂ) - (1 / 18 : ℂ) * Complex.I := by
    rw [hδ]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hY_lo := dephaseWitness_Y4_lower
  have hY_hi := dephaseWitness_Y4_upper
  refine ⟨2, 100, 100 / 199, 1, by norm_num, by norm_num, zero_lt_one, ?_, ?_⟩
  · have hsum : (-(255 / 576 : ℂ) - (1 / 18 : ℂ) * Complex.I) +
        (((1 / (24 * (100 / 199) ^ 2) * dephaseOrder4Y 2 100 (100 / 199) 1 : ℝ) : ℂ)) =
        (((-(255 / 576) + 39601 / 240000 * dephaseOrder4Y 2 100 (100 / 199) 1 : ℝ) : ℂ)) +
          ((-(1 / 18 : ℝ) : ℂ)) * Complex.I := by
      push_cast; ring
    rw [hδ_sq, hsum, ← sq_le_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_neg, Complex.normSq_add_mul_I]
    nlinarith
  · rw [dephaseOrder4_stable_iff 2 (by norm_num) (by norm_num) zero_le_one 0, hδ_norm_sq]
    have hpos : 0 ≤ (257 / 576 : ℝ) + 1 / (24 * (100 / 199) ^ 2) *
        dephaseOrder4Y 2 100 (100 / 199) 1 := by linarith
    simp only [Complex.norm_real, Real.norm_of_nonneg hpos]
    linarith

end SingleQubitDecayDephase

end Papers.arxiv_2511_12012
