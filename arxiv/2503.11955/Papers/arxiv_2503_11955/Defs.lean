module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Shibukawa, S. Tsuchimi, "A
   generalization of Zwegers' multivariable $\mu$-function", arXiv:2503.11955,
   https://arxiv.org/abs/2503.11955v1. Original paper copyright (c) 2025 G. Shibukawa and
   S. Tsuchimi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.Basic
public import PaperLib.Analysis.QCalculus.QThetaSeries
public import PaperLib.NumberTheory.ModularForms.MordellIntegral
public import PaperLib.NumberTheory.ModularForms.MatrixTheta
public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import Mathlib.RingTheory.PowerSeries.Expand

import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Core Definitions and APIs for Multivariable Generalized $\mu$-Functions

Core mathematical objects from G. Shibukawa and S. Tsuchimi, *"A generalization of Zwegers'
multivariable $\mu$-function"* (`arXiv:2503.11955`), formalized on top of canonical
`Mathlib`/`TauCeti`/`PaperLib` carriers (`UpperHalfPlane`, `UpperHalfPlane.jacobiOddTheta`,
`ModularForm.eta`, `ModularForm.mordellIntegral`, `ModularForm.zwegersR`, `ModularForm.matrixTheta`,
`QCalculus.qThetaSeries`, `QCalculus.basicHypergeom`, `TauCeti.qPochhammer`,
`TauCeti.qPochhammerInf`).

## Main declarations

* Base coordinates and Gram matrix: `qParam`, `xCoord`, `zetaRoot`, `sumVec`, `prodX`, `intSum`,
  `sHat`, `vVec`, `diagZetaMatrix`, `diagTMatrix`, `cyclicShiftMatrix`, `upShiftMatrix`,
  `fourierMatrix`.
* $\mu$-functions: `zwegersMu`, `genMu`, `multiMu`, `multiGenMu`, `vecMu`, `nuShift`, `phiVec`,
  `vecR`, `vecMuCompletion`, `multiMuCompletion`.
* $q$-Borel summation and $q$-series: `qBorel`, `qBorelOrder`, `qLaplace`, `qLaplaceOrder`,
  `qBorelSeries`, `qBorelOrderSeries`, `fMulti`, `tildePhi`.

## Source correspondence

* Section 1 (`main.tex:57-230, 336-408, 561-677`).
* Section 2 (`main.tex:700-800`).
* Section 4 and Appendix (`main.tex:1711-1731, 1953-1966`).

## Formalization Notes

Definition 2 (`main.tex:403`) omits the factor of $2$ and parentheses in the numerator
exponent $e^{\pi i u_0 + \alpha \tau}$, which is corrected here to
$e^{2\pi i (u_0 + \alpha \tau)}$ to match eq. (1.17) and Theorem 5 (`eq: mua and fN`); a
compiling disproof of the literal expression appears in `Errata.lean`.
-/

namespace Papers.arxiv_2503_11955

open Complex Matrix
open scoped UpperHalfPlane Real

public section

/-- The nome $q(\tau) = e^{2\pi i \tau}$ for $\tau \in \mathbb{H}$. -/
noncomputable def qParam (τ : ℍ) : ℂ :=
  cexp (2 * π * I * (τ : ℂ))

lemma qParam_def (τ : ℍ) :
    qParam τ = cexp (2 * π * I * (τ : ℂ)) := by
  rw [qParam]

@[simp]
lemma qParam_ne_zero (τ : ℍ) : qParam τ ≠ 0 := by
  rw [qParam_def]; exact Complex.exp_ne_zero _

lemma norm_qParam_eq (τ : ℍ) :
    ‖qParam τ‖ = Real.exp (-2 * π * τ.im) := by
  rw [qParam_def, Complex.norm_exp]
  congr 1
  simp only [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, UpperHalfPlane.coe_im]
  norm_num

lemma norm_qParam_lt_one (τ : ℍ) : ‖qParam τ‖ < 1 := by
  rw [norm_qParam_eq, Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos, τ.im_pos]

lemma qParam_add_one (τ : ℍ) :
    qParam (ModularGroup.T • τ) = qParam τ := by
  have hT : ((ModularGroup.T • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := by
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]
    push_cast; ring
  rw [qParam_def, qParam_def, hT, mul_add, mul_one, Complex.exp_add,
    Complex.exp_two_pi_mul_I, mul_one]

/-- Exponential coordinate $x(u) = e^{2\pi i u}$. -/
noncomputable def xCoord (u : ℂ) : ℂ :=
  cexp (2 * π * I * u)

lemma xCoord_def (u : ℂ) : xCoord u = cexp (2 * π * I * u) := by
  rw [xCoord]

@[simp]
lemma xCoord_ne_zero (u : ℂ) : xCoord u ≠ 0 := by
  rw [xCoord_def]; exact Complex.exp_ne_zero _

@[simp]
lemma xCoord_add_one (u : ℂ) : xCoord (u + 1) = xCoord u := by
  rw [xCoord_def, xCoord_def, mul_add, mul_one, Complex.exp_add,
    Complex.exp_two_pi_mul_I, mul_one]

@[simp]
lemma xCoord_add_tau (u : ℂ) (τ : ℍ) :
    xCoord (u + (τ : ℂ)) = xCoord u * qParam τ := by
  rw [xCoord_def, xCoord_def, qParam_def, mul_add, Complex.exp_add]

lemma xCoord_add_int_mul_tau (u : ℂ) (τ : ℍ) (k : ℤ) :
    xCoord (u + (k : ℂ) * (τ : ℂ)) = xCoord u * qParam τ ^ k := by
  rw [xCoord_def, xCoord_def, qParam_def, mul_add, Complex.exp_add,
    ← Complex.exp_int_mul, show (k : ℂ) * (2 * π * I * (τ : ℂ)) = 2 * π * I * ((k : ℂ) * τ) by
      ring]

/-- Primitive $N$-th root of unity $\zeta_N = e^{2\pi i / N}$. -/
noncomputable def zetaRoot (N : ℕ) : ℂ :=
  cexp (2 * π * I / (N : ℂ))

lemma zetaRoot_def (N : ℕ) :
    zetaRoot N = cexp (2 * π * I / (N : ℂ)) := by
  rw [zetaRoot]

@[simp]
lemma zetaRoot_ne_zero (N : ℕ) : zetaRoot N ≠ 0 := by
  rw [zetaRoot_def]; exact Complex.exp_ne_zero _

lemma zetaRoot_pow {N : ℕ} (k : ℤ) :
    zetaRoot N ^ k = cexp (2 * π * I * (k : ℂ) / (N : ℂ)) := by
  rw [zetaRoot_def, ← Complex.exp_int_mul]
  congr 1; ring

lemma zetaRoot_pow_nat {N : ℕ} (k : ℕ) :
    zetaRoot N ^ k = cexp (2 * π * I * (k : ℂ) / (N : ℂ)) := by
  rw [zetaRoot_def, ← Complex.exp_nat_mul]
  congr 1; ring

lemma zetaRoot_pow_eq_one (N : ℕ) : zetaRoot N ^ N = 1 := by
  by_cases hN : N = 0
  · subst hN; simp
  · rw [zetaRoot_pow_nat, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hN),
      Complex.exp_two_pi_mul_I]

/-- Sum of entries $u = \sum_{j=0}^N u_j$. -/
def sumVec {N : ℕ} (u : Fin (N + 1) → ℂ) : ℂ :=
  ∑ j : Fin (N + 1), u j

lemma sumVec_def {N : ℕ} (u : Fin (N + 1) → ℂ) :
    sumVec u = ∑ j : Fin (N + 1), u j := by
  rw [sumVec]

/-- Product of entries $X_N = \prod_{j=0}^N x_j$. -/
def prodX {N : ℕ} (x : Fin (N + 1) → ℂ) : ℂ :=
  ∏ j : Fin (N + 1), x j

lemma prodX_def {N : ℕ} (x : Fin (N + 1) → ℂ) :
    prodX x = ∏ j : Fin (N + 1), x j := by
  rw [prodX]

/-- Total integer sum $|n| = \sum_{j=1}^N n_j$. -/
def intSum {N : ℕ} (n : Fin N → ℤ) : ℤ :=
  ∑ j : Fin N, n j

lemma intSum_def {N : ℕ} (n : Fin N → ℤ) :
    intSum n = ∑ j : Fin N, n j := by
  rw [intSum]

/-- The $(N-1) \times (N-1)$ Cartan-type Gram matrix
$\widehat{S} = [1 + \delta_{jk}]_{j,k=1}^{N-1}$. -/
def sHat (N : ℕ) : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  Matrix.of fun j k ↦ if j = k then 2 else 1

@[simp]
lemma sHat_apply (N : ℕ) (j k : Fin (N - 1)) :
    sHat N j k = if j = k then 2 else 1 := by
  rw [sHat, Matrix.of_apply]

lemma sHat_isSymm (N : ℕ) : (sHat N).IsSymm := by
  ext j k; simp only [Matrix.transpose_apply, sHat_apply]; split_ifs with h1 h2 h2 <;> simp_all

lemma sHat_isHermitian (N : ℕ) : (sHat N).IsHermitian := by
  ext j k
  simp only [Matrix.conjTranspose_apply, star_trivial, sHat_apply]
  split_ifs with h1 h2 h2 <;> simp_all

lemma sHat_quad_real (N : ℕ) (x : Fin (N - 1) → ℝ) :
    star x ⬝ᵥ (sHat N).mulVec x = (∑ j : Fin (N - 1), x j ^ 2) + (∑ j : Fin (N - 1), x j) ^ 2 := by
  simp only [star_trivial, dotProduct, Matrix.mulVec, sHat_apply]
  have hterm : ∀ i : Fin (N - 1),
      x i * ∑ j : Fin (N - 1), (if i = j then (2 : ℝ) else 1) * x j =
      x i ^ 2 + x i * ∑ j : Fin (N - 1), x j := by
    intro i
    have hsplit : ∑ j : Fin (N - 1), (if i = j then (2 : ℝ) else 1) * x j =
        x i + ∑ j : Fin (N - 1), x j := by
      have hi : ∑ j : Fin (N - 1), (if i = j then (1 : ℝ) else 0) * x j = x i := by
        simp
      rw [← hi, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    rw [hsplit]; ring
  simp only [hterm, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, sq]

lemma sHat_posDef (N : ℕ) : (sHat N).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (sHat_isHermitian N) fun x hx ↦ ?_
  rw [sHat_quad_real]
  have hne : ∃ i : Fin (N - 1), x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  obtain ⟨i, hi⟩ := hne
  have hsq_pos : 0 < ∑ j : Fin (N - 1), x j ^ 2 :=
    Finset.sum_pos' (fun j _ ↦ sq_nonneg (x j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  linarith [sq_nonneg (∑ j : Fin (N - 1), x j)]

/-- Inverse matrix of $\widehat{S}$, with entries $\delta_{jk} - 1/N$. -/
noncomputable def sHatInv (N : ℕ) : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  Matrix.of fun j k ↦ (if j = k then 1 else 0) - 1 / (N : ℝ)

@[simp]
lemma sHatInv_apply (N : ℕ) (j k : Fin (N - 1)) :
    sHatInv N j k = (if j = k then 1 else 0) - 1 / (N : ℝ) := by
  rw [sHatInv, Matrix.of_apply]

lemma sHat_mul_sHatInv {N : ℕ} (hN : 0 < N) :
    sHat N * sHatInv N = 1 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [sHat_apply, sHatInv_apply]
  have hsum_card : (∑ _ : Fin (N - 1), (1 : ℝ)) = (N : ℝ) - 1 := by
    simp [Fintype.card_fin, Nat.cast_sub hN]
  have h1 : ∀ j : Fin (N - 1),
      (if i = j then (2 : ℝ) else 1) * ((if j = k then 1 else 0) - 1 / (N : ℝ)) =
      (if j = k then (if i = k then 2 else 1) else 0) -
        ((if i = j then (1 : ℝ) else 0) + 1) / (N : ℝ) := by
    intro j
    by_cases hij : i = j <;> by_cases hjk : j = k
    · subst hij hjk; simp; ring
    · subst hij; simp [hjk]; ring
    · subst hjk; simp [hij]
    · simp [hij, hjk]
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h2 : ∑ j : Fin (N - 1), ((if i = j then (1 : ℝ) else 0) + 1) / (N : ℝ) =
      (1 + ((N : ℝ) - 1)) / (N : ℝ) := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, hsum_card]
    have hi : ∑ j : Fin (N - 1), (if i = j then (1 : ℝ) else 0) = 1 := by simp
    rw [hi]
  rw [h2, show (1 + ((N : ℝ) - 1)) / (N : ℝ) = 1 by field_simp [hN0]; ring]
  by_cases hik : i = k <;> simp [hik]; ring

lemma sHat_inv_eq {N : ℕ} (hN : 0 < N) :
    (sHat N)⁻¹ = sHatInv N :=
  Matrix.inv_eq_right_inv (sHat_mul_sHatInv hN)

lemma sHat_det_eq {N : ℕ} (hN : 0 < N) :
    (sHat N).det = (N : ℝ) := by
  rcases Nat.exists_eq_succ_of_ne_zero hN.ne' with ⟨m, rfl⟩
  clear hN
  let M : Matrix (Fin m) (Fin m) ℝ := sHat (m + 1)
  have hM : M = 1 + Matrix.replicateCol (Fin 1) (fun _ : Fin m ↦ (1 : ℝ)) *
      Matrix.replicateRow (Fin 1) (fun _ : Fin m ↦ (1 : ℝ)) := by
    ext i j
    simp only [M, sHat_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
      Matrix.replicateCol_apply, Matrix.replicateRow_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, mul_one]
    by_cases hij : i = j <;> simp [hij]; norm_num
  rw [show sHat (m + 1) = M from rfl, hM]
  have hdet := Matrix.det_one_add_mul_comm
    (Matrix.replicateCol (Fin 1) (fun _ : Fin m ↦ (1 : ℝ)))
    (Matrix.replicateRow (Fin 1) (fun _ : Fin m ↦ (1 : ℝ)))
  rw [hdet]
  have h1 : (1 + Matrix.replicateRow (Fin 1) (fun _ : Fin m ↦ (1 : ℝ)) *
      Matrix.replicateCol (Fin 1) (fun _ : Fin m ↦ (1 : ℝ))) =
      Matrix.of ![![((m : ℝ) + 1)]] := by
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply]; ring
  rw [h1, Matrix.det_fin_one]
  simp [Matrix.of_apply]

/-- The auxiliary vector $v_j = u_0 + u_1 - u_{j+1}$ for $j = 1, \dots, N-1$. -/
def vVec {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) : Fin (N - 1) → ℂ :=
  fun j ↦ u 0 + u ⟨1, by omega⟩ - u ⟨j.1 + 2, by omega⟩

@[simp]
lemma vVec_apply {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) (j : Fin (N - 1)) :
    vVec hN u j = u 0 + u ⟨1, by omega⟩ - u ⟨j.1 + 2, by omega⟩ := by
  rw [vVec]

/-- Zwegers' original $\mu$-function $\mu(u, v; \tau)$ (`main.tex:151`). -/
noncomputable def zwegersMu (u v : ℂ) (τ : ℍ) : ℂ :=
  (cexp (π * I * u) / τ.jacobiOddTheta v) *
    ∑' n : ℤ, (-1 : ℂ) ^ n * cexp (2 * π * I * (n : ℂ) * v) *
      qParam τ ^ (n * (n + 1) / 2) / (1 - xCoord u * qParam τ ^ n)

lemma zwegersMu_def (u v : ℂ) (τ : ℍ) :
    zwegersMu u v τ = (cexp (π * I * u) / τ.jacobiOddTheta v) *
      ∑' n : ℤ, (-1 : ℂ) ^ n * cexp (2 * π * I * (n : ℂ) * v) *
        qParam τ ^ (n * (n + 1) / 2) / (1 - xCoord u * qParam τ ^ n) := by
  rw [zwegersMu]

/-- Shibukawa--Tsuchimi one-variable generalized $\mu$-function $\mu(u, v; \alpha; \tau)$
(`main.tex:338`). -/
noncomputable def genMu (u v α : ℂ) (τ : ℍ) : ℂ :=
  (cexp (π * I * α * (u - v)) / τ.jacobiOddTheta v) *
    ∑' n : ℤ, (-1 : ℂ) ^ n * cexp (2 * π * I * ((n : ℂ) + 1 / 2) * v) *
      qParam τ ^ (n * (n + 1) / 2) *
      (TauCeti.qPochhammerInf (xCoord u * qParam τ ^ (n + 1)) (qParam τ) /
        TauCeti.qPochhammerInf (xCoord (u - α * (τ : ℂ)) * qParam τ ^ (n + 1)) (qParam τ))

lemma genMu_def (u v α : ℂ) (τ : ℍ) :
    genMu u v α τ = (cexp (π * I * α * (u - v)) / τ.jacobiOddTheta v) *
      ∑' n : ℤ, (-1 : ℂ) ^ n * cexp (2 * π * I * ((n : ℂ) + 1 / 2) * v) *
        qParam τ ^ (n * (n + 1) / 2) *
        (TauCeti.qPochhammerInf (xCoord u * qParam τ ^ (n + 1)) (qParam τ) /
          TauCeti.qPochhammerInf (xCoord (u - α * (τ : ℂ)) * qParam τ ^ (n + 1)) (qParam τ)) := by
  rw [genMu]

/-- Zwegers' multivariable $\mu$-function $\mu_N(u_0, \dots, u_N; \tau)$ (`main.tex:392`). -/
noncomputable def multiMu {N : ℕ} (u : Fin (N + 1) → ℂ) (τ : ℍ) : ℂ :=
  ∑' n : Fin N → ℤ,
    (cexp (π * I * u 0) / (1 - xCoord (u 0) * qParam τ ^ intSum n)) *
      ∏ j : Fin N, ((-1 : ℂ) ^ (n j) * cexp (-2 * π * I * (n j : ℂ) * u (Fin.succ j)) *
        qParam τ ^ ((n j) * (n j + 1) / 2) / τ.jacobiOddTheta (u (Fin.succ j)))

lemma multiMu_def {N : ℕ} (u : Fin (N + 1) → ℂ) (τ : ℍ) :
    multiMu u τ = ∑' n : Fin N → ℤ,
      (cexp (π * I * u 0) / (1 - xCoord (u 0) * qParam τ ^ intSum n)) *
        ∏ j : Fin N, ((-1 : ℂ) ^ (n j) * cexp (-2 * π * I * (n j : ℂ) * u (Fin.succ j)) *
          qParam τ ^ ((n j) * (n j + 1) / 2) / τ.jacobiOddTheta (u (Fin.succ j))) := by
  rw [multiMu]

/-- Multivariable generalized $\mu$-function $\hat{\mu}_N(u_0, \dots, u_N; \alpha; \tau)$
(Definition 2, `main.tex:403`, with corrected numerator exponent $2\pi i (u_0 + \alpha\tau)$). -/
noncomputable def multiGenMu {N : ℕ} (u : Fin (N + 1) → ℂ) (α : ℂ) (τ : ℍ) : ℂ :=
  cexp (π * I * (α - 1) * sumVec u) *
    ∑' n : Fin N → ℤ,
      (TauCeti.qPochhammerInf (xCoord (u 0 + α * (τ : ℂ)) * qParam τ ^ intSum n) (qParam τ) /
        (cexp (-π * I * u 0) *
          TauCeti.qPochhammerInf (xCoord (u 0) * qParam τ ^ intSum n) (qParam τ))) *
        ∏ j : Fin N, ((-1 : ℂ) ^ (n j) * cexp (-2 * π * I * (n j : ℂ) * u (Fin.succ j)) *
          qParam τ ^ ((n j) * (n j + 1) / 2) / τ.jacobiOddTheta (u (Fin.succ j)))

lemma multiGenMu_def {N : ℕ} (u : Fin (N + 1) → ℂ) (α : ℂ) (τ : ℍ) :
    multiGenMu u α τ = cexp (π * I * (α - 1) * sumVec u) *
      ∑' n : Fin N → ℤ,
        (TauCeti.qPochhammerInf (xCoord (u 0 + α * (τ : ℂ)) * qParam τ ^ intSum n) (qParam τ) /
          (cexp (-π * I * u 0) *
            TauCeti.qPochhammerInf (xCoord (u 0) * qParam τ ^ intSum n) (qParam τ))) *
          ∏ j : Fin N, ((-1 : ℂ) ^ (n j) * cexp (-2 * π * I * (n j : ℂ) * u (Fin.succ j)) *
            qParam τ ^ ((n j) * (n j + 1) / 2) / τ.jacobiOddTheta (u (Fin.succ j))) := by
  rw [multiGenMu]

/-- Vector-valued multivariable $\mu$-function $M_N(u_0, \dots, u_N; \tau)$ (`main.tex:565`). -/
noncomputable def vecMu {N : ℕ} (u : Fin (N + 1) → ℂ) (τ : ℍ) : Fin N → ℂ :=
  fun k ↦ (-1 : ℂ) ^ (k : ℕ) *
    cexp (-2 * π * I * (k : ℂ) * sumVec u / (N : ℂ) -
      π * I * (k : ℂ) ^ 2 * (τ : ℂ) / (N : ℂ)) *
    multiMu (Function.update u 0 (u 0 + (k : ℂ) * (τ : ℂ))) τ

@[simp]
lemma vecMu_apply {N : ℕ} (u : Fin (N + 1) → ℂ) (τ : ℍ) (k : Fin N) :
    vecMu u τ k = (-1 : ℂ) ^ (k : ℕ) *
      cexp (-2 * π * I * (k : ℂ) * sumVec u / (N : ℂ) -
        π * I * (k : ℂ) ^ 2 * (τ : ℂ) / (N : ℂ)) *
      multiMu (Function.update u 0 (u 0 + (k : ℂ) * (τ : ℂ))) τ := by
  rw [vecMu]

/-- Shifted theta function $\nu_{N,k}(u_0, \dots, u_N; \tau)$ (`main.tex:621`). -/
noncomputable def nuShift {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) (k : ℤ) (τ : ℍ) : ℂ :=
  ∑' n : Fin (N - 1) → ℤ,
    cexp (π * I *
        (∑ i : Fin (N - 1), ∑ j : Fin (N - 1),
          ((n i : ℂ) + (k : ℂ) / (N : ℂ)) * (sHat N i j : ℂ) *
            ((n j : ℂ) + (k : ℂ) / (N : ℂ))) * (τ : ℂ) +
      2 * π * I * ∑ j : Fin (N - 1), vVec hN u j * ((n j : ℂ) + (k : ℂ) / (N : ℂ)))

lemma nuShift_def {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) (k : ℤ) (τ : ℍ) :
    nuShift hN u k τ = ∑' n : Fin (N - 1) → ℤ,
      cexp (π * I *
          (∑ i : Fin (N - 1), ∑ j : Fin (N - 1),
            ((n i : ℂ) + (k : ℂ) / (N : ℂ)) * (sHat N i j : ℂ) *
              ((n j : ℂ) + (k : ℂ) / (N : ℂ))) * (τ : ℂ) +
        2 * π * I * ∑ j : Fin (N - 1), vVec hN u j * ((n j : ℂ) + (k : ℂ) / (N : ℂ))) := by
  rw [nuShift]

/-- Vector-valued translation error $\Phi_N(u_0, \dots, u_N; z; \tau)$ (`main.tex:619`). -/
noncomputable def phiVec {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) (z : ℂ) (τ : ℍ) :
    Fin N → ℂ :=
  let scalar := I * ModularForm.eta (τ : ℂ) ^ 3 * τ.jacobiOddTheta z *
    τ.jacobiOddTheta (z - u 0 + u ⟨1, by omega⟩) /
    (τ.jacobiOddTheta (z - u 0) * τ.jacobiOddTheta (z + u ⟨1, by omega⟩) *
      ∏ j : Fin (N + 1), τ.jacobiOddTheta (u j))
  fun k ↦ scalar * nuShift hN u (k : ℤ) τ

@[simp]
lemma phiVec_apply {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) (z : ℂ) (τ : ℍ) (k : Fin N) :
    phiVec hN u z τ k = (I * ModularForm.eta (τ : ℂ) ^ 3 * τ.jacobiOddTheta z *
      τ.jacobiOddTheta (z - u 0 + u ⟨1, by omega⟩) /
      (τ.jacobiOddTheta (z - u 0) * τ.jacobiOddTheta (z + u ⟨1, by omega⟩) *
        ∏ j : Fin (N + 1), τ.jacobiOddTheta (u j))) * nuShift hN u (k : ℤ) τ := by
  rw [phiVec]

/-- Vector-valued non-holomorphic error $R_N(u; \tau)$ (`main.tex:651`). -/
noncomputable def vecR {N : ℕ} (hN : 0 < N) (u : ℂ) (τ : ℍ) : Fin N → ℂ :=
  fun k ↦ (-1 : ℂ) ^ (k : ℕ) *
    cexp (-2 * π * I * (k : ℂ) * u / (N : ℂ)) *
    cexp (-π * I * (k : ℂ) ^ 2 * (τ : ℂ) / (N : ℂ)) *
    ModularForm.zwegersR (u + (k : ℂ) * (τ : ℂ) + ((N : ℂ) + 1) / 2)
      ⟨(N : ℂ) * (τ : ℂ), by
        simpa [mul_im] using mul_pos (Nat.cast_pos.mpr hN) τ.im_pos⟩

@[simp]
lemma vecR_apply {N : ℕ} (hN : 0 < N) (u : ℂ) (τ : ℍ) (k : Fin N) :
    vecR hN u τ k = (-1 : ℂ) ^ (k : ℕ) *
      cexp (-2 * π * I * (k : ℂ) * u / (N : ℂ)) *
      cexp (-π * I * (k : ℂ) ^ 2 * (τ : ℂ) / (N : ℂ)) *
      ModularForm.zwegersR (u + (k : ℂ) * (τ : ℂ) + ((N : ℂ) + 1) / 2)
        ⟨(N : ℂ) * (τ : ℂ), by
          simpa [mul_im] using mul_pos (Nat.cast_pos.mpr hN) τ.im_pos⟩ := by
  rw [vecR]

/-- Modular completion $\widetilde{M}_N = M_N + \frac{i}{2} R_N$ (`main.tex:653`). -/
noncomputable def vecMuCompletion {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) (τ : ℍ) :
    Fin N → ℂ :=
  vecMu u τ + (I / 2) • vecR hN (sumVec u) τ

@[simp]
lemma vecMuCompletion_apply {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) (τ : ℍ) (k : Fin N) :
    vecMuCompletion hN u τ k = vecMu u τ k + (I / 2) * vecR hN (sumVec u) τ k := by
  rw [vecMuCompletion]; rfl

/-- Modular completion $\widetilde{\mu}_N$ (`main.tex:1716`). -/
noncomputable def multiMuCompletion {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) (τ : ℍ) : ℂ :=
  multiMu u τ + (I / 2) * ModularForm.zwegersR (sumVec u + ((N : ℂ) + 1) / 2)
    ⟨(N : ℂ) * (τ : ℂ), by
      simpa [mul_im] using mul_pos (Nat.cast_pos.mpr hN) τ.im_pos⟩

lemma multiMuCompletion_def {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) (τ : ℍ) :
    multiMuCompletion hN u τ = multiMu u τ +
      (I / 2) * ModularForm.zwegersR (sumVec u + ((N : ℂ) + 1) / 2)
        ⟨(N : ℂ) * (τ : ℂ), by
          simpa [mul_im] using mul_pos (Nat.cast_pos.mpr hN) τ.im_pos⟩ := by
  rw [multiMuCompletion]

/-- Diagonal matrix $[\delta_{jk} \zeta_N^k]$ (`main.tex:570`). -/
noncomputable def diagZetaMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun k : Fin N ↦ zetaRoot N ^ (k : ℕ)

@[simp]
lemma diagZetaMatrix_mulVec {N : ℕ} (v : Fin N → ℂ) (j : Fin N) :
    (diagZetaMatrix N *ᵥ v) j = zetaRoot N ^ (j : ℕ) * v j := by
  rw [diagZetaMatrix, Matrix.mulVec_diagonal]

/-- Diagonal matrix $[\delta_{jk} \zeta_N^{-k}]$ (`main.tex:1415`). -/
noncomputable def diagZetaInvMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun k : Fin N ↦ zetaRoot N ^ (-(k : ℤ))

@[simp]
lemma diagZetaInvMatrix_mulVec {N : ℕ} (v : Fin N → ℂ) (j : Fin N) :
    (diagZetaInvMatrix N *ᵥ v) j = zetaRoot N ^ (-(j : ℤ)) * v j := by
  rw [diagZetaInvMatrix, Matrix.mulVec_diagonal]

/-- Diagonal $T$-transformation matrix $[\delta_{jk} (-1)^k \zeta_{2N}^{k^2}]$ (`main.tex:633`). -/
noncomputable def diagTMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun k : Fin N ↦ (-1 : ℂ) ^ (k : ℕ) * zetaRoot (2 * N) ^ ((k : ℕ) ^ 2)

@[simp]
lemma diagTMatrix_mulVec {N : ℕ} (v : Fin N → ℂ) (j : Fin N) :
    (diagTMatrix N *ᵥ v) j = (-1 : ℂ) ^ (j : ℕ) * zetaRoot (2 * N) ^ ((j : ℕ) ^ 2) * v j := by
  rw [diagTMatrix, Matrix.mulVec_diagonal]

/-- Conjugate diagonal $T$-transformation matrix $[\delta_{jk} (-1)^k \zeta_{2N}^{-k^2}]$
(`main.tex:1434`). -/
noncomputable def diagTInvMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun k : Fin N ↦ (-1 : ℂ) ^ (k : ℕ) * zetaRoot (2 * N) ^ (-((k : ℕ) ^ 2 : ℤ))

@[simp]
lemma diagTInvMatrix_mulVec {N : ℕ} (v : Fin N → ℂ) (j : Fin N) :
    (diagTInvMatrix N *ᵥ v) j =
      (-1 : ℂ) ^ (j : ℕ) * zetaRoot (2 * N) ^ (-((j : ℕ) ^ 2 : ℤ)) * v j := by
  rw [diagTInvMatrix, Matrix.mulVec_diagonal]

/-- Downward cyclic shift permutation matrix sending $(v_0, \dots, v_{N-1})$ to
$(v_{N-1}, v_0, \dots, v_{N-2})$ (`main.tex:588-595`). -/
def cyclicShiftMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k ↦ if (k.1 + 1) % N = j.1 then 1 else 0

lemma cyclicShiftMatrix_mulVec {N : ℕ} (hN : 0 < N) (v : Fin N → ℂ) (j : Fin N) :
    (cyclicShiftMatrix N *ᵥ v) j = v ⟨(j.1 + N - 1) % N, Nat.mod_lt _ hN⟩ := by
  classical
  let k₀ : Fin N := ⟨(j.1 + N - 1) % N, Nat.mod_lt _ hN⟩
  have hk₀ : ∀ k : Fin N, ((k.1 + 1) % N = j.1) ↔ k = k₀ := fun k ↦ by
    constructor
    · intro h
      ext; dsimp [k₀]
      have hj : j.1 < N := j.isLt
      have hk : k.1 < N := k.isLt
      rcases lt_or_ge (k.1 + 1) N with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at h
        rw [← h, show k.1 + 1 + N - 1 = k.1 + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hk]
      · have hk_eq : k.1 = N - 1 := by omega
        rw [hk_eq, Nat.sub_add_cancel hN, Nat.mod_self] at h
        rw [← h, zero_add, Nat.mod_eq_of_lt (by omega : N - 1 < N), hk_eq]
    · intro h; subst h; dsimp [k₀]
      have hj : j.1 < N := j.isLt
      by_cases hj0 : j.1 = 0
      · simp [hj0, Nat.sub_add_cancel hN]
      · have hj1 : j.1 - 1 < N := by omega
        rw [show j.1 + N - 1 = (j.1 - 1) + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hj1, Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0),
          Nat.mod_eq_of_lt hj]
  rw [cyclicShiftMatrix, Matrix.mulVec]
  simp only [dotProduct, Matrix.of_apply, hk₀, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

/-- Upward cyclic shift permutation matrix sending $(v_0, \dots, v_{N-1})$ to
$(v_1, \dots, v_{N-1}, v_0)$ (`main.tex:1421-1427`). -/
def upShiftMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k ↦ if (j.1 + 1) % N = k.1 then 1 else 0

lemma upShiftMatrix_mulVec {N : ℕ} (hN : 0 < N) (v : Fin N → ℂ) (j : Fin N) :
    (upShiftMatrix N *ᵥ v) j = v ⟨(j.1 + 1) % N, Nat.mod_lt _ hN⟩ := by
  classical
  let k₀ : Fin N := ⟨(j.1 + 1) % N, Nat.mod_lt _ hN⟩
  have hk₀ : ∀ k : Fin N, ((j.1 + 1) % N = k.1) ↔ k = k₀ := fun k ↦ by
    constructor
    · intro h; ext; exact h.symm
    · intro h; subst h; rfl
  rw [upShiftMatrix, Matrix.mulVec]
  simp only [dotProduct, Matrix.of_apply, hk₀, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

/-- Discrete Fourier matrix $Z_N = [\zeta_N^{-jk}]_{j,k=0}^{N-1}$ (`main.tex:637, 1734`). -/
noncomputable def fourierMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k ↦ zetaRoot N ^ (-((j.1 * k.1 : ℕ) : ℤ))

@[simp]
lemma fourierMatrix_apply (N : ℕ) (j k : Fin N) :
    fourierMatrix N j k = zetaRoot N ^ (-((j.1 * k.1 : ℕ) : ℤ)) := by
  rw [fourierMatrix, Matrix.of_apply]

/-- Conjugate discrete Fourier matrix $Z_N^* = [\zeta_N^{jk}]_{j,k=0}^{N-1}$ (`main.tex:1440`). -/
noncomputable def conjFourierMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k ↦ zetaRoot N ^ (j.1 * k.1)

@[simp]
lemma conjFourierMatrix_apply (N : ℕ) (j k : Fin N) :
    conjFourierMatrix N j k = zetaRoot N ^ (j.1 * k.1) := by
  rw [conjFourierMatrix, Matrix.of_apply]

/-- Analytic $q$-Borel transform $\mathcal{B}_q(c)(\xi) = \sum_{n=0}^\infty c_n q^{n(n-1)/2} \xi^n$
(`main.tex:246`). -/
noncomputable def qBorel (q : ℂ) (c : ℕ → ℂ) (ξ : ℂ) : ℂ :=
  ∑' n : ℕ, c n * q ^ (n * (n - 1) / 2) * ξ ^ n

lemma qBorel_def (q : ℂ) (c : ℕ → ℂ) (ξ : ℂ) :
    qBorel q c ξ = ∑' n : ℕ, c n * q ^ (n * (n - 1) / 2) * ξ ^ n := by
  rw [qBorel]

/-- Analytic $N$-th order $q$-Borel transform $\mathcal{B}_q^N(c)(\xi) = \mathcal{B}_{q^N}(c)(\xi)$
(`main.tex:702`). -/
noncomputable def qBorelOrder (N : ℕ) (q : ℂ) (c : ℕ → ℂ) (ξ : ℂ) : ℂ :=
  ∑' n : ℕ, c n * q ^ (N * (n * (n - 1) / 2)) * ξ ^ n

lemma qBorelOrder_def (N : ℕ) (q : ℂ) (c : ℕ → ℂ) (ξ : ℂ) :
    qBorelOrder N q c ξ = ∑' n : ℕ, c n * q ^ (N * (n * (n - 1) / 2)) * ξ ^ n := by
  rw [qBorelOrder]

lemma qBorelOrder_eq_qBorel_pow (N : ℕ) (q : ℂ) (c : ℕ → ℂ) (ξ : ℂ) :
    qBorelOrder N q c ξ = qBorel (q ^ N) c ξ := by
  simp only [qBorelOrder_def, qBorel_def, ← pow_mul, mul_comm N]

/-- Formal $q$-Borel transform on power series `PowerSeries ℂ`. -/
noncomputable def qBorelSeries (q : ℂ) (g : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff n g * q ^ (n * (n - 1) / 2)

@[simp]
lemma coeff_qBorelSeries (q : ℂ) (g : PowerSeries ℂ) (n : ℕ) :
    PowerSeries.coeff n (qBorelSeries q g) = PowerSeries.coeff n g * q ^ (n * (n - 1) / 2) := by
  rw [qBorelSeries, PowerSeries.coeff_mk]

/-- Formal $N$-th order $q$-Borel transform on power series `PowerSeries ℂ`. -/
noncomputable def qBorelOrderSeries (N : ℕ) (q : ℂ) (g : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff n g * q ^ (N * (n * (n - 1) / 2))

@[simp]
lemma coeff_qBorelOrderSeries (N : ℕ) (q : ℂ) (g : PowerSeries ℂ) (n : ℕ) :
    PowerSeries.coeff n (qBorelOrderSeries N q g) =
      PowerSeries.coeff n g * q ^ (N * (n * (n - 1) / 2)) := by
  rw [qBorelOrderSeries, PowerSeries.coeff_mk]

/-- First-order $q$-Laplace transform $\mathcal{L}_q(g)(x; \lambda)$ (`main.tex:246`). -/
noncomputable def qLaplace (q : ℂ) (g : ℂ → ℂ) (x lam : ℂ) : ℂ :=
  ∑' n : ℤ, g (lam * q ^ n) / QCalculus.qThetaSeries q (lam * q ^ n / x)

lemma qLaplace_def (q : ℂ) (g : ℂ → ℂ) (x lam : ℂ) :
    qLaplace q g x lam =
      ∑' n : ℤ, g (lam * q ^ n) / QCalculus.qThetaSeries q (lam * q ^ n / x) := by
  rw [qLaplace]

/-- $N$-th order $q$-Laplace transform $\mathcal{L}_q^N(g)(\lambda_0, \dots, \lambda_N)$
(`main.tex:703`). -/
noncomputable def qLaplaceOrder {N : ℕ} (q : ℂ) (g : ℂ → ℂ) (lam : Fin (N + 1) → ℂ) : ℂ :=
  ∑' n : Fin N → ℤ, g (lam 0 * q ^ intSum n) *
    ∏ j : Fin N, (lam (Fin.castSucc j) / lam (Fin.succ j)) ^ (n j) *
      q ^ (n j * (n j - 1) / 2) /
      QCalculus.qThetaSeries q (lam (Fin.castSucc j) / lam (Fin.succ j))

lemma qLaplaceOrder_def {N : ℕ} (q : ℂ) (g : ℂ → ℂ) (lam : Fin (N + 1) → ℂ) :
    qLaplaceOrder q g lam = ∑' n : Fin N → ℤ, g (lam 0 * q ^ intSum n) *
      ∏ j : Fin N, (lam (Fin.castSucc j) / lam (Fin.succ j)) ^ (n j) *
        q ^ (n j * (n j - 1) / 2) /
        QCalculus.qThetaSeries q (lam (Fin.castSucc j) / lam (Fin.succ j)) := by
  rw [qLaplaceOrder]

/-- The multivariable $q$-series $f_N(x_0, \dots, x_N; a; q)$ (`main.tex:798`). -/
noncomputable def fMulti {N : ℕ} (x : Fin (N + 1) → ℂ) (a q : ℂ) : ℂ :=
  ∑' n : Fin N → ℤ,
    (TauCeti.qPochhammerInf (-a * x 0 * q ^ intSum n) q /
      TauCeti.qPochhammerInf (-x 0 * q ^ intSum n) q) *
      ∏ j : Fin N, x (Fin.succ j) ^ (-(n j)) * q ^ (n j * (n j + 1) / 2) /
        QCalculus.qThetaSeries q (x (Fin.succ j))

lemma fMulti_def {N : ℕ} (x : Fin (N + 1) → ℂ) (a q : ℂ) :
    fMulti x a q = ∑' n : Fin N → ℤ,
      (TauCeti.qPochhammerInf (-a * x 0 * q ^ intSum n) q /
        TauCeti.qPochhammerInf (-x 0 * q ^ intSum n) q) *
        ∏ j : Fin N, x (Fin.succ j) ^ (-(n j)) * q ^ (n j * (n j + 1) / 2) /
          QCalculus.qThetaSeries q (x (Fin.succ j)) := by
  rw [fMulti]

/-- Confluent multivariable $q$-hypergeometric function ${}_N\tilde{\phi}_M$
(`main.tex:1954-1965`). -/
noncomputable def tildePhi (N M : ℕ) (a : Fin (N + 1) → ℂ) (b : Fin M → ℂ) (q : ℂ)
    (x : Fin (N - M + 1) → ℂ) : ℂ :=
  ∑ j : Fin (N + 1),
    (((∏ s : Fin M, TauCeti.qPochhammerInf (b s * q / a j) q) *
        ∏ r : Fin N, TauCeti.qPochhammerInf (a (j.succAbove r)) q) /
      ((∏ s : Fin M, TauCeti.qPochhammerInf (b s * q) q) *
        ∏ r : Fin N, TauCeti.qPochhammerInf (a (j.succAbove r) / a j) q)) *
    (∏ l : Fin (N - M + 1),
      QCalculus.qThetaSeries q (-a j * x l) / QCalculus.qThetaSeries q (-x l)) *
    ∑' m : ℕ,
      (TauCeti.qPochhammer (a j) q m *
        (∏ s : Fin M, TauCeti.qPochhammer (a j / b s) q m) /
        ∏ r : Fin (N + 1), TauCeti.qPochhammer (a j * q / a r) q m) *
      ((∏ s : Fin M, b s) * q ^ (N + 1) /
        ((∏ r : Fin (N + 1), a r) * ∏ l : Fin (N - M + 1), x l)) ^ m

lemma tildePhi_def (N M : ℕ) (a : Fin (N + 1) → ℂ) (b : Fin M → ℂ) (q : ℂ)
    (x : Fin (N - M + 1) → ℂ) :
    tildePhi N M a b q x = ∑ j : Fin (N + 1),
      (((∏ s : Fin M, TauCeti.qPochhammerInf (b s * q / a j) q) *
          ∏ r : Fin N, TauCeti.qPochhammerInf (a (j.succAbove r)) q) /
        ((∏ s : Fin M, TauCeti.qPochhammerInf (b s * q) q) *
          ∏ r : Fin N, TauCeti.qPochhammerInf (a (j.succAbove r) / a j) q)) *
      (∏ l : Fin (N - M + 1),
        QCalculus.qThetaSeries q (-a j * x l) / QCalculus.qThetaSeries q (-x l)) *
      ∑' m : ℕ,
        (TauCeti.qPochhammer (a j) q m *
          (∏ s : Fin M, TauCeti.qPochhammer (a j / b s) q m) /
          ∏ r : Fin (N + 1), TauCeti.qPochhammer (a j * q / a r) q m) *
        ((∏ s : Fin M, b s) * q ^ (N + 1) /
          ((∏ r : Fin (N + 1), a r) * ∏ l : Fin (N - M + 1), x l)) ^ m := by
  rw [tildePhi]

end

end Papers.arxiv_2503_11955
