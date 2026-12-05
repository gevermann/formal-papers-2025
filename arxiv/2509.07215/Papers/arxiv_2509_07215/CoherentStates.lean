module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro R. Urzúa, "Construction of the
   Jaynes-Cummings interaction over the finite two-dimensional oscillator", arXiv:2509.07215
   (v1), https://arxiv.org/abs/2509.07215. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SymmetricFock.Basic
public import PaperLib.Analysis.SymmetricFock.CreationAnnihilation
public import PaperLib.Analysis.SymmetricFock.NumberOperator
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2509_07215.FiniteOscillator

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Ladder Actions, Contraction Limit, and Finite $\mathfrak{su}(2)$ Coherent States

Formalization of the second half of Section 2 (`\label{finite_osc}`, `main.tex:93-136`) of
`arXiv:2509.07215v1` under standard Lean axioms.

## Main declarations

- Shift & raising: `spinPlus_toEuclideanLin_fockKet`, `spinMinus_toEuclideanLin_fockKet`,
  `spinPlus_pow_toEuclideanLin_fockKet_zero`, `fockKet_eq_spinPlus_pow_repaired`,
  `fockKet_ne_literal_eq9`.
- Scaled bosonic & limit: `scaledCreate`, `scaledAnnihil`, `modeNumberOp_comm_scaledCreate`,
  `modeNumberOp_comm_scaledAnnihil`, `scaledAnnihil_comm_scaledCreate_repaired`,
  `scaledCreate_comm_scaledAnnihil_literal_false`, `fockBasis1D`, `createOp_fockBasis1D`,
  `annihilOp_fockBasis1D`, `tendsto_scaledCreate_coeff_atTop`,
  `tendsto_scaledAnnihil_coeff_atTop`, `tendsto_scaledComm_atTop`.
- Coherent states: `coherentCoeff`, `finiteCoherentState`, `finiteCoherentState_eq_exp_I_spinY`,
  `exp_neg_spinY_not_normalized`, `exp_neg_I_spinY_ne_finiteCoherentState`, `coherentModeProb`,
  `sum_coherentModeProb_eq_one`, `isNormalizedState_finiteCoherentState`,
  `expectationValue_modeNumberOp_finiteCoherentState`, `sum_coherentModeProb_ne_mean_literal`.

## Source correspondence & errata

- `main.tex:94-100` (`\label{Jpm}`, Eqs. 8–9): Eq. 9 writes $\sqrt{2^n\binom{2j}{n}}$ for
  $(n!\sqrt{\binom{2j}{n}})^{-1}$ (`fockKet_eq_spinPlus_pow_repaired`, `fockKet_ne_literal_eq9`).
- `main.tex:102-110` (`\label{AJmap}`, Eqs. 10–11): reverses $[\hat{A}, \hat{A}^\dagger]$
  (`scaledAnnihil_comm_scaledCreate_repaired`, `scaledCreate_comm_scaledAnnihil_literal_false`).
- `main.tex:113-135` (`\label{coh_a}`, Eqs. 12–15): Eq. 12 omits $\mathrm{i}$
  and flips sign (`exp_neg_spinY_not_normalized`, `exp_neg_I_spinY_ne_finiteCoherentState`);
  `main.tex:132` omits $n$ inside $\sum p_n^2$ (`sum_coherentModeProb_ne_mean_literal`).
-/

public section

open Complex Filter Matrix
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix.Norms.Operator Topology

namespace Papers.arxiv_2509_07215

/-! ### 1. Shift Operator Actions and Iterated Raising Formula -/

/-- Matrix entry extraction via basis kets: $\langle j, i | M | j, k \rangle = M_{i, k}$. -/
@[simp] lemma inner_fockKet_toEuclideanLin {d : ℕ}
    (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (i k : Fin (d + 1)) :
    ⟪fockKet d i, M.toEuclideanLin (fockKet d k)⟫_ℂ = M i k := by
  rw [fockKet_def, EuclideanSpace.inner_single_left, map_one, one_mul, Matrix.toLpLin_apply,
    WithLp.ofLp_toLp, Matrix.mulVec_apply, dotProduct]; simp [fockKet_apply]

/-- Complete piecewise action of $\hat{J}_+$ on `fockKet d n`. -/
theorem spinPlus_toEuclideanLin_fockKet (d : ℕ) (n : Fin (d + 1)) :
    (spinPlus d).toEuclideanLin (fockKet d n) = if hn : (n : ℕ) < d then
      ((Real.sqrt (((n : ℕ) + 1 : ℝ) * ((d - (n : ℕ) : ℕ) : ℝ)) : ℝ) : ℂ) •
        fockKet d ⟨(n : ℕ) + 1, Nat.succ_lt_succ hn⟩ else 0 := by
  ext i; simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_apply, dotProduct,
    Matrix.row_apply, fockKet_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, spinPlus_apply]; by_cases hn : (n : ℕ) < d
  · simp only [hn, ↓reduceDIte, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, fockKet_apply]
    by_cases hi : i = ⟨(n : ℕ) + 1, Nat.succ_lt_succ hn⟩
    · subst hi; simp
    · simp [hi, show (i : ℕ) ≠ (n : ℕ) + 1 from fun h ↦ hi (Fin.ext h)]
  · simp [hn, show (i : ℕ) ≠ (n : ℕ) + 1 by have := n.isLt; have := i.isLt; omega]

/-- Action of $\hat{J}_+$ on `fockKet d n` when `n < d`. -/
theorem spinPlus_toEuclideanLin_fockKet_of_lt {d : ℕ} {n : Fin (d + 1)} (hn : (n : ℕ) < d) :
    (spinPlus d).toEuclideanLin (fockKet d n) =
      ((Real.sqrt (((n : ℕ) + 1 : ℝ) * ((d - (n : ℕ) : ℕ) : ℝ)) : ℝ) : ℂ) •
        fockKet d ⟨(n : ℕ) + 1, Nat.succ_lt_succ hn⟩ := by
  simp [spinPlus_toEuclideanLin_fockKet, hn]

/-- Action of $\hat{J}_+$ on the top basis ket `fockKet d ⟨d, _⟩` vanishes. -/
theorem spinPlus_toEuclideanLin_fockKet_last (d : ℕ) :
    (spinPlus d).toEuclideanLin (fockKet d ⟨d, Nat.lt_succ_self d⟩) = 0 := by
  simp [spinPlus_toEuclideanLin_fockKet]

/-- Complete piecewise action of $\hat{J}_-$ on `fockKet d n`. -/
theorem spinMinus_toEuclideanLin_fockKet (d : ℕ) (n : Fin (d + 1)) :
    (spinMinus d).toEuclideanLin (fockKet d n) = if hn : 0 < (n : ℕ) then
      ((Real.sqrt (((n : ℕ) : ℝ) * ((d - (n : ℕ) + 1 : ℕ) : ℝ)) : ℝ) : ℂ) •
        fockKet d ⟨(n : ℕ) - 1, by omega⟩ else 0 := by
  ext i; simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_apply, dotProduct,
    Matrix.row_apply, fockKet_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, spinMinus_apply]; by_cases hn : 0 < (n : ℕ)
  · simp only [hn, ↓reduceDIte, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, fockKet_apply]
    by_cases hi : i = ⟨(n : ℕ) - 1, by omega⟩
    · have h1 : (i : ℕ) + 1 = (n : ℕ) := by rw [hi]; simp; omega
      rw [ite_eq_left h1, ite_eq_left hi, mul_one, show ((i : ℕ) : ℝ) + 1 = n by
          exact_mod_cast h1, show d - (i : ℕ) = d - (n : ℕ) + 1 by
          have := n.isLt; rw [hi]; simp; omega]
    · simp [hi, show (i : ℕ) + 1 ≠ (n : ℕ) from fun h ↦ hi (Fin.ext (by simp; omega))]
  · simp [hn, show (i : ℕ) + 1 ≠ (n : ℕ) by omega]

/-- Action of $\hat{J}_-$ on `fockKet d n` when `0 < n`. -/
theorem spinMinus_toEuclideanLin_fockKet_of_pos {d : ℕ} {n : Fin (d + 1)} (hn : 0 < (n : ℕ)) :
    (spinMinus d).toEuclideanLin (fockKet d n) =
      ((Real.sqrt (((n : ℕ) : ℝ) * ((d - (n : ℕ) + 1 : ℕ) : ℝ)) : ℝ) : ℂ) •
        fockKet d ⟨(n : ℕ) - 1, by omega⟩ := by
  simp [spinMinus_toEuclideanLin_fockKet, hn]

/-- Action of $\hat{J}_-$ on the ground basis ket `fockKet d 0` vanishes. -/
theorem spinMinus_toEuclideanLin_fockKet_zero (d : ℕ) :
    (spinMinus d).toEuclideanLin (fockKet d 0) = 0 := by simp [spinMinus_toEuclideanLin_fockKet]

private lemma sqrt_mul_sqrt_eq_nat_mul_sqrt {a b c d : ℕ} (h : a * b = c ^ 2 * d) :
    Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ) = (c : ℝ) * Real.sqrt (d : ℝ) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg _), show (a : ℝ) * b = (c : ℝ) ^ 2 * d by
    exact_mod_cast h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]

private lemma sqrt_raise_mul_sqrt_choose (d k : ℕ) :
    Real.sqrt (((k : ℝ) + 1) * ((d - k : ℕ) : ℝ)) * Real.sqrt (d.choose k : ℝ) =
      ((k : ℝ) + 1) * Real.sqrt (d.choose (k + 1) : ℝ) := by
  simpa using sqrt_mul_sqrt_eq_nat_mul_sqrt (a := (k + 1) * (d - k)) (b := d.choose k)
    (c := k + 1) (d := d.choose (k + 1)) (by
      rw [mul_assoc, mul_comm (d - k), ← Nat.choose_succ_right_eq]; ring)

/-- Iterated raising action:
$(\hat{J}_+)^k |j, 0\rangle = k! \sqrt{\binom{d}{k}} |j, k\rangle$ for $k \le d$. -/
theorem spinPlus_pow_toEuclideanLin_fockKet_zero (d : ℕ) {k : ℕ} (hk : k ≤ d) :
    ((spinPlus d) ^ k).toEuclideanLin (fockKet d 0) =
      (((k.factorial : ℝ) * Real.sqrt (d.choose k : ℝ)) : ℂ) •
        fockKet d ⟨k, Nat.lt_succ_of_le hk⟩ := by
  induction k with
  | zero => simp [Matrix.toLpLin_one]
  | succ m ih =>
    rw [pow_succ', (by
        change ((spinPlus d * spinPlus d ^ m).toLpLin 2 2) (fockKet d 0) = _
        rw [Matrix.toLpLin_mul (q := 2)]; rfl :
      (spinPlus d * spinPlus d ^ m).toEuclideanLin (fockKet d 0) =
        (spinPlus d).toEuclideanLin ((spinPlus d ^ m).toEuclideanLin (fockKet d 0))),
      ih (Nat.le_of_succ_le hk), map_smul, spinPlus_toEuclideanLin_fockKet_of_lt hk, smul_smul]
    refine congrArg (· • fockKet d ⟨m + 1, Nat.succ_lt_succ hk⟩) ?_
    simp only [← Complex.ofReal_mul]
    congr 1; simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [mul_assoc, mul_comm (Real.sqrt _), ← mul_assoc, mul_assoc (m.factorial : ℝ),
      sqrt_raise_mul_sqrt_choose]; ring

/-- Repaired iterated raising formula:
$|j, k\rangle = \left(k!\sqrt{\binom{d}{k}}\right)^{-1} (\hat{J}_+)^k |j, 0\rangle$. -/
theorem fockKet_eq_spinPlus_pow_repaired (d : ℕ) {k : ℕ} (hk : k ≤ d) :
    fockKet d ⟨k, Nat.lt_succ_of_le hk⟩ =
      ((((k.factorial : ℝ) * Real.sqrt (d.choose k : ℝ))⁻¹ : ℝ) : ℂ) •
        ((spinPlus d) ^ k).toEuclideanLin (fockKet d 0) := by
  have hpos : (0 : ℝ) < k.factorial * Real.sqrt (d.choose k : ℝ) := mul_pos
    (Nat.cast_pos.mpr k.factorial_pos) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos hk)))
  rw [spinPlus_pow_toEuclideanLin_fockKet_zero d hk, smul_smul]
  simp only [← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one, one_smul]

/-- Case 1 counterexample refuting the unnormalized factor $\sqrt{2^k\binom{d}{k}}$ at $k = 1$. -/
theorem fockKet_ne_literal_eq9 {d : ℕ} (hd : 1 ≤ d) :
    ((Real.sqrt ((2 : ℝ) ^ 1 * (d.choose 1 : ℝ)) : ℝ) : ℂ) •
        ((spinPlus d) ^ 1).toEuclideanLin (fockKet d 0) ≠
      fockKet d ⟨1, Nat.lt_succ_of_le hd⟩ := by
  intro heq; rw [spinPlus_pow_toEuclideanLin_fockKet_zero d hd, smul_smul] at heq
  have hk := congrArg (fun v : _ ↦ v.ofLp ⟨1, Nat.lt_succ_of_le hd⟩) heq
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, fockKet_apply, ↓reduceIte, mul_one,
    pow_one, Nat.choose_one_right, Nat.factorial_one, Nat.cast_one] at hk
  have hre : Real.sqrt (2 * (d : ℝ)) * (1 * Real.sqrt (d : ℝ)) = 1 := by exact_mod_cast hk
  rw [one_mul, Real.sqrt_mul (by norm_num), mul_assoc,
    Real.mul_self_sqrt (Nat.cast_nonneg d)] at hre
  nlinarith [show (1 : ℝ) ≤ d by exact_mod_cast hd,
    show (1 : ℝ) < Real.sqrt 2 from Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)]

/-! ### 2. Scaled Bosonic Operators, Commutators, and Contraction Limit -/

/-- Scaled creation matrix $\hat{A}^\dagger = \frac{\hat{J}_+}{\sqrt{d}}$. -/
noncomputable def scaledCreate (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) • spinPlus d

/-- Definitional expansion of `scaledCreate`. -/
lemma scaledCreate_def (d : ℕ) :
    scaledCreate d = (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) • spinPlus d := by rfl

/-- Entrywise evaluation of `scaledCreate`. -/
@[simp, grind =] lemma scaledCreate_apply (d : ℕ) (i k : Fin (d + 1)) :
    scaledCreate d i k = (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * spinPlus d i k := by rfl

/-- Scaled annihilation matrix $\hat{A} = \frac{\hat{J}_-}{\sqrt{d}}$. -/
noncomputable def scaledAnnihil (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) • spinMinus d

/-- Definitional expansion of `scaledAnnihil`. -/
lemma scaledAnnihil_def (d : ℕ) :
    scaledAnnihil d = (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) • spinMinus d := by rfl

/-- Entrywise evaluation of `scaledAnnihil`. -/
@[simp, grind =] lemma scaledAnnihil_apply (d : ℕ) (i k : Fin (d + 1)) :
    scaledAnnihil d i k = (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * spinMinus d i k := by rfl

/-- Conjugate transpose of `scaledCreate d` is `scaledAnnihil d`. -/
@[simp] lemma conjTranspose_scaledCreate (d : ℕ) : (scaledCreate d)ᴴ = scaledAnnihil d := by
  rw [scaledCreate_def, scaledAnnihil_def, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, conjTranspose_spinPlus]

/-- Conjugate transpose of `scaledAnnihil d` is `scaledCreate d`. -/
@[simp] lemma conjTranspose_scaledAnnihil (d : ℕ) : (scaledAnnihil d)ᴴ = scaledCreate d := by
  rw [← conjTranspose_scaledCreate, Matrix.conjTranspose_conjTranspose]

/-- Action of `scaledCreate d` on `fockKet d n`. -/
theorem scaledCreate_toEuclideanLin_fockKet (d : ℕ) (n : Fin (d + 1)) :
    (scaledCreate d).toEuclideanLin (fockKet d n) = (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) •
      (spinPlus d).toEuclideanLin (fockKet d n) := by
  rw [scaledCreate_def, map_smul, LinearMap.smul_apply]

/-- Action of `scaledAnnihil d` on `fockKet d n`. -/
theorem scaledAnnihil_toEuclideanLin_fockKet (d : ℕ) (n : Fin (d + 1)) :
    (scaledAnnihil d).toEuclideanLin (fockKet d n) = (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) •
      (spinMinus d).toEuclideanLin (fockKet d n) := by
  rw [scaledAnnihil_def, map_smul, LinearMap.smul_apply]

/-- Number-creation commutator $[\hat{n}, \hat{A}^\dagger] = \hat{A}^\dagger$. -/
theorem modeNumberOp_comm_scaledCreate (d : ℕ) :
    modeNumberOp d * scaledCreate d - scaledCreate d * modeNumberOp d = scaledCreate d := by
  rw [scaledCreate_def, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, modeNumberOp_def,
    show (spinZ d + ((d : ℂ) / 2) • 1) * spinPlus d - spinPlus d * (spinZ d + ((d : ℂ) / 2) • 1)
      = spinZ d * spinPlus d - spinPlus d * spinZ d by simp [Matrix.add_mul, Matrix.mul_add],
    spinZ_comm_spinPlus]

/-- Number-annihilation commutator $[\hat{n}, \hat{A}] = -\hat{A}$. -/
theorem modeNumberOp_comm_scaledAnnihil (d : ℕ) :
    modeNumberOp d * scaledAnnihil d - scaledAnnihil d * modeNumberOp d = -scaledAnnihil d := by
  rw [scaledAnnihil_def, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, modeNumberOp_def,
    show (spinZ d + ((d : ℂ) / 2) • 1) * spinMinus d - spinMinus d * (spinZ d +
      ((d : ℂ) / 2) • 1) = spinZ d * spinMinus d - spinMinus d * spinZ d by
      simp [Matrix.add_mul, Matrix.mul_add], spinZ_comm_spinMinus, smul_neg]

/-- Repaired finite-oscillator CCR $[\hat{A}, \hat{A}^\dagger] = \mathbb{I} - \frac{2}{d}\hat{n}$
for $d \ge 1$. -/
theorem scaledAnnihil_comm_scaledCreate_repaired {d : ℕ} (hd : 1 ≤ d) :
    scaledAnnihil d * scaledCreate d - scaledCreate d * scaledAnnihil d =
      (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) - ((2 : ℂ) / (d : ℂ)) • modeNumberOp d := by
  rw [scaledAnnihil_def, scaledCreate_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, smul_smul, ← smul_sub, (by rw [← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (Nat.cast_nonneg d), Complex.ofReal_inv, Complex.ofReal_natCast] :
      (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) = (d : ℂ)⁻¹),
    (by rw [show spinMinus d * spinPlus d - spinPlus d * spinMinus d = -(spinPlus d *
          spinMinus d - spinMinus d * spinPlus d) by abel, spinPlus_comm_spinMinus,
        modeNumberOp_def]; ext i k; simp [smul_eq_mul]; ring :
      spinMinus d * spinPlus d - spinPlus d * spinMinus d =
        (d : ℂ) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) - (2 : ℂ) • modeNumberOp d),
    smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_smul]
  congr 2; rw [div_eq_inv_mul, mul_comm]

/-- Case 1 counterexample refuting $[\hat{A}^\dagger, \hat{A}]$ for every $d \ge 1$. -/
theorem scaledCreate_comm_scaledAnnihil_literal_false {d : ℕ} (hd : 1 ≤ d) :
    (scaledCreate d * scaledAnnihil d - scaledAnnihil d * scaledCreate d ≠
      (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) - ((2 : ℂ) / (d : ℂ)) • modeNumberOp d) ∧
    (scaledCreate d * scaledAnnihil d - scaledAnnihil d * scaledCreate d ≠
      (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)) := by
  have h00 : (scaledCreate d * scaledAnnihil d - scaledAnnihil d * scaledCreate d) 0 0 = -1 := by
    rw [← neg_sub (scaledAnnihil d * scaledCreate d), scaledAnnihil_comm_scaledCreate_repaired hd]
    simp
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩ <;>
    (have h := congrFun (congrFun heq 0) 0; rw [h00] at h; simp at h; norm_num at h)

/-- Single-mode $n$-boson Fock basis state $|n\rangle \in \mathcal{F}_s(\mathbb{C})$. -/
noncomputable def fockBasis1D (n : ℕ) : SymmetricFock.SymFock ℂ :=
  SymmetricFock.sectorIncl n (SymmetricFock.symPow n (1 : ℂ))

/-- Definitional expansion of `fockBasis1D`. -/
lemma fockBasis1D_def (n : ℕ) :
    fockBasis1D n = SymmetricFock.sectorIncl n (SymmetricFock.symPow n (1 : ℂ)) := by rfl

/-- Evaluating `fockBasis1D n` on sector `n` gives `SymmetricFock.symPow n (1 : ℂ)`. -/
@[simp, grind =] lemma fockBasis1D_apply_same (n : ℕ) :
    fockBasis1D n n = SymmetricFock.symPow n (1 : ℂ) := by
  rw [fockBasis1D_def, SymmetricFock.sectorIncl_apply_same]

/-- Evaluating `fockBasis1D n` on sector `m ≠ n` gives `0`. -/
lemma fockBasis1D_apply_of_ne {n m : ℕ} (h : m ≠ n) : fockBasis1D n m = 0 := by
  rw [fockBasis1D_def, SymmetricFock.sectorIncl_apply_of_ne h]

/-- Inner product between single-mode Fock basis states `fockBasis1D m` and `fockBasis1D n`. -/
@[simp, grind =] lemma inner_fockBasis1D (m n : ℕ) :
    ⟪fockBasis1D m, fockBasis1D n⟫_ℂ = if m = n then 1 else 0 := by
  by_cases h : m = n
  · subst h; rw [ite_eq_left rfl, fockBasis1D_def, SymmetricFock.inner_sectorIncl_left,
      SymmetricFock.sectorIncl_apply_same, SymmetricFock.inner_symPow]; simp
  · rw [ite_eq_right h, fockBasis1D_def, SymmetricFock.inner_sectorIncl_left, fockBasis1D_def,
      SymmetricFock.sectorIncl_apply_of_ne h, inner_zero_right]

/-- Orthonormality of the single-mode Fock basis `fockBasis1D`. -/
theorem orthonormal_fockBasis1D : Orthonormal ℂ fockBasis1D :=
  orthonormal_iff_ite.mpr fun m n ↦ by rw [inner_fockBasis1D]

/-- Every `fockBasis1D n` lies in `(SymmetricFock.numberOp (H := ℂ)).domain`. -/
theorem fockBasis1D_mem_numberOp_domain (n : ℕ) :
    fockBasis1D n ∈ (SymmetricFock.numberOp (H := ℂ)).domain := by
  rw [SymmetricFock.numberOp_def, SymmetricFock.fockWeightOp_domain, fockBasis1D_def]
  exact SymmetricFock.sectorIncl_mem_fockWeightDomain _ n _

/-- Every `fockBasis1D n` lies in `(SymmetricFock.numberOpSqrt (H := ℂ)).domain`. -/
theorem fockBasis1D_mem_numberOpSqrt_domain (n : ℕ) :
    fockBasis1D n ∈ (SymmetricFock.numberOpSqrt (H := ℂ)).domain :=
  SymmetricFock.numberOp_domain_le_numberOpSqrt_domain (fockBasis1D_mem_numberOp_domain n)

/-- Bosonic creation action $a^*(1) |n\rangle = \sqrt{n + 1} |n + 1\rangle$ on `SymFock ℂ`. -/
theorem createOp_fockBasis1D (n : ℕ) :
    SymmetricFock.createOp (1 : ℂ) ⟨fockBasis1D n, fockBasis1D_mem_numberOpSqrt_domain n⟩ =
      ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • fockBasis1D (n + 1) := by
  refine lp.ext (funext fun m ↦ ?_); cases m with
  | zero => simp only [SymmetricFock.createOp_domain, SymmetricFock.createOp_apply_zero,
      lp.coeFn_smul, Pi.smul_apply, fockBasis1D_apply_of_ne (Nat.succ_ne_zero n).symm, smul_zero]
  | succ k =>
    simp only [SymmetricFock.createOp_domain, SymmetricFock.createOp_apply_succ, lp.coeFn_smul,
      Pi.smul_apply]; by_cases hkn : k = n
    · subst hkn; simp [SymmetricFock.createSector_symPow_self]
    · rw [fockBasis1D_apply_of_ne hkn, map_zero, fockBasis1D_apply_of_ne (fun h ↦
        hkn (Nat.succ.inj h)), smul_zero]

/-- Piecewise bosonic annihilation action on `fockBasis1D n`. -/
theorem annihilOp_fockBasis1D (n : ℕ) :
    SymmetricFock.annihilOp (1 : ℂ) ⟨fockBasis1D n, fockBasis1D_mem_numberOpSqrt_domain n⟩ =
      if 0 < n then ((Real.sqrt (n : ℝ) : ℝ) : ℂ) • fockBasis1D (n - 1) else 0 := by
  cases n with
  | zero =>
    have hv : fockBasis1D 0 = SymmetricFock.vacuum := by
      rw [fockBasis1D_def, SymmetricFock.vacuum_def, SymmetricFock.symPow_zero_eq_const (1 : ℂ) 0]
    rw [show (⟨fockBasis1D 0, fockBasis1D_mem_numberOpSqrt_domain 0⟩ : (SymmetricFock.annihilOp
        (1 : ℂ)).domain) = ⟨SymmetricFock.vacuum, SymmetricFock.vacuum_mem_numberOpSqrt_domain⟩
      from Subtype.ext hv, SymmetricFock.annihilOp_vacuum, ite_eq_right (lt_irrefl 0)]
  | succ k =>
    simp only [Nat.succ_pos', ↓reduceIte, Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one]
    refine lp.ext (funext fun m ↦ ?_); simp only [SymmetricFock.annihilOp_domain,
      SymmetricFock.annihilOp_apply, lp.coeFn_smul, Pi.smul_apply]; by_cases hmk : m = k
    · subst hmk; simp [SymmetricFock.annihilSector_symPow]
    · rw [fockBasis1D_apply_of_ne (fun h ↦ hmk (Nat.succ.inj h)), map_zero,
        fockBasis1D_apply_of_ne hmk, smul_zero]

/-- Bosonic CCR $[a(1), a^*(1)] |n\rangle = |n\rangle$ on `SymFock ℂ`. -/
theorem annihilOp_createOp_sub_createOp_annihilOp_fockBasis1D (n : ℕ) :
    SymmetricFock.annihilOp (1 : ℂ)
        ⟨SymmetricFock.createOp (1 : ℂ) ⟨fockBasis1D n, fockBasis1D_mem_numberOpSqrt_domain n⟩,
          SymmetricFock.createOp_mem_numberOpSqrt_domain 1 (fockBasis1D_mem_numberOp_domain n)⟩ -
      SymmetricFock.createOp (1 : ℂ)
        ⟨SymmetricFock.annihilOp (1 : ℂ) ⟨fockBasis1D n, fockBasis1D_mem_numberOpSqrt_domain n⟩,
          SymmetricFock.annihilOp_mem_numberOpSqrt_domain 1 (fockBasis1D_mem_numberOp_domain n)⟩ =
      fockBasis1D n := by
  simpa using SymmetricFock.annihilOp_createOp_sub_createOp_annihilOp (1 : ℂ) (1 : ℂ)
    (fockBasis1D_mem_numberOp_domain n)

private lemma tendsto_ofReal_sqrt_mul_one_sub_div (n c : ℕ) :
    Tendsto (fun d : ℕ ↦ ((Real.sqrt ((n : ℝ) * (((d : ℝ) - c) / (d : ℝ))) : ℝ) : ℂ))
      atTop (𝓝 ((Real.sqrt (n : ℝ) : ℝ) : ℂ)) := by
  have hlim : Tendsto (fun d : ℕ ↦ (n : ℝ) * (1 - (c : ℝ) / (d : ℝ))) atTop
      (𝓝 ((n : ℝ) * (1 - 0))) := tendsto_const_nhds.mul (tendsto_const_nhds.sub (by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (c : ℝ))).mul
      tendsto_inv_atTop_nhds_zero_nat))
  rw [sub_zero, mul_one] at hlim
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((Real.continuous_sqrt.continuousAt.tendsto.comp hlim).congr' ((eventually_atTop.mpr ⟨1,
      fun d hd ↦ by have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hd0]⟩
      ).mono fun _ ↦ congrArg _))

/-- Contraction limit of scaled creation matrix elements, converging to $\sqrt{n + 1}$ and
matching `SymmetricFock.createOp (1 : ℂ)` on `SymFock ℂ`. -/
theorem tendsto_scaledCreate_coeff_atTop (n : ℕ) :
    Tendsto (fun d : ℕ ↦ if h : n + 1 ≤ d then ⟪fockKet d ⟨n + 1, Nat.lt_succ_of_le h⟩,
        (scaledCreate d).toEuclideanLin (fockKet d ⟨n, by omega⟩)⟫_ℂ else 0) atTop
      (𝓝 ⟪fockBasis1D (n + 1), SymmetricFock.createOp (1 : ℂ)
        ⟨fockBasis1D n, fockBasis1D_mem_numberOpSqrt_domain n⟩⟫_ℂ) ∧
    ⟪fockBasis1D (n + 1), SymmetricFock.createOp (1 : ℂ)
      ⟨fockBasis1D n, fockBasis1D_mem_numberOpSqrt_domain n⟩⟫_ℂ =
      ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) := by
  have hlim : ⟪fockBasis1D (n + 1), SymmetricFock.createOp (1 : ℂ)
      ⟨fockBasis1D n, fockBasis1D_mem_numberOpSqrt_domain n⟩⟫_ℂ =
      ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) := by
    rw [createOp_fockBasis1D, inner_smul_right, inner_fockBasis1D, ite_eq_left rfl, mul_one]
  refine ⟨?_, hlim⟩; rw [hlim]
  have ht := tendsto_ofReal_sqrt_mul_one_sub_div (n + 1) n; rw [Nat.cast_add, Nat.cast_one] at ht
  refine ht.congr' (eventually_atTop.mpr ⟨n + 1, fun d hd ↦ ?_⟩); dsimp only
  rw [dite_eq_left hd, scaledCreate_toEuclideanLin_fockKet,
    spinPlus_toEuclideanLin_fockKet_of_lt (by simp; omega), smul_smul, inner_smul_right,
    inner_fockKet, ite_eq_left rfl, mul_one, ← Complex.ofReal_mul, ← Real.sqrt_inv (d : ℝ),
    ← Real.sqrt_mul (by positivity), Nat.cast_sub (by omega)]; congr 2; push_cast; ring

/-- Contraction limit of scaled annihilation matrix elements, converging to $\sqrt{n}$ and
matching `SymmetricFock.annihilOp (1 : ℂ)` on `SymFock ℂ`. -/
theorem tendsto_scaledAnnihil_coeff_atTop (n : ℕ) :
    Tendsto (fun d : ℕ ↦ if h : n ≤ d then ⟪fockKet d ⟨n - 1, by omega⟩,
        (scaledAnnihil d).toEuclideanLin (fockKet d ⟨n, Nat.lt_succ_of_le h⟩)⟫_ℂ else 0) atTop
      (𝓝 ⟪fockBasis1D (n - 1), SymmetricFock.annihilOp (1 : ℂ)
        ⟨fockBasis1D n, fockBasis1D_mem_numberOpSqrt_domain n⟩⟫_ℂ) ∧
    ⟪fockBasis1D (n - 1), SymmetricFock.annihilOp (1 : ℂ)
      ⟨fockBasis1D n, fockBasis1D_mem_numberOpSqrt_domain n⟩⟫_ℂ =
      ((Real.sqrt (n : ℝ) : ℝ) : ℂ) := by
  have hlim : ⟪fockBasis1D (n - 1), SymmetricFock.annihilOp (1 : ℂ)
      ⟨fockBasis1D n, fockBasis1D_mem_numberOpSqrt_domain n⟩⟫_ℂ =
      ((Real.sqrt (n : ℝ) : ℝ) : ℂ) := by
    rw [annihilOp_fockBasis1D]; split_ifs with hn
    · rw [inner_smul_right, inner_fockBasis1D, ite_eq_left rfl, mul_one]
    · simp [show n = 0 by omega]
  refine ⟨?_, hlim⟩; rw [hlim]; cases n with
  | zero => simp [scaledAnnihil_toEuclideanLin_fockKet, spinMinus_toEuclideanLin_fockKet_zero]
  | succ m =>
    refine (tendsto_ofReal_sqrt_mul_one_sub_div (m + 1) m).congr' (eventually_atTop.mpr
      ⟨m + 1, fun d hd ↦ ?_⟩)
    dsimp only; rw [dite_eq_left hd, scaledAnnihil_toEuclideanLin_fockKet,
      spinMinus_toEuclideanLin_fockKet_of_pos (by simp), smul_smul, inner_smul_right,
      inner_fockKet, ite_eq_left (by simp), mul_one, ← Complex.ofReal_mul,
      ← Real.sqrt_inv (d : ℝ), ← Real.sqrt_mul (by positivity)]
    simp only [Nat.cast_add, Nat.cast_one]; rw [Nat.cast_sub hd]; congr 2; push_cast; ring

/-- Contraction limit of $[\hat{A}, \hat{A}^\dagger]$ matching $[a(1), a^*(1)] = 1$. -/
theorem tendsto_scaledComm_atTop (n : ℕ) :
    Tendsto (fun d : ℕ ↦ if h : n ≤ d then ⟪fockKet d ⟨n, Nat.lt_succ_of_le h⟩,
        (scaledAnnihil d * scaledCreate d - scaledCreate d * scaledAnnihil d).toEuclideanLin
          (fockKet d ⟨n, Nat.lt_succ_of_le h⟩)⟫_ℂ else 0) atTop (𝓝 (1 : ℂ)) := by
  refine (by simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul
      (Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_nhds_zero_nat)) :
      Tendsto (fun d : ℕ ↦ (1 : ℂ) - ((2 : ℂ) * (n : ℂ)) * (((d : ℝ)⁻¹ : ℝ) : ℂ)) atTop
        (𝓝 1)).congr' (eventually_atTop.mpr ⟨max 1 n, fun d hd ↦ ?_⟩); dsimp only
  rw [dite_eq_left (le_trans (le_max_right 1 n) hd), inner_fockKet_toEuclideanLin,
    scaledAnnihil_comm_scaledCreate_repaired (le_trans (le_max_left 1 n) hd)]
  simp [div_eq_mul_inv]; ring

/-! ### 3. Finite $\mathfrak{su}(2)$ Coherent States, Rotation Representation, and Moments -/

/-- Coherent-state amplitude
$p_n(\alpha) = \cos^{d-n}(\alpha/2)\sin^n(\alpha/2)\sqrt{\binom{d}{n}}$. -/
noncomputable def coherentCoeff (d : ℕ) (α : ℝ) (n : Fin (d + 1)) : ℂ :=
  ((Real.cos (α / 2) ^ (d - (n : ℕ)) * Real.sin (α / 2) ^ (n : ℕ) *
    Real.sqrt (d.choose (n : ℕ) : ℝ) : ℝ) : ℂ)

/-- Definitional expansion of `coherentCoeff`. -/
lemma coherentCoeff_def (d : ℕ) (α : ℝ) : coherentCoeff d α = fun n : Fin (d + 1) ↦
    ((Real.cos (α / 2) ^ (d - (n : ℕ)) * Real.sin (α / 2) ^ (n : ℕ) *
      Real.sqrt (d.choose (n : ℕ) : ℝ) : ℝ) : ℂ) := by rfl

/-- Pointwise evaluation of `coherentCoeff`. -/
@[simp, grind =] lemma coherentCoeff_apply (d : ℕ) (α : ℝ) (n : Fin (d + 1)) :
    coherentCoeff d α n = ((Real.cos (α / 2) ^ (d - (n : ℕ)) * Real.sin (α / 2) ^ (n : ℕ) *
      Real.sqrt (d.choose (n : ℕ) : ℝ) : ℝ) : ℂ) := by rfl

/-- Equivalence of `coherentCoeff` with the tangent formula when $\cos(\alpha/2) \ne 0$. -/
theorem coherentCoeff_eq_tan (d : ℕ) {α : ℝ} (hcos : Real.cos (α / 2) ≠ 0) (n : Fin (d + 1)) :
    coherentCoeff d α n = ((Real.cos (α / 2) ^ d * Real.tan (α / 2) ^ (n : ℕ) *
      Real.sqrt (d.choose (n : ℕ) : ℝ) : ℝ) : ℂ) := by
  rw [coherentCoeff_apply, Real.tan_eq_sin_div_cos, div_pow]; congr 1
  have hd : Real.cos (α / 2) ^ d =
      Real.cos (α / 2) ^ (d - (n : ℕ)) * Real.cos (α / 2) ^ (n : ℕ) := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ n.isLt)]
  rw [hd]; field_simp [pow_ne_zero (n : ℕ) hcos]

/-- Finite $\mathfrak{su}(2)$ coherent state $|j, \alpha\rangle$. -/
noncomputable def finiteCoherentState (d : ℕ) (α : ℝ) : EuclideanSpace ℂ (Fin (d + 1)) :=
  ∑ n : Fin (d + 1), coherentCoeff d α n • fockKet d n

/-- Definitional expansion of `finiteCoherentState`. -/
lemma finiteCoherentState_def (d : ℕ) (α : ℝ) :
    finiteCoherentState d α = ∑ n : Fin (d + 1), coherentCoeff d α n • fockKet d n := by rfl

/-- Coordinate evaluation of `finiteCoherentState`. -/
@[simp, grind =] lemma finiteCoherentState_apply (d : ℕ) (α : ℝ) (k : Fin (d + 1)) :
    (finiteCoherentState d α).ofLp k = coherentCoeff d α k := by
  simp [finiteCoherentState_def, fockKet_apply]

/-- At $\alpha = 0$, the coherent state equals the ground mode $|j, 0\rangle$. -/
theorem finiteCoherentState_zero (d : ℕ) : finiteCoherentState d 0 = fockKet d 0 := by
  ext k; rw [finiteCoherentState_apply, coherentCoeff_apply, fockKet_apply]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk, zero_pow (Nat.pos_of_ne_zero fun h ↦ hk (Fin.ext h)).ne']

/-- At $\alpha = \pi$, the coherent state equals the top mode $|j, d\rangle$. -/
theorem finiteCoherentState_pi (d : ℕ) :
    finiteCoherentState d Real.pi = fockKet d ⟨d, Nat.lt_succ_self d⟩ := by
  ext k; rw [finiteCoherentState_apply, coherentCoeff_apply, Real.cos_pi_div_two,
    Real.sin_pi_div_two, fockKet_apply]
  by_cases hk : k = ⟨d, Nat.lt_succ_self d⟩
  · subst hk; simp
  · simp [hk, zero_pow (Nat.sub_pos_of_lt (lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) fun h ↦
      hk (Fin.ext h))).ne']

private lemma I_smul_spinY_toEuclideanLin_apply (d : ℕ) (v : EuclideanSpace ℂ (Fin (d + 1)))
    (k : Fin (d + 1)) :
    ((Complex.I • spinY d).toEuclideanLin v).ofLp k = (1 / 2 : ℂ) *
      ((if h0 : 0 < (k : ℕ) then
          ((Real.sqrt (((k : ℕ) : ℝ) * ((d - (k : ℕ) + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
            v.ofLp ⟨(k : ℕ) - 1, by omega⟩ else 0) -
       (if hd : (k : ℕ) < d then
          ((Real.sqrt (((k : ℕ) + 1 : ℝ) * ((d - (k : ℕ) : ℕ) : ℝ)) : ℝ) : ℂ) *
            v.ofLp ⟨(k : ℕ) + 1, Nat.succ_lt_succ hd⟩ else 0)) := by
  have hI : Complex.I • spinY d = (1 / 2 : ℂ) • (spinPlus d - spinMinus d) := by
    rw [spinY_def, smul_smul]; congr 1; linear_combination -(1 / 2 : ℂ) * Complex.I_sq
  rw [hI]; simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
    WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    Matrix.toLpLin_apply, Matrix.mulVec_apply, dotProduct, Matrix.row_apply]
  congr 1; congr 1
  · by_cases h0 : 0 < (k : ℕ)
    · rw [dite_eq_left h0]; let m : Fin (d + 1) := ⟨(k : ℕ) - 1, by omega⟩
      rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ m) fun j _ hjm ↦ by simp [spinPlus_apply,
          show (k : ℕ) ≠ (j : ℕ) + 1 from fun h ↦ hjm (Fin.ext (by simp [m]; omega))]]
      have h1 : (m : ℕ) + 1 = (k : ℕ) := by simp [m]; omega
      rw [show ⟨(k : ℕ) - 1, by omega⟩ = m from rfl]
      simp only [spinPlus_apply, h1.symm, ↓reduceIte, show d - (m : ℕ) = d - (k : ℕ) + 1 by
          have := k.isLt; simp [m]; omega, show ((m : ℕ) : ℝ) + 1 = (k : ℝ) by exact_mod_cast h1]
    · rw [dite_eq_right h0]; exact Finset.sum_eq_zero fun j _ ↦ by
        simp [spinPlus_apply, show (k : ℕ) ≠ (j : ℕ) + 1 by omega]
  · by_cases hd : (k : ℕ) < d
    · rw [dite_eq_left hd]; let p : Fin (d + 1) := ⟨(k : ℕ) + 1, Nat.succ_lt_succ hd⟩
      rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ p) fun j _ hjp ↦ by
          simp [spinMinus_apply, show (k : ℕ) + 1 ≠ (j : ℕ) from
            fun h ↦ hjp (Fin.ext (by simp [p]; omega))]]
      simp [spinMinus_apply, p]
    · rw [dite_eq_right hd]; exact Finset.sum_eq_zero fun j _ ↦ by
        simp [spinMinus_apply, show (k : ℕ) + 1 ≠ (j : ℕ) by omega]

private lemma hasDerivAt_cos_pow_mul_sin_pow (a b : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (s / 2) ^ a * Real.sin (s / 2) ^ b)
      ((1 / 2 : ℝ) * ((b : ℝ) * Real.cos (t / 2) ^ (a + 1) * Real.sin (t / 2) ^ (b - 1) -
        (a : ℝ) * Real.cos (t / 2) ^ (a - 1) * Real.sin (t / 2) ^ (b + 1))) t := by
  have hhalf : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2 : ℝ) t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const (2⁻¹ : ℝ)
  convert (((Real.hasDerivAt_cos (t / 2)).comp t hhalf).pow a).mul
      (((Real.hasDerivAt_sin (t / 2)).comp t hhalf).pow b) using 1
  · ext s; simp [Function.comp_def]
  · simp only [Function.comp_def]; cases a <;> cases b <;> simp [pow_succ] <;> ring

private lemma sqrt_lower_mul_sqrt_choose_pred (d k : ℕ) (hk : 0 < k) (hkd : k ≤ d) :
    Real.sqrt ((k : ℝ) * ((d - k + 1 : ℕ) : ℝ)) * Real.sqrt (d.choose (k - 1) : ℝ) =
      (k : ℝ) * Real.sqrt (d.choose k : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simpa using sqrt_mul_sqrt_eq_nat_mul_sqrt (a := (m + 1) * (d - (m + 1) + 1))
    (b := d.choose m) (c := m + 1) (d := d.choose (m + 1)) (by
      rw [show d - (m + 1) + 1 = d - m by omega, mul_assoc, mul_comm (d - m),
        ← Nat.choose_succ_right_eq]; ring)

private lemma sqrt_raise_mul_sqrt_choose_succ (d k : ℕ) :
    Real.sqrt (((k : ℝ) + 1) * ((d - k : ℕ) : ℝ)) * Real.sqrt (d.choose (k + 1) : ℝ) =
      ((d - k : ℕ) : ℝ) * Real.sqrt (d.choose k : ℝ) := by
  simpa using sqrt_mul_sqrt_eq_nat_mul_sqrt (a := (k + 1) * (d - k))
    (b := d.choose (k + 1)) (c := d - k) (d := d.choose k) (by
      rw [mul_comm (k + 1), mul_assoc, mul_comm (k + 1), Nat.choose_succ_right_eq]; ring)

private lemma hasDerivAt_coherentCoeff (d : ℕ) (k : Fin (d + 1)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ coherentCoeff d s k)
      (((Complex.I • spinY d).toEuclideanLin (finiteCoherentState d t)).ofLp k) t := by
  refine (((hasDerivAt_cos_pow_mul_sin_pow (d - (k : ℕ)) (k : ℕ) t).mul_const
    (Real.sqrt (d.choose (k : ℕ) : ℝ))).ofReal_comp).congr_deriv ?_
  rw [I_smul_spinY_toEuclideanLin_apply]
  trans (1 / 2 : ℂ) * ((((k : ℝ) * Real.cos (t / 2) ^ (d - (k : ℕ) + 1) *
      Real.sin (t / 2) ^ ((k : ℕ) - 1) * Real.sqrt (d.choose (k : ℕ) : ℝ) : ℝ) : ℂ) -
    ((((d - (k : ℕ) : ℕ) : ℝ) * Real.cos (t / 2) ^ (d - (k : ℕ) - 1) *
      Real.sin (t / 2) ^ ((k : ℕ) + 1) * Real.sqrt (d.choose (k : ℕ) : ℝ) : ℝ) : ℂ))
  · push_cast; ring
  · congr 1; refine congrArg₂ (· - ·) ?_ ?_
    · by_cases h0 : 0 < (k : ℕ)
      · rw [dite_eq_left h0, finiteCoherentState_apply, coherentCoeff_apply, ← Complex.ofReal_mul,
          show d - ((k : ℕ) - 1) = d - (k : ℕ) + 1 by have := k.isLt; omega]
        congr 1; rw [mul_comm (Real.cos _ ^ _ * Real.sin _ ^ _), ← mul_assoc,
          sqrt_lower_mul_sqrt_choose_pred d k h0 (Nat.le_of_lt_succ k.isLt)]; ring
      · rw [dite_eq_right h0]; simp [show (k : ℕ) = 0 by omega]
    · by_cases hd : (k : ℕ) < d
      · rw [dite_eq_left hd, finiteCoherentState_apply, coherentCoeff_apply, ← Complex.ofReal_mul,
          show d - ((k : ℕ) + 1) = d - (k : ℕ) - 1 by omega]
        congr 1; rw [mul_comm (Real.cos _ ^ _ * Real.sin _ ^ _), ← mul_assoc,
          sqrt_raise_mul_sqrt_choose_succ d k]; ring
      · rw [dite_eq_right hd]; simp [show d - (k : ℕ) = 0 by have := k.isLt; omega]

section CoherentRotation

attribute [local instance] Matrix.linftyOpTopologicalSpace

private lemma finiteCoherentState_eq_exp_I_spinY_aux (d : ℕ) (α : ℝ) :
    (NormedSpace.exp (((α : ℂ) * Complex.I) • spinY d)).toEuclideanLin (fockKet d 0) =
      finiteCoherentState d α := by
  let K : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := Complex.I • spinY d
  let F : ℝ → EuclideanSpace ℂ (Fin (d + 1)) :=
    fun t ↦ (NormedSpace.exp (t • (-K))).toEuclideanLin (finiteCoherentState d t)
  have hderiv (k : Fin (d + 1)) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (F s).ofLp k) 0 t := by
    rw [show (fun s : ℝ ↦ (F s).ofLp k) = ∑ j : Fin (d + 1), fun s : ℝ ↦
        NormedSpace.exp (s • (-K)) k j * coherentCoeff d s j by
      ext s; simp [F, Matrix.toLpLin_apply, Matrix.mulVec_apply, dotProduct]]
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin (d + 1))), HasDerivAt
        (fun s : ℝ ↦ NormedSpace.exp (s • (-K)) k j * coherentCoeff d s j)
        ((NormedSpace.exp (t • (-K)) * (-K)) k j * coherentCoeff d t j + NormedSpace.exp
          (t • (-K)) k j * ((K.toEuclideanLin (finiteCoherentState d t)).ofLp j)) t := fun j _ ↦
      (({ toLinearMap := Matrix.entryLinearMap ℝ ℂ k j, cont := continuous_id.matrix_elem k j } :
          Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-K) t)).mul (hasDerivAt_coherentCoeff d j t)
    refine (HasDerivAt.sum hterm).congr_deriv ?_
    simp only [Finset.sum_add_distrib, Matrix.mul_apply, Matrix.neg_apply, Finset.sum_mul,
      Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_apply, dotProduct, Matrix.row_apply,
      finiteCoherentState_apply, Finset.mul_sum]
    rw [Finset.sum_comm]; simp only [mul_assoc, neg_mul, mul_neg, Finset.sum_neg_distrib,
      neg_add_cancel]
  have hF0 : F α = fockKet d 0 := by
    ext k; rw [is_const_of_deriv_eq_zero (fun t ↦ (hderiv k t).differentiableAt)
      (fun t ↦ (hderiv k t).deriv) α 0]; simp [F, finiteCoherentState_zero, Matrix.toLpLin_one]
  have hmul := congrArg (NormedSpace.exp (α • K)).toEuclideanLin hF0
  change ((NormedSpace.exp (α • K)).toLpLin 2 2 ∘ₗ (NormedSpace.exp (α • (-K))).toLpLin 2 2)
    (finiteCoherentState d α) = (NormedSpace.exp (α • K)).toEuclideanLin (fockKet d 0) at hmul
  have hinv : NormedSpace.exp (α • K) * NormedSpace.exp (-(α • K)) = 1 :=
    Matrix.exp_mul_exp_neg (α • K)
  rw [← Matrix.toLpLin_mul (q := 2), smul_neg, hinv, Matrix.toLpLin_one, LinearMap.id_apply,
    show α • K = ((α : ℂ) * Complex.I) • spinY d by rw [← Complex.coe_smul, smul_smul]] at hmul
  exact hmul.symm

end CoherentRotation

/-- Repaired rotation $e^{\mathrm{i}\alpha\hat{J}_y} |j, 0\rangle = |j, \alpha\rangle$. -/
theorem finiteCoherentState_eq_exp_I_spinY (d : ℕ) (α : ℝ) :
    (NormedSpace.exp (((α : ℂ) * Complex.I) • spinY d)).toEuclideanLin (fockKet d 0) =
      finiteCoherentState d α :=
  finiteCoherentState_eq_exp_I_spinY_aux d α

/-- Case 1 counterexample refuting the un-$\mathrm{i}$ exponential
$e^{-\alpha \hat{J}_y} |j, 0\rangle$ at $d = 1, \alpha = 1$. -/
theorem exp_neg_spinY_not_normalized :
    ‖(NormedSpace.exp ((-1 : ℂ) • spinY 1)).toEuclideanLin (fockKet 1 0)‖ ≠ 1 := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := (-1 : ℂ) • spinY 1
  let A : Matrix (Fin 2) (Fin 2) ℂ := (-2 : ℂ) • spinY 1
  have hM : M = (((2⁻¹ : ℝ) : ℂ)) • A := by norm_num [M, A, smul_smul]
  have hA2 : A ^ 2 = 1 := by
    rw [sq]; ext i k; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases k <;>
      simp [A, spinY_apply, spinPlus_apply, spinMinus_apply, Fin.sum_univ_two] <;>
      · ring_nf; rw [Complex.I_sq]; norm_num
  have hpow_even (m : ℕ) : M ^ (2 * m) = (((2⁻¹ : ℝ) ^ (2 * m) : ℝ) : ℂ) • 1 := by
    rw [hM, smul_pow, pow_mul A, hA2, one_pow, ← Complex.ofReal_pow]
  have hpow_odd (m : ℕ) : M ^ (2 * m + 1) = (((2⁻¹ : ℝ) ^ (2 * m + 1) : ℝ) : ℂ) • A := by
    rw [hM, smul_pow, pow_succ A, pow_mul A, hA2, one_pow, one_mul, ← Complex.ofReal_pow]
  have hA00 : A 0 0 = 0 := by simp [A, spinY_apply, spinPlus_apply, spinMinus_apply]
  have hnonneg : ∀ k : ℕ, 0 ≤ (((k.factorial : ℚ)⁻¹ • (M ^ k) 0 0)).re := fun k ↦ by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [← two_mul, hpow_even m, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Rat.smul_def, ← Complex.ofReal_ratCast, ← Complex.ofReal_mul, Complex.ofReal_re]
      push_cast; positivity
    · rw [hpow_odd m, Matrix.smul_apply, smul_eq_mul, hA00, mul_zero, smul_zero]; rfl
  have hs := sum_le_hasSum (Finset.range 3) (fun k _ ↦ hnonneg k)
    ((Matrix.exp_series_hasSum_exp_apply M 0 0).map Complex.reCLM Complex.reCLM.continuous)
  have h1 : (((1 : ℕ).factorial : ℚ)⁻¹ • (M ^ 1) 0 0).re = 0 := by
    have hM1 := hpow_odd 0; simp only [mul_zero, zero_add, pow_one] at hM1; simp [hM1, hA00]
  have h2 : (((2 : ℕ).factorial : ℚ)⁻¹ • (M ^ 2) 0 0).re = 1 / 8 := by
    rw [hpow_even 1]; norm_num [Rat.smul_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Complex.reCLM_apply,
    pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, Matrix.one_apply_eq,
    Complex.one_re, h1, h2] at hs
  have hv0 : ((NormedSpace.exp M).toEuclideanLin (fockKet 1 0)).ofLp 0 =
      NormedSpace.exp M 0 0 := by
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_apply, dotProduct]
    simp [fockKet_apply]
  have hle : (NormedSpace.exp M 0 0).re ≤ ‖(NormedSpace.exp M).toEuclideanLin (fockKet 1 0)‖ :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hv0 ▸ PiLp.norm_apply_le _ 0))
  intro hnorm; linarith

/-- Sign-mismatch counterexample showing $e^{-\mathrm{i}\alpha\hat{J}_y} |j, 0\rangle$ differs
from `finiteCoherentState` at $d = 1, \alpha = \pi/2$. -/
theorem exp_neg_I_spinY_ne_finiteCoherentState :
    (NormedSpace.exp ((-((Real.pi / 2 : ℝ) : ℂ) * Complex.I) • spinY 1)).toEuclideanLin
        (fockKet 1 0) ≠ finiteCoherentState 1 (Real.pi / 2) := by
  rw [show (-((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I)
      by push_cast; ring, finiteCoherentState_eq_exp_I_spinY]
  intro heq; have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ (v.ofLp 1).re) heq
  simp only [finiteCoherentState_apply, coherentCoeff_apply, Fin.val_one, Nat.sub_self, pow_zero,
    pow_one, Nat.choose_self, Nat.cast_one, Real.sqrt_one, mul_one, one_mul, Complex.ofReal_re,
    neg_div, Real.sin_neg] at h1
  linarith [Real.sin_pos_of_pos_of_lt_pi (by positivity : (0 : ℝ) < Real.pi / 2 / 2)
    (by linarith [Real.pi_pos])]

/-- Energy mode probability distribution $\mathcal{P}_n(\alpha) = |p_n(\alpha)|^2$. -/
noncomputable def coherentModeProb (d : ℕ) (α : ℝ) (n : Fin (d + 1)) : ℝ :=
  ‖coherentCoeff d α n‖ ^ 2

/-- Definitional expansion of `coherentModeProb`. -/
lemma coherentModeProb_def (d : ℕ) (α : ℝ) :
    coherentModeProb d α = fun n : Fin (d + 1) ↦ ‖coherentCoeff d α n‖ ^ 2 := by rfl

/-- Pointwise evaluation of `coherentModeProb`. -/
@[simp, grind =] lemma coherentModeProb_apply (d : ℕ) (α : ℝ) (n : Fin (d + 1)) :
    coherentModeProb d α n = ‖coherentCoeff d α n‖ ^ 2 := by rfl

/-- Closed binomial form of `coherentModeProb`. -/
theorem coherentModeProb_eq_cos_sin (d : ℕ) (α : ℝ) (n : Fin (d + 1)) :
    coherentModeProb d α n = (Real.sin (α / 2) ^ 2) ^ (n : ℕ) *
      (Real.cos (α / 2) ^ 2) ^ (d - (n : ℕ)) * (d.choose (n : ℕ) : ℝ) := by
  rw [coherentModeProb_apply, coherentCoeff_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), pow_right_comm _ (d - (n : ℕ)) 2,
    pow_right_comm _ (n : ℕ) 2]; ring

/-- Tangent form of `coherentModeProb` when $\cos(\alpha/2) \ne 0$. -/
theorem coherentModeProb_eq_tan (d : ℕ) {α : ℝ} (hcos : Real.cos (α / 2) ≠ 0) (n : Fin (d + 1)) :
    coherentModeProb d α n = Real.cos (α / 2) ^ (2 * d) *
      Real.tan (α / 2) ^ (2 * (n : ℕ)) * (d.choose (n : ℕ) : ℝ) := by
  rw [coherentModeProb_apply, coherentCoeff_eq_tan d hcos, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, ← pow_mul]
  congr 2 <;> ring

/-- Total mode probability equals $1$: $\sum_{n=0}^{d} \mathcal{P}_n(\alpha) = 1$. -/
theorem sum_coherentModeProb_eq_one (d : ℕ) (α : ℝ) :
    ∑ n : Fin (d + 1), coherentModeProb d α n = 1 := by
  simp only [coherentModeProb_eq_cos_sin, Fin.sum_univ_eq_sum_range (fun n : ℕ ↦
      (Real.sin (α / 2) ^ 2) ^ n * (Real.cos (α / 2) ^ 2) ^ (d - n) * (d.choose n : ℝ)) (d + 1),
    ← add_pow (Real.sin (α / 2) ^ 2) (Real.cos (α / 2) ^ 2) d, Real.sin_sq_add_cos_sq, one_pow]

/-- Every finite $\mathfrak{su}(2)$ coherent state is normalized (`IsNormalizedState`). -/
theorem isNormalizedState_finiteCoherentState (d : ℕ) (α : ℝ) :
    QuantumInformation.IsNormalizedState (finiteCoherentState d α) := by
  rw [QuantumInformation.isNormalizedState_iff, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    EuclideanSpace.norm_sq_eq]; simp only [finiteCoherentState_apply]
  exact sum_coherentModeProb_eq_one d α

private lemma sum_nat_mul_pow_choose (d : ℕ) (p q : ℝ) :
    ∑ n ∈ Finset.range (d + 1), (n : ℝ) * p ^ n * q ^ (d - n) * (d.choose n : ℝ) =
      (d : ℝ) * p * (p + q) ^ (d - 1) := by
  cases d with | zero => simp | succ m =>
    have hch (k : ℕ) : ((m + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq m k).symm
    rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, zero_mul, zero_mul, add_zero,
      show (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * p ^ (k + 1) * q ^ (m + 1 - (k + 1)) *
          ((m + 1).choose (k + 1) : ℝ)) = fun k : ℕ ↦ ((m + 1 : ℕ) : ℝ) * p *
            (p ^ k * q ^ (m - k) * (m.choose k : ℝ)) from funext fun k ↦ by
          rw [show m + 1 - (k + 1) = m - k by omega, pow_succ']
          linear_combination p * p ^ k * q ^ (m - k) * hch k,
      ← Finset.mul_sum, ← add_pow p q m, Nat.add_one_sub_one]

/-- Mean excitation number of `finiteCoherentState d α`:
$\langle \hat{n} \rangle = d \sin^2(\alpha / 2)$. -/
theorem expectationValue_modeNumberOp_finiteCoherentState (d : ℕ) (α : ℝ) :
    QuantumInformation.expectationValue (modeNumberOp d).toEuclideanLin
        (finiteCoherentState d α) = (d : ℝ) * Real.sin (α / 2) ^ 2 := by
  rw [QuantumInformation.expectationValue_apply, PiLp.inner_apply,
    show (fun n : Fin (d + 1) ↦ ⟪(finiteCoherentState d α).ofLp n,
        ((modeNumberOp d).toEuclideanLin (finiteCoherentState d α)).ofLp n⟫_ℂ) =
      fun n : Fin (d + 1) ↦ (((n : ℝ) * coherentModeProb d α n : ℝ) : ℂ) from funext fun n ↦ by
      simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, modeNumberOp_eq_diagonal,
        Matrix.mulVec_diagonal, finiteCoherentState_apply]
      rw [← smul_eq_mul, inner_smul_right, inner_self_eq_norm_sq_to_K]
      simp [coherentModeProb_apply], ← Complex.ofReal_sum, Complex.ofReal_re]
  simp only [coherentModeProb_eq_cos_sin, show ∀ a b c : ℝ, a * (b * c) = a * b * c from
      fun _ _ _ ↦ by ring, Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ (n : ℝ) *
        (Real.sin (α / 2) ^ 2) ^ n * (Real.cos (α / 2) ^ 2) ^ (d - n) * (d.choose n : ℝ)) (d + 1),
    sum_nat_mul_pow_choose, Real.sin_sq_add_cos_sq, one_pow, mul_one]

/-- Case 1 counterexample refuting the missing factor $n$ in $\sum_n \mathcal{P}_n(0)$. -/
theorem sum_coherentModeProb_ne_mean_literal (d : ℕ) :
    ∑ n : Fin (d + 1), coherentModeProb d 0 n ≠ (d : ℝ) * Real.sin (0 / 2) ^ 2 := by
  rw [sum_coherentModeProb_eq_one]; norm_num

/-- At $\alpha = 0$, the coherent state is annihilated by $\hat{J}_-$. -/
theorem spinMinus_toEuclideanLin_finiteCoherentState_zero (d : ℕ) :
    (spinMinus d).toEuclideanLin (finiteCoherentState d 0) = 0 := by
  rw [finiteCoherentState_zero, spinMinus_toEuclideanLin_fockKet_zero]

/-- At $\alpha = \pi$, the anti-coherent state is annihilated by $\hat{J}_+$. -/
theorem spinPlus_toEuclideanLin_finiteCoherentState_pi (d : ℕ) :
    (spinPlus d).toEuclideanLin (finiteCoherentState d Real.pi) = 0 := by
  rw [finiteCoherentState_pi, spinPlus_toEuclideanLin_fockKet_last]

/-- At $\alpha = \pi$, the mean excitation number reaches its upper bound $d = 2j$. -/
theorem expectationValue_modeNumberOp_finiteCoherentState_pi (d : ℕ) :
    QuantumInformation.expectationValue (modeNumberOp d).toEuclideanLin
        (finiteCoherentState d Real.pi) = (d : ℝ) := by
  rw [expectationValue_modeNumberOp_finiteCoherentState, Real.sin_pi_div_two, one_pow, mul_one]

end Papers.arxiv_2509_07215
