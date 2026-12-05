module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, "New Quantum Algorithm For
   Solving Linear System of Equations", arXiv:2502.13630, https://arxiv.org/abs/2502.13630.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_13630.FejerRiesz
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Quantum Signal Processing and Quantum Singular Value Transformation

Self-contained proofs on standard Lean axioms of Quantum Signal Processing (QSP) and the
Quantum Singular Value Transformation (QSVT) for bounded odd real polynomials on `[-1, 1]`,
supporting Lemma 7 (`lemma: amp_amp`, Gilyén et al. 2019 Theorem 30) in `arXiv:2502.13630`.

## Main definitions

- `Papers.arxiv_2502_13630.qspRefl`, `zRot`, `qspMatrix`: 2×2 QSP reflection and phase
  rotation matrices.
- `Papers.arxiv_2502_13630.cProjNot`, `zRotAnc`, `liftOp`, `projPhaseGate`, `altPhaseSeq`:
  single-ancilla alternating phase modulation sequence `U_Φ` constructed from `C_Π NOT`,
  `C_{Π̃} NOT`, `U`/`U†`, and single-qubit `Z`-rotations (Gilyén et al. 2019 Definitions 2 & 15).
- `Papers.arxiv_2502_13630.ketPlus`, `braPlus`, `svThresholdProj`: `|+⟩ ⊗ ·`, `⟨+| ⊗ ·`, and
  singular value threshold projector `Π_{≤ τ}` (Gilyén et al. 2019 Definition 24).

## Main results

- `qsp_real_poly`: Quantum Signal Processing for bounded parity real polynomials on `[-1, 1]`.
- `qsvt_odd_real_poly`: Quantum Singular Value Transformation for bounded odd real polynomials
  on `[-1, 1]` via `⟨+| ⊗ Π̃_{≤ τ}` and `|+⟩ ⊗ Π_{≤ τ}` (Gilyén et al. 2019 Theorem 17 /
  Corollary 18).
-/

public section

open scoped Matrix BigOperators ComplexConjugate
open Polynomial

namespace Papers.arxiv_2502_13630

/-! ### Part 1: 2×2 Quantum Signal Processing -/

section QSP2x2

/-- Coefficientwise complex conjugate of a complex polynomial. -/
private noncomputable def polyConj (P : ℂ[X]) : ℂ[X] :=
  P.map (starRingEnd ℂ)

private theorem polyConj_coeff (P : ℂ[X]) (k : ℕ) : (polyConj P).coeff k = conj (P.coeff k) :=
  Polynomial.coeff_map (starRingEnd ℂ) k

private theorem polyConj_eval_real (P : ℂ[X]) (x : ℝ) :
    (polyConj P).eval (x : ℂ) = conj (P.eval (x : ℂ)) := by
  rw [polyConj, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range,
    map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [map_mul, map_pow]

private theorem polyConj_invol (P : ℂ[X]) : polyConj (polyConj P) = P := by
  ext k
  simp [polyConj_coeff]

private theorem polyConj_natDegree (P : ℂ[X]) : (polyConj P).natDegree = P.natDegree :=
  Polynomial.natDegree_map_eq_of_injective (starRingEnd ℂ).injective P

/-- 2×2 QSP reflection signal matrix `R(x) = [[x, √(1-x²)], [√(1-x²), -x]]`. -/
@[expose] noncomputable def qspRefl (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => (x : ℂ)
    | 0, 1 => ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ)
    | 1, 0 => ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ)
    | 1, 1 => -(x : ℂ)

/-- 2×2 diagonal phase rotation matrix `e^{i φ Z} = diag(e^{i φ}, e^{-i φ})`. -/
@[expose] noncomputable def zRot (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => Complex.exp (Complex.I * φ)
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => Complex.exp (-(Complex.I * φ))

/-- `n`-step QSP matrix `∏_{k=0}^{n-1} e^{i Φ_k Z} R(x)`. -/
@[expose] noncomputable def qspMatrix : {n : ℕ} → (Fin n → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℂ
  | 0, _, _ => 1
  | _ + 1, Φ, x => zRot (Φ 0) * qspRefl x * qspMatrix (fun i => Φ i.succ) x

private theorem qspRefl_mul_self {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    qspRefl x * qspRefl x = 1 := by
  have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, qspRefl, Matrix.of_apply, Matrix.one_apply,
      ↓reduceIte]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      Real.mul_self_sqrt h1]
    norm_num [sq]
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, qspRefl, Matrix.of_apply, Matrix.one_apply]
    have hne : (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ := by decide
    simp only [hne, ↓reduceIte]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, qspRefl, Matrix.of_apply, Matrix.one_apply]
    have hne : (⟨1, by decide⟩ : Fin 2) ≠ ⟨0, by decide⟩ := by decide
    simp only [hne, ↓reduceIte]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, qspRefl, Matrix.of_apply, Matrix.one_apply,
      ↓reduceIte]
    rw [neg_mul_neg, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      Real.mul_self_sqrt h1]
    norm_num [sq]

private theorem zRot_add (φ₁ φ₂ : ℝ) : zRot φ₁ * zRot φ₂ = zRot (φ₁ + φ₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [zRot, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add] <;> ring_nf

private theorem zRot_zero : zRot 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [zRot]

private theorem qspMatrix_neg : ∀ {n : ℕ} (Φ : Fin n → ℝ) (x : ℝ) (i j : Fin 2),
    qspMatrix (-Φ) x i j = conj (qspMatrix Φ x i j)
  | 0, _, _, i, j => by fin_cases i <;> fin_cases j <;> simp [qspMatrix]
  | n + 1, Φ, x, i, j => by
    simp only [qspMatrix, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
    have hz : ∀ (a b : Fin 2), zRot ((-Φ) 0) a b = conj (zRot (Φ 0) a b) := by
      intro a b
      fin_cases a <;> fin_cases b <;>
        simp [zRot, ← Complex.exp_conj, Complex.conj_I]
    have hr : ∀ (a b : Fin 2), conj (qspRefl x a b) = qspRefl x a b := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [qspRefl]
    have hrec : ∀ (a b : Fin 2),
        qspMatrix (fun k => (-Φ) k.succ) x a b = conj (qspMatrix (fun k => Φ k.succ) x a b) := by
      intro a b
      exact qspMatrix_neg (fun k => Φ k.succ) x a b
    simp only [hz, hr, hrec]

/-- Inductive QSP decomposition: every normalized parity polynomial pair `(P, Q)` of formal
degree `n` arises as `qspMatrix Φ x * zRot φ₀` on `[-1, 1]`. -/
private theorem qsp_decompose : ∀ (n : ℕ) (P Q : ℂ[X]),
    P.natDegree ≤ n →
    (n = 0 → Q = 0) →
    Q.natDegree ≤ n - 1 →
    (∀ z : ℂ, P.eval (-z) = (-1 : ℂ) ^ n * P.eval z) →
    (∀ z : ℂ, Q.eval (-z) = (-1 : ℂ) ^ (n - 1) * Q.eval z) →
    P * polyConj P + (1 - X ^ 2) * (Q * polyConj Q) = 1 →
    ∃ (Φ : Fin n → ℝ) (φ₀ : ℝ), ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      let M := qspMatrix Φ x * zRot φ₀
      M 0 0 = P.eval (x : ℂ) ∧
      M 0 1 = Q.eval (x : ℂ) * ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) ∧
      M 1 0 = ((-1 : ℂ) ^ (n + 1)) * (polyConj Q).eval (x : ℂ) *
        ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) ∧
      M 1 1 = ((-1 : ℂ) ^ n) * (polyConj P).eval (x : ℂ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P Q hPdeg hQ0 hQdeg hPpar hQpar hnorm
    rcases eq_or_ne n 0 with rfl | hn0
    · -- Base case n = 0: Q = 0, P = C c with ‖c‖ = 1.
      have hQeq : Q = 0 := hQ0 rfl
      have hPconst : P = C (P.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hPdeg)
      have hmul : P.coeff 0 * conj (P.coeff 0) = 1 := by
        have hc := congrArg (fun p => p.eval 0) hnorm
        rw [hQeq, hPconst] at hc
        simpa [polyConj] using hc
      have hnorm1 : ‖P.coeff 0‖ = 1 := by
        have hsq : ‖P.coeff 0‖ ^ 2 = 1 := by
          have : ((‖P.coeff 0‖ ^ 2 : ℝ) : ℂ) = 1 := by
            rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hmul]
          exact Complex.ofReal_injective (by simpa using this)
        nlinarith [norm_nonneg (P.coeff 0)]
      let φ₀ : ℝ := Complex.arg (P.coeff 0)
      have hexp : Complex.exp (Complex.I * φ₀) = P.coeff 0 := by
        have := Complex.norm_mul_exp_arg_mul_I (P.coeff 0)
        rw [hnorm1, Complex.ofReal_one, one_mul, mul_comm] at this
        exact this
      have hexp_neg : Complex.exp (-(Complex.I * φ₀)) = conj (P.coeff 0) := by
        rw [← hexp, ← Complex.exp_conj]
        simp [Complex.conj_I]
      refine ⟨Fin.elim0, φ₀, fun x _ => ?_⟩
      rw [hPconst, hQeq]
      simp only [qspMatrix, one_mul, zRot, Matrix.of_apply, polyConj,
        Polynomial.map_C, Polynomial.map_zero, Polynomial.eval_C, Polynomial.eval_zero,
        pow_zero, one_mul, zero_mul, mul_zero]
      exact ⟨hexp, trivial, trivial, hexp_neg⟩
    -- Now n ≥ 1. Write n = m + 1.
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    -- Helper: parity kills coefficients of opposite parity.
    have coeff_parity_zero : ∀ (R : ℂ[X]) (d k : ℕ),
        (∀ z : ℂ, R.eval (-z) = (-1 : ℂ) ^ d * R.eval z) →
        (d + k) % 2 = 1 → R.coeff k = 0 := by
      intro R d k hpar hodd
      have hcomp : R.comp (C (-1 : ℂ) * X) = C ((-1 : ℂ) ^ d) * R := by
        apply Polynomial.funext; intro z
        simpa [Polynomial.eval_comp] using hpar z
      have hneg : (R.comp (C (-1 : ℂ) * X)).coeff k = (-1 : ℂ) ^ k * R.coeff k := by
        have hRsum := Polynomial.as_sum_range_C_mul_X_pow R
        conv_lhs => rw [hRsum]
        rw [Polynomial.sum_comp]
        simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
          mul_pow]
        change (Polynomial.lcoeff ℂ k) _ = _
        rw [map_sum (Polynomial.lcoeff ℂ k)]
        have hterm : ∀ j : ℕ,
            (Polynomial.lcoeff ℂ k) (C (R.coeff j) * (C (-1 : ℂ) ^ j * X ^ j)) =
              if j = k then (-1 : ℂ) ^ k * R.coeff k else 0 := by
          intro j
          change (C (R.coeff j) * (C (-1 : ℂ) ^ j * X ^ j)).coeff k = _
          rw [← map_pow C, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          by_cases hjk : j = k
          · subst hjk; simp [mul_comm]
          · simp [hjk, Ne.symm hjk]
        simp_rw [hterm]
        by_cases hk : k ∈ Finset.range (R.natDegree + 1)
        · rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk; simp [hjk]
          · intro h; exact (h hk).elim
        · have hgt : R.natDegree < k := by rw [Finset.mem_range] at hk; omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
          refine Finset.sum_eq_zero fun j hj => ?_
          simp [show j ≠ k from fun h => hk (h ▸ hj)]
      have hc := congrArg (fun p => p.coeff k) hcomp
      rw [hneg, Polynomial.coeff_C_mul] at hc
      have hne : (-1 : ℂ) ^ k ≠ (-1 : ℂ) ^ d := by
        intro heq
        have h1 : (-1 : ℂ) ^ (d + k) = 1 := by
          rw [pow_add, ← heq, ← sq, ← pow_mul, mul_comm, pow_mul]; norm_num
        have h2 : (-1 : ℂ) ^ (d + k) = -1 := by
          obtain ⟨t, ht⟩ : ∃ t, d + k = 2 * t + 1 := ⟨(d + k) / 2, by omega⟩
          rw [ht, pow_add, pow_mul]; norm_num
        rw [h1] at h2; norm_num at h2
      have hsub : ((-1 : ℂ) ^ k - (-1 : ℂ) ^ d) * R.coeff k = 0 := by linear_combination hc
      exact (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 hne)
    -- Compare degree 2*(m+1) coefficient in hnorm to get ‖P.coeff (m+1)‖ = ‖Q.coeff m‖.
    have hlead_norm : ‖P.coeff (m + 1)‖ = ‖Q.coeff m‖ := by
      have hc := congrArg (fun p => p.coeff (2 * (m + 1))) hnorm
      have h1 : (1 : ℂ[X]).coeff (2 * (m + 1)) = 0 := by
        rw [Polynomial.coeff_one]; simp [show 2 * (m + 1) ≠ 0 by omega]
      rw [Polynomial.coeff_add, h1] at hc
      have hPP : (P * polyConj P).coeff (2 * (m + 1)) =
          P.coeff (m + 1) * conj (P.coeff (m + 1)) := by
        rw [Polynomial.coeff_mul]
        rw [Finset.sum_eq_single (m + 1, m + 1)]
        · rw [polyConj_coeff]
        · intro ab hab hne
          rw [Finset.mem_antidiagonal] at hab
          by_cases hgt : m + 1 < ab.1
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hPdeg hgt), zero_mul]
          · have hgt2 : m + 1 < ab.2 := by
              by_contra hle; apply hne; ext <;> omega
            have h0 : (polyConj P).coeff ab.2 = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt
                (by rw [polyConj_natDegree]; exact lt_of_le_of_lt hPdeg hgt2)
            rw [h0, mul_zero]
        · intro h
          exact (h (Finset.mem_antidiagonal.2 (by omega))).elim
      have hQQ : ((1 - X ^ 2) * (Q * polyConj Q)).coeff (2 * (m + 1)) =
          -(Q.coeff m * conj (Q.coeff m)) := by
        rw [sub_mul, one_mul, Polynomial.coeff_sub]
        have hdegQQ : (Q * polyConj Q).natDegree ≤ 2 * m := by
          refine (Polynomial.natDegree_mul_le).trans ?_
          rw [polyConj_natDegree]; omega
        have hzero1 : (Q * polyConj Q).coeff (2 * (m + 1)) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hX2 : (X ^ 2 * (Q * polyConj Q)).coeff (2 * (m + 1)) =
            (Q * polyConj Q).coeff (2 * m) := by
          rw [Polynomial.coeff_X_pow_mul']
          simp [show 2 ≤ 2 * (m + 1) by omega, show 2 * (m + 1) - 2 = 2 * m by omega]
        have hQQm : (Q * polyConj Q).coeff (2 * m) = Q.coeff m * conj (Q.coeff m) := by
          rw [Polynomial.coeff_mul]
          rw [Finset.sum_eq_single (m, m)]
          · rw [polyConj_coeff]
          · intro ab hab hne
            rw [Finset.mem_antidiagonal] at hab
            by_cases hgt : m < ab.1
            · have hQgt : Q.natDegree < ab.1 := lt_of_le_of_lt (by simpa using hQdeg) hgt
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt hQgt, zero_mul]
            · have hgt2 : m < ab.2 := by
                by_contra hle; apply hne; ext <;> omega
              have h0 : (polyConj Q).coeff ab.2 = 0 :=
                Polynomial.coeff_eq_zero_of_natDegree_lt
                  (by rw [polyConj_natDegree]; exact lt_of_le_of_lt (by simpa using hQdeg) hgt2)
              rw [h0, mul_zero]
          · intro h
            exact (h (Finset.mem_antidiagonal.2 (by omega))).elim
        rw [hzero1, hX2, hQQm, zero_sub]
      rw [hPP, hQQ, Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq] at hc
      have hsq : ‖P.coeff (m + 1)‖ ^ 2 = ‖Q.coeff m‖ ^ 2 := by
        have hC : ((‖P.coeff (m + 1)‖ ^ 2 : ℝ) : ℂ) = ((‖Q.coeff m‖ ^ 2 : ℝ) : ℂ) := by
          linear_combination hc
        exact Complex.ofReal_injective hC
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
    by_cases hp0 : P.coeff (m + 1) = 0
    · -- Subcase A: leading coefficient vanishes, drop degree by 2 and pad with (0, 0).
      have hq0 : Q.coeff m = 0 := by
        rw [← norm_eq_zero, ← hlead_norm, hp0, norm_zero]
      rcases eq_or_ne m 0 with rfl | hm0
      · -- m = 0, so n = 1, P.natDegree ≤ 1, P.coeff 1 = 0, P odd → P = 0, Q = 0, contradicts hnorm.
        have hP0 : P = 0 := by
          ext k
          rcases lt_or_ge k 2 with hk | hk
          · interval_cases k
            · exact coeff_parity_zero P 1 0 hPpar (by decide)
            · exact hp0
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hPdeg hk)
        have hQ0' : Q = 0 := by
          ext k
          rcases eq_or_ne k 0 with rfl | hk
          · exact hq0
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hQdeg; simp at this; omega)
        rw [hP0, hQ0'] at hnorm
        simp at hnorm
      · -- m ≥ 1, so drop to m - 1 = (m + 1) - 2!
        have hPdeg' : P.natDegree ≤ m - 1 := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro k hk
          by_cases h1 : k = m
          · exact h1 ▸ coeff_parity_zero P (m + 1) m hPpar (by omega)
          · by_cases h2 : k = m + 1
            · exact h2 ▸ hp0
            · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hQ0' : m - 1 = 0 → Q = 0 := by
          intro hm1
          have hm_eq : m = 1 := by omega
          subst hm_eq
          ext k
          rcases lt_or_ge k 2 with hk | hk
          · interval_cases k
            · exact coeff_parity_zero Q 1 0 (by simpa using hQpar) (by decide)
            · exact hq0
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hQdeg; simp at this; omega)
        have hQdeg' : Q.natDegree ≤ m - 1 - 1 := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro k hk
          by_cases h1 : k = m - 1
          · exact h1 ▸ coeff_parity_zero Q m (m - 1) (by simpa using hQpar) (by omega)
          · by_cases h2 : k = m
            · exact h2 ▸ hq0
            · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hQdeg; simp at this; omega)
        have hPpar' : ∀ z : ℂ, P.eval (-z) = (-1 : ℂ) ^ (m - 1) * P.eval z := by
          intro z
          rw [hPpar z]
          have : (-1 : ℂ) ^ (m + 1) = (-1 : ℂ) ^ (m - 1) := by
            have h2 : m + 1 = (m - 1) + 2 := by omega
            rw [h2, pow_add]; norm_num
          rw [this]
        have hQpar' : ∀ z : ℂ, Q.eval (-z) = (-1 : ℂ) ^ (m - 1 - 1) * Q.eval z := by
          intro z
          by_cases hm1 : m = 1
          · simp [hQ0' (by omega)]
          · rw [show (-1 : ℂ) ^ (m - 1 - 1) = (-1 : ℂ) ^ m by
              have h2 : m = (m - 1 - 1) + 2 := by omega
              rw [h2, pow_add]; norm_num]
            simpa using hQpar z
        obtain ⟨Φ', φ₀, hΦ'⟩ := ih (m - 1) (by omega) P Q hPdeg' hQ0' hQdeg' hPpar' hQpar' hnorm
        let Φ : Fin (m + 1) → ℝ := fun i =>
          if h : 2 ≤ i.val then Φ' ⟨i.val - 2, by omega⟩ else 0
        refine ⟨Φ, φ₀, fun x hx => ?_⟩
        -- Prepending two zeros gives zRot 0 * qspRefl x * zRot 0 * qspRefl x = 1!
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := Nat.exists_eq_succ_of_ne_zero hm0
        have hsub : qspMatrix Φ x = qspMatrix Φ' x := by
          change zRot (Φ 0) * qspRefl x * (zRot (Φ 1) * qspRefl x *
            qspMatrix (fun i : Fin k => Φ i.succ.succ) x) = qspMatrix Φ' x
          have h0 : Φ 0 = 0 := by simp [Φ]
          have h1 : Φ 1 = 0 := by simp [Φ]
          have htail : (fun i : Fin k => Φ i.succ.succ) = Φ' := by
            ext i; simp [Φ]
          rw [h0, h1, htail, zRot_zero, one_mul, ← Matrix.mul_assoc,
            qspRefl_mul_self hx, one_mul]
        have hM := hΦ' x hx
        rw [hsub]
        have hp1 : (-1 : ℂ) ^ (k + 1 + 1 + 1) = (-1 : ℂ) ^ (k + 1) := by
          rw [show k + 1 + 1 + 1 = (k + 1) + 2 by omega, pow_add]; norm_num
        have hp2 : (-1 : ℂ) ^ (k + 1 + 1) = (-1 : ℂ) ^ k := by
          rw [show k + 1 + 1 = k + 2 by omega, pow_add]; norm_num
        simpa [hp1, hp2] using hM
    · -- Subcase B: P.coeff (m+1) ≠ 0, Q.coeff m ≠ 0. Peel off zRot φ * qspRefl x!
      have hq_ne : Q.coeff m ≠ 0 := by
        intro h; apply hp0; rw [← norm_eq_zero, hlead_norm, h, norm_zero]
      let s : ℂ := (-1 : ℂ) ^ (m + 1)
      have hs2 : s * s = 1 := by
        dsimp [s]; rw [← sq, ← pow_mul, mul_comm, pow_mul]; norm_num
      have hs_conj : conj s = s := by dsimp [s]; simp
      let u : ℂ := -s * P.coeff (m + 1) / conj (Q.coeff m)
      have hu_norm : ‖u‖ = 1 := by
        dsimp [u, s]
        rw [norm_div, norm_mul, norm_neg, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          Complex.norm_conj, hlead_norm, div_self (norm_ne_zero_iff.2 hq_ne)]
      let φ : ℝ := Complex.arg u / 2
      have hexp2 : Complex.exp (Complex.I * (2 * φ : ℝ)) = u := by
        have harg : (2 * φ : ℝ) = Complex.arg u := by dsimp [φ]; ring
        rw [harg]
        have := Complex.norm_mul_exp_arg_mul_I u
        rw [hu_norm, Complex.ofReal_one, one_mul, mul_comm] at this
        exact this
      let eP : ℂ := Complex.exp (Complex.I * φ)
      let eM : ℂ := Complex.exp (-(Complex.I * φ))
      have hePM : eP * eM = 1 := by
        dsimp [eP, eM]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      have heP_sq : eP * eP = u := by
        dsimp [eP]; rw [← Complex.exp_add]
        have : Complex.I * φ + Complex.I * φ = Complex.I * ((2 * φ : ℝ) : ℂ) := by
          push_cast; ring
        rw [this, hexp2]
      have heP_conj : conj eP = eM := by
        dsimp [eP, eM]; rw [← Complex.exp_conj]; simp [Complex.conj_I]
      have heM_conj : conj eM = eP := by
        dsimp [eP, eM]; rw [← Complex.exp_conj]; simp [Complex.conj_I]
      let P' : ℂ[X] := C eM * X * P - C (s * eP) * (1 - X ^ 2) * polyConj Q
      let Q' : ℂ[X] := C eM * X * Q + C (s * eP) * polyConj P
      -- Parities of P' and Q'.
      have hP'par : ∀ z : ℂ, P'.eval (-z) = (-1 : ℂ) ^ m * P'.eval z := by
        intro z
        have hp := hPpar z
        have hq : (polyConj Q).eval (-z) = (-1 : ℂ) ^ m * (polyConj Q).eval z := by
          have hcomp : (polyConj Q).comp (C (-1 : ℂ) * X) = C ((-1 : ℂ) ^ m) * polyConj Q := by
            have hQcomp : Q.comp (C (-1 : ℂ) * X) = C ((-1 : ℂ) ^ m) * Q := by
              apply Polynomial.funext; intro w; simpa [Polynomial.eval_comp] using hQpar w
            have hmap := congrArg polyConj hQcomp
            have hL : polyConj (Q.comp (C (-1 : ℂ) * X)) = (polyConj Q).comp (C (-1 : ℂ) * X) := by
              simp [polyConj, Polynomial.map_comp]
            rw [hL] at hmap
            simpa [polyConj, Polynomial.map_mul, Polynomial.map_C] using hmap
          simpa [Polynomial.eval_comp] using congrArg (fun p => p.eval z) hcomp
        simp only [P', Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow, neg_sq, hp, hq]
        rw [pow_succ]
        ring
      have hQ'par : ∀ z : ℂ, Q'.eval (-z) = (-1 : ℂ) ^ (m - 1) * Q'.eval z := by
        intro z
        rcases eq_or_ne m 0 with rfl | hm0
        · -- When m = 0, Q' = 0.
          have hQdeg0 : Q.natDegree = 0 := by simpa using hQdeg
          have hQconst : Q = C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQdeg0
          have hP0_c : P.coeff 0 = 0 := coeff_parity_zero P 1 0 hPpar (by decide)
          have hP_lin : P = C (P.coeff 1) * X := by
            ext k
            rcases lt_or_ge k 2 with hk | hk
            · interval_cases k
              · simp [hP0_c]
              · simp
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hPdeg hk),
                Polynomial.coeff_C_mul, Polynomial.coeff_X]
              simp [show (1 : ℕ) ≠ k by omega]
          have hQ'zero : Q' = 0 := by
            have hcancel : eM * Q.coeff 0 + s * eP * conj (P.coeff 1) = 0 := by
              have hc : conj (Q.coeff 0) ≠ 0 := by simpa using hq_ne
              have hprod : eP * (eM * Q.coeff 0 + s * eP * conj (P.coeff 1)) = 0 := by
                have hnorm_eq : P.coeff 1 * conj (P.coeff 1) = Q.coeff 0 * conj (Q.coeff 0) := by
                  rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
                    Complex.normSq_eq_norm_sq, hlead_norm]
                calc eP * (eM * Q.coeff 0 + s * eP * conj (P.coeff 1))
                    = (eP * eM) * Q.coeff 0 + s * (eP * eP) * conj (P.coeff 1) := by ring
                  _ = Q.coeff 0 + s * u * conj (P.coeff 1) := by rw [hePM, one_mul, heP_sq]
                  _ = Q.coeff 0 - (s * s) * (P.coeff 1 * conj (P.coeff 1)) / conj (Q.coeff 0) := by
                        dsimp [u]; ring
                  _ = Q.coeff 0 - (Q.coeff 0 * conj (Q.coeff 0)) / conj (Q.coeff 0) := by
                        rw [hs2, one_mul, hnorm_eq]
                  _ = 0 := by field_simp [hc]; ring
              exact (mul_eq_zero.1 hprod).resolve_left (Complex.exp_ne_zero _)
            dsimp [Q']
            rw [hQconst, hP_lin, polyConj, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
            have : C eM * X * C (Q.coeff 0) + C (s * eP) * (C (conj (P.coeff 1)) * X) =
                C (eM * Q.coeff 0 + s * eP * conj (P.coeff 1)) * X := by
              simp only [map_add, map_mul]; ring
            rw [this, hcancel, map_zero, zero_mul]
          simp [hQ'zero]
        · have hp : (polyConj P).eval (-z) = (-1 : ℂ) ^ (m + 1) * (polyConj P).eval z := by
            have hcomp : (polyConj P).comp (C (-1 : ℂ) * X) =
              C ((-1 : ℂ) ^ (m + 1)) * polyConj P := by
              have hPcomp : P.comp (C (-1 : ℂ) * X) = C ((-1 : ℂ) ^ (m + 1)) * P := by
                apply Polynomial.funext; intro w; simpa [Polynomial.eval_comp] using hPpar w
              have hmap := congrArg polyConj hPcomp
              have hL : polyConj (P.comp (C (-1 : ℂ) * X)) =
                  (polyConj P).comp (C (-1 : ℂ) * X) := by
                simp [polyConj, Polynomial.map_comp]
              rw [hL] at hmap
              simpa [polyConj, Polynomial.map_mul, Polynomial.map_C] using hmap
            simpa [Polynomial.eval_comp] using congrArg (fun p => p.eval z) hcomp
          have hq := hQpar z
          simp only [Q', Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, hp, hq]
          have hm1 : (-1 : ℂ) ^ (m + 1) = (-1 : ℂ) ^ (m - 1) := by
            have : m + 1 = (m - 1) + 2 := by omega
            rw [this, pow_add]; norm_num
          have hm2 : -((-1 : ℂ) ^ m) = (-1 : ℂ) ^ (m - 1) := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega]
            rw [pow_succ]; ring
          rw [hm1]
          calc eM * -z * ((-1 : ℂ) ^ m * Q.eval z) +
            s * eP * ((-1 : ℂ) ^ (m - 1) * (polyConj P).eval z)
              = (-((-1 : ℂ) ^ m)) * (eM * z * Q.eval z) +
                  (-1 : ℂ) ^ (m - 1) * (s * eP * (polyConj P).eval z) := by ring
            _ = (-1 : ℂ) ^ (m - 1) * (eM * z * Q.eval z + s * eP * (polyConj P).eval z) := by
                  rw [hm2]; ring
      -- Cancellation of leading coefficients of P' and Q'.
      have hP'top_cancel : eM * P.coeff (m + 1) + s * eP * conj (Q.coeff m) = 0 := by
        have hc : conj (Q.coeff m) ≠ 0 := by simpa using hq_ne
        have hprod : eP * (eM * P.coeff (m + 1) + s * eP * conj (Q.coeff m)) = 0 := by
          calc eP * (eM * P.coeff (m + 1) + s * eP * conj (Q.coeff m))
              = (eP * eM) * P.coeff (m + 1) + s * (eP * eP) * conj (Q.coeff m) := by ring
            _ = P.coeff (m + 1) + s * u * conj (Q.coeff m) := by rw [hePM, one_mul, heP_sq]
            _ = P.coeff (m + 1) - (s * s) * P.coeff (m +
              1) * (conj (Q.coeff m) / conj (Q.coeff m)) := by
                  dsimp [u]; ring
            _ = 0 := by rw [hs2, div_self hc]; ring
        exact (mul_eq_zero.1 hprod).resolve_left (Complex.exp_ne_zero _)
      have hQ'top_cancel : eM * Q.coeff m + s * eP * conj (P.coeff (m + 1)) = 0 := by
        have hc : conj (Q.coeff m) ≠ 0 := by simpa using hq_ne
        have hnorm_eq : P.coeff (m + 1) * conj (P.coeff (m + 1)) =
          Q.coeff m * conj (Q.coeff m) := by
          rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.normSq_eq_norm_sq, hlead_norm]
        have hprod : eP * (eM * Q.coeff m + s * eP * conj (P.coeff (m + 1))) = 0 := by
          calc eP * (eM * Q.coeff m + s * eP * conj (P.coeff (m + 1)))
              = (eP * eM) * Q.coeff m + s * (eP * eP) * conj (P.coeff (m + 1)) := by ring
            _ = Q.coeff m + s * u * conj (P.coeff (m + 1)) := by rw [hePM, one_mul, heP_sq]
            _ = Q.coeff m - (s * s) * (P.coeff (m + 1) * conj (P.coeff (m +
              1))) / conj (Q.coeff m) := by
                  dsimp [u]; ring
            _ = Q.coeff m - (Q.coeff m * conj (Q.coeff m)) / conj (Q.coeff m) := by
                  rw [hs2, one_mul, hnorm_eq]
            _ = 0 := by field_simp [hc]; ring
        exact (mul_eq_zero.1 hprod).resolve_left (Complex.exp_ne_zero _)
      -- Degree bounds for P' and Q'.
      have hQd : Q.natDegree ≤ m := by simpa using hQdeg
      have hP'deg : P'.natDegree ≤ m := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro k hk
        by_cases hk1 : k = m + 1
        · exact hk1 ▸ coeff_parity_zero P' m (m + 1) hP'par (by omega)
        · have hk2 : m + 2 ≤ k := by omega
          have h1 : (C eM * X * P).coeff k = eM * P.coeff (k - 1) := by
            obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
            rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
            rfl
          have h2 : (C (s * eP) * (1 - X ^ 2) * polyConj Q).coeff k =
              s * eP * ((polyConj Q).coeff k - (polyConj Q).coeff (k - 2)) := by
            rw [mul_assoc, Polynomial.coeff_C_mul, sub_mul, one_mul, Polynomial.coeff_sub,
              Polynomial.coeff_X_pow_mul']
            simp [show 2 ≤ k by omega]
          change (C eM * X * P - C (s * eP) * (1 - X ^ 2) * polyConj Q).coeff k = 0
          rw [Polynomial.coeff_sub, h1, h2]
          by_cases hk_eq : k = m + 2
          · subst hk_eq
            have hQ0c : (polyConj Q).coeff (m + 2) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [polyConj_natDegree]; omega)
            rw [hQ0c, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, polyConj_coeff]
            linear_combination hP'top_cancel
          · have hP0c : P.coeff (k - 1) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            have hQ1c : (polyConj Q).coeff k = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [polyConj_natDegree]; omega)
            have hQ2c : (polyConj Q).coeff (k - 2) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [polyConj_natDegree]; omega)
            rw [hP0c, hQ1c, hQ2c]; ring
      have hQ'coeff_ge : ∀ k, m + 1 ≤ k → Q'.coeff k = 0 := by
        intro k hk
        have h1 : (C eM * X * Q).coeff k = eM * Q.coeff (k - 1) := by
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
          rfl
        have h2 : (C (s * eP) * polyConj P).coeff k = s * eP * conj (P.coeff k) := by
          rw [Polynomial.coeff_C_mul, polyConj_coeff]
        change (C eM * X * Q + C (s * eP) * polyConj P).coeff k = 0
        rw [Polynomial.coeff_add, h1, h2]
        by_cases hk_eq : k = m + 1
        · subst hk_eq
          simpa using hQ'top_cancel
        · have hQ0c : Q.coeff (k - 1) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have hP0c : P.coeff k = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hQ0c, hP0c, map_zero]; ring
      have hQ'0 : m = 0 → Q' = 0 := by
        intro hm0
        subst hm0
        ext k
        rcases eq_or_ne k 0 with rfl | hk
        · have hP0c : P.coeff 0 = 0 := coeff_parity_zero P 1 0 hPpar (by decide)
          simp [Q', polyConj_coeff, hP0c]
        · exact hQ'coeff_ge k (by omega)
      have hQ'deg : Q'.natDegree ≤ m - 1 := by
        rcases eq_or_ne m 0 with rfl | hm0
        · simp [hQ'0 rfl]
        · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro k hk
          by_cases hkm : k = m
          · exact hkm ▸ coeff_parity_zero Q' (m - 1) m hQ'par (by omega)
          · exact hQ'coeff_ge k (by omega)
      -- Polynomial normalization of (P', Q').
      have hnorm' : P' * polyConj P' + (1 - X ^ 2) * (Q' * polyConj Q') = 1 := by
        have hP'c : polyConj P' =
            C eP * X * polyConj P - C (s * eM) * (1 - X ^ 2) * Q := by
          simp only [P', polyConj, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
            Polynomial.map_X, Polynomial.map_one, Polynomial.map_pow, map_mul, heM_conj, heP_conj,
            hs_conj]
          have hQinv : (Q.map (starRingEnd ℂ)).map (starRingEnd ℂ) = Q := polyConj_invol Q
          rw [hQinv]
        have hQ'c : polyConj Q' = C eP * X * polyConj Q + C (s * eM) * P := by
          simp only [Q', polyConj, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
            Polynomial.map_X, map_mul, heM_conj, heP_conj, hs_conj]
          have hPinv : (P.map (starRingEnd ℂ)).map (starRingEnd ℂ) = P := polyConj_invol P
          rw [hPinv]
        rw [hP'c, hQ'c]
        dsimp [P', Q']
        have hc1 : C eM * C eP = (1 : ℂ[X]) := by
          rw [← map_mul, mul_comm, hePM, map_one]
        have hc2 : C (s * eP) * C (s * eM) = (1 : ℂ[X]) := by
          rw [← map_mul]
          have : (s * eP) * (s * eM) = 1 := by
            calc (s * eP) * (s * eM) = (s * s) * (eP * eM) := by ring
              _ = 1 := by rw [hs2, hePM, mul_one]
          rw [this, map_one]
        calc
          (C eM * X * P - C (s * eP) * (1 - X ^ 2) * polyConj Q) *
              (C eP * X * polyConj P - C (s * eM) * (1 - X ^ 2) * Q) +
            (1 - X ^ 2) * ((C eM * X * Q + C (s * eP) * polyConj P) *
              (C eP * X * polyConj Q + C (s * eM) * P))
              = (C eM * C eP) * (X ^ 2 * (P * polyConj P)) +
                (C (s * eP) * C (s * eM)) * ((1 - X ^ 2) ^ 2 * (Q * polyConj Q)) +
                (C eM * C eP) * ((1 - X ^ 2) * X ^ 2 * (Q * polyConj Q)) +
                (C (s * eP) * C (s * eM)) * ((1 - X ^ 2) * (P * polyConj P)) +
                ((C eM * C (s * eM)) - (C eM * C (s * eM))) * (X * (1 - X ^ 2) * P * Q) +
                ((C (s * eP) * C eP) - (C (s * eP) * C eP)) *
                  (X * (1 - X ^ 2) * polyConj P * polyConj Q) := by ring
          _ = P * polyConj P + (1 - X ^ 2) * (Q * polyConj Q) := by
                rw [hc1, hc2]; ring
          _ = 1 := hnorm
      -- Apply induction hypothesis to (m, P', Q') and prepend φ!
      obtain ⟨Φ', φ₀, hΦ'⟩ := ih m (by omega) P' Q' hP'deg hQ'0 hQ'deg hP'par hQ'par hnorm'
      let Φ : Fin (m + 1) → ℝ := Fin.cons φ Φ'
      refine ⟨Φ, φ₀, fun x hx => ?_⟩
      have hM' := hΦ' x hx
      have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hsqrt_sq : ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) * ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) =
          1 - (x : ℂ) ^ 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1x]; push_cast; rfl
      have htail : (fun i : Fin m => Φ i.succ) = Φ' := by ext i; simp [Φ]
      have hstep : qspMatrix Φ x * zRot φ₀ = zRot φ * qspRefl x * (qspMatrix Φ' x * zRot φ₀) := by
        change (zRot (Φ 0) * qspRefl x * qspMatrix (fun i => Φ i.succ) x) * zRot φ₀ = _
        rw [htail]; simp [Φ, Matrix.mul_assoc]
      have hP'c_eval : (polyConj P').eval (x : ℂ) =
          eP * (x : ℂ) * (polyConj P).eval (x : ℂ) -
            s * eM * (1 - (x : ℂ) ^ 2) * Q.eval (x : ℂ) := by
        rw [polyConj_eval_real]
        simp only [P', Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow, map_sub, map_mul, map_one,
          map_pow, heM_conj, heP_conj, hs_conj, Complex.conj_ofReal, polyConj_eval_real]
        simp
      have hQ'c_eval : (polyConj Q').eval (x : ℂ) =
          eP * (x : ℂ) * (polyConj Q).eval (x : ℂ) + s * eM * P.eval (x : ℂ) := by
        rw [polyConj_eval_real]
        simp only [Q', Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, map_add, map_mul, heM_conj, heP_conj, hs_conj, Complex.conj_ofReal,
          polyConj_eval_real]
        simp
      have hP'e : P'.eval (x : ℂ) =
          eM * (x : ℂ) * P.eval (x : ℂ) -
            s * eP * (1 - (x : ℂ) ^ 2) * (polyConj Q).eval (x : ℂ) := by
        simp [P']
      have hQ'e : Q'.eval (x : ℂ) =
          eM * (x : ℂ) * Q.eval (x : ℂ) + s * eP * (polyConj P).eval (x : ℂ) := by
        simp [Q']
      set M' := qspMatrix Φ' x * zRot φ₀
      set r := ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ)
      have hM'00 : M' 0 0 = P'.eval (x : ℂ) := hM'.1
      have hM'01 : M' 0 1 = Q'.eval (x : ℂ) * r := hM'.2.1
      have hM'10 : M' 1 0 = s * (polyConj Q').eval (x : ℂ) * r := hM'.2.2.1
      have hM'11 : M' 1 1 = (-s) * (polyConj P').eval (x : ℂ) := by
        have : (-1 : ℂ) ^ m = -s := by dsimp [s]; rw [pow_succ]; ring
        rw [← this]; exact hM'.2.2.2
      have hzR : zRot φ * qspRefl x = Matrix.of fun i j =>
          match i, j with
          | 0, 0 => eP * (x : ℂ)
          | 0, 1 => eP * r
          | 1, 0 => eM * r
          | 1, 1 => -eM * (x : ℂ) := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [zRot, qspRefl, Matrix.mul_apply, Fin.sum_univ_two, eP, eM, r]
      rw [hstep, hzR]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, hM'00, hM'10, hP'e,
          hQ'c_eval]
        calc eP * (x : ℂ) * (eM * (x : ℂ) * P.eval (x : ℂ) -
              s * eP * (1 - (x : ℂ) ^ 2) * (polyConj Q).eval (x : ℂ)) +
              eP * r * (s * (eP * (x : ℂ) * (polyConj Q).eval (x : ℂ) +
                s * eM * P.eval (x : ℂ)) * r)
            = (eP * eM) * ((x : ℂ) ^ 2 * P.eval (x : ℂ) + (s * s) * (r * r) * P.eval (x : ℂ)) +
              s * eP * eP * (x : ℂ) * (polyConj Q).eval (x : ℂ) * (r * r - (1 - (x : ℂ) ^ 2)) := by
                ring
          _ = P.eval (x : ℂ) := by rw [hePM, hs2, hsqrt_sq]; ring
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, hM'01, hM'11, hQ'e,
          hP'c_eval]
        calc eP * (x : ℂ) * ((eM * (x : ℂ) * Q.eval (x : ℂ) +
              s * eP * (polyConj P).eval (x : ℂ)) * r) +
              eP * r * (-s * (eP * (x : ℂ) * (polyConj P).eval (x : ℂ) -
                s * eM * (1 - (x : ℂ) ^ 2) * Q.eval (x : ℂ)))
            = (eP * eM) * (((x : ℂ) ^ 2 + (s * s) * (1 - (x : ℂ) ^ 2)) * Q.eval (x : ℂ) * r) := by
                ring
          _ = Q.eval (x : ℂ) * r := by rw [hePM, hs2]; ring
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, hM'00, hM'10, hP'e,
          hQ'c_eval]
        have hs' : (-1 : ℂ) ^ (m + 1 + 1) = -s := by dsimp [s]; rw [pow_succ]; ring
        rw [hs']
        calc eM * r * (eM * (x : ℂ) * P.eval (x : ℂ) -
              s * eP * (1 - (x : ℂ) ^ 2) * (polyConj Q).eval (x : ℂ)) +
              -eM * (x : ℂ) * (s * (eP * (x : ℂ) * (polyConj Q).eval (x : ℂ) +
                s * eM * P.eval (x : ℂ)) * r)
            = (eP * eM) * (-s) * (polyConj Q).eval (x : ℂ) * r +
              (1 - s * s) * eM * eM * (x : ℂ) * P.eval (x : ℂ) * r := by ring
          _ = -s * (polyConj Q).eval (x : ℂ) * r := by rw [hePM, hs2]; ring
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, hM'01, hM'11, hQ'e,
          hP'c_eval]
        calc eM * r * ((eM * (x : ℂ) * Q.eval (x : ℂ) +
              s * eP * (polyConj P).eval (x : ℂ)) * r) +
              -eM * (x : ℂ) * (-s * (eP * (x : ℂ) * (polyConj P).eval (x : ℂ) -
                s * eM * (1 - (x : ℂ) ^ 2) * Q.eval (x : ℂ)))
            = (eP * eM) * s * (polyConj P).eval (x : ℂ) * (r * r + (x : ℂ) ^ 2) +
              eM * eM * (x : ℂ) * Q.eval (x : ℂ) * (r * r - (s * s) * (1 - (x : ℂ) ^ 2)) := by
                ring
          _ = s * (polyConj P).eval (x : ℂ) := by rw [hePM, hs2, hsqrt_sq]; ring

/-- **Quantum Signal Processing for bounded real parity polynomials**: For any `n ≥ 1` and real
polynomial `P_R ∈ ℝ[X]` of degree `≤ n`, parity `n mod 2`, and `|P_R(x)| ≤ 1` on `[-1, 1]`,
there exists a phase sequence `Φ : Fin n → ℝ` such that
`((qspMatrix Φ x) 0 0 + (qspMatrix (-Φ) x) 0 0) / 2 = P_R(x)` for all `x ∈ [-1, 1]`. -/
theorem qsp_real_poly {n : ℕ} (hn : 1 ≤ n) (P_R : ℝ[X]) (hdeg : P_R.natDegree ≤ n)
    (hpar : ∀ x : ℝ, P_R.eval (-x) = (-1 : ℝ) ^ n * P_R.eval x)
    (hbdd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P_R.eval x| ≤ 1) :
    ∃ Φ : Fin n → ℝ, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      (qspMatrix Φ x 0 0 + qspMatrix (-Φ) x 0 0) / 2 = ((P_R.eval x : ℝ) : ℂ) := by
  obtain ⟨P_I, Q_R, hPI_deg, hQR0, hQR_deg, hPI_par, hQR_par, hsq⟩ :=
    fejerRiesz_real_poly P_R hdeg hpar hbdd
  let P : ℂ[X] := P_R.map (algebraMap ℝ ℂ) + C Complex.I * P_I.map (algebraMap ℝ ℂ)
  let Q : ℂ[X] := Q_R.map (algebraMap ℝ ℂ)
  have hP_deg : P.natDegree ≤ n := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective]; exact hdeg
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective]; exact hPI_deg
  have hQ0 : n = 0 → Q = 0 := fun h => by simp [Q, hQR0 h]
  have hQ_deg : Q.natDegree ≤ n - 1 := by
    rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective]; exact hQR_deg
  have hmap_par : ∀ (R : ℝ[X]) (d : ℕ),
      (∀ x : ℝ, R.eval (-x) = (-1 : ℝ) ^ d * R.eval x) →
      ∀ z : ℂ, (R.map (algebraMap ℝ ℂ)).eval (-z) =
        (-1 : ℂ) ^ d * (R.map (algebraMap ℝ ℂ)).eval z := by
    intro R d hR z
    have hcomp : R.comp (C (-1 : ℝ) * X) = C ((-1 : ℝ) ^ d) * R := by
      apply Polynomial.funext; intro x; simpa [Polynomial.eval_comp] using hR x
    have hmap := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hcomp
    rw [Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.map_mul, Polynomial.map_C] at hmap
    simpa [Polynomial.eval_comp] using congrArg (fun p => p.eval z) hmap
  have hP_par : ∀ z : ℂ, P.eval (-z) = (-1 : ℂ) ^ n * P.eval z := by
    intro z
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      hmap_par P_R n hpar z, hmap_par P_I n hPI_par z]
    ring
  have hQ_par : ∀ z : ℂ, Q.eval (-z) = (-1 : ℂ) ^ (n - 1) * Q.eval z :=
    hmap_par Q_R (n - 1) hQR_par
  have hnorm : P * polyConj P + (1 - X ^ 2) * (Q * polyConj Q) = 1 := by
    have hRc : ∀ R : ℝ[X], polyConj (R.map (algebraMap ℝ ℂ)) = R.map (algebraMap ℝ ℂ) := by
      intro R; ext k; simp [polyConj_coeff]
    have hPc : polyConj P = P_R.map (algebraMap ℝ ℂ) - C Complex.I * P_I.map (algebraMap ℝ ℂ) := by
      simp only [P, polyConj, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
        Complex.conj_I, map_neg]
      rw [show (P_R.map (algebraMap ℝ ℂ)).map (starRingEnd ℂ) =
        P_R.map (algebraMap ℝ ℂ) from hRc P_R,
        show (P_I.map (algebraMap ℝ ℂ)).map (starRingEnd ℂ) = P_I.map (algebraMap ℝ ℂ) from hRc P_I]
      ring
    have hQc : polyConj Q = Q := hRc Q_R
    rw [hPc, hQc]
    dsimp [P, Q]
    have hI2 : C Complex.I * C Complex.I = (-1 : ℂ[X]) := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    have hmap_sq := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hsq
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_one, Polynomial.map_X] at hmap_sq
    calc (P_R.map (algebraMap ℝ ℂ) + C Complex.I * P_I.map (algebraMap ℝ ℂ)) *
          (P_R.map (algebraMap ℝ ℂ) - C Complex.I * P_I.map (algebraMap ℝ ℂ)) +
          (1 - X ^ 2) * (Q_R.map (algebraMap ℝ ℂ) * Q_R.map (algebraMap ℝ ℂ))
        = P_R.map (algebraMap ℝ ℂ) ^ 2 -
            (C Complex.I * C Complex.I) * P_I.map (algebraMap ℝ ℂ) ^ 2 +
            (1 - X ^ 2) * Q_R.map (algebraMap ℝ ℂ) ^ 2 := by ring
      _ = P_R.map (algebraMap ℝ ℂ) ^ 2 + P_I.map (algebraMap ℝ ℂ) ^ 2 +
            (1 - X ^ 2) * Q_R.map (algebraMap ℝ ℂ) ^ 2 := by rw [hI2]; ring
      _ = 1 := hmap_sq
  obtain ⟨Φ, φ₀, hΦ⟩ := qsp_decompose n P Q hP_deg hQ0 hQ_deg hP_par hQ_par hnorm
  -- Eliminate φ₀ by absorbing it into Φ 0 via zRot φ₀ * (qspMatrix Φ x * zRot φ₀) * zRot (-φ₀)!
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let Φ' : Fin (m + 1) → ℝ := Fin.cons (Φ 0 + φ₀) (fun i => Φ i.succ)
  refine ⟨Φ', fun x hx => ?_⟩
  have hM00 : qspMatrix Φ' x 0 0 = P.eval (x : ℂ) := by
    have hconj : qspMatrix Φ' x = zRot φ₀ * (qspMatrix Φ x * zRot φ₀) * zRot (-φ₀) := by
      have htail : (fun i : Fin m => Φ' i.succ) = fun i => Φ i.succ := by ext i; simp [Φ']
      have hhead : Φ' 0 = Φ 0 + φ₀ := by simp [Φ']
      calc qspMatrix Φ' x
          = zRot (Φ 0 + φ₀) * qspRefl x * qspMatrix (fun i => Φ i.succ) x := by
              change zRot (Φ' 0) * qspRefl x * qspMatrix (fun i => Φ' i.succ) x = _
              rw [hhead, htail]
        _ = (zRot φ₀ * zRot (Φ 0)) * qspRefl x * qspMatrix (fun i => Φ i.succ) x := by
              rw [add_comm, ← zRot_add]
        _ = zRot φ₀ * (zRot (Φ 0) * qspRefl x * qspMatrix (fun i => Φ i.succ) x) *
              (zRot φ₀ * zRot (-φ₀)) := by
              have hinv : zRot φ₀ * zRot (-φ₀) = 1 := by
                rw [zRot_add, add_neg_cancel, zRot_zero]
              simp only [hinv, Matrix.mul_one, Matrix.mul_assoc]
        _ = zRot φ₀ * (qspMatrix Φ x * zRot φ₀) * zRot (-φ₀) := by
              simp [qspMatrix, Matrix.mul_assoc]
    rw [hconj]
    have hdiag : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, (zRot φ₀ * A * zRot (-φ₀)) 0 0 = A 0 0 := by
      intro A
      simp only [Matrix.mul_apply, Fin.sum_univ_two, zRot, Matrix.of_apply, zero_mul, add_zero,
        mul_zero, Complex.ofReal_neg, mul_neg, neg_neg]
      calc Complex.exp (Complex.I * φ₀) * A 0 0 * Complex.exp (-(Complex.I * φ₀))
          = (Complex.exp (Complex.I * φ₀) * Complex.exp (-(Complex.I * φ₀))) * A 0 0 := by ring
        _ = A 0 0 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    rw [hdiag]
    exact (hΦ x hx).1
  rw [qspMatrix_neg, hM00]
  have hPval : P.eval (x : ℂ) = ((P_R.eval x : ℝ) : ℂ) + Complex.I * ((P_I.eval x : ℝ) : ℂ) := by
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map,
      ← Complex.coe_algebraMap, Polynomial.eval₂_at_apply]
  rw [hPval, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
  ring

end QSP2x2

/-! ### Part 2: Alternating Phase Modulation Sequence and QSVT -/

section QSVT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Projector-controlled NOT gate `C_Π NOT := X ⊗ Π + I ⊗ (I - Π)` on `ℂ² ⊗ H ≃ H × H`
(Gilyén et al. 2019 Definition 2; `main.tex`, line 213). -/
@[expose] def cProjNot (P : H →ₗ[ℂ] H) : (H × H) →ₗ[ℂ] (H × H) where
  toFun p := ((p.1 - P p.1) + P p.2, P p.1 + (p.2 - P p.2))
  map_add' p q := by ext <;> simp <;> abel
  map_smul' c p := by ext <;> simp [smul_add, smul_sub]

/-- Single-qubit ancilla rotation `e^{-i φ Z} ⊗ I` on `ℂ² ⊗ H ≃ H × H`. -/
@[expose] noncomputable def zRotAnc (φ : ℝ) : (H × H) →ₗ[ℂ] (H × H) where
  toFun p := (Complex.exp (-(Complex.I * φ)) • p.1, Complex.exp (Complex.I * φ) • p.2)
  map_add' p q := by ext <;> simp [smul_add]
  map_smul' c p := by
    ext
    · exact smul_comm _ _ _
    · exact smul_comm _ _ _

/-- Lifts an operator `A` on `H` to `I ⊗ A` on `ℂ² ⊗ H ≃ H × H`. -/
@[expose] def liftOp (A : H →ₗ[ℂ] H) : (H × H) →ₗ[ℂ] (H × H) where
  toFun p := (A p.1, A p.2)
  map_add' p q := by ext <;> simp
  map_smul' c p := by ext <;> simp

/-- Projector-controlled phase rotation `C_Π NOT · (e^{-i φ Z} ⊗ I) · C_Π NOT` on `H × H`. -/
@[expose] noncomputable def projPhaseGate (P : H →ₗ[ℂ] H) (φ : ℝ) : (H × H) →ₗ[ℂ] (H × H) :=
  cProjNot P ∘ₗ zRotAnc φ ∘ₗ cProjNot P

/-- Single-branch phase reflection operator `e^{i φ (2 Π - I)} = e^{i φ} Π + e^{-i φ} (I - Π)`. -/
@[expose] noncomputable def projPhase (P : H →ₗ[ℂ] H) (φ : ℝ) : H →ₗ[ℂ] H :=
  Complex.exp (Complex.I * φ) • P + Complex.exp (-(Complex.I * φ)) • (1 - P)

omit [FiniteDimensional ℂ H] in
/-- `projPhaseGate P φ` acts block-diagonally as `(projPhase P φ, projPhase P (-φ))` whenever
`P` is an idempotent projector (`P ∘ₗ P = P`). -/
theorem projPhaseGate_apply {P : H →ₗ[ℂ] H} (hP : P ∘ₗ P = P) (φ : ℝ) (u v : H) :
    projPhaseGate P φ (u, v) = (projPhase P φ u, projPhase P (-φ) v) := by
  have hPx : ∀ x : H, P (P x) = P x := fun x => LinearMap.congr_fun hP x
  ext
  · simp only [projPhaseGate, LinearMap.comp_apply, cProjNot, zRotAnc, LinearMap.coe_mk,
      AddHom.coe_mk, projPhase, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      one_apply_eq_self, map_add, map_sub, map_smul, hPx, sub_self, add_zero, zero_add]
    module
  · simp only [projPhaseGate, LinearMap.comp_apply, cProjNot, zRotAnc, LinearMap.coe_mk,
      AddHom.coe_mk, projPhase, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      one_apply_eq_self, map_add, map_sub, map_smul, hPx, sub_self, add_zero, zero_add,
      Complex.ofReal_neg, mul_neg, neg_neg]
    module

/-- Single-branch odd alternating phase sequence `W_Φ` on `H` of length `2 k + 1`. -/
@[expose] noncomputable def qsvtBranch (U P Pt : H →ₗ[ℂ] H) :
    (k : ℕ) → (Fin (2 * k + 1) → ℝ) → (H →ₗ[ℂ] H)
  | 0, Φ => projPhase Pt (Φ 0) ∘ₗ U
  | k + 1, Φ =>
      projPhase Pt (Φ 0) ∘ₗ U ∘ₗ projPhase P (Φ 1) ∘ₗ LinearMap.adjoint U ∘ₗ
        qsvtBranch U P Pt k (fun i => Φ i.succ.succ)

/-- Single-ancilla alternating phase modulation sequence `U_Φ` of odd length `2 k + 1` on
`ℂ² ⊗ H ≃ H × H` (Gilyén et al. 2019 Definition 15; `main.tex`, lines 208–214), built
exclusively from `projPhaseGate` (`C_Π NOT`, `C_{Π̃} NOT`, single-qubit `Z`-rotations) and
`liftOp U`, `liftOp (adjoint U)`. -/
@[expose] noncomputable def altPhaseSeq (U P Pt : H →ₗ[ℂ] H) :
    (k : ℕ) → (Fin (2 * k + 1) → ℝ) → ((H × H) →ₗ[ℂ] (H × H))
  | 0, Φ => projPhaseGate Pt (Φ 0) ∘ₗ liftOp U
  | k + 1, Φ =>
      projPhaseGate Pt (Φ 0) ∘ₗ liftOp U ∘ₗ projPhaseGate P (Φ 1) ∘ₗ
        liftOp (LinearMap.adjoint U) ∘ₗ altPhaseSeq U P Pt k (fun i => Φ i.succ.succ)

/-- `altPhaseSeq` acts block-diagonally as `(qsvtBranch ... Φ, qsvtBranch ... (-Φ))`. -/
theorem altPhaseSeq_apply {U P Pt : H →ₗ[ℂ] H} (hP : P ∘ₗ P = P) (hPt : Pt ∘ₗ Pt = Pt) :
    ∀ (k : ℕ) (Φ : Fin (2 * k + 1) → ℝ) (u v : H),
      altPhaseSeq U P Pt k Φ (u, v) =
        (qsvtBranch U P Pt k Φ u, qsvtBranch U P Pt k (-Φ) v)
  | 0, Φ, u, v => by
    simp only [altPhaseSeq, qsvtBranch, LinearMap.comp_apply, liftOp, LinearMap.coe_mk,
      AddHom.coe_mk, projPhaseGate_apply hPt]
    rfl
  | k + 1, Φ, u, v => by
    have ih := altPhaseSeq_apply (U := U) hP hPt k (fun i => Φ i.succ.succ) u v
    simp only [altPhaseSeq, qsvtBranch, LinearMap.comp_apply, liftOp, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [ih]
    simp only [projPhaseGate_apply hP, projPhaseGate_apply hPt]
    rfl

/-- Ancilla embedding `|+⟩ ⊗ A` mapping `x ↦ (1/√2) • (A x, A x)`. -/
@[expose] noncomputable def ketPlus (A : H →ₗ[ℂ] H) : H →ₗ[ℂ] (H × H) where
  toFun x := ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • A x, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • A x)
  map_add' x y := by ext <;> simp [smul_add]
  map_smul' c x := by
    ext
    · simp only [map_smul, Prod.smul_fst]; exact smul_comm _ _ _
    · simp only [map_smul, Prod.smul_snd]; exact smul_comm _ _ _

/-- Ancilla projection `⟨+| ⊗ A` mapping `(u, v) ↦ (1/√2) • (A u + A v)`. -/
@[expose] noncomputable def braPlus (A : H →ₗ[ℂ] H) : (H × H) →ₗ[ℂ] H where
  toFun p := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (A p.1 + A p.2)
  map_add' p q := by simp [smul_add]; abel
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, ← smul_add]
    exact smul_comm _ _ _

/-- Finite index set `{i | ς i ≤ τ}` of singular values below threshold `τ`. -/
@[expose] noncomputable def svThresholdFinset {ι : Type*} [Fintype ι] (ς : ι → ℝ)
    (τ : ℝ) : Finset ι :=
  @Finset.filter ι (fun i => ς i ≤ τ) (Classical.decPred _) Finset.univ

@[simp]
theorem mem_svThresholdFinset {ι : Type*} [Fintype ι] (ς : ι → ℝ) (τ : ℝ) (i : ι) :
    i ∈ svThresholdFinset ς τ ↔ ς i ≤ τ := by
  simp [svThresholdFinset]

/-- Singular value threshold projector `Π_{≤ τ} = ∑_{i : ς i ≤ τ} |v_i⟩⟨v_i|`
(Gilyén et al. 2019 Definition 24; `main.tex`, line 215). -/
@[expose] noncomputable def svThresholdProj {ι : Type*} [Fintype ι] (v : ι → H) (ς : ι → ℝ)
    (τ : ℝ) : H →ₗ[ℂ] H :=
  ∑ i ∈ svThresholdFinset ς τ,
    (InnerProductSpace.rankOne ℂ (v i) (v i)).toLinearMap

/-- Action of `qsvtBranch` on a singular pair `(v, w)` with singular value `s ∈ [0, 1]` matches
the 2×2 QSP matrix `qspMatrix Φ s`. -/
private theorem qsvtBranch_apply_singular {U P Pt : H →ₗ[ℂ] H}
    (hU_unit : LinearMap.adjoint U ∘ₗ U = 1 ∧ U ∘ₗ LinearMap.adjoint U = 1)
    (hPt_idem : Pt ∘ₗ Pt = Pt) (hPt_sa : LinearMap.adjoint Pt = Pt)
    {v w : H} {s : ℝ} (hv_norm : ‖v‖ = 1) (hw_norm : ‖w‖ = 1)
    (hPv : P v = v) (hPtw : Pt w = w)
    (hs0 : 0 ≤ s) (hUv : Pt (U v) = (s : ℂ) • w) (hUw : P (LinearMap.adjoint U w) = (s : ℂ) • v) :
    s ≤ 1 ∧ ∀ (k : ℕ) (Φ : Fin (2 * k + 1) → ℝ),
      Pt (qsvtBranch U P Pt k Φ v) = (qspMatrix Φ s 0 0) • w := by
  have hnorm_U : ∀ x : H, ‖U x‖ = ‖x‖ := by
    intro x
    have h1 : inner ℂ (U x) (U x) = inner ℂ x x := by
      rw [← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply, hU_unit.1, one_apply_eq_self]
    have hsq : ‖U x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
      exact_mod_cast h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  have hnorm_Pt_le : ∀ x : H, ‖Pt x‖ ≤ ‖x‖ := by
    intro x
    have hinner : inner ℂ (Pt x) (x - Pt x) = 0 := by
      rw [← LinearMap.adjoint_inner_right, hPt_sa, map_sub, ← LinearMap.comp_apply, hPt_idem,
        sub_self, inner_zero_right]
    have hsq : ‖x‖ ^ 2 = ‖Pt x‖ ^ 2 + ‖x - Pt x‖ ^ 2 := by
      have hx : x = Pt x + (x - Pt x) := by abel
      conv_lhs => rw [hx]
      rw [norm_add_sq (𝕜 := ℂ), hinner]
      simp
    have : ‖Pt x‖ ^ 2 ≤ ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x - Pt x‖]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
  have hs1 : s ≤ 1 := by
    have hle : ‖Pt (U v)‖ ≤ ‖U v‖ := hnorm_Pt_le (U v)
    rw [hUv, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0, hw_norm, mul_one,
      hnorm_U, hv_norm] at hle
    exact hle
  refine ⟨hs1, ?_⟩
  -- Handle s = 0, s = 1, and 0 < s < 1 cleanly.
  by_cases hs_zero : s = 0
  · subst hs_zero
    have hPtUv : Pt (U v) = 0 := by simpa using hUv
    -- By induction on k, qsvtBranch k Φ v is a scalar multiple of U v, hence killed by Πt!
    have hzero : ∀ (k : ℕ) (Φ : Fin (2 * k + 1) → ℝ),
        ∃ c : ℂ, qsvtBranch U P Pt k Φ v = c • U v := by
      intro k
      induction k with
      | zero =>
        intro Φ
        refine ⟨Complex.exp (-(Complex.I * Φ 0)), ?_⟩
        simp [qsvtBranch, projPhase, hPtUv]
      | succ k ih =>
        intro Φ
        obtain ⟨c, hc⟩ := ih (fun i => Φ i.succ.succ)
        refine ⟨Complex.exp (-(Complex.I * Φ 0)) * Complex.exp (Complex.I * Φ 1) * c, ?_⟩
        have hUU : LinearMap.adjoint U (U v) = v := LinearMap.congr_fun hU_unit.1 v
        have h1 : projPhase P (Φ 1) v = Complex.exp (Complex.I * Φ 1) • v := by
          simp [projPhase, hPv]
        have h2 : projPhase Pt (Φ 0) (U v) = Complex.exp (-(Complex.I * Φ 0)) • U v := by
          simp [projPhase, hPtUv]
        simp only [qsvtBranch, LinearMap.comp_apply, hc, map_smul, hUU, h1, h2, smul_smul]
        ring_nf
    have hqsp0 : ∀ (k : ℕ) (Φ : Fin (2 * k + 1) → ℝ), qspMatrix Φ 0 0 0 = 0 := by
      intro k
      induction k with
      | zero =>
        intro Φ
        simp [qspMatrix, zRot, qspRefl, Matrix.mul_apply, Fin.sum_univ_two]
      | succ k ih =>
        intro Φ
        have h1 : qspRefl 0 = Matrix.of fun i j => match i, j with
            | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [qspRefl]
        have hstep : zRot (Φ 0) * qspRefl 0 * (zRot (Φ 1) * qspRefl 0) =
            Matrix.of fun i j => match i, j with
            | 0, 0 => Complex.exp (Complex.I * Φ 0) * Complex.exp (-(Complex.I * Φ 1))
            | 0, 1 => 0
            | 1, 0 => 0
            | 1, 1 => Complex.exp (-(Complex.I * Φ 0)) * Complex.exp (Complex.I * Φ 1) := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [zRot, h1, Matrix.mul_apply, Fin.sum_univ_two]
        have hrec := ih (fun i => Φ i.succ.succ)
        change (zRot (Φ 0) * qspRefl 0 *
          (zRot (Φ 1) * qspRefl 0 * qspMatrix (fun i => Φ i.succ.succ) 0)) 0 0 = 0
        rw [← Matrix.mul_assoc, hstep]
        simp [Matrix.mul_apply, Fin.sum_univ_two, hrec]
    intro k Φ
    obtain ⟨c, hc⟩ := hzero k Φ
    rw [hc, map_smul, hPtUv, smul_zero, hqsp0 k Φ, zero_smul]
  · by_cases hs_one : s = 1
    · subst hs_one
      have hUv_eq : U v = w := by
        have hinner : inner ℂ w (U v - w) = 0 := by
          have h1 : inner ℂ w (U v) = inner ℂ w (Pt (U v)) := by
            conv_rhs => rw [← LinearMap.adjoint_inner_left, hPt_sa, hPtw]
          rw [inner_sub_right, h1, hUv, Complex.ofReal_one, one_smul, sub_self]
        have hsq : ‖U v‖ ^ 2 = ‖w‖ ^ 2 + ‖U v - w‖ ^ 2 := by
          have : U v = w + (U v - w) := by abel
          conv_lhs => rw [this]
          rw [norm_add_sq (𝕜 := ℂ), hinner]; simp
        rw [hnorm_U, hv_norm, hw_norm] at hsq
        have h0 : ‖U v - w‖ = 0 := sq_eq_zero_iff.1 (by linarith)
        exact sub_eq_zero.1 (norm_eq_zero.1 h0)
      have hUw_eq : LinearMap.adjoint U w = v := by
        rw [← hUv_eq, ← LinearMap.comp_apply, hU_unit.1, one_apply_eq_self]
      have hbranch1 : ∀ (k : ℕ) (Φ : Fin (2 * k + 1) → ℝ),
          qsvtBranch U P Pt k Φ v = (qspMatrix Φ 1 0 0) • w := by
        intro k
        induction k with
        | zero =>
          intro Φ
          have h1 : projPhase Pt (Φ 0) w = Complex.exp (Complex.I * Φ 0) • w := by
            simp [projPhase, hPtw]
          have hq : qspMatrix Φ 1 0 0 = Complex.exp (Complex.I * Φ 0) := by
            simp [qspMatrix, zRot, qspRefl, Matrix.mul_apply, Fin.sum_univ_two]
          simp [qsvtBranch, hUv_eq, h1, hq]
        | succ k ih =>
          intro Φ
          have hrec := ih (fun i => Φ i.succ.succ)
          have h1 : projPhase P (Φ 1) v = Complex.exp (Complex.I * Φ 1) • v := by
            simp [projPhase, hPv]
          have h2 : projPhase Pt (Φ 0) w = Complex.exp (Complex.I * Φ 0) • w := by
            simp [projPhase, hPtw]
          have hstep : zRot (Φ 0) * qspRefl 1 * (zRot (Φ 1) * qspRefl 1) =
              Matrix.of fun i j => match i, j with
              | 0, 0 => Complex.exp (Complex.I * Φ 0) * Complex.exp (Complex.I * Φ 1)
              | 0, 1 => 0
              | 1, 0 => 0
              | 1, 1 => Complex.exp (-(Complex.I * Φ 0)) * Complex.exp (-(Complex.I * Φ 1)) := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [zRot, qspRefl, Matrix.mul_apply, Fin.sum_univ_two]
          have hq : qspMatrix Φ 1 0 0 =
              Complex.exp (Complex.I * Φ 0) * Complex.exp (Complex.I * Φ 1) *
                qspMatrix (fun i => Φ i.succ.succ) 1 0 0 := by
            change (zRot (Φ 0) * qspRefl 1 *
              (zRot (Φ 1) * qspRefl 1 * qspMatrix (fun i => Φ i.succ.succ) 1)) 0 0 = _
            rw [← Matrix.mul_assoc, hstep]
            simp [Matrix.mul_apply, Fin.sum_univ_two]
          simp only [qsvtBranch, LinearMap.comp_apply, hrec, map_smul, hUw_eq, h1, hUv_eq, h2, hq,
            smul_smul]
          congr 1; rw [mul_assoc, mul_comm]; congr 1; exact mul_comm _ _
      intro k Φ
      rw [hbranch1 k Φ, map_smul, hPtw]
    · -- Generic case 0 < s < 1: exact 2D invariant subspaces (v, v⊥) and (w, w⊥).
      have h1s : 0 < 1 - s ^ 2 := by
        have hlt : s < 1 := lt_of_le_of_ne hs1 hs_one
        nlinarith
      let r : ℝ := Real.sqrt (1 - s ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.2 h1s
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr_pos.ne'
      have hr_sq : (r : ℂ) * (r : ℂ) = 1 - (s : ℂ) ^ 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1s.le]; push_cast; rfl
      let wP : H := ((r : ℂ)⁻¹) • (U v - (s : ℂ) • w)
      let vP : H := ((r : ℂ)⁻¹) • (LinearMap.adjoint U w - (s : ℂ) • v)
      have hPtwP : Pt wP = 0 := by
        simp [wP, map_smul, map_sub, hUv, hPtw]
      have hPvP : P vP = 0 := by
        simp [vP, map_smul, map_sub, hUw, hPv]
      have hUv_2d : U v = (s : ℂ) • w + (r : ℂ) • wP := by
        simp [wP, smul_smul, mul_inv_cancel₀ hr_ne]
      have hUw_2d : LinearMap.adjoint U w = (s : ℂ) • v + (r : ℂ) • vP := by
        simp [vP, smul_smul, mul_inv_cancel₀ hr_ne]
      have hUvP_2d : U vP = (r : ℂ) • w - (s : ℂ) • wP := by
        have h1 : U (LinearMap.adjoint U w) = w := by
          rw [← LinearMap.comp_apply, hU_unit.2, one_apply_eq_self]
        calc U vP = (r : ℂ)⁻¹ • (U (LinearMap.adjoint U w) - (s : ℂ) • U v) := by
                simp [vP, map_smul, map_sub]
          _ = (r : ℂ)⁻¹ • (w - (s : ℂ) • ((s : ℂ) • w + (r : ℂ) • wP)) := by
                rw [h1, hUv_2d]
          _ = (r : ℂ)⁻¹ • ((1 - (s : ℂ) ^ 2) • w - ((s : ℂ) * (r : ℂ)) • wP) := by
                module
          _ = (r : ℂ)⁻¹ • (((r : ℂ) * (r : ℂ)) • w - ((s : ℂ) * (r : ℂ)) • wP) := by
                rw [hr_sq]
          _ = (r : ℂ) • w - (s : ℂ) • wP := by
                rw [smul_sub, smul_smul, smul_smul]
                have hA : (r : ℂ)⁻¹ * ((r : ℂ) * (r : ℂ)) = (r : ℂ) := by field_simp [hr_ne]
                have hB : (r : ℂ)⁻¹ * ((s : ℂ) * (r : ℂ)) = (s : ℂ) := by field_simp [hr_ne]
                rw [hA, hB]
      have hUwP_2d : LinearMap.adjoint U wP = (r : ℂ) • v - (s : ℂ) • vP := by
        have h1 : LinearMap.adjoint U (U v) = v := by
          rw [← LinearMap.comp_apply, hU_unit.1, one_apply_eq_self]
        calc LinearMap.adjoint U wP
            = (r : ℂ)⁻¹ • (LinearMap.adjoint U (U v) - (s : ℂ) • LinearMap.adjoint U w) := by
                simp [wP, map_smul, map_sub]
          _ = (r : ℂ)⁻¹ • (v - (s : ℂ) • ((s : ℂ) • v + (r : ℂ) • vP)) := by
                rw [h1, hUw_2d]
          _ = (r : ℂ)⁻¹ • ((1 - (s : ℂ) ^ 2) • v - ((s : ℂ) * (r : ℂ)) • vP) := by
                module
          _ = (r : ℂ)⁻¹ • (((r : ℂ) * (r : ℂ)) • v - ((s : ℂ) * (r : ℂ)) • vP) := by
                rw [hr_sq]
          _ = (r : ℂ) • v - (s : ℂ) • vP := by
                rw [smul_sub, smul_smul, smul_smul]
                have hA : (r : ℂ)⁻¹ * ((r : ℂ) * (r : ℂ)) = (r : ℂ) := by field_simp [hr_ne]
                have hB : (r : ℂ)⁻¹ * ((s : ℂ) * (r : ℂ)) = (s : ℂ) := by field_simp [hr_ne]
                rw [hA, hB]
      have h2d : ∀ (k : ℕ) (Φ : Fin (2 * k + 1) → ℝ),
          qsvtBranch U P Pt k Φ v =
            (qspMatrix Φ s 0 0) • w + (qspMatrix Φ s 1 0) • wP := by
        intro k
        induction k with
        | zero =>
          intro Φ
          have h1 : projPhase Pt (Φ 0) w = Complex.exp (Complex.I * Φ 0) • w := by
            simp [projPhase, hPtw]
          have h2 : projPhase Pt (Φ 0) wP = Complex.exp (-(Complex.I * Φ 0)) • wP := by
            simp [projPhase, hPtwP]
          simp only [qsvtBranch, LinearMap.comp_apply, hUv_2d, map_add, map_smul, h1, h2,
            smul_smul]
          have hq0 : qspMatrix Φ s 0 0 = Complex.exp (Complex.I * Φ 0) * (s : ℂ) := by
            simp [qspMatrix, zRot, qspRefl, Matrix.mul_apply, Fin.sum_univ_two]
          have hq1 : qspMatrix Φ s 1 0 = Complex.exp (-(Complex.I * Φ 0)) * (r : ℂ) := by
            simp [qspMatrix, zRot, qspRefl, Matrix.mul_apply, Fin.sum_univ_two, r]
          rw [hq0, hq1, mul_comm (s : ℂ), mul_comm (r : ℂ)]
        | succ k ih =>
          intro Φ
          set Φ' : Fin (2 * k + 1) → ℝ := fun i => Φ i.succ.succ
          have hrec := ih Φ'
          set a := qspMatrix Φ' s 0 0
          set b := qspMatrix Φ' s 1 0
          have hstep1 : LinearMap.adjoint U (qsvtBranch U P Pt k Φ' v) =
              (a * (s : ℂ) + b * (r : ℂ)) • v + (a * (r : ℂ) - b * (s : ℂ)) • vP := by
            rw [hrec, map_add, map_smul, map_smul, hUw_2d, hUwP_2d]
            simp only [smul_add, smul_sub, smul_smul, add_smul, sub_smul]
            abel
          have hφ1v : projPhase P (Φ 1) v = Complex.exp (Complex.I * Φ 1) • v := by
            simp [projPhase, hPv]
          have hφ1vP : projPhase P (Φ 1) vP = Complex.exp (-(Complex.I * Φ 1)) • vP := by
            simp [projPhase, hPvP]
          have hstep2 : projPhase P (Φ 1) (LinearMap.adjoint U (qsvtBranch U P Pt k Φ' v)) =
              (Complex.exp (Complex.I * Φ 1) * (a * (s : ℂ) + b * (r : ℂ))) • v +
              (Complex.exp (-(Complex.I * Φ 1)) * (a * (r : ℂ) - b * (s : ℂ))) • vP := by
            rw [hstep1, map_add, map_smul, map_smul, hφ1v, hφ1vP, smul_smul, smul_smul]
            rw [mul_comm (a * (s : ℂ) + b * (r : ℂ)), mul_comm (a * (r : ℂ) - b * (s : ℂ))]
          set c₁ := Complex.exp (Complex.I * Φ 1) * (a * (s : ℂ) + b * (r : ℂ))
          set c₂ := Complex.exp (-(Complex.I * Φ 1)) * (a * (r : ℂ) - b * (s : ℂ))
          have hstep3 : U (projPhase P (Φ 1) (LinearMap.adjoint U (qsvtBranch U P Pt k Φ' v))) =
              (c₁ * (s : ℂ) + c₂ * (r : ℂ)) • w + (c₁ * (r : ℂ) - c₂ * (s : ℂ)) • wP := by
            rw [hstep2, map_add, map_smul, map_smul, hUv_2d, hUvP_2d]
            simp only [smul_add, smul_sub, smul_smul, add_smul, sub_smul]
            abel
          have hφ0w : projPhase Pt (Φ 0) w = Complex.exp (Complex.I * Φ 0) • w := by
            simp [projPhase, hPtw]
          have hφ0wP : projPhase Pt (Φ 0) wP = Complex.exp (-(Complex.I * Φ 0)) • wP := by
            simp [projPhase, hPtwP]
          have hstep4 : qsvtBranch U P Pt (k + 1) Φ v =
              (Complex.exp (Complex.I * Φ 0) * (c₁ * (s : ℂ) + c₂ * (r : ℂ))) • w +
              (Complex.exp (-(Complex.I * Φ 0)) * (c₁ * (r : ℂ) - c₂ * (s : ℂ))) • wP := by
            simp only [qsvtBranch, LinearMap.comp_apply]
            rw [hstep3, map_add, map_smul, map_smul, hφ0w, hφ0wP, smul_smul, smul_smul]
            rw [mul_comm (c₁ * (s : ℂ) + c₂ * (r : ℂ)), mul_comm (c₁ * (r : ℂ) - c₂ * (s : ℂ))]
          have hq0 : qspMatrix Φ s 0 0 =
              Complex.exp (Complex.I * Φ 0) * (c₁ * (s : ℂ) + c₂ * (r : ℂ)) := by
            change (zRot (Φ 0) * qspRefl s *
              (zRot (Φ 1) * qspRefl s * qspMatrix Φ' s)) 0 0 = _
            simp only [Matrix.mul_apply, Fin.sum_univ_two, zRot, qspRefl, Matrix.of_apply,
              c₁, c₂, a, b, r]
            ring
          have hq1 : qspMatrix Φ s 1 0 =
              Complex.exp (-(Complex.I * Φ 0)) * (c₁ * (r : ℂ) - c₂ * (s : ℂ)) := by
            change (zRot (Φ 0) * qspRefl s *
              (zRot (Φ 1) * qspRefl s * qspMatrix Φ' s)) 1 0 = _
            simp only [Matrix.mul_apply, Fin.sum_univ_two, zRot, qspRefl, Matrix.of_apply,
              c₁, c₂, a, b, r]
            ring
          rw [hstep4, hq0, hq1]
      intro k Φ
      rw [h2d k Φ, map_add, map_smul, map_smul, hPtw, hPtwP, smul_zero, add_zero]

/-- **Quantum Singular Value Transformation (Gilyén et al. 2019 Theorem 17 / Corollary 18)**:
Given a unitary `U`, orthogonal projectors `Π, Π̃`, an SVD
`Π̃ ∘ U ∘ Π = ∑_i ς_i |w_i⟩⟨v_i|`, and any odd real polynomial `P_R ∈ ℝ[X]` of degree
`≤ 2 k + 1` with `|P_R(x)| ≤ 1` on `[-1, 1]`, there exists a phase sequence
`Φ : Fin (2 k + 1) → ℝ` such that for every singular-value threshold `τ : ℝ`,
`(⟨+| ⊗ Π̃_{≤ τ}) U_Φ (|+⟩ ⊗ Π_{≤ τ}) = ∑_{i : ς_i ≤ τ} P_R(ς_i) |w_i⟩⟨v_i|`. -/
theorem qsvt_odd_real_poly {ι : Type*} [Fintype ι]
    (U P Pt : H →ₗ[ℂ] H)
    (hU_unit : LinearMap.adjoint U ∘ₗ U = 1 ∧ U ∘ₗ LinearMap.adjoint U = 1)
    (hP_idem : P ∘ₗ P = P) (hP_sa : LinearMap.adjoint P = P)
    (hPt_idem : Pt ∘ₗ Pt = Pt) (hPt_sa : LinearMap.adjoint Pt = Pt)
    (v w : ι → H) (ς : ι → ℝ)
    (hv_ortho : Orthonormal ℂ v) (hw_ortho : Orthonormal ℂ w)
    (hPv : ∀ i, P (v i) = v i) (hPtw : ∀ i, Pt (w i) = w i)
    (hς_nonneg : ∀ i, 0 ≤ ς i)
    (hsvd : Pt ∘ₗ U ∘ₗ P =
      ∑ i : ι, (ς i : ℂ) • (InnerProductSpace.rankOne ℂ (w i) (v i)).toLinearMap)
    (k : ℕ) (P_R : ℝ[X]) (hdeg : P_R.natDegree ≤ 2 * k + 1)
    (hodd : ∀ x : ℝ, P_R.eval (-x) = -P_R.eval x)
    (hbdd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P_R.eval x| ≤ 1) :
    ∃ Φ : Fin (2 * k + 1) → ℝ, ∀ τ : ℝ,
      braPlus (svThresholdProj w ς τ) ∘ₗ altPhaseSeq U P Pt k Φ ∘ₗ
        ketPlus (svThresholdProj v ς τ) =
      ∑ i ∈ svThresholdFinset ς τ,
        ((P_R.eval (ς i) : ℝ) : ℂ) • (InnerProductSpace.rankOne ℂ (w i) (v i)).toLinearMap := by
  classical
  have hpar : ∀ x : ℝ, P_R.eval (-x) = (-1 : ℝ) ^ (2 * k + 1) * P_R.eval x := by
    intro x; rw [hodd x]; simp [pow_add, pow_mul]
  obtain ⟨Φ, hΦ⟩ := qsp_real_poly (n := 2 * k + 1) (by omega) P_R hdeg hpar hbdd
  refine ⟨Φ, fun τ => ?_⟩
  -- Compute Πt (U (v i)) = ς i • w i and Π (U† (w i)) = ς i • v i from hsvd.
  have hUv : ∀ i : ι, Pt (U (v i)) = (ς i : ℂ) • w i := by
    intro i
    have h := LinearMap.congr_fun hsvd (v i)
    simp only [LinearMap.comp_apply, hPv i, LinearMap.sum_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply] at h
    rw [Finset.sum_eq_single i] at h
    · simpa [hv_ortho.1 i] using h
    · intro j _ hji
      rw [hv_ortho.2 hji, zero_smul, smul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ i)).elim
  have hUw : ∀ i : ι, P (LinearMap.adjoint U (w i)) = (ς i : ℂ) • v i := by
    intro i
    have hadj := congrArg LinearMap.adjoint hsvd
    rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp, hP_sa, hPt_sa] at hadj
    have hsum_adj : LinearMap.adjoint
        (∑ j : ι, (ς j : ℂ) • (InnerProductSpace.rankOne ℂ (w j) (v j)).toLinearMap) =
        ∑ j : ι, (ς j : ℂ) • (InnerProductSpace.rankOne ℂ (v j) (w j)).toLinearMap := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smulₛₗ]
      simp only [Complex.conj_ofReal]
      congr 1
      apply LinearMap.ext; intro x
      apply ext_inner_left ℂ; intro y
      rw [LinearMap.adjoint_inner_right]
      simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
        inner_smul_right, inner_smul_left]
      rw [inner_conj_symm, mul_comm]
    rw [hsum_adj] at hadj
    have h := LinearMap.congr_fun hadj (w i)
    simp only [LinearMap.comp_apply, hPtw i, LinearMap.sum_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply] at h
    rw [Finset.sum_eq_single i] at h
    · simpa [hw_ortho.1 i] using h
    · intro j _ hji
      rw [hw_ortho.2 hji, zero_smul, smul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ i)).elim
  -- For each i with ς i ≤ τ, svThresholdProj w ς τ (w i) = w i, and svThresholdProj w ς τ ∘ Πt =
  -- svThresholdProj w ς τ.
  have hPt_thresh : svThresholdProj w ς τ ∘ₗ Pt = svThresholdProj w ς τ := by
    apply LinearMap.ext; intro x
    simp only [LinearMap.comp_apply, svThresholdProj, LinearMap.sum_apply,
      ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [← LinearMap.adjoint_inner_left, hPt_sa, hPtw j]
  have hthresh_w : ∀ i, ς i ≤ τ → svThresholdProj w ς τ (w i) = w i := by
    intro i hi
    simp only [svThresholdProj, LinearMap.sum_apply, ContinuousLinearMap.coe_coe,
      InnerProductSpace.rankOne_apply]
    rw [Finset.sum_eq_single i]
    · simp [hw_ortho.1 i]
    · intro j _ hji; rw [hw_ortho.2 hji, zero_smul]
    · intro hmem; exact (hmem ((mem_svThresholdFinset ς τ i).2 hi)).elim
  have hinv2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast; rfl
  -- Check equality on every x : H.
  apply LinearMap.ext; intro x
  simp only [LinearMap.comp_apply, ketPlus, braPlus, LinearMap.coe_mk, AddHom.coe_mk]
  rw [altPhaseSeq_apply hP_idem hPt_idem k Φ]
  simp only [map_smul, ← smul_add, smul_smul, hinv2]
  have happly_v : ∀ i, ς i ≤ τ →
      (2 : ℂ)⁻¹ • (svThresholdProj w ς τ (qsvtBranch U P Pt k Φ (v i)) +
        svThresholdProj w ς τ (qsvtBranch U P Pt k (-Φ) (v i))) =
      ((P_R.eval (ς i) : ℝ) : ℂ) • w i := by
    intro i hi
    have hsing := qsvtBranch_apply_singular (P := P) hU_unit hPt_idem hPt_sa
      (hv_ortho.1 i) (hw_ortho.1 i) (hPv i) (hPtw i) (hς_nonneg i) (hUv i) (hUw i)
    have h1 : svThresholdProj w ς τ (qsvtBranch U P Pt k Φ (v i)) =
        (qspMatrix Φ (ς i) 0 0) • w i := by
      have := LinearMap.congr_fun hPt_thresh (qsvtBranch U P Pt k Φ (v i))
      rw [LinearMap.comp_apply] at this
      rw [← this, hsing.2 k Φ, map_smul, hthresh_w i hi]
    have h2 : svThresholdProj w ς τ (qsvtBranch U P Pt k (-Φ) (v i)) =
        (qspMatrix (-Φ) (ς i) 0 0) • w i := by
      have := LinearMap.congr_fun hPt_thresh (qsvtBranch U P Pt k (-Φ) (v i))
      rw [LinearMap.comp_apply] at this
      rw [← this, hsing.2 k (-Φ), map_smul, hthresh_w i hi]
    rw [h1, h2, ← add_smul, smul_smul, inv_mul_eq_div]
    have hς_mem : ς i ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hς_nonneg i], hsing.1⟩
    rw [hΦ (ς i) hς_mem]
  -- Expand svThresholdProj v ς τ x as ∑_{i : ς i ≤ τ} ⟪v i, x⟫ • v i!
  have hxv : svThresholdProj v ς τ x =
      ∑ i ∈ svThresholdFinset ς τ, inner ℂ (v i) x • v i := by
    simp [svThresholdProj, InnerProductSpace.rankOne_apply]
  rw [hxv]
  simp only [map_sum, map_smul, ← Finset.sum_add_distrib, Finset.smul_sum,
    LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    InnerProductSpace.rankOne_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : ς i ≤ τ := (mem_svThresholdFinset ς τ i).1 hi
  have hcomm : (2 : ℂ)⁻¹ • (inner ℂ (v i) x •
      svThresholdProj w ς τ (qsvtBranch U P Pt k Φ (v i)) +
      inner ℂ (v i) x • svThresholdProj w ς τ (qsvtBranch U P Pt k (-Φ) (v i))) =
      inner ℂ (v i) x • ((2 : ℂ)⁻¹ •
        (svThresholdProj w ς τ (qsvtBranch U P Pt k Φ (v i)) +
          svThresholdProj w ς τ (qsvtBranch U P Pt k (-Φ) (v i)))) := by
    rw [← smul_add, smul_comm]
  rw [hcomm, happly_v i hi', smul_smul, mul_comm, ← smul_smul]

end QSVT

end Papers.arxiv_2502_13630
