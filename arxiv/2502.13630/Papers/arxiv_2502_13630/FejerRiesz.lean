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

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Real Fejér–Riesz Polynomial Complementation

Self-contained proof on standard Lean axioms of the real Fejér–Riesz complementation theorem
for bounded parity polynomials on `[-1, 1]`, used in `QSP.lean` to prove Quantum Signal
Processing and Lemma 7 (`lemma: amp_amp`, Gilyén et al. 2019 Theorem 30) in `arXiv:2502.13630`.

## Main results

- `Papers.arxiv_2502_13630.fejerRiesz_real_poly`: For any real polynomial `P_R ∈ ℝ[X]` of
  degree `≤ n`, parity `n mod 2`, and `|P_R(x)| ≤ 1` on `[-1, 1]`, there exist real polynomials
  `P_I, Q_R ∈ ℝ[X]` of degrees `≤ n` and `≤ n - 1` and matching parities satisfying
  `P_R² + P_I² + (1 - X²) Q_R² = 1`.
-/

public section

open scoped BigOperators ComplexConjugate
open Polynomial

namespace Papers.arxiv_2502_13630

/-! ### Real Fejér–Riesz Factorization -/

section FejerRiesz

private theorem eval_finset_sum_eq {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → R[X]) (x : R) : (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private theorem coeff_finset_sum_eq {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → R[X]) (k : ℕ) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff R k) f s

private theorem natDegree_C_mul_X_add_C_eq_one {a b : ℝ} (ha : a ≠ 0) :
    (C a * X + C b).natDegree = 1 := by
  have h1 : (C a * X).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul ha, Polynomial.natDegree_X]
  have h2 : (C b).natDegree < (C a * X).natDegree := by simp [h1]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h2, h1]

/-- Reciprocal reversal of `P ∈ ℝ[X]` at formal degree `d`: `∑_{k=0}^d P.coeff (d - k) X^k`. -/
private noncomputable def revPoly (d : ℕ) (P : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (d + 1), C (P.coeff (d - k)) * X ^ k

private theorem revPoly_coeff (d : ℕ) (P : ℝ[X]) (k : ℕ) :
    (revPoly d P).coeff k = if k ≤ d then P.coeff (d - k) else 0 := by
  simp only [revPoly, coeff_finset_sum_eq, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero, eq_comm (a := k), Finset.sum_ite_eq', Finset.mem_range,
    Nat.lt_succ_iff]

private theorem revPoly_eval_complex (d : ℕ) (P : ℝ[X]) (hdeg : P.natDegree ≤ d)
    {z : ℂ} (hz : z ≠ 0) :
    ((revPoly d P).map (algebraMap ℝ ℂ)).eval z =
      z ^ d * (P.map (algebraMap ℝ ℂ)).eval z⁻¹ := by
  have hPmap : P.map (algebraMap ℝ ℂ) =
      ∑ k ∈ Finset.range (d + 1), C (P.coeff k : ℂ) * X ^ k := by
    have hlt : (P.map (algebraMap ℝ ℂ)).natDegree < d + 1 := by
      rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective]
      exact Nat.lt_succ_of_le hdeg
    rw [Polynomial.as_sum_range_C_mul_X_pow' (P.map (algebraMap ℝ ℂ)) hlt]
    refine Finset.sum_congr rfl fun k _ => by simp
  rw [revPoly, Polynomial.map_sum]
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    eval_finset_sum_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Complex.coe_algebraMap]
  rw [hPmap]
  simp only [eval_finset_sum_eq, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun k => (P.coeff (d - k) : ℂ) * z ^ k) (d + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hsub : d + 1 - 1 - k = d - k := by omega
  have hsub2 : d - (d - k) = k := by omega
  rw [hsub, hsub2]
  have hpow : z ^ (d - k) = z ^ d * (z⁻¹) ^ k := by
    rw [inv_pow]
    have hsplit : d = (d - k) + k := by omega
    conv_rhs => rw [hsplit, pow_add]
    field_simp [pow_ne_zero _ hz]
  rw [hpow]
  ring

private theorem revPoly_mul {d₁ d₂ : ℕ} {P Q : ℝ[X]}
    (hP : P.natDegree ≤ d₁) (hQ : Q.natDegree ≤ d₂) :
    revPoly (d₁ + d₂) (P * Q) = revPoly d₁ P * revPoly d₂ Q := by
  have hPQ : (P * Q).natDegree ≤ d₁ + d₂ :=
    (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hP hQ)
  have hmap : (revPoly (d₁ + d₂) (P * Q)).map (algebraMap ℝ ℂ) =
      (revPoly d₁ P * revPoly d₂ Q).map (algebraMap ℝ ℂ) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.Infinite.mono (s := Set.univ \ {0}) ?_
      (Set.infinite_univ.sdiff (Set.finite_singleton 0))
    intro z hz
    have hz' : z ≠ 0 := by simpa using hz
    simp only [Set.mem_ofPred_eq, Polynomial.map_mul, Polynomial.eval_mul]
    rw [revPoly_eval_complex (d₁ + d₂) (P * Q) hPQ hz',
      revPoly_eval_complex d₁ P hP hz', revPoly_eval_complex d₂ Q hQ hz',
      Polynomial.map_mul, Polynomial.eval_mul, pow_add]
    ring
  exact Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective hmap

/-- Divisibility of real polynomials transfers back from `ℂ[X]`. -/
private theorem real_dvd_of_complex_dvd {D F : ℝ[X]} (hD : D ≠ 0)
    (hdvd : D.map (algebraMap ℝ ℂ) ∣ F.map (algebraMap ℝ ℂ)) : D ∣ F := by
  have hlc : D.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hD
  let u : ℝ[X] := C D.leadingCoeff⁻¹
  let D' : ℝ[X] := u * D
  have hD'_monic : D'.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact inv_mul_cancel₀ hlc
  have hD'_dvd_C : D'.map (algebraMap ℝ ℂ) ∣ F.map (algebraMap ℝ ℂ) := by
    rcases hdvd with ⟨Q, hQ⟩
    refine ⟨C (D.leadingCoeff : ℂ) * Q, ?_⟩
    rw [Polynomial.map_mul, Polynomial.map_C]
    have h1 : (C ((D.leadingCoeff⁻¹ : ℝ) : ℂ)) * C (D.leadingCoeff : ℂ) = 1 := by
      rw [← map_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hlc, Complex.ofReal_one, map_one]
    have hmul : C ((D.leadingCoeff⁻¹ : ℝ) : ℂ) * D.map (algebraMap ℝ ℂ) *
        (C (D.leadingCoeff : ℂ) * Q) = D.map (algebraMap ℝ ℂ) * Q := by
      calc
        C ((D.leadingCoeff⁻¹ : ℝ) : ℂ) * D.map (algebraMap ℝ ℂ) * (C (D.leadingCoeff : ℂ) * Q)
            = (C ((D.leadingCoeff⁻¹ : ℝ) : ℂ) * C (D.leadingCoeff : ℂ)) *
                (D.map (algebraMap ℝ ℂ) * Q) := by ring
        _ = D.map (algebraMap ℝ ℂ) * Q := by rw [h1, one_mul]
    simpa [D', u] using hQ.trans hmul.symm
  have hrem_C : (F %ₘ D').map (algebraMap ℝ ℂ) = 0 := by
    rw [Polynomial.map_modByMonic (algebraMap ℝ ℂ) hD'_monic]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd (hD'_monic.map (algebraMap ℝ ℂ))).2 hD'_dvd_C
  have hrem : F %ₘ D' = 0 :=
    Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
      (by rw [hrem_C, Polynomial.map_zero])
  rcases (Polynomial.modByMonic_eq_zero_iff_dvd hD'_monic).1 hrem with ⟨Q, hQ⟩
  exact ⟨u * Q, by rw [hQ]; dsimp [D']; ring⟩

/-- A real-valued nonnegative function arising from `e^{-i n φ} F(e^{i φ})` has vanishing
derivative `F'(e^{i φ₀}) = 0` at every unit-circle zero `e^{i φ₀}` of `F`. -/
private theorem unit_circle_root_deriv_zero {F : ℝ[X]} {n : ℕ}
    (hnn : ∀ φ : ℝ, ∃ r : ℝ, 0 ≤ r ∧
      (F.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) =
        (r : ℂ) * Complex.exp (Complex.I * (n : ℂ) * φ))
    {φ₀ : ℝ} (hroot : (F.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ₀)) = 0) :
    (F.map (algebraMap ℝ ℂ)).derivative.eval (Complex.exp (Complex.I * φ₀)) = 0 := by
  let FC : ℂ[X] := F.map (algebraMap ℝ ℂ)
  let g : ℝ → ℂ := fun φ =>
    Complex.exp (-(Complex.I * (n : ℂ) * (φ : ℂ))) * FC.eval (Complex.exp (Complex.I * (φ : ℂ)))
  have hg_real : ∀ φ : ℝ, ∃ r : ℝ, 0 ≤ r ∧ g φ = (r : ℂ) := by
    intro φ
    rcases hnn φ with ⟨r, hr, hF⟩
    refine ⟨r, hr, ?_⟩
    dsimp [g, FC]
    rw [hF]
    calc
      Complex.exp (-(Complex.I * (n : ℂ) * (φ : ℂ))) *
          ((r : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ)))
          = (r : ℂ) * (Complex.exp (-(Complex.I * (n : ℂ) * (φ : ℂ))) *
              Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ))) := by ring
      _ = (r : ℂ) * Complex.exp 0 := by rw [← Complex.exp_add, neg_add_cancel]
      _ = (r : ℂ) := by simp
  have h1 : HasDerivAt (fun φ : ℝ => Complex.exp (-(Complex.I * (n : ℂ) * (φ : ℂ))))
      (Complex.exp (-(Complex.I * (n : ℂ) * (φ₀ : ℂ))) * (-(Complex.I * (n : ℂ)))) φ₀ := by
    have hlin : HasDerivAt (fun φ : ℝ => -(Complex.I * (n : ℂ) * (φ : ℂ)))
        (-(Complex.I * (n : ℂ))) φ₀ := by
      have := (Complex.ofRealCLM.hasDerivAt (x := φ₀)).const_mul (-(Complex.I * (n : ℂ)))
      simpa [mul_assoc, neg_mul] using this
    exact hlin.cexp
  have h2 : HasDerivAt (fun φ : ℝ => FC.eval (Complex.exp (Complex.I * (φ : ℂ))))
      (FC.derivative.eval (Complex.exp (Complex.I * (φ₀ : ℂ))) *
        (Complex.exp (Complex.I * (φ₀ : ℂ)) * Complex.I)) φ₀ := by
    have hexp : HasDerivAt (fun φ : ℝ => Complex.exp (Complex.I * (φ : ℂ)))
        (Complex.exp (Complex.I * (φ₀ : ℂ)) * Complex.I) φ₀ := by
      have hlin : HasDerivAt (fun φ : ℝ => Complex.I * (φ : ℂ)) Complex.I φ₀ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := φ₀)).const_mul Complex.I
      exact hlin.cexp
    exact (FC.hasDerivAt _).comp φ₀ hexp
  have hg_deriv : HasDerivAt g
      (Complex.exp (-(Complex.I * (n : ℂ) * (φ₀ : ℂ))) *
        (FC.derivative.eval (Complex.exp (Complex.I * (φ₀ : ℂ))) *
          (Complex.exp (Complex.I * (φ₀ : ℂ)) * Complex.I))) φ₀ := by
    have hprod := h1.mul h2
    have hroot' : FC.eval (Complex.exp (Complex.I * (φ₀ : ℂ))) = 0 := hroot
    have hd_eq :
        Complex.exp (-(Complex.I * (n : ℂ) * (φ₀ : ℂ))) * (-(Complex.I * (n : ℂ))) *
            FC.eval (Complex.exp (Complex.I * (φ₀ : ℂ))) +
          Complex.exp (-(Complex.I * (n : ℂ) * (φ₀ : ℂ))) *
            (FC.derivative.eval (Complex.exp (Complex.I * (φ₀ : ℂ))) *
              (Complex.exp (Complex.I * (φ₀ : ℂ)) * Complex.I)) =
        Complex.exp (-(Complex.I * (n : ℂ) * (φ₀ : ℂ))) *
          (FC.derivative.eval (Complex.exp (Complex.I * (φ₀ : ℂ))) *
            (Complex.exp (Complex.I * (φ₀ : ℂ)) * Complex.I)) := by
      rw [hroot', mul_zero, zero_add]
    rw [← hd_eq]
    exact hprod
  set d : ℂ := Complex.exp (-(Complex.I * (n : ℂ) * (φ₀ : ℂ))) *
    (FC.derivative.eval (Complex.exp (Complex.I * (φ₀ : ℂ))) *
      (Complex.exp (Complex.I * (φ₀ : ℂ)) * Complex.I))
  have hd_re : d.re = 0 := by
    have hre_deriv : HasDerivAt (fun φ : ℝ => (g φ).re) d.re φ₀ :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt φ₀ hg_deriv
    have hmin : IsLocalMin (fun φ : ℝ => (g φ).re) φ₀ := by
      refine Filter.Eventually.of_forall fun φ => ?_
      change (g φ₀).re ≤ (g φ).re
      have hg0 : g φ₀ = 0 := by dsimp [g, FC]; rw [hroot, mul_zero]
      rcases hg_real φ with ⟨r, hr, hgr⟩
      rw [hg0, Complex.zero_re, hgr, Complex.ofReal_re]
      exact hr
    rw [← hre_deriv.deriv]
    exact hmin.deriv_eq_zero
  have hd_im : d.im = 0 := by
    have him_deriv : HasDerivAt (fun φ : ℝ => (g φ).im) d.im φ₀ :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt φ₀ hg_deriv
    have him_zero : (fun φ : ℝ => (g φ).im) = fun _ => (0 : ℝ) := by
      ext φ
      rcases hg_real φ with ⟨r, _, hgr⟩
      simp [hgr]
    rw [him_zero] at him_deriv
    exact him_deriv.unique (hasDerivAt_const φ₀ (0 : ℝ))
  have hd_zero : d = 0 := Complex.ext hd_re hd_im
  have hprod0 : FC.derivative.eval (Complex.exp (Complex.I * (φ₀ : ℂ))) *
      (Complex.exp (Complex.I * (φ₀ : ℂ)) * Complex.I) = 0 :=
    (mul_eq_zero.1 hd_zero).resolve_left (Complex.exp_ne_zero _)
  exact (mul_eq_zero.1 hprod0).resolve_right (mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero)

/-- If `r` is a root of `P` and `P.derivative`, then `(X - C r)^2 ∣ P`. -/
private theorem sq_sub_C_dvd_of_eval_and_deriv {P : ℂ[X]} {r : ℂ}
    (h0 : P.eval r = 0) (h1 : P.derivative.eval r = 0) : (X - C r) ^ 2 ∣ P := by
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.2 h0
  have hQ0 : Q.eval r = 0 := by
    have hderiv := congrArg (fun p => p.derivative.eval r) hQ
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_self, zero_mul, add_zero, one_mul] at hderiv
    rw [h1] at hderiv
    exact hderiv.symm
  obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.2 hQ0
  exact ⟨R, by rw [hQ, hR]; ring⟩

/-- Nonnegativity and real-valuedness on the unit circle transfer to a quotient `G` when
`F = D * G` and `e^{-i k φ} D(e^{i φ}) = ‖q(e^{i φ})‖²` for a nonzero polynomial `q`. -/
private theorem nonneg_quotient_unit_circle {F D G q : ℝ[X]} {n k : ℕ} (hkn : k ≤ n)
    (hFG : F = D * G) (hq : q ≠ 0)
    (hDq : ∀ φ : ℝ, Complex.exp (-(Complex.I * (k : ℂ) * φ)) *
        (D.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) =
      ((‖(q.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))‖ ^ 2 : ℝ) : ℂ))
    (hnn : ∀ φ : ℝ, ∃ r : ℝ, 0 ≤ r ∧
      (F.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) =
        (r : ℂ) * Complex.exp (Complex.I * (n : ℂ) * φ)) :
    ∀ φ : ℝ, ∃ r : ℝ, 0 ≤ r ∧
      (G.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) =
        (r : ℂ) * Complex.exp (Complex.I * ((n - k : ℕ) : ℂ) * φ) := by
  let g : ℝ → ℂ := fun φ =>
    Complex.exp (-(Complex.I * ((n - k : ℕ) : ℂ) * φ)) *
      (G.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))
  have hg_cont : Continuous g := by
    have h1 : Continuous (fun φ : ℝ => Complex.exp (-(Complex.I * ((n - k : ℕ) : ℂ) * (φ : ℂ)))) :=
      Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg)
    have h2 : Continuous (fun φ : ℝ =>
        (G.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ)))) :=
      (Polynomial.continuous _).comp
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    exact h1.mul h2
  have hg_eq_where_nz : ∀ φ : ℝ,
      (q.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) ≠ 0 →
      0 ≤ (g φ).re ∧ (g φ).im = 0 := by
    intro φ hqnz
    rcases hnn φ with ⟨r, hr, hF⟩
    have hmul : ((‖(q.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))‖ ^ 2 : ℝ) : ℂ) *
        g φ = (r : ℂ) := by
      rw [← hDq φ]
      dsimp [g]
      have hn : (n : ℂ) = (k : ℂ) + ((n - k : ℕ) : ℂ) := by
        exact_mod_cast (Nat.add_sub_of_le hkn).symm
      have hexp : Complex.exp (-(Complex.I * (k : ℂ) * φ)) *
          Complex.exp (-(Complex.I * ((n - k : ℕ) : ℂ) * φ)) *
          Complex.exp (Complex.I * (n : ℂ) * φ) = 1 := by
        rw [← Complex.exp_add, ← Complex.exp_add, hn]
        have : -(Complex.I * (k : ℂ) * φ) + -(Complex.I * ((n - k : ℕ) : ℂ) * φ) +
            Complex.I * ((k : ℂ) + ((n - k : ℕ) : ℂ)) * φ = 0 := by ring
        rw [this, Complex.exp_zero]
      have hF' : (D.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) *
          (G.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) =
          (r : ℂ) * Complex.exp (Complex.I * (n : ℂ) * φ) := by
        simpa [hFG, Polynomial.map_mul, Polynomial.eval_mul] using hF
      calc
        Complex.exp (-(Complex.I * (k : ℂ) * φ)) *
            (D.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) *
            (Complex.exp (-(Complex.I * ((n - k : ℕ) : ℂ) * φ)) *
              (G.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)))
            = (Complex.exp (-(Complex.I * (k : ℂ) * φ)) *
                Complex.exp (-(Complex.I * ((n - k : ℕ) : ℂ) * φ))) *
              ((D.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) *
                (G.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))) := by ring
        _ = (Complex.exp (-(Complex.I * (k : ℂ) * φ)) *
              Complex.exp (-(Complex.I * ((n - k : ℕ) : ℂ) * φ)) *
              Complex.exp (Complex.I * (n : ℂ) * φ)) * (r : ℂ) := by rw [hF']; ring
        _ = (r : ℂ) := by rw [hexp, one_mul]
    set c : ℝ := ‖(q.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))‖ ^ 2
    have hc_pos : 0 < c := sq_pos_of_pos (norm_pos_iff.2 hqnz)
    have hgval : g φ = ((r / c : ℝ) : ℂ) := by
      have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc_pos.ne'
      rw [Complex.ofReal_div]
      exact eq_div_of_mul_eq hcC (by rwa [mul_comm])
    rw [hgval]
    exact ⟨div_nonneg hr hc_pos.le, by simp⟩
  have hqC_ne : q.map (algebraMap ℝ ℂ) ≠ 0 :=
    fun h => hq (Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
      (by simpa using h))
  intro φ₀
  -- Pick a sequence φ_m → φ₀ on which q(e^{i φ_m}) ≠ 0.
  have hex_seq : ∃ u : ℕ → ℝ, Filter.Tendsto u Filter.atTop (nhds φ₀) ∧
      ∀ m, (q.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * u m)) ≠ 0 := by
    have hinf_near : ∀ m : ℕ, ∃ φ : ℝ, |φ - φ₀| < 1 / ((m : ℝ) + 1) ∧
        (q.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) ≠ 0 := by
      intro m
      let S : Set ℝ := Set.Ioo φ₀ (φ₀ + min (1 / ((m : ℝ) + 1)) Real.pi)
      have hpos : 0 < min (1 / ((m : ℝ) + 1)) Real.pi :=
        lt_min (by positivity) Real.pi_pos
      have hS_inf : S.Infinite := Set.Ioo_infinite (by linarith)
      have hinj : Set.InjOn (fun φ : ℝ => Complex.exp (Complex.I * φ)) S := by
        intro a ha b hb hab
        have hab' : Complex.exp (Complex.I * (a : ℂ)) = Complex.exp (Complex.I * (b : ℂ)) := hab
        have hdiff : Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) = 1 := by
          have : Complex.I * (a : ℂ) - Complex.I * (b : ℂ) = Complex.I * ((a - b : ℝ) : ℂ) := by
            push_cast; ring
          rw [← this, Complex.exp_sub, hab', div_self (Complex.exp_ne_zero _)]
        obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 hdiff
        have hre : a - b = k * (2 * Real.pi) := by
          have h1 : Complex.I * ((a - b : ℝ) : ℂ) =
              Complex.I * (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
            have hk' : Complex.I * ((a - b : ℝ) : ℂ) =
                (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
            rw [hk']; push_cast; ring
          have h2 : ((a - b : ℝ) : ℂ) = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) :=
            mul_left_cancel₀ Complex.I_ne_zero h1
          exact Complex.ofReal_injective h2
        have hlt : |a - b| < Real.pi := by
          have ha1 : φ₀ < a := ha.1
          have ha2 : a < φ₀ + Real.pi :=
            ha.2.trans_le (by linarith [min_le_right (1 / ((m : ℝ) + 1)) Real.pi])
          have hb1 : φ₀ < b := hb.1
          have hb2 : b < φ₀ + Real.pi :=
            hb.2.trans_le (by linarith [min_le_right (1 / ((m : ℝ) + 1)) Real.pi])
          rw [abs_lt]
          constructor <;> linarith
        have hk0 : k = 0 := by
          by_contra hkne
          have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
          have : 2 * Real.pi ≤ |a - b| := by
            rw [hre, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
            nlinarith [Real.pi_pos]
          linarith [Real.pi_pos]
        rw [hk0, Int.cast_zero, zero_mul] at hre
        linarith
      have himg_inf : ((fun φ : ℝ => Complex.exp (Complex.I * φ)) '' S).Infinite :=
        hS_inf.image hinj
      have hfin : {z : ℂ | (q.map (algebraMap ℝ ℂ)).eval z = 0}.Finite :=
        (q.map (algebraMap ℝ ℂ)).roots.toFinset.finite_toSet.subset fun z hz => by
          simpa [Polynomial.mem_roots hqC_ne] using hz
      obtain ⟨z, ⟨φ, hφS, rfl⟩, hznz⟩ := (himg_inf.sdiff hfin).nonempty
      refine ⟨φ, ?_, hznz⟩
      have h1 : φ₀ < φ := hφS.1
      have h2 : φ < φ₀ + 1 / ((m : ℝ) + 1) :=
        hφS.2.trans_le (by linarith [min_le_left (1 / ((m : ℝ) + 1)) Real.pi])
      rw [abs_lt]
      constructor <;> linarith
    choose u hu_dist hu_nz using hinf_near
    refine ⟨u, ?_, hu_nz⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun m hm => ?_⟩
    rw [Real.dist_eq]
    have hle : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    exact lt_trans ((hu_dist m).trans_le hle) hN
  rcases hex_seq with ⟨u, hu_lim, hu_nz⟩
  have hre_nonneg : 0 ≤ (g φ₀).re := by
    have ht : Filter.Tendsto (fun m => (g (u m)).re) Filter.atTop (nhds (g φ₀).re) :=
      ((Complex.continuous_re.comp hg_cont).tendsto φ₀).comp hu_lim
    exact ge_of_tendsto ht (Filter.Eventually.of_forall fun m => (hg_eq_where_nz (u m) (hu_nz m)).1)
  have him_zero : (g φ₀).im = 0 := by
    have ht : Filter.Tendsto (fun m => (g (u m)).im) Filter.atTop (nhds (g φ₀).im) :=
      ((Complex.continuous_im.comp hg_cont).tendsto φ₀).comp hu_lim
    have hconst : (fun m => (g (u m)).im) = fun _ => (0 : ℝ) :=
      funext fun m => (hg_eq_where_nz (u m) (hu_nz m)).2
    rw [hconst] at ht
    exact (tendsto_nhds_unique tendsto_const_nhds ht).symm
  refine ⟨(g φ₀).re, hre_nonneg, ?_⟩
  have hgEq : g φ₀ = ((g φ₀).re : ℂ) := Complex.ext rfl (by simp [him_zero])
  have hmul := congrArg (Complex.exp (Complex.I * ((n - k : ℕ) : ℂ) * φ₀) * ·) hgEq
  dsimp [g] at hmul
  rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul,
    mul_comm (Complex.exp _)] at hmul
  exact hmul

/-- Real Fejér–Riesz factorization for self-reciprocal nonnegative real polynomials
of order `2 n`. -/
private theorem palindromic_fejerRiesz : ∀ (n : ℕ) (F : ℝ[X]),
    F.natDegree ≤ 2 * n →
    revPoly (2 * n) F = F →
    (∀ φ : ℝ, ∃ r : ℝ, 0 ≤ r ∧
      (F.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) =
        (r : ℂ) * Complex.exp (Complex.I * (n : ℂ) * φ)) →
    ∃ B : ℝ[X], B.natDegree ≤ n ∧
      ∀ φ : ℝ, Complex.exp (-(Complex.I * (n : ℂ) * φ)) *
        (F.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) =
        ((‖(B.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))‖ ^ 2 : ℝ) : ℂ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F hdeg hrev hnn
    by_cases hF0 : F = 0
    · refine ⟨0, by simp, fun φ => ?_⟩
      simp [hF0]
    rcases eq_or_ne n 0 with rfl | hn0
    · have hdeg0 : F.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
      have hFconst : F = C (F.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      rcases hnn 0 with ⟨r, hr, hrEq⟩
      have hcEq : F.coeff 0 = r := by
        rw [hFconst] at hrEq
        simp only [Polynomial.map_C, Polynomial.eval_C, Complex.ofReal_zero, mul_zero,
          Complex.exp_zero, mul_one] at hrEq
        exact Complex.ofReal_injective hrEq
      refine ⟨C (Real.sqrt r), by simp, fun φ => ?_⟩
      rw [hFconst, hcEq]
      simp only [Polynomial.map_C, Polynomial.eval_C, Nat.cast_zero, mul_zero, zero_mul, neg_zero,
        Complex.exp_zero, one_mul, Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs,
        sq_abs, Real.sq_sqrt hr]
    by_cases hzero : F.eval 0 = 0
    · -- Subcase 1: X ∣ F, so F = X * G and palindromicity drops order from n to n - 1.
      obtain ⟨G, hG⟩ := Polynomial.dvd_iff_isRoot.2 hzero
      have hX : (X - C (0 : ℝ)) = X := by simp
      rw [hX] at hG
      have hG0 : G ≠ 0 := fun h => hF0 (by rw [hG, h, mul_zero])
      have hF_top : F.coeff (2 * n) = 0 := by
        have hc := congrArg (fun p => p.coeff 0) hrev
        rw [revPoly_coeff] at hc
        simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at hc
        rw [hc, Polynomial.coeff_zero_eq_eval_zero]
        exact hzero
      have hdegF_lt : F.natDegree < 2 * n := by
        rcases lt_or_eq_of_le hdeg with hlt | heq
        · exact hlt
        · exfalso
          have := Polynomial.leadingCoeff_ne_zero.2 hF0
          rw [Polynomial.leadingCoeff, heq] at this
          exact this hF_top
      have hdegG : G.natDegree ≤ 2 * (n - 1) := by
        have hFdeg : F.natDegree = G.natDegree + 1 := by
          rw [hG, Polynomial.natDegree_X_mul hG0]
        omega
      have hGrev : revPoly (2 * (n - 1)) G = G := by
        ext k
        rw [revPoly_coeff]
        by_cases hk : k ≤ 2 * (n - 1)
        · simp only [hk, ↓reduceIte]
          have h1 := congrArg (fun p => p.coeff (k + 1)) hrev
          rw [revPoly_coeff] at h1
          have hk1 : k + 1 ≤ 2 * n := by omega
          simp only [hk1, ↓reduceIte] at h1
          rw [hG] at h1
          have hsub : 2 * n - (k + 1) = (2 * (n - 1) - k) + 1 := by omega
          rw [hsub, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul] at h1
          exact h1
        · simp only [hk, ↓reduceIte]
          exact (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegG (by omega))).symm
      have hGnn : ∀ φ : ℝ, ∃ r : ℝ, 0 ≤ r ∧
          (G.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) =
            (r : ℂ) * Complex.exp (Complex.I * ((n - 1 : ℕ) : ℂ) * φ) := by
        intro φ
        rcases hnn φ with ⟨r, hr, hF⟩
        refine ⟨r, hr, ?_⟩
        rw [hG, Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_X] at hF
        have hn1 : (n : ℂ) = ((n - 1 : ℕ) : ℂ) + 1 := by
          exact_mod_cast (by omega : n = (n - 1) + 1)
        have hexp : Complex.exp (Complex.I * (n : ℂ) * φ) =
            Complex.exp (Complex.I * φ) * Complex.exp (Complex.I * ((n - 1 : ℕ) : ℂ) * φ) := by
          rw [← Complex.exp_add, hn1]; congr 1; ring
        rw [hexp] at hF
        have hF' : Complex.exp (Complex.I * φ) *
            (G.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) =
            Complex.exp (Complex.I * φ) *
              ((r : ℂ) * Complex.exp (Complex.I * ((n - 1 : ℕ) : ℂ) * φ)) := by
          rw [hF]; ring
        exact mul_left_cancel₀ (Complex.exp_ne_zero _) hF'
      obtain ⟨B, hBdeg, hBeq⟩ := ih (n - 1) (by omega) G hdegG hGrev hGnn
      refine ⟨B, hBdeg.trans (Nat.sub_le n 1), fun φ => ?_⟩
      rw [hG, Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_X]
      have hn1 : (n : ℂ) = ((n - 1 : ℕ) : ℂ) + 1 := by
        exact_mod_cast (by omega : n = (n - 1) + 1)
      have hexp : Complex.exp (-(Complex.I * (n : ℂ) * φ)) * Complex.exp (Complex.I * φ) =
          Complex.exp (-(Complex.I * ((n - 1 : ℕ) : ℂ) * φ)) := by
        rw [← Complex.exp_add, hn1]; congr 1; ring
      calc
        Complex.exp (-(Complex.I * (n : ℂ) * φ)) *
            (Complex.exp (Complex.I * φ) *
              (G.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)))
            = (Complex.exp (-(Complex.I * (n : ℂ) * φ)) * Complex.exp (Complex.I * φ)) *
                (G.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) := by ring
        _ = Complex.exp (-(Complex.I * ((n - 1 : ℕ) : ℂ) * φ)) *
              (G.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) := by rw [hexp]
        _ = ((‖(B.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))‖ ^ 2 : ℝ) : ℂ) :=
              hBeq φ
    -- Subcase 2: F.eval 0 ≠ 0. Then F.coeff (2*n) = F.coeff 0 ≠ 0, so natDegree F = 2*n ≥ 2.
    let FC : ℂ[X] := F.map (algebraMap ℝ ℂ)
    have hF_top_ne : F.coeff (2 * n) ≠ 0 := by
      have hc := congrArg (fun p => p.coeff 0) hrev
      rw [revPoly_coeff] at hc
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at hc
      rw [hc, Polynomial.coeff_zero_eq_eval_zero]
      exact hzero
    have hFdeg_eq : F.natDegree = 2 * n :=
      le_antisymm hdeg (Polynomial.le_natDegree_of_ne_zero hF_top_ne)
    have hFC_deg_pos : 0 < FC.degree := by
      rw [Polynomial.natDegree_pos_iff_degree_pos.symm,
        Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective, hFdeg_eq]
      omega
    obtain ⟨r, hr⟩ := Complex.exists_root hFC_deg_pos
    have hr0 : r ≠ 0 := by
      intro h; rw [h] at hr
      have hr' : ((F.eval 0 : ℝ) : ℂ) = 0 := by
        simpa [FC, Polynomial.eval_map, Polynomial.eval_zero,
          Polynomial.coeff_zero_eq_eval_zero] using hr
      exact hzero (Complex.ofReal_injective hr')
    have hpal_eval : ∀ z : ℂ, z ≠ 0 → z ^ (2 * n) * FC.eval z⁻¹ = FC.eval z := by
      intro z hz
      have := revPoly_eval_complex (2 * n) F hdeg hz
      rw [hrev] at this
      exact this.symm
    have hr_inv : FC.eval r⁻¹ = 0 := by
      have hp := hpal_eval r hr0
      rw [hr] at hp
      exact (mul_eq_zero.1 hp).resolve_left (pow_ne_zero _ hr0)
    by_cases hrim : r.im = 0
    · -- Case 2a: r is real (x = r.re ≠ 0). Factor out D = (X - C x) * (1 - C x * X).
      set x : ℝ := r.re
      have hr_eq : r = (x : ℂ) := Complex.ext rfl (by simp [hrim])
      have hx0 : x ≠ 0 := fun h => hr0 (by rw [hr_eq, h]; simp)
      let q : ℝ[X] := 1 - C x * X
      let D : ℝ[X] := (X - C x) * q
      have hq_ne : q ≠ 0 := by
        intro h; have := congrArg (fun p => p.eval 0) h; simp [q] at this
      have hD_ne : D ≠ 0 := mul_ne_zero (Polynomial.X_sub_C_ne_zero x) hq_ne
      have hDC_eval : ∀ z : ℂ, (D.map (algebraMap ℝ ℂ)).eval z = (z - x) * (1 - x * z) := by
        intro z; simp [D, q]
      have hD_dvd_C : D.map (algebraMap ℝ ℂ) ∣ FC := by
        by_cases hx1 : |x| = 1
        · have hexp_r : ∃ φ₀ : ℝ, Complex.exp (Complex.I * φ₀) = r := by
            rcases eq_or_eq_neg_of_abs_eq hx1 with hx1' | hxm1
            · exact ⟨0, by rw [hr_eq, hx1']; simp⟩
            · exact ⟨Real.pi, by rw [hr_eq, hxm1, mul_comm, Complex.exp_pi_mul_I]; simp⟩
          rcases hexp_r with ⟨φ₀, hφ₀⟩
          have hderiv0 : FC.derivative.eval r = 0 := by
            rw [← hφ₀]; exact unit_circle_root_deriv_zero hnn (by rw [hφ₀]; exact hr)
          rcases sq_sub_C_dvd_of_eval_and_deriv hr hderiv0 with ⟨Q, hQ⟩
          refine ⟨C ((-x⁻¹ : ℝ) : ℂ) * Q, ?_⟩
          have hxsq : x * x = 1 := by
            have := congrArg (fun t => t ^ 2) hx1
            simpa [sq, sq_abs] using this
          have hDfac : D.map (algebraMap ℝ ℂ) = C (-x : ℂ) * (X - C r) ^ 2 := by
            apply Polynomial.funext; intro z; rw [hDC_eval, hr_eq]
            simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
              Polynomial.eval_sub, Polynomial.eval_X]
            have hxsqC : (x : ℂ) * (x : ℂ) = 1 := by exact_mod_cast hxsq
            calc (z - x) * (1 - x * z) = (z - x) * ((x : ℂ) * (x : ℂ) - x * z) := by rw [hxsqC]
              _ = -(x : ℂ) * (z - x) ^ 2 := by ring
          rw [hDfac, hQ]
          have hinv : (C (-x : ℂ)) * C ((-x⁻¹ : ℝ) : ℂ) = 1 := by
            rw [← map_mul]
            have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx0
            have : (-(x : ℂ)) * ((-x⁻¹ : ℝ) : ℂ) = 1 := by
              push_cast; field_simp [hxC]
            rw [this, map_one]
          calc (X - C r) ^ 2 * Q = (C (-x : ℂ) * C ((-x⁻¹ : ℝ) : ℂ)) * ((X - C r) ^ 2 * Q) := by
                rw [hinv, one_mul]
            _ = C (-x : ℂ) * (X - C r) ^ 2 * (C ((-x⁻¹ : ℝ) : ℂ) * Q) := by ring
        · have hne : r ≠ r⁻¹ := by
            intro heq
            have h1 : (x : ℂ) * (x : ℂ) = 1 := by
              have hr1 : r * r = 1 := by
                calc r * r = r * r⁻¹ := by nth_rw 2 [heq]
                _ = 1 := mul_inv_cancel₀ hr0
              simpa [hr_eq] using hr1
            have hsq : x * x = 1 := Complex.ofReal_injective (by simpa using h1)
            have habs : |x| ^ 2 = 1 := by rw [sq_abs, sq, hsq]
            exact hx1 (by nlinarith [abs_nonneg x])
          obtain ⟨Q₁, hQ₁⟩ := Polynomial.dvd_iff_isRoot.2 hr
          have hQ₁_inv : Q₁.eval r⁻¹ = 0 := by
            have := congrArg (fun p => p.eval r⁻¹) hQ₁
            simp only [hr_inv, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_C] at this
            exact (mul_eq_zero.1 this.symm).resolve_left (sub_ne_zero.2 hne.symm)
          obtain ⟨Q₂, hQ₂⟩ := Polynomial.dvd_iff_isRoot.2 hQ₁_inv
          refine ⟨C ((-x⁻¹ : ℝ) : ℂ) * Q₂, ?_⟩
          have hDfac : D.map (algebraMap ℝ ℂ) = C (-x : ℂ) * ((X - C r) * (X - C r⁻¹)) := by
            apply Polynomial.funext; intro z; rw [hDC_eval, hr_eq]
            simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
              Polynomial.eval_X]
            have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx0
            field_simp [hxC]; ring
          rw [hDfac, hQ₁, hQ₂]
          have hinv : (C (-x : ℂ)) * C ((-x⁻¹ : ℝ) : ℂ) = 1 := by
            rw [← map_mul]
            have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx0
            have : (-(x : ℂ)) * ((-x⁻¹ : ℝ) : ℂ) = 1 := by
              push_cast; field_simp [hxC]
            rw [this, map_one]
          calc (X - C r) * ((X - C r⁻¹) * Q₂)
              = (C (-x : ℂ) * C ((-x⁻¹ : ℝ) : ℂ)) * ((X - C r) * (X - C r⁻¹) * Q₂) := by
                  rw [hinv, one_mul]; ring
            _ = C (-x : ℂ) * ((X - C r) * (X - C r⁻¹)) * (C ((-x⁻¹ : ℝ) : ℂ) * Q₂) := by ring
      obtain ⟨G, hG⟩ := real_dvd_of_complex_dvd hD_ne hD_dvd_C
      have hG0 : G ≠ 0 := fun h => hF0 (by rw [hG, h, mul_zero])
      have hq_deg : q.natDegree = 1 := by
        have : q = C (-x) * X + C 1 := by dsimp [q]; simp [sub_eq_add_neg]; ring
        rw [this, natDegree_C_mul_X_add_C_eq_one (neg_ne_zero.2 hx0)]
      have hD_deg : D.natDegree = 2 := by
        rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero x) hq_ne,
          Polynomial.natDegree_X_sub_C, hq_deg]
      have hGdeg : G.natDegree ≤ 2 * (n - 1) := by
        have hsum : F.natDegree = D.natDegree + G.natDegree := by
          rw [hG, Polynomial.natDegree_mul hD_ne hG0]
        omega
      have hDrev : revPoly 2 D = D := by
        have hmap : (revPoly 2 D).map (algebraMap ℝ ℂ) = D.map (algebraMap ℝ ℂ) := by
          apply Polynomial.eq_of_infinite_eval_eq
          refine Set.Infinite.mono (s := Set.univ \ {0}) ?_
            (Set.infinite_univ.sdiff (Set.finite_singleton 0))
          intro z hz
          have hz' : z ≠ 0 := by simpa using hz
          simp only [Set.mem_ofPred_eq]
          rw [revPoly_eval_complex 2 D hD_deg.le hz', hDC_eval, hDC_eval]
          field_simp [hz']
        exact Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective hmap
      have hGrev : revPoly (2 * (n - 1)) G = G := by
        have hmul : D * revPoly (2 * (n - 1)) G = D * G := by
          have h2n : 2 * n = 2 + 2 * (n - 1) := by omega
          calc D * revPoly (2 * (n - 1)) G
              = revPoly 2 D * revPoly (2 * (n - 1)) G := by rw [hDrev]
            _ = revPoly (2 + 2 * (n - 1)) (D * G) := (revPoly_mul hD_deg.le hGdeg).symm
            _ = revPoly (2 * n) F := by rw [← h2n, ← hG]
            _ = F := hrev
            _ = D * G := hG
        exact mul_left_cancel₀ hD_ne hmul
      have hDq : ∀ φ : ℝ, Complex.exp (-(Complex.I * (1 : ℂ) * φ)) *
          (D.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) =
          ((‖(q.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))‖ ^ 2 : ℝ) : ℂ) := by
        intro φ
        rw [hDC_eval]
        have hqeval : (q.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) =
            1 - (x : ℂ) * Complex.exp (Complex.I * φ) := by simp [q]
        rw [hqeval]
        have hconj : starRingEnd ℂ (1 - (x : ℂ) * Complex.exp (Complex.I * φ)) =
            1 - (x : ℂ) * Complex.exp (-(Complex.I * φ)) := by
          rw [map_sub, map_one, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
          simp [Complex.conj_I]
        have hnorm : ((‖1 - (x : ℂ) * Complex.exp (Complex.I * φ)‖ ^ 2 : ℝ) : ℂ) =
            (1 - (x : ℂ) * Complex.exp (Complex.I * φ)) *
              (1 - (x : ℂ) * Complex.exp (-(Complex.I * φ))) := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hconj]
        rw [hnorm]
        have hexp : Complex.exp (-(Complex.I * (1 : ℂ) * φ)) * Complex.exp (Complex.I * φ) = 1 := by
          rw [← Complex.exp_add]; simp
        have h1 : Complex.exp (-(Complex.I * (1 : ℂ) * φ)) *
            (Complex.exp (Complex.I * φ) - (x : ℂ)) =
            1 - (x : ℂ) * Complex.exp (-(Complex.I * φ)) := by
          rw [mul_sub, hexp]; ring_nf
        calc Complex.exp (-(Complex.I * (1 : ℂ) * φ)) *
              ((Complex.exp (Complex.I * φ) - (x : ℂ)) *
                (1 - (x : ℂ) * Complex.exp (Complex.I * φ)))
            = (Complex.exp (-(Complex.I * (1 : ℂ) * φ)) *
                (Complex.exp (Complex.I * φ) - (x : ℂ))) *
                (1 - (x : ℂ) * Complex.exp (Complex.I * φ)) := by ring
          _ = (1 - (x : ℂ) * Complex.exp (-(Complex.I * φ))) *
                (1 - (x : ℂ) * Complex.exp (Complex.I * φ)) := by rw [h1]
          _ = (1 - (x : ℂ) * Complex.exp (Complex.I * φ)) *
                (1 - (x : ℂ) * Complex.exp (-(Complex.I * φ))) := by ring
      have hGnn := nonneg_quotient_unit_circle (k := 1) (by omega) hG hq_ne
        (by simpa using hDq) hnn
      obtain ⟨B₀, hB₀deg, hB₀eq⟩ := ih (n - 1) (by omega) G hGdeg hGrev hGnn
      refine ⟨q * B₀, (Polynomial.natDegree_mul_le).trans (by omega), fun φ => ?_⟩
      have hn1 : (n : ℂ) = 1 + ((n - 1 : ℕ) : ℂ) := by
        exact_mod_cast (by omega : n = 1 + (n - 1))
      have hexp : Complex.exp (-(Complex.I * (n : ℂ) * φ)) =
          Complex.exp (-(Complex.I * (1 : ℂ) * φ)) *
            Complex.exp (-(Complex.I * ((n - 1 : ℕ) : ℂ) * φ)) := by
        rw [← Complex.exp_add, hn1]; congr 1; ring
      have hFmul : (F.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) =
          (D.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) *
            (G.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) := by
        rw [hG, Polynomial.map_mul, Polynomial.eval_mul]
      have hRHS : ((‖((q * B₀).map (algebraMap ℝ ℂ)).eval
          (Complex.exp (Complex.I * φ))‖ ^ 2 : ℝ) : ℂ) =
          ((‖(q.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))‖ ^ 2 : ℝ) : ℂ) *
            ((‖(B₀.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))‖ ^ 2 : ℝ) : ℂ) := by
        rw [Polynomial.map_mul, Polynomial.eval_mul, norm_mul, mul_pow, Complex.ofReal_mul]
      rw [hFmul, hRHS]
      calc Complex.exp (-(Complex.I * (n : ℂ) * φ)) *
            ((D.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) *
              (G.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)))
          = (Complex.exp (-(Complex.I * (1 : ℂ) * φ)) *
              (D.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))) *
            (Complex.exp (-(Complex.I * ((n - 1 : ℕ) : ℂ) * φ)) *
              (G.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))) := by
              rw [hexp]; ring
        _ = ((‖(q.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))‖ ^ 2 : ℝ) : ℂ) *
            ((‖(B₀.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))‖ ^ 2 : ℝ) : ℂ) := by
              rw [hDq φ, hB₀eq φ]
    · -- Case 2b: r is non-real (r.im ≠ 0). Factor out D = p * p̃ of degree 4.
      let a : ℝ := 2 * r.re
      let b : ℝ := ‖r‖ ^ 2
      have hb_pos : 0 < b := sq_pos_of_pos (norm_pos_iff.2 hr0)
      let p : ℝ[X] := X ^ 2 - C a * X + C b
      let pt : ℝ[X] := C b * X ^ 2 - C a * X + 1
      let D : ℝ[X] := p * pt
      have hr_conj_ne : r ≠ conj r := by
        intro h
        have him := congrArg Complex.im h
        simp only [Complex.conj_im] at him
        exact hrim (by linarith)
      have hr_conj : FC.eval (conj r) = 0 := by
        have hconj := congrArg (starRingEnd ℂ) hr
        rw [map_zero] at hconj
        have hev : (starRingEnd ℂ) (FC.eval r) = FC.eval (conj r) := by
          rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [FC, map_mul, map_pow]
        exact hev ▸ hconj
      have hr_conj_inv : FC.eval (conj r)⁻¹ = 0 := by
        have h0 : conj r ≠ 0 := by simpa using hr0
        have hp := hpal_eval (conj r) h0
        rw [hr_conj] at hp
        exact (mul_eq_zero.1 hp).resolve_left (pow_ne_zero _ h0)
      have hp_fac : p.map (algebraMap ℝ ℂ) = (X - C r) * (X - C (conj r)) := by
        apply Polynomial.funext; intro z
        simp only [p, a, b, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
          Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add,
          Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C, Complex.coe_algebraMap]
        have hsum : r + conj r = ((2 * r.re : ℝ) : ℂ) := by
          rw [Complex.add_conj]
        have hprod : r * conj r = ((‖r‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        calc z ^ 2 - ((2 * r.re : ℝ) : ℂ) * z + ((‖r‖ ^ 2 : ℝ) : ℂ)
            = z ^ 2 - (r + conj r) * z + r * conj r := by rw [hsum, hprod]
          _ = (z - r) * (z - conj r) := by ring
      have hpt_fac : pt.map (algebraMap ℝ ℂ) =
          C (b : ℂ) * ((X - C r⁻¹) * (X - C (conj r)⁻¹)) := by
        apply Polynomial.funext; intro z
        simp only [pt, a, b, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
          Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one,
          Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, Complex.coe_algebraMap]
        have hprod : r * conj r = ((‖r‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hsum : r + conj r = ((2 * r.re : ℝ) : ℂ) := by
          rw [Complex.add_conj]
        have hcr0 : conj r ≠ 0 := by simpa using hr0
        calc ((‖r‖ ^ 2 : ℝ) : ℂ) * z ^ 2 - ((2 * r.re : ℝ) : ℂ) * z + 1
            = (r * conj r) * z ^ 2 - (r + conj r) * z + 1 := by rw [hprod, hsum]
          _ = (r * conj r) * ((z - r⁻¹) * (z - (conj r)⁻¹)) := by field_simp [hr0, hcr0]; ring
          _ = ((‖r‖ ^ 2 : ℝ) : ℂ) * ((z - r⁻¹) * (z - (conj r)⁻¹)) := by rw [hprod]
      have hp_deg : p.natDegree = 2 := by
        have h1 : (p.map (algebraMap ℝ ℂ)).natDegree = 2 := by
          rw [hp_fac, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _)
            (Polynomial.X_sub_C_ne_zero _), Polynomial.natDegree_X_sub_C,
            Polynomial.natDegree_X_sub_C]
        rwa [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective] at h1
      have hpt_deg : pt.natDegree = 2 := by
        have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb_pos.ne'
        have h1 : (pt.map (algebraMap ℝ ℂ)).natDegree = 2 := by
          rw [hpt_fac, Polynomial.natDegree_C_mul hbC,
            Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _)
              (Polynomial.X_sub_C_ne_zero _),
            Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
        rwa [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective] at h1
      have hp_ne : p ≠ 0 := fun h => by rw [h] at hp_deg; simp at hp_deg
      have hpt_ne : pt ≠ 0 := fun h => by rw [h] at hpt_deg; simp at hpt_deg
      have hD_ne : D ≠ 0 := mul_ne_zero hp_ne hpt_ne
      have hD_deg : D.natDegree = 4 := by
        rw [Polynomial.natDegree_mul hp_ne hpt_ne, hp_deg, hpt_deg]
      have hD_dvd_C : D.map (algebraMap ℝ ℂ) ∣ FC := by
        rw [Polynomial.map_mul, hp_fac, hpt_fac]
        by_cases hnorm1 : ‖r‖ = 1
        · -- Unit circle non-real conjugate roots: each has multiplicity ≥ 2.
          have hb1 : b = 1 := by dsimp [b]; rw [hnorm1]; norm_num
          have hr_exp : Complex.exp (Complex.I * (Complex.arg r : ℂ)) = r := by
            have := Complex.norm_mul_exp_arg_mul_I r
            rw [hnorm1, Complex.ofReal_one, one_mul, mul_comm] at this
            exact this
          have hcr_exp : Complex.exp (Complex.I * ((-Complex.arg r : ℝ) : ℂ)) = conj r := by
            conv_rhs => rw [← hr_exp]
            rw [← Complex.exp_conj]
            congr 1; simp [Complex.conj_I]
          have hd1 : FC.derivative.eval r = 0 := by
            rw [← hr_exp]; exact unit_circle_root_deriv_zero hnn (by rw [hr_exp]; exact hr)
          have hd2 : FC.derivative.eval (conj r) = 0 := by
            rw [← hcr_exp]
            exact unit_circle_root_deriv_zero hnn (by rw [hcr_exp]; exact hr_conj)
          have hinv_eq : r⁻¹ = conj r := by
            have h1 : r * conj r = 1 := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1]; norm_num
            exact inv_eq_of_mul_eq_one_right h1
          have hcinv_eq : (conj r)⁻¹ = r := by
            have h1 : conj r * r = 1 := by
              rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1]; norm_num
            exact inv_eq_of_mul_eq_one_right h1
          have h1dvd : (X - C r) ^ 2 ∣ FC := sq_sub_C_dvd_of_eval_and_deriv hr hd1
          have h2dvd : (X - C (conj r)) ^ 2 ∣ FC := sq_sub_C_dvd_of_eval_and_deriv hr_conj hd2
          have hcop : IsCoprime ((X - C r) ^ 2) ((X - C (conj r)) ^ 2) := by
            refine IsCoprime.pow ?_
            have hne : r - conj r ≠ 0 := sub_ne_zero.2 hr_conj_ne
            refine ⟨C (-(r - conj r)⁻¹), C ((r - conj r)⁻¹), ?_⟩
            have hsub : (X - C (conj r)) - (X - C r) = C (r - conj r) := by
              rw [map_sub]; ring
            calc C (-(r - conj r)⁻¹) * (X - C r) + C (r - conj r)⁻¹ * (X - C (conj r))
                = C (r - conj r)⁻¹ * ((X - C (conj r)) - (X - C r)) := by
                    rw [map_neg]; ring
              _ = C (r - conj r)⁻¹ * C (r - conj r) := by rw [hsub]
              _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hne, map_one]
          have hprod_dvd : (X - C r) ^ 2 * (X - C (conj r)) ^ 2 ∣ FC :=
            hcop.mul_dvd h1dvd h2dvd
          rcases hprod_dvd with ⟨Q, hQ⟩
          refine ⟨Q, ?_⟩
          rw [hb1, Complex.ofReal_one, map_one, one_mul, hinv_eq, hcinv_eq, hQ]
          ring
        · -- 4 distinct roots r, conj r, r⁻¹, (conj r)⁻¹.
          have hnorm_ne_inv : ‖r‖ ≠ ‖r⁻¹‖ := by
            rw [norm_inv]
            intro heq
            have hsq : ‖r‖ ^ 2 = 1 := by
              have h0 : ‖r‖ ≠ 0 := norm_ne_zero_iff.2 hr0
              have := congrArg (‖r‖ * ·) heq
              rw [mul_inv_cancel₀ h0] at this
              simpa [sq] using this
            exact hnorm1 (by nlinarith [norm_nonneg r])
          have h12 : r ≠ conj r := hr_conj_ne
          have h13 : r ≠ r⁻¹ := fun h => hnorm_ne_inv (congrArg norm h)
          have h14 : r ≠ (conj r)⁻¹ := fun h => by
            apply hnorm_ne_inv
            have := congrArg norm h
            simpa [norm_inv] using this
          have h23 : conj r ≠ r⁻¹ := fun h => by
            apply hnorm_ne_inv
            have := congrArg norm h
            simpa [norm_inv] using this
          have h24 : conj r ≠ (conj r)⁻¹ := fun h => by
            apply hnorm_ne_inv
            have := congrArg norm h
            simpa [norm_inv] using this
          have h34 : r⁻¹ ≠ (conj r)⁻¹ := fun h => hr_conj_ne (inv_injective h)
          obtain ⟨Q₁, hQ₁⟩ := Polynomial.dvd_iff_isRoot.2 hr
          have hQ₁_2 : Q₁.eval (conj r) = 0 := by
            have := congrArg (fun q => q.eval (conj r)) hQ₁
            simp only [hr_conj, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_C] at this
            exact (mul_eq_zero.1 this.symm).resolve_left (sub_ne_zero.2 h12.symm)
          obtain ⟨Q₂, hQ₂⟩ := Polynomial.dvd_iff_isRoot.2 hQ₁_2
          have hQ₂_3 : Q₂.eval r⁻¹ = 0 := by
            have := congrArg (fun q => q.eval r⁻¹) (hQ₁.trans (by rw [hQ₂]))
            simp only [hr_inv, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_C] at this
            have h' := (mul_eq_zero.1 this.symm).resolve_left (sub_ne_zero.2 h13.symm)
            exact (mul_eq_zero.1 h').resolve_left (sub_ne_zero.2 h23.symm)
          obtain ⟨Q₃, hQ₃⟩ := Polynomial.dvd_iff_isRoot.2 hQ₂_3
          have hQ₃_4 : Q₃.eval (conj r)⁻¹ = 0 := by
            have := congrArg (fun q => q.eval (conj r)⁻¹)
              (hQ₁.trans (by rw [hQ₂, hQ₃]))
            simp only [hr_conj_inv, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_C] at this
            have h1 := (mul_eq_zero.1 this.symm).resolve_left (sub_ne_zero.2 h14.symm)
            have h2 := (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 h24.symm)
            exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 h34.symm)
          obtain ⟨Q₄, hQ₄⟩ := Polynomial.dvd_iff_isRoot.2 hQ₃_4
          refine ⟨C (b⁻¹ : ℂ) * Q₄, ?_⟩
          have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb_pos.ne'
          have hinv : (C (b : ℂ)) * C (b⁻¹ : ℂ) = 1 := by
            rw [← map_mul, mul_inv_cancel₀ hbC, map_one]
          rw [hQ₁, hQ₂, hQ₃, hQ₄]
          calc (X - C r) * ((X - C (conj r)) * ((X - C r⁻¹) * ((X - C (conj r)⁻¹) * Q₄)))
              = (C (b : ℂ) * C (b⁻¹ : ℂ)) *
                  ((X - C r) * (X - C (conj r)) * ((X - C r⁻¹) * (X - C (conj r)⁻¹)) * Q₄) := by
                  rw [hinv, one_mul]; ring
            _ = (X - C r) * (X - C (conj r)) * (C (b : ℂ) * ((X - C r⁻¹) * (X - C (conj r)⁻¹))) *
                  (C (b⁻¹ : ℂ) * Q₄) := by ring
      obtain ⟨G, hG⟩ := real_dvd_of_complex_dvd hD_ne hD_dvd_C
      have hG0 : G ≠ 0 := fun h => hF0 (by rw [hG, h, mul_zero])
      have hsum_deg : F.natDegree = D.natDegree + G.natDegree := by
        rw [hG, Polynomial.natDegree_mul hD_ne hG0]
      have hn2 : 2 ≤ n := by omega
      have hGdeg : G.natDegree ≤ 2 * (n - 2) := by omega
      have hpt_eq_rev : pt = revPoly 2 p := by
        have hmap : pt.map (algebraMap ℝ ℂ) = (revPoly 2 p).map (algebraMap ℝ ℂ) := by
          apply Polynomial.eq_of_infinite_eval_eq
          refine Set.Infinite.mono (s := Set.univ \ {0}) ?_
            (Set.infinite_univ.sdiff (Set.finite_singleton 0))
          intro z hz
          have hz' : z ≠ 0 := by simpa using hz
          simp only [Set.mem_ofPred_eq]
          rw [revPoly_eval_complex 2 p hp_deg.le hz']
          simp only [pt, p, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
            Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one,
            Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, Complex.coe_algebraMap]
          field_simp [hz']; ring
        exact Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective hmap
      have hp_eq_rev : p = revPoly 2 pt := by
        have hmap : p.map (algebraMap ℝ ℂ) = (revPoly 2 pt).map (algebraMap ℝ ℂ) := by
          apply Polynomial.eq_of_infinite_eval_eq
          refine Set.Infinite.mono (s := Set.univ \ {0}) ?_
            (Set.infinite_univ.sdiff (Set.finite_singleton 0))
          intro z hz
          have hz' : z ≠ 0 := by simpa using hz
          simp only [Set.mem_ofPred_eq]
          rw [revPoly_eval_complex 2 pt hpt_deg.le hz']
          simp only [pt, p, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
            Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one,
            Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, Complex.coe_algebraMap]
          field_simp [hz']; ring
        exact Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective hmap
      have hDrev : revPoly 4 D = D := by
        calc revPoly 4 D = revPoly (2 + 2) (p * pt) := rfl
          _ = revPoly 2 p * revPoly 2 pt := revPoly_mul hp_deg.le hpt_deg.le
          _ = pt * p := by rw [← hpt_eq_rev, ← hp_eq_rev]
          _ = p * pt := mul_comm pt p
      have hGrev : revPoly (2 * (n - 2)) G = G := by
        have hmul : D * revPoly (2 * (n - 2)) G = D * G := by
          have h2n : 2 * n = 4 + 2 * (n - 2) := by omega
          calc D * revPoly (2 * (n - 2)) G
              = revPoly 4 D * revPoly (2 * (n - 2)) G := by rw [hDrev]
            _ = revPoly (4 + 2 * (n - 2)) (D * G) := (revPoly_mul hD_deg.le hGdeg).symm
            _ = revPoly (2 * n) F := by rw [← h2n, ← hG]
            _ = F := hrev
            _ = D * G := hG
        exact mul_left_cancel₀ hD_ne hmul
      have hDp : ∀ φ : ℝ, Complex.exp (-(Complex.I * (2 : ℂ) * φ)) *
          (D.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) =
          ((‖(p.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))‖ ^ 2 : ℝ) : ℂ) := by
        intro φ
        rw [show D = p * pt from rfl, Polynomial.map_mul, Polynomial.eval_mul, hpt_eq_rev,
          revPoly_eval_complex 2 p hp_deg.le (Complex.exp_ne_zero _)]
        have hexp_inv : (Complex.exp (Complex.I * φ))⁻¹ = conj (Complex.exp (Complex.I * φ)) := by
          rw [← Complex.exp_neg, ← Complex.exp_conj]
          simp [Complex.conj_I]
        have hconj_p : (p.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))⁻¹ =
            conj ((p.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))) := by
          rw [hexp_inv]
          rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [map_mul, map_pow]
        have hexp2 : Complex.exp (-(Complex.I * (2 : ℂ) * φ)) *
            Complex.exp (Complex.I * φ) ^ 2 = 1 := by
          rw [← Complex.exp_nat_mul, ← Complex.exp_add]
          have : -(Complex.I * (2 : ℂ) * φ) + (2 : ℕ) * (Complex.I * φ) = 0 := by
            push_cast; ring
          rw [this, Complex.exp_zero]
        rw [hconj_p]
        calc Complex.exp (-(Complex.I * (2 : ℂ) * φ)) *
              ((p.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) *
                (Complex.exp (Complex.I * φ) ^ 2 *
                  conj ((p.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)))))
            = (Complex.exp (-(Complex.I * (2 : ℂ) * φ)) * Complex.exp (Complex.I * φ) ^ 2) *
                ((p.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) *
                  conj ((p.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)))) := by ring
          _ = (p.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) *
                conj ((p.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))) := by
                rw [hexp2, one_mul]
          _ = ((‖(p.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))‖ ^ 2 : ℝ) : ℂ) := by
                rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hGnn := nonneg_quotient_unit_circle (k := 2) hn2 hG hp_ne (by simpa using hDp) hnn
      obtain ⟨B₀, hB₀deg, hB₀eq⟩ := ih (n - 2) (by omega) G hGdeg hGrev hGnn
      refine ⟨p * B₀, (Polynomial.natDegree_mul_le).trans (by omega), fun φ => ?_⟩
      have hn2C : (n : ℂ) = 2 + ((n - 2 : ℕ) : ℂ) := by
        exact_mod_cast (by omega : n = 2 + (n - 2))
      have hexp : Complex.exp (-(Complex.I * (n : ℂ) * φ)) =
          Complex.exp (-(Complex.I * (2 : ℂ) * φ)) *
            Complex.exp (-(Complex.I * ((n - 2 : ℕ) : ℂ) * φ)) := by
        rw [← Complex.exp_add, hn2C]; congr 1; ring
      have hFmul : (F.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) =
          (D.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) *
            (G.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) := by
        rw [hG, Polynomial.map_mul, Polynomial.eval_mul]
      have hRHS : ((‖((p * B₀).map (algebraMap ℝ ℂ)).eval
          (Complex.exp (Complex.I * φ))‖ ^ 2 : ℝ) : ℂ) =
          ((‖(p.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))‖ ^ 2 : ℝ) : ℂ) *
            ((‖(B₀.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))‖ ^ 2 : ℝ) : ℂ) := by
        rw [Polynomial.map_mul, Polynomial.eval_mul, norm_mul, mul_pow, Complex.ofReal_mul]
      rw [hFmul, hRHS]
      calc Complex.exp (-(Complex.I * (n : ℂ) * φ)) *
            ((D.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) *
              (G.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)))
          = (Complex.exp (-(Complex.I * (2 : ℂ) * φ)) *
              (D.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))) *
            (Complex.exp (-(Complex.I * ((n - 2 : ℕ) : ℂ) * φ)) *
              (G.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))) := by
              rw [hexp]; ring
        _ = ((‖(p.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))‖ ^ 2 : ℝ) : ℂ) *
            ((‖(B₀.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ))‖ ^ 2 : ℝ) : ℂ) := by
              rw [hDp φ, hB₀eq φ]

/-- **Real Fejér–Riesz complementation theorem**: For any real polynomial `P_R ∈ ℝ[X]` of degree
`≤ n`, parity `n mod 2`, and `|P_R(x)| ≤ 1` on `[-1, 1]`, there exist real polynomials
`P_I, Q_R ∈ ℝ[X]` of degrees `≤ n` and `≤ n - 1` and parities `n mod 2` and `(n - 1) mod 2`
satisfying `P_R² + P_I² + (1 - X²) Q_R² = 1`. -/
theorem fejerRiesz_real_poly {n : ℕ} (P_R : ℝ[X]) (hdeg : P_R.natDegree ≤ n)
    (hpar : ∀ x : ℝ, P_R.eval (-x) = (-1 : ℝ) ^ n * P_R.eval x)
    (hbdd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P_R.eval x| ≤ 1) :
    ∃ P_I Q_R : ℝ[X],
      P_I.natDegree ≤ n ∧
      (n = 0 → Q_R = 0) ∧
      Q_R.natDegree ≤ n - 1 ∧
      (∀ x : ℝ, P_I.eval (-x) = (-1 : ℝ) ^ n * P_I.eval x) ∧
      (∀ x : ℝ, Q_R.eval (-x) = (-1 : ℝ) ^ (n - 1) * Q_R.eval x) ∧
      P_R ^ 2 + P_I ^ 2 + (1 - X ^ 2) * Q_R ^ 2 = 1 := by
  -- Step 1: Write 1 - P_R(x)² as H(2 x² - 1) for H ∈ ℝ[X] of degree ≤ n.
  let E : ℝ[X] := 1 - P_R ^ 2
  have hE_deg : E.natDegree ≤ 2 * n := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_pow_le).trans (by omega)
  have hE_even : ∀ x : ℝ, E.eval (-x) = E.eval x := by
    intro x
    simp only [E, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, hpar x, mul_pow,
      ← pow_mul, mul_comm n 2]
    simp [pow_mul]
  have hE_odd_coeff : ∀ k : ℕ, Odd k → E.coeff k = 0 := by
    have hcomp : E.comp (C (-1 : ℝ) * X) = E := by
      apply Polynomial.funext; intro x
      simpa [Polynomial.eval_comp] using hE_even x
    have hneg_coeff : ∀ k : ℕ, (E.comp (C (-1 : ℝ) * X)).coeff k = (-1 : ℝ) ^ k * E.coeff k := by
      intro k
      have hEsum : E = ∑ j ∈ Finset.range (E.natDegree + 1), C (E.coeff j) * X ^ j :=
        Polynomial.as_sum_range_C_mul_X_pow E
      conv_lhs => rw [hEsum]
      rw [Polynomial.sum_comp]
      simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        mul_pow, coeff_finset_sum_eq]
      have hterm : ∀ j : ℕ,
          (C (E.coeff j) * (C (-1 : ℝ) ^ j * X ^ j)).coeff k =
            if j = k then (-1 : ℝ) ^ k * E.coeff k else 0 := by
        intro j
        rw [← map_pow C, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hjk : j = k
        · subst hjk; simp [mul_comm]
        · simp [hjk, Ne.symm hjk]
      simp_rw [hterm]
      by_cases hk : k ∈ Finset.range (E.natDegree + 1)
      · rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [hjk]
        · intro h; exact (h hk).elim
      · have hgt : E.natDegree < k := by
          rw [Finset.mem_range] at hk; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hne : j ≠ k := fun h => hk (h ▸ hj)
        simp [hne]
    intro k ⟨m, hm⟩
    have hc := congrArg (fun p => p.coeff k) hcomp
    rw [hneg_coeff k, hm] at hc
    have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by simp [pow_add, pow_mul]
    rw [hpow] at hc
    rw [hm]
    linarith
  let G : ℝ[X] := ∑ k ∈ Finset.range (n + 1), C (E.coeff (2 * k)) * X ^ k
  have hG_deg : G.natDegree ≤ n := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le n, fun k hk => ?_⟩
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans hk'
  have hG_eval : ∀ x : ℝ, G.eval (x ^ 2) = E.eval x := by
    intro x
    have hE_sum : E = ∑ j ∈ Finset.range (2 * n + 1), C (E.coeff j) * X ^ j :=
      Polynomial.as_sum_range_C_mul_X_pow' E (Nat.lt_succ_of_le hE_deg)
    conv_rhs => rw [hE_sum]
    simp only [G, eval_finset_sum_eq, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    have hsplit : (∑ j ∈ Finset.range (2 * n + 1), E.coeff j * x ^ j) =
        ∑ k ∈ Finset.range (n + 1), E.coeff (2 * k) * x ^ (2 * k) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * n + 1)) (fun j => Even j)]
      have hodd0 : ∑ j ∈ (Finset.range (2 * n + 1)).filter (fun j => ¬Even j),
          E.coeff j * x ^ j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hodd : Odd j := Nat.not_even_iff_odd.1 (Finset.mem_filter.1 hj).2
        rw [hE_odd_coeff j hodd, zero_mul]
      rw [hodd0, add_zero]
      refine Finset.sum_bij (fun j _ => j / 2) ?_ ?_ ?_ ?_
      · intro j hj
        rcases Finset.mem_filter.1 hj with ⟨hj1, _⟩
        rw [Finset.mem_range] at hj1 ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ hdiv
        rcases (Finset.mem_filter.1 hj₁).2 with ⟨m₁, rfl⟩
        rcases (Finset.mem_filter.1 hj₂).2 with ⟨m₂, rfl⟩
        omega
      · intro k hk
        refine ⟨2 * k, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by
          have := Finset.mem_range.1 hk; omega), ⟨k, by omega⟩⟩, by omega⟩
      · intro j hj
        rcases (Finset.mem_filter.1 hj).2 with ⟨m, rfl⟩
        have h2 : (m + m) / 2 = m := by omega
        rw [h2, show 2 * m = m + m by omega]
    rw [hsplit]
    refine Finset.sum_congr rfl fun k _ => by rw [← pow_mul]
  let H : ℝ[X] := G.comp (C (1 / 2 : ℝ) * (X + 1))
  have hH_deg : H.natDegree ≤ n := by
    have hlin : (C (1 / 2 : ℝ) * (X + 1)).natDegree ≤ 1 := by
      have : C (1 / 2 : ℝ) * (X + 1) = C (1 / 2 : ℝ) * X + C (1 / 2 : ℝ) := by ring
      rw [this, natDegree_C_mul_X_add_C_eq_one (by norm_num)]
    exact (Polynomial.natDegree_comp_le).trans (by nlinarith)
  have hH_eval : ∀ x : ℝ, H.eval (2 * x ^ 2 - 1) = 1 - P_R.eval x ^ 2 := by
    intro x
    have : H.eval (2 * x ^ 2 - 1) = G.eval (x ^ 2) := by
      simp only [H, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      congr 1; ring
    rw [this, hG_eval x]
    simp [E]
  -- Step 2: Build palindromic F(w) = ∑_{k=0}^n (H.coeff k / 2^k) w^{n-k} (w^2 + 1)^k.
  let F : ℝ[X] := ∑ k ∈ Finset.range (n + 1),
    C (H.coeff k / 2 ^ k) * (X ^ (n - k) * (X ^ 2 + 1) ^ k)
  have hF_deg : F.natDegree ≤ 2 * n := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k hk => ?_⟩
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_mul_le).trans ?_
    have h1 : (X ^ (n - k) : ℝ[X]).natDegree ≤ n - k := Polynomial.natDegree_X_pow_le _
    have h2 : ((X ^ 2 + 1 : ℝ[X]) ^ k).natDegree ≤ 2 * k := by
      refine (Polynomial.natDegree_pow_le).trans ?_
      have hsq : (X ^ 2 + 1 : ℝ[X]).natDegree ≤ 2 :=
        (Polynomial.natDegree_add_le _ _).trans (by simp)
      nlinarith
    omega
  have hF_rev : revPoly (2 * n) F = F := by
    have hmap : (revPoly (2 * n) F).map (algebraMap ℝ ℂ) = F.map (algebraMap ℝ ℂ) := by
      apply Polynomial.eq_of_infinite_eval_eq
      refine Set.Infinite.mono (s := Set.univ \ {0}) ?_
        (Set.infinite_univ.sdiff (Set.finite_singleton 0))
      intro z hz
      have hz' : z ≠ 0 := by simpa using hz
      simp only [Set.mem_ofPred_eq]
      rw [revPoly_eval_complex (2 * n) F hF_deg hz']
      simp only [F, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_add, Polynomial.map_X, Polynomial.map_one, eval_finset_sum_eq,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have hterm : z ^ (2 * n) * ((z⁻¹) ^ (n - k) * ((z⁻¹) ^ 2 + 1) ^ k) =
          z ^ (n - k) * (z ^ 2 + 1) ^ k := by
        have hsplit : 2 * n = (n - k) + (n - k) + 2 * k := by omega
        have h1 : z ^ (2 * k) * ((z⁻¹) ^ 2 + 1) ^ k = (z ^ 2 + 1) ^ k := by
          rw [pow_mul, ← mul_pow]
          congr 1
          field_simp [hz']; ring
        rw [hsplit, pow_add, pow_add]
        calc z ^ (n - k) * z ^ (n - k) * z ^ (2 * k) * ((z⁻¹) ^ (n - k) * ((z⁻¹) ^ 2 + 1) ^ k)
            = z ^ (n - k) * (z ^ (n - k) * (z⁻¹) ^ (n - k)) *
                (z ^ (2 * k) * ((z⁻¹) ^ 2 + 1) ^ k) := by ring
          _ = z ^ (n - k) * 1 * (z ^ 2 + 1) ^ k := by
                rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hz'), h1]
          _ = z ^ (n - k) * (z ^ 2 + 1) ^ k := by ring
      calc z ^ (2 * n) * (((H.coeff k / 2 ^ k : ℝ) : ℂ) *
              ((z⁻¹) ^ (n - k) * ((z⁻¹) ^ 2 + 1) ^ k))
          = ((H.coeff k / 2 ^ k : ℝ) : ℂ) *
              (z ^ (2 * n) * ((z⁻¹) ^ (n - k) * ((z⁻¹) ^ 2 + 1) ^ k)) := by ring
        _ = ((H.coeff k / 2 ^ k : ℝ) : ℂ) * (z ^ (n - k) * (z ^ 2 + 1) ^ k) := by rw [hterm]
    exact Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective hmap
  have hF_eval_unit : ∀ φ : ℝ,
      (F.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) =
        ((H.eval (Real.cos φ) : ℝ) : ℂ) * Complex.exp (Complex.I * (n : ℂ) * φ) := by
    intro φ
    have hHsum : H = ∑ k ∈ Finset.range (n + 1), C (H.coeff k) * X ^ k :=
      Polynomial.as_sum_range_C_mul_X_pow' H (Nat.lt_succ_of_le hH_deg)
    have hcos : ((Real.cos φ : ℝ) : ℂ) =
        (Complex.exp (Complex.I * φ) + Complex.exp (-(Complex.I * φ))) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos]
      congr 1; ring_nf
    have hF_lhs : (F.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) =
        ∑ k ∈ Finset.range (n + 1),
          ((H.coeff k : ℝ) : ℂ) * ((Real.cos φ : ℝ) : ℂ) ^ k *
            Complex.exp (Complex.I * (n : ℂ) * φ) := by
      simp only [F, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_add, Polynomial.map_X, Polynomial.map_one, eval_finset_sum_eq,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one, Complex.coe_algebraMap]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have hterm : Complex.exp (Complex.I * φ) ^ (n - k) *
          (Complex.exp (Complex.I * φ) ^ 2 + 1) ^ k =
          (2 : ℂ) ^ k * ((Real.cos φ : ℝ) : ℂ) ^ k * Complex.exp (Complex.I * (n : ℂ) * φ) := by
        have h2c : (2 : ℂ) * ((Real.cos φ : ℝ) : ℂ) =
            Complex.exp (Complex.I * φ) + Complex.exp (-(Complex.I * φ)) := by
          rw [hcos]; ring
        rw [← mul_pow, h2c]
        have hfact : Complex.exp (Complex.I * φ) ^ 2 + 1 =
            Complex.exp (Complex.I * φ) *
              (Complex.exp (Complex.I * φ) + Complex.exp (-(Complex.I * φ))) := by
          rw [mul_add, sq]
          congr 1
          rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
        rw [hfact, mul_pow]
        have hpow_n : Complex.exp (Complex.I * φ) ^ (n - k) * Complex.exp (Complex.I * φ) ^ k =
            Complex.exp (Complex.I * (n : ℂ) * φ) := by
          rw [← pow_add, Nat.sub_add_cancel hk', ← Complex.exp_nat_mul]
          congr 1; ring
        calc Complex.exp (Complex.I * φ) ^ (n - k) *
              (Complex.exp (Complex.I * φ) ^ k *
                (Complex.exp (Complex.I * φ) + Complex.exp (-(Complex.I * φ))) ^ k)
            = (Complex.exp (Complex.I * φ) + Complex.exp (-(Complex.I * φ))) ^ k *
                (Complex.exp (Complex.I * φ) ^ (n - k) * Complex.exp (Complex.I * φ) ^ k) := by
                ring
          _ = (Complex.exp (Complex.I * φ) + Complex.exp (-(Complex.I * φ))) ^ k *
                Complex.exp (Complex.I * (n : ℂ) * φ) := by rw [hpow_n]
      rw [hterm, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
      have h2ne : ((2 : ℂ) ^ k) ≠ 0 := pow_ne_zero _ two_ne_zero
      field_simp [h2ne]
    rw [hF_lhs, ← Finset.sum_mul]
    congr 1
    conv_rhs => rw [hHsum]
    simp only [eval_finset_sum_eq, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_pow]
  have hF_nn : ∀ φ : ℝ, ∃ r : ℝ, 0 ≤ r ∧
      (F.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * φ)) =
        (r : ℂ) * Complex.exp (Complex.I * (n : ℂ) * φ) := by
    intro φ
    refine ⟨H.eval (Real.cos φ), ?_, hF_eval_unit φ⟩
    have hcos_eq : Real.cos φ = 2 * Real.cos (φ / 2) ^ 2 - 1 := by
      have := Real.cos_two_mul (φ / 2)
      rw [show 2 * (φ / 2) = φ by ring] at this
      exact this
    rw [hcos_eq, hH_eval (Real.cos (φ / 2))]
    have h1 : |P_R.eval (Real.cos (φ / 2))| ≤ 1 :=
      hbdd (Real.cos (φ / 2)) ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    have h2 : P_R.eval (Real.cos (φ / 2)) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (P_R.eval (Real.cos (φ / 2)))]
    linarith
  -- Step 3: Apply palindromic_fejerRiesz to get B ∈ ℝ[X] of degree ≤ n.
  obtain ⟨B, hB_deg, hB_eq⟩ := palindromic_fejerRiesz n F hF_deg hF_rev hF_nn
  -- Step 4: Extract P_I and Q_R from B via Chebyshev T and U polynomials.
  let P_I : ℝ[X] := ∑ j ∈ Finset.range (n + 1),
    C (B.coeff j) * Polynomial.Chebyshev.T ℝ (2 * (j : ℤ) - (n : ℤ))
  let Q_R : ℝ[X] := ∑ j ∈ Finset.range (n + 1),
    C (B.coeff j) * Polynomial.Chebyshev.U ℝ (2 * (j : ℤ) - (n : ℤ) - 1)
  have hPI_deg : P_I.natDegree ≤ n := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le n, fun j hj => ?_⟩
    have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.Chebyshev.natDegree_T]
    omega
  have hQR_zero : n = 0 → Q_R = 0 := by
    intro hn0
    subst hn0
    simp [Q_R, Polynomial.Chebyshev.U_neg_one]
  have hQR_deg : Q_R.natDegree ≤ n - 1 := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun j hj => ?_⟩
    have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    set m : ℤ := 2 * (j : ℤ) - (n : ℤ) - 1
    by_cases hm0 : 0 ≤ m
    · lift m to ℕ using hm0 with k hk
      rw [Polynomial.Chebyshev.natDegree_U]
      omega
    · by_cases hm1 : m = -1
      · rw [hm1, Polynomial.Chebyshev.U_neg_one, Polynomial.natDegree_zero]
        exact Nat.zero_le _
      · set k : ℤ := -m - 1
        have hm_eq : m = -k - 1 := by omega
        have hkpos : 0 ≤ k - 1 := by omega
        rw [hm_eq, Polynomial.Chebyshev.U_neg_sub_one, Polynomial.natDegree_neg]
        lift (k - 1) to ℕ using hkpos with t ht
        have : (Polynomial.Chebyshev.U ℝ (t : ℤ)).natDegree = t := by
          rw [Polynomial.Chebyshev.natDegree_U]
          rfl
        rw [this]
        omega
  have hPI_par : ∀ x : ℝ, P_I.eval (-x) = (-1 : ℝ) ^ n * P_I.eval x := by
    intro x
    simp only [P_I, eval_finset_sum_eq, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.Chebyshev.T_eval_neg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpow : ((2 * (j : ℤ) - (n : ℤ)).negOnePow : ℝ) = (-1 : ℝ) ^ n := by
      have h1 : (2 * (j : ℤ) - (n : ℤ)).negOnePow = (n : ℤ).negOnePow := by
        rw [show (2 * (j : ℤ) - (n : ℤ)) = (n : ℤ) + 2 * ((j : ℤ) - n) by ring,
          Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]
      rw [h1, Int.negOnePow_def]
      simp [Int.cast_pow]
    rw [hpow]; ring
  have hQR_par : ∀ x : ℝ, Q_R.eval (-x) = (-1 : ℝ) ^ (n - 1) * Q_R.eval x := by
    intro x
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [hQR_zero rfl]
    simp only [Q_R, eval_finset_sum_eq, Polynomial.eval_mul, Polynomial.eval_C, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hUneg : ∀ m : ℤ,
        (Polynomial.Chebyshev.U ℝ m).eval (-x) =
          (m.negOnePow : ℝ) * (Polynomial.Chebyshev.U ℝ m).eval x := by
      intro m
      by_cases hm0 : 0 ≤ m
      · lift m to ℕ using hm0 with k hk
        simp [Polynomial.Chebyshev.U_eval_neg]
      · by_cases hm1 : m = -1
        · simp [hm1, Polynomial.Chebyshev.U_neg_one]
        · set k : ℤ := -m - 1
          have hm_eq : m = -k - 1 := by omega
          have hkpos : 0 ≤ k - 1 := by omega
          rw [hm_eq, Polynomial.Chebyshev.U_neg_sub_one, Polynomial.eval_neg, Polynomial.eval_neg]
          lift (k - 1) to ℕ using hkpos with t ht
          have ht_eq : k - 1 = (t : ℤ) := ht.symm
          have hmt : -k - 1 = -(t : ℤ) - 2 := by omega
          rw [← ht_eq, hmt]
          have hUt := Polynomial.Chebyshev.U_eval_neg (R := ℝ) t x
          rw [ht_eq]
          have hpow' : (-(t : ℤ) - 2).negOnePow = (t : ℤ).negOnePow := by
            rw [show -(t : ℤ) - 2 = (t : ℤ) + 2 * (-(t : ℤ) - 1) by ring,
              Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]
          rw [hpow', hUt]; ring
    rw [hUneg]
    have hpow : ((2 * (j : ℤ) - (n : ℤ) - 1).negOnePow : ℝ) = (-1 : ℝ) ^ (n - 1) := by
      have hn_cast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      have h1 : (2 * (j : ℤ) - (n : ℤ) - 1).negOnePow = ((n - 1 : ℕ) : ℤ).negOnePow := by
        rw [hn_cast, show (2 * (j : ℤ) - (n : ℤ) - 1) = ((n : ℤ) - 1) + 2 * ((j : ℤ) - n) by ring,
          Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]
      rw [h1, Int.negOnePow_def]
      simp [Int.cast_pow]
    rw [hpow]; ring
  -- Step 5: Verify P_R(x)² + P_I(x)² + (1 - x²) Q_R(x)² = 1 on [-1, 1], hence as polynomials.
  have hpoly_eq : P_R ^ 2 + P_I ^ 2 + (1 - X ^ 2) * Q_R ^ 2 = 1 := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.Infinite.mono (s := Set.Icc (-1 : ℝ) 1) ?_ (Set.Icc_infinite (by norm_num))
    intro x hx
    set θ : ℝ := Real.arccos x
    have hcosθ : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
    have hsin2 : Real.sin θ ^ 2 = 1 - x ^ 2 := by
      rw [← hcosθ, Real.sin_sq]
    -- Compute P_I(cos θ) + I * sin θ * Q_R(cos θ) = e^{-i n θ} B(e^{2 i θ}).
    have hcomb : ((P_I.eval (Real.cos θ) : ℝ) : ℂ) +
        Complex.I * ((Real.sin θ * Q_R.eval (Real.cos θ) : ℝ) : ℂ) =
        Complex.exp (-(Complex.I * (n : ℂ) * θ)) *
          (B.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (2 * θ : ℝ))) := by
      have hBsum : B.map (algebraMap ℝ ℂ) =
          ∑ j ∈ Finset.range (n + 1), C (B.coeff j : ℂ) * X ^ j := by
        have hlt : (B.map (algebraMap ℝ ℂ)).natDegree < n + 1 := by
          rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective]
          exact Nat.lt_succ_of_le hB_deg
        rw [Polynomial.as_sum_range_C_mul_X_pow' (B.map (algebraMap ℝ ℂ)) hlt]
        refine Finset.sum_congr rfl fun j _ => by simp
      rw [hBsum]
      simp only [P_I, Q_R, eval_finset_sum_eq, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.Chebyshev.T_real_cos, Finset.mul_sum,
        Complex.ofReal_sum, Complex.ofReal_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hU : ((Real.sin θ : ℝ) : ℂ) *
          (((Polynomial.Chebyshev.U ℝ (2 * (j : ℤ) - (n : ℤ) - 1)).eval (Real.cos θ) : ℝ) : ℂ) =
          ((Real.sin (((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, mul_comm, Polynomial.Chebyshev.U_real_cos]
        congr 3; push_cast; ring
      have heuler : ((Real.cos (((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ) : ℝ) : ℂ) +
          Complex.I * ((Real.sin (((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ) : ℝ) : ℂ) =
          Complex.exp (-(Complex.I * (n : ℂ) * θ)) *
            Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) ^ j := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]
        have harg : (((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ : ℂ) * Complex.I =
            -(Complex.I * (n : ℂ) * θ) + (j : ℂ) * (Complex.I * ((2 * θ : ℝ) : ℂ)) := by
          push_cast; ring
        rw [← harg, Complex.exp_mul_I]
        simp only [Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_mul,
          Complex.ofReal_intCast]
        ring
      calc ((B.coeff j : ℝ) : ℂ) *
            ((Real.cos (((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ) : ℝ) : ℂ) +
            Complex.I * (((Real.sin θ : ℝ) : ℂ) * (((B.coeff j : ℝ) : ℂ) *
              (((Polynomial.Chebyshev.U ℝ (2 * (j : ℤ) - (n : ℤ) - 1)).eval
                (Real.cos θ) : ℝ) : ℂ)))
          = ((B.coeff j : ℝ) : ℂ) *
              (((Real.cos (((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ) : ℝ) : ℂ) +
                Complex.I * (((Real.sin θ : ℝ) : ℂ) *
                  (((Polynomial.Chebyshev.U ℝ (2 * (j : ℤ) - (n : ℤ) - 1)).eval
                    (Real.cos θ) : ℝ) : ℂ))) := by ring
        _ = ((B.coeff j : ℝ) : ℂ) *
              (((Real.cos (((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ) : ℝ) : ℂ) +
                Complex.I * ((Real.sin (((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ) : ℝ) : ℂ)) := by
              rw [hU]
        _ = ((B.coeff j : ℝ) : ℂ) *
              (Complex.exp (-(Complex.I * (n : ℂ) * θ)) *
                Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) ^ j) := by rw [heuler]
        _ = Complex.exp (-(Complex.I * (n : ℂ) * θ)) *
              (((B.coeff j : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) ^ j) := by
              ring
        _ = Complex.exp (-(Complex.I * (n : ℂ) * θ)) *
              (((B.coeff j : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 : ℂ) * (θ : ℂ))) ^ j) := by
              push_cast; rfl
    have hnorm_sq : P_I.eval (Real.cos θ) ^ 2 + (Real.sin θ * Q_R.eval (Real.cos θ)) ^ 2 =
        ‖(B.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (2 * θ : ℝ)))‖ ^ 2 := by
      have h1 : ‖((P_I.eval (Real.cos θ) : ℝ) : ℂ) +
          Complex.I * ((Real.sin θ * Q_R.eval (Real.cos θ) : ℝ) : ℂ)‖ ^ 2 =
          P_I.eval (Real.cos θ) ^ 2 + (Real.sin θ * Q_R.eval (Real.cos θ)) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
        ring
      rw [← h1, hcomb, norm_mul]
      have hexp1 : ‖Complex.exp (-(Complex.I * (n : ℂ) * θ))‖ = 1 := by
        have : -(Complex.I * (n : ℂ) * θ) = ((-(n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hexp1, one_mul]
    have hB_val : ‖(B.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (2 * θ : ℝ)))‖ ^ 2 =
        1 - P_R.eval x ^ 2 := by
      have hB2 := hB_eq (2 * θ)
      rw [hF_eval_unit (2 * θ)] at hB2
      have hcancel : Complex.exp (-(Complex.I * (n : ℂ) * (2 * θ : ℝ))) *
          (((H.eval (Real.cos (2 * θ)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (n : ℂ) * (2 * θ : ℝ))) =
          ((H.eval (Real.cos (2 * θ)) : ℝ) : ℂ) := by
        calc Complex.exp (-(Complex.I * (n : ℂ) * (2 * θ : ℝ))) *
              (((H.eval (Real.cos (2 * θ)) : ℝ) : ℂ) *
                Complex.exp (Complex.I * (n : ℂ) * (2 * θ : ℝ)))
            = ((H.eval (Real.cos (2 * θ)) : ℝ) : ℂ) *
                (Complex.exp (-(Complex.I * (n : ℂ) * (2 * θ : ℝ))) *
                  Complex.exp (Complex.I * (n : ℂ) * (2 * θ : ℝ))) := by ring
          _ = ((H.eval (Real.cos (2 * θ)) : ℝ) : ℂ) := by
                rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      rw [hcancel] at hB2
      have hR := Complex.ofReal_injective hB2.symm
      rw [hR, Real.cos_two_mul, hcosθ, hH_eval x]
    simp only [Set.mem_ofPred_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]
    rw [hcosθ] at hnorm_sq
    rw [mul_pow, hsin2] at hnorm_sq
    linarith
  exact ⟨P_I, Q_R, hPI_deg, hQR_zero, hQR_deg, hPI_par, hQR_par, hpoly_eq⟩

end FejerRiesz

end Papers.arxiv_2502_13630

