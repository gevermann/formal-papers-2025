module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Penghui Yao, Mingnan Zhao, "A Pseudorandom
   Generator for Functions of Low-Degree Polynomial Threshold Functions", arXiv:2504.10904,
   https://arxiv.org/abs/2504.10904. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_10904.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Multidimensional Taylor Expansion and Smooth Bump Derivative Bounds

Formalizes the analytic preliminaries in Section 2 and Appendix A of `arXiv:2504.10904`:

* **Multidimensional Taylor's Theorem** (`thm:taylor`, `preliminary.tex:15-22`):
  - `taylor_vector_counterexample`: disproof of the literal `ℝ^n → ℝ^n` statement for
    `n = 2, d = 0`.
  - `multidim_taylor_fderiv`: scalar multidimensional Taylor expansion with Lagrange remainder.
* **Bump function `Ψ`** (`preliminary.tex:26-36`, `app.tex:4-41`):
  - `bumpPsi`, `contDiff_bumpPsi`, `fact_deri1_explicit`, `fact_deri1`
    (`|Ψ^(t)(x)| ≤ t^((3+o(1))t)`).
* **Smooth transition `ρ`** (`preliminary.tex:37-55`, `app.tex:44-72`):
  - `rhoLit_not_differentiableAt_deriv_one`: disproof that literal piecewise `ρ` is `C²` at `1`.
  - `smoothRho`: canonical `C^∞` integral transition `(∫_0^x Ψ(2s-1) ds) / (∫_0^1 Ψ(2s-1) ds)`.
  - `fact_deri2_explicit`, `fact_deri2`: derivative bounds for `smoothRho`.
  - `fact_deri_one_zero_false`: disproof of the exact constant-free `(n+m)^{6(n+m)}` bound at
    `(n, m) = (1, 0)` for every `C¹` transition function `ρ`.
  - `fact_deri_repaired`, `fact_deri_eventually`: derivative bounds for
    `r(u, v) = ρ(log u - log v + c)`.
-/

public section

open Filter Topology MeasureTheory Set Finset Real Polynomial
open scoped BigOperators Nat ContDiff

namespace Papers.arxiv_2504_10904

/-! ### 1. Multidimensional Taylor's Theorem (`thm:taylor`) -/

/-- Counterexample showing that the literal vector-valued Lagrange remainder statement
(`preliminary.tex:15-22`, stated for `f : ℝ^n → ℝ^n`) fails for `n = 2`, `d = 0`:
for `f(x₀, x₁) = (cos x₀, sin x₀)`, `x = (0, 0)`, `y = (2π, 0)`, we have `f(y) = f(x)`
whereas `∂₀ f(z) · (2π) = (-2π sin z₀, 2π cos z₀) ≠ 0` for every `z`. -/
theorem taylor_vector_counterexample :
    ∃ (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x y : Fin 2 → ℝ),
      ContDiff ℝ 1 f ∧
      ¬ ∃ c ∈ Set.Ioo (0 : ℝ) 1,
        let z := fun i ↦ c * x i + (1 - c) * y i
        f y = f x + fun k ↦
          ∑ j : Fin 2, deriv (fun t ↦ f (Function.update z j t) k) (z j) * (y j - x j) := by
  refine ⟨fun u k ↦ if k = 0 then Real.cos (u 0) else Real.sin (u 0),
    0, fun j ↦ if j = 0 then 2 * Real.pi else 0, ?_, ?_⟩
  · refine contDiff_pi.mpr fun k ↦ ?_
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte]
      exact Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2))
    · simp only [hk, ↓reduceIte]
      exact Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2))
  · rintro ⟨c, -, h⟩
    have h0 := congr_fun h 0
    have h1 := congr_fun h 1
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.zero_apply, ↓reduceIte,
      Fin.isValue, one_ne_zero, sub_zero, mul_zero, add_zero, zero_add, Real.cos_two_pi,
      Real.cos_zero, Real.sin_two_pi, Real.sin_zero, Function.update_self] at h0 h1
    have hd0 : deriv (fun t ↦ Real.cos t) ((1 - c) * (2 * Real.pi)) =
        -Real.sin ((1 - c) * (2 * Real.pi)) :=
      (Real.hasDerivAt_cos _).deriv
    have hd1 : deriv (fun t ↦ Real.sin t) ((1 - c) * (2 * Real.pi)) =
        Real.cos ((1 - c) * (2 * Real.pi)) :=
      (Real.hasDerivAt_sin _).deriv
    rw [hd0] at h0
    rw [hd1] at h1
    have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hsin : Real.sin ((1 - c) * (2 * Real.pi)) = 0 := by
      have : -Real.sin ((1 - c) * (2 * Real.pi)) * (2 * Real.pi) = 0 := by linarith
      rcases mul_eq_zero.mp this with hs | hp
      · linarith
      · exact absurd hp hpi
    have hcos : Real.cos ((1 - c) * (2 * Real.pi)) = 0 := by
      have : Real.cos ((1 - c) * (2 * Real.pi)) * (2 * Real.pi) = 0 := by linarith
      rcases mul_eq_zero.mp this with hc | hp
      · exact hc
      · exact absurd hp hpi
    have hsq := Real.sin_sq_add_cos_sq ((1 - c) * (2 * Real.pi))
    rw [hsin, hcos] at hsq
    norm_num at hsq

/-- Coordinate partial derivative `∂_i f` of a scalar function `f : (Fin n → ℝ) → ℝ`. -/
noncomputable def partialDerivCoord {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  deriv (fun t ↦ f (Function.update x i t)) (x i)

/-- Multi-index partial derivative `∂^α f` of a scalar function `f : (Fin n → ℝ) → ℝ`. -/
noncomputable def partialDeriv {n : ℕ} (α : Fin n → ℕ) (f : (Fin n → ℝ) → ℝ) :
    (Fin n → ℝ) → ℝ :=
  (List.finRange n).foldl (fun g i ↦ (partialDerivCoord i)^[α i] g) f

/-- Canonical tuple of `|α|` basis vectors containing `e_i` with multiplicity `α i`. -/
noncomputable def multiIndexBasisVecs {n : ℕ} (α : Fin n → ℕ) :
    Fin (multiNorm α) → (Fin n → ℝ) :=
  fun k ↦ Pi.single ((Finset.univ.sigma fun i : Fin n ↦ Finset.range (α i)).equivFin.symm
    (k.cast (by
      simp only [Finset.card_sigma, Finset.card_range, multiNorm_eq_sum]))).1.1 1

/-- Scalar multidimensional Taylor's theorem with Lagrange remainder (`thm:taylor`,
`preliminary.tex:15-22`, scalar codomain `ℝ`): expressed via `iteratedFDeriv` along the segment
from `x` to `y`. -/
theorem multidim_taylor_fderiv {n : ℕ} (d : ℕ) {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ (d + 1) f) (x y : Fin n → ℝ) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      let z : Fin n → ℝ := fun i ↦ (1 - c) * x i + c * y i
      f y =
        ∑ k ∈ Finset.range (d + 1),
          (k ! : ℝ)⁻¹ * iteratedFDeriv ℝ k f x (fun _ ↦ y - x) +
        ((d + 1)! : ℝ)⁻¹ * iteratedFDeriv ℝ (d + 1) f z (fun _ ↦ y - x) := by
  let γ : ℝ → (Fin n → ℝ) := fun t ↦ x + t • (y - x)
  have hγ_diff : ContDiff ℝ (d + 1) γ :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hcomp : ContDiff ℝ (d + 1) (f ∘ γ) := hf.comp hγ_diff
  have hiter : ∀ k ≤ d + 1, ∀ t : ℝ,
      iteratedDeriv k (f ∘ γ) t = iteratedFDeriv ℝ k f (γ t) (fun _ ↦ y - x) := by
    intro k hk t
    induction k generalizing t with
    | zero =>
      simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
    | succ k ih =>
      rw [iteratedDeriv_succ]
      have hfun : iteratedDeriv k (f ∘ γ) =
          fun s ↦ iteratedFDeriv ℝ k f (γ s) (fun _ ↦ y - x) := by
        ext s; exact ih (Nat.le_of_succ_le hk) s
      rw [hfun]
      have hderiv_f : HasFDerivAt (iteratedFDeriv ℝ k f)
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ Fin n → ℝ) ℝ
            (iteratedFDeriv ℝ (k + 1) f (γ t))) (γ t) := by
        have hd :=
          (hf.differentiable_iteratedFDeriv (m := k) (by exact_mod_cast hk) (γ t)).hasFDerivAt
        convert hd using 1
        rw [iteratedFDeriv_succ_eq_comp_left]
        simp
      have hγ' : HasDerivAt γ (y - x) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ s • (y - x)) ((1 : ℝ) • (y - x)) t :=
          (hasDerivAt_id t).smul_const (y - x)
        simpa [γ] using h1.const_add x
      have hcomp_deriv : HasDerivAt (fun s ↦ iteratedFDeriv ℝ k f (γ s))
          ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ Fin n → ℝ) ℝ
            (iteratedFDeriv ℝ (k + 1) f (γ t))) (y - x)) t :=
        hderiv_f.comp_hasDerivAt t hγ'
      have heval : HasDerivAt (fun s ↦ iteratedFDeriv ℝ k f (γ s) (fun _ ↦ y - x))
          (((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ Fin n → ℝ) ℝ
            (iteratedFDeriv ℝ (k + 1) f (γ t))) (y - x)) (fun _ ↦ y - x)) t := by
        let ev : ((Fin n → ℝ) [×k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
          ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ Fin n → ℝ) ℝ (fun _ ↦ y - x)
        exact ev.hasFDerivAt.comp_hasDerivAt t hcomp_deriv
      rw [heval.deriv, continuousMultilinearCurryLeftEquiv_apply]
      congr 1
      ext i
      exact Fin.cases rfl (fun _ ↦ rfl) i
  have hlag := taylor_mean_remainder_lagrange_iteratedDeriv (f := f ∘ γ) (x := 1) (x₀ := 0)
    (n := d) zero_ne_one hcomp.contDiffOn
  rcases hlag with ⟨c, hc, hrem⟩
  rw [Set.uIoo_of_le zero_le_one] at hc
  refine ⟨c, hc, ?_⟩
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ1 : γ 1 = y := by simp [γ]
  have hγc : γ c = fun i ↦ (1 - c) * x i + c * y i := by
    ext i; simp only [γ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have htay : taylorWithinEval (f ∘ γ) d (uIcc 0 1) 0 1 =
      ∑ k ∈ Finset.range (d + 1), (k ! : ℝ)⁻¹ * iteratedFDeriv ℝ k f x (fun _ ↦ y - x) := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [sub_zero, one_pow, mul_one, smul_eq_mul]
    have hEq : iteratedDerivWithin k (f ∘ γ) (uIcc 0 1) 0 = iteratedDeriv k (f ∘ γ) 0 := by
      have huniq : UniqueDiffOn ℝ (uIcc (0 : ℝ) 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        exact uniqueDiffOn_Icc zero_lt_one
      have hck : ContDiffAt ℝ k (f ∘ γ) 0 :=
        (hcomp.of_le (by exact_mod_cast Nat.le_succ_of_le hkle)).contDiffAt
      exact iteratedDerivWithin_eq_iteratedDeriv huniq hck Set.left_mem_uIcc
    rw [hEq, hiter k (Nat.le_succ_of_le hkle) 0, hγ0]
  rw [Function.comp_apply, hγ1, htay, hiter (d + 1) le_rfl c, hγc] at hrem
  simp only [sub_zero, one_pow, mul_one] at hrem
  have : f y = (∑ k ∈ Finset.range (d + 1),
      (k ! : ℝ)⁻¹ * iteratedFDeriv ℝ k f x (fun _ ↦ y - x)) +
      iteratedFDeriv ℝ (d + 1) f (fun i ↦ (1 - c) * x i + c * y i) (fun _ ↦ y - x) /
        ((d + 1)! : ℝ) := by linarith
  rw [this, div_eq_inv_mul]

/-! ### 2. The Bump Function `Ψ` and Fact 2.2 (`fact:deri1`) -/

/-- The canonical `C^∞` bump function `Ψ(x) = exp(1 / (x² - 1))` for `|x| < 1` and `0` for
`|x| ≥ 1` (`preliminary.tex:28-31`). -/
@[expose] noncomputable def bumpPsi (x : ℝ) : ℝ :=
  expNegInvGlue (1 - x ^ 2)

theorem bumpPsi_eq_of_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    bumpPsi x = Real.exp (1 / (x ^ 2 - 1)) := by
  have hpos : 0 < 1 - x ^ 2 := by
    have : x ^ 2 < 1 := by nlinarith [abs_lt.mp hx]
    linarith
  have hneg : x ^ 2 - 1 ≠ 0 := by linarith
  simp only [bumpPsi, expNegInvGlue, not_le.mpr hpos, ↓reduceIte]
  congr 1
  field_simp [ne_of_gt hpos, hneg]
  ring

theorem bumpPsi_eq_zero_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) :
    bumpPsi x = 0 := by
  have hle : 1 - x ^ 2 ≤ 0 := by
    have hsq : 1 ≤ x ^ 2 := by
      rw [← sq_abs]
      nlinarith
    linarith
  simp [bumpPsi, expNegInvGlue.zero_of_nonpos hle]

theorem bumpPsi_nonneg (x : ℝ) : 0 ≤ bumpPsi x :=
  expNegInvGlue.nonneg _

theorem bumpPsi_le_exp_neg_one (x : ℝ) : bumpPsi x ≤ Real.exp (-1) := by
  by_cases hx : |x| < 1
  · rw [bumpPsi_eq_of_abs_lt_one hx]
    apply Real.exp_le_exp.mpr
    have hpos : 0 < 1 - x ^ 2 := by nlinarith [abs_lt.mp hx]
    have hneg : x ^ 2 - 1 ≠ 0 := by linarith
    have hle1 : 1 - x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
    have hinv : 1 ≤ (1 - x ^ 2)⁻¹ := one_le_inv₀ hpos |>.mpr hle1
    have heq : 1 / (x ^ 2 - 1) = -(1 - x ^ 2)⁻¹ := by
      field_simp [ne_of_gt hpos, hneg]; ring
    linarith
  · rw [bumpPsi_eq_zero_of_one_le_abs (not_lt.mp hx)]
    exact (Real.exp_pos _).le

theorem contDiff_bumpPsi {m : ℕ∞} : ContDiff ℝ m bumpPsi :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

/-- Polynomial sequence `P_t` satisfying `Ψ^(t)(x) = P_t(x) / (1 - x²)^(2t) · Ψ(x)` on `(-1, 1)`
(`app.tex:15`). -/
noncomputable def bumpPoly : ℕ → ℝ[X]
  | 0 => 1
  | t + 1 =>
    (1 - X ^ 2) ^ 2 * derivative (bumpPoly t) +
      (C (4 * (t : ℝ)) * X * (1 - X ^ 2) - C 2 * X) * bumpPoly t

theorem natDegree_bumpPoly_le (t : ℕ) : (bumpPoly t).natDegree ≤ 3 * t := by
  induction t with
  | zero => simp [bumpPoly]
  | succ t ih =>
    simp only [bumpPoly]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · by_cases h0 : t = 0
      · subst h0
        simp [bumpPoly]
      · refine (Polynomial.natDegree_mul_le).trans ?_
        have h1 : ((1 - X ^ 2 : ℝ[X]) ^ 2).natDegree ≤ 4 := by
          refine (Polynomial.natDegree_pow_le).trans ?_
          have hsub : (1 - X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
            (Polynomial.natDegree_sub_le _ _).trans (by simp)
          omega
        have h2 : (derivative (bumpPoly t)).natDegree ≤ 3 * t - 1 :=
          (Polynomial.natDegree_derivative_le _).trans (Nat.sub_le_sub_right ih 1)
        omega
    · refine (Polynomial.natDegree_mul_le).trans ?_
      have h3 : (C (4 * (t : ℝ)) * X * (1 - X ^ 2) - C 2 * X : ℝ[X]).natDegree ≤ 3 := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · refine (Polynomial.natDegree_mul_le).trans ?_
          have ha : (C (4 * (t : ℝ)) * X : ℝ[X]).natDegree ≤ 1 :=
            (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
          have hb : (1 - X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
            (Polynomial.natDegree_sub_le _ _).trans (by simp)
          omega
        · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      omega

/-- Sum of absolute values of coefficients of a real polynomial (`app.tex:26`). -/
noncomputable def polyL1Norm (P : ℝ[X]) : ℝ :=
  ∑ i ∈ P.support, |P.coeff i|

private theorem polyL1Norm_eq_sum_range (P : ℝ[X]) {N : ℕ} (hN : P.natDegree < N) :
    polyL1Norm P = ∑ i ∈ Finset.range N, |P.coeff i| := by
  unfold polyL1Norm
  refine Finset.sum_subset (fun i hi ↦ ?_) (fun i _ hi ↦ ?_)
  · exact Finset.mem_range.mpr (lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp i hi) hN)
  · simp [Polynomial.notMem_support_iff.mp hi]

private theorem polyL1Norm_nonneg (P : ℝ[X]) : 0 ≤ polyL1Norm P :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private theorem abs_eval_le_polyL1Norm (P : ℝ[X]) {x : ℝ} (hx : |x| ≤ 1) :
    |P.eval x| ≤ polyL1Norm P := by
  rw [Polynomial.eval_eq_sum, polyL1Norm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)

private theorem polyL1Norm_add_le (P Q : ℝ[X]) :
    polyL1Norm (P + Q) ≤ polyL1Norm P + polyL1Norm Q := by
  let N := max P.natDegree Q.natDegree + 1
  have hP : P.natDegree < N := by omega
  have hQ : Q.natDegree < N := by omega
  have hPQ : (P + Q).natDegree < N :=
    lt_of_le_of_lt (Polynomial.natDegree_add_le P Q) (by omega)
  rw [polyL1Norm_eq_sum_range (P + Q) hPQ, polyL1Norm_eq_sum_range P hP,
    polyL1Norm_eq_sum_range Q hQ, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Polynomial.coeff_add]
  exact abs_add_le _ _

private theorem polyL1Norm_sub_le (P Q : ℝ[X]) :
    polyL1Norm (P - Q) ≤ polyL1Norm P + polyL1Norm Q := by
  have hneg : polyL1Norm (-Q) = polyL1Norm Q := by
    unfold polyL1Norm
    rw [Polynomial.support_neg]
    refine Finset.sum_congr rfl fun i _ ↦ by simp
  rw [sub_eq_add_neg, ← hneg]
  exact polyL1Norm_add_le P (-Q)

private theorem polyL1Norm_C_mul (c : ℝ) (P : ℝ[X]) :
    polyL1Norm (C c * P) = |c| * polyL1Norm P := by
  by_cases hc : c = 0
  · subst hc; simp [polyL1Norm]
  · let N := P.natDegree + 1
    have hP : P.natDegree < N := Nat.lt_succ_self _
    have hCP : (C c * P).natDegree < N :=
      lt_of_le_of_lt (Polynomial.natDegree_C_mul_le c P) hP
    rw [polyL1Norm_eq_sum_range (C c * P) hCP, polyL1Norm_eq_sum_range P hP, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [Polynomial.coeff_C_mul, abs_mul]

private theorem polyL1Norm_X_pow_mul (k : ℕ) (P : ℝ[X]) :
    polyL1Norm (X ^ k * P) = polyL1Norm P := by
  let N := P.natDegree + k + 1
  have hP : P.natDegree < N := by omega
  have hXP : (X ^ k * P).natDegree < N :=
    lt_of_le_of_lt (Polynomial.natDegree_mul_le) (by simp; omega)
  rw [polyL1Norm_eq_sum_range (X ^ k * P) hXP,
    polyL1Norm_eq_sum_range P (Nat.lt_succ_self _)]
  rw [show N = k + (P.natDegree + 1) by omega, Finset.sum_range_add]
  have hlow : ∑ i ∈ Finset.range k, |(X ^ k * P).coeff i| = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Polynomial.coeff_X_pow_mul']
    simp [not_le.mpr (Finset.mem_range.mp hi)]
  rw [hlow, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.coeff_X_pow_mul']
  simp

private theorem polyL1Norm_derivative_le (P : ℝ[X]) :
    polyL1Norm (derivative P) ≤ (P.natDegree : ℝ) * polyL1Norm P := by
  let N := P.natDegree + 1
  have hP : P.natDegree < N := Nat.lt_succ_self _
  have hdP : (derivative P).natDegree < N :=
    lt_of_le_of_lt (Polynomial.natDegree_derivative_le P) (by omega)
  rw [polyL1Norm_eq_sum_range (derivative P) hdP, polyL1Norm_eq_sum_range P hP, Finset.mul_sum]
  have hshift : ∑ i ∈ Finset.range N, |(derivative P).coeff i| ≤
      ∑ i ∈ Finset.range N, (P.natDegree : ℝ) * |P.coeff i| := by
    have h1 : ∑ i ∈ Finset.range (P.natDegree + 1), |(derivative P).coeff i| =
        ∑ i ∈ Finset.range P.natDegree, |(derivative P).coeff i| := by
      rw [Finset.sum_range_succ]
      have hz : (derivative P).coeff P.natDegree = 0 := by
        rw [Polynomial.coeff_derivative]
        have hgt : P.natDegree < P.natDegree + 1 := Nat.lt_succ_self _
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      simp [hz]
    rw [h1, Finset.sum_range_succ']
    have h0 : 0 ≤ (P.natDegree : ℝ) * |P.coeff 0| := mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
    have h2 : ∑ i ∈ Finset.range P.natDegree, |(derivative P).coeff i| ≤
        ∑ i ∈ Finset.range P.natDegree, (P.natDegree : ℝ) * |P.coeff (i + 1)| := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Polynomial.coeff_derivative, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (i : ℝ) + 1), mul_comm]
      have hle : ((i : ℝ) + 1) ≤ (P.natDegree : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
      exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    linarith
  exact hshift

theorem polyL1Norm_bumpPoly_le (t : ℕ) :
    polyL1Norm (bumpPoly t) ≤ (20 : ℝ) ^ t * (t ! : ℝ) := by
  induction t with
  | zero =>
    simp only [bumpPoly, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
    rw [polyL1Norm_eq_sum_range (1 : ℝ[X]) (by simp : (1 : ℝ[X]).natDegree < 1)]
    simp
  | succ t ih =>
    simp only [bumpPoly]
    have hA : polyL1Norm ((1 - X ^ 2) ^ 2 * derivative (bumpPoly t)) ≤
        4 * polyL1Norm (derivative (bumpPoly t)) := by
      have hexp : (1 - X ^ 2 : ℝ[X]) ^ 2 * derivative (bumpPoly t) =
          derivative (bumpPoly t) - C 2 * (X ^ 2 * derivative (bumpPoly t)) +
            X ^ 4 * derivative (bumpPoly t) := by
        rw [show (C (2 : ℝ) : ℝ[X]) = 2 from map_ofNat C 2]; ring
      rw [hexp]
      calc polyL1Norm (derivative (bumpPoly t) - C 2 * (X ^ 2 * derivative (bumpPoly t)) +
            X ^ 4 * derivative (bumpPoly t))
          ≤ polyL1Norm (derivative (bumpPoly t) - C 2 * (X ^ 2 * derivative (bumpPoly t))) +
              polyL1Norm (X ^ 4 * derivative (bumpPoly t)) := polyL1Norm_add_le _ _
        _ ≤ (polyL1Norm (derivative (bumpPoly t)) +
              polyL1Norm (C 2 * (X ^ 2 * derivative (bumpPoly t)))) +
              polyL1Norm (derivative (bumpPoly t)) := by
            rw [polyL1Norm_X_pow_mul 4]
            exact add_le_add (polyL1Norm_sub_le _ _) le_rfl
        _ = 4 * polyL1Norm (derivative (bumpPoly t)) := by
            rw [polyL1Norm_C_mul, polyL1Norm_X_pow_mul 2]
            norm_num; ring
    have hB : polyL1Norm ((C (4 * (t : ℝ)) * X * (1 - X ^ 2) - C 2 * X) * bumpPoly t) ≤
        8 * ((t + 1 : ℕ) : ℝ) * polyL1Norm (bumpPoly t) := by
      have hexp : (C (4 * (t : ℝ)) * X * (1 - X ^ 2) - C 2 * X) * bumpPoly t =
          C (4 * (t : ℝ)) * (X ^ 1 * bumpPoly t) -
            C (4 * (t : ℝ)) * (X ^ 3 * bumpPoly t) -
            C 2 * (X ^ 1 * bumpPoly t) := by ring
      rw [hexp]
      have h1 := polyL1Norm_sub_le
        (C (4 * (t : ℝ)) * (X ^ 1 * bumpPoly t) - C (4 * (t : ℝ)) * (X ^ 3 * bumpPoly t))
        (C 2 * (X ^ 1 * bumpPoly t))
      have h2 := polyL1Norm_sub_le
        (C (4 * (t : ℝ)) * (X ^ 1 * bumpPoly t)) (C (4 * (t : ℝ)) * (X ^ 3 * bumpPoly t))
      have h3 : polyL1Norm (C (4 * (t : ℝ)) * (X ^ 1 * bumpPoly t)) =
          4 * (t : ℝ) * polyL1Norm (bumpPoly t) := by
        rw [polyL1Norm_C_mul, polyL1Norm_X_pow_mul 1, abs_of_nonneg (by positivity)]
      have h4 : polyL1Norm (C (4 * (t : ℝ)) * (X ^ 3 * bumpPoly t)) =
          4 * (t : ℝ) * polyL1Norm (bumpPoly t) := by
        rw [polyL1Norm_C_mul, polyL1Norm_X_pow_mul 3, abs_of_nonneg (by positivity)]
      have h5 : polyL1Norm (C (2 : ℝ) * (X ^ 1 * bumpPoly t)) =
          2 * polyL1Norm (bumpPoly t) := by
        rw [polyL1Norm_C_mul, polyL1Norm_X_pow_mul 1, abs_of_nonneg (by norm_num)]
      have hnn := polyL1Norm_nonneg (bumpPoly t)
      push_cast
      linarith
    have hD : polyL1Norm (derivative (bumpPoly t)) ≤
        3 * ((t + 1 : ℕ) : ℝ) * polyL1Norm (bumpPoly t) := by
      refine (polyL1Norm_derivative_le _).trans ?_
      have hdeg : ((bumpPoly t).natDegree : ℝ) ≤ 3 * ((t + 1 : ℕ) : ℝ) := by
        have := natDegree_bumpPoly_le t
        push_cast
        exact_mod_cast (by omega : (bumpPoly t).natDegree ≤ 3 * (t + 1))
      exact mul_le_mul_of_nonneg_right hdeg (polyL1Norm_nonneg _)
    calc polyL1Norm ((1 - X ^ 2) ^ 2 * derivative (bumpPoly t) +
            (C (4 * (t : ℝ)) * X * (1 - X ^ 2) - C 2 * X) * bumpPoly t)
        ≤ polyL1Norm ((1 - X ^ 2) ^ 2 * derivative (bumpPoly t)) +
            polyL1Norm ((C (4 * (t : ℝ)) * X * (1 - X ^ 2) - C 2 * X) * bumpPoly t) :=
          polyL1Norm_add_le _ _
      _ ≤ 4 * (3 * ((t + 1 : ℕ) : ℝ) * polyL1Norm (bumpPoly t)) +
            8 * ((t + 1 : ℕ) : ℝ) * polyL1Norm (bumpPoly t) := by linarith
      _ = 20 * ((t + 1 : ℕ) : ℝ) * polyL1Norm (bumpPoly t) := by ring
      _ ≤ 20 * ((t + 1 : ℕ) : ℝ) * ((20 : ℝ) ^ t * (t ! : ℝ)) := by
          exact mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (20 : ℝ) ^ (t + 1) * ((t + 1)! : ℝ) := by
          rw [pow_succ, Nat.factorial_succ]; push_cast; ring

theorem iteratedDeriv_bumpPsi_of_abs_lt_one (t : ℕ) {x : ℝ} (hx : |x| < 1) :
    iteratedDeriv t bumpPsi x =
      (bumpPoly t).eval x / (1 - x ^ 2) ^ (2 * t) * bumpPsi x := by
  induction t generalizing x with
  | zero => simp [bumpPoly]
  | succ t ih =>
    rw [iteratedDeriv_succ]
    have hopen : IsOpen {y : ℝ | |y| < 1} := isOpen_lt continuous_abs continuous_const
    have heq : EqOn (iteratedDeriv t bumpPsi)
        (fun y ↦ (bumpPoly t).eval y / (1 - y ^ 2) ^ (2 * t) * bumpPsi y)
        {y : ℝ | |y| < 1} := fun y hy ↦ ih hy
    have hnhds : iteratedDeriv t bumpPsi =ᶠ[𝓝 x]
        fun y ↦ (bumpPoly t).eval y / (1 - y ^ 2) ^ (2 * t) * bumpPsi y :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hx) heq
    rw [hnhds.deriv_eq]
    have hpos : 0 < 1 - x ^ 2 := by nlinarith [abs_lt.mp hx]
    have hne : 1 - x ^ 2 ≠ 0 := ne_of_gt hpos
    have hne2 : (1 - x ^ 2) ^ (2 * t) ≠ 0 := pow_ne_zero _ hne
    have hpsi_eq : bumpPsi =ᶠ[𝓝 x] fun y ↦ Real.exp (1 / (y ^ 2 - 1)) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hx) fun y hy ↦ bumpPsi_eq_of_abs_lt_one hy
    have hd_psi : HasDerivAt bumpPsi ((-2 * x) / (1 - x ^ 2) ^ 2 * bumpPsi x) x := by
      rw [bumpPsi_eq_of_abs_lt_one hx]
      have harg : HasDerivAt (fun y : ℝ ↦ 1 / (y ^ 2 - 1)) (-2 * x / (1 - x ^ 2) ^ 2) x := by
        have hden : HasDerivAt (fun y : ℝ ↦ y ^ 2 - 1) (2 * x) x := by
          simpa using ((hasDerivAt_pow 2 x).sub_const 1)
        have hden_ne : x ^ 2 - 1 ≠ 0 := by linarith
        have hinv := hden.inv hden_ne
        convert hinv using 1
        · ext y; simp [one_div]
        · field_simp [hne, hden_ne]; ring
      rw [mul_comm]
      exact (harg.exp).congr_of_eventuallyEq hpsi_eq
    have hd_poly : HasDerivAt (fun y ↦ (bumpPoly t).eval y) ((derivative (bumpPoly t)).eval x) x :=
      (bumpPoly t).hasDerivAt x
    have hd_den : HasDerivAt (fun y ↦ (1 - y ^ 2) ^ (2 * t))
        ((2 * t : ℕ) * (1 - x ^ 2) ^ (2 * t - 1) * (-2 * x)) x := by
      have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * x) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_pow 2 x)
      simpa [mul_assoc] using hsub.fun_pow (2 * t)
    have hd_quot := hd_poly.fun_div hd_den hne2
    have hd_all := hd_quot.fun_mul hd_psi
    rw [hd_all.deriv]
    simp only [bumpPoly, eval_add, eval_mul, eval_sub, eval_pow, eval_one, eval_X, eval_C]
    cases t with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero, pow_zero, div_one, Nat.zero_sub]
      field_simp [hne]
      ring
    | succ t =>
      have hpow : (1 - x ^ 2) ^ (2 * (t + 1)) = (1 - x ^ 2) * (1 - x ^ 2) ^ (2 * (t + 1) - 1) := by
        rw [← pow_succ', show 2 * (t + 1) - 1 + 1 = 2 * (t + 1) by omega]
      have hpow3 : (1 - x ^ 2) ^ (2 * (t + 1 + 1)) =
          (1 - x ^ 2) ^ 2 * (1 - x ^ 2) ^ (2 * (t + 1)) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow3]
      push_cast
      have hpow' : (1 - x ^ 2) ^ (2 * (t + 1) - 1) =
          (1 - x ^ 2) ^ (2 * (t + 1)) / (1 - x ^ 2) := by
        rw [hpow, mul_div_cancel_left₀ _ hne]
      rw [hpow']
      field_simp [hne, hne2]
      ring

theorem iteratedDeriv_bumpPsi_of_one_le_abs (t : ℕ) {x : ℝ} (hx : 1 ≤ |x|) :
    iteratedDeriv t bumpPsi x = 0 := by
  have hcont : Continuous (iteratedDeriv t bumpPsi) :=
    (contDiff_bumpPsi (m := (t : ℕ))).continuous_iteratedDeriv t le_rfl
  have hgt : ∀ y : ℝ, 1 < |y| → iteratedDeriv t bumpPsi y = 0 := by
    intro y hy
    have hopen : IsOpen {z : ℝ | 1 < |z|} := isOpen_lt continuous_const continuous_abs
    have hzero : bumpPsi =ᶠ[𝓝 y] 0 :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hy) fun z hz ↦
        bumpPsi_eq_zero_of_one_le_abs (le_of_lt hz)
    rw [hzero.iteratedDeriv_eq t]
    simp [iteratedDeriv_const_zero]
  by_cases hlt : 1 < |x|
  · exact hgt x hlt
  · have heq : |x| = 1 := le_antisymm (not_lt.mp hlt) hx
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp heq with rfl | rfl
    · have htend : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
      have hval : Tendsto (fun n : ℕ ↦ iteratedDeriv t bumpPsi (1 + ((n : ℝ) + 1)⁻¹))
          atTop (𝓝 (iteratedDeriv t bumpPsi 1)) :=
        hcont.continuousAt.tendsto.comp htend
      have h0 : ∀ n : ℕ, iteratedDeriv t bumpPsi (1 + ((n : ℝ) + 1)⁻¹) = 0 := by
        intro n
        apply hgt
        have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        rw [abs_of_pos (by linarith)]
        linarith
      simp_rw [h0] at hval
      exact tendsto_nhds_unique hval tendsto_const_nhds
    · have htend : Tendsto (fun n : ℕ ↦ -(1 : ℝ) - ((n : ℝ) + 1)⁻¹) atTop (𝓝 (-1)) := by
        simpa using (tendsto_const_nhds (x := (-1 : ℝ))).sub
          (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
      have hval : Tendsto (fun n : ℕ ↦ iteratedDeriv t bumpPsi (-1 - ((n : ℝ) + 1)⁻¹))
          atTop (𝓝 (iteratedDeriv t bumpPsi (-1))) :=
        hcont.continuousAt.tendsto.comp htend
      have h0 : ∀ n : ℕ, iteratedDeriv t bumpPsi (-1 - ((n : ℝ) + 1)⁻¹) = 0 := by
        intro n
        apply hgt
        have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        rw [abs_of_neg (by linarith)]
        linarith
      simp_rw [h0] at hval
      exact tendsto_nhds_unique hval tendsto_const_nhds

private theorem pow_mul_exp_neg_le {u : ℝ} (hu : 0 ≤ u) (m : ℕ) :
    u ^ m * Real.exp (-u) ≤ ((m : ℝ) / Real.exp 1) ^ m := by
  cases m with
  | zero =>
    simp only [pow_zero, one_mul]
    exact Real.exp_le_one_iff.mpr (by linarith)
  | succ m =>
    have hm : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have hlog : Real.exp (u / (m + 1 : ℕ) - 1) ≥ u / (m + 1 : ℕ) := by
      have := Real.add_one_le_exp (u / (m + 1 : ℕ) - 1)
      linarith
    have hpow := pow_le_pow_left₀ (by positivity) hlog (m + 1)
    rw [← Real.exp_nat_mul] at hpow
    have hexp_eq : ((m + 1 : ℕ) : ℝ) * (u / (m + 1 : ℕ) - 1) = u - ((m + 1 : ℕ) : ℝ) * 1 := by
      field_simp [ne_of_gt hm]
    rw [hexp_eq, Real.exp_sub, Real.exp_nat_mul] at hpow
    have hpos_exp : 0 < Real.exp u := Real.exp_pos u
    have hpos_e : 0 < Real.exp 1 ^ (m + 1) := pow_pos (Real.exp_pos 1) _
    rw [div_pow] at hpow
    rw [div_pow, Real.exp_neg]
    have h1 : u ^ (m + 1) * (Real.exp u)⁻¹ ≤
        ((m + 1 : ℕ) : ℝ) ^ (m + 1) / Real.exp 1 ^ (m + 1) := by
      rw [le_div_iff₀ hpos_e]
      have h2 : u ^ (m + 1) * Real.exp 1 ^ (m + 1) ≤
          ((m + 1 : ℕ) : ℝ) ^ (m + 1) * Real.exp u := by
        have h3 := (div_le_div_iff₀ (pow_pos hm _) hpos_e).mp hpow
        linarith
      calc u ^ (m + 1) * (Real.exp u)⁻¹ * Real.exp 1 ^ (m + 1)
          = (u ^ (m + 1) * Real.exp 1 ^ (m + 1)) * (Real.exp u)⁻¹ := by ring
        _ ≤ (((m + 1 : ℕ) : ℝ) ^ (m + 1) * Real.exp u) * (Real.exp u)⁻¹ :=
            mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hpos_exp.le)
        _ = ((m + 1 : ℕ) : ℝ) ^ (m + 1) := by field_simp [ne_of_gt hpos_exp]
    exact h1

/-- Explicit derivative bound for `Ψ` from Appendix A (`app.tex:39`):
`|Ψ^(t)(x)| ≤ (2t / e)^(2t) · 20^t · t!`. -/
theorem fact_deri1_explicit (t : ℕ) (x : ℝ) :
    |iteratedDeriv t bumpPsi x| ≤
      (2 * (t : ℝ) / Real.exp 1) ^ (2 * t) * (20 : ℝ) ^ t * (t ! : ℝ) := by
  by_cases hx : |x| < 1
  · rw [iteratedDeriv_bumpPsi_of_abs_lt_one t hx, abs_mul, abs_div,
      abs_of_nonneg (bumpPsi_nonneg x)]
    have hpos : 0 < 1 - x ^ 2 := by nlinarith [abs_lt.mp hx]
    rw [abs_of_pos (pow_pos hpos _)]
    have hP : |(bumpPoly t).eval x| ≤ (20 : ℝ) ^ t * (t ! : ℝ) :=
      (abs_eval_le_polyL1Norm (bumpPoly t) (le_of_lt hx)).trans (polyL1Norm_bumpPoly_le t)
    have hE : bumpPsi x / (1 - x ^ 2) ^ (2 * t) ≤ (2 * (t : ℝ) / Real.exp 1) ^ (2 * t) := by
      rw [bumpPsi_eq_of_abs_lt_one hx]
      have hneg : x ^ 2 - 1 ≠ 0 := by linarith
      have harg : 1 / (x ^ 2 - 1) = -((1 - x ^ 2)⁻¹) := by
        field_simp [ne_of_gt hpos, hneg]; ring
      have heq : Real.exp (1 / (x ^ 2 - 1)) / (1 - x ^ 2) ^ (2 * t) =
          ((1 - x ^ 2)⁻¹) ^ (2 * t) * Real.exp (-((1 - x ^ 2)⁻¹)) := by
        rw [harg, inv_pow, div_eq_inv_mul, mul_comm]
      rw [heq]
      simpa [Nat.cast_mul, Nat.cast_ofNat] using pow_mul_exp_neg_le (inv_nonneg.mpr hpos.le) (2 * t)
    calc |(bumpPoly t).eval x| / (1 - x ^ 2) ^ (2 * t) * bumpPsi x
        = |(bumpPoly t).eval x| * (bumpPsi x / (1 - x ^ 2) ^ (2 * t)) := by ring
      _ ≤ ((20 : ℝ) ^ t * (t ! : ℝ)) * (2 * (t : ℝ) / Real.exp 1) ^ (2 * t) :=
          mul_le_mul hP hE (div_nonneg (bumpPsi_nonneg x) (pow_nonneg hpos.le _)) (by positivity)
      _ = (2 * (t : ℝ) / Real.exp 1) ^ (2 * t) * (20 : ℝ) ^ t * (t ! : ℝ) := by ring
  · rw [iteratedDeriv_bumpPsi_of_one_le_abs t (not_lt.mp hx), abs_zero]
    positivity

/-- Simple exponential-power corollary of `fact_deri1_explicit`:
`|Ψ^(t)(x)| ≤ 80^t · t^(3t)` for all `t ∈ ℕ` and `x ∈ ℝ`. -/
theorem fact_deri1_simple (t : ℕ) (x : ℝ) :
    |iteratedDeriv t bumpPsi x| ≤ (80 : ℝ) ^ t * ((t : ℝ) ^ t) ^ 3 := by
  refine (fact_deri1_explicit t x).trans ?_
  have hfac : (t ! : ℝ) ≤ (t : ℝ) ^ t := by
    exact_mod_cast Nat.factorial_le_pow t
  have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hdiv : 2 * (t : ℝ) / Real.exp 1 ≤ 2 * (t : ℝ) :=
    div_le_self (by positivity) he1
  have hpow : (2 * (t : ℝ) / Real.exp 1) ^ (2 * t) ≤ (2 * (t : ℝ)) ^ (2 * t) :=
    pow_le_pow_left₀ (by positivity) hdiv _
  calc (2 * (t : ℝ) / Real.exp 1) ^ (2 * t) * (20 : ℝ) ^ t * (t ! : ℝ)
      ≤ (2 * (t : ℝ)) ^ (2 * t) * (20 : ℝ) ^ t * (t : ℝ) ^ t := by
        gcongr
    _ = (80 : ℝ) ^ t * ((t : ℝ) ^ t) ^ 3 := by
        rw [mul_pow, pow_mul (2 : ℝ) 2 t, pow_mul (t : ℝ) 2 t]
        have h420 : ((2 : ℝ) ^ 2) ^ t * (20 : ℝ) ^ t = (80 : ℝ) ^ t := by
          rw [← mul_pow]; norm_num
        have ht3 : ((t : ℝ) ^ 2) ^ t * (t : ℝ) ^ t = ((t : ℝ) ^ t) ^ 3 := by
          rw [← pow_mul, mul_comm 2 t, pow_mul]; ring
        calc ((2 : ℝ) ^ 2) ^ t * ((t : ℝ) ^ 2) ^ t * (20 : ℝ) ^ t * (t : ℝ) ^ t
            = (((2 : ℝ) ^ 2) ^ t * (20 : ℝ) ^ t) * (((t : ℝ) ^ 2) ^ t * (t : ℝ) ^ t) := by ring
          _ = (80 : ℝ) ^ t * ((t : ℝ) ^ t) ^ 3 := by rw [h420, ht3]

/-- **Fact 2.2** (`fact:deri1`, `preliminary.tex:34-36`, `app.tex:4-41`):
there exists `o : ℕ → ℝ` tending to `0` such that for all `t ≥ 2` and all `x ∈ ℝ`,
`|Ψ^(t)(x)| ≤ t^((3 + o(t)) · t)`. -/
theorem fact_deri1 :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ t ≥ 2, ∀ x : ℝ, |iteratedDeriv t bumpPsi x| ≤ (t : ℝ) ^ ((3 + err t) * (t : ℝ)) := by
  refine ⟨fun t ↦ Real.log 80 / Real.log (t : ℝ), ?_, ?_⟩
  · have hlog : Tendsto (fun t : ℕ ↦ Real.log (t : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.div_atTop hlog
  · intro t ht x
    refine (fact_deri1_simple t x).trans ?_
    have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
    have ht_gt1 : (1 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 1 < t)
    have hlog_pos : 0 < Real.log (t : ℝ) := Real.log_pos ht_gt1
    have h80 : (80 : ℝ) = (t : ℝ) ^ (Real.log 80 / Real.log (t : ℝ)) := by
      rw [Real.rpow_def_of_pos ht_pos]
      have : Real.log (t : ℝ) * (Real.log 80 / Real.log (t : ℝ)) = Real.log 80 := by
        field_simp [ne_of_gt hlog_pos]
      rw [this, Real.exp_log (by norm_num : (0 : ℝ) < 80)]
    have hrhs : (80 : ℝ) ^ t * ((t : ℝ) ^ t) ^ 3 =
        (t : ℝ) ^ ((3 + Real.log 80 / Real.log (t : ℝ)) * (t : ℝ)) := by
      conv_lhs => rw [← Real.rpow_natCast (80 : ℝ) t, h80]
      rw [← Real.rpow_mul ht_pos.le, ← Real.rpow_natCast (t : ℝ) t, ← Real.rpow_natCast _ 3,
        ← Real.rpow_mul ht_pos.le, ← Real.rpow_add ht_pos]
      congr 1; ring
    exact le_of_eq hrhs

/-! ### 3. Disproof for Literal `ρ` and Repaired Smooth Transition `smoothRho` (`fact:deri2`) -/

private theorem contDiff_iteratedDeriv_infty {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k g) := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hg
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp ih).2

private theorem iteratedDeriv_iteratedDeriv (k l : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv k (iteratedDeriv l f) = iteratedDeriv (k + l) f := by
  induction k with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, Nat.succ_add, ← iteratedDeriv_succ]

private theorem iteratedDeriv_comp_affine {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (t : ℕ)
    (a b x : ℝ) :
    iteratedDeriv t (fun y ↦ g (a * y + b)) x = a ^ t * iteratedDeriv t g (a * x + b) := by
  induction t generalizing x with
  | zero => simp [iteratedDeriv_zero]
  | succ t ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv t (fun y ↦ g (a * y + b)) =
        fun y ↦ a ^ t * iteratedDeriv t g (a * y + b) := funext fun y ↦ ih y
    rw [hfun]
    have hdg : HasDerivAt (iteratedDeriv t g)
        (iteratedDeriv (t + 1) g (a * x + b)) (a * x + b) := by
      have hd :=
        ((contDiff_iteratedDeriv_infty hg t).differentiable (by simp) (a * x + b)).hasDerivAt
      simpa [iteratedDeriv_succ] using hd
    have hlin : HasDerivAt (fun y : ℝ ↦ a * y + b) a x := by
      simpa using ((hasDerivAt_id x).const_mul a).add_const b
    have hcomp := (hdg.comp x hlin).const_mul (a ^ t)
    have hd := hcomp.deriv
    dsimp only [Function.comp_apply] at hd
    rw [hd, pow_succ]
    ring

/-- Literal piecewise definition of `ρ` from `preliminary.tex:39-43` (correcting the printed
variable typo `t - 1` to `x - 1`). -/
@[expose] noncomputable def rhoLit (x : ℝ) : ℝ :=
  if 1 ≤ x then 1
  else if 0 < x then Real.exp 1 * bumpPsi (x - 1)
  else 0

/-- Disproof showing that the literal `ρ` from `preliminary.tex:39-43` is NOT twice
differentiable at `x = 1` (its right second derivative is `0` while its left second derivative
is `-2`), so `Fact 2.3` (`fact:deri2`) does not hold for `rhoLit` at `t = 2, x = 1`. -/
theorem rhoLit_not_differentiableAt_deriv_one :
    ¬ DifferentiableAt ℝ (deriv rhoLit) 1 := by
  intro hd
  have hright : deriv rhoLit =ᶠ[𝓝[>] (1 : ℝ)] 0 := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
    have hnhds : rhoLit =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hx] with y (hy : 1 < y)
      simp [rhoLit, le_of_lt hy]
    rw [hnhds.deriv_eq, deriv_const]
    rfl
  have hd_val : deriv (deriv rhoLit) 1 = 0 := by
    have h1 := hd.hasDerivAt.hasDerivWithinAt (s := Ioi 1)
    have h2 : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Ioi 1) 1 := hasDerivWithinAt_const 1 _ 0
    have h3 : HasDerivWithinAt (deriv rhoLit) 0 (Ioi 1) 1 := by
      refine h2.congr_of_eventuallyEq hright ?_
      -- First check `deriv rhoLit 1 = 0`:
      have hleft_d : HasDerivWithinAt rhoLit 0 (Iio 1) 1 := by
        have hpsi : HasDerivAt (fun y ↦ Real.exp 1 * bumpPsi (y - 1)) 0 1 := by
          have h1' : HasDerivAt bumpPsi (iteratedDeriv 1 bumpPsi 0) 0 := by
            rw [iteratedDeriv_one]
            exact (contDiff_bumpPsi (m := 1)).differentiable (by decide) 0 |>.hasDerivAt
          have h0' : iteratedDeriv 1 bumpPsi 0 = 0 := by
            rw [iteratedDeriv_bumpPsi_of_abs_lt_one 1 (by norm_num)]
            simp [bumpPoly]
          rw [h0'] at h1'
          have h1'' : HasDerivAt bumpPsi 0 (1 - 1) := by simpa using h1'
          have hsub : HasDerivAt (fun y : ℝ ↦ y - 1) 1 1 := by
            simpa using (hasDerivAt_id (1 : ℝ)).sub_const (1 : ℝ)
          have hcomp := HasDerivAt.comp (1 : ℝ) (h₂ := bumpPsi) (h := fun y : ℝ ↦ y - 1) h1'' hsub
          simpa using hcomp.const_mul (Real.exp 1)
        refine hpsi.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with y hy
          simp [rhoLit, not_le.mpr hy.2, hy.1]
        · simp [rhoLit, bumpPsi_eq_of_abs_lt_one (by norm_num : |(0 : ℝ)| < 1),
            ← Real.exp_add]
      have h1_d : HasDerivAt rhoLit 0 1 := by
        rw [← hasDerivWithinAt_univ]
        have hu : Iio (1 : ℝ) ∪ Ici (1 : ℝ) = Set.univ := Iio_union_Ici
        have hci : HasDerivWithinAt rhoLit 0 (Ici 1) 1 := by
          refine (hasDerivWithinAt_const (1 : ℝ) (Ici 1) (1 : ℝ)).congr_of_eventuallyEq ?_ ?_
          · filter_upwards [self_mem_nhdsWithin] with y (hy : 1 ≤ y)
            simp [rhoLit, hy]
          · simp [rhoLit]
        rw [← hu]
        exact hleft_d.union hci
      exact h1_d.deriv
    exact (h1.derivWithin (uniqueDiffWithinAt_Ioi 1)).symm.trans
      (h3.derivWithin (uniqueDiffWithinAt_Ioi 1))
  -- On the left of `1`, `deriv rhoLit y = Real.exp 1 * (-2*(y-1)) / (1-(y-1)^2)^2 * bumpPsi(y-1)`,
  -- so its left derivative at `1` is `-2`, contradicting `deriv (deriv rhoLit) 1 = 0`.
  have hleft_eq : deriv rhoLit =ᶠ[𝓝[<] (1 : ℝ)]
      fun y ↦ Real.exp 1 * (iteratedDeriv 1 bumpPsi (y - 1)) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with y hy
    have hnhds : rhoLit =ᶠ[𝓝 y] fun z ↦ Real.exp 1 * bumpPsi (z - 1) := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
      simp [rhoLit, not_le.mpr hz.2, hz.1]
    have hdiff_sub : DifferentiableAt ℝ (fun z : ℝ ↦ bumpPsi (z - 1)) y := by
      have h1 : DifferentiableAt ℝ bumpPsi (y - 1) :=
        (contDiff_bumpPsi (m := 1)).differentiable (by decide) (y - 1)
      have h2 : DifferentiableAt ℝ (fun z : ℝ ↦ z - 1) y :=
        (differentiableAt_id (x := y)).sub_const (1 : ℝ)
      exact DifferentiableAt.comp (g := bumpPsi) (f := fun z : ℝ ↦ z - 1) y h1 h2
    rw [hnhds.deriv_eq, deriv_const_mul _ hdiff_sub, iteratedDeriv_one, deriv_comp_sub_const]
  have hleft_deriv : HasDerivWithinAt (deriv rhoLit) (-2) (Iio 1) 1 := by
    have hg : HasDerivAt (fun y ↦ Real.exp 1 * iteratedDeriv 1 bumpPsi (y - 1)) (-2) 1 := by
      have h2 : HasDerivAt (iteratedDeriv 1 bumpPsi) (iteratedDeriv 2 bumpPsi 0) 0 := by
        have hdiff : DifferentiableAt ℝ (iteratedDeriv 1 bumpPsi) 0 :=
          (contDiff_iteratedDeriv_infty contDiff_bumpPsi 1).differentiable (by simp) 0
        simpa [iteratedDeriv_succ] using hdiff.hasDerivAt
      have hv2 : iteratedDeriv 2 bumpPsi 0 = -2 * Real.exp (-1) := by
        rw [iteratedDeriv_bumpPsi_of_abs_lt_one 2 (by norm_num)]
        have hbp2 : (bumpPoly 2).eval 0 = -2 := by
          simp [bumpPoly, derivative_mul, derivative_C, derivative_X]
        rw [hbp2, bumpPsi_eq_of_abs_lt_one (by norm_num : |(0 : ℝ)| < 1)]
        norm_num
      rw [hv2] at h2
      have h2' : HasDerivAt (iteratedDeriv 1 bumpPsi) (-2 * Real.exp (-1)) (1 - 1) := by
        simpa using h2
      have hsub : HasDerivAt (fun y : ℝ ↦ y - 1) 1 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).sub_const (1 : ℝ)
      have hcomp := (HasDerivAt.comp (1 : ℝ) (h₂ := iteratedDeriv 1 bumpPsi)
        (h := fun y : ℝ ↦ y - 1) h2' hsub).const_mul (Real.exp 1)
      have hval : Real.exp 1 * (-2 * Real.exp (-1) * 1) = -2 := by
        rw [mul_one, show Real.exp 1 * (-2 * Real.exp (-1)) =
            -2 * (Real.exp 1 * Real.exp (-1)) by ring, ← Real.exp_add]
        norm_num
      rwa [hval] at hcomp
    have hval1 : deriv rhoLit 1 = Real.exp 1 * iteratedDeriv 1 bumpPsi (1 - 1) := by
      have h0' : iteratedDeriv 1 bumpPsi 0 = 0 := by
        rw [iteratedDeriv_bumpPsi_of_abs_lt_one 1 (by norm_num)]
        simp [bumpPoly]
      rw [sub_self, h0', mul_zero]
      have hpsi : HasDerivAt (fun y ↦ Real.exp 1 * bumpPsi (y - 1)) 0 1 := by
        have h1' : HasDerivAt bumpPsi (iteratedDeriv 1 bumpPsi 0) 0 := by
          rw [iteratedDeriv_one]
          exact (contDiff_bumpPsi (m := 1)).differentiable (by decide) 0 |>.hasDerivAt
        rw [h0'] at h1'
        have h1'' : HasDerivAt bumpPsi 0 (1 - 1) := by simpa using h1'
        have hsub : HasDerivAt (fun y : ℝ ↦ y - 1) 1 1 := by
          simpa using (hasDerivAt_id (1 : ℝ)).sub_const (1 : ℝ)
        simpa using (HasDerivAt.comp (1 : ℝ) (h₂ := bumpPsi) (h := fun y : ℝ ↦ y - 1)
          h1'' hsub).const_mul (Real.exp 1)
      have hleft_d : HasDerivWithinAt rhoLit 0 (Iio 1) 1 := by
        refine hpsi.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with y hy
          simp [rhoLit, not_le.mpr hy.2, hy.1]
        · simp [rhoLit, bumpPsi_eq_of_abs_lt_one (by norm_num : |(0 : ℝ)| < 1), ← Real.exp_add]
      have hci : HasDerivWithinAt rhoLit 0 (Ici 1) 1 := by
        refine (hasDerivWithinAt_const (1 : ℝ) (Ici 1) (1 : ℝ)).congr_of_eventuallyEq ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with y (hy : 1 ≤ y)
          simp [rhoLit, hy]
        · simp [rhoLit]
      have h1_d : HasDerivAt rhoLit 0 1 := by
        rw [← hasDerivWithinAt_univ, ← Iio_union_Ici]
        exact hleft_d.union hci
      exact h1_d.deriv
    exact hg.hasDerivWithinAt.congr_of_eventuallyEq hleft_eq hval1
  have huniq : deriv (deriv rhoLit) 1 = -2 :=
    (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio 1)).symm.trans
      (hleft_deriv.derivWithin (uniqueDiffWithinAt_Iio 1))
  linarith

/-- Normalization constant `I_Ψ = ∫_0^1 Ψ(2s - 1) ds`. -/
noncomputable def bumpPsiIntegral : ℝ :=
  ∫ s in (0 : ℝ)..1, bumpPsi (2 * s - 1)

theorem bumpPsiIntegral_ge : (1 : ℝ) / 10 ≤ bumpPsiIntegral := by
  unfold bumpPsiIntegral
  have hcont : Continuous (fun s : ℝ ↦ bumpPsi (2 * s - 1)) :=
    (contDiff_bumpPsi (m := 0)).continuous.comp (by fun_prop)
  have h1 : ∫ s in (0 : ℝ)..1, bumpPsi (2 * s - 1) =
      (∫ s in (0 : ℝ)..(1 / 4 : ℝ), bumpPsi (2 * s - 1)) +
      (∫ s in (1 / 4 : ℝ)..(3 / 4 : ℝ), bumpPsi (2 * s - 1)) +
      (∫ s in (3 / 4 : ℝ)..1, bumpPsi (2 * s - 1)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  rw [h1]
  have hnn1 : 0 ≤ ∫ s in (0 : ℝ)..(1 / 4 : ℝ), bumpPsi (2 * s - 1) :=
    intervalIntegral.integral_nonneg (by norm_num) fun s _ ↦ bumpPsi_nonneg _
  have hnn3 : 0 ≤ ∫ s in (3 / 4 : ℝ)..1, bumpPsi (2 * s - 1) :=
    intervalIntegral.integral_nonneg (by norm_num) fun s _ ↦ bumpPsi_nonneg _
  have hmid : (1 : ℝ) / 10 ≤ ∫ s in (1 / 4 : ℝ)..(3 / 4 : ℝ), bumpPsi (2 * s - 1) := by
    have hlow : ∀ s ∈ Set.Icc (1 / 4 : ℝ) (3 / 4 : ℝ), (1 : ℝ) / 5 ≤ bumpPsi (2 * s - 1) := by
      intro s hs
      have habs : |2 * s - 1| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hlt : |2 * s - 1| < 1 := lt_of_le_of_lt habs (by norm_num)
      rw [bumpPsi_eq_of_abs_lt_one hlt]
      have hsq : (2 * s - 1) ^ 2 ≤ 1 / 4 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (2 * s - 1)]
      have harg : (-4 / 3 : ℝ) ≤ 1 / ((2 * s - 1) ^ 2 - 1) := by
        have hneg : (2 * s - 1) ^ 2 - 1 ≤ -3 / 4 := by linarith
        have hne : (2 * s - 1) ^ 2 - 1 ≠ 0 := by linarith
        have hpos : 0 < 1 - (2 * s - 1) ^ 2 := by linarith
        have : 1 / ((2 * s - 1) ^ 2 - 1) = -(1 / (1 - (2 * s - 1) ^ 2)) := by
          field_simp [ne_of_gt hpos, hne]; ring
        rw [this]
        have : 1 / (1 - (2 * s - 1) ^ 2) ≤ 4 / 3 := by
          rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 3)]
          linarith
        linarith
      have hexp : (1 : ℝ) / 5 ≤ Real.exp (-4 / 3) := by
        have hpos_e : (0 : ℝ) < Real.exp (4 / 3) := Real.exp_pos _
        have hup : Real.exp (4 / 3) ≤ 5 := by
          have h1 := Real.exp_one_lt_d9
          have h2 : Real.exp (4 / 3) = Real.exp 1 * Real.exp (1 / 3) := by
            rw [← Real.exp_add]; norm_num
          have h3 : Real.exp (1 / 3) ≤ 3 / 2 := by
            have := Real.exp_bound (x := (1 / 3 : ℝ)) (n := 3) (by norm_num) (by norm_num)
            have hsum : ∑ m ∈ Finset.range 3, (1 / 3 : ℝ) ^ m / (m ! : ℝ) =
                1 + 1 / 3 + 1 / 18 := by
              simp [Finset.sum_range_succ, Nat.factorial]; ring
            rw [hsum] at this
            have hab := (abs_le.mp this).2
            norm_num [Nat.factorial] at hab
            linarith
          rw [h2]; nlinarith [Real.exp_pos 1, Real.exp_pos (1 / 3)]
        rw [show (-4 / 3 : ℝ) = -(4 / 3) by ring, Real.exp_neg]
        exact (one_div_le_one_div (by norm_num) hpos_e).mpr hup |>.trans_eq (by rw [one_div])
      exact hexp.trans (Real.exp_le_exp.mpr harg)
    have hint := intervalIntegral.integral_mono_on (μ := volume)
      (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)
      intervalIntegrable_const (hcont.intervalIntegrable _ _) hlow
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hint
    linarith
  linarith

theorem bumpPsiIntegral_pos : 0 < bumpPsiIntegral :=
  lt_of_lt_of_le (by norm_num) bumpPsiIntegral_ge

/-- Repaired canonical `C^∞` smooth transition function (`0` on `(-∞, 0]`, `1` on `[1, ∞)`),
defined by integrating the rescaled bump `Ψ(2s - 1)`. -/
@[expose] noncomputable def smoothRho (x : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..x, bumpPsi (2 * s - 1)) / bumpPsiIntegral

theorem smoothRho_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) : smoothRho x = 0 := by
  unfold smoothRho
  have hzero : ∫ s in (0 : ℝ)..x, bumpPsi (2 * s - 1) = 0 := by
    rw [intervalIntegral.integral_symm]
    have h0 : ∫ s in x..0, bumpPsi (2 * s - 1) = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ ↦ 0) fun s hs ↦ ?_).trans
        intervalIntegral.integral_zero
      rw [Set.uIcc_of_le hx] at hs
      exact bumpPsi_eq_zero_of_one_le_abs (by
        rw [abs_of_neg (by linarith [hs.2])]; linarith [hs.2])
    rw [h0, neg_zero]
  rw [hzero, zero_div]

theorem smoothRho_one_of_one_le {x : ℝ} (hx : 1 ≤ x) : smoothRho x = 1 := by
  unfold smoothRho
  have hcont : Continuous (fun s : ℝ ↦ bumpPsi (2 * s - 1)) :=
    (contDiff_bumpPsi (m := 0)).continuous.comp (by fun_prop)
  have hsplit : ∫ s in (0 : ℝ)..x, bumpPsi (2 * s - 1) =
      (∫ s in (0 : ℝ)..1, bumpPsi (2 * s - 1)) + ∫ s in (1 : ℝ)..x, bumpPsi (2 * s - 1) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have htail : ∫ s in (1 : ℝ)..x, bumpPsi (2 * s - 1) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_).trans
      intervalIntegral.integral_zero
    rw [Set.uIcc_of_le hx] at hs
    exact bumpPsi_eq_zero_of_one_le_abs (by
      rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.1])
  rw [hsplit, htail, add_zero]
  exact div_self (ne_of_gt bumpPsiIntegral_pos)

theorem smoothRho_nonneg (x : ℝ) : 0 ≤ smoothRho x := by
  by_cases hx : x ≤ 0
  · rw [smoothRho_zero_of_nonpos hx]
  · unfold smoothRho
    exact div_nonneg (intervalIntegral.integral_nonneg (le_of_not_ge hx) fun s _ ↦ bumpPsi_nonneg _)
      bumpPsiIntegral_pos.le

theorem smoothRho_le_one (x : ℝ) : smoothRho x ≤ 1 := by
  by_cases hx0 : x ≤ 0
  · rw [smoothRho_zero_of_nonpos hx0]; norm_num
  · by_cases hx1 : 1 ≤ x
    · rw [smoothRho_one_of_one_le hx1]
    · unfold smoothRho
      rw [div_le_one bumpPsiIntegral_pos]
      have hcont : Continuous (fun s : ℝ ↦ bumpPsi (2 * s - 1)) :=
        (contDiff_bumpPsi (m := 0)).continuous.comp (by fun_prop)
      have hsplit : bumpPsiIntegral =
          (∫ s in (0 : ℝ)..x, bumpPsi (2 * s - 1)) + ∫ s in x..1, bumpPsi (2 * s - 1) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
      have hnn : 0 ≤ ∫ s in x..1, bumpPsi (2 * s - 1) :=
        intervalIntegral.integral_nonneg (le_of_not_ge hx1) fun s _ ↦ bumpPsi_nonneg _
      linarith

theorem hasDerivAt_smoothRho (x : ℝ) :
    HasDerivAt smoothRho (bumpPsi (2 * x - 1) / bumpPsiIntegral) x := by
  have hcont : Continuous (fun s : ℝ ↦ bumpPsi (2 * s - 1)) :=
    (contDiff_bumpPsi (m := 0)).continuous.comp (by fun_prop)
  have hftc := intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 x)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 x)) hcont.continuousAt
  exact hftc.div_const bumpPsiIntegral

theorem deriv_smoothRho (x : ℝ) :
    deriv smoothRho x = bumpPsi (2 * x - 1) / bumpPsiIntegral :=
  (hasDerivAt_smoothRho x).deriv

theorem contDiff_smoothRho {m : ℕ∞} : ContDiff ℝ m smoothRho := by
  have hd : ContDiff ℝ ∞ (deriv smoothRho) := by
    have heq : deriv smoothRho = fun x ↦ bumpPsi (2 * x - 1) / bumpPsiIntegral :=
      funext deriv_smoothRho
    rw [heq]
    exact (contDiff_bumpPsi.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).div_const _
  have h1 : ContDiff ℝ ∞ smoothRho :=
    contDiff_infty_iff_deriv.mpr ⟨fun x ↦ (hasDerivAt_smoothRho x).differentiableAt, hd⟩
  exact h1.of_le (by exact_mod_cast le_top)

theorem iteratedDeriv_succ_smoothRho (t : ℕ) (x : ℝ) :
    iteratedDeriv (t + 1) smoothRho x =
      (2 : ℝ) ^ t / bumpPsiIntegral * iteratedDeriv t bumpPsi (2 * x - 1) := by
  rw [iteratedDeriv_succ']
  have heq : deriv smoothRho = fun y ↦ bumpPsiIntegral⁻¹ * bumpPsi (2 * y - 1) := by
    ext y; rw [deriv_smoothRho, div_eq_inv_mul]
  rw [heq]
  have hcmul : iteratedDeriv t (fun y ↦ bumpPsiIntegral⁻¹ * bumpPsi (2 * y - 1)) x =
      bumpPsiIntegral⁻¹ * iteratedDeriv t (fun y ↦ bumpPsi (2 * y - 1)) x :=
    iteratedDeriv_const_mul_field bumpPsiIntegral⁻¹ (fun y ↦ bumpPsi (2 * y - 1))
  rw [hcmul]
  have hlin : iteratedDeriv t (fun y ↦ bumpPsi (2 * y - 1)) x =
      (2 : ℝ) ^ t * iteratedDeriv t bumpPsi (2 * x - 1) := by
    simpa [sub_eq_add_neg] using
      iteratedDeriv_comp_affine contDiff_bumpPsi t (2 : ℝ) (-1 : ℝ) x
  rw [hlin]
  ring

/-- Explicit derivative bound for `smoothRho` (`fact:deri2`, `preliminary.tex:48-50`,
`app.tex:44-51`): `|ρ^(t)(x)| ≤ 160^t · t^(3t)` for all `t ∈ ℕ` and `x ∈ ℝ`. -/
theorem fact_deri2_explicit (t : ℕ) (x : ℝ) :
    |iteratedDeriv t smoothRho x| ≤ (160 : ℝ) ^ t * ((t : ℝ) ^ t) ^ 3 := by
  cases t with
  | zero =>
    rw [iteratedDeriv_zero, abs_of_nonneg (smoothRho_nonneg x)]
    simpa using smoothRho_le_one x
  | succ t =>
    rw [iteratedDeriv_succ_smoothRho, abs_mul, abs_div,
      abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) t), abs_of_pos bumpPsiIntegral_pos]
    have hinv : (bumpPsiIntegral)⁻¹ ≤ 10 := by
      have hge := bumpPsiIntegral_ge
      rw [inv_le_comm₀ bumpPsiIntegral_pos (by norm_num : (0 : ℝ) < 10)]
      linarith
    have h1 := fact_deri1_simple t (2 * x - 1)
    have hpow_mono : (t : ℝ) ^ t ≤ ((t + 1 : ℕ) : ℝ) ^ (t + 1) := by
      calc (t : ℝ) ^ t ≤ ((t + 1 : ℕ) : ℝ) ^ t := by
            gcongr; exact_mod_cast Nat.le_succ t
        _ ≤ ((t + 1 : ℕ) : ℝ) ^ (t + 1) := by
            rw [pow_succ]
            have hge1 : (1 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos t
            exact le_mul_of_one_le_right (by positivity) hge1
    calc (2 : ℝ) ^ t / bumpPsiIntegral * |iteratedDeriv t bumpPsi (2 * x - 1)|
        ≤ (2 : ℝ) ^ t * 10 * ((80 : ℝ) ^ t * ((t : ℝ) ^ t) ^ 3) := by
          rw [div_eq_mul_inv]
          gcongr
      _ = 10 * (160 : ℝ) ^ t * ((t : ℝ) ^ t) ^ 3 := by
          rw [show (160 : ℝ) ^ t = (2 : ℝ) ^ t * (80 : ℝ) ^ t by rw [← mul_pow]; norm_num]
          ring
      _ ≤ (160 : ℝ) ^ (t + 1) * (((t + 1 : ℕ) : ℝ) ^ (t + 1)) ^ 3 := by
          have h10 : (10 : ℝ) ≤ 160 := by norm_num
          have hcube : ((t : ℝ) ^ t) ^ 3 ≤ (((t + 1 : ℕ) : ℝ) ^ (t + 1)) ^ 3 :=
            pow_le_pow_left₀ (by positivity) hpow_mono 3
          calc 10 * (160 : ℝ) ^ t * ((t : ℝ) ^ t) ^ 3
              ≤ 160 * (160 : ℝ) ^ t * (((t + 1 : ℕ) : ℝ) ^ (t + 1)) ^ 3 := by gcongr
            _ = (160 : ℝ) ^ (t + 1) * (((t + 1 : ℕ) : ℝ) ^ (t + 1)) ^ 3 := by
                rw [pow_succ]; ring

/-- **Fact 2.3** (`fact:deri2`, `preliminary.tex:48-50`, `app.tex:44-51`, repaired `smoothRho`):
there exists `err : ℕ → ℝ` tending to `0` such that for all `t ≥ 2` and `x ∈ ℝ`,
`|ρ^(t)(x)| ≤ t^((3 + err t) · t)`. -/
theorem fact_deri2 :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ t ≥ 2, ∀ x : ℝ, |iteratedDeriv t smoothRho x| ≤ (t : ℝ) ^ ((3 + err t) * (t : ℝ)) := by
  refine ⟨fun t ↦ Real.log 160 / Real.log (t : ℝ), ?_, ?_⟩
  · have hlog : Tendsto (fun t : ℕ ↦ Real.log (t : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.div_atTop hlog
  · intro t ht x
    refine (fact_deri2_explicit t x).trans ?_
    have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
    have ht_gt1 : (1 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 1 < t)
    have hlog_pos : 0 < Real.log (t : ℝ) := Real.log_pos ht_gt1
    have h160 : (160 : ℝ) = (t : ℝ) ^ (Real.log 160 / Real.log (t : ℝ)) := by
      rw [Real.rpow_def_of_pos ht_pos]
      have : Real.log (t : ℝ) * (Real.log 160 / Real.log (t : ℝ)) = Real.log 160 := by
        field_simp [ne_of_gt hlog_pos]
      rw [this, Real.exp_log (by norm_num : (0 : ℝ) < 160)]
    have hrhs : (160 : ℝ) ^ t * ((t : ℝ) ^ t) ^ 3 =
        (t : ℝ) ^ ((3 + Real.log 160 / Real.log (t : ℝ)) * (t : ℝ)) := by
      conv_lhs => rw [← Real.rpow_natCast (160 : ℝ) t, h160]
      rw [← Real.rpow_mul ht_pos.le, ← Real.rpow_natCast (t : ℝ) t, ← Real.rpow_natCast _ 3,
        ← Real.rpow_mul ht_pos.le, ← Real.rpow_add ht_pos]
      congr 1; ring
    exact le_of_eq hrhs

/-! ### 4. Fact 2.4 (`fact:deri`): Disproof at `(1, 0)` and Repaired Bounds -/

/-- Disproof showing that the constant-free bound in `Fact 2.4` (`fact:deri`,
`preliminary.tex:52-55`) fails at `(n, m) = (1, 0)` for EVERY `C¹` transition function `ρ : ℝ → ℝ`
with `ρ(x) = 0` for `x ≤ 0` and `ρ(x) = 1` for `x ≥ 1`: since `ρ'(0) = 0` and `∫_0^1 ρ' = 1`, there
exists `x₀ ∈ (0,1)` with `ρ'(x₀) > 1`, so
`|∂_u r(1, exp(c - x₀))| = |ρ'(x₀)| > 1 = (1 + 0)^(6(1 + 0)) / (1^1 · v^0)`. -/
theorem fact_deri_one_zero_false (ρ : ℝ → ℝ) (hρ : ContDiff ℝ 1 ρ)
    (h0 : ∀ x ≤ 0, ρ x = 0) (h1 : ∀ x ≥ 1, ρ x = 1) (c : ℝ) :
    ∃ u > (0 : ℝ), ∃ v > (0 : ℝ),
      |deriv (fun s ↦ ρ (Real.log s - Real.log v + c)) u| >
        (((1 + 0 : ℕ) : ℝ) ^ (6 * (1 + 0))) / (|u| ^ 1 * |v| ^ 0) := by
  have hd0 : deriv ρ 0 = 0 := by
    have hleft : HasDerivWithinAt ρ 0 (Iic 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr_of_eventuallyEq ?_ (h0 0 le_rfl)
      filter_upwards [self_mem_nhdsWithin] with y (hy : y ≤ 0)
      exact h0 y hy
    have h1 := (hρ.differentiable (by decide) 0).hasDerivAt.hasDerivWithinAt (s := Iic 0)
    exact (h1.derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
      (hleft.derivWithin (uniqueDiffWithinAt_Iic 0))
  have hcont_d : Continuous (deriv ρ) := hρ.continuous_deriv le_rfl
  have hex : ∃ x₀ ∈ Set.Icc (0 : ℝ) 1, 1 < deriv ρ x₀ := by
    by_contra hall
    push Not at hall
    have hle : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ 1 - deriv ρ x := fun x hx ↦ sub_nonneg.mpr (hall x hx)
    have hint : ∫ x in (0 : ℝ)..1, (1 - deriv ρ x) = 0 := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont_d.intervalIntegrable _ _)]
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
      rw [intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hρ.differentiable (by decide) x)
        (hcont_d.intervalIntegrable _ _)]
      rw [h1 1 le_rfl, h0 0 le_rfl]; norm_num
    have hzero_on : ∀ x ∈ Set.Icc (0 : ℝ) 1, 1 - deriv ρ x = 0 := by
      intro x hx
      have hcont_sub : ContinuousOn (fun y ↦ 1 - deriv ρ y) (Set.Icc 0 1) :=
        (continuous_const.sub hcont_d).continuousOn
      by_contra hne
      have hpos : 0 < 1 - deriv ρ x := lt_of_le_of_ne (hle x hx) (Ne.symm hne)
      have hint_pos : 0 < ∫ y in (0 : ℝ)..1, (1 - deriv ρ y) :=
        intervalIntegral.integral_pos zero_lt_one hcont_sub
          (fun y hy ↦ hle y ⟨le_of_lt hy.1, hy.2⟩) ⟨x, hx, hpos⟩
      linarith
    have h0eq := hzero_on 0 ⟨le_rfl, zero_le_one⟩
    linarith
  rcases hex with ⟨x₀, _, hx₀⟩
  refine ⟨1, one_pos, Real.exp (c - x₀), Real.exp_pos _, ?_⟩
  have hd_comp : HasDerivAt (fun s ↦ ρ (Real.log s - Real.log (Real.exp (c - x₀)) + c))
      (deriv ρ x₀ * 1⁻¹) 1 := by
    have harg : HasDerivAt (fun s ↦ Real.log s - Real.log (Real.exp (c - x₀)) + c) (1⁻¹) 1 := by
      simpa using ((Real.hasDerivAt_log one_ne_zero).sub_const
        (Real.log (Real.exp (c - x₀)))).add_const c
    have hval : Real.log 1 - Real.log (Real.exp (c - x₀)) + c = x₀ := by
      rw [Real.log_one, Real.log_exp]; ring
    have hρ' := (hρ.differentiable (by decide) x₀).hasDerivAt
    have hρ'' : HasDerivAt ρ (deriv ρ x₀) (Real.log 1 - Real.log (Real.exp (c - x₀)) + c) :=
      hval.symm ▸ hρ'
    exact hρ''.comp 1 harg
  rw [hd_comp.deriv]
  simp only [inv_one, mul_one, abs_one, pow_one, pow_zero, Nat.cast_one, add_zero, one_pow, div_one]
  exact lt_of_lt_of_le hx₀ (le_abs_self _)

/-- Signed Stirling coefficients `stirlingCoeff n k` satisfying
`(d^n / du^n) g(log u) = u^(-n) · ∑_{k=0}^n stirlingCoeff n k · g^(k)(log u)`. -/
def stirlingCoeff : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => -(n : ℤ) * stirlingCoeff n 0
  | n + 1, k + 1 => stirlingCoeff n k - (n : ℤ) * stirlingCoeff n (k + 1)

private theorem stirlingCoeff_of_lt {n k : ℕ} (h : n < k) : stirlingCoeff n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [stirlingCoeff]
      rw [ih (by omega), ih (by omega)]
      ring

private theorem sum_abs_stirlingCoeff (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), |(stirlingCoeff n k : ℝ)| ≤ (n ! : ℝ) := by
  induction n with
  | zero => simp [stirlingCoeff]
  | succ n ih =>
    have hsplit : ∑ k ∈ Finset.range (n + 2), |(stirlingCoeff (n + 1) k : ℝ)| =
        |(stirlingCoeff (n + 1) 0 : ℝ)| +
          ∑ k ∈ Finset.range (n + 1), |(stirlingCoeff (n + 1) (k + 1) : ℝ)| := by
      rw [Finset.sum_range_succ']
      ring
    rw [hsplit]
    have h0 : |(stirlingCoeff (n + 1) 0 : ℝ)| = (n : ℝ) * |(stirlingCoeff n 0 : ℝ)| := by
      simp only [stirlingCoeff, Int.cast_mul, Int.cast_neg, Int.cast_natCast, abs_mul, abs_neg,
        Nat.abs_cast]
    have hrest : ∑ k ∈ Finset.range (n + 1), |(stirlingCoeff (n + 1) (k + 1) : ℝ)| ≤
        ∑ k ∈ Finset.range (n + 1), |(stirlingCoeff n k : ℝ)| +
          (n : ℝ) * ∑ k ∈ Finset.range n, |(stirlingCoeff n (k + 1) : ℝ)| := by
      rw [Finset.mul_sum, Finset.sum_range_succ (fun k ↦ |(stirlingCoeff (n + 1) (k + 1) : ℝ)|)]
      have htop : |(stirlingCoeff (n + 1) (n + 1) : ℝ)| = |(stirlingCoeff n n : ℝ)| := by
        simp only [stirlingCoeff, stirlingCoeff_of_lt (Nat.lt_succ_self n), mul_zero, sub_zero]
      rw [htop, Finset.sum_range_succ (fun k ↦ |(stirlingCoeff n k : ℝ)|)]
      have hsub : ∑ k ∈ Finset.range n, |(stirlingCoeff (n + 1) (k + 1) : ℝ)| ≤
          ∑ k ∈ Finset.range n, |(stirlingCoeff n k : ℝ)| +
            ∑ k ∈ Finset.range n, (n : ℝ) * |(stirlingCoeff n (k + 1) : ℝ)| := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        simp only [stirlingCoeff, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
        calc |(stirlingCoeff n k : ℝ) - (n : ℝ) * (stirlingCoeff n (k + 1) : ℝ)|
            ≤ |(stirlingCoeff n k : ℝ)| + |(n : ℝ) * (stirlingCoeff n (k + 1) : ℝ)| :=
              abs_sub _ _
          _ = |(stirlingCoeff n k : ℝ)| + (n : ℝ) * |(stirlingCoeff n (k + 1) : ℝ)| := by
              rw [abs_mul, Nat.abs_cast]
      linarith
    have hcombine : (n : ℝ) * |(stirlingCoeff n 0 : ℝ)| +
        (n : ℝ) * ∑ k ∈ Finset.range n, |(stirlingCoeff n (k + 1) : ℝ)| =
        (n : ℝ) * ∑ k ∈ Finset.range (n + 1), |(stirlingCoeff n k : ℝ)| := by
      rw [Finset.sum_range_succ', mul_add]
      ring
    calc |(stirlingCoeff (n + 1) 0 : ℝ)| +
            ∑ k ∈ Finset.range (n + 1), |(stirlingCoeff (n + 1) (k + 1) : ℝ)|
        ≤ (1 + (n : ℝ)) * ∑ k ∈ Finset.range (n + 1), |(stirlingCoeff n k : ℝ)| := by
          linarith
      _ ≤ (1 + (n : ℝ)) * (n ! : ℝ) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ((n + 1)! : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring

theorem iteratedDeriv_comp_log {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (n : ℕ) {u : ℝ} (hu : 0 < u) :
    iteratedDeriv n (fun s ↦ g (Real.log s)) u =
      u⁻¹ ^ n * ∑ k ∈ Finset.range (n + 1),
        (stirlingCoeff n k : ℝ) * iteratedDeriv k g (Real.log u) := by
  induction n generalizing u with
  | zero => simp [stirlingCoeff]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hnhds : iteratedDeriv n (fun s ↦ g (Real.log s)) =ᶠ[𝓝 u]
        fun s ↦ s⁻¹ ^ n * ∑ k ∈ Finset.range (n + 1),
          (stirlingCoeff n k : ℝ) * iteratedDeriv k g (Real.log s) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hu) fun s hs ↦ ih hs
    rw [hnhds.deriv_eq]
    have hne : u ≠ 0 := ne_of_gt hu
    have hd1 : HasDerivAt (fun s : ℝ ↦ s⁻¹ ^ n) (-(n : ℝ) * u⁻¹ ^ (n + 1)) u := by
      have hinv : HasDerivAt (fun s : ℝ ↦ s⁻¹) (-(u ^ 2)⁻¹) u := hasDerivAt_inv hne
      have hp := hinv.pow n
      convert hp using 1
      cases n with
      | zero => simp
      | succ n =>
        simp only [Nat.add_sub_cancel] at hp ⊢
        rw [show n + 1 + 1 = n + 2 by omega, pow_add, inv_pow, inv_pow]
        field_simp [hne]
    have hd2 : HasDerivAt (fun s ↦ ∑ k ∈ Finset.range (n + 1),
        (stirlingCoeff n k : ℝ) * iteratedDeriv k g (Real.log s))
        (u⁻¹ * ∑ k ∈ Finset.range (n + 1),
          (stirlingCoeff n k : ℝ) * iteratedDeriv (k + 1) g (Real.log u)) u := by
      rw [Finset.mul_sum]
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      have hg' : HasDerivAt (iteratedDeriv k g)
          (iteratedDeriv (k + 1) g (Real.log u)) (Real.log u) := by
        have hd := ((contDiff_iteratedDeriv_infty hg k).differentiable (by simp)
          (Real.log u)).hasDerivAt
        simpa [iteratedDeriv_succ] using hd
      have hcomp := (hg'.comp u (Real.hasDerivAt_log hne)).const_mul (stirlingCoeff n k : ℝ)
      change HasDerivAt (fun s ↦ (stirlingCoeff n k : ℝ) * (iteratedDeriv k g ∘ Real.log) s) _ u
      convert hcomp using 1
      ring
    rw [(hd1.fun_mul hd2).deriv]
    rw [show u⁻¹ ^ n * (u⁻¹ * ∑ k ∈ Finset.range (n + 1),
        (stirlingCoeff n k : ℝ) * iteratedDeriv (k + 1) g (Real.log u)) =
        u⁻¹ ^ (n + 1) * ∑ k ∈ Finset.range (n + 1),
          (stirlingCoeff n k : ℝ) * iteratedDeriv (k + 1) g (Real.log u) by
      rw [pow_succ]; ring]
    rw [show -(n : ℝ) * u⁻¹ ^ (n + 1) * ∑ k ∈ Finset.range (n + 1),
        (stirlingCoeff n k : ℝ) * iteratedDeriv k g (Real.log u) =
        u⁻¹ ^ (n + 1) * (-(n : ℝ) * ∑ k ∈ Finset.range (n + 1),
          (stirlingCoeff n k : ℝ) * iteratedDeriv k g (Real.log u)) by ring]
    rw [← mul_add]
    congr 1
    rw [Finset.sum_range_succ'
      (fun k ↦ (stirlingCoeff (n + 1) k : ℝ) * iteratedDeriv k g (Real.log u))]
    rw [Finset.sum_range_succ'
      (fun k ↦ (stirlingCoeff n k : ℝ) * iteratedDeriv k g (Real.log u))]
    rw [Finset.sum_range_succ
      (fun k ↦ (stirlingCoeff n k : ℝ) * iteratedDeriv (k + 1) g (Real.log u))]
    rw [Finset.sum_range_succ
      (fun k ↦ (stirlingCoeff (n + 1) (k + 1) : ℝ) * iteratedDeriv (k + 1) g (Real.log u))]
    simp only [stirlingCoeff, stirlingCoeff_of_lt (Nat.lt_succ_self n), Int.cast_sub, Int.cast_mul,
      Int.cast_neg, Int.cast_natCast, mul_zero, sub_zero]
    have hsum_add : -(n : ℝ) * ∑ x ∈ Finset.range n,
          (stirlingCoeff n (x + 1) : ℝ) * iteratedDeriv (x + 1) g (Real.log u) +
        ∑ x ∈ Finset.range n, (stirlingCoeff n x : ℝ) * iteratedDeriv (x + 1) g (Real.log u) =
        ∑ x ∈ Finset.range n,
          ((stirlingCoeff n x : ℝ) - (n : ℝ) * (stirlingCoeff n (x + 1) : ℝ)) *
            iteratedDeriv (x + 1) g (Real.log u) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    linarith [hsum_add]

/-- Smooth log-ratio factor `r_c(u, v) = smoothRho(log u - log v + c)` for `u, v > 0`
(`preliminary.tex:53`). -/
@[expose] noncomputable def smoothLogRatio (c u v : ℝ) : ℝ :=
  smoothRho (Real.log u - Real.log v + c)

/-- Expansion of `smoothLogRatio c u v` in terms of `smoothRho`. -/
theorem smoothLogRatio_eq_smoothRho (c u v : ℝ) :
    smoothLogRatio c u v = smoothRho (Real.log u - Real.log v + c) := rfl

/-- Mixed partial derivative `∂_u^n ∂_v^m (smoothLogRatio c u v)`. -/
@[expose] noncomputable def mixedDerivLogRatio (c : ℝ) (n m : ℕ) (u v : ℝ) : ℝ :=
  iteratedDeriv n (fun s ↦ iteratedDeriv m (fun t ↦ smoothLogRatio c s t) v) u

/-- Expansion of `mixedDerivLogRatio` as nested iterated derivatives. -/
theorem mixedDerivLogRatio_eq_iteratedDeriv (c : ℝ) (n m : ℕ) (u v : ℝ) :
    mixedDerivLogRatio c n m u v =
      iteratedDeriv n (fun s ↦ iteratedDeriv m (fun t ↦ smoothLogRatio c s t) v) u := rfl

/-- **Repaired Fact 2.4** (`fact:deri`, `preliminary.tex:52-55`, `app.tex:53-72`):
for all `n, m ∈ ℕ` and all `u > 0, v > 0`,
`|∂_u^n ∂_v^m r(u, v)| ≤ 160^(n+m) · (n + m)^(4(n + m)) / (|u|^n · |v|^m)`. -/
theorem fact_deri_repaired (c : ℝ) (n m : ℕ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    |mixedDerivLogRatio c n m u v| ≤
      (160 : ℝ) ^ (n + m) * (((n + m : ℕ) : ℝ) ^ (n + m)) ^ 4 / (|u| ^ n * |v| ^ m) := by
  unfold mixedDerivLogRatio
  have hinner : ∀ s > 0, iteratedDeriv m (fun t ↦ smoothLogRatio c s t) v =
      v⁻¹ ^ m * ∑ l ∈ Finset.range (m + 1),
        (stirlingCoeff m l : ℝ) * (-1 : ℝ) ^ l *
          iteratedDeriv l smoothRho (Real.log s - Real.log v + c) := by
    intro s _
    let g : ℝ → ℝ := fun y ↦ smoothRho (Real.log s - y + c)
    have hg : ContDiff ℝ ∞ g :=
      contDiff_smoothRho.comp ((contDiff_const.sub contDiff_id).add contDiff_const)
    have h1 := iteratedDeriv_comp_log hg m hv
    have hgl : ∀ l y,
        iteratedDeriv l g y = (-1 : ℝ) ^ l * iteratedDeriv l smoothRho (Real.log s - y + c) := by
      intro l y
      have hrew : g = fun z ↦ smoothRho ((-1 : ℝ) * z + (Real.log s + c)) := by
        ext z; simp [g]; ring_nf
      rw [hrew, iteratedDeriv_comp_affine contDiff_smoothRho l (-1 : ℝ) (Real.log s + c) y]
      congr 2; ring
    unfold smoothLogRatio
    change iteratedDeriv m (fun t ↦ g (Real.log t)) v = _
    rw [h1]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ by rw [hgl l (Real.log v)]; ring
  have hnhds : (fun s ↦ iteratedDeriv m (fun t ↦ smoothLogRatio c s t) v) =ᶠ[𝓝 u]
      fun s ↦ v⁻¹ ^ m * ∑ l ∈ Finset.range (m + 1),
        (stirlingCoeff m l : ℝ) * (-1 : ℝ) ^ l *
          iteratedDeriv l smoothRho (Real.log s - Real.log v + c) :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hu) fun s hs ↦ hinner s hs
  rw [hnhds.iteratedDeriv_eq n]
  let G : ℝ → ℝ := fun y ↦ v⁻¹ ^ m * ∑ l ∈ Finset.range (m + 1),
    (stirlingCoeff m l : ℝ) * (-1 : ℝ) ^ l * iteratedDeriv l smoothRho (y - Real.log v + c)
  have hG : ContDiff ℝ ∞ G := by
    refine contDiff_const.mul (ContDiff.sum fun l _ ↦ contDiff_const.mul ?_)
    exact (contDiff_iteratedDeriv_infty contDiff_smoothRho l).comp
      ((contDiff_id.sub contDiff_const).add contDiff_const)
  have houter := iteratedDeriv_comp_log hG n hu
  have hGk : ∀ k y, iteratedDeriv k G y =
      v⁻¹ ^ m * ∑ l ∈ Finset.range (m + 1),
        (stirlingCoeff m l : ℝ) * (-1 : ℝ) ^ l *
          iteratedDeriv (k + l) smoothRho (y - Real.log v + c) := by
    intro k y
    dsimp only [G]
    rw [iteratedDeriv_const_mul_field]
    congr 1
    have hcd : ∀ l ∈ Finset.range (m + 1),
        ContDiffAt ℝ k (fun z ↦ (stirlingCoeff m l : ℝ) * (-1 : ℝ) ^ l *
          iteratedDeriv l smoothRho (z - Real.log v + c)) y := fun l _ ↦
      ((contDiff_const.mul ((contDiff_iteratedDeriv_infty contDiff_smoothRho l).comp
        ((contDiff_id.sub contDiff_const).add contDiff_const))).of_le
        (by exact_mod_cast le_top)).contDiffAt
    rw [iteratedDeriv_fun_sum hcd]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [iteratedDeriv_const_mul_field]
    congr 1
    have hshift : (fun z ↦ iteratedDeriv l smoothRho (z - Real.log v + c)) =
        fun z ↦ iteratedDeriv l smoothRho (z + (c - Real.log v)) := by
      ext z; congr 1; ring
    rw [hshift, iteratedDeriv_comp_add_const, iteratedDeriv_iteratedDeriv]
    dsimp only
    rw [show y + (c - Real.log v) = y - Real.log v + c by ring]
  change |iteratedDeriv n (fun s ↦ G (Real.log s)) u| ≤ _
  rw [houter, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hu) n)]
  have hsum_bd : |∑ k ∈ Finset.range (n + 1),
      (stirlingCoeff n k : ℝ) * iteratedDeriv k G (Real.log u)| ≤
      v⁻¹ ^ m * (n ! : ℝ) * (m ! : ℝ) *
        ((160 : ℝ) ^ (n + m) * (((n + m : ℕ) : ℝ) ^ (n + m)) ^ 3) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ k ∈ Finset.range (n + 1),
        |(stirlingCoeff n k : ℝ) * iteratedDeriv k G (Real.log u)| ≤
          |(stirlingCoeff n k : ℝ)| *
            (v⁻¹ ^ m * (m ! : ℝ) *
              ((160 : ℝ) ^ (n + m) * (((n + m : ℕ) : ℝ) ^ (n + m)) ^ 3)) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [abs_mul, hGk k (Real.log u), abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hv) m),
        mul_assoc (v⁻¹ ^ m)]
      gcongr
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ l ∈ Finset.range (m + 1),
              |(stirlingCoeff m l : ℝ) * (-1 : ℝ) ^ l *
                iteratedDeriv (k + l) smoothRho (Real.log u - Real.log v + c)|
          ≤ ∑ l ∈ Finset.range (m + 1),
              |(stirlingCoeff m l : ℝ)| *
                ((160 : ℝ) ^ (n + m) * (((n + m : ℕ) : ℝ) ^ (n + m)) ^ 3) := by
            refine Finset.sum_le_sum fun l hl ↦ ?_
            have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
            rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            refine (fact_deri2_explicit (k + l) _).trans ?_
            have hkl : k + l ≤ n + m := add_le_add hkn hlm
            have h160 : (160 : ℝ) ^ (k + l) ≤ (160 : ℝ) ^ (n + m) :=
              pow_le_pow_right₀ (by norm_num) hkl
            have hpow : ((k + l : ℕ) : ℝ) ^ (k + l) ≤ ((n + m : ℕ) : ℝ) ^ (n + m) := by
              by_cases h0 : k + l = 0
              · rw [h0, pow_zero]
                cases hnm : n + m with
                | zero => simp
                | succ r =>
                  have hge1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
                  exact one_le_pow₀ hge1
              · calc ((k + l : ℕ) : ℝ) ^ (k + l)
                    ≤ ((n + m : ℕ) : ℝ) ^ (k + l) := by gcongr
                  _ ≤ ((n + m : ℕ) : ℝ) ^ (n + m) :=
                      pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n + m)) hkl
            gcongr
        _ = (∑ l ∈ Finset.range (m + 1), |(stirlingCoeff m l : ℝ)|) *
              ((160 : ℝ) ^ (n + m) * (((n + m : ℕ) : ℝ) ^ (n + m)) ^ 3) := by
            rw [← Finset.sum_mul]
        _ ≤ (m ! : ℝ) * ((160 : ℝ) ^ (n + m) * (((n + m : ℕ) : ℝ) ^ (n + m)) ^ 3) :=
            mul_le_mul_of_nonneg_right (sum_abs_stirlingCoeff m) (by positivity)
    calc ∑ k ∈ Finset.range (n + 1), |(stirlingCoeff n k : ℝ) * iteratedDeriv k G (Real.log u)|
        ≤ ∑ k ∈ Finset.range (n + 1),
            |(stirlingCoeff n k : ℝ)| *
              (v⁻¹ ^ m * (m ! : ℝ) * ((160 : ℝ) ^ (n + m) * (((n + m : ℕ) : ℝ) ^ (n + m)) ^ 3)) :=
          Finset.sum_le_sum hterm
      _ = (∑ k ∈ Finset.range (n + 1), |(stirlingCoeff n k : ℝ)|) *
            (v⁻¹ ^ m * (m ! : ℝ) * ((160 : ℝ) ^ (n + m) * (((n + m : ℕ) : ℝ) ^ (n + m)) ^ 3)) := by
          rw [← Finset.sum_mul]
      _ ≤ (n ! : ℝ) * (v⁻¹ ^ m * (m ! : ℝ) *
            ((160 : ℝ) ^ (n + m) * (((n + m : ℕ) : ℝ) ^ (n + m)) ^ 3)) :=
          mul_le_mul_of_nonneg_right (sum_abs_stirlingCoeff n) (by positivity)
      _ = v⁻¹ ^ m * (n ! : ℝ) * (m ! : ℝ) *
            ((160 : ℝ) ^ (n + m) * (((n + m : ℕ) : ℝ) ^ (n + m)) ^ 3) := by ring
  have hfac : (n ! : ℝ) * (m ! : ℝ) ≤ ((n + m : ℕ) : ℝ) ^ (n + m) := by
    have h1 : n ! * m ! ≤ (n + m) ! := by
      have := Nat.factorial_mul_factorial_dvd_factorial_add n m
      exact Nat.le_of_dvd (Nat.factorial_pos _) this
    have h2 : (n + m)! ≤ (n + m) ^ (n + m) := Nat.factorial_le_pow (n + m)
    exact_mod_cast h1.trans h2
  calc u⁻¹ ^ n * |∑ k ∈ Finset.range (n + 1),
          (stirlingCoeff n k : ℝ) * iteratedDeriv k G (Real.log u)|
      ≤ u⁻¹ ^ n * (v⁻¹ ^ m * (n ! : ℝ) * (m ! : ℝ) *
          ((160 : ℝ) ^ (n + m) * (((n + m : ℕ) : ℝ) ^ (n + m)) ^ 3)) :=
        mul_le_mul_of_nonneg_left hsum_bd (by positivity)
    _ ≤ u⁻¹ ^ n * (v⁻¹ ^ m * (((n + m : ℕ) : ℝ) ^ (n + m)) *
          ((160 : ℝ) ^ (n + m) * (((n + m : ℕ) : ℝ) ^ (n + m)) ^ 3)) := by
        have h1 : (n ! : ℝ) * (m ! : ℝ) ≤ ((n + m : ℕ) : ℝ) ^ (n + m) := hfac
        have hnn : 0 ≤ (160 : ℝ) ^ (n + m) * (((n + m : ℕ) : ℝ) ^ (n + m)) ^ 3 := by positivity
        have h2 : v⁻¹ ^ m * (n ! : ℝ) * (m ! : ℝ) ≤ v⁻¹ ^ m * ((n + m : ℕ) : ℝ) ^ (n + m) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
        have h3 := mul_le_mul_of_nonneg_right h2 hnn
        exact mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (160 : ℝ) ^ (n + m) * (((n + m : ℕ) : ℝ) ^ (n + m)) ^ 4 / (|u| ^ n * |v| ^ m) := by
        rw [abs_of_pos hu, abs_of_pos hv, inv_pow, inv_pow]
        field_simp [ne_of_gt hu, ne_of_gt hv]

/-- For `n + m ≥ 13` (or `n + m = 0`), the exact constant-free bound of `Fact 2.4`
(`preliminary.tex:54`) holds verbatim for `smoothLogRatio`. -/
theorem fact_deri_eventually (c : ℝ) (n m : ℕ) (hnm : n + m = 0 ∨ 13 ≤ n + m)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    |mixedDerivLogRatio c n m u v| ≤
      (((n + m : ℕ) : ℝ) ^ (6 * (n + m))) / (|u| ^ n * |v| ^ m) := by
  refine (fact_deri_repaired c n m hu hv).trans ?_
  gcongr
  rcases hnm with h0 | h13
  · simp [h0]
  · have h160 : (160 : ℝ) ≤ ((n + m : ℕ) : ℝ) ^ 2 := by
      have : (13 : ℝ) ≤ ((n + m : ℕ) : ℝ) := by exact_mod_cast h13
      nlinarith
    have hpow : (160 : ℝ) ^ (n + m) ≤ (((n + m : ℕ) : ℝ) ^ (n + m)) ^ 2 := by
      calc (160 : ℝ) ^ (n + m) ≤ (((n + m : ℕ) : ℝ) ^ 2) ^ (n + m) :=
            pow_le_pow_left₀ (by norm_num) h160 _
        _ = (((n + m : ℕ) : ℝ) ^ (n + m)) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
    calc (160 : ℝ) ^ (n + m) * (((n + m : ℕ) : ℝ) ^ (n + m)) ^ 4
        ≤ (((n + m : ℕ) : ℝ) ^ (n + m)) ^ 2 * (((n + m : ℕ) : ℝ) ^ (n + m)) ^ 4 := by gcongr
      _ = ((n + m : ℕ) : ℝ) ^ (6 * (n + m)) := by
          rw [← pow_add, ← pow_mul]; ring_nf

end Papers.arxiv_2504_10904
