module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Abel, Octavian Agratini, Radu
   Paltanea, "A complete asymptotic expansion for the semi-exponential Post-Widder operators",
   arXiv:2509.12270, https://arxiv.org/abs/2509.12270. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.AssociatedStirling
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import TauCeti.MeasureTheory.Integral.Exp.Decay
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Basic.Real.Basic

/-!
# Definitions for the Semi-Exponential Post--Widder Operators

Core function spaces, kernel, operator definition, and asymptotic expansion coefficients for
Ulrich Abel, Octavian Agratini, and Radu Păltănea, *A complete asymptotic expansion for the
semi-exponential Post--Widder operators*, `arXiv:2509.12270`.

## Main declarations

- `Papers.arxiv_2509_12270.expGrowthSubmodule`: the exponential-growth space $E_A[0, \infty)$
  of locally integrable functions on $[0, \infty)$ satisfying $|f(t)| \le C e^{A t}$ ($t \ge 0$).
- `Papers.arxiv_2509_12270.expGrowthSpace`: the union
  $E[0, \infty) = \bigcup_{A > 0} E_A[0, \infty)$.
- `Papers.arxiv_2509_12270.monom`, `Papers.arxiv_2509_12270.psi`,
  `Papers.arxiv_2509_12270.expFn`: monomials $e_r$, centered differences $\psi_x$, and
  exponentials $\exp_A$.
- `Papers.arxiv_2509_12270.semiExpKernel`, `Papers.arxiv_2509_12270.semiExpPW`: kernel
  $W_\beta(n, x, t)$ and semi-exponential Post--Widder operators $(P_n^\beta f)(x)$.
- `Papers.arxiv_2509_12270.coeffA`, `Papers.arxiv_2509_12270.coeffC`: expansion
  coefficients $a(k, s, j)$ and $c_k^\beta(f, x)$, with explicit formulas for
  $k = 0, 1, 2, 3, 4$ and $a(k, s, 0) = s_2(s, s - k)$.

## Source correspondence

Source: `semi-exp-type-PW-V12-arXiv.tex` (`arXiv:2509.12270`):

- Section 1 (lines 150--237): `expGrowthSubmodule`, `expGrowthSpace`, `monom`, `psi`,
  `semiExpKernel` (Eq. (2)), `semiExpPW` (Eq. (4)).
- Section 2 (lines 335--410): `coeffA` (Eq. (9)), `coeffC`,
  explicit formulas for $c_1^\beta, \dots, c_4^\beta$, and `coeffA_zero_right`
  ($a(k, s, 0) = s_2(s, s - k)$).
- Section 3 (line 693): `expFn`.

## Formalization Notes

None for these definitions (see `README.md#formalization-notes` for Eq. (8)).
-/

public section

open Filter MeasureTheory Set

namespace Papers.arxiv_2509_12270

section Spaces

/-- The linear subspace $E_A[0, \infty)$ of functions `f : ℝ → ℝ` that are locally integrable on
`[0, ∞)` and satisfy `|f t| ≤ C * Real.exp (A * t)` for all `t ≥ 0` and some `C > 0`. -/
noncomputable def expGrowthSubmodule (A : ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {f : ℝ → ℝ |
    LocallyIntegrableOn f (Set.Ici (0 : ℝ)) ∧ ∃ C > 0, ∀ t ≥ 0, |f t| ≤ C * Real.exp (A * t)}
  zero_mem' := ⟨(locallyIntegrableOn_zero :
      LocallyIntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ici (0 : ℝ))),
    1, one_pos, fun t _ ↦ by
      simp only [Pi.zero_apply, abs_zero, one_mul]
      exact (Real.exp_pos _).le⟩
  add_mem' := by
    rintro f g ⟨hf_loc, C₁, hC₁, hf⟩ ⟨hg_loc, C₂, hC₂, hg⟩
    refine ⟨hf_loc.add hg_loc, C₁ + C₂, by positivity, fun t ht ↦ ?_⟩
    calc
      |(f + g) t| = |f t + g t| := rfl
      _ ≤ |f t| + |g t| := abs_add_le _ _
      _ ≤ C₁ * Real.exp (A * t) + C₂ * Real.exp (A * t) := add_le_add (hf t ht) (hg t ht)
      _ = (C₁ + C₂) * Real.exp (A * t) := by ring
  smul_mem' := by
    rintro c f ⟨hf_loc, C, hC, hf⟩
    refine ⟨hf_loc.smul c, (|c| + 1) * C, by positivity, fun t ht ↦ ?_⟩
    calc
      |(c • f) t| = |c| * |f t| := by rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      _ ≤ |c| * (C * Real.exp (A * t)) := mul_le_mul_of_nonneg_left (hf t ht) (abs_nonneg _)
      _ ≤ ((|c| + 1) * C) * Real.exp (A * t) := by
        have hexp : 0 ≤ Real.exp (A * t) := (Real.exp_pos _).le
        have hC0 : 0 ≤ C * Real.exp (A * t) := mul_nonneg hC.le hexp
        nlinarith

/-- Definitional characterization of `expGrowthSubmodule`. -/
theorem expGrowthSubmodule_def (A : ℝ) :
    (expGrowthSubmodule A : Set (ℝ → ℝ)) =
      {f : ℝ → ℝ |
        LocallyIntegrableOn f (Set.Ici (0 : ℝ)) ∧
          ∃ C > 0, ∀ t ≥ 0, |f t| ≤ C * Real.exp (A * t)} := by
  rfl

/-- Membership characterization for `expGrowthSubmodule A`. -/
@[simp]
theorem mem_expGrowthSubmodule {A : ℝ} {f : ℝ → ℝ} :
    f ∈ expGrowthSubmodule A ↔
      LocallyIntegrableOn f (Set.Ici (0 : ℝ)) ∧
        ∃ C > 0, ∀ t ≥ 0, |f t| ≤ C * Real.exp (A * t) := by
  rfl

/-- Monotonicity of $E_A[0, \infty)$ in the growth rate `A`. -/
theorem expGrowthSubmodule_mono {A B : ℝ} (hAB : A ≤ B) :
    expGrowthSubmodule A ≤ expGrowthSubmodule B := by
  rintro f ⟨hf_loc, C, hC, hf⟩
  refine ⟨hf_loc, C, hC, fun t ht ↦ ?_⟩
  calc
    |f t| ≤ C * Real.exp (A * t) := hf t ht
    _ ≤ C * Real.exp (B * t) := by
      gcongr

/-- The space $E[0, \infty) = \bigcup_{A > 0} E_A[0, \infty)$ of functions of at most exponential
growth that are locally integrable on `[0, ∞)`. -/
noncomputable def expGrowthSpace : Submodule ℝ (ℝ → ℝ) where
  carrier := {f : ℝ → ℝ | ∃ A > 0, f ∈ expGrowthSubmodule A}
  zero_mem' := ⟨1, one_pos, (expGrowthSubmodule 1).zero_mem⟩
  add_mem' := by
    rintro f g ⟨A₁, hA₁, hf⟩ ⟨A₂, hA₂, hg⟩
    refine ⟨max A₁ A₂, lt_max_of_lt_left hA₁, ?_⟩
    exact (expGrowthSubmodule (max A₁ A₂)).add_mem
      (expGrowthSubmodule_mono (le_max_left A₁ A₂) hf)
      (expGrowthSubmodule_mono (le_max_right A₁ A₂) hg)
  smul_mem' := by
    rintro c f ⟨A, hA, hf⟩
    exact ⟨A, hA, (expGrowthSubmodule A).smul_mem c hf⟩

/-- Definitional characterization of `expGrowthSpace`. -/
theorem expGrowthSpace_def :
    (expGrowthSpace : Set (ℝ → ℝ)) = {f : ℝ → ℝ | ∃ A > 0, f ∈ expGrowthSubmodule A} := by
  rfl

/-- Membership characterization for `expGrowthSpace`. -/
@[simp]
theorem mem_expGrowthSpace {f : ℝ → ℝ} :
    f ∈ expGrowthSpace ↔ ∃ A > 0, f ∈ expGrowthSubmodule A := by
  rfl

/-- Every $E_A[0, \infty)$ with `0 < A` is contained in $E[0, \infty)$. -/
theorem expGrowthSubmodule_le_expGrowthSpace {A : ℝ} (hA : 0 < A) :
    expGrowthSubmodule A ≤ expGrowthSpace :=
  fun _ hf ↦ ⟨A, hA, hf⟩

/-- $E[0, \infty)$ coincides with the supremum $\bigsqcup_{A > 0} E_A[0, \infty)$. -/
theorem expGrowthSpace_eq_iSup :
    expGrowthSpace = ⨆ A ∈ Set.Ioi (0 : ℝ), expGrowthSubmodule A := by
  refine le_antisymm ?_ ?_
  · rintro f ⟨A, hA, hf⟩
    exact Submodule.mem_iSup_of_mem A (Submodule.mem_iSup_of_mem hA hf)
  · refine iSup₂_le fun A hA ↦ expGrowthSubmodule_le_expGrowthSpace hA

end Spaces

section StandardFunctions

/-- Monomial test function $e_r(t) = t^r$. -/
def monom (r : ℕ) (t : ℝ) : ℝ := t ^ r

/-- Unapplied definitional equality for `monom`. -/
theorem monom_def (r : ℕ) : monom r = fun t : ℝ ↦ t ^ r := by rfl

/-- Evaluation formula for `monom`. -/
@[simp]
theorem monom_apply (r : ℕ) (t : ℝ) : monom r t = t ^ r := by rfl

/-- Centered difference function $\psi_x(t) = t - x$. -/
def psi (x t : ℝ) : ℝ := t - x

/-- Unapplied definitional equality for `psi`. -/
theorem psi_def (x : ℝ) : psi x = fun t : ℝ ↦ t - x := by rfl

/-- Evaluation formula for `psi`. -/
@[simp]
theorem psi_apply (x t : ℝ) : psi x t = t - x := by rfl

/-- Writing $\psi_x$ as $e_1 - x e_0$. -/
theorem psi_eq_monom_sub (x : ℝ) : psi x = monom 1 - x • monom 0 := by
  ext t
  simp [smul_eq_mul]

/-- Exponential test function $\exp_A(t) = e^{A t}$. -/
noncomputable def expFn (A t : ℝ) : ℝ := Real.exp (A * t)

/-- Unapplied definitional equality for `expFn`. -/
theorem expFn_def (A : ℝ) : expFn A = fun t : ℝ ↦ Real.exp (A * t) := by rfl

/-- Evaluation formula for `expFn`. -/
@[simp]
theorem expFn_apply (A t : ℝ) : expFn A t = Real.exp (A * t) := by rfl

/-- Every monomial $e_r$ belongs to $E_A[0, \infty)$ for every $A > 0$. -/
theorem monom_mem_expGrowthSubmodule (r : ℕ) {A : ℝ} (hA : 0 < A) :
    monom r ∈ expGrowthSubmodule A := by
  refine ⟨(continuous_pow r).continuousOn.locallyIntegrableOn measurableSet_Ici, ?_⟩
  refine ⟨(r.factorial : ℝ) / A ^ r + 1, by positivity, fun t ht ↦ ?_⟩
  have hpow : (A * t) ^ r / (r.factorial : ℝ) ≤ Real.exp (A * t) :=
    Real.pow_div_factorial_le_exp (A * t) (mul_nonneg hA.le ht) r
  have hmain : |t ^ r| ≤ ((r.factorial : ℝ) / A ^ r) * Real.exp (A * t) := by
    rw [abs_of_nonneg (pow_nonneg ht r)]
    have hmul : t ^ r = ((r.factorial : ℝ) / A ^ r) * ((A * t) ^ r / (r.factorial : ℝ)) := by
      rw [mul_pow]
      have hr : (r.factorial : ℝ) ≠ 0 := by positivity
      field_simp [hA.ne', hr]
    rw [hmul]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hexp : 0 ≤ Real.exp (A * t) := (Real.exp_pos _).le
  rw [monom_apply]
  linarith

/-- Every monomial $e_r$ belongs to $E[0, \infty)$. -/
theorem monom_mem_expGrowthSpace (r : ℕ) : monom r ∈ expGrowthSpace :=
  ⟨1, one_pos, monom_mem_expGrowthSubmodule r one_pos⟩

/-- Every centered power $\psi_x^s$ belongs to $E_A[0, \infty)$ for every $A > 0$. -/
theorem psi_pow_mem_expGrowthSubmodule (x : ℝ) (s : ℕ) {A : ℝ} (hA : 0 < A) :
    (fun t : ℝ ↦ psi x t ^ s) ∈ expGrowthSubmodule A := by
  have heq : (fun t : ℝ ↦ psi x t ^ s) =
      ∑ r ∈ Finset.range (s + 1), ((-x) ^ (s - r) * (s.choose r : ℝ)) • monom r := by
    ext t
    simp only [psi_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, monom_apply]
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  rw [heq]
  exact (expGrowthSubmodule A).sum_mem fun r _ ↦
    (expGrowthSubmodule A).smul_mem _ (monom_mem_expGrowthSubmodule r hA)

/-- Every centered power $\psi_x^s$ belongs to $E[0, \infty)$. -/
theorem psi_pow_mem_expGrowthSpace (x : ℝ) (s : ℕ) :
    (fun t : ℝ ↦ psi x t ^ s) ∈ expGrowthSpace :=
  ⟨1, one_pos, psi_pow_mem_expGrowthSubmodule x s one_pos⟩

/-- The exponential test function $\exp_A$ belongs to $E_B[0, \infty)$ whenever $A \le B$. -/
theorem expFn_mem_expGrowthSubmodule {A B : ℝ} (hAB : A ≤ B) :
    expFn A ∈ expGrowthSubmodule B := by
  refine ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    |>.locallyIntegrableOn measurableSet_Ici, 1, one_pos, fun t ht ↦ ?_⟩
  rw [expFn_apply, abs_of_pos (Real.exp_pos _), one_mul, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right hAB ht

/-- Every exponential function $\exp_A$ belongs to $E[0, \infty)$. -/
theorem expFn_mem_expGrowthSpace (A : ℝ) : expFn A ∈ expGrowthSpace :=
  ⟨max A 1, lt_of_lt_of_le zero_lt_one (le_max_right A 1),
    expFn_mem_expGrowthSubmodule (le_max_left A 1)⟩

end StandardFunctions

section OperatorDefinitions

/-- Kernel $W_\beta(n, x, t)$ of the semi-exponential Post--Widder operators for $n \ge 1$ and
$x, t > 0$ (and `0` outside that open domain). -/
noncomputable def semiExpKernel (β : ℝ) (n : ℕ) (x t : ℝ) : ℝ :=
  if 1 ≤ n ∧ 0 < x ∧ 0 < t then
    Real.exp (-β * x - (n : ℝ) * t / x) * ((n : ℝ) / x) ^ n *
      ∑' ν : ℕ, (((n : ℝ) * β) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) *
        t ^ (n - 1 + ν)
  else 0

/-- Definitional unfolding of `semiExpKernel`. -/
theorem semiExpKernel_def (β : ℝ) (n : ℕ) (x t : ℝ) :
    semiExpKernel β n x t =
      if 1 ≤ n ∧ 0 < x ∧ 0 < t then
        Real.exp (-β * x - (n : ℝ) * t / x) * ((n : ℝ) / x) ^ n *
          ∑' ν : ℕ, (((n : ℝ) * β) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) *
            t ^ (n - 1 + ν)
      else 0 := by
  rfl

/-- Evaluation of `semiExpKernel` on its domain `1 ≤ n`, `0 < x`, `0 < t`. -/
theorem semiExpKernel_eq_of_pos {β : ℝ} {n : ℕ} {x t : ℝ} (hn : 1 ≤ n) (hx : 0 < x)
    (ht : 0 < t) :
    semiExpKernel β n x t =
      Real.exp (-β * x - (n : ℝ) * t / x) * ((n : ℝ) / x) ^ n *
        ∑' ν : ℕ, (((n : ℝ) * β) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) *
          t ^ (n - 1 + ν) := by
  rw [semiExpKernel_def]
  simp [hn, hx, ht]

/-- Vanishing of `semiExpKernel` outside `1 ≤ n ∧ 0 < x ∧ 0 < t`. -/
theorem semiExpKernel_eq_zero_of_not_pos {β : ℝ} {n : ℕ} {x t : ℝ}
    (h : ¬ (1 ≤ n ∧ 0 < x ∧ 0 < t)) : semiExpKernel β n x t = 0 := by
  rw [semiExpKernel_def]
  simp [h]

/-- Nonnegativity of `semiExpKernel` whenever `0 ≤ β`. -/
theorem semiExpKernel_nonneg {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) (x t : ℝ) :
    0 ≤ semiExpKernel β n x t := by
  by_cases h : 1 ≤ n ∧ 0 < x ∧ 0 < t
  · rw [semiExpKernel_eq_of_pos h.1 h.2.1 h.2.2]
    refine mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (div_nonneg (by positivity)
      h.2.1.le) _)) ?_
    refine tsum_nonneg fun ν ↦ mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg (by positivity) hβ) _)
      (mul_nonneg (by positivity) (Real.Gamma_nonneg_of_nonneg (by positivity))))
      (pow_nonneg h.2.2.le _)
  · rw [semiExpKernel_eq_zero_of_not_pos h]

/-- The semi-exponential Post--Widder operator $(P_n^\beta f)(x)$ defined via the rescaled series
representation (interpolating $(P_n^\beta f)(0) = f(0)$ for $n \ge 1$, and set to $0$ for
$n = 0$). -/
noncomputable def semiExpPW (β : ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if n = 0 then 0 else
    Real.exp (-β * x) *
      ∑' ν : ℕ, ((β * x) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) *
        ∫ t in Set.Ioi (0 : ℝ), t ^ (n - 1 + ν) * Real.exp (-t) * f (x * t / n)

/-- Definitional unfolding of `semiExpPW`. -/
theorem semiExpPW_def (β : ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    semiExpPW β n f x =
      if n = 0 then 0 else
        Real.exp (-β * x) *
          ∑' ν : ℕ, ((β * x) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) *
            ∫ t in Set.Ioi (0 : ℝ), t ^ (n - 1 + ν) * Real.exp (-t) * f (x * t / n) := by
  rfl

/-- Evaluation of `semiExpPW` at index `0`. -/
@[simp]
theorem semiExpPW_zero_index (β : ℝ) (f : ℝ → ℝ) (x : ℝ) : semiExpPW β 0 f x = 0 := by
  rw [semiExpPW_def]
  simp

/-- Evaluation of `semiExpPW` for `1 ≤ n`. -/
theorem semiExpPW_eq_of_pos (β : ℝ) {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ) (x : ℝ) :
    semiExpPW β n f x =
      Real.exp (-β * x) *
        ∑' ν : ℕ, ((β * x) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) *
          ∫ t in Set.Ioi (0 : ℝ), t ^ (n - 1 + ν) * Real.exp (-t) * f (x * t / n) := by
  rw [semiExpPW_def]
  have hn0 : n ≠ 0 := by omega
  simp [hn0]

/-- Boundary interpolation property $(P_n^\beta f)(0) = f(0)$ for all $n \ge 1$. -/
@[simp]
theorem semiExpPW_zero (β : ℝ) {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ) :
    semiExpPW β n f 0 = f 0 := by
  rw [semiExpPW_eq_of_pos β hn]
  have htsum : (∑' ν : ℕ, ((β * 0) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) *
      ∫ t in Set.Ioi (0 : ℝ), t ^ (n - 1 + ν) * Real.exp (-t) * f (0 * t / n)) = f 0 := by
    rw [tsum_eq_single 0]
    · simp only [mul_zero, zero_mul, zero_div, pow_zero, Nat.factorial_zero, Nat.cast_one,
        Nat.cast_zero, add_zero, one_mul]
      have hgamma : Real.Gamma (n : ℝ) = ((n - 1).factorial : ℝ) := by
        rw [show (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 by norm_cast; omega]
        exact Real.Gamma_nat_eq_factorial (n - 1)
      have hint : (∫ t in Set.Ioi (0 : ℝ), t ^ (n - 1) * Real.exp (-t) * f 0) =
          ((n - 1).factorial : ℝ) * f 0 := by
        rw [MeasureTheory.integral_mul_const]
        have hI := TauCeti.integral_pow_mul_exp_neg_mul_Ioi (n - 1) one_pos
        simp only [one_mul, one_pow, div_one] at hI
        rw [hI]
      rw [hgamma, hint]
      have hfac : ((n - 1).factorial : ℝ) ≠ 0 := by positivity
      field_simp [hfac]
    · intro ν hν
      simp [mul_zero, zero_pow hν]
  rw [htsum]
  simp

end OperatorDefinitions

section Coefficients

/-- Combinatorial coefficient $a(k, s, j)$ defined by
$$a(k, s, j) = \sum_{i=j}^{\min\{k, 2k - s\}} \binom{i - 1}{i - j} \frac{s!}{(s - i)!}
  s_2(s - i, s - k)$$
for $k \le s \le 2k$ and $0$ otherwise (using $\binom{-1}{0} = 1$ at $i = j = 0$ and
$\binom{i-1}{i} = 0$ for $i \ge 1$). -/
def coeffA (k s j : ℕ) : ℕ :=
  if k ≤ s ∧ s ≤ 2 * k then
    ∑ i ∈ Finset.Icc j (min k (2 * k - s)),
      (i - 1).choose (i - j) * (s.factorial / (s - i).factorial) *
        Nat.stirlingFirstAssoc2 (s - i) (s - k)
  else 0

/-- Definitional unfolding of `coeffA`. -/
theorem coeffA_def (k s j : ℕ) :
    coeffA k s j =
      if k ≤ s ∧ s ≤ 2 * k then
        ∑ i ∈ Finset.Icc j (min k (2 * k - s)),
          (i - 1).choose (i - j) * (s.factorial / (s - i).factorial) *
            Nat.stirlingFirstAssoc2 (s - i) (s - k)
      else 0 := by
  rfl

/-- `coeffA k s j = 0` when `s < k`. -/
theorem coeffA_eq_zero_of_lt {k s : ℕ} (h : s < k) (j : ℕ) : coeffA k s j = 0 := by
  rw [coeffA_def]
  simp [Nat.not_le.mpr h]

/-- `coeffA k s j = 0` when `2 * k < s`. -/
theorem coeffA_eq_zero_of_two_mul_lt {k s : ℕ} (h : 2 * k < s) (j : ℕ) : coeffA k s j = 0 := by
  rw [coeffA_def]
  simp [Nat.not_le.mpr h]

/-- `coeffA k s j = 0` when `min k (2 * k - s) < j`. -/
theorem coeffA_eq_zero_of_gt {k s j : ℕ} (h : min k (2 * k - s) < j) : coeffA k s j = 0 := by
  rw [coeffA_def]
  split_ifs
  · rw [Finset.Icc_eq_empty_of_lt h, Finset.sum_empty]
  · rfl

/-- Real-cast representation of `coeffA k s j` on `k ≤ s ∧ s ≤ 2 * k`. -/
theorem coeffA_cast_real {k s : ℕ} (h1 : k ≤ s) (h2 : s ≤ 2 * k) (j : ℕ) :
    (coeffA k s j : ℝ) =
      ∑ i ∈ Finset.Icc j (min k (2 * k - s)),
        ((i - 1).choose (i - j) : ℝ) * ((s.factorial : ℝ) / ((s - i).factorial : ℝ)) *
          (Nat.stirlingFirstAssoc2 (s - i) (s - k) : ℝ) := by
  rw [coeffA_def]
  simp only [h1, h2, and_self, ↓reduceIte]
  push_cast
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ k := (Finset.mem_Icc.mp hi).2.trans (min_le_left _ _)
  have hdvd : (s - i).factorial ∣ s.factorial := Nat.factorial_dvd_factorial (by omega)
  rw [Nat.cast_div hdvd (by positivity)]

/-- Index-shifted form of `coeffA k s j` (replacing $i$ with $j + i'$). -/
theorem coeffA_eq_sum_shift {k s : ℕ} (h1 : k ≤ s) (h2 : s ≤ 2 * k) (j : ℕ) :
    coeffA k s j =
      ∑ i ∈ Finset.range (min (k - j) (2 * k - s - j) + 1),
        (if j ≤ min k (2 * k - s) then
          (j + i - 1).choose i * (s.factorial / (s - (j + i)).factorial) *
            Nat.stirlingFirstAssoc2 (s - (j + i)) (s - k)
        else 0) := by
  rw [coeffA_def]
  simp only [h1, h2, and_self, ↓reduceIte]
  by_cases hj : j ≤ min k (2 * k - s)
  · simp only [hj, ↓reduceIte]
    have hmin : min (k - j) (2 * k - s - j) = min k (2 * k - s) - j := by omega
    rw [hmin]
    refine Finset.sum_bij (fun i _ ↦ i - j) ?_ ?_ ?_ ?_
    · intro i hi
      rcases Finset.mem_Icc.mp hi with ⟨hji, him⟩
      exact Finset.mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ h
      rcases Finset.mem_Icc.mp hi₁ with ⟨h1', _⟩
      rcases Finset.mem_Icc.mp hi₂ with ⟨h2', _⟩
      omega
    · intro b hb
      have hb' := Finset.mem_range.mp hb
      refine ⟨j + b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      rcases Finset.mem_Icc.mp hi with ⟨hji, _⟩
      rw [Nat.add_sub_cancel' hji]
  · simp only [hj, ↓reduceIte, Finset.sum_const_zero]
    exact Finset.sum_eq_zero fun i hi ↦ by
      rcases Finset.mem_Icc.mp hi with ⟨hji, him⟩
      omega

/-- Reduction at $j = 0$: $a(k, s, 0) = s_2(s, s - k)$ for $k \le s \le 2k$. -/
theorem coeffA_zero_right {k s : ℕ} (h1 : k ≤ s) (h2 : s ≤ 2 * k) :
    coeffA k s 0 = Nat.stirlingFirstAssoc2 s (s - k) := by
  rw [coeffA_def]
  simp only [h1, h2, and_self, ↓reduceIte]
  have hmem : (0 : ℕ) ∈ Finset.Icc 0 (min k (2 * k - s)) :=
    Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩
  rw [Finset.sum_eq_single 0]
  · simp [Nat.div_self (Nat.factorial_pos s)]
  · intro i _ hi0
    rw [Nat.sub_zero, Nat.choose_eq_zero_of_lt (by omega), zero_mul, zero_mul]
  · intro hnot
    exact absurd hmem hnot

/-- The asymptotic expansion coefficients $c_k^\beta(f, x)$ for $k \ge 0$:
$$c_k^\beta(f, x) = \sum_{s=k}^{2k} \frac{f^{(s)}(x)}{s!} x^s
  \sum_{j=0}^k a(k, s, j) \frac{(\beta x)^j}{j!}.$$ -/
noncomputable def coeffC (β : ℝ) (k : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ s ∈ Finset.Icc k (2 * k),
    (iteratedDeriv s f x / (s.factorial : ℝ)) * x ^ s *
      ∑ j ∈ Finset.range (k + 1), (coeffA k s j : ℝ) * ((β * x) ^ j / (j.factorial : ℝ))

/-- Definitional unfolding of `coeffC`. -/
theorem coeffC_def (β : ℝ) (k : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    coeffC β k f x =
      ∑ s ∈ Finset.Icc k (2 * k),
        (iteratedDeriv s f x / (s.factorial : ℝ)) * x ^ s *
          ∑ j ∈ Finset.range (k + 1), (coeffA k s j : ℝ) * ((β * x) ^ j / (j.factorial : ℝ)) := by
  rfl

/-- Explicit $k = 0$ expansion coefficient $c_0^\beta(f, x) = f(x)$. -/
@[simp]
theorem coeffC_zero (β : ℝ) (f : ℝ → ℝ) (x : ℝ) : coeffC β 0 f x = f x := by
  rw [coeffC_def]
  have ha : coeffA 0 0 0 = 1 := by simp [coeffA_def]
  simp [ha]

private lemma stirlingFirstAssoc2_vals :
    Nat.stirlingFirstAssoc2 0 0 = 1 ∧
    Nat.stirlingFirstAssoc2 1 0 = 0 ∧
    Nat.stirlingFirstAssoc2 1 1 = 0 ∧
    Nat.stirlingFirstAssoc2 2 0 = 0 ∧
    Nat.stirlingFirstAssoc2 2 1 = 1 ∧
    Nat.stirlingFirstAssoc2 3 1 = 2 ∧
    Nat.stirlingFirstAssoc2 4 1 = 6 ∧
    Nat.stirlingFirstAssoc2 4 2 = 3 ∧
    Nat.stirlingFirstAssoc2 5 2 = 20 ∧
    Nat.stirlingFirstAssoc2 6 2 = 130 ∧
    Nat.stirlingFirstAssoc2 6 3 = 15 ∧
    Nat.stirlingFirstAssoc2 7 3 = 210 ∧
    Nat.stirlingFirstAssoc2 8 4 = 105 := by
  decide

private lemma coeffA_explicit_one_two :
    coeffA 1 1 0 = 0 ∧ coeffA 1 1 1 = 1 ∧
    coeffA 1 2 0 = 1 ∧ coeffA 1 2 1 = 0 ∧
    coeffA 2 2 0 = 0 ∧ coeffA 2 2 1 = 2 ∧ coeffA 2 2 2 = 2 ∧
    coeffA 2 3 0 = 2 ∧ coeffA 2 3 1 = 3 ∧ coeffA 2 3 2 = 0 ∧
    coeffA 2 4 0 = 3 ∧ coeffA 2 4 1 = 0 ∧ coeffA 2 4 2 = 0 := by
  decide

private lemma coeffA_explicit_three :
    coeffA 3 3 0 = 0 ∧ coeffA 3 3 1 = 6 ∧ coeffA 3 3 2 = 12 ∧ coeffA 3 3 3 = 6 ∧
    coeffA 3 4 0 = 6 ∧ coeffA 3 4 1 = 20 ∧ coeffA 3 4 2 = 12 ∧ coeffA 3 4 3 = 0 ∧
    coeffA 3 5 0 = 20 ∧ coeffA 3 5 1 = 15 ∧ coeffA 3 5 2 = 0 ∧ coeffA 3 5 3 = 0 ∧
    coeffA 3 6 0 = 15 ∧ coeffA 3 6 1 = 0 ∧ coeffA 3 6 2 = 0 ∧ coeffA 3 6 3 = 0 := by
  decide

private lemma coeffA_explicit_four :
    coeffA 4 4 0 = 0 ∧ coeffA 4 4 1 = 24 ∧ coeffA 4 4 2 = 72 ∧ coeffA 4 4 3 = 72 ∧
    coeffA 4 4 4 = 24 ∧
    coeffA 4 5 0 = 24 ∧ coeffA 4 5 1 = 130 ∧ coeffA 4 5 2 = 160 ∧ coeffA 4 5 3 = 60 ∧
    coeffA 4 5 4 = 0 ∧
    coeffA 4 6 0 = 130 ∧ coeffA 4 6 1 = 210 ∧ coeffA 4 6 2 = 90 ∧ coeffA 4 6 3 = 0 ∧
    coeffA 4 6 4 = 0 ∧
    coeffA 4 7 0 = 210 ∧ coeffA 4 7 1 = 105 ∧ coeffA 4 7 2 = 0 ∧ coeffA 4 7 3 = 0 ∧
    coeffA 4 7 4 = 0 ∧
    coeffA 4 8 0 = 105 ∧ coeffA 4 8 1 = 0 ∧ coeffA 4 8 2 = 0 ∧ coeffA 4 8 3 = 0 ∧
    coeffA 4 8 4 = 0 := by
  decide

/-- Explicit formula for $c_1^\beta(f, x) = \beta x^2 f'(x) + \frac{1}{2} x^2 f''(x)$. -/
theorem coeffC_one (β : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    coeffC β 1 f x = β * x ^ 2 * deriv f x + (1 / 2 : ℝ) * x ^ 2 * iteratedDeriv 2 f x := by
  rcases coeffA_explicit_one_two with ⟨h10, h11, h20, h21, _⟩
  rw [coeffC_def]
  rw [Finset.sum_Icc_succ_top (by norm_num), Finset.Icc_self, Finset.sum_singleton]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h10, h11, h20, h21,
    Nat.cast_zero, Nat.cast_one, Nat.factorial_zero, Nat.factorial_one, iteratedDeriv_one]
  norm_num [Nat.factorial]
  ring

/-- Explicit formula for $c_2^\beta(f, x)$. -/
theorem coeffC_two (β : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    coeffC β 2 f x =
      (β * x ^ 3 + (1 / 2 : ℝ) * β ^ 2 * x ^ 4) * iteratedDeriv 2 f x +
      ((1 / 3 : ℝ) * x ^ 3 + (1 / 2 : ℝ) * β * x ^ 4) * iteratedDeriv 3 f x +
      (1 / 8 : ℝ) * x ^ 4 * iteratedDeriv 4 f x := by
  rcases coeffA_explicit_one_two with
    ⟨_, _, _, _, h220, h221, h222, h230, h231, h232, h240, h241, h242⟩
  rw [coeffC_def]
  rw [Finset.sum_Icc_succ_top (by norm_num), Finset.sum_Icc_succ_top (by norm_num),
    Finset.Icc_self, Finset.sum_singleton]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    h220, h221, h222, h230, h231, h232, h240, h241, h242, Nat.cast_zero, Nat.cast_ofNat]
  norm_num [Nat.factorial]
  ring

/-- Explicit formula for $c_3^\beta(f, x)$. -/
theorem coeffC_three (β : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    coeffC β 3 f x =
      (β * x ^ 4 + β ^ 2 * x ^ 5 + (1 / 6 : ℝ) * β ^ 3 * x ^ 6) * iteratedDeriv 3 f x +
      (1 / 12 : ℝ) * (3 * x ^ 4 + 10 * β * x ^ 5 + 3 * β ^ 2 * x ^ 6) * iteratedDeriv 4 f x +
      (1 / 24 : ℝ) * (4 * x ^ 5 + 3 * β * x ^ 6) * iteratedDeriv 5 f x +
      (1 / 48 : ℝ) * x ^ 6 * iteratedDeriv 6 f x := by
  rcases coeffA_explicit_three with
    ⟨h30, h31, h32, h33, h40, h41, h42, h43, h50, h51, h52, h53, h60, h61, h62, h63⟩
  rw [coeffC_def]
  rw [Finset.sum_Icc_succ_top (by norm_num), Finset.sum_Icc_succ_top (by norm_num),
    Finset.sum_Icc_succ_top (by norm_num), Finset.Icc_self, Finset.sum_singleton]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    h30, h31, h32, h33, h40, h41, h42, h43, h50, h51, h52, h53, h60, h61, h62, h63,
    Nat.cast_zero, Nat.cast_ofNat]
  norm_num [Nat.factorial]
  ring

/-- Explicit formula for $c_4^\beta(f, x)$. -/
theorem coeffC_four (β : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    coeffC β 4 f x =
      (β * x ^ 5 + (3 / 2 : ℝ) * β ^ 2 * x ^ 6 + (1 / 2 : ℝ) * β ^ 3 * x ^ 7 +
        (1 / 24 : ℝ) * β ^ 4 * x ^ 8) * iteratedDeriv 4 f x +
      (1 / 60 : ℝ) * (12 * x ^ 5 + 65 * β * x ^ 6 + 40 * β ^ 2 * x ^ 7 + 5 * β ^ 3 * x ^ 8) *
        iteratedDeriv 5 f x +
      (1 / 144 : ℝ) * (26 * x ^ 6 + 42 * β * x ^ 7 + 9 * β ^ 2 * x ^ 8) *
        iteratedDeriv 6 f x +
      (1 / 48 : ℝ) * (2 * x ^ 7 + β * x ^ 8) * iteratedDeriv 7 f x +
      (1 / 384 : ℝ) * x ^ 8 * iteratedDeriv 8 f x := by
  rcases coeffA_explicit_four with
    ⟨h40, h41, h42, h43, h44, h50, h51, h52, h53, h54, h60, h61, h62, h63, h64,
      h70, h71, h72, h73, h74, h80, h81, h82, h83, h84⟩
  rw [coeffC_def]
  rw [Finset.sum_Icc_succ_top (by norm_num), Finset.sum_Icc_succ_top (by norm_num),
    Finset.sum_Icc_succ_top (by norm_num), Finset.sum_Icc_succ_top (by norm_num),
    Finset.Icc_self, Finset.sum_singleton]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    h40, h41, h42, h43, h44, h50, h51, h52, h53, h54, h60, h61, h62, h63, h64,
    h70, h71, h72, h73, h74, h80, h81, h82, h83, h84, Nat.cast_zero, Nat.cast_ofNat]
  norm_num [Nat.factorial]
  ring

end Coefficients

end Papers.arxiv_2509_12270

end
