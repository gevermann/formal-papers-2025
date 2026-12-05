module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Abhinav, Partha Guha, Indranil
   Mukherjee, "Quasi-integrability from PT-symmetry", arXiv:2510.05065 (v1),
   https://arxiv.org/abs/2510.05065. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2510_05065.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Continuity Laws, $\mathcal{PT}$-Asymptotic Conservation, and Spectral Reality (Introduction)

Formalizes the foundational conservation-law and spectral mechanisms in Section 1 (Introduction) of
`arXiv:2510.05065v1`, together with shared $\mathcal{PT}$-calculus lemmas used across the
hierarchy modules:

- Exact conservation $\frac{dQ}{dt} = 0$ from local continuity $\partial_t \rho + \partial_x j = 0$
  with matching boundary fluxes (`NEq7`).
- Anomalous charge variation $\frac{dQ_d}{dt} = \int_{-L}^L \mathcal{A}\,dx$ (`NEq9`, `Eq2`),
  space-time integral cancellation for $\mathcal{PT}$-odd anomalies (`NEq10`), and asymptotic
  charge equality $Q_d(T) = Q_d(-T)$ as $T \to \infty$.
- $\mathcal{PT}$-parity duality between $\mathcal{Y}$ and its spatial potential
  $\mathcal{X}(x, t) = \int_0^x \mathcal{Y}(y, t)\,dy$ with $\partial_x \mathcal{X} = \mathcal{Y}$
  (`Eq1`).
- Eigenvalue reality criteria for Hermitian (`NEq11`) and $\eta$-pseudo-Hermitian (`NEq12`)
  operators on complex Hilbert spaces and finite-dimensional matrices.

## Source correspondence

- `MS_arxiv_Final.tex` (`arXiv:2510.05065v1`), Section 1
  (Introduction, lines 73–118, equations `NEq7`, `NEq9`, `NEq10`, `Eq1`, `Eq2`, `NEq11`, `NEq12`).
-/

namespace Papers.arxiv_2510_05065

open Complex MeasureTheory intervalIntegral
open scoped ContDiff InnerProductSpace Matrix

public section

/-! ### Shared $\mathcal{PT}$-calculus and partial-derivative lemmas -/

/-- Complex conjugation commutes unconditionally with real-variable derivatives. -/
theorem deriv_star_uncond (f : ℝ → ℂ) (x : ℝ) :
    deriv (fun y : ℝ ↦ star (f y)) x = star (deriv f x) := by
  by_cases hf : DifferentiableAt ℝ f x
  · exact hf.hasDerivAt.star.deriv
  · have hns : ¬DifferentiableAt ℝ (fun y : ℝ ↦ star (f y)) x := fun hsf ↦
      hf (by simpa using hsf.hasDerivAt.star.differentiableAt)
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hns, star_zero]

/-- Complex conjugation commutes unconditionally with iterated real-variable derivatives. -/
theorem iteratedDeriv_star_uncond (n : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    iteratedDeriv n (fun y : ℝ ↦ star (f y)) x = star (iteratedDeriv n f x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hfun : iteratedDeriv n (fun y : ℝ ↦ star (f y)) =
        fun y : ℝ ↦ star (iteratedDeriv n f y) := funext ih
    rw [iteratedDeriv_succ, hfun, iteratedDeriv_succ, deriv_star_uncond]

/-- Constant multiplication commutes unconditionally with iterated real-variable derivatives. -/
theorem iteratedDeriv_const_mul_uncond (n : ℕ) (c : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    iteratedDeriv n (fun y : ℝ ↦ c * f y) x = c * iteratedDeriv n f x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hfun : iteratedDeriv n (fun y : ℝ ↦ c * f y) =
        fun y : ℝ ↦ c * iteratedDeriv n f y := funext ih
    rw [iteratedDeriv_succ, hfun, iteratedDeriv_succ, deriv_const_mul_field]

/-- Reflection-conjugation commutes with iterated derivatives up to $(-1)^n$. -/
theorem iteratedDeriv_pt_line (n : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    iteratedDeriv n (fun y : ℝ ↦ star (f (-y))) x =
      (-1 : ℂ) ^ n * star (iteratedDeriv n f (-x)) := by
  rw [iteratedDeriv_star_uncond, iteratedDeriv_comp_neg]
  simp [mul_comm]

/-- Spatial derivative of `ptScalar u` without differentiability assumptions. -/
theorem deriv_x_ptScalar_uncond (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    deriv (fun y ↦ ptScalar u y t) x = -star (deriv (fun y ↦ u y (-t)) (-x)) := by
  have hfun : (fun y ↦ ptScalar u y t) = fun y ↦ star (u (-y) (-t)) := funext fun _ ↦ rfl
  rw [hfun, deriv_star_uncond, ← iteratedDeriv_one,
    iteratedDeriv_comp_neg 1 (fun y ↦ u y (-t)) x, iteratedDeriv_one]
  simp

/-- Temporal derivative of `ptScalar u` without differentiability assumptions. -/
theorem deriv_t_ptScalar_uncond (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    deriv (fun s ↦ ptScalar u x s) t = -star (deriv (fun s ↦ u (-x) s) (-t)) := by
  have hfun : (fun s ↦ ptScalar u x s) = fun s ↦ star (u (-x) (-s)) := funext fun _ ↦ rfl
  rw [hfun, deriv_star_uncond, ← iteratedDeriv_one,
    iteratedDeriv_comp_neg 1 (fun s ↦ u (-x) s) t, iteratedDeriv_one]
  simp

/-- Higher-order spatial derivative of `ptScalar u` without differentiability assumptions. -/
theorem iteratedDeriv_x_ptScalar_uncond (n : ℕ) (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    iteratedDeriv n (fun y ↦ ptScalar u y t) x =
      (-1 : ℂ) ^ n * star (iteratedDeriv n (fun y ↦ u y (-t)) (-x)) := by
  have hfun : (fun y ↦ ptScalar u y t) = fun y ↦ star (u (-y) (-t)) := funext fun _ ↦ rfl
  rw [hfun, iteratedDeriv_star_uncond, iteratedDeriv_comp_neg n (fun y ↦ u y (-t)) x]
  simp

/-- The spatial derivative of a $\mathcal{PT}$-even scalar field is $\mathcal{PT}$-odd. -/
theorem isPTOddScalar_deriv_x {u : ℝ → ℝ → ℂ} (hu : IsPTEvenScalar u) :
    IsPTOddScalar (fun x t ↦ deriv (fun y ↦ u y t) x) := by
  intro x t
  have hpt : ptScalar u = u := funext fun y ↦ funext (hu y)
  have h := deriv_x_ptScalar_uncond u x t
  rw [hpt] at h
  simp only [ptScalar_apply]
  rw [h, neg_neg]

/-- The temporal derivative of a $\mathcal{PT}$-even scalar field is $\mathcal{PT}$-odd. -/
theorem isPTOddScalar_deriv_t {u : ℝ → ℝ → ℂ} (hu : IsPTEvenScalar u) :
    IsPTOddScalar (fun x t ↦ deriv (fun s ↦ u x s) t) := by
  intro x t
  have hpt : ptScalar u = u := funext fun y ↦ funext (hu y)
  have h := deriv_t_ptScalar_uncond u x t
  rw [hpt] at h
  simp only [ptScalar_apply]
  rw [h, neg_neg]

/-- Even-order spatial derivatives of a $\mathcal{PT}$-even scalar field are $\mathcal{PT}$-even. -/
theorem isPTEvenScalar_iteratedDeriv_even {u : ℝ → ℝ → ℂ} (hu : IsPTEvenScalar u)
    (k : ℕ) (hk : Even k) :
    IsPTEvenScalar (fun x t ↦ iteratedDeriv k (fun y ↦ u y t) x) := by
  intro x t
  have hpt : ptScalar u = u := funext fun y ↦ funext (hu y)
  have h := iteratedDeriv_x_ptScalar_uncond k u x t
  rw [hpt] at h
  have hst : star (iteratedDeriv k (fun y ↦ u y (-t)) (-x)) =
      (-1 : ℂ) ^ k * iteratedDeriv k (fun y ↦ u y t) x := by
    calc
      star (iteratedDeriv k (fun y ↦ u y (-t)) (-x))
        = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) *
            star (iteratedDeriv k (fun y ↦ u y (-t)) (-x)) := by
              rw [← mul_pow]; norm_num
      _ = (-1 : ℂ) ^ k * ((-1 : ℂ) ^ k *
            star (iteratedDeriv k (fun y ↦ u y (-t)) (-x))) := by ring
      _ = (-1 : ℂ) ^ k * iteratedDeriv k (fun y ↦ u y t) x := by rw [← h]
  rcases hk with ⟨m, rfl⟩
  have hpow : (-1 : ℂ) ^ (m + m) = 1 := by rw [← two_mul, pow_mul]; norm_num
  simp only [ptScalar_apply, hst, hpow, one_mul]

/-- Local regularity of iterated spatial derivatives of a `ContDiffAt ℝ n` slice. -/
theorem contDiffAt_iteratedDeriv_x {u : ℝ → ℝ → ℂ} {n k : ℕ} {x t : ℝ}
    (hu : ContDiffAt ℝ n (fun y ↦ u y t) x) (hkn : k ≤ n) :
    ContDiffAt ℝ (n - k) (iteratedDeriv k (fun y ↦ u y t)) x := by
  induction k generalizing n with
  | zero => simpa using hu
  | succ k ih =>
    have hk : k ≤ n := Nat.le_of_succ_le hkn
    have h1 : ContDiffAt ℝ (n - k) (iteratedDeriv k (fun y ↦ u y t)) x := ih hu hk
    have h1' : ContDiffAt ℝ (((n - k : ℕ) : WithTop ℕ∞))
        (iteratedDeriv k (fun y ↦ u y t)) x := by
      have hcast : ((n : WithTop ℕ∞) - (k : WithTop ℕ∞)) = ((n - k : ℕ) : WithTop ℕ∞) := by
        norm_cast
      rwa [← hcast]
    have hmn : ((n - (k + 1) : ℕ) : WithTop ℕ∞) + 1 ≤ ((n - k : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast (show (n - (k + 1)) + 1 ≤ n - k by omega)
    have h2 : ContDiffAt ℝ (n - (k + 1)) (deriv (iteratedDeriv k (fun y ↦ u y t))) x :=
      h1'.derivWithin hmn
    have hcast2 : ((n : WithTop ℕ∞) - ((k + 1 : ℕ) : WithTop ℕ∞)) =
        ((n - (k + 1) : ℕ) : WithTop ℕ∞) := by
      norm_cast
    rw [iteratedDeriv_succ, hcast2]
    exact h2

/-- Differentiability of iterated spatial derivatives of order `k < n`. -/
theorem differentiableAt_iteratedDeriv_x {u : ℝ → ℝ → ℂ} {n k : ℕ} {x t : ℝ}
    (hu : ContDiffAt ℝ n (fun y ↦ u y t) x) (hkn : k < n) :
    DifferentiableAt ℝ (iteratedDeriv k (fun y ↦ u y t)) x := by
  have h1 := contDiffAt_iteratedDeriv_x hu (Nat.le_of_lt hkn)
  have hne : ((n : WithTop ℕ∞) - (k : WithTop ℕ∞)) ≠ 0 := by
    have hcast : ((n : WithTop ℕ∞) - (k : WithTop ℕ∞)) = ((n - k : ℕ) : WithTop ℕ∞) := by
      norm_cast
    rw [hcast]
    exact_mod_cast (show n - k ≠ 0 by omega)
  exact h1.differentiableAt hne

/-- Joint smoothness of the spatial partial derivative of a `ContDiff ℝ (n + 1)` field. -/
theorem contDiff_partial_x {w : ℝ → ℝ → ℂ} {n : ℕ}
    (hw : ContDiff ℝ (n + 1) (fun p : ℝ × ℝ ↦ w p.1 p.2)) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ deriv (fun y ↦ w y p.2) p.1) := by
  have hfun : (fun p : ℝ × ℝ ↦ deriv (fun y ↦ w y p.2) p.1) =
      fun p ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ w q.1 q.2) p (1, 0) := by
    ext p
    have hlin : HasDerivAt (fun y : ℝ ↦ (y, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have hdiff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ w q.1 q.2) (p.1, p.2) :=
      (hw.differentiable (by simp)).differentiableAt
    exact (hdiff.hasFDerivAt.comp_hasDerivAt p.1 hlin).deriv
  rw [hfun]
  exact (hw.fderiv_right le_rfl).clm_apply contDiff_const

/-- Joint smoothness of the temporal partial derivative of a `ContDiff ℝ (n + 1)` field. -/
theorem contDiff_partial_t {w : ℝ → ℝ → ℂ} {n : ℕ}
    (hw : ContDiff ℝ (n + 1) (fun p : ℝ × ℝ ↦ w p.1 p.2)) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ deriv (fun s ↦ w p.1 s) p.2) := by
  have hfun : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ w p.1 s) p.2) =
      fun p ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ w q.1 q.2) p (0, 1) := by
    ext p
    have hlin : HasDerivAt (fun s : ℝ ↦ (p.1, s)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have hdiff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ w q.1 q.2) (p.1, p.2) :=
      (hw.differentiable (by simp)).differentiableAt
    exact (hdiff.hasFDerivAt.comp_hasDerivAt p.2 hlin).deriv
  rw [hfun]
  exact (hw.fderiv_right le_rfl).clm_apply contDiff_const

/-- Differentiability in time of a `ContDiff ℝ n` (`n ≠ 0`) space-time field. -/
theorem differentiableAt_eval_t {w : ℝ → ℝ → ℂ} {n : ℕ}
    (hw : ContDiff ℝ n (fun p : ℝ × ℝ ↦ w p.1 p.2)) (hn : n ≠ 0) (x t : ℝ) :
    DifferentiableAt ℝ (fun s ↦ w x s) t := by
  have hne : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hn
  have hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ w p.1 p.2) (x, t) :=
    (hw.differentiable hne).differentiableAt
  have hlin : HasDerivAt (fun s ↦ (x, s)) (0, 1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact hdiff.comp t hlin.differentiableAt

/-- Differentiability in space of a `ContDiff ℝ n` (`n ≠ 0`) space-time field. -/
theorem differentiableAt_eval_x {w : ℝ → ℝ → ℂ} {n : ℕ}
    (hw : ContDiff ℝ n (fun p : ℝ × ℝ ↦ w p.1 p.2)) (hn : n ≠ 0) (x t : ℝ) :
    DifferentiableAt ℝ (fun y ↦ w y t) x := by
  have hne : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hn
  have hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ w p.1 p.2) (x, t) :=
    (hw.differentiable hne).differentiableAt
  have hlin : HasDerivAt (fun y ↦ (y, t)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  exact hdiff.comp x hlin.differentiableAt

/-- Symmetry of mixed partial derivatives $\partial_t \partial_x w = \partial_x \partial_t w$ for
$C^2$ space-time fields. -/
theorem deriv_t_deriv_x_eq {w : ℝ → ℝ → ℂ}
    (hw : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ w p.1 p.2)) (x t : ℝ) :
    deriv (fun s ↦ deriv (fun y ↦ w y s) x) t =
      deriv (fun y ↦ deriv (fun s ↦ w y s) t) x := by
  let f : ℝ × ℝ → ℂ := fun p ↦ w p.1 p.2
  have hf : ContDiff ℝ 2 f := hw
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (le_refl 2)
  have hdx : ∀ y s : ℝ, deriv (fun z ↦ w z s) y = fderiv ℝ f (y, s) (1, 0) := by
    intro y s
    have hlin : HasDerivAt (fun z : ℝ ↦ (z, s)) (1, 0) y :=
      (hasDerivAt_id y).prodMk (hasDerivAt_const y s)
    exact ((hf.differentiable (by decide)).differentiableAt.hasFDerivAt.comp_hasDerivAt y
      hlin).deriv
  have hdt : ∀ y s : ℝ, deriv (fun r ↦ w y r) s = fderiv ℝ f (y, s) (0, 1) := by
    intro y s
    have hlin : HasDerivAt (fun r : ℝ ↦ (y, r)) (0, 1) s :=
      (hasDerivAt_const s y).prodMk (hasDerivAt_id s)
    exact ((hf.differentiable (by decide)).differentiableAt.hasFDerivAt.comp_hasDerivAt s
      hlin).deriv
  have hxt : deriv (fun s ↦ deriv (fun y ↦ w y s) x) t =
      fderiv ℝ (fderiv ℝ f) (x, t) (0, 1) (1, 0) := by
    have hfun : (fun s ↦ deriv (fun y ↦ w y s) x) =
        fun s ↦ (fderiv ℝ f (x, s)) (1, 0) := funext (fun s ↦ hdx x s)
    rw [hfun]
    have heval : HasFDerivAt (fun L : ℝ × ℝ →L[ℝ] ℂ ↦ L (1, 0))
        (ContinuousLinearMap.apply ℝ ℂ (1, 0)) (fderiv ℝ f (x, t)) :=
      (ContinuousLinearMap.apply ℝ ℂ (1, 0)).hasFDerivAt
    have hlin : HasDerivAt (fun s ↦ (x, s)) (0, 1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have hcomp := heval.comp_hasDerivAt t
      ((hf1.differentiable (by decide)).differentiableAt.hasFDerivAt.comp_hasDerivAt t hlin)
    exact hcomp.deriv
  have htx : deriv (fun y ↦ deriv (fun s ↦ w y s) t) x =
      fderiv ℝ (fderiv ℝ f) (x, t) (1, 0) (0, 1) := by
    have hfun : (fun y ↦ deriv (fun s ↦ w y s) t) =
        fun y ↦ (fderiv ℝ f (y, t)) (0, 1) := funext (fun y ↦ hdt y t)
    rw [hfun]
    have heval : HasFDerivAt (fun L : ℝ × ℝ →L[ℝ] ℂ ↦ L (0, 1))
        (ContinuousLinearMap.apply ℝ ℂ (0, 1)) (fderiv ℝ f (x, t)) :=
      (ContinuousLinearMap.apply ℝ ℂ (0, 1)).hasFDerivAt
    have hlin : HasDerivAt (fun y : ℝ ↦ (y, t)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
    have hcomp := heval.comp_hasDerivAt x
      ((hf1.differentiable (by decide)).differentiableAt.hasFDerivAt.comp_hasDerivAt x hlin)
    exact hcomp.deriv
  rw [hxt, htx]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)

/-! ### Continuity and $\mathcal{PT}$-asymptotic conservation (`NEq7`–`NEq10`, `Eq2`) -/

/-- Under the anomalous continuity equation $\partial_t \rho_d + \partial_x j_d = \mathcal{A}$
with matching boundary fluxes $j_d(L, t) = j_d(-L, t)$, the spatial integral
$Q_d(t) = \int_{-L}^L \rho_d(x, t)\,dx$ has time derivative $\int_{-L}^L \mathcal{A}(x, t)\,dx$
(`NEq9`, `Eq2`). -/
theorem hasDerivAt_integral_density_of_anomalous_continuity {rho j A : ℝ → ℝ → ℂ} {L t : ℝ}
    (hrho : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ rho p.1 p.2))
    (hj : ∀ x : ℝ, DifferentiableAt ℝ (fun y ↦ j y t) x)
    (hA_int : IntervalIntegrable (fun x ↦ A x t) volume (-L) L)
    (hcont_eq : ∀ x : ℝ, deriv (fun s ↦ rho x s) t + deriv (fun y ↦ j y t) x = A x t)
    (hflux : j L t = j (-L) t) :
    HasDerivAt (fun s ↦ ∫ x in (-L)..L, rho x s) (∫ x in (-L)..L, A x t) t := by
  have hrho_t : ContDiff ℝ 0 (fun p : ℝ × ℝ ↦ deriv (fun s ↦ rho p.1 s) p.2) :=
    contDiff_partial_t (n := 0) hrho
  have hf_cont : ContDiff ℝ 1 (Function.uncurry (fun s x ↦ rho x s)) :=
    hrho.comp (contDiff_snd.prodMk contDiff_fst)
  have h_leibniz_fderiv :=
    (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
      (f := fun s x ↦ rho x s) (x₀ := t) Filter.univ_mem hf_cont.contDiffOn
      (a := -L) (b := L)).hasDerivAt
  have h_fderiv_int : IntervalIntegrable (fun x ↦ fderiv ℝ (fun r ↦ rho x r) t) volume (-L) L := by
    have hcont_fd : Continuous fun x : ℝ ↦ fderiv ℝ (fun r ↦ rho x r) t := by
      have h1 : (fun x : ℝ ↦ fderiv ℝ (fun r ↦ rho x r) t) =
          fun x ↦ deriv (fun r ↦ rho x r) t • ContinuousLinearMap.toSpanSingleton ℝ (1 : ℂ) := by
        ext x
        rw [(differentiableAt_eval_t hrho (by decide) x t).hasDerivAt.hasFDerivAt.fderiv]
        simp
      rw [h1]
      exact (hrho_t.continuous.comp (continuous_id.prodMk continuous_const)).smul continuous_const
    exact hcont_fd.intervalIntegrable (-L) L
  have h_apply :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).intervalIntegral_comp_comm h_fderiv_int
  simp only [ContinuousLinearMap.apply_apply, fderiv_apply_one_eq_deriv] at h_apply
  have h_leibniz : HasDerivAt (fun s ↦ ∫ x in (-L)..L, rho x s)
      (∫ x in (-L)..L, deriv (fun s ↦ rho x s) t) t := by
    rw [← h_apply] at h_leibniz_fderiv
    exact h_leibniz_fderiv
  have h_j_int : IntervalIntegrable (fun x ↦ deriv (fun y ↦ j y t) x) volume (-L) L := by
    have heq : (fun x ↦ deriv (fun y ↦ j y t) x) = fun x ↦ A x t - deriv (fun s ↦ rho x s) t := by
      ext x
      linear_combination hcont_eq x
    rw [heq]
    have hrho_t_int : IntervalIntegrable (fun x ↦ deriv (fun s ↦ rho x s) t) volume (-L) L :=
      (hrho_t.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable (-L) L
    exact hA_int.sub hrho_t_int
  have h_ftc : (∫ x in (-L)..L, deriv (fun y ↦ j y t) x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ (hj x).hasDerivAt) h_j_int,
      hflux, sub_self]
  have h_split : (∫ x in (-L)..L, deriv (fun s ↦ rho x s) t) = ∫ x in (-L)..L, A x t := by
    have heq : (fun x ↦ deriv (fun s ↦ rho x s) t) =
        fun x ↦ A x t - deriv (fun y ↦ j y t) x := by
      ext x
      linear_combination hcont_eq x
    rw [heq, intervalIntegral.integral_sub hA_int h_j_int, h_ftc, sub_zero]
  rwa [h_split] at h_leibniz

/-- Exact charge conservation $\frac{d}{dt}\int_{-L}^L \rho\,dx = 0$ and $Q(T) = Q(-T)$ for the
local continuity equation $\partial_t \rho + \partial_x j = 0$ with matching boundary fluxes
(`NEq7`). -/
theorem exact_conservation_of_continuity {rho j : ℝ → ℝ → ℂ} {L : ℝ}
    (hrho : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ rho p.1 p.2))
    (hj : ∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ j y t) x)
    (hcont_eq : ∀ x t : ℝ, deriv (fun s ↦ rho x s) t + deriv (fun y ↦ j y t) x = 0)
    (hflux : ∀ t : ℝ, j L t = j (-L) t) :
    (∀ t : ℝ, deriv (fun s ↦ ∫ x in (-L)..L, rho x s) t = 0) ∧
      (∀ T : ℝ, (∫ x in (-L)..L, rho x T) = ∫ x in (-L)..L, rho x (-T)) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s ↦ ∫ x in (-L)..L, rho x s) 0 t := by
    intro t
    have h := hasDerivAt_integral_density_of_anomalous_continuity (A := fun _ _ ↦ 0)
      hrho (fun x ↦ hj x t) (intervalIntegrable_const (c := (0 : ℂ)))
      (fun x ↦ hcont_eq x t) (hflux t)
    simpa using h
  refine ⟨fun t ↦ (hd t).deriv, fun T ↦ ?_⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    (intervalIntegrable_const (c := (0 : ℂ))) (a := -T) (b := T)
  simp only [intervalIntegral.integral_zero] at hftc
  exact sub_eq_zero.mp hftc.symm

/-- Space-time integral cancellation on $[-L, L] \times [-T, T]$ for any continuous
$\mathcal{PT}$-odd real-valued integrand (`NEq10`). -/
theorem integral_Icc_ptOdd_eq_zero {f : ℝ → ℝ → ℝ}
    (hf_odd : IsPTOddReal f) (L T : ℝ) :
    ∫ t in (-T)..T, ∫ x in (-L)..L, f x t = 0 := by
  let g : ℝ → ℝ := fun t ↦ ∫ x in (-L)..L, f x t
  have hg_odd : ∀ t : ℝ, g (-t) = -g t := by
    intro t
    have hcomp := intervalIntegral.integral_comp_neg (f := fun x ↦ f x (-t)) (a := -L) (b := L)
    have heq : (fun x ↦ f (-x) (-t)) = fun x ↦ -f x t := by
      ext x
      exact hf_odd x t
    have hneg := intervalIntegral.integral_neg (μ := volume) (f := fun x ↦ f x t) (a := -L) (b := L)
    dsimp only [g]
    rw [← hneg, ← heq]
    simpa using hcomp.symm
  have houter := intervalIntegral.integral_comp_neg (f := g) (a := -T) (b := T)
  have houter_neg := intervalIntegral.integral_neg (μ := volume) (f := g) (a := -T) (b := T)
  have heq_g : (fun t ↦ g (-t)) = fun t ↦ -g t := funext hg_odd
  have hcancel : (∫ t in (-T)..T, g t) = -(∫ t in (-T)..T, g t) := by
    calc
      (∫ t in (-T)..T, g t) = ∫ t in (-T)..T, g (-t) := by
        rw [houter]
        simp
      _ = ∫ t in (-T)..T, -g t := by rw [heq_g]
      _ = -(∫ t in (-T)..T, g t) := houter_neg
  linarith

/-- Space-time integral cancellation on $[-L, L] \times [-T, T]$ for any continuous,
real-valued $\mathcal{PT}$-odd integrand (`NEq10`). -/
theorem integral_Icc_ptOddScalar_eq_zero {A : ℝ → ℝ → ℂ}
    (hA_cont : Continuous (fun p : ℝ × ℝ ↦ A p.1 p.2))
    (hA_real : ∀ x t : ℝ, (A x t).im = 0)
    (hA_odd : IsPTOddScalar A) (L T : ℝ) :
    ∫ t in (-T)..T, ∫ x in (-L)..L, A x t = 0 := by
  have hre_odd : IsPTOddReal (fun x t ↦ (A x t).re) := by
    intro x t
    have h := congrArg Complex.re (hA_odd x t)
    simpa [ptReal_apply, ptScalar_apply] using h
  have hre0 := integral_Icc_ptOdd_eq_zero hre_odd L T
  have h_inner_re : ∀ t : ℝ, (∫ x in (-L)..L, A x t).re = ∫ x in (-L)..L, (A x t).re := by
    intro t
    have h1 := intervalIntegral.intervalIntegral_re (f := fun x ↦ A x t) (μ := volume)
      ((hA_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable (-L) L)
    simpa using h1.symm
  have h_inner_im : ∀ t : ℝ, (∫ x in (-L)..L, A x t).im = 0 := by
    intro t
    have h1 := intervalIntegral.intervalIntegral_im (f := fun x ↦ A x t) (μ := volume)
      ((hA_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable (-L) L)
    have h0 : (∫ x in (-L)..L, RCLike.im (A x t)) = 0 := by
      have heq : (fun x : ℝ ↦ RCLike.im (A x t)) = fun _ ↦ 0 := funext fun x ↦ hA_real x t
      rw [heq, intervalIntegral.integral_zero (μ := volume)]
    simpa using h1.symm.trans h0
  have h_outer_int : IntervalIntegrable (fun t : ℝ ↦ ∫ x in (-L)..L, A x t) volume (-T) T := by
    have hcont : Continuous fun t : ℝ ↦ ∫ x in (-L)..L, A x t :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun t x ↦ A x t) (hA_cont.comp continuous_swap) (-L) L
    exact hcont.intervalIntegrable (-T) T
  apply Complex.ext
  · have h1 := intervalIntegral.intervalIntegral_re h_outer_int
    have h2 : (∫ t in (-T)..T, RCLike.re (∫ x in (-L)..L, A x t)) =
        ∫ t in (-T)..T, ∫ x in (-L)..L, (A x t).re :=
      intervalIntegral.integral_congr fun t _ ↦ h_inner_re t
    calc
      (∫ t in (-T)..T, ∫ x in (-L)..L, A x t).re
        = ∫ t in (-T)..T, RCLike.re (∫ x in (-L)..L, A x t) := h1.symm
      _ = ∫ t in (-T)..T, ∫ x in (-L)..L, (A x t).re := h2
      _ = 0 := hre0
  · have h1 := intervalIntegral.intervalIntegral_im h_outer_int
    have h2 : (∫ t in (-T)..T, RCLike.im (∫ x in (-L)..L, A x t)) = 0 := by
      have heq : (fun t : ℝ ↦ RCLike.im (∫ x in (-L)..L, A x t)) = fun _ ↦ 0 :=
        funext h_inner_im
      rw [heq, intervalIntegral.integral_zero (μ := volume)]
    exact h1.symm.trans h2

/-- **Asymptotic charge conservation (`NEq9`, `NEq10`, `Eq2`)**: whenever a deformed charge density
$\rho_d$ and flux $j_d$ satisfy $\partial_t \rho_d + \partial_x j_d = \mathcal{A}$ with matching
boundary fluxes $j_d(L, t) = j_d(-L, t)$ and continuous real-valued $\mathcal{PT}$-odd anomaly
$\mathcal{A}$, the charge $Q_d(t) = \int_{-L}^L \rho_d(x, t)\,dx$ satisfies $Q_d(T) = Q_d(-T)$ for
all $T \in \mathbb{R}$, and $\lim_{T \to \infty} (Q_d(T) - Q_d(-T)) = 0$. -/
theorem asymptotic_conservation_of_anomalous_continuity {rho j A : ℝ → ℝ → ℂ} {L : ℝ}
    (hrho : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ rho p.1 p.2))
    (hj : ∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ j y t) x)
    (hA_cont : Continuous (fun p : ℝ × ℝ ↦ A p.1 p.2))
    (hA_real : ∀ x t : ℝ, (A x t).im = 0)
    (hA_odd : IsPTOddScalar A)
    (hcont_eq : ∀ x t : ℝ, deriv (fun s ↦ rho x s) t + deriv (fun y ↦ j y t) x = A x t)
    (hflux : ∀ t : ℝ, j L t = j (-L) t) :
    (∀ T : ℝ, (∫ x in (-L)..L, rho x T) = ∫ x in (-L)..L, rho x (-T)) ∧
      Filter.Tendsto
        (fun T : ℝ ↦ (∫ x in (-L)..L, rho x T) - ∫ x in (-L)..L, rho x (-T))
        Filter.atTop (nhds 0) := by
  have hd : ∀ t : ℝ,
      HasDerivAt (fun s ↦ ∫ x in (-L)..L, rho x s) (∫ x in (-L)..L, A x t) t := by
    intro t
    exact hasDerivAt_integral_density_of_anomalous_continuity hrho (fun x ↦ hj x t)
      ((hA_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable (-L) L)
      (fun x ↦ hcont_eq x t) (hflux t)
  have hcont_int : Continuous fun t : ℝ ↦ ∫ x in (-L)..L, A x t :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t x ↦ A x t) (hA_cont.comp continuous_swap) (-L) L
  have hdiff : ∀ T : ℝ,
      (∫ x in (-L)..L, rho x T) - (∫ x in (-L)..L, rho x (-T)) = 0 := by
    intro T
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
      (hcont_int.intervalIntegrable (-T) T) (a := -T) (b := T)
    rw [integral_Icc_ptOddScalar_eq_zero hA_cont hA_real hA_odd L T] at hftc
    exact hftc.symm
  refine ⟨fun T ↦ sub_eq_zero.mp (hdiff T), ?_⟩
  have hzero_fn : (fun T : ℝ ↦ (∫ x in (-L)..L, rho x T) - ∫ x in (-L)..L, rho x (-T)) =
      fun _ ↦ 0 := funext hdiff
  rw [hzero_fn]
  exact tendsto_const_nhds

/-! ### Potential-anomaly $\mathcal{PT}$-duality $\mathcal{Y} = \partial_x \mathcal{X}$ (`Eq1`) -/

/-- If $\mathcal{X}$ is $\mathcal{PT}$-even, then $\mathcal{Y} = \partial_x \mathcal{X}$ is
$\mathcal{PT}$-odd (`Eq1`). -/
theorem isPTOddScalar_deriv_x_of_ptEven {X : ℝ → ℝ → ℂ} (hX : IsPTEvenScalar X) :
    IsPTOddScalar (fun x t ↦ deriv (fun y ↦ X y t) x) :=
  isPTOddScalar_deriv_x hX

/-- Conversely, for any continuous $\mathcal{PT}$-odd anomaly $\mathcal{Y}$, the spatial potential
$\mathcal{X}(x, t) = \int_0^x \mathcal{Y}(y, t)\,dy$ is $\mathcal{PT}$-even and satisfies
$\partial_x \mathcal{X}(x, t) = \mathcal{Y}(x, t)$ (`Eq1`, Section 2.3). -/
theorem exists_ptEven_potential_of_ptOdd {Y : ℝ → ℝ → ℂ}
    (hY_cont : Continuous (fun p : ℝ × ℝ ↦ Y p.1 p.2))
    (hY_odd : IsPTOddScalar Y) :
    let X : ℝ → ℝ → ℂ := fun x t ↦ ∫ y in (0 : ℝ)..x, Y y t
    IsPTEvenScalar X ∧ ∀ x t : ℝ, deriv (fun y ↦ X y t) x = Y x t := by
  intro X
  refine ⟨?_, ?_⟩
  · intro x t
    have hcomp := intervalIntegral.integral_comp_neg (f := fun y ↦ Y y (-t)) (a := (0 : ℝ)) (b := x)
    rw [neg_zero] at hcomp
    have hstar : star (∫ y in (0 : ℝ)..x, Y (-y) (-t)) =
        ∫ y in (0 : ℝ)..x, star (Y (-y) (-t)) := by
      simpa [Complex.star_def] using
        (intervalIntegral.intervalIntegral_conj (f := fun y ↦ Y (-y) (-t)) (a := 0) (b := x)
          (μ := volume)).symm
    have heq : (fun y : ℝ ↦ star (Y (-y) (-t))) = fun y : ℝ ↦ -Y y t := by
      ext y
      exact hY_odd y t
    have hneg :=
      intervalIntegral.integral_neg (μ := volume) (f := fun y ↦ Y y t) (a := (0 : ℝ)) (b := x)
    simp only [ptScalar_apply, X]
    change star (∫ y in (0 : ℝ)..(-x), Y y (-t)) = ∫ y in (0 : ℝ)..x, Y y t
    rw [intervalIntegral.integral_symm (-x) 0, ← hcomp, star_neg, hstar]
    have hcongr : (∫ y in (0 : ℝ)..x, star (Y (-y) (-t))) = ∫ y in (0 : ℝ)..x, -Y y t :=
      intervalIntegral.integral_congr fun y _ ↦ congrFun heq y
    rw [hcongr, hneg, neg_neg]
  · intro x t
    have hY_slice : Continuous (fun y : ℝ ↦ Y y t) :=
      hY_cont.comp (continuous_id.prodMk continuous_const)
    exact (intervalIntegral.integral_hasDerivAt_right (hY_slice.intervalIntegrable 0 x)
      (hY_slice.stronglyMeasurableAtFilter volume (nhds x)) hY_slice.continuousAt).deriv

/-! ### Hermitian and pseudo-Hermitian eigenvalue reality (`NEq11`, `NEq12`) -/

/-- **Hermitian eigenvalue reality (`NEq11`)**: on a complex Hilbert space $E$, if
$H |\psi\rangle = E |\psi\rangle$, then
$\langle \psi | H | \psi \rangle - \langle \psi | H^\dagger | \psi \rangle =
(E - E^*) \langle \psi | \psi \rangle$;
when $H$ is self-adjoint ($H^\dagger = H$) and $|\psi\rangle \neq 0$, $E \in \mathbb{R}$. -/
theorem hermitian_eigenvalue_inner_identity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (H : E →L[ℂ] E) (psi : E) (ev : ℂ)
    (heig : H psi = ev • psi) :
    ⟪psi, H psi⟫_ℂ - ⟪psi, ContinuousLinearMap.adjoint H psi⟫_ℂ =
      (ev - star ev) * ⟪psi, psi⟫_ℂ := by
  calc
    ⟪psi, H psi⟫_ℂ - ⟪psi, ContinuousLinearMap.adjoint H psi⟫_ℂ
      = ⟪psi, H psi⟫_ℂ - ⟪H psi, psi⟫_ℂ := by
          rw [ContinuousLinearMap.adjoint_inner_right H psi psi]
    _ = ⟪psi, ev • psi⟫_ℂ - ⟪ev • psi, psi⟫_ℂ := by rw [heig]
    _ = (ev - star ev) * ⟪psi, psi⟫_ℂ := by
          rw [inner_smul_right, inner_smul_left, starRingEnd_apply]
          ring

/-- Corollary of `NEq11`: every eigenvalue of a self-adjoint operator on a complex Hilbert space
with nonzero eigenvector is real. -/
theorem IsSelfAdjoint.eigenvalue_im_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {psi : E} (hpsi : psi ≠ 0) {ev : ℂ} (heig : H psi = ev • psi) :
    ev.im = 0 := by
  have hid := hermitian_eigenvalue_inner_identity H psi ev heig
  have hadj : ContinuousLinearMap.adjoint H = H := hH
  rw [hadj, sub_self] at hid
  have hnorm_ne : ⟪psi, psi⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hpsi
  rcases mul_eq_zero.mp hid.symm with hev | h0
  · have him := congrArg Complex.im hev
    simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at him
    linarith
  · exact absurd h0 hnorm_ne

/-- **Pseudo-Hermitian eigenvalue reality (`NEq12`)**: on a complex Hilbert space $E$, if
$H^\dagger \eta = \eta H$ with self-adjoint metric $\eta$ and $H |\psi\rangle = E |\psi\rangle$,
then $(E - E^*) \langle \psi | \eta | \psi \rangle = 0$. Hence $E \in \mathbb{R}$ whenever
$\langle \psi | \eta | \psi \rangle \neq 0$ (symmetric phase), whereas $E \notin \mathbb{R}$ forces
$\langle \psi | \eta | \psi \rangle = 0$ (broken phase). -/
theorem pseudoHermitian_eigenvalue_inner_identity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (H eta : E →L[ℂ] E)
    (hpseudo : ContinuousLinearMap.adjoint H * eta = eta * H)
    (psi : E) (ev : ℂ) (heig : H psi = ev • psi) :
    (ev - star ev) * ⟪psi, eta psi⟫_ℂ = 0 := by
  have h1 : ⟪psi, (eta * H) psi⟫_ℂ = ev * ⟪psi, eta psi⟫_ℂ := by
    change ⟪psi, eta (H psi)⟫_ℂ = ev * ⟪psi, eta psi⟫_ℂ
    rw [heig, map_smul, inner_smul_right]
  have h2 : ⟪psi, (ContinuousLinearMap.adjoint H * eta) psi⟫_ℂ = star ev * ⟪psi, eta psi⟫_ℂ := by
    calc
      ⟪psi, (ContinuousLinearMap.adjoint H * eta) psi⟫_ℂ
        = ⟪psi, ContinuousLinearMap.adjoint H (eta psi)⟫_ℂ := rfl
      _ = ⟪H psi, eta psi⟫_ℂ := ContinuousLinearMap.adjoint_inner_right H psi (eta psi)
      _ = ⟪ev • psi, eta psi⟫_ℂ := by rw [heig]
      _ = star ev * ⟪psi, eta psi⟫_ℂ := by rw [inner_smul_left, starRingEnd_apply]
  have heq : ev * ⟪psi, eta psi⟫_ℂ = star ev * ⟪psi, eta psi⟫_ℂ := by
    rw [← h1, ← h2, hpseudo]
  linear_combination heq

/-- Matrix $\eta$-pseudo-Hermiticity: $\eta$ is invertible and Hermitian ($\eta^\dagger = \eta$),
and $H^\dagger \eta = \eta H$ (`NEq12`). -/
def IsMatrixPseudoHermitianWith {n : Type*} [Fintype n] [DecidableEq n]
    (H eta : Matrix n n ℂ) : Prop :=
  IsUnit eta ∧ etaᴴ = eta ∧ Hᴴ * eta = eta * H

/-- Indefinite Krein sesquilinear form $\langle u, \eta v \rangle$ induced by a metric matrix
$\eta$ (`NEq12`). -/
def kreinSesqForm {n : Type*} [Fintype n] (eta : Matrix n n ℂ) (u v : n → ℂ) : ℂ :=
  dotProduct (star u) (eta *ᵥ v)

/-- Finite-dimensional matrix specialization of `NEq12` using `IsMatrixPseudoHermitianWith`
and `kreinSesqForm`: if $H$ is $\eta$-pseudo-Hermitian and $H v = E v$ ($v \neq 0$), then
$(E - E^*) \langle v, \eta v \rangle = 0$ and $E^*$ is also a vector eigenvalue of $H$. -/
theorem matrix_pseudoHermitian_eigenvalue_krein_identity {n : Type*} [Fintype n] [DecidableEq n]
    {H eta : Matrix n n ℂ} (hpseudo : IsMatrixPseudoHermitianWith H eta)
    {v : n → ℂ} (hv : v ≠ 0) {ev : ℂ} (heig : H *ᵥ v = ev • v) :
    (ev - star ev) * kreinSesqForm eta v v = 0 ∧
      ∃ w ≠ 0, H *ᵥ w = (star ev) • w := by
  have h1 : kreinSesqForm eta v (H *ᵥ v) = ev * kreinSesqForm eta v v := by
    simp only [kreinSesqForm, heig, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  have h2 : kreinSesqForm eta v (H *ᵥ v) = star ev * kreinSesqForm eta v v := by
    have hadj : dotProduct (star v) (Hᴴ *ᵥ (eta *ᵥ v)) =
        dotProduct (star (H *ᵥ v)) (eta *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
        star_sum, star_mul']
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    calc
      kreinSesqForm eta v (H *ᵥ v)
        = dotProduct (star v) ((eta * H) *ᵥ v) := by
            simp only [kreinSesqForm, Matrix.mulVec_mulVec]
      _ = dotProduct (star v) ((Hᴴ * eta) *ᵥ v) := by rw [hpseudo.2.2]
      _ = dotProduct (star v) (Hᴴ *ᵥ (eta *ᵥ v)) := by rw [Matrix.mulVec_mulVec]
      _ = dotProduct (star (H *ᵥ v)) (eta *ᵥ v) := hadj
      _ = star ev * kreinSesqForm eta v v := by
            simp only [kreinSesqForm, heig, Pi.star_def, star_smul, smul_dotProduct, smul_eq_mul]
  have hkrein : (ev - star ev) * kreinSesqForm eta v v = 0 := by
    linear_combination h1.symm.trans h2
  have hmul_zero : (H - ev • (1 : Matrix n n ℂ)) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, sub_self]
  have hdet0 : (H - ev • (1 : Matrix n n ℂ)).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, hmul_zero⟩
  have hconj_eq : Hᴴ - (star ev) • (1 : Matrix n n ℂ) = (H - ev • (1 : Matrix n n ℂ))ᴴ := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  have hdet_conj0 : (Hᴴ - (star ev) • (1 : Matrix n n ℂ)).det = 0 := by
    rw [hconj_eq, Matrix.det_conjTranspose, hdet0, star_zero]
  have hinter : (Hᴴ - (star ev) • (1 : Matrix n n ℂ)) * eta =
      eta * (H - (star ev) • (1 : Matrix n n ℂ)) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, hpseudo.2.2, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one]
  have hdet_mul := congrArg Matrix.det hinter
  rw [Matrix.det_mul, Matrix.det_mul, hdet_conj0, zero_mul] at hdet_mul
  have heta_ne : eta.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det eta).mp hpseudo.1).ne_zero
  have hdet_star0 : (H - (star ev) • (1 : Matrix n n ℂ)).det = 0 :=
    (mul_eq_zero.mp hdet_mul.symm).resolve_left heta_ne
  obtain ⟨w, hw_ne, hw_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_star0
  refine ⟨hkrein, w, hw_ne, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hw_eq
  exact hw_eq

end

end Papers.arxiv_2510_05065
