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

public import Papers.arxiv_2510_05065.IntroConservation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# $\mathcal{PT}$-Induced Quasi-Conservation in the Quasi-NLS System (Subsection 2.2)

Formalizes the local quasi-NLS charge-variation and conservation results in Subsection 2.2 of
`arXiv:2510.05065v1`: $\mathcal{PT}$-covariance of the quasi-NLS equation (`E66`), exact time
variations of the first three quasi-conserved charges (`E68`, `E70`), $\mathcal{PT}$-oddness of
their anomalous integrands, and end-to-end asymptotic charge conservation (`NEq10`).

## Main declarations

- `ptScalar_quasiNLSResidual`, `isPTEvenScalar_anomaly_of_quasiNLS_ptEven`,
  `isPTOddScalar_anomaly_of_quasiNLS_ptOdd`: $\mathcal{PT}$-covariance of `E66` and anomaly parity.
- `deriv_t_nlsCharge1_density`, `deriv_t_nlsCharge2_density`, `deriv_t_nlsCharge3_density`:
  flux-divergence identities for the first three quasi-NLS charges (`E68`, `E70`).
- `isPTOddReal_nlsAnomaly1`, `isPTOddReal_nlsAnomaly2`, `isPTOddReal_nlsAnomaly3`:
  $\mathcal{PT}$-oddness of the first three anomalous integrands (`E70`).
- `asymptotic_conservation_nlsCharge1`, `asymptotic_conservation_nlsCharge2`,
  `asymptotic_conservation_nlsCharge3`: end-to-end asymptotic conservation $Q_d^k(T) = Q_d^k(-T)$
  (`E68`, `E70`, `NEq10`).

## Source correspondence

- `MS_arxiv_Final.tex` (`arXiv:2510.05065v1`), Subsection 2.2
  (`\label{Se2}`, lines 249–280, equations `E66`, `E68`, `E70`, `NEq10`).
-/

namespace Papers.arxiv_2510_05065

open Complex MeasureTheory intervalIntegral

public section

/-! ### Local calculus and $\mathcal{PT}$-parity helpers -/

private lemma hasDerivAt_star_eval {f : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun y : ℝ ↦ star (f y)) (star (deriv f x)) x :=
  hf.hasDerivAt.star

private lemma hasDerivAt_star_mul {f g : ℝ → ℂ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    HasDerivAt (fun y ↦ star (f y) * g y)
      (star (deriv f x) * g x + star (f x) * deriv g x) x :=
  (hasDerivAt_star_eval hf).mul hg.hasDerivAt

private lemma hasDerivAt_mul_star {f g : ℝ → ℂ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    HasDerivAt (fun y ↦ f y * star (g y))
      (deriv f x * star (g x) + f x * star (deriv g x)) x :=
  hf.hasDerivAt.mul (hasDerivAt_star_eval hg)

private lemma deriv_deriv_x_eq_iteratedDeriv2 (f : ℝ → ℂ) (x : ℝ) :
    deriv (deriv f) x = iteratedDeriv 2 f x := by
  rw [← iteratedDeriv_one (f := f), ← iteratedDeriv_succ]

private lemma ptEven_apply_neg {u : ℝ → ℝ → ℂ} (hu : IsPTEvenScalar u) (x t : ℝ) :
    u (-x) (-t) = star (u x t) := by
  simpa [ptScalar_apply] using congrArg star (hu x t)

private lemma normSq_fun_eq (f : ℝ → ℂ) :
    (fun y ↦ (Complex.normSq (f y) : ℂ)) = fun y ↦ star (f y) * f y := by
  ext y; rw [mul_comm, ← Complex.mul_conj]; simp

private lemma deriv_normSq_eval {f : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    deriv (fun y ↦ (Complex.normSq (f y) : ℂ)) x =
      star (deriv f x) * f x + star (f x) * deriv f x := by
  rw [normSq_fun_eq, (hasDerivAt_star_mul hf hf).deriv]

private lemma deriv_normSq_sq_eval {f : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    deriv (fun y ↦ (Complex.normSq (f y) : ℂ) ^ 2) x =
      2 * (star (f x) * f x) * (star (deriv f x) * f x + star (f x) * deriv f x) := by
  have hfun : (fun y ↦ (Complex.normSq (f y) : ℂ) ^ 2) = fun y ↦ (star (f y) * f y) ^ 2 :=
    funext fun y ↦ congrArg (· ^ 2) (congrFun (normSq_fun_eq f) y)
  have hd : deriv (fun y ↦ (star (f y) * f y) ^ 2) x =
      (2 : ℕ) * (star (f x) * f x) ^ (2 - 1) *
        (star (deriv f x) * f x + star (f x) * deriv f x) :=
    ((hasDerivAt_star_mul hf hf).pow 2).deriv
  rw [hfun, hd]; norm_num

private lemma differentiableAt_normSq {f : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y ↦ (Complex.normSq (f y) : ℂ)) x := by
  rw [normSq_fun_eq]; exact (hasDerivAt_star_eval hf).differentiableAt.mul hf

private lemma differentiableAt_normSq_sq {f : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y ↦ (Complex.normSq (f y) : ℂ) ^ 2) x :=
  (differentiableAt_normSq hf).pow 2

private lemma contDiff1_normSq {f : ℝ → ℝ → ℂ} (hf : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ f p.1 p.2)) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (Complex.normSq (f p.1 p.2) : ℂ)) := by
  have hfn : (fun p : ℝ × ℝ ↦ (Complex.normSq (f p.1 p.2) : ℂ)) =
      fun p ↦ star (f p.1 p.2) * f p.1 p.2 :=
    funext fun p ↦ congrFun (normSq_fun_eq (fun y ↦ f y p.2)) p.1
  rw [hfn]; exact ((Complex.conjCLE.contDiff).comp hf).mul hf

private lemma hasDerivAt_nlsRho2_x {f : ℝ → ℂ} {x : ℝ}
    (h0 : DifferentiableAt ℝ f x) (h1 : DifferentiableAt ℝ (deriv f) x) :
    HasDerivAt (fun y ↦ star (f y) * deriv f y - f y * star (deriv f y))
      ((star (deriv f x) * deriv f x + star (f x) * iteratedDeriv 2 f x) -
        (deriv f x * star (deriv f x) + f x * star (iteratedDeriv 2 f x))) x := by
  have hsub := (hasDerivAt_star_mul h0 h1).sub (hasDerivAt_mul_star h0 h1)
  rwa [deriv_deriv_x_eq_iteratedDeriv2] at hsub

private lemma neg_I_mul_I : (-I : ℂ) * I = 1 := by
  calc (-I : ℂ) * I = -(I ^ 2) := by ring
  _ = 1 := by rw [Complex.I_sq]; ring

private lemma two_im_eq_I_mul_sub (z : ℂ) : ((2 * Complex.im z : ℝ) : ℂ) = I * (star z - z) := by
  apply Complex.ext <;> simp [two_mul]

private lemma two_re_eq_add_star (z : ℂ) : ((2 * Complex.re z : ℝ) : ℂ) = z + star z := by
  apply Complex.ext <;> simp [two_mul]

private lemma nls_qt_eq {kappa : ℝ} {q Y : ℝ → ℝ → ℂ} {x t : ℝ}
    (hres : quasiNLSResidual kappa q Y x t = 0) :
    deriv (fun s ↦ q x s) t =
      I * ((1 / 2 : ℂ) * iteratedDeriv 2 (fun y ↦ q y t) x -
        (kappa : ℂ) * (q x t * star (q x t)) * q x t - Y x t) := by
  rw [quasiNLSResidual_def, congrFun (normSq_fun_eq (fun y ↦ q y t)) x] at hres
  linear_combination (-I) * hres - deriv (fun s ↦ q x s) t * neg_I_mul_I

private lemma nls_qts_eq {kappa : ℝ} {q Y : ℝ → ℝ → ℂ} {x t : ℝ}
    (hres : quasiNLSResidual kappa q Y x t = 0) :
    star (deriv (fun s ↦ q x s) t) =
      (-I) * ((1 / 2 : ℂ) * star (iteratedDeriv 2 (fun y ↦ q y t) x) -
        (kappa : ℂ) * (q x t * star (q x t)) * star (q x t) - star (Y x t)) := by
  have hc := congrArg star (nls_qt_eq hres)
  simp only [star_mul, star_sub, Complex.star_def, Complex.conj_I, star_div₀, star_one,
    star_ofNat, Complex.conj_ofReal] at hc
  simpa [mul_comm] using hc

private lemma contDiff3_slices {q : ℝ → ℝ → ℂ}
    (hq : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ q p.1 p.2)) (x t : ℝ) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ q p.1 p.2) ∧
    DifferentiableAt ℝ (fun s ↦ q x s) t ∧
    DifferentiableAt ℝ (fun s ↦ deriv (fun z ↦ q z s) x) t ∧
    DifferentiableAt ℝ (fun y ↦ q y t) x ∧
    DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ q z t) y) x ∧
    DifferentiableAt ℝ (fun y ↦ deriv (fun r ↦ q y r) t) x := by
  have hq_x : ContDiffAt ℝ 3 (fun y ↦ q y t) x :=
    (hq.comp (contDiff_id.prodMk contDiff_const)).contDiffAt
  have h0 := differentiableAt_iteratedDeriv_x hq_x (by decide : 0 < 3)
  have h1 := differentiableAt_iteratedDeriv_x hq_x (by decide : 1 < 3)
  rw [iteratedDeriv_zero] at h0; rw [iteratedDeriv_one] at h1
  exact ⟨hq.of_le (by decide), differentiableAt_eval_t hq (by decide) x t,
    differentiableAt_eval_t (w := fun y s ↦ deriv (fun z ↦ q z s) y)
      (contDiff_partial_x hq) (by decide) x t, h0, h1,
    differentiableAt_eval_x (w := fun y s ↦ deriv (fun r ↦ q y r) s)
      (contDiff_partial_t hq) (by decide) x t⟩

/-! ### $\mathcal{PT}$-covariance of the quasi-NLS equation (`E66`) -/

/-- The quasi-NLS residual is covariant under $\mathcal{PT}$-conjugation (`E66`). -/
theorem ptScalar_quasiNLSResidual (kappa : ℝ) (q Y : ℝ → ℝ → ℂ) (x t : ℝ) :
    ptScalar (quasiNLSResidual kappa q Y) x t =
      quasiNLSResidual kappa (ptScalar q) (ptScalar Y) x t := by
  rw [ptScalar_apply, quasiNLSResidual_def, quasiNLSResidual_def,
    deriv_t_ptScalar_uncond, iteratedDeriv_x_ptScalar_uncond, ptScalar_apply, ptScalar_apply]
  have hpow : (-1 : ℂ) ^ 2 = 1 := by norm_num
  simp only [star_sub, star_add, star_mul, Complex.star_def, Complex.conj_I, star_div₀,
    star_one, star_ofNat, Complex.conj_ofReal, Complex.normSq_conj, hpow]
  ring

/-- In the symmetric phase $q_d^{\mathcal{PT}} = q_d$, any solution of the quasi-NLS equation
forces the anomaly $\mathcal{Y}$ to be $\mathcal{PT}$-even (`E66`). -/
theorem isPTEvenScalar_anomaly_of_quasiNLS_ptEven {kappa : ℝ} {q Y : ℝ → ℝ → ℂ}
    (hres : ∀ x t : ℝ, quasiNLSResidual kappa q Y x t = 0)
    (hq_even : IsPTEvenScalar q) :
    IsPTEvenScalar Y := by
  intro x t
  have hpt_q : ptScalar q = q := funext fun y ↦ funext (hq_even y)
  have hpt_res : ptScalar (quasiNLSResidual kappa q Y) x t = 0 := by
    simp [ptScalar_apply, hres (-x) (-t)]
  rw [ptScalar_quasiNLSResidual, hpt_q, quasiNLSResidual_def] at hpt_res
  have h0 := hres x t; rw [quasiNLSResidual_def] at h0
  linear_combination h0 - hpt_res

/-- In the antisymmetric phase $q_d^{\mathcal{PT}} = -q_d$, any solution of the quasi-NLS equation
forces the anomaly $\mathcal{Y}$ to be $\mathcal{PT}$-odd (`E66`). -/
theorem isPTOddScalar_anomaly_of_quasiNLS_ptOdd {kappa : ℝ} {q Y : ℝ → ℝ → ℂ}
    (hres : ∀ x t : ℝ, quasiNLSResidual kappa q Y x t = 0)
    (hq_odd : IsPTOddScalar q) :
    IsPTOddScalar Y := by
  intro x t
  have hpt_q : ptScalar q = -q := funext fun y ↦ funext (hq_odd y)
  have hpt_res : ptScalar (quasiNLSResidual kappa q Y) x t = 0 := by
    simp [ptScalar_apply, hres (-x) (-t)]
  have hdt : deriv (fun s ↦ (-q) x s) t = -deriv (fun s ↦ q x s) t := by
    rw [show (fun s ↦ (-q) x s) = fun s ↦ (-1 : ℂ) * q x s from funext fun _ ↦ by simp,
      deriv_const_mul_field]; ring
  have hd2 : iteratedDeriv 2 (fun y ↦ (-q) y t) x = -iteratedDeriv 2 (fun y ↦ q y t) x := by
    rw [show (fun y ↦ (-q) y t) = fun y ↦ (-1 : ℂ) * q y t from funext fun _ ↦ by simp,
      iteratedDeriv_const_mul_uncond]; ring
  rw [ptScalar_quasiNLSResidual, hpt_q, quasiNLSResidual_def, hdt, hd2] at hpt_res
  simp only [Pi.neg_apply, Complex.normSq_neg] at hpt_res
  have h0 := hres x t; rw [quasiNLSResidual_def] at h0
  linear_combination -h0 - hpt_res

/-! ### Quasi-NLS charge variations (`E68`, `E70`) and asymptotic conservation -/

private noncomputable abbrev nlsJ1 (q : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  (I / 2 : ℂ) * (star (q x t) * deriv (fun z ↦ q z t) x -
    q x t * star (deriv (fun z ↦ q z t) x))

private noncomputable abbrev nlsRho2 (q : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  star (q x t) * deriv (fun y ↦ q y t) x - q x t * star (deriv (fun y ↦ q y t) x)

private noncomputable abbrev nlsJ2 (kappa : ℝ) (q : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  star (q x t) * deriv (fun s ↦ q x s) t - q x t * star (deriv (fun s ↦ q x s) t) -
    I * (Complex.normSq (deriv (fun z ↦ q z t) x) : ℂ) +
    I * (kappa : ℂ) * (Complex.normSq (q x t) : ℂ) ^ 2

private noncomputable abbrev nlsRho3 (kappa : ℝ) (q : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  (1 / 2 : ℂ) * ((Complex.normSq (deriv (fun y ↦ q y t) x) : ℂ) +
    (kappa : ℂ) * (Complex.normSq (q x t) : ℂ) ^ 2)

private noncomputable abbrev nlsJ3 (q : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  (1 / 2 : ℂ) * (star (deriv (fun s ↦ q x s) t) * deriv (fun z ↦ q z t) x +
    deriv (fun s ↦ q x s) t * star (deriv (fun z ↦ q z t) x))

/-- First quasi-NLS charge variation $\partial_t |q_d|^2 = \partial_x(\dots) +
2\,\mathrm{Im}(q_d^* \mathcal{Y})$ (`E70` line 1). -/
theorem deriv_t_nlsCharge1_density {kappa : ℝ} {q Y : ℝ → ℝ → ℂ} {x t : ℝ}
    (hres : quasiNLSResidual kappa q Y x t = 0)
    (hq_t : DifferentiableAt ℝ (fun s ↦ q x s) t)
    (hq_x : ContDiffAt ℝ 2 (fun y ↦ q y t) x) :
    deriv (fun s ↦ (Complex.normSq (q x s) : ℂ)) t =
      deriv (fun y ↦ (I / 2 : ℂ) * (star (q y t) * deriv (fun z ↦ q z t) y -
        q y t * star (deriv (fun z ↦ q z t) y))) x +
      ((2 * Complex.im (star (q x t) * Y x t) : ℝ) : ℂ) := by
  have h0 := differentiableAt_iteratedDeriv_x hq_x (by decide : 0 < 2)
  have h1 := differentiableAt_iteratedDeriv_x hq_x (by decide : 1 < 2)
  rw [iteratedDeriv_zero] at h0; rw [iteratedDeriv_one] at h1
  have him : ((2 * Complex.im (star (q x t) * Y x t) : ℝ) : ℂ) =
      I * (q x t * star (Y x t) - star (q x t) * Y x t) := by
    rw [two_im_eq_I_mul_sub]; simp only [star_mul, star_star]; ring
  change deriv (fun s ↦ (Complex.normSq (q x s) : ℂ)) t = deriv (fun y ↦ nlsJ1 q y t) x + _
  rw [deriv_normSq_eval hq_t, ((hasDerivAt_nlsRho2_x h0 h1).const_mul (I / 2 : ℂ)).deriv,
    him, nls_qts_eq hres, nls_qt_eq hres]; ring

/-- Second quasi-NLS charge variation $\partial_t (q_d^* q_{d,x} - q_d q_{d,x}^*) =
\partial_x(\dots) + 4i\,\mathrm{Re}(q_{d,x} \mathcal{Y}^*)$ (`E70` line 2). -/
theorem deriv_t_nlsCharge2_density {kappa : ℝ} {q Y : ℝ → ℝ → ℂ} {x t : ℝ}
    (hres : ∀ y : ℝ, quasiNLSResidual kappa q Y y t = 0)
    (hq : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ q p.1 p.2)) :
    deriv (fun s ↦ star (q x s) * deriv (fun y ↦ q y s) x -
        q x s * star (deriv (fun y ↦ q y s) x)) t =
      deriv (fun y ↦
        star (q y t) * deriv (fun s ↦ q y s) t - q y t * star (deriv (fun s ↦ q y s) t) -
          I * (Complex.normSq (deriv (fun z ↦ q z t) y) : ℂ) +
          I * (kappa : ℂ) * (Complex.normSq (q y t) : ℂ) ^ 2) x +
      4 * I * ((Complex.re (deriv (fun y ↦ q y t) x * star (Y x t)) : ℝ) : ℂ) := by
  obtain ⟨hq2, hq_t, hqx_t, h0, h1, hqt_x⟩ := contDiff3_slices hq x t
  have hlhs : deriv (fun s ↦ nlsRho2 q x s) t =
      (star (deriv (fun s ↦ q x s) t) * deriv (fun y ↦ q y t) x +
          star (q x t) * deriv (fun s ↦ deriv (fun y ↦ q y s) x) t) -
        (deriv (fun s ↦ q x s) t * star (deriv (fun y ↦ q y t) x) +
          q x t * star (deriv (fun s ↦ deriv (fun y ↦ q y s) x) t)) :=
    ((hasDerivAt_star_mul hq_t hqx_t).sub (hasDerivAt_mul_star hq_t hqx_t)).deriv
  have hd_c : HasDerivAt (fun y ↦ I * (Complex.normSq (deriv (fun z ↦ q z t) y) : ℂ))
      (I * (star (iteratedDeriv 2 (fun z ↦ q z t) x) * deriv (fun z ↦ q z t) x +
        star (deriv (fun z ↦ q z t) x) * iteratedDeriv 2 (fun z ↦ q z t) x)) x := by
    have hds := (differentiableAt_normSq h1).hasDerivAt.const_mul I
    rwa [deriv_normSq_eval h1, deriv_deriv_x_eq_iteratedDeriv2] at hds
  have hd_d : HasDerivAt (fun y ↦ I * (kappa : ℂ) * (Complex.normSq (q y t) : ℂ) ^ 2)
      (I * (kappa : ℂ) * (2 * (star (q x t) * q x t) *
        (star (deriv (fun y ↦ q y t) x) * q x t + star (q x t) * deriv (fun y ↦ q y t) x))) x := by
    have hds := (differentiableAt_normSq_sq h0).hasDerivAt.const_mul (I * (kappa : ℂ))
    rwa [deriv_normSq_sq_eval h0] at hds
  have hrhs : deriv (fun y ↦ nlsJ2 kappa q y t) x =
      ((star (deriv (fun y ↦ q y t) x) * deriv (fun s ↦ q x s) t +
          star (q x t) * deriv (fun y ↦ deriv (fun s ↦ q y s) t) x) -
        (deriv (fun y ↦ q y t) x * star (deriv (fun s ↦ q x s) t) +
          q x t * star (deriv (fun y ↦ deriv (fun s ↦ q y s) t) x)) -
        I * (star (iteratedDeriv 2 (fun z ↦ q z t) x) * deriv (fun z ↦ q z t) x +
          star (deriv (fun z ↦ q z t) x) * iteratedDeriv 2 (fun z ↦ q z t) x)) +
        I * (kappa : ℂ) * (2 * (star (q x t) * q x t) *
          (star (deriv (fun y ↦ q y t) x) * q x t + star (q x t) * deriv (fun y ↦ q y t) x)) :=
    (((hasDerivAt_star_mul h0 hqt_x).sub (hasDerivAt_mul_star h0 hqt_x)).sub hd_c |>.add
      hd_d).deriv
  have hre : 4 * I * ((Complex.re (deriv (fun y ↦ q y t) x * star (Y x t)) : ℝ) : ℂ) =
      2 * I * (deriv (fun y ↦ q y t) x * star (Y x t) +
        star (deriv (fun y ↦ q y t) x) * Y x t) := by
    have h2 := two_re_eq_add_star (deriv (fun y ↦ q y t) x * star (Y x t))
    simp only [star_mul, star_star] at h2; push_cast at h2; linear_combination (2 * I) * h2
  change deriv (fun s ↦ nlsRho2 q x s) t = deriv (fun y ↦ nlsJ2 kappa q y t) x + _
  rw [hlhs, hrhs, deriv_t_deriv_x_eq hq2 x t, hre, nls_qts_eq (hres x), nls_qt_eq (hres x)]
  ring_nf

/-- Third quasi-NLS charge variation $\partial_t \frac{1}{2}(|q_{d,x}|^2 + \kappa |q_d|^4) =
\partial_x(\dots) - 2\,\mathrm{Re}(q_{d,t}^* \mathcal{Y})$ (`E70` line 3). -/
theorem deriv_t_nlsCharge3_density {kappa : ℝ} {q Y : ℝ → ℝ → ℂ} {x t : ℝ}
    (hres : ∀ y : ℝ, quasiNLSResidual kappa q Y y t = 0)
    (hq : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ q p.1 p.2)) :
    deriv (fun s ↦
        (1 / 2 : ℂ) * ((Complex.normSq (deriv (fun y ↦ q y s) x) : ℂ) +
          (kappa : ℂ) * (Complex.normSq (q x s) : ℂ) ^ 2)) t =
      deriv (fun y ↦
        (1 / 2 : ℂ) * (star (deriv (fun s ↦ q y s) t) * deriv (fun z ↦ q z t) y +
          deriv (fun s ↦ q y s) t * star (deriv (fun z ↦ q z t) y))) x -
      ((2 * Complex.re (star (deriv (fun s ↦ q x s) t) * Y x t) : ℝ) : ℂ) := by
  obtain ⟨hq2, hq_t, hqx_t, _, h1, hqt_x⟩ := contDiff3_slices hq x t
  have hlhs : deriv (fun s ↦ nlsRho3 kappa q x s) t =
      (1 / 2 : ℂ) * ((star (deriv (fun s ↦ deriv (fun y ↦ q y s) x) t) *
          deriv (fun y ↦ q y t) x +
        star (deriv (fun y ↦ q y t) x) * deriv (fun s ↦ deriv (fun y ↦ q y s) x) t) +
        (kappa : ℂ) * (2 * (star (q x t) * q x t) *
          (star (deriv (fun s ↦ q x s) t) * q x t +
            star (q x t) * deriv (fun s ↦ q x s) t))) := by
    rw [deriv_const_mul_field (1 / 2 : ℂ),
      deriv_fun_add (differentiableAt_normSq hqx_t)
        ((differentiableAt_normSq_sq hq_t).const_mul (kappa : ℂ)),
      deriv_const_mul_field (kappa : ℂ), deriv_normSq_eval hqx_t, deriv_normSq_sq_eval hq_t]
  have hrhs := ((hasDerivAt_star_mul hqt_x h1).add (hasDerivAt_mul_star hqt_x h1) |>.const_mul
    (1 / 2 : ℂ)).deriv
  simp only [Pi.add_apply] at hrhs; rw [deriv_deriv_x_eq_iteratedDeriv2] at hrhs
  have hre : ((2 * Complex.re (star (deriv (fun s ↦ q x s) t) * Y x t) : ℝ) : ℂ) =
      star (deriv (fun s ↦ q x s) t) * Y x t + deriv (fun s ↦ q x s) t * star (Y x t) := by
    rw [two_re_eq_add_star]; simp only [star_mul, star_star]; ring
  have h0res := hres x
  rw [quasiNLSResidual_def, congrFun (normSq_fun_eq (fun y ↦ q y t)) x] at h0res
  have h0res_conj : -I * star (deriv (fun s ↦ q x s) t) +
      (1 / 2 : ℂ) * star (iteratedDeriv 2 (fun y ↦ q y t) x) -
      (kappa : ℂ) * (star (q x t) * q x t) * star (q x t) - star (Y x t) = 0 := by
    have hc := congrArg star h0res
    simp only [star_sub, star_add, star_mul, Complex.star_def, Complex.conj_I, star_div₀,
      star_one, star_ofNat, Complex.conj_ofReal, star_zero] at hc
    simpa [mul_comm] using hc
  change deriv (fun s ↦ nlsRho3 kappa q x s) t = deriv (fun y ↦ nlsJ3 q y t) x - _
  rw [hlhs, hrhs, congrArg star (deriv_t_deriv_x_eq hq2 x t), deriv_t_deriv_x_eq hq2 x t, hre]
  linear_combination -star (deriv (fun s ↦ q x s) t) * h0res -
    deriv (fun s ↦ q x s) t * h0res_conj

/-- The first quasi-NLS anomalous integrand $2\,\mathrm{Im}(q_d^* \mathcal{Y})$ is
$\mathcal{PT}$-odd (`E70` line 1). -/
theorem isPTOddReal_nlsAnomaly1 {q Y : ℝ → ℝ → ℂ}
    (hq : IsPTEvenScalar q) (hY : IsPTEvenScalar Y) :
    IsPTOddReal (fun x t ↦ 2 * Complex.im (star (q x t) * Y x t)) := fun x t ↦ by
  simp only [ptReal_apply, ptEven_apply_neg hq x t, ptEven_apply_neg hY x t, star_star]
  have hconj : (q x t * star (Y x t)).im = -(star (q x t) * Y x t).im := by
    simpa [Complex.star_def, star_mul] using Complex.conj_im (star (q x t) * Y x t)
  rw [hconj]; ring

/-- The second quasi-NLS anomalous integrand $4\,\mathrm{Re}(q_{d,x} \mathcal{Y}^*)$ is
$\mathcal{PT}$-odd (`E70` line 2). -/
theorem isPTOddReal_nlsAnomaly2 {q Y : ℝ → ℝ → ℂ}
    (hq : IsPTEvenScalar q) (hY : IsPTEvenScalar Y) :
    IsPTOddReal (fun x t ↦ 4 * Complex.re (deriv (fun y ↦ q y t) x * star (Y x t))) := fun x t ↦ by
  simp only [ptReal_apply]
  have hqx := isPTOddScalar_deriv_x hq x t; simp only [ptScalar_apply] at hqx
  have hqx' : deriv (fun y ↦ q y (-t)) (-x) = -star (deriv (fun y ↦ q y t) x) := by
    simpa using congrArg star hqx
  rw [hqx', ptEven_apply_neg hY x t, star_star,
    show -star (deriv (fun y ↦ q y t) x) * Y x t =
      -star (deriv (fun y ↦ q y t) x * star (Y x t)) by simp [star_mul, mul_comm],
    Complex.neg_re, Complex.star_def, Complex.conj_re]; ring

/-- The third quasi-NLS anomalous integrand $-2\,\mathrm{Re}(q_{d,t}^* \mathcal{Y})$ is
$\mathcal{PT}$-odd (`E70` line 3). -/
theorem isPTOddReal_nlsAnomaly3 {q Y : ℝ → ℝ → ℂ}
    (hq : IsPTEvenScalar q) (hY : IsPTEvenScalar Y) :
    IsPTOddReal (fun x t ↦ -2 * Complex.re (star (deriv (fun s ↦ q x s) t) * Y x t)) :=
  fun x t ↦ by
    have hqt : star (deriv (fun s ↦ q (-x) s) (-t)) = -deriv (fun s ↦ q x s) t :=
      isPTOddScalar_deriv_t hq x t
    simp only [ptReal_apply]
    rw [hqt, ptEven_apply_neg hY x t,
      show -deriv (fun s ↦ q x s) t * star (Y x t) =
        -star (star (deriv (fun s ↦ q x s) t) * Y x t) by simp [star_mul, mul_comm],
      Complex.neg_re, Complex.star_def, Complex.conj_re]; ring

private lemma isPTOddScalar_ofReal {f : ℝ → ℝ → ℝ} (hf : IsPTOddReal f) :
    IsPTOddScalar (fun x t ↦ (f x t : ℂ)) := fun x t ↦ by
  have h := hf x t; simp only [ptReal_apply] at h
  simp only [ptScalar_apply, h, Complex.ofReal_neg, star_neg, Complex.star_def, Complex.conj_ofReal]

private lemma asymptotic_conservation_real_anomaly {rho j : ℝ → ℝ → ℂ} {A : ℝ → ℝ → ℝ} {L : ℝ}
    (hrho : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ rho p.1 p.2))
    (hj : ∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ j y t) x)
    (hA_cont : Continuous (fun p : ℝ × ℝ ↦ A p.1 p.2))
    (hA_odd : IsPTOddReal A)
    (hcont_eq : ∀ x t : ℝ, deriv (fun s ↦ rho x s) t + deriv (fun y ↦ j y t) x = (A x t : ℂ))
    (hflux : ∀ t : ℝ, j L t = j (-L) t) :
    ∀ T : ℝ, (∫ x in (-L)..L, rho x T) = ∫ x in (-L)..L, rho x (-T) :=
  (asymptotic_conservation_of_anomalous_continuity (L := L) hrho hj
    (Complex.continuous_ofReal.comp hA_cont) (fun _ _ ↦ Complex.ofReal_im _)
    (isPTOddScalar_ofReal hA_odd) hcont_eq hflux).1

private lemma continuous_Y_of_quasiNLS {kappa : ℝ} {q Y : ℝ → ℝ → ℂ}
    (hres : ∀ x t : ℝ, quasiNLSResidual kappa q Y x t = 0)
    (hq2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ q p.1 p.2)) :
    Continuous (fun p : ℝ × ℝ ↦ Y p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ Y p.1 p.2) = fun p ↦
      I * deriv (fun s ↦ q p.1 s) p.2 +
        (1 / 2 : ℂ) * deriv (fun y ↦ deriv (fun z ↦ q z p.2) y) p.1 -
        (kappa : ℂ) * (Complex.normSq (q p.1 p.2) : ℂ) * q p.1 p.2 := by
    ext p; have h0 := hres p.1 p.2
    rw [quasiNLSResidual_def, iteratedDeriv_succ, iteratedDeriv_one] at h0; linear_combination -h0
  rw [heq]
  have hqx1 : ContDiff ℝ ((0 : ℕ) + 1) (fun p : ℝ × ℝ ↦ deriv (fun y ↦ q y p.2) p.1) := by
    simpa using contDiff_partial_x (n := 1) hq2
  exact (continuous_const.mul (contDiff_partial_t (n := 1) hq2).continuous).add
    (continuous_const.mul
      (contDiff_partial_x (w := fun x t ↦ deriv (fun y ↦ q y t) x) (n := 0) hqx1).continuous) |>.sub
    ((continuous_const.mul (Complex.continuous_ofReal.comp
      (Complex.continuous_normSq.comp hq2.continuous))).mul hq2.continuous)

/-- End-to-end asymptotic conservation of the first quasi-NLS charge
$Q_d^1(t) = \int_{-L}^L |q_d(x, t)|^2\,dx$ in the symmetric $\mathcal{PT}$ phase (`E68`, `E70`). -/
theorem asymptotic_conservation_nlsCharge1 {kappa : ℝ} {q Y : ℝ → ℝ → ℂ} {L : ℝ}
    (hres : ∀ x t : ℝ, quasiNLSResidual kappa q Y x t = 0)
    (hq_even : IsPTEvenScalar q)
    (hq : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ q p.1 p.2))
    (hflux : ∀ t : ℝ,
      -(I / 2 : ℂ) * (star (q L t) * deriv (fun y ↦ q y t) L -
        q L t * star (deriv (fun y ↦ q y t) L)) =
      -(I / 2 : ℂ) * (star (q (-L) t) * deriv (fun y ↦ q y t) (-L) -
        q (-L) t * star (deriv (fun y ↦ q y t) (-L)))) :
    ∀ T : ℝ, (∫ x in (-L)..L, (Complex.normSq (q x T) : ℂ)) =
      ∫ x in (-L)..L, (Complex.normSq (q x (-T)) : ℂ) := by
  have hY_even := isPTEvenScalar_anomaly_of_quasiNLS_ptEven hres hq_even
  have hj : ∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ -nlsJ1 q y t) x := fun x t ↦ by
    have hq_x : ContDiffAt ℝ 2 (fun y ↦ q y t) x :=
      (hq.comp (contDiff_id.prodMk contDiff_const)).contDiffAt
    have h0 := differentiableAt_iteratedDeriv_x hq_x (by decide : 0 < 2)
    have h1 := differentiableAt_iteratedDeriv_x hq_x (by decide : 1 < 2)
    rw [iteratedDeriv_zero] at h0; rw [iteratedDeriv_one] at h1
    rw [show (fun y ↦ -nlsJ1 q y t) = (-(I / 2 : ℂ)) • fun y ↦
      star (q y t) * deriv (fun z ↦ q z t) y - q y t * star (deriv (fun z ↦ q z t) y) from
        funext fun y ↦ by dsimp [nlsJ1]; ring]
    exact ((hasDerivAt_nlsRho2_x h0 h1).const_mul (-(I / 2 : ℂ))).differentiableAt
  refine asymptotic_conservation_real_anomaly (L := L) (contDiff1_normSq (hq.of_le (by decide))) hj
    (continuous_const.mul (Complex.continuous_im.comp
      ((Complex.conjCLE.continuous.comp hq.continuous).mul (continuous_Y_of_quasiNLS hres hq))))
    (isPTOddReal_nlsAnomaly1 hq_even hY_even) (fun x t ↦ ?_)
    (fun t ↦ by dsimp [nlsJ1]; rw [← neg_mul, ← neg_mul]; exact hflux t)
  have hd := deriv_t_nlsCharge1_density (hres x t) (differentiableAt_eval_t hq (by decide) x t)
    (hq.comp (contDiff_id.prodMk contDiff_const)).contDiffAt
  have hneg : deriv (fun y ↦ -nlsJ1 q y t) x = -deriv (fun y ↦ nlsJ1 q y t) x := by simp
  rw [hneg]; linear_combination hd

/-- End-to-end asymptotic conservation of the second quasi-NLS charge
$Q_d^2(t) = \int_{-L}^L (q_d^* q_{d,x} - q_d q_{d,x}^*)\,dx$ in the symmetric $\mathcal{PT}$
phase (`E68`, `E70`). -/
theorem asymptotic_conservation_nlsCharge2 {kappa : ℝ} {q Y : ℝ → ℝ → ℂ} {L : ℝ}
    (hres : ∀ x t : ℝ, quasiNLSResidual kappa q Y x t = 0)
    (hq_even : IsPTEvenScalar q)
    (hq : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ q p.1 p.2))
    (hflux : ∀ t : ℝ,
      -(star (q L t) * deriv (fun s ↦ q L s) t - q L t * star (deriv (fun s ↦ q L s) t) -
          I * (Complex.normSq (deriv (fun z ↦ q z t) L) : ℂ) +
          I * (kappa : ℂ) * (Complex.normSq (q L t) : ℂ) ^ 2) =
      -(star (q (-L) t) * deriv (fun s ↦ q (-L) s) t -
          q (-L) t * star (deriv (fun s ↦ q (-L) s) t) -
          I * (Complex.normSq (deriv (fun z ↦ q z t) (-L)) : ℂ) +
          I * (kappa : ℂ) * (Complex.normSq (q (-L) t) : ℂ) ^ 2)) :
    ∀ T : ℝ,
      (∫ x in (-L)..L, star (q x T) * deriv (fun y ↦ q y T) x -
        q x T * star (deriv (fun y ↦ q y T) x)) =
      ∫ x in (-L)..L, star (q x (-T)) * deriv (fun y ↦ q y (-T)) x -
        q x (-T) * star (deriv (fun y ↦ q y (-T)) x) := by
  have hY_even := isPTEvenScalar_anomaly_of_quasiNLS_ptEven hres hq_even
  have hqx_cd2 := contDiff_partial_x (n := 2) hq
  have hq_cd1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ q p.1 p.2) := hq.of_le (by decide)
  have hqx_cd1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun y ↦ q y p.2) p.1) :=
    hqx_cd2.of_le (by decide)
  have hrho : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ -I * nlsRho2 q p.1 p.2) :=
    contDiff_const.mul (((Complex.conjCLE.contDiff).comp hq_cd1).mul hqx_cd1 |>.sub
      (hq_cd1.mul ((Complex.conjCLE.contDiff).comp hqx_cd1)))
  have hj : ∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ I * nlsJ2 kappa q y t) x := fun x t ↦ by
    obtain ⟨_, _, _, h0, h1, hqt⟩ := contDiff3_slices hq x t
    exact (((((hasDerivAt_star_mul h0 hqt).sub (hasDerivAt_mul_star h0 hqt)).differentiableAt.sub
      ((differentiableAt_normSq h1).const_mul I)).add
      ((differentiableAt_normSq_sq h0).const_mul (I * (kappa : ℂ)))).const_mul I)
  have hcons := asymptotic_conservation_real_anomaly (L := L) (rho := fun x t ↦ -I * nlsRho2 q x t)
    (j := fun x t ↦ I * nlsJ2 kappa q x t) hrho hj
    (continuous_const.mul (Complex.continuous_re.comp
      (hqx_cd2.continuous.mul (Complex.conjCLE.continuous.comp
        (continuous_Y_of_quasiNLS hres (hq.of_le (by decide)))))))
    (isPTOddReal_nlsAnomaly2 hq_even hY_even) (fun x t ↦ ?_) (fun t ↦ ?_)
  · intro T; have hT := hcons T
    simp only [intervalIntegral.integral_const_mul] at hT
    have hI : I * (-I : ℂ) = 1 := by linear_combination neg_I_mul_I
    have hmul := congrArg (fun z : ℂ ↦ I * z) hT
    simp only [← mul_assoc, hI, one_mul] at hmul; exact hmul
  · have hd := deriv_t_nlsCharge2_density (x := x) (fun y ↦ hres y t) hq
    rw [deriv_const_mul_field (-I), deriv_const_mul_field I, hd]
    calc
      (-I) * (deriv (fun y ↦ nlsJ2 kappa q y t) x +
          4 * I * ((Complex.re (deriv (fun y ↦ q y t) x * star (Y x t)) : ℝ) : ℂ)) +
        I * deriv (fun y ↦ nlsJ2 kappa q y t) x
        = ((-I) * I) * (4 * ((Complex.re (deriv (fun y ↦ q y t) x * star (Y x t)) : ℝ) : ℂ)) := by
            ring
      _ = ((4 * Complex.re (deriv (fun y ↦ q y t) x * star (Y x t)) : ℝ) : ℂ) := by
            rw [neg_I_mul_I]; push_cast; ring
  · dsimp [nlsJ2]
    have h := congrArg (fun z : ℂ ↦ (-I) * z) (hflux t)
    simp only [Complex.star_def] at h ⊢; linear_combination h

/-- End-to-end asymptotic conservation of the third quasi-NLS charge
$Q_d^3(t) = \frac{1}{2}\int_{-L}^L (|q_{d,x}|^2 + \kappa |q_d|^4)\,dx$ in the symmetric
$\mathcal{PT}$ phase (`E68`, `E70`). -/
theorem asymptotic_conservation_nlsCharge3 {kappa : ℝ} {q Y : ℝ → ℝ → ℂ} {L : ℝ}
    (hres : ∀ x t : ℝ, quasiNLSResidual kappa q Y x t = 0)
    (hq_even : IsPTEvenScalar q)
    (hq : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ q p.1 p.2))
    (hflux : ∀ t : ℝ,
      -(1 / 2 : ℂ) * (star (deriv (fun s ↦ q L s) t) * deriv (fun z ↦ q z t) L +
        deriv (fun s ↦ q L s) t * star (deriv (fun z ↦ q z t) L)) =
      -(1 / 2 : ℂ) * (star (deriv (fun s ↦ q (-L) s) t) * deriv (fun z ↦ q z t) (-L) +
        deriv (fun s ↦ q (-L) s) t * star (deriv (fun z ↦ q z t) (-L)))) :
    ∀ T : ℝ,
      (∫ x in (-L)..L, (1 / 2 : ℂ) * ((Complex.normSq (deriv (fun y ↦ q y T) x) : ℂ) +
        (kappa : ℂ) * (Complex.normSq (q x T) : ℂ) ^ 2)) =
      ∫ x in (-L)..L, (1 / 2 : ℂ) * ((Complex.normSq (deriv (fun y ↦ q y (-T)) x) : ℂ) +
        (kappa : ℂ) * (Complex.normSq (q x (-T)) : ℂ) ^ 2) := by
  have hY_even := isPTEvenScalar_anomaly_of_quasiNLS_ptEven hres hq_even
  have hqx_cd2 := contDiff_partial_x (n := 2) hq
  have hqt_cd2 := contDiff_partial_t (n := 2) hq
  have hrho : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ nlsRho3 kappa q p.1 p.2) :=
    contDiff_const.mul ((contDiff1_normSq (f := fun x t ↦ deriv (fun y ↦ q y t) x)
      (hqx_cd2.of_le (by decide))).add
      (contDiff_const.mul ((contDiff1_normSq (hq.of_le (by decide))).pow 2)))
  have hj : ∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ -nlsJ3 q y t) x := fun x t ↦ by
    obtain ⟨_, _, _, _, h1, hqt⟩ := contDiff3_slices hq x t
    rw [show (fun y ↦ -nlsJ3 q y t) = (-(1 / 2 : ℂ)) • fun y ↦
      star (deriv (fun s ↦ q y s) t) * deriv (fun z ↦ q z t) y +
        deriv (fun s ↦ q y s) t * star (deriv (fun z ↦ q z t) y) from
      funext fun y ↦ by dsimp [nlsJ3]; ring]
    exact (((hasDerivAt_star_mul hqt h1).add (hasDerivAt_mul_star hqt h1)).const_mul
      (-(1 / 2 : ℂ))).differentiableAt
  refine asymptotic_conservation_real_anomaly (L := L) hrho hj
    (continuous_const.mul (Complex.continuous_re.comp
      ((Complex.conjCLE.continuous.comp hqt_cd2.continuous).mul
        (continuous_Y_of_quasiNLS hres (hq.of_le (by decide))))))
    (isPTOddReal_nlsAnomaly3 hq_even hY_even) (fun x t ↦ ?_)
    (fun t ↦ by dsimp [nlsJ3]; rw [← neg_mul, ← neg_mul]; exact hflux t)
  have hd := deriv_t_nlsCharge3_density (x := x) (fun y ↦ hres y t) hq
  have hneg : deriv (fun y ↦ -nlsJ3 q y t) x = -deriv (fun y ↦ nlsJ3 q y t) x := by simp
  rw [hneg]; push_cast at hd ⊢; linear_combination hd

end

end Papers.arxiv_2510_05065
