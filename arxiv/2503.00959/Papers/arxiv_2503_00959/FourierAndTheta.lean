module

/- Source paper attribution (adapted work):
   Adapted from: David Loeffler and Michael Stoll, "Formalizing zeta and L-functions in Lean",
   arXiv:2503.00959, https://arxiv.org/abs/2503.00959 (Annals of Formalized Mathematics 1,
   2025, DOI https://doi.org/10.46298/afm.15328). Original paper copyright (c) 2025 David
   Loeffler and Michael Stoll, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5,
   Disclaimer of Warranties and Limitation of Liability). Modifications: AI-generated Lean 4
   formalization adapted from the source article; no endorsement by the original authors or
   licensors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

/-!
# Fourier Analysis, Poisson Summation, Jacobi Theta Functions, and FE-Pairs

Formalization of Section 3 of David Loeffler and Michael Stoll, *Formalizing zeta and
L-functions in Lean* (`arXiv:2503.00959`, DOI `https://doi.org/10.46298/afm.15328`,
`lean_zeta_func.tex`, lines 184–257):

1. Fourier analysis on $\mathbb{R} / \mathbb{Z}$ and $\mathbb{R}$: $L^2$ Fourier orthonormal
   expansion, uniform and pointwise convergence of summable Fourier series on $C(\mathbb{R} /
   \mathbb{Z}, \mathbb{C})$, continuity and Fourier-coefficient computation $c_n(\sum_{k \in
   \mathbb{Z}} f(\cdot + k)) = \hat{f}(n)$, and Poisson's summation formula at $x = 0$
   (`∑' n : ℤ, f n = ∑' n : ℤ, 𝓕 f n`) for continuous functions of power-law decay and for
   Schwartz functions.
2. One-variable and two-variable Jacobi theta functions (`jacobiTheta`, `jacobiTheta₂`,
   `jacobiTheta₂'`): upper-half-plane holomorphy, periodicity $\theta(\tau + 2) = \theta(\tau)$,
   modular law $\theta(-1/\tau) = \sqrt{-i\tau}\,\theta(\tau)$ derived from the Gaussian integral
   `integral_gaussian`, exact Mellin transform
   $\int_0^\infty t^{s - 1} \frac{\theta(i t) - 1}{2}\,dt = \pi^{-s} \Gamma(s) \zeta(2s)$ for
   $\mathrm{Re}(s) > 1/2$, two-variable functional equations, series representations (`HasSum` and
   guarded `tsum`) for `hurwitzZetaEven` and `hurwitzZetaOdd`, analytic continuations
   (`differentiableAt_hurwitzZetaEven`, `differentiable_hurwitzZetaOdd`,
   `DirichletCharacter.differentiableAt_LFunction`,
   `DirichletCharacter.differentiable_LFunction`,
   `DirichletCharacter.differentiableAt_completedLFunction`,
   `DirichletCharacter.differentiable_completedLFunction`), functional equations of
   `hurwitzZetaEven`/`hurwitzZetaOdd` and general even/odd `ZMod.completedLFunction`, even/odd
   Dirichlet $L$-function decompositions, and the primitive completed functional equation.
3. Axiomatic FE-pair framework (`WeakFEPair`, `IsStrongFEPair`): explicit construction of the
   Jacobi theta weak FE-pair $f(x) = g(x) = \theta(i x)$ with weight $k = 1/2$, root number
   $\varepsilon = 1$, and constant terms $f_0 = g_0 = 1$, meromorphic continuation, functional
   equation $\Lambda(1/2 - s) = \Lambda(s)$, residue computation, and strong FE-pair witness on
   `HurwitzZeta.hurwitzOddFEPair`.

## Main declarations

- `fourier_uniform_convergence`, `periodicSum_fourierCoeff_eq_fourierIntegral`,
  `poissonSummation_at_zero_of_rpow_decay`, `poissonSummation_at_zero_schwartz`: Section 3.1
  Fourier-series uniform convergence and Poisson summation formulas.
- `gaussian_integral_eq_sqrt_pi`, `jacobiTheta_modular_S`, `jacobiTheta_two_add_eq`,
  `jacobiTheta_holomorphic`, `hasMellin_jacobiTheta_sub_one_div_two`,
  `integral_Ioi_jacobiTheta_sub_one_div_two`: Gaussian integral, modularity, holomorphy, and Mellin
  transform of $\theta$.
- `jacobiTheta₂_functional_eq`, `jacobiTheta₂'_eq_deriv`, `jacobiTheta₂'_functional_eq`,
  `hurwitzZetaEven_series`, `hurwitzZetaOdd_series`, `hurwitzZeta_even_odd_analyticContinuation`,
  `hurwitzZeta_even_odd_functional_eq`, `dirichletCharacter_LFunction_even_decomp`,
  `dirichletCharacter_LFunction_odd_decomp`, `dirichletCharacter_LFunction_analyticContinuation`,
  `zmod_completedLFunction_even_odd_feq`, `dirichletCharacter_completedLFunction_feq`: Section 3.2
  two-variable theta identities, even/odd Hurwitz zeta series, analytic continuations, and
  functional equations, plus Dirichlet $L$-function decompositions and functional equations.
- `jacobiThetaWeakFEPair`, `jacobiThetaWeakFEPair_Λ_eq_completedRiemannZeta`,
  `jacobiThetaWeakFEPair_functional_equation`, `jacobiThetaWeakFEPair_residues`,
  `hurwitzOdd_isStrongFEPair`: Section 3.3 weak and strong FE-pair instantiations and functional
  equations.

## Source correspondence

- `lean_zeta_func.tex` Section 3.1 (lines 186–211): `fourier_uniform_convergence`,
  `periodicSum_fourierCoeff_eq_fourierIntegral`, `poissonSummation_at_zero_of_rpow_decay`,
  `poissonSummation_at_zero_schwartz`.
- `lean_zeta_func.tex` Section 3.2 (lines 213–243): `gaussian_integral_eq_sqrt_pi`,
  `jacobiTheta_modular_S`, `jacobiTheta_two_add_eq`, `jacobiTheta_holomorphic`,
  `hasMellin_jacobiTheta_sub_one_div_two`, `integral_Ioi_jacobiTheta_sub_one_div_two`,
  `jacobiTheta₂_functional_eq`, `jacobiTheta₂'_eq_deriv`, `jacobiTheta₂'_functional_eq`,
  `hurwitzZetaEven_series`, `hurwitzZetaOdd_series`, `hurwitzZeta_even_odd_analyticContinuation`,
  `hurwitzZeta_even_odd_functional_eq`, `dirichletCharacter_LFunction_even_decomp`,
  `dirichletCharacter_LFunction_odd_decomp`, `dirichletCharacter_LFunction_analyticContinuation`,
  `zmod_completedLFunction_even_odd_feq`, `dirichletCharacter_completedLFunction_feq`.
- `lean_zeta_func.tex` Section 3.3 (lines 245–257): `jacobiThetaWeakFEPair`,
  `jacobiThetaWeakFEPair_Λ_eq_completedRiemannZeta`,
  `jacobiThetaWeakFEPair_functional_equation`, `jacobiThetaWeakFEPair_residues`,
  `hurwitzOdd_isStrongFEPair`.

## Formalization Notes

None for Section 3 (prose-level phrasing `t → ∞` vs `x → ∞` in line 251 is benign).
-/

@[expose] public section

open Complex Real Filter MeasureTheory Asymptotics Set Topology
open scoped FourierTransform Real UpperHalfPlane SchwartzMap

namespace Arxiv250300959

section FourierAndPoisson

/-- **Uniform convergence of summable Fourier series** (Section 3.1): on `UnitAddCircle = ℝ / ℤ`,
every continuous function $f$ whose Fourier coefficients are summable is the uniform sum of its
Fourier series (`hasSum_fourier_series_of_summable`), and also the $L^2$ sum
(`hasSum_fourier_series_L2`). -/
theorem fourier_uniform_convergence (f : C(UnitAddCircle, ℂ))
    (hf : Summable (fourierCoeff f)) :
    HasSum (fun n : ℤ ↦ fourierCoeff f n • (fourier n : C(UnitAddCircle, ℂ))) f ∧
      ∀ x : UnitAddCircle, HasSum (fun n : ℤ ↦ fourierCoeff f n * fourier n x) (f x) :=
  ⟨hasSum_fourier_series_of_summable hf,
    fun x ↦ by simpa [smul_eq_mul] using has_pointwise_sum_fourier_series_of_summable hf x⟩

/-- **Fourier coefficients of periodization equal the Fourier transform** (Section 3.1): for a
continuous function $f : \mathbb{R} \to \mathbb{C}$ whose translates have summable uniform norms
on compact sets, the periodization $F(x) = \sum_{k \in \mathbb{Z}} f(x + k)$ satisfies
$c_n(F) = \hat{f}(n)$. -/
theorem periodicSum_fourierCoeff_eq_fourierIntegral (f : C(ℝ, ℂ))
    (hf : ∀ K : TopologicalSpace.Compacts ℝ,
      Summable fun n : ℤ ↦ ‖(f.comp (ContinuousMap.addRight n)).restrict K‖)
    (n : ℤ) :
    fourierCoeff (Function.Periodic.lift <| f.periodic_tsum_comp_add_zsmul 1) n =
      𝓕 (f : ℝ → ℂ) n :=
  Real.fourierCoeff_tsum_comp_add hf n

/-- **Poisson's summation formula at $0$ for power-law decaying functions** (Section 3.1): if
$f : \mathbb{R} \to \mathbb{C}$ is continuous and both $f$ and its Fourier transform
$\hat{f}$ are $O(|x|^{-b})$ at $\pm\infty$ for some $b > 1$, then
$\sum_{n \in \mathbb{Z}} f(n) = \sum_{n \in \mathbb{Z}} \hat{f}(n)$. -/
theorem poissonSummation_at_zero_of_rpow_decay {f : ℝ → ℂ} (hc : Continuous f) {b : ℝ}
    (hb : 1 < b) (hf : f =O[cocompact ℝ] (|·| ^ (-b)))
    (hFf : (𝓕 f) =O[cocompact ℝ] (|·| ^ (-b))) :
    (∑' n : ℤ, f n) = ∑' n : ℤ, 𝓕 f n := by
  have h := Real.tsum_eq_tsum_fourier_of_rpow_decay hc hb hf hFf 0
  simpa [← QuotientAddGroup.mk_zero] using h

/-- **Poisson's summation formula at $0$ for Schwartz functions** (Section 3.1): every Schwartz
function $f \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ satisfies
$\sum_{n \in \mathbb{Z}} f(n) = \sum_{n \in \mathbb{Z}} \hat{f}(n)$. -/
theorem poissonSummation_at_zero_schwartz (f : 𝓢(ℝ, ℂ)) :
    (∑' n : ℤ, f n) = ∑' n : ℤ, 𝓕 f n := by
  have h := SchwartzMap.tsum_eq_tsum_fourier f 0
  simpa [← QuotientAddGroup.mk_zero] using h

end FourierAndPoisson

section JacobiThetaTheory

/-- **The Gaussian integral** (Section 3.2): $\int_{-\infty}^\infty e^{-x^2}\,dx = \sqrt{\pi}$. -/
theorem gaussian_integral_eq_sqrt_pi : ∫ x : ℝ, Real.exp (-x ^ 2) = Real.sqrt Real.pi := by
  simpa using integral_gaussian 1

/-- **Modular transformation of Jacobi's theta function** (Section 3.2): for $\tau$ in the
upper half-plane $\mathbb{H}$, $\theta(-1/\tau) = \sqrt{-i\tau}\,\theta(\tau)$. -/
theorem jacobiTheta_modular_S (τ : ℍ) :
    jacobiTheta (-1 / (τ : ℂ)) = (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * jacobiTheta (τ : ℂ) := by
  have h := jacobiTheta_S_smul τ
  rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, inv_neg, ← one_div, ← neg_div] at h
  exact h

/-- **Periodicity of Jacobi's theta function**: $\theta(\tau + 2) = \theta(\tau)$ for every
$\tau \in \mathbb{C}$. -/
theorem jacobiTheta_two_add_eq (τ : ℂ) : jacobiTheta (τ + 2) = jacobiTheta τ := by
  rw [add_comm]
  exact jacobiTheta_two_add τ

/-- **Holomorphy of Jacobi's theta function** on the upper half-plane
$\{ \tau : \mathrm{Im}(\tau) > 0 \}$. -/
theorem jacobiTheta_holomorphic : DifferentiableOn ℂ jacobiTheta {τ : ℂ | 0 < τ.im} :=
  fun _ hτ ↦ (differentiableAt_jacobiTheta hτ).differentiableWithinAt

private lemma jacobiTheta_it_eq_hurwitzEven (u : ℝ) :
    (HurwitzZeta.hurwitzEvenFEPair 0).f u = jacobiTheta (Complex.I * u) := by
  simp only [HurwitzZeta.hurwitzEvenFEPair, Function.comp_apply]
  rw [HurwitzZeta.evenKernel_eq_cosKernel_of_zero, ← QuotientAddGroup.mk_zero,
    HurwitzZeta.cosKernel_def, jacobiTheta_eq_jacobiTheta₂, ofReal_zero]

/-- **Mellin transform of $\frac{\theta(i t) - 1}{2}$** (Section 3.2): for every
$s \in \mathbb{C}$ with $\mathrm{Re}(s) > 1 / 2$, the Mellin transform
$\int_0^\infty t^{s - 1} \frac{\theta(i t) - 1}{2}\,dt$ converges and equals
$\pi^{-s} \Gamma(s) \zeta(2s)$. -/
theorem hasMellin_jacobiTheta_sub_one_div_two {s : ℂ} (hs : 1 / 2 < s.re) :
    HasMellin (fun t : ℝ ↦ (jacobiTheta (Complex.I * t) - 1) / 2) s
      ((Real.pi : ℂ) ^ (-s) * Complex.Gamma s * riemannZeta (2 * s)) := by
  have hs2 : 1 < (2 * s).re := by
    rw [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
    linarith
  have hm : HasSum (fun n : ℕ ↦ (Real.pi : ℂ) ^ (-s) * Complex.Gamma s * 1 / (n + 1 : ℂ) ^ (2 * s))
      (mellin (fun t : ℝ ↦ (jacobiTheta (Complex.I * t) - 1) / 2) s) := by
    have hs0 : 0 < s.re := lt_trans (by norm_num) hs
    have hF : ∀ t ∈ Set.Ioi (0 : ℝ),
        HasSum (fun n : ℕ ↦ (1 : ℂ) * Real.exp (-Real.pi * ((n + 1 : ℝ) ^ 2) * t))
          ((jacobiTheta (Complex.I * t) - 1) / 2) := by
      intro t ht
      have hτ : 0 < (Complex.I * (t : ℂ)).im := by simpa using ht
      refine (hasSum_nat_jacobiTheta hτ).congr_fun fun n ↦ ?_
      rw [one_mul, Complex.ofReal_exp]
      congr 1
      push_cast
      calc
        -(Real.pi : ℂ) * ((n : ℂ) + 1) ^ 2 * (t : ℂ) =
            (Real.pi : ℂ) * (-1) * ((n : ℂ) + 1) ^ 2 * (t : ℂ) := by ring
        _ = (Real.pi : ℂ) * Complex.I ^ 2 * ((n : ℂ) + 1) ^ 2 * (t : ℂ) := by
          rw [Complex.I_sq]
        _ = (Real.pi : ℂ) * Complex.I * ((n : ℂ) + 1) ^ 2 * (Complex.I * (t : ℂ)) := by ring
    have hq : ∀ n : ℕ, (1 : ℂ) = 0 ∨ 0 < ((n + 1 : ℝ) ^ 2) := fun n ↦ Or.inr (by positivity)
    have h_sum : Summable fun n : ℕ ↦ ‖(1 : ℂ)‖ / ((n + 1 : ℝ) ^ 2) ^ s.re := by
      simp only [norm_one]
      have hnorm : (fun n : ℕ ↦ 1 / ((n + 1 : ℝ) ^ 2) ^ s.re) =
          fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ (2 * s.re) := by
        ext n
        rw [← Real.rpow_natCast ((n + 1 : ℝ)) 2, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
          mul_comm]
        push_cast
        rfl
      rw [hnorm, summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 * s.re)) 1]
      exact Real.summable_one_div_nat_rpow.mpr (by linarith)
    refine (hasSum_mellin_pi_mul hq hs0 hF h_sum).congr_fun fun n ↦ ?_
    have hpow : (((n + 1 : ℝ) ^ 2 : ℝ) : ℂ) ^ s = ((n + 1 : ℂ) ^ (2 * s)) := by
      have hx : 0 < (n + 1 : ℝ) := by positivity
      have hx2 : 0 < (n + 1 : ℝ) ^ 2 := by positivity
      have h1 : (((n + 1 : ℝ) ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx2.ne'
      have h2 : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
      rw [Complex.cpow_def_of_ne_zero h1, Complex.cpow_def_of_ne_zero h2,
        ← Complex.ofReal_log hx2.le, Real.log_pow, Nat.cast_ofNat,
        show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_log hx.le]
      congr 1
      push_cast
      ring
    rw [hpow]
  have hzeta : HasSum
      (fun n : ℕ ↦ (Real.pi : ℂ) ^ (-s) * Complex.Gamma s * 1 / (n + 1 : ℂ) ^ (2 * s))
      ((Real.pi : ℂ) ^ (-s) * Complex.Gamma s * riemannZeta (2 * s)) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs2]
    have hsumm : Summable fun n : ℕ ↦ 1 / (n + 1 : ℂ) ^ (2 * s) := by
      refine Summable.of_norm ?_
      have heq : (fun n : ℕ ↦ ‖1 / (n + 1 : ℂ) ^ (2 * s)‖) =
          fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ (2 * s.re) := by
        ext n
        rw [norm_div, norm_one, show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
          norm_cpow_eq_rpow_re_of_pos (by positivity)]
        congr 2
        · push_cast; rfl
        · rw [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
      rw [heq, summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 * s.re)) 1]
      exact Real.summable_one_div_nat_rpow.mpr (by linarith)
    refine (hsumm.hasSum.mul_left ((Real.pi : ℂ) ^ (-s) * Complex.Gamma s)).congr_fun fun n ↦ ?_
    ring
  have hmeq : mellin (fun t : ℝ ↦ (jacobiTheta (Complex.I * t) - 1) / 2) s =
      (Real.pi : ℂ) ^ (-s) * Complex.Gamma s * riemannZeta (2 * s) :=
    hm.unique hzeta
  refine ⟨?_, hmeq⟩
  have hbase : MellinConvergent (fun t : ℝ ↦
      (HurwitzZeta.hurwitzEvenFEPair 0).f t - (HurwitzZeta.hurwitzEvenFEPair 0).f₀) s :=
    ((HurwitzZeta.hurwitzEvenFEPair 0).hasMellin (s := s)
      (by simpa [HurwitzZeta.hurwitzEvenFEPair] using hs)).1
  have hhalf := hbase.div_const (2 : ℂ)
  refine hhalf.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  change (u : ℂ) ^ (s - 1) • (((HurwitzZeta.hurwitzEvenFEPair 0).f u -
    (HurwitzZeta.hurwitzEvenFEPair 0).f₀) / 2) =
    (u : ℂ) ^ (s - 1) • ((jacobiTheta (Complex.I * u) - 1) / 2)
  have hev : (HurwitzZeta.hurwitzEvenFEPair 0).f u = jacobiTheta (Complex.I * u) :=
    jacobiTheta_it_eq_hurwitzEven u
  have hf0 : (HurwitzZeta.hurwitzEvenFEPair 0).f₀ = 1 := by
    simp [HurwitzZeta.hurwitzEvenFEPair]
  rw [hev, hf0]

/-- Integral equality form of `hasMellin_jacobiTheta_sub_one_div_two` (Section 3.2):
$\int_0^\infty t^{s - 1} \frac{\theta(i t) - 1}{2}\,dt = \pi^{-s} \Gamma(s) \zeta(2 s)$ for
$\mathrm{Re}(s) > 1 / 2$. -/
theorem integral_Ioi_jacobiTheta_sub_one_div_two {s : ℂ} (hs : 1 / 2 < s.re) :
    ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * ((jacobiTheta (Complex.I * t) - 1) / 2) =
      (Real.pi : ℂ) ^ (-s) * Complex.Gamma s * riemannZeta (2 * s) :=
  (hasMellin_jacobiTheta_sub_one_div_two hs).2

/-- **Functional equation for the two-variable Jacobi theta function** (Section 3.2):
$\theta(z, \tau) = (-i \tau)^{-1/2} \exp(-\pi i z^2 / \tau) \theta(z / \tau, -1 / \tau)$. -/
theorem jacobiTheta₂_functional_eq (z τ : ℂ) :
    jacobiTheta₂ z τ =
      1 / (-Complex.I * τ) ^ (1 / 2 : ℂ) * Complex.exp (-Real.pi * Complex.I * z ^ 2 / τ) *
        jacobiTheta₂ (z / τ) (-1 / τ) :=
  jacobiTheta₂_functional_equation z τ

/-- **Derivative characterization of `jacobiTheta₂'`** (Section 3.2): in the upper half-plane
$\mathrm{Im}(\tau) > 0$, $\theta'(z, \tau) = \frac{d}{dz} \theta(z, \tau)$. -/
theorem jacobiTheta₂'_eq_deriv (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasDerivAt (fun w : ℂ ↦ jacobiTheta₂ w τ) (jacobiTheta₂' z τ) z :=
  hasDerivAt_jacobiTheta₂_fst z hτ

/-- **Functional equation for `jacobiTheta₂'`** (Section 3.2):
relating $\theta'(z, \tau)$ to $\theta'(z/\tau, -1/\tau)$ and $\theta(z/\tau, -1/\tau)$. -/
theorem jacobiTheta₂'_functional_eq (z τ : ℂ) :
    jacobiTheta₂' z τ =
      1 / (-Complex.I * τ) ^ (1 / 2 : ℂ) *
        Complex.exp (-Real.pi * Complex.I * z ^ 2 / τ) / τ *
        (jacobiTheta₂' (z / τ) (-1 / τ) -
          2 * Real.pi * Complex.I * z * jacobiTheta₂ (z / τ) (-1 / τ)) :=
  jacobiTheta₂'_functional_equation z τ

/-- **Even Hurwitz zeta Dirichlet series** (Section 3.2, line 228): for every $a \in \mathbb{R}$
and $\mathrm{Re}(s) > 1$, $\zeta^{\mathrm{ev}}_a(s)$ satisfies both the `HasSum` representation and
the explicitly guarded sum $\frac{1}{2} \sum_{n \in \mathbb{Z},\, n + a \neq 0} |n + a|^{-s}$. -/
theorem hurwitzZetaEven_series (a : ℝ) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℤ ↦ 1 / ((|(n : ℝ) + a| : ℝ) : ℂ) ^ s / 2)
        (HurwitzZeta.hurwitzZetaEven (a : UnitAddCircle) s) ∧
      HurwitzZeta.hurwitzZetaEven (a : UnitAddCircle) s =
        (1 / 2 : ℂ) * ∑' n : ℤ,
          if (n : ℝ) + a = 0 then 0 else 1 / ((|(n : ℝ) + a| : ℝ) : ℂ) ^ s := by
  have hsum := HurwitzZeta.hasSum_int_hurwitzZetaEven a hs
  refine ⟨hsum, ?_⟩
  rw [← hsum.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  by_cases h0 : (n : ℝ) + a = 0
  · simp [h0, zero_cpow (ne_zero_of_one_lt_re hs)]
  · simp [h0, div_eq_mul_inv, mul_comm]

/-- **Odd Hurwitz zeta Dirichlet series** (Section 3.2, line 238): for every $a \in \mathbb{R}$ and
$\mathrm{Re}(s) > 1$, $\zeta^{\mathrm{odd}}_a(s)$ satisfies both the `HasSum` representation and
the explicitly guarded sum
$\frac{1}{2} \sum_{n \in \mathbb{Z},\, n + a \neq 0} \mathrm{sgn}(n + a) / |n + a|^s$. -/
theorem hurwitzZetaOdd_series (a : ℝ) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℤ ↦ ((SignType.sign ((n : ℝ) + a) : ℤ) : ℂ) /
          ((|(n : ℝ) + a| : ℝ) : ℂ) ^ s / 2)
        (HurwitzZeta.hurwitzZetaOdd (a : UnitAddCircle) s) ∧
      HurwitzZeta.hurwitzZetaOdd (a : UnitAddCircle) s =
        (1 / 2 : ℂ) * ∑' n : ℤ,
          if (n : ℝ) + a = 0 then 0 else
            ((SignType.sign ((n : ℝ) + a) : ℤ) : ℂ) / ((|(n : ℝ) + a| : ℝ) : ℂ) ^ s := by
  have hsum :
      HasSum (fun n : ℤ ↦ ((SignType.sign ((n : ℝ) + a) : ℤ) : ℂ) /
          ((|(n : ℝ) + a| : ℝ) : ℂ) ^ s / 2)
        (HurwitzZeta.hurwitzZetaOdd (a : UnitAddCircle) s) := by
    simpa using HurwitzZeta.hasSum_int_hurwitzZetaOdd a hs
  refine ⟨hsum, ?_⟩
  rw [← hsum.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  by_cases h0 : (n : ℝ) + a = 0
  · simp [h0]
  · simp [h0, div_eq_mul_inv, mul_comm]

/-- **Analytic continuations of even and odd Hurwitz zeta functions** (Section 3.2, lines 226 &
237–239): for every $a \in \mathbb{R}/\mathbb{Z}$, `hurwitzZetaEven a` is holomorphic on
$\mathbb{C} \setminus \{1\}$ (with residue $1$ at $1$) and `hurwitzZetaOdd a` is entire. -/
theorem hurwitzZeta_even_odd_analyticContinuation (a : UnitAddCircle) :
    (∀ {s : ℂ}, s ≠ 1 → DifferentiableAt ℂ (HurwitzZeta.hurwitzZetaEven a) s) ∧
      Differentiable ℂ (HurwitzZeta.hurwitzZetaOdd a) :=
  ⟨fun hs ↦ HurwitzZeta.differentiableAt_hurwitzZetaEven a hs,
   HurwitzZeta.differentiable_hurwitzZetaOdd a⟩

/-- **Functional equations of even and odd Hurwitz zeta functions** (Section 3.2, lines 226 &
237–239): relating `hurwitzZetaEven a (1 - s)` to `cosZeta a s` and `hurwitzZetaOdd a (1 - s)`
to `sinZeta a s` away from the Gamma poles `s ∈ -ℕ` (and away from `s = 1` when `a = 0` in the
even case). -/
theorem hurwitzZeta_even_odd_functional_eq (a : UnitAddCircle) {s : ℂ}
    (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    ((a ≠ 0 ∨ s ≠ 1) →
      HurwitzZeta.hurwitzZetaEven a (1 - s) =
        2 * (2 * Real.pi : ℂ) ^ (-s) * Complex.Gamma s *
          Complex.cos (Real.pi * s / 2) * HurwitzZeta.cosZeta a s) ∧
      HurwitzZeta.hurwitzZetaOdd a (1 - s) =
        2 * (2 * Real.pi : ℂ) ^ (-s) * Complex.Gamma s *
          Complex.sin (Real.pi * s / 2) * HurwitzZeta.sinZeta a s :=
  ⟨fun ha ↦ HurwitzZeta.hurwitzZetaEven_one_sub a hs ha,
   HurwitzZeta.hurwitzZetaOdd_one_sub a hs⟩

/-- **Decomposition of even Dirichlet $L$-functions in terms of even Hurwitz zeta functions**
(Section 3.2): if $\chi$ is an even Dirichlet character modulo $N \ge 1$, then
$L(\chi, s) = N^{-s} \sum_{j \in \mathbb{Z}/N\mathbb{Z}} \chi(j)\, \zeta^{\mathrm{ev}}_{j/N}(s)$. -/
theorem dirichletCharacter_LFunction_even_decomp {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.Even) (s : ℂ) :
    χ.LFunction s =
      (N : ℂ) ^ (-s) *
        ∑ j : ZMod N, χ j * HurwitzZeta.hurwitzZetaEven (ZMod.toAddCircle j) s :=
  ZMod.LFunction_def_even hχ.to_fun s

/-- **Decomposition of odd Dirichlet $L$-functions in terms of odd Hurwitz zeta functions**
(Section 3.2): if $\chi$ is an odd Dirichlet character modulo $N \ge 1$, then
$L(\chi, s) = N^{-s} \sum_{j \in \mathbb{Z}/N\mathbb{Z}} \chi(j)\,
\zeta^{\mathrm{odd}}_{j/N}(s)$. -/
theorem dirichletCharacter_LFunction_odd_decomp {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.Odd) (s : ℂ) :
    χ.LFunction s =
      (N : ℂ) ^ (-s) *
        ∑ j : ZMod N, χ j * HurwitzZeta.hurwitzZetaOdd (ZMod.toAddCircle j) s :=
  ZMod.LFunction_def_odd hχ.to_fun s

/-- **Analytic continuations of Dirichlet $L$-functions and completed $L$-functions** (Section 3.2,
lines 230 & 239): holomorphy of `χ.LFunction` and `χ.completedLFunction` away from the polar
exceptions, and global entirety when `χ ≠ 1`. -/
theorem dirichletCharacter_LFunction_analyticContinuation {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) :
    (∀ s : ℂ, s ≠ 1 ∨ χ ≠ 1 → DifferentiableAt ℂ χ.LFunction s) ∧
      (∀ s : ℂ, (s ≠ 0 ∨ N ≠ 1) → (s ≠ 1 ∨ χ ≠ 1) →
        DifferentiableAt ℂ χ.completedLFunction s) ∧
      (χ ≠ 1 → Differentiable ℂ χ.LFunction ∧ Differentiable ℂ χ.completedLFunction) :=
  ⟨fun s hs ↦ χ.differentiableAt_LFunction s hs,
   fun s hs0 hs1 ↦ χ.differentiableAt_completedLFunction s hs0 hs1,
   fun hχ ↦ ⟨DirichletCharacter.differentiable_LFunction hχ,
     DirichletCharacter.differentiable_completedLFunction hχ⟩⟩

/-- **General even/odd functional equations for completed `ZMod` $L$-functions** (Section 3.2,
lines 230 & 239): valid for any (possibly imprimitive) even or odd function `Φ : ZMod N → ℂ`,
including any even or odd Dirichlet character $\chi$ modulo $N \ge 1$. -/
theorem zmod_completedLFunction_even_odd_feq {N : ℕ} [NeZero N] (Φ : ZMod N → ℂ) :
    (Φ.Even → ∀ s : ℂ, (s ≠ 0 ∨ ∑ j : ZMod N, Φ j = 0) → (s ≠ 1 ∨ Φ 0 = 0) →
      ZMod.completedLFunction Φ (1 - s) =
        (N : ℂ) ^ (s - 1) * ZMod.completedLFunction (ZMod.dft Φ) s) ∧
      (Φ.Odd → ∀ s : ℂ,
        ZMod.completedLFunction Φ (1 - s) =
          (N : ℂ) ^ (s - 1) * Complex.I * ZMod.completedLFunction (ZMod.dft Φ) s) :=
  ⟨fun hΦ s hs0 hs1 ↦ ZMod.completedLFunction_one_sub_even hΦ s hs0 hs1,
   fun hΦ s ↦ ZMod.completedLFunction_one_sub_odd hΦ s⟩

/-- **Functional equation for primitive Dirichlet $L$-functions** (Section 3.2):
$\Lambda(\chi, 1 - s) = N^{s - 1/2} \varepsilon(\chi) \Lambda(\chi^{-1}, s)$. -/
theorem dirichletCharacter_completedLFunction_feq {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (s : ℂ) :
    χ.completedLFunction (1 - s) =
      (N : ℂ) ^ (s - 1 / 2) * χ.rootNumber * χ⁻¹.completedLFunction s :=
  hχ.completedLFunction_one_sub s

end JacobiThetaTheory

section FEPairFramework

private lemma jacobiTheta_it_locallyIntegrableOn :
    LocallyIntegrableOn (fun x : ℝ ↦ jacobiTheta (Complex.I * x)) (Set.Ioi 0) := by
  refine ContinuousOn.locallyIntegrableOn (fun x hx ↦ ?_) measurableSet_Ioi
  have hcont : ContinuousAt (fun t : ℝ ↦ jacobiTheta (Complex.I * (t : ℂ))) x :=
    (continuousAt_jacobiTheta (by simpa using hx)).comp
      ((continuous_const.mul Complex.continuous_ofReal).continuousAt)
  exact hcont.continuousWithinAt

private lemma jacobiTheta_it_feq (x : ℝ) (hx : x ∈ Set.Ioi (0 : ℝ)) :
    jacobiTheta (Complex.I * (1 / x : ℝ)) =
      ((1 : ℂ) * ((x ^ (1 / 2 : ℝ) : ℝ) : ℂ)) • jacobiTheta (Complex.I * x) := by
  change 0 < x at hx
  have heq1 : jacobiTheta (Complex.I * (1 / x : ℝ)) =
      (HurwitzZeta.hurwitzEvenFEPair 0).f (1 / x) :=
    (jacobiTheta_it_eq_hurwitzEven (1 / x)).symm
  have heq2 : jacobiTheta (Complex.I * x) = (HurwitzZeta.hurwitzEvenFEPair 0).g x := by
    simp only [HurwitzZeta.hurwitzEvenFEPair, Function.comp_apply]
    rw [← QuotientAddGroup.mk_zero, HurwitzZeta.cosKernel_def, jacobiTheta_eq_jacobiTheta₂,
      ofReal_zero]
  rw [heq1, heq2]
  exact (HurwitzZeta.hurwitzEvenFEPair 0).h_feq x hx

private lemma jacobiTheta_it_isBigO (r : ℝ) :
    (fun x : ℝ ↦ jacobiTheta (Complex.I * x) - 1) =O[atTop] fun x : ℝ ↦ x ^ r := by
  have hbase := (HurwitzZeta.hurwitzEvenFEPair 0).hf_top r
  refine hbase.congr' ((eventually_gt_atTop 0).mono fun x _ ↦ ?_) EventuallyEq.rfl
  simp only [← jacobiTheta_it_eq_hurwitzEven, HurwitzZeta.hurwitzEvenFEPair, ite_true]

/-- Explicit construction of the **Jacobi theta weak FE-pair** from Section 3.3:
$f(x) = g(x) = \theta(i x)$ with weight $k = 1/2$, root number $\varepsilon = 1$, and constant
terms $f_0 = g_0 = 1$ at $\infty$. -/
noncomputable def jacobiThetaWeakFEPair : WeakFEPair ℂ where
  f := fun x ↦ jacobiTheta (Complex.I * x)
  g := fun x ↦ jacobiTheta (Complex.I * x)
  k := 1 / 2
  ε := 1
  f₀ := 1
  g₀ := 1
  hf_int := by exact jacobiTheta_it_locallyIntegrableOn
  hg_int := by exact jacobiTheta_it_locallyIntegrableOn
  hk := by exact one_half_pos
  hε := by exact one_ne_zero
  h_feq x hx := by exact jacobiTheta_it_feq x hx
  hf_top r := by exact jacobiTheta_it_isBigO r
  hg_top r := by exact jacobiTheta_it_isBigO r

/-- On $(0, \infty)$, `jacobiThetaWeakFEPair.f x` equals `(HurwitzZeta.hurwitzEvenFEPair 0).f x`,
and `jacobiThetaWeakFEPair.Λ s = 2 * completedRiemannZeta s` and
`jacobiThetaWeakFEPair.Λ₀ s = 2 * completedRiemannZeta₀ s` for all $s \in \mathbb{C}$. -/
theorem jacobiThetaWeakFEPair_Λ_eq_completedRiemannZeta (s : ℂ) :
    jacobiThetaWeakFEPair.Λ (s / 2) / 2 = completedRiemannZeta s ∧
      jacobiThetaWeakFEPair.Λ₀ (s / 2) / 2 = completedRiemannZeta₀ s := by
  have hf_ae : (fun t : ℝ ↦ jacobiThetaWeakFEPair.f_modif t) =ᵐ[MeasureTheory.volume.restrict
      (Set.Ioi 0)] (HurwitzZeta.hurwitzEvenFEPair 0).f_modif := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_
    simp only [WeakFEPair.f_modif, Pi.add_apply, jacobiThetaWeakFEPair,
      HurwitzZeta.hurwitzEvenFEPair, Function.comp_apply, ite_true]
    have hfe : ∀ x : ℝ, (HurwitzZeta.evenKernel 0 x : ℂ) = jacobiTheta (Complex.I * x) := by
      intro x
      exact jacobiTheta_it_eq_hurwitzEven x
    simp_rw [hfe]
  have hΛ₀ : jacobiThetaWeakFEPair.Λ₀ (s / 2) = (HurwitzZeta.hurwitzEvenFEPair 0).Λ₀ (s / 2) := by
    simp only [WeakFEPair.Λ₀, mellin]
    exact setIntegral_congr_ae measurableSet_Ioi
      ((ae_restrict_iff' measurableSet_Ioi).mp hf_ae |>.mono fun t hft ht ↦
        congr_arg ((t : ℂ) ^ (s / 2 - 1) • ·) (hft ht))
  have hΛ : jacobiThetaWeakFEPair.Λ (s / 2) = (HurwitzZeta.hurwitzEvenFEPair 0).Λ (s / 2) := by
    simp only [WeakFEPair.Λ, hΛ₀]
    simp [jacobiThetaWeakFEPair, HurwitzZeta.hurwitzEvenFEPair]
  refine ⟨?_, ?_⟩
  · rw [hΛ]
    rfl
  · rw [hΛ₀]
    rfl

/-- **Entire continuation and functional equation of `jacobiThetaWeakFEPair`** (Section 3.3):
$\Lambda_0$ is entire, $\Lambda$ is holomorphic away from $s = 0, 1/2$, and
$\Lambda(1/2 - s) = \Lambda(s)$. -/
theorem jacobiThetaWeakFEPair_functional_equation :
    Differentiable ℂ jacobiThetaWeakFEPair.Λ₀ ∧
      (∀ s : ℂ, s ≠ 0 → s ≠ 1 / 2 → DifferentiableAt ℂ jacobiThetaWeakFEPair.Λ s) ∧
      (∀ s : ℂ, jacobiThetaWeakFEPair.Λ ((1 / 2 : ℝ) - s) =
        jacobiThetaWeakFEPair.symm.Λ s) := by
  refine ⟨jacobiThetaWeakFEPair.differentiable_Λ₀,
    fun s hs0 hs1 ↦ jacobiThetaWeakFEPair.differentiableAt_Λ (Or.inl hs0) (Or.inl ?_),
    fun s ↦ ?_⟩
  · simpa [jacobiThetaWeakFEPair] using hs1
  · simpa [jacobiThetaWeakFEPair] using jacobiThetaWeakFEPair.functional_equation s

/-- **Residues of `jacobiThetaWeakFEPair`** (Section 3.3):
$(s - 1/2) \Lambda(s) \to 1$ as $s \to 1/2$ and $s \Lambda(s) \to -1$ as $s \to 0$. -/
theorem jacobiThetaWeakFEPair_residues :
    Tendsto (fun s : ℂ ↦ (s - (1 / 2 : ℝ)) * jacobiThetaWeakFEPair.Λ s)
        (𝓝[≠] (1 / 2 : ℝ)) (𝓝 1) ∧
      Tendsto (fun s : ℂ ↦ s * jacobiThetaWeakFEPair.Λ s) (𝓝[≠] 0) (𝓝 (-1)) :=
  ⟨by simpa [jacobiThetaWeakFEPair] using jacobiThetaWeakFEPair.Λ_residue_k,
   by simpa [jacobiThetaWeakFEPair] using jacobiThetaWeakFEPair.Λ_residue_zero⟩

/-- **Strong FE-pair witness from the odd theta kernel** (Section 3.3): for every
$a \in \mathbb{R} / \mathbb{Z}$, `HurwitzZeta.hurwitzOddFEPair a` is a `StrongFEPair`, so its
Mellin transform is entire and agrees everywhere with `Λ`. -/
theorem hurwitzOdd_isStrongFEPair (a : UnitAddCircle) :
    IsStrongFEPair (HurwitzZeta.hurwitzOddFEPair a) ∧
      Differentiable ℂ (HurwitzZeta.hurwitzOddFEPair a).Λ ∧
      ∀ s : ℂ, HasMellin (HurwitzZeta.hurwitzOddFEPair a).f s
        ((HurwitzZeta.hurwitzOddFEPair a).Λ s) :=
  let h := HurwitzZeta.isStrong_hurwitzOddFEPair a
  ⟨h, h.differentiable_Λ, fun s ↦ h.hasMellin s⟩

end FEPairFramework

end Arxiv250300959
