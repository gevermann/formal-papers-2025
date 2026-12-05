module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuriy Golovaty, Rostyslav Hryniv, Stanislav
   Lavrynenko, "Transmission resonances in scattering by $\delta'$-like combs", arXiv:2503.23837
   (v1), https://arxiv.org/abs/2503.23837, DOI: https://doi.org/10.1088/1751-8121/ade7da.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23837.ExactSingleDipoleODE

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact $n$-Dipole Schrödinger Array, Theorem 6 Convergence, and $V \equiv 0$ Counterexample

Formalization of the exact scaled $n$-dipole Schrödinger scattering solution
`exactDipoleArrayWavefunction` solving `IsDipoleArraySchrodingerSolution` (eq. `(5.12)`), its
exact $O(\varepsilon)$ transfer-matrix approximation and Theorem 6 convergence
$T_{n,\varepsilon}^{\mathrm{ex}}(V; k) \to T_n(\theta, k)$ as $\varepsilon \to 0^+$, together
with the $V \equiv 0$ counterexample showing that the literal zero-energy formula `(5.4)` in
Theorem 5 (`main.tex:840-948`) differs from the true ODE transfer matrix of `(5.5)`. All results
are proved under standard Lean axioms.

## Main declarations

- `zeroPotential_isZeroEnergyResonant`, `thm5_zeroPotential_counterexample`: verification that
  $(V \equiv 0, u \equiv 1)$ satisfies all Theorem 5 hypotheses with $\theta = 1$, $\eta = 2$,
  yet eq. `(5.4)` disagrees with the exact free Schrödinger transfer matrix $I$ for
  $\varepsilon > 0$, $k \ne 0$.
- `exactArrayDipoleTransferMatrix`, `exactArrayDipoleTransferMatrix_inSU11`,
  `exactArrayDipoleTransmissionAmp`, `exactArrayDipoleReflectionAmp`,
  `exactArrayDipoleTransmissionProb`: exact $n$-dipole array transfer matrix and scattering
  amplitudes.
- `exactDipoleArrayWavefunction`, `exactDipoleArrayWavefunction_isSchrodingerSolution`,
  `exactDipoleArrayWavefunction_hasLeftAsymptotics`: exact $C^1$ scattering solution of the
  scaled $n$-dipole Schrödinger equation `(5.12)`.
- `exactArrayDipoleTransferMatrix_sub_combTransferMatrix_norm_le`,
  `thm6_exactDipoleArray_transmissionProb_tendsto`: $O(\varepsilon)$ transfer-matrix convergence
  and $\lim_{\varepsilon \to 0^+} T_{n,\varepsilon}^{\mathrm{ex}}(V; k) = T_n(\theta, k)$ for
  all $k \ne 0$.

## Source correspondence

- `main.tex`, Section 5 (`\label{sec:example}`, Theorem 5
  `\label{thm:TransMatrixV}`, Theorem 6 `\label{PotentialVeps}`, lines 834–1003,
  eqs. `(5.4)`–`(5.13)`).
-/

public section

namespace Papers.arxiv_2503_23837

open Complex Filter MeasureTheory Topology
open scoped ContDiff

/-! ### Zero-potential counterexample to literal eq. `(5.4)` in Theorem 5 -/

/-- Verification that the zero potential $V \equiv 0$ with constant half-bound state $u \equiv 1$
satisfies `IsZeroEnergyResonant` with $\theta = 1$ and $\eta = 2$. -/
theorem zeroPotential_isZeroEnergyResonant :
    IsZeroEnergyResonant (fun _ => 0) (fun _ => 1) ∧
    resonanceContrast (fun _ => 1) = 1 ∧
    dipoleEta (fun _ => 1) = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · refine Iff.mpr isZeroEnergyResonant_iff ⟨by simp, integrable_zero _ _ _, contDiff_const,
      fun _ _ => rfl, fun _ _ => rfl, one_ne_zero, one_ne_zero, fun _ _ => one_ne_zero,
      fun x _ _ => ?_⟩
    simpa [deriv_const'] using hasDerivAt_const x (0 : ℝ)
  · simp [resonanceContrast_apply]
  · simp only [dipoleEta_apply, one_pow, inv_one, one_mul, intervalIntegral.integral_const,
      smul_eq_mul]
    norm_num

/-- Counterexample showing that literal eq. `(5.4)` (`main.tex:843-848`) disagrees with the exact
ODE transfer matrix of eq. `(5.5)` (`main.tex:836`): for $V \equiv 0$, $u \equiv 1$ ($\theta = 1$,
$\eta = 2$) and any $\varepsilon > 0$, $k \ne 0$, the exact free Schrödinger plane wave $e^{ikx}$
gives transfer matrix $I$ and transmission probability $1$, whereas `singleDipoleTransferMatrix`
has nonzero `(1, 0)` entry $i\varepsilon k e^{2ikx_0}$ and gives
$T_{1,\varepsilon}(0; k) = (1 + \varepsilon^2 k^2)^{-1} < 1$. -/
theorem thm5_zeroPotential_counterexample {eps : ℝ} (heps : 0 < eps) (x₀ : ℝ) {k : ℝ}
    (hk : k ≠ 0) :
    singleDipoleTransferMatrix (resonanceContrast (fun _ => 1)) (dipoleEta (fun _ => 1))
        eps x₀ k ≠
      exactSingleDipoleTransferMatrix (fun _ => 0) eps x₀ k ∧
    IsDipoleArraySchrodingerSolution (fun _ => 0) eps k 1
      (fun x => Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) ∧
    HasDipoleArrayLeftAsymptotics 1 0 eps k 1
      (fun x => Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) ∧
    dipoleArrayTransmissionProb (resonanceContrast (fun _ => 1)) (dipoleEta (fun _ => 1))
        eps k 1 < 1 := by
  obtain ⟨_, hθ, hη⟩ := zeroPotential_isZeroEnergyResonant
  rw [hθ, hη]
  have hexact := exactSingleDipoleTransferMatrix_zero_potential heps.ne' x₀ hk
  have hepsC : (eps : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr heps.ne'
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have h10_ne : singleDipoleTransferMatrix 1 2 eps x₀ k 1 0 ≠ 0 := by
    rw [singleDipoleTransferMatrix_apply_10]
    have hexp_ne : Complex.exp (2 * Complex.I * (k : ℂ) * (x₀ : ℂ)) ≠ 0 :=
      Complex.exp_ne_zero _
    have hcoeff : ((1 / (2 * 1) : ℝ) : ℂ) *
        ((((1 : ℝ) ^ 2 - 1 : ℝ) : ℂ) + Complex.I * (eps : ℂ) * (k : ℂ) * ((2 : ℝ) : ℂ)) =
        Complex.I * (eps : ℂ) * (k : ℂ) := by
      push_cast; ring
    rw [hcoeff]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hepsC) hkC) hexp_ne
  have hne : singleDipoleTransferMatrix 1 2 eps x₀ k ≠
      exactSingleDipoleTransferMatrix (fun _ => 0) eps x₀ k := by
    intro heq
    apply h10_ne
    rw [heq, hexact]
    simp
  let ψ : ℝ → ℂ := fun x => Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))
  have hψ_diff : ∀ x : ℝ, HasDerivAt ψ (Complex.I * (k : ℂ) * ψ x) x := by
    intro x
    have hlin : HasDerivAt (fun s : ℝ => Complex.I * (k : ℂ) * (s : ℂ))
        (Complex.I * (k : ℂ)) x := by
      simpa using ((hasDerivAt_id x).ofReal_comp).const_mul (Complex.I * (k : ℂ))
    simpa [ψ, mul_comm] using hlin.cexp
  have hψ_d : deriv ψ = fun x : ℝ => Complex.I * (k : ℂ) * ψ x :=
    funext fun x => (hψ_diff x).deriv
  have hψ_cont : Continuous (deriv ψ) := by
    rw [hψ_d]
    have hcont : Continuous ψ := by
      unfold ψ
      fun_prop
    exact continuous_const.mul hcont
  have hψ_C1 : ContDiff ℝ 1 ψ := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun x => (hψ_diff x).differentiableAt, hψ_cont⟩
  have hψ_ode : IsDipoleArraySchrodingerSolution (fun _ => 0) eps k 1 ψ := by
    rw [isDipoleArraySchrodingerSolution_iff]
    refine ⟨hψ_C1, fun x _ => ?_⟩
    rw [hψ_d]
    have hd2 : HasDerivAt (fun s : ℝ => Complex.I * (k : ℂ) * ψ s)
        (-(k : ℂ) ^ 2 * ψ x) x := by
      refine ((hψ_diff x).const_mul (Complex.I * (k : ℂ))).congr_deriv ?_
      rw [show Complex.I * (k : ℂ) * (Complex.I * (k : ℂ) * ψ x) =
        Complex.I ^ 2 * (k : ℂ) ^ 2 * ψ x by ring, Complex.I_sq]
      ring
    convert hd2 using 1
    simp
  have hψ_left : HasDipoleArrayLeftAsymptotics 1 0 eps k 1 ψ := by
    rw [hasDipoleArrayLeftAsymptotics_iff]
    exact ⟨fun x _ => by simp [ψ], fun x _ => by simp [ψ]⟩
  have hT_lt : dipoleArrayTransmissionProb 1 2 eps k 1 < 1 := by
    rw [dipoleArrayTransmissionProb_apply, arrayDipoleTransferMatrix_one,
      singleDipoleTransferMatrix_apply_11, Complex.normSq_inv]
    have hexp1 : Complex.normSq (Complex.exp (2 * Complex.I * (eps : ℂ) * (k : ℂ))) = 1 := by
      rw [show 2 * Complex.I * (eps : ℂ) * (k : ℂ) = (((2 * eps * k : ℝ) : ℂ) * Complex.I) by
        push_cast; ring, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
    have hc : ((1 / (2 * (1 : ℝ)) : ℝ) : ℂ) *
        ((((1 : ℝ) ^ 2 + 1 : ℝ) : ℂ) - Complex.I * (eps : ℂ) * (k : ℂ) * ((2 : ℝ) : ℂ)) =
        ((1 : ℂ) - Complex.I * ((eps * k : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hc, Complex.normSq_mul, hexp1, mul_one]
    have hns : Complex.normSq ((1 : ℂ) - Complex.I * ((eps * k : ℝ) : ℂ)) =
        1 + eps ^ 2 * k ^ 2 := by
      rw [show (1 : ℂ) - Complex.I * ((eps * k : ℝ) : ℂ) = ⟨1, -(eps * k)⟩ from
        Complex.ext (by simp) (by simp), Complex.normSq_apply]
      ring
    rw [hns]
    exact inv_lt_one_of_one_lt₀ (by nlinarith [mul_pos (sq_pos_of_pos heps) (sq_pos_of_ne_zero hk)])
  exact ⟨hne, hψ_ode, hψ_left, hT_lt⟩

/-! ### Exact $n$-dipole array transfer matrix and scattering amplitudes -/

/-- Exact $n$-dipole array transfer matrix
$M_{n,\varepsilon}^{\mathrm{ex}}(V; k) = M_\varepsilon^{\mathrm{ex}}(V; n-1, k) \cdots
M_\varepsilon^{\mathrm{ex}}(V; 0, k)$. -/
noncomputable def exactArrayDipoleTransferMatrix
    (V : ℝ → ℝ) (eps k : ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | n + 1 =>
      exactSingleDipoleTransferMatrix V eps (n : ℝ) k * exactArrayDipoleTransferMatrix V eps k n

@[simp]
theorem exactArrayDipoleTransferMatrix_zero (V : ℝ → ℝ) (eps k : ℝ) :
    exactArrayDipoleTransferMatrix V eps k 0 = 1 :=
  exactArrayDipoleTransferMatrix.eq_1 V eps k

@[simp]
theorem exactArrayDipoleTransferMatrix_succ (V : ℝ → ℝ) (eps k : ℝ) (n : ℕ) :
    exactArrayDipoleTransferMatrix V eps k (n + 1) =
      exactSingleDipoleTransferMatrix V eps (n : ℝ) k *
        exactArrayDipoleTransferMatrix V eps k n :=
  exactArrayDipoleTransferMatrix.eq_2 V eps k n

theorem exactArrayDipoleTransferMatrix_one (V : ℝ → ℝ) (eps k : ℝ) :
    exactArrayDipoleTransferMatrix V eps k 1 = exactSingleDipoleTransferMatrix V eps 0 k := by
  simp

theorem exactArrayDipoleTransferMatrix_inSU11 {V : ℝ → ℝ}
    (hV : IntegrableOn V (Set.Icc (-1) 1) volume) {eps : ℝ} (heps : eps ≠ 0) {k : ℝ}
    (hk : k ≠ 0) (n : ℕ) :
    InSU11 (exactArrayDipoleTransferMatrix V eps k n) := by
  induction n with
  | zero => simp [inSU11_one]
  | succ n ih =>
    rw [exactArrayDipoleTransferMatrix_succ]
    exact (exactSingleDipoleTransferMatrix_inSU11 hV heps (n : ℝ) hk).mul ih

/-- Exact $n$-dipole array transmission amplitude
$t_{n,\varepsilon}^{\mathrm{ex}}(V; k) = (M_{n,\varepsilon}^{\mathrm{ex}}(V; k)_{1,1})^{-1}$. -/
noncomputable def exactArrayDipoleTransmissionAmp (V : ℝ → ℝ) (eps k : ℝ) (n : ℕ) : ℂ :=
  (exactArrayDipoleTransferMatrix V eps k n 1 1)⁻¹

/-- Exact $n$-dipole array reflection amplitude
$r_{n,\varepsilon}^{\mathrm{ex}}(V; k) =
-(M_{n,\varepsilon}^{\mathrm{ex}}(V; k)_{1,0} / M_{n,\varepsilon}^{\mathrm{ex}}(V; k)_{1,1})$. -/
noncomputable def exactArrayDipoleReflectionAmp (V : ℝ → ℝ) (eps k : ℝ) (n : ℕ) : ℂ :=
  -(exactArrayDipoleTransferMatrix V eps k n 1 0 / exactArrayDipoleTransferMatrix V eps k n 1 1)

/-- Exact $n$-dipole array transmission probability
$T_{n,\varepsilon}^{\mathrm{ex}}(V; k) = |t_{n,\varepsilon}^{\mathrm{ex}}(V; k)|^2$. -/
noncomputable def exactArrayDipoleTransmissionProb (V : ℝ → ℝ) (eps k : ℝ) (n : ℕ) : ℝ :=
  Complex.normSq (exactArrayDipoleTransmissionAmp V eps k n)

theorem exactArrayDipoleTransmissionAmp_def (V : ℝ → ℝ) (eps k : ℝ) (n : ℕ) :
    exactArrayDipoleTransmissionAmp V eps k n =
      (exactArrayDipoleTransferMatrix V eps k n 1 1)⁻¹ := by
  unfold exactArrayDipoleTransmissionAmp; rfl

theorem exactArrayDipoleReflectionAmp_def (V : ℝ → ℝ) (eps k : ℝ) (n : ℕ) :
    exactArrayDipoleReflectionAmp V eps k n =
      -(exactArrayDipoleTransferMatrix V eps k n 1 0 /
        exactArrayDipoleTransferMatrix V eps k n 1 1) := by
  unfold exactArrayDipoleReflectionAmp; rfl

theorem exactArrayDipoleTransmissionProb_def (V : ℝ → ℝ) (eps k : ℝ) (n : ℕ) :
    exactArrayDipoleTransmissionProb V eps k n =
      Complex.normSq (exactArrayDipoleTransmissionAmp V eps k n) := by
  unfold exactArrayDipoleTransmissionProb; rfl

/-! ### Exact $C^1$ $n$-dipole array wavefunction (`IsDipoleArraySchrodingerSolution`) -/

private noncomputable def exactArrayAlpha1 (V : ℝ → ℝ) (eps k : ℝ) (n m : ℕ) : ℂ :=
  exactArrayDipoleTransferMatrix V eps k m 0 0 +
    exactArrayDipoleTransferMatrix V eps k m 0 1 * exactArrayDipoleReflectionAmp V eps k n

private noncomputable def exactArrayAlpha2 (V : ℝ → ℝ) (eps k : ℝ) (n m : ℕ) : ℂ :=
  exactArrayDipoleTransferMatrix V eps k m 1 0 +
    exactArrayDipoleTransferMatrix V eps k m 1 1 * exactArrayDipoleReflectionAmp V eps k n

private noncomputable def exactArrayC1 (V : ℝ → ℝ) (eps k : ℝ) (n j : ℕ) : ℂ :=
  exactArrayAlpha1 V eps k n j * Complex.exp (Complex.I * k * ((j : ℝ) - eps)) +
    exactArrayAlpha2 V eps k n j * Complex.exp (-Complex.I * k * ((j : ℝ) - eps))

private noncomputable def exactArrayC2 (V : ℝ → ℝ) (eps k : ℝ) (n j : ℕ) : ℂ :=
  Complex.I * (eps : ℂ) * (k : ℂ) *
    (exactArrayAlpha1 V eps k n j * Complex.exp (Complex.I * k * ((j : ℝ) - eps)) -
      exactArrayAlpha2 V eps k n j * Complex.exp (-Complex.I * k * ((j : ℝ) - eps)))

private noncomputable def exactArrayPW (V : ℝ → ℝ) (eps k : ℝ) (n m : ℕ) (x : ℝ) : ℂ :=
  exactArrayAlpha1 V eps k n m * Complex.exp (Complex.I * k * x) +
    exactArrayAlpha2 V eps k n m * Complex.exp (-Complex.I * k * x)

private noncomputable def exactArrayPWDeriv (V : ℝ → ℝ) (eps k : ℝ) (n m : ℕ) (x : ℝ) : ℂ :=
  Complex.I * (k : ℂ) *
    (exactArrayAlpha1 V eps k n m * Complex.exp (Complex.I * k * x) -
      exactArrayAlpha2 V eps k n m * Complex.exp (-Complex.I * k * x))

private noncomputable def exactArrayInt (V : ℝ → ℝ) (eps k : ℝ) (n j : ℕ) (x : ℝ) : ℂ :=
  exactArrayC1 V eps k n j * (exactFund1 V eps k ((x - (j : ℝ)) / eps) : ℂ) +
    exactArrayC2 V eps k n j * (exactFund2 V eps k ((x - (j : ℝ)) / eps) : ℂ)

/-- Exact $C^1$ Carathéodory $n$-dipole array scattering wavefunction built from `exactFund1` and
`exactFund2` on each dipole support $[j - \varepsilon, j + \varepsilon]$ and plane waves
propagated by `exactArrayDipoleTransferMatrix` on the free gaps. -/
noncomputable def exactDipoleArrayWavefunction
    (V : ℝ → ℝ) (eps k : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  dipolePiecewiseSelect (exactArrayPW V eps k n) (exactArrayInt V eps k n) eps n x

private lemma hasDerivAt_affine_div' (eps x₀ x : ℝ) :
    HasDerivAt (fun s : ℝ => (s - x₀) / eps) eps⁻¹ x := by
  simpa [div_eq_mul_inv] using ((hasDerivAt_id x).sub_const x₀).mul_const eps⁻¹

private lemma exactArrayPW_hasDerivAt (V : ℝ → ℝ) (eps k : ℝ) (n m : ℕ) (x : ℝ) :
    HasDerivAt (exactArrayPW V eps k n m) (exactArrayPWDeriv V eps k n m x) x := by
  have h1 : HasDerivAt (fun s : ℝ => Complex.I * (k : ℂ) * (s : ℂ)) (Complex.I * (k : ℂ)) x := by
    simpa using ((hasDerivAt_id x).ofReal_comp).const_mul (Complex.I * (k : ℂ))
  have h2 :
      HasDerivAt (fun s : ℝ => -Complex.I * (k : ℂ) * (s : ℂ)) (-Complex.I * (k : ℂ)) x := by
    simpa using ((hasDerivAt_id x).ofReal_comp).const_mul (-Complex.I * (k : ℂ))
  have hd := (((Complex.hasDerivAt_exp _).comp x h1).const_mul
      (exactArrayAlpha1 V eps k n m)).add
    (((Complex.hasDerivAt_exp _).comp x h2).const_mul (exactArrayAlpha2 V eps k n m))
  exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
    dsimp [exactArrayPW])).congr_deriv (by dsimp [exactArrayPWDeriv]; ring)

private lemma exactArrayPWDeriv_hasDerivAt (V : ℝ → ℝ) (eps k : ℝ) (n m : ℕ) (x : ℝ) :
    HasDerivAt (exactArrayPWDeriv V eps k n m) (-(k : ℂ) ^ 2 * exactArrayPW V eps k n m x) x := by
  have h1 : HasDerivAt (fun s : ℝ => Complex.I * (k : ℂ) * (s : ℂ)) (Complex.I * (k : ℂ)) x := by
    simpa using ((hasDerivAt_id x).ofReal_comp).const_mul (Complex.I * (k : ℂ))
  have h2 :
      HasDerivAt (fun s : ℝ => -Complex.I * (k : ℂ) * (s : ℂ)) (-Complex.I * (k : ℂ)) x := by
    simpa using ((hasDerivAt_id x).ofReal_comp).const_mul (-Complex.I * (k : ℂ))
  have hd := ((((Complex.hasDerivAt_exp _).comp x h1).const_mul
      (exactArrayAlpha1 V eps k n m)).sub
    (((Complex.hasDerivAt_exp _).comp x h2).const_mul
      (exactArrayAlpha2 V eps k n m))).const_mul (Complex.I * (k : ℂ))
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
    dsimp [exactArrayPWDeriv])).congr_deriv ?_
  dsimp [exactArrayPW]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  set α₁ := exactArrayAlpha1 V eps k n m
  set α₂ := exactArrayAlpha2 V eps k n m
  calc
    Complex.I * (k : ℂ) *
        (α₁ * (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * (Complex.I * (k : ℂ))) -
          α₂ * (Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * (-Complex.I * (k : ℂ))))
      = Complex.I ^ 2 * (k : ℂ) ^ 2 *
          (α₁ * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) +
            α₂ * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) := by ring
    _ = -((k : ℂ) ^ 2) *
          (α₁ * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) +
            α₂ * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) := by rw [hI2]; ring

private lemma exactArrayInt_hasDerivAt (V : ℝ → ℝ) (eps k : ℝ) (n j : ℕ) (x : ℝ) :
    HasDerivAt (exactArrayInt V eps k n j)
      (((eps : ℂ)⁻¹) * exactArrayC1 V eps k n j *
          ((exactFund1Deriv V eps k ((x - (j : ℝ)) / eps) : ℝ) : ℂ) +
        ((eps : ℂ)⁻¹) * exactArrayC2 V eps k n j *
          ((exactFund2Deriv V eps k ((x - (j : ℝ)) / eps) : ℝ) : ℂ)) x := by
  have haff := hasDerivAt_affine_div' eps (j : ℝ) x
  have h1 := ((exactFund1_hasDerivAt V eps k _).comp x haff).ofReal_comp
  have h2 := ((exactFund2_hasDerivAt V eps k _).comp x haff).ofReal_comp
  have hsum := (h1.const_mul (exactArrayC1 V eps k n j)).add
    (h2.const_mul (exactArrayC2 V eps k n j))
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
    dsimp [exactArrayInt, Function.comp_def])).congr_deriv ?_
  simp only [Complex.ofReal_mul, Complex.ofReal_inv]
  ring

private lemma exactArrayInt_deriv_eq (V : ℝ → ℝ) (eps k : ℝ) (n j : ℕ) :
    deriv (exactArrayInt V eps k n j) = fun x : ℝ =>
      ((eps : ℂ)⁻¹) *
        (exactArrayC1 V eps k n j *
            ((exactFund1Deriv V eps k ((x - (j : ℝ)) / eps) : ℝ) : ℂ) +
          exactArrayC2 V eps k n j *
            ((exactFund2Deriv V eps k ((x - (j : ℝ)) / eps) : ℝ) : ℂ)) := by
  ext x
  rw [(exactArrayInt_hasDerivAt V eps k n j x).deriv]
  ring

private lemma exactArrayInt_deriv_continuous (V : ℝ → ℝ) (eps k : ℝ) (n j : ℕ) :
    Continuous (deriv (exactArrayInt V eps k n j)) := by
  rw [exactArrayInt_deriv_eq]
  have haff : Continuous (fun s : ℝ => (s - (j : ℝ)) / eps) := by fun_prop
  have h1 : Continuous (fun s : ℝ => exactFund1Deriv V eps k ((s - (j : ℝ)) / eps)) :=
    (exactFund1Deriv_continuous V eps k).comp haff
  have h2 : Continuous (fun s : ℝ => exactFund2Deriv V eps k ((s - (j : ℝ)) / eps)) :=
    (exactFund2Deriv_continuous V eps k).comp haff
  exact continuous_const.mul ((continuous_const.mul (Complex.continuous_ofReal.comp h1)).add
    (continuous_const.mul (Complex.continuous_ofReal.comp h2)))

private lemma exactArrayInt_hasSecondDeriv {V u : ℝ → ℝ} (h : IsZeroEnergyResonant V u)
    {eps : ℝ} (heps : 0 < eps) (k : ℝ) (n j : ℕ)
    {x : ℝ} (hx : x ∈ Set.Ioo ((j : ℝ) - eps) ((j : ℝ) + eps)) :
    HasDerivAt (deriv (exactArrayInt V eps k n j))
      ((((eps : ℂ)⁻¹ ^ 2 * (V ((x - (j : ℝ)) / eps) : ℂ)) - (k : ℂ) ^ 2) *
        exactArrayInt V eps k n j x) x := by
  rw [exactArrayInt_deriv_eq]
  have ht_gt : -1 < (x - (j : ℝ)) / eps := by rw [lt_div_iff₀ heps]; linarith [hx.1]
  have ht_lt : (x - (j : ℝ)) / eps < 1 := by rw [div_lt_iff₀ heps]; linarith [hx.2]
  have haff := hasDerivAt_affine_div' eps (j : ℝ) x
  have h1 := ((exactFund1Deriv_hasDerivAt_on_Ioo h eps k ⟨ht_gt, ht_lt⟩).comp x haff).ofReal_comp
  have h2 := ((exactFund2Deriv_hasDerivAt_on_Ioo h eps k ⟨ht_gt, ht_lt⟩).comp x haff).ofReal_comp
  have htot := ((h1.const_mul (exactArrayC1 V eps k n j)).add
    (h2.const_mul (exactArrayC2 V eps k n j))).const_mul ((eps : ℂ)⁻¹)
  refine htot.congr_deriv ?_
  have hepsC : (eps : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr heps.ne'
  dsimp [exactArrayInt]
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_inv]
  field_simp [hepsC]

private lemma exactArrayInt_endpoint_match {V : ℝ → ℝ}
    (hV : IntegrableOn V (Set.Icc (-1) 1) volume)
    {eps k : ℝ} (heps : 0 < eps) (hk : k ≠ 0) (n j : ℕ) :
    exactArrayPW V eps k n j ((j : ℝ) - eps) = exactArrayInt V eps k n j ((j : ℝ) - eps) ∧
    exactArrayPWDeriv V eps k n j ((j : ℝ) - eps) =
      deriv (exactArrayInt V eps k n j) ((j : ℝ) - eps) ∧
    exactArrayInt V eps k n j ((j : ℝ) + eps) =
      exactArrayPW V eps k n (j + 1) ((j : ℝ) + eps) ∧
    deriv (exactArrayInt V eps k n j) ((j : ℝ) + eps) =
      exactArrayPWDeriv V eps k n (j + 1) ((j : ℝ) + eps) := by
  have hβ1 : exactArrayAlpha1 V eps k n (j + 1) =
      exactSingleDipoleTransferMatrix V eps (j : ℝ) k 0 0 * exactArrayAlpha1 V eps k n j +
        exactSingleDipoleTransferMatrix V eps (j : ℝ) k 0 1 * exactArrayAlpha2 V eps k n j := by
    dsimp [exactArrayAlpha1, exactArrayAlpha2]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hβ2 : exactArrayAlpha2 V eps k n (j + 1) =
      exactSingleDipoleTransferMatrix V eps (j : ℝ) k 1 0 * exactArrayAlpha1 V eps k n j +
        exactSingleDipoleTransferMatrix V eps (j : ℝ) k 1 1 * exactArrayAlpha2 V eps k n j := by
    dsimp [exactArrayAlpha1, exactArrayAlpha2]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  obtain ⟨_, hm2, hp1, hp2⟩ :=
    (exactSingleDipole_matching_iff hV heps hk
      (exactArrayAlpha1 V eps k n j) (exactArrayAlpha2 V eps k n j)
      (exactArrayC1 V eps k n j) (exactArrayC2 V eps k n j)
      (exactArrayAlpha1 V eps k n (j + 1)) (exactArrayAlpha2 V eps k n (j + 1))).mpr
      ⟨⟨hβ1, hβ2⟩, rfl, rfl⟩
  have heps_ne : eps ≠ 0 := heps.ne'
  have hsub_arg : (((j : ℝ) - eps) - (j : ℝ)) / eps = -1 := by field_simp [heps_ne]; ring
  have hadd_arg : (((j : ℝ) + eps) - (j : ℝ)) / eps = 1 := by field_simp [heps_ne]; ring
  have hd_eq := exactArrayInt_deriv_eq V eps k n j
  have hd_left : deriv (exactArrayInt V eps k n j) ((j : ℝ) - eps) =
      ((eps : ℂ)⁻¹) * exactArrayC2 V eps k n j := by
    rw [hd_eq]; simp only [hsub_arg, exactFund1Deriv_neg_one, exactFund2Deriv_neg_one]
    push_cast; simp
  have hd_right : deriv (exactArrayInt V eps k n j) ((j : ℝ) + eps) =
      ((eps : ℂ)⁻¹) * ((exactFund1Deriv V eps k 1 : ℂ) * exactArrayC1 V eps k n j +
        (exactFund2Deriv V eps k 1 : ℂ) * exactArrayC2 V eps k n j) := by
    rw [hd_eq]; simp only [hadd_arg]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [exactArrayPW, exactArrayInt, exactArrayC1]
    rw [hsub_arg, exactFund1_neg_one, exactFund2_neg_one]
    push_cast
    simp
  · rw [hd_left]
    dsimp [exactArrayPWDeriv]
    simpa [exactArrayC2, Complex.ofReal_sub, Complex.ofReal_inv] using hm2
  · dsimp [exactArrayInt, exactArrayPW]
    rw [hadd_arg]
    convert hp1 using 1
    simp only [Complex.ofReal_add]
  · rw [hd_right]
    dsimp [exactArrayPWDeriv]
    convert hp2 using 1
    · simp only [Complex.ofReal_inv]; ring
    · simp only [Complex.ofReal_add]

private lemma exactDipoleArrayWavefunction_c1 {V : ℝ → ℝ}
    (hV : IntegrableOn V (Set.Icc (-1) 1) volume) {eps k : ℝ} (heps0 : 0 < eps)
    (heps1 : eps < 1 / 2) (hk : k ≠ 0) (n : ℕ) :
    ContDiff ℝ 1 (exactDipoleArrayWavefunction V eps k n) ∧
    deriv (exactDipoleArrayWavefunction V eps k n) =
      dipolePiecewiseSelect (exactArrayPWDeriv V eps k n)
        (fun j => deriv (exactArrayInt V eps k n j)) eps n := by
  obtain ⟨hd, hc⟩ := piecewiseSelect_c1_gluing
    (exactArrayPW V eps k n) (exactArrayPWDeriv V eps k n)
    (exactArrayInt V eps k n) (fun j => deriv (exactArrayInt V eps k n j))
    heps0 heps1 n
    (exactArrayPW_hasDerivAt V eps k n)
    (fun m => by
      change Continuous (fun x => exactArrayPWDeriv V eps k n m x)
      dsimp only [exactArrayPWDeriv]
      fun_prop)
    (fun j x => by
      change HasDerivAt (fun s => exactArrayInt V eps k n j s)
        (deriv (fun s => exactArrayInt V eps k n j s) x) x
      rw [exactArrayInt_deriv_eq]
      exact (exactArrayInt_hasDerivAt V eps k n j x).congr_deriv (by dsimp only; ring))
    (fun j => exactArrayInt_deriv_continuous V eps k n j)
    (fun j _ => exactArrayInt_endpoint_match hV heps0 hk n j)
  have heq_fn :
      exactDipoleArrayWavefunction V eps k n =
        dipolePiecewiseSelect (exactArrayPW V eps k n) (exactArrayInt V eps k n) eps n :=
    rfl
  rw [heq_fn]
  have hderiv :
      deriv (dipolePiecewiseSelect (exactArrayPW V eps k n) (exactArrayInt V eps k n) eps n) =
        dipolePiecewiseSelect (exactArrayPWDeriv V eps k n)
          (fun j => deriv (exactArrayInt V eps k n j)) eps n :=
    funext fun x => (hd x).deriv
  rw [contDiff_one_iff_deriv]
  exact ⟨⟨fun x => (hd x).differentiableAt, hderiv ▸ hc⟩, hderiv⟩

/-- Exact $n$-dipole Schrödinger equation proof: for any zero-energy resonant pair $(V, u)$,
$0 < \varepsilon < 1/2$, $k \ne 0$, and $n \in \mathbb{N}$, `exactDipoleArrayWavefunction` solves
`IsDipoleArraySchrodingerSolution V eps k n` (`main.tex`, eqs. `(5.5)`, `(5.12)`). -/
theorem exactDipoleArrayWavefunction_isSchrodingerSolution
    {V u : ℝ → ℝ} (h : IsZeroEnergyResonant V u)
    {eps k : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1 / 2) (hk : k ≠ 0) (n : ℕ) :
    IsDipoleArraySchrodingerSolution V eps k n (exactDipoleArrayWavefunction V eps k n) := by
  have hsupp := (isZeroEnergyResonant_iff.mp h).1
  have hV_int : IntegrableOn V (Set.Icc (-1) 1) volume :=
    (isZeroEnergyResonant_iff.mp h).2.1.integrableOn
  obtain ⟨hC1, hderiv⟩ := exactDipoleArrayWavefunction_c1 hV_int heps0 heps1 hk n
  rw [isDipoleArraySchrodingerSolution_iff]
  refine ⟨hC1, fun x hx_nb => ?_⟩
  rw [hderiv]
  set y := exactDipoleArrayWavefunction V eps k n
  set y' := dipolePiecewiseSelect (exactArrayPWDeriv V eps k n)
    (fun j => deriv (exactArrayInt V eps k n j)) eps n
  by_cases hin : ∃ j : ℕ, j < n ∧ x ∈ Set.Ioo ((j : ℝ) - eps) ((j : ℝ) + eps)
  · obtain ⟨j, hj, hx_ioo⟩ := hin
    have hV_sum :
        (∑ m ∈ Finset.range n, (V ((x - (m : ℝ)) / eps) : ℂ)) =
          (V ((x - (j : ℝ)) / eps) : ℂ) := by
      refine Finset.sum_eq_single j (fun m _ hmj => ?_)
        (fun hnot => absurd (Finset.mem_range.mpr hj) hnot)
      have habs : 1 < |(x - (m : ℝ)) / eps| := by
        rw [abs_div, abs_of_pos heps0, one_lt_div heps0]
        have hjm : (1 : ℝ) ≤ |(j : ℝ) - (m : ℝ)| := by
          rcases lt_or_gt_of_ne hmj with hlt | hgt
          · have h1 : (m : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
            rw [abs_of_nonneg (by linarith)]; linarith
          · have h1 : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
            rw [abs_of_nonpos (by linarith)]; linarith
        have hxj : |x - (j : ℝ)| < eps :=
          abs_lt.mpr ⟨by linarith [hx_ioo.1], by linarith [hx_ioo.2]⟩
        have htri : |(j : ℝ) - (m : ℝ)| ≤ |x - (j : ℝ)| + |x - (m : ℝ)| := by
          calc |(j : ℝ) - (m : ℝ)| = |-(x - (j : ℝ)) + (x - (m : ℝ))| := by ring_nf
            _ ≤ |-(x - (j : ℝ))| + |x - (m : ℝ)| := abs_add_le _ _
            _ = |x - (j : ℝ)| + |x - (m : ℝ)| := by rw [abs_neg]
        linarith
      have hV0 : V ((x - (m : ℝ)) / eps) = 0 := Function.notMem_support.mp fun hm_supp => by
        have hmem := hsupp hm_supp
        rw [Set.mem_Icc, ← abs_le] at hmem
        linarith
      rw [hV0, Complex.ofReal_zero]
    rw [hV_sum]
    have hy_at : y x = exactArrayInt V eps k n j x :=
      dipolePiecewiseSelect_of_mem_dipole (exactArrayPW V eps k n) (exactArrayInt V eps k n)
        heps1 hj (le_of_lt hx_ioo.1) (le_of_lt hx_ioo.2)
    have hev' : y' =ᶠ[𝓝 x] deriv (exactArrayInt V eps k n j) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx_ioo.1 hx_ioo.2) fun _ hs =>
        dipolePiecewiseSelect_of_mem_dipole (exactArrayPWDeriv V eps k n)
          (fun m => deriv (exactArrayInt V eps k n m)) heps1 hj
          (le_of_lt hs.1) (le_of_lt hs.2)
    rw [hy_at]
    exact (exactArrayInt_hasSecondDeriv h heps0 k n j hx_ioo).congr_of_eventuallyEq hev'
  · have hV_zero : (∑ m ∈ Finset.range n, (V ((x - (m : ℝ)) / eps) : ℂ)) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [Finset.mem_range] at hm
      obtain ⟨hne_l, hne_r⟩ := hx_nb m hm
      have hnot_ioo : ¬ (x ∈ Set.Ioo ((m : ℝ) - eps) ((m : ℝ) + eps)) :=
        fun hmem => hin ⟨m, hm, hmem⟩
      have hnot_icc : ¬ (x ∈ Set.Icc ((m : ℝ) - eps) ((m : ℝ) + eps)) := by
        rintro ⟨h1, h2⟩
        exact hnot_ioo ⟨lt_of_le_of_ne h1 (Ne.symm hne_l), lt_of_le_of_ne h2 hne_r⟩
      have habs : 1 < |(x - (m : ℝ)) / eps| := by
        rw [abs_div, abs_of_pos heps0, one_lt_div heps0, lt_abs]
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot_icc
        rcases hnot_icc with hlt | hgt
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
      have hV0 : V ((x - (m : ℝ)) / eps) = 0 := Function.notMem_support.mp fun hm_supp => by
        have hmem := hsupp hm_supp
        rw [Set.mem_Icc, ← abs_le] at hmem
        linarith
      rw [hV0, Complex.ofReal_zero]
    rw [hV_zero, mul_zero, zero_sub]
    have hpw_case :
        ∃ m : ℕ, (y' =ᶠ[𝓝 x] exactArrayPWDeriv V eps k n m) ∧ y x = exactArrayPW V eps k n m x := by
      by_cases hlt0 : x < -eps
      · exact ⟨0,
          Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt0) fun _ hs =>
            dipolePiecewiseSelect_of_lt (exactArrayPWDeriv V eps k n)
              (fun j => deriv (exactArrayInt V eps k n j)) heps0 n hs,
          dipolePiecewiseSelect_of_lt (exactArrayPW V eps k n) (exactArrayInt V eps k n)
            heps0 n hlt0⟩
      · by_cases hgtR : (if n = 0 then eps else (n : ℝ) - 1 + eps) < x
        · exact ⟨n,
            Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgtR) fun _ hs =>
              dipolePiecewiseSelect_of_right (exactArrayPWDeriv V eps k n)
                (fun j => deriv (exactArrayInt V eps k n j)) heps0 n hs,
            dipolePiecewiseSelect_of_right (exactArrayPW V eps k n) (exactArrayInt V eps k n)
              heps0 n hgtR⟩
        · by_cases hn0 : n = 0
          · subst hn0
            refine ⟨0, Filter.Eventually.of_forall fun _ =>
              dipolePiecewiseSelect_zero (exactArrayPWDeriv V eps k 0)
                (fun j => deriv (exactArrayInt V eps k 0 j)) eps _,
              dipolePiecewiseSelect_zero (exactArrayPW V eps k 0) (exactArrayInt V eps k 0) eps x⟩
          · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
            have hx_lo : -eps ≤ x := not_lt.mp hlt0
            have hx_hi : x ≤ (n : ℝ) - 1 + eps := by
              rw [ite_eq_right_iff.mpr (fun h0 => absurd h0 hn0)] at hgtR
              exact not_lt.mp hgtR
            set j := Nat.floor (x + 1 / 2)
            have hj_lt : j < n := by
              rw [Nat.floor_lt (by linarith)]
              rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn_pos) with ⟨m, rfl⟩
              push_cast at hx_hi ⊢; linarith
            have hj_le : (j : ℝ) ≤ x + 1 / 2 := Nat.floor_le (by linarith)
            have hlt_j1 : x + 1 / 2 < (j : ℝ) + 1 := by
              have := Nat.lt_floor_add_one (x + 1 / 2); linarith
            obtain ⟨hne_l, hne_r⟩ := hx_nb j hj_lt
            have hnot_ioo : ¬ (x ∈ Set.Ioo ((j : ℝ) - eps) ((j : ℝ) + eps)) :=
              fun hmem => hin ⟨j, hj_lt, hmem⟩
            by_cases hlt_jm : x < (j : ℝ) - eps
            · cases h_j : j with
              | zero =>
                rw [h_j, Nat.cast_zero, zero_sub] at hlt_jm; linarith
              | succ m =>
                rw [h_j] at hj_lt hj_le hlt_jm
                have hm_lt : m < n := Nat.lt_of_succ_lt hj_lt
                push_cast at hj_le hlt_jm
                refine ⟨m + 1,
                  Filter.eventuallyEq_of_mem (Ioo_mem_nhds (by linarith) hlt_jm) fun _ hs =>
                    dipolePiecewiseSelect_of_gap (exactArrayPWDeriv V eps k n)
                      (fun j => deriv (exactArrayInt V eps k n j)) heps0 hm_lt hs.1 hs.2,
                  dipolePiecewiseSelect_of_gap (exactArrayPW V eps k n) (exactArrayInt V eps k n)
                    heps0 hm_lt (by linarith) hlt_jm⟩
            · have hgt_jp : (j : ℝ) + eps < x := by
                have hge1 : (j : ℝ) - eps < x :=
                  lt_of_le_of_ne (not_lt.mp hlt_jm) (Ne.symm hne_l)
                have hge2 : (j : ℝ) + eps ≤ x := by
                  by_contra hlt2; exact hnot_ioo ⟨hge1, not_le.mp hlt2⟩
                exact lt_of_le_of_ne hge2 (Ne.symm hne_r)
              have hlt_next : x < (j : ℝ) + 1 - eps := by linarith
              refine ⟨j + 1,
                Filter.eventuallyEq_of_mem (Ioo_mem_nhds hgt_jp hlt_next) fun _ hs =>
                  dipolePiecewiseSelect_of_gap (exactArrayPWDeriv V eps k n)
                    (fun j => deriv (exactArrayInt V eps k n j)) heps0 hj_lt hs.1 hs.2,
                dipolePiecewiseSelect_of_gap (exactArrayPW V eps k n) (exactArrayInt V eps k n)
                  heps0 hj_lt hgt_jp hlt_next⟩
    obtain ⟨m, hev', hy_at⟩ := hpw_case
    rw [hy_at]
    exact (exactArrayPWDeriv_hasDerivAt V eps k n m x).congr_of_eventuallyEq hev'

/-- Left-incident scattering asymptotics for `exactDipoleArrayWavefunction`
(`main.tex`, eqs. `(2.6)`, `(5.12)`–`(5.13)`). -/
theorem exactDipoleArrayWavefunction_hasLeftAsymptotics {V : ℝ → ℝ}
    (hV : IntegrableOn V (Set.Icc (-1) 1) volume)
    {eps k : ℝ} (heps0 : 0 < eps) (hk : k ≠ 0) (n : ℕ) :
    HasDipoleArrayLeftAsymptotics
      (exactArrayDipoleTransmissionAmp V eps k n)
      (exactArrayDipoleReflectionAmp V eps k n)
      eps k n (exactDipoleArrayWavefunction V eps k n) := by
  rw [hasDipoleArrayLeftAsymptotics_iff]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · change dipolePiecewiseSelect (exactArrayPW V eps k n) (exactArrayInt V eps k n) eps n x = _
    rw [dipolePiecewiseSelect_of_lt _ _ heps0 n hx]
    dsimp [exactArrayPW, exactArrayAlpha1, exactArrayAlpha2]
    simp
  · change dipolePiecewiseSelect (exactArrayPW V eps k n) (exactArrayInt V eps k n) eps n x = _
    rw [dipolePiecewiseSelect_of_right _ _ heps0 n hx]
    dsimp [exactArrayPW, exactArrayAlpha1, exactArrayAlpha2]
    rw [exactArrayDipoleTransmissionAmp_def, exactArrayDipoleReflectionAmp_def]
    have hsu := exactArrayDipoleTransferMatrix_inSU11 hV heps0.ne' hk n
    have hdet :
        exactArrayDipoleTransferMatrix V eps k n 0 0 *
            exactArrayDipoleTransferMatrix V eps k n 1 1 -
          exactArrayDipoleTransferMatrix V eps k n 0 1 *
            exactArrayDipoleTransferMatrix V eps k n 1 0 = 1 := by
      simpa [Matrix.det_fin_two] using hsu.det_eq_one
    have h11_ne : exactArrayDipoleTransferMatrix V eps k n 1 1 ≠ 0 := hsu.entry11_ne_zero
    have hα₁ :
        exactArrayDipoleTransferMatrix V eps k n 0 0 +
          exactArrayDipoleTransferMatrix V eps k n 0 1 *
            -(exactArrayDipoleTransferMatrix V eps k n 1 0 /
              exactArrayDipoleTransferMatrix V eps k n 1 1) =
        (exactArrayDipoleTransferMatrix V eps k n 1 1)⁻¹ := by
      field_simp [h11_ne]
      linear_combination hdet
    have hα₂ :
        exactArrayDipoleTransferMatrix V eps k n 1 0 +
          exactArrayDipoleTransferMatrix V eps k n 1 1 *
            -(exactArrayDipoleTransferMatrix V eps k n 1 0 /
              exactArrayDipoleTransferMatrix V eps k n 1 1) = 0 := by
      field_simp [h11_ne]
      ring
    exact (congrArg₂ (· + ·)
      (congrArg (· * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) hα₁)
      (congrArg (· * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) hα₂)).trans
      (by simp only [zero_mul, add_zero])

/-! ### Theorem 6 for the exact $n$-dipole Schrödinger equation (`main.tex:974-1003`) -/

private lemma singleTransferMatrix_entry_norm_le' (θ z : ℝ) (i j : Fin 2) :
    ‖singleTransferMatrix θ z i j‖ ≤ |1 / (2 * θ)| * (θ ^ 2 + 1) := by
  have hc : 0 ≤ |1 / (2 * θ)| := abs_nonneg _
  have h1 : |θ ^ 2 - 1| ≤ θ ^ 2 + 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg θ]
  have h2 : |θ ^ 2 + 1| = θ ^ 2 + 1 := abs_of_pos (by positivity)
  have hexp1 : ‖Complex.exp (-2 * Complex.I * (z : ℂ))‖ = 1 := by
    rw [show -2 * Complex.I * (z : ℂ) = (((-2 * z : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hexp2 : ‖Complex.exp (2 * Complex.I * (z : ℂ))‖ = 1 := by
    rw [show 2 * Complex.I * (z : ℂ) = (((2 * z : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, singleTransferMatrix_apply_00,
      singleTransferMatrix_apply_01, singleTransferMatrix_apply_10,
      singleTransferMatrix_apply_11, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      hexp1, hexp2, h2, mul_one]
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_left h1 hc
  · exact mul_le_mul_of_nonneg_left h1 hc
  · exact le_rfl

private lemma matrix_mul_entry_norm_le'' {A B : Matrix (Fin 2) (Fin 2) ℂ} {a b : ℝ}
    (ha : ∀ i j, ‖A i j‖ ≤ a) (hb : ∀ i j, ‖B i j‖ ≤ b) (ha0 : 0 ≤ a) (i j : Fin 2) :
    ‖(A * B) i j‖ ≤ 2 * a * b := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have h0 : ‖A i 0‖ * ‖B 0 j‖ ≤ a * b := mul_le_mul (ha i 0) (hb 0 j) (norm_nonneg _) ha0
  have h1 : ‖A i 1‖ * ‖B 1 j‖ ≤ a * b := mul_le_mul (ha i 1) (hb 1 j) (norm_nonneg _) ha0
  linarith

/-- Entrywise $O(\varepsilon)$ transfer-matrix convergence for the exact $n$-dipole array
Schrödinger equation:
$\|M_{n,\varepsilon}^{\mathrm{ex}}(V; k) - M_n(\theta, k)\| \le C' \varepsilon$ as
$\varepsilon \to 0^+$. -/
theorem exactArrayDipoleTransferMatrix_sub_combTransferMatrix_norm_le
    {V u : ℝ → ℝ} (h : IsZeroEnergyResonant V u) {k : ℝ} (hk : k ≠ 0) (n : ℕ) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ {eps : ℝ}, 0 < eps → eps ≤ 1 → ∀ i j : Fin 2,
      ‖exactArrayDipoleTransferMatrix V eps k n i j -
          combTransferMatrix (resonanceContrast u) k n i j‖ ≤ C' * eps := by
  obtain ⟨C₁, hC₁, hsingle⟩ := exactSingleDipoleTransferMatrix_sub_singleTransferMatrix_norm_le h hk
  set θ := resonanceContrast u
  set S : ℝ := |1 / (2 * θ)| * (θ ^ 2 + 1)
  have hS : 0 ≤ S := by positivity
  let B : ℝ := 2 * (S + C₁) + 1
  have hB_ge : 1 ≤ B := by
    have : 0 ≤ 2 * (S + C₁) := by positivity
    dsimp [B]; linarith
  have hA_bound : ∀ m : ℕ, ∀ {eps : ℝ}, 0 < eps → eps ≤ 1 → ∀ i j : Fin 2,
      ‖exactArrayDipoleTransferMatrix V eps k m i j‖ ≤ B ^ m := by
    intro m
    induction m with
    | zero => intro eps _ _ i j; fin_cases i <;> fin_cases j <;> simp
    | succ m ih =>
      intro eps heps0 heps1 i j
      rw [exactArrayDipoleTransferMatrix_succ]
      have hsite : ∀ r s : Fin 2,
          ‖exactSingleDipoleTransferMatrix V eps (m : ℝ) k r s‖ ≤ S + C₁ := fun r s => by
        have htri := norm_add_le
          (exactSingleDipoleTransferMatrix V eps (m : ℝ) k r s -
            singleTransferMatrix θ (k * (m : ℝ)) r s)
          (singleTransferMatrix θ (k * (m : ℝ)) r s)
        rw [sub_add_cancel] at htri
        have h1 := hsingle heps0 heps1 (m : ℝ) r s
        have h2 : C₁ * eps ≤ C₁ := mul_le_of_le_one_right hC₁ heps1
        have h3 := singleTransferMatrix_entry_norm_le' θ (k * (m : ℝ)) r s
        linarith
      have hmul := matrix_mul_entry_norm_le'' hsite (ih heps0 heps1) (by positivity) i j
      have hstep : 2 * (S + C₁) * B ^ m ≤ B * B ^ m :=
        mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (by positivity)
      simpa [pow_succ'] using hmul.trans hstep
  induction n with
  | zero =>
    refine ⟨0, le_rfl, fun {eps} _ _ i j => by simp⟩
  | succ n ih =>
    obtain ⟨Cprev, hCprev, hih⟩ := ih
    refine ⟨2 * C₁ * B ^ n + 2 * S * Cprev, by positivity, fun {eps} heps0 heps1 i j => ?_⟩
    rw [exactArrayDipoleTransferMatrix_succ, combTransferMatrix_succ]
    have hsplit :
        (exactSingleDipoleTransferMatrix V eps (n : ℝ) k *
            exactArrayDipoleTransferMatrix V eps k n) i j -
          (singleTransferMatrix θ ((n : ℝ) * k) * combTransferMatrix θ k n) i j =
        ((exactSingleDipoleTransferMatrix V eps (n : ℝ) k -
            singleTransferMatrix θ ((n : ℝ) * k)) *
            exactArrayDipoleTransferMatrix V eps k n) i j +
          (singleTransferMatrix θ ((n : ℝ) * k) *
            (exactArrayDipoleTransferMatrix V eps k n - combTransferMatrix θ k n)) i j := by
      simp [Matrix.sub_mul, Matrix.mul_sub]
    rw [hsplit]
    have hterm1 :
        ‖((exactSingleDipoleTransferMatrix V eps (n : ℝ) k -
            singleTransferMatrix θ ((n : ℝ) * k)) *
            exactArrayDipoleTransferMatrix V eps k n) i j‖ ≤
          2 * (C₁ * eps) * B ^ n :=
      matrix_mul_entry_norm_le''
        (fun r s => by simpa [mul_comm (n : ℝ) k] using hsingle heps0 heps1 (n : ℝ) r s)
        (hA_bound n heps0 heps1) (by positivity) i j
    have hterm2 :
        ‖(singleTransferMatrix θ ((n : ℝ) * k) *
            (exactArrayDipoleTransferMatrix V eps k n - combTransferMatrix θ k n)) i j‖ ≤
          2 * S * (Cprev * eps) :=
      matrix_mul_entry_norm_le''
        (singleTransferMatrix_entry_norm_le' θ ((n : ℝ) * k)) (hih heps0 heps1) hS i j
    exact ((norm_add_le _ _).trans (add_le_add hterm1 hterm2)).trans_eq (by ring)

/-- **Theorem 6 (exact Carathéodory Schrödinger ODE form)**: for any zero-energy resonant pair
$(V, u)$, $n \ge 1$, and $k \ne 0$, the exact transmission probability
$T_{n,\varepsilon}^{\mathrm{ex}}(V; k) = |t_{n,\varepsilon}^{\mathrm{ex}}(V; k)|^2$ of
`exactDipoleArrayWavefunction` (solving `IsDipoleArraySchrodingerSolution`) converges as
$\varepsilon \to 0^+$ to the $\delta'_\theta$-comb transmission probability
$T_n(\theta, k)$ (`main.tex:974-1003`). -/
theorem thm6_exactDipoleArray_transmissionProb_tendsto
    {V u : ℝ → ℝ} (h : IsZeroEnergyResonant V u) {n : ℕ} (hn : 1 ≤ n) {k : ℝ} (hk : k ≠ 0) :
    Tendsto (fun eps => exactArrayDipoleTransmissionProb V eps k n)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (transmissionProb (resonanceContrast u) k n)) := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn) with ⟨m, rfl⟩
  set θ := resonanceContrast u
  have hθ : θ ≠ 0 := h.resonanceContrast_ne_zero
  obtain ⟨C', _, hbound⟩ :=
    exactArrayDipoleTransferMatrix_sub_combTransferMatrix_norm_le h hk (m + 1)
  have h11_tendsto :
      Tendsto (fun eps => exactArrayDipoleTransferMatrix V eps k (m + 1) 1 1)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (invTransmissionAmp θ k (m + 1))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hid : Tendsto (id : ℝ → ℝ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hzero : Tendsto (fun eps : ℝ => C' * eps) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using hid.const_mul C'
    refine squeeze_zero' ?_ ?_ hzero
    · exact Eventually.of_forall fun _ => norm_nonneg _
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one' ℝ))] with eps (heps0 : 0 < eps)
        (heps1 : eps < 1)
      exact hbound heps0 (le_of_lt heps1) 1 1
  have hinv_tendsto :
      Tendsto (fun eps => (exactArrayDipoleTransferMatrix V eps k (m + 1) 1 1)⁻¹)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (transmissionAmp θ k (m + 1))) := by
    rw [transmissionAmp_def]
    exact h11_tendsto.inv₀ (invTransmissionAmp_ne_zero hθ k (m + 1))
  simp_rw [exactArrayDipoleTransmissionProb_def, exactArrayDipoleTransmissionAmp_def]
  rw [transmissionProb_def]
  exact Complex.continuous_normSq.continuousAt.tendsto.comp hinv_tendsto

/-- Direct refutation of literal Theorem 5 (`\label{thm:TransMatrixV}`, `main.tex:840-849`)
for the exact single-dipole Schrödinger equation `(5.5)`: the zero-energy ansatz formula `(5.4)`
(`singleDipoleTransferMatrix`) does not generally equal the true ODE transfer matrix
`exactSingleDipoleTransferMatrix` under the standing resonance hypotheses. -/
theorem thm5_refutation :
    ¬ (∀ V u : ℝ → ℝ, IsZeroEnergyResonant V u →
      ∀ {eps : ℝ}, 0 < eps → ∀ x₀ : ℝ, ∀ {k : ℝ}, k ≠ 0 →
        singleDipoleTransferMatrix (resonanceContrast u) (dipoleEta u) eps x₀ k =
          exactSingleDipoleTransferMatrix V eps x₀ k) := by
  intro hall
  obtain ⟨hres, _, _⟩ := zeroPotential_isZeroEnergyResonant
  obtain ⟨hne, _, _, _⟩ := thm5_zeroPotential_counterexample one_pos 0 one_ne_zero
  exact hne (hall (fun _ => 0) (fun _ => 1) hres one_pos 0 one_ne_zero)

/-- Unconditional non-degenerate joint-hypothesis witness for the Section 5 pipeline using the
explicit resonant pair `(explicitResonantPotential 2, explicitHalfBoundState 2)` ($\theta = 2$,
$n = 2$, $\varepsilon = 1 / 4$, $k = 1$). -/
theorem thm6_exactDipoleArray_witness :
    IsZeroEnergyResonant (explicitResonantPotential 2) (explicitHalfBoundState 2) ∧
    resonanceContrast (explicitHalfBoundState 2) = 2 ∧
    IsDipoleArraySchrodingerSolution (explicitResonantPotential 2) (1 / 4) 1 2
      (exactDipoleArrayWavefunction (explicitResonantPotential 2) (1 / 4) 1 2) ∧
    HasDipoleArrayLeftAsymptotics
      (exactArrayDipoleTransmissionAmp (explicitResonantPotential 2) (1 / 4) 1 2)
      (exactArrayDipoleReflectionAmp (explicitResonantPotential 2) (1 / 4) 1 2)
      (1 / 4) 1 2
      (exactDipoleArrayWavefunction (explicitResonantPotential 2) (1 / 4) 1 2) ∧
    Tendsto (fun eps => exactArrayDipoleTransmissionProb (explicitResonantPotential 2) eps 1 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (transmissionProb 2 1 2)) := by
  obtain ⟨hres, hθ⟩ := explicitPotential_isZeroEnergyResonant (by norm_num : (0 : ℝ) < 2)
  have hsol := exactDipoleArrayWavefunction_isSchrodingerSolution hres
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
    (one_ne_zero : (1 : ℝ) ≠ 0) 2
  have hasymp := exactDipoleArrayWavefunction_hasLeftAsymptotics
    (isZeroEnergyResonant_iff.mp hres).2.1.integrableOn
    (by norm_num : (0 : ℝ) < 1 / 4) (one_ne_zero : (1 : ℝ) ≠ 0) 2
  have htend := thm6_exactDipoleArray_transmissionProb_tendsto hres (by norm_num : 1 ≤ 2)
    (one_ne_zero : (1 : ℝ) ≠ 0)
  rw [hθ] at htend
  exact ⟨hres, hθ, hsol, hasymp, htend⟩

end Papers.arxiv_2503_23837
