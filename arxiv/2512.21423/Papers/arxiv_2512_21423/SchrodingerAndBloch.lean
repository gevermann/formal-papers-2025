module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kabir Narayanan, Abigail Perryman, A. Shadi
   Tahvildar-Zadeh, "Asymptotic Momentum of Dirac Particles in One Space Dimension",
   arXiv:2512.21423 (v2), https://arxiv.org/abs/2512.21423v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_21423.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Nonrelativistic Schrödinger Packets and Dirac Bloch Sphere Kinematics

Complete proofs for the nonrelativistic free Schrödinger Gaussian packet (§1.1) and massive 1D
Dirac spinor kinematics, Cayley–Klein parametrization, Bloch sphere representation, and classical
versus Bohmian relativistic momentum and energy (§2.1–§2.2) of `arXiv:2512.21423v2`.

## Main declarations

- `schrodInit_fourier`, `norm_sq_schrodInitFourier`, `schrodWave_zero`, `contDiff_schrodWave`,
  `schrodWave_pde`, `norm_sq_schrodWave`, `schrodDensity_eq_gaussianPDFReal`,
  `schrodDensity_zero_eq_gaussianPDFReal`, `integral_conj_mul_momentumOp_schrodInit`,
  `nonrelBohmVelocity_schrodWave`, `hasDerivAt_schrodTrajectory`,
  `schrodTrajectory_isGuidingSolution`, `eq_schrodTrajectory_of_hasDerivAt`,
  `tendsto_deriv_schrodTrajectory`, `map_asymptoticVelocity_gaussianReal`
- `blochVector_norm_sq`, `diracDensity_cayleyKleinSpinor`, `diracCurrent_cayleyKleinSpinor`,
  `blochVector_cayleyKleinSpinor_zero`, `blochVector_cayleyKleinSpinor_one`,
  `blochVector_cayleyKleinSpinor_two`, `bohmVelocity_cayleyKleinSpinor`,
  `blochVector_cayleyKleinSpinor_norm_sq`, `bohmMomentumSpinor_cayleyKleinSpinor`,
  `bohmEnergySpinor_cayleyKleinSpinor`, `bohmMomentumAngle_zero_eq_relMomentum`,
  `bohmEnergyAngle_zero_eq_relEnergy`, `bohmEnergyAngle_eq_relEnergy_iff`,
  `diracAdjoint`, `diracAdjoint_zero`, `diracAdjoint_one`,
  `diracAdjoint_gamma0_eq_diracDensity`, `diracAdjoint_gamma1_eq_diracCurrent`,
  `exists_cayleyKleinSpinor`

## Source correspondence

- `nptz_arxiv.tex` (`arXiv:2512.21423v2`):
  - §1.1 `\label{schrod}`, `\label{initSchrodmom}` (`nptz_arxiv.tex:58–96`)
  - §2.1–§2.2 `\label{eq:DiracCurrent}`,
    `\label{eq:BohmPandE}` (`nptz_arxiv.tex:135–206`)
-/

public noncomputable section

namespace Papers.arxiv_2512_21423

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff Matrix NNReal Real Topology

private lemma lorentzGamma_def (vel : ℝ) : lorentzGamma vel = (Real.sqrt (1 - vel ^ 2))⁻¹ := rfl
private lemma relMomentum_def (m vel : ℝ) : relMomentum m vel = lorentzGamma vel * m * vel := rfl
private lemma relEnergy_def (m vel : ℝ) : relEnergy m vel = lorentzGamma vel * m := rfl

/-! ### 1. Nonrelativistic Free Schrödinger Packet (§1.1) -/

/-- The unitary Fourier transform $(2\pi)^{-1/2} \int_{\mathbb{R}} e^{-i k s}\psi_0(s)\,ds$ of
`schrodInit k₀` equals `schrodInitFourier k₀ k`. -/
theorem schrodInit_fourier (k₀ k : ℝ) :
    (2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) *
        (∫ s : ℝ, Complex.exp (-I * (k : ℂ) * (s : ℂ)) * schrodInit k₀ s) =
      schrodInitFourier k₀ k := by
  have hrew : ∀ s : ℝ, Complex.exp (-I * (k : ℂ) * (s : ℂ)) * schrodInit k₀ s =
      (((2 / Real.pi) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) *
        (Complex.exp (I * ((k₀ - k : ℝ) : ℂ) * (s : ℂ)) *
          Complex.exp (-(1 : ℂ) * (s : ℂ) ^ 2)) := fun s ↦ by
    rw [schrodInit_def, mul_left_comm, ← Complex.exp_add, ← Complex.exp_add]
    congr 2; push_cast; ring
  simp_rw [hrew, MeasureTheory.integral_const_mul]
  rw [fourierIntegral_gaussian (b := 1) (by simp) ((k₀ - k : ℝ) : ℂ), schrodInitFourier_def]
  have h1 : (2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) = (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) := by
    rw [show (-(1 / 2 : ℂ)) = ((-(1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
      show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_cpow (by positivity)]
  have h2 : (Real.pi / (1 : ℂ)) ^ (1 / 2 : ℂ) = ((Real.pi ^ ((1 : ℝ) / 2) : ℝ) : ℂ) := by
    rw [div_one, show (1 / 2 : ℂ) = (((1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_cpow Real.pi_pos.le]
  have hcoef : (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 / Real.pi) ^ ((1 : ℝ) / 4) *
      Real.pi ^ ((1 : ℝ) / 2) = (2 * Real.pi) ^ (-(1 : ℝ) / 4) := by
    refine (pow_left_inj₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp ?_
    rw [mul_pow, mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul Real.pi_pos.le, ← Real.rpow_mul (by positivity)]
    norm_num [Real.rpow_neg_one]; field_simp
  rw [h1, h2, show -(((k₀ - k : ℝ) : ℂ) ^ 2) / (4 * (1 : ℂ)) =
      -(((k - k₀ : ℝ) : ℂ) ^ 2) / 4 by push_cast; ring,
    ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hcoef]

/-- The squared modulus of `schrodInitFourier k₀` is the Gaussian density $\mathcal{N}(k_0, 1)$. -/
theorem norm_sq_schrodInitFourier (k₀ k : ℝ) :
    ‖schrodInitFourier k₀ k‖ ^ 2 = ProbabilityTheory.gaussianPDFReal k₀ 1 k := by
  change ‖schrodInitFourier k₀ k‖ ^ 2 =
    (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ * Real.exp (-(k - k₀) ^ 2 / (2 * (1 : ℝ≥0)))
  rw [schrodInitFourier_def, show (-(((k - k₀ : ℝ) : ℂ) ^ 2) / 4) =
      ((-(k - k₀) ^ 2 / 4 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), mul_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity : 0 ≤ 2 * Real.pi), ← Real.exp_nat_mul]
  congr 1
  · rw [NNReal.coe_one, mul_one, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
    congr 1; norm_num
  · congr 1; simp only [NNReal.coe_one]; ring

/-- At $t = 0$, the evolving Schrödinger packet `schrodWave k₀` coincides with `schrodInit k₀`. -/
@[simp, grind =]
theorem schrodWave_zero (k₀ s : ℝ) : schrodWave k₀ 0 s = schrodInit k₀ s := by
  rw [schrodWave_def, schrodInit_def]; simp [mul_assoc]

private lemma one_add_two_I_mul_mem_slitPlane (t : ℝ) :
    (1 + 2 * I * (t : ℂ)) ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))

private lemma one_add_two_I_mul_ne_zero (t : ℝ) : (1 + 2 * I * (t : ℂ)) ≠ 0 :=
  Complex.slitPlane_ne_zero (one_add_two_I_mul_mem_slitPlane t)

private lemma div_one_add_two_I_mul (a t : ℝ) :
    (a : ℂ) / (1 + 2 * I * (t : ℂ)) =
      ((a / (1 + 4 * t ^ 2) : ℝ) : ℂ) - ((2 * t * a / (1 + 4 * t ^ 2) : ℝ) : ℂ) * I := by
  rw [div_eq_iff (one_add_two_I_mul_ne_zero t)]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat] <;>
    field_simp <;> ring

/-- The spacetime wave function `(t, s) ↦ schrodWave k₀ t s` is $C^\infty$-smooth on
$\mathbb{R}^2$. -/
theorem contDiff_schrodWave (k₀ : ℝ) : ContDiff ℝ ∞ (Function.uncurry (schrodWave k₀)) := by
  have hcongr : Function.uncurry (schrodWave k₀) = fun q : ℝ × ℝ ↦
      (((2 / Real.pi) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) *
        Complex.exp (Complex.log (1 + 2 * I * (q.1 : ℂ)) * (-(1 / 2 : ℂ))) *
        Complex.exp (-(((q.2 - k₀ * q.1 : ℝ) : ℂ) ^ 2) / (1 + 2 * I * (q.1 : ℂ)) +
          I * ((k₀ * q.2 - k₀ ^ 2 * q.1 / 2 : ℝ) : ℂ)) := by
    ext ⟨t, s⟩
    simp only [Function.uncurry_apply_pair, schrodWave_def,
      Complex.cpow_def_of_ne_zero (one_add_two_I_mul_ne_zero t)]
  rw [hcongr]
  have hc : ContDiff ℝ ∞ (fun x : ℝ ↦ (x : ℂ)) := Complex.ofRealCLM.contDiff
  have hz : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ (1 + 2 * I * (q.1 : ℂ))) :=
    contDiff_const.add (contDiff_const.mul (hc.comp contDiff_fst))
  have hlog : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ Complex.log (1 + 2 * I * (q.1 : ℂ))) :=
    contDiff_iff_contDiffAt.mpr fun p ↦
      show ContDiffAt ℝ ∞ (Complex.log ∘ fun q : ℝ × ℝ ↦ 1 + 2 * I * (q.1 : ℂ)) p from
        ((Complex.contDiffAt_log (one_add_two_I_mul_mem_slitPlane p.1)).restrict_scalars ℝ).comp p
          hz.contDiffAt
  have hcexp : ContDiff ℝ ∞ Complex.exp :=
    (Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ
  have hA : ContDiff ℝ ∞
      (fun q : ℝ × ℝ ↦ Complex.exp (Complex.log (1 + 2 * I * (q.1 : ℂ)) * (-(1 / 2 : ℂ)))) :=
    hcexp.comp (hlog.mul contDiff_const)
  have hexp_arg : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦
      -(((q.2 - k₀ * q.1 : ℝ) : ℂ) ^ 2) / (1 + 2 * I * (q.1 : ℂ)) +
        I * ((k₀ * q.2 - k₀ ^ 2 * q.1 / 2 : ℝ) : ℂ)) := by
    have heq : (fun q : ℝ × ℝ ↦
        -(((q.2 - k₀ * q.1 : ℝ) : ℂ) ^ 2) / (1 + 2 * I * (q.1 : ℂ)) +
          I * ((k₀ * q.2 - k₀ ^ 2 * q.1 / 2 : ℝ) : ℂ)) = fun q : ℝ × ℝ ↦
        ((-(q.2 - k₀ * q.1) ^ 2 / (1 + 4 * q.1 ^ 2) : ℝ) : ℂ) -
          ((2 * q.1 * -(q.2 - k₀ * q.1) ^ 2 / (1 + 4 * q.1 ^ 2) : ℝ) : ℂ) * I +
          I * ((k₀ * q.2 - k₀ ^ 2 * q.1 / 2 : ℝ) : ℂ) := by
      ext q
      rw [show -(((q.2 - k₀ * q.1 : ℝ) : ℂ) ^ 2) = ((-(q.2 - k₀ * q.1) ^ 2 : ℝ) : ℂ) by
        push_cast; ring, div_one_add_two_I_mul]
    rw [heq]
    have hr1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ -(q.2 - k₀ * q.1) ^ 2 / (1 + 4 * q.1 ^ 2)) :=
      ((contDiff_snd.sub (contDiff_const.mul contDiff_fst)).pow 2).neg.div
        (contDiff_const.add (contDiff_const.mul (contDiff_fst.pow 2))) fun q ↦ by positivity
    have hr2 : ContDiff ℝ ∞
        (fun q : ℝ × ℝ ↦ 2 * q.1 * -(q.2 - k₀ * q.1) ^ 2 / (1 + 4 * q.1 ^ 2)) :=
      ((contDiff_const.mul contDiff_fst).mul
        (((contDiff_snd.sub (contDiff_const.mul contDiff_fst)).pow 2).neg)).div
        (contDiff_const.add (contDiff_const.mul (contDiff_fst.pow 2))) fun q ↦ by positivity
    have hr3 : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ k₀ * q.2 - k₀ ^ 2 * q.1 / 2) := by fun_prop
    exact ((hc.comp hr1).sub ((hc.comp hr2).mul contDiff_const)).add
      (contDiff_const.mul (hc.comp hr3))
  exact (contDiff_const.mul hA).mul (hcexp.comp hexp_arg)

private lemma hasDerivAt_schrodWave_space (k₀ t s : ℝ) :
    HasDerivAt (fun s' ↦ schrodWave k₀ t s')
      (schrodWave k₀ t s *
        (-2 * ((s - k₀ * t : ℝ) : ℂ) / (1 + 2 * I * (t : ℂ)) + I * (k₀ : ℂ))) s := by
  let z : ℂ := 1 + 2 * I * (t : ℂ)
  let c : ℂ := (((2 / Real.pi) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) * z ^ (-(1 / 2 : ℂ))
  have hu : HasDerivAt (fun s' : ℝ ↦ ((s' - k₀ * t : ℝ) : ℂ)) 1 s := by
    simpa using ((hasDerivAt_id s).sub_const (k₀ * t)).ofReal_comp
  have hφ1 : HasDerivAt (fun s' : ℝ ↦ -(((s' - k₀ * t : ℝ) : ℂ) ^ 2) / z)
      (-2 * ((s - k₀ * t : ℝ) : ℂ) / z) s := by convert (hu.pow 2).neg.div_const z using 1; ring
  have hlin : HasDerivAt (fun s' : ℝ ↦ k₀ * s' - k₀ ^ 2 * t / 2) k₀ s := by
    simpa using ((hasDerivAt_id s).const_mul k₀).sub_const (k₀ ^ 2 * t / 2)
  have hφ2 : HasDerivAt (fun s' : ℝ ↦ I * ((k₀ * s' - k₀ ^ 2 * t / 2 : ℝ) : ℂ))
      (I * (k₀ : ℂ)) s := by simpa using hlin.ofReal_comp.const_mul I
  rw [show (fun s' ↦ schrodWave k₀ t s') = fun s' ↦
      c * Complex.exp (-(((s' - k₀ * t : ℝ) : ℂ) ^ 2) / z +
        I * ((k₀ * s' - k₀ ^ 2 * t / 2 : ℝ) : ℂ)) by ext s'; simp [schrodWave_def, c, z]]
  convert (hφ1.add hφ2).cexp.const_mul c using 1
  dsimp only [Pi.add_apply]; simp only [schrodWave_def, c, z]; ring

private lemma hasDerivAt_deriv_schrodWave_space (k₀ t s : ℝ) :
    HasDerivAt (deriv (fun s' ↦ schrodWave k₀ t s'))
      (schrodWave k₀ t s *
        ((-2 * ((s - k₀ * t : ℝ) : ℂ) / (1 + 2 * I * (t : ℂ)) + I * (k₀ : ℂ)) ^ 2 -
          2 / (1 + 2 * I * (t : ℂ)))) s := by
  rw [show deriv (fun s' ↦ schrodWave k₀ t s') = fun s' ↦ schrodWave k₀ t s' *
      (-2 * ((s' - k₀ * t : ℝ) : ℂ) / (1 + 2 * I * (t : ℂ)) + I * (k₀ : ℂ)) from
    funext fun s' ↦ (hasDerivAt_schrodWave_space k₀ t s').deriv]
  have hu : HasDerivAt (fun s' : ℝ ↦ ((s' - k₀ * t : ℝ) : ℂ)) 1 s := by
    simpa using ((hasDerivAt_id s).sub_const (k₀ * t)).ofReal_comp
  have hw : HasDerivAt (fun s' : ℝ ↦
      -2 * ((s' - k₀ * t : ℝ) : ℂ) / (1 + 2 * I * (t : ℂ)) + I * (k₀ : ℂ))
      (-2 / (1 + 2 * I * (t : ℂ))) s := by
    convert ((hu.const_mul (-2 : ℂ)).div_const (1 + 2 * I * (t : ℂ))).add_const
      (I * (k₀ : ℂ)) using 1; ring
  convert (hasDerivAt_schrodWave_space k₀ t s).mul hw using 1; ring

private lemma hasDerivAt_schrodWave_time (k₀ t s : ℝ) :
    HasDerivAt (fun t' ↦ schrodWave k₀ t' s)
      (schrodWave k₀ t s *
        (-I / (1 + 2 * I * (t : ℂ)) +
          (2 * (k₀ : ℂ) * ((s - k₀ * t : ℝ) : ℂ) * (1 + 2 * I * (t : ℂ)) +
              2 * I * ((s - k₀ * t : ℝ) : ℂ) ^ 2) / (1 + 2 * I * (t : ℂ)) ^ 2 -
          I * ((k₀ : ℂ) ^ 2 / 2))) t := by
  let z : ℝ → ℂ := fun t' ↦ 1 + 2 * I * (t' : ℂ)
  have hz_ne : z t ≠ 0 := one_add_two_I_mul_ne_zero t
  have hz : HasDerivAt z (2 * I) t := by
    simpa [z] using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (2 * I) |>.const_add 1
  have hA : HasDerivAt (fun t' : ℝ ↦ (z t') ^ (-(1 / 2 : ℂ)))
      ((z t) ^ (-(1 / 2 : ℂ)) * (-I / z t)) t := by
    have hexp := (hz.clog_real (one_add_two_I_mul_mem_slitPlane t) |>.mul_const (-(1 / 2 : ℂ))).cexp
    rw [show (fun t' : ℝ ↦ (z t') ^ (-(1 / 2 : ℂ))) =
        fun t' : ℝ ↦ Complex.exp (Complex.log (z t') * (-(1 / 2 : ℂ))) from
      funext fun t' ↦ Complex.cpow_def_of_ne_zero (one_add_two_I_mul_ne_zero t') _]
    convert hexp using 1; rw [← Complex.cpow_def_of_ne_zero hz_ne]; ring
  have hu : HasDerivAt (fun t' : ℝ ↦ -(((s - k₀ * t' : ℝ) : ℂ) ^ 2))
      (2 * (k₀ : ℂ) * ((s - k₀ * t : ℝ) : ℂ)) t := by
    have h1 : HasDerivAt (fun t' : ℝ ↦ ((s - k₀ * t' : ℝ) : ℂ)) (-(k₀ : ℂ)) t := by
      have hc := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-(k₀ : ℂ)) |>.const_add (s : ℂ)
      simpa [Complex.ofRealCLM_apply] using hc.congr_of_eventuallyEq
        (Eventually.of_forall fun t' ↦ by dsimp only [Complex.ofRealCLM_apply]; ring)
    convert (h1.pow 2).neg using 1; ring
  have hlin : HasDerivAt (fun t' : ℝ ↦ I * ((k₀ * s - k₀ ^ 2 * t' / 2 : ℝ) : ℂ))
      (-I * ((k₀ : ℂ) ^ 2 / 2)) t := by
    have hc := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-I * ((k₀ : ℂ) ^ 2 / 2))
      |>.const_add (I * ((k₀ * s : ℝ) : ℂ))
    simpa [Complex.ofRealCLM_apply] using hc.congr_of_eventuallyEq
      (Eventually.of_forall fun t' ↦ by dsimp only [Complex.ofRealCLM_apply]; push_cast; ring)
  let c0 : ℂ := (((2 / Real.pi) ^ ((1 : ℝ) / 4) : ℝ) : ℂ)
  refine ((hA.const_mul c0).mul ((hu.div hz hz_ne).add hlin).cexp).congr_of_eventuallyEq
    (Eventually.of_forall fun t' ↦ ?_) |>.congr_deriv ?_
  · dsimp only [Pi.mul_apply, Pi.add_apply, Pi.div_apply]; simp [schrodWave_def, c0, z]
  · dsimp only [Pi.add_apply, Pi.div_apply]; simp only [schrodWave_def, c0, z]; ring

/-- `schrodWave k₀` solves the 1D free Schrödinger equation
$i \partial_t \psi = -\frac{1}{2} \partial_s^2 \psi$. -/
theorem schrodWave_pde (k₀ t s : ℝ) :
    I * deriv (fun t' ↦ schrodWave k₀ t' s) t =
      -(1 / 2 : ℂ) * deriv (deriv (fun s' ↦ schrodWave k₀ t s')) s := by
  rw [(hasDerivAt_schrodWave_time k₀ t s).deriv, (hasDerivAt_deriv_schrodWave_space k₀ t s).deriv,
    ← mul_left_comm (schrodWave k₀ t s), ← mul_left_comm (schrodWave k₀ t s)]
  congr 1
  have hz : (1 + 2 * I * (t : ℂ)) ≠ 0 := one_add_two_I_mul_ne_zero t
  generalize (1 + 2 * I * (t : ℂ)) = z at hz ⊢
  field_simp [hz]; ring_nf; simp only [I_sq]; ring

/-- The probability density $|\psi(t, s)|^2$ of `schrodWave k₀` equals `schrodDensity k₀ t s`. -/
theorem norm_sq_schrodWave (k₀ t s : ℝ) :
    ‖schrodWave k₀ t s‖ ^ 2 = schrodDensity k₀ t s := by
  rw [schrodWave_def, schrodDensity_def, norm_mul, norm_mul, mul_pow, mul_pow]
  have hc : ‖(((2 / Real.pi) ^ ((1 : ℝ) / 4) : ℝ) : ℂ)‖ ^ 2 = Real.sqrt (2 / Real.pi) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity : 0 ≤ 2 / Real.pi), Real.sqrt_eq_rpow]
    congr 1; norm_num
  have hz_norm : ‖(1 + 2 * I * (t : ℂ))‖ = Real.sqrt (1 + 4 * t ^ 2) := by
    rw [show (1 + 2 * I * (t : ℂ)) = ⟨1, 2 * t⟩ by apply Complex.ext <;> simp [mul_comm],
      Complex.norm_def, Complex.normSq_mk]; ring_nf
  have hA : ‖(1 + 2 * I * (t : ℂ)) ^ (-(1 / 2 : ℂ))‖ ^ 2 = (Real.sqrt (1 + 4 * t ^ 2))⁻¹ := by
    rw [show (-(1 / 2 : ℂ)) = ((-(1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_real, hz_norm, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show -(1 : ℝ) / 2 * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  have hexp_re : (-(((s - k₀ * t : ℝ) : ℂ) ^ 2) / (1 + 2 * I * (t : ℂ)) +
      I * ((k₀ * s - k₀ ^ 2 * t / 2 : ℝ) : ℂ)).re = -(s - k₀ * t) ^ 2 / (1 + 4 * t ^ 2) := by
    rw [show -(((s - k₀ * t : ℝ) : ℂ) ^ 2) = ((-(s - k₀ * t) ^ 2 : ℝ) : ℂ) by push_cast; ring,
      div_one_add_two_I_mul]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  rw [hc, hA, Complex.norm_exp, ← Real.exp_nat_mul, hexp_re, div_eq_mul_inv]
  congr 2; push_cast; ring

/-- `schrodDensity k₀ t` is the Gaussian density with mean $k_0 t$ and variance
$(1 + 4 t^2) / 4$. -/
theorem schrodDensity_eq_gaussianPDFReal (k₀ t s : ℝ) :
    schrodDensity k₀ t s =
      ProbabilityTheory.gaussianPDFReal (k₀ * t) ⟨(1 + 4 * t ^ 2) / 4, by positivity⟩ s := by
  let v : ℝ≥0 := ⟨(1 + 4 * t ^ 2) / 4, by positivity⟩
  have hv_coe : (v : ℝ) = (1 + 4 * t ^ 2) / 4 := rfl
  change schrodDensity k₀ t s =
    (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(s - k₀ * t) ^ 2 / (2 * v))
  rw [schrodDensity_def, hv_coe]
  congr 1
  · rw [show 2 * Real.pi * ((1 + 4 * t ^ 2) / 4) = (1 + 4 * t ^ 2) / (2 / Real.pi) by
      field_simp; ring, Real.sqrt_div (by positivity : 0 ≤ 1 + 4 * t ^ 2) (2 / Real.pi), inv_div]
  · congr 1; field_simp; ring

/-- The nonrelativistic Bohmian velocity field of `schrodWave k₀ t` equals `schrodVelocity k₀ t`. -/
theorem nonrelBohmVelocity_schrodWave (k₀ t s : ℝ) :
    nonrelBohmVelocity (schrodWave k₀ t) s = schrodVelocity k₀ t s := by
  rw [nonrelBohmVelocity_def, (hasDerivAt_schrodWave_space k₀ t s).deriv, ← mul_assoc]
  have hconj : starRingEnd ℂ (schrodWave k₀ t s) * schrodWave k₀ t s =
      ((‖schrodWave k₀ t s‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hpos : 0 < ‖schrodWave k₀ t s‖ ^ 2 := by
    rw [norm_sq_schrodWave, schrodDensity_def]; positivity
  rw [hconj, Complex.im_ofReal_mul, mul_div_cancel_left₀ _ hpos.ne',
    show -2 * ((s - k₀ * t : ℝ) : ℂ) = ((-2 * (s - k₀ * t) : ℝ) : ℂ) by push_cast; ring,
    div_one_add_two_I_mul, schrodVelocity_def]
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]; ring

/-- `schrodTrajectory k₀ q₀` satisfies $\dot{q}(t) = v^{(\psi)}(t, q(t))$ for `schrodVelocity`. -/
theorem hasDerivAt_schrodTrajectory (k₀ q₀ t : ℝ) :
    HasDerivAt (schrodTrajectory k₀ q₀) (schrodVelocity k₀ t (schrodTrajectory k₀ q₀ t)) t := by
  have h1 : HasDerivAt (fun t' : ℝ ↦ k₀ * t') k₀ t := by simpa using (hasDerivAt_id t).const_mul k₀
  have hsq : HasDerivAt (fun t' : ℝ ↦ 1 + 4 * t' ^ 2) (8 * t) t := by
    convert ((hasDerivAt_pow 2 t).const_mul 4).const_add 1 using 1; ring
  have hpos : 0 < 1 + 4 * t ^ 2 := by positivity
  rw [show schrodTrajectory k₀ q₀ = fun t' : ℝ ↦ k₀ * t' + q₀ * Real.sqrt (1 + 4 * t' ^ 2) from
    funext (schrodTrajectory_def k₀ q₀)]
  refine (h1.add ((hsq.sqrt hpos.ne').const_mul q₀)).congr_deriv ?_
  rw [schrodVelocity_def]; dsimp only
  have hsqrt_pos : 0 < Real.sqrt (1 + 4 * t ^ 2) := Real.sqrt_pos.mpr hpos
  have hsq_sqrt : Real.sqrt (1 + 4 * t ^ 2) ^ 2 = 1 + 4 * t ^ 2 := Real.sq_sqrt hpos.le
  generalize Real.sqrt (1 + 4 * t ^ 2) = rad at hsqrt_pos hsq_sqrt ⊢
  field_simp [hpos.ne', hsqrt_pos.ne']; linear_combination -8 * q₀ * t * hsq_sqrt

/-- `schrodTrajectory k₀ q₀` solves the Bohmian guiding Cauchy problem with $q(0) = q_0$. -/
theorem schrodTrajectory_isGuidingSolution (k₀ q₀ : ℝ) :
    (∀ t : ℝ, HasDerivAt (schrodTrajectory k₀ q₀)
        (nonrelBohmVelocity (schrodWave k₀ t) (schrodTrajectory k₀ q₀ t)) t) ∧
      schrodTrajectory k₀ q₀ 0 = q₀ :=
  ⟨fun t ↦ (nonrelBohmVelocity_schrodWave k₀ t _).symm ▸ hasDerivAt_schrodTrajectory k₀ q₀ t,
    schrodTrajectory_zero k₀ q₀⟩

/-- As $t \to +\infty$, the Bohmian velocity $\dot{q}(t)$ along `schrodTrajectory k₀ q₀` converges
to $k_0 + 2 q_0$. -/
theorem tendsto_deriv_schrodTrajectory (k₀ q₀ : ℝ) :
    Tendsto (fun t ↦ deriv (schrodTrajectory k₀ q₀) t) atTop (𝓝 (k₀ + 2 * q₀)) := by
  have hev : (fun t ↦ deriv (schrodTrajectory k₀ q₀) t) =ᶠ[atTop]
      fun t : ℝ ↦ k₀ + 4 * q₀ / Real.sqrt ((t ^ 2)⁻¹ + 4) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [(hasDerivAt_schrodTrajectory k₀ q₀ t).deriv, schrodVelocity_def, schrodTrajectory_def]
    let w : ℝ := (t ^ 2)⁻¹ + 4
    have hw_pos : 0 < w := by positivity
    have hdecomp : 1 + 4 * t ^ 2 = (t * Real.sqrt w) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hw_pos.le]; simp only [w]; field_simp [ht.ne']
    have hsqrt : Real.sqrt (1 + 4 * t ^ 2) = t * Real.sqrt w := by
      rw [hdecomp, Real.sqrt_sq (by positivity)]
    have hrad_ne : Real.sqrt w ≠ 0 := (Real.sqrt_pos.mpr hw_pos).ne'
    rw [show k₀ * t + q₀ * Real.sqrt (1 + 4 * t ^ 2) - k₀ * t =
      q₀ * Real.sqrt (1 + 4 * t ^ 2) by ring, hsqrt, hdecomp]
    change k₀ + 4 * t * (q₀ * (t * Real.sqrt w)) / (t * Real.sqrt w) ^ 2 = k₀ + 4 * q₀ / Real.sqrt w
    field_simp [ht.ne', hrad_ne]
  rw [tendsto_congr' hev, show k₀ + 2 * q₀ = k₀ + 4 * q₀ / 2 by ring]
  have ht2 : Tendsto (fun t : ℝ ↦ (t ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have hsqrt : Tendsto (fun t : ℝ ↦ Real.sqrt ((t ^ 2)⁻¹ + 4)) atTop (𝓝 2) := by
    rw [show (2 : ℝ) = Real.sqrt (0 + 4) by
      rw [zero_add, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]]
    exact (ht2.add tendsto_const_nhds).sqrt
  exact tendsto_const_nhds.add (tendsto_const_nhds.div hsqrt two_ne_zero)

/-- When $q_0 \sim \mathcal{N}(0, 1/4)$, the asymptotic velocity $k_0 + 2 q_0$ has law
$\mathcal{N}(k_0, 1)$, matching the momentum distribution of `schrodInit k₀`. -/
theorem map_asymptoticVelocity_gaussianReal (k₀ : ℝ) :
    (ProbabilityTheory.gaussianReal 0 ⟨1 / 4, by norm_num⟩).map (fun q₀ ↦ k₀ + 2 * q₀) =
      ProbabilityTheory.gaussianReal k₀ 1 := by
  let v0 : ℝ≥0 := ⟨1 / 4, by norm_num⟩
  change (ProbabilityTheory.gaussianReal 0 v0).map ((fun y : ℝ ↦ k₀ + y) ∘ fun q₀ : ℝ ↦ 2 * q₀) =
    ProbabilityTheory.gaussianReal k₀ 1
  rw [← Measure.map_map (by fun_prop) (by fun_prop),
    ProbabilityTheory.gaussianReal_map_const_mul, ProbabilityTheory.gaussianReal_map_const_add]
  congr 1; · ring
  · ext; change 2 ^ 2 * (1 / 4 : ℝ) = 1; norm_num

/-- At $t = 0$, the Schrödinger density `schrodDensity k₀ 0` equals the centered Gaussian density
$\mathcal{N}(0, 1/4)$ (`nptz_arxiv.tex:83`). -/
theorem schrodDensity_zero_eq_gaussianPDFReal (k₀ s : ℝ) :
    schrodDensity k₀ 0 s = ProbabilityTheory.gaussianPDFReal 0 ⟨1 / 4, by norm_num⟩ s := by
  simpa [zero_mul, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] using
    schrodDensity_eq_gaussianPDFReal k₀ 0 s

/-- The expected momentum $\int_{\mathbb{R}} \overline{\psi_0(s)} (P \psi_0)(s)\,ds$ of
`schrodInit k₀` under $P = -i \partial_s$ equals $k_0$ (`nptz_arxiv.tex:91`). -/
theorem integral_conj_mul_momentumOp_schrodInit (k₀ : ℝ) :
    (∫ s : ℝ, starRingEnd ℂ (schrodInit k₀ s) * momentumOp 1 (schrodInit k₀) s) = (k₀ : ℂ) := by
  have hderiv : ∀ s : ℝ, HasDerivAt (schrodInit k₀)
      (schrodInit k₀ s * (-2 * (s : ℂ) + I * (k₀ : ℂ))) s := fun s ↦ by
    have hsq : HasDerivAt (fun x : ℝ ↦ -((x : ℂ) ^ 2) + I * (k₀ : ℂ) * (x : ℂ))
        (-2 * (s : ℂ) + I * (k₀ : ℂ)) s := by
      have h1 : HasDerivAt (fun x : ℝ ↦ -((x : ℂ) ^ 2)) (-2 * (s : ℂ)) s := by
        exact (((hasDerivAt_id' s).ofReal_comp).fun_pow 2).fun_neg.congr_deriv
          (by simp only [Complex.ofReal_one]; ring)
      have h2 : HasDerivAt (fun x : ℝ ↦ I * (k₀ : ℂ) * (x : ℂ)) (I * (k₀ : ℂ)) s := by
        simpa using ((hasDerivAt_id s).ofReal_comp).const_mul (I * (k₀ : ℂ))
      exact h1.add h2
    have hfun : schrodInit k₀ = fun x : ℝ ↦
        (((2 / Real.pi) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) *
          Complex.exp (-((x : ℂ) ^ 2) + I * (k₀ : ℂ) * (x : ℂ)) :=
      funext (schrodInit_def k₀)
    rw [hfun]
    refine (hsq.cexp.const_mul _).congr_deriv ?_
    dsimp only; ring
  have hnorm_sq : ∀ s : ℝ,
      starRingEnd ℂ (schrodInit k₀ s) * schrodInit k₀ s =
        ((schrodDensity k₀ 0 s : ℝ) : ℂ) := fun s ↦ by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← schrodWave_zero,
      norm_sq_schrodWave]
  have hint_dens : Integrable (fun s : ℝ ↦ schrodDensity k₀ 0 s) := by
    simp_rw [schrodDensity_zero_eq_gaussianPDFReal]
    exact ProbabilityTheory.integrable_gaussianPDFReal 0 ⟨1 / 4, by norm_num⟩
  have hint_s_dens : Integrable (fun s : ℝ ↦ s * schrodDensity k₀ 0 s) := by
    refine ((integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)).const_mul
      (Real.sqrt (2 / Real.pi))).congr (ae_of_all _ fun s ↦ ?_)
    dsimp only; rw [schrodDensity_def]
    simp only [mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_one,
      div_one]
    ring
  have hodd : (∫ s : ℝ, s * schrodDensity k₀ 0 s) = 0 := by
    let f : ℝ → ℝ := fun s ↦ s * schrodDensity k₀ 0 s
    have h1 : (∫ s : ℝ, f (-s)) = ∫ s : ℝ, f s := by
      simpa [abs_neg, abs_one, inv_one, one_smul] using Measure.integral_comp_mul_left f (-1 : ℝ)
    have h2 : (∫ s : ℝ, f (-s)) = -(∫ s : ℝ, f s) := by
      simp_rw [show ∀ s : ℝ, f (-s) = -f s from fun s ↦ by simp [f, schrodDensity_def],
        integral_neg]
    linarith
  have htot : (∫ s : ℝ, schrodDensity k₀ 0 s) = 1 := by
    simp_rw [schrodDensity_zero_eq_gaussianPDFReal]
    exact ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 (by
      intro h; have h1 := congrArg NNReal.toReal h
      change (1 / 4 : ℝ) = 0 at h1; norm_num at h1)
  have hpt : ∀ s : ℝ,
      starRingEnd ℂ (schrodInit k₀ s) * momentumOp 1 (schrodInit k₀) s =
        (k₀ : ℂ) * (schrodDensity k₀ 0 s : ℂ) +
          (2 * I) * ((s * schrodDensity k₀ 0 s : ℝ) : ℂ) := fun s ↦ by
    rw [momentumOp_def, Complex.ofReal_one, (hderiv s).deriv, mul_one]
    have hrew : starRingEnd ℂ (schrodInit k₀ s) * (-I * (schrodInit k₀ s * (-2 * (s : ℂ) +
        I * (k₀ : ℂ)))) =
        (starRingEnd ℂ (schrodInit k₀ s) * schrodInit k₀ s) *
          (-I * (-2 * (s : ℂ) + I * (k₀ : ℂ))) := by ring
    rw [hrew, hnorm_sq s]
    simp only [Complex.ofReal_mul]
    calc (schrodDensity k₀ 0 s : ℂ) * (-I * (-2 * (s : ℂ) + I * (k₀ : ℂ)))
        = (schrodDensity k₀ 0 s : ℂ) * (2 * I * (s : ℂ) - (I * I) * (k₀ : ℂ)) := by ring
      _ = (k₀ : ℂ) * (schrodDensity k₀ 0 s : ℂ) +
            (2 * I) * ((s : ℂ) * (schrodDensity k₀ 0 s : ℂ)) := by
          rw [Complex.I_mul_I]; ring
  have hint_c1 : Integrable (fun s : ℝ ↦ (k₀ : ℂ) * (schrodDensity k₀ 0 s : ℂ)) :=
    hint_dens.ofReal.const_mul _
  have hint_c2 : Integrable (fun s : ℝ ↦ (2 * I) * ((s * schrodDensity k₀ 0 s : ℝ) : ℂ)) :=
    hint_s_dens.ofReal.const_mul _
  have hofReal : ∀ f : ℝ → ℝ, (∫ s : ℝ, (f s : ℂ)) = ((∫ s : ℝ, f s : ℝ) : ℂ) := fun f ↦
    Complex.ofRealLI.integral_comp_comm (μ := volume) f
  simp_rw [hpt]
  rw [integral_add hint_c1 hint_c2, integral_const_mul, integral_const_mul, hofReal, hofReal,
    htot, hodd]
  simp

/-- Uniqueness of the nonrelativistic Bohmian guiding ODE solution for `schrodVelocity`: any
globally differentiable trajectory satisfying $q(0) = q_0$ and
$\dot{q}(t) = v^{(\psi)}(t, q(t))$ for all $t \in \mathbb{R}$ equals `schrodTrajectory k₀ q₀`
(`nptz_arxiv.tex:80–85`). -/
theorem eq_schrodTrajectory_of_hasDerivAt {k₀ q₀ : ℝ} {q : ℝ → ℝ} (hq0 : q 0 = q₀)
    (hq : ∀ t : ℝ, HasDerivAt q (schrodVelocity k₀ t (q t)) t) :
    q = schrodTrajectory k₀ q₀ := by
  let w : ℝ → ℝ := fun t ↦ (q t - k₀ * t) / Real.sqrt (1 + 4 * t ^ 2)
  have hwd : ∀ t : ℝ, HasDerivAt w 0 t := fun t ↦ by
    have hpos : 0 < 1 + 4 * t ^ 2 := by positivity
    have hrad_pos : 0 < Real.sqrt (1 + 4 * t ^ 2) := Real.sqrt_pos.mpr hpos
    have hsq_rad : Real.sqrt (1 + 4 * t ^ 2) ^ 2 = 1 + 4 * t ^ 2 := Real.sq_sqrt hpos.le
    have hnum : HasDerivAt (fun τ : ℝ ↦ q τ - k₀ * τ)
        (4 * t * (q t - k₀ * t) / (1 + 4 * t ^ 2)) t := by
      have hsub := (hq t).sub ((hasDerivAt_id t).const_mul k₀)
      refine hsub.congr_deriv ?_
      rw [schrodVelocity_def]; simp only [mul_one]; ring
    have hden : HasDerivAt (fun τ : ℝ ↦ Real.sqrt (1 + 4 * τ ^ 2))
        (4 * t / Real.sqrt (1 + 4 * t ^ 2)) t := by
      have hinner : HasDerivAt (fun τ : ℝ ↦ 1 + 4 * τ ^ 2) (8 * t) t := by
        convert ((hasDerivAt_pow 2 t).const_mul 4).const_add 1 using 1; ring
      refine (hinner.sqrt hpos.ne').congr_deriv ?_
      ring
    refine (hnum.div hden hrad_pos.ne').congr_deriv ?_
    generalize Real.sqrt (1 + 4 * t ^ 2) = rad at hrad_pos hsq_rad ⊢
    field_simp [hpos.ne', hrad_pos.ne']
    rw [hsq_rad]; ring
  have hw_const : ∀ t : ℝ, w t = q₀ := fun t ↦ by
    have h1 := is_const_of_deriv_eq_zero (fun τ ↦ (hwd τ).differentiableAt)
      (fun τ ↦ (hwd τ).deriv) t 0
    have hw0 : w 0 = q₀ := by
      dsimp only [w]
      simp [hq0]
    exact h1.trans hw0
  ext t
  have hpos : 0 < 1 + 4 * t ^ 2 := by positivity
  have hrad_ne : Real.sqrt (1 + 4 * t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have ht := hw_const t
  dsimp only [w] at ht
  rw [div_eq_iff hrad_ne] at ht
  rw [schrodTrajectory_def]
  linarith

/-! ### 2. Cayley–Klein Spinors, Bloch Sphere, and Relativistic Momentum/Energy (§2.1–§2.2) -/

/-- For any spinor $v \in \mathbb{C}^2$ with nonzero Dirac density, `blochVector v` has unit
Euclidean norm. -/
theorem blochVector_norm_sq {v : Fin 2 → ℂ} (hρ : diracDensity v ≠ 0) :
    (blochVector v 0) ^ 2 + (blochVector v 1) ^ 2 + (blochVector v 2) ^ 2 = 1 := by
  rw [blochVector_zero, blochVector_one, blochVector_two, bohmVelocity_def, ← diracDensity_def,
    ← diracCurrent_def]
  have hnsq : (v 0 * starRingEnd ℂ (v 1)).re ^ 2 + (v 0 * starRingEnd ℂ (v 1)).im ^ 2 =
      ‖v 0‖ ^ 2 * ‖v 1‖ ^ 2 := by
    have h1 := Complex.normSq_apply (v 0 * starRingEnd ℂ (v 1))
    rw [Complex.normSq_eq_norm_sq, norm_mul, RCLike.norm_conj] at h1
    nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖, h1]
  field_simp [hρ]; rw [diracCurrent_def, diracDensity_def]; nlinarith [hnsq]

private lemma norm_exp_I_mul_div_two (x : ℝ) : ‖Complex.exp (I * (x : ℂ) / 2)‖ = 1 := by
  rw [Complex.norm_exp, show (I * (x : ℂ) / 2).re = 0 by simp [div_eq_mul_inv], Real.exp_zero]

private lemma cayleyKlein_norm_sq_zero (R Θ Ω Φ : ℝ) :
    ‖cayleyKleinSpinor R Θ Ω Φ 0‖ ^ 2 = R ^ 2 * Real.cos (Θ / 2) ^ 2 := by
  rw [cayleyKleinSpinor_zero, norm_mul, norm_mul, norm_mul, norm_exp_I_mul_div_two,
    norm_exp_I_mul_div_two, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]; ring_nf; rw [sq_abs, sq_abs]

private lemma cayleyKlein_norm_sq_one (R Θ Ω Φ : ℝ) :
    ‖cayleyKleinSpinor R Θ Ω Φ 1‖ ^ 2 = R ^ 2 * Real.sin (Θ / 2) ^ 2 := by
  rw [cayleyKleinSpinor_one, show -I * (Ω : ℂ) / 2 = I * ((-Ω : ℝ) : ℂ) / 2 by push_cast; ring,
    norm_mul, norm_mul, norm_mul, norm_exp_I_mul_div_two, norm_exp_I_mul_div_two,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  ring_nf; rw [sq_abs, sq_abs]

private lemma cayleyKlein_cross_term (R Θ Ω Φ : ℝ) :
    cayleyKleinSpinor R Θ Ω Φ 0 * starRingEnd ℂ (cayleyKleinSpinor R Θ Ω Φ 1) =
      (((R ^ 2 * Real.sin Θ * Real.cos Ω / 2 : ℝ) : ℂ) +
        ((R ^ 2 * Real.sin Θ * Real.sin Ω / 2 : ℝ) : ℂ) * I) := by
  rw [cayleyKleinSpinor_zero, cayleyKleinSpinor_one]
  simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_div₀, map_neg, Complex.conj_I,
    neg_neg, map_ofNat]
  have hphase : Complex.exp (I * (Φ : ℂ) / 2) * Complex.exp (-I * (Φ : ℂ) / 2) = 1 := by
    rw [← Complex.exp_add, show I * (Φ : ℂ) / 2 + -I * (Φ : ℂ) / 2 = 0 by ring, Complex.exp_zero]
  have homega : Complex.exp (I * (Ω : ℂ) / 2) * Complex.exp (I * (Ω : ℂ) / 2) =
      (Real.cos Ω : ℂ) + (Real.sin Ω : ℂ) * I := by
    rw [← Complex.exp_add, show I * (Ω : ℂ) / 2 + I * (Ω : ℂ) / 2 = (Ω : ℂ) * I by ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hsin : Real.sin Θ = 2 * Real.sin (Θ / 2) * Real.cos (Θ / 2) := by
    conv_lhs => rw [show Θ = 2 * (Θ / 2) by ring, Real.sin_two_mul]
  calc (R : ℂ) * Complex.exp (I * (Φ : ℂ) / 2) * (Real.cos (Θ / 2) : ℂ) *
          Complex.exp (I * (Ω : ℂ) / 2) *
          ((R : ℂ) * Complex.exp (-I * (Φ : ℂ) / 2) * (Real.sin (Θ / 2) : ℂ) *
            Complex.exp (I * (Ω : ℂ) / 2))
      = ((R : ℂ) * (R : ℂ) * (Real.cos (Θ / 2) : ℂ) * (Real.sin (Θ / 2) : ℂ)) *
          (Complex.exp (I * (Φ : ℂ) / 2) * Complex.exp (-I * (Φ : ℂ) / 2)) *
          (Complex.exp (I * (Ω : ℂ) / 2) * Complex.exp (I * (Ω : ℂ) / 2)) := by ring
    _ = (((R ^ 2 * Real.sin Θ * Real.cos Ω / 2 : ℝ) : ℂ) +
          ((R ^ 2 * Real.sin Θ * Real.sin Ω / 2 : ℝ) : ℂ) * I) := by
        rw [hphase, homega, hsin]; push_cast; ring

private lemma cayleyKlein_cross_re (R Θ Ω Φ : ℝ) :
    2 * (cayleyKleinSpinor R Θ Ω Φ 0 * starRingEnd ℂ (cayleyKleinSpinor R Θ Ω Φ 1)).re =
      R ^ 2 * Real.sin Θ * Real.cos Ω := by
  rw [cayleyKlein_cross_term]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]; ring

private lemma cayleyKlein_cross_im (R Θ Ω Φ : ℝ) :
    2 * (cayleyKleinSpinor R Θ Ω Φ 0 * starRingEnd ℂ (cayleyKleinSpinor R Θ Ω Φ 1)).im =
      R ^ 2 * Real.sin Θ * Real.sin Ω := by
  rw [cayleyKlein_cross_term]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]; ring

/-- The Dirac probability density of `cayleyKleinSpinor R Θ Ω Φ` equals $R^2$. -/
@[simp, grind =]
theorem diracDensity_cayleyKleinSpinor (R Θ Ω Φ : ℝ) :
    diracDensity (cayleyKleinSpinor R Θ Ω Φ) = R ^ 2 := by
  rw [diracDensity_def, cayleyKlein_norm_sq_zero, cayleyKlein_norm_sq_one, ← mul_add,
    Real.cos_sq_add_sin_sq, mul_one]

/-- The Dirac spatial current of `cayleyKleinSpinor R Θ Ω Φ` equals $R^2 \cos \Theta$. -/
@[simp, grind =]
theorem diracCurrent_cayleyKleinSpinor (R Θ Ω Φ : ℝ) :
    diracCurrent (cayleyKleinSpinor R Θ Ω Φ) = R ^ 2 * Real.cos Θ := by
  rw [diracCurrent_def, cayleyKlein_norm_sq_zero, cayleyKlein_norm_sq_one, ← mul_sub]
  congr 1; conv_rhs => rw [show Θ = 2 * (Θ / 2) by ring, Real.cos_two_mul]
  linarith [Real.cos_sq_add_sin_sq (Θ / 2)]

/-- First component of the Bloch vector of `cayleyKleinSpinor R Θ Ω Φ` when $R \neq 0$. -/
theorem blochVector_cayleyKleinSpinor_zero {R : ℝ} (hR : R ≠ 0) (Θ Ω Φ : ℝ) :
    blochVector (cayleyKleinSpinor R Θ Ω Φ) 0 = Real.sin Θ * Real.cos Ω := by
  rw [blochVector_zero, diracDensity_cayleyKleinSpinor, cayleyKlein_cross_re]; field_simp [hR]

/-- Second component of the Bloch vector of `cayleyKleinSpinor R Θ Ω Φ` when $R \neq 0$. -/
theorem blochVector_cayleyKleinSpinor_one {R : ℝ} (hR : R ≠ 0) (Θ Ω Φ : ℝ) :
    blochVector (cayleyKleinSpinor R Θ Ω Φ) 1 = Real.sin Θ * Real.sin Ω := by
  rw [blochVector_one, diracDensity_cayleyKleinSpinor, cayleyKlein_cross_im]; field_simp [hR]

/-- Third component of the Bloch vector of `cayleyKleinSpinor R Θ Ω Φ` when $R \neq 0$. -/
theorem blochVector_cayleyKleinSpinor_two {R : ℝ} (hR : R ≠ 0) (Θ Ω Φ : ℝ) :
    blochVector (cayleyKleinSpinor R Θ Ω Φ) 2 = Real.cos Θ := by
  rw [blochVector_two, bohmVelocity_def, ← diracCurrent_def, ← diracDensity_def,
    diracCurrent_cayleyKleinSpinor, diracDensity_cayleyKleinSpinor]; field_simp [hR]

/-- Relativistic Bohmian velocity of `cayleyKleinSpinor R Θ Ω Φ` when $R \neq 0$. -/
theorem bohmVelocity_cayleyKleinSpinor {R : ℝ} (hR : R ≠ 0) (Θ Ω Φ : ℝ) :
    bohmVelocity (cayleyKleinSpinor R Θ Ω Φ) = Real.cos Θ := by
  rw [← blochVector_two]; exact blochVector_cayleyKleinSpinor_two hR Θ Ω Φ

/-- Unit-sphere identity for the Bloch vector of `cayleyKleinSpinor R Θ Ω Φ` when $R \neq 0$. -/
theorem blochVector_cayleyKleinSpinor_norm_sq {R : ℝ} (hR : R ≠ 0) (Θ Ω Φ : ℝ) :
    (blochVector (cayleyKleinSpinor R Θ Ω Φ) 0) ^ 2 +
      (blochVector (cayleyKleinSpinor R Θ Ω Φ) 1) ^ 2 +
      (blochVector (cayleyKleinSpinor R Θ Ω Φ) 2) ^ 2 = 1 :=
  blochVector_norm_sq (by rw [diracDensity_cayleyKleinSpinor]; exact pow_ne_zero 2 hR)

/-- Spinor-to-angle identity for Bohmian momentum on `cayleyKleinSpinor R Θ Ω Φ`. -/
theorem bohmMomentumSpinor_cayleyKleinSpinor (m : ℝ) {R Θ Ω : ℝ}
    (hR : R ≠ 0) (hΘ : Real.sin Θ ≠ 0) (hΩ : Real.cos Ω ≠ 0) (Φ : ℝ) :
    bohmMomentumSpinor m (cayleyKleinSpinor R Θ Ω Φ) = bohmMomentumAngle m Θ Ω := by
  rw [bohmMomentumSpinor_def, bohmMomentumAngle_def, diracCurrent_cayleyKleinSpinor,
    cayleyKlein_cross_re]; field_simp [hR, hΘ, hΩ]

/-- Spinor-to-angle identity for Bohmian energy on `cayleyKleinSpinor R Θ Ω Φ`. -/
theorem bohmEnergySpinor_cayleyKleinSpinor (m : ℝ) {R Θ Ω : ℝ}
    (hR : R ≠ 0) (hΘ : Real.sin Θ ≠ 0) (hΩ : Real.cos Ω ≠ 0) (Φ : ℝ) :
    bohmEnergySpinor m (cayleyKleinSpinor R Θ Ω Φ) = bohmEnergyAngle m Θ Ω := by
  rw [bohmEnergySpinor_def, bohmEnergyAngle_def, diracDensity_cayleyKleinSpinor,
    cayleyKlein_cross_re]; field_simp [hR, hΘ, hΩ]

private lemma lorentzGamma_cos_of_mem_Ioo {Θ : ℝ} (hΘ : Θ ∈ Ioo 0 Real.pi) :
    lorentzGamma (Real.cos Θ) = (Real.sin Θ)⁻¹ := by
  rw [lorentzGamma_def, show 1 - Real.cos Θ ^ 2 = Real.sin Θ ^ 2 by
    linarith [Real.sin_sq_add_cos_sq Θ], Real.sqrt_sq (Real.sin_pos_of_mem_Ioo hΘ).le]

/-- At $\Omega = 0$ and $\Theta \in (0, \pi)$, `bohmMomentumAngle m Θ 0` equals
`relMomentum m (Real.cos Θ)`. -/
theorem bohmMomentumAngle_zero_eq_relMomentum (m : ℝ) {Θ : ℝ} (hΘ : Θ ∈ Ioo 0 Real.pi) :
    bohmMomentumAngle m Θ 0 = relMomentum m (Real.cos Θ) := by
  rw [bohmMomentumAngle_def, relMomentum_def, lorentzGamma_cos_of_mem_Ioo hΘ, Real.cos_zero,
    inv_one, mul_one]; ring

/-- At $\Omega = 0$ and $\Theta \in (0, \pi)$, `bohmEnergyAngle m Θ 0` equals
`relEnergy m (Real.cos Θ)`. -/
theorem bohmEnergyAngle_zero_eq_relEnergy (m : ℝ) {Θ : ℝ} (hΘ : Θ ∈ Ioo 0 Real.pi) :
    bohmEnergyAngle m Θ 0 = relEnergy m (Real.cos Θ) := by
  rw [bohmEnergyAngle_def, relEnergy_def, lorentzGamma_cos_of_mem_Ioo hΘ, Real.cos_zero,
    inv_one, mul_one, mul_comm]

/-- For $m \neq 0$, $\Theta \in (0, \pi)$, and $\cos \Omega \neq 0$, `bohmEnergyAngle m Θ Ω` equals
`relEnergy m (Real.cos Θ)` iff $\cos \Omega = 1$. -/
theorem bohmEnergyAngle_eq_relEnergy_iff {m Θ Ω : ℝ} (hm : m ≠ 0) (hΘ : Θ ∈ Ioo 0 Real.pi)
    (hΩ : Real.cos Ω ≠ 0) :
    bohmEnergyAngle m Θ Ω = relEnergy m (Real.cos Θ) ↔ Real.cos Ω = 1 := by
  rw [bohmEnergyAngle_def, relEnergy_def, lorentzGamma_cos_of_mem_Ioo hΘ]
  have hmsin : m * (Real.sin Θ)⁻¹ ≠ 0 :=
    mul_ne_zero hm (inv_ne_zero (Real.sin_pos_of_mem_Ioo hΘ).ne')
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, inv_one, mul_one, mul_comm]⟩
  have hmul : m * (Real.sin Θ)⁻¹ * (Real.cos Ω)⁻¹ * Real.cos Ω =
      (Real.sin Θ)⁻¹ * m * Real.cos Ω := congrArg (· * Real.cos Ω) h
  rw [inv_mul_cancel_right₀ hΩ] at hmul
  exact mul_left_cancel₀ hmsin (by linarith)

/-- Dirac adjoint row spinor $\overline{v} = v^\dagger \gamma^0$ for $v \in \mathbb{C}^2$
(`nptz_arxiv.tex:129`). -/
@[expose] def diracAdjoint (v : Fin 2 → ℂ) : Fin 2 → ℂ :=
  fun j ↦ ∑ i : Fin 2, starRingEnd ℂ (v i) * gamma0 i j

/-- Zeroth component $(\overline{v})_0 = v_1^*$ of `diracAdjoint v`. -/
@[simp, grind =]
lemma diracAdjoint_zero (v : Fin 2 → ℂ) : diracAdjoint v 0 = starRingEnd ℂ (v 1) := by
  simp [diracAdjoint, Fin.sum_univ_two]

/-- First component $(\overline{v})_1 = v_0^*$ of `diracAdjoint v`. -/
@[simp, grind =]
lemma diracAdjoint_one (v : Fin 2 → ℂ) : diracAdjoint v 1 = starRingEnd ℂ (v 0) := by
  simp [diracAdjoint, Fin.sum_univ_two]

/-- Contraction $\overline{v} \gamma^0 v$ equals the Dirac probability density
$\rho(v) = |v_-|^2 + |v_+|^2$ (`\label{eq:DiracCurrent}`, `nptz_arxiv.tex:129-130`). -/
theorem diracAdjoint_gamma0_eq_diracDensity (v : Fin 2 → ℂ) :
    (∑ i : Fin 2, diracAdjoint v i * (gamma0.mulVec v) i) = (diracDensity v : ℂ) := by
  have hm0 : (gamma0.mulVec v) 0 = v 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hm1 : (gamma0.mulVec v) 1 = v 0 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h0 : starRingEnd ℂ (v 0) * v 0 = ((‖v 0‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow]
  have h1 : starRingEnd ℂ (v 1) * v 1 = ((‖v 1‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow]
  rw [Fin.sum_univ_two, diracAdjoint_zero, diracAdjoint_one, hm0, hm1, h1, h0, diracDensity_def]
  push_cast
  ring

/-- Contraction $\overline{v} \gamma^1 v$ equals the Dirac spatial current
$J(v) = |v_-|^2 - |v_+|^2$ (`\label{eq:DiracCurrent}`, `nptz_arxiv.tex:129-130`). -/
theorem diracAdjoint_gamma1_eq_diracCurrent (v : Fin 2 → ℂ) :
    (∑ i : Fin 2, diracAdjoint v i * (gamma1.mulVec v) i) = (diracCurrent v : ℂ) := by
  have hm0 : (gamma1.mulVec v) 0 = -v 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hm1 : (gamma1.mulVec v) 1 = v 0 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h0 : starRingEnd ℂ (v 0) * v 0 = ((‖v 0‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow]
  have h1 : starRingEnd ℂ (v 1) * v 1 = ((‖v 1‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow]
  rw [Fin.sum_univ_two, diracAdjoint_zero, diracAdjoint_one, hm0, hm1, mul_neg, h1, h0,
    diracCurrent_def]
  push_cast
  ring

/-- Every spinor $v \in \mathbb{C}^2$ admits a Cayley–Klein parametrization
$v = R e^{i\Phi/2} (\cos(\Theta/2) e^{i\Omega/2},\, \sin(\Theta/2) e^{-i\Omega/2})^T$ with
$R \ge 0$ and $\Theta \in [0, \pi]$ (`\label{CK}`, `nptz_arxiv.tex:147-156`). -/
theorem exists_cayleyKleinSpinor (v : Fin 2 → ℂ) :
    ∃ R Θ Ω Φ : ℝ, 0 ≤ R ∧ Θ ∈ Set.Icc 0 Real.pi ∧ v = cayleyKleinSpinor R Θ Ω Φ := by
  let R : ℝ := Real.sqrt (diracDensity v)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hdens_nonneg : 0 ≤ diracDensity v := by rw [diracDensity_def]; positivity
  have hR_sq : R ^ 2 = diracDensity v := Real.sq_sqrt hdens_nonneg
  rcases eq_or_lt_of_le hR_nonneg with hR0 | hR_pos
  · refine ⟨0, 0, 0, 0, le_rfl, ⟨le_rfl, Real.pi_pos.le⟩, ?_⟩
    have hdens0 : ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 = 0 := by
      rw [← diracDensity_def, ← hR_sq, ← hR0]; norm_num
    have hv0 : v 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]))
    have hv1 : v 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]))
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp [hv0, cayleyKleinSpinor_zero]
    · simp [hv1, cayleyKleinSpinor_one]
  · have hR_ne : R ≠ 0 := hR_pos.ne'
    have hRc_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_ne
    let u₀ : ℂ := v 0 / (R : ℂ)
    let u₁ : ℂ := v 1 / (R : ℂ)
    have hnorm_R : ‖(R : ℂ)‖ = R := Complex.norm_of_nonneg hR_nonneg
    have hu_sq : ‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 = 1 := by
      simp only [u₀, u₁, norm_div, hnorm_R, div_pow, ← add_div, ← diracDensity_def, ← hR_sq]
      exact div_self (pow_ne_zero 2 hR_ne)
    have hu0_le : ‖u₀‖ ≤ 1 := by
      nlinarith [norm_nonneg u₀, norm_nonneg u₁, hu_sq]
    have hu0_ge : -1 ≤ ‖u₀‖ := by linarith [norm_nonneg u₀]
    let Θ : ℝ := 2 * Real.arccos ‖u₀‖
    let α₀ : ℝ := Complex.arg u₀
    let α₁ : ℝ := Complex.arg u₁
    let Φ : ℝ := α₀ + α₁
    let Ω : ℝ := α₀ - α₁
    refine ⟨R, Θ, Ω, Φ, hR_nonneg, ⟨?_, ?_⟩, ?_⟩
    · exact mul_nonneg (by norm_num) (Real.arccos_nonneg ‖u₀‖)
    · have harc_le : Real.arccos ‖u₀‖ ≤ Real.pi / 2 :=
        Real.arccos_le_pi_div_two.mpr (norm_nonneg u₀)
      linarith
    · have hΘ_half : Θ / 2 = Real.arccos ‖u₀‖ := by simp only [Θ]; ring
      have hcos : Real.cos (Θ / 2) = ‖u₀‖ := by
        rw [hΘ_half, Real.cos_arccos hu0_ge hu0_le]
      have hsin : Real.sin (Θ / 2) = ‖u₁‖ := by
        rw [hΘ_half, Real.sin_arccos, show 1 - ‖u₀‖ ^ 2 = ‖u₁‖ ^ 2 by linarith [hu_sq],
          Real.sqrt_sq (norm_nonneg u₁)]
      have hexp0 : I * (Φ : ℂ) / 2 + I * (Ω : ℂ) / 2 = (α₀ : ℂ) * I := by
        simp only [Φ, Ω]; push_cast; ring
      have hexp1 : I * (Φ : ℂ) / 2 + -I * (Ω : ℂ) / 2 = (α₁ : ℂ) * I := by
        simp only [Φ, Ω]; push_cast; ring
      refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · rw [cayleyKleinSpinor_zero, hcos]
        calc v 0
            = (R : ℂ) * u₀ := (mul_div_cancel₀ _ hRc_ne).symm
          _ = (R : ℂ) * ((‖u₀‖ : ℂ) * Complex.exp ((α₀ : ℂ) * I)) := by
              rw [Complex.norm_mul_exp_arg_mul_I]
          _ = (R : ℂ) * Complex.exp (I * (Φ : ℂ) / 2) * (‖u₀‖ : ℂ) *
                Complex.exp (I * (Ω : ℂ) / 2) := by
              rw [← hexp0, Complex.exp_add]; ring
      · rw [cayleyKleinSpinor_one, hsin]
        calc v 1
            = (R : ℂ) * u₁ := (mul_div_cancel₀ _ hRc_ne).symm
          _ = (R : ℂ) * ((‖u₁‖ : ℂ) * Complex.exp ((α₁ : ℂ) * I)) := by
              rw [Complex.norm_mul_exp_arg_mul_I]
          _ = (R : ℂ) * Complex.exp (I * (Φ : ℂ) / 2) * (‖u₁‖ : ℂ) *
                Complex.exp (-I * (Ω : ℂ) / 2) := by
              rw [← hexp1, Complex.exp_add]; ring

end Papers.arxiv_2512_21423
