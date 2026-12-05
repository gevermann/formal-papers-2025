module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Wensrich, Sean Holman, William
   Lionheart, Vladimir Luzin, Dylan Cuskelly, Oliver Kirstein, Filomena Salvemini,
   "Well-posedness and trivial solutions to inverse eigenstrain problems", arXiv:2502.14873
   (v1), https://arxiv.org/abs/2502.14873. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Axisymmetric Cylinder Eigenstrain Model and Polynomial Representation

This module formalizes Section 5 of Wensrich et al. (`arXiv:2502.14873v1`):
- Axisymmetric strain-displacement relations (`\eqref{StrainDisp1}`–`\eqref{StrainDisp3}`),
  radial equilibrium (`\eqref{Equ}`), net-zero axial force (`\eqref{NetZeroForce}`), and
  axisymmetric Hooke's law (`\eqref{HookesLaw1}`–`\eqref{HookesLaw3}`);
- Derivation of the second-order Euler–Cauchy governing equation (`\eqref{GovEq}`) for $U_r(r)$
  and the zero-traction boundary condition at $r = R$ (`\eqref{ZeroTraction}`, with its corrected
  Poisson factors $(1 - \nu)$ and $\nu$);
- Axisymmetric null space (`manuscript.tex:339-347`) and $L^2$-orthogonal complement
  (`manuscript.tex:352-370`);
- Polynomial eigenstrain representation (`\eqref{PolyEigenstrain}`), particular solution $U_p$
  (with corrected denominator $(l + 1 - i)^2 - 1$), the $2 \times 2$ boundary-condition system
  (`\eqref{Eq2}`) for $(\alpha, \bar{\epsilon}_{zz})$, and the polynomial null and orthogonal
  complement constraints (`\eqref{PolyConstraints}`).
-/

namespace Papers.arxiv_2502_14873

open MeasureTheory intervalIntegral

public section

/-! ### 1. Axisymmetric Governing Equations and Euler–Cauchy Radial ODE -/

/-- Axisymmetric strain-displacement decomposition (`\eqref{StrainDisp1}`–`\eqref{StrainDisp3}`,
lines 284–292) for radial displacement $U_r : \mathbb{R} \to \mathbb{R}$, constant axial total
strain $\bar{\epsilon}_{zz}$, and axisymmetric eigenstrain $(\epsilon^*_{rr},
\epsilon^*_{\theta\theta}, \epsilon^*_{zz})$. -/
@[expose] noncomputable def axisymElasticStrain (U_r : ℝ → ℝ) (epsBarZZ : ℝ)
    (epsStarRR epsStarTT epsStarZZ : ℝ → ℝ) (r : ℝ) : ℝ × ℝ × ℝ :=
  (deriv U_r r - epsStarRR r, U_r r / r - epsStarTT r, epsBarZZ - epsStarZZ r)

/-- Axisymmetric Hooke's law (`\eqref{HookesLaw1}`–`\eqref{HookesLaw3}`, lines 308–312) mapping
elastic strains $(\epsilon_{rr}, \epsilon_{\theta\theta}, \epsilon_{zz})$ to stresses
$(\sigma_{rr}, \sigma_{\theta\theta}, \sigma_{zz})$. -/
@[expose] noncomputable def axisymHookeStress (E ν : ℝ)
    (eps : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let pref := E / ((1 + ν) * (1 - 2 * ν))
  (pref * ((1 - ν) * eps.1 + ν * eps.2.1 + ν * eps.2.2),
   pref * (ν * eps.1 + (1 - ν) * eps.2.1 + ν * eps.2.2),
   pref * (ν * eps.1 + ν * eps.2.1 + (1 - ν) * eps.2.2))

/-- Right-hand side forcing $b(r)$ of the radial governing ODE (`\eqref{GovEq}`, lines 321–323). -/
@[expose] noncomputable def axisymForcing (ν : ℝ)
    (epsStarRR epsStarTT epsStarZZ : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv epsStarRR r +
    (ν / (1 - ν)) * (deriv epsStarTT r + deriv epsStarZZ r) +
    ((1 - 2 * ν) / (1 - ν)) * ((epsStarRR r - epsStarTT r) / r)

/-- Radial Euler–Cauchy differential operator
$L_{\mathrm{ax}}[U_r](r) = U_r''(r) + \frac{1}{r} U_r'(r) - \frac{U_r(r)}{r^2}$
(`\eqref{GovEq}`, line 317). -/
@[expose] noncomputable def axisymRadialOp (U_r : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv U_r) r + deriv U_r r / r - U_r r / r ^ 2

/-- **Derivation of the governing Euler–Cauchy ODE (`\eqref{Equ}` + `\eqref{HookesLaw1}`–
`\eqref{HookesLaw3}` $\iff$ `\eqref{GovEq}`, lines 297–324)**:
For $E \ne 0$, $\nu \notin \{-1, 1/2, 1\}$, and $r \ne 0$, radial stress equilibrium
$\frac{\mathrm{d}\sigma_{rr}}{\mathrm{d}r} + \frac{\sigma_{rr} - \sigma_{\theta\theta}}{r} = 0$
holds if and only if $U_r''(r) + \frac{1}{r} U_r'(r) - \frac{U_r(r)}{r^2} = b(r)$. -/
theorem axisym_equilibrium_iff_govEq {E ν r : ℝ}
    (hE : E ≠ 0) (hν1 : 1 + ν ≠ 0) (hν2 : 1 - 2 * ν ≠ 0) (hν3 : 1 - ν ≠ 0) (hr : r ≠ 0)
    {U_r epsStarRR epsStarTT epsStarZZ : ℝ → ℝ}
    (hUr1 : DifferentiableAt ℝ U_r r) (hUr2 : DifferentiableAt ℝ (deriv U_r) r)
    (hRR : DifferentiableAt ℝ epsStarRR r) (hTT : DifferentiableAt ℝ epsStarTT r)
    (hZZ : DifferentiableAt ℝ epsStarZZ r) (epsBarZZ : ℝ) :
    let σ := fun s => axisymHookeStress E ν
      (axisymElasticStrain U_r epsBarZZ epsStarRR epsStarTT epsStarZZ s)
    (deriv (fun s => (σ s).1) r + ((σ r).1 - (σ r).2.1) / r = 0) ↔
      axisymRadialOp U_r r = axisymForcing ν epsStarRR epsStarTT epsStarZZ r := by
  dsimp only [axisymHookeStress, axisymElasticStrain, axisymRadialOp, axisymForcing]
  have hquot : HasDerivAt (fun s => U_r s / s) ((deriv U_r r * r - U_r r * 1) / r ^ 2) r :=
    hUr1.hasDerivAt.div (hasDerivAt_id r) hr
  have h1 : HasDerivAt (fun s => (1 - ν) * (deriv U_r s - epsStarRR s))
      ((1 - ν) * (deriv (deriv U_r) r - deriv epsStarRR r)) r :=
    (hUr2.hasDerivAt.sub hRR.hasDerivAt).const_mul (1 - ν)
  have h2 : HasDerivAt (fun s => ν * (U_r s / s - epsStarTT s))
      (ν * ((deriv U_r r * r - U_r r * 1) / r ^ 2 - deriv epsStarTT r)) r :=
    (hquot.sub hTT.hasDerivAt).const_mul ν
  have h3 : HasDerivAt (fun s => ν * (epsBarZZ - epsStarZZ s))
      (ν * (0 - deriv epsStarZZ r)) r :=
    ((hasDerivAt_const r epsBarZZ).sub hZZ.hasDerivAt).const_mul ν
  have htot : HasDerivAt
      (fun s => (E / ((1 + ν) * (1 - 2 * ν))) *
        ((1 - ν) * (deriv U_r s - epsStarRR s) +
          ν * (U_r s / s - epsStarTT s) + ν * (epsBarZZ - epsStarZZ s)))
      ((E / ((1 + ν) * (1 - 2 * ν))) *
        ((1 - ν) * (deriv (deriv U_r) r - deriv epsStarRR r) +
          ν * ((deriv U_r r * r - U_r r * 1) / r ^ 2 - deriv epsStarTT r) +
          ν * (0 - deriv epsStarZZ r))) r :=
    ((h1.add h2).add h3).const_mul (E / ((1 + ν) * (1 - 2 * ν)))
  rw [htot.deriv]
  have hpref : E / ((1 + ν) * (1 - 2 * ν)) ≠ 0 :=
    div_ne_zero hE (mul_ne_zero hν1 hν2)
  constructor
  · intro heq
    have hcore :
        (1 - ν) * (deriv (deriv U_r) r - deriv epsStarRR r) +
          ν * ((deriv U_r r * r - U_r r * 1) / r ^ 2 - deriv epsStarTT r) +
          ν * (0 - deriv epsStarZZ r) +
        ((1 - ν) * (deriv U_r r - epsStarRR r) + ν * (U_r r / r - epsStarTT r) +
            ν * (epsBarZZ - epsStarZZ r) -
          (ν * (deriv U_r r - epsStarRR r) + (1 - ν) * (U_r r / r - epsStarTT r) +
            ν * (epsBarZZ - epsStarZZ r))) / r = 0 := by
      apply mul_left_cancel₀ hpref
      linear_combination heq
    have hscaled : (1 - ν) * (deriv (deriv U_r) r + deriv U_r r / r - U_r r / r ^ 2) =
        (1 - ν) * (deriv epsStarRR r + (ν / (1 - ν)) * (deriv epsStarTT r + deriv epsStarZZ r) +
          ((1 - 2 * ν) / (1 - ν)) * ((epsStarRR r - epsStarTT r) / r)) := by
      field_simp at hcore ⊢
      linarith
    exact mul_left_cancel₀ hν3 hscaled
  · intro hode
    have hcore :
        (1 - ν) * (deriv (deriv U_r) r - deriv epsStarRR r) +
          ν * ((deriv U_r r * r - U_r r * 1) / r ^ 2 - deriv epsStarTT r) +
          ν * (0 - deriv epsStarZZ r) +
        ((1 - ν) * (deriv U_r r - epsStarRR r) + ν * (U_r r / r - epsStarTT r) +
            ν * (epsBarZZ - epsStarZZ r) -
          (ν * (deriv U_r r - epsStarRR r) + (1 - ν) * (U_r r / r - epsStarTT r) +
            ν * (epsBarZZ - epsStarZZ r))) / r = 0 := by
      have hscaled := congr_arg ((1 - ν) * ·) hode
      field_simp at hscaled ⊢
      linarith
    linear_combination (E / ((1 + ν) * (1 - 2 * ν))) * hcore

/-- **Zero radial traction at $r = R$ (`\eqref{ZeroTraction}`, line 331, repaired Poisson
weights)**: $\sigma_{rr}(R) = 0$ holds if and only if
$$(1 - \nu) U_r'(R) + \nu \frac{U_r(R)}{R} =
(1 - \nu)\epsilon^*_{rr}(R) + \nu\epsilon^*_{\theta\theta}(R) +
\nu(\epsilon^*_{zz}(R) - \bar{\epsilon}_{zz}).$$ -/
theorem axisym_zeroRadialStress_iff {E ν R : ℝ}
    (hE : E ≠ 0) (hν1 : 1 + ν ≠ 0) (hν2 : 1 - 2 * ν ≠ 0)
    (U_r epsStarRR epsStarTT epsStarZZ : ℝ → ℝ) (epsBarZZ : ℝ) :
    (axisymHookeStress E ν
      (axisymElasticStrain U_r epsBarZZ epsStarRR epsStarTT epsStarZZ R)).1 = 0 ↔
      (1 - ν) * deriv U_r R + ν * (U_r R / R) =
        (1 - ν) * epsStarRR R + ν * epsStarTT R + ν * (epsStarZZ R - epsBarZZ) := by
  dsimp only [axisymHookeStress, axisymElasticStrain]
  have hpref : E / ((1 + ν) * (1 - 2 * ν)) ≠ 0 :=
    div_ne_zero hE (mul_ne_zero hν1 hν2)
  rw [mul_eq_zero, or_iff_right_of_imp (fun h => absurd h hpref)]
  constructor
  · intro h; linarith
  · intro h; linarith

/-! ### 2. Axisymmetric Null Space and $L^2$ Orthogonal Complement -/

/-- Axisymmetric null eigenstrain generated by radial potential $U(r)$ and constant axial strain
$\bar{\epsilon}_{zz}$ (`manuscript.tex:339-341`):
$\epsilon^*_{rr}(r) = U'(r)$, $\epsilon^*_{\theta\theta}(r) = U(r)/r$,
$\epsilon^*_{zz}(r) = \bar{\epsilon}_{zz}$. -/
@[expose] noncomputable def axisymNullEigenstrain (U : ℝ → ℝ) (epsBarZZ : ℝ) (r : ℝ) :
    ℝ × ℝ × ℝ :=
  (deriv U r, U r / r, epsBarZZ)

/-- Any axisymmetric null eigenstrain produces identically zero elastic strain and zero stress
for displacement $U_r = U$ and axial strain $\bar{\epsilon}_{zz}$ (`manuscript.tex:337-342`). -/
theorem axisym_null_zero_stress (E ν : ℝ) (U : ℝ → ℝ) (epsBarZZ : ℝ) (r : ℝ) :
    let epsStar := axisymNullEigenstrain U epsBarZZ
    axisymElasticStrain U epsBarZZ
      (fun s => (epsStar s).1) (fun s => (epsStar s).2.1) (fun s => (epsStar s).2.2) r =
        (0, 0, 0) ∧
    axisymHookeStress E ν
      (axisymElasticStrain U epsBarZZ
        (fun s => (epsStar s).1) (fun s => (epsStar s).2.1) (fun s => (epsStar s).2.2) r) =
        (0, 0, 0) := by
  simp [axisymNullEigenstrain, axisymElasticStrain, axisymHookeStress]

/-- Cylindrical $L^2$ inner product $\langle a, b \rangle_{\mathrm{ax}} =
2\pi \int_0^R r (a_{rr} b_{rr} + a_{\theta\theta} b_{\theta\theta} + a_{zz} b_{zz})\,\mathrm{d}r$
(`manuscript.tex:352`). -/
noncomputable def axisymInnerProd (R : ℝ) (a b : ℝ → ℝ × ℝ × ℝ) : ℝ :=
  (2 * Real.pi) * ∫ r in (0 : ℝ)..R,
    r * ((a r).1 * (b r).1 + (a r).2.1 * (b r).2.1 + (a r).2.2 * (b r).2.2)

/-- **Axisymmetric $L^2$ orthogonal complement characterization (`manuscript.tex:356-370`)**:
If $\epsilon^{*\perp}$ satisfies $\epsilon^{*\perp}_{rr}(R) = 0$,
$\epsilon^{*\perp}_{\theta\theta}(r) = \frac{\mathrm{d}}{\mathrm{d}r}(r \epsilon^{*\perp}_{rr}(r))$
on $[0, R]$, and $\int_0^R r \epsilon^{*\perp}_{zz}(r)\,\mathrm{d}r = 0$, then
$\langle \epsilon^{*\perp}, \epsilon^{*\mathrm{null}}(U, \bar{\epsilon}_{zz}) \rangle_{\mathrm{ax}}
= 0$ for every $C^1$ potential $U$ on $[0, R]$ with $U(0) = 0$ (`manuscript.tex:343`) and every
$\bar{\epsilon}_{zz} \in \mathbb{R}$. -/
theorem axisym_orth_complement_innerProd_eq_zero {R : ℝ}
    (epsPerp : ℝ → ℝ × ℝ × ℝ)
    (hPerpRR_c1 : ContDiff ℝ 1 (fun r => (epsPerp r).1))
    (hPerpZZ_int : IntervalIntegrable (fun r => r * (epsPerp r).2.2) volume 0 R)
    (hBC : (epsPerp R).1 = 0)
    (hHoop : ∀ r ∈ Set.uIcc 0 R, (epsPerp r).2.1 = deriv (fun s => s * (epsPerp s).1) r)
    (hAxial : (∫ r in (0 : ℝ)..R, r * (epsPerp r).2.2) = 0)
    (U : ℝ → ℝ) (hU_c1 : ContDiff ℝ 1 U) (hU0 : U 0 = 0) (epsBarZZ : ℝ) :
    axisymInnerProd R epsPerp (axisymNullEigenstrain U epsBarZZ) = 0 := by
  unfold axisymInnerProd axisymNullEigenstrain
  have h1 : ∀ r ∈ Set.uIcc 0 R,
      HasDerivAt (fun s => s * (epsPerp s).1 * U s)
        (r * ((epsPerp r).1 * deriv U r + (epsPerp r).2.1 * (U r / r))) r := by
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0
      have hd1 : HasDerivAt (fun s => s * (epsPerp s).1)
          (1 * (epsPerp 0).1 + 0 * deriv (fun s => (epsPerp s).1) 0) 0 :=
        (hasDerivAt_id (0 : ℝ)).mul
          ((hPerpRR_c1.differentiable one_ne_zero).differentiableAt.hasDerivAt)
      have hd2 := hd1.mul ((hU_c1.differentiable one_ne_zero).differentiableAt.hasDerivAt)
      convert hd2 using 1
      simp [hU0]
    · have hd1 : HasDerivAt (fun s => s * (epsPerp s).1)
          (deriv (fun s => s * (epsPerp s).1) r) r :=
        (((hasDerivAt_id r).differentiableAt.mul
          ((hPerpRR_c1.differentiable one_ne_zero).differentiableAt)).hasDerivAt)
      have hd2 := hd1.mul ((hU_c1.differentiable one_ne_zero).differentiableAt.hasDerivAt)
      convert hd2 using 1
      rw [hHoop r hr]
      field_simp
      ring
  have hint_f : IntervalIntegrable
      (fun r => r * ((epsPerp r).1 * deriv U r + (epsPerp r).2.1 * (U r / r))) volume 0 R := by
    have heq_on : Set.EqOn
        (fun r => r * ((epsPerp r).1 * deriv U r + (epsPerp r).2.1 * (U r / r)))
        (fun r => deriv (fun s => s * (epsPerp s).1) r * U r +
          (r * (epsPerp r).1) * deriv U r) (Set.uIcc 0 R) := by
      intro r hr
      dsimp only
      by_cases hr0 : r = 0
      · subst hr0
        simp [hU0]
      · rw [hHoop r hr]
        field_simp
        ring
    have hd_prod : ContDiff ℝ 1 (fun s => s * (epsPerp s).1) :=
      contDiff_id.mul hPerpRR_c1
    have hcont_rhs : Continuous (fun r => deriv (fun s => s * (epsPerp s).1) r * U r +
        (r * (epsPerp r).1) * deriv U r) :=
      (((hd_prod.fderiv_right (m := 0) le_rfl).clm_apply contDiff_const).continuous.mul
        hU_c1.continuous).add
        ((continuous_id.mul hPerpRR_c1.continuous).mul
          ((hU_c1.fderiv_right (m := 0) le_rfl).clm_apply contDiff_const).continuous)
    exact (hcont_rhs.intervalIntegrable 0 R).congr_ae
      ((ae_restrict_mem measurableSet_uIoc).mono fun r hr =>
        (heq_on (Set.uIoc_subset_uIcc hr)).symm)
  have hint_ibp :
      (∫ r in (0 : ℝ)..R,
        r * ((epsPerp r).1 * deriv U r + (epsPerp r).2.1 * (U r / r))) = 0 := by
    rw [integral_eq_sub_of_hasDerivAt h1 hint_f]
    simp [hBC]
  have hsplit :
      (∫ r in (0 : ℝ)..R,
        r * ((epsPerp r).1 * deriv U r + (epsPerp r).2.1 * (U r / r) +
          (epsPerp r).2.2 * epsBarZZ)) =
      (∫ r in (0 : ℝ)..R,
        r * ((epsPerp r).1 * deriv U r + (epsPerp r).2.1 * (U r / r))) +
      epsBarZZ * (∫ r in (0 : ℝ)..R, r * (epsPerp r).2.2) := by
    have hfun :
        (fun r => r * ((epsPerp r).1 * deriv U r + (epsPerp r).2.1 * (U r / r) +
          (epsPerp r).2.2 * epsBarZZ)) =
        fun r => r * ((epsPerp r).1 * deriv U r + (epsPerp r).2.1 * (U r / r)) +
          epsBarZZ * (r * (epsPerp r).2.2) := by
      ext r; ring
    rw [hfun, integral_add hint_f (hPerpZZ_int.const_mul epsBarZZ),
      intervalIntegral.integral_const_mul]
  rw [hsplit, hint_ibp, hAxial]
  ring

/-! ### 3. Polynomial Representation, Particular Solution $U_p$, and $2 \times 2$ System -/

/-- Order-$(l - 1)$ polynomial representation
$P_{l-1}(c)(r) = \sum_{i : \mathrm{Fin}\,l} c_i r^{l - 1 - i}$
(`\eqref{PolyEigenstrain}`, line 380, with 0-indexed `i : Fin l` corresponding to $i + 1 \in
\{1, \dots, l\}$). -/
@[expose] def axisymPoly {l : ℕ} (c : Fin l → ℝ) (r : ℝ) : ℝ :=
  ∑ i : Fin l, c i * r ^ (l - 1 - i.val)

/-- Homogeneous Euler–Cauchy radial solution $U_0(r) = \alpha r + \beta / r$ (`manuscript.tex:390`)
satisfies $L_{\mathrm{ax}}[U_0](r) = 0$ for all $r \ne 0$. -/
theorem axisym_homog_solves_ode (α β r : ℝ) (hr : r ≠ 0) :
    axisymRadialOp (fun s => α * s + β / s) r = 0 := by
  have hd1 : ∀ s ≠ 0, deriv (fun t => α * t + β / t) s = α - β / s ^ 2 := by
    intro s hs
    have h : HasDerivAt (fun t => α * t + β * t⁻¹) (α * 1 + β * -(s ^ 2)⁻¹) s :=
      ((hasDerivAt_id s).const_mul α).add ((hasDerivAt_inv hs).const_mul β)
    have hfn : (fun t => α * t + β / t) = fun t => α * t + β * t⁻¹ := by
      ext t; ring
    rw [hfn, h.deriv]
    field_simp
    ring
  have hd2 : deriv (deriv (fun t => α * t + β / t)) r = 2 * β / r ^ 3 := by
    have hev : Filter.EventuallyEq (nhds r)
        (deriv (fun t => α * t + β / t)) (fun s => α - β / s ^ 2) :=
      Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hr) fun s hs => hd1 s hs
    rw [hev.deriv_eq]
    have hpow : HasDerivAt (fun s : ℝ => s ^ (2 : ℕ)) (2 * r ^ (1 : ℕ)) r := by
      simpa using hasDerivAt_pow 2 r
    have hdiv : HasDerivAt (fun s : ℝ => β / s ^ (2 : ℕ))
        ((0 * r ^ 2 - β * (2 * r ^ 1)) / (r ^ 2) ^ 2) r :=
      (hasDerivAt_const r β).div hpow (pow_ne_zero 2 hr)
    have hsub : HasDerivAt (fun s => α - β / s ^ 2)
        (0 - (0 * r ^ 2 - β * (2 * r ^ 1)) / (r ^ 2) ^ 2) r :=
      (hasDerivAt_const r α).sub hdiv
    rw [hsub.deriv]
    field_simp
    ring
  dsimp only [axisymRadialOp]
  rw [hd2, hd1 r hr]
  field_simp
  ring

/-- Monomial identity $L_{\mathrm{ax}}[r^m](r) = (m^2 - 1) r^{m - 2}$ for $m \ge 2$
(`manuscript.tex:398-405`). -/
theorem axisymRadialOp_pow (m : ℕ) (hm : 2 ≤ m) (r : ℝ) (hr : r ≠ 0) :
    axisymRadialOp (fun s => s ^ m) r = ((m : ℝ) ^ 2 - 1) * r ^ (m - 2) := by
  have hd1 : deriv (fun s : ℝ => s ^ m) = fun s => (m : ℝ) * s ^ (m - 1) := by
    ext s; exact (hasDerivAt_pow m s).deriv
  have hd2 : deriv (deriv (fun s : ℝ => s ^ m)) r =
      (m : ℝ) * ((m - 1 : ℕ) : ℝ) * r ^ (m - 2) := by
    rw [hd1, ((hasDerivAt_pow (m - 1) r).const_mul (m : ℝ)).deriv,
      show m - 1 - 1 = m - 2 by omega]
    ring
  dsimp only [axisymRadialOp]
  rw [hd2, hd1]
  dsimp only
  have hm1 : 1 ≤ m := by omega
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hm1]
    norm_num
  have hpow1 : r ^ (m - 1) = r ^ (m - 2) * r := by
    conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]
  have hpow0 : r ^ m = r ^ (m - 2) * r ^ 2 := by
    conv_lhs => rw [show m = (m - 2) + 2 by omega, pow_add]
  rw [hcast, hpow1, hpow0]
  field_simp
  ring

/-- Polynomial forcing coefficients $b_k$ ($k \in \{0, \dots, l - 2\}$, corresponding to
$i = k + 1 \in \{1, \dots, l - 1\}$ in `manuscript.tex:384`). -/
@[expose] noncomputable def axisymForcingCoeff {l : ℕ} (ν : ℝ)
    (f g h : Fin l → ℝ) (k : Fin (l - 1)) : ℝ :=
  let idx : Fin l := ⟨k.val, by omega⟩
  let deg : ℝ := ((l - 1 - k.val : ℕ) : ℝ)
  deg * f idx + (ν / (1 - ν)) * deg * (g idx + h idx) +
    ((1 - 2 * ν) / (1 - ν)) * (f idx - g idx)

/-- Repaired particular-solution polynomial
$U_p(r) = \sum_{k=0}^{l-2} \frac{b_k}{(l - k)^2 - 1} r^{l - k}$ (`manuscript.tex:398-405`,
correcting the denominator $(l - i)^2 - 1 \mapsto (l + 1 - i)^2 - 1$). -/
@[expose] noncomputable def axisymParticularPoly {l : ℕ} (b : Fin (l - 1) → ℝ) (r : ℝ) : ℝ :=
  ∑ k : Fin (l - 1), (b k / (((l - k.val : ℕ) : ℝ) ^ 2 - 1)) * r ^ (l - k.val)

/-- **Particular solution theorem (`manuscript.tex:398-405`, repaired)**:
For any polynomial forcing $b(r) = \sum_{k=0}^{l-2} b_k r^{l - 2 - k}$, the polynomial
$U_p(r) = \sum_{k=0}^{l-2} \frac{b_k}{(l - k)^2 - 1} r^{l - k}$ satisfies
$L_{\mathrm{ax}}[U_p](r) = b(r)$ for all $r \ne 0$. -/
theorem axisym_particular_solves_ode {l : ℕ} (b : Fin (l - 1) → ℝ) (r : ℝ) (hr : r ≠ 0) :
    axisymRadialOp (axisymParticularPoly b) r =
      ∑ k : Fin (l - 1), b k * r ^ (l - 2 - k.val) := by
  have hterm : ∀ k : Fin (l - 1),
      axisymRadialOp (fun s => (b k / (((l - k.val : ℕ) : ℝ) ^ 2 - 1)) * s ^ (l - k.val)) r =
        b k * r ^ (l - 2 - k.val) := by
    intro k
    set c : ℝ := b k / (((l - k.val : ℕ) : ℝ) ^ 2 - 1)
    set m : ℕ := l - k.val
    have hm2 : 2 ≤ m := by omega
    have hden : ((m : ℝ) ^ 2 - 1) ≠ 0 := by
      have hm_ge : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      nlinarith
    have hd1 : deriv (fun s : ℝ => c * s ^ m) = fun s => c * ((m : ℝ) * s ^ (m - 1)) := by
      ext s; exact ((hasDerivAt_pow m s).const_mul c).deriv
    have hd2 : deriv (deriv (fun s : ℝ => c * s ^ m)) r =
        c * ((m : ℝ) * ((m - 1 : ℕ) : ℝ) * r ^ (m - 2)) := by
      rw [hd1, (((hasDerivAt_pow (m - 1) r).const_mul (m : ℝ)).const_mul c).deriv,
        show m - 1 - 1 = m - 2 by omega]
      ring
    have hd1_base : deriv (fun s : ℝ => s ^ m) r = (m : ℝ) * r ^ (m - 1) :=
      (hasDerivAt_pow m r).deriv
    have hd2_base : deriv (deriv (fun s : ℝ => s ^ m)) r =
        (m : ℝ) * ((m - 1 : ℕ) : ℝ) * r ^ (m - 2) := by
      have hfn : deriv (fun s : ℝ => s ^ m) = fun s => (m : ℝ) * s ^ (m - 1) := by
        ext s; exact (hasDerivAt_pow m s).deriv
      rw [hfn, ((hasDerivAt_pow (m - 1) r).const_mul (m : ℝ)).deriv,
        show m - 1 - 1 = m - 2 by omega]
      ring
    have hop : axisymRadialOp (fun s => c * s ^ m) r = c * axisymRadialOp (fun t => t ^ m) r := by
      dsimp only [axisymRadialOp]
      rw [hd2, hd1, hd2_base, hd1_base]
      ring
    rw [hop, axisymRadialOp_pow m hm2 r hr]
    dsimp only [c, m]
    rw [← mul_assoc, div_mul_cancel₀ (b k) hden, show l - k.val - 2 = l - 2 - k.val by omega]
  have hd1_sum : deriv (axisymParticularPoly b) =
      fun s => ∑ k : Fin (l - 1),
        deriv (fun t => (b k / (((l - k.val : ℕ) : ℝ) ^ 2 - 1)) * t ^ (l - k.val)) s := by
    ext s
    unfold axisymParticularPoly
    rw [deriv_fun_sum]
    intro k _
    exact ((hasDerivAt_pow (l - k.val) s).const_mul _).differentiableAt
  have hd2_sum : deriv (deriv (axisymParticularPoly b)) r =
      ∑ k : Fin (l - 1),
        deriv (deriv (fun t => (b k / (((l - k.val : ℕ) : ℝ) ^ 2 - 1)) * t ^ (l - k.val))) r := by
    rw [hd1_sum, deriv_fun_sum]
    intro k _
    have hfn : deriv (fun t => (b k / (((l - k.val : ℕ) : ℝ) ^ 2 - 1)) * t ^ (l - k.val)) =
        fun s => (b k / (((l - k.val : ℕ) : ℝ) ^ 2 - 1)) *
          (((l - k.val : ℕ) : ℝ) * s ^ (l - k.val - 1)) := by
      ext s; exact ((hasDerivAt_pow (l - k.val) s).const_mul _).deriv
    rw [hfn]
    exact (((hasDerivAt_pow (l - k.val - 1) r).const_mul _).const_mul _).differentiableAt
  dsimp only [axisymRadialOp]
  rw [hd2_sum, hd1_sum]
  unfold axisymParticularPoly
  simp only [Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact hterm k

/-- **Two-by-two linear system (`\eqref{Eq2}`, lines 410–426)** determining $(\alpha,
\bar{\epsilon}_{zz})$ from $\sigma_{rr}(R) = 0$ and $\int_0^R r \sigma_{zz}(r)\,\mathrm{d}r = 0$,
and its unique closed-form solution for $\nu \notin \{-1, 0, 1/2, 1\}$. -/
theorem axisym_twoByTwo_solution {ν rhs1 rhs2 : ℝ}
    (hν0 : ν ≠ 0) (hν1 : 1 + ν ≠ 0) (hν2 : 1 - 2 * ν ≠ 0) :
    ∀ α epsBarZZ : ℝ,
      (α + ν * epsBarZZ = rhs1 ∧ 2 * α + ((1 - ν) / ν) * epsBarZZ = rhs2) ↔
        (α = ((1 - ν) * rhs1 - ν ^ 2 * rhs2) / ((1 + ν) * (1 - 2 * ν)) ∧
         epsBarZZ = (ν * (rhs2 - 2 * rhs1)) / ((1 + ν) * (1 - 2 * ν))) := by
  intro α epsBarZZ
  have hdet : (1 + ν) * (1 - 2 * ν) ≠ 0 := mul_ne_zero hν1 hν2
  constructor
  · rintro ⟨h1, h2⟩
    have h2' : 2 * ν * α + (1 - ν) * epsBarZZ = ν * rhs2 := by
      have hm := congr_arg (ν * ·) h2
      field_simp at hm
      linarith
    refine ⟨?_, ?_⟩
    · have hα_mul : (1 + ν) * (1 - 2 * ν) * α = (1 - ν) * rhs1 - ν ^ 2 * rhs2 := by
        linear_combination (1 - ν) * h1 - ν * h2'
      rw [← hα_mul, mul_div_cancel_left₀ _ hdet]
    · have heps_mul : (1 + ν) * (1 - 2 * ν) * epsBarZZ = ν * (rhs2 - 2 * rhs1) := by
        linear_combination -2 * ν * h1 + h2'
      rw [← heps_mul, mul_div_cancel_left₀ _ hdet]
  · rintro ⟨hα, heps⟩
    refine ⟨?_, ?_⟩
    · rw [hα, heps]
      have hmul : ν * (ν * (rhs2 - 2 * rhs1) / ((1 + ν) * (1 - 2 * ν))) =
          (ν * (ν * (rhs2 - 2 * rhs1))) / ((1 + ν) * (1 - 2 * ν)) := by ring
      rw [hmul, ← add_div, div_eq_iff hdet]
      ring
    · rw [hα, heps]
      have hmul1 : 2 * (((1 - ν) * rhs1 - ν ^ 2 * rhs2) / ((1 + ν) * (1 - 2 * ν))) =
          (2 * ((1 - ν) * rhs1 - ν ^ 2 * rhs2)) / ((1 + ν) * (1 - 2 * ν)) := by ring
      have hmul2 : ((1 - ν) / ν) * (ν * (rhs2 - 2 * rhs1) / ((1 + ν) * (1 - 2 * ν))) =
          ((1 - ν) * (rhs2 - 2 * rhs1)) / ((1 + ν) * (1 - 2 * ν)) := by
        field_simp [hν0]
      rw [hmul1, hmul2, ← add_div, div_eq_iff hdet]
      ring

/-! ### 4. Polynomial Null and Orthogonal-Complement Coefficient Constraints -/

/-- **Polynomial null-space constraint (`manuscript.tex:433`, repaired)**:
For $\epsilon^*_{rr} = P_{l-1}(f)$ and $\epsilon^*_{\theta\theta} = P_{l-1}(g)$, the null-space
relation $\epsilon^*_{rr}(r) = \frac{\mathrm{d}}{\mathrm{d}r}(r \epsilon^*_{\theta\theta}(r))$
yields $f_i = (l - i) g_i$ for $i \in \{0, \dots, l - 1\}$ (i.e. $f_i = (l - i + 1) g_i$ in
1-based indexing). -/
theorem axisym_poly_null_relation {l : ℕ} (g : Fin l → ℝ) (r : ℝ) :
    deriv (fun s => s * axisymPoly g s) r =
      axisymPoly (fun i => ((l - i.val : ℕ) : ℝ) * g i) r := by
  have hprod : (fun s => s * axisymPoly g s) =
      fun s => ∑ i : Fin l, g i * s ^ (l - i.val) := by
    ext s
    unfold axisymPoly
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : l - i.val = (l - 1 - i.val) + 1 := by omega
    rw [hi, pow_succ]
    ring
  rw [hprod, deriv_fun_sum]
  · unfold axisymPoly
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [((hasDerivAt_pow (l - i.val) r).const_mul (g i)).deriv,
      show l - i.val - 1 = l - 1 - i.val by omega]
    ring
  · intro i _
    exact ((hasDerivAt_pow (l - i.val) r).const_mul (g i)).differentiableAt

private theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  have h_int_finset : ∀ (t : Finset ι), (∀ x ∈ t, IntervalIntegrable (f x) volume a b) →
      IntervalIntegrable (fun x => ∑ j ∈ t, f j x) volume a b := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; exact continuous_const.intervalIntegrable a b
    | insert j t hj iht =>
      intro ht
      simp_rw [Finset.sum_insert hj]
      exact (ht j (Finset.mem_insert_self j t)).add
        (iht fun z hz => ht z (Finset.mem_insert_of_mem hz))
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    have h_sum_int := h_int_finset s fun z hz => hf z (Finset.mem_insert_of_mem hz)
    rw [integral_add (hf i (Finset.mem_insert_self i s)) h_sum_int]
    refine congr_arg _ (ih fun z hz => ?_)
    exact hf z (Finset.mem_insert_of_mem hz)

/-- **Polynomial orthogonal-complement constraints (`\eqref{PolyConstraints}`, line 438)**:
1. $g_i = (l - i) f_i$ ($1$-indexed: $g_i = (l - i + 1) f_i$) gives
   $\epsilon^{*\perp}_{\theta\theta}(r) =
   \frac{\mathrm{d}}{\mathrm{d}r}(r \epsilon^{*\perp}_{rr}(r))$;
2. $f_{l-1} = -\sum_{k=0}^{l-2} f_k R^{l - 1 - k}$ gives $\epsilon^{*\perp}_{rr}(R) = 0$;
3. For $l \ge 1$,
   $h_{l-1} = -2 \sum_{k=0}^{l-2} \frac{h_k}{l + 1 - k} R^{l - 1 - k}$
   gives $\int_0^R r \epsilon^{*\perp}_{zz}(r)\,\mathrm{d}r = 0$. -/
theorem axisym_poly_orth_constraints {l : ℕ} (hl : 1 ≤ l) (R : ℝ)
    (f g h : Fin l → ℝ)
    (hg : ∀ i : Fin l, g i = ((l - i.val : ℕ) : ℝ) * f i)
    (hf_last : f ⟨l - 1, by omega⟩ =
      -∑ k : Fin (l - 1), f ⟨k.val, by omega⟩ * R ^ (l - 1 - k.val))
    (hh_last : h ⟨l - 1, by omega⟩ =
      -2 * ∑ k : Fin (l - 1),
        (h ⟨k.val, by omega⟩ / ((l + 1 - k.val : ℕ) : ℝ)) * R ^ (l - 1 - k.val)) :
    (∀ r : ℝ, axisymPoly g r = deriv (fun s => s * axisymPoly f s) r) ∧
      axisymPoly f R = 0 ∧
      (∫ r in (0 : ℝ)..R, r * axisymPoly h r) = 0 := by
  have hcast : ∀ k : Fin (l - 1), (Fin.cast (by omega) k.castSucc : Fin l) = ⟨k.val, by omega⟩ :=
    fun _ => Fin.ext rfl
  refine ⟨fun r => ?_, ?_, ?_⟩
  · rw [axisym_poly_null_relation f r]
    unfold axisymPoly
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hg i]
  · unfold axisymPoly
    have hsplit : (∑ i : Fin l, f i * R ^ (l - 1 - i.val)) =
        (∑ k : Fin (l - 1), f ⟨k.val, by omega⟩ * R ^ (l - 1 - k.val)) +
          f ⟨l - 1, by omega⟩ * R ^ 0 := by
      have hfin := Fin.sum_univ_castSucc (n := l - 1)
        (fun j : Fin ((l - 1) + 1) => f (Fin.cast (by omega) j) * R ^ (l - 1 - j.val))
      have hlhs : (∑ i : Fin l, f i * R ^ (l - 1 - i.val)) =
          ∑ j : Fin ((l - 1) + 1), f (Fin.cast (by omega) j) * R ^ (l - 1 - j.val) := by
        refine Fintype.sum_equiv (finCongr (by omega)) _ _ fun i => ?_
        simp
      rw [hlhs, hfin]
      simp_rw [hcast]
      simp [Fin.last]
    rw [hsplit, hf_last]
    ring
  · have hprod : (fun r => r * axisymPoly h r) =
        fun r => ∑ i : Fin l, h i * r ^ (l - i.val) := by
      ext r
      unfold axisymPoly
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : l - i.val = (l - 1 - i.val) + 1 := by omega
      rw [hi, pow_succ]
      ring
    rw [hprod, intervalIntegral_finset_sum]
    · have hterm : ∀ i : Fin l,
          (∫ r in (0 : ℝ)..R, h i * r ^ (l - i.val)) =
            h i * (R ^ (l + 1 - i.val) / ((l + 1 - i.val : ℕ) : ℝ)) := by
        intro i
        rw [intervalIntegral.integral_const_mul]
        have hint_pow : (∫ r in (0 : ℝ)..R, r ^ (l - i.val)) =
            R ^ (l - i.val + 1) / ((l - i.val + 1 : ℕ) : ℝ) -
              (0 : ℝ) ^ (l - i.val + 1) / ((l - i.val + 1 : ℕ) : ℝ) := by
          have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) R,
              HasDerivAt (fun t : ℝ => t ^ (l - i.val + 1) / ((l - i.val + 1 : ℕ) : ℝ))
                (x ^ (l - i.val)) x := by
            intro x _
            have hp := (hasDerivAt_pow (l - i.val + 1) x).div_const ((l - i.val + 1 : ℕ) : ℝ)
            have hne : ((l - i.val + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            convert hp using 1
            simp only [Nat.add_sub_cancel]
            field_simp [hne]
          exact integral_eq_sub_of_hasDerivAt hderiv
            ((continuous_pow (l - i.val)).intervalIntegrable 0 R)
        rw [hint_pow]
        have hi : l - i.val + 1 = l + 1 - i.val := by omega
        rw [hi, zero_pow (by omega), zero_div, sub_zero]
      simp_rw [hterm]
      have hsplit : (∑ i : Fin l, h i * (R ^ (l + 1 - i.val) / ((l + 1 - i.val : ℕ) : ℝ))) =
          (∑ k : Fin (l - 1),
            h ⟨k.val, by omega⟩ * (R ^ (l + 1 - k.val) / ((l + 1 - k.val : ℕ) : ℝ))) +
          h ⟨l - 1, by omega⟩ * (R ^ 2 / 2) := by
        have hfin := Fin.sum_univ_castSucc (n := l - 1)
          (fun j : Fin ((l - 1) + 1) =>
            h (Fin.cast (by omega) j) * (R ^ (l + 1 - j.val) / ((l + 1 - j.val : ℕ) : ℝ)))
        have hlhs : (∑ i : Fin l, h i * (R ^ (l + 1 - i.val) / ((l + 1 - i.val : ℕ) : ℝ))) =
            ∑ j : Fin ((l - 1) + 1),
              h (Fin.cast (by omega) j) * (R ^ (l + 1 - j.val) / ((l + 1 - j.val : ℕ) : ℝ)) := by
          refine Fintype.sum_equiv (finCongr (by omega)) _ _ fun i => ?_
          simp
        rw [hlhs, hfin]
        have hlast_exp : l + 1 - (l - 1) = 2 := by omega
        simp_rw [hcast]
        simp [Fin.last, hlast_exp]
      rw [hsplit, hh_last, Finset.mul_sum, Finset.sum_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hpow : R ^ (l + 1 - k.val) = R ^ (l - 1 - k.val) * R ^ 2 := by
        rw [show l + 1 - k.val = (l - 1 - k.val) + 2 by omega, pow_add]
      rw [hpow]
      ring
    · intro i _
      exact ((continuous_pow (l - i.val)).const_mul (h i)).intervalIntegrable 0 R

/-! ### 5. Compiling Counterexamples for Section 5 Source Misprints -/

/-- **Counterexample to printed `\eqref{ZeroTraction}` (`manuscript.tex:331`)**:
With $E = 1 > 0$, $\nu = 1/4 \in (-1, 1/2)$, $R = 1 > 0$,
$U_r(r) = \frac{7}{3}r - \frac{4}{3}r^2$ ($U_r(0) = 0$), $\bar{\epsilon}_{zz} = 0$, and
$\epsilon^* = 0$, radial stress vanishes at $r = R = 1$ ($\sigma_{rr}(1) = 0$), whereas the
printed LHS $U_r'(1) + U_r(1)/1 = 2/3 \ne 0$. -/
theorem erratum_zeroTraction_counterexample :
    let U_r : ℝ → ℝ := fun r => (7 / 3 : ℝ) * r - (4 / 3 : ℝ) * r ^ 2
    U_r 0 = 0 ∧
      (axisymHookeStress 1 (1 / 4)
        (axisymElasticStrain U_r 0 (fun _ => 0) (fun _ => 0) (fun _ => 0) 1)).1 = 0 ∧
      deriv U_r 1 + U_r 1 / 1 ≠
        (1 - (1 / 4 : ℝ)) * 0 + (1 / 4) * 0 + (1 / 4) * (0 - 0) := by
  intro U_r
  have hd : deriv U_r 1 = -(1 / 3 : ℝ) := by
    have h1 : HasDerivAt U_r ((7 / 3 : ℝ) * 1 - (4 / 3 : ℝ) * (2 * 1 ^ 1)) 1 :=
      ((hasDerivAt_id (1 : ℝ)).const_mul (7 / 3 : ℝ)).sub
        ((hasDerivAt_pow 2 (1 : ℝ)).const_mul (4 / 3 : ℝ))
    rw [h1.deriv]
    norm_num
  refine ⟨by simp [U_r], ?_, ?_⟩
  · simp only [axisymHookeStress, axisymElasticStrain, hd]
    dsimp [U_r]
    norm_num
  · rw [hd]
    dsimp [U_r]
    norm_num

/-- **Counterexample to printed particular-solution coefficient (`manuscript.tex:404`)**:
For $l = 2$ and 1-based index $i = 1$ ($i \ne l, l + 1$), the printed denominator $(l - i)^2 - 1$
vanishes ($0$), whereas the true Euler–Cauchy denominator $(l + 1 - i)^2 - 1 = 3 \ne 0$, and
$U_p(r) = \frac{1}{3} r^2$ solves $L_{\mathrm{ax}}(U_p)(r) = 1$ for every $r \ne 0$. -/
theorem erratum_particularCoeff_counterexample :
    let l : ℤ := 2
    let i : ℤ := 1
    (l - i) ^ 2 - 1 = 0 ∧ (l + 1 - i) ^ 2 - 1 = 3 ∧
      ∀ r : ℝ, r ≠ 0 → axisymRadialOp (fun s => (1 / 3 : ℝ) * s ^ 2) r = 1 := by
  refine ⟨by norm_num, by norm_num, fun r hr => ?_⟩
  have h := axisymRadialOp_pow 2 le_rfl r hr
  have hlin : axisymRadialOp (fun s => (1 / 3 : ℝ) * s ^ 2) r =
      (1 / 3 : ℝ) * axisymRadialOp (fun s => s ^ 2) r := by
    unfold axisymRadialOp
    have hd1 :
        deriv (fun s => (1 / 3 : ℝ) * s ^ 2) = fun s => (1 / 3 : ℝ) * deriv (fun t => t ^ 2) s := by
      ext s; exact deriv_const_mul (1 / 3 : ℝ) (hasDerivAt_pow 2 s).differentiableAt
    have hd2_eq : (deriv fun t : ℝ => t ^ 2) = fun t : ℝ => 2 * t := by
      ext t; rw [(hasDerivAt_pow 2 t).deriv]; push_cast; ring
    have hd2_diff : DifferentiableAt ℝ (deriv fun t : ℝ => t ^ 2) r := by
      rw [hd2_eq]; exact (hasDerivAt_id r).const_mul (2 : ℝ) |>.differentiableAt
    rw [hd1, deriv_const_mul (1 / 3 : ℝ) hd2_diff]
    ring
  rw [hlin, h]
  norm_num

/-- **Counterexample to printed polynomial null-space coefficient (`manuscript.tex:433`)**:
For $l = 3$ and 1-based index $i = 1$ ($i \ne l$), with $\epsilon^*_{\theta\theta}(r) = r^2$
($g_1 = 1$), $\frac{\mathrm{d}}{\mathrm{d}r}(r \epsilon^*_{\theta\theta}(r)) = 3 r^2$ requires
$f_1 = (l - i + 1) g_1 = 3$, whereas the printed coefficient
$(l - i + 2 - \frac{1}{l - i}) g_1 = 7/2 \ne 3$. -/
theorem erratum_polyNullCoeff_counterexample :
    let l : ℝ := 3
    let i : ℝ := 1
    (l - i + 1) * 1 = 3 ∧ (l - i + 2 - 1 / (l - i)) * 1 ≠ 3 ∧
      ∀ r : ℝ, deriv (fun s : ℝ => s * s ^ 2) r = 3 * r ^ 2 := by
  refine ⟨by norm_num, by norm_num, fun r => ?_⟩
  have hfn : (fun s : ℝ => s * s ^ 2) = fun s : ℝ => s ^ 3 := by ext s; ring
  rw [hfn, (hasDerivAt_pow 3 r).deriv]
  norm_num

end

end Papers.arxiv_2502_14873
