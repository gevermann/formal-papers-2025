module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. O. Mchedlov-Petrosyan, L. N. Davydov,
   "On the Modified Eguchi-Oki-Matsumura System", arXiv:2511.14690 (v1),
   https://arxiv.org/abs/2511.14690. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The Modified Eguchi-Oki-Matsumura System and Traveling-Wave Reduction

Formalizes Sections 1 and 2 (Equations (1.1)–(1.7) and (2.1)–(2.6)) of P. O. Mchedlov-Petrosyan
and L. N. Davydov, *On the Modified Eguchi-Oki-Matsumura System* (`arXiv:2511.14690v1`):

## Main declarations

- `freeEnergyDensity`, `chemPotentialU`, `chemPotentialV`: local free-energy density `(1.2)` and
  variational chemical potentials `(1.3)`–`(1.4)`.
- `IsDimModifiedEOMSolution`: the dimensional convective-viscous Cahn-Hilliard / Allen-Cahn
  system `(1.6)`–`(1.7)` and its reduction to the classic EOM system `(1.5)`–`(1.6)`.
- `dimTimeScale`, `dimLengthScale`, `dimConcScale`, `dimOrderScale`, `dimAlpha`, `dimEps`,
  `dimB`, `dimD`, `dimEta`: characteristic scales `(2.3)` and dimensionless parameters `(2.4)`.
- `IsDimensionlessModifiedEOMSolution`, `dimPDE_iff_dimensionlessPDE`: the non-dimensional PDE
  system `(2.1)`–`(2.2)` and its exact equivalence with the dimensional PDE system `(1.6)`–`(1.7)`.
- `IsTravelingWaveODE`, `travelingWave_pde_iff_ode`: reduction of the dimensionless PDE system
  `(2.1)`–`(2.2)` under the traveling-wave ansatz `z = x - σ * t` to the ODE system `(2.5)`–`(2.6)`.

## Source correspondence

- `Modified_Eguchi_Mchedlov.tex`, Section 1 (`\label{s1}`,
  Equations `\eqref{1.1}`–`\eqref{1.7}`) and Section 2 (`\label{s2}`, Equations
  `\eqref{2.1}`–`\eqref{2.6}`).

## Formalization notes

- In Equation `\eqref{1.4}`, `\bar{\xi}` is typeset as `\xi`; we use `\bar{\xi}` consistently
  with `\eqref{1.1}` and `\eqref{1.6}`.
- In Equation `\eqref{2.4}`, the rescaled viscosity `\eta = \bar{\eta} / T = \bar{\eta} r K / g`
  used in `\eqref{2.1}` is implicit from the time scale `T` in `\eqref{2.3}`.
-/

namespace Papers.arxiv_2511_14690

public section

/-- Local thermodynamic free-energy density `f(\bar{u}, \bar{v})` in Equation `(1.2)`. -/
@[expose] noncomputable def freeEnergyDensity (a r s g u v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * a * u ^ 2 + (1 / 4 : ℝ) * r * v ^ 4 -
    (1 / 2 : ℝ) * s * v ^ 2 + (1 / 2 : ℝ) * g * u ^ 2 * v ^ 2

lemma freeEnergyDensity_def (a r s g u v : ℝ) :
    freeEnergyDensity a r s g u v =
      (1 / 2 : ℝ) * a * u ^ 2 + (1 / 4 : ℝ) * r * v ^ 4 -
        (1 / 2 : ℝ) * s * v ^ 2 + (1 / 2 : ℝ) * g * u ^ 2 * v ^ 2 := rfl

/-- Chemical potential `\bar{\mu}_u = \delta F / \delta \bar{u}` in Equation `(1.3)`. -/
@[expose] noncomputable def chemPotentialU (epsBar a g : ℝ) (uBar vBar : ℝ → ℝ) (x' : ℝ) : ℝ :=
  -epsBar * iteratedDeriv 2 uBar x' + (a + g * vBar x' ^ 2) * uBar x'

lemma chemPotentialU_def (epsBar a g : ℝ) (uBar vBar : ℝ → ℝ) (x' : ℝ) :
    chemPotentialU epsBar a g uBar vBar x' =
      -epsBar * iteratedDeriv 2 uBar x' + (a + g * vBar x' ^ 2) * uBar x' := rfl

/-- Chemical potential `\bar{\mu}_v = \delta F / \delta \bar{v}` in Equation `(1.4)`. -/
@[expose] noncomputable def chemPotentialV (xiBar g r s : ℝ) (uBar vBar : ℝ → ℝ) (x' : ℝ) : ℝ :=
  -xiBar * iteratedDeriv 2 vBar x' + (g * uBar x' ^ 2 + r * vBar x' ^ 2 - s) * vBar x'

lemma chemPotentialV_def (xiBar g r s : ℝ) (uBar vBar : ℝ → ℝ) (x' : ℝ) :
    chemPotentialV xiBar g r s uBar vBar x' =
      -xiBar * iteratedDeriv 2 vBar x' + (g * uBar x' ^ 2 + r * vBar x' ^ 2 - s) * vBar x' := rfl

/-- Partial derivatives of the local free-energy density `(1.2)` give the homogeneous terms of
`\bar{\mu}_u` and `\bar{\mu}_v` in `(1.3)`–`(1.4)`. -/
theorem hasDerivAt_freeEnergyDensity (a r s g u v : ℝ) :
    HasDerivAt (fun u' ↦ freeEnergyDensity a r s g u' v) ((a + g * v ^ 2) * u) u ∧
    HasDerivAt (fun v' ↦ freeEnergyDensity a r s g u v')
      ((g * u ^ 2 + r * v ^ 2 - s) * v) v := by
  constructor
  · have hu : HasDerivAt (fun u' ↦ (1 / 2 : ℝ) * a * u' ^ 2 + (1 / 4 : ℝ) * r * v ^ 4 -
        (1 / 2 : ℝ) * s * v ^ 2 + (1 / 2 : ℝ) * g * u' ^ 2 * v ^ 2)
        ((1 / 2 : ℝ) * a * (↑2 * u ^ (2 - 1)) +
          (1 / 2 : ℝ) * g * (↑2 * u ^ (2 - 1)) * v ^ 2) u :=
      (((((hasDerivAt_pow 2 u).const_mul ((1 / 2 : ℝ) * a)).add_const
        ((1 / 4 : ℝ) * r * v ^ 4)).sub_const ((1 / 2 : ℝ) * s * v ^ 2)).add
        (((hasDerivAt_pow 2 u).const_mul ((1 / 2 : ℝ) * g)).mul_const (v ^ 2)))
    convert hu using 1
    · ext u'
      simp [freeEnergyDensity_def]
    · norm_num
      ring
  · have hv : HasDerivAt (fun v' ↦ (1 / 2 : ℝ) * a * u ^ 2 + (1 / 4 : ℝ) * r * v' ^ 4 -
        (1 / 2 : ℝ) * s * v' ^ 2 + (1 / 2 : ℝ) * g * u ^ 2 * v' ^ 2)
        ((1 / 4 : ℝ) * r * (↑4 * v ^ (4 - 1)) - (1 / 2 : ℝ) * s * (↑2 * v ^ (2 - 1)) +
          (1 / 2 : ℝ) * g * u ^ 2 * (↑2 * v ^ (2 - 1))) v :=
      ((((((hasDerivAt_pow 4 v).const_mul ((1 / 4 : ℝ) * r)).const_add
        ((1 / 2 : ℝ) * a * u ^ 2)).sub
        ((hasDerivAt_pow 2 v).const_mul ((1 / 2 : ℝ) * s))).add
        ((hasDerivAt_pow 2 v).const_mul ((1 / 2 : ℝ) * g * u ^ 2))))
    convert hv using 1
    · ext v'
      simp [freeEnergyDensity_def]
    · norm_num
      ring

/-- Dimensional modified Eguchi-Oki-Matsumura PDE system `(1.6)`–`(1.7)` on `ℝ × ℝ`.
Here `uBar x' t'` is the conserved concentration `\bar{u}(x', t')` and `vBar x' t'` is the
non-conserved order parameter `\bar{v}(x', t')`. -/
def IsDimModifiedEOMSolution
    (M K epsBar xiBar a r s g alphaBar etaBar : ℝ) (uBar vBar : ℝ → ℝ → ℝ) : Prop :=
  ∀ x' t' : ℝ,
    deriv (uBar x') t' - 2 * alphaBar * uBar x' t' * deriv (fun ξ ↦ uBar ξ t') x' =
      M * iteratedDeriv 2 (fun ξ ↦
        -epsBar * iteratedDeriv 2 (fun ζ ↦ uBar ζ t') ξ +
          (a + g * vBar ξ t' ^ 2) * uBar ξ t' + etaBar * deriv (uBar ξ) t') x' ∧
    deriv (vBar x') t' =
      K * (xiBar * iteratedDeriv 2 (fun ξ ↦ vBar ξ t') x' -
        (g * uBar x' t' ^ 2 + r * vBar x' t' ^ 2 - s) * vBar x' t')

lemma isDimModifiedEOMSolution_def
    (M K epsBar xiBar a r s g alphaBar etaBar : ℝ) (uBar vBar : ℝ → ℝ → ℝ) :
    IsDimModifiedEOMSolution M K epsBar xiBar a r s g alphaBar etaBar uBar vBar ↔
      ∀ x' t' : ℝ,
        deriv (uBar x') t' - 2 * alphaBar * uBar x' t' * deriv (fun ξ ↦ uBar ξ t') x' =
          M * iteratedDeriv 2 (fun ξ ↦
            -epsBar * iteratedDeriv 2 (fun ζ ↦ uBar ζ t') ξ +
              (a + g * vBar ξ t' ^ 2) * uBar ξ t' + etaBar * deriv (uBar ξ) t') x' ∧
        deriv (vBar x') t' =
          K * (xiBar * iteratedDeriv 2 (fun ξ ↦ vBar ξ t') x' -
            (g * uBar x' t' ^ 2 + r * vBar x' t' ^ 2 - s) * vBar x' t') := Iff.rfl

/-- Classic Eguchi-Oki-Matsumura PDE system `(1.5)`–`(1.6)` obtained by setting
`\bar{\alpha} = 0` and `\bar{\eta} = 0` in `(1.6)`–`(1.7)`. -/
def IsClassicEOMSolution (M K epsBar xiBar a r s g : ℝ) (uBar vBar : ℝ → ℝ → ℝ) : Prop :=
  ∀ x' t' : ℝ,
    deriv (uBar x') t' =
      M * iteratedDeriv 2 (chemPotentialU epsBar a g (fun ξ ↦ uBar ξ t') (fun ξ ↦ vBar ξ t')) x' ∧
    deriv (vBar x') t' =
      -K * chemPotentialV xiBar g r s (fun ξ ↦ uBar ξ t') (fun ξ ↦ vBar ξ t') x'

/-- Setting `\bar{\alpha} = 0` and `\bar{\eta} = 0` reduces `(1.6)`–`(1.7)` to the classic EOM
system `(1.5)`–`(1.6)`. -/
theorem isDimModifiedEOMSolution_zero_convection_viscosity_iff
    (M K epsBar xiBar a r s g : ℝ) (uBar vBar : ℝ → ℝ → ℝ) :
    IsDimModifiedEOMSolution M K epsBar xiBar a r s g 0 0 uBar vBar ↔
      IsClassicEOMSolution M K epsBar xiBar a r s g uBar vBar := by
  simp only [isDimModifiedEOMSolution_def, IsClassicEOMSolution, zero_mul, add_zero]
  unfold chemPotentialU chemPotentialV
  refine forall₂_congr fun x' t' ↦ and_congr ?_ ?_
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

/-- Characteristic time scale `T = g / (r K)` in Equation `(2.3)`. -/
@[expose] noncomputable def dimTimeScale (g r K : ℝ) : ℝ := g / (r * K)

lemma dimTimeScale_def (g r K : ℝ) : dimTimeScale g r K = g / (r * K) := rfl

/-- Characteristic length scale `X = \sqrt{T M}` in Equation `(2.3)`. -/
@[expose] noncomputable def dimLengthScale (g r K M : ℝ) : ℝ :=
  Real.sqrt (dimTimeScale g r K * M)

lemma dimLengthScale_def (g r K M : ℝ) :
    dimLengthScale g r K M = Real.sqrt (dimTimeScale g r K * M) := rfl

/-- Characteristic concentration scale `u_0 = \sqrt{r} / g` in Equation `(2.3)`. -/
@[expose] noncomputable def dimConcScale (r g : ℝ) : ℝ := Real.sqrt r / g

lemma dimConcScale_def (r g : ℝ) : dimConcScale r g = Real.sqrt r / g := rfl

/-- Characteristic order-parameter scale `v_0 = 1 / \sqrt{g}` in Equation `(2.3)`. -/
@[expose] noncomputable def dimOrderScale (g : ℝ) : ℝ := 1 / Real.sqrt g

lemma dimOrderScale_def (g : ℝ) : dimOrderScale g = 1 / Real.sqrt g := rfl

/-- Non-dimensional convection coefficient `\alpha = \bar{\alpha} / \sqrt{g M K}` in `(2.4)`. -/
@[expose] noncomputable def dimAlpha (alphaBar g M K : ℝ) : ℝ :=
  alphaBar / Real.sqrt (g * M * K)

lemma dimAlpha_def (alphaBar g M K : ℝ) :
    dimAlpha alphaBar g M K = alphaBar / Real.sqrt (g * M * K) := rfl

/-- Non-dimensional gradient coefficient `\varepsilon = \bar{\varepsilon} r K / (g M)`
in Equation `(2.4)`. -/
@[expose] noncomputable def dimEps (epsBar r K g M : ℝ) : ℝ := (epsBar * r * K) / (g * M)

lemma dimEps_def (epsBar r K g M : ℝ) : dimEps epsBar r K g M = (epsBar * r * K) / (g * M) := rfl

/-- Non-dimensional ordering parameter `b = s g / r` in `(2.4)`. -/
@[expose] noncomputable def dimB (s g r : ℝ) : ℝ := s * g / r

lemma dimB_def (s g r : ℝ) : dimB s g r = s * g / r := rfl

/-- Non-dimensional diffusivity ratio `D = K \bar{\xi} / M` in `(2.4)`. -/
@[expose] noncomputable def dimD (K xiBar M : ℝ) : ℝ := K * xiBar / M

lemma dimD_def (K xiBar M : ℝ) : dimD K xiBar M = K * xiBar / M := rfl

/-- Non-dimensional viscosity `\eta = \bar{\eta} / T = \bar{\eta} r K / g` in `(2.1)`. -/
@[expose] noncomputable def dimEta (etaBar r K g : ℝ) : ℝ := etaBar * r * K / g

lemma dimEta_def (etaBar r K g : ℝ) : dimEta etaBar r K g = etaBar * r * K / g := rfl

/-- Relation `\varepsilon = \bar{\varepsilon} / X^2` in Equation `(2.4)` for positive scales. -/
theorem dimEps_eq_div_lengthScale_sq {epsBar r K g M : ℝ}
    (hg : 0 < g) (hr : 0 < r) (hK : 0 < K) (hM : 0 < M) :
    dimEps epsBar r K g M = epsBar / dimLengthScale g r K M ^ 2 := by
  rw [dimEps_def, dimLengthScale_def, dimTimeScale_def]
  have hpos : 0 ≤ g / (r * K) * M := by positivity
  rw [Real.sq_sqrt hpos]
  have hr' : r ≠ 0 := hr.ne'
  have hK' : K ≠ 0 := hK.ne'
  have hg' : g ≠ 0 := hg.ne'
  have hM' : M ≠ 0 := hM.ne'
  field_simp

/-- Non-dimensional modified Eguchi-Oki-Matsumura PDE system `(2.1)`–`(2.2)` on `ℝ × ℝ`. -/
def IsDimensionlessModifiedEOMSolution
    (alpha eps a b D eta : ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ,
    deriv (u x) t - 2 * alpha * u x t * deriv (fun ξ ↦ u ξ t) x =
      iteratedDeriv 2 (fun ξ ↦
        -eps * iteratedDeriv 2 (fun ζ ↦ u ζ t) ξ +
          (a + v ξ t ^ 2) * u ξ t + eta * deriv (u ξ) t) x ∧
    deriv (v x) t =
      D * iteratedDeriv 2 (fun ξ ↦ v ξ t) x - (u x t ^ 2 + v x t ^ 2 - b) * v x t

lemma isDimensionlessModifiedEOMSolution_def
    (alpha eps a b D eta : ℝ) (u v : ℝ → ℝ → ℝ) :
    IsDimensionlessModifiedEOMSolution alpha eps a b D eta u v ↔
      ∀ x t : ℝ,
        deriv (u x) t - 2 * alpha * u x t * deriv (fun ξ ↦ u ξ t) x =
          iteratedDeriv 2 (fun ξ ↦
            -eps * iteratedDeriv 2 (fun ζ ↦ u ζ t) ξ +
              (a + v ξ t ^ 2) * u ξ t + eta * deriv (u ξ) t) x ∧
        deriv (v x) t =
          D * iteratedDeriv 2 (fun ξ ↦ v ξ t) x - (u x t ^ 2 + v x t ^ 2 - b) * v x t := Iff.rfl

private lemma deriv_comp_scale (f : ℝ → ℝ) (c x : ℝ) :
    deriv (fun ξ ↦ f (c * ξ)) x = c * deriv f (c * x) := by
  by_cases hf : DifferentiableAt ℝ f (c * x)
  · have hmul : HasDerivAt (fun ξ ↦ c * ξ) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    have h1 : HasDerivAt (fun ξ ↦ f (c * ξ)) (deriv f (c * x) * c) x :=
      (hf.hasDerivAt).comp x hmul
    rw [h1.deriv, mul_comm]
  · by_cases hc : c = 0
    · subst hc
      simp
    · have hnot : ¬ DifferentiableAt ℝ (fun ξ ↦ f (c * ξ)) x := by
        intro hdiff
        have hlin : HasDerivAt (fun y ↦ c⁻¹ * y) c⁻¹ (c * x) := by
          simpa using (hasDerivAt_id (c * x)).const_mul c⁻¹
        have hdiff' : HasDerivAt (fun ξ ↦ f (c * ξ)) (deriv (fun ξ ↦ f (c * ξ)) x)
            (c⁻¹ * (c * x)) := by
          have hx : c⁻¹ * (c * x) = x := inv_mul_cancel_left₀ hc x
          rw [hx]
          exact hdiff.hasDerivAt
        have hcomp : HasDerivAt (fun y ↦ f (c * (c⁻¹ * y)))
            (deriv (fun ξ ↦ f (c * ξ)) x * c⁻¹) (c * x) :=
          hdiff'.comp (c * x) hlin
        have heq : (fun y ↦ f (c * (c⁻¹ * y))) = f := by
          ext y
          simp [hc]
        rw [heq] at hcomp
        exact hf hcomp.differentiableAt
      rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hf, mul_zero]

private lemma iteratedDeriv_two_comp_scale (f : ℝ → ℝ) (c x : ℝ) :
    iteratedDeriv 2 (fun ξ ↦ f (c * ξ)) x = c ^ 2 * iteratedDeriv 2 f (c * x) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
  have hfn : deriv (fun ξ ↦ f (c * ξ)) = fun ξ ↦ c * deriv f (c * ξ) := by
    ext ξ
    exact deriv_comp_scale f c ξ
  rw [hfn, deriv_const_mul_field, deriv_comp_scale]
  ring

/-- Exact equivalence between the dimensional PDE system `(1.6)`–`(1.7)` and the
non-dimensional PDE system `(2.1)`–`(2.2)` under the rescaling `(2.3)`–`(2.4)`. -/
theorem dimPDE_iff_dimensionlessPDE
    {M K epsBar xiBar a r s g alphaBar etaBar : ℝ}
    (hM : 0 < M) (hK : 0 < K) (hr : 0 < r) (hg : 0 < g)
    (u v : ℝ → ℝ → ℝ) :
    IsDimModifiedEOMSolution M K epsBar xiBar a r s g alphaBar etaBar
        (fun x' t' ↦ dimConcScale r g * u (x' / dimLengthScale g r K M) (t' / dimTimeScale g r K))
        (fun x' t' ↦ dimOrderScale g * v (x' / dimLengthScale g r K M) (t' / dimTimeScale g r K)) ↔
      IsDimensionlessModifiedEOMSolution
        (dimAlpha alphaBar g M K) (dimEps epsBar r K g M) a (dimB s g r)
        (dimD K xiBar M) (dimEta etaBar r K g) u v := by
  set T := dimTimeScale g r K
  set X := dimLengthScale g r K M
  set u0 := dimConcScale r g
  set v0 := dimOrderScale g
  have hT : 0 < T := by
    rw [show T = dimTimeScale g r K from rfl, dimTimeScale_def]
    positivity
  have hX : 0 < X := by
    rw [show X = dimLengthScale g r K M from rfl, dimLengthScale_def]
    exact Real.sqrt_pos.mpr (mul_pos hT hM)
  have hu0 : 0 < u0 := by
    rw [show u0 = dimConcScale r g from rfl, dimConcScale_def]
    positivity
  have hv0 : 0 < v0 := by
    rw [show v0 = dimOrderScale g from rfl, dimOrderScale_def]
    positivity
  have hXsq : X ^ 2 = T * M := by
    rw [show X = dimLengthScale g r K M from rfl, dimLengthScale_def]
    exact Real.sq_sqrt (mul_pos hT hM).le
  have hT_eq : T = g / (r * K) := dimTimeScale_def g r K
  have hu0sq : u0 ^ 2 = r / g ^ 2 := by
    rw [show u0 = dimConcScale r g from rfl, dimConcScale_def, div_pow, Real.sq_sqrt hr.le]
  have hv0sq : v0 ^ 2 = 1 / g := by
    rw [show v0 = dimOrderScale g from rfl, dimOrderScale_def, div_pow, one_pow, Real.sq_sqrt hg.le]
  have hscale_div : ∀ (f : ℝ → ℝ) (c y : ℝ),
      deriv (fun ξ ↦ f (ξ / c)) y = c⁻¹ * deriv f (y / c) := by
    intro f c y
    have hfun : (fun ξ ↦ f (ξ / c)) = (fun ξ ↦ f (c⁻¹ * ξ)) := by
      ext ξ
      rw [div_eq_inv_mul]
    rw [hfun, deriv_comp_scale, div_eq_inv_mul]
  have h1 : ∀ (x t : ℝ),
      (deriv (fun t' ↦ u0 * u (x / X) (t' / T)) t -
        2 * alphaBar * (u0 * u (x / X) (t / T)) *
          deriv (fun ξ ↦ u0 * u (ξ / X) (t / T)) x =
        M * iteratedDeriv 2 (fun ξ ↦
          -epsBar * iteratedDeriv 2 (fun ζ ↦ u0 * u (ζ / X) (t / T)) ξ +
            (a + g * (v0 * v (ξ / X) (t / T)) ^ 2) * (u0 * u (ξ / X) (t / T)) +
            etaBar * deriv (fun t' ↦ u0 * u (ξ / X) (t' / T)) t) x) ↔
      (deriv (u (x / X)) (t / T) -
        2 * dimAlpha alphaBar g M K * u (x / X) (t / T) * deriv (fun ξ ↦ u ξ (t / T)) (x / X) =
        iteratedDeriv 2 (fun ξ ↦
          -dimEps epsBar r K g M * iteratedDeriv 2 (fun ζ ↦ u ζ (t / T)) ξ +
            (a + v ξ (t / T) ^ 2) * u ξ (t / T) +
            dimEta etaBar r K g * deriv (u ξ) (t / T)) (x / X)) := by
    intro x t
    rw [deriv_const_mul_field, hscale_div (u (x / X)) T t,
      deriv_const_mul_field, hscale_div (fun ξ ↦ u ξ (t / T)) X x]
    have hinner :
        (fun ξ ↦
          -epsBar * iteratedDeriv 2 (fun ζ ↦ u0 * u (ζ / X) (t / T)) ξ +
            (a + g * (v0 * v (ξ / X) (t / T)) ^ 2) * (u0 * u (ξ / X) (t / T)) +
            etaBar * deriv (fun t' ↦ u0 * u (ξ / X) (t' / T)) t) =
        (fun ξ ↦ u0 *
          (-dimEps epsBar r K g M * iteratedDeriv 2 (fun ζ ↦ u ζ (t / T)) (ξ / X) +
            (a + v (ξ / X) (t / T) ^ 2) * u (ξ / X) (t / T) +
            dimEta etaBar r K g * deriv (u (ξ / X)) (t / T))) := by
      ext ξ
      have h2ζ : iteratedDeriv 2 (fun ζ ↦ u0 * u (ζ / X) (t / T)) ξ =
          u0 * ((X⁻¹) ^ 2 * iteratedDeriv 2 (fun ζ ↦ u ζ (t / T)) (ξ / X)) := by
        rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
        have hd1 : deriv (fun ζ ↦ u0 * u (ζ / X) (t / T)) =
            fun ζ ↦ u0 * (X⁻¹ * deriv (fun ζ' ↦ u ζ' (t / T)) (ζ / X)) := by
          ext ζ
          rw [deriv_const_mul_field, hscale_div (fun ζ' ↦ u ζ' (t / T)) X ζ]
        rw [hd1, deriv_const_mul_field, deriv_const_mul_field,
          hscale_div (deriv (fun ζ' ↦ u ζ' (t / T))) X ξ]
        ring
      rw [h2ζ, deriv_const_mul_field, hscale_div (u (ξ / X)) T t]
      rw [dimEps_def, dimEta_def, mul_pow, hv0sq, inv_pow, hXsq, hT_eq]
      have hg' : g ≠ 0 := hg.ne'
      have hr' : r ≠ 0 := hr.ne'
      have hK' : K ≠ 0 := hK.ne'
      have hM' : M ≠ 0 := hM.ne'
      field_simp
    rw [hinner]
    have houter :
        iteratedDeriv 2 (fun ξ ↦ u0 *
          (-dimEps epsBar r K g M * iteratedDeriv 2 (fun ζ ↦ u ζ (t / T)) (ξ / X) +
            (a + v (ξ / X) (t / T) ^ 2) * u (ξ / X) (t / T) +
            dimEta etaBar r K g * deriv (u (ξ / X)) (t / T))) x =
        u0 * ((X⁻¹) ^ 2 * iteratedDeriv 2 (fun ξ ↦
          -dimEps epsBar r K g M * iteratedDeriv 2 (fun ζ ↦ u ζ (t / T)) ξ +
            (a + v ξ (t / T) ^ 2) * u ξ (t / T) +
            dimEta etaBar r K g * deriv (u ξ) (t / T)) (x / X)) := by
      let G : ℝ → ℝ := fun z ↦
        -dimEps epsBar r K g M * iteratedDeriv 2 (fun ζ ↦ u ζ (t / T)) z +
          (a + v z (t / T) ^ 2) * u z (t / T) +
          dimEta etaBar r K g * deriv (u z) (t / T)
      change iteratedDeriv 2 (fun ξ ↦ u0 * G (ξ / X)) x =
        u0 * ((X⁻¹) ^ 2 * iteratedDeriv 2 G (x / X))
      rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
      have hd1 : deriv (fun ξ ↦ u0 * G (ξ / X)) = fun ξ ↦ u0 * (X⁻¹ * deriv G (ξ / X)) := by
        ext ξ
        rw [deriv_const_mul_field, hscale_div G X ξ]
      rw [hd1, deriv_const_mul_field, deriv_const_mul_field, hscale_div (deriv G) X x]
      ring
    rw [houter, dimAlpha_def]
    have hsqrt_rel : g * X / (Real.sqrt r * T) = Real.sqrt (g * M * K) := by
      have h1' : g * X / (Real.sqrt r * T) > 0 := by positivity
      symm
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) h1'.le]
      calc g * M * K
          = g ^ 2 * (T * M) / (r * T ^ 2) := by
            rw [hT_eq]
            have hg' : g ≠ 0 := hg.ne'
            have hr' : r ≠ 0 := hr.ne'
            have hK' : K ≠ 0 := hK.ne'
            field_simp
        _ = g ^ 2 * X ^ 2 / (Real.sqrt r ^ 2 * T ^ 2) := by rw [hXsq, Real.sq_sqrt hr.le]
        _ = (g * X / (Real.sqrt r * T)) * (g * X / (Real.sqrt r * T)) := by ring
    have hscale_eq :
        u0 * (T⁻¹ * deriv (u (x / X)) (t / T)) -
          2 * alphaBar * (u0 * u (x / X) (t / T)) *
            (u0 * (X⁻¹ * deriv (fun ξ ↦ u ξ (t / T)) (x / X))) -
        M * (u0 * ((X⁻¹) ^ 2 * iteratedDeriv 2 (fun ξ ↦
          -dimEps epsBar r K g M * iteratedDeriv 2 (fun ζ ↦ u ζ (t / T)) ξ +
            (a + v ξ (t / T) ^ 2) * u ξ (t / T) +
            dimEta etaBar r K g * deriv (u ξ) (t / T)) (x / X))) =
        (u0 / T) *
          (deriv (u (x / X)) (t / T) -
            2 * (alphaBar / (g * X / (Real.sqrt r * T))) * u (x / X) (t / T) *
              deriv (fun ξ ↦ u ξ (t / T)) (x / X) -
            iteratedDeriv 2 (fun ξ ↦
              -dimEps epsBar r K g M * iteratedDeriv 2 (fun ζ ↦ u ζ (t / T)) ξ +
                (a + v ξ (t / T) ^ 2) * u ξ (t / T) +
                dimEta etaBar r K g * deriv (u ξ) (t / T)) (x / X)) := by
      have hX2 : X ^ 2 = T * M := hXsq
      have hu0_def : u0 = Real.sqrt r / g := dimConcScale_def r g
      have hX' : X ≠ 0 := hX.ne'
      have hT' : T ≠ 0 := hT.ne'
      have hg' : g ≠ 0 := hg.ne'
      have hr' : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
      calc u0 * (T⁻¹ * deriv (u (x / X)) (t / T)) -
            2 * alphaBar * (u0 * u (x / X) (t / T)) *
              (u0 * (X⁻¹ * deriv (fun ξ ↦ u ξ (t / T)) (x / X))) -
          M * (u0 * ((X⁻¹) ^ 2 * iteratedDeriv 2 (fun ξ ↦
            -dimEps epsBar r K g M * iteratedDeriv 2 (fun ζ ↦ u ζ (t / T)) ξ +
              (a + v ξ (t / T) ^ 2) * u ξ (t / T) +
              dimEta etaBar r K g * deriv (u ξ) (t / T)) (x / X)))
          = (u0 / T) * deriv (u (x / X)) (t / T) -
              (2 * alphaBar * u0 ^ 2 / X) * u (x / X) (t / T) *
                deriv (fun ξ ↦ u ξ (t / T)) (x / X) -
              (u0 * M / X ^ 2) * iteratedDeriv 2 (fun ξ ↦
                -dimEps epsBar r K g M * iteratedDeriv 2 (fun ζ ↦ u ζ (t / T)) ξ +
                  (a + v ξ (t / T) ^ 2) * u ξ (t / T) +
                  dimEta etaBar r K g * deriv (u ξ) (t / T)) (x / X) := by ring
        _ = (u0 / T) *
              (deriv (u (x / X)) (t / T) -
                2 * (alphaBar / (g * X / (Real.sqrt r * T))) * u (x / X) (t / T) *
                  deriv (fun ξ ↦ u ξ (t / T)) (x / X) -
                iteratedDeriv 2 (fun ξ ↦
                  -dimEps epsBar r K g M * iteratedDeriv 2 (fun ζ ↦ u ζ (t / T)) ξ +
                    (a + v ξ (t / T) ^ 2) * u ξ (t / T) +
                    dimEta etaBar r K g * deriv (u ξ) (t / T)) (x / X)) := by
              rw [hX2, hu0_def]
              field_simp
    rw [← hsqrt_rel]
    have hu0T : u0 / T ≠ 0 := (div_pos hu0 hT).ne'
    constructor <;> intro h
    · have hsub : u0 * (T⁻¹ * deriv (u (x / X)) (t / T)) -
          2 * alphaBar * (u0 * u (x / X) (t / T)) *
            (u0 * (X⁻¹ * deriv (fun ξ ↦ u ξ (t / T)) (x / X))) -
          M * (u0 * ((X⁻¹) ^ 2 * iteratedDeriv 2 (fun ξ ↦
            -dimEps epsBar r K g M * iteratedDeriv 2 (fun ζ ↦ u ζ (t / T)) ξ +
              (a + v ξ (t / T) ^ 2) * u ξ (t / T) +
              dimEta etaBar r K g * deriv (u ξ) (t / T)) (x / X))) = 0 := sub_eq_zero.mpr h
      rw [hscale_eq, mul_eq_zero] at hsub
      exact sub_eq_zero.mp (hsub.resolve_left hu0T)
    · apply sub_eq_zero.mp
      rw [hscale_eq, sub_eq_zero.mpr h, mul_zero]
  have h2 : ∀ (x t : ℝ),
      (deriv (fun t' ↦ v0 * v (x / X) (t' / T)) t =
        K * (xiBar * iteratedDeriv 2 (fun ξ ↦ v0 * v (ξ / X) (t / T)) x -
          (g * (u0 * u (x / X) (t / T)) ^ 2 +
            r * (v0 * v (x / X) (t / T)) ^ 2 - s) * (v0 * v (x / X) (t / T)))) ↔
      (deriv (v (x / X)) (t / T) =
        dimD K xiBar M * iteratedDeriv 2 (fun ξ ↦ v ξ (t / T)) (x / X) -
          (u (x / X) (t / T) ^ 2 + v (x / X) (t / T) ^ 2 - dimB s g r) * v (x / X) (t / T)) := by
    intro x t
    rw [deriv_const_mul_field, hscale_div (v (x / X)) T t]
    have h2v : iteratedDeriv 2 (fun ξ ↦ v0 * v (ξ / X) (t / T)) x =
        v0 * ((X⁻¹) ^ 2 * iteratedDeriv 2 (fun ξ ↦ v ξ (t / T)) (x / X)) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
      have hd1 : deriv (fun ξ ↦ v0 * v (ξ / X) (t / T)) =
          fun ξ ↦ v0 * (X⁻¹ * deriv (fun ξ' ↦ v ξ' (t / T)) (ξ / X)) := by
        ext ξ
        rw [deriv_const_mul_field, hscale_div (fun ξ' ↦ v ξ' (t / T)) X ξ]
      rw [hd1, deriv_const_mul_field, deriv_const_mul_field,
        hscale_div (deriv (fun ξ' ↦ v ξ' (t / T))) X x]
      ring
    rw [h2v, dimD_def, dimB_def]
    have hscale_eq2 :
        v0 * (T⁻¹ * deriv (v (x / X)) (t / T)) -
          K * (xiBar * (v0 * ((X⁻¹) ^ 2 * iteratedDeriv 2 (fun ξ ↦ v ξ (t / T)) (x / X))) -
            (g * (u0 * u (x / X) (t / T)) ^ 2 +
              r * (v0 * v (x / X) (t / T)) ^ 2 - s) * (v0 * v (x / X) (t / T))) =
        (v0 / T) *
          (deriv (v (x / X)) (t / T) -
            (K * xiBar / M * iteratedDeriv 2 (fun ξ ↦ v ξ (t / T)) (x / X) -
              (u (x / X) (t / T) ^ 2 + v (x / X) (t / T) ^ 2 - s * g / r) *
                v (x / X) (t / T))) := by
      rw [mul_pow, mul_pow, hu0sq, hv0sq, inv_pow, hXsq, hT_eq]
      have hT' : T ≠ 0 := hT.ne'
      have hX' : X ≠ 0 := hX.ne'
      have hg' : g ≠ 0 := hg.ne'
      have hr' : r ≠ 0 := hr.ne'
      have hK' : K ≠ 0 := hK.ne'
      have hM' : M ≠ 0 := hM.ne'
      field_simp
    have hv0T : v0 / T ≠ 0 := (div_pos hv0 hT).ne'
    constructor <;> intro h
    · have hsub := sub_eq_zero.mpr h
      rw [hscale_eq2, mul_eq_zero] at hsub
      exact sub_eq_zero.mp (hsub.resolve_left hv0T)
    · apply sub_eq_zero.mp
      rw [hscale_eq2, sub_eq_zero.mpr h, mul_zero]
  rw [isDimModifiedEOMSolution_def, isDimensionlessModifiedEOMSolution_def]
  constructor
  · intro h x t
    have hxt := h (x * X) (t * T)
    have h1' := (h1 (x * X) (t * T)).mp hxt.1
    have h2' := (h2 (x * X) (t * T)).mp hxt.2
    simp only [mul_div_cancel_right₀ _ hX.ne', mul_div_cancel_right₀ _ hT.ne'] at h1' h2'
    exact ⟨h1', h2'⟩
  · intro h x' t'
    exact ⟨(h1 x' t').mpr (h (x' / X) (t' / T)).1, (h2 x' t').mpr (h (x' / X) (t' / T)).2⟩

/-- Traveling-wave ODE system `(2.5)`–`(2.6)` in the co-moving coordinate `z = x - \sigma t`. -/
def IsTravelingWaveODE (alpha eps a b D eta sigma : ℝ) (U V : ℝ → ℝ) : Prop :=
  ∀ z : ℝ,
    -deriv (fun ζ ↦ sigma * U ζ + alpha * U ζ ^ 2) z =
      iteratedDeriv 2 (fun ζ ↦
        -eps * iteratedDeriv 2 U ζ + (a + V ζ ^ 2) * U ζ - sigma * eta * deriv U ζ) z ∧
    -sigma * deriv V z =
      D * iteratedDeriv 2 V z - (U z ^ 2 + V z ^ 2 - b) * V z

lemma isTravelingWaveODE_def (alpha eps a b D eta sigma : ℝ) (U V : ℝ → ℝ) :
    IsTravelingWaveODE alpha eps a b D eta sigma U V ↔
      ∀ z : ℝ,
        -deriv (fun ζ ↦ sigma * U ζ + alpha * U ζ ^ 2) z =
          iteratedDeriv 2 (fun ζ ↦
            -eps * iteratedDeriv 2 U ζ + (a + V ζ ^ 2) * U ζ - sigma * eta * deriv U ζ) z ∧
        -sigma * deriv V z =
          D * iteratedDeriv 2 V z - (U z ^ 2 + V z ^ 2 - b) * V z := Iff.rfl

private lemma deriv_shift_left (f : ℝ → ℝ) (c x : ℝ) :
    deriv (fun ξ ↦ f (ξ - c)) x = deriv f (x - c) := by
  by_cases hf : DifferentiableAt ℝ f (x - c)
  · have hsub : HasDerivAt (fun ξ ↦ ξ - c) 1 x := by
      simpa using (hasDerivAt_id x).sub_const c
    have h1 : HasDerivAt (fun ξ ↦ f (ξ - c)) (deriv f (x - c) * 1) x :=
      (hf.hasDerivAt).comp x hsub
    rw [h1.deriv, mul_one]
  · have hnot : ¬ DifferentiableAt ℝ (fun ξ ↦ f (ξ - c)) x := by
      intro hdiff
      have hadd : HasDerivAt (fun y ↦ y + c) 1 (x - c) := by
        convert (hasDerivAt_id (x - c)).add_const c using 1
        rfl
      have hdiff' : HasDerivAt (fun ξ ↦ f (ξ - c)) (deriv (fun ξ ↦ f (ξ - c)) x)
          ((fun y ↦ y + c) (x - c)) := by
        dsimp only
        rw [sub_add_cancel]
        exact hdiff.hasDerivAt
      have hcomp : HasDerivAt ((fun ξ ↦ f (ξ - c)) ∘ (fun y ↦ y + c))
          (deriv (fun ξ ↦ f (ξ - c)) x * 1) (x - c) :=
        hdiff'.comp (x - c) hadd
      have heq : ((fun ξ ↦ f (ξ - c)) ∘ (fun y ↦ y + c)) = f := by
        ext y
        simp
      rw [heq] at hcomp
      exact hf hcomp.differentiableAt
    rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hf]

private lemma iteratedDeriv_two_shift_left (f : ℝ → ℝ) (c x : ℝ) :
    iteratedDeriv 2 (fun ξ ↦ f (ξ - c)) x = iteratedDeriv 2 f (x - c) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv (fun ξ ↦ f (ξ - c)) = fun ξ ↦ deriv f (ξ - c) := by
    ext ξ
    exact deriv_shift_left f c ξ
  rw [hd1, deriv_shift_left]

private lemma deriv_shift_time (f : ℝ → ℝ) (x sigma t : ℝ) :
    deriv (fun t' ↦ f (x - sigma * t')) t = -sigma * deriv f (x - sigma * t) := by
  by_cases hf : DifferentiableAt ℝ f (x - sigma * t)
  · have hinner : HasDerivAt (fun t' ↦ x - sigma * t') (-sigma) t := by
      simpa using ((hasDerivAt_id t).const_mul sigma).const_sub x
    have h1 : HasDerivAt (fun t' ↦ f (x - sigma * t')) (deriv f (x - sigma * t) * (-sigma)) t :=
      (hf.hasDerivAt).comp t hinner
    rw [h1.deriv, mul_comm]
  · by_cases hsig : sigma = 0
    · subst hsig
      simp
    · have hnot : ¬ DifferentiableAt ℝ (fun t' ↦ f (x - sigma * t')) t := by
        intro hdiff
        have hlin : HasDerivAt (fun y ↦ (x - y) / sigma) (-1 / sigma) (x - sigma * t) := by
          convert ((hasDerivAt_id (x - sigma * t)).const_sub x).div_const sigma using 1
          ext y
          simp
        have hdiff' : HasDerivAt (fun t' ↦ f (x - sigma * t'))
            (deriv (fun t' ↦ f (x - sigma * t')) t)
            ((fun y ↦ (x - y) / sigma) (x - sigma * t)) := by
          dsimp only
          have ht : (x - (x - sigma * t)) / sigma = t := by field_simp; ring
          rw [ht]
          exact hdiff.hasDerivAt
        have hcomp : HasDerivAt ((fun t' ↦ f (x - sigma * t')) ∘ (fun y ↦ (x - y) / sigma))
            (deriv (fun t' ↦ f (x - sigma * t')) t * (-1 / sigma)) (x - sigma * t) :=
          hdiff'.comp (x - sigma * t) hlin
        have heq : ((fun t' ↦ f (x - sigma * t')) ∘ (fun y ↦ (x - y) / sigma)) = f := by
          ext y
          simp only [Function.comp_apply]
          have : sigma * ((x - y) / sigma) = x - y := mul_div_cancel₀ (x - y) hsig
          rw [this, sub_sub_cancel]
        rw [heq] at hcomp
        exact hf hcomp.differentiableAt
      rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hf, mul_zero]

/-- For smooth profiles `U, V : ℝ → ℝ`, the traveling-wave pair
`u(x, t) = U(x - \sigma t), v(x, t) = V(x - \sigma t)` satisfies the dimensionless PDE system
`(2.1)`–`(2.2)` if and only if `(U, V)` satisfies the traveling-wave ODE system `(2.5)`–`(2.6)`. -/
theorem travelingWave_pde_iff_ode
    (alpha eps a b D eta sigma : ℝ) {U V : ℝ → ℝ}
    (hU : ContDiff ℝ ⊤ U) :
    IsDimensionlessModifiedEOMSolution alpha eps a b D eta
        (fun x t ↦ U (x - sigma * t)) (fun x t ↦ V (x - sigma * t)) ↔
      IsTravelingWaveODE alpha eps a b D eta sigma U V := by
  have hU_diff : Differentiable ℝ U := hU.differentiable (by decide)
  rw [isDimensionlessModifiedEOMSolution_def, isTravelingWaveODE_def]
  have h1 : ∀ (x t : ℝ),
      (deriv (fun t' ↦ U (x - sigma * t')) t -
        2 * alpha * U (x - sigma * t) * deriv (fun ξ ↦ U (ξ - sigma * t)) x =
        iteratedDeriv 2 (fun ξ ↦
          -eps * iteratedDeriv 2 (fun ζ ↦ U (ζ - sigma * t)) ξ +
            (a + V (ξ - sigma * t) ^ 2) * U (ξ - sigma * t) +
            eta * deriv (fun t' ↦ U (ξ - sigma * t')) t) x) ↔
      (-deriv (fun ζ ↦ sigma * U ζ + alpha * U ζ ^ 2) (x - sigma * t) =
        iteratedDeriv 2 (fun ζ ↦
          -eps * iteratedDeriv 2 U ζ + (a + V ζ ^ 2) * U ζ - sigma * eta * deriv U ζ)
          (x - sigma * t)) := by
    intro x t
    rw [deriv_shift_time U x sigma t, deriv_shift_left U (sigma * t) x]
    have hinner :
        (fun ξ ↦
          -eps * iteratedDeriv 2 (fun ζ ↦ U (ζ - sigma * t)) ξ +
            (a + V (ξ - sigma * t) ^ 2) * U (ξ - sigma * t) +
            eta * deriv (fun t' ↦ U (ξ - sigma * t')) t) =
        (fun ξ ↦
          (-eps * iteratedDeriv 2 U (ξ - sigma * t) +
            (a + V (ξ - sigma * t) ^ 2) * U (ξ - sigma * t) -
            sigma * eta * deriv U (ξ - sigma * t))) := by
      ext ξ
      rw [iteratedDeriv_two_shift_left U (sigma * t) ξ, deriv_shift_time U ξ sigma t]
      ring
    rw [hinner, iteratedDeriv_two_shift_left
      (fun ζ ↦ -eps * iteratedDeriv 2 U ζ + (a + V ζ ^ 2) * U ζ - sigma * eta * deriv U ζ)
      (sigma * t) x]
    have hderiv_lhs :
        deriv (fun ζ ↦ sigma * U ζ + alpha * U ζ ^ 2) (x - sigma * t) =
          sigma * deriv U (x - sigma * t) +
            2 * alpha * U (x - sigma * t) * deriv U (x - sigma * t) := by
      have hd : HasDerivAt (fun ζ ↦ sigma * U ζ + alpha * U ζ ^ 2)
          (sigma * deriv U (x - sigma * t) +
            alpha * (2 * U (x - sigma * t) ^ 1 * deriv U (x - sigma * t))) (x - sigma * t) :=
        ((hU_diff (x - sigma * t)).hasDerivAt.const_mul sigma).add
          (((hU_diff (x - sigma * t)).hasDerivAt.pow 2).const_mul alpha)
      rw [hd.deriv]
      ring
    rw [hderiv_lhs]
    constructor <;> intro h <;> linarith
  have h2 : ∀ (x t : ℝ),
      (deriv (fun t' ↦ V (x - sigma * t')) t =
        D * iteratedDeriv 2 (fun ξ ↦ V (ξ - sigma * t)) x -
          (U (x - sigma * t) ^ 2 + V (x - sigma * t) ^ 2 - b) * V (x - sigma * t)) ↔
      (-sigma * deriv V (x - sigma * t) =
        D * iteratedDeriv 2 V (x - sigma * t) -
          (U (x - sigma * t) ^ 2 + V (x - sigma * t) ^ 2 - b) * V (x - sigma * t)) := by
    intro x t
    rw [deriv_shift_time V x sigma t, iteratedDeriv_two_shift_left V (sigma * t) x]
  constructor
  · intro h z
    have hzt := h z 0
    have h1' := (h1 z 0).mp hzt.1
    have h2' := (h2 z 0).mp hzt.2
    simp only [mul_zero, sub_zero] at h1' h2'
    exact ⟨h1', h2'⟩
  · intro h x t
    exact ⟨(h1 x t).mpr (h (x - sigma * t)).1, (h2 x t).mpr (h (x - sigma * t)).2⟩

end

end Papers.arxiv_2511_14690
