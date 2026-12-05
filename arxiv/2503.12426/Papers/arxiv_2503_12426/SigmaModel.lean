module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Theodorou, Stavros Komineas,
   "Traveling antiferromagnetic domain walls in a magnetic field", arXiv:2503.12426 (v1),
   https://arxiv.org/abs/2503.12426v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Antiferromagnetic Nonlinear Sigma Model and Traveling Waves

This module formalizes the continuum one-dimensional nonlinear $\sigma$-model for the N\'eel
vector $\mathbf{n} \in S^2 \subset \mathbb{R}^3$ in an antiferromagnet with easy-axis anisotropy,
Dzyaloshinskii--Moriya (DM) interaction, and external magnetic field, together with its
traveling-wave reduction and spherical parametrization.

## Main declarations

- `Papers.arxiv_2503_12426.e₁`, `e₂`, `e₃`: Standard basis vectors of $\mathbb{R}^3$.
- `Papers.arxiv_2503_12426.IsUnitNeelVector`: Unit-sphere constraint
  $\mathbf{n} \cdot \mathbf{n} = 1$.
- `Papers.arxiv_2503_12426.effectiveField`, `SatisfiesSigmaModel1D`: General $(1+1)$D nonlinear
  $\sigma$-model PDE with external field $\mathbf{h}$ and DM parameter $\lambda$.
- `Papers.arxiv_2503_12426.effectiveFieldEasyAxis`, `SatisfiesSigmaModelEasyAxis`: Easy-axis
  reduction $\mathbf{h} = (0, 0, h)$ and equivalence `satisfiesSigmaModel1D_smul_e3_iff`.
- `Papers.arxiv_2503_12426.travelingWave`, `SatisfiesTravelingWaveODE`: Traveling-wave profile
  $\mathbf{n}(x, t) = \mathbf{n}_0(x - vt)$ and equivalence
  `satisfiesSigmaModelEasyAxis_travelingWave_iff`.
- `Papers.arxiv_2503_12426.sphericalNeel`: Spherical parametrization
  $(\sin\Theta\cos\Phi, \sin\Theta\sin\Phi, \cos\Theta)$ and exact equivalence between the vector
  traveling-wave ODE and the coupled $(\Theta, \Phi)$ ODE system
  (`satisfiesTravelingWaveODE_sphericalNeel_iff`).

## Source correspondence

- `main.tex` (`arXiv:2503.12426v1`), Section II:
  - Eq. (`eq:sigmaModel_1D`), line 121;
  - Eq. (`eq:sigmaModel_1D_h3`), line 130;
  - Eq. (`eq:sigmaModel_1D_traveling`), line 138;
  - Eq. (`eq:sphericalParametrization`), line 152;
  - Eq. (`eq:ThetaPhi_traveling`), lines 156--161;
  - Eq. (`eq:ThetaPhi_traveling_dm`), lines 240--245.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2503_12426

open Real
open scoped Matrix

public section

/-- First standard basis vector $\hat{\mathbf{e}}_1 = (1, 0, 0)$ in $\mathbb{R}^3$. -/
def e₁ : Fin 3 → ℝ := Pi.single 0 1

/-- Second standard basis vector $\hat{\mathbf{e}}_2 = (0, 1, 0)$ in $\mathbb{R}^3$. -/
def e₂ : Fin 3 → ℝ := Pi.single 1 1

/-- Third standard basis vector $\hat{\mathbf{e}}_3 = (0, 0, 1)$ in $\mathbb{R}^3$. -/
def e₃ : Fin 3 → ℝ := Pi.single 2 1

lemma e₁_def : e₁ = Pi.single 0 1 := by unfold e₁; rfl
lemma e₂_def : e₂ = Pi.single 1 1 := by unfold e₂; rfl
lemma e₃_def : e₃ = Pi.single 2 1 := by unfold e₃; rfl

@[simp] lemma e₁_apply_zero : e₁ 0 = 1 := by simp [e₁]
@[simp] lemma e₁_apply_one : e₁ 1 = 0 := by simp [e₁]
@[simp] lemma e₁_apply_two : e₁ 2 = 0 := by simp [e₁]

@[simp] lemma e₂_apply_zero : e₂ 0 = 0 := by simp [e₂]
@[simp] lemma e₂_apply_one : e₂ 1 = 1 := by simp [e₂]
@[simp] lemma e₂_apply_two : e₂ 2 = 0 := by simp [e₂]

@[simp] lemma e₃_apply_zero : e₃ 0 = 0 := by simp [e₃]
@[simp] lemma e₃_apply_one : e₃ 1 = 0 := by simp [e₃]
@[simp] lemma e₃_apply_two : e₃ 2 = 1 := by simp [e₃]

/-- Unit-sphere condition $\mathbf{n} \cdot \mathbf{n} = 1$ for a N\'eel vector in
$\mathbb{R}^3$. -/
def IsUnitNeelVector (n : Fin 3 → ℝ) : Prop :=
  n ⬝ᵥ n = 1

lemma isUnitNeelVector_def (n : Fin 3 → ℝ) :
    IsUnitNeelVector n ↔ n ⬝ᵥ n = 1 := by unfold IsUnitNeelVector; rfl

lemma isUnitNeelVector_iff_coords (n : Fin 3 → ℝ) :
    IsUnitNeelVector n ↔ n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
  simp only [IsUnitNeelVector, dotProduct, Fin.sum_univ_three]
  ring_nf

/-- Effective field $\mathbf{f} = \mathbf{n}'' - 2\lambda\,\hat{\mathbf{e}}_2 \times \mathbf{n}'
+ n_3 \hat{\mathbf{e}}_3 - (\mathbf{n} \cdot \mathbf{h})\mathbf{h}$ in the general 1D
antiferromagnetic nonlinear $\sigma$-model. -/
def effectiveField (h : Fin 3 → ℝ) (lam : ℝ) (n n' n'' : Fin 3 → ℝ) : Fin 3 → ℝ :=
  n'' - (2 * lam) • (e₂ ⨯₃ n') + n 2 • e₃ - (n ⬝ᵥ h) • h

lemma effectiveField_def (h : Fin 3 → ℝ) (lam : ℝ) (n n' n'' : Fin 3 → ℝ) :
    effectiveField h lam n n' n'' =
      n'' - (2 * lam) • (e₂ ⨯₃ n') + n 2 • e₃ - (n ⬝ᵥ h) • h := by
  unfold effectiveField; rfl

/-- Continuum $(1+1)$D nonlinear $\sigma$-model equation of motion
$\mathbf{n} \times (\ddot{\mathbf{n}} + 2\mathbf{h} \times \dot{\mathbf{n}} - \mathbf{f}) = 0$
for a N\'eel field $\mathbf{n}(x, t)$. -/
def SatisfiesSigmaModel1D (h : Fin 3 → ℝ) (lam : ℝ) (n : ℝ × ℝ → Fin 3 → ℝ) : Prop :=
  ∀ x t : ℝ,
    let nt := deriv (fun s ↦ n (x, s)) t
    let ntt := iteratedDeriv 2 (fun s ↦ n (x, s)) t
    let nx := deriv (fun y ↦ n (y, t)) x
    let nxx := iteratedDeriv 2 (fun y ↦ n (y, t)) x
    n (x, t) ⨯₃ (ntt + (2 : ℝ) • (h ⨯₃ nt) - effectiveField h lam (n (x, t)) nx nxx) = 0

/-- Reduced effective field
$\mathbf{f} = \mathbf{n}'' - 2\lambda\,\hat{\mathbf{e}}_2 \times \mathbf{n}'
+ (1 - h^2) n_3 \hat{\mathbf{e}}_3$ when the external magnetic field $\mathbf{h} = (0, 0, h)$
is parallel to the easy axis. -/
def effectiveFieldEasyAxis (h lam : ℝ) (n n' n'' : Fin 3 → ℝ) : Fin 3 → ℝ :=
  n'' - (2 * lam) • (e₂ ⨯₃ n') + ((1 - h ^ 2) * n 2) • e₃

lemma effectiveFieldEasyAxis_def (h lam : ℝ) (n n' n'' : Fin 3 → ℝ) :
    effectiveFieldEasyAxis h lam n n' n'' =
      n'' - (2 * lam) • (e₂ ⨯₃ n') + ((1 - h ^ 2) * n 2) • e₃ := by
  unfold effectiveFieldEasyAxis; rfl

/-- For $\mathbf{h} = h\,\hat{\mathbf{e}}_3$, the general effective field reduces identically to
`effectiveFieldEasyAxis`. -/
theorem effectiveField_smul_e3 (h lam : ℝ) (n n' n'' : Fin 3 → ℝ) :
    effectiveField (h • e₃) lam n n' n'' = effectiveFieldEasyAxis h lam n n' n'' := by
  ext i
  fin_cases i
  · simp [effectiveField, effectiveFieldEasyAxis, dotProduct, Fin.sum_univ_three]
  · simp [effectiveField, effectiveFieldEasyAxis, dotProduct, Fin.sum_univ_three]
  · simp [effectiveField, effectiveFieldEasyAxis, dotProduct, Fin.sum_univ_three]
    ring

/-- Reduced $(1+1)$D nonlinear $\sigma$-model equation for an easy-axis field
$\mathbf{h} = (0, 0, h)$. -/
def SatisfiesSigmaModelEasyAxis (h lam : ℝ) (n : ℝ × ℝ → Fin 3 → ℝ) : Prop :=
  ∀ x t : ℝ,
    let nt := deriv (fun s ↦ n (x, s)) t
    let ntt := iteratedDeriv 2 (fun s ↦ n (x, s)) t
    let nx := deriv (fun y ↦ n (y, t)) x
    let nxx := iteratedDeriv 2 (fun y ↦ n (y, t)) x
    n (x, t) ⨯₃
      (ntt + (2 * h) • (e₃ ⨯₃ nt) - effectiveFieldEasyAxis h lam (n (x, t)) nx nxx) = 0

/-- Exact equivalence between the general $(1+1)$D $\sigma$-model at
$\mathbf{h} = h\,\hat{\mathbf{e}}_3$ and the easy-axis reduced PDE. -/
theorem satisfiesSigmaModel1D_smul_e3_iff (h lam : ℝ) (n : ℝ × ℝ → Fin 3 → ℝ) :
    SatisfiesSigmaModel1D (h • e₃) lam n ↔ SatisfiesSigmaModelEasyAxis h lam n := by
  simp only [SatisfiesSigmaModel1D, SatisfiesSigmaModelEasyAxis, effectiveField_smul_e3]
  refine forall₂_congr fun x t ↦ ?_
  have hsmul : (2 : ℝ) • ((h • e₃) ⨯₃ deriv (fun s ↦ n (x, s)) t) =
      (2 * h) • (e₃ ⨯₃ deriv (fun s ↦ n (x, s)) t) := by
    rw [LinearMap.map_smul, LinearMap.smul_apply, smul_smul]
  rw [hsmul]

/-- Traveling-wave ansatz $\mathbf{n}(x, t) = \mathbf{n}_0(x - vt)$ for a profile
$\mathbf{n}_0 : \mathbb{R} \to \mathbb{R}^3$ propagating with velocity $v$. -/
def travelingWave (v : ℝ) (n₀ : ℝ → Fin 3 → ℝ) (xt : ℝ × ℝ) : Fin 3 → ℝ :=
  n₀ (xt.1 - v * xt.2)

lemma travelingWave_def (v : ℝ) (n₀ : ℝ → Fin 3 → ℝ) (xt : ℝ × ℝ) :
    travelingWave v n₀ xt = n₀ (xt.1 - v * xt.2) := by unfold travelingWave; rfl

@[simp] lemma travelingWave_apply (v : ℝ) (n₀ : ℝ → Fin 3 → ℝ) (x t : ℝ) :
    travelingWave v n₀ (x, t) = n₀ (x - v * t) := by unfold travelingWave; rfl

/-- Traveling-wave ordinary differential equation
$\mathbf{n}_0 \times [(1 - v^2)\mathbf{n}_0'' + 2hv\,\hat{\mathbf{e}}_3 \times \mathbf{n}_0'
- 2\lambda\,\hat{\mathbf{e}}_2 \times \mathbf{n}_0' + (1 - h^2)n_{0,3}\hat{\mathbf{e}}_3] = 0$. -/
def SatisfiesTravelingWaveODE (h lam v : ℝ) (n₀ : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ xi : ℝ,
    let n' := deriv n₀ xi
    let n'' := iteratedDeriv 2 n₀ xi
    n₀ xi ⨯₃
      ((1 - v ^ 2) • n'' + (2 * h * v) • (e₃ ⨯₃ n') -
        (2 * lam) • (e₂ ⨯₃ n') + ((1 - h ^ 2) * n₀ xi 2) • e₃) = 0

private lemma deriv_comp_sub_const (f : ℝ → Fin 3 → ℝ) (hf : Differentiable ℝ f) (c x : ℝ) :
    deriv (fun y ↦ f (y - c)) x = deriv f (x - c) := by
  have h1 : HasDerivAt f (deriv f (x - c)) (x - c) := (hf (x - c)).hasDerivAt
  have h2 : HasDerivAt (fun y : ℝ ↦ y - c) 1 x := (hasDerivAt_id x).sub_const c
  have h3 := (h1.scomp x h2).deriv
  simpa [Function.comp_def] using h3

private lemma deriv_comp_const_sub_mul (f : ℝ → Fin 3 → ℝ) (hf : Differentiable ℝ f) (x v t : ℝ) :
    deriv (fun s ↦ f (x - v * s)) t = (-v) • deriv f (x - v * t) := by
  have h1 : HasDerivAt f (deriv f (x - v * t)) (x - v * t) := (hf (x - v * t)).hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ ↦ x - v * s) (-v) t := by
    simpa using ((hasDerivAt_id t).const_mul v).const_sub x
  have h3 := (h1.scomp t h2).deriv
  simpa [Function.comp_def] using h3

private lemma iteratedDeriv2_comp_sub_const (f : ℝ → Fin 3 → ℝ)
    (hf1 : Differentiable ℝ f) (hf2 : Differentiable ℝ (deriv f)) (c x : ℝ) :
    iteratedDeriv 2 (fun y ↦ f (y - c)) x = iteratedDeriv 2 f (x - c) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
  have hfn : deriv (fun y ↦ f (y - c)) = fun y ↦ deriv f (y - c) := by
    funext y
    exact deriv_comp_sub_const f hf1 c y
  rw [hfn]
  exact deriv_comp_sub_const (deriv f) hf2 c x

private lemma iteratedDeriv2_comp_const_sub_mul (f : ℝ → Fin 3 → ℝ)
    (hf1 : Differentiable ℝ f) (hf2 : Differentiable ℝ (deriv f)) (x v t : ℝ) :
    iteratedDeriv 2 (fun s ↦ f (x - v * s)) t = (v ^ 2) • iteratedDeriv 2 f (x - v * t) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
  have hfn : deriv (fun s ↦ f (x - v * s)) = fun s ↦ (-v) • deriv f (x - v * s) := by
    funext s
    exact deriv_comp_const_sub_mul f hf1 x v s
  have hdiff : Differentiable ℝ (fun s ↦ deriv f (x - v * s)) :=
    hf2.comp (differentiable_const x |>.sub (differentiable_id.const_mul v))
  have hsmul : deriv (fun s ↦ (-v) • deriv f (x - v * s)) t =
      (-v) • deriv (fun s ↦ deriv f (x - v * s)) t :=
    ((hdiff t).hasDerivAt.const_smul (-v)).deriv
  rw [hfn, hsmul, deriv_comp_const_sub_mul (deriv f) hf2 x v t, smul_smul]
  ring_nf

/-- A $C^2$ profile $\mathbf{n}_0$ yields a traveling-wave solution
$\mathbf{n}(x, t) = \mathbf{n}_0(x - vt)$ of the easy-axis $(1+1)$D nonlinear $\sigma$-model PDE
if and only if $\mathbf{n}_0$ solves the traveling-wave ODE. -/
theorem satisfiesSigmaModelEasyAxis_travelingWave_iff (h lam v : ℝ) (n₀ : ℝ → Fin 3 → ℝ)
    (hf1 : Differentiable ℝ n₀) (hf2 : Differentiable ℝ (deriv n₀)) :
    SatisfiesSigmaModelEasyAxis h lam (travelingWave v n₀) ↔
      SatisfiesTravelingWaveODE h lam v n₀ := by
  have hid : ∀ xi : ℝ,
      let n' := deriv n₀ xi
      let n'' := iteratedDeriv 2 n₀ xi
      (v ^ 2) • n'' + (2 * h) • (e₃ ⨯₃ ((-v) • n')) -
          effectiveFieldEasyAxis h lam (n₀ xi) n' n'' =
        -((1 - v ^ 2) • n'' + (2 * h * v) • (e₃ ⨯₃ n') -
          (2 * lam) • (e₂ ⨯₃ n') + ((1 - h ^ 2) * n₀ xi 2) • e₃) := by
    intro xi
    simp only [effectiveFieldEasyAxis, LinearMap.map_smul]
    ext i
    fin_cases i <;> simp <;> ring
  constructor
  · intro hpde xi
    have h0 := hpde xi 0
    simp only [travelingWave_apply, mul_zero, sub_zero,
      deriv_comp_const_sub_mul n₀ hf1 xi v 0,
      iteratedDeriv2_comp_const_sub_mul n₀ hf1 hf2 xi v 0] at h0
    rw [hid xi, map_neg, neg_eq_zero] at h0
    exact h0
  · intro hode x t
    simp only [travelingWave_apply,
      deriv_comp_const_sub_mul n₀ hf1 x v t,
      iteratedDeriv2_comp_const_sub_mul n₀ hf1 hf2 x v t,
      deriv_comp_sub_const n₀ hf1 (v * t) x,
      iteratedDeriv2_comp_sub_const n₀ hf1 hf2 (v * t) x]
    rw [hid (x - v * t), map_neg, neg_eq_zero]
    exact hode (x - v * t)

/-- Spherical parametrization
$\mathbf{n}(\Theta, \Phi) = (\sin\Theta\cos\Phi, \sin\Theta\sin\Phi, \cos\Theta)$
of the unit N\'eel vector. -/
noncomputable def sphericalNeel (theta phi : ℝ) : Fin 3 → ℝ :=
  ![Real.sin theta * Real.cos phi, Real.sin theta * Real.sin phi, Real.cos theta]

lemma sphericalNeel_def (theta phi : ℝ) :
    sphericalNeel theta phi =
      ![Real.sin theta * Real.cos phi, Real.sin theta * Real.sin phi, Real.cos theta] := by
  unfold sphericalNeel; rfl

@[simp] lemma sphericalNeel_apply_zero (theta phi : ℝ) :
    sphericalNeel theta phi 0 = Real.sin theta * Real.cos phi := by
  unfold sphericalNeel; rfl

@[simp] lemma sphericalNeel_apply_one (theta phi : ℝ) :
    sphericalNeel theta phi 1 = Real.sin theta * Real.sin phi := by
  unfold sphericalNeel; rfl

@[simp] lemma sphericalNeel_apply_two (theta phi : ℝ) :
    sphericalNeel theta phi 2 = Real.cos theta := by
  unfold sphericalNeel; rfl

/-- The spherical parametrization automatically lies on the unit sphere $S^2$. -/
theorem isUnitNeelVector_sphericalNeel (theta phi : ℝ) :
    IsUnitNeelVector (sphericalNeel theta phi) := by
  rw [isUnitNeelVector_iff_coords]
  simp only [sphericalNeel_apply_zero, sphericalNeel_apply_one, sphericalNeel_apply_two]
  calc
    (Real.sin theta * Real.cos phi) ^ 2 + (Real.sin theta * Real.sin phi) ^ 2 +
        Real.cos theta ^ 2
      = Real.sin theta ^ 2 * (Real.cos phi ^ 2 + Real.sin phi ^ 2) + Real.cos theta ^ 2 := by ring
    _ = Real.sin theta ^ 2 * 1 + Real.cos theta ^ 2 := by rw [Real.cos_sq_add_sin_sq]
    _ = 1 := by rw [mul_one, Real.sin_sq_add_cos_sq]

/-- Coupled traveling-wave ODE system for the spherical angles $(\Theta(\xi), \Phi(\xi))$
with DM interaction $\lambda$:
1. $(1-v^2)\Theta'' - [2hv\Phi' + (1-v^2)\Phi'^2 + 1 - h^2]\sin\Theta\cos\Theta
   + 2\lambda\sin^2\Theta\,\sin\Phi\,\Phi' = 0$,
2. $\sin\Theta(1-v^2)\Phi'' + 2\cos\Theta\,\Theta'[(1-v^2)\Phi' + hv]
   - 2\lambda\sin\Theta\,\Theta'\,\sin\Phi = 0$. -/
def SatisfiesSphericalTravelingSystem (h lam v : ℝ) (Theta Phi : ℝ → ℝ) : Prop :=
  ∀ xi : ℝ,
    let th := Theta xi
    let ph := Phi xi
    let th' := deriv Theta xi
    let th'' := iteratedDeriv 2 Theta xi
    let ph' := deriv Phi xi
    let ph'' := iteratedDeriv 2 Phi xi
    (1 - v ^ 2) * th'' -
        (2 * h * v * ph' + (1 - v ^ 2) * ph' ^ 2 + 1 - h ^ 2) * Real.sin th * Real.cos th +
        2 * lam * Real.sin th ^ 2 * Real.sin ph * ph' = 0 ∧
    Real.sin th * (1 - v ^ 2) * ph'' +
        2 * Real.cos th * th' * ((1 - v ^ 2) * ph' + h * v) -
        2 * lam * Real.sin th * th' * Real.sin ph = 0

lemma satisfiesSphericalTravelingSystem_def (h lam v : ℝ) (Theta Phi : ℝ → ℝ) :
    SatisfiesSphericalTravelingSystem h lam v Theta Phi ↔
      ∀ xi : ℝ,
        (1 - v ^ 2) * iteratedDeriv 2 Theta xi -
            (2 * h * v * deriv Phi xi + (1 - v ^ 2) * deriv Phi xi ^ 2 + 1 - h ^ 2) *
              Real.sin (Theta xi) * Real.cos (Theta xi) +
            2 * lam * Real.sin (Theta xi) ^ 2 * Real.sin (Phi xi) * deriv Phi xi = 0 ∧
        Real.sin (Theta xi) * (1 - v ^ 2) * iteratedDeriv 2 Phi xi +
            2 * Real.cos (Theta xi) * deriv Theta xi * ((1 - v ^ 2) * deriv Phi xi + h * v) -
            2 * lam * Real.sin (Theta xi) * deriv Theta xi * Real.sin (Phi xi) = 0 := by
  unfold SatisfiesSphericalTravelingSystem; rfl

private lemma differentiable_sphericalNeel (Theta Phi : ℝ → ℝ)
    (hTh : Differentiable ℝ Theta) (hPh : Differentiable ℝ Phi) :
    Differentiable ℝ (fun xi ↦ sphericalNeel (Theta xi) (Phi xi)) := by
  rw [differentiable_pi]
  intro i
  fin_cases i
  · exact (Real.differentiable_sin.comp hTh).mul (Real.differentiable_cos.comp hPh)
  · exact (Real.differentiable_sin.comp hTh).mul (Real.differentiable_sin.comp hPh)
  · exact Real.differentiable_cos.comp hTh

private lemma hasDerivAt_pi3 {f : ℝ → Fin 3 → ℝ} {v : Fin 3 → ℝ} {x : ℝ}
    (h0 : HasDerivAt (fun s ↦ f s 0) (v 0) x)
    (h1 : HasDerivAt (fun s ↦ f s 1) (v 1) x)
    (h2 : HasDerivAt (fun s ↦ f s 2) (v 2) x) :
    HasDerivAt f v x := by
  have hpi : ContinuousLinearMap.toSpanSingleton ℝ v =
      ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (v i) := by
    ext c
    simp
  rw [hasDerivAt_iff_hasFDerivAt, hpi, hasFDerivAt_pi]
  intro i
  fin_cases i
  · simpa [hasDerivAt_iff_hasFDerivAt] using h0
  · simpa [hasDerivAt_iff_hasFDerivAt] using h1
  · simpa [hasDerivAt_iff_hasFDerivAt] using h2

private lemma deriv_sphericalNeel (Theta Phi : ℝ → ℝ)
    (hTh : Differentiable ℝ Theta) (hPh : Differentiable ℝ Phi) (xi : ℝ) :
    deriv (fun s ↦ sphericalNeel (Theta s) (Phi s)) xi =
      ![Real.cos (Theta xi) * deriv Theta xi * Real.cos (Phi xi) -
          Real.sin (Theta xi) * Real.sin (Phi xi) * deriv Phi xi,
        Real.cos (Theta xi) * deriv Theta xi * Real.sin (Phi xi) +
          Real.sin (Theta xi) * Real.cos (Phi xi) * deriv Phi xi,
        -Real.sin (Theta xi) * deriv Theta xi] := by
  have hThAt := (hTh xi).hasDerivAt
  have hPhAt := (hPh xi).hasDerivAt
  have h0 : HasDerivAt (fun s ↦ sphericalNeel (Theta s) (Phi s) 0)
      (Real.cos (Theta xi) * deriv Theta xi * Real.cos (Phi xi) -
        Real.sin (Theta xi) * Real.sin (Phi xi) * deriv Phi xi) xi :=
    (((Real.hasDerivAt_sin (Theta xi) |>.comp xi hThAt).mul
      (Real.hasDerivAt_cos (Phi xi) |>.comp xi hPhAt)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp [sphericalNeel_apply_zero])).congr_deriv
      (by simp; ring)
  have h1 : HasDerivAt (fun s ↦ sphericalNeel (Theta s) (Phi s) 1)
      (Real.cos (Theta xi) * deriv Theta xi * Real.sin (Phi xi) +
        Real.sin (Theta xi) * Real.cos (Phi xi) * deriv Phi xi) xi :=
    (((Real.hasDerivAt_sin (Theta xi) |>.comp xi hThAt).mul
      (Real.hasDerivAt_sin (Phi xi) |>.comp xi hPhAt)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp [sphericalNeel_apply_one])).congr_deriv
      (by simp; ring)
  have h2 : HasDerivAt (fun s ↦ sphericalNeel (Theta s) (Phi s) 2)
      (-Real.sin (Theta xi) * deriv Theta xi) xi :=
    (((Real.hasDerivAt_cos (Theta xi)).comp xi hThAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp [sphericalNeel_apply_two])).congr_deriv
      (by simp)
  exact (hasDerivAt_pi3 h0 h1 h2).deriv

private lemma differentiable_deriv_sphericalNeel (Theta Phi : ℝ → ℝ)
    (hTh1 : Differentiable ℝ Theta) (hTh2 : Differentiable ℝ (deriv Theta))
    (hPh1 : Differentiable ℝ Phi) (hPh2 : Differentiable ℝ (deriv Phi)) :
    Differentiable ℝ (deriv (fun s ↦ sphericalNeel (Theta s) (Phi s))) := by
  have hfn : deriv (fun s ↦ sphericalNeel (Theta s) (Phi s)) = fun xi ↦
      ![Real.cos (Theta xi) * deriv Theta xi * Real.cos (Phi xi) -
          Real.sin (Theta xi) * Real.sin (Phi xi) * deriv Phi xi,
        Real.cos (Theta xi) * deriv Theta xi * Real.sin (Phi xi) +
          Real.sin (Theta xi) * Real.cos (Phi xi) * deriv Phi xi,
        -Real.sin (Theta xi) * deriv Theta xi] := by
    funext xi
    exact deriv_sphericalNeel Theta Phi hTh1 hPh1 xi
  rw [hfn, differentiable_pi]
  intro i
  fin_cases i
  · exact
      (((Real.differentiable_cos.comp hTh1).mul hTh2).mul (Real.differentiable_cos.comp hPh1)).sub
        (((Real.differentiable_sin.comp hTh1).mul (Real.differentiable_sin.comp hPh1)).mul hPh2)
  · exact
      (((Real.differentiable_cos.comp hTh1).mul hTh2).mul (Real.differentiable_sin.comp hPh1)).add
        (((Real.differentiable_sin.comp hTh1).mul (Real.differentiable_cos.comp hPh1)).mul hPh2)
  · exact (Real.differentiable_sin.comp hTh1).neg.mul hTh2

private lemma iteratedDeriv2_sphericalNeel (Theta Phi : ℝ → ℝ)
    (hTh1 : Differentiable ℝ Theta) (hTh2 : Differentiable ℝ (deriv Theta))
    (hPh1 : Differentiable ℝ Phi) (hPh2 : Differentiable ℝ (deriv Phi)) (xi : ℝ) :
    iteratedDeriv 2 (fun s ↦ sphericalNeel (Theta s) (Phi s)) xi =
      ![(-Real.sin (Theta xi) * deriv Theta xi ^ 2 +
            Real.cos (Theta xi) * iteratedDeriv 2 Theta xi) * Real.cos (Phi xi) -
          2 * Real.cos (Theta xi) * deriv Theta xi * Real.sin (Phi xi) * deriv Phi xi -
          Real.sin (Theta xi) * Real.cos (Phi xi) * deriv Phi xi ^ 2 -
          Real.sin (Theta xi) * Real.sin (Phi xi) * iteratedDeriv 2 Phi xi,
        (-Real.sin (Theta xi) * deriv Theta xi ^ 2 +
            Real.cos (Theta xi) * iteratedDeriv 2 Theta xi) * Real.sin (Phi xi) +
          2 * Real.cos (Theta xi) * deriv Theta xi * Real.cos (Phi xi) * deriv Phi xi -
          Real.sin (Theta xi) * Real.sin (Phi xi) * deriv Phi xi ^ 2 +
          Real.sin (Theta xi) * Real.cos (Phi xi) * iteratedDeriv 2 Phi xi,
        -Real.cos (Theta xi) * deriv Theta xi ^ 2 -
          Real.sin (Theta xi) * iteratedDeriv 2 Theta xi] := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hfn : deriv (fun s ↦ sphericalNeel (Theta s) (Phi s)) = fun s ↦
      ![Real.cos (Theta s) * deriv Theta s * Real.cos (Phi s) -
          Real.sin (Theta s) * Real.sin (Phi s) * deriv Phi s,
        Real.cos (Theta s) * deriv Theta s * Real.sin (Phi s) +
          Real.sin (Theta s) * Real.cos (Phi s) * deriv Phi s,
        -Real.sin (Theta s) * deriv Theta s] := by
    funext s
    exact deriv_sphericalNeel Theta Phi hTh1 hPh1 s
  rw [hfn]
  have hThAt := (hTh1 xi).hasDerivAt
  have hTh'At := (hTh2 xi).hasDerivAt
  have hPhAt := (hPh1 xi).hasDerivAt
  have hPh'At := (hPh2 xi).hasDerivAt
  have hTh2Eq : deriv (deriv Theta) xi = iteratedDeriv 2 Theta xi := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hPh2Eq : deriv (deriv Phi) xi = iteratedDeriv 2 Phi xi := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h0 : HasDerivAt
      (fun s ↦
        (![Real.cos (Theta s) * deriv Theta s * Real.cos (Phi s) -
              Real.sin (Theta s) * Real.sin (Phi s) * deriv Phi s,
            Real.cos (Theta s) * deriv Theta s * Real.sin (Phi s) +
              Real.sin (Theta s) * Real.cos (Phi s) * deriv Phi s,
            -Real.sin (Theta s) * deriv Theta s] : Fin 3 → ℝ) 0)
      ((-Real.sin (Theta xi) * deriv Theta xi ^ 2 +
            Real.cos (Theta xi) * iteratedDeriv 2 Theta xi) * Real.cos (Phi xi) -
          2 * Real.cos (Theta xi) * deriv Theta xi * Real.sin (Phi xi) * deriv Phi xi -
          Real.sin (Theta xi) * Real.cos (Phi xi) * deriv Phi xi ^ 2 -
          Real.sin (Theta xi) * Real.sin (Phi xi) * iteratedDeriv 2 Phi xi) xi :=
    (((((Real.hasDerivAt_cos (Theta xi) |>.comp xi hThAt).mul hTh'At).mul
        (Real.hasDerivAt_cos (Phi xi) |>.comp xi hPhAt)).sub
      (((Real.hasDerivAt_sin (Theta xi) |>.comp xi hThAt).mul
        (Real.hasDerivAt_sin (Phi xi) |>.comp xi hPhAt)).mul hPh'At)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp)).congr_deriv
      (by simp [hTh2Eq, hPh2Eq]; ring)
  have h1 : HasDerivAt
      (fun s ↦
        (![Real.cos (Theta s) * deriv Theta s * Real.cos (Phi s) -
              Real.sin (Theta s) * Real.sin (Phi s) * deriv Phi s,
            Real.cos (Theta s) * deriv Theta s * Real.sin (Phi s) +
              Real.sin (Theta s) * Real.cos (Phi s) * deriv Phi s,
            -Real.sin (Theta s) * deriv Theta s] : Fin 3 → ℝ) 1)
      ((-Real.sin (Theta xi) * deriv Theta xi ^ 2 +
            Real.cos (Theta xi) * iteratedDeriv 2 Theta xi) * Real.sin (Phi xi) +
          2 * Real.cos (Theta xi) * deriv Theta xi * Real.cos (Phi xi) * deriv Phi xi -
          Real.sin (Theta xi) * Real.sin (Phi xi) * deriv Phi xi ^ 2 +
          Real.sin (Theta xi) * Real.cos (Phi xi) * iteratedDeriv 2 Phi xi) xi :=
    (((((Real.hasDerivAt_cos (Theta xi) |>.comp xi hThAt).mul hTh'At).mul
        (Real.hasDerivAt_sin (Phi xi) |>.comp xi hPhAt)).add
      (((Real.hasDerivAt_sin (Theta xi) |>.comp xi hThAt).mul
        (Real.hasDerivAt_cos (Phi xi) |>.comp xi hPhAt)).mul hPh'At)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp)).congr_deriv
      (by simp [hTh2Eq, hPh2Eq]; ring)
  have h2 : HasDerivAt
      (fun s ↦
        (![Real.cos (Theta s) * deriv Theta s * Real.cos (Phi s) -
              Real.sin (Theta s) * Real.sin (Phi s) * deriv Phi s,
            Real.cos (Theta s) * deriv Theta s * Real.sin (Phi s) +
              Real.sin (Theta s) * Real.cos (Phi s) * deriv Phi s,
            -Real.sin (Theta s) * deriv Theta s] : Fin 3 → ℝ) 2)
      (-Real.cos (Theta xi) * deriv Theta xi ^ 2 -
        Real.sin (Theta xi) * iteratedDeriv 2 Theta xi) xi :=
    ((((Real.hasDerivAt_sin (Theta xi) |>.comp xi hThAt).neg).mul hTh'At).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp)).congr_deriv
      (by simp [hTh2Eq]; ring)
  exact (hasDerivAt_pi3 h0 h1 h2).deriv

/-- Pointwise cross-product decomposition in the right-handed spherical frame
$(\mathbf{e}_\Theta, \mathbf{e}_\Phi)$: for
$\mathbf{n}(\xi) = \text{sphericalNeel}(\Theta(\xi), \Phi(\xi))$, the vector LHS of the
traveling-wave ODE equals $A_\Theta\,\mathbf{e}_\Phi - A_\Phi\,\mathbf{e}_\Theta$, where
$A_\Theta, A_\Phi$ are the two scalar equations in `SatisfiesSphericalTravelingSystem`. -/
theorem travelingWaveLHS_sphericalNeel (h lam v : ℝ) (Theta Phi : ℝ → ℝ)
    (hTh1 : Differentiable ℝ Theta) (hTh2 : Differentiable ℝ (deriv Theta))
    (hPh1 : Differentiable ℝ Phi) (hPh2 : Differentiable ℝ (deriv Phi)) (xi : ℝ) :
    let n₀ := fun s ↦ sphericalNeel (Theta s) (Phi s)
    let th := Theta xi
    let ph := Phi xi
    let th' := deriv Theta xi
    let th'' := iteratedDeriv 2 Theta xi
    let ph' := deriv Phi xi
    let ph'' := iteratedDeriv 2 Phi xi
    let aTh := (1 - v ^ 2) * th'' -
        (2 * h * v * ph' + (1 - v ^ 2) * ph' ^ 2 + 1 - h ^ 2) * Real.sin th * Real.cos th +
        2 * lam * Real.sin th ^ 2 * Real.sin ph * ph'
    let aPh := Real.sin th * (1 - v ^ 2) * ph'' +
        2 * Real.cos th * th' * ((1 - v ^ 2) * ph' + h * v) -
        2 * lam * Real.sin th * th' * Real.sin ph
    n₀ xi ⨯₃
      ((1 - v ^ 2) • iteratedDeriv 2 n₀ xi + (2 * h * v) • (e₃ ⨯₃ deriv n₀ xi) -
        (2 * lam) • (e₂ ⨯₃ deriv n₀ xi) + ((1 - h ^ 2) * n₀ xi 2) • e₃) =
      ![-aTh * Real.sin ph - aPh * Real.cos th * Real.cos ph,
        aTh * Real.cos ph - aPh * Real.cos th * Real.sin ph,
        aPh * Real.sin th] := by
  dsimp only
  rw [deriv_sphericalNeel Theta Phi hTh1 hPh1 xi,
    iteratedDeriv2_sphericalNeel Theta Phi hTh1 hTh2 hPh1 hPh2 xi]
  have hc2 := Real.cos_sq' (Theta xi)
  have hp2 := Real.cos_sq' (Phi xi)
  apply Matrix.vec3_eq
  · simp only [sphericalNeel_apply_one, sphericalNeel_apply_two,
      e₂_apply_zero, e₂_apply_one, e₂_apply_two, e₃_apply_zero, e₃_apply_one, e₃_apply_two,
      cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring_nf
    rw [hc2]
    ring
  · simp only [sphericalNeel_apply_zero, sphericalNeel_apply_two,
      e₂_apply_zero, e₂_apply_one, e₂_apply_two, e₃_apply_zero, e₃_apply_one, e₃_apply_two,
      cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring_nf
    rw [hc2, hp2]
    ring
  · simp only [sphericalNeel_apply_zero, sphericalNeel_apply_one, sphericalNeel_apply_two,
      e₂_apply_zero, e₂_apply_one, e₂_apply_two, e₃_apply_zero, e₃_apply_one, e₃_apply_two,
      cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring_nf
    rw [hp2]
    ring

/-- For $C^2$ spherical angle functions $(\Theta, \Phi)$, the spherical parametrization
$\mathbf{n}_0(\xi) = (\sin\Theta(\xi)\cos\Phi(\xi), \sin\Theta(\xi)\sin\Phi(\xi), \cos\Theta(\xi))$
satisfies the vector traveling-wave ODE if and only if $(\Theta, \Phi)$ satisfies the coupled
spherical ODE system. -/
theorem satisfiesTravelingWaveODE_sphericalNeel_iff (h lam v : ℝ) (Theta Phi : ℝ → ℝ)
    (hTh1 : Differentiable ℝ Theta) (hTh2 : Differentiable ℝ (deriv Theta))
    (hPh1 : Differentiable ℝ Phi) (hPh2 : Differentiable ℝ (deriv Phi)) :
    SatisfiesTravelingWaveODE h lam v (fun xi ↦ sphericalNeel (Theta xi) (Phi xi)) ↔
      SatisfiesSphericalTravelingSystem h lam v Theta Phi := by
  refine forall_congr' fun xi ↦ ?_
  dsimp only
  rw [travelingWaveLHS_sphericalNeel h lam v Theta Phi hTh1 hTh2 hPh1 hPh2 xi]
  set th := Theta xi
  set ph := Phi xi
  set aTh := (1 - v ^ 2) * iteratedDeriv 2 Theta xi -
      (2 * h * v * deriv Phi xi + (1 - v ^ 2) * deriv Phi xi ^ 2 + 1 - h ^ 2) *
        Real.sin th * Real.cos th +
      2 * lam * Real.sin th ^ 2 * Real.sin ph * deriv Phi xi
  set aPh := Real.sin th * (1 - v ^ 2) * iteratedDeriv 2 Phi xi +
      2 * Real.cos th * deriv Theta xi * ((1 - v ^ 2) * deriv Phi xi + h * v) -
      2 * lam * Real.sin th * deriv Theta xi * Real.sin ph
  constructor
  · intro hvec
    have h0 : -aTh * Real.sin ph - aPh * Real.cos th * Real.cos ph = 0 := congr_fun hvec 0
    have h1 : aTh * Real.cos ph - aPh * Real.cos th * Real.sin ph = 0 := congr_fun hvec 1
    have h2 : aPh * Real.sin th = 0 := congr_fun hvec 2
    have hsc : Real.sin th ^ 2 + Real.cos th ^ 2 = 1 := Real.sin_sq_add_cos_sq th
    have hscp : Real.sin ph ^ 2 + Real.cos ph ^ 2 = 1 := Real.sin_sq_add_cos_sq ph
    have haPh : aPh = 0 := by
      linear_combination
        (-Real.cos th * Real.cos ph) * h0 + (-Real.cos th * Real.sin ph) * h1 +
          Real.sin th * h2 + (-aPh * Real.cos th ^ 2) * hscp + (-aPh) * hsc
    have haTh : aTh = 0 := by
      linear_combination
        (-Real.sin ph) * h0 + Real.cos ph * h1 + (-aTh) * hscp
    exact ⟨haTh, haPh⟩
  · rintro ⟨haTh, haPh⟩
    ext i
    fin_cases i <;> simp [haTh, haPh]

end

end Papers.arxiv_2503_12426
