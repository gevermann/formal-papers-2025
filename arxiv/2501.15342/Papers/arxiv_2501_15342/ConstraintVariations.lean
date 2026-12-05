module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinh Nguyen, Keith Promislow, Brian Wetton,
   "Quasisteady patterns in interfaces: Folding and Faceting", arXiv:2501.15342v1,
   https://arxiv.org/abs/2501.15342v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15342.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Closure-Constraint Variations, Self-Adjoint Hessians, and Circle Checks

First and second intrinsic variations of the curve-closure map $\mathcal{C}(\kappa, g)$, Circle
Sobolev regularity of the constraint gradients $\Psi_1, \Psi_2, \Psi_3$, self-adjointness of the
repaired constraint Hessians $[\nabla_{\mathrm{I}}^2 \mathcal{C}]_{1,2,3}$, and closed-circle
consistency checks in Sections 3.1–3.2 of `arXiv:2501.15342v1` (*Quasisteady patterns in
interfaces: Folding and Faceting* by Vinh Nguyen, Keith Promislow, and Brian Wetton), formalized
under standard Lean axioms.

## Main declarations

- `constraintGradVec`, `constraintGrad₁`, `constraintGrad₂`, `constraintGrad₃`,
  `IsOrthogonalToConstraintGrads`, `admissibleTangentSpace`, `memCircleSobolevPos_constraintGrad`:
  closure-constraint first-variation vectors $\Psi_1, \Psi_2, \Psi_3$, tangent space
  $\mathcal{A}'(\kappa, g)$, and $H^3(\mathbb{S}) \times H^2(\mathbb{S})$ regularity.
- `MemCircleSobolevPos.inv_two`, `MemCircleSobolevPos.div_two`,
  `MemCircleSobolevPos.antideriv_three`, `memCircleSobolevPos_angleFrame_reconstructedAngle`:
  reciprocal, quotient, antiderivative, and trigonometric-frame closure on Circle Sobolev spaces.
- `surfaceGradVar₁`, `surfaceGradVar₂`, `quadPerturb`, `hasDerivAt_surfaceGrad_param`,
  `hasDerivAt_deriv_surfaceGrad_param`, `hasDerivAt_reconstructedAngle_quadPerturb`,
  `hasDerivAt_deriv_reconstructedAngle_quadPerturb`: metric surface-gradient and tangent-angle
  perturbation expansions.
- `constraintHessianVec`, `constraintHessian₃`, `surfacePairInner_constraintHessianVec_symm`,
  `surfacePairInner_constraintHessian₃_symm`, `hasDerivAt_closureConstraint_fst`,
  `hasDerivAt_closureConstraint_snd`, `hasDerivAt_deriv_closureConstraint_fst`,
  `hasDerivAt_deriv_closureConstraint_snd`, `hasDerivAt_closureConstraint_contDiff`: self-adjoint
  constraint Hessians and first/second closure-constraint variations.
- `paperTheta₂`, `circleScaleCurv`, `circleScaleSpeed`, `admissibleClosedPair_circleScale`,
  `paperTheta₂_circleScale_ne_deriv_deriv`, `paperConstraintHessianVec`, `paperConstraintHessian₃`,
  `constraintHessian_circleScale_errata`: scaled-circle evaluations comparing the repaired and
  printed second-order formulas.

## Source correspondence

Sections 3.1–3.2 of `arXiv:2501.15342v1` (`IA.tex:320-528`): `\eqref{e:path}`, `\eqref{e:C-Taylor}`,
`\eqref{e:AbsC2}`, `\eqref{e:dsig_exp}`, `\eqref{e:nab_exp2}`, `\eqref{e:D_def}`,
`\eqref{e:theta-exp}`, `\eqref{e:FC1a}`, `\eqref{e:FC2a}`, `\eqref{e:Psi1}`, `\eqref{e:Psi2}`,
`\eqref{e:FC1}`, `\eqref{e:cC-Hessian}`, `\eqref{e:Psi3}`, `\eqref{e:SC1}`, `\eqref{e:SC2}`, and
`\eqref{e:cC-Hessian3}`.

## Formalization Notes

In `arXiv:2501.15342v1` (`IA.tex:409, 428-429`, `\eqref{e:theta-exp}`), the $\delta^2/2$ term of
$\theta(\delta)$ omits a factor of $2$ on $-\frac{g_1}{g}\nabla_s \theta_1$, leaving
$-2 g_1^2\frac{\kappa}{g^2} + \frac{g_1\kappa_1}{g}$ instead of $+2\frac{g_1\kappa_1}{g}$
(`paperTheta₂_circleScale_ne_deriv_deriv`). Similarly, `\eqref{e:FC2a}`, `\eqref{e:cC-Hessian}`,
and `\eqref{e:cC-Hessian3}` (`IA.tex:439, 446, 478-501, 511, 522-527`) omit cross-term factors of
$2$ and reverse the sign of `\eqref{e:AbsC2}`, evaluated on the scaled-circle family in
`constraintHessian_circleScale_errata`.
-/

@[expose] public section

namespace Papers.arxiv_2501_15342

open EuclideanGeometry Filter Function MeasureTheory Set TauCeti TauCeti.CircleSobolev
open scoped ContDiff RealInnerProductSpace Topology

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "PairFn" => (ℝ → ℝ) × (ℝ → ℝ)
local notation "rAng" => reconstructedAngle
local notation "sAnti" => surfaceAntideriv (E := ℝ)
local notation "sAdj" => surfaceAntiderivAdj (E := ℝ)
local notation "pIn" => surfacePairInner
local notation "Sob" => MemCircleSobolevPos
local notation "sGrad" => surfaceGrad
local notation "angT" => angleTangent
local notation "angN" => angleNormal
local notation "π" => Real.pi
local notation "iCongr" => intervalIntegral.integral_congr
local notation "iAdd" => intervalIntegral.integral_add
local notation "iSub" => intervalIntegral.integral_sub
local notation "iNeg" => intervalIntegral.integral_neg
local notation "iCMul" => intervalIntegral.integral_const_mul
local notation "iConst" => intervalIntegral.integral_const
local notation "iFTC" => intervalIntegral.integral_eq_sub_of_hasDerivAt
local notation "hDA_θ" => hasDerivAt_reconstructedAngle
local notation "hDA_D" => hasDerivAt_surfaceAntideriv (E := ℝ)
local notation "hDA_Da" => hasDerivAt_surfaceAntiderivAdj (E := ℝ)
local notation "pIn_comm" => surfacePairInner_comm
local notation "cC_zero" => closureConstraint_eq_zero_iff

private abbrev CPair (U : PairFn) : Prop := Continuous U.1 ∧ Continuous U.2
private noncomputable abbrev proj2 (j : Fin 2) : E2 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ ↦ ℝ) j
private noncomputable abbrev dτ (θ : ℝ) (j : Fin 2) : ℝ := deriv angT θ j
private noncomputable abbrev τc (θ : ℝ) (j : Fin 2) : ℝ := angT θ j
private lemma iint {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) : IntervalIntegrable f volume a b :=
  hf.intervalIntegrable a b
private lemma deriv_per {f : ℝ → ℝ} (hf : Periodic f 1) : Periodic (deriv f) 1 := fun s ↦ by
  rw [← deriv_comp_add_const f 1 s, funext hf]
private lemma diff1 {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) : Differentiable ℝ f :=
  hf.differentiable one_ne_zero
private lemma eval_fin2_int (f : ℝ → E2) (hf : Continuous f) (a b : ℝ) (j : Fin 2) :
    (∫ s in a..b, f s) j = ∫ s in a..b, f s j :=
  ((proj2 j).intervalIntegral_comp_comm (hf.intervalIntegrable a b)).symm
private lemma hdτ0 (θ : ℝ) (j : Fin 2) : HasDerivAt (τc · j) (dτ θ j) θ := by
  rw [dτ, deriv_angleTangent]
  exact (proj2 j).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_angleTangent θ)
private lemma hddτ0 (θ : ℝ) (j : Fin 2) : HasDerivAt (dτ · j) (-τc θ j) θ := by
  rw [show (dτ · j) = fun x ↦ -angN x j from funext fun _ ↦ by rw [dτ, deriv_angleTangent]; rfl]
  exact ((proj2 j).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_angleNormal θ)).neg
private lemma hdτc {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (j : Fin 2) :
    HasDerivAt (fun t ↦ τc (f t) j) (dτ (f x) j * f') x := (hdτ0 (f x) j).comp x hf
private lemma hddτc {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (j : Fin 2) :
    HasDerivAt (fun t ↦ dτ (f t) j) (-τc (f x) j * f') x := (hddτ0 (f x) j).comp x hf
@[fun_prop] private lemma cont_τ_comp {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) (j : Fin 2) : Continuous (fun x ↦ (angT (f x) j : ℝ)) :=
  ((proj2 j).continuous.comp (contDiff_angleTangent (n := 0)).continuous).comp hf
@[fun_prop] private lemma cont_dτ_comp {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) (j : Fin 2) : Continuous (fun x ↦ (deriv angT (f x) j : ℝ)) :=
  (continuous_iff_continuousAt.mpr fun θ ↦ (hddτ0 θ j).continuousAt).comp hf
@[fun_prop] private lemma cont_θ_comp {X : Type*} [TopologicalSpace X] {κ g : ℝ → ℝ} {a : X → ℝ}
    (hκ : Continuous κ) (hg : Continuous g) (ha : Continuous a) :
    Continuous (fun x ↦ rAng κ g (a x)) :=
  (continuous_iff_continuousAt.mpr fun s ↦ (hDA_θ hκ hg s).continuousAt).comp ha
private lemma cont_θ {κ g : ℝ → ℝ} (hκ : Continuous κ) (hg : Continuous g) :
    Continuous (rAng κ g) := cont_θ_comp hκ hg continuous_id
@[fun_prop] private lemma cont_D_comp {X : Type*} [TopologicalSpace X] {g f : ℝ → ℝ} {a : X → ℝ}
    (hg : Continuous g) (hf : Continuous f) (ha : Continuous a) :
    Continuous (fun x ↦ sAnti g f (a x)) :=
  (continuous_iff_continuousAt.mpr fun s ↦ (hDA_D hg hf s).continuousAt).comp ha
@[fun_prop] private lemma cont_Dadj_comp {X : Type*} [TopologicalSpace X] {g f : ℝ → ℝ}
    {a : X → ℝ} (hg : Continuous g) (hf : Continuous f) (ha : Continuous a) :
    Continuous (fun x ↦ sAdj g f (a x)) :=
  (continuous_iff_continuousAt.mpr fun s ↦ (hDA_Da hg hf s).continuousAt).comp ha
private lemma cd1_sob2 {f : ℝ → ℝ} (hf : Sob 2 f) : ContDiff ℝ 1 f :=
  MemCircleSobolevPos.contDiff_of_nat (s := 1) (by norm_num) 1 (by norm_num; exact hf)
private lemma sob2_of_3 {f : ℝ → ℝ} (hf : Sob 3 f) : Sob 2 f :=
  hf.mono (s := 2) (by norm_num) (by norm_num)
private lemma hd_aff (c m δ : ℝ) : HasDerivAt (fun τ ↦ c + τ * m) m δ := by
  simpa using ((hasDerivAt_id δ).mul_const m).const_add c
private lemma iDDa {g φ ψ : ℝ → ℝ} (hg : Continuous g) (hφ : Continuous φ) (hψ : Continuous ψ) :
    (∫ s in (0 : ℝ)..1, (sAnti g φ s * ψ s - φ s * sAdj g ψ s) * g s) = 0 := by
  have h := surfaceInner_surfaceAntideriv_eq hg hφ hψ; simp only [surfaceInner_def] at h
  linarith [(iCongr fun s _ ↦ show (sAnti g φ s * ψ s - φ s * sAdj g ψ s) * g s =
    sAnti g φ s * ψ s * g s - φ s * sAdj g ψ s * g s by ring).trans
      (iSub (iint (by fun_prop) 0 1) (iint (by fun_prop) 0 1))]
private lemma ieqS {F G H₁ : ℝ → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hpt : ∀ s, F s - G s = H₁ s) (hz₁ : (∫ s in (0 : ℝ)..1, H₁ s) = 0) :
    (∫ s in (0 : ℝ)..1, F s) = ∫ s in (0 : ℝ)..1, G s := by
  linarith [(iCongr fun s _ ↦ hpt s).trans hz₁, iSub (iint hF 0 1) (iint hG 0 1)]

/-! ### 1. Constraint first-variation vectors and Circle Sobolev regularity -/

/-- Constraint first-variation vector $\Psi_{j+1}(\kappa, g)$ ($j \in \{0, 1\}$). -/
noncomputable def constraintGradVec (κ g : ℝ → ℝ) (j : Fin 2) : PairFn :=
  (fun s ↦ sAdj g (fun u ↦ (deriv angT (rAng κ g u) j : ℝ)) s,
   fun s ↦ (κ s / g s) * sAdj g (fun u ↦ (deriv angT (rAng κ g u) j : ℝ)) s +
      (angT (rAng κ g s) j : ℝ) / g s)
lemma constraintGradVec_def (κ g : ℝ → ℝ) (j : Fin 2) : constraintGradVec κ g j =
    (fun s ↦ sAdj g (fun u ↦ (deriv angT (rAng κ g u) j : ℝ)) s,
     fun s ↦ (κ s / g s) * sAdj g (fun u ↦ (deriv angT (rAng κ g u) j : ℝ)) s +
        (angT (rAng κ g s) j : ℝ) / g s) := rfl
@[simp, grind =] lemma constraintGradVec_fst_apply (κ g : ℝ → ℝ) (j : Fin 2) (s : ℝ) :
    (constraintGradVec κ g j).1 s = sAdj g (fun u ↦ (deriv angT (rAng κ g u) j : ℝ)) s := rfl
@[simp, grind =] lemma constraintGradVec_snd_apply (κ g : ℝ → ℝ) (j : Fin 2) (s : ℝ) :
    (constraintGradVec κ g j).2 s = (κ s / g s) *
      sAdj g (fun u ↦ (deriv angT (rAng κ g u) j : ℝ)) s + (angT (rAng κ g s) j : ℝ) / g s := rfl
/-- First closure-constraint gradient vector $\Psi_1(\kappa, g)$. -/
noncomputable abbrev constraintGrad₁ (κ g : ℝ → ℝ) : PairFn := constraintGradVec κ g 0
lemma constraintGrad₁_def (κ g : ℝ → ℝ) : constraintGrad₁ κ g = constraintGradVec κ g 0 := rfl
/-- Second closure-constraint gradient vector $\Psi_2(\kappa, g)$. -/
noncomputable abbrev constraintGrad₂ (κ g : ℝ → ℝ) : PairFn := constraintGradVec κ g 1
lemma constraintGrad₂_def (κ g : ℝ → ℝ) : constraintGrad₂ κ g = constraintGradVec κ g 1 := rfl
/-- Third closure-constraint gradient vector $\Psi_3(\kappa, g) = (1, \kappa / g)$. -/
noncomputable def constraintGrad₃ (κ g : ℝ → ℝ) : PairFn := (fun _ ↦ 1, fun s ↦ κ s / g s)
@[simp, grind =] lemma constraintGrad₃_fst_apply (κ g : ℝ → ℝ) (s : ℝ) :
    (constraintGrad₃ κ g).1 s = 1 := rfl
@[simp, grind =] lemma constraintGrad₃_snd_apply (κ g : ℝ → ℝ) (s : ℝ) :
    (constraintGrad₃ κ g).2 s = κ s / g s := rfl
local notation "cGV" => constraintGradVec
local notation "cG₁" => constraintGrad₁
local notation "cG₂" => constraintGrad₂
local notation "cG₃" => constraintGrad₃
/-- Continuity of both components of `constraintGradVec` for continuous $\kappa, g$ with
nowhere-vanishing $g$. -/
theorem continuous_constraintGradVec {κ g : ℝ → ℝ} (hκ : Continuous κ) (hg : Continuous g)
    (hg_ne : ∀ s, g s ≠ 0) (j : Fin 2) :
    Continuous (cGV κ g j).1 ∧ Continuous (cGV κ g j).2 :=
  ⟨by dsimp only [constraintGradVec]; fun_prop,
   by dsimp only [constraintGradVec]; fun_prop (disch := intro s; exact hg_ne s)⟩
/-- Orthogonality of $U_1$ to $\Psi_1, \Psi_2, \Psi_3$ in $L^2(\mathbb{S}, \mathrm{d}\sigma)$. -/
def IsOrthogonalToConstraintGrads (κ g : ℝ → ℝ) (U₁ : PairFn) : Prop :=
  pIn g U₁ (cG₁ κ g) = 0 ∧ pIn g U₁ (cG₂ κ g) = 0 ∧ pIn g U₁ (cG₃ κ g) = 0
/-- Admissible tangent space $\mathcal{A}'(\kappa, g)$. -/
def admissibleTangentSpace (κ g : ℝ → ℝ) : Set PairFn :=
  {U₁ | Sob 2 U₁.1 ∧ Sob 2 U₁.2 ∧ IsOrthogonalToConstraintGrads κ g U₁}
@[simp, grind =] lemma mem_admissibleTangentSpace_iff (κ g : ℝ → ℝ) (U₁ : PairFn) :
    U₁ ∈ admissibleTangentSpace κ g ↔
      Sob 2 U₁.1 ∧ Sob 2 U₁.2 ∧ IsOrthogonalToConstraintGrads κ g U₁ := Iff.rfl

private lemma sob1_cd1 {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hp : Periodic f 1) : Sob 1 f := by
  have hpC : Periodic (fun x ↦ (f x : ℂ)) 1 := fun x ↦ congrArg _ (hp x)
  have hdpC : Periodic (fun x ↦ ((deriv f x : ℝ) : ℂ)) 1 :=
    fun x ↦ congrArg Complex.ofReal (deriv_per hp x)
  obtain ⟨u, hu, -⟩ := exists_toContinuousMap_eq_and_derivative_eq (1 : ℝ)
    ⟨hpC.lift, continuous_coinduced_dom.mpr (Complex.continuous_ofReal.comp hf.continuous)⟩
    ⟨hdpC.lift, continuous_coinduced_dom.mpr
      (Complex.continuous_ofReal.comp (hf.continuous_deriv le_rfl))⟩ fun x ↦ by
      change HasDerivAt (fun y : ℝ ↦ hpC.lift y) (hdpC.lift x) x
      simp_rw [hpC.lift_coe, hdpC.lift_coe]
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (diff1 hf x).hasDerivAt
  exact ⟨by norm_num, u, fun x ↦ (DFunLike.congr_fun hu (x : UnitAddCircle)).trans (hpC.lift_coe x)⟩
private lemma sob_add1 (s : ℝ) {f : ℝ → ℝ} (hs : 1 / 2 < s) :
    Sob (s + 1) f ↔ Differentiable ℝ f ∧ Sob s f ∧ Sob s (deriv f) :=
  memCircleSobolevPos_add_one_iff hs
private lemma sob2_cd2 {f : ℝ → ℝ} (hf : ContDiff ℝ (1 + 1) f) (hp : Periodic f 1) : Sob 2 f := by
  have h1 : ContDiff ℝ 1 f := hf.of_le (by norm_num); have hs := (sob_add1 1 (by norm_num)).mpr
    ⟨diff1 h1, sob1_cd1 h1 hp, sob1_cd1 hf.deriv' (deriv_per hp)⟩; norm_num at hs; exact hs
private lemma sob3_d2 {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hp : Periodic f 1)
    (hd : Sob 2 (deriv f)) : Sob 3 f := by
  have h2 := (sob_add1 1 (by norm_num)).mpr
    ⟨diff1 hf, sob1_cd1 hf hp, hd.mono (s := 1) (by norm_num) (by norm_num)⟩
  have h3 := (sob_add1 2 (by norm_num)).mpr ⟨diff1 hf, by norm_num at h2; exact h2, hd⟩
  norm_num at h3; exact h3

/-- Reciprocal closure of $H^2(\mathbb{S})$ for nowhere-vanishing functions. -/
theorem MemCircleSobolevPos.inv_two {g : ℝ → ℝ} (hg : Sob 2 g) (hg_ne : ∀ s, g s ≠ 0) :
    Sob 2 (fun s ↦ (g s)⁻¹) := by
  have hcd := (cd1_sob2 hg).inv hg_ne
  have h1 := sob1_cd1 hcd fun s ↦ congrArg Inv.inv (hg.periodic s)
  obtain ⟨hgd, -, hdg⟩ := (sob_add1 1 (by norm_num)).mp (by norm_num; exact hg)
  have hdinv : deriv (fun s ↦ (g s)⁻¹) = fun s ↦ -(deriv g s * ((g s)⁻¹ * (g s)⁻¹)) :=
    funext fun s ↦ by rw [((hgd s).hasDerivAt.fun_inv (hg_ne s)).deriv]; ring
  have h2 := (sob_add1 1 (by norm_num)).mpr ⟨diff1 hcd, h1, hdinv ▸ (hdg.mul (h1.mul h1)).neg⟩
  norm_num at h2; exact h2

/-- Quotient closure of $H^2(\mathbb{S})$ for nowhere-vanishing denominators. -/
theorem MemCircleSobolevPos.div_two {f g : ℝ → ℝ} (hf : Sob 2 f) (hg : Sob 2 g)
    (hg_ne : ∀ s, g s ≠ 0) : Sob 2 (fun s ↦ f s / g s) :=
  (funext fun s ↦ div_eq_mul_inv (f s) (g s)) ▸ hf.mul (hg.inv_two hg_ne)

/-- Zero-mean antiderivative map $H^2(\mathbb{S}) \to H^3(\mathbb{S})$. -/
theorem MemCircleSobolevPos.antideriv_three {f : ℝ → ℝ} (hf : Sob 2 f)
    (hmean : (∫ u in (0 : ℝ)..1, f u) = 0) : Sob 3 (fun s ↦ ∫ u in (0 : ℝ)..s, f u) := by
  let F s := ∫ u in (0 : ℝ)..s, f u
  have hhd (s : ℝ) : HasDerivAt F (f s) s :=
    (hf.continuous.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hdF : deriv F = f := funext fun s ↦ (hhd s).deriv
  have hper : Periodic F 1 := fun s ↦ by
    simpa [F, hmean] using hf.periodic.intervalIntegral_add_eq_add 0 s (iint hf.continuous)
  refine sob3_d2 ((contDiff_succ_iff_deriv (n := (0 : ℕ))).mpr ⟨fun s ↦ (hhd s).differentiableAt,
    by simp, contDiff_zero.mpr (by rw [hdF]; exact hf.continuous)⟩) hper (by rw [hdF]; exact hf)
local notation "a3" => MemCircleSobolevPos.antideriv_three

/-- Circle Sobolev regularity $H^3(\mathbb{S})$ of the reconstructed tangent and normal frames
$\tau(\theta(s)), n(\theta(s))$ and $H^2(\mathbb{S})$ of $\tau'(\theta(s))$ for
$(\kappa, g) \in \mathcal{A}$. -/
theorem memCircleSobolevPos_angleFrame_reconstructedAngle {κ g : ℝ → ℝ}
    (h : AdmissibleClosedPair κ g) :
    (∀ j : Fin 2, Sob 3 (fun s ↦ (angT (rAng κ g s) j : ℝ))) ∧
      (∀ j : Fin 2, Sob 3 (fun s ↦ (angN (rAng κ g s) j : ℝ))) ∧
      ∀ j : Fin 2, Sob 2 (fun s ↦ (deriv angT (rAng κ g s) j : ℝ)) := by
  obtain ⟨hκ, hg, -, hC⟩ := h; obtain ⟨-, h2pi⟩ := (cC_zero κ g).mp hC
  let θ := rAng κ g; have hκg := hκ.mul hg; have hdθ := hDA_θ hκ.continuous hg.continuous
  have hθ2 : ContDiff ℝ 2 θ := (contDiff_succ_iff_deriv (n := (1 : ℕ))).mpr
    ⟨fun s ↦ (hdθ s).differentiableAt, by simp, (funext fun s ↦ (hdθ s).deriv) ▸ cd1_sob2 hκg⟩
  have hτp := periodic_angleTangent_reconstructedAngle hκ.continuous hg.continuous
    hκ.periodic hg.periodic h2pi
  have hτ_cd (j : Fin 2) : ContDiff ℝ (1 + 1) (fun s ↦ τc (θ s) j) := by
    norm_num; exact ((proj2 j).contDiff.comp contDiff_angleTangent).comp hθ2
  have hτ2 (j : Fin 2) := sob2_cd2 (hτ_cd j) fun s ↦ congrArg (· j) (hτp s)
  have hn2 (j : Fin 2) : Sob 2 (fun s ↦ angN (θ s) j) := by
    fin_cases j; exacts [hτ2 1, (hτ2 0).neg]
  have hτ3 (j : Fin 2) : Sob 3 (fun s ↦ τc (θ s) j) := by
    have hd : deriv (fun s ↦ τc (θ s) j) = fun s ↦ -(angN (θ s) j * (κ s * g s)) :=
      funext fun s ↦ by
        have hc := (hdτc (hdθ s) j).deriv; rw [dτ, deriv_angleTangent] at hc
        exact hc.trans (by simp only [PiLp.neg_apply]; ring)
    exact sob3_d2 ((hτ_cd j).of_le (by norm_num)) (fun s ↦ congrArg (· j) (hτp s))
      (hd ▸ ((hn2 j).mul hκg).neg)
  exact ⟨hτ3, fun j ↦ by fin_cases j; exacts [hτ3 1, (hτ3 0).neg], fun j ↦
    (show (fun s ↦ dτ (θ s) j) = fun s ↦ -angN (θ s) j from
      funext fun _ ↦ by rw [dτ, deriv_angleTangent]; rfl) ▸ (hn2 j).neg⟩

/-- Regularity $\Psi_{j+1}(\kappa, g) \in H^3(\mathbb{S}) \times H^2(\mathbb{S})$ and
$\Psi_3(\kappa, g) \in H^2(\mathbb{S})^2$ for $(\kappa, g) \in \mathcal{A}$. -/
theorem memCircleSobolevPos_constraintGrad {κ g : ℝ → ℝ} (h : AdmissibleClosedPair κ g) :
    (∀ j : Fin 2, Sob 3 (cGV κ g j).1 ∧ Sob 2 (cGV κ g j).1 ∧ Sob 2 (cGV κ g j).2) ∧
    (Sob 2 (cG₃ κ g).1 ∧ Sob 2 (cG₃ κ g).2) := by
  obtain ⟨hτ3, -, hdτ2⟩ := memCircleSobolevPos_angleFrame_reconstructedAngle h
  obtain ⟨hκ, hg, hg_pos, hC⟩ := h
  obtain ⟨hτ0, -⟩ := (cC_zero κ g).mp hC; have hg_ne : ∀ s, g s ≠ 0 := fun s ↦ (hg_pos s).ne'
  have hτc : Continuous (fun u ↦ g u • angT (rAng κ g u)) := hg.continuous.smul
    ((contDiff_angleTangent (n := 0)).continuous.comp (cont_θ hκ.continuous hg.continuous))
  have hj0 (i : Fin 2) : (∫ u in (0 : ℝ)..1, g u * τc (rAng κ g u) i) = 0 := by
    simpa [← surfaceIntegral_def, hτ0, smul_eq_mul] using (eval_fin2_int _ hτc 0 1 i).symm
  refine ⟨fun j ↦ ?_, .const (by norm_num) 1, hκ.div_two hg hg_ne⟩
  have hm : surfaceIntegral g (fun u ↦ dτ (rAng κ g u) j) = 0 := by
    rw [surfaceIntegral_def]; fin_cases j
    · change (∫ u in (0 : ℝ)..1, g u • dτ (rAng κ g u) 0) = 0
      rw [show (fun u ↦ g u • dτ (rAng κ g u) 0) = fun u ↦ -(g u * τc (rAng κ g u) 1) from
        funext fun _ ↦ by rw [dτ, deriv_angleTangent]; simp, iNeg, hj0 1, neg_zero]
    · change (∫ u in (0 : ℝ)..1, g u • dτ (rAng κ g u) 1) = 0
      rw [show (fun u ↦ g u • dτ (rAng κ g u) 1) = fun u ↦ g u * τc (rAng κ g u) 0 from
        funext fun _ ↦ by rw [dτ, deriv_angleTangent]; simp, hj0 0]
  have hadj : (cGV κ g j).1 = fun s ↦ -(∫ u in (0 : ℝ)..s, g u * dτ (rAng κ g u) j) :=
    funext fun s ↦ by
      rw [constraintGradVec_fst_apply, surfaceAntiderivAdj_eq_neg_of_surfaceIntegral_eq_zero
        hg.continuous (hdτ2 j).continuous hm s, surfaceAntideriv_def]; rfl
  have h1_3 : Sob 3 (cGV κ g j).1 :=
    hadj ▸ (a3 (hg.mul (hdτ2 j)) (by simpa [surfaceIntegral_def, smul_eq_mul] using hm)).neg
  exact ⟨h1_3, sob2_of_3 h1_3,
    ((hκ.div_two hg hg_ne).mul (sob2_of_3 h1_3)).add ((sob2_of_3 (hτ3 j)).div_two hg hg_ne)⟩

/-! ### 2. Metric, surface-gradient, and tangent-angle perturbation expansions -/

/-- First-order metric variation operator $\nabla_{s,1}(g_1) f = -(g_1 / g)\nabla_s f$. -/
noncomputable def surfaceGradVar₁ (g g₁ f : ℝ → ℝ) (s : ℝ) : ℝ := -(g₁ s / g s) * sGrad g f s
/-- Second-order metric variation operator $\nabla_{s,2}(g_1) f = (2 g_1^2 / g^2)\nabla_s f$. -/
noncomputable def surfaceGradVar₂ (g g₁ f : ℝ → ℝ) (s : ℝ) : ℝ :=
  (2 * g₁ s ^ 2 / g s ^ 2) * sGrad g f s
/-- Quadratic perturbation $u(\delta, s) = u(s) + \delta u_1(s) + \frac{\delta^2}{2}u_2(s)$. -/
noncomputable def quadPerturb (u u₁ u₂ : ℝ → ℝ) (δ s : ℝ) : ℝ :=
  u s + δ * u₁ s + δ ^ 2 / 2 * u₂ s
@[simp, grind =] lemma quadPerturb_zero (u u₁ u₂ : ℝ → ℝ) (s : ℝ) :
    quadPerturb u u₁ u₂ 0 s = u s := by simp [quadPerturb]
lemma hasDerivAt_quadPerturb (u u₁ u₂ : ℝ → ℝ) (δ s : ℝ) :
    HasDerivAt (fun τ ↦ quadPerturb u u₁ u₂ τ s) (u₁ s + δ * u₂ s) δ :=
  (((hasDerivAt_const δ (u s)).add ((hasDerivAt_id δ).mul_const (u₁ s))).add
    (((hasDerivAt_pow 2 δ).div_const 2).mul_const (u₂ s))).congr_deriv (by push_cast; ring)
local notation "qP" => quadPerturb
local notation "hDA_qP" => hasDerivAt_quadPerturb
@[fun_prop] private lemma cont_quad {X : Type*} [TopologicalSpace X] {u u₁ u₂ : ℝ → ℝ}
    {a b : X → ℝ} (hu : Continuous u) (hu₁ : Continuous u₁) (hu₂ : Continuous u₂)
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x ↦ qP u u₁ u₂ (a x) (b x)) := by simp only [quadPerturb]; fun_prop

/-- First $\delta$-derivative of $\nabla_s^\delta f$ at $\delta = 0$. -/
theorem hasDerivAt_surfaceGrad_param {g_δ : ℝ → ℝ → ℝ} {g g₁ f : ℝ → ℝ} {s : ℝ}
    (hg0 : g_δ 0 s = g s) (hg_ne : g s ≠ 0) (hg1 : HasDerivAt (fun δ ↦ g_δ δ s) (g₁ s) 0) :
    HasDerivAt (fun δ ↦ sGrad (g_δ δ) f s) (surfaceGradVar₁ g g₁ f s) 0 := by
  rw [show (fun δ ↦ sGrad (g_δ δ) f s) = fun δ ↦ (g_δ δ s)⁻¹ * deriv f s from funext fun _ ↦ by
    rw [surfaceGrad_def, smul_eq_mul], surfaceGradVar₁, surfaceGrad_real_apply]
  exact ((hg1.fun_inv (hg0 ▸ hg_ne)).mul_const (deriv f s)).congr_deriv (by rw [hg0]; ring)

/-- Second $\delta$-derivative of $\nabla_s^\delta f$ at $\delta = 0$. -/
theorem hasDerivAt_deriv_surfaceGrad_param {g_δ g_δ' : ℝ → ℝ → ℝ} {g g₁ g₂ f : ℝ → ℝ} {s : ℝ}
    (hg0 : g_δ 0 s = g s) (hg_ne : g s ≠ 0)
    (hg1 : ∀ᶠ δ in 𝓝 0, HasDerivAt (fun τ ↦ g_δ τ s) (g_δ' δ s) δ)
    (hg1_0 : g_δ' 0 s = g₁ s) (hg2 : HasDerivAt (fun δ ↦ g_δ' δ s) (g₂ s) 0) :
    HasDerivAt (fun δ ↦ deriv (fun τ ↦ sGrad (g_δ τ) f s) δ)
      (surfaceGradVar₂ g g₁ f s + surfaceGradVar₁ g g₂ f s) 0 := by
  have hne0 : g_δ 0 s ≠ 0 := hg0 ▸ hg_ne
  have hev : (fun δ ↦ deriv (fun τ ↦ sGrad (g_δ τ) f s) δ) =ᶠ[𝓝 0]
      fun δ ↦ -(g_δ' δ s * (g_δ δ s ^ 2)⁻¹) * deriv f s := by
    filter_upwards [hg1, hg1.self_of_nhds.continuousAt.eventually_ne hne0] with δ h1 hne
    rw [show (fun τ ↦ sGrad (g_δ τ) f s) = fun τ ↦ (g_δ τ s)⁻¹ * deriv f s from funext fun _ ↦ by
      rw [surfaceGrad_def, smul_eq_mul], ((h1.fun_inv hne).mul_const (deriv f s)).deriv]; ring
  have hsq : HasDerivAt (fun τ ↦ g_δ τ s ^ 2) (2 * g s * g₁ s) 0 :=
    (hg1.self_of_nhds.pow 2).congr_deriv
      (show 2 * g_δ 0 s ^ (2 - 1) * g_δ' 0 s = 2 * g s * g₁ s by rw [hg0, hg1_0]; ring)
  refine (((hg2.mul (hsq.fun_inv (pow_ne_zero 2 hne0))).neg.mul_const (deriv f s)).congr_deriv
    ?_).congr_of_eventuallyEq hev
  rw [hg0, hg1_0, surfaceGradVar₂, surfaceGradVar₁, surfaceGrad_real_apply]
  field_simp [hg_ne]; ring

private lemma hd_int {F F' : ℝ → ℝ → ℝ} (δ₀ a b : ℝ) (hF : Continuous F.uncurry)
    (hd : ∀ t δ, HasDerivAt (fun τ ↦ F τ t) (F' δ t) δ) (hF' : Continuous F'.uncurry) :
    HasDerivAt (fun δ ↦ ∫ t in a..b, F δ t) (∫ t in a..b, F' δ₀ t) δ₀ := by
  let sm := ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1
  have hfeq (p : ℝ × ℝ) : fderiv ℝ (fun y ↦ F y p.2) p.1 = sm (F' p.1 p.2) :=
    (hd p.2 p.1).hasFDerivAt.fderiv
  have hfd := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume) (x₀ := δ₀)
    (a := a) (b := b) univ_mem hF.continuousOn
    (fun t _ δ _ ↦ (hd t δ).differentiableAt.differentiableWithinAt)
    (((sm.continuous.comp hF').continuousOn).congr fun p _ ↦ hfeq p)
  have hint := (((sm.continuous.comp (hF'.comp (Continuous.prodMk_right δ₀))).congr
    fun t ↦ (hfeq (δ₀, t)).symm)).intervalIntegrable (μ := volume) a b
  exact hfd.hasDerivAt.congr_deriv ((((ContinuousLinearMap.apply ℝ ℝ 1).intervalIntegral_comp_comm
    hint).symm).trans (iCongr fun t _ ↦ by rw [hfeq (δ₀, t)]; simp [sm]))

private lemma cua {F : ℝ → ℝ → ℝ} (hF : Continuous F.uncurry) :
    Continuous fun p : ℝ × ℝ ↦ ∫ r in (0 : ℝ)..p.2, F p.1 r := by
  have heq : (fun p : ℝ × ℝ ↦ ∫ r in (0 : ℝ)..p.2, F p.1 r) =
      fun p ↦ ∫ u in (0 : ℝ)..1, p.2 * F p.1 (p.2 * u) := funext fun ⟨δ, s⟩ ↦ by
    have hc : Continuous (F δ) := hF.comp (Continuous.prodMk_right δ)
    have hd (u : ℝ) : HasDerivAt (fun x ↦ ∫ r in (0 : ℝ)..(s * x), F δ r) (s * F δ (s * u)) u :=
      ((hc.integral_hasStrictDerivAt 0 (s * u)).hasDerivAt.comp u
        ((hasDerivAt_id u).const_mul s)).congr_deriv (by ring)
    symm; simpa using iFTC (fun u _ ↦ hd u)
      (iint (continuous_const.mul (hc.comp (continuous_const.mul continuous_id))) 0 1)
  rw [heq]; exact contDiff_zero.mp <| (contDiff_zero.mpr (by
    change Continuous fun x : (ℝ × ℝ) × ℝ ↦ x.1.2 * F.uncurry (x.1.1, x.1.2 * x.2)
    fun_prop)).parametric_intervalIntegral

private def P2 (K : ℝ → ℝ → ℝ) (u u₁ u₂ : ℝ → ℝ) : Prop :=
  ∃ K' K'' : ℝ → ℝ → ℝ, Continuous K.uncurry ∧ Continuous K'.uncurry ∧ Continuous K''.uncurry ∧
    (∀ r δ, HasDerivAt (K · r) (K' δ r) δ) ∧ (∀ r δ, HasDerivAt (K' · r) (K'' δ r) δ) ∧
    K 0 = u ∧ K' 0 = u₁ ∧ K'' 0 = u₂

private lemma P2.cont {K : ℝ → ℝ → ℝ} {u u₁ u₂ : ℝ → ℝ} (h : P2 K u u₁ u₂) :
    Continuous u ∧ Continuous u₁ ∧ Continuous u₂ := by
  obtain ⟨K', K'', c0, c1, c2, -, -, e0, e1, e2⟩ := h
  have sl {F : ℝ → ℝ → ℝ} (hc : Continuous F.uncurry) : Continuous (F 0) :=
    hc.comp (Continuous.prodMk_right 0)
  exact ⟨e0 ▸ sl c0, e1 ▸ sl c1, e2 ▸ sl c2⟩

private lemma p2_qP {u u₁ u₂ : ℝ → ℝ} (hu : Continuous u) (hu₁ : Continuous u₁)
    (hu₂ : Continuous u₂) : P2 (qP u u₁ u₂) u u₁ u₂ :=
  ⟨fun δ r ↦ u₁ r + δ * u₂ r, fun _ r ↦ u₂ r,
    by change Continuous fun p : ℝ × ℝ ↦ qP u u₁ u₂ p.1 p.2; fun_prop,
    by change Continuous fun p : ℝ × ℝ ↦ u₁ p.2 + p.1 * u₂ p.2; fun_prop,
    by change Continuous fun p : ℝ × ℝ ↦ u₂ p.2; fun_prop,
    fun r δ ↦ hDA_qP u u₁ u₂ δ r, fun r δ ↦ hd_aff (u₁ r) (u₂ r) δ,
    funext (quadPerturb_zero u u₁ u₂), funext fun _ ↦ by simp, rfl⟩

private lemma genAd {K G : ℝ → ℝ → ℝ} {κ g κ₁ g₁ κ₂ g₂ : ℝ → ℝ}
    (hK : P2 K κ κ₁ κ₂) (hG : P2 G g g₁ g₂) (hg_ne : ∀ s, g s ≠ 0) :
    ∃ θ' θ'' : ℝ → ℝ → ℝ, Continuous (fun p : ℝ × ℝ ↦ rAng (K p.1) (G p.1) p.2) ∧
      Continuous (fun p : ℝ × ℝ ↦ θ' p.1 p.2) ∧ Continuous (fun p : ℝ × ℝ ↦ θ'' p.1 p.2) ∧
      (∀ s δ, HasDerivAt (fun τ ↦ rAng (K τ) (G τ) s) (θ' δ s) δ) ∧
      (∀ s δ, HasDerivAt (fun τ ↦ θ' τ s) (θ'' δ s) δ) ∧
      (∀ s, θ' 0 s = sAnti g (fun r ↦ κ₁ r + g₁ r * (κ r / g r)) s) ∧
      ∀ s, θ'' 0 s = sAnti g (fun r ↦ κ₂ r + g₂ r * (κ r / g r) + 2 * g₁ r * κ₁ r / g r) s := by
  obtain ⟨K', K'', hKc, hK'c, hK''c, hKd1, hKd2, hK0, hK'0, hK''0⟩ := hK
  obtain ⟨G', G'', hGc, hG'c, hG''c, hGd1, hGd2, hG0, hG'0, hG''0⟩ := hG
  let P δ r := K δ r * G δ r; let P' δ r := K' δ r * G δ r + K δ r * G' δ r
  let P'' δ r := K'' δ r * G δ r + 2 * (K' δ r * G' δ r) + K δ r * G'' δ r
  have hPc : Continuous P.uncurry := hKc.mul hGc
  have hP'c : Continuous P'.uncurry := (hK'c.mul hGc).add (hKc.mul hG'c)
  have hP''c : Continuous P''.uncurry :=
    ((hK''c.mul hGc).add (continuous_const.mul (hK'c.mul hG'c))).add (hKc.mul hG''c)
  refine ⟨fun δ s ↦ ∫ r in (0 : ℝ)..s, P' δ r, fun δ s ↦ ∫ r in (0 : ℝ)..s, P'' δ r,
    cua hPc, cua hP'c, cua hP''c,
    fun s δ ↦ hd_int δ 0 s hPc (fun r δ ↦ (hKd1 r δ).mul (hGd1 r δ)) hP'c,
    fun s δ ↦ hd_int δ 0 s hP'c (fun r δ ↦ (((hKd2 r δ).mul (hGd1 r δ)).add
      ((hKd1 r δ).mul (hGd2 r δ))).congr_deriv (by dsimp [P'']; ring)) hP''c,
    fun s ↦ iCongr fun r _ ↦ by dsimp [P']; rw [hK0, hK'0, hG0, hG'0]; field_simp [hg_ne r],
    fun s ↦ iCongr fun r _ ↦ by
      dsimp [P'']; rw [hK0, hK'0, hK''0, hG0, hG'0, hG''0]; field_simp [hg_ne r]; ring⟩

section AnglePerturb
variable {κ g κ₁ g₁ κ₂ g₂ : ℝ → ℝ} (hκ : Continuous κ) (hg : Continuous g)
  (hκ₁ : Continuous κ₁) (hg₁ : Continuous g₁) (hκ₂ : Continuous κ₂) (hg₂ : Continuous g₂)
  (hg_ne : ∀ s, g s ≠ 0)
include hκ hg hκ₁ hg₁ hκ₂ hg₂ hg_ne

/-- First $\delta$-derivative of `reconstructedAngle` along `quadPerturb` at $\delta = 0$. -/
theorem hasDerivAt_reconstructedAngle_quadPerturb (s : ℝ) :
    HasDerivAt (fun δ ↦ rAng (qP κ κ₁ κ₂ δ) (qP g g₁ g₂ δ) s)
      (sAnti g (fun r ↦ κ₁ r + g₁ r * (κ r / g r)) s) 0 := by
  obtain ⟨_, -, -, -, -, hθ_d, -, hθ'0, -⟩ := genAd (p2_qP hκ hκ₁ hκ₂) (p2_qP hg hg₁ hg₂) hg_ne
  exact (hθ_d s 0).congr_deriv (hθ'0 s)

/-- Repaired second $\delta$-derivative of `reconstructedAngle` along `quadPerturb` at
$\delta = 0$. -/
theorem hasDerivAt_deriv_reconstructedAngle_quadPerturb (s : ℝ) :
    HasDerivAt (fun δ ↦ deriv (fun τ ↦ rAng (qP κ κ₁ κ₂ τ) (qP g g₁ g₂ τ) s) δ)
      (sAnti g (fun r ↦ κ₂ r + g₂ r * (κ r / g r) + 2 * g₁ r * κ₁ r / g r) s) 0 := by
  obtain ⟨_, _, -, -, -, hθ_d, hθ'_d, -, hθ''0⟩ := genAd (p2_qP hκ hκ₁ hκ₂) (p2_qP hg hg₁ hg₂) hg_ne
  rw [funext fun δ ↦ (hθ_d s δ).deriv]; exact (hθ'_d s 0).congr_deriv (hθ''0 s)
end AnglePerturb

/-- Unrepaired second-order angle formula with $-2 g_1^2 (\kappa / g^2) + g_1 \kappa_1 / g$. -/
noncomputable def paperTheta₂ (κ g κ₁ g₁ κ₂ g₂ : ℝ → ℝ) (s : ℝ) : ℝ :=
  sAnti g (fun u ↦ κ₂ u + g₂ u * (κ u / g u) - 2 * g₁ u ^ 2 * (κ u / g u ^ 2) +
    g₁ u * κ₁ u / g u) s
/-- Curvature $\kappa_\circ(\delta) = 2\pi / (1 + \delta)$ of a scaled circle. -/
noncomputable def circleScaleCurv (δ : ℝ) (_ : ℝ) : ℝ := 2 * π / (1 + δ)
/-- Speed $g_\circ(\delta) = 1 + \delta$ of a scaled circle. -/
def circleScaleSpeed (δ : ℝ) (_ : ℝ) : ℝ := 1 + δ
local notation "cSC" => circleScaleCurv
local notation "cSS" => circleScaleSpeed
private noncomputable abbrev κ₀ : ℝ → ℝ := fun _ ↦ 2 * π
private abbrev g₀ : ℝ → ℝ := fun _ ↦ 1

private lemma rAng_cS {τ : ℝ} (hτ : -1 < τ) (s : ℝ) : rAng (cSC τ) (cSS τ) s = 2 * π * s := by
  have hpos : (1 + τ : ℝ) ≠ 0 := by linarith
  simp only [reconstructedAngle_def, circleScaleCurv, circleScaleSpeed, div_mul_cancel₀ _ hpos,
    iConst, smul_eq_mul]; ring

/-- For every $\delta > -1$, `(circleScaleCurv δ, circleScaleSpeed δ)` is admissible. -/
theorem admissibleClosedPair_circleScale {δ : ℝ} (hδ : -1 < δ) :
    AdmissibleClosedPair (cSC δ) (cSS δ) := by
  have hpos : 0 < 1 + δ := by linarith
  refine ⟨.const (by norm_num) _, .const (by norm_num) _, fun _ ↦ hpos, (cC_zero _ _).mpr ⟨?_, ?_⟩⟩
  · have hθ : rAng (cSC δ) (cSS δ) = rAng κ₀ g₀ := funext fun s ↦
      (rAng_cS hδ s).trans (by simp [reconstructedAngle_def, κ₀, g₀]; ring)
    have h0 := ((cC_zero _ _).mp admissibleClosedPair_unitPerimeterCircle.2.2.2).1
    rw [surfaceIntegral_def] at h0 ⊢; rw [hθ, show (fun s ↦ cSS δ s • angT (rAng κ₀ g₀ s)) =
      fun s ↦ (1 + δ) • ((1 : ℝ) • angT (rAng κ₀ g₀ s)) from funext fun _ ↦ by
        simp [circleScaleSpeed], intervalIntegral.integral_smul, h0, smul_zero]
  · simp [surfaceIntegral_def, circleScaleCurv, circleScaleSpeed, smul_eq_mul,
      mul_div_cancel₀ _ hpos.ne']

/-- Scaled-circle evaluation showing the second angle variation at $\delta = 0$ vanishes whereas
`paperTheta₂` at $s = 1/2$ equals $-\pi \ne 0$. -/
theorem paperTheta₂_circleScale_ne_deriv_deriv :
    deriv (fun δ ↦ deriv (fun τ ↦ rAng (cSC τ) (cSS τ) (1 / 2)) δ) 0 = 0 ∧
      paperTheta₂ (fun _ ↦ 2 * π) (fun _ ↦ 1) (fun _ ↦ -2 * π) (fun _ ↦ 1) (fun _ ↦ 4 * π)
        (fun _ ↦ 0) (1 / 2) = -π ∧
      paperTheta₂ (fun _ ↦ 2 * π) (fun _ ↦ 1) (fun _ ↦ -2 * π) (fun _ ↦ 1) (fun _ ↦ 4 * π)
        (fun _ ↦ 0) (1 / 2) ≠
        deriv (fun δ ↦ deriv (fun τ ↦ rAng (cSC τ) (cSS τ) (1 / 2)) δ) 0 := by
  have hd1 : (fun δ ↦ deriv (fun τ ↦ rAng (cSC τ) (cSS τ) (1 / 2)) δ) =ᶠ[𝓝 0] fun _ ↦ 0 := by
    filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (-1 : ℝ) < 0)] with δ hδ
    have hev : (fun τ ↦ rAng (cSC τ) (cSS τ) (1 / 2)) =ᶠ[𝓝 δ] fun _ ↦ π := by
      filter_upwards [isOpen_Ioi.mem_nhds hδ] with τ hτ; rw [rAng_cS hτ]; ring
    exact (hev.hasDerivAt_iff.mpr (hasDerivAt_const δ π)).deriv
  have hd2 := (hd1.hasDerivAt_iff.mpr (hasDerivAt_const 0 0)).deriv
  have hp : paperTheta₂ κ₀ g₀ (fun _ ↦ -2 * π) g₀ (fun _ ↦ 4 * π) (fun _ ↦ 0) (1 / 2) = -π := by
    simp only [paperTheta₂, κ₀, g₀, surfaceAntideriv_def, smul_eq_mul, one_mul, div_one, one_pow,
      zero_mul, add_zero, iConst]; ring
  exact ⟨hd2, hp, by rw [hp, hd2]; exact neg_ne_zero.mpr Real.pi_ne_zero⟩

/-! ### 3. Repaired constraint Hessians, closure-constraint expansions, and circle checks -/

/-- Repaired self-adjoint $L^2(\mathbb{S}, \mathrm{d}\sigma)$ Hessian operator
$[\nabla_{\mathrm{I}}^2 \mathcal{C}]_{j+1}(\kappa, g)$ ($j \in \{0, 1\}$). -/
noncomputable def constraintHessianVec (κ g : ℝ → ℝ) (j : Fin 2) (U₁ : PairFn) : PairFn :=
  let θ := rAng κ g; let τj := fun s ↦ (angT (θ s) j : ℝ)
  let dτj := fun s ↦ (deriv angT (θ s) j : ℝ)
  let Dφ := sAnti g (fun s ↦ U₁.1 s + (κ s / g s) * U₁.2 s)
  let Adτ := sAdj g (fun s ↦ (dτj s / g s) * U₁.2 s); let Bτ := sAdj g (fun s ↦ τj s * Dφ s)
  (fun s ↦ (sAdj g dτj s / g s) * U₁.2 s + Adτ s - Bτ s,
   fun s ↦ (sAdj g dτj s / g s) * U₁.1 s + (dτj s / g s) * Dφ s + (κ s / g s) * (Adτ s - Bτ s))
local notation "cHV" => constraintHessianVec
/-- Continuity of both components of `constraintHessianVec` for continuous $\kappa, g, U_1$ with
nowhere-vanishing $g$. -/
theorem continuous_constraintHessianVec {κ g : ℝ → ℝ} (hκ : Continuous κ) (hg : Continuous g)
    (hg_ne : ∀ s, g s ≠ 0) {U₁ : PairFn} (hU1 : Continuous U₁.1) (hU2 : Continuous U₁.2)
    (j : Fin 2) : Continuous (cHV κ g j U₁).1 ∧ Continuous (cHV κ g j U₁).2 :=
  ⟨by dsimp only [constraintHessianVec]; fun_prop (disch := intro s; exact hg_ne s),
   by dsimp only [constraintHessianVec]; fun_prop (disch := intro s; exact hg_ne s)⟩

/-- Repaired self-adjoint $L^2(\mathbb{S}, \mathrm{d}\sigma)$ Hessian operator
$[\nabla_{\mathrm{I}}^2 \mathcal{C}]_3(g)(u_1, v_1) = (v_1 / g, u_1 / g)$. -/
noncomputable def constraintHessian₃ (g : ℝ → ℝ) (U₁ : PairFn) : PairFn :=
  (fun s ↦ U₁.2 s / g s, fun s ↦ U₁.1 s / g s)
@[simp, grind =] lemma constraintHessian₃_fst_apply (g : ℝ → ℝ) (U₁ : PairFn) (s : ℝ) :
    (constraintHessian₃ g U₁).1 s = U₁.2 s / g s := rfl
@[simp, grind =] lemma constraintHessian₃_snd_apply (g : ℝ → ℝ) (U₁ : PairFn) (s : ℝ) :
    (constraintHessian₃ g U₁).2 s = U₁.1 s / g s := rfl
local notation "cH₃" => constraintHessian₃
local notation "cCon" => closureConstraint
/-- Self-adjointness of `constraintHessian₃` with respect to `surfacePairInner g`. -/
theorem surfacePairInner_constraintHessian₃_symm (g : ℝ → ℝ) (U₁ W₁ : PairFn) :
    pIn g (cH₃ g U₁) W₁ = pIn g U₁ (cH₃ g W₁) := by
  simp only [surfacePairInner_def, constraintHessian₃_fst_apply, constraintHessian₃_snd_apply]
  congr 1; ext s; ring

private lemma cHb {κ g : ℝ → ℝ} (hκ : Continuous κ) (hg : Continuous g) (hg_ne : ∀ s, g s ≠ 0)
    {U₁ W₁ : PairFn} (hU : CPair U₁) (hW : CPair W₁) (j : Fin 2) :
    pIn g (cHV κ g j U₁) W₁ = ∫ s in (0 : ℝ)..1,
      ((U₁.2 s * W₁.1 s + U₁.1 s * W₁.2 s) * sAdj g (fun u ↦ dτ (rAng κ g u) j) s +
        (dτ (rAng κ g s) j * U₁.2 s * sAnti g (fun u ↦ W₁.1 u + (κ u / g u) * W₁.2 u) s +
          dτ (rAng κ g s) j * W₁.2 s * sAnti g (fun u ↦ U₁.1 u + (κ u / g u) * U₁.2 u) s) -
        τc (rAng κ g s) j * sAnti g (fun u ↦ U₁.1 u + (κ u / g u) * U₁.2 u) s *
          sAnti g (fun u ↦ W₁.1 u + (κ u / g u) * W₁.2 u) s * g s) := by
  obtain ⟨hU1, hU2⟩ := hU; obtain ⟨_, _⟩ := continuous_constraintHessianVec hκ hg hg_ne hU1 hU2 j
  obtain ⟨_, _⟩ := hW
  let φW s := W₁.1 s + (κ s / g s) * W₁.2 s; let α s := (dτ (rAng κ g s) j / g s) * U₁.2 s
  let β s := τc (rAng κ g s) j * sAnti g (fun u ↦ U₁.1 u + (κ u / g u) * U₁.2 u) s
  have hφWc : Continuous φW := by dsimp only [φW]; fun_prop (disch := intro s; exact hg_ne s)
  have hαc : Continuous α := by dsimp only [α]; fun_prop (disch := intro s; exact hg_ne s)
  have hβc : Continuous β := by dsimp only [β]; fun_prop (disch := intro s; exact hg_ne s)
  let J₁ s := (sAnti g φW s * β s - φW s * sAdj g β s) * g s
  let J₂ s := (sAnti g φW s * α s - φW s * sAdj g α s) * g s
  have hJ₁ : Continuous J₁ := by dsimp only [J₁]; fun_prop
  have hJ₂ : Continuous J₂ := by dsimp only [J₂]; fun_prop
  rw [surfacePairInner_def]
  refine ieqS (H₁ := fun s ↦ J₁ s - J₂ s) (by fun_prop)
    (by fun_prop (disch := intro s; exact hg_ne s)) (fun s ↦ ?_)
    ((iSub (iint hJ₁ 0 1) (iint hJ₂ 0 1)).trans
      (by rw [iDDa hg hφWc hβc, iDDa hg hφWc hαc, sub_zero]))
  dsimp only [constraintHessianVec, J₁, J₂, φW, α, β]; simp only [dτ, τc]
  field_simp [hg_ne s]; ring

/-- Self-adjointness of `constraintHessianVec` with respect to `surfacePairInner g`. -/
theorem surfacePairInner_constraintHessianVec_symm {κ g : ℝ → ℝ} (hκ : Continuous κ)
    (hg : Continuous g) (hg_ne : ∀ s, g s ≠ 0) {U₁ W₁ : PairFn} (hU1 : Continuous U₁.1)
    (hU2 : Continuous U₁.2) (hW1 : Continuous W₁.1) (hW2 : Continuous W₁.2) (j : Fin 2) :
    pIn g (cHV κ g j U₁) W₁ = pIn g U₁ (cHV κ g j W₁) := by
  rw [pIn_comm g U₁, cHb hκ hg hg_ne ⟨hU1, hU2⟩ ⟨hW1, hW2⟩ j,
    cHb hκ hg hg_ne ⟨hW1, hW2⟩ ⟨hU1, hU2⟩ j]; exact iCongr fun _ _ ↦ by ring

/-- Adjoint integration-by-parts identity rewriting the planar closure first-variation integral as
the $L^2(\mathbb{S}, \mathrm{d}\sigma)$ pairing with `constraintGradVec`. -/
theorem integral_closureFirstVar_eq_surfacePairInner_constraintGradVec {κ g u v : ℝ → ℝ}
    (hκ : Continuous κ) (hg : Continuous g) (hu : Continuous u) (hv : Continuous v)
    (hg_ne : ∀ s, g s ≠ 0) (j : Fin 2) :
    (∫ s in (0 : ℝ)..1, (v s * (angT (rAng κ g s) j : ℝ) +
      g s * ((deriv angT (rAng κ g s) j : ℝ) *
        sAnti g (fun r ↦ u r + v r * (κ r / g r)) s))) =
      pIn g (u, v) (cGV κ g j) := by
  let φ r := u r + v r * (κ r / g r); let dτj s := dτ (rAng κ g s) j
  have hφc : Continuous φ := by dsimp only [φ]; fun_prop (disch := intro s; exact hg_ne s)
  have hdτc' : Continuous dτj := by dsimp only [dτj]; fun_prop
  obtain ⟨_, _⟩ := continuous_constraintGradVec hκ hg hg_ne j; rw [surfacePairInner_def]
  refine ieqS
    (by change Continuous fun s ↦ v s * τc (rAng κ g s) j + g s * (dτj s * sAnti g φ s); fun_prop)
    (by fun_prop) (fun s ↦ ?_) (iDDa hg hφc hdτc')
  simp only [constraintGradVec_fst_apply, constraintGradVec_snd_apply, φ, dτj]
  field_simp [hg_ne s]; ring

private lemma genClosureDeriv {K G : ℝ → ℝ → ℝ} {κ g κ₁ g₁ κ₂ g₂ : ℝ → ℝ}
    (hK : P2 K κ κ₁ κ₂) (hG : P2 G g g₁ g₂) (hg_ne : ∀ s, g s ≠ 0) :
    (∀ (j : Fin 2) (δ : ℝ), DifferentiableAt ℝ (fun τ ↦ ((cCon (K τ) (G τ)).1) j) δ) ∧
    (∀ δ : ℝ, DifferentiableAt ℝ (fun τ ↦ (cCon (K τ) (G τ)).2) δ) ∧
    (∀ j : Fin 2, HasDerivAt (fun δ ↦ ((cCon (K δ) (G δ)).1) j) (pIn g (κ₁, g₁) (cGV κ g j)) 0) ∧
    HasDerivAt (fun δ ↦ (cCon (K δ) (G δ)).2) (pIn g (κ₁, g₁) (cG₃ κ g)) 0 ∧
    (∀ j : Fin 2, HasDerivAt (fun δ ↦ deriv (fun τ ↦ ((cCon (K τ) (G τ)).1) j) δ)
      (pIn g (κ₂, g₂) (cGV κ g j) + pIn g (cHV κ g j (κ₁, g₁)) (κ₁, g₁)) 0) ∧
    HasDerivAt (fun δ ↦ deriv (fun τ ↦ (cCon (K τ) (G τ)).2) δ)
      (pIn g (κ₂, g₂) (cG₃ κ g) + pIn g (cH₃ g (κ₁, g₁)) (κ₁, g₁)) 0 := by
  obtain ⟨hκ, hκ₁, hκ₂⟩ := hK.cont; obtain ⟨hg, hg₁, hg₂⟩ := hG.cont
  obtain ⟨θ', θ'', hθ_c, hθ'_c, hθ''_c, hθ_d, hθ'_d, hθ'0, hθ''0⟩ := genAd hK hG hg_ne
  obtain ⟨_, _, _, _, _, _, _, hK0, _, _⟩ := hK
  obtain ⟨G', G'', hGc, hG'c, hG''c, hGd1, hGd2, hG0, hG'0, hG''0⟩ := hG
  let Dφ₁ := sAnti g (fun r ↦ κ₁ r + g₁ r * (κ r / g r))
  let Dψ₂ := sAnti g (fun r ↦ κ₂ r + g₂ r * (κ r / g r) + 2 * g₁ r * κ₁ r / g r)
  have hfst (j : Fin 2) : (∀ δ, DifferentiableAt ℝ (fun τ ↦ ((cCon (K τ) (G τ)).1) j) δ) ∧
      HasDerivAt (fun δ ↦ ((cCon (K δ) (G δ)).1) j) (pIn g (κ₁, g₁) (cGV κ g j)) 0 ∧
      HasDerivAt (fun δ ↦ deriv (fun τ ↦ ((cCon (K τ) (G τ)).1) j) δ)
        (pIn g (κ₂, g₂) (cGV κ g j) + pIn g (cHV κ g j (κ₁, g₁)) (κ₁, g₁)) 0 := by
    let θ_δ δ s := rAng (K δ) (G δ) s; let H δ s := G δ s * τc (θ_δ δ s) j
    let H' δ s := G' δ s * τc (θ_δ δ s) j + G δ s * (dτ (θ_δ δ s) j * θ' δ s)
    let H'' δ s := G'' δ s * τc (θ_δ δ s) j + 2 * G' δ s * dτ (θ_δ δ s) j * θ' δ s +
      G δ s * (-τc (θ_δ δ s) j * (θ' δ s) ^ 2 + dτ (θ_δ δ s) j * θ'' δ s)
    have hHc : Continuous H.uncurry := by
      change Continuous fun p : ℝ × ℝ ↦ G.uncurry p * τc (θ_δ p.1 p.2) j; fun_prop
    have hH'c : Continuous H'.uncurry := by
      change Continuous fun p : ℝ × ℝ ↦ G'.uncurry p * τc (θ_δ p.1 p.2) j +
        G.uncurry p * (dτ (θ_δ p.1 p.2) j * θ' p.1 p.2); fun_prop
    have hH''c : Continuous H''.uncurry := by
      change Continuous fun p : ℝ × ℝ ↦ G''.uncurry p * τc (θ_δ p.1 p.2) j +
        2 * G'.uncurry p * dτ (θ_δ p.1 p.2) j * θ' p.1 p.2 +
        G.uncurry p * (-τc (θ_δ p.1 p.2) j * (θ' p.1 p.2) ^ 2 + dτ (θ_δ p.1 p.2) j * θ'' p.1 p.2)
      fun_prop
    have hfeq : (fun δ ↦ ((cCon (K δ) (G δ)).1) j) = fun δ ↦ ∫ s in (0 : ℝ)..1, H δ s :=
      funext fun δ ↦ by
        have hc := (hGc.comp (.prodMk_right δ)).smul
          ((contDiff_angleTangent (n := 0)).continuous.comp (hθ_c.comp (.prodMk_right δ)))
        simpa [closureConstraint_fst, surfaceIntegral_def, H, smul_eq_mul] using
          eval_fin2_int _ hc 0 1 j
    have hd1 (δ : ℝ) := hd_int δ 0 1 hHc (fun s τ ↦ (hGd1 s τ).mul (hdτc (hθ_d s τ) j)) hH'c
    have hd2 := hd_int 0 0 1 hH'c (fun s δ ↦ (((hGd2 s δ).mul (hdτc (hθ_d s δ) j)).add
      ((hGd1 s δ).mul ((hddτc (hθ_d s δ) j).mul (hθ'_d s δ)))).congr_deriv
      (by dsimp [H'', θ_δ, Pi.mul_apply]; ring)) hH''c
    rw [hfeq]; refine ⟨fun δ ↦ (hd1 δ).differentiableAt,
      (hd1 0).congr_deriv ((iCongr fun s _ ↦ ?_).trans
        (integral_closureFirstVar_eq_surfacePairInner_constraintGradVec hκ hg hκ₁ hg₁ hg_ne j)),
      ?_⟩
    · dsimp [H', θ_δ, Dφ₁]; rw [hθ'0 s, hK0, hG0, hG'0]
    · rw [funext fun δ ↦ (hd1 δ).deriv]
      refine hd2.congr_deriv ((iCongr fun s _ ↦ show H'' 0 s =
          g₂ s * τc (rAng κ g s) j + 2 * g₁ s * dτ (rAng κ g s) j * Dφ₁ s +
          g s * (-τc (rAng κ g s) j * Dφ₁ s ^ 2 + dτ (rAng κ g s) j * Dψ₂ s) by
        dsimp [H'', θ_δ, Dφ₁, Dψ₂]; rw [hθ'0 s, hθ''0 s, hK0, hG0, hG'0, hG''0]).trans ?_)
      let dτj s := dτ (rAng κ g s) j; let φ₁ r := κ₁ r + (κ r / g r) * g₁ r
      let ψ₂ r := κ₂ r + g₂ r * (κ r / g r) + 2 * g₁ r * κ₁ r / g r
      have hdτc' : Continuous dτj := by dsimp only [dτj]; fun_prop
      have hψ₂c : Continuous ψ₂ := by dsimp only [ψ₂]; fun_prop (disch := intro s; exact hg_ne s)
      obtain ⟨_, _⟩ := continuous_constraintGradVec hκ hg hg_ne j
      dsimp only [Dφ₁, Dψ₂]; rw [iCongr fun s _ ↦ by rw [show (fun r ↦ κ₁ r + g₁ r * (κ r / g r)) =
          φ₁ from funext fun _ ↦ by dsimp [φ₁]; ring],
        cHb hκ hg hg_ne ⟨hκ₁, hg₁⟩ ⟨hκ₁, hg₁⟩ j, surfacePairInner_def,
        ← iAdd (iint (by fun_prop) 0 1)
          (iint (by dsimp only [φ₁]; fun_prop (disch := intro s; exact hg_ne s)) 0 1)]
      refine ieqS (by dsimp only [φ₁, ψ₂]; fun_prop (disch := intro s; exact hg_ne s))
        (by dsimp only [φ₁]; fun_prop (disch := intro s; exact hg_ne s)) (fun s ↦ ?_)
        (iDDa hg hψ₂c hdτc')
      simp only [constraintGradVec_fst_apply, constraintGradVec_snd_apply, φ₁, ψ₂, dτj]
      field_simp [hg_ne s]; ring
  have hsnd_eq : (fun τ ↦ (cCon (K τ) (G τ)).2) = fun τ ↦ rAng (K τ) (G τ) 1 - 2 * π :=
    funext fun _ ↦ by simp [closureConstraint_snd, surfaceIntegral_def, reconstructedAngle_def,
      mul_comm]
  refine ⟨fun j ↦ (hfst j).1,
    fun δ ↦ by rw [hsnd_eq]; exact ((hθ_d 1 δ).sub_const _).differentiableAt,
    fun j ↦ (hfst j).2.1, ?_, fun j ↦ (hfst j).2.2, ?_⟩
  · rw [hsnd_eq]; refine (((hθ_d 1 0).congr_deriv (hθ'0 1)).sub_const (2 * π)).congr_deriv ?_
    rw [surfaceAntideriv_def, surfacePairInner_def]; exact iCongr fun _ _ ↦ by simp; ring
  · rw [show (fun δ ↦ deriv (fun τ ↦ (cCon (K τ) (G τ)).2) δ) = fun δ ↦ θ' δ 1 from
      funext fun δ ↦ by rw [hsnd_eq, deriv_sub_const, (hθ_d 1 δ).deriv]]
    refine ((hθ'_d 1 0).congr_deriv (hθ''0 1)).congr_deriv ?_
    simp only [surfaceAntideriv_def, surfacePairInner_def, constraintGrad₃_fst_apply,
      constraintGrad₃_snd_apply, constraintHessian₃_fst_apply, constraintHessian₃_snd_apply,
      smul_eq_mul]
    rw [← iAdd (iint (by fun_prop (disch := intro s; exact hg_ne s)) 0 1)
      (iint (by fun_prop (disch := intro s; exact hg_ne s)) 0 1)]
    exact iCongr fun s _ ↦ by field_simp [hg_ne s]; ring

section ClosurePerturb
variable {κ g κ₁ g₁ κ₂ g₂ : ℝ → ℝ} (hκ : Continuous κ) (hg : Continuous g)
  (hκ₁ : Continuous κ₁) (hg₁ : Continuous g₁) (hκ₂ : Continuous κ₂) (hg₂ : Continuous g₂)
  (hg_ne : ∀ s, g s ≠ 0)
include hκ hg hκ₁ hg₁ hκ₂ hg₂ hg_ne

/-- First $\delta$-derivative of the planar closure constraint component along `quadPerturb`. -/
theorem hasDerivAt_closureConstraint_fst (j : Fin 2) :
    HasDerivAt (fun δ ↦ ((cCon (qP κ κ₁ κ₂ δ) (qP g g₁ g₂ δ)).1) j)
      (pIn g (κ₁, g₁) (cGV κ g j)) 0 :=
  (genClosureDeriv (p2_qP hκ hκ₁ hκ₂) (p2_qP hg hg₁ hg₂) hg_ne).2.2.1 j
/-- First $\delta$-derivative of the total-curvature constraint along `quadPerturb`. -/
theorem hasDerivAt_closureConstraint_snd :
    HasDerivAt (fun δ ↦ (cCon (qP κ κ₁ κ₂ δ) (qP g g₁ g₂ δ)).2) (pIn g (κ₁, g₁) (cG₃ κ g)) 0 :=
  (genClosureDeriv (p2_qP hκ hκ₁ hκ₂) (p2_qP hg hg₁ hg₂) hg_ne).2.2.2.1
/-- Second $\delta$-derivative of the planar closure constraint component along `quadPerturb`. -/
theorem hasDerivAt_deriv_closureConstraint_fst (j : Fin 2) :
    HasDerivAt (fun δ ↦ deriv (fun τ ↦ ((cCon (qP κ κ₁ κ₂ τ) (qP g g₁ g₂ τ)).1) j) δ)
      (pIn g (κ₂, g₂) (cGV κ g j) + pIn g (cHV κ g j (κ₁, g₁)) (κ₁, g₁)) 0 :=
  (genClosureDeriv (p2_qP hκ hκ₁ hκ₂) (p2_qP hg hg₁ hg₂) hg_ne).2.2.2.2.1 j
/-- Second $\delta$-derivative of the total-curvature constraint along `quadPerturb`. -/
theorem hasDerivAt_deriv_closureConstraint_snd :
    HasDerivAt (fun δ ↦ deriv (fun τ ↦ (cCon (qP κ κ₁ κ₂ τ) (qP g g₁ g₂ τ)).2) δ)
      (pIn g (κ₂, g₂) (cG₃ κ g) + pIn g (cH₃ g (κ₁, g₁)) (κ₁, g₁)) 0 :=
  (genClosureDeriv (p2_qP hκ hκ₁ hκ₂) (p2_qP hg hg₁ hg₂) hg_ne).2.2.2.2.2
/-- Differentiability in $\delta$ of both components of `closureConstraint` along `quadPerturb`. -/
theorem differentiableAt_closureConstraint_quadPerturb :
    (∀ (j : Fin 2) (δ : ℝ),
      DifferentiableAt ℝ (fun τ ↦ ((cCon (qP κ κ₁ κ₂ τ) (qP g g₁ g₂ τ)).1) j) δ) ∧
    ∀ δ : ℝ, DifferentiableAt ℝ (fun τ ↦ (cCon (qP κ κ₁ κ₂ τ) (qP g g₁ g₂ τ)).2) δ := by
  have h := genClosureDeriv (p2_qP hκ hκ₁ hκ₂) (p2_qP hg hg₁ hg₂) hg_ne
  exact ⟨h.1, h.2.1⟩
end ClosurePerturb

private lemma hd_fst_uncurry {F : ℝ → ℝ → ℝ} {n : WithTop ℕ∞} (hF : ContDiff ℝ (n + 1) F.uncurry) :
    ContDiff ℝ n (Function.uncurry fun δ s ↦ deriv (F · s) δ) ∧
      ∀ s δ, HasDerivAt (F · s) (deriv (F · s) δ) δ := by
  let ap := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))
  have hd (s δ : ℝ) : HasDerivAt (F · s) (ap (fderiv ℝ F.uncurry (δ, s))) δ := by
    change HasDerivAt (F.uncurry ∘ (·, s)) _ δ
    exact (hF.differentiable (by simp) (δ, s)).hasFDerivAt.comp_hasDerivAt δ
      ((hasDerivAt_id δ).prodMk (hasDerivAt_const δ s))
  have heq : (Function.uncurry fun δ s ↦ deriv (F · s) δ) = ap ∘ fderiv ℝ F.uncurry :=
    funext fun ⟨δ, s⟩ ↦ (hd s δ).deriv
  exact ⟨heq ▸ ap.contDiff.comp (hF.fderiv_right le_rfl),
    fun s δ ↦ (hd s δ).congr_deriv (hd s δ).deriv.symm⟩

private lemma p2_cd2 {F : ℝ → ℝ → ℝ} {u : ℝ → ℝ} (hu0 : F 0 = u) (hF : ContDiff ℝ 2 F.uncurry) :
    P2 F u (fun s ↦ deriv (F · s) 0) (fun s ↦ deriv (fun δ ↦ deriv (F · s) δ) 0) := by
  obtain ⟨hF', hd1⟩ := hd_fst_uncurry (n := 1) hF
  obtain ⟨hF'', hd2⟩ := hd_fst_uncurry (n := 0) hF'
  exact ⟨_, _, hF.continuous, hF'.continuous, hF''.continuous, hd1, hd2, hu0, rfl, rfl⟩

/-- First and second $\delta$-derivatives of `closureConstraint` at $\delta = 0$ along any $C^2$
two-parameter perturbation family $(\kappa_f(\delta, s), g_f(\delta, s))$. -/
theorem hasDerivAt_closureConstraint_contDiff {κf gf : ℝ → ℝ → ℝ} {κ g : ℝ → ℝ}
    (hκ0 : κf 0 = κ) (hg0 : gf 0 = g) (hg_ne : ∀ s, g s ≠ 0)
    (hκf : ContDiff ℝ 2 κf.uncurry) (hgf : ContDiff ℝ 2 gf.uncurry) :
    let U₁ : PairFn := (fun s ↦ deriv (κf · s) 0, fun s ↦ deriv (gf · s) 0)
    let U₂ : PairFn := (fun s ↦ deriv (fun δ ↦ deriv (κf · s) δ) 0,
      fun s ↦ deriv (fun δ ↦ deriv (gf · s) δ) 0)
    (∀ j : Fin 2, HasDerivAt (fun δ ↦ ((cCon (κf δ) (gf δ)).1) j) (pIn g U₁ (cGV κ g j)) 0) ∧
      HasDerivAt (fun δ ↦ (cCon (κf δ) (gf δ)).2) (pIn g U₁ (cG₃ κ g)) 0 ∧
      (∀ j : Fin 2, HasDerivAt (fun δ ↦ deriv (fun τ ↦ ((cCon (κf τ) (gf τ)).1) j) δ)
        (pIn g U₂ (cGV κ g j) + pIn g (cHV κ g j U₁) U₁) 0) ∧
      HasDerivAt (fun δ ↦ deriv (fun τ ↦ (cCon (κf τ) (gf τ)).2) δ)
        (pIn g U₂ (cG₃ κ g) + pIn g (cH₃ g U₁) U₁) 0 := by
  intro U₁ U₂
  obtain ⟨-, -, h1, h2, h3, h4⟩ := genClosureDeriv (p2_cd2 hκ0 hκf) (p2_cd2 hg0 hgf) hg_ne
  exact ⟨h1, h2, h3, h4⟩

/-- Unrepaired planar constraint Hessian expression with sign and factor discrepancies. -/
noncomputable def paperConstraintHessianVec (κ g : ℝ → ℝ) (j : Fin 2) (U₁ : PairFn) : PairFn :=
  let θ := rAng κ g; let τj := fun u ↦ (angT (θ u) j : ℝ)
  let dτj := fun u ↦ (deriv angT (θ u) j : ℝ)
  let M3 s := sAdj g (fun u ↦ τj u * sAnti g U₁.1 u) s +
    sAdj g (fun u ↦ τj u * sAnti g (fun r ↦ (κ r / g r) * U₁.2 r) u) s
  (fun s ↦ -(1 / (2 * g s)) * sAdj g dτj s * U₁.2 s - (dτj s / (2 * g s)) * sAnti g U₁.2 s + M3 s,
   fun s ↦ -(1 / (2 * g s)) * sAdj g dτj s * U₁.1 s +
      (2 / g s ^ 2) * (κ s * sAdj g dτj s + τj s) * U₁.2 s -
      (sAdj g (fun u ↦ (dτj u / (2 * g u)) * U₁.1 u) s +
        (dτj s / g s) * sAnti g (fun u ↦ (κ u / (2 * g u)) * U₁.2 u) s +
        (κ s / (2 * g s)) * sAdj g (fun u ↦ (dτj u / g u) * U₁.2 u) s) + (κ s / g s) * M3 s)
/-- Unrepaired third constraint Hessian expression $(-\frac{1}{2}v_1, -\frac{1}{2}u_1)$. -/
noncomputable def paperConstraintHessian₃ (U₁ : PairFn) : PairFn :=
  (fun s ↦ -(1 / 2 : ℝ) * U₁.2 s, fun s ↦ -(1 / 2 : ℝ) * U₁.1 s)
local notation "pCHV" => paperConstraintHessianVec
local notation "pCH₃" => paperConstraintHessian₃

private lemma cti : (∀ s, rAng κ₀ g₀ s = 2 * π * s) ∧
    (∀ a b, (∫ s in (0 : ℝ)..1, (a + b * Real.cos (2 * π * s))) = a) ∧
    ∀ s, sAdj g₀ (fun u ↦ dτ (rAng κ₀ g₀ u) 0) s = (1 - Real.cos (2 * π * s)) / (2 * π) := by
  have hθ (u : ℝ) : rAng κ₀ g₀ u = 2 * π * u := by simp [reconstructedAngle_def, κ₀, g₀]; ring
  have hd0 (u : ℝ) : HasDerivAt (fun x ↦ unitPerimeterCircle x 0) (Real.cos (2 * π * u)) u :=
    (proj2 0).hasFDerivAt.comp_hasDerivAt u (hasDerivAt_unitPerimeterCircle u)
  have hd1 (u : ℝ) : HasDerivAt (fun x ↦ -unitPerimeterCircle x 1) (-Real.sin (2 * π * u)) u :=
    ((proj2 1).hasFDerivAt.comp_hasDerivAt u (hasDerivAt_unitPerimeterCircle u)).neg
  have hcos0 : (∫ s in (0 : ℝ)..1, Real.cos (2 * π * s)) = 0 := by
    rw [iFTC (fun u _ ↦ hd0 u) (iint (by fun_prop) 0 1)]; simp [unitPerimeterCircle_apply_zero]
  have hDa0 (s : ℝ) : sAdj g₀ (fun u ↦ dτ (rAng κ₀ g₀ u) 0) s =
      (1 - Real.cos (2 * π * s)) / (2 * π) := by
    simp only [surfaceAntiderivAdj_def, g₀, dτ, hθ, deriv_angleTangent, one_smul, PiLp.neg_apply,
      angleNormal_apply_zero]; rw [iFTC (fun u _ ↦ hd1 u) (iint (by fun_prop) s 1)]
    simp only [unitPerimeterCircle_apply_one, mul_one, Real.cos_two_pi]; ring
  exact ⟨hθ, fun a b ↦ by
      rw [iAdd intervalIntegrable_const (iint (by fun_prop) 0 1), iConst, iCMul, hcos0]; simp,
    hDa0⟩

/-- Closed-circle evaluation on `unitPerimeterCircle` with $U_1 = (-2\pi, 1)$, $U_2 = (4\pi, 0)$:
`constraintHessianVec` and `constraintHessian₃` give $-2$ and $-4\pi$, whereas
`paperConstraintHessianVec` gives $+3$ and `paperConstraintHessian₃` gives $+2\pi$. -/
theorem constraintHessian_circleScale_errata :
    let U₁ : PairFn := (fun _ ↦ -2 * π, fun _ ↦ 1); let U₂ : PairFn := (fun _ ↦ 4 * π, fun _ ↦ 0)
    pIn (fun _ ↦ 1) U₂ (cG₁ (fun _ ↦ 2 * π) (fun _ ↦ 1)) = 2 ∧
      pIn (fun _ ↦ 1) (cHV (fun _ ↦ 2 * π) (fun _ ↦ 1) 0 U₁) U₁ = -2 ∧
      pIn (fun _ ↦ 1) (pCHV (fun _ ↦ 2 * π) (fun _ ↦ 1) 0 U₁) U₁ = 3 ∧
      pIn (fun _ ↦ 1) U₂ (cG₃ (fun _ ↦ 2 * π) (fun _ ↦ 1)) = 4 * π ∧
      pIn (fun _ ↦ 1) (cH₃ (fun _ ↦ 1) U₁) U₁ = -4 * π ∧
      pIn (fun _ ↦ 1) (pCH₃ U₁) U₁ = 2 * π := by
  intro U₁ U₂; obtain ⟨hθ, int_lin, hDadj0⟩ := cti
  have hDc (c u : ℝ) : sAnti g₀ (fun _ ↦ c) u = c * u := by
    simp only [surfaceAntideriv_def, g₀, iConst, sub_zero, smul_eq_mul]; ring
  have hDa (c s : ℝ) : sAdj g₀ (fun u ↦ c * dτ (rAng κ₀ g₀ u) 0) s =
      c * ((1 - Real.cos (2 * π * s)) / (2 * π)) := by
    rw [surfaceAntiderivAdj_def]; simp only [g₀, one_smul, iCMul]
    exact congrArg (c * ·) (by simpa [surfaceAntiderivAdj_def, g₀] using hDadj0 s)
  have hP1 : pIn g₀ U₂ (cG₁ κ₀ g₀) = 2 := by
    rw [surfacePairInner_def, iCongr fun s _ ↦ show (U₂.1 s * (cG₁ κ₀ g₀).1 s +
      U₂.2 s * (cG₁ κ₀ g₀).2 s) * g₀ s = 2 + (-2) * Real.cos (2 * π * s) by
        rw [constraintGradVec_fst_apply, hDadj0 s]; simp only [U₂, g₀]
        field_simp [Real.two_pi_pos.ne']; ring, int_lin]
  have hH1 : pIn g₀ (cHV κ₀ g₀ 0 U₁) U₁ = -2 := by
    rw [cHb continuous_const continuous_const (fun _ ↦ one_ne_zero)
      ⟨continuous_const, continuous_const⟩ ⟨continuous_const, continuous_const⟩ 0]
    have hD0 (s : ℝ) : sAnti g₀ (fun u ↦ U₁.1 u + (κ₀ u / g₀ u) * U₁.2 u) s = 0 := by
      simp [surfaceAntideriv_def, U₁, κ₀, g₀]
    rw [iCongr fun s _ ↦ show _ = (-2 : ℝ) + 2 * Real.cos (2 * π * s) by
      rw [hD0 s, hDadj0 s]; simp only [U₁]; field_simp [Real.two_pi_pos.ne']; ring, int_lin]
  have hpH1 : pIn g₀ (pCHV κ₀ g₀ 0 U₁) U₁ = 3 := by
    have hM3 (s : ℝ) : sAdj g₀ (fun u ↦ τc (rAng κ₀ g₀ u) 0 * sAnti g₀ U₁.1 u) s +
        sAdj g₀ (fun u ↦ τc (rAng κ₀ g₀ u) 0 *
          sAnti g₀ (fun r ↦ (κ₀ r / g₀ r) * U₁.2 r) u) s = 0 := by
      rw [surfaceAntiderivAdj_def, surfaceAntiderivAdj_def, show (fun u ↦ g₀ u •
        (τc (rAng κ₀ g₀ u) 0 * sAnti g₀ (fun r ↦ (κ₀ r / g₀ r) * U₁.2 r) u)) = fun u ↦ -(g₀ u •
        (τc (rAng κ₀ g₀ u) 0 * sAnti g₀ U₁.1 u)) from funext fun _ ↦ by
          simp only [U₁, κ₀, g₀, div_one, mul_one, hDc, one_smul]; ring, iNeg, add_neg_cancel]
    rw [surfacePairInner_def, iCongr fun s _ ↦ show ((pCHV κ₀ g₀ 0 U₁).1 s * U₁.1 s +
      (pCHV κ₀ g₀ 0 U₁).2 s * U₁.2 s) * g₀ s = 3 + (-1) * Real.cos (2 * π * s) by
        dsimp only [paperConstraintHessianVec]; rw [hM3 s, hDadj0 s, show
          (fun u ↦ (dτ (rAng κ₀ g₀ u) 0 / (2 * g₀ u)) * U₁.1 u) = fun u ↦ (-π) *
            dτ (rAng κ₀ g₀ u) 0 from funext fun _ ↦ by simp only [g₀, U₁]; ring, hDa (-π) s,
          show (fun u ↦ (dτ (rAng κ₀ g₀ u) 0 / g₀ u) * U₁.2 u) = fun u ↦ 1 * dτ (rAng κ₀ g₀ u) 0
            from funext fun _ ↦ by simp [g₀, U₁], hDa 1 s]
        simp only [U₁, κ₀, g₀, mul_one, div_one, hDc, hθ s, angleTangent_apply_zero]
        field_simp [Real.two_pi_pos.ne']; ring, int_lin]
  refine ⟨hP1, hH1, hpH1, ?_, ?_, ?_⟩ <;>
    (simp only [surfacePairInner_def, U₁, U₂, constraintGrad₃_fst_apply, constraintGrad₃_snd_apply,
      constraintHessian₃_fst_apply, constraintHessian₃_snd_apply, paperConstraintHessian₃, iConst,
      smul_eq_mul]; ring)

end Papers.arxiv_2501_15342
