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

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Papers.arxiv_2501_15342.FirstOrderEnergy
public import Papers.arxiv_2501_15342.TwoPointEnergy

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Canham–Helfrich Adhesion–Repulsion Energy and Near-Self-Intersection Analysis

Canham–Helfrich adhesion–repulsion energy with Lennard–Jones exponential screening, its
$L^2(\mathbb{S}, \mathrm{d}\sigma)$ gradient-flow normal velocity, distance critical-point
orthogonality, turning-radius bounds, Gaussian half-moments, equilibrium scaled separation
$\bar\ell_* = \sqrt{a^2 + 1/2}$, and opposing/parallel-line asymptotic integrals in
`arXiv:2501.15342v1` (*Quasisteady patterns in interfaces: Folding and Faceting* by Vinh Nguyen,
Keith Promislow, and Brian Wetton), formalized under standard Lean axioms.

## Main declarations

- `intrinsicMobilityOp_twoPointIntrinsicGrad`, `intrinsic_evolution_twoPointGradFlow_mobilityOp`:
  geometric mobility product representation $\mathcal{M}\mathcal{M}^\dagger \nabla_{\mathrm{I}}
  \mathcal{E}_{\mathrm{A}} = \mathcal{M}\nabla_{\mathrm{E}}\mathcal{E}_{\mathrm{A}}$ and co-moving
  intrinsic evolution $(\kappa_t, g_t) = -\mathcal{M}\mathcal{M}^\dagger \nabla_{\mathrm{I}}
  \mathcal{E}_{\mathrm{A}}$.
- `chaEnergy`, `chaEnergy_eq_surfaceIntegral`, `chaNormalVelocity`, `hasDerivAt_chaEnergy`:
  Canham–Helfrich adhesion–repulsion energy and its exact $L^2(\mathbb{S}, \mathrm{d}\sigma)$
  gradient-flow normal velocity.
- `ljKernel`, `ljMinDist`, `ljKernel_pos_iff`, `ljKernel_eq_zero_iff`, `ljKernel_neg_iff`,
  `hasDerivAt_ljKernel`, `deriv_ljKernel`, `deriv_ljKernel_eq_zero_iff`, `ljKernel_ljMinDist`,
  `ljKernel_ljMinDist_lt`, `ljKernel_lt_zero_val`, `tendsto_ljKernel_atTop`: Lennard–Jones
  exponential screening potential and its full analytic characterization.
- `inner_twoPointDisp_tangent_eq_zero_of_isLocalExtr`,
  `inner_twoPointDisp_tangent_eq_zero_of_isLocalMin`,
  `abs_inner_planarCurveNormal_eq_one_of_isLocalExtr`, `turning_radius_of_angleNormal_opposing`,
  `turning_radius_unitSpeed_of_angleNormal_opposing`, `turning_radius_planarCurve_arclength`,
  `turning_radius_planarCurve_unitSpeed`, `turning_radius_unitPerimeterCircle_sharp`: critical-point
  orthogonality and turning-radius lower bound $\pi / \kappa_M$.
- `gaussianHalfMoment`, `gaussianHalfMoment_zero`, `gaussianHalfMoment_one`,
  `gaussianHalfMoment_one_div_zero`, `gaussianHalfMoment_one_pos_and_lt_zero`,
  `ljEquilibriumScaledSep`, `ljEquilibriumScaledSep_eq`, `integral_opposingLineForce`,
  `integral_opposingLineForce_factor`, `integral_opposingLineForce_eq_zero_iff`,
  `integral_opposingLineForce_pos_iff`, `integral_opposingLineForce_neg_iff`,
  `integral_parallelLineDensity`, `chaNormalVelocity_of_curveLength_eq`: half-line Gaussian moments
  and opposing/parallel-line asymptotics.

## Source correspondence

Section 5.1 (`IA.tex:970-980`, `\eqref{e:Adh-In_grad}`, `\eqref{e:Adh-GV}`), Section 5.2
(`IA.tex:1013-1033`, `\eqref{e:CHA-Energy}`, `\eqref{e:LJ}`, `\eqref{e:CHA-GF}`), and Section 5.3
(`IA.tex:1035-1065`).

## Formalization Notes

In `arXiv:2501.15342v1` (`\eqref{e:CHA-GF}`, `IA.tex:1032`), the perimeter penalty coefficient from
`\eqref{e:CHA-Energy}` is denoted $\sigma$ instead of $\beta$.
-/

@[expose] public section

namespace Papers.arxiv_2501_15342

open EuclideanGeometry Filter Function Set intervalIntegral
open MeasureTheory (IntegrableOn volume integral_Ioi_of_hasDerivAt_of_tendsto'
  integral_comp_mul_left_Ioi setIntegral_congr_fun)
open scoped ContDiff RealInnerProductSpace Topology

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "CDiff" => ContDiff ℝ
local notation "DiffAt" => DifferentiableAt ℝ
local notation "evAll" => Eventually.of_forall
local notation "pSp" => planarCurveSpeed
local notation "pT" => planarCurveTangent
local notation "pN" => planarCurveNormal
local notation "pK" => planarCurveCurv
local notation "sG" => surfaceGrad
local notation "sL" => surfaceLaplacian
local notation "sH" => surfaceHelmholtz
local notation "sI" => surfaceIntegral
local notation "sp_ne0" => planarCurveSpeed_ne_zero_iff
local notation "in_tn" => inner_planarCurveTangent_planarCurveNormal
local notation "in_sl" => real_inner_smul_left
local notation "in_sr" => real_inner_smul_right
local notation "in_sq" => real_inner_self_eq_norm_sq
local notation "sGr" => surfaceGrad_real_apply

section Helpers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma hd1 {f : ℝ → E} (hf : CDiff 1 f) (x : ℝ) : HasDerivAt f (deriv f x) x :=
  (hf.differentiable one_ne_zero x).hasDerivAt
private lemma cd11 {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {f : D → E}
    (hf : CDiff 2 f) : CDiff (1 + 1) f := by convert hf using 2; norm_num
private lemma cd02 {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {f : D → E}
    (hf : CDiff 2 f) : CDiff (0 + 2) f := by convert hf using 2; norm_num
private lemma cd01 {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {f : D → E}
    (hf : CDiff 1 f) : CDiff (0 + 1) f := by convert hf using 2; norm_num
private lemma dfst {G : ℝ → ℝ → E} {s t : ℝ} (hG : DiffAt (uncurry G) (s, t)) :
    HasDerivAt (G · t) (fderiv ℝ (uncurry G) (s, t) (1, 0)) s := by
  change HasDerivAt ((uncurry G) ∘ (·, t)) _ s
  exact hG.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s t))
private lemma dsnd {G : ℝ → ℝ → E} {s t : ℝ} (hG : DiffAt (uncurry G) (s, t)) :
    HasDerivAt (G s) (fderiv ℝ (uncurry G) (s, t) (0, 1)) t := by
  change HasDerivAt ((uncurry G) ∘ (s, ·)) _ t
  exact hG.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id' t))
private lemma cDeriv₁ {n : WithTop ℕ∞} {G : ℝ → ℝ → E} (hG : CDiff (n + 1) (uncurry G)) :
    CDiff n (uncurry fun s t ↦ deriv (G · t) s) := by
  convert (hG.fderiv_right le_rfl).clm_apply (contDiff_const (c := ((1 : ℝ), (0 : ℝ)))) using 1
  ext ⟨s, t⟩; exact (dfst (hG.differentiable (by simp) (s, t))).deriv
private lemma cDeriv₂ {n : WithTop ℕ∞} {G : ℝ → ℝ → E} (hG : CDiff (n + 1) (uncurry G)) :
    CDiff n (uncurry fun s t ↦ deriv (G s) t) := by
  convert (hG.fderiv_right le_rfl).clm_apply (contDiff_const (c := ((0 : ℝ), (1 : ℝ)))) using 1
  ext ⟨s, t⟩; exact (dsnd (hG.differentiable (by simp) (s, t))).deriv
private lemma cSlice₁ {n : WithTop ℕ∞} {G : ℝ → ℝ → E} (hG : CDiff n (uncurry G)) (t : ℝ) :
    CDiff n (G · t) := hG.comp (contDiff_id.prodMk contDiff_const)
private lemma cSlice₂ {n : WithTop ℕ∞} {G : ℝ → ℝ → E} (hG : CDiff n (uncurry G)) (s : ℝ) :
    CDiff n (G s) := hG.comp (contDiff_const.prodMk contDiff_id)
private lemma hasDerivAt_int {F F' : ℝ → ℝ → E} {a b t₀ : ℝ} (hF : Continuous (uncurry F))
    (hF' : Continuous (uncurry F')) (hd : ∀ t s, HasDerivAt (F · s) (F' t s) t) :
    HasDerivAt (fun t ↦ ∫ s in a..b, F t s) (∫ s in a..b, F' t₀ s) t₀ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := t₀ - 1) (b := t₀ + 1) |>.prod
    (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn hF'.continuousOn
  have hFc (t : ℝ) : Continuous (F t) := hF.comp (continuous_const.prodMk continuous_id)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Icc_mem_nhds (by linarith) (by linarith)) (evAll fun t ↦ (hFc t).aestronglyMeasurable)
    ((hFc t₀).intervalIntegrable a b)
    (hF'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (evAll fun s hs t ht ↦ hC (t, s) ⟨ht, uIoc_subset_uIcc hs⟩)
    intervalIntegrable_const (evAll fun s _ t _ ↦ hd t s)).2
private lemma icongr {f₁ f₂ : ℝ → ℝ} (h : ∀ s, f₁ s = f₂ s) :
    (∫ s in (0 : ℝ)..1, f₁ s) = ∫ s in (0 : ℝ)..1, f₂ s := integral_congr fun s _ ↦ h s
private lemma inner_fin2 (u v : E2) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring
end Helpers

/-! ### 1. Geometric mobility bridge, Canham–Helfrich adhesion–repulsion energy, and LJ kernel -/

/-- Geometric mobility product identity
$\mathcal{M}\mathcal{M}^\dagger \nabla_{\mathrm{I}}\mathcal{E}_{\mathrm{A}} =
\mathcal{M}\nabla_{\mathrm{E}}\mathcal{E}_{\mathrm{A}}$ for the two-point intrinsic gradient. -/
theorem intrinsicMobilityOp_twoPointIntrinsicGrad {A : ℝ → ℝ} {γ : ℝ → E2} (hA : CDiff 1 A)
    (hγ : CDiff 3 γ) (hreg : ∀ s, deriv γ s ≠ 0) :
    intrinsicMobilityOp (pK γ) (pSp γ) (twoPointIntrinsicGrad A γ) =
      extrinsicToIntrinsic (pK γ) (pSp γ) (twoPointExtrinsicGrad A γ) := by
  rw [intrinsicMobilityOp_def, extrinsicToIntrinsicAdj_twoPointIntrinsicGrad hA hγ hreg]

/-- Co-moving intrinsic $(\kappa_t, g_t)$ evolution along the two-point gradient flow via
`intrinsicMobilityOp`:
$(\kappa_t, g_t) = -\mathcal{M}\mathcal{M}^\dagger \nabla_{\mathrm{I}}\mathcal{E}_{\mathrm{A}}$. -/
theorem intrinsic_evolution_twoPointGradFlow_mobilityOp {A : ℝ → ℝ} {γ : ℝ → ℝ → E2} {t₀ : ℝ}
    (hA : CDiff 1 A) (hγ : CDiff 3 (uncurry γ)) (hreg : ∀ s t, deriv (γ · t) s ≠ 0)
    (hvel : ∀ s, deriv (γ s) t₀ = twoPointNormalVelocity A (γ · t₀) s • pN (γ · t₀) s) :
    (fun s ↦ deriv (fun t ↦ pK (γ · t) s) t₀, fun s ↦ deriv (fun t ↦ pSp (γ · t) s) t₀) =
      -intrinsicMobilityOp (pK (γ · t₀)) (pSp (γ · t₀)) (twoPointIntrinsicGrad A (γ · t₀)) := by
  rw [intrinsicMobilityOp_twoPointIntrinsicGrad hA (cSlice₁ hγ t₀) (fun s ↦ hreg s t₀)]
  exact intrinsic_evolution_twoPointGradFlow_comoving hγ hreg hvel

/-- Canham–Helfrich adhesion–repulsion energy:
$\mathcal{E}_{\mathrm{CHA}}(\gamma) = \mathcal{E}_{\mathrm{A}}(\gamma) +
\frac{\beta}{2}(|\Gamma| - \rho L_0)^2 + \int_0^1 \frac{\varepsilon}{2}\kappa^2 g\,\mathrm{d}s$.
-/
noncomputable def chaEnergy (A : ℝ → ℝ) (β ρ L₀ ε : ℝ) (γ : ℝ → E2) : ℝ :=
  twoPointEnergy A γ + β / 2 * (curveLength (pSp γ) - ρ * L₀) ^ 2 +
    ∫ s in (0 : ℝ)..1, (ε / 2 * pK γ s ^ 2) * pSp γ s
lemma chaEnergy_def (A : ℝ → ℝ) (β ρ L₀ ε : ℝ) (γ : ℝ → E2) : chaEnergy A β ρ L₀ ε γ =
    twoPointEnergy A γ + β / 2 * (curveLength (pSp γ) - ρ * L₀) ^ 2 +
      ∫ s in (0 : ℝ)..1, (ε / 2 * pK γ s ^ 2) * pSp γ s := rfl
/-- Surface-integral representation of `chaEnergy`. -/
theorem chaEnergy_eq_surfaceIntegral (A : ℝ → ℝ) (β ρ L₀ ε : ℝ) (γ : ℝ → E2) :
    chaEnergy A β ρ L₀ ε γ = twoPointEnergy A γ + β / 2 * (curveLength (pSp γ) - ρ * L₀) ^ 2 +
      sI (pSp γ) (fun s ↦ ε / 2 * pK γ s ^ 2) := by
  simp only [chaEnergy_def, surfaceIntegral_def, smul_eq_mul, mul_comm]

/-- Lennard–Jones exponential screening kernel:
$\mathrm{A}(\ell) = A_0 \left(1 - \frac{\ell}{a^2 \ell_*^2}\right) e^{-\ell / \ell_*^2}$. -/
noncomputable def ljKernel (A₀ a ℓs ℓ : ℝ) : ℝ :=
  A₀ * (1 - ℓ / (a ^ 2 * ℓs ^ 2)) * Real.exp (-ℓ / ℓs ^ 2)
lemma ljKernel_def (A₀ a ℓs ℓ : ℝ) :
    ljKernel A₀ a ℓs ℓ = A₀ * (1 - ℓ / (a ^ 2 * ℓs ^ 2)) * Real.exp (-ℓ / ℓs ^ 2) := rfl
@[simp] lemma ljKernel_zero (A₀ a ℓs : ℝ) : ljKernel A₀ a ℓs 0 = A₀ := by simp [ljKernel_def]
/-- Smoothness of `ljKernel A₀ a ℓs`. -/
lemma contDiff_ljKernel {n : WithTop ℕ∞} (A₀ a ℓs : ℝ) : CDiff n (ljKernel A₀ a ℓs) :=
  ((contDiff_const.mul (contDiff_const.sub (contDiff_id.div_const _))).mul
    (Real.contDiff_exp.comp (contDiff_id.neg.div_const _)))
/-- Squared separation achieving the unique minimum of `ljKernel`: $\ell_{\min} = \ell_*^2(1+a^2)$.
-/
def ljMinDist (a ℓs : ℝ) : ℝ := ℓs ^ 2 * (1 + a ^ 2)
lemma ljMinDist_def (a ℓs : ℝ) : ljMinDist a ℓs = ℓs ^ 2 * (1 + a ^ 2) := rfl
lemma ljMinDist_pos (a : ℝ) {ℓs : ℝ} (hℓs : 0 < ℓs) : 0 < ljMinDist a ℓs :=
  mul_pos (sq_pos_of_pos hℓs) (by positivity)

section LJProperties
variable {A₀ a ℓs : ℝ}

/-- Sign characterization: `ljKernel A₀ a ℓs ℓ > 0` iff $\ell < a^2 \ell_*^2$. -/
theorem ljKernel_pos_iff (hA₀ : 0 < A₀) (ha : a ≠ 0) (hℓs : 0 < ℓs) (ℓ : ℝ) :
    0 < ljKernel A₀ a ℓs ℓ ↔ ℓ < a ^ 2 * ℓs ^ 2 := by
  have hd : 0 < a ^ 2 * ℓs ^ 2 := mul_pos (sq_pos_of_ne_zero ha) (sq_pos_of_pos hℓs)
  rw [ljKernel_def, mul_pos_iff_of_pos_right (Real.exp_pos _), mul_pos_iff_of_pos_left hA₀,
    sub_pos, div_lt_one hd]
/-- Zero locus: `ljKernel A₀ a ℓs ℓ = 0` iff $\ell = a^2 \ell_*^2$. -/
theorem ljKernel_eq_zero_iff (hA₀ : A₀ ≠ 0) (ha : a ≠ 0) (hℓs : ℓs ≠ 0) (ℓ : ℝ) :
    ljKernel A₀ a ℓs ℓ = 0 ↔ ℓ = a ^ 2 * ℓs ^ 2 := by
  have hd : a ^ 2 * ℓs ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 hℓs)
  rw [ljKernel_def, mul_eq_zero, or_iff_left (Real.exp_pos _).ne', mul_eq_zero, or_iff_right hA₀,
    sub_eq_zero, eq_comm, div_eq_one_iff_eq hd]
/-- Negativity locus: `ljKernel A₀ a ℓs ℓ < 0` iff $\ell > a^2 \ell_*^2$. -/
theorem ljKernel_neg_iff (hA₀ : 0 < A₀) (ha : a ≠ 0) (hℓs : 0 < ℓs) (ℓ : ℝ) :
    ljKernel A₀ a ℓs ℓ < 0 ↔ a ^ 2 * ℓs ^ 2 < ℓ := by
  have hd : 0 < a ^ 2 * ℓs ^ 2 := mul_pos (sq_pos_of_ne_zero ha) (sq_pos_of_pos hℓs)
  have h1 : ljKernel A₀ a ℓs ℓ < 0 ↔ 1 - ℓ / (a ^ 2 * ℓs ^ 2) < 0 := by
    rw [ljKernel_def, show A₀ * (1 - ℓ / (a ^ 2 * ℓs ^ 2)) * Real.exp (-ℓ / ℓs ^ 2) =
      (A₀ * Real.exp (-ℓ / ℓs ^ 2)) * (1 - ℓ / (a ^ 2 * ℓs ^ 2)) by ring]
    have hpos : 0 < A₀ * Real.exp (-ℓ / ℓs ^ 2) := mul_pos hA₀ (Real.exp_pos _)
    exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hpos h⟩
  rw [h1, sub_neg, one_lt_div hd]

/-- Exact derivative of the Lennard–Jones kernel. -/
theorem hasDerivAt_ljKernel (ha : a ≠ 0) (hℓs : ℓs ≠ 0) (ℓ : ℝ) :
    HasDerivAt (ljKernel A₀ a ℓs)
      (A₀ * (ℓ / (a ^ 2 * ℓs ^ 4) - (1 + a ^ 2) / (a ^ 2 * ℓs ^ 2)) *
        Real.exp (-ℓ / ℓs ^ 2)) ℓ := by
  have h1 : HasDerivAt (fun x ↦ A₀ * (1 - x / (a ^ 2 * ℓs ^ 2)))
      (A₀ * (-(1 / (a ^ 2 * ℓs ^ 2)))) ℓ :=
    (((hasDerivAt_id' ℓ).div_const (a ^ 2 * ℓs ^ 2)).const_sub 1).const_mul A₀
  have h2 : HasDerivAt (fun x ↦ Real.exp (-x / ℓs ^ 2))
      (Real.exp (-ℓ / ℓs ^ 2) * (-(1 / ℓs ^ 2))) ℓ :=
    ((hasDerivAt_id' ℓ).neg.div_const (ℓs ^ 2)).exp.congr_deriv (by simp [neg_div])
  refine (h1.mul h2).congr_deriv ?_; field_simp [ha, hℓs]; ring
/-- Derivative formula for `deriv (ljKernel A₀ a ℓs) ℓ`. -/
theorem deriv_ljKernel (ha : a ≠ 0) (hℓs : ℓs ≠ 0) (ℓ : ℝ) :
    deriv (ljKernel A₀ a ℓs) ℓ = A₀ * (ℓ / (a ^ 2 * ℓs ^ 4) - (1 + a ^ 2) / (a ^ 2 * ℓs ^ 2)) *
      Real.exp (-ℓ / ℓs ^ 2) := (hasDerivAt_ljKernel ha hℓs ℓ).deriv
/-- Unique critical point of `ljKernel`: $\mathrm{A}'(\ell) = 0 \iff \ell = \ell_{\min}$. -/
theorem deriv_ljKernel_eq_zero_iff (hA₀ : A₀ ≠ 0) (ha : a ≠ 0) (hℓs : ℓs ≠ 0) (ℓ : ℝ) :
    deriv (ljKernel A₀ a ℓs) ℓ = 0 ↔ ℓ = ljMinDist a ℓs := by
  rw [deriv_ljKernel ha hℓs ℓ, ljMinDist_def]
  simp only [mul_eq_zero, hA₀, (Real.exp_pos _).ne', false_or, or_false, sub_eq_zero]
  constructor <;> intro h
  · have h' := congrArg (· * (a ^ 2 * ℓs ^ 4)) h; field_simp [ha, hℓs] at h'; linarith
  · rw [h]; field_simp [ha, hℓs]

/-- Minimum value $\mathrm{A}(\ell_{\min}) = -A_0 a^{-2} e^{-1-a^2}$, independent of $\ell_*$. -/
theorem ljKernel_ljMinDist (ha : a ≠ 0) (hℓs : ℓs ≠ 0) :
    ljKernel A₀ a ℓs (ljMinDist a ℓs) = -A₀ * a⁻¹ ^ 2 * Real.exp (-1 - a ^ 2) := by
  rw [ljKernel_def, ljMinDist_def]
  have h1 : 1 - ℓs ^ 2 * (1 + a ^ 2) / (a ^ 2 * ℓs ^ 2) = -a⁻¹ ^ 2 := by field_simp [ha, hℓs]; ring
  have h2 : -(ℓs ^ 2 * (1 + a ^ 2)) / ℓs ^ 2 = -1 - a ^ 2 := by field_simp [hℓs]; ring
  rw [h1, h2]; ring

/-- Strict global minimum of `ljKernel` on $\mathbb{R}$ at `ljMinDist a ℓs`. -/
theorem ljKernel_ljMinDist_lt (hA₀ : 0 < A₀) (ha : a ≠ 0) (hℓs : 0 < ℓs) {ℓ : ℝ}
    (hℓ : ℓ ≠ ljMinDist a ℓs) : ljKernel A₀ a ℓs (ljMinDist a ℓs) < ljKernel A₀ a ℓs ℓ := by
  let u : ℝ := (ℓ - ljMinDist a ℓs) / ℓs ^ 2
  have hu : u ≠ 0 := div_ne_zero (sub_ne_zero.mpr hℓ) (pow_ne_zero 2 hℓs.ne')
  have hexp_eq : Real.exp (-1 - a ^ 2) = Real.exp (-ℓ / ℓs ^ 2) * Real.exp u := by
    rw [← Real.exp_add]; congr 1; dsimp only [u, ljMinDist]; field_simp [hℓs.ne']; ring
  have hdiff : ljKernel A₀ a ℓs ℓ - ljKernel A₀ a ℓs (ljMinDist a ℓs) =
      (A₀ / a ^ 2) * Real.exp (-ℓ / ℓs ^ 2) * (Real.exp u - (u + 1)) := by
    rw [ljKernel_def, ljKernel_ljMinDist ha hℓs.ne', hexp_eq]; dsimp only [u, ljMinDist]
    field_simp [ha, hℓs.ne']; ring
  have hpos : 0 < ljKernel A₀ a ℓs ℓ - ljKernel A₀ a ℓs (ljMinDist a ℓs) := by
    rw [hdiff]; exact mul_pos (mul_pos (div_pos hA₀ (sq_pos_of_ne_zero ha)) (Real.exp_pos _))
      (sub_pos.mpr (Real.add_one_lt_exp hu))
  linarith

/-- Strict global maximum of `ljKernel` on $[0, \infty)$ at $\ell = 0$ with value $A_0$. -/
theorem ljKernel_lt_zero_val (hA₀ : 0 < A₀) (ha : a ≠ 0) (hℓs : 0 < ℓs) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ljKernel A₀ a ℓs ℓ < A₀ := by
  have h1 : 1 - ℓ / (a ^ 2 * ℓs ^ 2) < 1 :=
    sub_lt_self 1 (div_pos hℓ (mul_pos (sq_pos_of_ne_zero ha) (sq_pos_of_pos hℓs)))
  have h2 : Real.exp (-ℓ / ℓs ^ 2) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hℓ) (sq_pos_of_pos hℓs))
  rw [ljKernel_def]
  rcases le_or_gt (1 - ℓ / (a ^ 2 * ℓs ^ 2)) 0 with hle | hpos
  · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hA₀.le hle)
      (Real.exp_pos _).le).trans_lt hA₀
  · calc A₀ * (1 - ℓ / (a ^ 2 * ℓs ^ 2)) * Real.exp (-ℓ / ℓs ^ 2)
        < A₀ * (1 - ℓ / (a ^ 2 * ℓs ^ 2)) * 1 := mul_lt_mul_of_pos_left h2 (mul_pos hA₀ hpos)
      _ < A₀ * 1 := by rw [mul_one]; exact mul_lt_mul_of_pos_left h1 hA₀
      _ = A₀ := mul_one A₀

/-- Exponential decay $\lim_{\ell \to \infty} \mathrm{A}(\ell) = 0$. -/
theorem tendsto_ljKernel_atTop (A₀ a : ℝ) {ℓs : ℝ} (hℓs : 0 < ℓs) :
    Tendsto (ljKernel A₀ a ℓs) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun ℓ : ℝ ↦ ℓ / ℓs ^ 2) atTop atTop :=
    Filter.Tendsto.atTop_div_const (sq_pos_of_pos hℓs) tendsto_id
  have ht0 := Real.tendsto_exp_neg_atTop_nhds_zero.comp hdiv
  have ht1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hdiv
  rw [show ljKernel A₀ a ℓs = fun ℓ ↦ A₀ * Real.exp (-(ℓ / ℓs ^ 2)) -
      (A₀ / a ^ 2) * ((ℓ / ℓs ^ 2) ^ 1 * Real.exp (-(ℓ / ℓs ^ 2))) from funext fun ℓ ↦ by
    rw [ljKernel_def, pow_one, neg_div]; ring]
  simpa using (ht0.const_mul A₀).sub (ht1.const_mul (A₀ / a ^ 2))
end LJProperties

/-- Normal velocity of the Canham–Helfrich adhesion–repulsion gradient flow:
$\mathbb{V}^n_{\mathrm{CHA}}(s) = \varepsilon \Delta_s \kappa(s) + (\varepsilon \kappa(s)^2 / 2 -
\mathrm{B}(s) - \beta (|\Gamma| - \rho L_0))\kappa(s) - \langle \mathbb{A}(s), n(s) \rangle$. -/
noncomputable def chaNormalVelocity (A : ℝ → ℝ) (β ρ L₀ ε : ℝ) (γ : ℝ → E2) (s : ℝ) : ℝ :=
  ε * sL (pSp γ) (pK γ) s + (ε * (pK γ s ^ 2 / 2) - twoPointScalarDensity A γ s -
    β * (curveLength (pSp γ) - ρ * L₀)) * pK γ s - ⟪twoPointForce A γ s, pN γ s⟫
lemma chaNormalVelocity_def (A : ℝ → ℝ) (β ρ L₀ ε : ℝ) (γ : ℝ → E2) (s : ℝ) :
    chaNormalVelocity A β ρ L₀ ε γ s = ε * sL (pSp γ) (pK γ) s + (ε * (pK γ s ^ 2 / 2) -
      twoPointScalarDensity A γ s - β * (curveLength (pSp γ) - ρ * L₀)) * pK γ s -
      ⟪twoPointForce A γ s, pN γ s⟫ := rfl

section CHAVariation
private lemma evolSpeedC2 {γ : ℝ → ℝ → E2} (hγ : CDiff 2 (uncurry γ))
    (hreg : ∀ s t, deriv (γ · t) s ≠ 0) : CDiff 1 (uncurry fun s t ↦ pSp (γ · t) s) ∧
      ∀ s t, HasDerivAt (fun τ ↦ pSp (γ · τ) s) (deriv (fun τ ↦ pSp (γ · τ) s) t) t := by
  have hg : CDiff 1 (uncurry fun s t ↦ pSp (γ · t) s) := by
    convert (cDeriv₁ (n := 1) (cd11 hγ)).norm ℝ (fun ⟨s, t⟩ ↦ hreg s t) using 1
    ext ⟨_, _⟩; exact planarCurveSpeed_def _ _
  exact ⟨hg, fun s t ↦ hd1 (cSlice₂ hg s) t⟩

private lemma evolFrameC3 {γ : ℝ → ℝ → E2} (hγ : CDiff 3 (uncurry γ))
    (hreg : ∀ s t, deriv (γ · t) s ≠ 0) :
    CDiff 2 (uncurry fun s t ↦ pSp (γ · t) s) ∧ CDiff 1 (uncurry fun s t ↦ pK (γ · t) s) := by
  have hd := cDeriv₁ (n := 2) hγ
  have hne : ∀ p : ℝ × ℝ, uncurry (fun s t ↦ pSp (γ · t) s) p ≠ 0 :=
    fun ⟨s, t⟩ ↦ (sp_ne0 _ _).mpr (hreg s t)
  have hg : CDiff 2 (uncurry fun s t ↦ pSp (γ · t) s) := by
    convert hd.norm ℝ (fun ⟨s, t⟩ ↦ hreg s t) using 1; ext ⟨_, _⟩; exact planarCurveSpeed_def _ _
  have hτ : CDiff 2 (uncurry fun s t ↦ pT (γ · t) s) := by
    convert (hg.inv hne).smul hd using 1; exact funext fun ⟨_, _⟩ ↦ planarCurveTangent_def _ _
  have hn : CDiff 2 (uncurry fun s t ↦ pN (γ · t) s) := by
    convert (contDiff_planarOutward90 (n := 2)).comp hτ using 1
    exact funext fun ⟨_, _⟩ ↦ planarCurveNormal_def _ _
  refine ⟨hg, ?_⟩
  convert ((hg.of_le one_le_two).inv hne).mul
    ((cDeriv₁ (n := 1) (cd11 hn)).inner ℝ (hτ.of_le one_le_two)) using 1
  ext ⟨_, _⟩; exact planarCurveCurv_def _ _

private lemma cSwap {G : ℝ → ℝ → ℝ} (h : CDiff 1 (uncurry G)) :
    Continuous (uncurry fun t s ↦ G s t) ∧ Continuous (uncurry fun t s ↦ deriv (G s) t) :=
  ⟨h.continuous.comp continuous_swap, (cDeriv₂ (n := 0) (cd01 h)).continuous.comp continuous_swap⟩

private lemma hasDerivAt_curveLength_vel {γ : ℝ → ℝ → E2} {Vn Vτ : ℝ → ℝ} {t₀ : ℝ}
    (hγ : CDiff 2 (uncurry γ)) (hreg : ∀ s t, deriv (γ · t) s ≠ 0) (hVn : CDiff 1 Vn)
    (hVτ : CDiff 1 Vτ) (hVτ_per : Periodic Vτ 1)
    (hvel : ∀ s, deriv (γ s) t₀ = Vn s • pN (γ · t₀) s + Vτ s • pT (γ · t₀) s) :
    HasDerivAt (fun t ↦ curveLength (pSp (γ · t)))
      (∫ s in (0 : ℝ)..1, pK (γ · t₀) s * Vn s * pSp (γ · t₀) s) t₀ := by
  obtain ⟨hg_cd, hgd⟩ := evolSpeedC2 hγ hreg
  obtain ⟨hgs_c, hdg_c⟩ := cSwap hg_cd
  have hdL := hasDerivAt_int (F := fun t s ↦ pSp (γ · t) s)
    (F' := fun t s ↦ deriv (fun τ ↦ pSp (γ · τ) s) t) hgs_c hdg_c (fun t s ↦ hgd s t) (a := 0)
    (b := 1) (t₀ := t₀)
  refine hdL.congr_deriv ?_
  have hγ₀ := cSlice₁ hγ t₀; have hreg₀ := fun u ↦ hreg u t₀
  have hgc := (contDiff_planarCurveSpeed (n := 1) (cd11 hγ₀) hreg₀).continuous
  have hi1 : IntervalIntegrable (fun s ↦ deriv Vτ s) volume 0 1 :=
    (hVτ.continuous_deriv le_rfl).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun s ↦ pK (γ · t₀) s * Vn s * pSp (γ · t₀) s) volume 0 1 :=
    (((contDiff_planarCurveCurv (n := 0) (cd02 hγ₀) hreg₀).continuous.mul hVn.continuous).mul
      hgc).intervalIntegrable 0 1
  have h0 : (∫ s in (0 : ℝ)..1, deriv Vτ s) = 0 := by
    rw [integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd1 hVτ s) hi1]
    simpa [sub_eq_zero] using hVτ_per 0
  have hpt (s : ℝ) : deriv (fun τ ↦ pSp (γ · τ) s) t₀ =
      deriv Vτ s + pK (γ · t₀) s * Vn s * pSp (γ · t₀) s := by
    rw [deriv_planarCurveSpeed_at_vel hγ hreg hVn hVτ hvel s, sGr, mul_add]
    have hdiv := mul_div_cancel₀ (deriv Vτ s) ((sp_ne0 (γ · t₀) s).mpr (hreg₀ s))
    linear_combination hdiv
  rw [icongr hpt, integral_add hi1 hi2, h0, zero_add]

private lemma hasDerivAt_bending_vel {γ : ℝ → ℝ → E2} {Vn Vτ : ℝ → ℝ} {t₀ : ℝ}
    (hγ : CDiff 3 (uncurry γ)) (hreg : ∀ s t, deriv (γ · t) s ≠ 0) (hγ_per : Periodic (γ · t₀) 1)
    (hκ0_cd : CDiff 2 (pK (γ · t₀))) (hVn : CDiff 2 Vn) (hVn_per : Periodic Vn 1)
    (hVτ : CDiff 1 Vτ) (hVτ_per : Periodic Vτ 1)
    (hvel : ∀ s, deriv (γ s) t₀ = Vn s • pN (γ · t₀) s + Vτ s • pT (γ · t₀) s) :
    HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..1, (1 / 2 * pK (γ · t) s ^ 2) * pSp (γ · t) s)
      (-∫ s in (0 : ℝ)..1, (sL (pSp (γ · t₀)) (pK (γ · t₀)) s + pK (γ · t₀) s ^ 2 / 2 *
        pK (γ · t₀) s) * Vn s * pSp (γ · t₀) s) t₀ := by
  obtain ⟨hg_cd, hκ_cd⟩ := evolFrameC3 hγ hreg
  obtain ⟨hκs_c, hdκ_c⟩ := cSwap hκ_cd
  obtain ⟨hgs_c, hdg_c⟩ := cSwap (hg_cd.of_le one_le_two)
  have hF_c : Continuous (uncurry fun t s ↦ (1 / 2 * pK (γ · t) s ^ 2) * pSp (γ · t) s) :=
    ((hκs_c.pow 2).const_mul (1 / 2 : ℝ)).mul hgs_c
  have hF'_c : Continuous (uncurry fun t s ↦ pK (γ · t) s * deriv (fun τ ↦ pK (γ · τ) s) t *
      pSp (γ · t) s + 1 / 2 * pK (γ · t) s ^ 2 * deriv (fun τ ↦ pSp (γ · τ) s) t) :=
    ((hκs_c.mul hdκ_c).mul hgs_c).add (((hκs_c.pow 2).const_mul (1 / 2 : ℝ)).mul hdg_c)
  have hd_bend := hasDerivAt_int (F := fun t s ↦ (1 / 2 * pK (γ · t) s ^ 2) * pSp (γ · t) s)
    (F' := fun t s ↦ pK (γ · t) s * deriv (fun τ ↦ pK (γ · τ) s) t * pSp (γ · t) s +
      1 / 2 * pK (γ · t) s ^ 2 * deriv (fun τ ↦ pSp (γ · τ) s) t) hF_c hF'_c (a := 0) (b := 1)
    (t₀ := t₀) fun t s ↦ by
      have hdκ := hd1 (cSlice₂ hκ_cd s) t; have hdg := hd1 (cSlice₂ (hg_cd.of_le one_le_two) s) t
      refine (((hdκ.pow 2).const_mul (1 / 2)).mul hdg).congr_deriv ?_
      simp only [Pi.pow_apply]; ring
  refine hd_bend.congr_deriv ?_
  have hreg₀ := fun u ↦ hreg u t₀
  have hg₀_cd : CDiff 1 (pSp (γ · t₀)) := (cSlice₁ hg_cd t₀).of_le one_le_two
  have hg₀_ne := fun u ↦ (sp_ne0 (γ · t₀) u).mpr (hreg₀ u)
  have hg₀_per := periodic_planarCurveSpeed hγ_per; have hκ₀_per := periodic_planarCurveCurv hγ_per
  have hhelm := surfaceInner_surfaceHelmholtz_symm hκ0_cd.continuous hg₀_cd hg₀_per hg₀_ne hVn
    hVn_per hκ0_cd hκ₀_per
  have hκsq_cd : CDiff 1 (fun s ↦ pK (γ · t₀) s ^ 2) := (hκ0_cd.of_le one_le_two).pow 2
  have hκsq_per : Periodic (fun s ↦ pK (γ · t₀) s ^ 2) 1 := fun s ↦ by simp [hκ₀_per s]
  have hibp := surfaceInner_surfaceGrad_eq_neg hκsq_cd hVτ hκsq_per hVτ_per hg₀_ne
  have hsg_sq (s : ℝ) : sG (pSp (γ · t₀)) (fun u ↦ pK (γ · t₀) u ^ 2) s =
      2 * pK (γ · t₀) s * sG (pSp (γ · t₀)) (pK (γ · t₀)) s := by
    have hpow : HasDerivAt (fun u ↦ pK (γ · t₀) u ^ 2)
        (2 * pK (γ · t₀) s * deriv (pK (γ · t₀)) s) s :=
      ((hd1 (hκ0_cd.of_le one_le_two) s).pow 2).congr_deriv (by ring)
    rw [sGr, sGr, hpow.deriv]; ring
  have hgc := hg₀_cd.continuous; have hκc := hκ0_cd.continuous
  have hsgκ_c := (contDiff_surfaceGrad (n := 0) (hg₀_cd.of_le (by norm_num)) hg₀_ne
    (cd01 (hκ0_cd.of_le one_le_two))).continuous
  have hsgVτ_c := (contDiff_surfaceGrad (n := 0) (hg₀_cd.of_le (by norm_num)) hg₀_ne
    (cd01 hVτ)).continuous
  have hH_Vn_c : Continuous (sH (pK (γ · t₀)) (pSp (γ · t₀)) Vn) :=
    (contDiff_surfaceLaplacian (n := 0) (cd01 hg₀_cd) hg₀_ne (cd02 hVn)).continuous.neg.sub
      ((hκc.pow 2).mul hVn.continuous)
  have hH_κ_c : Continuous (sH (pK (γ · t₀)) (pSp (γ · t₀)) (pK (γ · t₀))) :=
    (contDiff_surfaceLaplacian (n := 0) (cd01 hg₀_cd) hg₀_ne (cd02 hκ0_cd)).continuous.neg.sub
      ((hκc.pow 2).mul hκc)
  have hi_H : IntervalIntegrable (fun s ↦ sH (pK (γ · t₀)) (pSp (γ · t₀)) Vn s * pK (γ · t₀) s *
      pSp (γ · t₀) s) volume 0 1 := ((hH_Vn_c.mul hκc).mul hgc).intervalIntegrable 0 1
  have hi_H' : IntervalIntegrable (fun s ↦ Vn s * sH (pK (γ · t₀)) (pSp (γ · t₀)) (pK (γ · t₀)) s *
      pSp (γ · t₀) s) volume 0 1 := ((hVn.continuous.mul hH_κ_c).mul hgc).intervalIntegrable 0 1
  have hi_c : IntervalIntegrable (fun s ↦ pK (γ · t₀) s ^ 3 * Vn s * pSp (γ · t₀) s) volume 0 1 :=
    (((hκc.pow 3).mul hVn.continuous).mul hgc).intervalIntegrable 0 1
  have hi_t1 : IntervalIntegrable (fun s ↦ pK (γ · t₀) s * sG (pSp (γ · t₀)) (pK (γ · t₀)) s *
      Vτ s * pSp (γ · t₀) s) volume 0 1 :=
    (((hκc.mul hsgκ_c).mul hVτ.continuous).mul hgc).intervalIntegrable 0 1
  have hi_t2 : IntervalIntegrable (fun s ↦ pK (γ · t₀) s ^ 2 * sG (pSp (γ · t₀)) Vτ s *
      pSp (γ · t₀) s) volume 0 1 := (((hκc.pow 2).mul hsgVτ_c).mul hgc).intervalIntegrable 0 1
  have htan : (∫ s in (0 : ℝ)..1, pK (γ · t₀) s * sG (pSp (γ · t₀)) (pK (γ · t₀)) s * Vτ s *
      pSp (γ · t₀) s) + 1 / 2 * (∫ s in (0 : ℝ)..1, pK (γ · t₀) s ^ 2 * sG (pSp (γ · t₀)) Vτ s *
      pSp (γ · t₀) s) = 0 := by
    rw [surfaceInner_def, surfaceInner_def, icongr fun s ↦ by rw [hsg_sq s]] at hibp
    rw [show (fun s ↦ 2 * pK (γ · t₀) s * sG (pSp (γ · t₀)) (pK (γ · t₀)) s * Vτ s * pSp (γ · t₀) s)
        = fun s ↦ 2 * (pK (γ · t₀) s * sG (pSp (γ · t₀)) (pK (γ · t₀)) s * Vτ s * pSp (γ · t₀) s)
        from funext fun _ ↦ by ring, integral_const_mul] at hibp; linarith
  have hpt (s : ℝ) : pK (γ · t₀) s * deriv (fun τ ↦ pK (γ · τ) s) t₀ * pSp (γ · t₀) s +
      1 / 2 * pK (γ · t₀) s ^ 2 * deriv (fun τ ↦ pSp (γ · τ) s) t₀ =
      (sH (pK (γ · t₀)) (pSp (γ · t₀)) Vn s * pK (γ · t₀) s * pSp (γ · t₀) s +
        1 / 2 * (pK (γ · t₀) s ^ 3 * Vn s * pSp (γ · t₀) s)) +
      (pK (γ · t₀) s * sG (pSp (γ · t₀)) (pK (γ · t₀)) s * Vτ s * pSp (γ · t₀) s +
        1 / 2 * (pK (γ · t₀) s ^ 2 * sG (pSp (γ · t₀)) Vτ s * pSp (γ · t₀) s)) := by
    rw [deriv_curv_evolution (Vn := fun u _ ↦ Vn u) (Vτ := fun u _ ↦ Vτ u) hγ hreg hvel,
      deriv_speed_evolution (Vn := fun u _ ↦ Vn u) (Vτ := fun u _ ↦ Vτ u) hγ hreg hvel]; ring
  rw [icongr hpt, integral_add (hi_H.add (hi_c.const_mul (1 / 2)))
      (hi_t1.add (hi_t2.const_mul (1 / 2))), integral_add hi_H (hi_c.const_mul (1 / 2)),
    integral_add hi_t1 (hi_t2.const_mul (1 / 2)), integral_const_mul, integral_const_mul, htan,
    add_zero]
  rw [surfaceInner_def, surfaceInner_def] at hhelm
  rw [hhelm, ← integral_const_mul, ← integral_add hi_H' (hi_c.const_mul (1 / 2)), ← integral_neg]
  exact icongr fun s ↦ by simp only [surfaceHelmholtz_def]; ring

/-- First variation theorem for `chaEnergy`: along a $C^3$ regular curve family $\gamma$ that is
$1$-periodic with $C^2$ curvature at $t_0$ and $1$-periodic extrinsic velocity
$(\mathbb{V}^n, \mathbb{V}^\tau)$,
$\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{E}_{\mathrm{CHA}}(\gamma_t)\big|_{t=t_0} =
-\int_0^1 \mathbb{V}^n_{\mathrm{CHA}}(s)\,\mathbb{V}^n(s)\,g(s)\,\mathrm{d}s$. -/
theorem hasDerivAt_chaEnergy {A : ℝ → ℝ} {β ρ L₀ ε : ℝ} {γ : ℝ → ℝ → E2} {Vn Vτ : ℝ → ℝ} {t₀ : ℝ}
    (hA : CDiff 1 A) (hγ : CDiff 3 (uncurry γ)) (hreg : ∀ s t, deriv (γ · t) s ≠ 0)
    (hγ_per : Periodic (γ · t₀) 1) (hκ0_cd : CDiff 2 (pK (γ · t₀))) (hVn : CDiff 2 Vn)
    (hVn_per : Periodic Vn 1) (hVτ : CDiff 1 Vτ) (hVτ_per : Periodic Vτ 1)
    (hvel : ∀ s, deriv (γ s) t₀ = Vn s • pN (γ · t₀) s + Vτ s • pT (γ · t₀) s) :
    HasDerivAt (fun t ↦ chaEnergy A β ρ L₀ ε (fun s ↦ γ s t))
      (-∫ s in (0 : ℝ)..1, chaNormalVelocity A β ρ L₀ ε (γ · t₀) s * Vn s * pSp (γ · t₀) s) t₀ := by
  have hγ2 : CDiff 2 (uncurry γ) := hγ.of_le (by norm_num)
  have hVn1 : CDiff 1 Vn := hVn.of_le one_le_two
  have h1 := hasDerivAt_twoPointEnergy hA hγ2 hreg hγ_per hVn1 hVτ hVτ_per hvel
  have hL := hasDerivAt_curveLength_vel hγ2 hreg hVn1 hVτ hVτ_per hvel
  have h2 : HasDerivAt (fun t ↦ β / 2 * (curveLength (pSp (γ · t)) - ρ * L₀) ^ 2)
      (β * (curveLength (pSp (γ · t₀)) - ρ * L₀) *
        ∫ s in (0 : ℝ)..1, pK (γ · t₀) s * Vn s * pSp (γ · t₀) s) t₀ :=
    ((((hL.sub_const (ρ * L₀)).pow 2).const_mul (β / 2)).congr_deriv (by ring))
  have h3 : HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..1, (ε / 2 * pK (γ · t) s ^ 2) * pSp (γ · t) s)
      (ε * (-∫ s in (0 : ℝ)..1, (sL (pSp (γ · t₀)) (pK (γ · t₀)) s +
        pK (γ · t₀) s ^ 2 / 2 * pK (γ · t₀) s) * Vn s * pSp (γ · t₀) s)) t₀ := by
    have hb := (hasDerivAt_bending_vel hγ hreg hγ_per hκ0_cd hVn hVn_per hVτ hVτ_per hvel).const_mul
      ε
    exact hb.congr_of_eventuallyEq (evAll fun t ↦ by
      dsimp only; rw [← integral_const_mul]; exact icongr fun s ↦ by ring)
  refine ((h1.add h2).add h3).congr_deriv ?_
  have hγ₀ := cSlice₁ hγ t₀; have hreg₀ := fun u ↦ hreg u t₀
  have hg₀_cd := contDiff_planarCurveSpeed (n := 1) (cd11 (hγ₀.of_le (by norm_num))) hreg₀
  have hgc := hg₀_cd.continuous; have hκc := hκ0_cd.continuous
  have htp_c : Continuous (fun s ↦ ⟪twoPointForce A (γ · t₀) s, pN (γ · t₀) s⟫ +
      pK (γ · t₀) s * twoPointScalarDensity A (γ · t₀) s) :=
    ((continuous_twoPointForce hA (hγ₀.of_le (by norm_num))).inner
      (contDiff_planarCurveNormal (n := 1) (cd11 (hγ₀.of_le (by norm_num))) hreg₀).continuous).add
      (hκc.mul (contDiff_one_twoPointScalarDensity hA (hγ₀.of_le (by norm_num))).continuous)
  have hi1 : IntervalIntegrable (fun s ↦ (⟪twoPointForce A (γ · t₀) s, pN (γ · t₀) s⟫ +
      pK (γ · t₀) s * twoPointScalarDensity A (γ · t₀) s) * Vn s * pSp (γ · t₀) s) volume 0 1 :=
    ((htp_c.mul hVn.continuous).mul hgc).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun s ↦ pK (γ · t₀) s * Vn s * pSp (γ · t₀) s) volume 0 1 :=
    ((hκc.mul hVn.continuous).mul hgc).intervalIntegrable 0 1
  have hi3 : IntervalIntegrable (fun s ↦ (sL (pSp (γ · t₀)) (pK (γ · t₀)) s +
      pK (γ · t₀) s ^ 2 / 2 * pK (γ · t₀) s) * Vn s * pSp (γ · t₀) s) volume 0 1 :=
    ((((contDiff_surfaceLaplacian (n := 0) (cd01 hg₀_cd)
      (fun u ↦ (sp_ne0 (γ · t₀) u).mpr (hreg₀ u)) (cd02 hκ0_cd)).continuous.add
      (((hκc.pow 2).div_const 2).mul hκc)).mul hVn.continuous).mul hgc).intervalIntegrable 0 1
  rw [surfacePairInner_twoPointExtrinsicGrad, ← integral_const_mul, mul_neg, ← integral_const_mul,
    ← integral_add hi1 (hi2.const_mul _), ← sub_eq_add_neg,
    ← integral_sub (hi1.add (hi2.const_mul _)) (hi3.const_mul _), ← integral_neg]
  exact icongr fun s ↦ by simp only [chaNormalVelocity_def]; ring
end CHAVariation

/-! ### 2. Formal near-self-intersection analysis -/

section CriticalPointAndTurningRadius
/-- Distance critical-point orthogonality: at any local extremum `(s, ts)` of
`(s, ts) ↦ ‖d(s, ts)‖ ^ 2` along a $C^1$ curve $\gamma$, $d(s, \tilde s) \perp \tau(s)$ and
$d(s, \tilde s) \perp \tau(\tilde s)$. -/
theorem inner_twoPointDisp_tangent_eq_zero_of_isLocalExtr {γ : ℝ → E2} {s ts : ℝ} (hγ : CDiff 1 γ)
    (hext : IsLocalExtr (fun p : ℝ × ℝ ↦ ‖twoPointDisp γ p.1 p.2‖ ^ 2) (s, ts)) :
    ⟪twoPointDisp γ s ts, pT γ s⟫ = 0 ∧ ⟪twoPointDisp γ s ts, pT γ ts⟫ = 0 := by
  have he1 : IsLocalExtr (fun u ↦ ‖twoPointDisp γ u ts‖ ^ 2) s :=
    hext.comp_continuous (g := fun u : ℝ ↦ (u, ts))
      (continuous_id.prodMk continuous_const).continuousAt
  have he2 : IsLocalExtr (fun v ↦ ‖twoPointDisp γ s v‖ ^ 2) ts :=
    hext.comp_continuous (g := fun v : ℝ ↦ (s, v))
      (continuous_const.prodMk continuous_id).continuousAt
  have hd1' : HasDerivAt (fun u ↦ ‖twoPointDisp γ u ts‖ ^ 2)
      (2 * ⟪twoPointDisp γ s ts, deriv γ s⟫) s := ((hd1 hγ s).sub_const (γ ts)).norm_sq
  have hd2' : HasDerivAt (fun v ↦ ‖twoPointDisp γ s v‖ ^ 2)
      (2 * ⟪twoPointDisp γ s ts, -deriv γ ts⟫) ts := ((hd1 hγ ts).const_sub (γ s)).norm_sq
  have h1 : ⟪twoPointDisp γ s ts, deriv γ s⟫ = 0 := by linarith [hd1'.deriv ▸ he1.deriv_eq_zero]
  have h2 : ⟪twoPointDisp γ s ts, deriv γ ts⟫ = 0 := by
    have := hd2'.deriv ▸ he2.deriv_eq_zero; rw [inner_neg_right] at this; linarith
  exact ⟨by rw [planarCurveTangent_def, in_sr, h1, mul_zero],
    by rw [planarCurveTangent_def, in_sr, h2, mul_zero]⟩

/-- Specialization of `inner_twoPointDisp_tangent_eq_zero_of_isLocalExtr` to a local minimum. -/
theorem inner_twoPointDisp_tangent_eq_zero_of_isLocalMin {γ : ℝ → E2} {s ts : ℝ} (hγ : CDiff 1 γ)
    (hmin : IsLocalMin (fun p : ℝ × ℝ ↦ ‖twoPointDisp γ p.1 p.2‖ ^ 2) (s, ts)) :
    ⟪twoPointDisp γ s ts, pT γ s⟫ = 0 ∧ ⟪twoPointDisp γ s ts, pT γ ts⟫ = 0 :=
  inner_twoPointDisp_tangent_eq_zero_of_isLocalExtr hγ (Or.inl hmin)

/-- At a non-degenerate local extremum ($d(s, \tilde s) \ne 0$) of a regular $C^1$ curve, the
normals are collinear: $|\langle n(s), n(\tilde s) \rangle| = 1$. -/
theorem abs_inner_planarCurveNormal_eq_one_of_isLocalExtr {γ : ℝ → E2} {s ts : ℝ} (hγ : CDiff 1 γ)
    (hreg : ∀ u, deriv γ u ≠ 0)
    (hext : IsLocalExtr (fun p : ℝ × ℝ ↦ ‖twoPointDisp γ p.1 p.2‖ ^ 2) (s, ts))
    (hne : twoPointDisp γ s ts ≠ 0) : |⟪pN γ s, pN γ ts⟫| = 1 := by
  obtain ⟨h1, h2⟩ := inner_twoPointDisp_tangent_eq_zero_of_isLocalExtr hγ hext
  have hd_s : twoPointDisp γ s ts = ⟪pN γ s, twoPointDisp γ s ts⟫ • pN γ s := by
    have hd := planarCurveFrame_decomp (hreg s) (twoPointDisp γ s ts)
    have h1' : ⟪pT γ s, twoPointDisp γ s ts⟫ = 0 := by rw [real_inner_comm]; exact h1
    rw [h1', zero_smul, zero_add] at hd; exact hd.symm
  have hd_ts : twoPointDisp γ s ts = ⟪pN γ ts, twoPointDisp γ s ts⟫ • pN γ ts := by
    have hd := planarCurveFrame_decomp (hreg ts) (twoPointDisp γ s ts)
    have h2' : ⟪pT γ ts, twoPointDisp γ s ts⟫ = 0 := by rw [real_inner_comm]; exact h2
    rw [h2', zero_smul, zero_add] at hd; exact hd.symm
  have hns : |⟪pN γ s, twoPointDisp γ s ts⟫| = ‖twoPointDisp γ s ts‖ := by
    simpa [norm_smul, norm_planarCurveNormal (hreg s)] using (congrArg norm hd_s).symm
  have hnts : |⟪pN γ ts, twoPointDisp γ s ts⟫| = ‖twoPointDisp γ s ts‖ := by
    simpa [norm_smul, norm_planarCurveNormal (hreg ts)] using (congrArg norm hd_ts).symm
  have hin : ⟪twoPointDisp γ s ts, twoPointDisp γ s ts⟫ =
      ⟪pN γ s, twoPointDisp γ s ts⟫ * ⟪pN γ ts, twoPointDisp γ s ts⟫ * ⟪pN γ s, pN γ ts⟫ := by
    calc ⟪twoPointDisp γ s ts, twoPointDisp γ s ts⟫
        = ⟪⟪pN γ s, twoPointDisp γ s ts⟫ • pN γ s,
            ⟪pN γ ts, twoPointDisp γ s ts⟫ • pN γ ts⟫ := by rw [← hd_s, ← hd_ts]
      _ = _ := by simp only [in_sl, in_sr]; ring
  rw [in_sq] at hin
  have habs := congrArg abs hin
  rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_mul, hns, hnts, ← sq] at habs
  exact mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)) (by linarith)

/-- Turning-radius bound in angle coordinates: if $\theta' = g \kappa$ with $g \ge 0$,
$|\kappa| \le \kappa_M$, and opposing normals $\langle n(\theta(s)), n(\theta(\tilde s)) \rangle =
-1$, then $\left|\int_{\tilde s}^s g(u)\,\mathrm{d}u\right| \ge \pi / \kappa_M$. -/
theorem turning_radius_of_angleNormal_opposing {θ g κ : ℝ → ℝ} {κM s ts : ℝ} (hθ : CDiff 1 θ)
    (hg : Continuous g) (hg_nonneg : ∀ u, 0 ≤ g u) (hode : ∀ u, deriv θ u = g u * κ u)
    (hκM : 0 < κM) (hκ_bd : ∀ u, |κ u| ≤ κM) (hopp : ⟪angleNormal (θ s), angleNormal (θ ts)⟫ = -1) :
    Real.pi / κM ≤ |∫ u in ts..s, g u| := by
  have hcos : Real.cos (θ s - θ ts) = -1 := by
    rw [inner_fin2, angleNormal_apply_zero, angleNormal_apply_one, angleNormal_apply_zero,
      angleNormal_apply_one] at hopp
    rw [Real.cos_sub]; linarith
  obtain ⟨k, hk⟩ := Real.cos_eq_neg_one_iff.mp hcos
  have hpi_le : Real.pi ≤ |θ s - θ ts| := by
    rw [← hk]; have hodd : (1 : ℝ) ≤ |1 + 2 * (k : ℝ)| := by
      have hk_ne : (1 : ℤ) + 2 * k ≠ 0 := by omega
      exact_mod_cast Int.one_le_abs hk_ne
    have hfac : Real.pi + (k : ℝ) * (2 * Real.pi) = Real.pi * (1 + 2 * (k : ℝ)) := by ring
    rw [hfac, abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
  have hbd_le : ∀ a b : ℝ, a ≤ b → |θ b - θ a| ≤ κM * (∫ u in a..b, g u) := by
    intro a b hab
    have hi_d : IntervalIntegrable (deriv θ) volume a b :=
      (hθ.continuous_deriv le_rfl).intervalIntegrable a b
    have hi_g : IntervalIntegrable (fun u ↦ κM * g u) volume a b :=
      (hg.const_mul κM).intervalIntegrable a b
    have h1 : θ b - θ a ≤ κM * ∫ u in a..b, g u := by
      rw [← integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd1 hθ u) hi_d, ← integral_const_mul]
      exact integral_mono_on hab hi_d hi_g fun u _ ↦ by
        rw [hode u]; nlinarith [(abs_le.mp (hκ_bd u)).2, hg_nonneg u]
    have h2 : -(κM * ∫ u in a..b, g u) ≤ θ b - θ a := by
      rw [← integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd1 hθ u) hi_d, ← integral_const_mul,
        ← integral_neg]
      exact integral_mono_on hab hi_g.neg hi_d fun u _ ↦ by
        rw [hode u]; nlinarith [(abs_le.mp (hκ_bd u)).1, hg_nonneg u]
    exact abs_le.mpr ⟨h2, h1⟩
  have hbd : |θ s - θ ts| ≤ κM * |∫ u in ts..s, g u| := by
    rcases le_total ts s with hle | hle
    · rw [abs_of_nonneg (integral_nonneg hle fun u _ ↦ hg_nonneg u)]; exact hbd_le ts s hle
    · rw [integral_symm, abs_neg, abs_of_nonneg (integral_nonneg hle fun u _ ↦ hg_nonneg u),
        abs_sub_comm]; exact hbd_le s ts hle
  exact (div_le_iff₀ hκM).mpr (by linarith)

/-- Unit-speed turning-radius bound in angle coordinates: $|s - \tilde s| \ge \pi / \kappa_M$. -/
theorem turning_radius_unitSpeed_of_angleNormal_opposing {θ κ : ℝ → ℝ} {κM s ts : ℝ}
    (hθ : CDiff 1 θ) (hode : ∀ u, deriv θ u = κ u) (hκM : 0 < κM) (hκ_bd : ∀ u, |κ u| ≤ κM)
    (hopp : ⟪angleNormal (θ s), angleNormal (θ ts)⟫ = -1) : Real.pi / κM ≤ |s - ts| := by
  simpa using turning_radius_of_angleNormal_opposing hθ continuous_const (fun _ ↦ zero_le_one)
    (fun u ↦ by simp [hode u]) hκM hκ_bd hopp

/-- Turning-radius bound directly for a $C^2$ regular planar curve $\gamma$: if $|\kappa| \le
\kappa_M$ and $\langle n(s), n(\tilde s) \rangle = -1$, then the arc-length separation satisfies
$\left|\int_{\tilde s}^s g(u)\,\mathrm{d}u\right| \ge \pi / \kappa_M$. -/
theorem turning_radius_planarCurve_arclength {γ : ℝ → E2} {κM s ts : ℝ} (hγ : CDiff 2 γ)
    (hreg : ∀ u, deriv γ u ≠ 0) (hκM : 0 < κM) (hκ_bd : ∀ u, |pK γ u| ≤ κM)
    (hopp : ⟪pN γ s, pN γ ts⟫ = -1) : Real.pi / κM ≤ |∫ u in ts..s, pSp γ u| := by
  have hgc := (contDiff_planarCurveSpeed (n := 1) (cd11 hγ) hreg).continuous
  have hκc := (contDiff_planarCurveCurv (n := 0) (cd02 hγ) hreg).continuous
  let v := pT γ ts
  have hvsq : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq v
    rw [norm_planarCurveTangent (hreg ts), one_pow, Fin.sum_univ_two] at this
    simpa [Real.norm_eq_abs, sq_abs] using this.symm
  have hv0_le : -1 ≤ v 0 ∧ v 0 ≤ 1 :=
    ⟨by nlinarith [sq_nonneg (v 1)], by nlinarith [sq_nonneg (v 1)]⟩
  let θ₀ : ℝ := if 0 ≤ v 1 then Real.arccos (v 0) else -Real.arccos (v 0)
  have hT₀ : angleTangent θ₀ = v := by
    have hs : Real.sin (Real.arccos (v 0)) = |v 1| := by
      rw [Real.sin_arccos, show 1 - v 0 ^ 2 = v 1 ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    ext i; fin_cases i
    · change Real.cos θ₀ = v 0; dsimp only [θ₀]
      split_ifs <;> simp [Real.cos_neg, Real.cos_arccos hv0_le.1 hv0_le.2]
    · change Real.sin θ₀ = v 1; dsimp only [θ₀]
      split_ifs with h
      · rw [hs, abs_of_nonneg h]
      · rw [Real.sin_neg, hs, abs_of_neg (lt_of_not_ge h), neg_neg]
  let θ : ℝ → ℝ := fun u ↦ θ₀ + ∫ r in ts..u, pSp γ r * pK γ r
  have hdθ (u : ℝ) : HasDerivAt θ (pSp γ u * pK γ u) u :=
    ((hgc.mul hκc).integral_hasStrictDerivAt ts u).hasDerivAt.const_add θ₀
  have hθ_cd : CDiff 1 θ := contDiff_one_iff_deriv.mpr
    ⟨fun u ↦ (hdθ u).differentiableAt, funext (fun u ↦ (hdθ u).deriv) ▸ hgc.mul hκc⟩
  let W : ℝ → ℝ := fun u ↦ ‖pT γ u - angleTangent (θ u)‖ ^ 2 + ‖pN γ u - angleNormal (θ u)‖ ^ 2
  have hdW (u : ℝ) : HasDerivAt W 0 u := by
    have h1 := ((hasDerivAt_planarCurveTangent hγ hreg u).sub
      (hasDerivAt_angleTangent_comp (hdθ u))).norm_sq
    have h2 := ((hasDerivAt_planarCurveNormal hγ hreg u).sub
      (hasDerivAt_angleNormal_comp (hdθ u))).norm_sq
    refine (h1.add h2).congr_deriv ?_
    change 2 * ⟪pT γ u - angleTangent (θ u), -(pSp γ u * pK γ u) • pN γ u -
        -((pSp γ u * pK γ u) • angleNormal (θ u))⟫ +
      2 * ⟪pN γ u - angleNormal (θ u), (pSp γ u * pK γ u) • pT γ u -
        (pSp γ u * pK γ u) • angleTangent (θ u)⟫ = 0
    simp only [sub_neg_eq_add, neg_smul, inner_add_right, inner_sub_left, inner_sub_right,
      inner_neg_right, in_sr, in_tn, inner_planarCurveNormal_planarCurveTangent,
      inner_angleTangent_angleNormal, inner_angleNormal_angleTangent]
    rw [real_inner_comm (angleTangent (θ u)) (pN γ u),
      real_inner_comm (angleNormal (θ u)) (pT γ u)]; ring
  have hW0 (u : ℝ) : W u = 0 := by
    rw [is_const_of_deriv_eq_zero (fun r ↦ (hdW r).differentiableAt) (fun r ↦ (hdW r).deriv) u ts]
    have hN₀ : angleNormal θ₀ = pN γ ts := by
      rw [angleNormal_eq_planarOutward90, hT₀, planarCurveNormal_def]
    simp [W, θ, hT₀, hN₀, v]
  have hN_eq (u : ℝ) : pN γ u = angleNormal (θ u) := by
    have h0 : ‖pN γ u - angleNormal (θ u)‖ ^ 2 = 0 := by
      have := hW0 u; dsimp only [W] at this
      nlinarith [sq_nonneg ‖pT γ u - angleTangent (θ u)‖, sq_nonneg ‖pN γ u - angleNormal (θ u)‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  exact turning_radius_of_angleNormal_opposing hθ_cd hgc (planarCurveSpeed_nonneg γ)
    (fun u ↦ (hdθ u).deriv) hκM hκ_bd (by rwa [← hN_eq s, ← hN_eq ts])

/-- Unit-speed turning-radius bound directly for a $C^2$ planar curve $\gamma$: if $g \equiv 1$,
$|\kappa| \le \kappa_M$, and $\langle n(s), n(\tilde s) \rangle = -1$, then
$|s - \tilde s| \ge \pi / \kappa_M$. -/
theorem turning_radius_planarCurve_unitSpeed {γ : ℝ → E2} {κM s ts : ℝ} (hγ : CDiff 2 γ)
    (hunit : ∀ u, pSp γ u = 1) (hκM : 0 < κM) (hκ_bd : ∀ u, |pK γ u| ≤ κM)
    (hopp : ⟪pN γ s, pN γ ts⟫ = -1) : Real.pi / κM ≤ |s - ts| := by
  have hreg : ∀ u, deriv γ u ≠ 0 := fun u ↦ (sp_ne0 γ u).mp (by rw [hunit u]; exact one_ne_zero)
  simpa [hunit] using turning_radius_planarCurve_arclength hγ hreg hκM hκ_bd hopp

/-- Non-vacuity and sharpness of the turning-radius bound on `unitPerimeterCircle` ($\kappa_M =
2\pi$, opposing points $s = 1/2, \tilde s = 0$, achieving $|s - \tilde s| = 1/2 = \pi / (2\pi)$).
-/
theorem turning_radius_unitPerimeterCircle_sharp :
    ⟪pN unitPerimeterCircle (1 / 2), pN unitPerimeterCircle 0⟫ = -1 ∧
      Real.pi / (2 * Real.pi) = |(1 / 2 : ℝ) - 0| := by
  refine ⟨?_, ?_⟩
  · simp only [planarCurveNormal_unitPerimeterCircle, inner_fin2, angleNormal_apply_zero,
      angleNormal_apply_one, mul_zero, Real.sin_zero, Real.cos_zero]
    rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]; norm_num
  · rw [show (1 / 2 : ℝ) - 0 = 1 / 2 by ring, abs_of_pos (by positivity)]
    field_simp [Real.pi_pos.ne']
end CriticalPointAndTurningRadius

/-! ### 3. Gaussian half-moments and opposing/parallel-line asymptotic integrals -/

section GaussianMomentsAndLines
/-- Half-line Gaussian moment $c_p = \int_0^\infty s^{2p} e^{-s^2}\,\mathrm{d}s$. -/
noncomputable def gaussianHalfMoment (p : ℕ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), s ^ (2 * p) * Real.exp (-s ^ 2)
lemma gaussianHalfMoment_def (p : ℕ) :
    gaussianHalfMoment p = ∫ s in Ioi (0 : ℝ), s ^ (2 * p) * Real.exp (-s ^ 2) := rfl

/-- Integrability of $s \mapsto s^{2p} e^{-s^2}$ on $(0, \infty)$. -/
theorem integrableOn_gaussianHalfMoment (p : ℕ) :
    IntegrableOn (fun s : ℝ ↦ s ^ (2 * p) * Real.exp (-s ^ 2)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) zero_lt_one (s := (2 * p : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) p])
  refine h.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
  simp [← Real.rpow_natCast s (2 * p)]

/-- Zeroth Gaussian half-moment $c_0 = \sqrt{\pi} / 2$. -/
theorem gaussianHalfMoment_zero : gaussianHalfMoment 0 = √Real.pi / 2 := by
  simpa [gaussianHalfMoment_def] using integral_gaussian_Ioi 1

/-- First Gaussian half-moment $c_1 = \sqrt{\pi} / 4$ via integration by parts on $(0, \infty)$. -/
theorem gaussianHalfMoment_one : gaussianHalfMoment 1 = √Real.pi / 4 := by
  have hd (x : ℝ) (_ : x ∈ Ici (0 : ℝ)) : HasDerivAt (fun s ↦ -(s / 2) * Real.exp (-s ^ 2))
      (x ^ 2 * Real.exp (-x ^ 2) - (1 / 2) * Real.exp (-x ^ 2)) x := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -(s / 2)) (-(1 / 2)) x :=
      ((hasDerivAt_id' x).div_const 2).neg
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2)) (-2 * x * Real.exp (-x ^ 2)) x :=
      ((hasDerivAt_pow 2 x).neg).exp.congr_deriv (by simp; ring)
    exact (h1.mul h2).congr_deriv (by ring)
  have hint0 : IntegrableOn (fun s : ℝ ↦ Real.exp (-s ^ 2)) (Ioi 0) := by
    simpa using integrableOn_gaussianHalfMoment 0
  have hint2 : IntegrableOn (fun s : ℝ ↦ s ^ 2 * Real.exp (-s ^ 2)) (Ioi 0) := by
    simpa using integrableOn_gaussianHalfMoment 1
  have htop : Tendsto (fun s : ℝ ↦ -(s / 2) * Real.exp (-s ^ 2)) atTop (𝓝 0) := by
    have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_pow_atTop two_ne_zero)
    have hle : ∀ᶠ s : ℝ in atTop, ‖s * Real.exp (-s ^ 2)‖ ≤ s ^ 2 * Real.exp (-s ^ 2) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith), abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
    have h1 : Tendsto (fun s : ℝ ↦ s * Real.exp (-s ^ 2)) atTop (𝓝 0) :=
      squeeze_zero_norm' hle (by simpa [Function.comp_def] using h0)
    rw [show (fun s : ℝ ↦ -(s / 2) * Real.exp (-s ^ 2)) = fun s ↦ -(1 / 2) *
        (s * Real.exp (-s ^ 2)) from funext fun _ ↦ by ring]
    simpa using h1.const_mul (-(1 / 2 : ℝ))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd (hint2.sub (hint0.const_mul (1 / 2))) htop
  rw [MeasureTheory.integral_sub hint2 (hint0.const_mul (1 / 2)),
    MeasureTheory.integral_const_mul] at hftc
  have h0 : ∫ s in Ioi (0 : ℝ), Real.exp (-s ^ 2) = √Real.pi / 2 := by
    simpa [gaussianHalfMoment_def] using gaussianHalfMoment_zero
  simp only [zero_div, neg_zero, zero_mul, sub_zero, h0] at hftc
  rw [gaussianHalfMoment_def]; simp only [mul_one]; linarith

/-- Exact ratio $c_1 / c_0 = 1 / 2$. -/
theorem gaussianHalfMoment_one_div_zero : gaussianHalfMoment 1 / gaussianHalfMoment 0 = 1 / 2 := by
  rw [gaussianHalfMoment_one, gaussianHalfMoment_zero]
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi]; ring

/-- Moment inequalities $0 < c_1 < c_0$. -/
theorem gaussianHalfMoment_one_pos_and_lt_zero :
    0 < gaussianHalfMoment 1 ∧ gaussianHalfMoment 1 < gaussianHalfMoment 0 := by
  rw [gaussianHalfMoment_one, gaussianHalfMoment_zero]
  have hpi := Real.sqrt_pos.mpr Real.pi_pos; constructor <;> linarith

private lemma integrableOn_exp_div_sq {ℓs : ℝ} (hℓs : 0 < ℓs) :
    IntegrableOn (fun ts : ℝ ↦ Real.exp (-ts ^ 2 / ℓs ^ 2)) (Ioi 0) ∧
      IntegrableOn (fun ts : ℝ ↦ ts ^ 2 * Real.exp (-ts ^ 2 / ℓs ^ 2)) (Ioi 0) := by
  have hb : 0 < (ℓs ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hℓs)
  refine ⟨(integrableOn_rpow_mul_exp_neg_mul_sq hb (s := 0) (by norm_num)).congr_fun
      (fun x _ ↦ by simp [div_eq_inv_mul, neg_mul]) measurableSet_Ioi,
    (integrableOn_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)).congr_fun
      (fun x _ ↦ by simp [div_eq_inv_mul, neg_mul]) measurableSet_Ioi⟩

private lemma integral_scale_gaussian {ℓs : ℝ} (hℓs : 0 < ℓs) :
    (∫ ts in Ioi (0 : ℝ), Real.exp (-ts ^ 2 / ℓs ^ 2)) = ℓs * gaussianHalfMoment 0 ∧
      (∫ ts in Ioi (0 : ℝ), ts ^ 2 * Real.exp (-ts ^ 2 / ℓs ^ 2)) =
        ℓs ^ 3 * gaussianHalfMoment 1 := by
  have hinv : 0 < ℓs⁻¹ := inv_pos.mpr hℓs
  have h0 := integral_comp_mul_left_Ioi (fun u : ℝ ↦ Real.exp (-u ^ 2)) 0 hinv
  have h1 := integral_comp_mul_left_Ioi (fun u : ℝ ↦ u ^ 2 * Real.exp (-u ^ 2)) 0 hinv
  simp only [mul_zero, inv_inv, smul_eq_mul] at h0 h1
  refine ⟨?_, ?_⟩
  · rw [gaussianHalfMoment_def]; simp only [mul_zero, pow_zero, one_mul, ← h0]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    congr 1; field_simp [hℓs.ne']
  · rw [gaussianHalfMoment_def]; simp only [mul_one]
    rw [show ℓs ^ 3 * ∫ s in Ioi (0 : ℝ), s ^ 2 * Real.exp (-s ^ 2) =
        ℓs ^ 2 * (ℓs * ∫ s in Ioi (0 : ℝ), s ^ 2 * Real.exp (-s ^ 2)) by ring, ← h1,
      ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    have hexp : -(ℓs⁻¹ * x) ^ 2 = -x ^ 2 / ℓs ^ 2 := by field_simp [hℓs.ne']
    rw [hexp]; field_simp [hℓs.ne']

private lemma opposingLineForce_eq (A₀ a ℓ₀ : ℝ) {ℓs : ℝ} (ha : a ≠ 0) (hℓs : ℓs ≠ 0) :
    (fun ts : ℝ ↦ deriv (ljKernel A₀ a ℓs) (ℓ₀ ^ 2 + ts ^ 2) * (-ℓ₀)) =
      fun ts ↦ (-ℓ₀ * A₀ * Real.exp (-ℓ₀ ^ 2 / ℓs ^ 2) *
        (ℓ₀ ^ 2 / (a ^ 2 * ℓs ^ 4) - (1 + a ^ 2) / (a ^ 2 * ℓs ^ 2))) *
          Real.exp (-ts ^ 2 / ℓs ^ 2) +
        (-ℓ₀ * A₀ * Real.exp (-ℓ₀ ^ 2 / ℓs ^ 2) / (a ^ 2 * ℓs ^ 4)) *
          (ts ^ 2 * Real.exp (-ts ^ 2 / ℓs ^ 2)) := funext fun ts ↦ by
  rw [deriv_ljKernel ha hℓs, show -(ℓ₀ ^ 2 + ts ^ 2) / ℓs ^ 2 =
    -ℓ₀ ^ 2 / ℓs ^ 2 + -ts ^ 2 / ℓs ^ 2 by ring, Real.exp_add]; ring

/-- Integrability of the opposing-line Lennard–Jones normal force integrand on $(0, \infty)$. -/
theorem integrableOn_opposingLineForce (A₀ a ℓ₀ : ℝ) {ℓs : ℝ} (ha : a ≠ 0) (hℓs : 0 < ℓs) :
    IntegrableOn (fun ts : ℝ ↦ deriv (ljKernel A₀ a ℓs) (ℓ₀ ^ 2 + ts ^ 2) * (-ℓ₀)) (Ioi 0) := by
  obtain ⟨hi0, hi2⟩ := integrableOn_exp_div_sq hℓs
  rw [opposingLineForce_eq A₀ a ℓ₀ ha hℓs.ne']
  exact (hi0.const_mul _).add (hi2.const_mul _)

/-- Exact opposing-line normal-force integral: with $\bar\ell_0 = \ell_0 / \ell_*$,
$\int_0^\infty \mathrm{A}'(\ell_0^2 + \tilde s^2)(-\ell_0)\,\mathrm{d}\tilde s =
-\frac{\bar\ell_0 A_0}{a^2} e^{-\bar\ell_0^2}(c_0(\bar\ell_0^2 - (a^2 + 1)) + c_1)$. -/
theorem integral_opposingLineForce (A₀ a ℓ₀ : ℝ) {ℓs : ℝ} (ha : a ≠ 0) (hℓs : 0 < ℓs) :
    let ℓbar₀ := ℓ₀ / ℓs
    (∫ ts in Ioi (0 : ℝ), deriv (ljKernel A₀ a ℓs) (ℓ₀ ^ 2 + ts ^ 2) * (-ℓ₀)) =
      -(ℓbar₀ * A₀ / a ^ 2) * Real.exp (-ℓbar₀ ^ 2) *
        (gaussianHalfMoment 0 * (ℓbar₀ ^ 2 - (a ^ 2 + 1)) + gaussianHalfMoment 1) := by
  intro ℓbar₀; obtain ⟨hi0, hi2⟩ := integrableOn_exp_div_sq hℓs
  obtain ⟨hs0, hs2⟩ := integral_scale_gaussian hℓs
  rw [opposingLineForce_eq A₀ a ℓ₀ ha hℓs.ne',
    MeasureTheory.integral_add (hi0.const_mul _) (hi2.const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hs0, hs2]
  have hexp : -ℓ₀ ^ 2 / ℓs ^ 2 = -ℓbar₀ ^ 2 := by dsimp only [ℓbar₀]; field_simp [hℓs.ne']
  rw [hexp]; dsimp only [ℓbar₀]; field_simp [ha, hℓs.ne']; ring

/-- Scaled equilibrium separation $\bar\ell_* = \sqrt{a^2 + 1 - c_1 / c_0}$. -/
noncomputable def ljEquilibriumScaledSep (a : ℝ) : ℝ :=
  √(a ^ 2 + 1 - gaussianHalfMoment 1 / gaussianHalfMoment 0)
lemma ljEquilibriumScaledSep_def (a : ℝ) :
    ljEquilibriumScaledSep a = √(a ^ 2 + 1 - gaussianHalfMoment 1 / gaussianHalfMoment 0) := rfl
/-- Closed form $\bar\ell_* = \sqrt{a^2 + 1/2}$. -/
theorem ljEquilibriumScaledSep_eq (a : ℝ) : ljEquilibriumScaledSep a = √(a ^ 2 + 1 / 2) := by
  rw [ljEquilibriumScaledSep_def, gaussianHalfMoment_one_div_zero]; congr 1; ring
lemma ljEquilibriumScaledSep_pos (a : ℝ) : 0 < ljEquilibriumScaledSep a := by
  rw [ljEquilibriumScaledSep_eq]; exact Real.sqrt_pos.mpr (by positivity)
lemma sq_ljEquilibriumScaledSep (a : ℝ) : ljEquilibriumScaledSep a ^ 2 = a ^ 2 + 1 / 2 := by
  rw [ljEquilibriumScaledSep_eq, Real.sq_sqrt (by positivity)]

/-- Factored equilibrium-deviation form of the opposing-line Lennard–Jones normal-force integral:
with $\bar\ell_0 = \ell_0 / \ell_*$,
$\int_0^\infty \mathrm{A}'(\ell_0^2 + \tilde s^2)(-\ell_0)\,\mathrm{d}\tilde s =
\frac{\bar\ell_0 A_0}{a^2} e^{-\bar\ell_0^2}\frac{\sqrt{\pi}}{2}
(\bar\ell_*^2 - \bar\ell_0^2)$. -/
theorem integral_opposingLineForce_factor (A₀ a ℓ₀ : ℝ) {ℓs : ℝ} (ha : a ≠ 0) (hℓs : 0 < ℓs) :
    (∫ ts in Ioi (0 : ℝ), deriv (ljKernel A₀ a ℓs) (ℓ₀ ^ 2 + ts ^ 2) * (-ℓ₀)) =
      ((ℓ₀ / ℓs * A₀ / a ^ 2) * Real.exp (-(ℓ₀ / ℓs) ^ 2) * (√Real.pi / 2)) *
        (ljEquilibriumScaledSep a ^ 2 - (ℓ₀ / ℓs) ^ 2) := by
  rw [integral_opposingLineForce A₀ a ℓ₀ ha hℓs, gaussianHalfMoment_zero, gaussianHalfMoment_one,
    sq_ljEquilibriumScaledSep]; ring

/-- Equilibrium locus for `0 < ℓ₀`: the opposing-line normal force vanishes iff
$\ell_0 / \ell_* = \bar\ell_*$. -/
theorem integral_opposingLineForce_eq_zero_iff {A₀ a ℓ₀ ℓs : ℝ} (hA₀ : 0 < A₀) (ha : a ≠ 0)
    (hℓs : 0 < ℓs) (hℓ₀ : 0 < ℓ₀) :
    (∫ ts in Ioi (0 : ℝ), deriv (ljKernel A₀ a ℓs) (ℓ₀ ^ 2 + ts ^ 2) * (-ℓ₀)) = 0 ↔
      ℓ₀ / ℓs = ljEquilibriumScaledSep a := by
  rw [integral_opposingLineForce_factor A₀ a ℓ₀ ha hℓs]
  have hpre : 0 < (ℓ₀ / ℓs * A₀ / a ^ 2) * Real.exp (-(ℓ₀ / ℓs) ^ 2) * (√Real.pi / 2) :=
    mul_pos (mul_pos (div_pos (mul_pos (div_pos hℓ₀ hℓs) hA₀) (sq_pos_of_ne_zero ha))
      (Real.exp_pos _)) (div_pos (Real.sqrt_pos.mpr Real.pi_pos) two_pos)
  rw [mul_eq_zero, or_iff_right hpre.ne', sub_eq_zero, eq_comm]
  exact sq_eq_sq₀ (div_pos hℓ₀ hℓs).le (ljEquilibriumScaledSep_pos a).le

/-- Short-range repulsion: for $0 < \ell_0$, the opposing-line normal force is positive iff
$\ell_0 / \ell_* < \bar\ell_*$. -/
theorem integral_opposingLineForce_pos_iff {A₀ a ℓ₀ ℓs : ℝ} (hA₀ : 0 < A₀) (ha : a ≠ 0)
    (hℓs : 0 < ℓs) (hℓ₀ : 0 < ℓ₀) :
    0 < (∫ ts in Ioi (0 : ℝ), deriv (ljKernel A₀ a ℓs) (ℓ₀ ^ 2 + ts ^ 2) * (-ℓ₀)) ↔
      ℓ₀ / ℓs < ljEquilibriumScaledSep a := by
  rw [integral_opposingLineForce_factor A₀ a ℓ₀ ha hℓs]
  have hpre : 0 < (ℓ₀ / ℓs * A₀ / a ^ 2) * Real.exp (-(ℓ₀ / ℓs) ^ 2) * (√Real.pi / 2) :=
    mul_pos (mul_pos (div_pos (mul_pos (div_pos hℓ₀ hℓs) hA₀) (sq_pos_of_ne_zero ha))
      (Real.exp_pos _)) (div_pos (Real.sqrt_pos.mpr Real.pi_pos) two_pos)
  rw [mul_pos_iff_of_pos_left hpre, sub_pos]
  exact sq_lt_sq₀ (div_pos hℓ₀ hℓs).le (ljEquilibriumScaledSep_pos a).le

/-- Long-range attraction: for $0 < \ell_0$, the opposing-line normal force is negative iff
$\ell_0 / \ell_* > \bar\ell_*$. -/
theorem integral_opposingLineForce_neg_iff {A₀ a ℓ₀ ℓs : ℝ} (hA₀ : 0 < A₀) (ha : a ≠ 0)
    (hℓs : 0 < ℓs) (hℓ₀ : 0 < ℓ₀) :
    (∫ ts in Ioi (0 : ℝ), deriv (ljKernel A₀ a ℓs) (ℓ₀ ^ 2 + ts ^ 2) * (-ℓ₀)) < 0 ↔
      ljEquilibriumScaledSep a < ℓ₀ / ℓs := by
  rw [integral_opposingLineForce_factor A₀ a ℓ₀ ha hℓs]
  have hpre : 0 < (ℓ₀ / ℓs * A₀ / a ^ 2) * Real.exp (-(ℓ₀ / ℓs) ^ 2) * (√Real.pi / 2) :=
    mul_pos (mul_pos (div_pos (mul_pos (div_pos hℓ₀ hℓs) hA₀) (sq_pos_of_ne_zero ha))
      (Real.exp_pos _)) (div_pos (Real.sqrt_pos.mpr Real.pi_pos) two_pos)
  rw [← neg_pos, ← mul_neg, neg_sub, mul_pos_iff_of_pos_left hpre, sub_pos]
  exact sq_lt_sq₀ (ljEquilibriumScaledSep_pos a).le (div_pos hℓ₀ hℓs).le

private lemma parallelLineDensity_eq (A₀ a ℓ₀ ℓs : ℝ) :
    (fun ts : ℝ ↦ ljKernel A₀ a ℓs (ts ^ 2) + ljKernel A₀ a ℓs (ℓ₀ ^ 2 + ts ^ 2)) =
      fun ts ↦ (A₀ + A₀ * (1 - ℓ₀ ^ 2 / (a ^ 2 * ℓs ^ 2)) * Real.exp (-ℓ₀ ^ 2 / ℓs ^ 2)) *
        Real.exp (-ts ^ 2 / ℓs ^ 2) +
        (-(A₀ / (a ^ 2 * ℓs ^ 2)) * (1 + Real.exp (-ℓ₀ ^ 2 / ℓs ^ 2))) *
          (ts ^ 2 * Real.exp (-ts ^ 2 / ℓs ^ 2)) := funext fun ts ↦ by
  rw [ljKernel_def, ljKernel_def, show -(ℓ₀ ^ 2 + ts ^ 2) / ℓs ^ 2 =
    -ℓ₀ ^ 2 / ℓs ^ 2 + -ts ^ 2 / ℓs ^ 2 by ring, Real.exp_add]; ring

/-- Integrability of the parallel-line Lennard–Jones scalar density integrand on $(0, \infty)$. -/
theorem integrableOn_parallelLineDensity (A₀ a ℓ₀ : ℝ) {ℓs : ℝ} (hℓs : 0 < ℓs) :
    IntegrableOn (fun ts : ℝ ↦ ljKernel A₀ a ℓs (ts ^ 2) + ljKernel A₀ a ℓs (ℓ₀ ^ 2 + ts ^ 2))
      (Ioi 0) := by
  obtain ⟨hi0, hi2⟩ := integrableOn_exp_div_sq hℓs
  rw [parallelLineDensity_eq]; exact (hi0.const_mul _).add (hi2.const_mul _)

/-- Exact parallel-lines scalar density integral, exhibiting $O(\ell_*)$ scaling:
$\int_0^\infty (\mathrm{A}(\tilde s^2) + \mathrm{A}(\ell_0^2 + \tilde s^2))\,\mathrm{d}\tilde s =
\frac{A_0 \ell_*}{a^2}\bigl(a^2 c_0 - c_1 + e^{-\bar\ell_0^2}((a^2 - \bar\ell_0^2)c_0 - c_1)
\bigr)$. -/
theorem integral_parallelLineDensity (A₀ a ℓ₀ : ℝ) {ℓs : ℝ} (ha : a ≠ 0) (hℓs : 0 < ℓs) :
    let ℓbar₀ := ℓ₀ / ℓs
    (∫ ts in Ioi (0 : ℝ), (ljKernel A₀ a ℓs (ts ^ 2) + ljKernel A₀ a ℓs (ℓ₀ ^ 2 + ts ^ 2))) =
      A₀ * ℓs / a ^ 2 * (a ^ 2 * gaussianHalfMoment 0 - gaussianHalfMoment 1 +
        Real.exp (-ℓbar₀ ^ 2) * ((a ^ 2 - ℓbar₀ ^ 2) * gaussianHalfMoment 0 -
          gaussianHalfMoment 1)) := by
  intro ℓbar₀; obtain ⟨hi0, hi2⟩ := integrableOn_exp_div_sq hℓs
  obtain ⟨hs0, hs2⟩ := integral_scale_gaussian hℓs
  rw [parallelLineDensity_eq, MeasureTheory.integral_add (hi0.const_mul _) (hi2.const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hs0, hs2]
  have hexp : -ℓ₀ ^ 2 / ℓs ^ 2 = -ℓbar₀ ^ 2 := by dsimp only [ℓbar₀]; field_simp [hℓs.ne']
  rw [hexp]; dsimp only [ℓbar₀]; field_simp [ha, hℓs.ne']; ring

/-- Simplification of `chaNormalVelocity` on curves at target perimeter $|\Gamma| = \rho L_0$. -/
theorem chaNormalVelocity_of_curveLength_eq {A : ℝ → ℝ} {β ρ L₀ ε : ℝ} {γ : ℝ → E2}
    (hlen : curveLength (pSp γ) = ρ * L₀) (s : ℝ) :
    chaNormalVelocity A β ρ L₀ ε γ s = -⟪twoPointForce A γ s, pN γ s⟫ +
      ε * (sL (pSp γ) (pK γ) s + pK γ s ^ 2 / 2 * pK γ s) -
      twoPointScalarDensity A γ s * pK γ s := by
  rw [chaNormalVelocity_def, hlen, sub_self, mul_zero, sub_zero]; ring
end GaussianMomentsAndLines

end Papers.arxiv_2501_15342
