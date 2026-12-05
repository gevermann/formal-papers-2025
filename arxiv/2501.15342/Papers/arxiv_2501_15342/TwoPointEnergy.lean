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

public import Papers.arxiv_2501_15342.EvolutionAndKernel

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bounded Two-Point Energies, First Variation, and Rigid-Motion Kernel Orthogonality

Nonlocal bounded two-point self-interaction energies, first variation with tangential cancellation,
rigid-motion invariance and $\ker\mathcal{M}$-orthogonality, and the two-point
$L^2(\mathbb{S}, \mathrm{d}\sigma)$ gradient flow in `arXiv:2501.15342v1` (*Quasisteady patterns in
interfaces: Folding and Faceting* by Vinh Nguyen, Keith Promislow, and Brian Wetton), formalized
under standard Lean axioms.

## Main declarations

- `twoPointDisp`, `twoPointEnergy`, `twoPointForce`, `twoPointScalarDensity`,
  `twoPointExtrinsicGrad`, `twoPointNormalVelocity`: bounded two-point self-interaction energy
  $\mathcal{E}_{\mathrm{A}}$, force $\mathbb{A}$, scalar density $\mathrm{B}$, extrinsic gradient
  $\nabla_{\mathrm{E}}\mathcal{E}_{\mathrm{A}}$, and normal velocity $\mathbb{V}^n_{\mathrm{A}}$.
- `surfaceGrad_twoPointScalarDensity`, `hasDerivAt_twoPointEnergy_raw`,
  `twoPointEnergy_variation_symm_eq`, `twoPointEnergy_variation_ibp_eq`,
  `hasDerivAt_twoPointEnergy`: differential identity $\nabla_s\mathrm{B} = \mathbb{A}\cdot\tau$ and
  first variation with tangential cancellation $\tau - \nabla_s\gamma = 0$.
- `twoPointEnergy_add_const`, `twoPointEnergy_linearIsometry`,
  `surfacePairInner_twoPointExtrinsicGrad_rigidTransVel_eq_zero`,
  `surfacePairInner_twoPointExtrinsicGrad_rigidRotVel_eq_zero`,
  `surfacePairInner_twoPointExtrinsicGrad_eq_zero_of_extrinsicToIntrinsic_eq_zero`,
  `twoPointIntrinsicGrad`, `periodic_twoPointIntrinsicGrad`, `contDiff_twoPointIntrinsicGrad`,
  `extrinsicToIntrinsicAdj_twoPointIntrinsicGrad`,
  `twoPointExtrinsicGrad_mem_range_extrinsicToIntrinsicAdj`,
  `extrinsicToIntrinsicAdj_eq_twoPointExtrinsicGrad_iff`,
  `extrinsicToIntrinsic_adj_twoPointIntrinsicGrad`: $\ker\mathcal{M}$-orthogonality, explicit
  Frenet ODE preimage $\nabla_{\mathrm{I}}\mathcal{E}_{\mathrm{A}} = (\mathcal{M}^\dagger)^{-1}
  \nabla_{\mathrm{E}}\mathcal{E}_{\mathrm{A}}$, $\mathrm{range}(\mathcal{M}^\dagger)$ solvability,
  and uniqueness modulo $\ker(\mathcal{M}^\dagger)$.
- `intrinsic_evolution_twoPointGradFlow`, `intrinsic_evolution_twoPointGradFlow_comoving`,
  `intrinsic_evolution_twoPointGradFlow_intrinsicGrad`, `hasDerivAt_twoPointEnergy_gradFlow`:
  intrinsic $(\kappa_t, g_t)$ gradient-flow equation and gauge-independent energy dissipation.

## Source correspondence

Section 5.1 (`IA.tex:917-991`, `\eqref{e:AdhE}`, `\eqref{e:Extrinsic-variation}`,
`\eqref{e:Adh_GF}`, `\eqref{e:Adh-Ex_grad}`, `\eqref{e:Adh-NV}`, `\eqref{e:Adh-In_grad}`,
`\eqref{e:Adh-GV}`, including `IA.tex:970-980`) and Appendix Section 6.3 (`IA.tex:1346`).

## Formalization Notes

In `arXiv:2501.15342v1` (`IA.tex:939`), the intermediate substitution of $g_1(\tilde s)/g(\tilde s)$
writes $-\kappa(\tilde s)\mathbb{V}^n(\tilde s) - \nabla_s\mathbb{V}^\tau(\tilde s)$ instead of
$+\kappa(\tilde s)\mathbb{V}^n(\tilde s) + \nabla_{\tilde s}\mathbb{V}^\tau(\tilde s)$, while both
the preceding line (`IA.tex:936`) and the symmetrized formula `\eqref{e:Adh_GF}` (`IA.tex:948`) use
the intended $+$ sign.
-/

@[expose] public section

namespace Papers.arxiv_2501_15342

open EuclideanGeometry Filter Function Set intervalIntegral
open MeasureTheory (volume intervalIntegral_intervalIntegral_swap)
open scoped ContDiff RealInnerProductSpace Topology

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "PairFn" => (ℝ → ℝ) × (ℝ → ℝ)
local notation "CDiff" => ContDiff ℝ
local notation "DiffAt" => DifferentiableAt ℝ
local notation "evAll" => Eventually.of_forall
local notation "pSp" => planarCurveSpeed
local notation "pT" => planarCurveTangent
local notation "pN" => planarCurveNormal
local notation "pK" => planarCurveCurv
local notation "r90" => planarOutward90
local notation "sG" => surfaceGrad
local notation "sL" => surfaceLaplacian
local notation "sI" => surfaceIntegral
local notation "e2i" => extrinsicToIntrinsic
local notation "sp_ne0" => planarCurveSpeed_ne_zero_iff
local notation "in_tn" => inner_planarCurveTangent_planarCurveNormal
local notation "in_sl" => real_inner_smul_left
local notation "in_sr" => real_inner_smul_right
local notation "in_sq" => real_inner_self_eq_norm_sq
local notation "sGr" => surfaceGrad_real_apply

section Helpers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma diff1 {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {f : D → E}
    (hf : CDiff 1 f) : Differentiable ℝ f := hf.differentiable one_ne_zero
private lemma hd1 {f : ℝ → E} (hf : CDiff 1 f) (x : ℝ) : HasDerivAt f (deriv f x) x :=
  (diff1 hf x).hasDerivAt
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
private lemma deriv_swap {G : ℝ → ℝ → E} (hG : CDiff 2 (uncurry G)) (s t : ℝ) :
    deriv (fun τ ↦ deriv (G · τ) s) t = deriv (fun u ↦ deriv (G u) t) s := by
  have hF1 := hG.differentiable two_ne_zero
  have hdF := diff1 (hG.fderiv_right (m := 1) (by norm_num)) (s, t)
  let ap (v : ℝ × ℝ) := ContinuousLinearMap.apply ℝ E v
  have hd₁ : HasDerivAt (fun τ ↦ fderiv ℝ (uncurry G) (s, τ) (1, 0))
      ((ap (1, 0) ∘SL fderiv ℝ (fderiv ℝ (uncurry G)) (s, t)) (0, 1)) t := by
    change HasDerivAt ((ap (1, 0) ∘ fderiv ℝ (uncurry G)) ∘ (s, ·)) _ t
    exact ((ap (1, 0)).hasFDerivAt.comp (s, t) hdF.hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_const t s).prodMk (hasDerivAt_id' t))
  have hd₂ : HasDerivAt (fun u ↦ fderiv ℝ (uncurry G) (u, t) (0, 1))
      ((ap (0, 1) ∘SL fderiv ℝ (fderiv ℝ (uncurry G)) (s, t)) (1, 0)) s := by
    change HasDerivAt ((ap (0, 1) ∘ fderiv ℝ (uncurry G)) ∘ (·, t)) _ s
    exact ((ap (0, 1)).hasFDerivAt.comp (s, t) hdF.hasFDerivAt).comp_hasDerivAt s
      ((hasDerivAt_id' s).prodMk (hasDerivAt_const s t))
  rw [funext fun τ ↦ (dfst (hF1 (s, τ))).deriv, funext fun u ↦ (dsnd (hF1 (u, t))).deriv,
    hd₁.deriv, hd₂.deriv]
  exact hG.contDiffAt.isSymmSndFDerivAt (by simp) (0, 1) (1, 0)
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
private lemma hasDerivAt_norm' {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : ℝ → F} {f' : F} {x : ℝ} (hf : HasDerivAt f f' x) (hne : f x ≠ 0) :
    HasDerivAt (fun y ↦ ‖f y‖) (⟪f x, f'⟫ / ‖f x‖) x := by
  have hdn : DiffAt (fun y ↦ ‖f y‖) x := hf.differentiableAt.norm ℝ hne
  have hn0 : ‖f x‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hsq : HasDerivAt (fun y ↦ ‖f y‖ ^ 2) (2 * ‖f x‖ * deriv (fun y ↦ ‖f y‖) x) x :=
    (hdn.hasDerivAt.pow 2).congr_deriv (by simp [pow_one, mul_assoc])
  have hv : deriv (fun y ↦ ‖f y‖) x = ⟪f x, f'⟫ / ‖f x‖ := mul_left_cancel₀
    (mul_ne_zero two_ne_zero hn0) (by rw [hsq.unique hf.norm_sq]; field_simp [hn0])
  exact hv ▸ hdn.hasDerivAt
private lemma swap_iint {F : ℝ → ℝ → ℝ} (hF : Continuous (uncurry F)) :
    (∫ s in (0 : ℝ)..1, ∫ ts in (0 : ℝ)..1, F s ts) =
      ∫ ts in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, F s ts :=
  intervalIntegral_intervalIntegral_swap <|
    (hF.continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
private lemma icongr {f₁ f₂ : ℝ → ℝ} (h : ∀ s, f₁ s = f₂ s) :
    (∫ s in (0 : ℝ)..1, f₁ s) = ∫ s in (0 : ℝ)..1, f₂ s := integral_congr fun s _ ↦ h s
end Helpers

/-! ### 1. Bounded two-point kernels, force, and scalar density -/

/-- Two-point displacement vector $d(s, \tilde s) = \gamma(s) - \gamma(\tilde s) \in \mathbb{R}^2$.
-/
noncomputable def twoPointDisp (γ : ℝ → E2) (s ts : ℝ) : E2 := γ s - γ ts
lemma twoPointDisp_def (γ : ℝ → E2) (s ts : ℝ) : twoPointDisp γ s ts = γ s - γ ts := rfl
@[simp] lemma twoPointDisp_self (γ : ℝ → E2) (s : ℝ) : twoPointDisp γ s s = 0 := sub_self (γ s)
/-- Antisymmetry $d(\tilde s, s) = -d(s, \tilde s)$ of the two-point displacement vector. -/
theorem twoPointDisp_swap (γ : ℝ → E2) (s ts : ℝ) :
    twoPointDisp γ ts s = -twoPointDisp γ s ts := by simp [twoPointDisp_def]
/-- Symmetry $\|d(\tilde s, s)\| = \|d(s, \tilde s)\|$ of the Euclidean two-point distance. -/
theorem norm_twoPointDisp_swap (γ : ℝ → E2) (s ts : ℝ) :
    ‖twoPointDisp γ ts s‖ = ‖twoPointDisp γ s ts‖ := by rw [twoPointDisp_swap, norm_neg]
lemma norm_sq_twoPointDisp_swap (γ : ℝ → E2) (s ts : ℝ) :
    ‖twoPointDisp γ ts s‖ ^ 2 = ‖twoPointDisp γ s ts‖ ^ 2 := by rw [norm_twoPointDisp_swap]

/-- Bounded two-point self-interaction energy
$\mathcal{E}_{\mathrm{A}}(\gamma) = \int_0^1 \left(\int_0^1 \mathrm{A}(\|d(s,\tilde s)\|^2)
g(\tilde s)\,\mathrm{d}\tilde s\right) g(s)\,\mathrm{d}s$. -/
noncomputable def twoPointEnergy (A : ℝ → ℝ) (γ : ℝ → E2) : ℝ :=
  ∫ s in (0 : ℝ)..1,
    (∫ ts in (0 : ℝ)..1, A (‖twoPointDisp γ s ts‖ ^ 2) * pSp γ ts) * pSp γ s
lemma twoPointEnergy_def (A : ℝ → ℝ) (γ : ℝ → E2) : twoPointEnergy A γ =
    ∫ s in (0 : ℝ)..1,
      (∫ ts in (0 : ℝ)..1, A (‖twoPointDisp γ s ts‖ ^ 2) * pSp γ ts) * pSp γ s := rfl
/-- Double surface-integral representation of `twoPointEnergy` via `surfaceIntegral`. -/
theorem twoPointEnergy_eq_surfaceIntegral (A : ℝ → ℝ) (γ : ℝ → E2) : twoPointEnergy A γ =
    sI (pSp γ) (fun s ↦ sI (pSp γ) (fun ts ↦ A (‖twoPointDisp γ s ts‖ ^ 2))) := by
  simp only [twoPointEnergy_def, surfaceIntegral_def, smul_eq_mul, mul_comm]

/-- Nonlocal two-point force vector
$\mathbb{A}(s) = 4 \int_0^1 \mathrm{A}'(\|d(s,\tilde s)\|^2) d(s,\tilde s) g(\tilde s)\,
\mathrm{d}\tilde s$. -/
noncomputable def twoPointForce (A : ℝ → ℝ) (γ : ℝ → E2) (s : ℝ) : E2 :=
  (4 : ℝ) • ∫ ts in (0 : ℝ)..1,
    (deriv A (‖twoPointDisp γ s ts‖ ^ 2) * pSp γ ts) • twoPointDisp γ s ts
lemma twoPointForce_def (A : ℝ → ℝ) (γ : ℝ → E2) (s : ℝ) : twoPointForce A γ s = (4 : ℝ) •
    ∫ ts in (0 : ℝ)..1, (deriv A (‖twoPointDisp γ s ts‖ ^ 2) * pSp γ ts) • twoPointDisp γ s ts :=
  rfl
/-- Surface-integral representation of `twoPointForce`. -/
theorem twoPointForce_eq_surfaceIntegral (A : ℝ → ℝ) (γ : ℝ → E2) (s : ℝ) : twoPointForce A γ s =
    (4 : ℝ) • sI (pSp γ) (fun ts ↦ deriv A (‖twoPointDisp γ s ts‖ ^ 2) • twoPointDisp γ s ts) := by
  simp only [twoPointForce_def, surfaceIntegral_def, smul_smul, mul_comm]

/-- Scalar two-point surface energy density
$\mathrm{B}(s) = 2 \int_0^1 \mathrm{A}(\|d(s,\tilde s)\|^2) g(\tilde s)\,\mathrm{d}\tilde s$. -/
noncomputable def twoPointScalarDensity (A : ℝ → ℝ) (γ : ℝ → E2) (s : ℝ) : ℝ :=
  2 * ∫ ts in (0 : ℝ)..1, A (‖twoPointDisp γ s ts‖ ^ 2) * pSp γ ts
lemma twoPointScalarDensity_def (A : ℝ → ℝ) (γ : ℝ → E2) (s : ℝ) : twoPointScalarDensity A γ s =
    2 * ∫ ts in (0 : ℝ)..1, A (‖twoPointDisp γ s ts‖ ^ 2) * pSp γ ts := rfl
/-- Surface-integral representation of `twoPointScalarDensity`. -/
theorem twoPointScalarDensity_eq_surfaceIntegral (A : ℝ → ℝ) (γ : ℝ → E2) (s : ℝ) :
    twoPointScalarDensity A γ s = 2 * sI (pSp γ) (fun ts ↦ A (‖twoPointDisp γ s ts‖ ^ 2)) := by
  simp only [twoPointScalarDensity_def, surfaceIntegral_def, smul_eq_mul, mul_comm]
/-- Relation $\mathcal{E}_{\mathrm{A}}(\gamma) = \frac{1}{2}\int_{\mathbb{S}} \mathrm{B}\,
\mathrm{d}\sigma$ between `twoPointEnergy` and `twoPointScalarDensity`. -/
theorem twoPointEnergy_eq_half_surfaceIntegral_scalarDensity (A : ℝ → ℝ) (γ : ℝ → E2) :
    twoPointEnergy A γ = (1 / 2 : ℝ) * sI (pSp γ) (twoPointScalarDensity A γ) := by
  simp only [twoPointEnergy_def, surfaceIntegral_def, twoPointScalarDensity_def, smul_eq_mul]
  rw [show (fun s ↦ pSp γ s * (2 * ∫ ts in (0 : ℝ)..1, A (‖twoPointDisp γ s ts‖ ^ 2) * pSp γ ts)) =
      fun s ↦ 2 * ((∫ ts in (0 : ℝ)..1, A (‖twoPointDisp γ s ts‖ ^ 2) * pSp γ ts) * pSp γ s) from
    funext fun _ ↦ by ring, integral_const_mul]; ring
lemma periodic_twoPointForce {A : ℝ → ℝ} {γ : ℝ → E2} {P : ℝ} (hper : Periodic γ P) :
    Periodic (twoPointForce A γ) P := fun s ↦ by
  simp only [twoPointForce_def, twoPointDisp_def, hper s]
lemma periodic_twoPointScalarDensity {A : ℝ → ℝ} {γ : ℝ → E2} {P : ℝ} (hper : Periodic γ P) :
    Periodic (twoPointScalarDensity A γ) P := fun s ↦ by
  simp only [twoPointScalarDensity_def, twoPointDisp_def, hper s]

/-- Continuity of the nonlocal two-point force `twoPointForce A γ` for $C^1$ data. -/
lemma continuous_twoPointForce {A : ℝ → ℝ} {γ : ℝ → E2} (hA : CDiff 1 A) (hγ : CDiff 1 γ) :
    Continuous (twoPointForce A γ) := by
  have hd : Continuous (fun p : ℝ × ℝ ↦ twoPointDisp γ p.1 p.2) :=
    (hγ.continuous.comp continuous_fst).sub (hγ.continuous.comp continuous_snd)
  have hint : Continuous (uncurry fun s ts ↦
      (deriv A (‖twoPointDisp γ s ts‖ ^ 2) * pSp γ ts) • twoPointDisp γ s ts) :=
    (((hA.continuous_deriv le_rfl).comp (hd.norm.pow 2)).mul
      ((hγ.continuous_deriv le_rfl).norm.comp continuous_snd)).smul hd
  exact (continuous_parametric_intervalIntegral_of_continuous' hint 0 1).const_smul (4 : ℝ)
private lemma inner_twoPointForce {A : ℝ → ℝ} {γ : ℝ → E2} (hA : CDiff 1 A) (hγ : CDiff 1 γ)
    (s : ℝ) (w : E2) : ⟪twoPointForce A γ s, w⟫ = 4 * ∫ ts in (0 : ℝ)..1,
      deriv A (‖twoPointDisp γ s ts‖ ^ 2) * ⟪twoPointDisp γ s ts, w⟫ * pSp γ ts := by
  let L : E2 →L[ℝ] ℝ := innerSL ℝ w
  have hd : Continuous (fun ts ↦ twoPointDisp γ s ts) := continuous_const.sub hγ.continuous
  have hi : IntervalIntegrable (fun ts ↦ (deriv A (‖twoPointDisp γ s ts‖ ^ 2) * pSp γ ts) •
      twoPointDisp γ s ts) volume 0 1 := ((((hA.continuous_deriv le_rfl).comp
    (hd.norm.pow 2)).mul (hγ.continuous_deriv le_rfl).norm).smul hd).intervalIntegrable 0 1
  rw [twoPointForce_def, in_sl, real_inner_comm]
  change 4 * L (∫ ts in (0 : ℝ)..1, _) = _
  rw [← L.intervalIntegral_comp_comm hi]; congr 1
  exact icongr fun ts ↦ by simp only [L, innerSL_apply_apply, in_sr, real_inner_comm w]; ring
private lemma hasDerivAt_twoPointScalarDensity {A : ℝ → ℝ} {γ : ℝ → E2} (hA : CDiff 1 A)
    (hγ : CDiff 1 γ) (s : ℝ) : HasDerivAt (twoPointScalarDensity A γ)
      (4 * ∫ ts in (0 : ℝ)..1, deriv A (‖twoPointDisp γ s ts‖ ^ 2) *
        ⟪twoPointDisp γ s ts, deriv γ s⟫ * pSp γ ts) s := by
  let F : ℝ → ℝ → ℝ := fun u ts ↦ A (‖twoPointDisp γ u ts‖ ^ 2) * pSp γ ts
  let F' : ℝ → ℝ → ℝ := fun u ts ↦
    deriv A (‖twoPointDisp γ u ts‖ ^ 2) * (2 * ⟪twoPointDisp γ u ts, deriv γ u⟫) * pSp γ ts
  have hdγc := hγ.continuous_deriv le_rfl
  have hd : Continuous (fun p : ℝ × ℝ ↦ twoPointDisp γ p.1 p.2) :=
    (hγ.continuous.comp continuous_fst).sub (hγ.continuous.comp continuous_snd)
  have hFc : Continuous (uncurry F) :=
    (hA.continuous.comp (hd.norm.pow 2)).mul (hdγc.norm.comp continuous_snd)
  have hF'c : Continuous (uncurry F') := (((hA.continuous_deriv le_rfl).comp (hd.norm.pow 2)).mul
    ((hd.inner (hdγc.comp continuous_fst)).const_mul 2)).mul (hdγc.norm.comp continuous_snd)
  have hderiv := (hasDerivAt_int (F := F) (F' := F') hFc hF'c (a := 0) (b := 1) (t₀ := s)
    fun u ts ↦ by
      have hd_d : HasDerivAt (fun r ↦ twoPointDisp γ r ts) (deriv γ u) u :=
        (hd1 hγ u).sub_const (γ ts)
      refine (((hd1 hA _).scomp u hd_d.norm_sq).mul_const (pSp γ ts)).congr_deriv ?_
      simp only [F', smul_eq_mul]; ring).const_mul 2
  refine (hderiv.congr_of_eventuallyEq (evAll fun _ ↦ rfl)).congr_deriv ?_
  rw [← integral_const_mul, ← integral_const_mul]; exact icongr fun ts ↦ by simp only [F']; ring
/-- Continuous differentiability of `twoPointScalarDensity A γ` for $C^1$ data. -/
lemma contDiff_one_twoPointScalarDensity {A : ℝ → ℝ} {γ : ℝ → E2} (hA : CDiff 1 A)
    (hγ : CDiff 1 γ) : CDiff 1 (twoPointScalarDensity A γ) := by
  refine contDiff_one_iff_deriv.mpr
    ⟨fun s ↦ (hasDerivAt_twoPointScalarDensity hA hγ s).differentiableAt, ?_⟩
  rw [funext fun s ↦ (hasDerivAt_twoPointScalarDensity hA hγ s).deriv]
  have hdγc := hγ.continuous_deriv le_rfl
  have hd : Continuous (fun p : ℝ × ℝ ↦ twoPointDisp γ p.1 p.2) :=
    (hγ.continuous.comp continuous_fst).sub (hγ.continuous.comp continuous_snd)
  have hint : Continuous (uncurry fun s ts ↦ deriv A (‖twoPointDisp γ s ts‖ ^ 2) *
      ⟪twoPointDisp γ s ts, deriv γ s⟫ * pSp γ ts) :=
    (((hA.continuous_deriv le_rfl).comp (hd.norm.pow 2)).mul
      (hd.inner (hdγc.comp continuous_fst))).mul (hdγc.norm.comp continuous_snd)
  exact continuous_const.mul (continuous_parametric_intervalIntegral_of_continuous' hint 0 1)

/-- Tangential differential relation $\nabla_s \mathrm{B}(s) = \langle \mathbb{A}(s), \tau(s)
\rangle$ for a $C^1$ interaction kernel $\mathrm{A}$ and a $C^1$ planar curve $\gamma$. -/
theorem surfaceGrad_twoPointScalarDensity {A : ℝ → ℝ} {γ : ℝ → E2} (hA : CDiff 1 A)
    (hγ : CDiff 1 γ) (s : ℝ) :
    sG (pSp γ) (twoPointScalarDensity A γ) s = ⟪twoPointForce A γ s, pT γ s⟫ := by
  rw [sGr, (hasDerivAt_twoPointScalarDensity hA hγ s).deriv, inner_twoPointForce hA hγ s (pT γ s),
    div_eq_mul_inv, mul_assoc, ← integral_mul_const]
  congr 1; exact icongr fun ts ↦ by simp only [planarCurveTangent_def, in_sr]; ring

/-- Extrinsic $L^2(\mathbb{S}, \mathrm{d}\sigma)$ gradient
$\nabla_{\mathrm{E}}\mathcal{E}_{\mathrm{A}} = (\mathbb{A}\cdot n + \kappa \mathrm{B}, 0)$. -/
noncomputable def twoPointExtrinsicGrad (A : ℝ → ℝ) (γ : ℝ → E2) : PairFn :=
  (fun s ↦ ⟪twoPointForce A γ s, pN γ s⟫ + pK γ s * twoPointScalarDensity A γ s, fun _ ↦ 0)
lemma twoPointExtrinsicGrad_def (A : ℝ → ℝ) (γ : ℝ → E2) : twoPointExtrinsicGrad A γ =
    (fun s ↦ ⟪twoPointForce A γ s, pN γ s⟫ + pK γ s * twoPointScalarDensity A γ s, fun _ ↦ 0) :=
  rfl
@[simp, grind =] lemma twoPointExtrinsicGrad_fst_apply (A : ℝ → ℝ) (γ : ℝ → E2) (s : ℝ) :
    (twoPointExtrinsicGrad A γ).1 s =
      ⟪twoPointForce A γ s, pN γ s⟫ + pK γ s * twoPointScalarDensity A γ s := rfl
@[simp, grind =] lemma twoPointExtrinsicGrad_snd_apply (A : ℝ → ℝ) (γ : ℝ → E2) (s : ℝ) :
    (twoPointExtrinsicGrad A γ).2 s = 0 := rfl

/-- Normal velocity $\mathbb{V}^n_{\mathrm{A}}(s) = -(\langle \mathbb{A}(s), n(s) \rangle +
\kappa(s)\mathrm{B}(s))$ of the two-point $L^2(\mathbb{S})$ gradient flow. -/
noncomputable def twoPointNormalVelocity (A : ℝ → ℝ) (γ : ℝ → E2) (s : ℝ) : ℝ :=
  -(⟪twoPointForce A γ s, pN γ s⟫ + pK γ s * twoPointScalarDensity A γ s)
lemma twoPointNormalVelocity_def (A : ℝ → ℝ) (γ : ℝ → E2) (s : ℝ) : twoPointNormalVelocity A γ s =
    -(⟪twoPointForce A γ s, pN γ s⟫ + pK γ s * twoPointScalarDensity A γ s) := rfl
lemma twoPointNormalVelocity_eq_neg_fst (A : ℝ → ℝ) (γ : ℝ → E2) (s : ℝ) :
    twoPointNormalVelocity A γ s = -(twoPointExtrinsicGrad A γ).1 s := rfl
/-- Pairing formula $\langle \nabla_{\mathrm{E}}\mathcal{E}_{\mathrm{A}}, \mathbb{V}
\rangle_{L^2(\mathbb{S})} = \int_0^1 (\langle \mathbb{A}, n \rangle + \kappa\mathrm{B})
\mathbb{V}^n g\,\mathrm{d}s$. -/
theorem surfacePairInner_twoPointExtrinsicGrad (A : ℝ → ℝ) (γ : ℝ → E2) (V : PairFn) :
    surfacePairInner (pSp γ) (twoPointExtrinsicGrad A γ) V = ∫ s in (0 : ℝ)..1,
      (⟪twoPointForce A γ s, pN γ s⟫ + pK γ s * twoPointScalarDensity A γ s) * V.1 s * pSp γ s := by
  simp only [surfacePairInner_def, twoPointExtrinsicGrad_fst_apply,
    twoPointExtrinsicGrad_snd_apply, zero_mul, add_zero]

/-! ### 2. First variation of the bounded two-point energy -/

section FirstVariation
variable {A : ℝ → ℝ}

private lemma evolSpeedC2 {γ : ℝ → ℝ → E2} (hγ : CDiff 2 (uncurry γ))
    (hreg : ∀ s t, deriv (γ · t) s ≠ 0) : CDiff 1 (uncurry fun s t ↦ pSp (γ · t) s) ∧
      ∀ s t, HasDerivAt (fun τ ↦ pSp (γ · τ) s) (deriv (fun τ ↦ pSp (γ · τ) s) t) t := by
  have hg : CDiff 1 (uncurry fun s t ↦ pSp (γ · t) s) := by
    convert (cDeriv₁ (n := 1) (cd11 hγ)).norm ℝ (fun ⟨s, t⟩ ↦ hreg s t) using 1
    ext ⟨_, _⟩; exact planarCurveSpeed_def _ _
  exact ⟨hg, fun s t ↦ hd1 (cSlice₂ hg s) t⟩
/-- Instantaneous speed variation $\partial_t g(s, t_0) = g(s, t_0)(\nabla_s \mathbb{V}^\tau +
\kappa \mathbb{V}^n)$ along a $C^2$ regular curve family. -/
lemma deriv_planarCurveSpeed_at_vel {γ : ℝ → ℝ → E2} {Vn Vτ : ℝ → ℝ} {t₀ : ℝ}
    (hγ : CDiff 2 (uncurry γ)) (hreg : ∀ s t, deriv (γ · t) s ≠ 0) (hVn : CDiff 1 Vn)
    (hVτ : CDiff 1 Vτ) (hvel : ∀ u, deriv (γ u) t₀ = Vn u • pN (γ · t₀) u + Vτ u • pT (γ · t₀) u)
    (s : ℝ) : deriv (fun t ↦ pSp (γ · t) s) t₀ =
      pSp (γ · t₀) s * (sG (pSp (γ · t₀)) Vτ s + pK (γ · t₀) s * Vn s) := by
  have hγ₀ := cSlice₁ hγ t₀; have hreg₀ := fun u ↦ hreg u t₀
  have hg_ne := (sp_ne0 (γ · t₀) s).mpr (hreg₀ s)
  have hdV : HasDerivAt (fun u ↦ Vn u • pN (γ · t₀) u + Vτ u • pT (γ · t₀) u)
      ((Vn s • ((pSp (γ · t₀) s * pK (γ · t₀) s) • pT (γ · t₀) s) +
          deriv Vn s • pN (γ · t₀) s) +
        (Vτ s • (-(pSp (γ · t₀) s * pK (γ · t₀) s) • pN (γ · t₀) s) +
          deriv Vτ s • pT (γ · t₀) s)) s :=
    ((hd1 hVn s).smul (hasDerivAt_planarCurveNormal hγ₀ hreg₀ s)).add
      ((hd1 hVτ s).smul (hasDerivAt_planarCurveTangent hγ₀ hreg₀ s))
  rw [funext fun τ ↦ planarCurveSpeed_def (γ · τ) s,
    (hasDerivAt_norm' (hd1 (cSlice₂ (cDeriv₁ (n := 1) (cd11 hγ)) s) t₀) (hreg₀ s)).deriv,
    ← planarCurveSpeed_def, ← smul_planarCurveTangent (hreg₀ s), deriv_swap hγ s t₀, funext hvel]
  change ⟪pSp (γ · t₀) s • pT (γ · t₀) s,
    deriv (fun u ↦ Vn u • pN (γ · t₀) u + Vτ u • pT (γ · t₀) u) s⟫ / pSp (γ · t₀) s = _
  rw [hdV.deriv, in_sl, inner_add_right, inner_add_right, inner_add_right]
  simp only [in_sr, neg_smul, inner_neg_right, in_tn, in_sq, sGr]
  rw [norm_planarCurveTangent (hreg₀ s)]; field_simp [hg_ne]; ring
private noncomputable def tpIntegrand (A : ℝ → ℝ) (γ : ℝ → ℝ → E2) (t s ts : ℝ) : ℝ :=
  A (‖twoPointDisp (γ · t) s ts‖ ^ 2) * pSp (γ · t) ts * pSp (γ · t) s
private noncomputable def tpIntegrandDeriv (A : ℝ → ℝ) (γ : ℝ → ℝ → E2) (t s ts : ℝ) : ℝ :=
  (deriv A (‖twoPointDisp (γ · t) s ts‖ ^ 2) *
      (2 * ⟪twoPointDisp (γ · t) s ts, deriv (γ s) t - deriv (γ ts) t⟫) * pSp (γ · t) ts +
    A (‖twoPointDisp (γ · t) s ts‖ ^ 2) * deriv (fun τ ↦ pSp (γ · τ) ts) t) * pSp (γ · t) s +
  (A (‖twoPointDisp (γ · t) s ts‖ ^ 2) * pSp (γ · t) ts) * deriv (fun τ ↦ pSp (γ · τ) s) t

/-- Raw first variation formula for `twoPointEnergy` along a $C^2$ regular curve family
$\gamma(s, t)$ at $t = t_0$. -/
theorem hasDerivAt_twoPointEnergy_raw {γ : ℝ → ℝ → E2} (hA : CDiff 1 A)
    (hγ : CDiff 2 (uncurry γ)) (hreg : ∀ s t, deriv (γ · t) s ≠ 0) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ twoPointEnergy A (fun s ↦ γ s t))
      (∫ s in (0 : ℝ)..1, (∫ ts in (0 : ℝ)..1,
        (2 * deriv A (‖twoPointDisp (γ · t₀) s ts‖ ^ 2) *
            ⟪twoPointDisp (γ · t₀) s ts, deriv (γ s) t₀ - deriv (γ ts) t₀⟫ +
          A (‖twoPointDisp (γ · t₀) s ts‖ ^ 2) *
            (deriv (fun t ↦ pSp (γ · t) s) t₀ / pSp (γ · t₀) s +
              deriv (fun t ↦ pSp (γ · t) ts) t₀ / pSp (γ · t₀) ts)) *
          pSp (γ · t₀) ts) * pSp (γ · t₀) s) t₀ := by
  obtain ⟨hg_cd, hgd⟩ := evolSpeedC2 hγ hreg
  have hA0 : CDiff (0 : ℕ∞) A := contDiff_zero.mpr hA.continuous
  have hdA0 : CDiff (0 : ℕ∞) (deriv A) := contDiff_zero.mpr (hA.continuous_deriv le_rfl)
  have hγ0 : CDiff (0 : ℕ∞) (uncurry γ) := hγ.of_le (by simp)
  have hdγt0 : CDiff (0 : ℕ∞) (uncurry fun s t ↦ deriv (γ s) t) :=
    (cDeriv₂ (n := 1) (cd11 hγ)).of_le (by simp)
  have hg0 : CDiff (0 : ℕ∞) (uncurry fun s t ↦ pSp (γ · t) s) := hg_cd.of_le (by simp)
  have hdg0 : CDiff (0 : ℕ∞) (uncurry fun s t ↦ deriv (fun τ ↦ pSp (γ · τ) s) t) := by
    simpa using cDeriv₂ (n := 0) (cd01 hg_cd)
  have hp₁ : CDiff (0 : ℕ∞) (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.2, q.1.1)) :=
    contDiff_fst.snd.prodMk contDiff_fst.fst
  have hp₂ : CDiff (0 : ℕ∞) (fun q : (ℝ × ℝ) × ℝ ↦ (q.2, q.1.1)) :=
    contDiff_snd.prodMk contDiff_fst.fst
  have hcd_d : CDiff (0 : ℕ∞) (fun q : (ℝ × ℝ) × ℝ ↦ twoPointDisp (γ · q.1.1) q.1.2 q.2) :=
    (hγ0.comp hp₁).sub (hγ0.comp hp₂)
  have hcd_dv : CDiff (0 : ℕ∞) (fun q : (ℝ × ℝ) × ℝ ↦
      deriv (γ q.1.2) q.1.1 - deriv (γ q.2) q.1.1) := (hdγt0.comp hp₁).sub (hdγt0.comp hp₂)
  have hc_nsq : CDiff (0 : ℕ∞) (fun q : (ℝ × ℝ) × ℝ ↦
      ‖twoPointDisp (γ · q.1.1) q.1.2 q.2‖ ^ 2) := by
    simpa only [in_sq] using hcd_d.inner ℝ hcd_d
  have hc_inn : CDiff (0 : ℕ∞) (fun q : (ℝ × ℝ) × ℝ ↦
      ⟪twoPointDisp (γ · q.1.1) q.1.2 q.2, deriv (γ q.1.2) q.1.1 - deriv (γ q.2) q.1.1⟫) :=
    hcd_d.inner ℝ hcd_dv
  have hΦ_cd := ((hA0.comp hc_nsq).mul (hg0.comp hp₂)).mul (hg0.comp hp₁)
  have hΦ'_cd := ((((hdA0.comp hc_nsq).mul ((contDiff_const (c := (2 : ℝ))).mul hc_inn)).mul
      (hg0.comp hp₂)).add ((hA0.comp hc_nsq).mul (hdg0.comp hp₂)) |>.mul (hg0.comp hp₁)).add
    (((hA0.comp hc_nsq).mul (hg0.comp hp₂)).mul (hdg0.comp hp₁))
  have hd_Φ (t s ts : ℝ) : HasDerivAt (fun τ ↦ tpIntegrand A γ τ s ts)
      (tpIntegrandDeriv A γ t s ts) t := by
    have hd_d : HasDerivAt (fun τ ↦ twoPointDisp (γ · τ) s ts)
        (deriv (γ s) t - deriv (γ ts) t) t :=
      ((cSlice₂ hγ s).differentiable two_ne_zero t).hasDerivAt.sub
        ((cSlice₂ hγ ts).differentiable two_ne_zero t).hasDerivAt
    exact ((((hd1 hA _).scomp t hd_d.norm_sq).congr_deriv (by simp [smul_eq_mul]; ring)).mul
      (hgd ts t)).mul (hgd s t)
  have hd_inner (t s : ℝ) : HasDerivAt (fun τ ↦ ∫ ts in (0 : ℝ)..1, tpIntegrand A γ τ s ts)
      (∫ ts in (0 : ℝ)..1, tpIntegrandDeriv A γ t s ts) t := by
    have hs_cd : CDiff (0 : ℕ∞) (fun p : ℝ × ℝ ↦ ((p.1, s), p.2)) :=
      (contDiff_fst.prodMk (contDiff_const (c := s))).prodMk contDiff_snd
    exact hasDerivAt_int (F := fun τ ts ↦ tpIntegrand A γ τ s ts)
      (F' := fun τ ts ↦ tpIntegrandDeriv A γ τ s ts)
      (hΦ_cd.comp hs_cd).continuous (hΦ'_cd.comp hs_cd).continuous (fun τ ts ↦ hd_Φ τ s ts)
  have hd_outer : HasDerivAt
      (fun t ↦ ∫ s in (0 : ℝ)..1, ∫ ts in (0 : ℝ)..1, tpIntegrand A γ t s ts)
      (∫ s in (0 : ℝ)..1, ∫ ts in (0 : ℝ)..1, tpIntegrandDeriv A γ t₀ s ts) t₀ :=
    hasDerivAt_int (F := fun t s ↦ ∫ ts in (0 : ℝ)..1, tpIntegrand A γ t s ts)
      (F' := fun t s ↦ ∫ ts in (0 : ℝ)..1, tpIntegrandDeriv A γ t s ts)
      (hΦ_cd.parametric_intervalIntegral (μ := volume) (a := 0) (b := 1)).continuous
      (hΦ'_cd.parametric_intervalIntegral (μ := volume) (a := 0) (b := 1)).continuous hd_inner
  rw [show (fun t ↦ twoPointEnergy A (fun s ↦ γ s t)) = fun t ↦ ∫ s in (0 : ℝ)..1,
      ∫ ts in (0 : ℝ)..1, tpIntegrand A γ t s ts from
    funext fun t ↦ icongr fun s ↦ (integral_mul_const _ _).symm]
  refine hd_outer.congr_deriv (icongr fun s ↦ ?_); rw [← integral_mul_const]
  refine icongr fun ts ↦ ?_
  have h1 := div_mul_cancel₀ (deriv (fun t ↦ pSp (γ · t) s) t₀)
    ((sp_ne0 (γ · t₀) s).mpr (hreg s t₀))
  have h2 := div_mul_cancel₀ (deriv (fun t ↦ pSp (γ · t) ts) t₀)
    ((sp_ne0 (γ · t₀) ts).mpr (hreg ts t₀))
  simp only [tpIntegrandDeriv]; linear_combination
    -A (‖twoPointDisp (γ · t₀) s ts‖ ^ 2) * pSp (γ · t₀) ts * h1 -
      A (‖twoPointDisp (γ · t₀) s ts‖ ^ 2) * pSp (γ · t₀) s * h2

private lemma double_integral_symm_add {K : ℝ → ℝ → ℝ} (hK : Continuous (uncurry K)) :
    (∫ s in (0 : ℝ)..1, ∫ ts in (0 : ℝ)..1, (K s ts + K ts s)) =
      2 * ∫ s in (0 : ℝ)..1, ∫ ts in (0 : ℝ)..1, K s ts := by
  have hKs : Continuous (uncurry fun s ts ↦ K ts s) := hK.comp continuous_swap
  have hadd (s : ℝ) : (∫ ts in (0 : ℝ)..1, (K s ts + K ts s)) =
      (∫ ts in (0 : ℝ)..1, K s ts) + ∫ ts in (0 : ℝ)..1, K ts s :=
    integral_add ((hK.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
      ((hKs.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
  rw [funext hadd, integral_add
      ((continuous_parametric_intervalIntegral_of_continuous' hK 0 1).intervalIntegrable 0 1)
      ((continuous_parametric_intervalIntegral_of_continuous' hKs 0 1).intervalIntegrable 0 1),
    swap_iint hKs]; ring

/-- Symmetrization of the two-point energy variation by exchanging $(s, \tilde s)$ and using
$d(\tilde s, s) = -d(s, \tilde s)$. -/
theorem twoPointEnergy_variation_symm_eq {γ : ℝ → E2} {Vn Vτ : ℝ → ℝ} (hA : CDiff 1 A)
    (hγ : CDiff 2 γ) (hreg : ∀ s, deriv γ s ≠ 0) (hVn : Continuous Vn) (hVτ : CDiff 1 Vτ) :
    let Vvec := fun u ↦ Vn u • pN γ u + Vτ u • pT γ u
    let divV := fun u ↦ pK γ u * Vn u + sG (pSp γ) Vτ u
    (∫ s in (0 : ℝ)..1, (∫ ts in (0 : ℝ)..1,
        (2 * deriv A (‖twoPointDisp γ s ts‖ ^ 2) * ⟪twoPointDisp γ s ts, Vvec s - Vvec ts⟫ +
          A (‖twoPointDisp γ s ts‖ ^ 2) * (divV s + divV ts)) * pSp γ ts) * pSp γ s) =
      2 * ∫ s in (0 : ℝ)..1, (∫ ts in (0 : ℝ)..1,
        (2 * deriv A (‖twoPointDisp γ s ts‖ ^ 2) * ⟪twoPointDisp γ s ts, Vvec s⟫ +
          A (‖twoPointDisp γ s ts‖ ^ 2) * divV s) * pSp γ ts) * pSp γ s := by
  intro Vvec divV
  have hγ11 := cd11 hγ; have hg_cd := contDiff_planarCurveSpeed (n := 1) hγ11 hreg
  have hgc := hg_cd.continuous
  have hVc : Continuous Vvec :=
    (hVn.smul (contDiff_planarCurveNormal (n := 1) hγ11 hreg).continuous).add
      (hVτ.continuous.smul (contDiff_planarCurveTangent (n := 1) hγ11 hreg).continuous)
  have hdivc : Continuous divV := ((contDiff_planarCurveCurv (n := 0) (cd02 hγ) hreg).continuous.mul
    hVn).add (contDiff_surfaceGrad (n := 0) (hg_cd.of_le (by norm_num))
      (fun u ↦ (sp_ne0 γ u).mpr (hreg u)) (cd01 hVτ)).continuous
  let K : ℝ → ℝ → ℝ := fun s ts ↦ (2 * deriv A (‖twoPointDisp γ s ts‖ ^ 2) *
    ⟪twoPointDisp γ s ts, Vvec s⟫ + A (‖twoPointDisp γ s ts‖ ^ 2) * divV s) * pSp γ ts * pSp γ s
  have hd : Continuous (fun p : ℝ × ℝ ↦ twoPointDisp γ p.1 p.2) :=
    (hγ.continuous.comp continuous_fst).sub (hγ.continuous.comp continuous_snd)
  have hKc : Continuous (uncurry K) :=
    (((((hA.continuous_deriv le_rfl).comp (hd.norm.pow 2)).const_mul 2 |>.mul
        (hd.inner (hVc.comp continuous_fst))).add
      ((hA.continuous.comp (hd.norm.pow 2)).mul (hdivc.comp continuous_fst))).mul
      (hgc.comp continuous_snd)).mul (hgc.comp continuous_fst)
  have hlhs : (∫ s in (0 : ℝ)..1, (∫ ts in (0 : ℝ)..1, (2 * deriv A (‖twoPointDisp γ s ts‖ ^ 2) *
      ⟪twoPointDisp γ s ts, Vvec s - Vvec ts⟫ + A (‖twoPointDisp γ s ts‖ ^ 2) *
      (divV s + divV ts)) * pSp γ ts) * pSp γ s) =
      ∫ s in (0 : ℝ)..1, ∫ ts in (0 : ℝ)..1, (K s ts + K ts s) := icongr fun s ↦ by
    rw [← integral_mul_const]; exact icongr fun ts ↦ by
      simp only [K, inner_sub_right, twoPointDisp_swap γ s ts, norm_neg, inner_neg_left]; ring
  rw [hlhs, double_integral_symm_add hKc, icongr fun s ↦ integral_mul_const _ _]

/-- Periodic integration-by-parts reduction of the symmetrized two-point variation, exhibiting
$\tau(s) - \nabla_s\gamma(s) = 0$ and identifying the variation with
$\langle \nabla_{\mathrm{E}}\mathcal{E}_{\mathrm{A}}, (\mathbb{V}^n, \mathbb{V}^\tau)
\rangle_{L^2(\mathbb{S})}$. -/
theorem twoPointEnergy_variation_ibp_eq {γ : ℝ → E2} {Vn Vτ : ℝ → ℝ} (hA : CDiff 1 A)
    (hγ : CDiff 2 γ) (hγ_per : Periodic γ 1) (hreg : ∀ s, deriv γ s ≠ 0) (hVn : Continuous Vn)
    (hVτ : CDiff 1 Vτ) (hVτ_per : Periodic Vτ 1) :
    (2 * ∫ s in (0 : ℝ)..1, (∫ ts in (0 : ℝ)..1,
        (2 * deriv A (‖twoPointDisp γ s ts‖ ^ 2) *
            ⟪twoPointDisp γ s ts, Vn s • pN γ s + Vτ s • pT γ s⟫ +
          A (‖twoPointDisp γ s ts‖ ^ 2) * (pK γ s * Vn s + sG (pSp γ) Vτ s)) *
            pSp γ ts) * pSp γ s =
      ∫ s in (0 : ℝ)..1,
        ((⟪twoPointForce A γ s, pN γ s⟫ + pK γ s * twoPointScalarDensity A γ s) * Vn s +
          ⟪twoPointForce A γ s, pT γ s - sG (pSp γ) γ s⟫ * Vτ s) * pSp γ s) ∧
    (2 * ∫ s in (0 : ℝ)..1, (∫ ts in (0 : ℝ)..1,
        (2 * deriv A (‖twoPointDisp γ s ts‖ ^ 2) *
            ⟪twoPointDisp γ s ts, Vn s • pN γ s + Vτ s • pT γ s⟫ +
          A (‖twoPointDisp γ s ts‖ ^ 2) * (pK γ s * Vn s + sG (pSp γ) Vτ s)) *
            pSp γ ts) * pSp γ s =
      surfacePairInner (pSp γ) (twoPointExtrinsicGrad A γ) (Vn, Vτ)) := by
  have hγ11 := cd11 hγ; have hγ1 := hγ.of_le one_le_two
  have hg_ne := fun s ↦ (sp_ne0 γ s).mpr (hreg s)
  have hg_cd := contDiff_planarCurveSpeed (n := 1) hγ11 hreg; have hgc := hg_cd.continuous
  have hFc := continuous_twoPointForce hA hγ1
  have hB_cd := contDiff_one_twoPointScalarDensity hA hγ1
  have h_in (s : ℝ) : 2 * ((∫ ts in (0 : ℝ)..1, (2 * deriv A (‖twoPointDisp γ s ts‖ ^ 2) *
      ⟪twoPointDisp γ s ts, Vn s • pN γ s + Vτ s • pT γ s⟫ + A (‖twoPointDisp γ s ts‖ ^ 2) *
      (pK γ s * Vn s + sG (pSp γ) Vτ s)) * pSp γ ts) * pSp γ s) =
      ((⟪twoPointForce A γ s, pN γ s⟫ + pK γ s * twoPointScalarDensity A γ s) * Vn s +
        ⟪twoPointForce A γ s, pT γ s⟫ * Vτ s) * pSp γ s +
        twoPointScalarDensity A γ s * sG (pSp γ) Vτ s * pSp γ s := by
    let w := Vn s • pN γ s + Vτ s • pT γ s; let c := pK γ s * Vn s + sG (pSp γ) Vτ s
    have hd_s : Continuous (fun ts ↦ twoPointDisp γ s ts) := continuous_const.sub hγ.continuous
    have hi1 : IntervalIntegrable (fun ts ↦ 2 * (deriv A (‖twoPointDisp γ s ts‖ ^ 2) *
        ⟪twoPointDisp γ s ts, w⟫ * pSp γ ts)) volume 0 1 := (continuous_const.mul
      ((((hA.continuous_deriv le_rfl).comp (hd_s.norm.pow 2)).mul
        (hd_s.inner continuous_const)).mul hgc)).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun ts ↦ (A (‖twoPointDisp γ s ts‖ ^ 2) * pSp γ ts) * c)
        volume 0 1 :=
      (((hA.continuous.comp (hd_s.norm.pow 2)).mul hgc).mul continuous_const).intervalIntegrable 0 1
    rw [show (fun ts ↦ (2 * deriv A (‖twoPointDisp γ s ts‖ ^ 2) * ⟪twoPointDisp γ s ts, w⟫ +
        A (‖twoPointDisp γ s ts‖ ^ 2) * c) * pSp γ ts) = fun ts ↦ 2 * (deriv A
        (‖twoPointDisp γ s ts‖ ^ 2) * ⟪twoPointDisp γ s ts, w⟫ * pSp γ ts) +
        (A (‖twoPointDisp γ s ts‖ ^ 2) * pSp γ ts) * c from funext fun _ ↦ by ring,
      integral_add hi1 hi2, integral_const_mul, integral_mul_const]
    have hfw : 2 * (2 * ∫ ts in (0 : ℝ)..1, deriv A (‖twoPointDisp γ s ts‖ ^ 2) *
        ⟪twoPointDisp γ s ts, w⟫ * pSp γ ts) = ⟪twoPointForce A γ s, w⟫ := by
      rw [inner_twoPointForce hA hγ1 s w]; ring
    have hB : 2 * ∫ ts in (0 : ℝ)..1, A (‖twoPointDisp γ s ts‖ ^ 2) * pSp γ ts =
        twoPointScalarDensity A γ s := (twoPointScalarDensity_def A γ s).symm
    have hexp : ⟪twoPointForce A γ s, w⟫ = Vn s * ⟪twoPointForce A γ s, pN γ s⟫ +
        Vτ s * ⟪twoPointForce A γ s, pT γ s⟫ := by simp only [w, inner_add_right, in_sr]
    linear_combination pSp γ s * hfw + c * pSp γ s * hB + pSp γ s * hexp
  have hibp := surfaceInner_surfaceGrad_eq_neg hB_cd hVτ
    (periodic_twoPointScalarDensity hγ_per) hVτ_per hg_ne
  rw [surfaceInner_def, surfaceInner_def] at hibp
  have hsgB (s : ℝ) : sG (pSp γ) (twoPointScalarDensity A γ) s =
      ⟪twoPointForce A γ s, sG (pSp γ) γ s⟫ := by
    rw [surfaceGrad_curve_eq_planarCurveTangent]; exact surfaceGrad_twoPointScalarDensity hA hγ1 s
  have hi_base : IntervalIntegrable (fun s ↦ (⟪twoPointForce A γ s, pN γ s⟫ +
      pK γ s * twoPointScalarDensity A γ s) * Vn s * pSp γ s) volume 0 1 :=
    ((((hFc.inner (contDiff_planarCurveNormal (n := 1) hγ11 hreg).continuous).add
      ((contDiff_planarCurveCurv (n := 0) (cd02 hγ) hreg).continuous.mul hB_cd.continuous)).mul
      hVn).mul hgc).intervalIntegrable 0 1
  have hi_tau1 : IntervalIntegrable (fun s ↦ ⟪twoPointForce A γ s, pT γ s⟫ * Vτ s * pSp γ s)
      volume 0 1 := (((hFc.inner (contDiff_planarCurveTangent (n := 1) hγ11 hreg).continuous).mul
    hVτ.continuous).mul hgc).intervalIntegrable 0 1
  have hi_tau2 : IntervalIntegrable (fun s ↦ ⟪twoPointForce A γ s, sG (pSp γ) γ s⟫ * Vτ s *
      pSp γ s) volume 0 1 := by simpa only [surfaceGrad_curve_eq_planarCurveTangent] using hi_tau1
  have hi_main : IntervalIntegrable (fun s ↦ ((⟪twoPointForce A γ s, pN γ s⟫ + pK γ s *
      twoPointScalarDensity A γ s) * Vn s + ⟪twoPointForce A γ s, pT γ s⟫ * Vτ s) * pSp γ s)
      volume 0 1 := by convert hi_base.add hi_tau1 using 1; ext s; ring
  have hi_ibp : IntervalIntegrable (fun s ↦ twoPointScalarDensity A γ s * sG (pSp γ) Vτ s *
      pSp γ s) volume 0 1 := ((hB_cd.continuous.mul (contDiff_surfaceGrad (n := 0)
    (hg_cd.of_le (by norm_num)) hg_ne (cd01 hVτ)).continuous).mul hgc).intervalIntegrable 0 1
  have h1 : 2 * (∫ s in (0 : ℝ)..1, (∫ ts in (0 : ℝ)..1, (2 * deriv A (‖twoPointDisp γ s ts‖ ^ 2) *
      ⟪twoPointDisp γ s ts, Vn s • pN γ s + Vτ s • pT γ s⟫ + A (‖twoPointDisp γ s ts‖ ^ 2) *
      (pK γ s * Vn s + sG (pSp γ) Vτ s)) * pSp γ ts) * pSp γ s) =
      ∫ s in (0 : ℝ)..1, ((⟪twoPointForce A γ s, pN γ s⟫ + pK γ s * twoPointScalarDensity A γ s) *
        Vn s + ⟪twoPointForce A γ s, pT γ s - sG (pSp γ) γ s⟫ * Vτ s) * pSp γ s := by
    rw [← integral_const_mul, funext h_in, integral_add hi_main hi_ibp,
      show (∫ s in (0 : ℝ)..1, twoPointScalarDensity A γ s * sG (pSp γ) Vτ s * pSp γ s) =
        -∫ s in (0 : ℝ)..1, sG (pSp γ) (twoPointScalarDensity A γ) s * Vτ s * pSp γ s by linarith]
    simp_rw [hsgB]
    rw [show (fun s ↦ ((⟪twoPointForce A γ s, pN γ s⟫ + pK γ s * twoPointScalarDensity A γ s) *
          Vn s + ⟪twoPointForce A γ s, pT γ s⟫ * Vτ s) * pSp γ s) = fun s ↦ (⟪twoPointForce A γ s,
          pN γ s⟫ + pK γ s * twoPointScalarDensity A γ s) * Vn s * pSp γ s +
          ⟪twoPointForce A γ s, pT γ s⟫ * Vτ s * pSp γ s from funext fun _ ↦ by ring,
      show (fun s ↦ ((⟪twoPointForce A γ s, pN γ s⟫ + pK γ s * twoPointScalarDensity A γ s) *
          Vn s + ⟪twoPointForce A γ s, pT γ s - sG (pSp γ) γ s⟫ * Vτ s) * pSp γ s) = fun s ↦
          (⟪twoPointForce A γ s, pN γ s⟫ + pK γ s * twoPointScalarDensity A γ s) * Vn s * pSp γ s +
          (⟪twoPointForce A γ s, pT γ s⟫ * Vτ s * pSp γ s - ⟪twoPointForce A γ s, sG (pSp γ) γ s⟫ *
          Vτ s * pSp γ s) from funext fun _ ↦ by simp only [inner_sub_right]; ring,
      integral_add hi_base hi_tau1, integral_add hi_base (hi_tau1.sub hi_tau2),
      integral_sub hi_tau1 hi_tau2]; ring
  refine ⟨h1, h1.trans ?_⟩; rw [surfacePairInner_twoPointExtrinsicGrad]
  exact icongr fun s ↦ by
    rw [surfaceGrad_curve_eq_planarCurveTangent, sub_self, inner_zero_right, zero_mul, add_zero]

/-- First variation theorem for `twoPointEnergy`: along a $C^2$ regular curve family $\gamma$ that
is $1$-periodic at $t_0$ with $1$-periodic $C^1$ extrinsic velocity
$(\mathbb{V}^n, \mathbb{V}^\tau)$, $\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{E}_{\mathrm{A}} =
\langle \nabla_{\mathrm{E}}\mathcal{E}_{\mathrm{A}}, (\mathbb{V}^n, \mathbb{V}^\tau)
\rangle_{L^2(\mathbb{S})}$. -/
theorem hasDerivAt_twoPointEnergy {γ : ℝ → ℝ → E2} {Vn Vτ : ℝ → ℝ} {t₀ : ℝ}
    (hA : CDiff 1 A) (hγ : CDiff 2 (uncurry γ)) (hreg : ∀ s t, deriv (γ · t) s ≠ 0)
    (hγ_per : Periodic (γ · t₀) 1) (hVn : CDiff 1 Vn) (hVτ : CDiff 1 Vτ) (hVτ_per : Periodic Vτ 1)
    (hvel : ∀ s, deriv (γ s) t₀ = Vn s • pN (γ · t₀) s + Vτ s • pT (γ · t₀) s) :
    HasDerivAt (fun t ↦ twoPointEnergy A (fun s ↦ γ s t))
      (surfacePairInner (pSp (γ · t₀)) (twoPointExtrinsicGrad A (γ · t₀)) (Vn, Vτ)) t₀ := by
  refine (hasDerivAt_twoPointEnergy_raw hA hγ hreg t₀).congr_deriv ?_
  have hsp_eq (u : ℝ) : deriv (fun t ↦ pSp (γ · t) u) t₀ / pSp (γ · t₀) u =
      pK (γ · t₀) u * Vn u + sG (pSp (γ · t₀)) Vτ u := by
    rw [deriv_planarCurveSpeed_at_vel hγ hreg hVn hVτ hvel u,
      mul_div_cancel_left₀ _ ((sp_ne0 (γ · t₀) u).mpr (hreg u t₀)), add_comm]
  rw [icongr fun s ↦ congrArg (· * pSp (γ · t₀) s)
      (icongr fun ts ↦ by rw [hvel s, hvel ts, hsp_eq s, hsp_eq ts]),
    twoPointEnergy_variation_symm_eq hA (cSlice₁ hγ t₀) (fun s ↦ hreg s t₀) hVn.continuous hVτ]
  exact (twoPointEnergy_variation_ibp_eq hA (cSlice₁ hγ t₀) hγ_per (fun s ↦ hreg s t₀)
    hVn.continuous hVτ hVτ_per).2
end FirstVariation

/-! ### 3. Rigid-motion invariance, kernel orthogonality, and gradient flow -/

section RigidMotionAndFlow
variable {A : ℝ → ℝ}

/-- Translational invariance of `twoPointEnergy`. -/
theorem twoPointEnergy_add_const (A : ℝ → ℝ) (γ : ℝ → E2) (v₀ : E2) :
    twoPointEnergy A (fun s ↦ γ s + v₀) = twoPointEnergy A γ := by
  simp only [twoPointEnergy_def, twoPointDisp_def, planarCurveSpeed_def, deriv_add_const,
    add_sub_add_right_eq_sub]

/-- Orthogonal invariance of `twoPointEnergy` under any linear isometry $R$. -/
theorem twoPointEnergy_linearIsometry (A : ℝ → ℝ) (R : E2 →ₗᵢ[ℝ] E2) (γ : ℝ → E2) :
    twoPointEnergy A (fun s ↦ R (γ s)) = twoPointEnergy A γ := by
  let e : E2 ≃ₗᵢ[ℝ] E2 :=
    LinearIsometryEquiv.ofSurjective R (LinearMap.surjective_of_injective R.injective)
  have hd (s ts : ℝ) : ‖twoPointDisp (fun u ↦ R (γ u)) s ts‖ = ‖twoPointDisp γ s ts‖ := by
    rw [twoPointDisp_def, twoPointDisp_def, ← R.map_sub, R.norm_map]
  have hsp (s : ℝ) : pSp (fun u ↦ R (γ u)) s = pSp γ s := by
    rw [planarCurveSpeed_def, planarCurveSpeed_def]
    have hder : deriv (fun u ↦ e (γ u)) s = e (deriv γ s) := by
      by_cases hdiff : DiffAt γ s
      · exact (e.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt s hdiff.hasDerivAt).deriv
      · have hnd : ¬DiffAt (fun u ↦ e (γ u)) s := fun hc ↦ hdiff <|
          (e.symm.toContinuousLinearEquiv.differentiableAt.comp s hc).congr_of_eventuallyEq
            (evAll fun u ↦ (e.symm_apply_apply (γ u)).symm)
        rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hdiff,
          map_zero]
    change ‖deriv (fun u ↦ e (γ u)) s‖ = ‖deriv γ s‖; rw [hder, e.norm_map]
  simp only [twoPointEnergy_def, hd, hsp]

/-- Orthogonality of $\nabla_{\mathrm{E}}\mathcal{E}_{\mathrm{A}}$ to `rigidTransVel γ v₀`. -/
theorem surfacePairInner_twoPointExtrinsicGrad_rigidTransVel_eq_zero {γ : ℝ → E2} (hA : CDiff 1 A)
    (hγ : CDiff 2 γ) (hγ_per : Periodic γ 1) (hreg : ∀ s, deriv γ s ≠ 0) (v₀ : E2) :
    surfacePairInner (pSp γ) (twoPointExtrinsicGrad A γ) (rigidTransVel γ v₀) = 0 := by
  let Γ : ℝ → ℝ → E2 := fun s t ↦ γ s + t • v₀
  have hΓ : CDiff 2 (uncurry Γ) := (hγ.comp contDiff_fst).add (contDiff_snd.smul contDiff_const)
  have hregΓ (s t : ℝ) : deriv (Γ · t) s ≠ 0 := by simpa [Γ, deriv_add_const] using hreg s
  have hΓ0 : (Γ · 0) = γ := funext fun u ↦ by simp [Γ]
  have hvel (s : ℝ) : deriv (Γ s) 0 =
      (rigidTransVel γ v₀).1 s • pN (Γ · 0) s + (rigidTransVel γ v₀).2 s • pT (Γ · 0) s := by
    have hd : HasDerivAt (Γ s) v₀ 0 := by
      simpa [Γ] using ((hasDerivAt_id' (0 : ℝ)).smul_const v₀).const_add (γ s)
    rw [hd.deriv, hΓ0, add_comm]
    simpa [rigidTransVel_def, real_inner_comm] using (planarCurveFrame_decomp (hreg s) v₀).symm
  obtain ⟨hV1, hV2⟩ := contDiff_rigidTransVel (n := 1) (cd11 hγ) hreg v₀
  have hd1_E := hasDerivAt_twoPointEnergy hA hΓ hregΓ (hΓ0.symm ▸ hγ_per) hV1 hV2
    (periodic_rigidTransVel hγ_per v₀).2 hvel
  rw [hΓ0] at hd1_E
  exact hd1_E.unique ((hasDerivAt_const (0 : ℝ) (twoPointEnergy A γ)).congr_of_eventuallyEq
    (evAll fun t ↦ twoPointEnergy_add_const A γ (t • v₀)))

private noncomputable def planarRotLI (t : ℝ) : E2 →ₗᵢ[ℝ] E2 where
  toFun v := Real.cos t • v + Real.sin t • r90 v
  map_add' u v := by rw [planarOutward90_add]; module
  map_smul' c v := by rw [planarOutward90_smul]; simp only [RingHom.id_apply]; module
  norm_map' v := by
    have hsq : ‖Real.cos t • v + Real.sin t • r90 v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← in_sq, inner_add_left, inner_add_right, inner_add_right]
      simp only [in_sl, in_sr, inner_planarOutward90_self, inner_self_planarOutward90, in_sq,
        norm_planarOutward90]
      linear_combination ‖v‖ ^ 2 * Real.cos_sq_add_sin_sq t
    change ‖Real.cos t • v + Real.sin t • r90 v‖ = ‖v‖
    nlinarith [norm_nonneg (Real.cos t • v + Real.sin t • r90 v), norm_nonneg v]

/-- Orthogonality of $\nabla_{\mathrm{E}}\mathcal{E}_{\mathrm{A}}$ to `rigidRotVel γ`. -/
theorem surfacePairInner_twoPointExtrinsicGrad_rigidRotVel_eq_zero {γ : ℝ → E2} (hA : CDiff 1 A)
    (hγ : CDiff 2 γ) (hγ_per : Periodic γ 1) (hreg : ∀ s, deriv γ s ≠ 0) :
    surfacePairInner (pSp γ) (twoPointExtrinsicGrad A γ) (rigidRotVel γ) = 0 := by
  let Γ : ℝ → ℝ → E2 := fun s t ↦ planarRotLI t (γ s)
  have hΓ : CDiff 2 (uncurry Γ) :=
    ((Real.contDiff_cos.comp contDiff_snd).smul (hγ.comp contDiff_fst)).add
      ((Real.contDiff_sin.comp contDiff_snd).smul
        ((contDiff_planarOutward90 (n := 2)).comp (hγ.comp contDiff_fst)))
  have hregΓ (s t : ℝ) : deriv (Γ · t) s ≠ 0 := by
    let e : E2 ≃ₗᵢ[ℝ] E2 := LinearIsometryEquiv.ofSurjective (planarRotLI t)
      (LinearMap.surjective_of_injective (planarRotLI t).injective)
    have hder : deriv (Γ · t) s = e (deriv γ s) :=
      (e.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt s
        (hγ.differentiable two_ne_zero s).hasDerivAt).deriv
    rw [hder]; exact fun h0 ↦ hreg s (e.injective (h0.trans (map_zero e).symm))
  have hΓ0 : (Γ · 0) = γ := funext fun s ↦ by
    change Real.cos 0 • γ s + Real.sin 0 • r90 (γ s) = γ s; simp
  have hvel (s : ℝ) : deriv (Γ s) 0 =
      (rigidRotVel γ).1 s • pN (Γ · 0) s + (rigidRotVel γ).2 s • pT (Γ · 0) s := by
    have hd : HasDerivAt (Γ s) (r90 (γ s)) 0 :=
      (((Real.hasDerivAt_cos 0).smul_const (γ s)).add
        ((Real.hasDerivAt_sin 0).smul_const (r90 (γ s)))).congr_deriv (by simp)
    rw [hd.deriv, hΓ0, rigidRotVel_eq_planarOutward90, add_comm]
    simpa [real_inner_comm] using (planarCurveFrame_decomp (hreg s) (r90 (γ s))).symm
  obtain ⟨hV1, hV2⟩ := contDiff_rigidRotVel (n := 1) (cd11 hγ) hreg
  have hd1_E := hasDerivAt_twoPointEnergy hA hΓ hregΓ (hΓ0.symm ▸ hγ_per) hV1 hV2
    (periodic_rigidRotVel hγ_per).2 hvel
  rw [hΓ0] at hd1_E
  exact hd1_E.unique ((hasDerivAt_const (0 : ℝ) (twoPointEnergy A γ)).congr_of_eventuallyEq
    (evAll fun t ↦ twoPointEnergy_linearIsometry A (planarRotLI t) γ))

/-- Kernel orthogonality $\nabla_{\mathrm{E}}\mathcal{E}_{\mathrm{A}} \perp \ker\mathcal{M}$ for
any $1$-periodic $C^3$ regular curve $\gamma$. -/
theorem surfacePairInner_twoPointExtrinsicGrad_eq_zero_of_extrinsicToIntrinsic_eq_zero
    {γ : ℝ → E2} {V : PairFn} (hA : CDiff 1 A) (hγ : CDiff 3 γ) (hγ_per : Periodic γ 1)
    (hreg : ∀ s, deriv γ s ≠ 0) (hV1 : CDiff 2 V.1) (hV2 : CDiff 1 V.2)
    (hV1_per : Periodic V.1 1) (hV2_per : Periodic V.2 1) (hker : e2i (pK γ) (pSp γ) V = (0, 0)) :
    surfacePairInner (pSp γ) (twoPointExtrinsicGrad A γ) V = 0 := by
  have hγ2 : CDiff 2 γ := hγ.of_le (by norm_num); have hγ1 : CDiff 1 γ := hγ.of_le (by norm_num)
  have hγ01 := cd01 hγ1
  have hmem := (extrinsicToIntrinsic_periodic_eq_zero_iff hγ hreg hγ_per hV1 hV2).mp
    ⟨hV1_per, hV2_per, hker⟩
  rw [Submodule.mem_span_insert] at hmem; rcases hmem with ⟨a, z, hz, rfl⟩
  rw [Submodule.mem_span_pair] at hz; rcases hz with ⟨b, c, rfl⟩
  have hk1 := surfacePairInner_twoPointExtrinsicGrad_rigidTransVel_eq_zero hA hγ2 hγ_per hreg
    (EuclideanSpace.single 0 1)
  have hk2 := surfacePairInner_twoPointExtrinsicGrad_rigidTransVel_eq_zero hA hγ2 hγ_per hreg
    (EuclideanSpace.single 1 1)
  have hrot := surfacePairInner_twoPointExtrinsicGrad_rigidRotVel_eq_zero hA hγ2 hγ_per hreg
  have hgc := (contDiff_planarCurveSpeed (n := 0) hγ01 hreg).continuous
  have hgrad_c : Continuous (twoPointExtrinsicGrad A γ).1 :=
    ((continuous_twoPointForce hA hγ1).inner
      (contDiff_planarCurveNormal (n := 0) hγ01 hreg).continuous).add
      ((contDiff_planarCurveCurv (n := 0) (cd02 hγ2) hreg).continuous.mul
        (contDiff_one_twoPointScalarDensity hA hγ1).continuous)
  have hlin {U W : PairFn} (hU : Continuous U.1) (hW : Continuous W.1) (α β : ℝ) :
      surfacePairInner (pSp γ) (twoPointExtrinsicGrad A γ) (α • U + β • W) =
        α * surfacePairInner (pSp γ) (twoPointExtrinsicGrad A γ) U +
          β * surfacePairInner (pSp γ) (twoPointExtrinsicGrad A γ) W := by
    simp only [surfacePairInner_twoPointExtrinsicGrad, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]; simp_rw [← twoPointExtrinsicGrad_fst_apply A γ]
    have hiU : IntervalIntegrable (fun s ↦ (twoPointExtrinsicGrad A γ).1 s * U.1 s * pSp γ s)
        volume 0 1 := ((hgrad_c.mul hU).mul hgc).intervalIntegrable 0 1
    have hiW : IntervalIntegrable (fun s ↦ (twoPointExtrinsicGrad A γ).1 s * W.1 s * pSp γ s)
        volume 0 1 := ((hgrad_c.mul hW).mul hgc).intervalIntegrable 0 1
    rw [show (fun s ↦ (twoPointExtrinsicGrad A γ).1 s * (α * U.1 s + β * W.1 s) * pSp γ s) =
        fun s ↦ α * ((twoPointExtrinsicGrad A γ).1 s * U.1 s * pSp γ s) +
          β * ((twoPointExtrinsicGrad A γ).1 s * W.1 s * pSp γ s) from funext fun _ ↦ by ring,
      integral_add (hiU.const_mul α) (hiW.const_mul β), integral_const_mul, integral_const_mul]
  have hc1 := (contDiff_rigidTransVel (n := 0) hγ01 hreg (EuclideanSpace.single 0 1)).1.continuous
  have hc2 := (contDiff_rigidTransVel (n := 0) hγ01 hreg (EuclideanSpace.single 1 1)).1.continuous
  have hc3 := (contDiff_rigidRotVel (n := 0) hγ01 hreg).1.continuous
  have h12 := hlin hc2 hc3 b c; rw [hk2, hrot, mul_zero, mul_zero, add_zero] at h12
  have h123 := hlin (U := kerBasis₁ γ) (W := b • kerBasis₂ γ + c • rigidRotVel γ) hc1
    ((hc2.const_mul b).add (hc3.const_mul c)) a 1
  rw [one_smul] at h123
  change surfacePairInner (pSp γ) (twoPointExtrinsicGrad A γ) (a • kerBasis₁ γ +
    (b • kerBasis₂ γ + c • rigidRotVel γ)) =
    a * surfacePairInner (pSp γ) (twoPointExtrinsicGrad A γ)
      (rigidTransVel γ (EuclideanSpace.single 0 1)) +
    1 * surfacePairInner (pSp γ) (twoPointExtrinsicGrad A γ)
      (b • rigidTransVel γ (EuclideanSpace.single 1 1) + c • rigidRotVel γ) at h123
  rw [hk1, h12] at h123; linarith

/-- Intrinsic $L^2(\mathbb{S}, \mathrm{d}\sigma)$ gradient
$\nabla_{\mathrm{I}}\mathcal{E}_{\mathrm{A}} = (\mathcal{M}^\dagger)^{-1}
\nabla_{\mathrm{E}}\mathcal{E}_{\mathrm{A}}$ constructed via the planar Frenet ODE preimage. -/
noncomputable def twoPointIntrinsicGrad (A : ℝ → ℝ) (γ : ℝ → E2) : PairFn :=
  let Z₀ : ℝ → E2 :=
    fun s ↦ -∫ u in (0 : ℝ)..s, (pSp γ u * (twoPointExtrinsicGrad A γ).1 u) • pN γ u
  let W₁ : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, pSp γ u * ⟪Z₀ u, pN γ u⟫
  (W₁, fun s ↦ (⟪Z₀ s, pT γ s⟫ + pK γ s * W₁ s) / pSp γ s)

lemma twoPointIntrinsicGrad_def (A : ℝ → ℝ) (γ : ℝ → E2) : twoPointIntrinsicGrad A γ =
    let Z₀ : ℝ → E2 :=
      fun s ↦ -∫ u in (0 : ℝ)..s, (pSp γ u * (twoPointExtrinsicGrad A γ).1 u) • pN γ u
    let W₁ : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, pSp γ u * ⟪Z₀ u, pN γ u⟫
    (W₁, fun s ↦ (⟪Z₀ s, pT γ s⟫ + pK γ s * W₁ s) / pSp γ s) := rfl

@[simp, grind =] lemma twoPointIntrinsicGrad_fst_apply (A : ℝ → ℝ) (γ : ℝ → E2) (s : ℝ) :
    (twoPointIntrinsicGrad A γ).1 s = ∫ u in (0 : ℝ)..s, pSp γ u *
      ⟪-∫ r in (0 : ℝ)..u, (pSp γ r * (twoPointExtrinsicGrad A γ).1 r) • pN γ r, pN γ u⟫ := rfl

@[simp, grind =] lemma twoPointIntrinsicGrad_snd_apply (A : ℝ → ℝ) (γ : ℝ → E2) (s : ℝ) :
    (twoPointIntrinsicGrad A γ).2 s =
      (⟪-∫ r in (0 : ℝ)..s, (pSp γ r * (twoPointExtrinsicGrad A γ).1 r) • pN γ r, pT γ s⟫ +
        pK γ s * ∫ u in (0 : ℝ)..s, pSp γ u *
          ⟪-∫ r in (0 : ℝ)..u, (pSp γ r * (twoPointExtrinsicGrad A γ).1 r) • pN γ r, pN γ u⟫) /
        pSp γ s := rfl

private noncomputable def tpAuxZ (A : ℝ → ℝ) (γ : ℝ → E2) (s : ℝ) : E2 :=
  -∫ u in (0 : ℝ)..s, (pSp γ u * (twoPointExtrinsicGrad A γ).1 u) • pN γ u

private lemma continuous_tpExtrinsicGrad_fst {γ : ℝ → E2} (hA : CDiff 1 A) (hγ : CDiff 2 γ)
    (hreg : ∀ s, deriv γ s ≠ 0) : Continuous (twoPointExtrinsicGrad A γ).1 := by
  have hγ1 : CDiff 1 γ := hγ.of_le one_le_two; have hγ01 := cd01 hγ1
  exact ((continuous_twoPointForce hA hγ1).inner
    (contDiff_planarCurveNormal (n := 0) hγ01 hreg).continuous).add
    ((contDiff_planarCurveCurv (n := 0) (cd02 hγ) hreg).continuous.mul
      (contDiff_one_twoPointScalarDensity hA hγ1).continuous)

private lemma hasDerivAt_tpAuxZ {γ : ℝ → E2} (hA : CDiff 1 A) (hγ : CDiff 2 γ)
    (hreg : ∀ s, deriv γ s ≠ 0) (s : ℝ) :
    HasDerivAt (tpAuxZ A γ) (-((pSp γ s * (twoPointExtrinsicGrad A γ).1 s) • pN γ s)) s := by
  have hγ01 := cd01 (hγ.of_le one_le_two)
  have hF : Continuous (fun u ↦ (pSp γ u * (twoPointExtrinsicGrad A γ).1 u) • pN γ u) :=
    ((contDiff_planarCurveSpeed (n := 0) hγ01 hreg).continuous.mul
      (continuous_tpExtrinsicGrad_fst hA hγ hreg)).smul
      (contDiff_planarCurveNormal (n := 0) hγ01 hreg).continuous
  exact (hF.integral_hasStrictDerivAt 0 s).hasDerivAt.neg

private lemma periodic_tpAuxZ {γ : ℝ → E2} (hA : CDiff 1 A) (hγ : CDiff 2 γ)
    (hγ_per : Periodic γ 1) (hreg : ∀ s, deriv γ s ≠ 0) : Periodic (tpAuxZ A γ) 1 := by
  let FZ : ℝ → E2 := fun u ↦ (pSp γ u * (twoPointExtrinsicGrad A γ).1 u) • pN γ u
  have hγ01 := cd01 (hγ.of_le one_le_two)
  have hFZc : Continuous FZ :=
    ((contDiff_planarCurveSpeed (n := 0) hγ01 hreg).continuous.mul
      (continuous_tpExtrinsicGrad_fst hA hγ hreg)).smul
      (contDiff_planarCurveNormal (n := 0) hγ01 hreg).continuous
  have hE_per : Periodic (twoPointExtrinsicGrad A γ).1 1 := fun u ↦ by
    simp only [twoPointExtrinsicGrad_fst_apply, periodic_twoPointForce hγ_per u,
      periodic_planarCurveNormal hγ_per u, periodic_planarCurveCurv hγ_per u,
      periodic_twoPointScalarDensity hγ_per u]
  have hFZ_per : Periodic FZ 1 := fun u ↦ by
    simp only [FZ, periodic_planarCurveSpeed hγ_per u, hE_per u,
      periodic_planarCurveNormal hγ_per u]
  have hw (v₀ : E2) : ⟪v₀, ∫ u in (0 : ℝ)..1, FZ u⟫ = 0 := by
    let L : E2 →L[ℝ] ℝ := innerSL ℝ v₀
    change L (∫ u in (0 : ℝ)..1, FZ u) = 0
    rw [← L.intervalIntegral_comp_comm (hFZc.intervalIntegrable 0 1)]
    have h0 := surfacePairInner_twoPointExtrinsicGrad_rigidTransVel_eq_zero hA hγ hγ_per hreg v₀
    rw [surfacePairInner_twoPointExtrinsicGrad] at h0
    refine (icongr fun u ↦ ?_).trans h0
    simp only [L, FZ, innerSL_apply_apply, in_sr, rigidTransVel_fst_apply,
      twoPointExtrinsicGrad_fst_apply]; ring
  have hint0 : (∫ u in (0 : ℝ)..1, FZ u) = 0 := inner_self_eq_zero.mp (hw _)
  intro s
  have hadd := hFZ_per.intervalIntegral_add_eq_add 0 s (fun a b ↦ hFZc.intervalIntegrable a b)
  simp only [tpAuxZ, zero_add] at hadd ⊢
  rw [hadd, hint0, add_zero]

/-- $1$-periodicity of `twoPointIntrinsicGrad A γ` along any $1$-periodic $C^2$ regular curve
$\gamma$, derived from translational and rotational orthogonality of `twoPointExtrinsicGrad A γ`.
-/
theorem periodic_twoPointIntrinsicGrad {γ : ℝ → E2} (hA : CDiff 1 A) (hγ : CDiff 2 γ)
    (hγ_per : Periodic γ 1) (hreg : ∀ s, deriv γ s ≠ 0) :
    Periodic (twoPointIntrinsicGrad A γ).1 1 ∧ Periodic (twoPointIntrinsicGrad A γ).2 1 := by
  have hZ_per := periodic_tpAuxZ hA hγ hγ_per hreg
  have hγ1 : CDiff 1 γ := hγ.of_le one_le_two; have hγ01 := cd01 hγ1
  have hgc := (contDiff_planarCurveSpeed (n := 0) hγ01 hreg).continuous
  have hnc := (contDiff_planarCurveNormal (n := 0) hγ01 hreg).continuous
  have hEc := continuous_tpExtrinsicGrad_fst hA hγ hreg
  have hZc : Continuous (tpAuxZ A γ) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_tpAuxZ hA hγ hreg s).continuousAt
  let gp : ℝ → ℝ := fun u ↦ pSp γ u * ⟪tpAuxZ A γ u, pN γ u⟫
  have hgpc : Continuous gp := hgc.mul (hZc.inner hnc)
  have hgp_per : Periodic gp 1 := fun u ↦ by
    simp only [gp, periodic_planarCurveSpeed hγ_per u, hZ_per u,
      periodic_planarCurveNormal hγ_per u]
  let H : ℝ → ℝ := fun u ↦ ⟪tpAuxZ A γ u, r90 (γ u)⟫
  let f₁ : ℝ → ℝ := fun u ↦ (twoPointExtrinsicGrad A γ).1 u * (rigidRotVel γ).1 u * pSp γ u
  have hdH (u : ℝ) : HasDerivAt H (-f₁ u + gp u) u := by
    have hd1_r : HasDerivAt (fun x ↦ r90 (γ x)) (pSp γ u • pN γ u) u := by
      refine (hasDerivAt_planarOutward90 (hd1 hγ1 u)).congr_deriv ?_
      rw [← smul_planarCurveTangent (hreg u), planarOutward90_smul, ← planarCurveNormal_def]
    refine ((hasDerivAt_tpAuxZ hA hγ hreg u).inner ℝ hd1_r).congr_deriv ?_
    have hr := congrFun (congrArg Prod.fst (rigidRotVel_eq_planarOutward90 γ)) u
    dsimp only at hr
    simp only [f₁, gp, inner_neg_left, in_sl, in_sr, hr, real_inner_comm (pN γ u) (r90 (γ u))]
    ring
  have hf₁c : Continuous f₁ :=
    (hEc.mul (contDiff_rigidRotVel (n := 0) hγ01 hreg).1.continuous).mul hgc
  have hi₁ : IntervalIntegrable (fun u ↦ -f₁ u) volume 0 1 := hf₁c.neg.intervalIntegrable 0 1
  have hi₂ : IntervalIntegrable gp volume 0 1 := hgpc.intervalIntegrable 0 1
  have hftc := integral_eq_sub_of_hasDerivAt (fun u _ ↦ hdH u) (hi₁.add hi₂)
  have hH_sub : H 1 - H 0 = 0 := by
    have hZ1 := hZ_per 0; have hγ1_0 := hγ_per 0; simp only [zero_add] at hZ1 hγ1_0
    simp only [H, hZ1, hγ1_0, sub_self]
  have hrot := surfacePairInner_twoPointExtrinsicGrad_rigidRotVel_eq_zero hA hγ hγ_per hreg
  rw [surfacePairInner_twoPointExtrinsicGrad] at hrot
  have hf₁_int : (∫ u in (0 : ℝ)..1, -f₁ u) = 0 := by
    rw [integral_neg, neg_eq_zero]; exact hrot
  rw [hH_sub, integral_add hi₁ hi₂, hf₁_int, zero_add] at hftc
  have hW₁_per : Periodic (twoPointIntrinsicGrad A γ).1 1 := fun s ↦ by
    change (∫ u in (0 : ℝ)..(s + 1), gp u) = ∫ u in (0 : ℝ)..s, gp u
    have hadd := hgp_per.intervalIntegral_add_eq_add 0 s (fun a b ↦ hgpc.intervalIntegrable a b)
    simp only [zero_add] at hadd; rw [hadd, hftc, add_zero]
  refine ⟨hW₁_per, fun s ↦ ?_⟩
  change (⟪tpAuxZ A γ (s + 1), pT γ (s + 1)⟫ +
      pK γ (s + 1) * (twoPointIntrinsicGrad A γ).1 (s + 1)) / pSp γ (s + 1) =
    (⟪tpAuxZ A γ s, pT γ s⟫ + pK γ s * (twoPointIntrinsicGrad A γ).1 s) / pSp γ s
  rw [hZ_per s, periodic_planarCurveTangent hγ_per s, periodic_planarCurveCurv hγ_per s,
    hW₁_per s, periodic_planarCurveSpeed hγ_per s]

/-- Regularity of `twoPointIntrinsicGrad A γ`: for a $C^1$ kernel $\mathrm{A}$ and a $C^3$ regular
curve $\gamma$, the curvature component lies in $C^2$ and the metric component lies in $C^1$. -/
theorem contDiff_twoPointIntrinsicGrad {γ : ℝ → E2} (hA : CDiff 1 A) (hγ : CDiff 3 γ)
    (hreg : ∀ s, deriv γ s ≠ 0) :
    CDiff 2 (twoPointIntrinsicGrad A γ).1 ∧ CDiff 1 (twoPointIntrinsicGrad A γ).2 := by
  have hγ2 : CDiff 2 γ := hγ.of_le (by norm_num)
  have hg1 : CDiff 1 (pSp γ) := (contDiff_planarCurveSpeed hγ hreg).of_le one_le_two
  have hn1 : CDiff 1 (pN γ) := (contDiff_planarCurveNormal hγ hreg).of_le one_le_two
  have hτ1 : CDiff 1 (pT γ) := (contDiff_planarCurveTangent hγ hreg).of_le one_le_two
  have hκ1 : CDiff 1 (pK γ) := contDiff_planarCurveCurv hγ hreg
  have hg_ne : ∀ s, pSp γ s ≠ 0 := fun s ↦ (sp_ne0 γ s).mpr (hreg s)
  have hFZc : Continuous (fun s ↦ -((pSp γ s * (twoPointExtrinsicGrad A γ).1 s) • pN γ s)) :=
    ((hg1.continuous.mul (continuous_tpExtrinsicGrad_fst hA hγ2 hreg)).smul hn1.continuous).neg
  have hZ_cd : CDiff 1 (tpAuxZ A γ) := contDiff_one_iff_deriv.mpr
    ⟨fun s ↦ (hasDerivAt_tpAuxZ hA hγ2 hreg s).differentiableAt,
      (funext fun s ↦ (hasDerivAt_tpAuxZ hA hγ2 hreg s).deriv) ▸ hFZc⟩
  have hp_cd : CDiff 1 (fun u ↦ ⟪tpAuxZ A γ u, pN γ u⟫) := hZ_cd.inner ℝ hn1
  have hq_cd : CDiff 1 (fun u ↦ ⟪tpAuxZ A γ u, pT γ u⟫) := hZ_cd.inner ℝ hτ1
  have hdW₁ (s : ℝ) : HasDerivAt (twoPointIntrinsicGrad A γ).1
      (pSp γ s * ⟪tpAuxZ A γ s, pN γ s⟫) s :=
    ((hg1.continuous.mul hp_cd.continuous).integral_hasStrictDerivAt 0 s).hasDerivAt
  have hW₁_cd : CDiff 2 (twoPointIntrinsicGrad A γ).1 := by
    have h11 : CDiff ((1 : ℕ) + 1) (twoPointIntrinsicGrad A γ).1 :=
      contDiff_succ_iff_deriv.mpr ⟨fun s ↦ (hdW₁ s).differentiableAt, by simp,
        (funext fun s ↦ (hdW₁ s).deriv) ▸ hg1.mul hp_cd⟩
    convert h11 using 2; norm_num
  refine ⟨hW₁_cd, ?_⟩
  change CDiff 1 (fun s ↦ (⟪tpAuxZ A γ s, pT γ s⟫ +
    pK γ s * (twoPointIntrinsicGrad A γ).1 s) / pSp γ s)
  rw [show (fun s ↦ (⟪tpAuxZ A γ s, pT γ s⟫ +
      pK γ s * (twoPointIntrinsicGrad A γ).1 s) / pSp γ s) =
    fun s ↦ (⟪tpAuxZ A γ s, pT γ s⟫ + pK γ s * (twoPointIntrinsicGrad A γ).1 s) * (pSp γ s)⁻¹
    from funext fun _ ↦ div_eq_mul_inv _ _]
  exact (hq_cd.add (hκ1.mul (hW₁_cd.of_le one_le_two))).mul (hg1.inv hg_ne)

/-- Exact Frenet ODE inversion $\mathcal{M}^\dagger \nabla_{\mathrm{I}}\mathcal{E}_{\mathrm{A}} =
\nabla_{\mathrm{E}}\mathcal{E}_{\mathrm{A}}$ for any $C^1$ interaction kernel $\mathrm{A}$ and
$C^3$ regular planar curve $\gamma$. -/
theorem extrinsicToIntrinsicAdj_twoPointIntrinsicGrad {γ : ℝ → E2} (hA : CDiff 1 A)
    (hγ : CDiff 3 γ) (hreg : ∀ s, deriv γ s ≠ 0) :
    extrinsicToIntrinsicAdj (pK γ) (pSp γ) (twoPointIntrinsicGrad A γ) =
      twoPointExtrinsicGrad A γ := by
  have hγ2 : CDiff 2 γ := hγ.of_le (by norm_num)
  have hg1 : CDiff 1 (pSp γ) := (contDiff_planarCurveSpeed hγ hreg).of_le one_le_two
  have hn1 : CDiff 1 (pN γ) := (contDiff_planarCurveNormal hγ hreg).of_le one_le_two
  have hτ1 : CDiff 1 (pT γ) := (contDiff_planarCurveTangent hγ hreg).of_le one_le_two
  have hκ1 : CDiff 1 (pK γ) := contDiff_planarCurveCurv hγ hreg
  have hg_ne : ∀ s, pSp γ s ≠ 0 := fun s ↦ (sp_ne0 γ s).mpr (hreg s)
  let p : ℝ → ℝ := fun u ↦ ⟪tpAuxZ A γ u, pN γ u⟫
  let q : ℝ → ℝ := fun u ↦ ⟪tpAuxZ A γ u, pT γ u⟫
  let W₁ := (twoPointIntrinsicGrad A γ).1
  let W₂ := (twoPointIntrinsicGrad A γ).2
  have hFZc : Continuous (fun s ↦ -((pSp γ s * (twoPointExtrinsicGrad A γ).1 s) • pN γ s)) :=
    ((hg1.continuous.mul (continuous_tpExtrinsicGrad_fst hA hγ2 hreg)).smul hn1.continuous).neg
  have hZ_cd : CDiff 1 (tpAuxZ A γ) := contDiff_one_iff_deriv.mpr
    ⟨fun s ↦ (hasDerivAt_tpAuxZ hA hγ2 hreg s).differentiableAt,
      (funext fun s ↦ (hasDerivAt_tpAuxZ hA hγ2 hreg s).deriv) ▸ hFZc⟩
  have hp_cd : CDiff 1 p := hZ_cd.inner ℝ hn1
  have hq_cd : CDiff 1 q := hZ_cd.inner ℝ hτ1
  obtain ⟨hW₁_cd, -⟩ := contDiff_twoPointIntrinsicGrad hA hγ hreg
  have hsgW₁ : sG (pSp γ) W₁ = p := funext fun s ↦ by
    have hdW₁ : HasDerivAt W₁ (pSp γ s * p s) s :=
      ((hg1.continuous.mul hp_cd.continuous).integral_hasStrictDerivAt 0 s).hasDerivAt
    rw [sGr, hdW₁.deriv, mul_div_cancel_left₀ _ (hg_ne s)]
  have hsgp (s : ℝ) : sG (pSp γ) p s =
      -(twoPointExtrinsicGrad A γ).1 s + pK γ s * q s := by
    have hdp := (hasDerivAt_tpAuxZ hA hγ2 hreg s).inner ℝ (hasDerivAt_planarCurveNormal hγ2 hreg s)
    rw [sGr, hdp.deriv]
    simp only [q, inner_neg_left, in_sl, in_sr, in_sq, norm_planarCurveNormal (hreg s)]
    have hne := hg_ne s; field_simp [hne]; ring
  have hsgq (s : ℝ) : sG (pSp γ) q s = -pK γ s * p s := by
    have hdq :=
      (hasDerivAt_tpAuxZ hA hγ2 hreg s).inner ℝ (hasDerivAt_planarCurveTangent hγ2 hreg s)
    rw [sGr, hdq.deriv]
    simp only [p, neg_smul, inner_neg_left, inner_neg_right, in_sl, in_sr,
      inner_planarCurveNormal_planarCurveTangent]
    have hne := hg_ne s; field_simp [hne]; ring
  have hgW₂ : (fun u ↦ pSp γ u * W₂ u) = fun u ↦ q u + pK γ u * W₁ u := funext fun u ↦ by
    change pSp γ u * ((q u + pK γ u * W₁ u) / pSp γ u) = _
    exact mul_div_cancel₀ _ (hg_ne u)
  refine Prod.ext (funext fun s ↦ ?_) (funext fun s ↦ ?_)
  · rw [extrinsicToIntrinsicAdj_fst_apply, surfaceHelmholtz_def, surfaceLaplacian_def]
    change -sG (pSp γ) (sG (pSp γ) W₁) s - pK γ s ^ 2 * W₁ s + pSp γ s * pK γ s * W₂ s = _
    rw [hsgW₁, hsgp s, show pSp γ s * pK γ s * W₂ s = pK γ s * (pSp γ s * W₂ s) by ring,
      congrFun hgW₂ s]; ring
  · rw [extrinsicToIntrinsicAdj_snd_apply, twoPointExtrinsicGrad_snd_apply]
    change sG (pSp γ) (pK γ) s * W₁ s - sG (pSp γ) (fun u ↦ pSp γ u * W₂ u) s = 0
    rw [hgW₂, surfaceGrad_add (diff1 hq_cd s) ((diff1 hκ1 s).fun_mul
        (diff1 (hW₁_cd.of_le one_le_two) s)),
      surfaceGrad_mul (diff1 hκ1 s) (diff1 (hW₁_cd.of_le one_le_two) s),
      hsgq s, congrFun hsgW₁ s]; ring

/-- Solvability of $\nabla_{\mathrm{E}}\mathcal{E}_{\mathrm{A}} \in
\mathrm{range}(\mathcal{M}^\dagger)$ on $1$-periodic $C^2 \times C^1$ intrinsic pairs along any
$1$-periodic $C^3$ regular curve $\gamma$. -/
theorem twoPointExtrinsicGrad_mem_range_extrinsicToIntrinsicAdj {γ : ℝ → E2} (hA : CDiff 1 A)
    (hγ : CDiff 3 γ) (hγ_per : Periodic γ 1) (hreg : ∀ s, deriv γ s ≠ 0) :
    ∃ W : PairFn, CDiff 2 W.1 ∧ CDiff 1 W.2 ∧ Periodic W.1 1 ∧ Periodic W.2 1 ∧
      extrinsicToIntrinsicAdj (pK γ) (pSp γ) W = twoPointExtrinsicGrad A γ := by
  obtain ⟨hc1, hc2⟩ := contDiff_twoPointIntrinsicGrad hA hγ hreg
  obtain ⟨hp1, hp2⟩ := periodic_twoPointIntrinsicGrad hA (hγ.of_le (by norm_num)) hγ_per hreg
  exact ⟨twoPointIntrinsicGrad A γ, hc1, hc2, hp1, hp2,
    extrinsicToIntrinsicAdj_twoPointIntrinsicGrad hA hγ hreg⟩

private lemma extrinsicToIntrinsicAdj_sub {κ g : ℝ → ℝ} {W U : PairFn} (hg : CDiff 1 g)
    (hg_ne : ∀ s, g s ≠ 0) (hW1 : CDiff 2 W.1) (hW2 : CDiff 1 W.2)
    (hU1 : CDiff 2 U.1) (hU2 : CDiff 1 U.2) :
    extrinsicToIntrinsicAdj κ g (fun s ↦ W.1 s - U.1 s, fun s ↦ W.2 s - U.2 s) =
      extrinsicToIntrinsicAdj κ g W - extrinsicToIntrinsicAdj κ g U := by
  have hsg1 : sG g (fun u ↦ W.1 u - U.1 u) = fun u ↦ sG g W.1 u - sG g U.1 u :=
    funext fun u ↦ surfaceGrad_sub (diff1 (hW1.of_le one_le_two) u)
      (diff1 (hU1.of_le one_le_two) u) g
  have hdW1 := contDiff_surfaceGrad hg hg_ne hW1
  have hdU1 := contDiff_surfaceGrad hg hg_ne hU1
  refine Prod.ext (funext fun s ↦ ?_) (funext fun s ↦ ?_)
  · simp only [extrinsicToIntrinsicAdj_fst_apply, Prod.fst_sub, Pi.sub_apply,
      surfaceHelmholtz_def, surfaceLaplacian_def]
    rw [hsg1, surfaceGrad_sub (diff1 hdW1 s) (diff1 hdU1 s) g]; ring
  · simp only [extrinsicToIntrinsicAdj_snd_apply, Prod.snd_sub, Pi.sub_apply]
    rw [show (fun u ↦ g u * (W.2 u - U.2 u)) = fun u ↦ g u * W.2 u - g u * U.2 u from
      funext fun _ ↦ mul_sub _ _ _,
      surfaceGrad_sub ((diff1 hg s).fun_mul (diff1 hW2 s))
        ((diff1 hg s).fun_mul (diff1 hU2 s)) g]; ring

/-- Uniqueness of the two-point intrinsic gradient modulo $\ker(\mathcal{M}^\dagger)$: a pair
$W \in C^2 \times C^1$ satisfies
$\mathcal{M}^\dagger W = \nabla_{\mathrm{E}}\mathcal{E}_{\mathrm{A}}$ if and only if
$W - \nabla_{\mathrm{I}}\mathcal{E}_{\mathrm{A}} \in \ker(\mathcal{M}^\dagger)$. -/
theorem extrinsicToIntrinsicAdj_eq_twoPointExtrinsicGrad_iff {γ : ℝ → E2} {W : PairFn}
    (hA : CDiff 1 A) (hγ : CDiff 3 γ) (hreg : ∀ s, deriv γ s ≠ 0)
    (hW1 : CDiff 2 W.1) (hW2 : CDiff 1 W.2) :
    extrinsicToIntrinsicAdj (pK γ) (pSp γ) W = twoPointExtrinsicGrad A γ ↔
      extrinsicToIntrinsicAdj (pK γ) (pSp γ)
        (fun s ↦ W.1 s - (twoPointIntrinsicGrad A γ).1 s,
         fun s ↦ W.2 s - (twoPointIntrinsicGrad A γ).2 s) = (fun _ ↦ 0, fun _ ↦ 0) := by
  have hg1 : CDiff 1 (pSp γ) := (contDiff_planarCurveSpeed hγ hreg).of_le one_le_two
  have hg_ne : ∀ s, pSp γ s ≠ 0 := fun s ↦ (sp_ne0 γ s).mpr (hreg s)
  obtain ⟨hI1, hI2⟩ := contDiff_twoPointIntrinsicGrad hA hγ hreg
  rw [extrinsicToIntrinsicAdj_sub hg1 hg_ne hW1 hW2 hI1 hI2,
    extrinsicToIntrinsicAdj_twoPointIntrinsicGrad hA hγ hreg]
  exact sub_eq_zero.symm

/-- Product operator identity
$\mathcal{M}\mathcal{M}^\dagger \nabla_{\mathrm{I}}\mathcal{E}_{\mathrm{A}} =
\mathcal{M}\nabla_{\mathrm{E}}\mathcal{E}_{\mathrm{A}}$ for the two-point intrinsic gradient. -/
theorem extrinsicToIntrinsic_adj_twoPointIntrinsicGrad {γ : ℝ → E2} (hA : CDiff 1 A)
    (hγ : CDiff 3 γ) (hreg : ∀ s, deriv γ s ≠ 0) :
    e2i (pK γ) (pSp γ) (extrinsicToIntrinsicAdj (pK γ) (pSp γ) (twoPointIntrinsicGrad A γ)) =
      e2i (pK γ) (pSp γ) (twoPointExtrinsicGrad A γ) := by
  rw [extrinsicToIntrinsicAdj_twoPointIntrinsicGrad hA hγ hreg]

/-- Intrinsic $(\kappa_t, g_t)$ evolution along the two-point $L^2(\mathbb{S})$ gradient flow for
any tangential gauge $\mathbb{V}^\tau$. -/
theorem intrinsic_evolution_twoPointGradFlow {γ : ℝ → ℝ → E2} {Vτ : ℝ → ℝ} {t₀ : ℝ}
    (hγ : CDiff 3 (uncurry γ)) (hreg : ∀ s t, deriv (γ · t) s ≠ 0)
    (hvel : ∀ s, deriv (γ s) t₀ =
      twoPointNormalVelocity A (γ · t₀) s • pN (γ · t₀) s + Vτ s • pT (γ · t₀) s) :
    (fun s ↦ deriv (fun t ↦ pK (γ · t) s) t₀, fun s ↦ deriv (fun t ↦ pSp (γ · t) s) t₀) =
      -e2i (pK (γ · t₀)) (pSp (γ · t₀)) (twoPointExtrinsicGrad A (γ · t₀)) +
        e2i (pK (γ · t₀)) (pSp (γ · t₀)) (fun _ ↦ 0, Vτ) := by
  rw [intrinsic_evolution_eq_extrinsicToIntrinsic
    (Vn := fun u _ ↦ twoPointNormalVelocity A (γ · t₀) u) (Vτ := fun u _ ↦ Vτ u) hγ hreg hvel]
  have hsg_neg (s : ℝ) : sL (pSp (γ · t₀)) (twoPointExtrinsicGrad A (γ · t₀)).1 s =
      -sL (pSp (γ · t₀)) (twoPointNormalVelocity A (γ · t₀)) s := by
    have heq : (twoPointExtrinsicGrad A (γ · t₀)).1 =
        fun u ↦ -twoPointNormalVelocity A (γ · t₀) u :=
      funext fun u ↦ by simp [twoPointNormalVelocity_def]
    rw [surfaceLaplacian_def, surfaceLaplacian_def, heq,
      funext (surfaceGrad_neg _ (twoPointNormalVelocity A (γ · t₀))), surfaceGrad_neg]
  have hlap0 (s : ℝ) : sL (pSp (γ · t₀)) (fun _ ↦ (0 : ℝ)) s = 0 := by
    rw [surfaceLaplacian_def, funext (surfaceGrad_const _ (0 : ℝ)), surfaceGrad_const]
  have hsnd0 : (twoPointExtrinsicGrad A (γ · t₀)).2 = fun _ ↦ (0 : ℝ) := rfl
  refine Prod.ext (funext fun s ↦ ?_) (funext fun s ↦ ?_)
  · simp only [Prod.fst_add, Prod.fst_neg, Pi.add_apply, Pi.neg_apply,
      extrinsicToIntrinsic_fst_apply, surfaceHelmholtz_def, hsnd0, hsg_neg s, hlap0 s]
    rw [twoPointNormalVelocity_eq_neg_fst]; ring
  · simp only [Prod.snd_add, Prod.snd_neg, Pi.add_apply, Pi.neg_apply,
      extrinsicToIntrinsic_snd_apply, hsnd0, surfaceGrad_const]
    rw [twoPointNormalVelocity_eq_neg_fst]; ring

/-- Co-moving gauge specialization ($\mathbb{V}^\tau \equiv 0$) of the two-point gradient flow:
$(\kappa_t, g_t) = -\mathcal{M}\nabla_{\mathrm{E}}\mathcal{E}_{\mathrm{A}}$. -/
theorem intrinsic_evolution_twoPointGradFlow_comoving {γ : ℝ → ℝ → E2} {t₀ : ℝ}
    (hγ : CDiff 3 (uncurry γ)) (hreg : ∀ s t, deriv (γ · t) s ≠ 0)
    (hvel : ∀ s, deriv (γ s) t₀ = twoPointNormalVelocity A (γ · t₀) s • pN (γ · t₀) s) :
    (fun s ↦ deriv (fun t ↦ pK (γ · t) s) t₀, fun s ↦ deriv (fun t ↦ pSp (γ · t) s) t₀) =
      -e2i (pK (γ · t₀)) (pSp (γ · t₀)) (twoPointExtrinsicGrad A (γ · t₀)) := by
  have h := intrinsic_evolution_twoPointGradFlow (A := A) (Vτ := fun _ ↦ 0) hγ hreg
    fun s ↦ by simpa using hvel s
  have hz : e2i (pK (γ · t₀)) (pSp (γ · t₀)) (fun _ ↦ 0, fun _ ↦ 0) = 0 := by
    have hlap0 (s : ℝ) : sL (pSp (γ · t₀)) (fun _ ↦ (0 : ℝ)) s = 0 := by
      rw [surfaceLaplacian_def, funext (surfaceGrad_const _ (0 : ℝ)), surfaceGrad_const]
    refine Prod.ext (funext fun s ↦ ?_) (funext fun s ↦ ?_) <;>
      simp [extrinsicToIntrinsic_def, surfaceHelmholtz_def, hlap0]
  simpa [hz] using h

/-- Intrinsic product formulation of the co-moving two-point gradient flow:
$(\kappa_t, g_t) = -\mathcal{M}\mathcal{M}^\dagger \nabla_{\mathrm{I}}\mathcal{E}_{\mathrm{A}}$. -/
theorem intrinsic_evolution_twoPointGradFlow_intrinsicGrad {γ : ℝ → ℝ → E2} {t₀ : ℝ}
    (hA : CDiff 1 A) (hγ : CDiff 3 (uncurry γ)) (hreg : ∀ s t, deriv (γ · t) s ≠ 0)
    (hvel : ∀ s, deriv (γ s) t₀ = twoPointNormalVelocity A (γ · t₀) s • pN (γ · t₀) s) :
    (fun s ↦ deriv (fun t ↦ pK (γ · t) s) t₀, fun s ↦ deriv (fun t ↦ pSp (γ · t) s) t₀) =
      -e2i (pK (γ · t₀)) (pSp (γ · t₀))
        (extrinsicToIntrinsicAdj (pK (γ · t₀)) (pSp (γ · t₀))
          (twoPointIntrinsicGrad A (γ · t₀))) := by
  rw [extrinsicToIntrinsic_adj_twoPointIntrinsicGrad hA (cSlice₁ hγ t₀) (fun s ↦ hreg s t₀)]
  exact intrinsic_evolution_twoPointGradFlow_comoving hγ hreg hvel

/-- Gauge-independent $L^2(\mathbb{S}, \mathrm{d}\sigma)$ energy dissipation along the two-point
gradient flow $\partial_t\gamma = \mathbb{V}^n_{\mathrm{A}} n + \mathbb{V}^\tau \tau$. -/
theorem hasDerivAt_twoPointEnergy_gradFlow {γ : ℝ → ℝ → E2} {Vτ : ℝ → ℝ} {t₀ : ℝ}
    (hA : CDiff 1 A) (hγ : CDiff 2 (uncurry γ)) (hreg : ∀ s t, deriv (γ · t) s ≠ 0)
    (hγ_per : Periodic (γ · t₀) 1) (hVτ : CDiff 1 Vτ) (hVτ_per : Periodic Vτ 1)
    (hvel : ∀ s, deriv (γ s) t₀ =
      twoPointNormalVelocity A (γ · t₀) s • pN (γ · t₀) s + Vτ s • pT (γ · t₀) s) :
    HasDerivAt (fun t ↦ twoPointEnergy A (fun s ↦ γ s t))
      (-∫ s in (0 : ℝ)..1, twoPointNormalVelocity A (γ · t₀) s ^ 2 * pSp (γ · t₀) s) t₀ ∧
      (-∫ s in (0 : ℝ)..1, twoPointNormalVelocity A (γ · t₀) s ^ 2 * pSp (γ · t₀) s) ≤ 0 := by
  have hreg₀ := fun u ↦ hreg u t₀
  have hVn_cd : CDiff 1 (twoPointNormalVelocity A (γ · t₀)) := by
    rw [show twoPointNormalVelocity A (γ · t₀) = fun u ↦ ⟪deriv (γ u) t₀, pN (γ · t₀) u⟫ from
      funext fun u ↦ by rw [hvel u, inner_add_left, in_sl, in_sl, in_sq,
        norm_planarCurveNormal (hreg₀ u), in_tn]; ring]
    exact (cSlice₁ (cDeriv₂ (n := 1) (cd11 hγ)) t₀).inner ℝ
      (contDiff_planarCurveNormal (n := 1) (cd11 (cSlice₁ hγ t₀)) hreg₀)
  refine ⟨(hasDerivAt_twoPointEnergy hA hγ hreg hγ_per hVn_cd hVτ hVτ_per hvel).congr_deriv ?_,
    neg_nonpos.mpr (integral_nonneg zero_le_one fun s _ ↦
      mul_nonneg (sq_nonneg _) (planarCurveSpeed_nonneg _ s))⟩
  rw [surfacePairInner_twoPointExtrinsicGrad, ← integral_neg]
  exact icongr fun s ↦ by simp only [twoPointNormalVelocity_def]; ring
end RigidMotionAndFlow

end Papers.arxiv_2501_15342
