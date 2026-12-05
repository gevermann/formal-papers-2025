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

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2501_15342.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Curve Evolution, Closure Invariance, Kernel Characterization, and Reparameterization

Extrinsic-to-intrinsic curve evolution, closure invariance, the rigid-motion kernel of
$\mathcal{M}$, and reparameterizations in `arXiv:2501.15342v1` (*Quasisteady patterns in
interfaces: Folding and Faceting* by Vinh Nguyen, Keith Promislow, and Brian Wetton), formalized
under standard Lean axioms.

## Source correspondence

Section 2 (`IA.tex:174-289`, `\eqref{e:gam-vel}`, `\eqref{e:FSFF}`, `\eqref{e:theta_t}`, Lemma 1,
`\eqref{e:In-Ext_VF}`, `\eqref{e:G_ident}`, Lemma 2 `\ref{lem:kerM}`), Section 2.1
(`IA.tex:291-306`, `planarCurveNormal_comp`, `image_Icc_comp_reparam`), and Appendix Section 6.2
(`IA.tex:1208-1286`, Lemma 4 `\ref{l:DV}`).
-/

@[expose] public section

namespace Papers.arxiv_2501_15342

open EuclideanGeometry Filter Function Set intervalIntegral
open MeasureTheory (volume setIntegral_eq_zero_of_forall_eq_zero)
open scoped ContDiff RealInnerProductSpace Topology

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "PairFn" => (ℝ → ℝ) × (ℝ → ℝ)
local notation "CDiff" => ContDiff ℝ
local notation "DiffAt" => DifferentiableAt ℝ
local notation "evAll" => Eventually.of_forall
local notation "IInt" => IntervalIntegrable
local notation "pSp" => planarCurveSpeed
local notation "pT" => planarCurveTangent
local notation "pN" => planarCurveNormal
local notation "pK" => planarCurveCurv
local notation "r90" => planarOutward90
local notation "aT" => angleTangent
local notation "aN" => angleNormal
local notation "sG" => surfaceGrad
local notation "sH" => surfaceHelmholtz
local notation "sI" => surfaceIntegral
local notation "e2i" => extrinsicToIntrinsic
local notation "eS" => EuclideanSpace.single
local notation "sp_ne0" => planarCurveSpeed_ne_zero_iff
local notation "in_tn" => inner_planarCurveTangent_planarCurveNormal
local notation "in_sl" => real_inner_smul_left
local notation "in_sr" => real_inner_smul_right
local notation "in_sq" => real_inner_self_eq_norm_sq
local notation "sGr" => surfaceGrad_real_apply

private noncomputable def r90LI : E2 →ₗᵢ[ℝ] E2 :=
  ⟨⟨⟨r90, planarOutward90_add⟩, planarOutward90_smul⟩, norm_planarOutward90⟩

section Prelims
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma diff1 {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {f : D → E}
    (hf : CDiff 1 f) : Differentiable ℝ f := hf.differentiable one_ne_zero
private lemma hd1 {f : ℝ → E} (hf : CDiff 1 f) (x : ℝ) : HasDerivAt f (deriv f x) x :=
  (diff1 hf x).hasDerivAt
private lemma hd2 {f : ℝ → E} (hf : CDiff 2 f) (x : ℝ) : HasDerivAt f (deriv f x) x :=
  (hf.differentiable two_ne_zero x).hasDerivAt
private lemma le23 {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {f : D → E}
    (hf : CDiff 3 f) : CDiff 2 f := hf.of_le (by norm_num)
private lemma le13 {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {f : D → E}
    (hf : CDiff 3 f) : CDiff 1 f := hf.of_le (by norm_num)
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
    hd₁.deriv, hd₂.deriv]; exact hG.contDiffAt.isSymmSndFDerivAt (by simp) (0, 1) (1, 0)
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
end Prelims

private lemma hasDerivAt_norm' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ℝ → E} {f' : E} {x : ℝ} (hf : HasDerivAt f f' x) (hne : f x ≠ 0) :
    HasDerivAt (fun y ↦ ‖f y‖) (⟪f x, f'⟫ / ‖f x‖) x := by
  have hdn : DiffAt (fun y ↦ ‖f y‖) x := hf.differentiableAt.norm ℝ hne
  have hn0 : ‖f x‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hsq : HasDerivAt (fun y ↦ ‖f y‖ ^ 2) (2 * ‖f x‖ * deriv (fun y ↦ ‖f y‖) x) x :=
    (hdn.hasDerivAt.pow 2).congr_deriv (by simp [pow_one, mul_assoc])
  have hv : deriv (fun y ↦ ‖f y‖) x = ⟪f x, f'⟫ / ‖f x‖ := mul_left_cancel₀
    (mul_ne_zero two_ne_zero hn0) (by rw [hsq.unique hf.norm_sq]; field_simp [hn0])
  exact hv ▸ hdn.hasDerivAt
private lemma sGVec {γ : ℝ → E2} {V : PairFn} (hγ : CDiff 3 γ) (hreg : ∀ u, deriv γ u ≠ 0)
    (hV1 : CDiff 2 V.1) (hV2 : CDiff 1 V.2) (s : ℝ) :
    sG (pSp γ) (fun u ↦ V.1 u • pN γ u + V.2 u • pT γ u) s =
      (sG (pSp γ) V.1 s - pK γ s * V.2 s) • pN γ s +
        (sG (pSp γ) V.2 s + pK γ s * V.1 s) • pT γ s := by
  have hγ2 := le23 hγ; have hn_d := diff1 (contDiff_planarCurveNormal hγ2 hreg) s
  have hτ_d := diff1 (contDiff_planarCurveTangent hγ2 hreg) s
  have h1 := diff1 (hV1.of_le one_le_two) s; have h2 := diff1 hV2 s
  rw [surfaceGrad_add (f₁ := fun u ↦ V.1 u • pN γ u) (f₂ := fun u ↦ V.2 u • pT γ u)
      (h1.fun_smul hn_d) (h2.fun_smul hτ_d), surfaceGrad_smul h1 hn_d, surfaceGrad_smul h2 hτ_d,
    surfaceGrad_planarCurveNormal_eq hγ2 hreg s, surfaceGrad_planarCurveTangent_eq hγ2 hreg s]
  module
private lemma extFstOmega {γ : ℝ → E2} {V : PairFn} (hγ : CDiff 3 γ)
    (hreg : ∀ u, deriv γ u ≠ 0) (hV1 : CDiff 2 V.1) (hV2 : CDiff 1 V.2) (s : ℝ) :
    (e2i (pK γ) (pSp γ) V).1 s =
      -sG (pSp γ) (fun u ↦ sG (pSp γ) V.1 u - pK γ u * V.2 u) s -
        pK γ s * (pK γ s * V.1 s + sG (pSp γ) V.2 s) := by
  have hg1 := (contDiff_planarCurveSpeed hγ hreg).of_le one_le_two
  have hsg := diff1 (contDiff_surfaceGrad hg1 (fun u ↦ (sp_ne0 γ u).mpr (hreg u)) hV1) s
  have hκ := diff1 (contDiff_planarCurveCurv hγ hreg) s
  rw [surfaceGrad_sub (f₁ := sG (pSp γ) V.1) (f₂ := fun u ↦ pK γ u * V.2 u) hsg
      (hκ.fun_mul (diff1 hV2 s)), ← surfaceLaplacian_def, surfaceGrad_mul hκ (diff1 hV2 s),
    extrinsicToIntrinsic_fst_apply, surfaceHelmholtz_def]; ring

/-! ### 1. Extrinsic-to-intrinsic curve evolution -/

section Evolution
variable {γ : ℝ → ℝ → E2} {Vn Vτ : ℝ → ℝ → ℝ}
  (hγ : CDiff 3 (uncurry γ)) (hreg : ∀ s t : ℝ, deriv (γ · t) s ≠ 0)
include hγ hreg

private lemma evolFrame :
    CDiff 2 (uncurry fun s t ↦ pSp (γ · t) s) ∧ CDiff 2 (uncurry fun s t ↦ pT (γ · t) s) ∧
      CDiff 2 (uncurry fun s t ↦ pN (γ · t) s) ∧ CDiff 1 (uncurry fun s t ↦ pK (γ · t) s) := by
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
  refine ⟨hg, hτ, hn, ?_⟩; convert ((hg.of_le one_le_two).inv hne).mul
    ((cDeriv₁ (n := 1) (hn.of_le (by norm_num))).inner ℝ (hτ.of_le one_le_two)) using 1
  ext ⟨_, _⟩; exact planarCurveCurv_def _ _

section EvolVel
variable {t : ℝ}
  (hvel : ∀ u : ℝ, deriv (γ u) t = Vn u t • pN (γ · t) u + Vτ u t • pT (γ · t) u)
include hvel

private lemma velCD : CDiff 2 (Vn · t) ∧ CDiff 2 (Vτ · t) := by
  obtain ⟨-, hτ, hn, -⟩ := evolFrame hγ hreg; have hvt := cSlice₁ (cDeriv₂ (n := 2) hγ) t
  rw [show (Vn · t) = fun u ↦ ⟪deriv (γ u) t, pN (γ · t) u⟫ from funext fun u ↦ by
      rw [hvel u, inner_add_left, in_sl, in_sl, in_sq, norm_planarCurveNormal (hreg u t), in_tn]
      ring,
    show (Vτ · t) = fun u ↦ ⟪deriv (γ u) t, pT (γ · t) u⟫ from funext fun u ↦ by
      rw [hvel u, inner_add_left, in_sl, in_sl, inner_planarCurveNormal_planarCurveTangent, in_sq,
        norm_planarCurveTangent (hreg u t)]; ring]
  exact ⟨hvt.inner ℝ (cSlice₁ hn t), hvt.inner ℝ (cSlice₁ hτ t)⟩
private lemma dt_ds_curve (s : ℝ) : deriv (fun τ ↦ deriv (γ · τ) s) t = pSp (γ · t) s •
    ((sG (pSp (γ · t)) (Vn · t) s - pK (γ · t) s * Vτ s t) • pN (γ · t) s +
      (sG (pSp (γ · t)) (Vτ · t) s + pK (γ · t) s * Vn s t) • pT (γ · t) s) := by
  obtain ⟨hVn, hVτ⟩ := velCD hγ hreg hvel; have hg_ne := (sp_ne0 (γ · t) s).mpr (hreg s t)
  rw [deriv_swap (le23 hγ) s t, funext hvel, ← sGVec (V := ((Vn · t), (Vτ · t)))
    (cSlice₁ hγ t) (hreg · t) hVn (hVτ.of_le one_le_two) s, surfaceGrad_def, smul_smul,
    mul_inv_cancel₀ hg_ne, one_smul]

/-- Arclength evolution $g_t = g(\nabla_s \mathbb{V}^\tau + \kappa \mathbb{V}^n)$. -/
theorem deriv_speed_evolution {s : ℝ} : deriv (fun τ ↦ pSp (γ · τ) s) t = pSp (γ · t) s *
    (sG (pSp (γ · t)) (Vτ · t) s + pK (γ · t) s * Vn s t) := by
  rw [funext fun τ ↦ planarCurveSpeed_def (γ · τ) s,
    (hasDerivAt_norm' (hd2 (cSlice₂ (cDeriv₁ (n := 2) hγ) s) t) (hreg s t)).deriv,
    ← planarCurveSpeed_def, ← smul_planarCurveTangent (hreg s t), dt_ds_curve hγ hreg hvel s,
    in_sl, in_sr, inner_add_right, in_sr, in_sr, in_tn, in_sq, norm_planarCurveTangent (hreg s t)]
  have hg_ne := (sp_ne0 (γ · t) s).mpr (hreg s t); field_simp [hg_ne]; ring

private lemma deriv_tan_evol (s : ℝ) : deriv (fun τ ↦ pT (γ · τ) s) t =
    (sG (pSp (γ · t)) (Vn · t) s - pK (γ · t) s * Vτ s t) • pN (γ · t) s := by
  obtain ⟨hg_cd, -, -, -⟩ := evolFrame hγ hreg; have hg_ne := (sp_ne0 (γ · t) s).mpr (hreg s t)
  let g₀ := pSp (γ · t) s; let a := sG (pSp (γ · t)) (Vτ · t) s + pK (γ · t) s * Vn s t
  rw [((((hd2 (cSlice₂ hg_cd s) t).inv hg_ne).smul
      (hd2 (cSlice₂ (cDeriv₁ (n := 2) hγ) s) t)).congr_of_eventuallyEq
      (evAll fun τ ↦ planarCurveTangent_def (γ · τ) s)).deriv,
    ← smul_planarCurveTangent (hreg s t), deriv_speed_evolution hγ hreg hvel,
    dt_ds_curve hγ hreg hvel s]; simp only [smul_add, smul_smul]
  rw [show (fun τ ↦ pSp (γ · τ) s)⁻¹ t = g₀⁻¹ from rfl, add_assoc, ← add_smul,
    inv_mul_cancel_left₀ hg_ne]
  have hz : g₀⁻¹ * (g₀ * a) + -(g₀ * a) / g₀ ^ 2 * g₀ = 0 := by dsimp [g₀]; field_simp [hg_ne]; ring
  dsimp only [g₀, a] at hz; rw [hz, zero_smul, add_zero]

/-- Curvature evolution $\kappa_t = \mathrm{G}\mathbb{V}^n + (\nabla_s \kappa)\mathbb{V}^\tau$. -/
theorem deriv_curv_evolution {s : ℝ} : deriv (fun τ ↦ pK (γ · τ) s) t =
    sH (pK (γ · t)) (pSp (γ · t)) (Vn · t) s + sG (pSp (γ · t)) (pK (γ · t)) s * Vτ s t := by
  obtain ⟨hg_cd, hτ_cd, hn_cd, hκ_cd⟩ := evolFrame hγ hreg; obtain ⟨hVn, hVτ⟩ := velCD hγ hreg hvel
  let g u τ := pSp (γ · τ) u; let κ u τ := pK (γ · τ) u; let N u τ := pN (γ · τ) u
  let Vₜ : PairFn := ((Vn · t), (Vτ · t)); let w u := sG (g · t) (Vn · t) u - κ u t * Vτ u t
  have hN_d := hd2 (cSlice₂ hn_cd s) t; have hg_ne := fun r ↦ (sp_ne0 _ _).mpr (hreg r t)
  have hN_orth : ⟪deriv (N s) t, N s t⟫ = 0 := by
    have hc : HasDerivAt (fun τ ↦ ⟪N s τ, N s τ⟫) 0 t := (hasDerivAt_const t (1 : ℝ))
      |>.congr_of_eventuallyEq (evAll fun τ ↦ by
        dsimp only [N]; rw [in_sq, norm_planarCurveNormal (hreg s τ), one_pow])
    have h0 := (hN_d.inner ℝ hN_d).unique hc; rw [real_inner_comm] at h0; linarith
  have hlhs : ⟪deriv (fun τ ↦ deriv (pT (γ · τ)) s) t, N s t⟫ =
      -(deriv (g s) t * κ s t + g s t * deriv (κ s) t) := by
    rw [((((hd2 (cSlice₂ hg_cd s) t).mul (hd1 (cSlice₂ hκ_cd s) t)).neg.smul hN_d)
      |>.congr_of_eventuallyEq (evAll fun τ ↦ deriv_planarCurveTangent_eq (le23 (cSlice₁ hγ τ))
        (hreg · τ) s)).deriv]; dsimp only [N, g, κ] at hN_orth ⊢
    rw [inner_add_left, in_sl, in_sl, in_sq, norm_planarCurveNormal (hreg s t), hN_orth]; ring
  have hw_d : DiffAt w s := (diff1 (contDiff_surfaceGrad ((cSlice₁ hg_cd t).of_le one_le_two)
    hg_ne hVn) s).fun_sub ((diff1 (cSlice₁ hκ_cd t) s).fun_mul (diff1 (hVτ.of_le one_le_two) s))
  have hrhs : ⟪deriv (fun u ↦ deriv (fun τ ↦ pT (γ · τ) u) t) s, N s t⟫ =
      g s t * sG (g · t) w s := by
    rw [((hw_d.hasDerivAt.smul (hd2 (cSlice₁ hn_cd t) s)).congr_of_eventuallyEq
      (evAll fun u ↦ deriv_tan_evol hγ hreg hvel u)).deriv,
      deriv_planarCurveNormal_eq (le23 (cSlice₁ hγ t)) (hreg · t) s]; dsimp only [N, g]
    simp only [inner_add_left, in_sl, in_tn, in_sq, norm_planarCurveNormal (hreg s t), sGr]
    have hgs := hg_ne s; field_simp [hgs]; ring
  have heq : -(deriv (g s) t * κ s t + g s t * deriv (κ s) t) = g s t * sG (g · t) w s := by
    rw [← hlhs, ← hrhs, deriv_swap hτ_cd s t]
  have hf1 := extFstOmega (V := Vₜ) (cSlice₁ hγ t) (hreg · t) hVn (hVτ.of_le one_le_two) s
  have hgt := deriv_speed_evolution hγ hreg hvel (s := s)
  simp only [g, κ, w, Vₜ] at heq hf1 hgt ⊢
  rw [← extrinsicToIntrinsic_fst_apply (pK (γ · t)) (pSp (γ · t)) ((Vn · t), (Vτ · t)) s]
  have hlin : pSp (γ · t) s * (deriv (fun τ ↦ pK (γ · τ) s) t -
      (e2i (pK (γ · t)) (pSp (γ · t)) ((Vn · t), (Vτ · t))).1 s) = 0 := by
    linear_combination -heq - pSp (γ · t) s * hf1 - pK (γ · t) s * hgt
  exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left (hg_ne s))

/-- Operator form $(\kappa_t, g_t) = \mathcal{M}(\mathbb{V}^n, \mathbb{V}^\tau)$. -/
theorem intrinsic_evolution_eq_extrinsicToIntrinsic :
    (fun s ↦ deriv (fun τ ↦ pK (γ · τ) s) t, fun s ↦ deriv (fun τ ↦ pSp (γ · τ) s) t) =
      e2i (pK (γ · t)) (pSp (γ · t)) ((Vn · t), (Vτ · t)) :=
  Prod.ext (funext fun s ↦ by
      dsimp only; rw [extrinsicToIntrinsic_fst_apply, deriv_curv_evolution hγ hreg hvel])
    (funext fun s ↦ by
      dsimp only; rw [extrinsicToIntrinsic_snd_apply, deriv_speed_evolution hγ hreg hvel]; ring)
end EvolVel

/-- Tangent-angle evolution $\theta_t = -\nabla_s \mathbb{V}^n + \kappa \mathbb{V}^\tau$. -/
theorem deriv_angle_evolution {θ : ℝ → ℝ → ℝ} {s t : ℝ} (hθ : DiffAt (θ s) t)
    (hτ : ∀ τ, pT (γ · τ) s = aT (θ s τ))
    (hvel : ∀ u, deriv (γ u) t = Vn u t • pN (γ · t) u + Vτ u t • pT (γ · t) u) :
    deriv (θ s) t = -sG (pSp (γ · t)) (Vn · t) s + pK (γ · t) s * Vτ s t := by
  have hd := deriv_tan_evol hγ hreg hvel s
  rw [funext hτ, (hasDerivAt_angleTangent_comp hθ.hasDerivAt).deriv, planarCurveNormal_def, hτ t,
    ← angleNormal_eq_planarOutward90] at hd
  have hin := congrArg (fun v ↦ ⟪v, aN (θ s t)⟫) hd
  simp only [inner_neg_left, in_sl, in_sq, norm_angleNormal, one_pow, mul_one] at hin; linarith
end Evolution

/-! ### 2. Closure invariance under periodic evolution -/

section ClosureInvariance
private noncomputable def tanInt (g θ κ vₙ v_τ : ℝ → ℝ) (s : ℝ) : E2 :=
  (g s * (sG g v_τ s + κ s * vₙ s)) • aT (θ s) - (g s * (-sG g vₙ s + κ s * v_τ s)) • aN (θ s)
private lemma cSwap {G : ℝ → ℝ → ℝ} (h : CDiff 1 (uncurry G)) :
    Continuous (uncurry fun τ s ↦ G s τ) ∧ Continuous (uncurry fun τ s ↦ deriv (G s) τ) :=
  ⟨h.continuous.comp continuous_swap,
   (cDeriv₂ (n := 0) (h.of_le (by norm_num))).continuous.comp continuous_swap⟩
private lemma int_tan_core {g θ κ vₙ v_τ : ℝ → ℝ} (hg_ne : ∀ s, g s ≠ 0) (hθ : CDiff 1 θ)
    (hvₙ : CDiff 1 vₙ) (hv_τ : CDiff 1 v_τ) (hvₙ_per : Periodic vₙ 1) (hv_τ_per : Periodic v_τ 1)
    (hκ : ∀ s, sG g θ s = κ s) (hjump : periodJump θ = 2 * Real.pi) :
    IInt (tanInt g θ κ vₙ v_τ) volume 0 1 ∧ (∫ s in (0 : ℝ)..1, tanInt g θ κ vₙ v_τ s) = 0 := by
  let H : ℝ → E2 := fun s ↦ v_τ s • aT (θ s) + vₙ s • aN (θ s)
  have hdH (s : ℝ) : HasDerivAt H (tanInt g θ κ vₙ v_τ s) s := by
    refine (((hd1 hv_τ s).smul (hasDerivAt_angleTangent_comp (hd1 hθ s))).add
      ((hd1 hvₙ s).smul (hasDerivAt_angleNormal_comp (hd1 hθ s)))).congr_deriv ?_
    have hθs : deriv θ s = g s * κ s := by
      have h := hκ s; rw [sGr] at h; field_simp [hg_ne s] at h; linarith
    have hv₁ : g s * sG g v_τ s = deriv v_τ s := by rw [sGr]; field_simp [hg_ne s]
    have hv₂ : g s * sG g vₙ s = deriv vₙ s := by rw [sGr]; field_simp [hg_ne s]
    dsimp only [tanInt]; rw [show g s * (sG g v_τ s + κ s * vₙ s) = deriv v_τ s +
      vₙ s * deriv θ s by rw [mul_add, hv₁, hθs]; ring, show g s * (-sG g vₙ s + κ s * v_τ s) =
      -deriv vₙ s + v_τ s * deriv θ s by rw [mul_add, mul_neg, hv₂, hθs]; ring]; module
  have hH : CDiff 1 H :=
    (hv_τ.smul (contDiff_angleTangent.comp hθ)).add (hvₙ.smul (contDiff_angleNormal.comp hθ))
  have hint : IInt (tanInt g θ κ vₙ v_τ) volume 0 1 :=
    (funext fun s ↦ (hdH s).deriv) ▸ (hH.continuous_deriv le_rfl).intervalIntegrable 0 1
  refine ⟨hint, ?_⟩; rw [integral_eq_sub_of_hasDerivAt (fun s _ ↦ hdH s) hint]
  have hθ1 : θ 1 = θ 0 + 2 * Real.pi := by rw [periodJump_def] at hjump; linarith
  simp only [H, hθ1, angleTangent_add_two_pi, angleNormal_add_two_pi,
    show v_τ 1 = v_τ 0 by simpa using hv_τ_per 0, show vₙ 1 = vₙ 0 by simpa using hvₙ_per 0,
    sub_self]
private lemma hd_sInt_tan {g θ : ℝ → ℝ → ℝ} (hg : CDiff 1 (uncurry g))
    (hθ : CDiff 1 (uncurry θ)) (t : ℝ) :
    HasDerivAt (fun τ ↦ sI (g · τ) (fun s ↦ aT (θ s τ)))
      (∫ s in (0 : ℝ)..1, deriv (g s) t • aT (θ s t) - (g s t * deriv (θ s) t) • aN (θ s t))
      t := by
  let F' : ℝ → ℝ → E2 := fun τ s ↦
    deriv (g s) τ • aT (θ s τ) - (g s τ * deriv (θ s) τ) • aN (θ s τ)
  obtain ⟨hgc, hgtc⟩ := cSwap hg; obtain ⟨hθc, hθtc⟩ := cSwap hθ
  have hτc := (contDiff_angleTangent (n := 0)).continuous.comp hθc
  have hnc := (contDiff_angleNormal (n := 0)).continuous.comp hθc
  refine hasDerivAt_int (F := fun τ s ↦ g s τ • aT (θ s τ)) (F' := F') (hgc.smul hτc)
    ((hgtc.smul hτc).sub ((hgc.mul hθtc).smul hnc)) fun τ s ↦ ?_
  refine ((hd1 (cSlice₂ hg s) τ).smul
    (hasDerivAt_angleTangent_comp (hd1 (cSlice₂ hθ s) τ))).congr_deriv ?_
  simp only [F']; module

variable {κ g Vn Vτ θ : ℝ → ℝ → ℝ}

/-- Time derivative of $\llbracket \theta \rrbracket$ vanishes under $1$-periodic evolution. -/
theorem deriv_periodJump_angle_eq_zero (hκ_per : ∀ t, Periodic (κ · t) 1)
    (hg_per : ∀ t, Periodic (g · t) 1) (hVn_per : ∀ t, Periodic (Vn · t) 1)
    (hVτ_per : ∀ t, Periodic (Vτ · t) 1) (hθ : CDiff 1 (uncurry θ))
    (hθ_t : ∀ s t, deriv (θ s) t = -sG (g · t) (Vn · t) s + κ s t * Vτ s t) (t : ℝ) :
    deriv (fun τ ↦ periodJump (θ · τ)) t = 0 := by
  rw [funext fun τ ↦ periodJump_def (θ · τ), deriv_fun_sub (diff1 (cSlice₂ hθ 1) t)
    (diff1 (cSlice₂ hθ 0) t), hθ_t 1 t, hθ_t 0 t]
  have hsg := periodic_surfaceGrad (hg_per t) (hVn_per t) 0
  have hk0 := hκ_per t 0; have hv0 := hVτ_per t 0
  simp only [zero_add] at hsg hk0 hv0; rw [hsg, hk0, hv0, sub_self]

/-- Angle-lift closure invariance of $\llbracket \theta \rrbracket$ and $\int \tau(\theta)$. -/
theorem periodJump_angle_eq_two_pi_and_deriv_integral_eq_zero (hκ_per : ∀ t, Periodic (κ · t) 1)
    (hg_per : ∀ t, Periodic (g · t) 1) (hg_pos : ∀ s t, 0 < g s t)
    (hVn : ∀ t, CDiff 1 (Vn · t)) (hVn_per : ∀ t, Periodic (Vn · t) 1)
    (hVτ : ∀ t, CDiff 1 (Vτ · t)) (hVτ_per : ∀ t, Periodic (Vτ · t) 1)
    (hg : CDiff 1 (uncurry g)) (hθ : CDiff 1 (uncurry θ))
    (hθ_s : ∀ s t, sG (g · t) (θ · t) s = κ s t)
    (hθ_t : ∀ s t, deriv (θ s) t = -sG (g · t) (Vn · t) s + κ s t * Vτ s t)
    (hg_t : ∀ s t, deriv (g s) t = g s t * (sG (g · t) (Vτ · t) s + κ s t * Vn s t))
    (hθ0 : periodJump (θ · 0) = 2 * Real.pi) :
    (∀ t, periodJump (θ · t) = 2 * Real.pi) ∧
      (∀ t, deriv (fun τ ↦ sI (g · τ) (fun s ↦ aT (θ s τ))) t = 0) ∧
      (∀ t, sI (g · t) (fun s ↦ aT (θ s t)) = sI (g · 0) (fun s ↦ aT (θ s 0))) := by
  have hjd : Differentiable ℝ (fun τ ↦ periodJump (θ · τ)) := fun τ ↦
    (diff1 (cSlice₂ hθ 1) τ).fun_sub (diff1 (cSlice₂ hθ 0) τ)
  have hja (t : ℝ) : periodJump (θ · t) = 2 * Real.pi := by
    rw [is_const_of_deriv_eq_zero hjd
      (deriv_periodJump_angle_eq_zero hκ_per hg_per hVn_per hVτ_per hθ hθ_t) t 0, hθ0]
  have hdi (t : ℝ) : HasDerivAt (fun τ ↦ sI (g · τ) (fun s ↦ aT (θ s τ))) 0 t := by
    refine (hd_sInt_tan hg hθ t).congr_deriv ?_; simp_rw [hg_t _ t, hθ_t _ t]
    exact (int_tan_core (fun s ↦ (hg_pos s t).ne') (cSlice₁ hθ t) (hVn t) (hVτ t) (hVn_per t)
      (hVτ_per t) (hθ_s · t) (hja t)).2
  exact ⟨hja, fun t ↦ (hdi t).deriv, fun t ↦ is_const_of_deriv_eq_zero
    (fun τ ↦ (hdi τ).differentiableAt) (fun τ ↦ (hdi τ).deriv) t 0⟩

private lemma hd_recAng (hκ : CDiff 1 (uncurry κ)) (hg : CDiff 1 (uncurry g))
    (hg_pos : ∀ s t, 0 < g s t) (hVn : ∀ t, CDiff 2 (Vn · t)) (hVτ : ∀ t, CDiff 1 (Vτ · t))
    (hevol : ∀ t, (fun s ↦ deriv (κ s) t, fun s ↦ deriv (g s) t) =
      e2i (κ · t) (g · t) ((Vn · t), (Vτ · t))) (s₀ t : ℝ) :
    HasDerivAt (fun τ ↦ reconstructedAngle (κ · τ) (g · τ) s₀)
      ((-sG (g · t) (Vn · t) s₀ + κ s₀ t * Vτ s₀ t) -
        (-sG (g · t) (Vn · t) 0 + κ 0 t * Vτ 0 t)) t := by
  let F' : ℝ → ℝ → ℝ := fun τ u ↦ deriv (κ u) τ * g u τ + κ u τ * deriv (g u) τ
  obtain ⟨hκc, hκtc⟩ := cSwap hκ; obtain ⟨hgc, hgtc⟩ := cSwap hg
  have hF'c : Continuous (uncurry F') := (hκtc.mul hgc).add (hκc.mul hgtc)
  have hd := hasDerivAt_int (F := fun τ u ↦ κ u τ * g u τ) (F' := F') (hκc.mul hgc) hF'c
    (fun τ u ↦ (hd1 (cSlice₂ hκ u) τ).mul (hd1 (cSlice₂ hg u) τ)) (a := 0) (b := s₀) (t₀ := t)
  have hp (u : ℝ) : HasDerivAt (fun r ↦ -sG (g · t) (Vn · t) r + κ r t * Vτ r t) (F' t u) u := by
    have hg_ne := fun w ↦ (hg_pos w t).ne'
    refine ((hd1 (contDiff_surfaceGrad (cSlice₁ hg t) hg_ne (hVn t)) u).neg.add
      ((hd1 (cSlice₁ hκ t) u).mul (hd1 (hVτ t) u))).congr_deriv ?_
    have he1 := congrFun (congrArg Prod.fst (hevol t)) u
    have he2 := congrFun (congrArg Prod.snd (hevol t)) u; dsimp only at he1 he2
    simp only [F', extrinsicToIntrinsic_fst_apply, extrinsicToIntrinsic_snd_apply,
      surfaceHelmholtz_def, surfaceLaplacian_def] at he1 he2 ⊢
    rw [he1, he2, sGr, sGr, sGr]; field_simp [hg_ne u]; ring
  exact (hd.congr_of_eventuallyEq (evAll fun _ ↦ rfl)).congr_deriv
    (integral_eq_sub_of_hasDerivAt (fun u _ ↦ hp u)
      ((hF'c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 s₀))

section IntrinsicClosure
variable (hκ : CDiff 1 (uncurry κ)) (hg : CDiff 1 (uncurry g))
  (hκ_per : ∀ t : ℝ, Periodic (κ · t) 1) (hg_per : ∀ t : ℝ, Periodic (g · t) 1)
  (hg_pos : ∀ s t : ℝ, 0 < g s t)
  (hVn : ∀ t : ℝ, CDiff 2 (Vn · t)) (hVn_per : ∀ t : ℝ, Periodic (Vn · t) 1)
  (hVτ : ∀ t : ℝ, CDiff 1 (Vτ · t)) (hVτ_per : ∀ t : ℝ, Periodic (Vτ · t) 1)
  (hevol : ∀ t : ℝ, (fun s ↦ deriv (κ s) t, fun s ↦ deriv (g s) t) =
    e2i (κ · t) (g · t) ((Vn · t), (Vτ · t)))
include hκ hg hκ_per hg_per hg_pos hVn hVn_per hVτ hVτ_per hevol

private lemma hd_sInt_curv (t : ℝ) : HasDerivAt (fun τ ↦ sI (g · τ) (κ · τ)) 0 t := by
  rw [show (fun τ ↦ sI (g · τ) (κ · τ)) = fun τ ↦ reconstructedAngle (κ · τ) (g · τ) 1 from
    funext fun _ ↦ by simp only [surfaceIntegral_def, reconstructedAngle_def, smul_eq_mul,
      mul_comm]]
  have hd := hd_recAng hκ hg hg_pos hVn hVτ hevol 1 t
  have hsg := periodic_surfaceGrad (hg_per t) (hVn_per t) 0
  have hk0 := hκ_per t 0; have hv0 := hVτ_per t 0
  simp only [zero_add] at hsg hk0 hv0; rw [hsg, hk0, hv0, sub_self] at hd; exact hd

/-- Total curvature is conserved along $1$-periodic $\mathcal{M}$-evolutions. -/
theorem deriv_surfaceIntegral_curv_eq_zero (t : ℝ) : deriv (fun τ ↦ sI (g · τ) (κ · τ)) t = 0 :=
  (hd_sInt_curv hκ hg hκ_per hg_per hg_pos hVn hVn_per hVτ hVτ_per hevol t).deriv

/-- Intrinsic closure invariance of $\mathcal{C}(\kappa, g) = (0, 0)$ under $\mathcal{M}$. -/
theorem closureConstraint_eq_zero_of_extrinsicToIntrinsic
    (hC0 : closureConstraint (κ · 0) (g · 0) = (0, 0)) (t : ℝ) :
    closureConstraint (κ · t) (g · t) = (0, 0) := by
  obtain ⟨hJ0, h2pi0⟩ := (closureConstraint_eq_zero_iff _ _).mp hC0
  have hdc := hd_sInt_curv hκ hg hκ_per hg_per hg_pos hVn hVn_per hVτ hVτ_per hevol
  have h2pi (τ : ℝ) : sI (g · τ) (κ · τ) = 2 * Real.pi := by
    rw [is_const_of_deriv_eq_zero (fun r ↦ (hdc r).differentiableAt) (fun r ↦ (hdc r).deriv) τ 0,
      h2pi0]
  let θ : ℝ → ℝ → ℝ := fun s τ ↦ reconstructedAngle (κ · τ) (g · τ) s
  have hθ_cd : CDiff 1 (uncurry θ) := by
    rw [show uncurry θ = fun p : ℝ × ℝ ↦ ∫ v in (0 : ℝ)..1,
        p.1 * (κ (p.1 * v) p.2 * g (p.1 * v) p.2) from funext fun ⟨s, τ⟩ ↦ by
      simpa [θ, reconstructedAngle_def, smul_eq_mul, integral_const_mul] using
        (smul_integral_comp_mul_left (f := fun u ↦ κ u τ * g u τ) (a := 0) (b := 1) s).symm]
    have hm : CDiff (1 : ℕ∞) (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1 * q.2, q.1.2)) :=
      (contDiff_fst.fst.mul contDiff_snd).prodMk contDiff_fst.snd
    have hκ1 : CDiff (1 : ℕ∞) (uncurry κ) := by simpa using hκ
    have hg1 : CDiff (1 : ℕ∞) (uncurry g) := by simpa using hg
    have ha := contDiff_fst.fst.mul ((hκ1.comp hm).mul (hg1.comp hm))
    simpa using ha.parametric_intervalIntegral
  let J : ℝ → E2 := fun τ ↦ sI (g · τ) (fun s ↦ aT (θ s τ))
  have hdJ (τ : ℝ) :
      HasDerivAt J ((-sG (g · τ) (Vn · τ) 0 + κ 0 τ * Vτ 0 τ) • r90 (J τ)) τ := by
    let c₀ : ℝ := -sG (g · τ) (Vn · τ) 0 + κ 0 τ * Vτ 0 τ
    refine (hd_sInt_tan hg hθ_cd τ).congr_deriv ?_
    obtain ⟨hi₁, hcore⟩ := int_tan_core (fun s ↦ (hg_pos s τ).ne') (cSlice₁ hθ_cd τ)
      ((hVn τ).of_le one_le_two) (hVτ τ) (hVn_per τ) (hVτ_per τ)
      (fun s ↦ surfaceGrad_reconstructedAngle (cSlice₁ hκ τ).continuous (cSlice₁ hg τ).continuous
        (hg_pos s τ).ne') ((periodJump_reconstructedAngle _ _).trans (h2pi τ))
    have hi₂ : IInt (fun s ↦ c₀ • (g s τ • aN (θ s τ))) volume 0 1 :=
      (((cSlice₁ hg τ).continuous.smul ((contDiff_angleNormal (n := 0)).continuous.comp
        (cSlice₁ hθ_cd τ).continuous)).const_smul c₀).intervalIntegrable 0 1
    have hsp : (fun s ↦ deriv (g s) τ • aT (θ s τ) - (g s τ * deriv (θ s) τ) • aN (θ s τ)) =
        fun s ↦ tanInt (g · τ) (θ · τ) (κ · τ) (Vn · τ) (Vτ · τ) s +
          c₀ • (g s τ • aN (θ s τ)) := funext fun s ↦ by
      have hθd := (hd_recAng hκ hg hg_pos hVn hVτ hevol s τ).deriv
      have hgd := congrFun (congrArg Prod.snd (hevol τ)) s; dsimp only at hgd
      rw [extrinsicToIntrinsic_snd_apply] at hgd; simp only [tanInt, θ, c₀, hθd, hgd]
      rw [show g s τ * (sG (g · τ) (Vτ · τ) s + κ s τ * Vn s τ) =
        g s τ * κ s τ * Vn s τ + g s τ * sG (g · τ) (Vτ · τ) s by ring]; module
    rw [hsp, integral_add hi₁ hi₂, hcore, zero_add, integral_smul]; congr 1
    rw [show (fun s ↦ g s τ • aN (θ s τ)) = fun s ↦ r90LI (g s τ • aT (θ s τ)) from funext fun s ↦
      by change g s τ • aN (θ s τ) = r90 (g s τ • aT (θ s τ)); rw [planarOutward90_smul,
        angleNormal_eq_planarOutward90], r90LI.intervalIntegral_comp_comm]; rfl
  have hn2 (τ : ℝ) : HasDerivAt (fun r ↦ ‖J r‖ ^ 2) 0 τ := (hdJ τ).norm_sq.congr_deriv
    (by rw [in_sr, inner_planarOutward90_self, mul_zero, mul_zero])
  have hJt : ‖J t‖ ^ 2 = 0 := by
    rw [is_const_of_deriv_eq_zero (fun τ ↦ (hn2 τ).differentiableAt) (fun τ ↦ (hn2 τ).deriv) t 0]
    dsimp only [J, θ]; rw [hJ0, norm_zero, zero_pow two_ne_zero]
  exact (closureConstraint_eq_zero_iff _ _).mpr ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp hJt), h2pi t⟩
end IntrinsicClosure
end ClosureInvariance

/-! ### 3. Helmholtz identities and rigid-motion kernel of $\mathcal{M}$ -/

section HelmholtzAndKernel
/-- Quadratic form identity $\langle \mathrm{G} 1, 1 \rangle = -\langle 1, \kappa^2 \rangle$. -/
theorem surfaceInner_surfaceHelmholtz_one (κ g : ℝ → ℝ) :
    surfaceInner g (sH κ g (fun _ ↦ 1)) (fun _ ↦ 1) =
      -surfaceInner g (fun _ ↦ 1) (fun s ↦ κ s ^ 2) := by
  have hlap (s : ℝ) : surfaceLaplacian g (fun _ ↦ (1 : ℝ)) s = 0 := by
    rw [surfaceLaplacian_def, funext (surfaceGrad_const g (1 : ℝ)), surfaceGrad_const]
  simp only [surfaceInner_def, surfaceHelmholtz_def, hlap]
  rw [← integral_neg]; congr 1; ext s; ring

/-- Strict negativity $\langle \mathrm{G} 1, 1 \rangle < 0$ when $\int \kappa = 2\pi$. -/
theorem surfaceInner_surfaceHelmholtz_one_lt_zero {κ g : ℝ → ℝ} (hκ : Continuous κ)
    (hg : Continuous g) (hg_pos : ∀ s, 0 < g s) (h2pi : sI g κ = 2 * Real.pi) :
    surfaceInner g (sH κ g (fun _ ↦ 1)) (fun _ ↦ 1) < 0 := by
  rw [surfaceInner_surfaceHelmholtz_one, neg_lt_zero, surfaceInner_def]
  have ⟨s₀, hs₀, hκ₀⟩ : ∃ s₀ ∈ Icc (0 : ℝ) 1, κ s₀ ≠ 0 := by
    by_contra! hall
    have h0 : sI g κ = 0 := by
      rw [surfaceIntegral_def, integral_of_le zero_le_one]
      exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
        rw [hall s (Ioc_subset_Icc_self hs), smul_zero]
    linarith [Real.two_pi_pos]
  exact integral_pos zero_lt_one (Continuous.continuousOn (by fun_prop))
    (fun s _ ↦ mul_nonneg (mul_nonneg zero_le_one (sq_nonneg (κ s))) (hg_pos s).le)
    ⟨s₀, hs₀, mul_pos (by simpa using sq_pos_of_ne_zero hκ₀) (hg_pos s₀)⟩

private lemma helmPair {κ g : ℝ → ℝ} {A B : ℝ → E2} (hκ : CDiff 1 κ) (hA : CDiff 1 A)
    (hB : CDiff 1 B) (hdA : ∀ u, sG g A u = -(κ u • B u)) (hdB : ∀ u, sG g B u = κ u • A u)
    (i : Fin 2) (s : ℝ) : sH κ g (fun u ↦ A u i) s = sG g κ s * B s i ∧
      sH κ g (fun u ↦ B u i) s = -(sG g κ s * A s i) := by
  let pr : E2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i
  have hp (F : ℝ → E2) (hF : CDiff 1 F) (u : ℝ) : sG g (fun r ↦ F r i) u = sG g F u i := by
    change sG g (pr ∘ F) u = pr (sG g F u)
    rw [surfaceGrad_def, surfaceGrad_def, (pr.hasFDerivAt.comp_hasDerivAt u (hd1 hF u)).deriv,
      pr.map_smul]
  have hsgA : sG g (fun r ↦ A r i) = fun u ↦ -(κ u * B u i) := funext fun u ↦ by
    rw [hp A hA u, hdA u]; simp
  have hsgB : sG g (fun r ↦ B r i) = fun u ↦ κ u * A u i := funext fun u ↦ by
    rw [hp B hB u, hdB u]; simp
  exact ⟨by rw [surfaceHelmholtz_def, surfaceLaplacian_def, hsgA, surfaceGrad_neg,
      surfaceGrad_mul (u := κ) (v := fun r ↦ B r i) (diff1 hκ s) (diff1 (pr.contDiff.comp hB) s),
      congrFun hsgB s]; ring,
    by rw [surfaceHelmholtz_def, surfaceLaplacian_def, hsgB,
      surfaceGrad_mul (u := κ) (v := fun r ↦ A r i) (diff1 hκ s) (diff1 (pr.contDiff.comp hA) s),
      congrFun hsgA s]; ring⟩
private lemma helmAngle {κ g θ : ℝ → ℝ} (hg : CDiff 1 g) (hg_ne : ∀ u, g u ≠ 0)
    (hθ : CDiff 2 θ) (hκ : ∀ u, sG g θ u = κ u) (i : Fin 2) (s : ℝ) :
    sH κ g (fun u ↦ aT (θ u) i) s = sG g κ s * aN (θ s) i ∧
      sH κ g (fun u ↦ aN (θ u) i) s = -(sG g κ s * aT (θ s) i) :=
  have hθ1 := hθ.of_le one_le_two
  helmPair (funext hκ ▸ contDiff_surfaceGrad hg hg_ne hθ)
    (contDiff_angleTangent.comp hθ1) (contDiff_angleNormal.comp hθ1)
    (fun u ↦ surfaceGrad_angleTangent_of_eq (diff1 hθ1 u) (hκ u))
    (fun u ↦ surfaceGrad_angleNormal_of_eq (diff1 hθ1 u) (hκ u)) i s

/-- Angle-lift identity $\mathrm{G}(\tau(\theta)_i) = (\nabla_s \kappa) n(\theta)_i$. -/
theorem surfaceHelmholtz_angleTangent {κ g θ : ℝ → ℝ} (hg : CDiff 1 g) (hg_ne : ∀ u, g u ≠ 0)
    (hθ : CDiff 2 θ) (hκ : ∀ u, sG g θ u = κ u) (i : Fin 2) (s : ℝ) :
    sH κ g (fun u ↦ aT (θ u) i) s = sG g κ s * aN (θ s) i := (helmAngle hg hg_ne hθ hκ i s).1

/-- Angle-lift identity $\mathrm{G}(n(\theta)_i) = -(\nabla_s \kappa) \tau(\theta)_i$. -/
theorem surfaceHelmholtz_angleNormal {κ g θ : ℝ → ℝ} (hg : CDiff 1 g) (hg_ne : ∀ u, g u ≠ 0)
    (hθ : CDiff 2 θ) (hκ : ∀ u, sG g θ u = κ u) (i : Fin 2) (s : ℝ) :
    sH κ g (fun u ↦ aN (θ u) i) s = -(sG g κ s * aT (θ s) i) := (helmAngle hg hg_ne hθ hκ i s).2

/-- Extrinsic normal-tangential velocity pair generating rigid translation by $v_0$. -/
noncomputable def rigidTransVel (γ : ℝ → E2) (v₀ : E2) : PairFn :=
  (fun s ↦ ⟪v₀, pN γ s⟫, fun s ↦ ⟪v₀, pT γ s⟫)
lemma rigidTransVel_def (γ : ℝ → E2) (v₀ : E2) :
    rigidTransVel γ v₀ = (fun s ↦ ⟪v₀, pN γ s⟫, fun s ↦ ⟪v₀, pT γ s⟫) := rfl
@[simp, grind =] lemma rigidTransVel_fst_apply (γ : ℝ → E2) (v₀ : E2) (s : ℝ) :
    (rigidTransVel γ v₀).1 s = ⟪v₀, pN γ s⟫ := rfl
@[simp, grind =] lemma rigidTransVel_snd_apply (γ : ℝ → E2) (v₀ : E2) (s : ℝ) :
    (rigidTransVel γ v₀).2 s = ⟪v₀, pT γ s⟫ := rfl
/-- First canonical translational kernel generator. -/
noncomputable def kerBasis₁ (γ : ℝ → E2) : PairFn := rigidTransVel γ (eS 0 1)
lemma kerBasis₁_def (γ : ℝ → E2) : kerBasis₁ γ = rigidTransVel γ (eS 0 1) := rfl
@[simp, grind =] lemma kerBasis₁_fst_apply (γ : ℝ → E2) (s : ℝ) :
    (kerBasis₁ γ).1 s = ⟪eS 0 1, pN γ s⟫ := rfl
@[simp, grind =] lemma kerBasis₁_snd_apply (γ : ℝ → E2) (s : ℝ) :
    (kerBasis₁ γ).2 s = ⟪eS 0 1, pT γ s⟫ := rfl
/-- Second canonical translational kernel generator. -/
noncomputable def kerBasis₂ (γ : ℝ → E2) : PairFn := rigidTransVel γ (eS 1 1)
lemma kerBasis₂_def (γ : ℝ → E2) : kerBasis₂ γ = rigidTransVel γ (eS 1 1) := rfl
@[simp, grind =] lemma kerBasis₂_fst_apply (γ : ℝ → E2) (s : ℝ) :
    (kerBasis₂ γ).1 s = ⟪eS 1 1, pN γ s⟫ := rfl
@[simp, grind =] lemma kerBasis₂_snd_apply (γ : ℝ → E2) (s : ℝ) :
    (kerBasis₂ γ).2 s = ⟪eS 1 1, pT γ s⟫ := rfl
/-- Rotational kernel generator generating infinitesimal rigid rotation about the origin. -/
noncomputable def rigidRotVel (γ : ℝ → E2) : PairFn :=
  (fun s ↦ ⟪γ s, pT γ s⟫, fun s ↦ -⟪γ s, pN γ s⟫)
lemma rigidRotVel_def (γ : ℝ → E2) :
    rigidRotVel γ = (fun s ↦ ⟪γ s, pT γ s⟫, fun s ↦ -⟪γ s, pN γ s⟫) := rfl
@[simp, grind =] lemma rigidRotVel_fst_apply (γ : ℝ → E2) (s : ℝ) :
    (rigidRotVel γ).1 s = ⟪γ s, pT γ s⟫ := rfl
@[simp, grind =] lemma rigidRotVel_snd_apply (γ : ℝ → E2) (s : ℝ) :
    (rigidRotVel γ).2 s = -⟪γ s, pN γ s⟫ := rfl

/-- Projection form of `rigidRotVel` via $\mathrm{J}\gamma$ along $(n_\gamma, \tau_\gamma)$. -/
theorem rigidRotVel_eq_planarOutward90 (γ : ℝ → E2) :
    rigidRotVel γ = (fun s ↦ ⟪r90 (γ s), pN γ s⟫, fun s ↦ ⟪r90 (γ s), pT γ s⟫) :=
  Prod.ext (funext fun s ↦ by dsimp; rw [planarCurveNormal_def, inner_planarOutward90])
    (funext fun s ↦ by dsimp; rw [inner_planarOutward90_left, planarCurveNormal_def])

section CurveProps
variable {γ : ℝ → E2}
lemma contDiff_rigidTransVel {n : WithTop ℕ∞} (hγ : CDiff (n + 1) γ) (hreg : ∀ s, deriv γ s ≠ 0)
    (v₀ : E2) : CDiff n (rigidTransVel γ v₀).1 ∧ CDiff n (rigidTransVel γ v₀).2 :=
  ⟨contDiff_const.inner ℝ (contDiff_planarCurveNormal hγ hreg),
   contDiff_const.inner ℝ (contDiff_planarCurveTangent hγ hreg)⟩
lemma contDiff_rigidRotVel {n : WithTop ℕ∞} (hγ : CDiff (n + 1) γ) (hreg : ∀ s, deriv γ s ≠ 0) :
    CDiff n (rigidRotVel γ).1 ∧ CDiff n (rigidRotVel γ).2 :=
  ⟨(hγ.of_le le_self_add).inner ℝ (contDiff_planarCurveTangent hγ hreg),
   ((hγ.of_le le_self_add).inner ℝ (contDiff_planarCurveNormal hγ hreg)).neg⟩
lemma periodic_rigidTransVel {P : ℝ} (hper : Periodic γ P) (v₀ : E2) :
    Periodic (rigidTransVel γ v₀).1 P ∧ Periodic (rigidTransVel γ v₀).2 P :=
  ⟨fun s ↦ by simp only [rigidTransVel_fst_apply, periodic_planarCurveNormal hper s],
   fun s ↦ by simp only [rigidTransVel_snd_apply, periodic_planarCurveTangent hper s]⟩
lemma periodic_rigidRotVel {P : ℝ} (hper : Periodic γ P) :
    Periodic (rigidRotVel γ).1 P ∧ Periodic (rigidRotVel γ).2 P :=
  ⟨fun s ↦ by simp only [rigidRotVel_fst_apply, hper s, periodic_planarCurveTangent hper s],
   fun s ↦ by simp only [rigidRotVel_snd_apply, hper s, periodic_planarCurveNormal hper s]⟩
lemma surfaceGrad_planarOutward90 (hγ : CDiff 1 γ) (hreg : ∀ u, deriv γ u ≠ 0) (s : ℝ) :
    sG (pSp γ) (fun u ↦ r90 (γ u)) s = pN γ s := by
  rw [surfaceGrad_def, (hasDerivAt_planarOutward90 (hd1 hγ s)).deriv,
    ← smul_planarCurveTangent (hreg s), planarOutward90_smul, ← planarCurveNormal_def, smul_smul,
    inv_mul_cancel₀ ((sp_ne0 γ s).mpr (hreg s)), one_smul]
end CurveProps

private lemma kerCombo_eq (γ : ℝ → E2) (a b c : ℝ) :
    a • kerBasis₁ γ + b • kerBasis₂ γ + c • rigidRotVel γ =
      (fun s ↦ ⟪(a • eS 0 1 + b • eS 1 1) + c • r90 (γ s), pN γ s⟫,
       fun s ↦ ⟪(a • eS 0 1 + b • eS 1 1) + c • r90 (γ s), pT γ s⟫) := by
  have hr := rigidRotVel_eq_planarOutward90 γ
  refine Prod.ext (funext fun s ↦ ?_) (funext fun s ↦ ?_) <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, kerBasis₁_fst_apply, kerBasis₂_fst_apply, kerBasis₁_snd_apply,
      kerBasis₂_snd_apply, hr, inner_add_left, in_sl]

section KernelC3
variable {γ : ℝ → E2} (hγ : CDiff 3 γ) (hreg : ∀ s : ℝ, deriv γ s ≠ 0)
include hγ hreg

private lemma helmCurve (i : Fin 2) (s : ℝ) :
    sH (pK γ) (pSp γ) (fun u ↦ pT γ u i) s = sG (pSp γ) (pK γ) s * pN γ s i ∧
      sH (pK γ) (pSp γ) (fun u ↦ pN γ u i) s = -(sG (pSp γ) (pK γ) s * pT γ s i) :=
  have hγ2 := le23 hγ
  helmPair (contDiff_planarCurveCurv hγ hreg)
    ((contDiff_planarCurveTangent hγ hreg).of_le one_le_two)
    ((contDiff_planarCurveNormal hγ hreg).of_le one_le_two)
    (fun u ↦ by simpa [neg_smul] using surfaceGrad_planarCurveTangent_eq hγ2 hreg u)
    (surfaceGrad_planarCurveNormal_eq hγ2 hreg) i s

/-- Frenet–Helmholtz identity $\mathrm{G}(\tau_\gamma)_i = (\nabla_s \kappa)(n_\gamma)_i$. -/
theorem surfaceHelmholtz_planarCurveTangent (i : Fin 2) (s : ℝ) :
    sH (pK γ) (pSp γ) (fun u ↦ pT γ u i) s = sG (pSp γ) (pK γ) s * pN γ s i :=
  (helmCurve hγ hreg i s).1

/-- Frenet–Helmholtz identity $\mathrm{G}(n_\gamma)_i = -(\nabla_s \kappa)(\tau_\gamma)_i$. -/
theorem surfaceHelmholtz_planarCurveNormal (i : Fin 2) (s : ℝ) :
    sH (pK γ) (pSp γ) (fun u ↦ pN γ u i) s = -(sG (pSp γ) (pK γ) s * pT γ s i) :=
  (helmCurve hγ hreg i s).2

private lemma kerVec_mp {V : PairFn} (hV1 : CDiff 2 V.1) (hV2 : CDiff 1 V.2)
    (hM : e2i (pK γ) (pSp γ) V = (0, 0)) :
    ∃ (v₀ : E2) (c : ℝ), ∀ s, V.1 s • pN γ s + V.2 s • pT γ s = v₀ + c • r90 (γ s) := by
  have hg_ne := fun s ↦ (sp_ne0 γ s).mpr (hreg s)
  have hg1 := (contDiff_planarCurveSpeed hγ hreg).of_le one_le_two
  let w u := sG (pSp γ) V.1 u - pK γ u * V.2 u
  let X : ℝ → E2 := fun u ↦ V.1 u • pN γ u + V.2 u • pT γ u
  have hM1 (s : ℝ) := congrFun (congrArg Prod.fst hM) s
  have hM2 (s : ℝ) : pK γ s * V.1 s + sG (pSp γ) V.2 s = 0 := by
    have h := congrFun (congrArg Prod.snd hM) s; dsimp only [Prod.snd_zero, Pi.zero_apply] at h
    rw [extrinsicToIntrinsic_snd_apply] at h
    have h' : pSp γ s * (pK γ s * V.1 s + sG (pSp γ) V.2 s) = 0 := by linarith
    exact (mul_eq_zero.mp h').resolve_left (hg_ne s)
  have hw_cd : CDiff 1 w := (contDiff_surfaceGrad hg1 hg_ne hV1).sub
    ((contDiff_planarCurveCurv hγ hreg).mul hV2)
  have hdw (s : ℝ) : deriv w s = 0 := by
    have h1 := extFstOmega hγ hreg hV1 hV2 s; dsimp only [Prod.fst_zero, Pi.zero_apply] at hM1
    rw [hM1 s, hM2 s, mul_zero, sub_zero] at h1
    have hsg0 : sG (pSp γ) w s = 0 := by dsimp only [w]; linarith
    rw [sGr, div_eq_zero_iff] at hsg0; exact hsg0.resolve_right (hg_ne s)
  let c := w 0; have hw_c (s : ℝ) : w s = c := is_const_of_deriv_eq_zero (diff1 hw_cd) hdw s 0
  have hd_rot : Differentiable ℝ (fun u ↦ c • r90 (γ u)) :=
    (diff1 ((contDiff_planarOutward90 (n := 1)).comp (le13 hγ))).const_smul c
  have hX_cd : CDiff 1 X := ((hV1.of_le one_le_two).smul
    (contDiff_planarCurveNormal (le23 hγ) hreg)).add
      (hV2.smul (contDiff_planarCurveTangent (le23 hγ) hreg))
  let Y : ℝ → E2 := fun u ↦ X u - c • r90 (γ u)
  have hdY (s : ℝ) : deriv Y s = 0 := by
    have hsgX := sGVec hγ hreg hV1 hV2 s
    have h0 : sG (pSp γ) V.2 s + pK γ s * V.1 s = 0 := by linarith [hM2 s]
    change sG (pSp γ) X s = w s • pN γ s + _ • _ at hsgX
    rw [hw_c s, h0, zero_smul, add_zero] at hsgX
    have hsgY : sG (pSp γ) Y s = 0 := by
      rw [surfaceGrad_sub (f₁ := X) (f₂ := fun u ↦ c • r90 (γ u)) (diff1 hX_cd s) (hd_rot s),
        hsgX, surfaceGrad_smul_const, surfaceGrad_planarOutward90 (le13 hγ) hreg s, sub_self]
    rw [surfaceGrad_def] at hsgY
    exact (smul_eq_zero.mp hsgY).resolve_left (inv_ne_zero (hg_ne s))
  exact ⟨Y 0, c, fun s ↦ sub_eq_iff_eq_add.mp
    (is_const_of_deriv_eq_zero ((diff1 hX_cd).fun_sub hd_rot) hdY s 0)⟩

private lemma kerCombo_zero (v₀ : E2) (c : ℝ) :
    e2i (pK γ) (pSp γ)
      (fun s ↦ ⟪v₀ + c • r90 (γ s), pN γ s⟫, fun s ↦ ⟪v₀ + c • r90 (γ s), pT γ s⟫) = (0, 0) := by
  let X : ℝ → E2 := fun u ↦ v₀ + c • r90 (γ u)
  let V : PairFn := (fun s ↦ ⟪X s, pN γ s⟫, fun s ↦ ⟪X s, pT γ s⟫)
  have hX_cd : CDiff 2 X := (contDiff_const (c := v₀)).add ((contDiff_const (c := c)).smul
    ((contDiff_planarOutward90 (n := 2)).comp (le23 hγ)))
  have hV1 : CDiff 2 V.1 := hX_cd.inner ℝ (contDiff_planarCurveNormal hγ hreg)
  have hV2 : CDiff 1 V.2 :=
    (hX_cd.of_le one_le_two).inner ℝ ((contDiff_planarCurveTangent hγ hreg).of_le one_le_two)
  have hd_rot : Differentiable ℝ (fun u ↦ c • r90 (γ u)) :=
    (diff1 ((contDiff_planarOutward90 (n := 1)).comp (le13 hγ))).const_smul c
  have h2 (s : ℝ) : sG (pSp γ) V.2 s + pK γ s * V.1 s = 0 ∧
      sG (pSp γ) V.1 s - pK γ s * V.2 s = c := by
    have hsg := sGVec hγ hreg hV1 hV2 s
    have hX_eq (u : ℝ) : V.1 u • pN γ u + V.2 u • pT γ u = X u := by
      rw [add_comm]; simpa [V, X, real_inner_comm] using planarCurveFrame_decomp (hreg u) (X u)
    rw [funext hX_eq, surfaceGrad_add (f₁ := fun _ ↦ v₀) (f₂ := fun u ↦ c • r90 (γ u))
      (differentiableAt_const v₀) (hd_rot s), surfaceGrad_const, zero_add, surfaceGrad_smul_const,
      surfaceGrad_planarOutward90 (le13 hγ) hreg s] at hsg
    have ht := congrArg (fun u ↦ ⟪u, pT γ s⟫) hsg; have hn := congrArg (fun u ↦ ⟪u, pN γ s⟫) hsg
    simp only [inner_add_left, in_sl, inner_planarCurveNormal_planarCurveTangent, in_tn, in_sq,
      norm_planarCurveTangent (hreg s), norm_planarCurveNormal (hreg s), one_pow, mul_zero,
      mul_one, zero_add, add_zero] at ht hn
    exact ⟨ht.symm, hn.symm⟩
  refine Prod.ext (funext fun s ↦ ?_) (funext fun s ↦ ?_)
  · dsimp only [Prod.fst_zero, Pi.zero_apply]
    have h0 : pK γ s * V.1 s + sG (pSp γ) V.2 s = 0 := by linarith [(h2 s).1]
    rw [extFstOmega hγ hreg hV1 hV2 s, funext fun u ↦ (h2 u).2, surfaceGrad_const, h0]; ring
  · dsimp only [Prod.snd_zero, Pi.zero_apply]; rw [extrinsicToIntrinsic_snd_apply]
    linear_combination pSp γ s * (h2 s).1

/-- Every rigid translational velocity field `rigidTransVel γ v₀` lies in $\ker \mathcal{M}$. -/
theorem extrinsicToIntrinsic_rigidTransVel_eq_zero (v₀ : E2) :
    e2i (pK γ) (pSp γ) (rigidTransVel γ v₀) = (0, 0) := by
  simpa [rigidTransVel_def] using kerCombo_zero hγ hreg v₀ 0
/-- `kerBasis₁ γ` is annihilated by `extrinsicToIntrinsic`. -/
theorem extrinsicToIntrinsic_kerBasis₁_eq_zero : e2i (pK γ) (pSp γ) (kerBasis₁ γ) = (0, 0) :=
  extrinsicToIntrinsic_rigidTransVel_eq_zero hγ hreg _
/-- `kerBasis₂ γ` is annihilated by `extrinsicToIntrinsic`. -/
theorem extrinsicToIntrinsic_kerBasis₂_eq_zero : e2i (pK γ) (pSp γ) (kerBasis₂ γ) = (0, 0) :=
  extrinsicToIntrinsic_rigidTransVel_eq_zero hγ hreg _
/-- The rotational velocity field `rigidRotVel γ` lies in $\ker \mathcal{M}$. -/
theorem extrinsicToIntrinsic_rigidRotVel_eq_zero : e2i (pK γ) (pSp γ) (rigidRotVel γ) = (0, 0) := by
  rw [rigidRotVel_eq_planarOutward90]; simpa using kerCombo_zero hγ hreg 0 1

/-- Kernel characterization: $\mathcal{M} V = (0, 0)$ iff $V$ lies in the rigid-motion span. -/
theorem extrinsicToIntrinsic_eq_zero_iff {V : PairFn} (hV1 : CDiff 2 V.1) (hV2 : CDiff 1 V.2) :
    e2i (pK γ) (pSp γ) V = (0, 0) ↔
      V ∈ Submodule.span ℝ {kerBasis₁ γ, kerBasis₂ γ, rigidRotVel γ} := by
  refine ⟨fun hM ↦ ?_, fun hmem ↦ ?_⟩
  · obtain ⟨v₀, c, hX_eq⟩ := kerVec_mp hγ hreg hV1 hV2 hM
    have hv₀ : v₀ = v₀ 0 • eS 0 1 + v₀ 1 • eS 1 1 := by ext i; fin_cases i <;> simp
    have hV_eq : V = v₀ 0 • kerBasis₁ γ + v₀ 1 • kerBasis₂ γ + c • rigidRotVel γ := by
      rw [kerCombo_eq, ← hv₀]; refine Prod.ext (funext fun s ↦ ?_) (funext fun s ↦ ?_)
      · simpa [inner_add_left, in_sl, in_sq, norm_planarCurveNormal (hreg s), in_tn] using
          congrArg (fun z ↦ ⟪z, pN γ s⟫) (hX_eq s)
      · simpa [inner_add_left, in_sl, in_sq, norm_planarCurveTangent (hreg s),
          inner_planarCurveNormal_planarCurveTangent] using
          congrArg (fun z ↦ ⟪z, pT γ s⟫) (hX_eq s)
    rw [hV_eq]; exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [Submodule.mem_span_insert] at hmem; rcases hmem with ⟨a, z, hz, rfl⟩
    rw [Submodule.mem_span_pair] at hz; rcases hz with ⟨b, c, rfl⟩
    rw [← add_assoc, kerCombo_eq]; exact kerCombo_zero hγ hreg _ c

/-- Periodic kernel characterization on a $1$-periodic $C^3$ regular curve $\gamma$. -/
theorem extrinsicToIntrinsic_periodic_eq_zero_iff (hper : Periodic γ 1) {V : PairFn}
    (hV1 : CDiff 2 V.1) (hV2 : CDiff 1 V.2) :
    (Periodic V.1 1 ∧ Periodic V.2 1 ∧ e2i (pK γ) (pSp γ) V = (0, 0)) ↔
      V ∈ Submodule.span ℝ {kerBasis₁ γ, kerBasis₂ γ, rigidRotVel γ} := by
  refine ⟨fun ⟨_, _, hM⟩ ↦ (extrinsicToIntrinsic_eq_zero_iff hγ hreg hV1 hV2).mp hM,
    fun hmem ↦ ?_⟩
  have hM := (extrinsicToIntrinsic_eq_zero_iff hγ hreg hV1 hV2).mpr hmem
  rw [Submodule.mem_span_insert] at hmem; rcases hmem with ⟨a, z, hz, rfl⟩
  rw [Submodule.mem_span_pair] at hz; rcases hz with ⟨b, c, rfl⟩
  exact ⟨fun s ↦ by simp [hper s, periodic_planarCurveNormal hper s,
      periodic_planarCurveTangent hper s],
    fun s ↦ by simp [hper s, periodic_planarCurveNormal hper s,
      periodic_planarCurveTangent hper s], hM⟩
end KernelC3

/-- Linear independence of the rigid-motion kernel basis on a $C^1$ regular curve. -/
theorem linearIndependent_kerBasis {γ : ℝ → E2} (hγ : CDiff 1 γ) (hreg : ∀ s, deriv γ s ≠ 0) :
    LinearIndependent ℝ ![kerBasis₁ γ, kerBasis₂ γ, rigidRotVel γ] := by
  rw [Fintype.linearIndependent_iff]; intro a ha; rw [Fin.sum_univ_three] at ha
  change a 0 • kerBasis₁ γ + a 1 • kerBasis₂ γ + a 2 • rigidRotVel γ = 0 at ha
  rw [kerCombo_eq] at ha; let v₀ : E2 := a 0 • eS 0 1 + a 1 • eS 1 1
  have hX (s : ℝ) : v₀ + a 2 • r90 (γ s) = 0 := by
    have h1 := congrFun (congrArg Prod.fst ha) s; have h2 := congrFun (congrArg Prod.snd ha) s
    dsimp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] at h1 h2
    rw [← planarCurveFrame_decomp (hreg s) (v₀ + a 2 • r90 (γ s))]; dsimp only [v₀]
    rw [real_inner_comm _ (pT γ s), real_inner_comm _ (pN γ s), h2, h1, zero_smul, zero_smul,
      add_zero]
  have hd : HasDerivAt (fun s ↦ v₀ + a 2 • r90 (γ s)) (a 2 • r90 (deriv γ 0)) 0 :=
    ((hasDerivAt_planarOutward90 (hd1 hγ 0)).const_smul (a 2)).const_add v₀
  rw [funext hX] at hd
  have hrot_ne : r90 (deriv γ 0) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_planarOutward90, norm_ne_zero_iff]; exact hreg 0
  have hc : a 2 = 0 :=
    (smul_eq_zero.mp (hd.unique (hasDerivAt_const 0 (0 : E2)))).resolve_right hrot_ne
  have hv₀ : v₀ = 0 := by simpa [hc] using hX 0
  intro i; fin_cases i
  · simpa [v₀] using congrArg (· 0) hv₀
  · simpa [v₀] using congrArg (· 1) hv₀
  · exact hc

/-- The rigid-motion kernel subspace of $\mathcal{M}$ has dimension $3$. -/
theorem finrank_ker_extrinsicToIntrinsic {γ : ℝ → E2} (hγ : CDiff 1 γ)
    (hreg : ∀ s, deriv γ s ≠ 0) :
    Module.finrank ℝ (Submodule.span ℝ {kerBasis₁ γ, kerBasis₂ γ, rigidRotVel γ}) = 3 := by
  have hr : range ![kerBasis₁ γ, kerBasis₂ γ, rigidRotVel γ] =
      {kerBasis₁ γ, kerBasis₂ γ, rigidRotVel γ} := by
    ext x; refine ⟨by rintro ⟨i, rfl⟩; fin_cases i <;> simp, ?_⟩
    rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  rw [← hr, finrank_span_eq_card (linearIndependent_kerBasis hγ hreg), Fintype.card_fin]

/-- Dimension $3$ of the rigid-motion kernel instantiated on `unitPerimeterCircle`. -/
theorem finrank_ker_extrinsicToIntrinsic_unitPerimeterCircle :
    Module.finrank ℝ (Submodule.span ℝ {kerBasis₁ unitPerimeterCircle,
      kerBasis₂ unitPerimeterCircle, rigidRotVel unitPerimeterCircle}) = 3 :=
  finrank_ker_extrinsicToIntrinsic contDiff_unitPerimeterCircle
    isRegularSimpleClosedCurve_unitPerimeterCircle.deriv_ne_zero
end HelmholtzAndKernel

/-! ### 4. Reparameterization invariance, constant speed, and domain variation -/

section Reparameterization
section Comp
variable {γ : ℝ → E2} {m : ℝ → ℝ}

/-- Speed transformation $\tilde g(s) = g(m(s))\,m'(s)$ under a reparameterization $m$. -/
theorem planarCurveSpeed_comp {s : ℝ} (hγ : DiffAt γ (m s)) (hm : DiffAt m s)
    (hm_nonneg : 0 ≤ deriv m s) : pSp (γ ∘ m) s = pSp γ (m s) * deriv m s := by
  rw [planarCurveSpeed_def, planarCurveSpeed_def, (hγ.hasDerivAt.scomp s hm.hasDerivAt).deriv,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hm_nonneg, mul_comm]

/-- Unit tangent invariance $\tilde\tau = \tau \circ m$. -/
theorem planarCurveTangent_comp {s : ℝ} (hγ : DiffAt γ (m s)) (hm : DiffAt m s)
    (hm_pos : 0 < deriv m s) : pT (γ ∘ m) s = pT γ (m s) := by
  rw [planarCurveTangent_def, planarCurveTangent_def, planarCurveSpeed_comp hγ hm hm_pos.le,
    (hγ.hasDerivAt.scomp s hm.hasDerivAt).deriv, smul_smul]
  congr 1; have hm_ne := hm_pos.ne'; field_simp [hm_ne]

/-- Outward unit normal invariance $\tilde n = n \circ m$. -/
theorem planarCurveNormal_comp {s : ℝ} (hγ : DiffAt γ (m s)) (hm : DiffAt m s)
    (hm_pos : 0 < deriv m s) : pN (γ ∘ m) s = pN γ (m s) := by
  rw [planarCurveNormal_def, planarCurveNormal_def, planarCurveTangent_comp hγ hm hm_pos]

/-- Surface gradient invariance $\tilde\nabla_s(f \circ m) = (\nabla_s f) \circ m$. -/
theorem surfaceGrad_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {s : ℝ} (hγ : DiffAt γ (m s)) (hm : DiffAt m s)
    (hm_pos : 0 < deriv m s) (hf : DiffAt f (m s)) :
    sG (pSp (γ ∘ m)) (f ∘ m) s = sG (pSp γ) f (m s) := by
  rw [surfaceGrad_def, surfaceGrad_def, planarCurveSpeed_comp hγ hm hm_pos.le,
    (hf.hasDerivAt.scomp s hm.hasDerivAt).deriv, smul_smul]
  congr 1; have hm_ne := hm_pos.ne'; field_simp [hm_ne]

/-- Laplace–Beltrami invariance $\tilde\Delta_s(f \circ m) = (\Delta_s f) \circ m$. -/
theorem surfaceLaplacian_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hγ : CDiff 2 γ) (hreg : ∀ u, deriv γ u ≠ 0) (hm : CDiff 1 m)
    (hm_pos : ∀ u, 0 < deriv m u) (hf : CDiff 2 f) (s : ℝ) :
    surfaceLaplacian (pSp (γ ∘ m)) (f ∘ m) s = surfaceLaplacian (pSp γ) f (m s) := by
  have hγ_d := hγ.differentiable two_ne_zero; have hm_d := diff1 hm
  have hsg_eq : sG (pSp (γ ∘ m)) (f ∘ m) = (sG (pSp γ) f) ∘ m := funext fun u ↦
    surfaceGrad_comp (hγ_d (m u)) (hm_d u) (hm_pos u) (hf.differentiable two_ne_zero (m u))
  have hsg_cd := contDiff_surfaceGrad (n := 1) (contDiff_planarCurveSpeed (n := 1) hγ hreg)
    (fun u ↦ (sp_ne0 γ u).mpr (hreg u)) hf
  rw [surfaceLaplacian_def, surfaceLaplacian_def, hsg_eq]
  exact surfaceGrad_comp (hγ_d (m s)) (hm_d s) (hm_pos s) (diff1 hsg_cd (m s))

/-- Signed curvature invariance $\tilde\kappa(s) = \kappa(m(s))$ when $m'(s) > 0$. -/
theorem planarCurveCurv_comp {s : ℝ} (hγ : CDiff 2 γ) (hreg : ∀ u, deriv γ u ≠ 0)
    (hm : CDiff 1 m) (hm_pos : 0 < deriv m s) : pK (γ ∘ m) s = pK γ (m s) := by
  have hm_d := diff1 hm; have hγ_d := hγ.differentiable two_ne_zero
  have hev_n : pN (γ ∘ m) =ᶠ[𝓝 s] (pN γ) ∘ m :=
    ((hm.continuous_deriv le_rfl).continuousAt.eventually (Ioi_mem_nhds hm_pos)).mono
      fun u hu ↦ planarCurveNormal_comp (hγ_d (m u)) (hm_d u) hu
  rw [planarCurveCurv_def, planarCurveCurv_def,
    planarCurveSpeed_comp (hγ_d (m s)) (hm_d s) hm_pos.le,
    planarCurveTangent_comp (hγ_d (m s)) (hm_d s) hm_pos, hev_n.deriv_eq,
    ((hd1 (contDiff_planarCurveNormal (n := 1) hγ hreg) (m s)).scomp s (hm_d s).hasDerivAt).deriv,
    in_sl]
  have hg_ne := (sp_ne0 γ (m s)).mpr (hreg (m s)); field_simp [hg_ne, hm_pos.ne']

/-- Image invariance $(\gamma \circ m)([0, 1]) = \gamma([0, 1])$. -/
theorem image_Icc_comp_reparam (hm_cont : Continuous m) (hm_mono : StrictMono m)
    (hm0 : m 0 = 0) (hm1 : m 1 = 1) : (γ ∘ m) '' Icc 0 1 = γ '' Icc 0 1 := by
  rw [image_comp]; congr 1; refine Subset.antisymm ?_ ?_
  · rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩; exact ⟨hm0 ▸ hm_mono.monotone hs0, hm1 ▸ hm_mono.monotone hs1⟩
  · simpa [hm0, hm1] using intermediate_value_Icc zero_le_one hm_cont.continuousOn

/-- Surface integral invariance under an orientation-preserving $C^1$ reparameterization. -/
theorem surfaceIntegral_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hγ : CDiff 1 γ) (hm : CDiff 1 m)
    (hm_pos : ∀ s, 0 < deriv m s) (hm0 : m 0 = 0) (hm1 : m 1 = 1) (hf : Continuous f) :
    sI (pSp (γ ∘ m)) (f ∘ m) = sI (pSp γ) f := by
  let h : ℝ → E := fun u ↦ pSp γ u • f u
  have hh : Continuous h := (hγ.continuous_deriv le_rfl).norm.smul hf
  let H : ℝ → E := fun u ↦ ∫ r in (0 : ℝ)..u, h r
  have hdH (s : ℝ) : HasDerivAt (H ∘ m) (deriv m s • h (m s)) s :=
    (hh.integral_hasStrictDerivAt 0 (m s)).hasDerivAt.scomp s (hd1 hm s)
  rw [surfaceIntegral_def, surfaceIntegral_def, show (fun s ↦ pSp (γ ∘ m) s • (f ∘ m) s) =
      fun s ↦ deriv m s • h (m s) from funext fun s ↦ by
    rw [planarCurveSpeed_comp (diff1 hγ (m s)) (diff1 hm s) (hm_pos s).le]
    simp only [h, comp_apply, smul_smul, mul_comm],
    integral_eq_sub_of_hasDerivAt (fun s _ ↦ hdH s)
      (((hm.continuous_deriv le_rfl).smul (hh.comp hm.continuous)).intervalIntegrable 0 1)]
  simp only [H, h, comp_apply, hm0, hm1, integral_same, sub_zero]
end Comp

/-- Constant-speed reparameterization map $m = \Phi_g^{-1}$. -/
noncomputable def constSpeedReparam (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  invFun (fun u ↦ (curveLength g)⁻¹ * ∫ r in (0 : ℝ)..u, g r) s
lemma constSpeedReparam_def (g : ℝ → ℝ) :
    constSpeedReparam g = invFun (fun u ↦ (curveLength g)⁻¹ * ∫ r in (0 : ℝ)..u, g r) := rfl
@[simp, grind =] lemma constSpeedReparam_apply (g : ℝ → ℝ) (s : ℝ) : constSpeedReparam g s =
    invFun (fun u ↦ (curveLength g)⁻¹ * ∫ r in (0 : ℝ)..u, g r) s := rfl

/-- Existence and uniqueness of the constant-speed reparameterization pair $(m, \tilde g)$. -/
theorem existsUnique_constSpeedReparam {g : ℝ → ℝ} (hg : Continuous g) (hg_per : Periodic g 1)
    (hg_pos : ∀ u, 0 < g u) :
    0 < curveLength g ∧ StrictMono (constSpeedReparam g) ∧
      (∀ s, constSpeedReparam g (s + 1) = constSpeedReparam g s + 1) ∧
      CDiff 1 (constSpeedReparam g) ∧ constSpeedReparam g 0 = 0 ∧ constSpeedReparam g 1 = 1 ∧
      (∀ s, deriv (constSpeedReparam g) s = curveLength g / g (constSpeedReparam g s)) ∧
      ∀ (m : ℝ → ℝ) (g₁ : ℝ), CDiff 1 m → m 0 = 0 → m 1 = 1 →
        (∀ s, deriv m s = g₁ / g (m s)) → m = constSpeedReparam g ∧ g₁ = curveLength g := by
  let L := curveLength g; let m₀ := constSpeedReparam g
  have hL : 0 < L := integral_pos zero_lt_one hg.continuousOn
    (fun r _ ↦ (hg_pos r).le) ⟨0, left_mem_Icc.mpr zero_le_one, hg_pos 0⟩
  let Φ : ℝ → ℝ := fun u ↦ L⁻¹ * ∫ r in (0 : ℝ)..u, g r
  have hsd (u : ℝ) : HasStrictDerivAt Φ (L⁻¹ * g u) u :=
    (hg.integral_hasStrictDerivAt 0 u).const_mul L⁻¹
  have hpos (u : ℝ) : 0 < L⁻¹ * g u := mul_pos (inv_pos.mpr hL) (hg_pos u)
  have hmΦ : StrictMono Φ := strictMono_of_deriv_pos fun u ↦ (hsd u).hasDerivAt.deriv ▸ hpos u
  have hcΦ : Continuous Φ := continuous_iff_continuousAt.mpr fun u ↦ (hsd u).hasDerivAt.continuousAt
  have hΦ1 : Φ 1 = 1 := inv_mul_cancel₀ hL.ne'
  have hadd (u : ℝ) : Φ (u + 1) = Φ u + 1 := by
    have hp := hg_per.intervalIntegral_add_eq_add 0 u (fun a b ↦ hg.intervalIntegrable a b)
    simp only [Φ, L, zero_add] at hp ⊢; rw [hp, mul_add, ← curveLength_def, inv_mul_cancel₀ hL.ne']
  have hsΦ : Surjective Φ := hcΦ.surjective
    ((hg_per.tendsto_atTop_intervalIntegral_of_pos' (hg.intervalIntegrable 0 1) hg_pos
      zero_lt_one).const_mul_atTop (inv_pos.mpr hL))
    ((hg_per.tendsto_atBot_intervalIntegral_of_pos' (hg.intervalIntegrable 0 1) hg_pos
      zero_lt_one).const_mul_atBot (inv_pos.mpr hL))
  have hleft (u : ℝ) : m₀ (Φ u) = u := leftInverse_invFun hmΦ.injective u
  have hright (s : ℝ) : Φ (m₀ s) = s := invFun_eq (hsΦ s)
  have hmm : StrictMono m₀ := fun a b h ↦ by
    by_contra! hle; linarith [hright a ▸ hright b ▸ hmΦ.monotone hle]
  have hm' (s : ℝ) : HasDerivAt m₀ (L / g (m₀ s)) s := by
    have hinv := (hsd (m₀ s)).to_local_left_inverse (hpos (m₀ s)).ne' (evAll hleft)
    rw [hright s] at hinv; refine hinv.hasDerivAt.congr_deriv ?_
    have hg_ne := (hg_pos (m₀ s)).ne'; field_simp [hL.ne', hg_ne]
  have hmd : Differentiable ℝ m₀ := fun s ↦ (hm' s).differentiableAt
  have hmc : CDiff 1 m₀ := contDiff_one_iff_deriv.mpr ⟨hmd, funext (fun s ↦ (hm' s).deriv)
    ▸ continuous_const.div (hg.comp hmd.continuous) fun _ ↦ (hg_pos _).ne'⟩
  refine ⟨hL, hmm, fun s ↦ hmΦ.injective (by rw [hright, hadd, hright]), hmc,
    by simpa [Φ, m₀] using hleft 0, by simpa [hΦ1, m₀] using hleft 1, fun s ↦ (hm' s).deriv, ?_⟩
  intro m g₁ hm_c hm_0 hm_1 hm_ode; let ψ : ℝ → ℝ := fun s ↦ (∫ r in (0 : ℝ)..m s, g r) - g₁ * s
  have hdψ (s : ℝ) : HasDerivAt ψ 0 s := by
    refine (((hg.integral_hasStrictDerivAt 0 (m s)).hasDerivAt.scomp s (hd1 hm_c s)).sub
      (by simpa using (hasDerivAt_id' s).const_mul g₁)).congr_deriv ?_
    rw [smul_eq_mul, hm_ode s]; have hg_ne := (hg_pos (m s)).ne'; field_simp [hg_ne]; ring
  have hψ0 (s : ℝ) : ∫ r in (0 : ℝ)..m s, g r = g₁ * s := by
    have h := is_const_of_deriv_eq_zero (fun r ↦ (hdψ r).differentiableAt)
      (fun r ↦ (hdψ r).deriv) s 0
    simp only [ψ, hm_0, integral_same, mul_zero, sub_zero] at h; exact sub_eq_zero.mp h
  have hg_eq : g₁ = L := by have h1 := hψ0 1; rw [hm_1, mul_one] at h1; exact h1.symm
  exact ⟨funext fun s ↦ hmΦ.injective (by
    rw [hright s]; dsimp only [Φ]; rw [hψ0 s, hg_eq, inv_mul_cancel_left₀ hL.ne']), hg_eq⟩

section DomainVar
variable {γ : ℝ → E2} {m : ℝ → ℝ → ℝ} {m₁ : ℝ → ℝ} {s : ℝ}

private lemma ev_pos_deriv {d : ℝ} (h0 : deriv (m · 0) s = 1)
    (hd : HasDerivAt (fun δ ↦ deriv (m · δ) s) d 0) : ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < deriv (m · δ) s :=
  hd.continuousAt.eventually (Ioi_mem_nhds (by dsimp only; rw [h0]; exact zero_lt_one))

/-- First variation of arclength $g$ under a general one-parameter family $m(\cdot, \delta)$. -/
theorem hasDerivAt_planarCurveSpeed_reparam_general (hγ : CDiff 2 γ) (hreg : ∀ u, deriv γ u ≠ 0)
    (hm_diff : ∀ᶠ δ in 𝓝 (0 : ℝ), DiffAt (m · δ) s) (hm0 : m s 0 = s)
    (hdm0 : deriv (m · 0) s = 1) (hm_δ : HasDerivAt (m s) (m₁ s) 0)
    (hdm_δ : HasDerivAt (fun δ ↦ deriv (m · δ) s) (deriv m₁ s) 0) (hm₁ : DiffAt m₁ s) :
    HasDerivAt (fun δ ↦ pSp (fun u ↦ γ (m u δ)) s)
      (pSp γ s * sG (pSp γ) (fun u ↦ m₁ u * pSp γ u) s) 0 := by
  let g := pSp γ; have hg_d := diff1 (contDiff_planarCurveSpeed (n := 1) hγ hreg) s
  refine ((((hm0 ▸ hg_d).hasDerivAt.scomp 0 hm_δ).mul hdm_δ).congr_of_eventuallyEq
    ((hm_diff.and (ev_pos_deriv hdm0 hdm_δ)).mono fun δ ⟨hd, hp⟩ ↦
      planarCurveSpeed_comp (m := (m · δ)) (hγ.differentiable two_ne_zero (m s δ)) hd
        hp.le)).congr_deriv ?_
  have hg_ne := (sp_ne0 γ s).mpr (hreg s); rw [surfaceGrad_mul hm₁ hg_d g]
  simp only [g, comp_apply, hm0, hdm0, sGr, smul_eq_mul]; field_simp [hg_ne]; ring

/-- First variation of unit tangent $\tau$ under a general family $m(\cdot, \delta)$. -/
theorem hasDerivAt_planarCurveTangent_reparam_general (hγ : CDiff 2 γ) (hreg : ∀ u, deriv γ u ≠ 0)
    (hm_diff : ∀ᶠ δ in 𝓝 (0 : ℝ), DiffAt (m · δ) s) (hm0 : m s 0 = s)
    (hdm0 : deriv (m · 0) s = 1) (hm_δ : HasDerivAt (m s) (m₁ s) 0)
    (hdm_δ : HasDerivAt (fun δ ↦ deriv (m · δ) s) (deriv m₁ s) 0) :
    HasDerivAt (fun δ ↦ pT (fun u ↦ γ (m u δ)) s) (-(pK γ s * m₁ s * pSp γ s) • pN γ s) 0 := by
  refine (((hm0 ▸ hasDerivAt_planarCurveTangent hγ hreg s).scomp 0 hm_δ).congr_of_eventuallyEq
    ((hm_diff.and (ev_pos_deriv hdm0 hdm_δ)).mono fun δ ⟨hd, hp⟩ ↦
      planarCurveTangent_comp (m := (m · δ)) (hγ.differentiable two_ne_zero (m s δ)) hd
        hp)).congr_deriv ?_
  rw [hm0, smul_smul]; congr 1; ring

/-- First variation of signed curvature $\kappa$ under a general family $m(\cdot, \delta)$. -/
theorem hasDerivAt_planarCurveCurv_reparam_general (hγ : CDiff 3 γ) (hreg : ∀ u, deriv γ u ≠ 0)
    (hm_cd : ∀ᶠ δ in 𝓝 (0 : ℝ), CDiff 1 (m · δ)) (hm0 : m s 0 = s)
    (hdm0 : deriv (m · 0) s = 1) (hm_δ : HasDerivAt (m s) (m₁ s) 0)
    (hdm_δ : HasDerivAt (fun δ ↦ deriv (m · δ) s) (deriv m₁ s) 0) :
    HasDerivAt (fun δ ↦ pK (fun u ↦ γ (m u δ)) s) (m₁ s * pSp γ s * sG (pSp γ) (pK γ) s) 0 := by
  have hκ_d := diff1 (contDiff_planarCurveCurv hγ hreg) s
  refine (((hm0 ▸ hκ_d).hasDerivAt.scomp 0 hm_δ).congr_of_eventuallyEq
    ((hm_cd.and (ev_pos_deriv hdm0 hdm_δ)).mono fun δ ⟨hc, hp⟩ ↦
      planarCurveCurv_comp (m := (m · δ)) (le23 hγ) hreg hc hp)).congr_deriv ?_
  have hg_ne := (sp_ne0 γ s).mpr (hreg s); rw [hm0, smul_eq_mul, sGr]; field_simp [hg_ne]

private lemma linReparam (hm₁ : CDiff 1 m₁) (s : ℝ) :
    (∀ᶠ δ in 𝓝 (0 : ℝ), CDiff 1 (fun u ↦ u + δ * m₁ u)) ∧
      deriv (fun u ↦ u + (0 : ℝ) * m₁ u) s = 1 ∧ HasDerivAt (fun δ ↦ s + δ * m₁ s) (m₁ s) 0 ∧
      HasDerivAt (fun δ ↦ deriv (fun u ↦ u + δ * m₁ u) s) (deriv m₁ s) 0 := by
  have hdm (δ : ℝ) : deriv (fun u ↦ u + δ * m₁ u) s = 1 + δ * deriv m₁ s :=
    (((hasDerivAt_id' s).add ((hd1 hm₁ s).const_mul δ)).congr_of_eventuallyEq
      (evAll fun _ ↦ rfl)).deriv
  refine ⟨evAll fun δ ↦ contDiff_id.add (contDiff_const.mul hm₁), by simp,
    by simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (m₁ s)).const_add s, ?_⟩
  rw [funext hdm]; simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (deriv m₁ s)).const_add 1

/-- First variation of arclength $g$ under $\gamma_\delta(s) = \gamma(s + \delta m_1(s))$. -/
theorem hasDerivAt_planarCurveSpeed_reparam
    (hγ : CDiff 2 γ) (hreg : ∀ u, deriv γ u ≠ 0) (hm₁ : CDiff 1 m₁) :
    HasDerivAt (fun δ ↦ pSp (fun u ↦ γ (u + δ * m₁ u)) s)
      (pSp γ s * sG (pSp γ) (fun u ↦ m₁ u * pSp γ u) s) 0 := by
  obtain ⟨hcd, hdm0, hm_δ, hdm_δ⟩ := linReparam hm₁ s
  exact hasDerivAt_planarCurveSpeed_reparam_general (m := fun u δ ↦ u + δ * m₁ u) hγ hreg
    (hcd.mono fun _ h ↦ diff1 h s) (by simp) hdm0 hm_δ hdm_δ (diff1 hm₁ s)

/-- Unit tangent variation under $\gamma_\delta(s) = \gamma(s + \delta m_1(s))$. -/
theorem hasDerivAt_planarCurveTangent_reparam
    (hγ : CDiff 2 γ) (hreg : ∀ u, deriv γ u ≠ 0) (hm₁ : CDiff 1 m₁) :
    HasDerivAt (fun δ ↦ pT (fun u ↦ γ (u + δ * m₁ u)) s)
      (-(pK γ s * m₁ s * pSp γ s) • pN γ s) 0 := by
  obtain ⟨hcd, hdm0, hm_δ, hdm_δ⟩ := linReparam hm₁ s
  exact hasDerivAt_planarCurveTangent_reparam_general (m := fun u δ ↦ u + δ * m₁ u) hγ hreg
    (hcd.mono fun _ h ↦ diff1 h s) (by simp) hdm0 hm_δ hdm_δ

/-- Signed curvature variation under $\gamma_\delta(s) = \gamma(s + \delta m_1(s))$. -/
theorem hasDerivAt_planarCurveCurv_reparam
    (hγ : CDiff 3 γ) (hreg : ∀ u, deriv γ u ≠ 0) (hm₁ : CDiff 1 m₁) :
    HasDerivAt (fun δ ↦ pK (fun u ↦ γ (u + δ * m₁ u)) s)
      (m₁ s * pSp γ s * sG (pSp γ) (pK γ) s) 0 := by
  obtain ⟨hcd, hdm0, hm_δ, hdm_δ⟩ := linReparam hm₁ s
  exact hasDerivAt_planarCurveCurv_reparam_general (m := fun u δ ↦ u + δ * m₁ u) hγ hreg hcd
    (by simp) hdm0 hm_δ hdm_δ

/-- Domain variation $\gamma_\delta(s) = \gamma(s + \delta m_1(s))$ induces
$\mathcal{M}(0, m_1 g)$. -/
theorem reparam_variation_eq_extrinsicToIntrinsic
    (hγ : CDiff 3 γ) (hreg : ∀ u, deriv γ u ≠ 0) (hm₁ : CDiff 1 m₁) :
    (fun s ↦ deriv (fun δ ↦ pK (fun u ↦ γ (u + δ * m₁ u)) s) 0,
     fun s ↦ deriv (fun δ ↦ pSp (fun u ↦ γ (u + δ * m₁ u)) s) 0) =
      e2i (pK γ) (pSp γ) (fun _ ↦ 0, fun s ↦ m₁ s * pSp γ s) := by
  have hlap0 (u : ℝ) : surfaceLaplacian (pSp γ) (fun _ ↦ (0 : ℝ)) u = 0 := by
    rw [surfaceLaplacian_def, funext (surfaceGrad_const _ (0 : ℝ)), surfaceGrad_const]
  refine Prod.ext (funext fun u ↦ ?_) (funext fun u ↦ ?_)
  · dsimp only; rw [(hasDerivAt_planarCurveCurv_reparam hγ hreg hm₁).deriv,
      extrinsicToIntrinsic_fst_apply, surfaceHelmholtz_def, hlap0]; ring
  · dsimp only; rw [(hasDerivAt_planarCurveSpeed_reparam (le23 hγ) hreg hm₁).deriv,
      extrinsicToIntrinsic_snd_apply]; ring
end DomainVar
end Reparameterization

end Papers.arxiv_2501_15342
