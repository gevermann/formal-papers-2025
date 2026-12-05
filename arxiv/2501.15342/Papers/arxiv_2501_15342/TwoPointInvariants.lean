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

public import Papers.arxiv_2501_15342.TwoPointCoarea

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Pointwise Two-Point Level-Set Invariants, Regular Fibers, and Level-Set ODEs

Pointwise all-$r$ rotational and translational fiber-integral vanishing via coordinate-swap
antisymmetry, implicit-function-theorem parameterization and ordinary differential equation of
chord-length level sets near non-tangential intersections, finite $\mathcal{H}^1$ measure and
genuine integrability on regular fibers, and non-vacuous instantiation on `unitPerimeterCircle` for
$r \in (0, 1/\pi)$ in `arXiv:2501.15342v1` (*Quasisteady patterns in interfaces: Folding and
Faceting* by Vinh Nguyen, Keith Promislow, and Brian Wetton), formalized under standard Lean axioms.

Re-exports `Papers.arxiv_2501_15342.TwoPointCoarea` via `public import`.

## Main declarations

- `twoPointRotNumerator_eq_cross`, `twoPointTransNumerator_eq_inner`: Frenet-frame independence and
  antisymmetry of the rotational and translational fiber numerators.
- `setIntegral_twoPointRotFiberIntegrand_hausdorffMeasure_eq_zero`,
  `setIntegral_twoPointRotFiberIntegrand_eq_zero`,
  `setIntegral_twoPointTransFiberIntegrand_hausdorffMeasure_eq_zero`,
  `setIntegral_twoPointTransFiberIntegrand_eq_zero`: pointwise fiber-integral vanishing for every
  $r \in \mathbb{R}$ and $v_0 \in \mathbb{R}^2$ under both $\mu_H^1$ and $\mu_{HE}^1$.
- `exists_hasDerivAt_twoPointLevelSet_param`: local implicit-function-theorem parameterization
  $\tilde s_r(s)$ of $\|d(s, \tilde s_r(s))\| = r$ near non-tangential intersections and its ODE.
- `hausdorffMeasure_twoPointLevelSet_lt_top_of_regular`,
  `integrableOn_twoPointRotFiberIntegrand_of_regular`,
  `integrableOn_twoPointTransFiberIntegrand_of_regular`: finite $\mathcal{H}^1$ measure and genuine
  `IntegrableOn` along every regular chord-length fiber $r > 0$.
- `twoPointCoareaDenom_sq_unitPerimeterCircle`,
  `hausdorffMeasure_twoPointLevelSet_pos_unitPerimeterCircle`,
  `hausdorffMeasure_twoPointLevelSet_lt_top_unitPerimeterCircle`,
  `integrableOn_twoPointRotFiberIntegrand_unitPerimeterCircle`,
  `integrableOn_twoPointTransFiberIntegrand_unitPerimeterCircle`: concrete regular-fiber witnesses
  on `unitPerimeterCircle` for every $r \in (0, 1/\pi)$.

## Source correspondence

Appendix Section 6.3 (`IA.tex:1309-1383`): Lemma 6 (`\ref{l:TP_invar}`, `\eqref{e:Ad-Rot}`,
`\eqref{e:Ad-Trans}`, `IA.tex:1313-1328`) and Remark 2 (`IA.tex:1377-1382`, ODE at line 1380).

## Formalization Notes

See `Papers.arxiv_2501_15342.TwoPointCoarea` regarding the typographic trailing $\mathrm{d}r$ in
`\eqref{e:Ad-Rot}` and `\eqref{e:Ad-Trans}` (`IA.tex:1323-1328`).
-/

@[expose] public section

namespace Papers.arxiv_2501_15342

open EuclideanGeometry Filter Function MeasureTheory Measure Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "CDiff" => ContDiff ℝ
local notation "pSp" => planarCurveSpeed
local notation "pT" => planarCurveTangent
local notation "pN" => planarCurveNormal

private lemma ext_fin2 {u v : E2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i; exacts [h0, h1]

private lemma inner_fin2 (u v : E2) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma norm_sq_fin2 (u : E2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma proj_cont (i : Fin 2) : Continuous (fun p : E2 ↦ p i) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i).continuous

/-! ### 1. Frame-independence identities and pointwise all-`r` fiber vanishing -/

/-- Frenet-frame independence of the rotational numerator: for any regular curve $\gamma$,
$\langle n(s), \gamma(s) \rangle \langle \gamma(\tilde s), \tau(s) \rangle -
\langle n(s), \gamma(\tilde s) \rangle \langle \gamma(s), \tau(s) \rangle =
\gamma(s)_0 \gamma(\tilde s)_1 - \gamma(s)_1 \gamma(\tilde s)_0$. -/
theorem twoPointRotNumerator_eq_cross {γ : ℝ → E2} (hreg : ∀ s, deriv γ s ≠ 0) (s ts : ℝ) :
    ⟪pN γ s, γ s⟫ * ⟪γ ts, pT γ s⟫ - ⟪pN γ s, γ ts⟫ * ⟪γ s, pT γ s⟫ =
      γ s 0 * γ ts 1 - γ s 1 * γ ts 0 := by
  have ht1 : pT γ s 0 ^ 2 + pT γ s 1 ^ 2 = 1 := by
    rw [← norm_sq_fin2, norm_planarCurveTangent (hreg s), one_pow]
  rw [planarCurveNormal_def]
  simp only [inner_fin2, planarOutward90_apply_zero, planarOutward90_apply_one]
  calc (pT γ s 1 * γ s 0 + -pT γ s 0 * γ s 1) * (γ ts 0 * pT γ s 0 + γ ts 1 * pT γ s 1) -
        (pT γ s 1 * γ ts 0 + -pT γ s 0 * γ ts 1) * (γ s 0 * pT γ s 0 + γ s 1 * pT γ s 1)
      = (pT γ s 0 ^ 2 + pT γ s 1 ^ 2) * (γ s 0 * γ ts 1 - γ s 1 * γ ts 0) := by ring
    _ = γ s 0 * γ ts 1 - γ s 1 * γ ts 0 := by rw [ht1, one_mul]

/-- Orthonormal Frenet expansion of the translational numerator: for any regular curve $\gamma$,
$\langle n(s), d \rangle \langle n(s), v_0 \rangle +
\langle \tau(s), d \rangle \langle \tau(s), v_0 \rangle = \langle d, v_0 \rangle$. -/
theorem twoPointTransNumerator_eq_inner {γ : ℝ → E2} (hreg : ∀ s, deriv γ s ≠ 0) (v₀ : E2)
    (s ts : ℝ) :
    ⟪pN γ s, twoPointDisp γ s ts⟫ * ⟪pN γ s, v₀⟫ +
        ⟪pT γ s, twoPointDisp γ s ts⟫ * ⟪pT γ s, v₀⟫ =
      ⟪twoPointDisp γ s ts, v₀⟫ := by
  have hdec := planarOutward90_decomp (norm_planarCurveTangent (hreg s)) (twoPointDisp γ s ts)
  rw [← planarCurveNormal_def] at hdec
  have h := congrArg (fun u : E2 ↦ ⟪u, v₀⟫) hdec
  simp only [inner_add_left, real_inner_smul_left] at h
  linarith

private noncomputable def swapE2 : E2 ≃ₗᵢ[ℝ] E2 where
  toFun p := WithLp.toLp 2 ![p 1, p 0]
  invFun p := WithLp.toLp 2 ![p 1, p 0]
  map_add' _ _ := ext_fin2 rfl rfl
  map_smul' _ _ := ext_fin2 rfl rfl
  left_inv _ := ext_fin2 rfl rfl
  right_inv _ := ext_fin2 rfl rfl
  norm_map' p := by
    change ‖(WithLp.toLp 2 ![p 1, p 0] : E2)‖ = ‖p‖
    have hsq : ‖(WithLp.toLp 2 ![p 1, p 0] : E2)‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [norm_sq_fin2, norm_sq_fin2]
      change p 1 ^ 2 + p 0 ^ 2 = p 0 ^ 2 + p 1 ^ 2; ring
    nlinarith [norm_nonneg (WithLp.toLp 2 ![p 1, p 0] : E2), norm_nonneg p]

@[simp] private lemma swapE2_apply_zero (p : E2) : swapE2 p 0 = p 1 := rfl
@[simp] private lemma swapE2_apply_one (p : E2) : swapE2 p 1 = p 0 := rfl

private lemma preimage_swapE2_paramSquare : swapE2 ⁻¹' paramSquare = paramSquare := by
  ext p; simp [and_comm]

private lemma twoPointDist_swapE2 (γ : ℝ → E2) (p : E2) :
    twoPointDist γ (swapE2 p) = twoPointDist γ p := by
  simp only [twoPointDist_def, swapE2_apply_zero, swapE2_apply_one, twoPointDisp_def, norm_sub_rev]

private lemma preimage_swapE2_twoPointLevelSet (γ : ℝ → E2) (r : ℝ) :
    swapE2 ⁻¹' twoPointLevelSet γ r = twoPointLevelSet γ r := by
  ext p; simp [twoPointDist_swapE2, and_comm]

private lemma twoPointCoareaDenom_swapE2 (γ : ℝ → E2) (p : E2) :
    twoPointCoareaDenom γ (swapE2 p) = twoPointCoareaDenom γ p := by
  simp only [twoPointCoareaDenom_def, swapE2_apply_zero, swapE2_apply_one]
  have hd : twoPointDisp γ (p 1) (p 0) = -twoPointDisp γ (p 0) (p 1) := by
    simp [twoPointDisp_def]
  rw [hd, inner_neg_left, inner_neg_left, neg_sq, neg_sq, add_comm]

private lemma twoPointRotFiberIntegrand_swapE2 {γ : ℝ → E2} (hreg : ∀ s, deriv γ s ≠ 0) (p : E2) :
    twoPointRotFiberIntegrand γ (swapE2 p) = -twoPointRotFiberIntegrand γ p := by
  simp only [twoPointRotFiberIntegrand_def, swapE2_apply_zero, swapE2_apply_one,
    twoPointCoareaDenom_swapE2, twoPointRotNumerator_eq_cross hreg]
  ring

private lemma twoPointTransFiberIntegrand_swapE2 {γ : ℝ → E2} (hreg : ∀ s, deriv γ s ≠ 0)
    (v₀ p : E2) :
    twoPointTransFiberIntegrand γ v₀ (swapE2 p) = -twoPointTransFiberIntegrand γ v₀ p := by
  simp only [twoPointTransFiberIntegrand_def, swapE2_apply_zero, swapE2_apply_one,
    twoPointCoareaDenom_swapE2, twoPointTransNumerator_eq_inner hreg]
  have hd : twoPointDisp γ (p 1) (p 0) = -twoPointDisp γ (p 0) (p 1) := by
    simp [twoPointDisp_def]
  rw [hd, inner_neg_left]; ring

private lemma setIntegral_eq_zero_of_swapE2_neg {S : Set E2} (hS : swapE2 ⁻¹' S = S) {f : E2 → ℝ}
    (hf : ∀ p, f (swapE2 p) = -f p) :
    ∫ p in S, f p ∂μH[1] = 0 := by
  let me : E2 ≃ᵐ E2 := swapE2.toHomeomorph.toMeasurableEquiv
  have hmap : Measure.map me (μH[1] : Measure E2) = μH[1] :=
    swapE2.toIsometryEquiv.map_hausdorffMeasure 1
  have hpre : me ⁻¹' S = S := hS
  have heq : ∫ p in S, f p ∂μH[1] = -∫ p in S, f p ∂μH[1] := by
    calc ∫ p in S, f p ∂μH[1]
      _ = ∫ p in S, f p ∂(Measure.map me μH[1]) := by rw [hmap]
      _ = ∫ p in me ⁻¹' S, f (me p) ∂μH[1] := setIntegral_map_equiv me f S
      _ = -∫ p in S, f p ∂μH[1] := by
          rw [hpre]
          change ∫ p in S, f (swapE2 p) ∂μH[1] = _
          simp_rw [hf, integral_neg]
  linarith

/-- Pointwise rotational level-set vanishing under $\mathcal{H}^1$ for every $r \in \mathbb{R}$. -/
theorem setIntegral_twoPointRotFiberIntegrand_hausdorffMeasure_eq_zero {γ : ℝ → E2}
    (hreg : ∀ s, deriv γ s ≠ 0) (r : ℝ) :
    (∫ p in twoPointLevelSet γ r, twoPointRotFiberIntegrand γ p ∂μH[1]) = 0 :=
  setIntegral_eq_zero_of_swapE2_neg (preimage_swapE2_twoPointLevelSet γ r)
    (twoPointRotFiberIntegrand_swapE2 hreg)

/-- Pointwise rotational level-set vanishing under $\mu_{\mathcal{H}\mathrm{E}}^1$ for every
$r \in \mathbb{R}$. -/
theorem setIntegral_twoPointRotFiberIntegrand_eq_zero {γ : ℝ → E2}
    (hreg : ∀ s, deriv γ s ≠ 0) (r : ℝ) :
    (∫ p in twoPointLevelSet γ r, twoPointRotFiberIntegrand γ p ∂μHE[1]) = 0 := by
  rw [euclideanHausdorffMeasure_one]
  exact setIntegral_twoPointRotFiberIntegrand_hausdorffMeasure_eq_zero hreg r

/-- Pointwise translational level-set vanishing under $\mathcal{H}^1$ for every $r \in \mathbb{R}$
and $v_0 \in \mathbb{R}^2$. -/
theorem setIntegral_twoPointTransFiberIntegrand_hausdorffMeasure_eq_zero {γ : ℝ → E2}
    (hreg : ∀ s, deriv γ s ≠ 0) (v₀ : E2) (r : ℝ) :
    (∫ p in twoPointLevelSet γ r, twoPointTransFiberIntegrand γ v₀ p ∂μH[1]) = 0 :=
  setIntegral_eq_zero_of_swapE2_neg (preimage_swapE2_twoPointLevelSet γ r)
    (twoPointTransFiberIntegrand_swapE2 hreg v₀)

/-- Pointwise translational level-set vanishing under $\mu_{\mathcal{H}\mathrm{E}}^1$ for every
$r \in \mathbb{R}$ and $v_0 \in \mathbb{R}^2$. -/
theorem setIntegral_twoPointTransFiberIntegrand_eq_zero {γ : ℝ → E2}
    (hreg : ∀ s, deriv γ s ≠ 0) (v₀ : E2) (r : ℝ) :
    (∫ p in twoPointLevelSet γ r, twoPointTransFiberIntegrand γ v₀ p ∂μHE[1]) = 0 := by
  rw [euclideanHausdorffMeasure_one]
  exact setIntegral_twoPointTransFiberIntegrand_hausdorffMeasure_eq_zero hreg v₀ r

/-! ### 2. Implicit function theorem level-set parameterization and ODE -/

section LevelSetIFT
variable {γ : ℝ → E2}

private noncomputable def distSqFun (γ : ℝ → E2) (q : E2) : ℝ :=
  ‖twoPointDisp γ (q 0) (q 1)‖ ^ 2

private noncomputable def distSqGradVec (γ : ℝ → E2) (p : E2) : E2 :=
  WithLp.toLp 2 ![2 * ⟪twoPointDisp γ (p 0) (p 1), deriv γ (p 0)⟫,
    -2 * ⟪twoPointDisp γ (p 0) (p 1), deriv γ (p 1)⟫]

private lemma hasStrictFDerivAt_distSqFun (hγ : CDiff 1 γ) (p : E2) :
    HasStrictFDerivAt (distSqFun γ) (innerSL ℝ (distSqGradVec γ p)) p := by
  let pr₀ : E2 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  let pr₁ : E2 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hd_cd : CDiff 1 (fun q : E2 ↦ twoPointDisp γ (q 0) (q 1)) :=
    (hγ.comp pr₀.contDiff).sub (hγ.comp pr₁.contDiff)
  have hsq_cd : CDiff 1 (distSqFun γ) :=
    (contDiff_norm_sq ℝ).of_le le_top |>.comp hd_cd
  have hd0 :=
    ((hγ.differentiable one_ne_zero (pr₀ p)).hasDerivAt.hasFDerivAt).comp p pr₀.hasFDerivAt
  have hd1 :=
    ((hγ.differentiable one_ne_zero (pr₁ p)).hasDerivAt.hasFDerivAt).comp p pr₁.hasFDerivAt
  have hsq_fd :=
    (hasStrictFDerivAt_norm_sq (twoPointDisp γ (p 0) (p 1))).hasFDerivAt.comp p (hd0.sub hd1)
  have hfd : HasFDerivAt (distSqFun γ) (innerSL ℝ (distSqGradVec γ p)) p := by
    refine hsq_fd.congr_fderiv ?_
    ext v
    rw [distSqGradVec, innerSL_apply_apply, inner_fin2]
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.toSpanSingleton_apply,
      pr₀, pr₁, PiLp.proj_apply, innerSL_apply_apply, nsmul_eq_mul,
      inner_sub_right, real_inner_smul_right]
    change 2 * (v 0 * ⟪twoPointDisp γ (p 0) (p 1), deriv γ (p 0)⟫ -
        v 1 * ⟪twoPointDisp γ (p 0) (p 1), deriv γ (p 1)⟫) =
      2 * ⟪twoPointDisp γ (p 0) (p 1), deriv γ (p 0)⟫ * v 0 +
        -2 * ⟪twoPointDisp γ (p 0) (p 1), deriv γ (p 1)⟫ * v 1
    ring
  exact hsq_cd.contDiffAt.hasStrictFDerivAt hfd one_ne_zero

private noncomputable def levelSetIFTData (hγ : CDiff 1 γ) (p : E2)
    (hnt : ⟪twoPointDisp γ (p 0) (p 1), deriv γ (p 1)⟫ ≠ 0) :
    ImplicitFunctionData ℝ E2 ℝ ℝ where
  leftFun := distSqFun γ
  leftDeriv := innerSL ℝ (distSqGradVec γ p)
  rightFun := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  rightDeriv := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  pt := p
  hasStrictFDerivAt_leftFun := hasStrictFDerivAt_distSqFun hγ p
  hasStrictFDerivAt_rightFun := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).hasStrictFDerivAt
  range_leftDeriv := by
    rw [LinearMap.range_eq_top]
    intro c
    let b := -2 * ⟪twoPointDisp γ (p 0) (p 1), deriv γ (p 1)⟫
    have hb : b ≠ 0 := mul_ne_zero (by norm_num) hnt
    refine ⟨WithLp.toLp 2 ![0, c / b], ?_⟩
    change ⟪distSqGradVec γ p, WithLp.toLp 2 ![0, c / b]⟫ = c
    rw [distSqGradVec, inner_fin2]
    change 2 * ⟪twoPointDisp γ (p 0) (p 1), deriv γ (p 0)⟫ * 0 + b * (c / b) = c
    field_simp [hb]; ring
  range_rightDeriv := by
    rw [LinearMap.range_eq_top]
    exact fun c ↦ ⟨WithLp.toLp 2 ![c, 0], rfl⟩
  isCompl_ker := by
    let a := 2 * ⟪twoPointDisp γ (p 0) (p 1), deriv γ (p 0)⟫
    let b := -2 * ⟪twoPointDisp γ (p 0) (p 1), deriv γ (p 1)⟫
    have hb : b ≠ 0 := mul_ne_zero (by norm_num) hnt
    refine IsCompl.of_eq ?_ ?_
    · ext v
      simp only [Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_bot]
      refine ⟨fun ⟨hl, hr⟩ ↦ ?_, fun hv ↦ by simp [hv]⟩
      have hr0 : v 0 = 0 := hr
      have hl' : a * v 0 + b * v 1 = 0 := by
        simpa [distSqGradVec, inner_fin2, a, b] using hl
      rw [hr0, mul_zero, zero_add, mul_eq_zero] at hl'
      exact ext_fin2 hr0 (hl'.resolve_left hb)
    · rw [eq_top_iff]
      intro v _
      let u : E2 := WithLp.toLp 2 ![v 0, -(a / b) * v 0]
      let w : E2 := WithLp.toLp 2 ![0, v 1 + (a / b) * v 0]
      have hu : u ∈ (innerSL ℝ (distSqGradVec γ p)).ker := by
        rw [LinearMap.mem_ker]
        change ⟪distSqGradVec γ p, u⟫ = 0
        rw [distSqGradVec, inner_fin2]
        change a * v 0 + b * (-(a / b) * v 0) = 0
        field_simp [hb]; ring
      have hw : w ∈ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).ker := rfl
      have hsum : u + w = v := ext_fin2 (by change v 0 + 0 = v 0; ring)
        (by change -(a / b) * v 0 + (v 1 + (a / b) * v 0) = v 1; ring)
      exact hsum ▸ Submodule.add_mem_sup hu hw

private lemma hasFDerivAt_levelSetIFTData_implicitFunction (hγ : CDiff 1 γ) (p : E2)
    (hnt : ⟪twoPointDisp γ (p 0) (p 1), deriv γ (p 1)⟫ ≠ 0) :
    HasFDerivAt ((levelSetIFTData hγ p hnt).implicitFunction (distSqFun γ p))
      (ContinuousLinearMap.toSpanSingleton ℝ
        (WithLp.toLp 2 ![1,
          ⟪twoPointDisp γ (p 0) (p 1), deriv γ (p 0)⟫ /
            ⟪twoPointDisp γ (p 0) (p 1), deriv γ (p 1)⟫]))
      (p 0) := by
  let φ := levelSetIFTData hγ p hnt
  let c := ⟪twoPointDisp γ (p 0) (p 1), deriv γ (p 0)⟫ /
    ⟪twoPointDisp γ (p 0) (p 1), deriv γ (p 1)⟫
  let g'inv : ℝ →L[ℝ] E2 := ContinuousLinearMap.toSpanSingleton ℝ (WithLp.toLp 2 ![1, c])
  have hg1 : φ.rightDeriv.comp g'inv = ContinuousLinearMap.id ℝ ℝ := by
    refine ContinuousLinearMap.ext fun t ↦ ?_
    simp only [φ, levelSetIFTData, g'inv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, PiLp.proj_apply, ContinuousLinearMap.id_apply]
    change t * (1 : ℝ) = t; ring
  have hg2 : φ.leftDeriv.comp g'inv = 0 := by
    refine ContinuousLinearMap.ext fun t ↦ ?_
    change φ.leftDeriv (g'inv t) = 0
    simp only [φ, levelSetIFTData, g'inv, ContinuousLinearMap.toSpanSingleton_apply,
      innerSL_apply_apply, real_inner_smul_right]
    rw [distSqGradVec, inner_fin2]
    change t * (2 * ⟪twoPointDisp γ (p 0) (p 1), deriv γ (p 0)⟫ * 1 +
      -2 * ⟪twoPointDisp γ (p 0) (p 1), deriv γ (p 1)⟫ * c) = 0
    dsimp only [c]; field_simp [hnt]; ring
  exact (φ.hasStrictFDerivAt_implicitFunction g'inv hg1 hg2).hasFDerivAt

/-- Local implicit-function-theorem parameterization $\tilde s_r$ of a chord-length level set
$\|\gamma(s) - \gamma(\tilde s_r(s))\| = r$ near any non-tangential point $(s_0, \tilde s_0)$ and
its ordinary differential equation. -/
theorem exists_hasDerivAt_twoPointLevelSet_param (hγ : CDiff 2 γ)
    (hreg : ∀ s, deriv γ s ≠ 0) {r s₀ ts₀ : ℝ} (hr : 0 < r)
    (hdist : ‖twoPointDisp γ s₀ ts₀‖ = r)
    (hnt : ⟪pT γ ts₀, twoPointDisp γ s₀ ts₀⟫ ≠ 0) :
    ∃ U ∈ 𝓝 s₀, ∃ ts_r : ℝ → ℝ, Differentiable ℝ ts_r ∧ ts_r s₀ = ts₀ ∧
      (∀ s ∈ U, ‖twoPointDisp γ s (ts_r s)‖ = r) ∧
      (∀ s ∈ U, ⟪pT γ (ts_r s), twoPointDisp γ s (ts_r s)⟫ ≠ 0) ∧
      ∀ s ∈ U, HasDerivAt ts_r
        ((pSp γ s * ⟪pT γ s, twoPointDisp γ s (ts_r s)⟫) /
          (pSp γ (ts_r s) * ⟪pT γ (ts_r s), twoPointDisp γ s (ts_r s)⟫)) s := by
  have hγ1 : CDiff 1 γ := hγ.of_le one_le_two
  have hγ01 : CDiff (0 + 1) γ := by simpa using hγ1
  let p₀ : E2 := WithLp.toLp 2 ![s₀, ts₀]
  have hp0_0 : p₀ 0 = s₀ := rfl
  have hp0_1 : p₀ 1 = ts₀ := rfl
  have hderiv_nt : ∀ s ts, ⟪pT γ ts, twoPointDisp γ s ts⟫ ≠ 0 →
      ⟪twoPointDisp γ s ts, deriv γ ts⟫ ≠ 0 := fun s ts h ↦ by
    rw [← smul_planarCurveTangent (hreg ts), real_inner_smul_right, real_inner_comm]
    exact mul_ne_zero ((planarCurveSpeed_ne_zero_iff γ ts).mpr (hreg ts)) h
  have hnt₀ : ⟪twoPointDisp γ (p₀ 0) (p₀ 1), deriv γ (p₀ 1)⟫ ≠ 0 := hderiv_nt s₀ ts₀ hnt
  let φ₀ := levelSetIFTData hγ1 p₀ hnt₀
  let e := φ₀.toOpenPartialHomeomorph
  have hleft₀ : φ₀.leftFun p₀ = r ^ 2 := by
    simp [φ₀, levelSetIFTData, distSqFun, hp0_0, hp0_1, hdist]
  have hright₀ : φ₀.rightFun p₀ = s₀ := rfl
  let Φ : ℝ → E2 := φ₀.implicitFunction (r ^ 2)
  have hΦ_apply (s : ℝ) : Φ s = e.symm (r ^ 2, s) := φ₀.implicitFunction_apply
  have hΦ_s0 : Φ s₀ = p₀ := by
    rw [hΦ_apply, ← hleft₀, ← hright₀, ← φ₀.toOpenPartialHomeomorph_apply]
    exact e.left_inv φ₀.pt_mem_toOpenPartialHomeomorph_source
  let V₁ : Set ℝ := {s | (r ^ 2, s) ∈ e.target}
  have hV₁_open : IsOpen V₁ := e.open_target.preimage (continuous_const.prodMk continuous_id)
  have hs0_V₁ : s₀ ∈ V₁ := by
    change (r ^ 2, s₀) ∈ e.target
    rw [← hleft₀, ← hright₀]; exact φ₀.map_pt_mem_toOpenPartialHomeomorph_target
  have hΦ_contOn : ContinuousOn Φ V₁ := by
    rw [funext hΦ_apply]
    exact e.continuousOn_symm.comp (continuous_const.prodMk continuous_id).continuousOn
      fun s (hs : s ∈ V₁) ↦ hs
  have hnt_cont : Continuous (fun q : E2 ↦ ⟪pT γ (q 1), twoPointDisp γ (q 0) (q 1)⟫) :=
    ((contDiff_planarCurveTangent (n := 0) hγ01 hreg).continuous.comp (proj_cont 1)).inner
      ((hγ1.continuous.comp (proj_cont 0)).sub (hγ1.continuous.comp (proj_cont 1)))
  let W : Set E2 := e.source ∩ {q | ⟪pT γ (q 1), twoPointDisp γ (q 0) (q 1)⟫ ≠ 0}
  have hW_open : IsOpen W := e.open_source.inter (isOpen_ne.preimage hnt_cont)
  let U₀ : Set ℝ := V₁ ∩ Φ ⁻¹' W
  have hU₀_open : IsOpen U₀ := hΦ_contOn.isOpen_inter_preimage hV₁_open hW_open
  have hs0_U₀ : s₀ ∈ U₀ := ⟨hs0_V₁, by
    simp only [mem_preimage, hΦ_s0]
    exact ⟨φ₀.pt_mem_toOpenPartialHomeomorph_source, hnt⟩⟩
  let ts_raw : ℝ → ℝ := fun s ↦ Φ s 1
  have hΦ_eq (s : ℝ) (hs : s ∈ U₀) :
      distSqFun γ (Φ s) = r ^ 2 ∧ Φ s 0 = s := by
    have hrinv : φ₀.toOpenPartialHomeomorph (Φ s) = (r ^ 2, s) := by
      rw [hΦ_apply]; exact e.right_inv hs.1
    rw [φ₀.toOpenPartialHomeomorph_apply] at hrinv
    exact ⟨congrArg Prod.fst hrinv, congrArg Prod.snd hrinv⟩
  have hraw_deriv (s₁ : ℝ) (hs₁ : s₁ ∈ U₀) : HasDerivAt ts_raw
      ((pSp γ s₁ * ⟪pT γ s₁, twoPointDisp γ s₁ (ts_raw s₁)⟫) /
        (pSp γ (ts_raw s₁) * ⟪pT γ (ts_raw s₁), twoPointDisp γ s₁ (ts_raw s₁)⟫)) s₁ := by
    let p₁ := Φ s₁
    have hp₁_0 : p₁ 0 = s₁ := (hΦ_eq s₁ hs₁).2
    have hp₁_left : distSqFun γ p₁ = r ^ 2 := (hΦ_eq s₁ hs₁).1
    have hnt₁ : ⟪twoPointDisp γ (p₁ 0) (p₁ 1), deriv γ (p₁ 1)⟫ ≠ 0 :=
      hderiv_nt (p₁ 0) (p₁ 1) hs₁.2.2
    let φ₁ := levelSetIFTData hγ1 p₁ hnt₁
    have hΦ_contAt : ContinuousAt Φ s₁ := hΦ_contOn.continuousAt (hV₁_open.mem_nhds hs₁.1)
    have hev_eq : Φ =ᶠ[𝓝 s₁] φ₁.implicitFunction (distSqFun γ p₁) := by
      have hev1 : ∀ᶠ s in 𝓝 s₁, s ∈ U₀ := hU₀_open.mem_nhds hs₁
      have hev2 : ∀ᶠ s in 𝓝 s₁,
          φ₁.leftFun (Φ s) = φ₁.leftFun p₁ ↔
            φ₁.implicitFunction (φ₁.leftFun p₁) (φ₁.rightFun (Φ s)) = Φ s :=
        hΦ_contAt.eventually φ₁.leftFun_eq_iff_implicitFunction
      filter_upwards [hev1, hev2] with s hs hiff
      have hls : φ₁.leftFun (Φ s) = φ₁.leftFun p₁ := (hΦ_eq s hs).1.trans hp₁_left.symm
      have hrs : φ₁.rightFun (Φ s) = s := (hΦ_eq s hs).2
      have h0 := hiff.mp hls
      rw [hrs] at h0
      exact h0.symm
    have hfd_init := hasFDerivAt_levelSetIFTData_implicitFunction hγ1 p₁ hnt₁
    rw [hp₁_0] at hfd_init
    have hfd_p1 := hfd_init.congr_of_eventuallyEq hev_eq
    let pr₁ : E2 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
    have hcomp := (pr₁.hasFDerivAt.comp s₁ hfd_p1).hasDerivAt
    refine hcomp.congr_deriv ?_
    simp only [pr₁, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul, PiLp.proj_apply]
    have hsp (t : ℝ) : ⟪twoPointDisp γ s₁ (ts_raw s₁), deriv γ t⟫ =
        pSp γ t * ⟪pT γ t, twoPointDisp γ s₁ (ts_raw s₁)⟫ := by
      rw [← smul_planarCurveTangent (hreg t), real_inner_smul_right, real_inner_comm]
    change ⟪twoPointDisp γ s₁ (ts_raw s₁), deriv γ s₁⟫ /
        ⟪twoPointDisp γ s₁ (ts_raw s₁), deriv γ (ts_raw s₁)⟫ = _
    rw [hsp s₁, hsp (ts_raw s₁)]
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU₀_open s₀ hs0_U₀
  let χ : ContDiffBump s₀ := ⟨δ / 3, δ / 2, by linarith, by linarith⟩
  let ts_r : ℝ → ℝ := fun s ↦ ts₀ + χ s * (ts_raw s - ts₀)
  let U : Set ℝ := Metric.ball s₀ (δ / 3)
  have hts_eq_on_U : ∀ s ∈ U, ts_r s = ts_raw s := fun s hs ↦ by
    have h1 : χ s = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hs)
    dsimp only [ts_r]; rw [h1]; ring
  have hts_diff : Differentiable ℝ ts_r := fun s ↦ by
    rcases lt_or_ge (dist s s₀) (2 * δ / 3) with hlt | hge
    · have hs_U₀ : s ∈ U₀ := hball (by rw [Metric.mem_ball]; linarith)
      exact (differentiableAt_const ts₀).add
        (((χ.contDiff (n := 1)).differentiable one_ne_zero s).mul
          ((hraw_deriv s hs_U₀).differentiableAt.sub (differentiableAt_const ts₀)))
    · have hev0 : ts_r =ᶠ[𝓝 s] fun _ ↦ ts₀ := by
        have hopen : IsOpen {x : ℝ | δ / 2 < dist x s₀} :=
          isOpen_lt continuous_const (continuous_id.dist continuous_const)
        filter_upwards [hopen.mem_nhds (by change δ / 2 < dist s s₀; linarith)] with x hx
        have h0 : χ x = 0 := χ.zero_of_le_dist (le_of_lt hx)
        dsimp only [ts_r]; rw [h0]; ring
      exact (differentiableAt_const ts₀).congr_of_eventuallyEq hev0
  refine ⟨U, Metric.ball_mem_nhds s₀ (by linarith), ts_r, hts_diff, ?_, ?_, ?_, ?_⟩
  · rw [hts_eq_on_U s₀ (Metric.mem_ball_self (by linarith))]
    dsimp only [ts_raw]; rw [hΦ_s0]; rfl
  · intro s hs
    have hs_U₀ : s ∈ U₀ := hball (Metric.ball_subset_ball (by linarith) hs)
    obtain ⟨hsq, h0⟩ := hΦ_eq s hs_U₀
    rw [hts_eq_on_U s hs]
    have hsq' : ‖twoPointDisp γ s (ts_raw s)‖ ^ 2 = r ^ 2 := by
      simpa [distSqFun, h0, ts_raw] using hsq
    nlinarith [norm_nonneg (twoPointDisp γ s (ts_raw s)), hr]
  · intro s hs
    have hs_U₀ : s ∈ U₀ := hball (Metric.ball_subset_ball (by linarith) hs)
    have h0 : Φ s 0 = s := (hΦ_eq s hs_U₀).2
    rw [hts_eq_on_U s hs]
    simpa [h0, ts_raw] using hs_U₀.2.2
  · intro s hs
    have hs_U₀ : s ∈ U₀ := hball (Metric.ball_subset_ball (by linarith) hs)
    have hev : ts_r =ᶠ[𝓝 s] ts_raw :=
      Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hs) fun x hx ↦ hts_eq_on_U x hx
    rw [hts_eq_on_U s hs]
    exact (hraw_deriv s hs_U₀).congr_of_eventuallyEq hev

/-! ### 3. Regular-fiber $\mathcal{H}^1$ finiteness and integrability -/

private lemma exists_open_hausdorffMeasure_preimage_lt_top_of_second (hγ : CDiff 1 γ) {r : ℝ}
    {p : E2} (hpr : twoPointDist γ p = r)
    (hnt : ⟪twoPointDisp γ (p 0) (p 1), deriv γ (p 1)⟫ ≠ 0) :
    ∃ V : Set E2, IsOpen V ∧ p ∈ V ∧ μH[1] (V ∩ twoPointDist γ ⁻¹' {r}) < ⊤ := by
  let φ := levelSetIFTData hγ p hnt
  obtain ⟨K, T, hT_nhds, hLipT⟩ :=
    φ.hasStrictFDerivAt_implicitFunction_fderiv.exists_lipschitzOnWith
  obtain ⟨δ, hδ_pos, hB_sub⟩ := Metric.mem_nhds_iff.mp hT_nhds
  let B := Metric.ball (p 0) δ
  have hLipB : LipschitzOnWith K (φ.implicitFunction (distSqFun γ p)) B := hLipT.mono hB_sub
  have hev_iff := φ.leftFun_eq_iff_implicitFunction
  obtain ⟨V₀, hV₀_sub, hV₀_open, hp_V₀⟩ := mem_nhds_iff.mp hev_iff
  let V : Set E2 := V₀ ∩ {q | q 0 ∈ B}
  have hV_open : IsOpen V := hV₀_open.inter (Metric.isOpen_ball.preimage (proj_cont 0))
  have hp_V : p ∈ V := ⟨hp_V₀, Metric.mem_ball_self hδ_pos⟩
  have hsub_img : V ∩ twoPointDist γ ⁻¹' {r} ⊆ φ.implicitFunction (distSqFun γ p) '' B := by
    rintro q ⟨⟨hq_V₀, hq_B⟩, hqr⟩
    have hq_sq : φ.leftFun q = φ.leftFun p := by
      change distSqFun γ q = distSqFun γ p
      have hqr' : twoPointDist γ q = r := hqr
      simp [distSqFun, ← twoPointDist_def, hqr', hpr]
    exact ⟨q 0, hq_B, (hV₀_sub hq_V₀).mp hq_sq⟩
  have hB_meas : μH[1] B < ⊤ := by
    rw [hausdorffMeasure_real, Real.volume_ball]
    exact ENNReal.ofReal_lt_top
  refine ⟨V, hV_open, hp_V, (measure_mono hsub_img).trans_lt ?_⟩
  refine (hLipB.hausdorffMeasure_image_le zero_le_one).trans_lt ?_
  rw [ENNReal.rpow_one]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hB_meas

private lemma isCompact_closure_paramSquare : IsCompact (closure paramSquare) := by
  have hsub : paramSquare ⊆ Metric.closedBall (0 : E2) 2 := fun p hp ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖p‖ ^ 2 ≤ 2 ^ 2 := by
      rw [norm_sq_fin2]; nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
    nlinarith [norm_nonneg p]
  exact (isCompact_closedBall (0 : E2) 2).of_isClosed_subset isClosed_closure
    (closure_minimal hsub Metric.isClosed_closedBall)

/-- Every regular chord-length fiber (on which `twoPointCoareaDenom γ` never vanishes on
$\overline{[0, 1)^2}$) has finite one-dimensional Hausdorff measure $\mathcal{H}^1(\mathrm{E}_r) <
\infty$. -/
theorem hausdorffMeasure_twoPointLevelSet_lt_top_of_regular (hγ : CDiff 1 γ) {r : ℝ}
    (hreg_r : ∀ p ∈ closure paramSquare, twoPointDist γ p = r → twoPointCoareaDenom γ p ≠ 0) :
    μH[1] (twoPointLevelSet γ r) < ⊤ := by
  let K : Set E2 := closure paramSquare ∩ twoPointDist γ ⁻¹' {r}
  have hK_compact : IsCompact K := isCompact_closure_paramSquare.inter_right
    (isClosed_singleton.preimage (continuous_twoPointDist hγ.continuous))
  have hloc : ∀ p ∈ K, ∃ V : Set E2, IsOpen V ∧ p ∈ V ∧ μH[1] (V ∩ twoPointDist γ ⁻¹' {r}) < ⊤ := by
    intro p ⟨hp_cl, hpr⟩
    have hden : twoPointCoareaDenom γ p ≠ 0 := hreg_r p hp_cl hpr
    by_cases hnt1 : ⟪twoPointDisp γ (p 0) (p 1), deriv γ (p 1)⟫ ≠ 0
    · exact exists_open_hausdorffMeasure_preimage_lt_top_of_second hγ hpr hnt1
    · rw [Classical.not_not] at hnt1
      have hnt0 : ⟪twoPointDisp γ (p 0) (p 1), deriv γ (p 0)⟫ ≠ 0 := by
        intro h0
        apply hden
        rw [twoPointCoareaDenom_eq_sqrt_deriv, h0, hnt1]; simp
      have hqr : twoPointDist γ (swapE2 p) = r := (twoPointDist_swapE2 γ p).trans hpr
      have hnt_swap :
          ⟪twoPointDisp γ (swapE2 p 0) (swapE2 p 1), deriv γ (swapE2 p 1)⟫ ≠ 0 := by
        simp only [swapE2_apply_zero, swapE2_apply_one]
        have hd : twoPointDisp γ (p 1) (p 0) = -twoPointDisp γ (p 0) (p 1) := by
          simp [twoPointDisp_def]
        rw [hd, inner_neg_left]; exact neg_ne_zero.mpr hnt0
      obtain ⟨V', hV'_open, hp_V', hV'_lt⟩ :=
        exists_open_hausdorffMeasure_preimage_lt_top_of_second hγ hqr hnt_swap
      refine ⟨swapE2 ⁻¹' V', hV'_open.preimage swapE2.continuous, hp_V', ?_⟩
      have hpre : swapE2 ⁻¹' V' ∩ twoPointDist γ ⁻¹' {r} =
          swapE2.toIsometryEquiv ⁻¹' (V' ∩ twoPointDist γ ⁻¹' {r}) := by
        ext q; simp [twoPointDist_swapE2]
      rw [hpre, swapE2.toIsometryEquiv.hausdorffMeasure_preimage 1]
      exact hV'_lt
  choose V hV_open hV_mem hV_lt using hloc
  obtain ⟨F, hF_sub⟩ := hK_compact.elim_nhds_subcover' V fun p hp ↦
    (hV_open p hp).mem_nhds (hV_mem p hp)
  have hcov : twoPointLevelSet γ r ⊆ ⋃ x ∈ F, (V x.1 x.2 ∩ twoPointDist γ ⁻¹' {r}) := fun q hq ↦ by
    have hqK : q ∈ K := ⟨subset_closure hq.1, hq.2⟩
    obtain ⟨x, hxF, hqV⟩ := mem_iUnion₂.mp (hF_sub hqK)
    exact mem_iUnion₂.mpr ⟨x, hxF, hqV, hq.2⟩
  refine (measure_mono hcov).trans_lt ((measure_biUnion_finset_le F _).trans_lt ?_)
  exact ENNReal.sum_lt_top.mpr fun x _ ↦ hV_lt x.1 x.2

private lemma integrableOn_of_continuous_num_regular (hγ : CDiff 1 γ) {r : ℝ}
    (hreg_r : ∀ p ∈ closure paramSquare, twoPointDist γ p = r → twoPointCoareaDenom γ p ≠ 0)
    {N : E2 → ℝ} (hN : Continuous N) :
    IntegrableOn
      (fun p ↦ (N p / twoPointCoareaDenom γ p) * (pSp γ (p 0) * pSp γ (p 1)))
      (twoPointLevelSet γ r) μH[1] := by
  let f : E2 → ℝ := fun p ↦ (N p / twoPointCoareaDenom γ p) * (pSp γ (p 0) * pSp γ (p 1))
  let K : Set E2 := closure paramSquare ∩ twoPointDist γ ⁻¹' {r}
  have hK_compact : IsCompact K := isCompact_closure_paramSquare.inter_right
    (isClosed_singleton.preimage (continuous_twoPointDist hγ.continuous))
  have hgc : Continuous (pSp γ) := (hγ.continuous_deriv le_rfl).norm
  have hsp_c : Continuous (fun p : E2 ↦ pSp γ (p 0) * pSp γ (p 1)) :=
    (hgc.comp (proj_cont 0)).mul (hgc.comp (proj_cont 1))
  have hf_meas : Measurable f :=
    (hN.measurable.div (continuous_twoPointCoareaDenom hγ).measurable).mul hsp_c.measurable
  have hdiv_cont : ContinuousOn (fun p ↦ N p / twoPointCoareaDenom γ p) K :=
    hN.continuousOn.div (continuous_twoPointCoareaDenom hγ).continuousOn
      fun p hp ↦ hreg_r p hp.1 hp.2
  have hf_contOn : ContinuousOn f K := hdiv_cont.mul hsp_c.continuousOn
  obtain ⟨C, hC⟩ := hK_compact.exists_bound_of_continuousOn hf_contOn
  have : IsFiniteMeasure ((μH[1] : Measure E2).restrict (twoPointLevelSet γ r)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact hausdorffMeasure_twoPointLevelSet_lt_top_of_regular hγ hreg_r⟩
  refine (integrable_const (max C 0)).mono' hf_meas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_twoPointLevelSet hγ.continuous r)] with p hp
  exact (hC p ⟨subset_closure hp.1, hp.2⟩).trans (le_max_left C 0)

/-- Genuine $\mathcal{H}^1$- and $\mu_{\mathcal{H}\mathrm{E}}^1$-integrability of
`twoPointRotFiberIntegrand` on every regular chord-length fiber. -/
theorem integrableOn_twoPointRotFiberIntegrand_of_regular (hγ : CDiff 1 γ)
    (hreg : ∀ s, deriv γ s ≠ 0) {r : ℝ}
    (hreg_r : ∀ p ∈ closure paramSquare, twoPointDist γ p = r → twoPointCoareaDenom γ p ≠ 0) :
    IntegrableOn (twoPointRotFiberIntegrand γ) (twoPointLevelSet γ r) μH[1] ∧
      IntegrableOn (twoPointRotFiberIntegrand γ) (twoPointLevelSet γ r) μHE[1] := by
  have hγ01 : CDiff (0 + 1) γ := by simpa using hγ
  have hTc := (contDiff_planarCurveTangent (n := 0) hγ01 hreg).continuous
  have hNc := (contDiff_planarCurveNormal (n := 0) hγ01 hreg).continuous
  have hN : Continuous (fun p : E2 ↦
      ⟪pN γ (p 0), γ (p 0)⟫ * ⟪γ (p 1), pT γ (p 0)⟫ -
        ⟪pN γ (p 0), γ (p 1)⟫ * ⟪γ (p 0), pT γ (p 0)⟫) :=
    (((hNc.comp (proj_cont 0)).inner (hγ.continuous.comp (proj_cont 0))).mul
      ((hγ.continuous.comp (proj_cont 1)).inner (hTc.comp (proj_cont 0)))).sub
      (((hNc.comp (proj_cont 0)).inner (hγ.continuous.comp (proj_cont 1))).mul
        ((hγ.continuous.comp (proj_cont 0)).inner (hTc.comp (proj_cont 0))))
  have hint := integrableOn_of_continuous_num_regular hγ hreg_r hN
  exact ⟨hint, by rwa [euclideanHausdorffMeasure_one]⟩

/-- Genuine $\mathcal{H}^1$- and $\mu_{\mathcal{H}\mathrm{E}}^1$-integrability of
`twoPointTransFiberIntegrand` on every regular chord-length fiber. -/
theorem integrableOn_twoPointTransFiberIntegrand_of_regular (hγ : CDiff 1 γ)
    (hreg : ∀ s, deriv γ s ≠ 0) (v₀ : E2) {r : ℝ}
    (hreg_r : ∀ p ∈ closure paramSquare, twoPointDist γ p = r → twoPointCoareaDenom γ p ≠ 0) :
    IntegrableOn (twoPointTransFiberIntegrand γ v₀) (twoPointLevelSet γ r) μH[1] ∧
      IntegrableOn (twoPointTransFiberIntegrand γ v₀) (twoPointLevelSet γ r) μHE[1] := by
  have hγ01 : CDiff (0 + 1) γ := by simpa using hγ
  have hTc := (contDiff_planarCurveTangent (n := 0) hγ01 hreg).continuous
  have hNc := (contDiff_planarCurveNormal (n := 0) hγ01 hreg).continuous
  have hd := (hγ.continuous.comp (proj_cont 0)).sub (hγ.continuous.comp (proj_cont 1))
  have hN : Continuous (fun p : E2 ↦
      ⟪pN γ (p 0), twoPointDisp γ (p 0) (p 1)⟫ * ⟪pN γ (p 0), v₀⟫ +
        ⟪pT γ (p 0), twoPointDisp γ (p 0) (p 1)⟫ * ⟪pT γ (p 0), v₀⟫) :=
    (((hNc.comp (proj_cont 0)).inner hd).mul ((hNc.comp (proj_cont 0)).inner continuous_const)).add
      (((hTc.comp (proj_cont 0)).inner hd).mul ((hTc.comp (proj_cont 0)).inner continuous_const))
  have hint := integrableOn_of_continuous_num_regular hγ hreg_r hN
  exact ⟨hint, by rwa [euclideanHausdorffMeasure_one]⟩

end LevelSetIFT

/-! ### 4. Concrete regular-fiber instantiation on `unitPerimeterCircle` -/

/-- Exact polynomial relation between `twoPointCoareaDenom` and `twoPointDist` on
`unitPerimeterCircle`. -/
theorem twoPointCoareaDenom_sq_unitPerimeterCircle (p : E2) :
    twoPointCoareaDenom unitPerimeterCircle p ^ 2 =
      2 * Real.pi ^ 2 * twoPointDist unitPerimeterCircle p ^ 2 *
        ((1 / Real.pi) ^ 2 - twoPointDist unitPerimeterCircle p ^ 2) := by
  have hnonneg :
      0 ≤ pSp unitPerimeterCircle (p 0) ^ 2 *
          ⟪twoPointDisp unitPerimeterCircle (p 0) (p 1), pT unitPerimeterCircle (p 0)⟫ ^ 2 +
        pSp unitPerimeterCircle (p 1) ^ 2 *
          ⟪twoPointDisp unitPerimeterCircle (p 0) (p 1), pT unitPerimeterCircle (p 1)⟫ ^ 2 := by
    positivity
  set c₀ := Real.cos (2 * Real.pi * p 0)
  set s₀ := Real.sin (2 * Real.pi * p 0)
  set c₁ := Real.cos (2 * Real.pi * p 1)
  set s₁ := Real.sin (2 * Real.pi * p 1)
  have h0 : c₀ ^ 2 + s₀ ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * Real.pi * p 0)
  have h1 : c₁ ^ 2 + s₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * Real.pi * p 1)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  let X := (s₀ - s₁) ^ 2 + (c₁ - c₀) ^ 2
  have hd_sq : twoPointDist unitPerimeterCircle p ^ 2 = X / (4 * Real.pi ^ 2) := by
    rw [twoPointDist_def, norm_sq_fin2]
    simp only [twoPointDisp_def, PiLp.sub_apply, unitPerimeterCircle_apply_zero,
      unitPerimeterCircle_apply_one, X, c₀, s₀, c₁, s₁]
    field_simp [hpi]; ring
  have hlhs : twoPointCoareaDenom unitPerimeterCircle p ^ 2 =
      4 * (s₀ * c₁ - c₀ * s₁) ^ 2 / (8 * Real.pi ^ 2) := by
    rw [twoPointCoareaDenom_def, Real.sq_sqrt hnonneg]
    simp only [planarCurveSpeed_unitPerimeterCircle, planarCurveTangent_unitPerimeterCircle,
      twoPointDisp_def, inner_fin2, PiLp.sub_apply, unitPerimeterCircle_apply_zero,
      unitPerimeterCircle_apply_one, angleTangent_apply_zero, angleTangent_apply_one,
      c₀, s₀, c₁, s₁]
    field_simp [hpi]; ring
  have hkey : 4 * (s₀ * c₁ - c₀ * s₁) ^ 2 = X * (4 - X) := by
    dsimp only [X]
    calc 4 * (s₀ * c₁ - c₀ * s₁) ^ 2
        = 4 * ((c₀ ^ 2 + s₀ ^ 2) * (c₁ ^ 2 + s₁ ^ 2) - (c₀ * c₁ + s₀ * s₁) ^ 2) := by ring
      _ = 4 * (1 - (c₀ * c₁ + s₀ * s₁) ^ 2) := by rw [h0, h1, one_mul]
      _ = ((s₀ - s₁) ^ 2 + (c₁ - c₀) ^ 2 + (2 - (c₀ ^ 2 + s₀ ^ 2) - (c₁ ^ 2 + s₁ ^ 2))) *
            (4 - ((s₀ - s₁) ^ 2 + (c₁ - c₀) ^ 2) +
              (c₀ ^ 2 + s₀ ^ 2 - 1) + (c₁ ^ 2 + s₁ ^ 2 - 1)) := by ring
      _ = ((s₀ - s₁) ^ 2 + (c₁ - c₀) ^ 2) * (4 - ((s₀ - s₁) ^ 2 + (c₁ - c₀) ^ 2)) := by
            rw [h0, h1]; ring
  rw [hlhs, hd_sq, hkey]
  field_simp [hpi]; ring

private lemma twoPointCoareaDenom_unitPerimeterCircle_ne_zero {r : ℝ}
    (hr : r ∈ Ioo 0 (1 / Real.pi)) {p : E2} (hpr : twoPointDist unitPerimeterCircle p = r) :
    twoPointCoareaDenom unitPerimeterCircle p ≠ 0 := by
  intro h0
  have hsq := twoPointCoareaDenom_sq_unitPerimeterCircle p
  rw [h0, hpr, zero_pow two_ne_zero] at hsq
  have hpos1 : 0 < 2 * Real.pi ^ 2 * r ^ 2 := by
    have := Real.pi_pos; have := hr.1; positivity
  have hpos2 : 0 < (1 / Real.pi) ^ 2 - r ^ 2 := by
    have hsum : 0 < 1 / Real.pi + r := by linarith [hr.1, hr.2]
    have hdiff : 0 < 1 / Real.pi - r := sub_pos.mpr hr.2
    nlinarith
  nlinarith

/-- Positive one-dimensional Hausdorff measure $0 < \mathcal{H}^1(\mathrm{E}_r)$ of every chord
fiber $r \in (0, 1/\pi)$ on `unitPerimeterCircle`. -/
theorem hausdorffMeasure_twoPointLevelSet_pos_unitPerimeterCircle {r : ℝ}
    (hr : r ∈ Ioo 0 (1 / Real.pi)) :
    0 < μH[1] (twoPointLevelSet unitPerimeterCircle r) := by
  let g : ℝ → ℝ := fun t ↦ twoPointDist unitPerimeterCircle (WithLp.toLp 2 ![0, t])
  have hg_cont : Continuous g :=
    (continuous_twoPointDist (contDiff_unitPerimeterCircle (n := 1)).continuous).comp
      ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
        (continuous_pi fun i ↦ by fin_cases i; exacts [continuous_const, continuous_id]))
  have hg0 : g 0 = 0 := by
    simp [g, twoPointDist_def, twoPointDisp_def]
  have hg_half : g (1 / 2) = 1 / Real.pi := by
    have hsq : g (1 / 2) ^ 2 = (1 / Real.pi) ^ 2 := by
      dsimp only [g]
      rw [twoPointDist_def, norm_sq_fin2]
      have h00 : (WithLp.toLp 2 ![0, (1 / 2 : ℝ)] : E2) 0 = 0 := rfl
      have h01 : (WithLp.toLp 2 ![0, (1 / 2 : ℝ)] : E2) 1 = 1 / 2 := rfl
      rw [h00, h01]
      simp only [twoPointDisp_def, PiLp.sub_apply, unitPerimeterCircle_apply_zero,
        unitPerimeterCircle_apply_one, mul_zero, Real.sin_zero, Real.cos_zero,
        show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.sin_pi, Real.cos_pi]
      field_simp [Real.pi_ne_zero]; ring
    have hnn1 : 0 ≤ g (1 / 2) := twoPointDist_nonneg _ _
    have hnn2 : 0 ≤ 1 / Real.pi := div_nonneg zero_le_one Real.pi_pos.le
    nlinarith
  have hr_mem : r ∈ Icc (g 0) (g (1 / 2)) := by rw [hg0, hg_half]; exact ⟨hr.1.le, hr.2.le⟩
  obtain ⟨t₀, ht₀_Icc, ht₀_eq⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hg_cont.continuousOn hr_mem
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_Icc.1 fun h ↦ hr.1.ne' (by rw [← ht₀_eq, ← h, hg0])
  have ht₀_lt : t₀ < 1 / 2 :=
    lt_of_le_of_ne ht₀_Icc.2 fun h ↦ hr.2.ne (by rw [← ht₀_eq, h, hg_half])
  let ψ : ℝ → E2 := fun s ↦ WithLp.toLp 2 ![s, s + t₀]
  have hshift (s : ℝ) : twoPointDist unitPerimeterCircle (ψ s) = g t₀ := by
    have hsq : twoPointDist unitPerimeterCircle (ψ s) ^ 2 = g t₀ ^ 2 := by
      simp only [ψ, g, twoPointDist_def, norm_sq_fin2, twoPointDisp_def, PiLp.sub_apply]
      change (unitPerimeterCircle s 0 - unitPerimeterCircle (s + t₀) 0) ^ 2 +
          (unitPerimeterCircle s 1 - unitPerimeterCircle (s + t₀) 1) ^ 2 =
        (unitPerimeterCircle 0 0 - unitPerimeterCircle t₀ 0) ^ 2 +
          (unitPerimeterCircle 0 1 - unitPerimeterCircle t₀ 1) ^ 2
      simp only [unitPerimeterCircle_apply_zero, unitPerimeterCircle_apply_one, mul_zero,
        Real.sin_zero, Real.cos_zero, mul_add, Real.sin_add, Real.cos_add]
      set cs := Real.cos (2 * Real.pi * s)
      set ss := Real.sin (2 * Real.pi * s)
      set ct := Real.cos (2 * Real.pi * t₀)
      set st := Real.sin (2 * Real.pi * t₀)
      have hcs : cs ^ 2 + ss ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * Real.pi * s)
      have hnum : (ss - (ss * ct + cs * st)) ^ 2 + (-cs - -(cs * ct - ss * st)) ^ 2 =
          (0 - st) ^ 2 + (-1 - -ct) ^ 2 := by
        calc (ss - (ss * ct + cs * st)) ^ 2 + (-cs - -(cs * ct - ss * st)) ^ 2
            = (cs ^ 2 + ss ^ 2) * ((0 - st) ^ 2 + (-1 - -ct) ^ 2) := by ring
          _ = (0 - st) ^ 2 + (-1 - -ct) ^ 2 := by rw [hcs, one_mul]
      calc ((2 * Real.pi)⁻¹ * ss -
              ((2 * Real.pi)⁻¹ * (ss * ct) + (2 * Real.pi)⁻¹ * (cs * st))) ^ 2 +
            (-(2 * Real.pi)⁻¹ * cs - -(2 * Real.pi)⁻¹ * (cs * ct - ss * st)) ^ 2
          = (2 * Real.pi)⁻¹ ^ 2 *
              ((ss - (ss * ct + cs * st)) ^ 2 + (-cs - -(cs * ct - ss * st)) ^ 2) := by ring
        _ = (2 * Real.pi)⁻¹ ^ 2 * ((0 - st) ^ 2 + (-1 - -ct) ^ 2) := by rw [hnum]
        _ = (0 - (2 * Real.pi)⁻¹ * st) ^ 2 +
              (-(2 * Real.pi)⁻¹ * 1 - -(2 * Real.pi)⁻¹ * ct) ^ 2 := by ring
    nlinarith [twoPointDist_nonneg unitPerimeterCircle (ψ s),
      twoPointDist_nonneg unitPerimeterCircle (WithLp.toLp 2 ![0, t₀])]
  have himg_sub : ψ '' Ico (0 : ℝ) (1 / 2) ⊆ twoPointLevelSet unitPerimeterCircle r := by
    rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
    have hψ0 : (ψ s) 0 = s := rfl
    have hψ1 : (ψ s) 1 = s + t₀ := rfl
    refine ⟨?_, by rw [hshift s, ht₀_eq]⟩
    rw [mem_paramSquare, hψ0, hψ1]
    exact ⟨⟨hs0, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let pr₀ : E2 → ℝ := fun p ↦ p 0
  have hpr_img : pr₀ '' (ψ '' Ico (0 : ℝ) (1 / 2)) = Ico (0 : ℝ) (1 / 2) := by
    ext s; simp only [mem_image, mem_Ico]
    refine ⟨?_, fun hs ↦ ⟨ψ s, ⟨s, hs, rfl⟩, rfl⟩⟩
    rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact hu
  have hLip : LipschitzWith 1 pr₀ := LipschitzWith.of_dist_le_mul fun p q ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hsq : ‖pr₀ p - pr₀ q‖ ^ 2 ≤ ‖p - q‖ ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs, norm_sq_fin2, PiLp.sub_apply, PiLp.sub_apply]
      nlinarith [sq_nonneg (p 1 - q 1)]
    nlinarith [norm_nonneg (pr₀ p - pr₀ q), norm_nonneg (p - q)]
  have hhalf_pos : (0 : ℝ≥0∞) < μH[1] (Ico (0 : ℝ) (1 / 2)) := by
    rw [hausdorffMeasure_real, Real.volume_Ico]; norm_num
  refine hhalf_pos.trans_le ?_
  calc μH[1] (Ico (0 : ℝ) (1 / 2))
      = μH[1] (pr₀ '' (ψ '' Ico (0 : ℝ) (1 / 2))) := by rw [hpr_img]
    _ ≤ (1 : ℝ≥0∞) ^ (1 : ℝ) * μH[1] (ψ '' Ico (0 : ℝ) (1 / 2)) :=
        hLip.hausdorffMeasure_image_le zero_le_one _
    _ ≤ μH[1] (twoPointLevelSet unitPerimeterCircle r) := by
        rw [ENNReal.one_rpow, one_mul]
        exact measure_mono himg_sub

/-- Finite one-dimensional Hausdorff measure $\mathcal{H}^1(\mathrm{E}_r) < \infty$ of every chord
fiber $r \in (0, 1/\pi)$ on `unitPerimeterCircle`. -/
theorem hausdorffMeasure_twoPointLevelSet_lt_top_unitPerimeterCircle {r : ℝ}
    (hr : r ∈ Ioo 0 (1 / Real.pi)) :
    μH[1] (twoPointLevelSet unitPerimeterCircle r) < ⊤ :=
  hausdorffMeasure_twoPointLevelSet_lt_top_of_regular contDiff_unitPerimeterCircle
    fun _ _ hpr ↦ twoPointCoareaDenom_unitPerimeterCircle_ne_zero hr hpr

/-- Genuine $\mathcal{H}^1$- and $\mu_{\mathcal{H}\mathrm{E}}^1$-integrability of
`twoPointRotFiberIntegrand` on `unitPerimeterCircle` for every $r \in (0, 1/\pi)$. -/
theorem integrableOn_twoPointRotFiberIntegrand_unitPerimeterCircle {r : ℝ}
    (hr : r ∈ Ioo 0 (1 / Real.pi)) :
    IntegrableOn (twoPointRotFiberIntegrand unitPerimeterCircle)
        (twoPointLevelSet unitPerimeterCircle r) μH[1] ∧
      IntegrableOn (twoPointRotFiberIntegrand unitPerimeterCircle)
        (twoPointLevelSet unitPerimeterCircle r) μHE[1] :=
  integrableOn_twoPointRotFiberIntegrand_of_regular contDiff_unitPerimeterCircle
    isRegularSimpleClosedCurve_unitPerimeterCircle.deriv_ne_zero
    fun _ _ hpr ↦ twoPointCoareaDenom_unitPerimeterCircle_ne_zero hr hpr

/-- Genuine $\mathcal{H}^1$- and $\mu_{\mathcal{H}\mathrm{E}}^1$-integrability of
`twoPointTransFiberIntegrand` on `unitPerimeterCircle` for every $v_0 \in \mathbb{R}^2$ and
$r \in (0, 1/\pi)$. -/
theorem integrableOn_twoPointTransFiberIntegrand_unitPerimeterCircle (v₀ : E2) {r : ℝ}
    (hr : r ∈ Ioo 0 (1 / Real.pi)) :
    IntegrableOn (twoPointTransFiberIntegrand unitPerimeterCircle v₀)
        (twoPointLevelSet unitPerimeterCircle r) μH[1] ∧
      IntegrableOn (twoPointTransFiberIntegrand unitPerimeterCircle v₀)
        (twoPointLevelSet unitPerimeterCircle r) μHE[1] :=
  integrableOn_twoPointTransFiberIntegrand_of_regular contDiff_unitPerimeterCircle
    isRegularSimpleClosedCurve_unitPerimeterCircle.deriv_ne_zero v₀
    fun _ _ hpr ↦ twoPointCoareaDenom_unitPerimeterCircle_ne_zero hr hpr

end Papers.arxiv_2501_15342
