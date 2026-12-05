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
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Metric Variations of Surface Diffusion and First Variation of Local Intrinsic Energy

Metric and curvature variations of iterated surface gradients and the first intrinsic variation of
second-order local geometric energies for closed planar curves in `arXiv:2501.15342v1`
(*Quasisteady patterns in interfaces: Folding and Faceting* by Vinh Nguyen, Keith Promislow, and
Brian Wetton), formalized under standard Lean axioms.

## Main declarations

- `densityUncurry3`, `densityUncurry2`, `densityPartial`, `densityPartial₂`,
  `densityPartial₂_comm`: partial derivatives of energy densities and symmetry of second partials.
- `localIntrinsicEnergy`: second-order local intrinsic energy
  $\mathcal{E}(\kappa, g) = \int_{\mathbb{S}} F(\Delta_s \kappa, \nabla_s \kappa, \kappa)\,
  \mathrm{d}\sigma$.
- `surfaceLaplacianVar₁`, `surfaceLaplacianVar₂`, `paperSurfaceLaplacianVar₂`,
  `hasDerivAt_surfaceLaplacian_quadPerturb`, `hasDerivAt_deriv_surfaceLaplacian_quadPerturb`,
  `deriv_deriv_surfaceLaplacian_ne_paperSurfaceLaplacianVar₂`: variations of $\Delta_s^\delta$.
- `curvGradIter`, `curvGradVar₁`, `curvGradVar₂`, `hasDerivAt_curvGradIter_quadPerturb`,
  `hasDerivAt_deriv_curvGradIter_quadPerturb`: variations $H_{k1}, H_{k2}$ of $(\nabla_s)^k \kappa$.
- `localIntrinsicGrad`, `localFirstVarRaw_eq_surfacePairInner`,
  `hasDerivAt_localIntrinsicEnergy_family_raw`, `hasDerivAt_localIntrinsicEnergy_raw`,
  `hasDerivAt_localIntrinsicEnergy`: intrinsic gradient $\nabla_{\mathrm{I}} \mathcal{E}$ and first
  variation.

## Source correspondence & errata

Section 3.3 (`IA.tex:543-601`: `\eqref{e:Del_exp2}`, `\eqref{e:SD_exp}`, `\eqref{e:first-var_0}`,
`\eqref{e:first_var}`). In `arXiv:2501.15342v1` (`IA.tex:553-554`), the displayed formula for
$\Delta_{s,2}(\tilde g)$ omits a factor of $2$ on
$\frac{\tilde g}{g}\nabla_s(\frac{\tilde g}{g}\nabla_s\bullet)$, proven on `unitPerimeterCircle` in
`deriv_deriv_surfaceLaplacian_ne_paperSurfaceLaplacianVar₂`.
-/

@[expose] public section

namespace Papers.arxiv_2501_15342

open EuclideanGeometry Filter Function MeasureTheory Set
open scoped ContDiff RealInnerProductSpace Topology

local notation "PairFn" => (ℝ → ℝ) × (ℝ → ℝ)

/-- Uncurried form of a three-variable energy density $F(q, p, \kappa)$. -/
abbrev densityUncurry3 (F : ℝ → ℝ → ℝ → ℝ) (x : ℝ × ℝ × ℝ) : ℝ := F x.1 x.2.1 x.2.2
/-- Uncurried form of a two-variable first-order energy density $f(p, \kappa)$. -/
abbrev densityUncurry2 (f : ℝ → ℝ → ℝ) (x : ℝ × ℝ) : ℝ := f x.1 x.2

/-! ### Internal calculus helpers and surface operator regularity -/

private def basisVec3 : Fin 3 → ℝ × ℝ × ℝ | 0 => (0, 0, 1) | 1 => (0, 1, 0) | 2 => (1, 0, 0)
private lemma hasDerivAt_quadPoly (a b c t : ℝ) :
    HasDerivAt (fun τ ↦ a + τ * b + τ ^ 2 / 2 * c) (b + t * c) t :=
  (((hasDerivAt_const t a).add ((hasDerivAt_id' t).mul_const b)).add
    ((((hasDerivAt_id' t).pow 2).div_const 2).mul_const c)).congr_deriv (by ring)
private lemma hasDerivAt_lin (a b t : ℝ) : HasDerivAt (fun τ ↦ a + τ * b) b t :=
  ((hasDerivAt_const t a).add ((hasDerivAt_id' t).mul_const b)).congr_deriv (by ring)
private lemma hasDerivAt_fst_of_hasFDerivAt {Φ : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {t s : ℝ}
    (h : HasFDerivAt (Function.uncurry Φ) L (t, s)) :
    HasDerivAt (fun τ ↦ Φ τ s) (L (1, 0)) t := by
  simpa [Function.comp_def] using
    h.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t s))
private lemma hasDerivAt_snd_of_hasFDerivAt {Φ : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {t s : ℝ}
    (h : HasFDerivAt (Function.uncurry Φ) L (t, s)) :
    HasDerivAt (fun u ↦ Φ t u) (L (0, 1)) s := by
  simpa [Function.comp_def] using
    h.comp_hasDerivAt s ((hasDerivAt_const s t).prodMk (hasDerivAt_id' s))

/-- The surface Laplacian of a constant function vanishes identically. -/
@[simp] lemma surfaceLaplacian_const (g : ℝ → ℝ) (c s : ℝ) :
    surfaceLaplacian g (fun _ ↦ c) s = 0 := by
  rw [surfaceLaplacian_def, funext (surfaceGrad_const g c), surfaceGrad_const]

private lemma contDiff_n_add_le {n a b : WithTop ℕ∞} (h : a ≤ b) : n + a ≤ n + b :=
  add_le_add_right h n

/-- Monotone-order `ContDiff` regularity for `surfaceGrad`. -/
lemma contDiff_surfaceGrad_of {n m₁ m₂ : WithTop ℕ∞} {g f : ℝ → ℝ}
    (hg : ContDiff ℝ m₁ g) (hm₁ : n ≤ m₁) (hg_ne : ∀ s, g s ≠ 0)
    (hf : ContDiff ℝ m₂ f) (hm₂ : n + 1 ≤ m₂) : ContDiff ℝ n (surfaceGrad g f) :=
  contDiff_surfaceGrad (hg.of_le hm₁) hg_ne (hf.of_le hm₂)
/-- Monotone-order `ContDiff` regularity for `surfaceLaplacian`. -/
lemma contDiff_surfaceLaplacian_of {n m₁ m₂ : WithTop ℕ∞} {g f : ℝ → ℝ}
    (hg : ContDiff ℝ m₁ g) (hm₁ : n + 1 ≤ m₁) (hg_ne : ∀ s, g s ≠ 0)
    (hf : ContDiff ℝ m₂ f) (hm₂ : n + 2 ≤ m₂) : ContDiff ℝ n (surfaceLaplacian g f) :=
  contDiff_surfaceLaplacian (hg.of_le hm₁) hg_ne (hf.of_le hm₂)

private lemma exists_nhds_time_ne_zero {g : ℝ → ℝ → ℝ} (hg : Continuous (Function.uncurry g))
    (t₀ : ℝ) (hg_ne : ∀ s, g s t₀ ≠ 0) :
    ∃ ε > 0, ∀ t ∈ Icc (t₀ - ε) (t₀ + ε), ∀ s ∈ Icc (-1 : ℝ) 2, g s t ≠ 0 := by
  have hK : IsCompact (Icc (-1 : ℝ) 2) := isCompact_Icc
  obtain ⟨s₀, -, hs₀⟩ := hK.exists_isMinOn ⟨0, by norm_num⟩
    ((hg.comp (continuous_id.prodMk continuous_const)).abs).continuousOn
  have hm : 0 < |g s₀ t₀| := abs_pos.mpr (hg_ne s₀)
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp
    ((hK.prod isCompact_Icc).uniformContinuousOn_of_continuous hg.continuousOn)
    (|g s₀ t₀| / 2) (half_pos hm)
  refine ⟨min 1 (δ / 2), lt_min zero_lt_one (half_pos hδ), fun t ht s hs hzero ↦ ?_⟩
  have ht1 : t ∈ Icc (t₀ - 1) (t₀ + 1) :=
    ⟨by linarith [ht.1, min_le_left 1 (δ / 2)], by linarith [ht.2, min_le_left 1 (δ / 2)]⟩
  have hd : dist (s, t) (s, t₀) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
    have : |t - t₀| ≤ min 1 (δ / 2) := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    linarith [this.trans (min_le_right 1 (δ / 2))]
  have hlt : |g s t - g s t₀| < |g s₀ t₀| / 2 := by
    simpa [Real.dist_eq] using hdist (s, t) ⟨hs, ht1⟩ (s, t₀) ⟨hs, by linarith, by linarith⟩ hd
  have hgs : |g s₀ t₀| ≤ |g s t₀| := hs₀ hs
  rw [hzero, zero_sub, abs_neg] at hlt; linarith

private lemma hasDerivAt_integral_of_contDiffOn {Φ : ℝ → ℝ → ℝ} {t₀ ε : ℝ} (hε : 0 < ε)
    (hΦ : ContDiffOn ℝ 1 (Function.uncurry Φ) (Ioo (t₀ - ε) (t₀ + ε) ×ˢ Ioo (-1 : ℝ) 2)) :
    HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..1, Φ t s)
      (∫ s in (0 : ℝ)..1, deriv (fun τ ↦ Φ τ s) t₀) t₀ := by
  let U := Ioo (t₀ - ε) (t₀ + ε) ×ˢ Ioo (-1 : ℝ) 2
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  let u := Icc (t₀ - ε / 2) (t₀ + ε / 2)
  have hu : u ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
  have ht₀ : t₀ ∈ u := ⟨by linarith, by linarith⟩
  have hsub : u ×ˢ Icc (0 : ℝ) 1 ⊆ U := fun x hx ↦
    ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩
  let Φ' := fun t s ↦ fderiv ℝ (Function.uncurry Φ) (t, s) (1, 0)
  have hΦ'c : ContinuousOn (Function.uncurry Φ') (u ×ˢ Icc 0 1) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
      ((hΦ.continuousOn_fderiv_of_isOpen hU le_rfl).mono hsub)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hΦ'c
  have hΦ_int (t : ℝ) (ht : t ∈ u) : IntervalIntegrable (Φ t) volume 0 1 :=
    ((hΦ.continuousOn.mono hsub).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs ↦ ⟨ht, by simpa [uIcc_of_le zero_le_one] using hs⟩)).intervalIntegrable
  have hΦ'_int : IntervalIntegrable (Φ' t₀) volume 0 1 :=
    (hΦ'c.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs ↦ ⟨ht₀, by simpa [uIcc_of_le zero_le_one] using hs⟩)).intervalIntegrable
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ u) :
      HasDerivAt (fun τ ↦ Φ τ s) (Φ' t s) t := hasDerivAt_fst_of_hasFDerivAt
    ((hΦ.differentiableOn one_ne_zero (t, s) (hsub ⟨ht, hs⟩)).differentiableAt
      (hU.mem_nhds (hsub ⟨ht, hs⟩))).hasFDerivAt
  refine ((intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ B)
    hu (Eventually.mono hu fun t ht ↦ (intervalIntegrable_iff.mp (hΦ_int t ht)).1)
    (hΦ_int t₀ ht₀) (intervalIntegrable_iff.mp hΦ'_int).1
    (Eventually.of_forall fun s hs t ht ↦ hB (t, s)
      ⟨ht, Ioc_subset_Icc_self (by simpa [uIoc_of_le zero_le_one] using hs)⟩)
    intervalIntegrable_const (Eventually.of_forall fun s hs t ht ↦ hd s
      (Ioc_subset_Icc_self (by simpa [uIoc_of_le zero_le_one] using hs)) t ht)).2).congr_deriv
    (intervalIntegral.integral_congr fun s hs ↦
      (hd s (by simpa [uIcc_of_le zero_le_one] using hs) t₀ ht₀).deriv.symm)

private lemma hasDerivAt_deriv_integral_of_contDiffOn {Φ : ℝ → ℝ → ℝ} {t₀ ε : ℝ} (hε : 0 < ε)
    (hΦ : ContDiffOn ℝ 2 (Function.uncurry Φ) (Ioo (t₀ - ε) (t₀ + ε) ×ˢ Ioo (-1 : ℝ) 2)) :
    HasDerivAt (fun t ↦ deriv (fun τ ↦ ∫ s in (0 : ℝ)..1, Φ τ s) t)
      (∫ s in (0 : ℝ)..1, deriv (fun t ↦ deriv (fun τ ↦ Φ τ s) t) t₀) t₀ := by
  let U := Ioo (t₀ - ε) (t₀ + ε) ×ˢ Ioo (-1 : ℝ) 2
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  let Φ' := fun t s ↦ fderiv ℝ (Function.uncurry Φ) (t, s) (1, 0)
  have hΦ'cd : ContDiffOn ℝ 1 (Function.uncurry Φ') U :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn
      (hΦ.fderiv_of_isOpen hU (by norm_num))
  have hd_eq (t : ℝ) (ht : t ∈ Ioo (t₀ - ε) (t₀ + ε)) (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 2) :
      deriv (fun τ ↦ Φ τ s) t = Φ' t s := (hasDerivAt_fst_of_hasFDerivAt
    ((hΦ.differentiableOn (by norm_num) (t, s) ⟨ht, hs⟩).differentiableAt
      (hU.mem_nhds ⟨ht, hs⟩)).hasFDerivAt).deriv
  have heq : (fun t ↦ deriv (fun τ ↦ ∫ s in (0 : ℝ)..1, Φ τ s) t) =ᶠ[𝓝 t₀]
      fun t ↦ ∫ s in (0 : ℝ)..1, Φ' t s := by
    filter_upwards [Ioo_mem_nhds (show t₀ - ε / 2 < t₀ by linarith)
      (show t₀ < t₀ + ε / 2 by linarith)] with t ht
    rw [(hasDerivAt_integral_of_contDiffOn (half_pos hε) ((hΦ.of_le (by norm_num)).mono
      fun x hx ↦ ⟨⟨by linarith [hx.1.1, ht.1], by linarith [hx.1.2, ht.2]⟩, hx.2⟩)).deriv]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have h01 : s ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using hs
    exact hd_eq t ⟨by linarith [ht.1], by linarith [ht.2]⟩ s
      ⟨by linarith [h01.1], by linarith [h01.2]⟩
  refine ((hasDerivAt_integral_of_contDiffOn hε hΦ'cd).congr_deriv ?_).congr_of_eventuallyEq heq
  refine intervalIntegral.integral_congr fun s hs ↦ EventuallyEq.deriv_eq ?_
  have h01 : s ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using hs
  filter_upwards [Ioo_mem_nhds (show t₀ - ε < t₀ by linarith) (show t₀ < t₀ + ε by linarith)]
    with t ht
  exact (hd_eq t ht s ⟨by linarith [h01.1], by linarith [h01.2]⟩).symm

/-- Coordinate derivative expansion of `surfaceLaplacian` for scalar functions. -/
lemma surfaceLaplacian_apply_deriv {h f : ℝ → ℝ} {s : ℝ} (hh : DifferentiableAt ℝ h s)
    (hh_ne : h s ≠ 0) (hf1 : DifferentiableAt ℝ (deriv f) s) :
    surfaceLaplacian h f s = (deriv (deriv f) s * h s - deriv f s * deriv h s) / h s ^ 3 := by
  have hd := (hf1.hasDerivAt.div hh.hasDerivAt hh_ne).deriv
  rw [surfaceLaplacian_def, surfaceGrad_real_apply, funext (surfaceGrad_real_apply h f),
    show (fun x ↦ deriv f x / h x) = deriv f / h from rfl, hd]
  field_simp [hh_ne]

private lemma contDiff_partial_fst {n m : WithTop ℕ∞} {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ m (Function.uncurry f)) (hm : n + 1 ≤ m) :
    ContDiff ℝ n (fun x : ℝ × ℝ ↦ deriv (fun u ↦ f u x.2) x.1) := by
  have hf' := hf.of_le hm
  have heq : (fun x : ℝ × ℝ ↦ deriv (fun u ↦ f u x.2) x.1) = fun x ↦
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))) (fderiv ℝ (Function.uncurry f) x) :=
    funext fun ⟨s, t⟩ ↦
      (hasDerivAt_fst_of_hasFDerivAt (hf'.differentiable (by simp) (s, t)).hasFDerivAt).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp (hf'.fderiv_right le_rfl)
private lemma contDiff_partial_snd {n m : WithTop ℕ∞} {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ m (Function.uncurry f)) (hm : n + 1 ≤ m) :
    ContDiff ℝ n (fun x : ℝ × ℝ ↦ deriv (fun τ ↦ f x.1 τ) x.2) := by
  have hf' := hf.of_le hm
  have heq : (fun x : ℝ × ℝ ↦ deriv (fun τ ↦ f x.1 τ) x.2) = fun x ↦
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))) (fderiv ℝ (Function.uncurry f) x) :=
    funext fun ⟨s, t⟩ ↦
      (hasDerivAt_snd_of_hasFDerivAt (hf'.differentiable (by simp) (s, t)).hasFDerivAt).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp (hf'.fderiv_right le_rfl)
private lemma partial_comm {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f)) (s t : ℝ) :
    deriv (fun τ ↦ deriv (fun u ↦ f u τ) s) t = deriv (fun u ↦ deriv (fun τ ↦ f u τ) t) s := by
  have hd1 := hf.differentiable (by norm_num)
  have hd2 := (hf.fderiv_right (by norm_num)).differentiable one_ne_zero
  have h1 : (fun τ ↦ deriv (fun u ↦ f u τ) s) = fun τ ↦
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))) (fderiv ℝ (Function.uncurry f) (s, τ)) :=
    funext fun τ ↦ (hasDerivAt_fst_of_hasFDerivAt (hd1 (s, τ)).hasFDerivAt).deriv
  have h2 : (fun u ↦ deriv (fun τ ↦ f u τ) t) = fun u ↦
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))) (fderiv ℝ (Function.uncurry f) (u, t)) :=
    funext fun u ↦ (hasDerivAt_snd_of_hasFDerivAt (hd1 (u, t)).hasFDerivAt).deriv
  have hdl := hasDerivAt_snd_of_hasFDerivAt (Φ := fun x y ↦
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))) (fderiv ℝ (Function.uncurry f) (x, y)))
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (s, t)
      (hd2 (s, t)).hasFDerivAt)
  have hdr := hasDerivAt_fst_of_hasFDerivAt (Φ := fun x y ↦
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))) (fderiv ℝ (Function.uncurry f) (x, y)))
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (s, t)
      (hd2 (s, t)).hasFDerivAt)
  rw [h1, h2, hdl.deriv, hdr.deriv]
  exact second_derivative_symmetric (fun y ↦ (hd1 y).hasFDerivAt) (hd2 (s, t)).hasFDerivAt
    (0, 1) (1, 0)
private lemma integral_sub_eq_zero' {f₁ f₂ : ℝ → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (h : (∫ s in (0 : ℝ)..1, (f₁ s - f₂ s)) = 0) :
    (∫ s in (0 : ℝ)..1, f₁ s) = ∫ s in (0 : ℝ)..1, f₂ s := by
  rwa [intervalIntegral.integral_sub (hf₁.intervalIntegrable 0 1) (hf₂.intervalIntegrable 0 1),
    sub_eq_zero] at h

/-- Periodic integration-by-parts cancellation
$\int_0^1 ((\nabla_s f_1) f_2 + f_1 (\nabla_s f_2)) g\,\mathrm{d}s = 0$. -/
lemma integral_ibp_surfaceGrad_eq_zero {g f₁ f₂ : ℝ → ℝ} (hg : ContDiff ℝ 0 g)
    (hg_ne : ∀ s, g s ≠ 0) (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂)
    (hp₁ : Periodic f₁ 1) (hp₂ : Periodic f₂ 1) :
    (∫ s in (0 : ℝ)..1, (surfaceGrad g f₁ s * f₂ s + f₁ s * surfaceGrad g f₂ s) * g s) = 0 := by
  have hibp := surfaceInner_surfaceGrad_eq_neg hf₁ hf₂ hp₁ hp₂ hg_ne
  have c1 := (contDiff_surfaceGrad_of hg le_rfl hg_ne hf₁ le_rfl).continuous
  have c2 := (contDiff_surfaceGrad_of hg le_rfl hg_ne hf₂ le_rfl).continuous
  have hgc := hg.continuous; have hf₁c := hf₁.continuous; have hf₂c := hf₂.continuous
  have hsplit : (fun s ↦ (surfaceGrad g f₁ s * f₂ s + f₁ s * surfaceGrad g f₂ s) * g s) =
      fun s ↦ surfaceGrad g f₁ s * f₂ s * g s + f₁ s * surfaceGrad g f₂ s * g s :=
    funext fun s ↦ by ring
  rw [hsplit, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  simp only [surfaceInner_def] at hibp; linarith

/-! ### 1. Energy density partials and metric variations of surface diffusion -/

/-- Second-order local intrinsic energy
$\mathcal{E}(\kappa, g) = \int_{\mathbb{S}} F(\Delta_s \kappa, \nabla_s \kappa, \kappa)\,
\mathrm{d}\sigma$. -/
noncomputable def localIntrinsicEnergy (F : ℝ → ℝ → ℝ → ℝ) (κ g : ℝ → ℝ) : ℝ :=
  surfaceIntegral g (fun s ↦ F (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s))
lemma localIntrinsicEnergy_def (F : ℝ → ℝ → ℝ → ℝ) (κ g : ℝ → ℝ) :
    localIntrinsicEnergy F κ g =
      surfaceIntegral g (fun s ↦ F (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s)) := rfl

/-- Partial derivative $F_i(q, p, \kappa)$ ($i = 0, 1, 2$) with respect to the $i$-th curvature
gradient slot. -/
noncomputable def densityPartial (F : ℝ → ℝ → ℝ → ℝ) (i : Fin 3) (q p k : ℝ) : ℝ :=
  match i with
  | 0 => deriv (fun x ↦ F q p x) k
  | 1 => deriv (fun x ↦ F q x k) p
  | 2 => deriv (fun x ↦ F x p k) q
@[simp, grind =] lemma densityPartial_zero_apply (F : ℝ → ℝ → ℝ → ℝ) (q p k : ℝ) :
    densityPartial F 0 q p k = deriv (fun x ↦ F q p x) k := rfl
@[simp, grind =] lemma densityPartial_one_apply (F : ℝ → ℝ → ℝ → ℝ) (q p k : ℝ) :
    densityPartial F 1 q p k = deriv (fun x ↦ F q x k) p := rfl
@[simp, grind =] lemma densityPartial_two_apply (F : ℝ → ℝ → ℝ → ℝ) (q p k : ℝ) :
    densityPartial F 2 q p k = deriv (fun x ↦ F x p k) q := rfl

/-- Second partial derivative $F_{ij}(q, p, \kappa)$ of $F(q, p, \kappa)$. -/
noncomputable def densityPartial₂ (F : ℝ → ℝ → ℝ → ℝ) (i j : Fin 3) (q p k : ℝ) : ℝ :=
  densityPartial (densityPartial F i) j q p k
lemma densityPartial₂_def (F : ℝ → ℝ → ℝ → ℝ) (i j : Fin 3) (q p k : ℝ) :
    densityPartial₂ F i j q p k = densityPartial (densityPartial F i) j q p k := rfl

private lemma densityPartial_eq_fderiv {F : ℝ → ℝ → ℝ → ℝ}
    (hF : Differentiable ℝ (densityUncurry3 F)) (i : Fin 3) (q p k : ℝ) :
    densityPartial F i q p k = fderiv ℝ (densityUncurry3 F) (q, p, k) (basisVec3 i) := by
  have hf := (hF (q, p, k)).hasFDerivAt
  fin_cases i
  · exact (hf.comp_hasDerivAt k ((hasDerivAt_const k q).prodMk
      ((hasDerivAt_const k p).prodMk (hasDerivAt_id' k)))).deriv
  · exact (hf.comp_hasDerivAt p ((hasDerivAt_const p q).prodMk
      ((hasDerivAt_id' p).prodMk (hasDerivAt_const p k)))).deriv
  · exact (hf.comp_hasDerivAt q ((hasDerivAt_id' q).prodMk
      ((hasDerivAt_const q p).prodMk (hasDerivAt_const q k)))).deriv

/-- Smoothness of `densityPartial F i` when `densityUncurry3 F` is `C^m` with `n + 1 ≤ m`. -/
lemma contDiff_densityPartial {n m : WithTop ℕ∞} {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ m (densityUncurry3 F)) (hm : n + 1 ≤ m) (i : Fin 3) :
    ContDiff ℝ n (densityUncurry3 (densityPartial F i)) := by
  have hF' := hF.of_le hm
  have heq : densityUncurry3 (densityPartial F i) =
      fun x ↦ (ContinuousLinearMap.apply ℝ ℝ (basisVec3 i)) (fderiv ℝ (densityUncurry3 F) x) :=
    funext fun ⟨q, p, k⟩ ↦ densityPartial_eq_fderiv (hF'.differentiable (by simp)) i q p k
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (basisVec3 i)).contDiff.comp (hF'.fderiv_right le_rfl)

/-- Three-argument chain rule for `F (q τ) (p τ) (k τ)` in terms of `densityPartial`. -/
lemma hasDerivAt_comp3 {F : ℝ → ℝ → ℝ → ℝ} (hF : Differentiable ℝ (densityUncurry3 F))
    {q p k : ℝ → ℝ} {q' p' k' t : ℝ} (hq : HasDerivAt q q' t) (hp : HasDerivAt p p' t)
    (hk : HasDerivAt k k' t) : HasDerivAt (fun τ ↦ F (q τ) (p τ) (k τ))
      (densityPartial F 2 (q t) (p t) (k t) * q' + densityPartial F 1 (q t) (p t) (k t) * p' +
        densityPartial F 0 (q t) (p t) (k t) * k') t := by
  have hvec : (q', p', k') = q' • basisVec3 2 + p' • basisVec3 1 + k' • basisVec3 0 := by
    ext <;> simp [basisVec3]
  refine ((hF (q t, p t, k t)).hasFDerivAt.comp_hasDerivAt t
    (hq.prodMk (hp.prodMk hk))).congr_deriv ?_
  rw [hvec, map_add, map_add, map_smul, map_smul, map_smul]
  simp only [← densityPartial_eq_fderiv hF, smul_eq_mul]; ring

/-- Symmetry of mixed second partial derivatives $F_{ij} = F_{ji}$. -/
theorem densityPartial₂_comm {F : ℝ → ℝ → ℝ → ℝ} (hF : ContDiff ℝ 2 (densityUncurry3 F))
    (i j : Fin 3) (q p k : ℝ) : densityPartial₂ F i j q p k = densityPartial₂ F j i q p k := by
  have hd1 := hF.differentiable (by norm_num)
  have hd2 := (hF.fderiv_right (by norm_num)).differentiable one_ne_zero
  have key (a b : Fin 3) : densityPartial₂ F a b q p k =
      (fderiv ℝ (fderiv ℝ (densityUncurry3 F)) (q, p, k) (basisVec3 b)) (basisVec3 a) := by
    have hda := (contDiff_densityPartial hF (by norm_num) a).differentiable one_ne_zero
    rw [densityPartial₂_def, densityPartial_eq_fderiv hda b]
    have heq : densityUncurry3 (densityPartial F a) =
        (ContinuousLinearMap.apply ℝ ℝ (basisVec3 a)) ∘ fderiv ℝ (densityUncurry3 F) :=
      funext fun ⟨x, y, z⟩ ↦ densityPartial_eq_fderiv hd1 a x y z
    rw [heq, ((ContinuousLinearMap.apply ℝ ℝ (basisVec3 a)).hasFDerivAt.comp (q, p, k)
      (hd2 (q, p, k)).hasFDerivAt).fderiv]; rfl
  rw [key i j, key j i]
  exact second_derivative_symmetric (fun y ↦ (hd1 y).hasFDerivAt) (hd2 (q, p, k)).hasFDerivAt
    (basisVec3 j) (basisVec3 i)

/-- First metric-variation operator $\Delta_{s,1}(\tilde g) f$. -/
noncomputable def surfaceLaplacianVar₁ (g gt f : ℝ → ℝ) (s : ℝ) : ℝ :=
  -(gt s / g s) * surfaceLaplacian g f s -
    surfaceGrad g (fun u ↦ (gt u / g u) * surfaceGrad g f u) s
lemma surfaceLaplacianVar₁_def (g gt f : ℝ → ℝ) (s : ℝ) : surfaceLaplacianVar₁ g gt f s =
    -(gt s / g s) * surfaceLaplacian g f s -
      surfaceGrad g (fun u ↦ (gt u / g u) * surfaceGrad g f u) s := rfl

/-- Repaired second metric-variation operator $\Delta_{s,2}(\tilde g) f$ (with factor $2$ on the
third term). -/
noncomputable def surfaceLaplacianVar₂ (g gt f : ℝ → ℝ) (s : ℝ) : ℝ :=
  (2 * gt s ^ 2 / g s ^ 2) * surfaceLaplacian g f s +
    surfaceGrad g (fun u ↦ (2 * gt u ^ 2 / g u ^ 2) * surfaceGrad g f u) s +
    (2 * gt s / g s) * surfaceGrad g (fun u ↦ (gt u / g u) * surfaceGrad g f u) s
lemma surfaceLaplacianVar₂_def (g gt f : ℝ → ℝ) (s : ℝ) : surfaceLaplacianVar₂ g gt f s =
    (2 * gt s ^ 2 / g s ^ 2) * surfaceLaplacian g f s +
      surfaceGrad g (fun u ↦ (2 * gt u ^ 2 / g u ^ 2) * surfaceGrad g f u) s +
      (2 * gt s / g s) * surfaceGrad g (fun u ↦ (gt u / g u) * surfaceGrad g f u) s := rfl

/-- Unrepaired second metric-variation expression $\Delta_{s,2}(\tilde g) f$ omitting the factor
$2$ on the third term. -/
noncomputable def paperSurfaceLaplacianVar₂ (g gt f : ℝ → ℝ) (s : ℝ) : ℝ :=
  (2 * gt s ^ 2 / g s ^ 2) * surfaceLaplacian g f s +
    surfaceGrad g (fun u ↦ (2 * gt u ^ 2 / g u ^ 2) * surfaceGrad g f u) s +
    (gt s / g s) * surfaceGrad g (fun u ↦ (gt u / g u) * surfaceGrad g f u) s
lemma paperSurfaceLaplacianVar₂_def (g gt f : ℝ → ℝ) (s : ℝ) :
    paperSurfaceLaplacianVar₂ g gt f s = (2 * gt s ^ 2 / g s ^ 2) * surfaceLaplacian g f s +
      surfaceGrad g (fun u ↦ (2 * gt u ^ 2 / g u ^ 2) * surfaceGrad g f u) s +
      (gt s / g s) * surfaceGrad g (fun u ↦ (gt u / g u) * surfaceGrad g f u) s := rfl

private lemma surfaceLaplacianVar₁_apply_deriv {g gt f : ℝ → ℝ} {s : ℝ}
    (hg : DifferentiableAt ℝ g s) (hgt : DifferentiableAt ℝ gt s) (hg_ne : g s ≠ 0)
    (hf1 : DifferentiableAt ℝ (deriv f) s) : surfaceLaplacianVar₁ g gt f s =
      ((-2 * gt s * deriv (deriv f) s - deriv gt s * deriv f s) * g s +
        3 * gt s * deriv f s * deriv g s) / g s ^ 4 := by
  have h1 : (fun u ↦ (gt u / g u) * surfaceGrad g f u) = gt * deriv f / g ^ 2 := funext fun u ↦ by
    simp only [Pi.div_apply, Pi.mul_apply, Pi.pow_apply, surfaceGrad_real_apply]; ring
  have hd := ((hgt.hasDerivAt.mul hf1.hasDerivAt).div (hg.hasDerivAt.pow 2)
    (pow_ne_zero 2 hg_ne)).deriv
  rw [surfaceLaplacianVar₁_def, surfaceLaplacian_apply_deriv hg hg_ne hf1, h1,
    surfaceGrad_real_apply, hd]
  simp only [Pi.pow_apply, Pi.mul_apply, Nat.cast_ofNat]; field_simp [hg_ne]; ring

private lemma surfaceLaplacianVar₂_apply_deriv {g gt f : ℝ → ℝ} {s : ℝ}
    (hg : DifferentiableAt ℝ g s) (hgt : DifferentiableAt ℝ gt s) (hg_ne : g s ≠ 0)
    (hf1 : DifferentiableAt ℝ (deriv f) s) : surfaceLaplacianVar₂ g gt f s =
      ((6 * gt s ^ 2 * deriv (deriv f) s + 6 * gt s * deriv gt s * deriv f s) * g s -
        12 * gt s ^ 2 * deriv f s * deriv g s) / g s ^ 5 := by
  have h1 : (fun u ↦ (gt u / g u) * surfaceGrad g f u) = gt * deriv f / g ^ 2 := funext fun u ↦ by
    simp only [Pi.div_apply, Pi.mul_apply, Pi.pow_apply, surfaceGrad_real_apply]; ring
  have h2 : (fun u ↦ (2 * gt u ^ 2 / g u ^ 2) * surfaceGrad g f u) =
      (fun y ↦ 2 * (gt ^ 2) y) * deriv f / g ^ 3 := funext fun u ↦ by
    simp only [Pi.div_apply, Pi.mul_apply, Pi.pow_apply, surfaceGrad_real_apply]; ring
  have hd1 := ((hgt.hasDerivAt.mul hf1.hasDerivAt).div (hg.hasDerivAt.pow 2)
    (pow_ne_zero 2 hg_ne)).deriv
  have hd2 := ((((hgt.hasDerivAt.pow 2).const_mul 2).mul hf1.hasDerivAt).div
    (hg.hasDerivAt.pow 3) (pow_ne_zero 3 hg_ne)).deriv
  rw [surfaceLaplacianVar₂_def, surfaceLaplacian_apply_deriv hg hg_ne hf1, h1, h2,
    surfaceGrad_real_apply, surfaceGrad_real_apply, hd1, hd2]
  simp only [Pi.pow_apply, Pi.mul_apply, Nat.cast_ofNat]; field_simp [hg_ne]; ring

private lemma surfaceLaplacian_quadPerturb_eq_nhds {g g₁ g₂ f : ℝ → ℝ} {s δ₀ : ℝ}
    (hg : DifferentiableAt ℝ g s) (hg₁ : DifferentiableAt ℝ g₁ s) (hg₂ : DifferentiableAt ℝ g₂ s)
    (hG_ne : g s + δ₀ * g₁ s + δ₀ ^ 2 / 2 * g₂ s ≠ 0) (hf1 : DifferentiableAt ℝ (deriv f) s) :
    (fun δ ↦ surfaceLaplacian (fun u ↦ g u + δ * g₁ u + δ ^ 2 / 2 * g₂ u) f s) =ᶠ[𝓝 δ₀]
      fun δ ↦ (deriv (deriv f) s * (g s + δ * g₁ s + δ ^ 2 / 2 * g₂ s) -
        deriv f s * (deriv g s + δ * deriv g₁ s + δ ^ 2 / 2 * deriv g₂ s)) /
        (g s + δ * g₁ s + δ ^ 2 / 2 * g₂ s) ^ 3 := by
  filter_upwards [(hasDerivAt_quadPoly (g s) (g₁ s) (g₂ s) δ₀).continuousAt.eventually_ne hG_ne]
    with δ hδ
  have hu : HasDerivAt (fun u ↦ g u + δ * g₁ u + δ ^ 2 / 2 * g₂ u)
      (deriv g s + δ * deriv g₁ s + δ ^ 2 / 2 * deriv g₂ s) s :=
    (hg.hasDerivAt.add (hg₁.hasDerivAt.const_mul δ)).add (hg₂.hasDerivAt.const_mul (δ ^ 2 / 2))
  rw [surfaceLaplacian_apply_deriv hu.differentiableAt hδ hf1, hu.deriv]

/-- First variation of $\Delta_s^\delta f(s)$ along $g + \delta g_1 + \frac{\delta^2}{2} g_2$. -/
theorem hasDerivAt_surfaceLaplacian_quadPerturb {g g₁ g₂ f : ℝ → ℝ} {s : ℝ}
    (hg : DifferentiableAt ℝ g s) (hg₁ : DifferentiableAt ℝ g₁ s) (hg₂ : DifferentiableAt ℝ g₂ s)
    (hg_ne : g s ≠ 0) (hf1 : DifferentiableAt ℝ (deriv f) s) :
    HasDerivAt (fun δ ↦ surfaceLaplacian (fun u ↦ g u + δ * g₁ u + δ ^ 2 / 2 * g₂ u) f s)
      (surfaceLaplacianVar₁ g g₁ f s) 0 := by
  have hGd := hasDerivAt_quadPoly (g s) (g₁ s) (g₂ s) 0
  have hGpd := hasDerivAt_quadPoly (deriv g s) (deriv g₁ s) (deriv g₂ s) 0
  have hdiv := ((hGd.const_mul (deriv (deriv f) s)).sub (hGpd.const_mul (deriv f s))).div
    (hGd.pow 3) (pow_ne_zero 3 (by simpa using hg_ne))
  refine (hdiv.congr_deriv ?_).congr_of_eventuallyEq
    (surfaceLaplacian_quadPerturb_eq_nhds hg hg₁ hg₂ (by simpa using hg_ne) hf1)
  rw [surfaceLaplacianVar₁_apply_deriv hg hg₁ hg_ne hf1]
  simp only [Pi.pow_apply, Pi.sub_apply, Nat.cast_ofNat, zero_mul, add_zero, zero_pow two_ne_zero,
    zero_div]
  field_simp [hg_ne]; ring

/-- Second variation of $\Delta_s^\delta f(s)$ along $g + \delta g_1 + \frac{\delta^2}{2} g_2$. -/
theorem hasDerivAt_deriv_surfaceLaplacian_quadPerturb {g g₁ g₂ f : ℝ → ℝ} {s : ℝ}
    (hg : DifferentiableAt ℝ g s) (hg₁ : DifferentiableAt ℝ g₁ s) (hg₂ : DifferentiableAt ℝ g₂ s)
    (hg_ne : g s ≠ 0) (hf1 : DifferentiableAt ℝ (deriv f) s) :
    HasDerivAt
      (fun δ ↦ deriv (fun τ ↦ surfaceLaplacian (fun u ↦ g u + τ * g₁ u + τ ^ 2 / 2 * g₂ u) f s) δ)
      (surfaceLaplacianVar₂ g g₁ f s + surfaceLaplacianVar₁ g g₂ f s) 0 := by
  let G := fun δ ↦ g s + δ * g₁ s + δ ^ 2 / 2 * g₂ s
  let Gp := fun δ ↦ deriv g s + δ * deriv g₁ s + δ ^ 2 / 2 * deriv g₂ s
  have hGd (δ : ℝ) : HasDerivAt G (g₁ s + δ * g₂ s) δ := hasDerivAt_quadPoly (g s) (g₁ s) (g₂ s) δ
  have hGpd (δ : ℝ) : HasDerivAt Gp (deriv g₁ s + δ * deriv g₂ s) δ :=
    hasDerivAt_quadPoly (deriv g s) (deriv g₁ s) (deriv g₂ s) δ
  have hmem : G 0 ≠ 0 := by simpa [G] using hg_ne
  have heqR' : (fun δ ↦ deriv
      (fun τ ↦ surfaceLaplacian (fun u ↦ g u + τ * g₁ u + τ ^ 2 / 2 * g₂ u) f s) δ) =ᶠ[𝓝 0]
      fun δ ↦ ((deriv (deriv f) s * (g₁ s + δ * g₂ s) -
          deriv f s * (deriv g₁ s + δ * deriv g₂ s)) * G δ -
        3 * (deriv (deriv f) s * G δ - deriv f s * Gp δ) * (g₁ s + δ * g₂ s)) / G δ ^ 4 := by
    filter_upwards [(surfaceLaplacian_quadPerturb_eq_nhds hg hg₁ hg₂ hmem hf1).eventually_nhds,
      (hGd 0).continuousAt.eventually_ne hmem] with δ hδ (hGδ : G δ ≠ 0)
    have hd := ((((hGd δ).const_mul (deriv (deriv f) s)).sub
      ((hGpd δ).const_mul (deriv f s))).div ((hGd δ).pow 3) (pow_ne_zero 3 hGδ)).deriv
    rw [EventuallyEq.deriv_eq hδ]
    change deriv (((fun y ↦ deriv (deriv f) s * G y) - fun y ↦ deriv f s * Gp y) / G ^ 3) δ = _
    rw [hd]; simp only [Pi.pow_apply, Pi.sub_apply, Nat.cast_ofNat]; field_simp [hGδ]; ring
  have hG'd := hasDerivAt_lin (g₁ s) (g₂ s) 0
  have hGp'd := hasDerivAt_lin (deriv g₁ s) (deriv g₂ s) 0
  have hnum := (((hG'd.const_mul (deriv (deriv f) s)).sub
    (hGp'd.const_mul (deriv f s))).mul (hGd 0)).sub
    (((((hGd 0).const_mul (deriv (deriv f) s)).sub
      ((hGpd 0).const_mul (deriv f s))).const_mul 3).mul hG'd)
  have hdiv := hnum.div ((hGd 0).pow 4) (pow_ne_zero 4 hmem)
  refine (hdiv.congr_deriv ?_).congr_of_eventuallyEq heqR'
  rw [surfaceLaplacianVar₂_apply_deriv hg hg₁ hg_ne hf1,
    surfaceLaplacianVar₁_apply_deriv hg hg₂ hg_ne hf1]
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, G, Gp, Nat.cast_ofNat, zero_mul, add_zero,
    zero_pow two_ne_zero, zero_div]
  field_simp [hg_ne]; ring

/-- On `unitPerimeterCircle`, the second metric variation of $\Delta_s^\delta \sin(2\pi s)$ at
$s = 1/4$ differs from `paperSurfaceLaplacianVar₂`. -/
theorem deriv_deriv_surfaceLaplacian_ne_paperSurfaceLaplacianVar₂ :
    let g := planarCurveSpeed unitPerimeterCircle
    let f := fun u : ℝ ↦ Real.sin (2 * Real.pi * u)
    deriv (fun δ ↦ deriv (fun τ ↦ surfaceLaplacian (fun u ↦ g u + τ) f (1 / 4)) δ) 0 ≠
      paperSurfaceLaplacianVar₂ g (fun _ ↦ 1) f (1 / 4) := by
  intro g f
  have hg1 : g = fun _ ↦ 1 := funext planarCurveSpeed_unitPerimeterCircle
  have hdf (u : ℝ) : HasDerivAt f (2 * Real.pi * Real.cos (2 * Real.pi * u)) u :=
    ((Real.hasDerivAt_sin _).comp u ((hasDerivAt_id' u).const_mul _)).congr_deriv (by ring)
  have hddf (u : ℝ) :
      HasDerivAt (deriv f) (-(4 * Real.pi ^ 2) * Real.sin (2 * Real.pi * u)) u := by
    rw [funext fun x ↦ (hdf x).deriv]
    exact (((Real.hasDerivAt_cos _).comp u
      ((hasDerivAt_id' u).const_mul _)).const_mul _).congr_deriv (by ring)
  have hlap (u : ℝ) :
      surfaceLaplacian (fun _ ↦ 1) f u = -(4 * Real.pi ^ 2) * Real.sin (2 * Real.pi * u) := by
    rw [surfaceLaplacian_def, surfaceGrad_real_apply,
      funext (surfaceGrad_real_apply (fun _ ↦ 1) f)]
    simp [(hddf u).deriv]
  have hgrad (c : ℝ) : surfaceGrad (fun _ ↦ 1) (fun u ↦ c * surfaceGrad (fun _ ↦ 1) f u) (1 / 4) =
      c * (-(4 * Real.pi ^ 2) * Real.sin (2 * Real.pi * (1 / 4))) := by
    have heq : (fun u ↦ c * surfaceGrad (fun _ ↦ 1) f u) = fun u ↦ c * deriv f u :=
      funext fun u ↦ by simp [surfaceGrad_real_apply]
    rw [heq, surfaceGrad_real_apply, ((hddf (1 / 4)).const_mul c).deriv, div_one]
  have hd2 := hasDerivAt_deriv_surfaceLaplacian_quadPerturb (g := fun _ ↦ 1) (g₁ := fun _ ↦ 1)
    (g₂ := fun _ ↦ 0) (f := f) (s := 1 / 4) (differentiableAt_const 1) (differentiableAt_const 1)
    (differentiableAt_const 0) one_ne_zero (hddf (1 / 4)).differentiableAt
  simp only [mul_zero, add_zero, mul_one] at hd2
  rw [hg1, hd2.deriv, surfaceLaplacianVar₂_def, paperSurfaceLaplacianVar₂_def]
  simp only [surfaceLaplacianVar₁_def, zero_mul, sub_zero, surfaceGrad_const,
    one_pow, div_one, mul_one, hlap (1 / 4), hgrad 2, hgrad 1]
  rw [show Real.sin (2 * Real.pi * (1 / 4)) = 1 by
    rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]]
  intro h; exact pow_ne_zero 2 Real.pi_pos.ne' (by linarith)

/-! ### 2. Variations of iterated curvature gradients and first variation of energy -/

/-- Iterated curvature gradient $(\nabla_s)^k \kappa$ ($k = 0, 1, 2$). -/
noncomputable def curvGradIter (g κ : ℝ → ℝ) (k : Fin 3) : ℝ → ℝ :=
  match k with | 0 => κ | 1 => surfaceGrad g κ | 2 => surfaceLaplacian g κ
@[simp, grind =] lemma curvGradIter_zero_apply (g κ : ℝ → ℝ) (s : ℝ) :
    curvGradIter g κ 0 s = κ s := rfl
@[simp, grind =] lemma curvGradIter_one_apply (g κ : ℝ → ℝ) (s : ℝ) :
    curvGradIter g κ 1 s = surfaceGrad g κ s := rfl
@[simp, grind =] lemma curvGradIter_two_apply (g κ : ℝ → ℝ) (s : ℝ) :
    curvGradIter g κ 2 s = surfaceLaplacian g κ s := rfl

/-- First variation operators $H_{k1}(U)$ of $(\nabla_s)^k \kappa$ ($k = 0, 1, 2$). -/
noncomputable def curvGradVar₁ (κ g : ℝ → ℝ) (U : PairFn) (k : Fin 3) : ℝ → ℝ :=
  match k with
  | 0 => U.1
  | 1 => fun s ↦ surfaceGrad g U.1 s - (U.2 s / g s) * surfaceGrad g κ s
  | 2 => fun s ↦ surfaceLaplacian g U.1 s + surfaceLaplacianVar₁ g U.2 κ s
@[simp, grind =] lemma curvGradVar₁_zero_apply (κ g : ℝ → ℝ) (U : PairFn) (s : ℝ) :
    curvGradVar₁ κ g U 0 s = U.1 s := rfl
@[simp, grind =] lemma curvGradVar₁_one_apply (κ g : ℝ → ℝ) (U : PairFn) (s : ℝ) :
    curvGradVar₁ κ g U 1 s = surfaceGrad g U.1 s - (U.2 s / g s) * surfaceGrad g κ s := rfl
@[simp, grind =] lemma curvGradVar₁_two_apply (κ g : ℝ → ℝ) (U : PairFn) (s : ℝ) :
    curvGradVar₁ κ g U 2 s = surfaceLaplacian g U.1 s + surfaceLaplacianVar₁ g U.2 κ s := rfl

/-- Second variation operators $H_{k2}(U)$ of $(\nabla_s)^k \kappa$ ($k = 0, 1, 2$). -/
noncomputable def curvGradVar₂ (κ g : ℝ → ℝ) (U : PairFn) (k : Fin 3) : ℝ → ℝ :=
  match k with
  | 0 => fun _ ↦ 0
  | 1 => fun s ↦ -2 * (U.2 s / g s) * surfaceGrad g U.1 s +
      (2 * U.2 s ^ 2 / g s ^ 2) * surfaceGrad g κ s
  | 2 => fun s ↦ 2 * surfaceLaplacianVar₁ g U.2 U.1 s + surfaceLaplacianVar₂ g U.2 κ s
@[simp, grind =] lemma curvGradVar₂_zero_apply (κ g : ℝ → ℝ) (U : PairFn) (s : ℝ) :
    curvGradVar₂ κ g U 0 s = 0 := rfl
@[simp, grind =] lemma curvGradVar₂_one_apply (κ g : ℝ → ℝ) (U : PairFn) (s : ℝ) :
    curvGradVar₂ κ g U 1 s = -2 * (U.2 s / g s) * surfaceGrad g U.1 s +
      (2 * U.2 s ^ 2 / g s ^ 2) * surfaceGrad g κ s := rfl
@[simp, grind =] lemma curvGradVar₂_two_apply (κ g : ℝ → ℝ) (U : PairFn) (s : ℝ) :
    curvGradVar₂ κ g U 2 s =
      2 * surfaceLaplacianVar₁ g U.2 U.1 s + surfaceLaplacianVar₂ g U.2 κ s := rfl

private lemma surfaceLaplacian_quadLinear {h κ κ₁ κ₂ : ℝ → ℝ} {s δ : ℝ}
    (hh : DifferentiableAt ℝ h s) (hh_ne : h s ≠ 0) (hκ : ContDiff ℝ 2 κ) (hκ₁ : ContDiff ℝ 2 κ₁)
    (hκ₂ : ContDiff ℝ 2 κ₂) : surfaceLaplacian h (fun u ↦ κ u + δ * κ₁ u + δ ^ 2 / 2 * κ₂ u) s =
      surfaceLaplacian h κ s + δ * surfaceLaplacian h κ₁ s +
        δ ^ 2 / 2 * surfaceLaplacian h κ₂ s := by
  have d1 (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (u : ℝ) :=
    (hf.differentiable (by norm_num) u).hasDerivAt
  have d2 (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) :=
    ((hf.deriv' (n := 1)).differentiable one_ne_zero s).hasDerivAt
  have hd1 : deriv (fun u ↦ κ u + δ * κ₁ u + δ ^ 2 / 2 * κ₂ u) =
      fun u ↦ deriv κ u + δ * deriv κ₁ u + δ ^ 2 / 2 * deriv κ₂ u :=
    funext fun u ↦ (((d1 κ hκ u).add ((d1 κ₁ hκ₁ u).const_mul δ)).add
      ((d1 κ₂ hκ₂ u).const_mul (δ ^ 2 / 2))).deriv
  have hd2 : HasDerivAt (deriv (fun u ↦ κ u + δ * κ₁ u + δ ^ 2 / 2 * κ₂ u))
      (deriv (deriv κ) s + δ * deriv (deriv κ₁) s + δ ^ 2 / 2 * deriv (deriv κ₂) s) s := by
    rw [hd1]
    exact ((d2 κ hκ).add ((d2 κ₁ hκ₁).const_mul δ)).add ((d2 κ₂ hκ₂).const_mul (δ ^ 2 / 2))
  rw [surfaceLaplacian_apply_deriv hh hh_ne hd2.differentiableAt, hd2.deriv, hd1,
    surfaceLaplacian_apply_deriv hh hh_ne (d2 κ hκ).differentiableAt,
    surfaceLaplacian_apply_deriv hh hh_ne (d2 κ₁ hκ₁).differentiableAt,
    surfaceLaplacian_apply_deriv hh hh_ne (d2 κ₂ hκ₂).differentiableAt]
  field_simp [hh_ne]; ring

/-- First variation of $(\nabla_s^\delta)^k \kappa(\delta)$ at $\delta = 0$ ($k = 0, 1, 2$). -/
theorem hasDerivAt_curvGradIter_quadPerturb {κ g : ℝ → ℝ} {U₁ U₂ : PairFn} {s : ℝ}
    (hg : DifferentiableAt ℝ g s) (hU₁g : DifferentiableAt ℝ U₁.2 s)
    (hU₂g : DifferentiableAt ℝ U₂.2 s) (hg_ne : g s ≠ 0)
    (hκ : ContDiff ℝ 2 κ) (hU₁κ : ContDiff ℝ 2 U₁.1) (hU₂κ : ContDiff ℝ 2 U₂.1) (k : Fin 3) :
    HasDerivAt (fun δ ↦ curvGradIter (fun u ↦ g u + δ * U₁.2 u + δ ^ 2 / 2 * U₂.2 u)
        (fun u ↦ κ u + δ * U₁.1 u + δ ^ 2 / 2 * U₂.1 u) k s) (curvGradVar₁ κ g U₁ k s) 0 := by
  have hd' (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) := (hf.deriv' (n := 1)).differentiable one_ne_zero s
  fin_cases k
  · simpa using hasDerivAt_quadPoly (κ s) (U₁.1 s) (U₂.1 s) 0
  · have hlin (δ : ℝ) : deriv (fun u ↦ κ u + δ * U₁.1 u + δ ^ 2 / 2 * U₂.1 u) s =
        deriv κ s + δ * deriv U₁.1 s + δ ^ 2 / 2 * deriv U₂.1 s :=
      (((hκ.differentiable (by norm_num) s).hasDerivAt.add
        (((hU₁κ.differentiable (by norm_num) s).hasDerivAt).const_mul δ)).add
          (((hU₂κ.differentiable (by norm_num) s).hasDerivAt).const_mul (δ ^ 2 / 2))).deriv
    have heq : (fun δ ↦ curvGradIter (fun u ↦ g u + δ * U₁.2 u + δ ^ 2 / 2 * U₂.2 u)
        (fun u ↦ κ u + δ * U₁.1 u + δ ^ 2 / 2 * U₂.1 u) 1 s) =
        fun δ ↦ (deriv κ s + δ * deriv U₁.1 s + δ ^ 2 / 2 * deriv U₂.1 s) /
          (g s + δ * U₁.2 s + δ ^ 2 / 2 * U₂.2 s) :=
      funext fun δ ↦ by simp only [curvGradIter_one_apply, surfaceGrad_real_apply, hlin]
    change HasDerivAt (fun δ ↦ curvGradIter (fun u ↦ g u + δ * U₁.2 u + δ ^ 2 / 2 * U₂.2 u)
        (fun u ↦ κ u + δ * U₁.1 u + δ ^ 2 / 2 * U₂.1 u) 1 s) (curvGradVar₁ κ g U₁ 1 s) 0
    rw [heq]
    have hdiv := (hasDerivAt_quadPoly (deriv κ s) (deriv U₁.1 s) (deriv U₂.1 s) 0).div
      (hasDerivAt_quadPoly (g s) (U₁.2 s) (U₂.2 s) 0) (by simpa using hg_ne)
    refine hdiv.congr_deriv ?_
    rw [curvGradVar₁_one_apply, surfaceGrad_real_apply, surfaceGrad_real_apply]
    simp only [zero_mul, add_zero, zero_pow two_ne_zero, zero_div]; field_simp [hg_ne]
  · change HasDerivAt (fun δ ↦ surfaceLaplacian (fun u ↦ g u + δ * U₁.2 u + δ ^ 2 / 2 * U₂.2 u)
        (fun u ↦ κ u + δ * U₁.1 u + δ ^ 2 / 2 * U₂.1 u) s) (curvGradVar₁ κ g U₁ 2 s) 0
    have heq : (fun δ ↦ surfaceLaplacian (fun u ↦ g u + δ * U₁.2 u + δ ^ 2 / 2 * U₂.2 u)
        (fun u ↦ κ u + δ * U₁.1 u + δ ^ 2 / 2 * U₂.1 u) s) =ᶠ[𝓝 0] fun δ ↦
        surfaceLaplacian (fun u ↦ g u + δ * U₁.2 u + δ ^ 2 / 2 * U₂.2 u) κ s +
          δ * surfaceLaplacian (fun u ↦ g u + δ * U₁.2 u + δ ^ 2 / 2 * U₂.2 u) U₁.1 s +
          δ ^ 2 / 2 * surfaceLaplacian (fun u ↦ g u + δ * U₁.2 u + δ ^ 2 / 2 * U₂.2 u) U₂.1 s := by
      filter_upwards [(hasDerivAt_quadPoly (g s) (U₁.2 s) (U₂.2 s) 0).continuousAt.eventually_ne
        (by simpa using hg_ne)] with δ hδ
      exact surfaceLaplacian_quadLinear ((hg.add (hU₁g.const_mul δ)).add (hU₂g.const_mul _)) hδ
        hκ hU₁κ hU₂κ
    have h0 := hasDerivAt_surfaceLaplacian_quadPerturb hg hU₁g hU₂g hg_ne (hd' κ hκ)
    have h1 := (hasDerivAt_id' (0 : ℝ)).mul
      (hasDerivAt_surfaceLaplacian_quadPerturb hg hU₁g hU₂g hg_ne (hd' U₁.1 hU₁κ))
    have h2 := (((hasDerivAt_id' (0 : ℝ)).pow 2).div_const 2).mul
      (hasDerivAt_surfaceLaplacian_quadPerturb hg hU₁g hU₂g hg_ne (hd' U₂.1 hU₂κ))
    exact (((h0.add h1).add h2).congr_deriv
      (by simp [curvGradVar₁_two_apply, add_comm])).congr_of_eventuallyEq heq

/-- Second variation of $(\nabla_s^\delta)^k \kappa(\delta)$ at $\delta = 0$ ($k = 0, 1, 2$). -/
theorem hasDerivAt_deriv_curvGradIter_quadPerturb {κ g : ℝ → ℝ} {U₁ U₂ : PairFn} {s : ℝ}
    (hg : DifferentiableAt ℝ g s) (hU₁g : DifferentiableAt ℝ U₁.2 s)
    (hU₂g : DifferentiableAt ℝ U₂.2 s) (hg_ne : g s ≠ 0)
    (hκ : ContDiff ℝ 2 κ) (hU₁κ : ContDiff ℝ 2 U₁.1) (hU₂κ : ContDiff ℝ 2 U₂.1) (k : Fin 3) :
    HasDerivAt (fun δ ↦ deriv (fun τ ↦
        curvGradIter (fun u ↦ g u + τ * U₁.2 u + τ ^ 2 / 2 * U₂.2 u)
          (fun u ↦ κ u + τ * U₁.1 u + τ ^ 2 / 2 * U₂.1 u) k s) δ)
      (curvGradVar₂ κ g U₁ k s + curvGradVar₁ κ g U₂ k s) 0 := by
  have hd' (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) := (hf.deriv' (n := 1)).differentiable one_ne_zero s
  let G := fun δ ↦ g s + δ * U₁.2 s + δ ^ 2 / 2 * U₂.2 s
  have hGd (δ : ℝ) := hasDerivAt_quadPoly (g s) (U₁.2 s) (U₂.2 s) δ
  have hmem : G 0 ≠ 0 := by simpa [G] using hg_ne
  fin_cases k
  · have heq : (fun δ ↦ deriv (fun τ ↦ κ s + τ * U₁.1 s + τ ^ 2 / 2 * U₂.1 s) δ) =
        fun δ ↦ U₁.1 s + δ * U₂.1 s :=
      funext fun δ ↦ (hasDerivAt_quadPoly (κ s) (U₁.1 s) (U₂.1 s) δ).deriv
    change HasDerivAt (fun δ ↦ deriv (fun τ ↦ κ s + τ * U₁.1 s + τ ^ 2 / 2 * U₂.1 s) δ)
      (0 + U₂.1 s) 0
    rw [heq, zero_add]; exact hasDerivAt_lin (U₁.1 s) (U₂.1 s) 0
  · change HasDerivAt (fun δ ↦ deriv (fun τ ↦
        curvGradIter (fun u ↦ g u + τ * U₁.2 u + τ ^ 2 / 2 * U₂.2 u)
          (fun u ↦ κ u + τ * U₁.1 u + τ ^ 2 / 2 * U₂.1 u) 1 s) δ)
      (curvGradVar₂ κ g U₁ 1 s + curvGradVar₁ κ g U₂ 1 s) 0
    have hlin (τ : ℝ) : deriv (fun u ↦ κ u + τ * U₁.1 u + τ ^ 2 / 2 * U₂.1 u) s =
        deriv κ s + τ * deriv U₁.1 s + τ ^ 2 / 2 * deriv U₂.1 s :=
      (((hκ.differentiable (by norm_num) s).hasDerivAt.add
        (((hU₁κ.differentiable (by norm_num) s).hasDerivAt).const_mul τ)).add
          (((hU₂κ.differentiable (by norm_num) s).hasDerivAt).const_mul (τ ^ 2 / 2))).deriv
    have hNd (τ : ℝ) := hasDerivAt_quadPoly (deriv κ s) (deriv U₁.1 s) (deriv U₂.1 s) τ
    have heq1 : (fun δ ↦ deriv (fun τ ↦
        curvGradIter (fun u ↦ g u + τ * U₁.2 u + τ ^ 2 / 2 * U₂.2 u)
          (fun u ↦ κ u + τ * U₁.1 u + τ ^ 2 / 2 * U₂.1 u) 1 s) δ) =ᶠ[𝓝 0] fun δ ↦
        ((deriv U₁.1 s + δ * deriv U₂.1 s) * G δ -
          (deriv κ s + δ * deriv U₁.1 s + δ ^ 2 / 2 * deriv U₂.1 s) *
            (U₁.2 s + δ * U₂.2 s)) / G δ ^ 2 := by
      filter_upwards [(hGd 0).continuousAt.eventually_ne hmem] with δ hGδ
      simp only [curvGradIter_one_apply, surfaceGrad_real_apply, hlin]
      exact ((hNd δ).div (hGd δ) hGδ).deriv
    have hN'd := hasDerivAt_lin (deriv U₁.1 s) (deriv U₂.1 s) 0
    have hG'd := hasDerivAt_lin (U₁.2 s) (U₂.2 s) 0
    have hdiv := ((hN'd.mul (hGd 0)).sub ((hNd 0).mul hG'd)).div ((hGd 0).pow 2)
      (pow_ne_zero 2 hmem)
    refine (hdiv.congr_deriv ?_).congr_of_eventuallyEq heq1
    rw [curvGradVar₂_one_apply, curvGradVar₁_one_apply, surfaceGrad_real_apply,
      surfaceGrad_real_apply, surfaceGrad_real_apply]
    simp only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply, Nat.cast_ofNat, zero_mul, add_zero,
      zero_pow two_ne_zero, zero_div]
    field_simp [hg_ne]; ring
  · let L := fun (f : ℝ → ℝ) τ ↦
      surfaceLaplacian (fun u ↦ g u + τ * U₁.2 u + τ ^ 2 / 2 * U₂.2 u) f s
    have hLd (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) {τ : ℝ} (hGτ : G τ ≠ 0) :
        DifferentiableAt ℝ (L f) τ :=
      ((((hGd τ).differentiableAt.const_mul _).sub
        ((hasDerivAt_quadPoly (deriv g s) (deriv U₁.2 s) (deriv U₂.2 s) τ).differentiableAt
          |>.const_mul _)).div ((hGd τ).differentiableAt.pow 3)
          (pow_ne_zero 3 hGτ)).congr_of_eventuallyEq
        (surfaceLaplacian_quadPerturb_eq_nhds hg hU₁g hU₂g hGτ (hd' f hf))
    have heq0 : (fun τ ↦ curvGradIter (fun u ↦ g u + τ * U₁.2 u + τ ^ 2 / 2 * U₂.2 u)
        (fun u ↦ κ u + τ * U₁.1 u + τ ^ 2 / 2 * U₂.1 u) 2 s) =ᶠ[𝓝 0]
        fun τ ↦ L κ τ + τ * L U₁.1 τ + τ ^ 2 / 2 * L U₂.1 τ := by
      filter_upwards [(hGd 0).continuousAt.eventually_ne hmem] with τ hτ
      exact surfaceLaplacian_quadLinear ((hg.add (hU₁g.const_mul τ)).add (hU₂g.const_mul _)) hτ
        hκ hU₁κ hU₂κ
    have heq1 : (fun δ ↦ deriv (fun τ ↦
        curvGradIter (fun u ↦ g u + τ * U₁.2 u + τ ^ 2 / 2 * U₂.2 u)
          (fun u ↦ κ u + τ * U₁.1 u + τ ^ 2 / 2 * U₂.1 u) 2 s) δ) =ᶠ[𝓝 0] fun δ ↦
        deriv (L κ) δ + (L U₁.1 δ + δ * deriv (L U₁.1) δ) +
          (δ * L U₂.1 δ + δ ^ 2 / 2 * deriv (L U₂.1) δ) := by
      filter_upwards [heq0.eventually_nhds, (hGd 0).continuousAt.eventually_ne hmem] with δ hδ hGδ
      rw [EventuallyEq.deriv_eq hδ]
      exact (((hLd κ hκ hGδ).hasDerivAt.add
        (((hasDerivAt_id' δ).mul (hLd U₁.1 hU₁κ hGδ).hasDerivAt).congr_deriv (by ring))).add
          (((((hasDerivAt_id' δ).pow 2).div_const 2).congr_deriv (by ring)).mul
            (hLd U₂.1 hU₂κ hGδ).hasDerivAt)).deriv
    have hk0 := hasDerivAt_deriv_surfaceLaplacian_quadPerturb hg hU₁g hU₂g hg_ne (hd' κ hκ)
    have hk1a := hasDerivAt_surfaceLaplacian_quadPerturb hg hU₁g hU₂g hg_ne (hd' U₁.1 hU₁κ)
    have hk1b := (hasDerivAt_id' (0 : ℝ)).mul
      (hasDerivAt_deriv_surfaceLaplacian_quadPerturb hg hU₁g hU₂g hg_ne (hd' U₁.1 hU₁κ))
    have hk2a := (hasDerivAt_id' (0 : ℝ)).mul
      (hasDerivAt_surfaceLaplacian_quadPerturb hg hU₁g hU₂g hg_ne (hd' U₂.1 hU₂κ))
    have hk2b := (((hasDerivAt_id' (0 : ℝ)).pow 2).div_const 2).mul
      (hasDerivAt_deriv_surfaceLaplacian_quadPerturb hg hU₁g hU₂g hg_ne (hd' U₂.1 hU₂κ))
    change HasDerivAt (fun δ ↦ deriv (fun τ ↦
        curvGradIter (fun u ↦ g u + τ * U₁.2 u + τ ^ 2 / 2 * U₂.2 u)
          (fun u ↦ κ u + τ * U₁.1 u + τ ^ 2 / 2 * U₂.1 u) 2 s) δ)
      (curvGradVar₂ κ g U₁ 2 s + curvGradVar₁ κ g U₂ 2 s) 0
    refine (((hk0.add (hk1a.add hk1b)).add (hk2a.add hk2b)).congr_deriv ?_).congr_of_eventuallyEq
      heq1
    rw [hk1a.deriv]
    simp only [Pi.pow_apply, curvGradVar₂_two_apply, curvGradVar₁_two_apply, add_zero, one_mul,
      zero_pow two_ne_zero, zero_div, zero_mul, Nat.cast_ofNat]; ring

/-- Intrinsic $L^2(\mathbb{S})$ variational gradient
$\nabla_{\mathrm{I}} \mathcal{E} = (\partial_\kappa \mathcal{E}, \partial_g \mathcal{E})$. -/
noncomputable def localIntrinsicGrad (F : ℝ → ℝ → ℝ → ℝ) (κ g : ℝ → ℝ) : PairFn :=
  let f₂ := fun s ↦ densityPartial F 2 (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s)
  let f₁ := fun s ↦ densityPartial F 1 (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s)
  let f₀ := fun s ↦ densityPartial F 0 (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s)
  (fun s ↦ surfaceLaplacian g f₂ s - surfaceGrad g f₁ s + f₀ s,
   fun s ↦ (-f₂ s * surfaceLaplacian g κ s + surfaceGrad g f₂ s * surfaceGrad g κ s -
     f₁ s * surfaceGrad g κ s + F (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s)) / g s)
@[simp, grind =] lemma localIntrinsicGrad_fst_apply (F : ℝ → ℝ → ℝ → ℝ) (κ g : ℝ → ℝ) (s : ℝ) :
    (localIntrinsicGrad F κ g).1 s =
      surfaceLaplacian g
        (fun u ↦ densityPartial F 2 (surfaceLaplacian g κ u) (surfaceGrad g κ u) (κ u)) s -
      surfaceGrad g
        (fun u ↦ densityPartial F 1 (surfaceLaplacian g κ u) (surfaceGrad g κ u) (κ u)) s +
      densityPartial F 0 (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s) := rfl
@[simp, grind =] lemma localIntrinsicGrad_snd_apply (F : ℝ → ℝ → ℝ → ℝ) (κ g : ℝ → ℝ) (s : ℝ) :
    (localIntrinsicGrad F κ g).2 s =
      (-densityPartial F 2 (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s) *
          surfaceLaplacian g κ s +
        surfaceGrad g
          (fun u ↦ densityPartial F 2 (surfaceLaplacian g κ u) (surfaceGrad g κ u) (κ u)) s *
          surfaceGrad g κ s -
        densityPartial F 1 (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s) *
          surfaceGrad g κ s +
        F (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s)) / g s := rfl

/-- `ContDiff` regularity of the components of `localIntrinsicGrad`. -/
lemma contDiff_localIntrinsicGrad {n : WithTop ℕ∞} {F : ℝ → ℝ → ℝ → ℝ} {κ g : ℝ → ℝ}
    (hF : ContDiff ℝ (n + 3) (densityUncurry3 F)) (hκ : ContDiff ℝ (n + 4) κ)
    (hg : ContDiff ℝ (n + 3) g) (hg_ne : ∀ s, g s ≠ 0) :
    ContDiff ℝ n (localIntrinsicGrad F κ g).1 ∧
    ContDiff ℝ (n + 1) (localIntrinsicGrad F κ g).2 := by
  have h12 : (n + 1) + 1 ≤ n + 2 := by
    rw [add_assoc]; exact contDiff_n_add_le (a := 2) (b := 2) le_rfl
  have h21 : (n + 2) + 1 ≤ n + 3 := by
    rw [add_assoc]; exact contDiff_n_add_le (a := 3) (b := 3) le_rfl
  have h22 : (n + 2) + 2 ≤ n + 4 := by
    rw [add_assoc]; exact contDiff_n_add_le (a := 4) (b := 4) le_rfl
  have h12' : n + 1 ≤ n + 2 := contDiff_n_add_le (a := 1) (b := 2) (by norm_num)
  have h13' : n + 1 ≤ n + 3 := contDiff_n_add_le (a := 1) (b := 3) (by norm_num)
  have h23' : n + 2 ≤ n + 3 := contDiff_n_add_le (a := 2) (b := 3) (by norm_num)
  have h24' : n + 2 ≤ n + 4 := contDiff_n_add_le (a := 2) (b := 4) (by norm_num)
  have hq : ContDiff ℝ (n + 2) (surfaceLaplacian g κ) :=
    contDiff_surfaceLaplacian_of hg h21 hg_ne hκ h22
  have hp : ContDiff ℝ (n + 2) (surfaceGrad g κ) :=
    contDiff_surfaceGrad_of hg h23' hg_ne hκ (h21.trans (contDiff_n_add_le (by norm_num)))
  have hX : ContDiff ℝ (n + 2) (fun s ↦ (surfaceLaplacian g κ s, surfaceGrad g κ s, κ s)) :=
    hq.prodMk (hp.prodMk (hκ.of_le h24'))
  have hFi (i : Fin 3) : ContDiff ℝ (n + 2)
      (fun s ↦ densityPartial F i (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s)) :=
    (contDiff_densityPartial hF h21 i).comp hX
  have hgf₂ : ContDiff ℝ (n + 1) (surfaceGrad g
      fun u ↦ densityPartial F 2 (surfaceLaplacian g κ u) (surfaceGrad g κ u) (κ u)) :=
    contDiff_surfaceGrad_of hg h13' hg_ne (hFi 2) h12
  refine ⟨((contDiff_surfaceLaplacian_of hg h13' hg_ne (hFi 2) le_rfl).sub
    (contDiff_surfaceGrad_of hg (le_self_add (a := n) (b := 3)) hg_ne (hFi 1)
      h12')).add ((hFi 0).of_le le_self_add), ?_⟩
  have hq1 := hq.of_le h12'; have hp1 := hp.of_le h12'
  have hF1 := (hF.of_le h13').comp (hX.of_le h12')
  exact (((((hFi 2).of_le h12').neg.mul hq1).add (hgf₂.mul hp1)).sub
    (((hFi 1).of_le h12').mul hp1) |>.add hF1).div (hg.of_le h13') hg_ne

/-- Periodicity of the components of `localIntrinsicGrad` for $1$-periodic $(\kappa, g)$. -/
lemma periodic_localIntrinsicGrad {F : ℝ → ℝ → ℝ → ℝ} {κ g : ℝ → ℝ}
    (hκ : Periodic κ 1) (hg : Periodic g 1) :
    Periodic (localIntrinsicGrad F κ g).1 1 ∧ Periodic (localIntrinsicGrad F κ g).2 1 := by
  have hq := periodic_surfaceLaplacian hg hκ; have hp := periodic_surfaceGrad hg hκ
  have hFi (i : Fin 3) : Periodic
      (fun s ↦ densityPartial F i (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s)) 1 :=
    fun s ↦ by dsimp only; rw [hq s, hp s, hκ s]
  exact ⟨fun s ↦ by simp only [localIntrinsicGrad_fst_apply,
      periodic_surfaceLaplacian hg (hFi 2) s, periodic_surfaceGrad hg (hFi 1) s,
      hq s, hp s, hκ s],
    fun s ↦ by simp only [localIntrinsicGrad_snd_apply, periodic_surfaceGrad hg (hFi 2) s,
      hq s, hp s, hκ s, hg s]⟩

/-- Integration-by-parts identity equating the raw chain-rule first variation with the
$L^2(\mathbb{S}, \mathrm{d}\sigma)$ pairing against `localIntrinsicGrad`. -/
theorem localFirstVarRaw_eq_surfacePairInner {F : ℝ → ℝ → ℝ → ℝ} {κ g : ℝ → ℝ} {U₁ : PairFn}
    (hF : ContDiff ℝ 3 (densityUncurry3 F)) (hκ : ContDiff ℝ 4 κ) (hg : ContDiff ℝ 3 g)
    (hκ_per : Periodic κ 1) (hg_per : Periodic g 1) (hg_ne : ∀ s, g s ≠ 0)
    (hU₁κ : ContDiff ℝ 2 U₁.1) (hU₁κ_per : Periodic U₁.1 1)
    (hU₁g : ContDiff ℝ 1 U₁.2) (hU₁g_per : Periodic U₁.2 1) :
    surfaceIntegral g (fun s ↦
        (∑ i : Fin 3, densityPartial F i (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s) *
          curvGradVar₁ κ g U₁ i s) +
        F (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s) * (U₁.2 s / g s)) =
      surfacePairInner g (localIntrinsicGrad F κ g) U₁ := by
  let q := surfaceLaplacian g κ; let p := surfaceGrad g κ
  have hq : ContDiff ℝ 2 q := contDiff_surfaceLaplacian_of hg (by norm_num) hg_ne hκ (by norm_num)
  have hp : ContDiff ℝ 2 p := contDiff_surfaceGrad_of hg (by norm_num) hg_ne hκ (by norm_num)
  have hX : ContDiff ℝ 2 (fun s ↦ (q s, p s, κ s)) :=
    hq.prodMk (hp.prodMk (hκ.of_le (by norm_num)))
  have hq_per : Periodic q 1 := periodic_surfaceLaplacian hg_per hκ_per
  have hp_per : Periodic p 1 := periodic_surfaceGrad hg_per hκ_per
  let f₂ := fun s ↦ densityPartial F 2 (q s) (p s) (κ s)
  let f₁ := fun s ↦ densityPartial F 1 (q s) (p s) (κ s)
  let f₀ := fun s ↦ densityPartial F 0 (q s) (p s) (κ s)
  have hf₂ : ContDiff ℝ 2 f₂ := (contDiff_densityPartial hF (by norm_num) 2).comp hX
  have hf₁ : ContDiff ℝ 2 f₁ := (contDiff_densityPartial hF (by norm_num) 1).comp hX
  have hf₀ : ContDiff ℝ 2 f₀ := (contDiff_densityPartial hF (by norm_num) 0).comp hX
  have hf₂_per : Periodic f₂ 1 := fun s ↦ by dsimp [f₂]; rw [hq_per s, hp_per s, hκ_per s]
  have hf₁_per : Periodic f₁ 1 := fun s ↦ by dsimp [f₁]; rw [hq_per s, hp_per s, hκ_per s]
  let rgp := fun u ↦ (U₁.2 u / g u) * p u
  have hrgp : ContDiff ℝ 1 rgp :=
    (hU₁g.div (hg.of_le (by norm_num)) hg_ne).mul (hp.of_le (by norm_num))
  have hrgp_per : Periodic rgp 1 := fun u ↦ by dsimp [rgp]; rw [hU₁g_per u, hg_per u, hp_per u]
  have hibp₂ := surfaceInner_surfaceLaplacian_symm (hg.of_le (by norm_num)) hg_per hg_ne
    hf₂ hf₂_per hU₁κ hU₁κ_per
  have hibp_rgp := integral_ibp_surfaceGrad_eq_zero (hg.of_le (by norm_num)) hg_ne hrgp
    (hf₂.of_le (by norm_num)) hrgp_per hf₂_per
  have hibp₁ := integral_ibp_surfaceGrad_eq_zero (hg.of_le (by norm_num)) hg_ne
    (hU₁κ.of_le (by norm_num)) (hf₁.of_le (by norm_num)) hU₁κ_per hf₁_per
  have cL₂ := (contDiff_surfaceLaplacian_of (n := 0) hg (by norm_num) hg_ne hf₂
    (by norm_num)).continuous
  have cG₂ := (contDiff_surfaceGrad_of (n := 0) hg (by norm_num) hg_ne hf₂ (by norm_num)).continuous
  have cG₁ := (contDiff_surfaceGrad_of (n := 0) hg (by norm_num) hg_ne hf₁ (by norm_num)).continuous
  have cLU := (contDiff_surfaceLaplacian_of (n := 0) hg (by norm_num) hg_ne hU₁κ
    (by norm_num)).continuous
  have cGU := (contDiff_surfaceGrad_of (n := 0) hg (by norm_num) hg_ne hU₁κ
    (by norm_num)).continuous
  have cGr := (contDiff_surfaceGrad_of (n := 0) hg (by norm_num) hg_ne hrgp
    (by norm_num)).continuous
  have cF : Continuous (fun s ↦ F (q s) (p s) (κ s)) := hF.continuous.comp hX.continuous
  have hgc := hg.continuous; have hqc := hq.continuous; have hpc := hp.continuous
  have hf₂c := hf₂.continuous; have hf₁c := hf₁.continuous; have hf₀c := hf₀.continuous
  have hU₁κc := hU₁κ.continuous; have hU₁gc := hU₁g.continuous; have hrgpc := hrgp.continuous
  have ci {φ : ℝ → ℝ} (hφ : Continuous φ) : IntervalIntegrable φ volume 0 1 :=
    hφ.intervalIntegrable 0 1
  simp only [surfaceInner_def] at hibp₂
  simp only [surfaceIntegral_def, surfacePairInner_def, smul_eq_mul, Fin.sum_univ_three,
    curvGradVar₁_zero_apply, curvGradVar₁_one_apply, curvGradVar₁_two_apply,
    surfaceLaplacianVar₁_def, localIntrinsicGrad_fst_apply, localIntrinsicGrad_snd_apply]
  let lhs := fun s ↦ g s * ((f₀ s * U₁.1 s + f₁ s * (surfaceGrad g U₁.1 s -
      U₁.2 s / g s * p s) + f₂ s * (surfaceLaplacian g U₁.1 s +
      (-(U₁.2 s / g s) * q s - surfaceGrad g rgp s))) + F (q s) (p s) (κ s) * (U₁.2 s / g s))
  let rhs := fun s ↦ ((surfaceLaplacian g f₂ s - surfaceGrad g f₁ s + f₀ s) * U₁.1 s +
      (-f₂ s * q s + surfaceGrad g f₂ s * p s - f₁ s * p s + F (q s) (p s) (κ s)) / g s *
        U₁.2 s) * g s
  change (∫ s in (0 : ℝ)..1, lhs s) = ∫ s in (0 : ℝ)..1, rhs s
  refine integral_sub_eq_zero' (by dsimp [lhs]; fun_prop (disch := intro s; exact hg_ne s))
    (by dsimp [rhs]; fun_prop (disch := intro s; exact hg_ne s)) ?_
  have hsub : (fun s ↦ lhs s - rhs s) =
      fun s ↦ (f₂ s * surfaceLaplacian g U₁.1 s * g s - surfaceLaplacian g f₂ s * U₁.1 s * g s) -
        (surfaceGrad g rgp s * f₂ s + rgp s * surfaceGrad g f₂ s) * g s +
        (surfaceGrad g U₁.1 s * f₁ s + U₁.1 s * surfaceGrad g f₁ s) * g s := by
    ext s; dsimp [lhs, rhs, rgp]; field_simp [hg_ne s]; ring
  rw [hsub, intervalIntegral.integral_add (ci (by fun_prop)) (ci (by fun_prop)),
    intervalIntegral.integral_sub (ci (by fun_prop)) (ci (by fun_prop)),
    intervalIntegral.integral_sub (ci (by fun_prop)) (ci (by fun_prop))]
  linarith

private noncomputable def familyRawIntegrand (F : ℝ → ℝ → ℝ → ℝ) (κ g : ℝ → ℝ → ℝ)
    (t s : ℝ) : ℝ :=
  let κs := deriv (fun u ↦ κ u t) s
  let κss := deriv (fun u ↦ deriv (fun v ↦ κ v t) u) s
  let gs := deriv (fun u ↦ g u t) s
  g s t * F ((κss * g s t - κs * gs) / g s t ^ 3) (κs / g s t) (κ s t)

private lemma family_integrand_contDiffOn {n : WithTop ℕ∞} {F : ℝ → ℝ → ℝ → ℝ}
    {κ g : ℝ → ℝ → ℝ} {t₀ : ℝ} (hF : ContDiff ℝ n (densityUncurry3 F))
    (hκ : ContDiff ℝ (n + 2) (Function.uncurry κ)) (hg : ContDiff ℝ (n + 1) (Function.uncurry g))
    (hg_ne : ∀ s, g s t₀ ≠ 0) :
    ∃ ε > 0, ContDiffOn ℝ n (Function.uncurry (familyRawIntegrand F κ g))
        (Ioo (t₀ - ε) (t₀ + ε) ×ˢ Ioo (-1 : ℝ) 2) ∧
      (∀ t ∈ Icc (t₀ - ε) (t₀ + ε), ∀ s ∈ Icc (-1 : ℝ) 2,
        g s t * F (curvGradIter (fun u ↦ g u t) (fun u ↦ κ u t) 2 s)
          (curvGradIter (fun u ↦ g u t) (fun u ↦ κ u t) 1 s)
          (curvGradIter (fun u ↦ g u t) (fun u ↦ κ u t) 0 s) = familyRawIntegrand F κ g t s) ∧
      ((fun t ↦ localIntrinsicEnergy F (fun s ↦ κ s t) (fun s ↦ g s t)) =ᶠ[𝓝 t₀]
        fun t ↦ ∫ s in (0 : ℝ)..1, familyRawIntegrand F κ g t s) := by
  obtain ⟨ε, hε, hne⟩ := exists_nhds_time_ne_zero hg.continuous t₀ hg_ne
  have hsw : ContDiff ℝ ⊤ (fun x : ℝ × ℝ ↦ (x.2, x.1)) := contDiff_snd.prodMk contDiff_fst
  have h11 : (n + 1) + 1 ≤ n + 2 := by rw [add_assoc]; exact contDiff_n_add_le (by norm_num)
  have hκs := contDiff_partial_fst hκ h11
  have hκss := contDiff_partial_fst (f := fun s t ↦ deriv (fun v ↦ κ v t) s) hκs le_rfl
  have hgs := contDiff_partial_fst hg le_rfl
  have hκ_ts := (hκ.of_le le_self_add).comp (hsw.of_le le_top)
  have hg_ts := (hg.of_le le_self_add).comp (hsw.of_le le_top)
  have hκs_ts := (hκs.of_le le_self_add).comp (hsw.of_le le_top)
  have hκss_ts := hκss.comp (hsw.of_le le_top)
  have hgs_ts := hgs.comp (hsw.of_le le_top)
  have hne' : ∀ x ∈ Ioo (t₀ - ε) (t₀ + ε) ×ˢ Ioo (-1 : ℝ) 2, g x.2 x.1 ≠ 0 :=
    fun x hx ↦ hne x.1 ⟨hx.1.1.le, hx.1.2.le⟩ x.2 ⟨hx.2.1.le, hx.2.2.le⟩
  have hpR := hκs_ts.contDiffOn.div hg_ts.contDiffOn hne'
  have hqR := ((hκss_ts.contDiffOn.mul hg_ts.contDiffOn).sub
    (hκs_ts.contDiffOn.mul hgs_ts.contDiffOn)).div (hg_ts.contDiffOn.pow 3)
    (fun x hx ↦ pow_ne_zero 3 (hne' x hx))
  have hκ2 (t : ℝ) : ContDiff ℝ 2 (fun s ↦ κ s t) :=
    (hκ.of_le le_add_self).comp (contDiff_id.prodMk contDiff_const)
  have hg1 (t : ℝ) : ContDiff ℝ 1 (fun s ↦ g s t) :=
    (hg.of_le le_add_self).comp (contDiff_id.prodMk contDiff_const)
  have hpt (t : ℝ) (ht : t ∈ Icc (t₀ - ε) (t₀ + ε)) (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 2) :
      g s t * F (curvGradIter (fun u ↦ g u t) (fun u ↦ κ u t) 2 s)
        (curvGradIter (fun u ↦ g u t) (fun u ↦ κ u t) 1 s)
        (curvGradIter (fun u ↦ g u t) (fun u ↦ κ u t) 0 s) = familyRawIntegrand F κ g t s := by
    have hlap := surfaceLaplacian_apply_deriv ((hg1 t).differentiable one_ne_zero s)
      (hne t ht s hs) (((hκ2 t).deriv' (n := 1)).differentiable one_ne_zero s)
    simp only [familyRawIntegrand, curvGradIter_zero_apply, curvGradIter_one_apply,
      curvGradIter_two_apply, surfaceGrad_real_apply, hlap]
  refine ⟨ε, hε, hg_ts.contDiffOn.mul (hF.comp_contDiffOn
    (hqR.prodMk (hpR.prodMk hκ_ts.contDiffOn))), hpt, ?_⟩
  filter_upwards [Icc_mem_nhds (show t₀ - ε < t₀ by linarith) (show t₀ < t₀ + ε by linarith)]
    with t ht
  rw [localIntrinsicEnergy_def, surfaceIntegral_def]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have h01 : s ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using hs
  simpa [smul_eq_mul] using hpt t ht s ⟨by linarith [h01.1], by linarith [h01.2]⟩

/-- Chain-rule time derivative of `localIntrinsicEnergy` along a smooth family `(κ s t, g s t)`. -/
theorem hasDerivAt_localIntrinsicEnergy_family_raw {F : ℝ → ℝ → ℝ → ℝ} {κ g : ℝ → ℝ → ℝ} {t₀ : ℝ}
    (hF : ContDiff ℝ 1 (densityUncurry3 F)) (hκ : ContDiff ℝ 3 (Function.uncurry κ))
    (hg : ContDiff ℝ 2 (Function.uncurry g)) (hg_ne : ∀ s, g s t₀ ≠ 0) :
    let U₁ : PairFn := (fun s ↦ deriv (fun τ ↦ κ s τ) t₀, fun s ↦ deriv (fun τ ↦ g s τ) t₀)
    HasDerivAt (fun t ↦ localIntrinsicEnergy F (fun s ↦ κ s t) (fun s ↦ g s t))
      (surfaceIntegral (fun s ↦ g s t₀) (fun s ↦
        (∑ i : Fin 3, densityPartial F i (surfaceLaplacian (fun u ↦ g u t₀) (fun u ↦ κ u t₀) s)
          (surfaceGrad (fun u ↦ g u t₀) (fun u ↦ κ u t₀) s) (κ s t₀) *
          curvGradVar₁ (fun u ↦ κ u t₀) (fun u ↦ g u t₀) U₁ i s) +
        F (surfaceLaplacian (fun u ↦ g u t₀) (fun u ↦ κ u t₀) s)
          (surfaceGrad (fun u ↦ g u t₀) (fun u ↦ κ u t₀) s) (κ s t₀) * (U₁.2 s / g s t₀)))
      t₀ := by
  intro U₁
  let κs := fun t s ↦ deriv (fun u ↦ κ u t) s
  let κss := fun t s ↦ deriv (fun u ↦ deriv (fun v ↦ κ v t) u) s
  let gs := fun t s ↦ deriv (fun u ↦ g u t) s
  let pR := fun t s ↦ κs t s / g s t
  let qR := fun t s ↦ (κss t s * g s t - κs t s * gs t s) / g s t ^ 3
  obtain ⟨ε, hε, hΦ_cd, -, heq_E⟩ := family_integrand_contDiffOn (n := 1) hF
    (hκ.of_le (by norm_num)) (hg.of_le (by norm_num)) hg_ne
  have hκ_sl : ContDiff ℝ 3 (fun s ↦ κ s t₀) := hκ.comp (contDiff_id.prodMk contDiff_const)
  have hg_sl : ContDiff ℝ 2 (fun s ↦ g s t₀) := hg.comp (contDiff_id.prodMk contDiff_const)
  refine ((hasDerivAt_integral_of_contDiffOn hε hΦ_cd).congr_deriv ?_).congr_of_eventuallyEq heq_E
  rw [surfaceIntegral_def]
  have hκs_cd : ContDiff ℝ 2 (fun x : ℝ × ℝ ↦ κs x.2 x.1) := contDiff_partial_fst hκ (by norm_num)
  have hκss_cd : ContDiff ℝ 1 (fun x : ℝ × ℝ ↦ κss x.2 x.1) :=
    contDiff_partial_fst (f := fun s t ↦ deriv (fun v ↦ κ v t) s) hκs_cd (by norm_num)
  have hgs_cd : ContDiff ℝ 1 (fun x : ℝ × ℝ ↦ gs x.2 x.1) := contDiff_partial_fst hg (by norm_num)
  have hU₁κ : ContDiff ℝ 2 U₁.1 :=
    (contDiff_partial_snd hκ (by norm_num)).comp (contDiff_id.prodMk (contDiff_const (c := t₀)))
  have hU₁g : ContDiff ℝ 1 U₁.2 :=
    (contDiff_partial_snd hg (by norm_num)).comp (contDiff_id.prodMk (contDiff_const (c := t₀)))
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hd_κ : HasDerivAt (fun τ ↦ κ s τ) (U₁.1 s) t₀ :=
    (hasDerivAt_snd_of_hasFDerivAt
      (hκ.differentiable (by norm_num) (s, t₀)).hasFDerivAt).differentiableAt.hasDerivAt
  have hd_g : HasDerivAt (fun τ ↦ g s τ) (U₁.2 s) t₀ :=
    (hasDerivAt_snd_of_hasFDerivAt
      (hg.differentiable (by norm_num) (s, t₀)).hasFDerivAt).differentiableAt.hasDerivAt
  have hd_κs : HasDerivAt (fun τ ↦ κs τ s) (deriv U₁.1 s) t₀ := by
    rw [← partial_comm (hκ.of_le (by norm_num)) s t₀]
    exact (hasDerivAt_snd_of_hasFDerivAt (Φ := fun x y ↦ κs y x)
      (hκs_cd.differentiable (by norm_num) (s, t₀)).hasFDerivAt).differentiableAt.hasDerivAt
  have hd_gs : HasDerivAt (fun τ ↦ gs τ s) (deriv U₁.2 s) t₀ := by
    rw [← partial_comm hg s t₀]
    exact (hasDerivAt_snd_of_hasFDerivAt (Φ := fun x y ↦ gs y x)
      (hgs_cd.differentiable one_ne_zero (s, t₀)).hasFDerivAt).differentiableAt.hasDerivAt
  have hd_κss : HasDerivAt (fun τ ↦ κss τ s) (deriv (deriv U₁.1) s) t₀ := by
    have h2 : (fun u ↦ deriv (fun τ ↦ deriv (fun v ↦ κ v τ) u) t₀) = deriv U₁.1 :=
      funext fun u ↦ partial_comm (hκ.of_le (by norm_num)) u t₀
    rw [← h2, ← partial_comm (f := fun u τ ↦ κs τ u) hκs_cd s t₀]
    exact (hasDerivAt_snd_of_hasFDerivAt (Φ := fun x y ↦ κss y x)
      (hκss_cd.differentiable one_ne_zero (s, t₀)).hasFDerivAt).differentiableAt.hasDerivAt
  have hd_q : HasDerivAt (fun τ ↦ qR τ s) _ t₀ :=
    (((hd_κss.mul hd_g).sub (hd_κs.mul hd_gs)).div (hd_g.pow 3)
      (pow_ne_zero 3 (hg_ne s))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hd_p : HasDerivAt (fun τ ↦ pR τ s) _ t₀ :=
    (hd_κs.div hd_g (hg_ne s)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hd_Φ : HasDerivAt (fun τ ↦ familyRawIntegrand F κ g τ s) _ t₀ :=
    (hd_g.mul (hasDerivAt_comp3 (hF.differentiable one_ne_zero) hd_q hd_p hd_κ))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  rw [hd_Φ.deriv]
  have hq0 : qR t₀ s = surfaceLaplacian (fun u ↦ g u t₀) (fun u ↦ κ u t₀) s := by
    rw [surfaceLaplacian_apply_deriv (hg_sl.differentiable (by norm_num) s) (hg_ne s)
      (((hκ_sl.of_le (by norm_num)).deriv' (n := 1)).differentiable one_ne_zero s)]
  have hL1 := surfaceLaplacian_apply_deriv (hg_sl.differentiable (by norm_num) s) (hg_ne s)
    ((hU₁κ.deriv' (n := 1)).differentiable one_ne_zero s)
  have hLv1 := surfaceLaplacianVar₁_apply_deriv (hg_sl.differentiable (by norm_num) s)
    (hU₁g.differentiable one_ne_zero s) (hg_ne s)
    (((hκ_sl.of_le (by norm_num)).deriv' (n := 1)).differentiable one_ne_zero s)
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, hq0, pR, qR,
    Fin.sum_univ_three, curvGradVar₁_zero_apply, curvGradVar₁_one_apply, curvGradVar₁_two_apply,
    smul_eq_mul, hL1, hLv1, surfaceGrad_real_apply, κs, κss, gs, Nat.cast_ofNat]
  field_simp [hg_ne s]; ring

/-- Second time derivative of `localIntrinsicEnergy` along a smooth family `(κ s t, g s t)` by
differentiating twice under the integral sign. -/
theorem hasDerivAt_deriv_localIntrinsicEnergy_family_integral {F : ℝ → ℝ → ℝ → ℝ}
    {κ g : ℝ → ℝ → ℝ} {t₀ : ℝ} (hF : ContDiff ℝ 2 (densityUncurry3 F))
    (hκ : ContDiff ℝ 4 (Function.uncurry κ)) (hg : ContDiff ℝ 3 (Function.uncurry g))
    (hg_ne : ∀ s, g s t₀ ≠ 0) :
    HasDerivAt
      (fun t ↦ deriv (fun τ ↦ localIntrinsicEnergy F (fun s ↦ κ s τ) (fun s ↦ g s τ)) t)
      (∫ s in (0 : ℝ)..1, deriv (fun t ↦ deriv (fun τ ↦
        g s τ * F (curvGradIter (fun u ↦ g u τ) (fun u ↦ κ u τ) 2 s)
          (curvGradIter (fun u ↦ g u τ) (fun u ↦ κ u τ) 1 s)
          (curvGradIter (fun u ↦ g u τ) (fun u ↦ κ u τ) 0 s)) t) t₀) t₀ := by
  obtain ⟨ε, hε, hΦ_cd, hpt, heq_E⟩ := family_integrand_contDiffOn (n := 2) hF
    (hκ.of_le (by norm_num)) (hg.of_le (by norm_num)) hg_ne
  have heq_dE :
      (fun t ↦ deriv (fun τ ↦ localIntrinsicEnergy F (fun s ↦ κ s τ) (fun s ↦ g s τ)) t) =ᶠ[𝓝 t₀]
      fun t ↦ deriv (fun τ ↦ ∫ s in (0 : ℝ)..1, familyRawIntegrand F κ g τ s) t := by
    filter_upwards [heq_E.eventually_nhds] with t ht; exact EventuallyEq.deriv_eq ht
  refine ((hasDerivAt_deriv_integral_of_contDiffOn hε hΦ_cd).congr_of_eventuallyEq
    heq_dE).congr_deriv (intervalIntegral.integral_congr fun s hs ↦ ?_)
  have h01 : s ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using hs
  have hΦs : (fun τ ↦ familyRawIntegrand F κ g τ s) =ᶠ[𝓝 t₀] fun τ ↦
      g s τ * F (curvGradIter (fun u ↦ g u τ) (fun u ↦ κ u τ) 2 s)
        (curvGradIter (fun u ↦ g u τ) (fun u ↦ κ u τ) 1 s)
        (curvGradIter (fun u ↦ g u τ) (fun u ↦ κ u τ) 0 s) := by
    filter_upwards [Icc_mem_nhds (show t₀ - ε < t₀ by linarith) (show t₀ < t₀ + ε by linarith)]
      with τ hτ
    exact (hpt τ hτ s ⟨by linarith [h01.1], by linarith [h01.2]⟩).symm
  exact EventuallyEq.deriv_eq (by
    filter_upwards [hΦs.eventually_nhds] with t ht; exact EventuallyEq.deriv_eq ht)

/-- First variation of `localIntrinsicEnergy` along a quadratic path (chain-rule form). -/
theorem hasDerivAt_localIntrinsicEnergy_raw {F : ℝ → ℝ → ℝ → ℝ} {κ g : ℝ → ℝ} {U₁ U₂ : PairFn}
    (hF : ContDiff ℝ 1 (densityUncurry3 F)) (hκ : ContDiff ℝ 3 κ) (hg : ContDiff ℝ 2 g)
    (hg_ne : ∀ s, g s ≠ 0) (hU₁κ : ContDiff ℝ 3 U₁.1) (hU₁g : ContDiff ℝ 2 U₁.2)
    (hU₂κ : ContDiff ℝ 3 U₂.1) (hU₂g : ContDiff ℝ 2 U₂.2) :
    HasDerivAt (fun δ ↦ localIntrinsicEnergy F (fun s ↦ κ s + δ * U₁.1 s + δ ^ 2 / 2 * U₂.1 s)
        (fun s ↦ g s + δ * U₁.2 s + δ ^ 2 / 2 * U₂.2 s))
      (surfaceIntegral g (fun s ↦
        (∑ i : Fin 3, densityPartial F i (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s) *
          curvGradVar₁ κ g U₁ i s) +
        F (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s) * (U₁.2 s / g s))) 0 := by
  let κf := fun s δ ↦ κ s + δ * U₁.1 s + δ ^ 2 / 2 * U₂.1 s
  let gf := fun s δ ↦ g s + δ * U₁.2 s + δ ^ 2 / 2 * U₂.2 s
  have hκf : ContDiff ℝ 3 (Function.uncurry κf) :=
    ((hκ.comp contDiff_fst).add (contDiff_snd.mul (hU₁κ.comp contDiff_fst))).add
      (((contDiff_snd.pow 2).div_const 2).mul (hU₂κ.comp contDiff_fst))
  have hgf : ContDiff ℝ 2 (Function.uncurry gf) :=
    ((hg.comp contDiff_fst).add (contDiff_snd.mul (hU₁g.comp contDiff_fst))).add
      (((contDiff_snd.pow 2).div_const 2).mul (hU₂g.comp contDiff_fst))
  have hraw := hasDerivAt_localIntrinsicEnergy_family_raw (t₀ := 0) hF hκf hgf
    (by simpa [gf] using hg_ne)
  have hU₁eq : (fun s ↦ deriv (fun τ ↦ κf s τ) 0, fun s ↦ deriv (fun τ ↦ gf s τ) 0) = U₁ :=
    Prod.ext (funext fun s ↦ by
      simpa [κf] using (hasDerivAt_quadPoly (κ s) (U₁.1 s) (U₂.1 s) 0).deriv)
      (funext fun s ↦ by
      simpa [gf] using (hasDerivAt_quadPoly (g s) (U₁.2 s) (U₂.2 s) 0).deriv)
  have hg' (s : ℝ) : deriv (fun τ ↦ gf s τ) 0 = U₁.2 s := congrFun (congrArg Prod.snd hU₁eq) s
  dsimp only at hraw; rw [hU₁eq] at hraw
  refine hraw.congr_deriv ?_
  simp only [κf, gf, hg', zero_mul, add_zero, zero_pow two_ne_zero, zero_div]

/-- First variation of `localIntrinsicEnergy` in $L^2(\mathbb{S}, \mathrm{d}\sigma)$ form. -/
theorem hasDerivAt_localIntrinsicEnergy {F : ℝ → ℝ → ℝ → ℝ} {κ g : ℝ → ℝ} {U₁ : PairFn}
    (hF : ContDiff ℝ 3 (densityUncurry3 F)) (hκ : ContDiff ℝ 4 κ) (hg : ContDiff ℝ 3 g)
    (hκ_per : Periodic κ 1) (hg_per : Periodic g 1) (hg_ne : ∀ s, g s ≠ 0)
    (hU₁κ : ContDiff ℝ 3 U₁.1) (hU₁κ_per : Periodic U₁.1 1)
    (hU₁g : ContDiff ℝ 2 U₁.2) (hU₁g_per : Periodic U₁.2 1) :
    HasDerivAt
      (fun δ ↦ localIntrinsicEnergy F (fun s ↦ κ s + δ * U₁.1 s) (fun s ↦ g s + δ * U₁.2 s))
      (surfacePairInner g (localIntrinsicGrad F κ g) U₁) 0 := by
  have hraw := hasDerivAt_localIntrinsicEnergy_raw (U₁ := U₁) (U₂ := (fun _ ↦ 0, fun _ ↦ 0))
    (hF.of_le (by norm_num)) (hκ.of_le (by norm_num)) (hg.of_le (by norm_num)) hg_ne hU₁κ hU₁g
    contDiff_const contDiff_const
  simp only [mul_zero, add_zero] at hraw
  rwa [localFirstVarRaw_eq_surfacePairInner hF hκ hg hκ_per hg_per hg_ne
    (hU₁κ.of_le (by norm_num)) hU₁κ_per (hU₁g.of_le (by norm_num)) hU₁g_per] at hraw

end Papers.arxiv_2501_15342
