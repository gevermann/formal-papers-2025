module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen-Long Jin, Irene Martinez, "Monotone
   three-dimensional surface and equivalent formulations of the generalized bathtub model",
   arXiv:2505.10014 (v1), https://arxiv.org/abs/2505.10014v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Papers.arxiv_2505_10014.Defs
public import Papers.arxiv_2505_10014.MonotoneSurface

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# The $N$-Model, $C^1$ Regularity, and $K$-Model Equivalence

This module formalizes Section 2.2 of `arXiv:2505.10014v1` under standard Lean axioms. We derive
the spatial and temporal partial derivatives of the cumulative flow $N(t, x)$, prove the first-order
transport partial differential equation $\partial_t N - v(t)\partial_x N = f(t, x)$ together with
planar $C^1$ regularity of $N(t, x)$ on $(0, T) \times \mathbb{R}$, and establish the nonlocal
$N$-model and $K$-model formulations together with their bidirectional PDE equivalence.

## Main declarations

* `hasDerivAt_cumulFlow_space`, `hasDerivAt_cumulFlow_time`, `pde_cumulFlow_deriv`,
  `pde_cumulFlow_lemma`, `contDiffOn_networkTravelDist`, `contDiffOn_cumulFlow`,
  `contDiffOn_cumulFlow_of_contDiff`, `hasFDerivAt_cumulFlow`: first-order partial derivatives,
  transport identity $\partial_t N - v(t)\partial_x N = f(t, x)$, and planar $C^1$ regularity.
* `pde_N_model`, `partialFst_complement`, `partialSnd_complement`, `pde_K_model_iff_pde_N_model`,
  `pde_K_model`: the nonlocal $N$-model PDE, bidirectional equivalence with the $K$-model PDE for
  $K(t, x) = F(t) - N(t, x)$, and the resulting $K$-model equation for `remTrips`.

## Source correspondence

* `WA20-01_v13-arxiv.tex` (`arXiv:2505.10014v1`):
  * Section 2.2, Lemma 2.2, Eq. (8) (`\label{N-diff}`, lines 247–252):
    `hasDerivAt_cumulFlow_space`, `hasDerivAt_cumulFlow_time`, `pde_cumulFlow_deriv`,
    `pde_cumulFlow_lemma`, `contDiffOn_cumulFlow`.
  * Section 2.2, Eqs. (9)–(12) (`\label{NFD}`, lines 255–276): `pde_N_model`,
    `pde_K_model_iff_pde_N_model`,
    `pde_K_model`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Interval

namespace Papers.arxiv_2505_10014

/-! ### 1. Transport Lemma and $C^1$ Regularity of $N(t, x)$ -/

section TransportAndRegularity

private def shiftedRate (f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (s θ : ℝ) : ℝ :=
  enteringRate f φ s (θ - networkTravelDist v s)

private def shiftedDeriv (f : ℝ → ℝ) (φx : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (s θ : ℝ) : ℝ :=
  f s * φx s (θ - networkTravelDist v s)

private theorem continuousOn_shiftedRate {f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T))
    (hφ : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ))
    (hv : ContinuousOn v (Icc 0 T)) :
    ContinuousOn (Function.uncurry (shiftedRate f φ v)) (Icc 0 T ×ˢ univ) := by
  have hz := continuousOn_networkTravelDist hT hv
  set Ω₀ : Set (ℝ × ℝ) := Icc 0 T ×ˢ univ
  have hf₁ : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1) Ω₀ :=
    hf.comp continuousOn_fst fun _ (hp : _ ∈ Ω₀) ↦ hp.1
  have harg : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, p.2 - networkTravelDist v p.1)) Ω₀ :=
    continuousOn_fst.prodMk
      (continuousOn_snd.sub (hz.comp continuousOn_fst fun _ (hp : _ ∈ Ω₀) ↦ hp.1))
  exact hf₁.mul (hφ.comp harg fun _ (hp : _ ∈ Ω₀) ↦ ⟨hp.1, trivial⟩)

/-- Spatial partial derivative of cumulative flow $N(t, x)$ at any $t \in [0, T]$:
$\partial_x N(t, x) = F_0'(x + z(t)) +
\int_0^t f(s)\partial_x\phi(s, x + z(t) - z(s))\,\mathrm{d}s$. -/
theorem hasDerivAt_cumulFlow_space {F₀ f : ℝ → ℝ} {φ φx : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {T t x F₀' : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc 0 T)
    (hF₀ : HasDerivAt F₀ F₀' (x + networkTravelDist v t))
    (hf : ContinuousOn f (Icc 0 T))
    (hφ : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ))
    (hφx : ContinuousOn (Function.uncurry φx) (Icc 0 T ×ˢ univ))
    (hφ_deriv : ∀ s ∈ Icc 0 T, ∀ y : ℝ, HasDerivAt (φ s) (φx s y) y)
    (hv : ContinuousOn v (Icc 0 T)) :
    HasDerivAt (fun y ↦ cumulFlow F₀ f φ v t y)
      (F₀' + ∫ s in (0 : ℝ)..t, f s * φx s (x + networkTravelDist v t - networkTravelDist v s))
      x := by
  have hF_cont := continuousOn_shiftedRate hT hf hφ hv
  have hFx_cont : ContinuousOn (Function.uncurry (shiftedDeriv f φx v)) (Icc 0 T ×ˢ univ) :=
    continuousOn_shiftedRate hT hf hφx hv
  set θ₀ : ℝ := x + networkTravelDist v t
  have hbox : Icc 0 T ×ˢ Icc (θ₀ - 1) (θ₀ + 1) ⊆ Icc 0 T ×ˢ univ :=
    prod_mono Subset.rfl (subset_univ _)
  have hleib := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn
    (F := shiftedRate f φ v) (Ft := shiftedDeriv f φx v) (s := fun _ ↦ t)
    (A := 0) (B := T) (δ := 1) (a := 0) (t₀ := θ₀) (s' := 0)
    zero_lt_one (hF_cont.mono hbox) (hFx_cont.mono hbox)
    (fun s hs θ _ ↦ by
      have hd : HasDerivAt (fun τ ↦ τ - networkTravelDist v s) 1 θ :=
        (hasDerivAt_id θ).sub_const (networkTravelDist v s)
      exact (((hφ_deriv s hs (θ - networkTravelDist v s)).comp θ hd).const_mul (f s)).congr_deriv
        (by simp only [shiftedDeriv]; ring))
    (left_mem_Icc.mpr hT) (Filter.Eventually.of_forall fun _ ↦ ht) (hasDerivAt_const θ₀ t)
  simp only [mul_zero, zero_add, shiftedRate, shiftedDeriv] at hleib
  have hshift : HasDerivAt (fun y ↦ y + networkTravelDist v t) 1 x :=
    (hasDerivAt_id x).add_const (networkTravelDist v t)
  have h1 : HasDerivAt (fun y ↦ F₀ (y + networkTravelDist v t)) F₀' x :=
    (hF₀.comp x hshift).congr_deriv (mul_one _)
  have h2 : HasDerivAt
      (fun y ↦ ∫ s in (0 : ℝ)..t,
        enteringRate f φ s (y + networkTravelDist v t - networkTravelDist v s))
      (∫ s in (0 : ℝ)..t, f s * φx s (x + networkTravelDist v t - networkTravelDist v s)) x :=
    (HasDerivAt.comp
      (h₂ := fun θ ↦ ∫ s in (0 : ℝ)..t, enteringRate f φ s (θ - networkTravelDist v s))
      x hleib hshift).congr_deriv (mul_one _)
  exact h1.add h2

/-- Temporal partial derivative of cumulative flow $N(t, x)$ at an interior point $t \in (0, T)$:
$\partial_t N(t, x) = f(t, x) + v(t)\left(F_0'(x + z(t)) +
\int_0^t f(s)\partial_x\phi(s, x + z(t) - z(s))\,\mathrm{d}s\right)$. -/
theorem hasDerivAt_cumulFlow_time {F₀ f : ℝ → ℝ} {φ φx : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {T t x F₀' : ℝ} (hT : 0 ≤ T) (ht : t ∈ Ioo 0 T)
    (hF₀ : HasDerivAt F₀ F₀' (x + networkTravelDist v t))
    (hf : ContinuousOn f (Icc 0 T))
    (hφ : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ))
    (hφx : ContinuousOn (Function.uncurry φx) (Icc 0 T ×ˢ univ))
    (hφ_deriv : ∀ s ∈ Icc 0 T, ∀ y : ℝ, HasDerivAt (φ s) (φx s y) y)
    (hv : ContinuousOn v (Icc 0 T)) :
    HasDerivAt (fun τ ↦ cumulFlow F₀ f φ v τ x)
      (enteringRate f φ t x + v t *
        (F₀' + ∫ s in (0 : ℝ)..t, f s * φx s (x + networkTravelDist v t - networkTravelDist v s)))
      t := by
  set δ : ℝ := min t (T - t) / 2
  have hδ : 0 < δ := half_pos (lt_min ht.1 (sub_pos.mpr ht.2))
  have hδ_left : δ ≤ t / 2 := by dsimp [δ]; linarith [min_le_left t (T - t)]
  have hδ_right : δ ≤ (T - t) / 2 := by dsimp [δ]; linarith [min_le_right t (T - t)]
  have hsub_Ioo : Icc (t - δ) (t + δ) ⊆ Ioo 0 T := fun τ hτ ↦
    ⟨by linarith [hτ.1, ht.1], by linarith [hτ.2, ht.2]⟩
  have hsub_Icc : Icc (t - δ) (t + δ) ⊆ Icc 0 T := hsub_Ioo.trans Ioo_subset_Icc_self
  have hz_cont := continuousOn_networkTravelDist hT hv
  set S : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc (t - δ) (t + δ)
  set F : ℝ → ℝ → ℝ := fun s τ ↦
    enteringRate f φ s (x + networkTravelDist v τ - networkTravelDist v s)
  set Ft : ℝ → ℝ → ℝ := fun s τ ↦
    f s * φx s (x + networkTravelDist v τ - networkTravelDist v s) * v τ
  have harg : ContinuousOn
      (fun p : ℝ × ℝ ↦ (p.1, x + networkTravelDist v p.2 - networkTravelDist v p.1)) S :=
    continuousOn_fst.prodMk
      ((continuousOn_const.add
        (hz_cont.comp continuousOn_snd fun _ (hp : _ ∈ S) ↦ hsub_Icc hp.2)).sub
        (hz_cont.comp continuousOn_fst fun _ (hp : _ ∈ S) ↦ hp.1))
  have hF_cont : ContinuousOn (Function.uncurry F) S :=
    (hf.comp continuousOn_fst fun _ (hp : _ ∈ S) ↦ hp.1).mul
      (hφ.comp harg fun _ (hp : _ ∈ S) ↦ ⟨hp.1, trivial⟩)
  have hFt_cont : ContinuousOn (Function.uncurry Ft) S :=
    ((hf.comp continuousOn_fst fun _ (hp : _ ∈ S) ↦ hp.1).mul
      (hφx.comp harg fun _ (hp : _ ∈ S) ↦ ⟨hp.1, trivial⟩)).mul
      (hv.comp continuousOn_snd fun _ (hp : _ ∈ S) ↦ hsub_Icc hp.2)
  have hleib := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn
    (F := F) (Ft := Ft) (s := fun τ ↦ τ) (A := 0) (B := T) (δ := δ) (a := 0) (t₀ := t) (s' := 1)
    hδ hF_cont hFt_cont
    (fun s hs τ hτ ↦ by
      have hz_d :
          HasDerivAt (fun u ↦ x + networkTravelDist v u - networkTravelDist v s) (v τ) τ :=
        ((hasDerivAt_networkTravelDist hT hv (hsub_Ioo hτ)).const_add x).sub_const _
      exact (((hφ_deriv s hs _).comp τ hz_d).const_mul (f s)).congr_deriv (by ring))
    (left_mem_Icc.mpr hT) (Icc_mem_nhds ht.1 ht.2) (hasDerivAt_id t)
  have hleib' : HasDerivAt
      (fun τ ↦ ∫ s in (0 : ℝ)..τ,
        enteringRate f φ s (x + networkTravelDist v τ - networkTravelDist v s))
      (enteringRate f φ t x + v t * ∫ s in (0 : ℝ)..t,
        f s * φx s (x + networkTravelDist v t - networkTravelDist v s)) t := by
    refine hleib.congr_deriv ?_
    simp only [F, Ft, add_sub_cancel_right, mul_one]
    rw [intervalIntegral.integral_mul_const, mul_comm]
  have h1 : HasDerivAt (fun τ ↦ F₀ (x + networkTravelDist v τ)) (F₀' * v t) t :=
    hF₀.comp t ((hasDerivAt_networkTravelDist hT hv ht).const_add x)
  exact (h1.add hleib').congr_deriv (by ring)

/-- Explicit `HasDerivAt` form of the transport identity for $N(t, x)$: if $N_t$ and $N_x$ are the
time and space derivatives from `hasDerivAt_cumulFlow_time` and `hasDerivAt_cumulFlow_space`, then
$N_t - v(t) N_x = f(t, x)$. -/
theorem pde_cumulFlow_deriv {F₀ f : ℝ → ℝ} {φ φx : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {T t x F₀' Nt Nx : ℝ} (hT : 0 ≤ T) (ht : t ∈ Ioo 0 T)
    (hF₀ : HasDerivAt F₀ F₀' (x + networkTravelDist v t))
    (hf : ContinuousOn f (Icc 0 T))
    (hφ : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ))
    (hφx : ContinuousOn (Function.uncurry φx) (Icc 0 T ×ˢ univ))
    (hφ_deriv : ∀ s ∈ Icc 0 T, ∀ y : ℝ, HasDerivAt (φ s) (φx s y) y)
    (hv : ContinuousOn v (Icc 0 T))
    (hNt : HasDerivAt (fun τ ↦ cumulFlow F₀ f φ v τ x) Nt t)
    (hNx : HasDerivAt (fun y ↦ cumulFlow F₀ f φ v t y) Nx x) :
    Nt - v t * Nx = enteringRate f φ t x := by
  rw [hNt.unique (hasDerivAt_cumulFlow_time hT ht hF₀ hf hφ hφx hφ_deriv hv),
    hNx.unique (hasDerivAt_cumulFlow_space hT (Ioo_subset_Icc_self ht) hF₀ hf hφ hφx hφ_deriv hv)]
  ring

/-- Planar partial-derivative transport equation for the cumulative flow $N(t, x)$:
$\partial_t N(t, x) - v(t)\partial_x N(t, x) = f(t, x)$ for $t \in (0, T)$. -/
theorem pde_cumulFlow_lemma {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {T t x : ℝ}
    (hT : 0 ≤ T) (ht : t ∈ Ioo 0 T)
    (hF₀ : DifferentiableAt ℝ F₀ (x + networkTravelDist v t))
    (hf : ContinuousOn f (Icc 0 T))
    (hφ : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ))
    (hφx : ContinuousOn (partialSnd (Function.uncurry φ)) (Icc 0 T ×ˢ univ))
    (hφ_diff : ∀ s ∈ Icc 0 T, ∀ y : ℝ, DifferentiableAt ℝ (φ s) y)
    (hv : ContinuousOn v (Icc 0 T)) :
    partialFst (Function.uncurry (cumulFlow F₀ f φ v)) (t, x) -
      v t * partialSnd (Function.uncurry (cumulFlow F₀ f φ v)) (t, x) =
      enteringRate f φ t x := by
  have hφx' : ContinuousOn
      (Function.uncurry fun s y ↦ partialSnd (Function.uncurry φ) (s, y))
      (Icc 0 T ×ˢ univ) := hφx.congr fun ⟨_, _⟩ _ ↦ rfl
  have hφ_deriv : ∀ s ∈ Icc 0 T, ∀ y : ℝ,
      HasDerivAt (φ s) (partialSnd (Function.uncurry φ) (s, y)) y :=
    fun s hs y ↦ (hφ_diff s hs y).hasDerivAt
  have hNt := hasDerivAt_cumulFlow_time hT ht hF₀.hasDerivAt hf hφ hφx' hφ_deriv hv
  have hNx := hasDerivAt_cumulFlow_space hT (Ioo_subset_Icc_self ht) hF₀.hasDerivAt hf hφ hφx'
    hφ_deriv hv
  change deriv (fun τ ↦ cumulFlow F₀ f φ v τ x) t - v t * deriv (cumulFlow F₀ f φ v t) x = _
  rw [hNt.deriv, hNx.deriv]
  ring

/-- When $v$ is continuous on $[0, T]$ ($0 \le T$), `networkTravelDist v` is $C^1$ on $(0, T)$. -/
theorem contDiffOn_networkTravelDist {v : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hv : ContinuousOn v (Icc 0 T)) :
    ContDiffOn ℝ 1 (networkTravelDist v) (Ioo 0 T) := by
  have h1 : (1 : WithTop ℕ∞) = (0 : ℕ∞) + 1 := rfl
  rw [h1, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun t ht ↦
      (hasDerivAt_networkTravelDist hT hv ht).differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
  exact contDiffOn_zero.mpr
    ((hv.mono Ioo_subset_Icc_self).congr fun t ht ↦ (hasDerivAt_networkTravelDist hT hv ht).deriv)

private theorem continuousOn_integral_param {G : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hG : ContinuousOn (Function.uncurry G) (Icc 0 T ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.1, G s p.2) (Ioo 0 T ×ˢ univ) := by
  intro ⟨t₀, θ₀⟩ ⟨ht₀, _⟩
  refine ContinuousAt.continuousWithinAt ?_
  set K : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc (θ₀ - 1) (θ₀ + 1)
  have hG_K : ContinuousOn (Function.uncurry G) K :=
    hG.mono (prod_mono Subset.rfl (subset_univ _))
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hG_K
  have hslice_cont : ContinuousOn (fun θ ↦ ∫ s in (0 : ℝ)..t₀, G s θ) (Icc (θ₀ - 1) (θ₀ + 1)) :=
    intervalIntegral.continuousOn_integral_upper_of_continuousOn hG_K (left_mem_Icc.mpr hT)
      continuousOn_const fun _ _ ↦ Ioo_subset_Icc_self ht₀
  have hθ_nhds : Icc (θ₀ - 1) (θ₀ + 1) ∈ 𝓝 θ₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hθ_at : ContinuousAt (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..t₀, G s p.2) (t₀, θ₀) :=
    ContinuousAt.comp (g := fun θ ↦ ∫ s in (0 : ℝ)..t₀, G s θ)
      (hslice_cont.continuousAt hθ_nhds) continuous_snd.continuousAt
  have htail : Tendsto (fun p : ℝ × ℝ ↦ ∫ s in t₀..p.1, G s p.2) (𝓝 (t₀, θ₀)) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun p : ℝ × ℝ ↦ M * |p.1 - t₀|) ?_ ?_
    · filter_upwards [prod_mem_nhds (Icc_mem_nhds ht₀.1 ht₀.2) hθ_nhds] with ⟨t, θ⟩ ⟨ht, hθ⟩
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
        hM (s, θ) ⟨uIcc_subset_Icc (Ioo_subset_Icc_self ht₀) ht (uIoc_subset_uIcc hs), hθ⟩
    · have hc : Continuous (fun p : ℝ × ℝ ↦ M * |p.1 - t₀|) :=
        continuous_const.mul (continuous_abs.comp (continuous_fst.sub continuous_const))
      simpa using hc.continuousAt (x := (t₀, θ₀)) |>.tendsto
  have heq : (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.1, G s p.2) =ᶠ[𝓝 (t₀, θ₀)]
      fun p : ℝ × ℝ ↦ (∫ s in (0 : ℝ)..t₀, G s p.2) + ∫ s in t₀..p.1, G s p.2 := by
    filter_upwards [prod_mem_nhds (Icc_mem_nhds ht₀.1 ht₀.2) univ_mem] with ⟨t, θ⟩ ⟨ht, _⟩
    have hsc : ContinuousOn (fun s ↦ G s θ) (Icc 0 T) :=
      hG.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, trivial⟩
    have h1 : IntervalIntegrable (fun s ↦ G s θ) volume 0 t₀ :=
      (hsc.mono (uIcc_subset_Icc (left_mem_Icc.mpr hT)
        (Ioo_subset_Icc_self ht₀))).intervalIntegrable
    have h2 : IntervalIntegrable (fun s ↦ G s θ) volume t₀ t :=
      (hsc.mono (uIcc_subset_Icc (Ioo_subset_Icc_self ht₀) ht)).intervalIntegrable
    exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
  have hlim : Tendsto (fun p : ℝ × ℝ ↦ (∫ s in (0 : ℝ)..t₀, G s p.2) + ∫ s in t₀..p.1, G s p.2)
      (𝓝 (t₀, θ₀)) (𝓝 (∫ s in (0 : ℝ)..t₀, G s θ₀)) := by
    simpa using hθ_at.tendsto.add htail
  exact hlim.congr' heq.symm

private theorem exists_uIcc_hasDerivAt_eq {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≠ b)
    (hd : ∀ y ∈ uIcc a b, HasDerivAt g (g' y) y) :
    ∃ ξ ∈ uIcc a b, g b - g a = g' ξ * (b - a) := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hc : ContinuousOn g (Icc a b) := fun y hy ↦
      (hd y (by rwa [uIcc_of_le hlt.le])).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt hc
      fun y hy ↦ hd y (by rw [uIcc_of_le hlt.le]; exact Ioo_subset_Icc_self hy)
    refine ⟨ξ, by rw [uIcc_of_le hlt.le]; exact Ioo_subset_Icc_self hξ, ?_⟩
    have hmul := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope
    linarith
  · have hc : ContinuousOn g (Icc b a) := fun y hy ↦
      (hd y (by rwa [uIcc_of_ge hgt.le])).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hgt hc
      fun y hy ↦ hd y (by rw [uIcc_of_ge hgt.le]; exact Ioo_subset_Icc_self hy)
    refine ⟨ξ, by rw [uIcc_of_ge hgt.le]; exact Ioo_subset_Icc_self hξ, ?_⟩
    have hmul := (eq_div_iff (sub_ne_zero.mpr hgt.ne')).mp hslope
    linarith

private theorem hasFDerivAt_of_partials_on_open {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F P Q : ℝ × ℝ → ℝ} {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ Ω)
    (hP : HasDerivAt (fun τ ↦ F (τ, p₀.2)) (P p₀) p₀.1)
    (hQ : ∀ p ∈ Ω, HasDerivAt (fun y ↦ F (p.1, y)) (Q p) p.2)
    (hQ_cont : ContinuousAt Q p₀) :
    HasFDerivAt F
      (P p₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + Q p₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ := by
  rcases p₀ with ⟨t₀, x₀⟩
  have h1_fderiv : HasFDerivAt (fun p : ℝ × ℝ ↦ F (p.1, x₀))
      (P (t₀, x₀) • ContinuousLinearMap.fst ℝ ℝ ℝ) (t₀, x₀) := by
    have hL : ContinuousLinearMap.toSpanSingleton ℝ (P (t₀, x₀)) ∘L
        ContinuousLinearMap.fst ℝ ℝ ℝ = P (t₀, x₀) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
      ext <;> simp
    have hcomp := hP.hasFDerivAt.comp (t₀, x₀) (hasFDerivAt_fst (𝕜 := ℝ))
    rwa [hL] at hcomp
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hR1 := hasFDerivAt_iff_isLittleO_nhds_zero.mp h1_fderiv
  simp only [Prod.fst_add, smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul] at hR1
  have hR2 : (fun w : ℝ × ℝ ↦ F (t₀ + w.1, x₀ + w.2) - F (t₀ + w.1, x₀) - Q (t₀, x₀) * w.2)
      =o[𝓝 (0 : ℝ × ℝ)] (fun w : ℝ × ℝ ↦ w) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hp₀)
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousAt_iff.mp hQ_cont c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) (lt_min hδ₁ hδ₂)] with w hw
    have hw_norm : ‖w‖ < min δ₁ δ₂ := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hdist_u : ∀ y ∈ uIcc x₀ (x₀ + w.2), dist (t₀ + w.1, y) (t₀, x₀) < min δ₁ δ₂ :=
      fun y hy ↦ by
        have h1lt : dist (t₀ + w.1) t₀ < min δ₁ δ₂ := by
          simpa [Real.dist_eq] using (norm_fst_le w).trans_lt hw_norm
        have hle : |y - x₀| ≤ |w.2| := by
          rcases le_total x₀ (x₀ + w.2) with hle | hle
          · rw [uIcc_of_le hle] at hy
            rw [abs_of_nonneg (by linarith [hy.1]), abs_of_nonneg (by linarith)]
            linarith [hy.2]
          · rw [uIcc_of_ge hle] at hy
            rw [abs_of_nonpos (by linarith [hy.2]), abs_of_nonpos (by linarith)]
            linarith [hy.1]
        exact max_lt h1lt ((Real.dist_eq y x₀ ▸ hle).trans_lt ((norm_snd_le w).trans_lt hw_norm))
    by_cases hw2 : w.2 = 0
    · rw [hw2, add_zero, sub_self, mul_zero, sub_zero, norm_zero]
      positivity
    · obtain ⟨ξ, hξ, hmv⟩ := exists_uIcc_hasDerivAt_eq
        (g := fun z ↦ F (t₀ + w.1, z)) (g' := fun z ↦ Q (t₀ + w.1, z))
        (a := x₀) (b := x₀ + w.2) (by intro h; exact hw2 (by linarith))
        fun y hy ↦ hQ (t₀ + w.1, y) (hball₁ ((hdist_u y hy).trans_le (min_le_left _ _)))
      have hdiff_eq : F (t₀ + w.1, x₀ + w.2) - F (t₀ + w.1, x₀) - Q (t₀, x₀) * w.2 =
          (Q (t₀ + w.1, ξ) - Q (t₀, x₀)) * w.2 := by linarith
      have hQlt := hball₂ ((hdist_u ξ hξ).trans_le (min_le_right _ _))
      have hQle : |Q (t₀ + w.1, ξ) - Q (t₀, x₀)| ≤ c :=
        le_of_lt (by simpa [Real.dist_eq] using hQlt)
      rw [hdiff_eq, Real.norm_eq_abs, abs_mul]
      calc
        |Q (t₀ + w.1, ξ) - Q (t₀, x₀)| * |w.2| ≤ c * |w.2| :=
          mul_le_mul_of_nonneg_right hQle (abs_nonneg _)
        _ ≤ c * ‖w‖ := mul_le_mul_of_nonneg_left (norm_snd_le w) hc.le
  refine (hR1.add hR2).congr_left ?_
  rintro ⟨w₁, w₂⟩
  simp only [Prod.mk_add_mk, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

/-- Planar $C^1$ regularity of the cumulative flow $N(t, x)$ on $(0, T) \times \mathbb{R}$ when
$F_0$ is $C^1$, $f$ and $v$ are continuous on $[0, T]$, and $\phi$ together with its spatial
partial derivative are continuous on $[0, T] \times \mathbb{R}$. -/
theorem contDiffOn_cumulFlow {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hF₀ : ContDiff ℝ 1 F₀) (hf : ContinuousOn f (Icc 0 T))
    (hφ : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ))
    (hφx : ContinuousOn (partialSnd (Function.uncurry φ)) (Icc 0 T ×ˢ univ))
    (hφ_diff : ∀ s ∈ Icc 0 T, ∀ y : ℝ, DifferentiableAt ℝ (φ s) y)
    (hv : ContinuousOn v (Icc 0 T)) :
    ContDiffOn ℝ 1 (Function.uncurry (cumulFlow F₀ f φ v)) (Ioo 0 T ×ˢ univ) := by
  set Ω : Set (ℝ × ℝ) := Ioo 0 T ×ˢ univ
  have hΩ : IsOpen Ω := isOpen_Ioo.prod isOpen_univ
  set φx : ℝ → ℝ → ℝ := fun s y ↦ partialSnd (Function.uncurry φ) (s, y)
  have hφx' : ContinuousOn (Function.uncurry φx) (Icc 0 T ×ˢ univ) :=
    hφx.congr fun ⟨_, _⟩ _ ↦ rfl
  have hφ_deriv : ∀ s ∈ Icc 0 T, ∀ y : ℝ, HasDerivAt (φ s) (φx s y) y :=
    fun s hs y ↦ (hφ_diff s hs y).hasDerivAt
  have hF₀_diff : Differentiable ℝ F₀ := hF₀.differentiable one_ne_zero
  have hF₀'_cont : Continuous (deriv F₀) := hF₀.continuous_deriv le_rfl
  set Q : ℝ × ℝ → ℝ := fun p ↦ deriv F₀ (p.2 + networkTravelDist v p.1) +
    ∫ s in (0 : ℝ)..p.1, shiftedDeriv f φx v s (p.2 + networkTravelDist v p.1)
  set P : ℝ × ℝ → ℝ := fun p ↦ enteringRate f φ p.1 p.2 + v p.1 * Q p
  have hz_cont : ContinuousOn (networkTravelDist v) (Ioo 0 T) :=
    (continuousOn_networkTravelDist hT hv).mono Ioo_subset_Icc_self
  have hcoord : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, p.2 + networkTravelDist v p.1)) Ω :=
    continuousOn_fst.prodMk
      (continuousOn_snd.add (hz_cont.comp continuousOn_fst fun _ (hp : _ ∈ Ω) ↦ hp.1))
  have hQ_cont : ContinuousOn Q Ω :=
    (hF₀'_cont.continuousOn.comp
      (continuousOn_snd.add (hz_cont.comp continuousOn_fst fun _ (hp : _ ∈ Ω) ↦ hp.1))
      fun _ _ ↦ mem_univ _).add
      ((continuousOn_integral_param hT (continuousOn_shiftedRate hT hf hφx' hv)).comp
        hcoord fun _ (hp : _ ∈ Ω) ↦ ⟨hp.1, trivial⟩)
  have hP_cont : ContinuousOn P Ω :=
    ((hf.comp continuousOn_fst fun _ (hp : _ ∈ Ω) ↦ Ioo_subset_Icc_self hp.1).mul
      (hφ.comp continuousOn_id fun _ (hp : _ ∈ Ω) ↦ ⟨Ioo_subset_Icc_self hp.1, trivial⟩)).add
      ((hv.comp continuousOn_fst fun _ (hp : _ ∈ Ω) ↦ Ioo_subset_Icc_self hp.1).mul hQ_cont)
  have hfderiv : ∀ p ∈ Ω, HasFDerivAt (Function.uncurry (cumulFlow F₀ f φ v))
      (P p • ContinuousLinearMap.fst ℝ ℝ ℝ + Q p • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    fun p hp ↦ hasFDerivAt_of_partials_on_open hΩ hp
      (hasDerivAt_cumulFlow_time hT hp.1 (hF₀_diff _).hasDerivAt hf hφ hφx' hφ_deriv hv)
      (fun q hq ↦ hasDerivAt_cumulFlow_space hT (Ioo_subset_Icc_self hq.1)
        (hF₀_diff _).hasDerivAt hf hφ hφx' hφ_deriv hv)
      (hQ_cont.continuousAt (hΩ.mem_nhds hp))
  have h1 : (1 : WithTop ℕ∞) = (0 : ℕ∞) + 1 := rfl
  rw [h1, contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
  refine ⟨fun p hp ↦ (hfderiv p hp).differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
  exact contDiffOn_zero.mpr
    (((hP_cont.smul continuousOn_const).add (hQ_cont.smul continuousOn_const)).congr
      fun p hp ↦ (hfderiv p hp).fderiv)

/-- Convenience form of `contDiffOn_cumulFlow` when both $F_0$ and $(s, y) \mapsto \phi(s, y)$
are globally $C^1$. -/
theorem contDiffOn_cumulFlow_of_contDiff {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hF₀ : ContDiff ℝ 1 F₀) (hf : ContinuousOn f (Icc 0 T))
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) (hv : ContinuousOn v (Icc 0 T)) :
    ContDiffOn ℝ 1 (Function.uncurry (cumulFlow F₀ f φ v)) (Ioo 0 T ×ˢ univ) := by
  have hφ_on : ContDiffOn ℝ 1 (Function.uncurry φ) univ := hφ.contDiffOn
  have hφx_cd : ContDiffOn ℝ (0 : WithTop ℕ∞) (partialSnd (Function.uncurry φ)) univ :=
    hφ_on.partialSnd isOpen_univ
  refine contDiffOn_cumulFlow hT hF₀ hf hφ.continuous.continuousOn
    ((contDiffOn_zero.mp hφx_cd).mono (subset_univ _)) (fun s _ y ↦ ?_) hv
  exact hφ_on.differentiableAt_snd isOpen_univ le_rfl (p := (s, y)) trivial

/-- Explicit Fréchet derivative of `Function.uncurry (cumulFlow F₀ f φ v)` at any interior point
$(t, x) \in (0, T) \times \mathbb{R}$. -/
theorem hasFDerivAt_cumulFlow {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {T t x : ℝ}
    (hT : 0 ≤ T) (ht : t ∈ Ioo 0 T) (hF₀ : ContDiff ℝ 1 F₀) (hf : ContinuousOn f (Icc 0 T))
    (hφ : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ))
    (hφx : ContinuousOn (partialSnd (Function.uncurry φ)) (Icc 0 T ×ˢ univ))
    (hφ_diff : ∀ s ∈ Icc 0 T, ∀ y : ℝ, DifferentiableAt ℝ (φ s) y)
    (hv : ContinuousOn v (Icc 0 T)) :
    HasFDerivAt (Function.uncurry (cumulFlow F₀ f φ v))
      (partialFst (Function.uncurry (cumulFlow F₀ f φ v)) (t, x) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        partialSnd (Function.uncurry (cumulFlow F₀ f φ v)) (t, x) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)
      (t, x) :=
  (contDiffOn_cumulFlow hT hF₀ hf hφ hφx hφ_diff hv).hasFDerivAt_of_partial_real
    (isOpen_Ioo.prod isOpen_univ) ⟨ht, trivial⟩

end TransportAndRegularity

/-! ### 2. The $N$-Model and $K$-Model Formulations and Their Equivalence -/

section NAndKModels

/-- The nonlocal $N$-model partial differential equation: under the NFD speed-density closure
$v(t) = V(\lambda(t) / L)$, `cumulFlow` satisfies
$\partial_t N(t, x) - V((F(t) - N(t, 0)) / L)\,\partial_x N(t, x) = \partial_t F(t, x)$. -/
theorem pde_N_model {V : ℝ → ℝ} {L F₀_inf : ℝ} {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {T t x : ℝ} (hT : 0 ≤ T) (ht : t ∈ Ioo 0 T)
    (hNFD : IsNFDClosed V L F₀_inf F₀ f φ v (Ioo 0 T))
    (hF₀ : DifferentiableAt ℝ F₀ (x + networkTravelDist v t))
    (hf : ContinuousOn f (Icc 0 T))
    (hφ : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ))
    (hφx : ContinuousOn (partialSnd (Function.uncurry φ)) (Icc 0 T ×ˢ univ))
    (hφ_diff : ∀ s ∈ Icc 0 T, ∀ y : ℝ, DifferentiableAt ℝ (φ s) y)
    (hv : ContinuousOn v (Icc 0 T)) :
    partialFst (Function.uncurry (cumulFlow F₀ f φ v)) (t, x) -
      V ((totalEntering F₀_inf f t - cumulFlow F₀ f φ v t 0) / L) *
        partialSnd (Function.uncurry (cumulFlow F₀ f φ v)) (t, x) =
      partialFst (Function.uncurry (cumulDemand F₀ f φ)) (t, x) := by
  have hv_eq : v t = V ((totalEntering F₀_inf f t - cumulFlow F₀ f φ v t 0) / L) := by
    simpa [activeTrips_apply, completedTrips_apply] using hNFD t ht
  have hfφ_cont : ContinuousOn (fun s ↦ enteringRate f φ s x) (Icc 0 T) :=
    hf.mul (hφ.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, trivial⟩)
  rw [← hv_eq, partialFst_cumulDemand hT hfφ_cont ht]
  exact pde_cumulFlow_lemma hT ht hF₀ hf hφ hφx hφ_diff hv

/-- Time partial derivative of a complement surface $K(s, y) = F(s) - N(s, y)$:
$\partial_t K(t, x) = f(t) - \partial_t N(t, x)$. -/
theorem partialFst_complement {F₀_inf : ℝ} {f : ℝ → ℝ} {N K : ℝ → ℝ → ℝ} {T t x : ℝ}
    (hT : 0 ≤ T) (ht : t ∈ Ioo 0 T) (hf : ContinuousOn f (Icc 0 T))
    (hKN : ∀ s y, K s y = totalEntering F₀_inf f s - N s y)
    (hNt : DifferentiableAt ℝ (fun s ↦ N s x) t) :
    partialFst (Function.uncurry K) (t, x) = f t - partialFst (Function.uncurry N) (t, x) := by
  have heq : (fun s ↦ K s x) = fun s ↦ totalEntering F₀_inf f s - N s x :=
    funext fun s ↦ hKN s x
  have hd : HasDerivAt (fun s ↦ totalEntering F₀_inf f s - N s x)
      (f t - deriv (fun s ↦ N s x) t) t :=
    (hasDerivAt_totalEntering hT hf ht).sub hNt.hasDerivAt
  change deriv (fun s ↦ K s x) t = f t - deriv (fun s ↦ N s x) t
  rw [heq, hd.deriv]

/-- Space partial derivative of a complement surface $K(s, y) = F(s) - N(s, y)$:
$\partial_x K(t, x) = -\partial_x N(t, x)$. -/
theorem partialSnd_complement {F₀_inf : ℝ} {f : ℝ → ℝ} {N K : ℝ → ℝ → ℝ} {t x : ℝ}
    (hKN : ∀ s y, K s y = totalEntering F₀_inf f s - N s y)
    (hNx : DifferentiableAt ℝ (N t) x) :
    partialSnd (Function.uncurry K) (t, x) = -partialSnd (Function.uncurry N) (t, x) := by
  have heq : K t = fun y ↦ totalEntering F₀_inf f t - N t y := funext (hKN t)
  have hd : HasDerivAt (fun y ↦ totalEntering F₀_inf f t - N t y) (-deriv (N t) x) x :=
    ((hasDerivAt_const x (totalEntering F₀_inf f t)).sub hNx.hasDerivAt).congr_deriv (zero_sub _)
  change deriv (K t) x = -deriv (N t) x
  rw [heq, hd.deriv]

/-- Bidirectional equivalence between the $K$-model PDE and the $N$-model PDE for any candidate
differentiable surface $N(s, y)$ and its complement $K(s, y) = F(s) - N(s, y)$. -/
theorem pde_K_model_iff_pde_N_model {V : ℝ → ℝ} {L F₀_inf : ℝ} {F₀ f : ℝ → ℝ}
    {φ : ℝ → ℝ → ℝ} {N K : ℝ → ℝ → ℝ} {T t x : ℝ}
    (hT : 0 ≤ T) (ht : t ∈ Ioo 0 T)
    (hf : ContinuousOn f (Icc 0 T))
    (hfφ : ContinuousOn (fun s ↦ enteringRate f φ s x) (Icc 0 T))
    (hKN : ∀ s y, K s y = totalEntering F₀_inf f s - N s y)
    (hNt : DifferentiableAt ℝ (fun s ↦ N s x) t)
    (hNx : DifferentiableAt ℝ (N t) x) :
    (partialFst (Function.uncurry K) (t, x) -
        V (K t 0 / L) * partialSnd (Function.uncurry K) (t, x) =
      partialFst (Function.uncurry fun s y ↦
        totalEntering F₀_inf f s - cumulDemand F₀ f φ s y) (t, x)) ↔
    (partialFst (Function.uncurry N) (t, x) -
        V ((totalEntering F₀_inf f t - N t 0) / L) *
          partialSnd (Function.uncurry N) (t, x) =
      partialFst (Function.uncurry (cumulDemand F₀ f φ)) (t, x)) := by
  have hKt := partialFst_complement hT ht hf hKN hNt
  have hKx := partialSnd_complement hKN hNx
  have hF_diff : DifferentiableAt ℝ (fun s ↦ cumulDemand F₀ f φ s x) t :=
    (hasDerivAt_cumulDemand hT hfφ ht).differentiableAt
  have hRHS := partialFst_complement hT ht hf (K := fun s y ↦
    totalEntering F₀_inf f s - cumulDemand F₀ f φ s y) (fun _ _ ↦ rfl) hF_diff
  rw [hKt, hKx, hKN t 0, hRHS]
  constructor <;> intro h <;> linarith

/-- The nonlocal $K$-model partial differential equation for `remTrips`: under the NFD closure,
$K(t, x) = F(t) - N(t, x)$ satisfies
$\partial_t K(t, x) - V(K(t, 0) / L)\,\partial_x K(t, x) = \partial_t [F(t) - F(t, x)]$. -/
theorem pde_K_model {V : ℝ → ℝ} {L F₀_inf : ℝ} {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {T t x : ℝ} (hT : 0 ≤ T) (ht : t ∈ Ioo 0 T)
    (hNFD : IsNFDClosed V L F₀_inf F₀ f φ v (Ioo 0 T))
    (hF₀ : DifferentiableAt ℝ F₀ (x + networkTravelDist v t))
    (hf : ContinuousOn f (Icc 0 T))
    (hφ : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ))
    (hφx : ContinuousOn (partialSnd (Function.uncurry φ)) (Icc 0 T ×ˢ univ))
    (hφ_diff : ∀ s ∈ Icc 0 T, ∀ y : ℝ, DifferentiableAt ℝ (φ s) y)
    (hv : ContinuousOn v (Icc 0 T)) :
    partialFst (Function.uncurry (remTrips F₀_inf F₀ f φ v)) (t, x) -
      V (remTrips F₀_inf F₀ f φ v t 0 / L) *
        partialSnd (Function.uncurry (remTrips F₀_inf F₀ f φ v)) (t, x) =
      partialFst (Function.uncurry fun s y ↦
        totalEntering F₀_inf f s - cumulDemand F₀ f φ s y) (t, x) := by
  have hfφ_cont : ContinuousOn (fun s ↦ enteringRate f φ s x) (Icc 0 T) :=
    hf.mul (hφ.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, trivial⟩)
  have hφx' : ContinuousOn
      (Function.uncurry fun s y ↦ partialSnd (Function.uncurry φ) (s, y))
      (Icc 0 T ×ˢ univ) := hφx.congr fun ⟨_, _⟩ _ ↦ rfl
  have hφ_deriv : ∀ s ∈ Icc 0 T, ∀ y : ℝ,
      HasDerivAt (φ s) (partialSnd (Function.uncurry φ) (s, y)) y :=
    fun s hs y ↦ (hφ_diff s hs y).hasDerivAt
  have hNt :=
    (hasDerivAt_cumulFlow_time hT ht hF₀.hasDerivAt hf hφ hφx' hφ_deriv hv).differentiableAt
  have hNx := (hasDerivAt_cumulFlow_space hT (Ioo_subset_Icc_self ht) hF₀.hasDerivAt hf hφ hφx'
    hφ_deriv hv).differentiableAt
  exact (pde_K_model_iff_pde_N_model hT ht hf hfφ_cont
    (remTrips_apply F₀_inf F₀ f φ v) hNt hNx).mpr
    (pde_N_model hT ht hNFD hF₀ hf hφ hφx hφ_diff hv)

end NAndKModels

end Papers.arxiv_2505_10014

end
