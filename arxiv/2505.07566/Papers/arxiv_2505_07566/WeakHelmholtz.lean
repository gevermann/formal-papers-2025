module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josselin Garnier, Laure Giovangigli,
   Quentin Goepfert, Pierre Millien, "Probing the speckle to estimate the effective speed of
   sound, a first step towards quantitative ultrasound imaging", arXiv:2505.07566,
   https://arxiv.org/abs/2505.07566. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.HelmholtzGreen
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.Algebra.Order.Support

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Distributional-to-Lippmann--Schwinger Equivalence in 3D

Derives the pointwise (outside a compact scatterer) and almost-everywhere (on $\mathbb{R}^3$)
Lippmann--Schwinger integral representation from the weak (distributional) Helmholtz equation on
$\mathbb{R}^3$ (`arXiv:2505.07566`, Section 2.2 / Appendix B, under standard Lean axioms).

## Main declarations

* `helmholtz3D_eq_neg_sq_mul_of_contDiffOn`: a $C^2$ function on an open set $U \subseteq
  \mathbb{R}^3$ solving the weak Helmholtz equation with source $f = 0$ a.e. on $U$ satisfies
  $\Delta v + k^2 v = 0$ pointwise on $U$.
* `lippmann_schwinger_3D_outside_compact_of_weakPDE`: pointwise Lippmann--Schwinger representation
  outside a compact set $K$ for a weak outgoing Helmholtz solution smooth outside $K$.
* `lippmann_schwinger_3D_ae_of_weakPDE`: both pointwise (off $K$) and $\mathrm{vol}$-a.e. (on
  $\mathbb{R}^3$) Lippmann--Schwinger representations for a locally integrable weak outgoing
  Helmholtz solution smooth outside $K$ with integrable source supported a.e. in $K$.
-/

public section
noncomputable section
namespace Papers.arxiv_2505_07566

open ContinuousLinearMap Filter Function InnerProductSpace Laplacian MeasureTheory Metric Set
open TopologicalSpace
open scoped ContDiff Convolution Distributions Topology

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
local notation "hg3" => HelmholtzPDE.helmholtzGreen3D

private lemma hg3_eq_div (k : ℝ) (x y : E3) : hg3 k x y =
    Complex.exp (Complex.I * (k : ℂ) * (‖x - y‖ : ℂ)) /
      (4 * (Real.pi : ℂ) * (‖x - y‖ : ℂ)) := by
  by_cases hxy : x = y
  · subst hxy; simp [HelmholtzPDE.helmholtzGreen3D_self]
  · exact HelmholtzPDE.helmholtzGreen3D_eq_of_ne k hxy

private lemma measurable_hg3_pair (k : ℝ) : Measurable (fun p : E3 × E3 ↦ hg3 k p.1 p.2) := by
  rw [show (fun p : E3 × E3 ↦ hg3 k p.1 p.2) = fun p ↦
      Complex.exp (Complex.I * (k : ℂ) * (‖p.1 - p.2‖ : ℂ)) /
        (4 * (Real.pi : ℂ) * (‖p.1 - p.2‖ : ℂ)) from funext fun p ↦ hg3_eq_div k p.1 p.2]
  fun_prop

private lemma isSommerfeldOutgoing3D_of_eventuallyEq_zero (k : ℝ) {h : E3 → ℂ}
    (hh : HasCompactSupport h) : HelmholtzPDE.IsSommerfeldOutgoing3D k h := by
  obtain ⟨R, hR⟩ := hh.isCompact.isBounded.subset_ball 0
  have hev : ∀ x : E3, R ≤ ‖x‖ → h =ᶠ[𝓝 x] 0 := fun x hx ↦
    notMem_tsupport_iff_eventuallyEq.mp fun hmem ↦ by
      linarith [mem_ball_zero_iff.mp (hR hmem)]
  refine (HelmholtzPDE.isSommerfeldOutgoing3D_iff k h).mpr ⟨⟨0, R, fun x hx ↦ ?_⟩, ?_⟩
  · simp [(hev x hx).eq_of_nhds]
  · refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop R] with x hx
    have h0 := hev x hx
    simp [h0.eq_of_nhds, h0.fderiv_eq]

private lemma isSommerfeldOutgoing3D_of_eventuallyEq (k : ℝ) {v w : E3 → ℂ}
    (hout : HelmholtzPDE.IsSommerfeldOutgoing3D k v) {K : Set E3} (hK : IsCompact K)
    (hvw : ∀ x ∉ K, w =ᶠ[𝓝 x] v) : HelmholtzPDE.IsSommerfeldOutgoing3D k w := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_ball 0
  obtain ⟨⟨C, R, hCR⟩, hlim⟩ := (HelmholtzPDE.isSommerfeldOutgoing3D_iff k v).mp hout
  have hev : ∀ x : E3, R₀ ≤ ‖x‖ → w =ᶠ[𝓝 x] v := fun x hx ↦
    hvw x fun hxK ↦ by linarith [mem_ball_zero_iff.mp (hR₀ hxK)]
  refine (HelmholtzPDE.isSommerfeldOutgoing3D_iff k w).mpr ⟨⟨C, max R R₀, fun x hx ↦ ?_⟩, ?_⟩
  · have hxR : R ≤ ‖x‖ := (le_max_left R R₀).trans hx
    have hxR₀ : R₀ ≤ ‖x‖ := (le_max_right R R₀).trans hx
    rw [(hev x hxR₀).eq_of_nhds]
    exact hCR x hxR
  · refine hlim.congr' ?_
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop R₀] with x hx
    have hnhd := hev x hx
    rw [hnhd.eq_of_nhds, hnhd.fderiv_eq]

private lemma integral_mul_laplacian_eq_integral_laplacian_mul {w ψ : E3 → ℂ}
    (hw : ContDiff ℝ 2 w) (hψ : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ) :
    ∫ x, ψ x * Δ w x = ∫ x, Δ ψ x * w x := by
  let ψre : E3 → ℝ := fun x ↦ (ψ x).re
  let ψim : E3 → ℝ := fun x ↦ (ψ x).im
  have hre_cd : ContDiff ℝ ∞ ψre := Complex.reCLM.contDiff.comp hψ
  have him_cd : ContDiff ℝ ∞ ψim := Complex.imCLM.contDiff.comp hψ
  have hre_cs : HasCompactSupport ψre := hψ_cs.comp_left Complex.zero_re
  have him_cs : HasCompactSupport ψim := hψ_cs.comp_left Complex.zero_im
  let φre : 𝓓((⊤ : Opens E3), ℝ) := ⟨ψre, hre_cd, hre_cs, subset_univ _⟩
  let φim : 𝓓((⊤ : Opens E3), ℝ) := ⟨ψim, him_cd, him_cs, subset_univ _⟩
  have hΔre : ∀ x, Δ ψre x = (Δ ψ x).re := fun x ↦
    (hψ.of_le (by simp)).contDiffAt.laplacian_CLM_comp_left (l := Complex.reCLM)
  have hΔim : ∀ x, Δ ψim x = (Δ ψ x).im := fun x ↦
    (hψ.of_le (by simp)).contDiffAt.laplacian_CLM_comp_left (l := Complex.imCLM)
  have hgreen_re : ∫ x, ψre x • Δ w x = ∫ x, Δ ψre x • w x :=
    (hw.contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) φre).symm
  have hgreen_im : ∫ x, ψim x • Δ w x = ∫ x, Δ ψim x • w x :=
    (hw.contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) φim).symm
  have hw_loc : LocallyIntegrableOn w (⊤ : Opens E3) volume :=
    hw.continuous.continuousOn.locallyIntegrableOn isOpen_univ.measurableSet
  have hΔw_loc : LocallyIntegrableOn (Δ w) (⊤ : Opens E3) volume :=
    hw.continuous_laplacian.continuousOn.locallyIntegrableOn isOpen_univ.measurableSet
  have hi1_re : Integrable (fun x ↦ ψre x • Δ w x) volume := φre.integrable_smul hΔw_loc
  have hi1_im : Integrable (fun x ↦ Complex.I * (ψim x • Δ w x)) volume :=
    (φim.integrable_smul hΔw_loc).const_mul Complex.I
  have hi2_re : Integrable (fun x ↦ Δ ψre x • w x) volume :=
    (TestFunction.integrable_smul
      (LineDeriv.laplacianCLM ℝ E3 𝓓((⊤ : Opens E3), ℝ) φre) hw_loc).congr
      (.of_forall fun x ↦ by simp only [TestFunction.laplacianCLM_apply]; rfl)
  have hi2_im : Integrable (fun x ↦ Complex.I * (Δ ψim x • w x)) volume :=
    Integrable.const_mul
      ((TestFunction.integrable_smul
        (LineDeriv.laplacianCLM ℝ E3 𝓓((⊤ : Opens E3), ℝ) φim) hw_loc).congr
        (.of_forall fun x ↦ by simp only [TestFunction.laplacianCLM_apply]; rfl))
      Complex.I
  have hlhs : (fun x ↦ ψ x * Δ w x) = fun x ↦ ψre x • Δ w x + Complex.I * (ψim x • Δ w x) := by
    ext x
    rw [Complex.real_smul, Complex.real_smul]
    calc ψ x * Δ w x = (((ψ x).re : ℂ) + ((ψ x).im : ℂ) * Complex.I) * Δ w x := by
          rw [Complex.re_add_im]
      _ = ((ψre x : ℂ) * Δ w x) + Complex.I * ((ψim x : ℂ) * Δ w x) := by
          dsimp [ψre, ψim]; ring
  have hrhs : (fun x ↦ Δ ψ x * w x) = fun x ↦ Δ ψre x • w x + Complex.I * (Δ ψim x • w x) := by
    ext x
    rw [hΔre x, hΔim x, Complex.real_smul, Complex.real_smul]
    calc Δ ψ x * w x = (((Δ ψ x).re : ℂ) + ((Δ ψ x).im : ℂ) * Complex.I) * w x := by
          rw [Complex.re_add_im]
      _ = ((Δ ψ x).re : ℂ) * w x + Complex.I * (((Δ ψ x).im : ℂ) * w x) := by ring
  rw [hlhs, hrhs, integral_add hi1_re hi1_im, integral_add hi2_re hi2_im,
    integral_const_mul, integral_const_mul, hgreen_re, hgreen_im]

/-- **Pointwise exterior Helmholtz equation**: if $v \in C^2(U)$ on an open set $U \subseteq
\mathbb{R}^3$ satisfies the weak Helmholtz equation $(\Delta + k^2)v = -f$ with $f = 0$
almost everywhere on $U$, then $\Delta v(x) + k^2 v(x) = 0$ at every $x \in U$. -/
theorem helmholtz3D_eq_neg_sq_mul_of_contDiffOn {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : IsOpen U) {k : ℝ} {v f : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hvU : ContDiffOn ℝ 2 v U) (hfU : f =ᵐ[volume.restrict U] 0)
    (hpde : ∀ ψ : EuclideanSpace ℝ (Fin 3) → ℂ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ U → ∫ x, v x * (Δ ψ x + (k : ℂ) ^ 2 * ψ x) = -∫ x, f x * ψ x) :
    ∀ x ∈ U, Δ v x + (k : ℂ) ^ 2 * v x = 0 := by
  let Ω : Opens E3 := ⟨U, hU⟩
  have hloc : LocallyIntegrableOn v Ω volume :=
    hvU.continuousOn.locallyIntegrableOn hU.measurableSet
  have hRHS_cont : ContinuousOn (fun x ↦ -((k : ℂ) ^ 2 * v x)) Ω :=
    (continuousOn_const.mul hvU.continuousOn).neg
  have heqOn := hvU.eqOn_laplacian_of_forall_integral_laplacian_smul_eq (μ := volume) hRHS_cont
    fun φ ↦ by
    let ψ : E3 → ℂ := fun x ↦ ((φ x : ℝ) : ℂ)
    have hψ_cd : ContDiff ℝ 2 ψ := Complex.ofRealCLM.contDiff.comp (φ.contDiff.of_le (by simp))
    have hψ_cs : HasCompactSupport ψ := φ.hasCompactSupport.comp_left Complex.ofReal_zero
    have hψ_ts : tsupport ψ ⊆ U := by
      refine (tsupport_comp_subset Complex.ofReal_zero φ).trans ?_
      simpa [Ω] using φ.tsupport_subset
    have hΔψ : ∀ x, Δ ψ x = ((Δ (φ : E3 → ℝ) x : ℝ) : ℂ) := fun x ↦
      (φ.contDiff.of_le (by simp)).contDiffAt.laplacian_CLM_comp_left (l := Complex.ofRealCLM)
    have hweak := hpde ψ hψ_cd hψ_cs hψ_ts
    have hfψ : (fun x ↦ f x * ψ x) =ᵐ[volume] 0 := by
      filter_upwards [ae_imp_of_ae_restrict hfU] with x hx
      by_cases hxU : x ∈ U
      · simp [hx hxU]
      · have hφ0 : φ x = 0 := φ.zero_on_compl hxU
        simp [ψ, hφ0]
    rw [integral_congr_ae hfψ] at hweak
    simp only [Pi.zero_apply, integral_zero, neg_zero] at hweak
    have hi1 : Integrable (fun x ↦ Δ (φ : E3 → ℝ) x • v x) volume := by
      simpa only [TestFunction.laplacianCLM_apply] using
        (LineDeriv.laplacianCLM ℝ E3 𝓓(Ω, ℝ) φ).integrable_smul hloc
    have hi2 : Integrable (fun x ↦ (φ : E3 → ℝ) x • (-((k : ℂ) ^ 2 * v x))) volume := by
      refine (Integrable.neg (Integrable.const_mul (φ.integrable_smul hloc) ((k : ℂ) ^ 2))).congr
        (.of_forall fun x ↦ ?_)
      simp only [Pi.neg_apply, Complex.real_smul]; ring
    have hsplit : (fun x ↦ v x * (Δ ψ x + (k : ℂ) ^ 2 * ψ x)) =
        fun x ↦ Δ (φ : E3 → ℝ) x • v x - (φ : E3 → ℝ) x • (-((k : ℂ) ^ 2 * v x)) := by
      ext x
      rw [hΔψ x]
      simp only [ψ, Complex.real_smul]
      ring
    rw [hsplit, integral_sub hi1 hi2, sub_eq_zero] at hweak
    exact hweak
  intro x hx
  have h := heqOn hx
  dsimp only at h
  linear_combination h

/-- **Pointwise Lippmann--Schwinger representation outside a compact set**: if $K \subseteq
\mathbb{R}^3$ is compact, $v \in L^1_{\mathrm{loc}}(\mathbb{R}^3) \cap C^2(K^c)$ solves the
weak Helmholtz equation $(\Delta + k^2)v = -f$ with $f \in L^1(\mathbb{R}^3)$ vanishing a.e.
outside $K$, and $v$ is Sommerfeld outgoing at wavenumber $k$, then
$v(y) = \int_{\mathbb{R}^3} \Phi_k(y, x) f(x)\,dx$ for every $y \notin K$. -/
theorem lippmann_schwinger_3D_outside_compact_of_weakPDE {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsCompact K) {k : ℝ} {v f : EuclideanSpace ℝ (Fin 3) → ℂ}
    (_hv_loc : LocallyIntegrable v volume)
    (hv_out : ContDiffOn ℝ 2 v Kᶜ)
    (hout : HelmholtzPDE.IsSommerfeldOutgoing3D k v)
    (_hf_int : Integrable f volume)
    (hf_ae : f =ᵐ[volume.restrict Kᶜ] 0)
    (hpde : ∀ ψ : EuclideanSpace ℝ (Fin 3) → ℂ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
      ∫ x, v x * (Δ ψ x + (k : ℂ) ^ 2 * ψ x) = -∫ x, f x * ψ x) :
    ∀ y ∉ K, v y = ∫ x, hg3 k y x * f x := by
  have hv_pde : ∀ x ∉ K, Δ v x + (k : ℂ) ^ 2 * v x = 0 :=
    helmholtz3D_eq_neg_sq_mul_of_contDiffOn hK.isClosed.isOpen_compl hv_out hf_ae
      fun ψ hψ_cd hψ_cs _ ↦ hpde ψ hψ_cd hψ_cs
  intro y hy
  obtain ⟨ρ, hρ_cd, -, hρ_one, hρ_cs, hρ_ts⟩ :=
    hK.exists_contDiff_cutoff isClosed_singleton.isOpen_compl
      (subset_compl_singleton_iff.mpr hy)
  let w : E3 → ℂ := fun x ↦ ((1 - ρ x : ℝ) : ℂ) * v x
  have hw_eq_zero : ∀ x ∈ interior (ρ ⁻¹' {1}), w =ᶠ[𝓝 x] 0 := fun x hx ↦ by
    filter_upwards [isOpen_interior.mem_nhds hx] with z hz
    have hz1 : ρ z = 1 := interior_subset hz
    simp [w, hz1]
  have hw_eq_v : ∀ x ∉ tsupport ρ, w =ᶠ[𝓝 x] v := fun x hx ↦ by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with z hz
    simp [w, hz]
  have hw_cd : ContDiff ℝ 2 w := by
    refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
    by_cases hxK : x ∈ K
    · exact contDiffAt_const.congr_of_eventuallyEq (hw_eq_zero x (hρ_one hxK))
    · have hfac : ContDiff ℝ 2 (fun z : E3 ↦ ((1 - ρ z : ℝ) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (hρ_cd.of_le (by simp)))
      exact hfac.contDiffAt.mul (hv_out.contDiffAt (hK.isClosed.isOpen_compl.mem_nhds hxK))
  have hw_out : HelmholtzPDE.IsSommerfeldOutgoing3D k w :=
    isSommerfeldOutgoing3D_of_eventuallyEq k hout hρ_cs.isCompact hw_eq_v
  let F : E3 → ℂ := fun x ↦ -(Δ w x + (k : ℂ) ^ 2 * w x)
  have hK_ts : K ⊆ tsupport ρ := hρ_one.trans (interior_subset.trans fun x hx ↦ by
    refine subset_tsupport ρ ?_
    change ρ x ≠ 0
    rw [mem_preimage, mem_singleton_iff] at hx
    linarith)
  have hF_supp : support F ⊆ tsupport ρ := fun x hx ↦ by
    by_contra hxρ
    have hnhd := hw_eq_v x hxρ
    have hΔ := (laplacian_congr_nhds hnhd).eq_of_nhds
    have hxK : x ∉ K := fun h ↦ hxρ (hK_ts h)
    exact hx (by dsimp [F]; rw [hΔ, hnhd.eq_of_nhds, hv_pde x hxK, neg_zero])
  have hF_cs : HasCompactSupport F := HasCompactSupport.of_support_subset_isCompact hρ_cs.isCompact
    hF_supp
  have hls := HelmholtzPDE.lippmannSchwinger_eq_integral_helmholtzGreen3D_of_hasCompactSupport
    k hw_cd hw_out hF_cs (fun x ↦ by dsimp [F]; ring) y
  have hρy : ρ y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hρ_ts h rfl
  have hwy : w y = v y := by simp [w, hρy]
  obtain ⟨η, hη_cd, -, hη_one, hη_cs, hη_ts⟩ :=
    hρ_cs.isCompact.exists_contDiff_cutoff isClosed_singleton.isOpen_compl hρ_ts
  let ψ : E3 → ℂ := fun x ↦ (η x : ℂ) * hg3 k y x
  have hG_cd : ContDiffOn ℝ ∞ (fun x ↦ hg3 k y x) ({y} : Set E3)ᶜ :=
    isClosed_singleton.isOpen_compl.contDiffOn_iff.mpr fun x hx ↦ by
      have hxy : x ≠ y := by simpa [mem_compl_iff, mem_singleton_iff] using hx
      simpa only [HelmholtzPDE.helmholtzGreen3D_comm k y] using
        HelmholtzPDE.contDiffAt_helmholtzGreen3D (n := ∞) k hxy
  have hψ_cd : ContDiff ℝ ∞ ψ := by
    have hη_on : ContDiffOn ℝ ∞ η ({y} : Set E3)ᶜ := hη_cd.contDiffOn
    simpa only [ψ, smul_eq_mul, Complex.real_smul] using hG_cd.contDiff_smul_of_tsupport_subset
      isClosed_singleton.isOpen_compl hη_on hη_ts
  have hψ_cs : HasCompactSupport ψ := hη_cs.comp_left Complex.ofReal_zero |>.mul_right
  have hψ_pde : ∀ x ∈ tsupport ρ, Δ ψ x + (k : ℂ) ^ 2 * ψ x = 0 := fun x hx ↦ by
    have hxy : x ≠ y := by simpa [mem_compl_iff, mem_singleton_iff] using hρ_ts hx
    have hnhd : ψ =ᶠ[𝓝 x] fun z ↦ hg3 k z y := by
      filter_upwards [isOpen_interior.mem_nhds (hη_one hx)] with z hz
      have hz1 : η z = 1 := interior_subset hz
      simp [ψ, hz1, HelmholtzPDE.helmholtzGreen3D_comm k y z]
    rw [(laplacian_congr_nhds hnhd).eq_of_nhds, hnhd.eq_of_nhds]
    exact HelmholtzPDE.laplacian_helmholtzGreen3D_add_sq_mul k hxy
  have h_int1 : (fun x ↦ hg3 k y x * F x) = fun x ↦ -(ψ x * (Δ w x + (k : ℂ) ^ 2 * w x)) := by
    ext x
    by_cases hx : x ∈ tsupport ρ
    · have hx1 : η x = 1 := interior_subset (hη_one hx)
      simp only [F, ψ, hx1, Complex.ofReal_one, one_mul]
      ring
    · have hFx : F x = 0 := by
        by_contra hne
        exact hx (hF_supp hne)
      have h0 : Δ w x + (k : ℂ) ^ 2 * w x = 0 := by linear_combination -hFx
      simp [hFx, h0]
  have hibp : ∫ x, ψ x * (Δ w x + (k : ℂ) ^ 2 * w x) =
      ∫ x, w x * (Δ ψ x + (k : ℂ) ^ 2 * ψ x) := by
    have h_l1 : Integrable (fun x ↦ ψ x * Δ w x) volume :=
      (hψ_cd.continuous.mul hw_cd.continuous_laplacian).integrable_of_hasCompactSupport
        hψ_cs.mul_right
    have h_l2 : Integrable (fun x ↦ ψ x * ((k : ℂ) ^ 2 * w x)) volume :=
      (hψ_cd.continuous.mul (continuous_const.mul hw_cd.continuous)).integrable_of_hasCompactSupport
        hψ_cs.mul_right
    have h_r1 : Integrable (fun x ↦ w x * Δ ψ x) volume :=
      (hw_cd.continuous.mul
        ((hψ_cd.of_le (by simp)).continuous_laplacian)).integrable_of_hasCompactSupport
        hψ_cs.laplacian.mul_left
    have h_r2 : Integrable (fun x ↦ w x * ((k : ℂ) ^ 2 * ψ x)) volume :=
      (hw_cd.continuous.mul (continuous_const.mul hψ_cd.continuous)).integrable_of_hasCompactSupport
        (hψ_cs.comp_left (mul_zero _)).mul_left
    simp_rw [mul_add]
    rw [integral_add h_l1 h_l2, integral_add h_r1 h_r2,
      integral_mul_laplacian_eq_integral_laplacian_mul hw_cd hψ_cd hψ_cs]
    congr 1
    · refine integral_congr_ae (.of_forall fun x ↦ ?_); ring
    · refine integral_congr_ae (.of_forall fun x ↦ ?_); ring
  have hwv : (fun x ↦ w x * (Δ ψ x + (k : ℂ) ^ 2 * ψ x)) =
      fun x ↦ v x * (Δ ψ x + (k : ℂ) ^ 2 * ψ x) := by
    ext x
    by_cases hx : x ∈ tsupport ρ
    · simp [hψ_pde x hx]
    · have hρx : ρ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [w, hρx]
  have hf_eq : (fun x ↦ f x * ψ x) =ᵐ[volume] fun x ↦ hg3 k y x * f x := by
    filter_upwards [ae_imp_of_ae_restrict hf_ae] with x hx
    by_cases hxK : x ∈ K
    · have hx1 : η x = 1 := interior_subset (hη_one (hK_ts hxK))
      simp [ψ, hx1, mul_comm]
    · simp [hx hxK]
  rw [← hwy, hls, h_int1, integral_neg, hibp, hwv,
    hpde ψ (hψ_cd.of_le (by simp)) hψ_cs, neg_neg, integral_congr_ae hf_eq]

private lemma integrable_mul_hg3_mul_prod {s : Set E3} (hs_meas : MeasurableSet s)
    (hs : Bornology.IsBounded s) (k : ℝ) {φ : E3 → ℂ} (hφ_meas : AEStronglyMeasurable φ volume)
    {B : ℝ} (hφ_bdd : ∀ y ∈ s, ‖φ y‖ ≤ B) (hφ_zero : ∀ y ∉ s, φ y = 0)
    {f : E3 → ℂ} (hf_int : Integrable f volume) :
    Integrable (fun p : E3 × E3 ↦ φ p.1 * hg3 k p.1 p.2 * f p.2) (volume.prod volume) := by
  have haesm : AEStronglyMeasurable (fun p : E3 × E3 ↦ φ p.1 * hg3 k p.1 p.2 * f p.2)
      (volume.prod volume) :=
    (hφ_meas.comp_fst.mul (measurable_hg3_pair k).aestronglyMeasurable).mul
      hf_int.aestronglyMeasurable.comp_snd
  obtain ⟨C, hC0, hC⟩ := HelmholtzPDE.exists_bound_integral_norm_rpow_helmholtzGreen3D
    0 zero_le_one (by norm_num) hs
  have hC' : ∀ x : E3, ∫ y in s, ‖hg3 k y x‖ ≤ C := fun x ↦ by
    have heq : (fun y : E3 ↦ ‖hg3 k y x‖) = fun y ↦ ‖hg3 0 x y‖ ^ (1 : ℝ) := by
      ext y
      rw [Real.rpow_one, HelmholtzPDE.norm_helmholtzGreen3D, HelmholtzPDE.norm_helmholtzGreen3D,
        norm_sub_rev]
    rw [heq]; exact hC x
  let B' : ℝ := max B 0
  have hB' : 0 ≤ B' := le_max_right B 0
  have hhg_int : ∀ x : E3, IntegrableOn (fun y ↦ hg3 k y x) s volume := fun x ↦ by
    have hint := HelmholtzPDE.integrableOn_norm_rpow_helmholtzGreen3D k x (p := 1)
      (by norm_num) hs
    have hnorm : Integrable (fun y ↦ ‖hg3 k y x‖) (volume.restrict s) := by
      refine hint.integrable.congr (.of_forall fun y ↦ ?_)
      dsimp only; rw [Real.rpow_one, HelmholtzPDE.helmholtzGreen3D_comm]
    exact (integrable_norm_iff
      ((measurable_hg3_pair k).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable).mp hnorm
  have hslice : ∀ x : E3, Integrable (fun y ↦ φ y * hg3 k y x * f x) volume := fun x ↦ by
    have hφs : IntegrableOn (fun y ↦ φ y * hg3 k y x * f x) s volume := by
      refine (((hhg_int x).mul_const (f x)).bdd_mul (c := B') hφ_meas.restrict ?_).congr
        (.of_forall fun y ↦ by dsimp only; ring)
      filter_upwards [ae_restrict_mem hs_meas] with y hy
      exact (hφ_bdd y hy).trans (le_max_left B 0)
    have hind : s.indicator (fun y ↦ φ y * hg3 k y x * f x) =
        fun y ↦ φ y * hg3 k y x * f x := by
      ext y
      by_cases hy : y ∈ s
      · simp [indicator_of_mem hy]
      · simp [indicator_of_notMem hy, hφ_zero y hy]
    rw [← hind]
    exact hφs.integrable_indicator hs_meas
  refine (integrable_prod_iff' haesm).mpr ⟨Filter.Eventually.of_forall hslice, ?_⟩
  have hmeas_out : AEStronglyMeasurable (fun x : E3 ↦ ∫ y : E3, ‖φ y * hg3 k y x * f x‖) volume :=
    let ha : AEStronglyMeasurable (fun p : E3 × E3 ↦ ‖φ p.2 * hg3 k p.2 p.1 * f p.1‖)
        (volume.prod volume) :=
      ((hφ_meas.comp_snd.mul
        ((measurable_hg3_pair k).comp measurable_swap).aestronglyMeasurable).mul
        hf_int.aestronglyMeasurable.comp_fst).norm
    ha.integral_prod_right'
  refine (hf_int.norm.const_mul (B' * C)).mono' hmeas_out (Filter.Eventually.of_forall fun x ↦ ?_)
  have hnn : 0 ≤ ∫ y : E3, ‖φ y * hg3 k y x * f x‖ := integral_nonneg fun _ ↦ norm_nonneg _
  rw [Real.norm_of_nonneg hnn]
  have hsupp : (fun y : E3 ↦ ‖φ y * hg3 k y x * f x‖) =
      s.indicator (fun y ↦ ‖φ y * hg3 k y x * f x‖) := by
    ext y
    by_cases hy : y ∈ s
    · simp [indicator_of_mem hy]
    · simp [indicator_of_notMem hy, hφ_zero y hy]
  have hbound : ∫ y in s, ‖φ y * hg3 k y x * f x‖ ≤ B' * ‖f x‖ * ∫ y in s, ‖hg3 k y x‖ := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((hhg_int x).norm.const_mul (B' * ‖f x‖)) ?_
    filter_upwards [ae_restrict_mem hs_meas] with y hy
    simp only [norm_mul]
    calc ‖φ y‖ * ‖hg3 k y x‖ * ‖f x‖
        ≤ B' * ‖hg3 k y x‖ * ‖f x‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ((hφ_bdd y hy).trans (le_max_left B 0)) (norm_nonneg _))
          (norm_nonneg _)
      _ = B' * ‖f x‖ * ‖hg3 k y x‖ := by ring
  calc ∫ y : E3, ‖φ y * hg3 k y x * f x‖
      = ∫ y in s, ‖φ y * hg3 k y x * f x‖ := by
        conv_lhs => rw [hsupp]
        exact integral_indicator hs_meas
    _ ≤ B' * ‖f x‖ * ∫ y in s, ‖hg3 k y x‖ := hbound
    _ ≤ B' * ‖f x‖ * C := mul_le_mul_of_nonneg_left (hC' x) (by positivity)
    _ = B' * C * ‖f x‖ := by ring

/-- **Pointwise and a.e. Lippmann--Schwinger representations from weak PDE**: if $K \subseteq
\mathbb{R}^3$ is compact, $v \in L^1_{\mathrm{loc}}(\mathbb{R}^3) \cap C^2(K^c)$ is Sommerfeld
outgoing at wavenumber $k$ and solves $(\Delta + k^2)v = -f$ in the distributional sense with
$f \in L^1(\mathbb{R}^3)$ vanishing a.e. on $K^c$, then
$v(y) = \int_{\mathbb{R}^3} \Phi_k(y, x) f(x)\,dx$ holds both pointwise for every $y \notin K$
and $\mathrm{vol}$-almost everywhere on $\mathbb{R}^3$. -/
theorem lippmann_schwinger_3D_ae_of_weakPDE {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsCompact K) {k : ℝ} {v f : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hv_loc : LocallyIntegrable v volume)
    (hv_out : ContDiffOn ℝ 2 v Kᶜ)
    (hout : HelmholtzPDE.IsSommerfeldOutgoing3D k v)
    (hf_int : Integrable f volume)
    (hf_ae : f =ᵐ[volume.restrict Kᶜ] 0)
    (hpde : ∀ ψ : EuclideanSpace ℝ (Fin 3) → ℂ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
      ∫ x, v x * (Δ ψ x + (k : ℂ) ^ 2 * ψ x) = -∫ x, f x * ψ x) :
    (∀ y ∉ K, v y = ∫ x, hg3 k y x * f x) ∧
      (∀ᵐ y ∂volume, v y = ∫ x, hg3 k y x * f x) := by
  have hout_eq :=
    lippmann_schwinger_3D_outside_compact_of_weakPDE hK hv_loc hv_out hout hf_int hf_ae hpde
  refine ⟨hout_eq, ?_⟩
  let vTilde : E3 → ℂ := fun y ↦ ∫ x, hg3 k y x * f x
  let h : E3 → ℂ := fun y ↦ v y - vTilde y
  have hh_supp : support h ⊆ K := fun y hy ↦ by
    by_contra hyK
    exact hy (sub_eq_zero.mpr (hout_eq y hyK))
  have hh_cs : HasCompactSupport h := HasCompactSupport.of_support_subset_isCompact hK hh_supp
  have hvTilde_loc : LocallyIntegrable vTilde volume := by
    refine locallyIntegrable_iff.mpr fun K₀ hK₀ ↦ ?_
    have hprod := integrable_mul_hg3_mul_prod hK₀.measurableSet hK₀.isBounded k
      (aestronglyMeasurable_const.indicator hK₀.measurableSet) (B := 1)
      (fun y hy ↦ by rw [indicator_of_mem hy, norm_one])
      (fun y hy ↦ indicator_of_notMem hy _) hf_int
    have hind : Integrable (K₀.indicator vTilde) volume := by
      refine hprod.integral_prod_left.congr (.of_forall fun y ↦ ?_)
      dsimp only [vTilde]
      by_cases hy : y ∈ K₀
      · simp [indicator_of_mem hy]
      · simp [indicator_of_notMem hy]
    exact (integrable_indicator_iff hK₀.measurableSet).mp hind
  have hh_loc : LocallyIntegrable h volume := hv_loc.sub hvTilde_loc
  have hh_weak : ∀ ψ : E3 → ℂ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
      ∫ y, h y * (Δ ψ y + (k : ℂ) ^ 2 * ψ y) = 0 := fun ψ hψ_cd hψ_cs ↦ by
    let φ : E3 → ℂ := fun y ↦ Δ ψ y + (k : ℂ) ^ 2 * ψ y
    have hφ_cont : Continuous φ :=
      hψ_cd.continuous_laplacian.add (continuous_const.mul hψ_cd.continuous)
    have hφ_zero : ∀ y ∉ tsupport ψ, φ y = 0 := fun y hy ↦ by
      have hyΔ : y ∉ tsupport (Δ ψ) := fun hmem ↦ hy (TauCeti.tsupport_laplacian_subset ψ hmem)
      simp [φ, image_eq_zero_of_notMem_tsupport hyΔ, image_eq_zero_of_notMem_tsupport hy]
    obtain ⟨B, hB⟩ := hψ_cs.isCompact.exists_bound_of_continuousOn hφ_cont.continuousOn
    have hprod := integrable_mul_hg3_mul_prod (isClosed_tsupport ψ).measurableSet
      hψ_cs.isCompact.isBounded k hφ_cont.aestronglyMeasurable hB hφ_zero hf_int
    have hvTilde_eq : ∫ y, vTilde y * φ y = -∫ x, f x * ψ x := by
      calc ∫ y, vTilde y * φ y
          = ∫ y, ∫ x, φ y * hg3 k y x * f x := by
            refine integral_congr_ae (.of_forall fun y ↦ ?_)
            dsimp only [vTilde]
            rw [← integral_mul_const]
            refine integral_congr_ae (.of_forall fun x ↦ ?_)
            ring
        _ = ∫ x, ∫ y, φ y * hg3 k y x * f x := integral_integral_swap hprod
        _ = ∫ x, (∫ y, φ y * hg3 k y x) * f x := by
            refine integral_congr_ae (.of_forall fun x ↦ ?_)
            exact integral_mul_const (f x) _
        _ = ∫ x, (-ψ x) * f x := by
            refine integral_congr_ae (.of_forall fun x ↦ ?_)
            dsimp only [φ]
            rw [HelmholtzPDE.integral_laplacian_add_sq_mul_helmholtzGreen3D k hψ_cd hψ_cs x]
        _ = -∫ x, f x * ψ x := by
            rw [← integral_neg]
            refine integral_congr_ae (.of_forall fun x ↦ ?_); ring
    have hφ_cs : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact
      hψ_cs.isCompact fun y hy ↦ by
      by_contra hy0; exact hy (hφ_zero y hy0)
    have hi_v : Integrable (fun y ↦ v y * φ y) volume := by
      simpa only [smul_eq_mul, mul_comm] using
        hv_loc.integrable_smul_right_of_hasCompactSupport hφ_cont hφ_cs
    have hi_vTilde : Integrable (fun y ↦ vTilde y * φ y) volume := by
      simpa only [smul_eq_mul, mul_comm] using
        hvTilde_loc.integrable_smul_right_of_hasCompactSupport hφ_cont hφ_cs
    have hsplit : (fun y ↦ h y * φ y) = fun y ↦ v y * φ y - vTilde y * φ y := by
      ext y; simp [h, sub_mul]
    rw [hsplit, integral_sub hi_v hi_vTilde, hpde ψ hψ_cd hψ_cs, hvTilde_eq, sub_self]
  let φb : ℕ → ContDiffBump (0 : E3) := ContDiffBump.shrinking one_pos
  have hconv_zero : ∀ n : ℕ, ((φb n).normed volume ⋆[lsmul ℝ ℝ, volume] h) = 0 := fun n ↦ by
    let ρ : E3 → ℝ := (φb n).normed volume
    let hn : E3 → ℂ := ρ ⋆[lsmul ℝ ℝ, volume] h
    have hρ_cd : ContDiff ℝ ∞ ρ := (φb n).contDiff_normed
    have hρ_cs : HasCompactSupport ρ := (φb n).hasCompactSupport_normed
    have hn_cd : ContDiff ℝ 2 hn :=
      hρ_cs.contDiff_convolution_left (lsmul ℝ ℝ) (hρ_cd.of_le (by simp)) hh_loc
    have hn_cs : HasCompactSupport hn := HasCompactSupport.convolution (lsmul ℝ ℝ) hρ_cs hh_cs
    have hn_out : HelmholtzPDE.IsSommerfeldOutgoing3D k hn :=
      isSommerfeldOutgoing3D_of_eventuallyEq_zero k hn_cs
    have hh_test : ∀ φ : 𝓓((⊤ : Opens E3), ℝ),
        ∫ x, Δ (φ : E3 → ℝ) x • h x = ∫ x, (φ : E3 → ℝ) x • (-((k : ℂ) ^ 2 * h x)) := by
      intro φ
      let ψ : E3 → ℂ := fun x ↦ ((φ x : ℝ) : ℂ)
      have hψ_cd : ContDiff ℝ 2 ψ := Complex.ofRealCLM.contDiff.comp (φ.contDiff.of_le (by simp))
      have hψ_cs : HasCompactSupport ψ := φ.hasCompactSupport.comp_left Complex.ofReal_zero
      have hΔψ : ∀ x, Δ ψ x = ((Δ (φ : E3 → ℝ) x : ℝ) : ℂ) := fun x ↦
        (φ.contDiff.of_le (by simp)).contDiffAt.laplacian_CLM_comp_left (l := Complex.ofRealCLM)
      have h0 := hh_weak ψ hψ_cd hψ_cs
      have hloc_top : LocallyIntegrableOn h (⊤ : Opens E3) volume := hh_loc.locallyIntegrableOn _
      have hi1 : Integrable (fun x ↦ Δ (φ : E3 → ℝ) x • h x) volume := by
        simpa only [TestFunction.laplacianCLM_apply] using
          (LineDeriv.laplacianCLM ℝ E3 𝓓((⊤ : Opens E3), ℝ) φ).integrable_smul hloc_top
      have hi2 : Integrable (fun x ↦ (φ : E3 → ℝ) x • (-((k : ℂ) ^ 2 * h x))) volume := by
        refine (Integrable.neg
          (Integrable.const_mul (φ.integrable_smul hloc_top) ((k : ℂ) ^ 2))).congr
          (.of_forall fun x ↦ ?_)
        simp only [Pi.neg_apply, Complex.real_smul]; ring
      have hsplit : (fun x ↦ h x * (Δ ψ x + (k : ℂ) ^ 2 * ψ x)) =
          fun x ↦ Δ (φ : E3 → ℝ) x • h x - (φ : E3 → ℝ) x • (-((k : ℂ) ^ 2 * h x)) := by
        ext x; rw [hΔψ x]; simp only [ψ, Complex.real_smul]; ring
      rw [hsplit, integral_sub hi1 hi2, sub_eq_zero] at h0
      exact h0
    have hn_pde : ∀ y : E3, Δ hn y + (k : ℂ) ^ 2 * hn y = -(0 : E3 → ℂ) y := fun y ↦ by
      have hΔn := TauCeti.laplacian_convolution_apply_eq_of_integral_laplacian_smul_eq (μ := volume)
        hh_loc hh_test hρ_cd hρ_cs (y := y) (fun _ _ ↦ trivial)
      change Δ hn y = (ρ ⋆[lsmul ℝ ℝ, volume] fun z ↦ -((k : ℂ) ^ 2 * h z)) y at hΔn
      have hrhs : (ρ ⋆[lsmul ℝ ℝ, volume] fun z ↦ -((k : ℂ) ^ 2 * h z)) y =
          -((k : ℂ) ^ 2 * hn y) := by
        simp only [hn, convolution_def, lsmul_apply, Complex.real_smul]
        rw [show (fun t : E3 ↦ (ρ t : ℂ) * -((k : ℂ) ^ 2 * h (y - t))) =
            fun t ↦ -((k : ℂ) ^ 2 * ((ρ t : ℂ) * h (y - t))) from funext fun _ ↦ by ring,
          integral_neg, integral_const_mul]
      rw [hΔn, hrhs, Pi.zero_apply, neg_zero, neg_add_cancel]
    have hls := HelmholtzPDE.lippmannSchwinger_eq_integral_helmholtzGreen3D_of_hasCompactSupport
      k hn_cd hn_out HasCompactSupport.zero hn_pde
    ext y
    simpa using hls y
  have hae_lim := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume)
    (φ := φb) (K := 2) (ContDiffBump.tendsto_rOut_shrinking one_pos)
    (Eventually.of_forall fun n ↦ (ContDiffBump.rOut_shrinking_eq_two_mul_rIn one_pos n).le) hh_loc
  filter_upwards [hae_lim] with y hy
  have hy0 : Tendsto (fun _ : ℕ ↦ (0 : ℂ)) atTop (𝓝 (h y)) :=
    hy.congr fun n ↦ congrFun (hconv_zero n) y
  exact sub_eq_zero.mp (tendsto_nhds_unique hy0 tendsto_const_nhds)

end Papers.arxiv_2505_07566
