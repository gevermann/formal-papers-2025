module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natasha S. Sharma, Giordano Tierra,
   "Unconditionally Energy Stable Second-Order Numerical Scheme for a Microemulsion Model",
   arXiv:2503.23516v1, https://arxiv.org/abs/2503.23516v1, DOI: https://doi.org/10.1137/24m168060x.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23516.Energy

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Continuous PDE Energy Laws, Mass Conservation, and Solution Witnesses

This module formalizes the continuous energy dissipation laws, mass conservation theorems, and
non-vacuity witnesses for Section 2 (`\label{sec:model}`) of the Gompper--Schick--Zschocke
microemulsion model:
1. **Coupled second-order conservation laws (`continuous_energy_law`,
   `continuous_mass_conservation`)**: on any bounded open convex polyhedron `openPolyhedron ν c`
   with pairwise distinct unit outer normals, smooth solutions of `SolvesSystemClassical` satisfy
   `(d/dt) E(φ(t), σ(t)) + M ‖∇μ(t)‖_{L²(Ω)}² = 0` and `(d/dt) ∫_Ω φ(t, x) dx = 0`, together
   with specializations `continuous_energy_law_polyhedronBox` and
   `continuous_mass_conservation_polyhedronBox` to orthogonal boxes `polyhedronBox a b`.
2. **Original sixth-order conservation laws (`continuous_sixthOrder_energy_law`,
   `continuous_sixthOrder_mass_conservation`)**: corresponding energy dissipation and mass
   conservation laws for `C⁶` solutions of `SolvesSixthOrderClassical`.
3. **Non-vacuity and boundary-condition separation witnesses (`solvesSystemClassical_witness`,
   `solvesSixthOrderClassical_witness`)**: concrete steady solutions and Neumann boundary
   failures on `polyhedronBox 0 1`.

## Main declarations

All public declarations below live in `namespace Papers.«arxiv-2503.23516»`:
- **Energy laws and mass conservation on bounded polyhedra and boxes**: `continuous_energy_law`,
  `continuous_mass_conservation`, `continuous_sixthOrder_energy_law`,
  `continuous_sixthOrder_mass_conservation`, `continuous_energy_law_polyhedronBox`,
  `continuous_mass_conservation_polyhedronBox`.
- **Non-vacuity and boundary separation witnesses**: `solvesSystemClassical_witness`,
  `solvesSixthOrderClassical_witness`.

## Source correspondence

`ME_GTCNSS.tex` (`arXiv:2503.23516`):
- **Section 2 (`\label{sec:model}`, lines 167--183, 222--280; `\label{eq:energylaw}`,
  `\label{eq:conservation}`, `\label{eq:proofeneaux1}`, `\label{eq:proofeneaux2}`)**:
  `continuous_energy_law`, `continuous_mass_conservation`, `continuous_sixthOrder_energy_law`,
  `continuous_sixthOrder_mass_conservation`, `continuous_energy_law_polyhedronBox`,
  `continuous_mass_conservation_polyhedronBox`.
-/

@[expose] public section

noncomputable section

open Bornology InnerProductSpace Laplacian MeasureTheory Module Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2503_23516

section CalculusHelpers

private lemma hasDerivAt_time_section {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℝ → F → ℝ} {W : Set (ℝ × F)} (hW : IsOpen W)
    {n : WithTop ℕ∞} (hn : n ≠ 0) (hφ : ContDiffOn ℝ n (Function.uncurry φ) W)
    {t : ℝ} {x : F} (htx : (t, x) ∈ W) :
    HasDerivAt (fun s ↦ φ s x) (deriv (fun s ↦ φ s x) t) t := by
  have hdiff := (hφ.contDiffAt (hW.mem_nhds htx)).differentiableAt hn
  exact (hdiff.comp t (differentiableAt_id.prodMk (differentiableAt_const x))).hasDerivAt

private lemma contDiffOn_space_section {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℝ → F → ℝ} {W : Set (ℝ × F)} {n : WithTop ℕ∞}
    (hW : IsOpen W) (hφ : ContDiffOn ℝ n (Function.uncurry φ) W) {t : ℝ} {V : Set F}
    (hV_W : ∀ x ∈ V, (t, x) ∈ W) : ContDiffOn ℝ n (φ t) V :=
  fun x hx ↦ ((hφ.contDiffAt (hW.mem_nhds (hV_W x hx))).comp x
    (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt

private lemma continuousOn_gradient_of_contDiffOn {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {u : F → ℝ} {V : Set F} (hV : IsOpen V)
    (hu : ContDiffOn ℝ 2 u V) : ContinuousOn (∇ u) V :=
  ((toDual ℝ F).symm.contDiff.comp_contDiffOn
    (hu.fderiv_of_isOpen hV (m := 0) (by norm_num))).continuousOn

private lemma trace_fderiv_smul_eq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {w : F → ℝ} {Ψ : F → F} {x : F}
    (hw : DifferentiableAt ℝ w x) (hΨ : DifferentiableAt ℝ Ψ x) :
    LinearMap.trace ℝ F (fderiv ℝ (fun y ↦ w y • Ψ y) x : F →ₗ[ℝ] F) =
      w x * LinearMap.trace ℝ F (fderiv ℝ Ψ x : F →ₗ[ℝ] F) + ⟪Ψ x, ∇ w x⟫_ℝ := by
  have hdw : HasFDerivAt w (toDual ℝ F (∇ w x)) x := hw.hasGradientAt.hasFDerivAt
  have hdΨ : HasFDerivAt Ψ (fderiv ℝ Ψ x) x := hΨ.hasFDerivAt
  have hd : HasFDerivAt (fun y ↦ w y • Ψ y)
      (w x • fderiv ℝ Ψ x + (toDual ℝ F (∇ w x)).smulRight (Ψ x)) x :=
    hdw.smul hdΨ
  rw [hd.fderiv, ContinuousLinearMap.toLinearMap_add, map_add]
  have h1 : LinearMap.trace ℝ F ((w x • fderiv ℝ Ψ x : F →L[ℝ] F) : F →ₗ[ℝ] F) =
      w x * LinearMap.trace ℝ F (fderiv ℝ Ψ x : F →ₗ[ℝ] F) := by
    change LinearMap.trace ℝ F (w x • (fderiv ℝ Ψ x : F →ₗ[ℝ] F)) = _
    exact map_smul _ _ _
  have h2 : LinearMap.trace ℝ F
      (((toDual ℝ F (∇ w x)).smulRight (Ψ x) : F →L[ℝ] F) : F →ₗ[ℝ] F) = ⟪Ψ x, ∇ w x⟫_ℝ := by
    let b := stdOrthonormalBasis ℝ F
    rw [LinearMap.trace_eq_sum_inner _ b]
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
      toDual_apply_apply, inner_smul_right]
    have hcomm : ∑ k, ⟪∇ w x, b k⟫_ℝ * ⟪b k, Ψ x⟫_ℝ = ∑ k, ⟪Ψ x, b k⟫_ℝ * ⟪b k, ∇ w x⟫_ℝ :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [real_inner_comm (∇ w x), real_inner_comm (Ψ x), mul_comm]
    rw [hcomm, b.sum_inner_mul_inner]
  rw [h1, h2]

private lemma trace_fderiv_gradient_eq_laplacian {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (u : F → ℝ) (x : F) :
    LinearMap.trace ℝ F (fderiv ℝ (∇ u) x : F →ₗ[ℝ] F) = Δ u x := by
  let b := stdOrthonormalBasis ℝ F
  have hgrad : ∇ u = (toDual ℝ F).symm.toContinuousLinearEquiv ∘ fderiv ℝ u := rfl
  have hfd : fderiv ℝ (∇ u) x =
      (toDual ℝ F).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ u) x) := by
    rw [hgrad, ContinuousLinearEquiv.comp_fderiv]
  rw [LinearMap.trace_eq_sum_inner _ b, laplacian_eq_traceL, traceL_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hfd, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  change ⟪b i, (toDual ℝ F).symm ((fderiv ℝ (fderiv ℝ u) x) (b i))⟫_ℝ = _
  rw [real_inner_comm, toDual_symm_apply]

end CalculusHelpers

/-! ### Continuous energy dissipation laws and mass conservation -/

section ConservationLaws

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {ι : Type*}

private lemma hasDerivAt_setIntegral_openPolyhedron {ν : ι → F} [Finite ι] {c : ι → ℝ}
    (hK : IsCompact (closure (openPolyhedron ν c))) (hfin : volume (openPolyhedron ν c) ≠ ⊤)
    {u : Set ℝ} (hu : IsOpen u) {t : ℝ} (htu : t ∈ u) {f : ℝ → F → ℝ}
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (u ×ˢ closure (openPolyhedron ν c))) :
    HasDerivAt (fun s ↦ ∫ x in openPolyhedron ν c, f s x)
      (∫ x in openPolyhedron ν c, deriv (fun s ↦ f s x) t) t := by
  have hfd := hasFDerivAt_integral_of_contDiffOn (hu.mem_nhds htu) hK hfin subset_closure hf
  refine (hfd.comp_hasDerivAt t (hasDerivAt_id t)).congr_deriv ?_
  change (∫ x in openPolyhedron ν c, fderiv ℝ (fun s ↦ f s x) t) (1 : ℝ) = _
  have hcont : ContinuousOn (fun x ↦ fderiv ℝ (fun s ↦ f s x) t)
      (closure (openPolyhedron ν c)) := by
    have hu1 : ContinuousOn (fun z : ℝ × F ↦ fderiv ℝ (fun s ↦ f s z.2) z.1)
        (u ×ˢ closure (openPolyhedron ν c)) :=
      (hf.fderiv_left hu (n := 0)).continuousOn
    exact hu1.comp (f := fun x ↦ (t, x)) (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨htu, hx⟩
  rw [ContinuousLinearMap.integral_apply
    ((hcont.integrableOn_compact hK).mono_set subset_closure) 1]
  exact setIntegral_congr_fun (isOpen_openPolyhedron ν c).measurableSet fun _ _ ↦ rfl

private lemma energy_law_pde1_integral {M : ℝ} {ν : ι → F} [Finite ι]
    (hν : ∀ i, ‖ν i‖ = 1) (hdist : Pairwise fun i j ↦ ν i ≠ ν j) {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) {V : Set F} (hV : IsOpen V)
    {μ_V φ_t : F → ℝ} (hμ_V : ContDiffOn ℝ 2 μ_V V) {χ : F → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ1 : ∀ x ∈ closure (openPolyhedron ν c), ∀ᶠ y in 𝓝 x, χ y = 1) (hχV : tsupport χ ⊆ V)
    (hPDE : ∀ x ∈ openPolyhedron ν c, φ_t x - M * Δ μ_V x = 0)
    (hbc : ∀ i : ι, ∀ x ∈ polyhedronFacet ν c i, ⟪∇ μ_V x, ν i⟫_ℝ = 0) :
    ∫ x in openPolyhedron ν c, (μ_V x * φ_t x + M * ‖∇ μ_V x‖ ^ 2) = 0 := by
  let _ := Fintype.ofFinite ι
  let uμ : F → ℝ := fun x ↦ χ x * μ_V x
  have huμ : ContDiff ℝ 2 uμ :=
    hμ_V.contDiff_smul_of_tsupport_subset hV (hχ.of_le (by simp)).contDiffOn hχV
  have huμ_ev : ∀ x ∈ closure (openPolyhedron ν c), uμ =ᶠ[𝓝 x] μ_V := fun x hx ↦ by
    filter_upwards [hχ1 x hx] with y hy; simp [uμ, hy]
  have hgreen1 := setIntegral_openPolyhedron_green_first hν hdist c hbdd huμ (huμ.of_le one_le_two)
  have hbc1 : ∀ i : ι, ∫ x in polyhedronFacet ν c i, uμ x * ⟪∇ uμ x, ν i⟫_ℝ
      ∂μHE[finrank ℝ F - 1] = 0 := fun i ↦ setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
    rw [(huμ_ev x (frontier_subset_closure hx.1)).gradient_eq, hbc i x hx, mul_zero]
  simp_rw [hbc1, Finset.sum_const_zero] at hgreen1
  have hgreen1' : ∫ x in openPolyhedron ν c, (μ_V x * Δ μ_V x + ‖∇ μ_V x‖ ^ 2) = 0 := by
    refine Eq.trans ?_ hgreen1
    refine setIntegral_congr_fun (isOpen_openPolyhedron ν c).measurableSet fun x hx ↦ ?_
    have hev := huμ_ev x (subset_closure hx)
    rw [hev.self_of_nhds, (laplacian_congr_nhds hev).self_of_nhds, hev.gradient_eq,
      real_inner_self_eq_norm_sq]
  have hmul := congrArg (M * ·) hgreen1'
  rw [mul_zero, ← integral_const_mul] at hmul
  refine Eq.trans ?_ hmul
  refine setIntegral_congr_fun (isOpen_openPolyhedron ν c).measurableSet fun x hx ↦ ?_
  rw [sub_eq_zero.mp (hPDE x hx)]; ring

private lemma energy_law_div_integral {h0 β g2 g0 lam : ℝ} {ν : ι → F} [Finite ι]
    (hν : ∀ i, ‖ν i‖ = 1) (hdist : Pairwise fun i j ↦ ν i ≠ ν j) {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) {V : Set F} (hV : IsOpen V)
    (hKV : closure (openPolyhedron ν c) ⊆ V) {φ_V μ_V σ_V φ_t : F → ℝ}
    (hφ_V : ContDiffOn ℝ 3 φ_V V) (hσ_V : ContDiffOn ℝ 2 σ_V V) (hφt_V : ContDiffOn ℝ 2 φ_t V)
    {χ : F → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ1 : ∀ x ∈ closure (openPolyhedron ν c), ∀ᶠ y in 𝓝 x, χ y = 1) (hχV : tsupport χ ⊆ V)
    (hPDE : ∀ x ∈ openPolyhedron ν c,
      β * f0Deriv h0 (φ_V x) + (1 / 2 : ℝ) * gCoeffDeriv g2 (φ_V x) * ‖∇ φ_V x‖ ^ 2 -
        LinearMap.trace ℝ F (fderiv ℝ (fun y ↦ gCoeff g2 g0 (φ_V y) • ∇ φ_V y) x : F →ₗ[ℝ] F) -
        lam * Δ σ_V x = μ_V x)
    (hbc : ∀ i : ι, ∀ x ∈ polyhedronFacet ν c i,
      ⟪gCoeff g2 g0 (φ_V x) • ∇ φ_V x + lam • ∇ σ_V x, ν i⟫_ℝ = 0) :
    ∫ x in openPolyhedron ν c,
      ((β * f0Deriv h0 (φ_V x) + (1 / 2 : ℝ) * gCoeffDeriv g2 (φ_V x) * ‖∇ φ_V x‖ ^ 2 -
          μ_V x) * φ_t x +
        ⟪gCoeff g2 g0 (φ_V x) • ∇ φ_V x, ∇ φ_t x⟫_ℝ + lam * ⟪∇ σ_V x, ∇ φ_t x⟫_ℝ) = 0 := by
  let _ := Fintype.ofFinite ι
  have hgrad_φ_V : ContDiffOn ℝ 1 (∇ φ_V) V :=
    (toDual ℝ F).symm.contDiff.comp_contDiffOn
      ((hφ_V.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).fderiv_of_isOpen hV le_rfl)
  have hgrad_σ_V : ContDiffOn ℝ 1 (∇ σ_V) V :=
    (toDual ℝ F).symm.contDiff.comp_contDiffOn (hσ_V.fderiv_of_isOpen hV le_rfl)
  have hg1 : ContDiffOn ℝ 1 (fun y ↦ gCoeff g2 g0 (φ_V y)) V := by
    simp_rw [gCoeff_def]; exact (contDiffOn_const.mul ((hφ_V.of_le (by norm_num)).pow 2)).add
      contDiffOn_const
  let Ψ_raw : F → F := fun y ↦ gCoeff g2 g0 (φ_V y) • ∇ φ_V y + lam • ∇ σ_V y
  have hΨ_V : ContDiffOn ℝ 1 Ψ_raw V := (hg1.smul hgrad_φ_V).add (contDiffOn_const.smul hgrad_σ_V)
  let Φ_raw : F → F := fun y ↦ φ_t y • Ψ_raw y
  let Φ : F → F := fun y ↦ χ y • Φ_raw y
  have hΦ : ContDiff ℝ 1 Φ := ((hφt_V.of_le one_le_two).smul hΨ_V).contDiff_smul_of_tsupport_subset
    hV (hχ.of_le (by simp)).contDiffOn hχV
  have hdiv := setIntegral_openPolyhedron_trace_fderiv hν hdist c hbdd hΦ
  have hbc2 : ∀ i : ι, ∫ x in polyhedronFacet ν c i, ⟪Φ x, ν i⟫_ℝ ∂μHE[finrank ℝ F - 1] = 0 :=
    fun i ↦ setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      have h1 : χ x = 1 := (hχ1 x (frontier_subset_closure hx.1)).self_of_nhds
      simp only [Φ, Φ_raw, Ψ_raw, h1, one_smul, real_inner_smul_left, hbc i x hx, mul_zero]
  simp_rw [hbc2, Finset.sum_const_zero] at hdiv
  refine Eq.trans ?_ hdiv
  refine setIntegral_congr_fun (isOpen_openPolyhedron ν c).measurableSet fun x hx ↦ ?_
  have hxV : x ∈ V := hKV (subset_closure hx)
  have hΦ_ev : Φ =ᶠ[𝓝 x] Φ_raw := by
    filter_upwards [hχ1 x (subset_closure hx)] with y hy; simp [Φ, hy]
  have hw_diff := (hφt_V.differentiableOn (by norm_num) x hxV).differentiableAt (hV.mem_nhds hxV)
  have hΨ_diff := (hΨ_V.differentiableOn one_ne_zero x hxV).differentiableAt (hV.mem_nhds hxV)
  have hG_diff := ((hg1.smul hgrad_φ_V).differentiableOn one_ne_zero x hxV).differentiableAt
    (hV.mem_nhds hxV)
  have hL_diff := ((contDiffOn_const (c := lam)).smul hgrad_σ_V |>.differentiableOn one_ne_zero
    x hxV).differentiableAt (hV.mem_nhds hxV)
  rw [hΦ_ev.fderiv_eq]
  change _ = LinearMap.trace ℝ F (fderiv ℝ (fun y ↦ φ_t y • Ψ_raw y) x : F →ₗ[ℝ] F)
  rw [trace_fderiv_smul_eq hw_diff hΨ_diff]
  have hfd_add : fderiv ℝ Ψ_raw x =
      fderiv ℝ (fun y ↦ gCoeff g2 g0 (φ_V y) • ∇ φ_V y) x +
        fderiv ℝ (fun y ↦ lam • ∇ σ_V y) x := fderiv_add hG_diff hL_diff
  have hfd_smul : fderiv ℝ (fun y ↦ lam • ∇ σ_V y) x = lam • fderiv ℝ (∇ σ_V) x :=
    fderiv_const_smul (hgrad_σ_V.differentiableOn one_ne_zero x hxV |>.differentiableAt
      (hV.mem_nhds hxV)) lam
  have htr_Ψ : LinearMap.trace ℝ F (fderiv ℝ Ψ_raw x : F →ₗ[ℝ] F) =
      LinearMap.trace ℝ F (fderiv ℝ (fun y ↦ gCoeff g2 g0 (φ_V y) • ∇ φ_V y) x : F →ₗ[ℝ] F) +
        lam * Δ σ_V x := by
    rw [hfd_add, ContinuousLinearMap.toLinearMap_add, map_add, hfd_smul]
    congr 1
    change LinearMap.trace ℝ F (lam • (fderiv ℝ (∇ σ_V) x : F →ₗ[ℝ] F)) = _
    rw [map_smul, smul_eq_mul, trace_fderiv_gradient_eq_laplacian]
  have hPDE2 := hPDE x hx
  rw [htr_Ψ, show LinearMap.trace ℝ F
      (fderiv ℝ (fun y ↦ gCoeff g2 g0 (φ_V y) • ∇ φ_V y) x : F →ₗ[ℝ] F) + lam * Δ σ_V x =
      β * f0Deriv h0 (φ_V x) + (1 / 2 : ℝ) * gCoeffDeriv g2 (φ_V x) * ‖∇ φ_V x‖ ^ 2 - μ_V x by
    linarith]
  simp only [Ψ_raw, inner_add_left, real_inner_smul_left]; ring

private lemma energy_law_sigma_integral (lam : ℝ) {ν : ι → F} [Finite ι]
    (hν : ∀ i, ‖ν i‖ = 1) (hdist : Pairwise fun i j ↦ ν i ≠ ν j) {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) {I : Set ℝ} (hI : IsOpen I) {W : Set (ℝ × F)}
    (hW : IsOpen W) (hIW : I ×ˢ closure (openPolyhedron ν c) ⊆ W) {V : Set F} (hV : IsOpen V)
    {φ σ : ℝ → F → ℝ} (hφ : ContDiffOn ℝ 3 (Function.uncurry φ) W)
    (hσ : ContDiffOn ℝ 2 (Function.uncurry σ) W) {t : ℝ} (ht : t ∈ I)
    {φ_t : F → ℝ} (hφt_def : ∀ y, φ_t y = deriv (fun s ↦ φ s y) t)
    (hφt_V : ContDiffOn ℝ 2 φ_t V) (hσ_V : ContDiffOn ℝ 2 (σ t) V)
    {χ : F → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ1 : ∀ x ∈ closure (openPolyhedron ν c), ∀ᶠ y in 𝓝 x, χ y = 1) (hχV : tsupport χ ⊆ V)
    (hσ_eq : ∀ s ∈ I, ∀ x ∈ openPolyhedron ν c, σ s x = -Δ (φ s) x)
    (hbc : ∀ s ∈ I, ∀ i : ι, ∀ x ∈ polyhedronFacet ν c i, ⟪∇ (φ s) x, ν i⟫_ℝ = 0) :
    ∫ x in openPolyhedron ν c,
      (lam * σ t x * deriv (fun s ↦ σ s x) t - lam * ⟪∇ (σ t) x, ∇ φ_t x⟫_ℝ) = 0 := by
  let _ := Fintype.ofFinite ι
  let uφt : F → ℝ := fun x ↦ χ x * φ_t x
  let uσ : F → ℝ := fun x ↦ χ x * σ t x
  have huφt : ContDiff ℝ 2 uφt :=
    hφt_V.contDiff_smul_of_tsupport_subset hV (hχ.of_le (by simp)).contDiffOn hχV
  have huσ : ContDiff ℝ 2 uσ :=
    hσ_V.contDiff_smul_of_tsupport_subset hV (hχ.of_le (by simp)).contDiffOn hχV
  have huφt_ev : ∀ x ∈ closure (openPolyhedron ν c), uφt =ᶠ[𝓝 x] φ_t := fun x hx ↦ by
    filter_upwards [hχ1 x hx] with y hy; simp [uφt, hy]
  have huσ_ev : ∀ x ∈ closure (openPolyhedron ν c), uσ =ᶠ[𝓝 x] σ t := fun x hx ↦ by
    filter_upwards [hχ1 x hx] with y hy; simp [uσ, hy]
  have hgreen2 := setIntegral_openPolyhedron_green_first hν hdist c hbdd huφt
    (huσ.of_le one_le_two)
  have hbc3 : ∀ i : ι, ∫ x in polyhedronFacet ν c i, uσ x * ⟪∇ uφt x, ν i⟫_ℝ
      ∂μHE[finrank ℝ F - 1] = 0 := fun i ↦ setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
    have htx : (t, x) ∈ W := hIW ⟨ht, frontier_subset_closure hx.1⟩
    have hder : HasDerivAt (fun s ↦ ⟪∇ (φ s) x, ν i⟫_ℝ) ⟪∇ φ_t x, ν i⟫_ℝ t := by
      have h := (hasDerivAt_grad_eq_grad_timeDeriv hW (hφ.of_le (by norm_num)) htx).inner ℝ
        (hasDerivAt_const t (ν i))
      rwa [show (fun y ↦ deriv (fun s ↦ φ s y) t) = φ_t from (funext hφt_def).symm,
        inner_zero_right, zero_add] at h
    have hzero_ev : (fun s ↦ ⟪∇ (φ s) x, ν i⟫_ℝ) =ᶠ[𝓝 t] 0 := by
      filter_upwards [hI.mem_nhds ht] with s hs; exact hbc s hs i x hx
    have hnorm0 : ⟪∇ φ_t x, ν i⟫_ℝ = 0 :=
      hder.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hzero_ev)
    rw [(huφt_ev x (frontier_subset_closure hx.1)).gradient_eq, hnorm0, mul_zero]
  simp_rw [hbc3, Finset.sum_const_zero] at hgreen2
  have hmul := congrArg (-lam * ·) hgreen2
  rw [mul_zero, ← integral_const_mul] at hmul
  refine Eq.trans ?_ hmul
  refine setIntegral_congr_fun (isOpen_openPolyhedron ν c).measurableSet fun x hx ↦ ?_
  have htx : (t, x) ∈ W := hIW ⟨ht, subset_closure hx⟩
  have hΔ_der : HasDerivAt (fun s ↦ -Δ (φ s) x) (-Δ φ_t x) t := by
    have h := (hasDerivAt_laplacian_eq_laplacian_timeDeriv hW hφ htx).neg
    rwa [show (fun y ↦ deriv (fun s ↦ φ s y) t) = φ_t from (funext hφt_def).symm] at h
  have heq_ev : (fun s ↦ σ s x) =ᶠ[𝓝 t] fun s ↦ -Δ (φ s) x := by
    filter_upwards [hI.mem_nhds ht] with s hs; exact hσ_eq s hs x hx
  have hσt : deriv (fun s ↦ σ s x) t = -Δ φ_t x :=
    (hasDerivAt_time_section hW (by norm_num) hσ htx).unique
      (hΔ_der.congr_of_eventuallyEq heq_ev)
  have hevφ := huφt_ev x (subset_closure hx)
  have hevσ := huσ_ev x (subset_closure hx)
  rw [hevσ.self_of_nhds, (laplacian_congr_nhds hevφ).self_of_nhds, hevφ.gradient_eq,
    hevσ.gradient_eq, real_inner_comm (∇ φ_t x), hσt]; ring

/-- **Continuous energy dissipation law** on a bounded open convex polyhedron:
any sufficiently smooth solution of the coupled second-order microemulsion PDE system on an open
time interval `I` satisfies `(d/dt) E(φ(t), σ(t)) + M ‖∇μ(t)‖_{L²(Ω)}² = 0` for all `t ∈ I`. -/
theorem continuous_energy_law {h0 β g2 g0 lam M : ℝ} {ν : ι → F} [Finite ι]
    (hν : ∀ i, ‖ν i‖ = 1) (hdist : Pairwise fun i j ↦ ν i ≠ ν j) {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) {I : Set ℝ} (hI : IsOpen I) {W : Set (ℝ × F)}
    (hW : IsOpen W) (hIW : I ×ˢ closure (openPolyhedron ν c) ⊆ W) {φ μ σ : ℝ → F → ℝ}
    (hφ : ContDiffOn ℝ 3 (Function.uncurry φ) W)
    (hμ : ContDiffOn ℝ 2 (Function.uncurry μ) W)
    (hσ : ContDiffOn ℝ 2 (Function.uncurry σ) W)
    (hsol : SolvesSystemClassical h0 β g2 g0 lam M ν c I φ μ σ) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt
        (fun s ↦ freeEnergy h0 β g2 g0 lam volume (openPolyhedronOpens ν c) (φ s) (σ s))
        (-M * ∫ x in openPolyhedron ν c, ‖∇ (μ t) x‖ ^ 2) t ∧
      deriv (fun s ↦ freeEnergy h0 β g2 g0 lam volume (openPolyhedronOpens ν c) (φ s) (σ s)) t +
        M * ∫ x in openPolyhedron ν c, ‖∇ (μ t) x‖ ^ 2 = 0 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hK : IsCompact (closure (openPolyhedron ν c)) := hbdd.isCompact_closure
  obtain ⟨u, V, hu, hV, htu_sub, hKV, huVW⟩ :=
    generalized_tube_lemma isCompact_singleton hK hW
      (fun ⟨s, x⟩ ⟨hs, hx⟩ ↦ hIW ⟨hs ▸ ht, hx⟩)
  have htu : t ∈ u := Set.singleton_subset_iff.mp htu_sub
  have hfin : volume (openPolyhedron ν c) ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt hK.measure_lt_top).ne
  set E_dens : ℝ → F → ℝ := fun s x ↦
    energyDensity h0 β g2 g0 lam (φ s x) (∇ (φ s) x) (σ s x)
  have hEdens_cd : ContDiffOn ℝ 1 E_dens.uncurry (u ×ˢ closure (openPolyhedron ν c)) := by
    have hf0 := hφ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
    have hgφ := (contDiffOn_spaceGradient_prod hW hφ).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    have hpow6 : ContDiffOn ℝ 1 (fun z ↦ f0 h0 (Function.uncurry φ z)) W := by
      simp_rw [f0_expanded]
      exact ((((hf0.pow 6).add (contDiffOn_const.mul (hf0.pow 4))).add
        (contDiffOn_const.mul (hf0.pow 2))).add contDiffOn_const)
    have hgcoeff : ContDiffOn ℝ 1 (fun z ↦ gCoeff g2 g0 (Function.uncurry φ z)) W := by
      simp_rw [gCoeff_def]; exact (contDiffOn_const.mul (hf0.pow 2)).add contDiffOn_const
    have hcd := ((contDiffOn_const (c := β).mul hpow6).add
      ((contDiffOn_const (c := (1 / 2 : ℝ)).mul hgcoeff).mul (hgφ.inner ℝ hgφ))).add
      (contDiffOn_const (c := lam / 2).mul ((hσ.of_le (by norm_num)).pow 2))
    refine (hcd.mono ((prod_mono_right hKV).trans huVW)).congr fun ⟨s, x⟩ _ ↦ ?_
    simp [E_dens, energyDensity_def]
  have hderiv_param := hasDerivAt_setIntegral_openPolyhedron hK hfin hu htu hEdens_cd
  let φ_t : F → ℝ := fun y ↦ deriv (fun s ↦ φ s y) t
  let σ_t : F → ℝ := fun y ↦ deriv (fun s ↦ σ s y) t
  have hpt_deriv : ∀ x ∈ openPolyhedron ν c, deriv (fun s ↦ E_dens s x) t =
      (β * f0Deriv h0 (φ t x) + (1 / 2 : ℝ) * gCoeffDeriv g2 (φ t x) * ‖∇ (φ t) x‖ ^ 2) *
          φ_t x +
        ⟪gCoeff g2 g0 (φ t x) • ∇ (φ t) x, ∇ φ_t x⟫_ℝ + lam * σ t x * σ_t x := fun x hx ↦
    have htx : (t, x) ∈ W := hIW ⟨ht, subset_closure hx⟩
    (hasDerivAt_energyDensity h0 β g2 g0 lam (hasDerivAt_time_section hW (by norm_num) hφ htx)
      (hasDerivAt_grad_eq_grad_timeDeriv hW (hφ.of_le (by norm_num)) htx)
      (hasDerivAt_time_section hW (by norm_num) hσ htx)).deriv
  have hE_eq : (fun s ↦ freeEnergy h0 β g2 g0 lam volume (openPolyhedronOpens ν c) (φ s) (σ s)) =
      fun s ↦ ∫ x in openPolyhedron ν c, E_dens s x := by
    funext s; rw [freeEnergy_def, coe_openPolyhedronOpens]
  have hderiv_raw : HasDerivAt
      (fun s ↦ freeEnergy h0 β g2 g0 lam volume (openPolyhedronOpens ν c) (φ s) (σ s))
      (∫ x in openPolyhedron ν c,
        ((β * f0Deriv h0 (φ t x) + (1 / 2 : ℝ) * gCoeffDeriv g2 (φ t x) * ‖∇ (φ t) x‖ ^ 2) *
            φ_t x +
          ⟪gCoeff g2 g0 (φ t x) • ∇ (φ t) x, ∇ φ_t x⟫_ℝ + lam * σ t x * σ_t x)) t := by
    rw [hE_eq]
    exact hderiv_param.congr_deriv
      (setIntegral_congr_fun (isOpen_openPolyhedron ν c).measurableSet hpt_deriv)
  obtain ⟨χ, hχ, -, hχ1, _, hχV⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one hV hKV
  have hV_W : ∀ x ∈ V, (t, x) ∈ W := fun x hx ↦ huVW ⟨htu, hx⟩
  have hφt_V : ContDiffOn ℝ 2 φ_t V := fun x hx ↦
    (contDiffAt_timeDeriv hW hφ (hV_W x hx)).contDiffWithinAt
  have hφ_V := contDiffOn_space_section hW hφ hV_W
  have hμ_V := contDiffOn_space_section hW hμ hV_W
  have hσ_V := contDiffOn_space_section hW hσ hV_W
  have hPDE1 := energy_law_pde1_integral hν hdist hbdd hV hμ_V hχ hχ1 hχV
    (hsol t ht).1 (fun i x hx ↦ ((hsol t ht).2.2.2 i x hx).1)
  have hdiv_int := energy_law_div_integral hν hdist hbdd hV hKV hφ_V hσ_V hφt_V hχ hχ1 hχV
    (hsol t ht).2.1 (fun i x hx ↦ ((hsol t ht).2.2.2 i x hx).2.1)
  have hσt_eq := energy_law_sigma_integral lam hν hdist hbdd hI hW hIW hV hφ hσ ht
    (fun _ ↦ rfl) hφt_V hσ_V hχ hχ1 hχV (fun s hs x hx ↦ (hsol s hs).2.2.1 x hx)
    (fun s hs i x hx ↦ ((hsol s hs).2.2.2 i x hx).2.2)
  have hint_on : ∀ {g : F → ℝ}, ContinuousOn g V → IntegrableOn g (openPolyhedron ν c) :=
    fun hg ↦ (hg.mono hKV).integrableOn_compact hK |>.mono_set subset_closure
  have hgrad_φ1 := continuousOn_gradient_of_contDiffOn hV (hφ_V.of_le (by norm_num))
  have hgrad_σ1 := continuousOn_gradient_of_contDiffOn hV hσ_V
  have hgφt1 := continuousOn_gradient_of_contDiffOn hV hφt_V
  have hgμ1 := continuousOn_gradient_of_contDiffOn hV hμ_V
  have hint_div : IntegrableOn (fun x ↦
      (β * f0Deriv h0 (φ t x) + (1 / 2 : ℝ) * gCoeffDeriv g2 (φ t x) * ‖∇ (φ t) x‖ ^ 2 -
          μ t x) * φ_t x +
        ⟪gCoeff g2 g0 (φ t x) • ∇ (φ t) x, ∇ φ_t x⟫_ℝ + lam * ⟪∇ (σ t) x, ∇ φ_t x⟫_ℝ)
      (openPolyhedron ν c) :=
    hint_on ((((((continuousOn_const.mul ((continuous_f0Deriv h0).comp_continuousOn
        hφ_V.continuousOn)).add ((continuousOn_const.mul
        ((continuous_gCoeffDeriv g2).comp_continuousOn hφ_V.continuousOn)).mul
        (hgrad_φ1.norm.pow 2))).sub hμ_V.continuousOn).mul hφt_V.continuousOn).add
      (((continuous_gCoeff g2 g0).comp_continuousOn hφ_V.continuousOn).smul hgrad_φ1 |>.inner
        hgφt1)).add (continuousOn_const.mul (hgrad_σ1.inner hgφt1)))
  have hint_σt : IntegrableOn (fun x ↦ lam * σ t x * σ_t x - lam * ⟪∇ (σ t) x, ∇ φ_t x⟫_ℝ)
      (openPolyhedron ν c) :=
    hint_on (((continuousOn_const.mul hσ_V.continuousOn).mul fun x hx ↦
      (contDiffAt_timeDeriv hW hσ (hV_W x hx)).continuousAt.continuousWithinAt).sub
      (continuousOn_const.mul (hgrad_σ1.inner hgφt1)))
  have hint_PDE1 : IntegrableOn (fun x ↦ μ t x * φ_t x + M * ‖∇ (μ t) x‖ ^ 2)
      (openPolyhedron ν c) :=
    hint_on ((hμ_V.continuousOn.mul hφt_V.continuousOn).add
      (continuousOn_const.mul (hgμ1.norm.pow 2)))
  have hint_dissip : IntegrableOn (fun x ↦ M * ‖∇ (μ t) x‖ ^ 2) (openPolyhedron ν c) :=
    hint_on (continuousOn_const.mul (hgμ1.norm.pow 2))
  have hint_res : IntegrableOn (fun x ↦
      (β * f0Deriv h0 (φ t x) + (1 / 2 : ℝ) * gCoeffDeriv g2 (φ t x) * ‖∇ (φ t) x‖ ^ 2) *
          φ_t x +
        ⟪gCoeff g2 g0 (φ t x) • ∇ (φ t) x, ∇ φ_t x⟫_ℝ + lam * σ t x * σ_t x)
      (openPolyhedron ν c) := by
    refine (((hint_div.add hint_σt).add hint_PDE1).sub hint_dissip).congr_fun
      (fun x _ ↦ ?_) (isOpen_openPolyhedron ν c).measurableSet
    dsimp only [Pi.add_apply, Pi.sub_apply]; ring
  have hsum : ∫ x in openPolyhedron ν c,
      ((β * f0Deriv h0 (φ t x) + (1 / 2 : ℝ) * gCoeffDeriv g2 (φ t x) * ‖∇ (φ t) x‖ ^ 2) *
          φ_t x +
        ⟪gCoeff g2 g0 (φ t x) • ∇ (φ t) x, ∇ φ_t x⟫_ℝ + lam * σ t x * σ_t x) =
      -M * ∫ x in openPolyhedron ν c, ‖∇ (μ t) x‖ ^ 2 := by
    have hcomb := integral_add (hint_div.add hint_σt) hint_PDE1
    dsimp only [Pi.add_apply] at hcomb
    have heq_f : (fun x ↦
        ((β * f0Deriv h0 (φ t x) + (1 / 2 : ℝ) * gCoeffDeriv g2 (φ t x) * ‖∇ (φ t) x‖ ^ 2 -
            μ t x) * φ_t x +
          ⟪gCoeff g2 g0 (φ t x) • ∇ (φ t) x, ∇ φ_t x⟫_ℝ + lam * ⟪∇ (σ t) x, ∇ φ_t x⟫_ℝ) +
        (lam * σ t x * σ_t x - lam * ⟪∇ (σ t) x, ∇ φ_t x⟫_ℝ) +
        (μ t x * φ_t x + M * ‖∇ (μ t) x‖ ^ 2)) = fun x ↦
        ((β * f0Deriv h0 (φ t x) + (1 / 2 : ℝ) * gCoeffDeriv g2 (φ t x) * ‖∇ (φ t) x‖ ^ 2) *
            φ_t x +
          ⟪gCoeff g2 g0 (φ t x) • ∇ (φ t) x, ∇ φ_t x⟫_ℝ + lam * σ t x * σ_t x) +
        M * ‖∇ (μ t) x‖ ^ 2 := by funext x; ring
    have hzero : ∫ x in openPolyhedron ν c,
        (((β * f0Deriv h0 (φ t x) + (1 / 2 : ℝ) * gCoeffDeriv g2 (φ t x) * ‖∇ (φ t) x‖ ^ 2) *
            φ_t x +
          ⟪gCoeff g2 g0 (φ t x) • ∇ (φ t) x, ∇ φ_t x⟫_ℝ + lam * σ t x * σ_t x) +
        M * ‖∇ (μ t) x‖ ^ 2) = 0 := by
      rw [← heq_f, hcomb, integral_add hint_div hint_σt, hdiv_int, hσt_eq, hPDE1, add_zero,
        add_zero]
    rw [integral_add hint_res hint_dissip, integral_const_mul] at hzero; linarith
  have hmain : HasDerivAt
      (fun s ↦ freeEnergy h0 β g2 g0 lam volume (openPolyhedronOpens ν c) (φ s) (σ s))
      (-M * ∫ x in openPolyhedron ν c, ‖∇ (μ t) x‖ ^ 2) t :=
    hderiv_raw.congr_deriv hsum
  refine ⟨hmain, ?_⟩
  rw [hmain.deriv]; ring

/-- **Continuous mass conservation** on a bounded open convex polyhedron:
for any smooth solution of the coupled second-order microemulsion PDE system over a time set `I`,
`(d/dt) ∫_Ω φ(t, x) dx = 0` for all `t ∈ I`. -/
theorem continuous_mass_conservation {h0 β g2 g0 lam M : ℝ} {ν : ι → F} [Finite ι]
    (hν : ∀ i, ‖ν i‖ = 1) (hdist : Pairwise fun i j ↦ ν i ≠ ν j) {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) {I : Set ℝ} {W : Set (ℝ × F)}
    (hW : IsOpen W) (hIW : I ×ˢ closure (openPolyhedron ν c) ⊆ W) {φ μ σ : ℝ → F → ℝ}
    (hφ : ContDiffOn ℝ 2 (Function.uncurry φ) W)
    (hμ : ContDiffOn ℝ 2 (Function.uncurry μ) W)
    (hsol : SolvesSystemClassical h0 β g2 g0 lam M ν c I φ μ σ) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ ∫ x in openPolyhedron ν c, φ s x) 0 t ∧
      deriv (fun s ↦ ∫ x in openPolyhedron ν c, φ s x) t = 0 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hK : IsCompact (closure (openPolyhedron ν c)) := hbdd.isCompact_closure
  obtain ⟨u, V, hu, hV, htu_sub, hKV, huVW⟩ :=
    generalized_tube_lemma isCompact_singleton hK hW
      (fun ⟨s, x⟩ ⟨hs, hx⟩ ↦ hIW ⟨hs ▸ ht, hx⟩)
  have htu : t ∈ u := Set.singleton_subset_iff.mp htu_sub
  have hfin : volume (openPolyhedron ν c) ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt hK.measure_lt_top).ne
  have hderiv_param := hasDerivAt_setIntegral_openPolyhedron hK hfin hu htu
    ((hφ.of_le one_le_two).mono ((prod_mono_right hKV).trans huVW))
  obtain ⟨χ, hχ, -, hχ1, _, hχV⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one hV hKV
  have hμ_V := contDiffOn_space_section hW hμ (fun x hx ↦ huVW ⟨htu, hx⟩)
  let uμ : F → ℝ := fun x ↦ χ x * μ t x
  have huμ : ContDiff ℝ 2 uμ :=
    hμ_V.contDiff_smul_of_tsupport_subset hV (hχ.of_le (by simp)).contDiffOn hχV
  have huμ_ev : ∀ x ∈ closure (openPolyhedron ν c), uμ =ᶠ[𝓝 x] μ t := fun x hx ↦ by
    filter_upwards [hχ1 x hx] with y hy; simp [uμ, hy]
  have hgreen := setIntegral_openPolyhedron_green_first hν hdist c hbdd huμ
    (contDiff_const (c := (1 : ℝ)))
  have hbc : ∀ i : ι, ∫ x in polyhedronFacet ν c i, (1 : ℝ) * ⟪∇ uμ x, ν i⟫_ℝ
      ∂μHE[finrank ℝ F - 1] = 0 := fun i ↦ setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
    rw [(huμ_ev x (frontier_subset_closure hx.1)).gradient_eq,
      ((hsol t ht).2.2.2 i x hx).1, mul_zero]
  simp_rw [hbc, Finset.sum_const_zero] at hgreen
  have hΔ0 : ∫ x in openPolyhedron ν c, Δ (μ t) x = 0 := by
    refine Eq.trans ?_ hgreen
    refine setIntegral_congr_fun (isOpen_openPolyhedron ν c).measurableSet fun x hx ↦ ?_
    rw [(laplacian_congr_nhds (huμ_ev x (subset_closure hx))).self_of_nhds]; simp
  have hmass : ∫ x in openPolyhedron ν c, deriv (fun s ↦ φ s x) t = 0 := by
    calc ∫ x in openPolyhedron ν c, deriv (fun s ↦ φ s x) t
        = ∫ x in openPolyhedron ν c, M * Δ (μ t) x :=
          setIntegral_congr_fun (isOpen_openPolyhedron ν c).measurableSet
            fun x hx ↦ sub_eq_zero.mp ((hsol t ht).1 x hx)
      _ = M * ∫ x in openPolyhedron ν c, Δ (μ t) x := integral_const_mul _ _
      _ = 0 := by rw [hΔ0, mul_zero]
  have hmain := hderiv_param.congr_deriv hmass
  exact ⟨hmain, hmain.deriv⟩

/-- **Continuous energy dissipation law for the original sixth-order PDE** on a bounded open
convex polyhedron: any `C⁶` solution `φ` of `SolvesSixthOrderClassical` on an open time interval
`I` satisfies `(d/dt) E_orig(φ(t)) + M ‖∇(δE / δφ)(t)‖_{L²(Ω)}² = 0` for all `t ∈ I`. -/
theorem continuous_sixthOrder_energy_law {h0 β g2 g0 lam M : ℝ} {ν : ι → F} [Finite ι]
    (hν : ∀ i, ‖ν i‖ = 1) (hdist : Pairwise fun i j ↦ ν i ≠ ν j) {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) {I : Set ℝ} (hI : IsOpen I) {W : Set (ℝ × F)}
    (hW : IsOpen W) (hIW : I ×ˢ closure (openPolyhedron ν c) ⊆ W) {φ : ℝ → F → ℝ}
    (hφ : ContDiffOn ℝ 6 (Function.uncurry φ) W)
    (hsol : SolvesSixthOrderClassical h0 β g2 g0 lam M ν c I φ) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt
        (fun s ↦ freeEnergyOrig h0 β g2 g0 lam volume (openPolyhedronOpens ν c) (φ s))
        (-M * ∫ x in openPolyhedron ν c,
          ‖∇ (chemPotClassical h0 β g2 g0 lam (φ t)) x‖ ^ 2) t ∧
      deriv (fun s ↦ freeEnergyOrig h0 β g2 g0 lam volume (openPolyhedronOpens ν c) (φ s)) t +
        M * ∫ x in openPolyhedron ν c,
          ‖∇ (chemPotClassical h0 β g2 g0 lam (φ t)) x‖ ^ 2 = 0 := by
  have hμ : ContDiffOn ℝ 2
      (Function.uncurry (fun s ↦ chemPotClassical h0 β g2 g0 lam (φ s))) W :=
    contDiffOn_chemPotClassical_prod h0 β g2 g0 lam hW hφ
  have hσ : ContDiffOn ℝ 2 (Function.uncurry (fun s ↦ -Δ (φ s))) W :=
    ((contDiffOn_spaceLaplacian_prod hW (m := 4) hφ).neg).of_le (by norm_num)
  have hlaw := continuous_energy_law hν hdist hbdd hI hW hIW (hφ.of_le (by norm_num)) hμ hσ
    (solvesSystemClassical_of_solvesSixthOrderClassical hsol) ht
  have hE : (fun s ↦ freeEnergy h0 β g2 g0 lam volume (openPolyhedronOpens ν c)
      (φ s) (-Δ (φ s))) =
      fun s ↦ freeEnergyOrig h0 β g2 g0 lam volume (openPolyhedronOpens ν c) (φ s) := by
    funext s
    exact freeEnergyOrig_eq_freeEnergy h0 β g2 g0 lam volume (openPolyhedronOpens ν c) (φ s)
  simpa only [hE] using hlaw

/-- **Continuous mass conservation for the original sixth-order PDE** on a bounded open convex
polyhedron: for any `C⁶` solution `φ` of `SolvesSixthOrderClassical` over a time set `I`,
`(d/dt) ∫_Ω φ(t, x) dx = 0` for all `t ∈ I`. -/
theorem continuous_sixthOrder_mass_conservation {h0 β g2 g0 lam M : ℝ} {ν : ι → F} [Finite ι]
    (hν : ∀ i, ‖ν i‖ = 1) (hdist : Pairwise fun i j ↦ ν i ≠ ν j) {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) {I : Set ℝ} {W : Set (ℝ × F)}
    (hW : IsOpen W) (hIW : I ×ˢ closure (openPolyhedron ν c) ⊆ W) {φ : ℝ → F → ℝ}
    (hφ : ContDiffOn ℝ 6 (Function.uncurry φ) W)
    (hsol : SolvesSixthOrderClassical h0 β g2 g0 lam M ν c I φ) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ ∫ x in openPolyhedron ν c, φ s x) 0 t ∧
      deriv (fun s ↦ ∫ x in openPolyhedron ν c, φ s x) t = 0 := by
  have hμ : ContDiffOn ℝ 2
      (Function.uncurry (fun s ↦ chemPotClassical h0 β g2 g0 lam (φ s))) W :=
    contDiffOn_chemPotClassical_prod h0 β g2 g0 lam hW hφ
  exact continuous_mass_conservation hν hdist hbdd hW hIW (hφ.of_le (by norm_num)) hμ
    (solvesSystemClassical_of_solvesSixthOrderClassical hsol) ht

end ConservationLaws

/-- **Continuous energy dissipation law on an orthogonal polyhedral box `polyhedronBox a b`**. -/
theorem continuous_energy_law_polyhedronBox {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h0 β g2 g0 lam M : ℝ} {a b : ι → ℝ} {I : Set ℝ} (hI : IsOpen I)
    {W : Set (ℝ × EuclideanSpace ℝ ι)} (hW : IsOpen W)
    (hIW : I ×ˢ closure (polyhedronBox a b : Set (EuclideanSpace ℝ ι)) ⊆ W)
    {φ μ σ : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hφ : ContDiffOn ℝ 3 (Function.uncurry φ) W)
    (hμ : ContDiffOn ℝ 2 (Function.uncurry μ) W)
    (hσ : ContDiffOn ℝ 2 (Function.uncurry σ) W)
    (hsol : SolvesSystemClassical h0 β g2 g0 lam M
      (polyhedronBoxNormal (ι := ι)) (polyhedronBoxThreshold a b) I φ μ σ)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ freeEnergy h0 β g2 g0 lam volume (polyhedronBox a b) (φ s) (σ s))
        (-M * ∫ x in (polyhedronBox a b : Set (EuclideanSpace ℝ ι)), ‖∇ (μ t) x‖ ^ 2) t ∧
      deriv (fun s ↦ freeEnergy h0 β g2 g0 lam volume (polyhedronBox a b) (φ s) (σ s)) t +
        M * ∫ x in (polyhedronBox a b : Set (EuclideanSpace ℝ ι)), ‖∇ (μ t) x‖ ^ 2 = 0 := by
  have hopen := openPolyhedron_polyhedronBox a b
  have hopens := openPolyhedronOpens_polyhedronBox a b
  rw [← hopen, ← hopens]
  exact continuous_energy_law norm_polyhedronBoxNormal pairwise_ne_polyhedronBoxNormal
    (hopen.symm ▸ isBounded_polyhedronBox a b) hI hW (hopen.symm ▸ hIW) hφ hμ hσ hsol ht

/-- **Continuous mass conservation on an orthogonal polyhedral box `polyhedronBox a b`**. -/
theorem continuous_mass_conservation_polyhedronBox {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h0 β g2 g0 lam M : ℝ} {a b : ι → ℝ} {I : Set ℝ}
    {W : Set (ℝ × EuclideanSpace ℝ ι)} (hW : IsOpen W)
    (hIW : I ×ˢ closure (polyhedronBox a b : Set (EuclideanSpace ℝ ι)) ⊆ W)
    {φ μ σ : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hφ : ContDiffOn ℝ 2 (Function.uncurry φ) W)
    (hμ : ContDiffOn ℝ 2 (Function.uncurry μ) W)
    (hsol : SolvesSystemClassical h0 β g2 g0 lam M
      (polyhedronBoxNormal (ι := ι)) (polyhedronBoxThreshold a b) I φ μ σ)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ ∫ x in (polyhedronBox a b : Set (EuclideanSpace ℝ ι)), φ s x) 0 t ∧
      deriv (fun s ↦ ∫ x in (polyhedronBox a b : Set (EuclideanSpace ℝ ι)), φ s x) t = 0 := by
  have hopen := openPolyhedron_polyhedronBox a b
  rw [← hopen]
  exact continuous_mass_conservation norm_polyhedronBoxNormal pairwise_ne_polyhedronBoxNormal
    (hopen.symm ▸ isBounded_polyhedronBox a b) hW (hopen.symm ▸ hIW) hφ hμ hsol ht

/-! ### Non-vacuity and separation witnesses for continuous PDE predicates -/

section ContinuousWitnesses

private lemma one_single_mem_polyhedronFacet_box :
    let ν := polyhedronBoxNormal (ι := Fin 1)
    let c := polyhedronBoxThreshold (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ))
    EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈ polyhedronFacet ν c (Sum.inl 0) := by
  intro ν c
  have hne : (openPolyhedron ν c).Nonempty := by
    rw [openPolyhedron_polyhedronBox]; exact nonempty_polyhedronBox fun _ ↦ zero_lt_one
  rw [polyhedronFacet_eq_closedPolyhedron_inter hne, mem_inter_iff, mem_closedPolyhedron_iff,
    mem_polyhedronHyperplane_iff]
  refine ⟨fun j ↦ by rcases j with i | i <;> fin_cases i <;> simp [ν, c], by simp [ν, c]⟩

private lemma gradient_coordZero_at (x : EuclideanSpace ℝ (Fin 1)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) x =
      EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
      (toDual ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) x := by
    let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      toDual ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    have hL : (L : EuclideanSpace ℝ (Fin 1) → ℝ) = fun y ↦ y 0 := by
      ext y; simp [L, EuclideanSpace.inner_single_left]
    rw [← hL]; exact L.hasFDerivAt
  simpa using hfd.hasGradientAt.gradient

/-- `[Nontrivial]` non-vacuity and boundary-condition separation witness for
`SolvesSystemClassical` on the unit interval `polyhedronBox 0 1` in `EuclideanSpace ℝ (Fin 1)`: the
steady phase state `(fun _ _ ↦ 1, 0, 0)` solves `SolvesSystemClassical`, whereas
`(fun _ x ↦ x 0, 0, 0)` fails the Neumann boundary condition. -/
theorem solvesSystemClassical_witness :
    let ν := polyhedronBoxNormal (ι := Fin 1)
    let c := polyhedronBoxThreshold (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ))
    SolvesSystemClassical 1 1 1 1 1 1 ν c Set.univ (fun _ _ ↦ 1) 0 0 ∧
      ¬ SolvesSystemClassical 1 1 1 1 1 1 ν c Set.univ (fun _ x ↦ x 0) 0 0 := by
  intro ν c
  refine ⟨fun t _ ↦ ?_, fun hsol ↦ ?_⟩
  · have hgrad1 : ∇ (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) = 0 := gradient_const' (1 : ℝ)
    have hΔ1 : Δ (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) = 0 := laplacian_const
    have hΔ0 : Δ (0 : EuclideanSpace ℝ (Fin 1) → ℝ) = 0 := laplacian_const (c := (0 : ℝ))
    exact ⟨fun x _ ↦ by simp [hΔ0], fun x _ ↦ by simp [hgrad1, hΔ0], fun x _ ↦ by simp [hΔ1],
      fun i x _ ↦ by simp [hgrad1]⟩
  · have hgrad := ((hsol 0 (Set.mem_univ 0)).2.2.2 (Sum.inl 0)
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) one_single_mem_polyhedronFacet_box).2.2
    rw [gradient_coordZero_at] at hgrad; simp [ν] at hgrad

/-- `[Nontrivial]` non-vacuity and boundary-condition separation witness for
`SolvesSixthOrderClassical` on the unit interval `polyhedronBox 0 1` in `EuclideanSpace ℝ (Fin 1)`:
the constant state `fun _ _ ↦ 1` solves `SolvesSixthOrderClassical`, whereas `fun _ x ↦ x 0` fails
the Neumann boundary condition. -/
theorem solvesSixthOrderClassical_witness :
    let ν := polyhedronBoxNormal (ι := Fin 1)
    let c := polyhedronBoxThreshold (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ))
    SolvesSixthOrderClassical 1 1 1 1 1 1 ν c Set.univ (fun _ _ ↦ 1) ∧
      ¬ SolvesSixthOrderClassical 1 1 1 1 1 1 ν c Set.univ (fun _ x ↦ x 0) := by
  intro ν c
  refine ⟨fun t _ ↦ ?_, fun hsol ↦ ?_⟩
  · have hgrad1 : ∇ (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) = 0 := gradient_const' (1 : ℝ)
    have hΔ1 : Δ (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) = 0 := laplacian_const
    have hΔ0 : Δ (0 : EuclideanSpace ℝ (Fin 1) → ℝ) = 0 := laplacian_const (c := (0 : ℝ))
    have hμ0 : chemPotClassical 1 1 1 1 1 (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) = 0 := by
      funext x; simp [chemPotClassical_def, hgrad1, hΔ1, hΔ0]
    exact ⟨fun x _ ↦ by rw [hμ0, hΔ0]; simp, fun i x _ ↦ by simp [hμ0, hgrad1, hΔ1]⟩
  · have hgrad := ((hsol 0 (Set.mem_univ 0)).2 (Sum.inl 0)
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) one_single_mem_polyhedronFacet_box).2.2
    rw [gradient_coordZero_at] at hgrad; simp [ν] at hgrad

end ContinuousWitnesses

end Papers.arxiv_2503_23516
