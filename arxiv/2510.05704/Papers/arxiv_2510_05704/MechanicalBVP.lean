module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saugata Ghosh, Dambaru Bhatta, S. M.
   Mallikarjunaiah, "A finite element model for thermomechanical stress-strain fields in
   transversely isotropic strain-limiting materials", arXiv:2510.05704 (v1),
   https://arxiv.org/abs/2510.05704. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05704.Constitutive
public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Mechanical Boundary Value Problem: Weak Formulation, Non-Vacuity, and Refutations

Formalizes Section 4.3 of Ghosh, Bhatta, and Mallikarjunaiah (`arXiv:2510.05704v1`) over
`TauCeti.W1p`, `MeasureTheory.IsBoundedLipschitzDomain`, and `Sym2Mat` using standard Lean axioms:

- `symmStrainW11`, `integral_w1p_gradient_eq_zero_of_mem_w1p0`,
  `integral_symTrace_symmStrainW11_eq_of_sub_mem_w1p0`: symmetric strain on `(W^{1,1}(Ω))^2`
  and the $W^{1,1}_0(\Omega)$ divergence identity.
- `frontierTraceEuclidW11L`, `partialBoundaryTraceW11L`,
  `mem_w1p0Submodule_one_iff_frontierTraceEuclidW11L_eq_zero`,
  `partialBoundaryTraceW11L_frontier_eq_zero_iff`: Euclidean $W^{1,1}$ boundary traces.
- `fderivMatrix`, `HasStandingBVPAssumptions`, `IsWeakMechanicalSolution`: the standing hypotheses
  and weak mechanical BVP formulation.
- `exists_standingBVPAssumptions_nonvacuous`: non-vacuity witness on the unit disk.
- `disproof_theorem_pureTraction_nonUniqueness`,
  `disproof_theorem_pureTraction_nonzeroTorque_nonExistence`,
  `disproof_theorem_pureDirichlet_largeStrain_nonExistence`,
  `disproof_theorem_omitted_anisotropy_SPD`: four counterexamples to the unamended theorem.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_05704

open Matrix MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace

/-! ### $W^{1,1}(\Omega)$ Symmetric Strain, Divergence Theorem, and Trace -/

/-- Pointwise symmetric linearized strain $\boldsymbol{\epsilon}(\mathbf{u}) =
\frac{1}{2}(\nabla\mathbf{u} + (\nabla\mathbf{u})^T)$ for a field
$\mathbf{u} \in (W^{1,1}(\Omega))^2$. -/
def symmStrainW11 {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (u : Fin 2 → TauCeti.W1p volume Ω 1) (x : EuclideanSpace ℝ (Fin 2)) : Sym2Mat :=
  infinitesimalStrainTensor (Matrix.of fun i j ↦ TauCeti.W1p.gradient (u i) x j)

theorem symmStrainW11_def {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (u : Fin 2 → TauCeti.W1p volume Ω 1) (x : EuclideanSpace ℝ (Fin 2)) :
    symmStrainW11 u x =
      infinitesimalStrainTensor (Matrix.of fun i j ↦ TauCeti.W1p.gradient (u i) x j) := by rfl

@[simp]
theorem coe_symmStrainW11_apply {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (u : Fin 2 → TauCeti.W1p volume Ω 1) (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    (symmStrainW11 u x : Matrix (Fin 2) (Fin 2) ℝ) i j =
      (1 / 2 : ℝ) * (TauCeti.W1p.gradient (u i) x j + TauCeti.W1p.gradient (u j) x i) := by
  simp [symmStrainW11_def]

theorem symTrace_symmStrainW11 {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (u : Fin 2 → TauCeti.W1p volume Ω 1) (x : EuclideanSpace ℝ (Fin 2)) :
    symTrace (symmStrainW11 u x) =
      TauCeti.W1p.gradient (u 0) x 0 + TauCeti.W1p.gradient (u 1) x 1 := by
  simp [symmStrainW11_def, Matrix.trace]; ring

theorem symmStrainW11_zero {Ω : Opens (EuclideanSpace ℝ (Fin 2))} :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      symmStrainW11 (0 : Fin 2 → TauCeti.W1p volume Ω 1) x = 0 := by
  have h0 : TauCeti.W1p.gradient (0 : TauCeti.W1p volume Ω 1) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] 0 := by
    simpa only [← TauCeti.W1p.gradientL_apply, map_zero] using
      (Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 1
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
  filter_upwards [h0] with x hx
  ext i j
  simp only [coe_symmStrainW11_apply, Pi.zero_apply, hx]; simp

/-- Every partial derivative coordinate `(TauCeti.W1p.gradient w · i)` of `w ∈ W^{1,1}(Ω)` is
Lebesgue integrable over `Ω`. -/
theorem integrable_w1p_gradient_coord {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (w : TauCeti.W1p volume Ω 1) (i : Fin 2) :
    Integrable (fun x ↦ TauCeti.W1p.gradient w x i)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hint : Integrable (TauCeti.W1p.gradient w : EuclideanSpace ℝ (Fin 2) → _)
      (volume.restrict (Ω : Set _)) :=
    memLp_one_iff_integrable.mp (Lp.memLp (TauCeti.W1p.gradient w))
  simpa only [innerSL_apply_apply, EuclideanSpace.inner_single_left, map_one, one_mul] using
    (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).integrable_comp hint

/-- Divergence theorem for a single derivative in $W^{1,1}_0(\Omega)$: for every
$w \in W^{1,1}_0(\Omega)$ and $i \in \{0, 1\}$, $\int_\Omega \partial_i w\,dx = 0$. -/
theorem integral_w1p_gradient_eq_zero_of_mem_w1p0 {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {w : TauCeti.W1p volume Ω 1} (hw : w ∈ TauCeti.w1p0Submodule volume Ω 1) (i : Fin 2) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), TauCeti.W1p.gradient w x i = 0 := by
  let L : TauCeti.W1p volume Ω 1 → ℝ :=
    fun v ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), TauCeti.W1p.gradient v x i
  have hLip : ∀ v₁ v₂ : TauCeti.W1p volume Ω 1, ‖L v₁ - L v₂‖ ≤ ‖v₁ - v₂‖ := fun v₁ v₂ ↦ by
    have hdiff_ae : (fun x ↦ TauCeti.W1p.gradient v₁ x i - TauCeti.W1p.gradient v₂ x i) =ᵐ[
        volume.restrict (Ω : Set _)] fun x ↦ TauCeti.W1p.gradient (v₁ - v₂) x i := by
      filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient v₁)
        (TauCeti.W1p.gradient v₂)] with x hx
      rw [TauCeti.W1p.gradient_sub, hx, Pi.sub_apply, PiLp.sub_apply]
    have hsub : L v₁ - L v₂ =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), TauCeti.W1p.gradient (v₁ - v₂) x i := by
      rw [← integral_sub (integrable_w1p_gradient_coord v₁ i)
        (integrable_w1p_gradient_coord v₂ i)]
      exact integral_congr_ae hdiff_ae
    have hint_g : Integrable (fun x ↦ ‖TauCeti.W1p.gradient (v₁ - v₂) x‖)
        (volume.restrict (Ω : Set _)) :=
      (memLp_one_iff_integrable.mp (Lp.memLp (TauCeti.W1p.gradient (v₁ - v₂)))).norm
    have hpt : ∀ x, ‖TauCeti.W1p.gradient (v₁ - v₂) x i‖ ≤
        ‖TauCeti.W1p.gradient (v₁ - v₂) x‖ := fun x ↦ by
      simpa [EuclideanSpace.inner_single_left, Real.norm_eq_abs] using
        abs_real_inner_le_norm (EuclideanSpace.single i (1 : ℝ))
          (TauCeti.W1p.gradient (v₁ - v₂) x)
    rw [hsub]
    calc ‖∫ x in (Ω : Set _), TauCeti.W1p.gradient (v₁ - v₂) x i‖
        ≤ ∫ x in (Ω : Set _), ‖TauCeti.W1p.gradient (v₁ - v₂) x i‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in (Ω : Set _), ‖TauCeti.W1p.gradient (v₁ - v₂) x‖ :=
          integral_mono (integrable_w1p_gradient_coord (v₁ - v₂) i).norm hint_g hpt
      _ = ‖TauCeti.W1p.gradient (v₁ - v₂)‖ := by
          simpa using Lp.integral_norm_rpow_eq_norm_rpow (p := (1 : ℝ≥0∞)) one_ne_zero
            ENNReal.one_ne_top (TauCeti.W1p.gradient (v₁ - v₂))
      _ ≤ ‖v₁ - v₂‖ := TauCeti.W1p.norm_gradient_le (v₁ - v₂)
  have hcont : Continuous L := Metric.continuous_iff.mpr fun x ε hε ↦
    ⟨ε, hε, fun y hy ↦ (hLip y x).trans_lt (by simpa [dist_eq_norm] using hy)⟩
  have htest : ∀ φ : 𝓓(Ω, ℝ), L (TauCeti.W1p.ofTestFunctionₗ volume Ω 1 φ) = 0 := fun φ ↦ by
    have hpt : ∀ x, ⟪EuclideanSpace.single i (1 : ℝ),
        ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ =
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single i 1) := fun x ↦ by
      rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply,
        (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
    have hae : (fun x ↦ TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 1 φ) x i)
        =ᵐ[volume.restrict (Ω : Set _)]
        fun x ↦ ⟪EuclideanSpace.single i (1 : ℝ), ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ := by
      filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 1 φ] with x hx
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ, hx, EuclideanSpace.inner_single_left, map_one,
        one_mul]
    dsimp only [L]
    rw [integral_congr_ae hae,
      φ.setIntegral_inner_gradient_eq_integral_inner_gradient _ φ.tsupport_subset]
    simpa only [hpt] using TestFunction.integral_lineDeriv_eq_zero φ (EuclideanSpace.single i 1)
  exact TauCeti.w1p0Submodule_subset_of_isClosed (isClosed_eq hcont continuous_const) htest hw

/-- Divergence theorem for $\mathrm{tr}(\boldsymbol{\epsilon}(\mathbf{u}))$ on $W^{1,1}(\Omega)$:
if $\mathbf{u} - \mathbf{u}_I \in (W^{1,1}_0(\Omega))^2$, then
$\int_\Omega \mathrm{tr}(\boldsymbol{\epsilon}(\mathbf{u}))\,dx =
\int_\Omega \mathrm{tr}(\boldsymbol{\epsilon}(\mathbf{u}_I))\,dx$. -/
theorem integral_symTrace_symmStrainW11_eq_of_sub_mem_w1p0 {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u u_I : Fin 2 → TauCeti.W1p volume Ω 1}
    (hsub : ∀ i : Fin 2, u i - u_I i ∈ TauCeti.w1p0Submodule volume Ω 1) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), symTrace (symmStrainW11 u x) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), symTrace (symmStrainW11 u_I x) := by
  have hcoord : ∀ i : Fin 2, ∫ x in (Ω : Set _), TauCeti.W1p.gradient (u i) x i =
      ∫ x in (Ω : Set _), TauCeti.W1p.gradient (u_I i) x i := fun i ↦ by
    have hae : (fun x ↦ TauCeti.W1p.gradient (u i - u_I i) x i) =ᵐ[volume.restrict (Ω : Set _)]
        fun x ↦ TauCeti.W1p.gradient (u i) x i - TauCeti.W1p.gradient (u_I i) x i := by
      filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient (u i))
        (TauCeti.W1p.gradient (u_I i))] with x hx
      rw [TauCeti.W1p.gradient_sub, hx, Pi.sub_apply, PiLp.sub_apply]
    have h0 := integral_w1p_gradient_eq_zero_of_mem_w1p0 (hsub i) i
    rw [integral_congr_ae hae, integral_sub (integrable_w1p_gradient_coord (u i) i)
      (integrable_w1p_gradient_coord (u_I i) i)] at h0
    linarith
  simp only [symTrace_symmStrainW11]
  rw [integral_add (integrable_w1p_gradient_coord (u 0) 0) (integrable_w1p_gradient_coord (u 1) 1),
    integral_add (integrable_w1p_gradient_coord (u_I 0) 0)
      (integrable_w1p_gradient_coord (u_I 1) 1), hcoord 0, hcoord 1]

private theorem two_pos : 0 < (2 : ℕ) := by decide

private def lp1MeasureRestrictL {α : Type*} [MeasurableSpace α] (μ : Measure α) (Γ : Set α) :
    Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 (μ.restrict Γ) :=
  Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 1) (c := 1) ENNReal.one_ne_top
    (by simpa [one_smul] using (Measure.restrict_le_self : μ.restrict Γ ≤ μ))

private theorem coeFn_lp1MeasureRestrictL {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (Γ : Set α) (f : Lp ℝ 1 μ) : lp1MeasureRestrictL μ Γ f =ᵐ[μ.restrict Γ] f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := 1) (c := 1) ENNReal.one_ne_top
    (by simpa [one_smul] using (Measure.restrict_le_self : μ.restrict Γ ≤ μ)) f

private abbrev splitOpens2 (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (2 - 1)))) :=
  ⟨TauCeti.PDE.euclideanSplitEquiv two_pos '' (Ω : Set (EuclideanSpace ℝ (Fin 2))),
    (TauCeti.PDE.euclideanSplitEquiv two_pos).toHomeomorph.isOpenMap _ Ω.isOpen⟩

private theorem splitOpens2_eq_preimage (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    (splitOpens2 Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (2 - 1))))) =
      (TauCeti.PDE.euclideanSplitEquiv two_pos).toAffineIsometryEquiv.symm ⁻¹'
        (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
  (TauCeti.PDE.euclideanSplitEquiv two_pos).toEquiv.image_eq_preimage_symm _

private theorem measurePreserving_euclideanSplitEquiv_surface2
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    MeasurePreserving (TauCeti.PDE.euclideanSplitEquiv two_pos)
      (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))))
      ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 - 1)))] :
        Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (2 - 1))))).restrict
        (frontier (splitOpens2 Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (2 - 1))))))) := by
  let e := TauCeti.PDE.euclideanSplitEquiv two_pos
  have hmp_all : MeasurePreserving e
      (μHE[2 - 1] : Measure (EuclideanSpace ℝ (Fin 2)))
      (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 - 1)))] :
        Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (2 - 1))))) := by
    refine ⟨e.continuous.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply e.continuous.measurable hs, finrank_euclideanSpace_fin]
    have hpre : e ⁻¹' s = e.symm '' s := by
      ext x; exact ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩,
        fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, Set.mem_preimage, e.apply_symm_apply]; exact hy⟩
    rw [hpre]; exact e.symm.isometry.euclideanHausdorffMeasure_image s
  have hfr : e ⁻¹' frontier (splitOpens2 Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (2 - 1))))) =
      frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    change e ⁻¹' frontier (e.toHomeomorph '' (Ω : Set _)) = frontier (Ω : Set _)
    rw [← e.toHomeomorph.image_frontier]; exact e.injective.preimage_image _
  rw [TauCeti.PDE.euclideanSurfaceMeasure_def, ← hfr]
  exact hmp_all.restrict_preimage isClosed_frontier.measurableSet

/-- Canonical Euclidean boundary trace `W^{1,1}(Ω) →L[ℝ] L¹(∂Ω, σ_∂)` on a planar bounded
Lipschitz domain `Ω ⊆ ℝ²`. -/
def frontierTraceEuclidW11L {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    TauCeti.W1p volume Ω 1 →L[ℝ]
      Lp ℝ 1 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
  let hLD := TauCeti.PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ two_pos
  let pullL := TauCeti.W1p.compAffineIsometryEquivL (p := 1)
    (TauCeti.PDE.euclideanSplitEquiv two_pos).toAffineIsometryEquiv.symm
    (splitOpens2_eq_preimage Ω)
  let tr' := TauCeti.W1p.frontierTrace (Ω := splitOpens2 Ω) (p := 1) ENNReal.one_ne_top
    hLD.choose_spec.1 hLD.choose_spec.2
  let backL := (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 1) ℝ
    (TauCeti.PDE.euclideanSplitEquiv two_pos)
    (measurePreserving_euclideanSplitEquiv_surface2 Ω)).toContinuousLinearMap
  backL.comp (tr'.comp pullL)

/-- Kernel characterization: `u ∈ W^{1,1}_0(Ω)` iff `frontierTraceEuclidW11L hΩ u = 0`. -/
theorem mem_w1p0Submodule_one_iff_frontierTraceEuclidW11L_eq_zero
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (u : TauCeti.W1p volume Ω 1) :
    u ∈ TauCeti.w1p0Submodule volume Ω 1 ↔ frontierTraceEuclidW11L hΩ u = 0 := by
  let e := (TauCeti.PDE.euclideanSplitEquiv two_pos).toAffineIsometryEquiv
  let hLD := TauCeti.PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ two_pos
  let tr := TauCeti.W1p.frontierTrace (Ω := splitOpens2 Ω) (p := 1) ENNReal.one_ne_top
    hLD.choose_spec.1 hLD.choose_spec.2
    (TauCeti.W1p.compAffineIsometryEquivL e.symm (splitOpens2_eq_preimage Ω) u)
  have hdef : frontierTraceEuclidW11L hΩ u =
      Lp.compMeasurePreserving (TauCeti.PDE.euclideanSplitEquiv two_pos)
        (measurePreserving_euclideanSplitEquiv_surface2 Ω) tr := rfl
  rw [TauCeti.W1p.mem_w1p0Submodule_iff_frontierTrace_compAffineIsometryEquivL_eq_zero
    (Ω := splitOpens2 Ω) (p := 1) ENNReal.one_ne_top
    hLD.choose_spec.1 hLD.choose_spec.2 e (splitOpens2_eq_preimage Ω) u, hdef]
  exact ⟨fun (h : tr = 0) ↦ by rw [h, map_zero],
    fun h ↦ norm_eq_zero.mp <| by
      rw [← Lp.norm_compMeasurePreserving tr (measurePreserving_euclideanSplitEquiv_surface2 Ω),
        h, norm_zero]⟩

/-- Scalar partial boundary trace `W^{1,1}(Ω) →L[ℝ] L¹(Γ, σ_∂ ⌞ Γ)` onto `Γ ⊆ ℝ²`. -/
def partialBoundaryTraceW11L {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (Γ : Set (EuclideanSpace ℝ (Fin 2))) :
    TauCeti.W1p volume Ω 1 →L[ℝ]
      Lp ℝ 1 ((TauCeti.PDE.euclideanSurfaceMeasure
        (Ω : Set (EuclideanSpace ℝ (Fin 2)))).restrict Γ) :=
  (lp1MeasureRestrictL (TauCeti.PDE.euclideanSurfaceMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin 2)))) Γ).comp (frontierTraceEuclidW11L hΩ)

theorem partialBoundaryTraceW11L_ae_eq {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (Γ : Set (EuclideanSpace ℝ (Fin 2))) (u : TauCeti.W1p volume Ω 1) :
    partialBoundaryTraceW11L hΩ Γ u =ᵐ[
      (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2)))).restrict Γ]
      frontierTraceEuclidW11L hΩ u :=
  coeFn_lp1MeasureRestrictL _ Γ (frontierTraceEuclidW11L hΩ u)

theorem partialBoundaryTraceW11L_frontier_eq_zero_iff {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (u : TauCeti.W1p volume Ω 1) :
    partialBoundaryTraceW11L hΩ (frontier (Ω : Set (EuclideanSpace ℝ (Fin 2)))) u = 0 ↔
      u ∈ TauCeti.w1p0Submodule volume Ω 1 := by
  have hmeas :
      (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2)))).restrict
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin 2)))) =
      TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def,
      Measure.restrict_restrict isClosed_frontier.measurableSet, inter_self]
  rw [mem_w1p0Submodule_one_iff_frontierTraceEuclidW11L_eq_zero hΩ]
  refine ⟨fun hu ↦ Lp.eq_zero_iff_ae_eq_zero.mpr ?_, fun hu ↦ ?_⟩
  · have hae := (partialBoundaryTraceW11L_ae_eq hΩ (frontier (Ω : Set _)) u).symm.trans
      (Lp.eq_zero_iff_ae_eq_zero.mp hu)
    rwa [hmeas] at hae
  · change lp1MeasureRestrictL _ _ (frontierTraceEuclidW11L hΩ u) = 0; rw [hu, map_zero]

@[simp]
theorem partialBoundaryTraceW11L_empty {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (u : TauCeti.W1p volume Ω 1) :
    partialBoundaryTraceW11L hΩ ∅ u = 0 :=
  Lp.eq_zero_iff_ae_eq_zero.mpr (ae_iff.mpr (by simp))

/-! ### Mechanical BVP Standing Assumptions (`eq:bvp2`) and Weak Formulation (`eq:bvp1`, `eq:bvp3`)
-/

/-- Classical displacement-gradient matrix `(∇w(x))_{ij} = ∂w_i / ∂x_j (x)` in `ℝ²`. -/
def fderivMatrix (w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ w x (EuclideanSpace.single j 1) i

theorem fderivMatrix_def (w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    fderivMatrix w x = Matrix.of fun i j ↦ fderiv ℝ w x (EuclideanSpace.single j 1) i := by rfl

@[simp]
theorem fderivMatrix_apply (w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    fderivMatrix w x i j = fderiv ℝ w x (EuclideanSpace.single j 1) i := by rfl

/-- Standing hypotheses of Section 4.3 (`L246–253`, `eq:bvp2`) on the domain `Ω`, boundary
partition `(ΓD, ΓN)`, scalar parameters `a, b, lam, μ`, data `f, g`, and prescribed Dirichlet
field `u_I`. -/
def HasStandingBVPAssumptions (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (ΓD ΓN : Set (EuclideanSpace ℝ (Fin 2))) (a b lam μ : ℝ)
    (f g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u_I : Fin 2 → TauCeti.W1p volume Ω 1) : Prop :=
  IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
    IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
    MeasurableSet ΓD ∧ MeasurableSet ΓN ∧ Disjoint ΓD ΓN ∧ ΓD ∪ ΓN = frontier (Ω : Set _) ∧
    0 < a ∧ 0 < b ∧ 0 < lam ∧ 0 < μ ∧ MemLp f 2 (volume.restrict (Ω : Set _)) ∧
    MemLp g 2 ((TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set _)).restrict ΓN) ∧
    (ΓD = ∅ → (∫ x in (Ω : Set _), f x) +
      ∫ x in ΓN, g x ∂(TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set _)) = 0) ∧
    ∃ K : Set Sym2Mat, IsCompact K ∧ ∀ᵐ x ∂volume.restrict (Ω : Set _), symmStrainW11 u_I x ∈ K

theorem HasStandingBVPAssumptions_def (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (ΓD ΓN : Set (EuclideanSpace ℝ (Fin 2))) (a b lam μ : ℝ)
    (f g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u_I : Fin 2 → TauCeti.W1p volume Ω 1) :
    HasStandingBVPAssumptions Ω ΓD ΓN a b lam μ f g u_I =
      (IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
        IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
        MeasurableSet ΓD ∧ MeasurableSet ΓN ∧ Disjoint ΓD ΓN ∧ ΓD ∪ ΓN = frontier (Ω : Set _) ∧
        0 < a ∧ 0 < b ∧ 0 < lam ∧ 0 < μ ∧ MemLp f 2 (volume.restrict (Ω : Set _)) ∧
        MemLp g 2 ((TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set _)).restrict ΓN) ∧
        (ΓD = ∅ → (∫ x in (Ω : Set _), f x) +
          ∫ x in ΓN, g x ∂(TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set _)) = 0) ∧
        ∃ K : Set Sym2Mat, IsCompact K ∧
          ∀ᵐ x ∂volume.restrict (Ω : Set _), symmStrainW11 u_I x ∈ K) := by rfl

theorem HasStandingBVPAssumptions_iff {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {ΓD ΓN : Set (EuclideanSpace ℝ (Fin 2))} {a b lam μ : ℝ}
    {f g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {u_I : Fin 2 → TauCeti.W1p volume Ω 1} :
    HasStandingBVPAssumptions Ω ΓD ΓN a b lam μ f g u_I ↔
      IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
        IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
        MeasurableSet ΓD ∧ MeasurableSet ΓN ∧ Disjoint ΓD ΓN ∧ ΓD ∪ ΓN = frontier (Ω : Set _) ∧
        0 < a ∧ 0 < b ∧ 0 < lam ∧ 0 < μ ∧ MemLp f 2 (volume.restrict (Ω : Set _)) ∧
        MemLp g 2 ((TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set _)).restrict ΓN) ∧
        (ΓD = ∅ → (∫ x in (Ω : Set _), f x) +
          ∫ x in ΓN, g x ∂(TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set _)) = 0) ∧
        ∃ K : Set Sym2Mat, IsCompact K ∧
          ∀ᵐ x ∂volume.restrict (Ω : Set _), symmStrainW11 u_I x ∈ K := by rfl

/-- Weak solution pair `(u, σ) ∈ (W^{1,1}(Ω))² × L¹(Ω; Sym(ℝ^{2×2}))` to the nonlinear
strain-limiting mechanical BVP (`eq:bvp1`, `eq:bvp3`). -/
def IsWeakMechanicalSolution (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (ΓD ΓN : Set (EuclideanSpace ℝ (Fin 2))) (a b lam μ γ : ℝ)
    (m : EuclideanSpace ℝ (Fin 2)) (f g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u_I u : Fin 2 → TauCeti.W1p volume Ω 1) (σ : EuclideanSpace ℝ (Fin 2) → Sym2Mat) : Prop :=
  MemLp σ 1 (volume.restrict (Ω : Set _)) ∧
    (∀ᵐ x ∂volume.restrict (Ω : Set _), symmStrainW11 u x = strainResponse a b μ lam γ m (σ x)) ∧
    (∀ i : Fin 2, partialBoundaryTraceW11L hΩ ΓD (u i - u_I i) = 0) ∧
    ∀ w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ContDiff ℝ 1 w → (∀ x ∈ ΓD, w x = 0) →
      ∫ x in (Ω : Set _), ⟪σ x, infinitesimalStrainTensor (fderivMatrix w x)⟫_ℝ =
        (∫ x in (Ω : Set _), ⟪f x, w x⟫_ℝ) +
          ∫ x in ΓN, ⟪g x, w x⟫_ℝ ∂(TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set _))

theorem IsWeakMechanicalSolution_def (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (ΓD ΓN : Set (EuclideanSpace ℝ (Fin 2))) (a b lam μ γ : ℝ)
    (m : EuclideanSpace ℝ (Fin 2)) (f g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u_I u : Fin 2 → TauCeti.W1p volume Ω 1) (σ : EuclideanSpace ℝ (Fin 2) → Sym2Mat) :
    IsWeakMechanicalSolution Ω hΩ ΓD ΓN a b lam μ γ m f g u_I u σ =
      (MemLp σ 1 (volume.restrict (Ω : Set _)) ∧
        (∀ᵐ x ∂volume.restrict (Ω : Set _),
          symmStrainW11 u x = strainResponse a b μ lam γ m (σ x)) ∧
        (∀ i : Fin 2, partialBoundaryTraceW11L hΩ ΓD (u i - u_I i) = 0) ∧
        ∀ w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
          ContDiff ℝ 1 w → (∀ x ∈ ΓD, w x = 0) →
          ∫ x in (Ω : Set _), ⟪σ x, infinitesimalStrainTensor (fderivMatrix w x)⟫_ℝ =
            (∫ x in (Ω : Set _), ⟪f x, w x⟫_ℝ) +
              ∫ x in ΓN, ⟪g x, w x⟫_ℝ ∂(TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set _))) := by rfl

theorem IsWeakMechanicalSolution_iff {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2)))}
    {ΓD ΓN : Set (EuclideanSpace ℝ (Fin 2))} {a b lam μ γ : ℝ}
    {m : EuclideanSpace ℝ (Fin 2)} {f g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {u_I u : Fin 2 → TauCeti.W1p volume Ω 1} {σ : EuclideanSpace ℝ (Fin 2) → Sym2Mat} :
    IsWeakMechanicalSolution Ω hΩ ΓD ΓN a b lam μ γ m f g u_I u σ ↔
      MemLp σ 1 (volume.restrict (Ω : Set _)) ∧
        (∀ᵐ x ∂volume.restrict (Ω : Set _),
          symmStrainW11 u x = strainResponse a b μ lam γ m (σ x)) ∧
        (∀ i : Fin 2, partialBoundaryTraceW11L hΩ ΓD (u i - u_I i) = 0) ∧
        ∀ w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
          ContDiff ℝ 1 w → (∀ x ∈ ΓD, w x = 0) →
          ∫ x in (Ω : Set _), ⟪σ x, infinitesimalStrainTensor (fderivMatrix w x)⟫_ℝ =
            (∫ x in (Ω : Set _), ⟪f x, w x⟫_ℝ) +
              ∫ x in ΓN, ⟪g x, w x⟫_ℝ ∂(TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set _)) := by rfl

/-! ### Non-Vacuity and Four Refutations of the Unamended Well-Posedness Theorem -/

private theorem unitBall2_isBoundedLipschitz :
    IsBoundedLipschitzDomain (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  (TauCeti.PDE.isBoundedCkHolderDomain_ball (k := 1) (γ := 0) (by omega) le_rfl
    le_rfl zero_le_one one_pos (0 : EuclideanSpace ℝ (Fin 2))).isBoundedLipschitzDomain

private theorem unitBall2_isConnected :
    IsConnected (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isConnected ⟨0, mem_ball_self one_pos⟩

private theorem norm_e0_unit : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  norm_num [Real.norm_eq_abs]

private theorem frontier_unitBall2_nonempty :
    (frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).Nonempty :=
  ⟨!₂[1, 0], by rw [frontier_ball 0 one_ne_zero, mem_sphere, dist_zero_right]; exact norm_e0_unit⟩

private def coordW11 (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (i : Fin 2) :
    TauCeti.W1p volume Ω 1 :=
  (TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (Omega := Ω)
    (p := 1) hΩ (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)))).choose

private theorem coordW11_value_ae (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (i : Fin 2) :
    TauCeti.W1p.value (coordW11 Ω hΩ i) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] fun x ↦ x i := by
  unfold coordW11
  filter_upwards [(TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume)
    (Omega := Ω) (p := 1) hΩ
    (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)))).choose_spec.1] with x hx
  simpa [EuclideanSpace.inner_single_left] using hx

private theorem coordW11_gradient_ae (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (i : Fin 2) :
    TauCeti.W1p.gradient (coordW11 Ω hΩ i) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      fun _ ↦ EuclideanSpace.single i (1 : ℝ) := by
  have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm
      (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) = EuclideanSpace.single i 1 :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective (by ext y; simp)
  unfold coordW11
  simpa only [hdual] using
    (TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (Omega := Ω)
      (p := 1) hΩ (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)))).choose_spec.2

private def rotCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ !₂[-x 1, x 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }

private theorem rotCLM_apply (x : EuclideanSpace ℝ (Fin 2)) : rotCLM x = !₂[-x 1, x 0] := by rfl

private theorem norm_rotCLM (x : EuclideanSpace ℝ (Fin 2)) : ‖rotCLM x‖ = ‖x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg x),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [rotCLM_apply, Real.norm_eq_abs, sq_abs, add_comm]

private theorem unitBall2_standing_dirichlet {a b lam μ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hlam : 0 < lam) (hμ : 0 < μ)
    {u_I : Fin 2 → TauCeti.W1p volume (⟨ball 0 1, isOpen_ball⟩ :
      Opens (EuclideanSpace ℝ (Fin 2))) 1}
    (huI : ∃ K : Set Sym2Mat, IsCompact K ∧
      ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1), symmStrainW11 u_I x ∈ K) :
    HasStandingBVPAssumptions ⟨ball 0 1, isOpen_ball⟩
      (frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ∅ a b lam μ 0 0 u_I := by
  refine ⟨unitBall2_isBoundedLipschitz, unitBall2_isConnected, isClosed_frontier.measurableSet,
    MeasurableSet.empty, disjoint_empty _, union_empty _, ha, hb, hlam, hμ,
    MemLp.zero, MemLp.zero, fun h ↦ absurd frontier_unitBall2_nonempty (by rw [h]; simp), huI⟩

private theorem unitBall2_standing_traction {a b lam μ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hlam : 0 < lam) (hμ : 0 < μ)
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf_lp : MemLp f 2 (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)))
    (hf_int : ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) 1, f x = 0) :
    HasStandingBVPAssumptions ⟨ball 0 1, isOpen_ball⟩
      ∅ (frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) a b lam μ f 0 0 :=
  ⟨unitBall2_isBoundedLipschitz, unitBall2_isConnected, MeasurableSet.empty,
    isClosed_frontier.measurableSet, empty_disjoint _, empty_union _, ha, hb, hlam, hμ,
    hf_lp, MemLp.zero, fun _ ↦ by simp [hf_int],
    ⟨{0}, isCompact_singleton, symmStrainW11_zero.mono fun x hx ↦ by simp [hx]⟩⟩

/-- Standing-hypothesis non-vacuity: the homogeneous pure-Dirichlet problem on the unit disk with
`a = b = λ = μ = 1`, `γ = 0`, `m = e₀` satisfies `HasStandingBVPAssumptions` together with
`0 ≤ γ`, `IsElasticitySPD`, `‖m‖ = 1`, and is solved by `(0, 0)`. -/
theorem exists_standingBVPAssumptions_nonvacuous :
    ∃ (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
      (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
      (ΓD ΓN : Set (EuclideanSpace ℝ (Fin 2))) (a b lam μ γ : ℝ)
      (m : EuclideanSpace ℝ (Fin 2))
      (f g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (u_I u : Fin 2 → TauCeti.W1p volume Ω 1)
      (σ : EuclideanSpace ℝ (Fin 2) → Sym2Mat),
      HasStandingBVPAssumptions Ω ΓD ΓN a b lam μ f g u_I ∧
        0 ≤ γ ∧ IsElasticitySPD μ lam γ ∧ ‖m‖ = 1 ∧
        IsWeakMechanicalSolution Ω hΩ ΓD ΓN a b lam μ γ m f g u_I u σ := by
  let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
  refine ⟨Ω, unitBall2_isBoundedLipschitz, frontier (Ω : Set _), ∅,
    1, 1, 1, 1, 0, !₂[1, 0], 0, 0, 0, 0, 0, ?_⟩
  exact ⟨unitBall2_standing_dirichlet one_pos one_pos one_pos one_pos
      ⟨{0}, isCompact_singleton,
        (symmStrainW11_zero (Ω := Ω)).mono fun x hx ↦ mem_singleton_iff.mpr hx⟩,
    le_rfl, isElasticitySPD_zero_right.mpr ⟨one_pos, by norm_num⟩, norm_e0_unit,
    ⟨MemLp.zero, symmStrainW11_zero.mono fun x hx ↦ by simp [hx],
      fun _ ↦ by simp, fun w _ _ ↦ by simp⟩⟩

/-- Refutation 1 (pure-traction rigid-body non-uniqueness): under all standing assumptions of
Section 4.3 (`ΓD = ∅`, `f = 0`, `g = 0`, `u_I = 0`, `0 ≤ γ`, `IsElasticitySPD`, `‖m‖ = 1`),
the infinitesimal rotation field `u_rot(x) = (-x₁, x₀)` gives a distinct second weak solution
`(u_rot, 0) ≠ (0, 0)`. -/
theorem disproof_theorem_pureTraction_nonUniqueness :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    let hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
      (TauCeti.PDE.isBoundedCkHolderDomain_ball (k := 1) (γ := 0) (by omega) le_rfl
        le_rfl zero_le_one one_pos (0 : EuclideanSpace ℝ (Fin 2))).isBoundedLipschitzDomain
    HasStandingBVPAssumptions Ω ∅ (frontier (Ω : Set _)) 1 1 1 1 0 0 0 ∧
      0 ≤ (0 : ℝ) ∧ IsElasticitySPD 1 1 0 ∧ ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧
      ∃ u₁ u₂ : Fin 2 → TauCeti.W1p volume Ω 1, ∃ σ : EuclideanSpace ℝ (Fin 2) → Sym2Mat,
        u₁ ≠ u₂ ∧
        IsWeakMechanicalSolution Ω hΩ ∅ (frontier (Ω : Set _))
          1 1 1 1 0 !₂[1, 0] 0 0 0 u₁ σ ∧
        IsWeakMechanicalSolution Ω hΩ ∅ (frontier (Ω : Set _))
          1 1 1 1 0 !₂[1, 0] 0 0 0 u₂ σ := by
  intro Ω hΩ
  have hstand : HasStandingBVPAssumptions Ω ∅ (frontier (Ω : Set _)) 1 1 1 1 0 0 0 :=
    unitBall2_standing_traction one_pos one_pos one_pos one_pos MemLp.zero (by simp)
  let u_rot : Fin 2 → TauCeti.W1p volume Ω 1 :=
    ![-coordW11 Ω isBounded_ball 1, coordW11 Ω isBounded_ball 0]
  have hne : (0 : Fin 2 → TauCeti.W1p volume Ω 1) ≠ u_rot := by
    intro heq
    have h1 : coordW11 Ω isBounded_ball 0 = 0 := by
      have hc := congrFun heq 1; simpa [u_rot] using hc.symm
    have hg0 : TauCeti.W1p.gradient (coordW11 Ω isBounded_ball 0) = 0 := by
      rw [h1, ← TauCeti.W1p.gradientL_apply, map_zero]
    have hae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        (0 : EuclideanSpace ℝ (Fin 2)) = EuclideanSpace.single 0 (1 : ℝ) := by
      filter_upwards [coordW11_gradient_ae Ω isBounded_ball 0,
        Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 1
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))] with x hx hz
      simp only [Pi.zero_apply] at hz; rw [← hz, ← hg0, hx]
    have : NeZero (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
      ⟨fun h0 ↦ (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) one_pos).ne'
        (by simpa [Ω, h0] using congrFun (congrArg (⇑) h0) Set.univ)⟩
    obtain ⟨_, hbad⟩ := hae.exists
    simpa using congrFun (congrArg (⇑) hbad) 0
  have hstrain : ∀ᵐ x ∂volume.restrict (Ω : Set _), symmStrainW11 u_rot x = 0 := by
    have hneg : TauCeti.W1p.gradient (u_rot 0) =ᵐ[volume.restrict (Ω : Set _)]
        fun _ ↦ -EuclideanSpace.single 1 (1 : ℝ) := by
      have hg : TauCeti.W1p.gradient (u_rot 0) =
          -TauCeti.W1p.gradient (coordW11 Ω isBounded_ball 1) := by simp [u_rot]
      filter_upwards [coordW11_gradient_ae Ω isBounded_ball 1,
        Lp.coeFn_neg (TauCeti.W1p.gradient (coordW11 Ω isBounded_ball 1))] with x hx hneg
      rw [hg, hneg, Pi.neg_apply, hx]
    have hpos1 : TauCeti.W1p.gradient (u_rot 1) =ᵐ[volume.restrict (Ω : Set _)]
        fun _ ↦ EuclideanSpace.single 0 (1 : ℝ) := by
      dsimp [u_rot]; exact coordW11_gradient_ae Ω isBounded_ball 0
    filter_upwards [hneg, hpos1] with x hx0 hx1
    ext i j; fin_cases i <;> fin_cases j <;> simp [hx0, hx1]
  refine ⟨hstand, le_rfl, isElasticitySPD_zero_right.mpr ⟨one_pos, by norm_num⟩,
    norm_e0_unit, 0, u_rot, 0, hne,
    ⟨MemLp.zero, symmStrainW11_zero.mono fun x hx ↦ by simp [hx],
      fun _ ↦ by simp, fun w _ _ ↦ by simp⟩,
    ⟨MemLp.zero, hstrain.mono fun x hx ↦ by simp [hx],
      fun _ ↦ partialBoundaryTraceW11L_empty hΩ _, fun w _ _ ↦ by simp⟩⟩

/-- Refutation 2 (pure-traction nonzero-torque non-existence): for all `a, b, lam, μ > 0`,
`0 ≤ γ`, and `m : EuclideanSpace ℝ (Fin 2)` (in particular any unit vector `‖m‖ = 1`), the
pure-traction problem on the unit disk with zero-net-force body load `f(x) = (-x₁, x₀)` and
`g = 0` satisfies all standing assumptions (`eq:bvp2` holds by odd symmetry) and
`IsElasticitySPD`, yet admits no weak solution `(u, σ)`. -/
theorem disproof_theorem_pureTraction_nonzeroTorque_nonExistence
    {a b lam μ γ : ℝ} (ha : 0 < a) (hb : 0 < b) (hlam : 0 < lam) (hμ : 0 < μ) (hγ : 0 ≤ γ)
    (m : EuclideanSpace ℝ (Fin 2)) :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    let hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
      (TauCeti.PDE.isBoundedCkHolderDomain_ball (k := 1) (γ := 0) (by omega) le_rfl
        le_rfl zero_le_one one_pos (0 : EuclideanSpace ℝ (Fin 2))).isBoundedLipschitzDomain
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ !₂[-x 1, x 0]
    HasStandingBVPAssumptions Ω ∅ (frontier (Ω : Set _)) a b lam μ f 0 0 ∧
      IsElasticitySPD μ lam γ ∧
      ¬ ∃ (u : Fin 2 → TauCeti.W1p volume Ω 1) (σ : EuclideanSpace ℝ (Fin 2) → Sym2Mat),
        IsWeakMechanicalSolution Ω hΩ ∅ (frontier (Ω : Set _)) a b lam μ γ m f 0 0 u σ := by
  intro Ω hΩ f
  have hf_eq : f = rotCLM := rfl
  have hSPD : IsElasticitySPD μ lam γ := isElasticitySPD_iff.mpr ⟨hμ, by linarith, by nlinarith⟩
  have hmemLp_f : MemLp f 2 (volume.restrict (Ω : Set _)) := by
    have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
      ⟨by simpa using measure_ball_lt_top⟩
    rw [hf_eq]
    refine MemLp.of_bound rotCLM.continuous.aestronglyMeasurable 1
      (ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦ ?_)
    rw [norm_rotCLM]; exact (mem_ball_zero_iff.mp hx).le
  have hint_zero : ∫ x in (Ω : Set _), f x = 0 := by
    have hmp_neg : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x)
        (volume.restrict (Ω : Set _)) (volume.restrict (Ω : Set _)) := by
      simpa [Ω, show (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x) ⁻¹' ball 0 1 = ball 0 1 by
          ext x; simp] using
        (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin 2))))
          |>.restrict_preimage Ω.isOpen.measurableSet
    have heq : ∫ x in (Ω : Set _), f x = ∫ x in (Ω : Set _), -f x := by
      simpa [hf_eq] using
        (hmp_neg.integral_comp (Homeomorph.neg (EuclideanSpace ℝ (Fin 2))).measurableEmbedding
          f).symm
    rw [integral_neg] at heq
    have h2 : (2 : ℝ) • (∫ x in (Ω : Set _), f x) = 0 := by
      rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp heq.symm
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  refine ⟨unitBall2_standing_traction ha hb hlam hμ hmemLp_f hint_zero, hSPD, ?_⟩
  rintro ⟨u, σ, _, _, _, hbvp⟩
  have hweak := hbvp rotCLM (rotCLM.contDiff.of_le le_top) (fun _ h ↦ False.elim h)
  have hstrain_w : ∀ x, infinitesimalStrainTensor (fderivMatrix rotCLM x) = 0 := fun x ↦ by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [fderivMatrix_apply, ContinuousLinearMap.fderiv, rotCLM_apply]
  have hpos_rhs : 0 < ∫ x in (Ω : Set _), ⟪f x, rotCLM x⟫_ℝ := by
    have hint_ip : IntegrableOn (fun x ↦ ⟪f x, rotCLM x⟫_ℝ) (Ω : Set _) volume := by
      rw [hf_eq]
      exact ((rotCLM.continuous.inner rotCLM.continuous).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
    have hnonneg : ∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ ⟪f x, rotCLM x⟫_ℝ :=
      ae_of_all _ fun x ↦ by rw [hf_eq]; exact real_inner_self_nonneg
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint_ip]
    let U : Set (EuclideanSpace ℝ (Fin 2)) := (Ω : Set _) ∩ {x | 0 < ⟪f x, rotCLM x⟫_ℝ}
    have hU_open : IsOpen U := Ω.isOpen.inter
      (isOpen_lt continuous_const (by rw [hf_eq]; exact rotCLM.continuous.inner rotCLM.continuous))
    have hpt_in : (!₂[(1 / 2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈ U := by
      refine ⟨?_, ?_⟩
      · change !₂[(1 / 2 : ℝ), 0] ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1
        rw [mem_ball_zero_iff, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_two]
        norm_num [Real.norm_eq_abs]
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]; norm_num
      · change 0 < ⟪f !₂[(1 / 2 : ℝ), 0], rotCLM !₂[(1 / 2 : ℝ), 0]⟫_ℝ
        rw [hf_eq, EuclideanSpace.inner_eq_star_dotProduct]
        simp [rotCLM_apply, dotProduct, Fin.sum_univ_two]
    exact (hU_open.measure_pos volume ⟨!₂[1 / 2, 0], hpt_in⟩).trans_le
      (measure_mono fun x hx ↦ ⟨ne_of_gt hx.2, hx.1⟩)
  simp only [hstrain_w, inner_zero_right, integral_zero, Pi.zero_apply, inner_zero_left,
    add_zero] at hweak
  linarith

/-- Refutation 3 (pure-Dirichlet large-strain non-existence): for ALL `a, b, lam, μ > 0`, `γ`
satisfying `IsElasticitySPD μ lam γ`, and `‖m‖ = 1`, the pure-Dirichlet problem on the unit disk
with `f = 0`, `g = 0`, and constant-strain boundary datum `u_I(x) = (‖K^{1/2}[I]‖ / b + 1) x`
satisfies all standing assumptions, yet admits no weak solution `(u, σ)`. -/
theorem disproof_theorem_pureDirichlet_largeStrain_nonExistence
    {a b lam μ γ : ℝ} (ha : 0 < a) (hb : 0 < b) (hlam : 0 < lam) (hμ : 0 < μ)
    (hSPD : IsElasticitySPD μ lam γ) {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1) :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    let hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
      (TauCeti.PDE.isBoundedCkHolderDomain_ball (k := 1) (γ := 0) (by omega) le_rfl
        le_rfl zero_le_one one_pos (0 : EuclideanSpace ℝ (Fin 2))).isBoundedLipschitzDomain
    let c : ℝ := ‖complianceSqrt μ lam γ m symEye‖ / b + 1
    ∃ u_I : Fin 2 → TauCeti.W1p volume Ω 1,
      (∀ i : Fin 2, TauCeti.W1p.value (u_I i) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] fun x ↦ c * x i) ∧
        HasStandingBVPAssumptions Ω (frontier (Ω : Set _)) ∅ a b lam μ 0 0 u_I ∧
        ¬ ∃ (u : Fin 2 → TauCeti.W1p volume Ω 1) (σ : EuclideanSpace ℝ (Fin 2) → Sym2Mat),
          IsWeakMechanicalSolution Ω hΩ (frontier (Ω : Set _)) ∅ a b lam μ γ m 0 0 u_I u σ := by
  intro Ω hΩ c
  let u_I : Fin 2 → TauCeti.W1p volume Ω 1 := fun i ↦ c • coordW11 Ω isBounded_ball i
  have huI_val : ∀ i : Fin 2, TauCeti.W1p.value (u_I i) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] fun x ↦ c * x i := fun i ↦ by
    filter_upwards [Lp.coeFn_smul c (TauCeti.W1p.value (coordW11 Ω isBounded_ball i)),
      coordW11_value_ae Ω isBounded_ball i] with x hs hv
    dsimp only [u_I]
    rw [TauCeti.W1p.value_smul, hs, Pi.smul_apply, smul_eq_mul, hv]
  have huI_strain : ∀ᵐ x ∂volume.restrict (Ω : Set _), symmStrainW11 u_I x = c • symEye := by
    have hsmul : ∀ i : Fin 2, TauCeti.W1p.gradient (u_I i) =
        c • TauCeti.W1p.gradient (coordW11 Ω isBounded_ball i) := fun i ↦ by
      simp [u_I, ← TauCeti.W1p.gradientL_apply, map_smul]
    filter_upwards [coordW11_gradient_ae Ω isBounded_ball 0,
      coordW11_gradient_ae Ω isBounded_ball 1,
      Lp.coeFn_smul c (TauCeti.W1p.gradient (coordW11 Ω isBounded_ball 0)),
      Lp.coeFn_smul c (TauCeti.W1p.gradient (coordW11 Ω isBounded_ball 1))] with x hx0 hx1 hs0 hs1
    ext i j
    have hg0 : TauCeti.W1p.gradient (u_I 0) x = c • EuclideanSpace.single 0 (1 : ℝ) := by
      rw [hsmul 0, hs0, Pi.smul_apply, hx0]
    have hg1 : TauCeti.W1p.gradient (u_I 1) x = c • EuclideanSpace.single 1 (1 : ℝ) := by
      rw [hsmul 1, hs1, Pi.smul_apply, hx1]
    fin_cases i <;> fin_cases j <;> simp [hg0, hg1, coe_symEye] <;> ring
  refine ⟨u_I, huI_val, unitBall2_standing_dirichlet ha hb hlam hμ
      ⟨{c • symEye}, isCompact_singleton, huI_strain.mono fun x hx ↦ by simp [hx]⟩, ?_⟩
  rintro ⟨u, σ, _, hconst, hbc, _⟩
  have hdiv := integral_symTrace_symmStrainW11_eq_of_sub_mem_w1p0 fun i ↦
    (partialBoundaryTraceW11L_frontier_eq_zero_iff hΩ (u i - u_I i)).mp (hbc i)
  have hrhs : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), symTrace (symmStrainW11 u_I x) =
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) * (2 * c) := by
    have hae_tr : (fun x ↦ symTrace (symmStrainW11 u_I x)) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ (2 * c : ℝ) :=
      huI_strain.mono fun x hx ↦ by
        dsimp only; rw [hx, map_smul, symTrace_symEye, smul_eq_mul]; ring
    rw [integral_congr_ae hae_tr, setIntegral_const, smul_eq_mul]
  let M : ℝ := ‖complianceSqrt μ lam γ m symEye‖ / b
  have hlhs_le : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), symTrace (symmStrainW11 u x) ≤
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) * M := by
    have hint_u : Integrable (fun x ↦ symTrace (symmStrainW11 u x))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
      simp only [symTrace_symmStrainW11]
      exact (integrable_w1p_gradient_coord (u 0) 0).add (integrable_w1p_gradient_coord (u 1) 1)
    have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
      ⟨by simpa [Ω] using measure_ball_lt_top⟩
    have hae_le : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        symTrace (symmStrainW11 u x) ≤ M := hconst.mono fun x hx ↦ by
      rw [hx]; exact (le_abs_self _).trans (abs_symTrace_strainResponse_lt ha hb hSPD hm (σ x)).le
    exact (integral_mono_ae hint_u (integrable_const M) hae_le).trans_eq
      (by rw [setIntegral_const, smul_eq_mul])
  have hvol_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) one_pos).ne'
      measure_ball_lt_top.ne
  nlinarith [div_nonneg (norm_nonneg (complianceSqrt μ lam γ m symEye)) hb.le,
    show c = M + 1 from rfl]

/-- Refutation 4 (omitted anisotropy SPD condition in `L247`): `a, b, lam, μ > 0` alone do not
imply positive definiteness of `elasticityOp`, as witnessed by `μ = lam = 1, γ = -3`. -/
theorem disproof_theorem_omitted_anisotropy_SPD :
    ∃ (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
      (ΓD ΓN : Set (EuclideanSpace ℝ (Fin 2))) (a b lam μ γ : ℝ)
      (m : EuclideanSpace ℝ (Fin 2))
      (f g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (u_I : Fin 2 → TauCeti.W1p volume Ω 1),
      HasStandingBVPAssumptions Ω ΓD ΓN a b lam μ f g u_I ∧
        0 < a ∧ 0 < b ∧ 0 < lam ∧ 0 < μ ∧ ‖m‖ = 1 ∧
        ¬ (∀ ε : Sym2Mat, ε ≠ 0 → 0 < ⟪elasticityOp μ lam γ m ε, ε⟫_ℝ) ∧
        ∃ ε : Sym2Mat, ε ≠ 0 ∧ ⟪elasticityOp μ lam γ m ε, ε⟫_ℝ < 0 := by
  obtain ⟨μ, lam, γ, m, ε, hμ, hlam, hm, hε, hneg⟩ := elasticity_not_posDef_witness
  let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
  refine ⟨Ω, frontier (Ω : Set _), ∅, 1, 1, lam, μ, γ, m, 0, 0, 0,
    unitBall2_standing_dirichlet one_pos one_pos hlam hμ
      ⟨{0}, isCompact_singleton,
        (symmStrainW11_zero (Ω := Ω)).mono fun x hx ↦ mem_singleton_iff.mpr hx⟩,
    one_pos, one_pos, hlam, hμ, hm, fun hpd ↦ not_lt.mpr (hpd ε hε).le hneg, ⟨ε, hε, hneg⟩⟩

end Papers.arxiv_2510_05704
