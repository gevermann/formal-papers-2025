module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Loutchko, Keisuke Sugie, Tetsuya J
   Kobayashi, "Information geometry of perturbed gradient flow systems on hypergraphs: A
   perspective towards nonequilibrium physics", arXiv:2510.27268 (v2),
   https://arxiv.org/abs/2510.27268. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27268.CoshPotentials
public import Papers.arxiv_2510_27268.Energetics
public import Papers.arxiv_2510_27268.ModuliDecomposition
public import Papers.arxiv_2510_27268.ReactionNetworkEnergy

/-!
# Chemical Reaction Networks as Perturbed Gradient Flow Systems

This module connects reversible chemical reaction networks (`ReversibleCRN`) to the perturbed
hypergraph gradient flow framework (`PerturbedHypergraphSystem`) and instantiates the paper's main
energetic, moduli-space, information-geometric decomposition, thermodynamic uncertainty, and
speed-limit theorems unconditionally on every reversible CRN for `arXiv:2510.27268v2` under
standard Lean axioms:

- **Canonical gradient-flow system realization (Section 2.3, Example 2.1)**:
  `ReversibleCRN.toHypergraphSystem`, `ReversibleCRN.toPerturbedSystem`, recovery of mass-action
  kinetics (`constitutiveFlux_toPerturbedSystem`), and unperturbed detailed-balanced specialization
  (`unperturbedFlux_toHypergraphSystem`).
- **Explicit dual dissipation and Fisher-Riemannian formulas (Section 3.2, Example 3.1 & Section
  4.2.1, Example 4.1)**: `arsinh` primal potential (`primalPot_toPerturbedSystem`), `forceMap`
  (`forceMap_crnDualPot_apply`), diagonal Fisher-Riemannian metric (`fluxMetricForm_crnDualPot`),
  and ray monotonicity (`fluxMetricNorm_crnDualPot_ray_mono`).
- **Unconditional CRN physical principles (Sections 2.3, 3.3, 4.1, and 4.2)**: perturbed and
  information-geometric EDPs, moduli-space equivalence onto continuous cycle sections,
  information-geometric housekeeping/excess decomposition, sharp flux TUR, sharp ray-varying
  excess/velocity split TUR, and sharp thermodynamic speed limit.

## Main declarations

- `Papers.«arxiv-2510.27268».ReversibleCRN.toHypergraphSystem`,
  `Papers.«arxiv-2510.27268».ReversibleCRN.toPerturbedSystem`
- `Papers.«arxiv-2510.27268».ReversibleCRN.constitutiveFlux_toPerturbedSystem`,
  `Papers.«arxiv-2510.27268».ReversibleCRN.unperturbedFlux_toHypergraphSystem`
- `Papers.«arxiv-2510.27268».ReversibleCRN.primalPot_toPerturbedSystem`,
  `Papers.«arxiv-2510.27268».ReversibleCRN.fluxMetricForm_crnDualPot`,
  `Papers.«arxiv-2510.27268».ReversibleCRN.fluxMetricNorm_crnDualPot_ray_mono`
- `Papers.«arxiv-2510.27268».ReversibleCRN.isModuliSpace_toHypergraphSystem`,
  `Papers.«arxiv-2510.27268».ReversibleCRN.dissipationRate_eq_igHousekeeping_add_igExcess`,
  `Papers.«arxiv-2510.27268».ReversibleCRN.relativePrecision_le_dissipationRate`,
  `Papers.«arxiv-2510.27268».ReversibleCRN.velocityPrecision_le_rgExcessRate`,
  `Papers.«arxiv-2510.27268».ReversibleCRN.thermodynamicArea_sq_le_mul_totalDissipation`

## Source correspondence

- `article_0.99.tex` (`arXiv:2510.27268v2`): Section 2.3 (Example 2.1), Section 3.2 (Example 3.1),
  Section 4.2.1 (Example 4.1), and Sections 3.3--4.2. See `README.md#formalization-notes` for the
  `1/2` normalization convention between Lean's `relativePrecision` and v2 Eq. (4.8).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_27268

namespace ReversibleCRN

open Set

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Functional equality `C.crnDualPot x = coshDualPot (C.freneticActivity x)`. -/
theorem crnDualPot_eq_coshDualPot (C : ReversibleCRN V E) (x : EuclideanSpace ℝ V) :
    C.crnDualPot x = coshDualPot (C.freneticActivity x) :=
  funext (C.crnDualPot_def x)

/-- Every reversible CRN satisfies the fiberwise dissipation-potential axioms on `posOrthant V`. -/
theorem isDissipationPotential_crnDualPot (C : ReversibleCRN V E) {x : EuclideanSpace ℝ V}
    (hx : x ∈ posOrthant V) :
    IsDissipationPotential (C.crnDualPot x) := by
  rw [C.crnDualPot_eq_coshDualPot x]
  exact isDissipationPotential_coshDualPot (C.freneticActivity_pos hx)

/-- Underlying unperturbed hypergraph gradient flow system `(ℝ^V_{>0}, Ψ*, E, H)` of a reversible
chemical reaction network. -/
def toHypergraphSystem (C : ReversibleCRN V E) : HypergraphGradientFlowSystem V E where
  stateSet := posOrthant V
  isOpen_stateSet := isOpen_posOrthant V
  hypergraph := C.hypergraph
  dualPot := C.crnDualPot
  isDissipation _ hx := C.isDissipationPotential_crnDualPot hx
  continuous_dualPot := by
    have hω : ∀ r : E, Continuous
        (fun p : posOrthant V × EuclideanSpace ℝ E ↦ C.freneticActivity p.1.1 r) := fun r ↦
      (continuousOn_iff_continuous_domRestrict.mp (C.continuousOn_freneticActivity r)).comp
        continuous_fst
    exact (continuous_coshDualPot_param hω continuous_snd).congr
      fun p ↦ (C.crnDualPot_apply p.1.1 p.2).symm
  continuous_fluxMap := by
    have hω : ∀ r : E, Continuous
        (fun p : posOrthant V × EuclideanSpace ℝ E ↦ C.freneticActivity p.1.1 r) := fun r ↦
      (continuousOn_iff_continuous_domRestrict.mp (C.continuousOn_freneticActivity r)).comp
        continuous_fst
    exact (continuous_fluxMap_coshDualPot_param hω continuous_snd).congr
      fun p ↦ by rw [C.crnDualPot_eq_coshDualPot p.1.1]
  energy := C.crnEnergy

@[simp, grind =]
theorem toHypergraphSystem_stateSet (C : ReversibleCRN V E) :
    C.toHypergraphSystem.stateSet = posOrthant V := by
  rw [toHypergraphSystem]

@[simp, grind =]
theorem toHypergraphSystem_hypergraph (C : ReversibleCRN V E) :
    C.toHypergraphSystem.hypergraph = C.hypergraph := by
  rw [toHypergraphSystem]

@[simp, grind =]
theorem toHypergraphSystem_dualPot (C : ReversibleCRN V E) :
    C.toHypergraphSystem.dualPot = C.crnDualPot := by
  rw [toHypergraphSystem]

@[simp, grind =]
theorem toHypergraphSystem_energy (C : ReversibleCRN V E) :
    C.toHypergraphSystem.energy = C.crnEnergy := by
  rw [toHypergraphSystem]

/-- Canonical perturbed hypergraph gradient flow system `(ℝ^V_{>0}, Ψ*, E, H, f^{ext})` of a
reversible chemical reaction network. -/
def toPerturbedSystem (C : ReversibleCRN V E) : PerturbedHypergraphSystem V E :=
  { C.toHypergraphSystem with extForce := C.crnExtForce }

@[simp, grind =]
theorem toPerturbedSystem_toHypergraphGradientFlowSystem (C : ReversibleCRN V E) :
    C.toPerturbedSystem.toHypergraphGradientFlowSystem = C.toHypergraphSystem := by
  rw [toPerturbedSystem]

@[grind =]
theorem toPerturbedSystem_stateSet (C : ReversibleCRN V E) :
    C.toPerturbedSystem.stateSet = posOrthant V := by
  rw [toPerturbedSystem, toHypergraphSystem_stateSet]

@[grind =]
theorem toPerturbedSystem_hypergraph (C : ReversibleCRN V E) :
    C.toPerturbedSystem.hypergraph = C.hypergraph := by
  rw [toPerturbedSystem, toHypergraphSystem_hypergraph]

@[grind =]
theorem toPerturbedSystem_dualPot (C : ReversibleCRN V E) :
    C.toPerturbedSystem.dualPot = C.crnDualPot := by
  rw [toPerturbedSystem, toHypergraphSystem_dualPot]

@[grind =]
theorem toPerturbedSystem_energy (C : ReversibleCRN V E) :
    C.toPerturbedSystem.energy = C.crnEnergy := by
  rw [toPerturbedSystem, toHypergraphSystem_energy]

@[simp, grind =]
theorem toPerturbedSystem_extForce (C : ReversibleCRN V E) :
    C.toPerturbedSystem.extForce = C.crnExtForce := by
  rw [toPerturbedSystem]

/-- Total perturbed thermodynamic force of a reversible CRN equals `log(J⁺_r(x) / J⁻_r(x))`. -/
theorem totalForce_toPerturbedSystem_apply (C : ReversibleCRN V E) {x : EuclideanSpace ℝ V}
    (hx : x ∈ posOrthant V) (r : E) :
    C.toPerturbedSystem.totalForce x r =
      Real.log (C.forwardFlux x r / C.backwardFlux x r) := by
  rw [C.toPerturbedSystem.totalForce_apply, PiLp.add_apply,
    C.toPerturbedSystem.drivingForce_apply, C.toPerturbedSystem_hypergraph,
    C.toPerturbedSystem_energy, C.toPerturbedSystem_extForce]
  exact C.totalForce_eq_log_flux_ratio hx r

/-- **Mass-Action Recovery Theorem**: for every `x ∈ posOrthant V`, the constitutive gradient-flow
flux `D_f Ψ*(x, grad_H[-∇E(x)] + f^{ext}_x)` coincides with the law-of-mass-action flux
`C.massActionFlux x`. -/
theorem constitutiveFlux_toPerturbedSystem (C : ReversibleCRN V E) {x : EuclideanSpace ℝ V}
    (hx : x ∈ posOrthant V) :
    C.toPerturbedSystem.constitutiveFlux x = C.massActionFlux x := by
  ext r
  rw [C.toPerturbedSystem.constitutiveFlux_apply, C.toPerturbedSystem_dualPot,
    C.crnDualPot_eq_coshDualPot x, fluxMap_coshDualPot_apply,
    C.toPerturbedSystem.totalForce_apply, PiLp.add_apply,
    C.toPerturbedSystem.drivingForce_apply, C.toPerturbedSystem_hypergraph,
    C.toPerturbedSystem_energy, C.toPerturbedSystem_extForce]
  exact C.two_mul_freneticActivity_mul_sinh_eq_massActionFlux hx r

/-- Unperturbed specialization: when `k⁺ = κ⁺` and `k⁻ = κ⁻`, the unperturbed hypergraph system
recovers detailed-balanced mass-action kinetics with `f^{ext}_x = 0`. -/
theorem unperturbedFlux_toHypergraphSystem (C : ReversibleCRN V E)
    (hkPlus : C.kPlus = C.kappaPlus) (hkMinus : C.kMinus = C.kappaMinus)
    {x : EuclideanSpace ℝ V} (hx : x ∈ posOrthant V) :
    C.toHypergraphSystem.unperturbedFlux x = C.massActionFlux x := by
  have hext : C.crnExtForce x = 0 := C.crnExtForce_eq_zero_of_eq_kappa hkPlus hkMinus x
  have h := C.constitutiveFlux_toPerturbedSystem hx
  rw [C.toPerturbedSystem.constitutiveFlux_apply, C.toPerturbedSystem.totalForce_apply,
    C.toPerturbedSystem.drivingForce_apply, C.toPerturbedSystem_dualPot,
    C.toPerturbedSystem_hypergraph, C.toPerturbedSystem_energy, C.toPerturbedSystem_extForce,
    hext, add_zero] at h
  rw [C.toHypergraphSystem.unperturbedFlux_apply, C.toHypergraphSystem.drivingForce_apply,
    C.toHypergraphSystem_dualPot, C.toHypergraphSystem_hypergraph, C.toHypergraphSystem_energy]
  exact h

/-- Explicit `arsinh` formula for the primal dissipation potential `Ψ(x, j)` of a reversible CRN. -/
theorem primalPot_toPerturbedSystem (C : ReversibleCRN V E) {x : EuclideanSpace ℝ V}
    (hx : x ∈ posOrthant V) (j : EuclideanSpace ℝ E) :
    C.toPerturbedSystem.primalPot x j = coshPrimalPot (C.freneticActivity x) j := by
  rw [C.toPerturbedSystem.primalPot_apply, C.toPerturbedSystem_dualPot,
    C.crnDualPot_eq_coshDualPot x, legendreDual_coshDualPot_apply (C.freneticActivity_pos hx)]

/-- Explicit inverse Legendre force coordinate `f_r = 2 arsinh(j_r / (2 ω_r(x)))` of a CRN. -/
theorem forceMap_crnDualPot_apply (C : ReversibleCRN V E) {x : EuclideanSpace ℝ V}
    (hx : x ∈ posOrthant V) (j : EuclideanSpace ℝ E) (r : E) :
    forceMap (C.crnDualPot x) j r =
      2 * Real.arsinh (j r / (2 * C.freneticActivity x r)) := by
  rw [C.crnDualPot_eq_coshDualPot x, forceMap_coshDualPot_apply (C.freneticActivity_pos hx)]

/-- Explicit diagonal Fisher-Riemannian metric `g^J_{x, j}(u, v) = ∑_r 2 u_r v_r / √(j_r² + 4ω_r²)`
of a reversible CRN. -/
theorem fluxMetricForm_crnDualPot (C : ReversibleCRN V E) {x : EuclideanSpace ℝ V}
    (hx : x ∈ posOrthant V) (j u v : EuclideanSpace ℝ E) :
    fluxMetricForm (C.crnDualPot x) j u v =
      ∑ r : E, (2 / Real.sqrt (j r ^ 2 + 4 * C.freneticActivity x r ^ 2)) * u r * v r := by
  rw [C.crnDualPot_eq_coshDualPot x, fluxMetricForm_coshDualPot (C.freneticActivity_pos hx)]

/-- **CRN Ray Monotonicity (Section 4.2.1, Example 4.1)**: for every reversible CRN, every
`x ∈ posOrthant V`, every `j u : EuclideanSpace ℝ E`, and every `τ ∈ [0, 1]`,
`‖u‖_{g^J_{x, j}} ≤ ‖u‖_{g^J_{x, τ j}}`. -/
theorem fluxMetricNorm_crnDualPot_ray_mono (C : ReversibleCRN V E) {x : EuclideanSpace ℝ V}
    (hx : x ∈ posOrthant V) (j u : EuclideanSpace ℝ E) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    fluxMetricNorm (C.crnDualPot x) j u ≤ fluxMetricNorm (C.crnDualPot x) (τ • j) u := by
  rw [C.crnDualPot_eq_coshDualPot x]
  exact fluxMetricNorm_coshDualPot_ray_mono_Icc (C.freneticActivity_pos hx) j u hτ

/-- Global moduli-space equivalence (Theorem 3.1) instantiated on `C.toHypergraphSystem`. -/
theorem isModuliSpace_toHypergraphSystem (C : ReversibleCRN V E) :
    IsModuliSpace C.toHypergraphSystem (CycleSection C.toHypergraphSystem) :=
  isModuliSpace_cycleSection C.toHypergraphSystem

/-- Information-geometric housekeeping/excess decomposition instantiated on a reversible CRN for
arbitrary (possibly fluctuating) edge flux `j`. -/
theorem dissipationRate_eq_igHousekeeping_add_igExcess (C : ReversibleCRN V E)
    {x : EuclideanSpace ℝ V} (hx : x ∈ posOrthant V) (j : EuclideanSpace ℝ E) :
    C.toPerturbedSystem.dissipationRate x j =
      igHousekeepingRate C.toPerturbedSystem x j + igExcessRate C.toPerturbedSystem x j :=
  Papers.arxiv_2510_27268.dissipationRate_eq_igHousekeeping_add_igExcess
    C.toPerturbedSystem (C.toPerturbedSystem_stateSet.symm ▸ hx) j

/-- **Unconditional Sharp Thermodynamic Uncertainty Relation for Reversible CRNs**: at the
mass-action flux `j = C.massActionFlux x`, `relativePrecision (C.crnDualPot x) j ≤ σ(x, j)`. -/
theorem relativePrecision_le_dissipationRate (C : ReversibleCRN V E) {x : EuclideanSpace ℝ V}
    (hx : x ∈ posOrthant V) :
    relativePrecision (C.crnDualPot x) (C.massActionFlux x) ≤
      C.toPerturbedSystem.dissipationRate x (C.massActionFlux x) := by
  have h := C.toPerturbedSystem.relativePrecision_le_dissipationRate_cosh
    (C.toPerturbedSystem_stateSet.symm ▸ hx) (C.freneticActivity_pos hx)
    (by rw [C.toPerturbedSystem_dualPot, C.crnDualPot_eq_coshDualPot x])
    (C.constitutiveFlux_toPerturbedSystem hx).symm
  rwa [C.toPerturbedSystem_dualPot] at h

/-- `fluxMetricOp (C.crnDualPot x) j` is a symmetric positive-definite metric operator for every
`x ∈ posOrthant V` and `j : EuclideanSpace ℝ E`. -/
theorem isMetricOperator_fluxMetricOp_crnDualPot (C : ReversibleCRN V E) {x : EuclideanSpace ℝ V}
    (hx : x ∈ posOrthant V) (j : EuclideanSpace ℝ E) :
    IsMetricOperator (fluxMetricOp (C.crnDualPot x) j) := by
  rw [C.crnDualPot_eq_coshDualPot x]
  exact isMetricOperator_fluxMetricOp_coshDualPot (C.freneticActivity_pos hx) j

/-- **Unconditional Sharp Excess / Velocity Split TUR for Reversible CRNs**: at the mass-action
flux `j = C.massActionFlux x`, `velocityPrecision ≤ rgExcessRate`. -/
theorem velocityPrecision_le_rgExcessRate (C : ReversibleCRN V E) {x : EuclideanSpace ℝ V}
    (hx : x ∈ posOrthant V) :
    velocityPrecision C.hypergraph (fluxMetricOp (C.crnDualPot x) (C.massActionFlux x))
      (C.isMetricOperator_fluxMetricOp_crnDualPot hx (C.massActionFlux x))
      (C.massActionFlux x) ≤
      rgExcessRate C.hypergraph
        (fun τ ↦ fluxMetricOp (C.crnDualPot x) (τ • C.massActionFlux x))
        (fun τ ↦ C.isMetricOperator_fluxMetricOp_crnDualPot hx (τ • C.massActionFlux x))
        (C.massActionFlux x) := by
  have h := velocityPrecision_le_rgExcessRate_coshDualPot C.hypergraph
    (C.freneticActivity_pos hx) (C.massActionFlux x)
  convert h using 2 <;> simp [C.crnDualPot_eq_coshDualPot x]

/-- **Unconditional Sharp Thermodynamic Speed Limit for Reversible CRNs**. -/
theorem thermodynamicArea_sq_le_mul_totalDissipation (C : ReversibleCRN V E) {T : ℝ} (hT : 0 ≤ T)
    {x₀ xT : EuclideanSpace ℝ V} {x : ℝ → EuclideanSpace ℝ V} {j : ℝ → EuclideanSpace ℝ E}
    (hadm : IsAdmissibleCurve C.toPerturbedSystem T x₀ xT x j)
    (hj : ∀ t ∈ Set.Icc 0 T, j t = C.massActionFlux (x t)) :
    thermodynamicArea C.toPerturbedSystem T x₀ xT ^ 2 ≤
      T * C.toPerturbedSystem.totalDissipation x j T := by
  refine C.toPerturbedSystem.thermodynamicArea_sq_le_mul_totalDissipation_cosh hT hadm
    (fun t ht ↦ ?_)
    (fun t ht ↦ C.freneticActivity_pos (C.toPerturbedSystem_stateSet ▸ hadm.mem_stateSet t ht))
    (fun t _ ↦ by rw [C.toPerturbedSystem_dualPot, C.crnDualPot_eq_coshDualPot (x t)])
  rw [hj t ht,
    C.constitutiveFlux_toPerturbedSystem (C.toPerturbedSystem_stateSet ▸ hadm.mem_stateSet t ht)]

end ReversibleCRN

end Papers.arxiv_2510_27268
