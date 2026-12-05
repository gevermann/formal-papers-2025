module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Al-Kobaisi, Dmitry Ammosov,
   Yalchin Efendiev, Wing Tat Leung, Buzheng Shan, "Dynamic nonlinear multicontinuum
   homogenization of systems with intrinsically evolving microstructure", arXiv:2511.11874,
   https://arxiv.org/abs/2511.11874. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11874.MixedAndTransport
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Papers.arxiv_2511_11874.Galerkin

/-!
# Mixed Multicontinuum Flow Framework, Weak RVE Cell Problems, and Effective Tensors

This module formalizes under standard Lean axioms the mixed multicontinuum homogenization
framework for flow of `arXiv:2511.11874` (with high-contrast kinked mixed cell witnesses,
macroscopic mixed PDEs, and source-gradient errata analysis in
`Papers.arxiv_2511_11874.MixedMacroscopic`): fine-scale mixed Darcy/transport systems and exact
mixed–primal equivalence, mixed velocity/pressure expansions and trial/test vector states, weak
$H(\mathrm{div}) \times H^1_{\mathrm{loc}}$ RVE velocity/pressure/concentration cell problems across
discontinuous continua with smooth 2D cubic-harmonic witnesses on $[-1, 1]^2$, normalized effective
pressure/velocity tensors, resistance positivity, and frozen-RVE variational expansions.

## Main declarations (in `Papers.arxiv_2511_11874`)
* `mixedMomentumResidual`, `mixedFlowOperator`, `IsMixedDarcyFlowOn`, `IsMixedCoupledSystemOn`,
  `isMixedDarcyFlowOn_iff_isPrimalDarcyFlowOn`,
  `isMixedCoupledSystemOn_iff_isFineScaleCoupledSystemOn`.
* `mixedPressureExpansionFull`, `mixedPressureExpansionReduced`, `mixedVelocityExpansion`,
  `mixedTrialState`, `mixedVelTestState`, `mixedPressTestState`.
* `IsMixedVelCellSolutionOn`, `IsMixedPressAvgCellSolutionOn`, `IsMixedPressGradCellSolutionOn`,
  `IsMixedConcCellSolutionOn`, `planarCubicHarmonic_pressAvg_witness`,
  `planarCubicHarmonic_pressGrad_witness`, `planarUnit_velCell_witness`.
* `mixedPressRvePairing`, `mixedVelRvePairing`, `mixedAlphaPress`, `mixedAlphaPressGrad`,
  `mixedBetaPress`, `mixedBetaBarPress`, `mixedBetaGradPress`, `mixedBetaGradGradPress`,
  `mixedGammaPress`, `mixedGammaBarPress`, `mixedMacroPressForce`, `mixedMacroPressGradForce`,
  `mixedAlphaVel`, `mixedBetaVel`, `mixedBetaGradVel`, `mixedGammaVel`, `mixedMacroVelForce`,
  `mixedVelResistanceBilinear_symm`, `mixedVelResistanceBilinear_nonneg`,
  `mixedPressRvePairing_frozen_eq`, `mixedVelRvePairing_frozen_eq`.

## Source correspondence
* `paper6.tex`, lines 470–607: mixed flow, expansions, weak cell problems across discontinuous
  continua, effective tensors, and source moments.

## Formalization Notes
* See `Papers.arxiv_2511_11874.MixedMacroscopic` and `README.md#formalization-notes`
  (Section 3) for the macroscopic mixed pressure source-gradient term $-\sum_n \partial_{x_n}
  f_{in}^p$ and free-index alignment (`paper6.tex`, lines 570, 576–586, and 603–605).
-/
@[expose] public section
noncomputable section
namespace Papers.arxiv_2511_11874
open Function InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Topology
local notation "Euc(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "pDiv" => TauCeti.PDE.pointwiseDiv
local notation "cPart" => TauCeti.PDE.coordPartial
local notation "cInd" => continuumIndicator
local notation "cVol" => continuumVolume
local notation "gVec" => gravityUnitVec
/-! ### Mixed fine-scale flow system and mixed–primal equivalence -/
section MixedFineScaleFlow
variable {d : ℕ}
/-- Mixed flow right-hand side vector $B(f)(x) = (0, f(x))$. -/
def mixedFlowRHS (f : Euc(d) → ℝ) (x : Euc(d)) : Euc(d) × ℝ := (0, f x)
@[simp, grind =] theorem mixedFlowRHS_apply (f : Euc(d) → ℝ) (x : Euc(d)) : mixedFlowRHS f x = (0,
    f x) := rfl
alias mixedFlowRHS_def := mixedFlowRHS_apply
variable [NeZero d]
/-- Mixed fine-scale Darcy momentum residual $\lambda(c(x), x)^{-1} v(x) + \nabla p(x) - c(x) e_1$.
-/
def mixedMomentumResidual (mob : ℝ → Euc(d) → ℝ) (c p : Euc(d) → ℝ) (v : Euc(d) → Euc(d)) (x :
    Euc(d)) : Euc(d) := (mob (c x) x)⁻¹ • v x + gradient p x - c x • gVec d
@[simp, grind =] theorem mixedMomentumResidual_apply (mob : ℝ → Euc(d) → ℝ) (c p : Euc(d) → ℝ) (v :
    Euc(d) → Euc(d)) (x : Euc(d)) : mixedMomentumResidual mob c p v x = (mob (c x) x)⁻¹ • v x +
    gradient p x - c x • gVec d := rfl
alias mixedMomentumResidual_def := mixedMomentumResidual_apply
/-- Mixed block saddle-point flow operator $A(v, p, c)(x) = (\lambda(c(x), x)^{-1} v(x) + \nabla
p(x) - c(x) e_1,\;\mathrm{div}\,v(x))$. -/
def mixedFlowOperator (mob : ℝ → Euc(d) → ℝ) (c p : Euc(d) → ℝ) (v : Euc(d) → Euc(d)) (x : Euc(d))
    : Euc(d) × ℝ := (mixedMomentumResidual mob c p v x, pDiv v x)
@[simp, grind =] theorem mixedFlowOperator_apply (mob : ℝ → Euc(d) → ℝ) (c p : Euc(d) → ℝ) (v :
    Euc(d) → Euc(d)) (x : Euc(d)) : mixedFlowOperator mob c p v x = (mixedMomentumResidual mob c p
    v x, pDiv v x) := rfl
alias mixedFlowOperator_def := mixedFlowOperator_apply
/-- Classical mixed fine-scale Darcy flow on $\Omega \subseteq \mathbb{R}^d$: $p$ and $v$ are
Fréchet differentiable on $\Omega$, $\lambda(c(x), x) \neq 0$, and $A(v, p, c)(x) = B(f)(x)$. -/
def IsMixedDarcyFlowOn (mob : ℝ → Euc(d) → ℝ) (f c p : Euc(d) → ℝ) (v : Euc(d) → Euc(d)) (Ω : Set
    Euc(d)) : Prop := ∀ x ∈ Ω, DifferentiableAt ℝ p x ∧ DifferentiableAt ℝ v x ∧ mob (c x) x ≠ 0 ∧
    mixedFlowOperator mob c p v x = mixedFlowRHS f x
theorem isMixedDarcyFlowOn_def (mob : ℝ → Euc(d) → ℝ) (f c p : Euc(d) → ℝ) (v : Euc(d) → Euc(d)) (Ω
    : Set Euc(d)) : IsMixedDarcyFlowOn mob f c p v Ω = (∀ x ∈ Ω, DifferentiableAt ℝ p x ∧
    DifferentiableAt ℝ v x ∧ mob (c x) x ≠ 0 ∧ mixedFlowOperator mob c p v x = mixedFlowRHS f x) :=
    rfl
@[simp, grind =] theorem isMixedDarcyFlowOn_iff {mob : ℝ → Euc(d) → ℝ} {f c p : Euc(d) → ℝ} {v :
    Euc(d) → Euc(d)} {Ω : Set Euc(d)} : IsMixedDarcyFlowOn mob f c p v Ω ↔ ∀ x ∈ Ω,
    DifferentiableAt ℝ p x ∧ DifferentiableAt ℝ v x ∧ mob (c x) x ≠ 0 ∧ mixedFlowOperator mob c p v
    x = mixedFlowRHS f x := Iff.rfl
/-- Domain monotonicity for `IsMixedDarcyFlowOn`. -/
theorem IsMixedDarcyFlowOn.mono {mob : ℝ → Euc(d) → ℝ} {f c p : Euc(d) → ℝ} {v : Euc(d) → Euc(d)}
    {Ω₁ Ω₂ : Set Euc(d)} (h : IsMixedDarcyFlowOn mob f c p v Ω₂) (hΩ : Ω₁ ⊆ Ω₂) :
    IsMixedDarcyFlowOn mob f c p v Ω₁ := fun x hx ↦ h x (hΩ hx)
/-- Classical mixed fine-scale coupled Darcy–transport system on $I_t \times \Omega$. -/
def IsMixedCoupledSystemOn (mob : ℝ → Euc(d) → ℝ) (f c p : ℝ → Euc(d) → ℝ) (v : ℝ → Euc(d) →
    Euc(d)) (I_t : Set ℝ) (Ω : Set Euc(d)) : Prop := (∀ t ∈ I_t, IsMixedDarcyFlowOn mob (f t) (c t)
    (p t) (v t) Ω) ∧ IsConservativeTransportOn v c I_t Ω
theorem isMixedCoupledSystemOn_def (mob : ℝ → Euc(d) → ℝ) (f c p : ℝ → Euc(d) → ℝ) (v : ℝ → Euc(d)
    → Euc(d)) (I_t : Set ℝ) (Ω : Set Euc(d)) : IsMixedCoupledSystemOn mob f c p v I_t Ω = ((∀ t ∈
    I_t, IsMixedDarcyFlowOn mob (f t) (c t) (p t) (v t) Ω) ∧ IsConservativeTransportOn v c I_t Ω)
    := rfl
@[simp, grind =] theorem isMixedCoupledSystemOn_iff {mob : ℝ → Euc(d) → ℝ} {f c p : ℝ → Euc(d) → ℝ}
    {v : ℝ → Euc(d) → Euc(d)} {I_t : Set ℝ} {Ω : Set Euc(d)} : IsMixedCoupledSystemOn mob f c p v
    I_t Ω ↔ (∀ t ∈ I_t, IsMixedDarcyFlowOn mob (f t) (c t) (p t) (v t) Ω) ∧
    IsConservativeTransportOn v c I_t Ω := Iff.rfl
/-- Domain monotonicity for `IsMixedCoupledSystemOn`. -/
theorem IsMixedCoupledSystemOn.mono {mob : ℝ → Euc(d) → ℝ} {f c p : ℝ → Euc(d) → ℝ} {v : ℝ → Euc(d)
    → Euc(d)} {I₁ I₂ : Set ℝ} {Ω₁ Ω₂ : Set Euc(d)} (h : IsMixedCoupledSystemOn mob f c p v I₂ Ω₂)
    (hI : I₁ ⊆ I₂) (hΩ : Ω₁ ⊆ Ω₂) : IsMixedCoupledSystemOn mob f c p v I₁ Ω₁ := ⟨fun t ht ↦ (h.1 t
    (hI ht)).mono hΩ, h.2.mono hI hΩ⟩
/-- Pointwise constitutive equivalence between vanishing `mixedMomentumResidual` and
`darcyVelocity` when $\lambda(c(x), x) \neq 0$. -/
theorem mixedMomentumResidual_eq_zero_iff_eq_darcyVelocity {mob : ℝ → Euc(d) → ℝ} {c p : Euc(d) →
    ℝ} {v : Euc(d) → Euc(d)} {x : Euc(d)} (hmob : mob (c x) x ≠ 0) : mixedMomentumResidual mob c p
    v x = 0 ↔ v x = darcyVelocity mob c p x := by
  rw [mixedMomentumResidual_def, darcyVelocity_def]
  constructor
  · intro h
    have h1 : (mob (c x) x)⁻¹ • v x = -(gradient p x - c x • gVec d) := eq_neg_of_add_eq_zero_left
      (by simpa [add_sub_assoc] using h)
    calc v x = mob (c x) x • ((mob (c x) x)⁻¹ • v x) := by
            rw [smul_smul, mul_inv_cancel₀ hmob, one_smul]
      _ = -(mob (c x) x • (gradient p x - c x • gVec d)) := by rw [h1, smul_neg]
  · intro hv; rw [hv, smul_neg, smul_smul, inv_mul_cancel₀ hmob, one_smul]; abel
/-- **Exact mixed–primal Darcy equivalence on open domains.** -/
theorem isMixedDarcyFlowOn_iff_isPrimalDarcyFlowOn {mob : ℝ → Euc(d) → ℝ} {f c p : Euc(d) → ℝ} {v :
    Euc(d) → Euc(d)} {Ω : Set Euc(d)} (hΩ : IsOpen Ω) (hmob : ∀ x ∈ Ω, mob (c x) x ≠ 0) :
    IsMixedDarcyFlowOn mob f c p v Ω ↔ IsPrimalDarcyFlowOn mob f c p Ω ∧ ∀ x ∈ Ω, v x =
    darcyVelocity mob c p x := by
  rw [isMixedDarcyFlowOn_iff, isPrimalDarcyFlowOn_iff]
  constructor
  · intro h
    have hv_eq : ∀ x ∈ Ω, v x = darcyVelocity mob c p x := fun x hx ↦ by
      obtain ⟨_, _, hmx, heq⟩ := h x hx
      rw [mixedFlowOperator_def, mixedFlowRHS_def, Prod.mk.injEq] at heq
      exact (mixedMomentumResidual_eq_zero_iff_eq_darcyVelocity hmx).mp heq.1
    refine ⟨fun x hx ↦ ?_, hv_eq⟩
    obtain ⟨hp, hv, _, heq⟩ := h x hx
    rw [mixedFlowOperator_def, mixedFlowRHS_def, Prod.mk.injEq] at heq
    have hev : v =ᶠ[𝓝 x] darcyVelocity mob c p := Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) fun y
      hy ↦ hv_eq y hy
    have hdiv_eq : pDiv (darcyVelocity mob c p) x =
        pDiv v x := by
      simp only [TauCeti.PDE.pointwiseDiv_apply, hev.symm.fderiv_eq]
    exact ⟨hp, hv.congr_of_eventuallyEq hev.symm, hdiv_eq.trans heq.2⟩
  · rintro ⟨hprimal, hv_eq⟩ x hx
    obtain ⟨hp, hdarcy_diff, hdiv⟩ := hprimal x hx; have hmx := hmob x hx
    have hev : v =ᶠ[𝓝 x] darcyVelocity mob c p := Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) fun y
      hy ↦ hv_eq y hy
    have hdiv_v : pDiv v x = f x := by
      simpa only [TauCeti.PDE.pointwiseDiv_apply, hev.fderiv_eq] using hdiv
    have hmom : mixedMomentumResidual mob c p v x = 0 :=
      (mixedMomentumResidual_eq_zero_iff_eq_darcyVelocity hmx).mpr (hv_eq x hx)
    refine ⟨hp, hdarcy_diff.congr_of_eventuallyEq hev, hmx, ?_⟩
    rw [mixedFlowOperator_def, mixedFlowRHS_def, hmom, hdiv_v]
/-- **Exact mixed–primal coupled Darcy–transport equivalence on open domains.** -/
theorem isMixedCoupledSystemOn_iff_isFineScaleCoupledSystemOn {mob : ℝ → Euc(d) → ℝ} {f c p : ℝ →
    Euc(d) → ℝ} {v : ℝ → Euc(d) → Euc(d)} {I_t : Set ℝ} {Ω : Set Euc(d)} (hΩ : IsOpen Ω) (hmob : ∀
    t ∈ I_t, ∀ x ∈ Ω, mob (c t x) x ≠ 0) : IsMixedCoupledSystemOn mob f c p v I_t Ω ↔
    IsFineScaleCoupledSystemOn mob f c p I_t Ω ∧ ∀ t ∈ I_t, ∀ x ∈ Ω, v t x = darcyVelocity mob (c
    t) (p t) x := by
  rw [isMixedCoupledSystemOn_iff, isFineScaleCoupledSystemOn_iff]
  constructor
  · rintro ⟨hmix, hcons⟩
    have hflow : (∀ t ∈ I_t, IsPrimalDarcyFlowOn mob (f t) (c t) (p t) Ω) ∧ ∀ t ∈ I_t, ∀ x ∈ Ω, v t
      x = darcyVelocity mob (c t) (p t) x := ⟨fun t ht ↦
      ((isMixedDarcyFlowOn_iff_isPrimalDarcyFlowOn hΩ (hmob t ht)).mp (hmix t ht)).1, fun t ht ↦
      ((isMixedDarcyFlowOn_iff_isPrimalDarcyFlowOn hΩ (hmob t ht)).mp (hmix t ht)).2⟩
    refine ⟨⟨hflow.1, fun t ht x hx ↦ ?_⟩, hflow.2⟩
    obtain ⟨hct, hcv, hpde⟩ := hcons t ht x hx
    have hev : (fun y ↦ c t y • v t y) =ᶠ[𝓝 x] fun y ↦ c t y • darcyVelocity mob (c t) (p t) y :=
      Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) fun y hy ↦ by rw [hflow.2 t ht y hy]
    have hdiv_eq : pDiv (fun y ↦ c t y • darcyVelocity mob (c t) (p t) y) x =
        pDiv (fun y ↦ c t y • v t y) x := by
      simp only [TauCeti.PDE.pointwiseDiv_apply, hev.symm.fderiv_eq]
    exact ⟨hct, hcv.congr_of_eventuallyEq hev.symm, by rw [hdiv_eq, hpde]⟩
  · rintro ⟨⟨hprimal, hcons⟩, hv_eq⟩
    refine ⟨fun t ht ↦ (isMixedDarcyFlowOn_iff_isPrimalDarcyFlowOn hΩ (hmob t ht)).mpr ⟨hprimal t
      ht, hv_eq t ht⟩, fun t ht x hx ↦ ?_⟩
    obtain ⟨hct, hcv, hpde⟩ := hcons t ht x hx
    have hev : (fun y ↦ c t y • v t y) =ᶠ[𝓝 x] fun y ↦ c t y • darcyVelocity mob (c t) (p t) y :=
      Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) fun y hy ↦ by rw [hv_eq t ht y hy]
    have hdiv_eq : pDiv (fun y ↦ c t y • v t y) x =
        pDiv (fun y ↦ c t y • darcyVelocity mob (c t) (p t) y) x := by
      simp only [TauCeti.PDE.pointwiseDiv_apply, hev.fderiv_eq]
    exact ⟨hct, hcv.congr_of_eventuallyEq hev, by rw [hdiv_eq, hpde]⟩
/-- **Global mixed–primal coupled 2D traveling gravity-fingering witness.** -/
theorem isMixedCoupledSystemOn_planarTravelingFinger : IsMixedCoupledSystemOn (fun _ _ ↦ (1 : ℝ))
    (fun _ _ ↦ (0 : ℝ)) planarTravelingFingerConc planarTransversePressure (fun t ↦ darcyVelocity
    (fun _ _ ↦ (1 : ℝ)) (planarTravelingFingerConc t) (planarTransversePressure t)) Set.univ
    Set.univ := by
  rw [isMixedCoupledSystemOn_iff_isFineScaleCoupledSystemOn isOpen_univ (fun _ _ _ _ ↦
    one_ne_zero)]
  exact ⟨isFineScaleCoupledSystemOn_planarTravelingFinger, fun _ _ _ _ ↦ rfl⟩
end MixedFineScaleFlow

/-! ### Mixed multicontinuum expansions and trial/test vector states -/
section MixedExpansions
variable {d N_p N_c : ℕ} (φV : Fin N_p → Fin d → Euc(d) → Euc(d)) (φVP : Fin N_p → Euc(d) → Euc(d))
  (φVPGrad : Fin N_p → Fin d → Euc(d) → Euc(d)) (φVC : Fin N_c → Euc(d) → Euc(d)) (φPV : Fin N_p →
  Fin d → Euc(d) → ℝ) (φP : Fin N_p → Euc(d) → ℝ) (φPGrad : Fin N_p → Fin d → Euc(d) → ℝ) (φPC φC :
  Fin N_c → Euc(d) → ℝ)
/-- Full mixed multicontinuum pressure expansion. -/
def mixedPressureExpansionFull (V : Fin N_p → Euc(d) → Euc(d)) (P : Fin N_p → Euc(d) → ℝ) (C : Fin
    N_c → Euc(d) → ℝ) (x : Euc(d)) : ℝ := (∑ i, ∑ s, φPV i s x * V i x s) + (∑ i, φP i x * P i x) +
    (∑ i, ∑ m, φPGrad i m x * cPart (P i) m x) + (∑ i, φPC i x * C i x)
@[simp, grind =] theorem mixedPressureExpansionFull_apply (V : Fin N_p → Euc(d) → Euc(d)) (P : Fin
    N_p → Euc(d) → ℝ) (C : Fin N_c → Euc(d) → ℝ) (x : Euc(d)) : mixedPressureExpansionFull φPV φP
    φPGrad φPC V P C x = (∑ i, ∑ s, φPV i s x * V i x s) + (∑ i, φP i x * P i x) + (∑ i, ∑ m,
    φPGrad i m x * cPart (P i) m x) + (∑ i, φPC i x * C i x) := rfl
alias mixedPressureExpansionFull_def := mixedPressureExpansionFull_apply
/-- Reduced mixed multicontinuum pressure expansion (omitting $\phi_i^{pc} C_i$ as in $M$). -/
def mixedPressureExpansionReduced (V : Fin N_p → Euc(d) → Euc(d)) (P : Fin N_p → Euc(d) → ℝ) (x :
    Euc(d)) : ℝ := (∑ i, ∑ s, φPV i s x * V i x s) + (∑ i, φP i x * P i x) + (∑ i, ∑ m, φPGrad i m
    x * cPart (P i) m x)
@[simp, grind =] theorem mixedPressureExpansionReduced_apply (V : Fin N_p → Euc(d) → Euc(d)) (P :
    Fin N_p → Euc(d) → ℝ) (x : Euc(d)) : mixedPressureExpansionReduced φPV φP φPGrad V P x = (∑ i,
    ∑ s, φPV i s x * V i x s) + (∑ i, φP i x * P i x) + (∑ i, ∑ m, φPGrad i m x * cPart (P i) m x)
    := rfl
alias mixedPressureExpansionReduced_def := mixedPressureExpansionReduced_apply
/-- Setting $\phi^{pc} = 0$ reduces `mixedPressureExpansionFull` to
`mixedPressureExpansionReduced`. -/
theorem mixedPressureExpansionFull_zero_phiPC (V : Fin N_p → Euc(d) → Euc(d)) (P : Fin N_p → Euc(d)
    → ℝ) (C : Fin N_c → Euc(d) → ℝ) (x : Euc(d)) : mixedPressureExpansionFull φPV φP φPGrad 0 V P C
    x = mixedPressureExpansionReduced φPV φP φPGrad V P x := by simp
/-- Setting $V = 0$ in `mixedPressureExpansionReduced` recovers `multicontinuumExpansion`. -/
theorem mixedPressureExpansionReduced_zero_vel (P : Fin N_p → Euc(d) → ℝ) (x : Euc(d)) :
    mixedPressureExpansionReduced φPV φP φPGrad 0 P x = multicontinuumExpansion φP φPGrad P x := by
    simp
/-- Mixed multicontinuum velocity expansion. -/
def mixedVelocityExpansion (V : Fin N_p → Euc(d) → Euc(d)) (P : Fin N_p → Euc(d) → ℝ) (C : Fin N_c
    → Euc(d) → ℝ) (x : Euc(d)) : Euc(d) := (∑ i, ∑ s, V i x s • φV i s x) + (∑ i, P i x • φVP i x)
    + (∑ i, ∑ m, cPart (P i) m x • φVPGrad i m x) + (∑ i, C i x • φVC i x)
@[simp, grind =] theorem mixedVelocityExpansion_apply (V : Fin N_p → Euc(d) → Euc(d)) (P : Fin N_p
    → Euc(d) → ℝ) (C : Fin N_c → Euc(d) → ℝ) (x : Euc(d)) : mixedVelocityExpansion φV φVP φVPGrad
    φVC V P C x = (∑ i, ∑ s, V i x s • φV i s x) + (∑ i, P i x • φVP i x) + (∑ i, ∑ m, cPart (P i)
    m x • φVPGrad i m x) + (∑ i, C i x • φVC i x) := rfl
alias mixedVelocityExpansion_def := mixedVelocityExpansion_apply
/-- Mixed multicontinuum trial vector state $M(x) = (v_{\mathrm{exp}}, p_{\mathrm{exp}}, \sum_i
\phi_i^c C_i)$. -/
def mixedTrialState (V : Fin N_p → Euc(d) → Euc(d)) (P : Fin N_p → Euc(d) → ℝ) (C : Fin N_c →
    Euc(d) → ℝ) (x : Euc(d)) : Euc(d) × ℝ × ℝ := (mixedVelocityExpansion φV φVP φVPGrad φVC V P C
    x, mixedPressureExpansionReduced φPV φP φPGrad V P x, ∑ i, φC i x * C i x)
@[simp, grind =] theorem mixedTrialState_apply (V : Fin N_p → Euc(d) → Euc(d)) (P : Fin N_p →
    Euc(d) → ℝ) (C : Fin N_c → Euc(d) → ℝ) (x : Euc(d)) : mixedTrialState φV φVP φVPGrad φVC φPV φP
    φPGrad φC V P C x = (mixedVelocityExpansion φV φVP φVPGrad φVC V P C x,
    mixedPressureExpansionReduced φPV φP φPGrad V P x, ∑ i, φC i x * C i x) := rfl
alias mixedTrialState_def := mixedTrialState_apply
/-- Mixed multicontinuum velocity test vector state $S_v(x)$. -/
def mixedVelTestState (W : Fin N_p → Euc(d) → Euc(d)) (x : Euc(d)) : Euc(d) × ℝ := (∑ j, ∑ t, W j x
    t • φV j t x, ∑ j, ∑ t, φPV j t x * W j x t)
@[simp, grind =] theorem mixedVelTestState_apply (W : Fin N_p → Euc(d) → Euc(d)) (x : Euc(d)) :
    mixedVelTestState φV φPV W x = (∑ j, ∑ t, W j x t • φV j t x, ∑ j, ∑ t, φPV j t x * W j x t) :=
    rfl
alias mixedVelTestState_def := mixedVelTestState_apply
/-- Mixed multicontinuum pressure test vector state $S_p(x)$. -/
def mixedPressTestState (Q : Fin N_p → Euc(d) → ℝ) (x : Euc(d)) : Euc(d) × ℝ := ((∑ j, Q j x • φVP
    j x) + ∑ j, ∑ n, cPart (Q j) n x • φVPGrad j n x, (∑ j, φP j x * Q j x) + ∑ j, ∑ n, φPGrad j n
    x * cPart (Q j) n x)
@[simp, grind =] theorem mixedPressTestState_apply (Q : Fin N_p → Euc(d) → ℝ) (x : Euc(d)) :
    mixedPressTestState φVP φVPGrad φP φPGrad Q x = ((∑ j, Q j x • φVP j x) + ∑ j, ∑ n, cPart (Q j)
    n x • φVPGrad j n x, (∑ j, φP j x * Q j x) + ∑ j, ∑ n, φPGrad j n x * cPart (Q j) n x) := rfl
alias mixedPressTestState_def := mixedPressTestState_apply
/-- The second component of `mixedPressTestState` equals `multicontinuumExpansion φP φPGrad Q`. -/
theorem mixedPressTestState_snd_eq_multicontinuumExpansion (Q : Fin N_p → Euc(d) → ℝ) (x : Euc(d))
    : (mixedPressTestState φVP φVPGrad φP φPGrad Q x).2 = multicontinuumExpansion φP φPGrad Q x :=
    by simp
/-- Pointwise additivity of `mixedVelocityExpansion` when each $P_i$ is differentiable at $x$. -/
theorem mixedVelocityExpansion_add (V₁ V₂ : Fin N_p → Euc(d) → Euc(d)) (P₁ P₂ : Fin N_p → Euc(d) →
    ℝ) (C₁ C₂ : Fin N_c → Euc(d) → ℝ) {x : Euc(d)} (hP₁ : ∀ i, DifferentiableAt ℝ (P₁ i) x) (hP₂ :
    ∀ i, DifferentiableAt ℝ (P₂ i) x) : mixedVelocityExpansion φV φVP φVPGrad φVC (V₁ + V₂) (P₁ +
    P₂) (C₁ + C₂) x = mixedVelocityExpansion φV φVP φVPGrad φVC V₁ P₁ C₁ x + mixedVelocityExpansion
    φV φVP φVPGrad φVC V₂ P₂ C₂ x := by
  have hpart : ∀ i m, cPart (P₁ i + P₂ i) m x = cPart (P₁ i) m x + cPart (P₂ i) m x := fun i m ↦
    TauCeti.PDE.coordPartial_add (hP₁ i) (hP₂ i) m
  simp only [mixedVelocityExpansion_def, Pi.add_apply, PiLp.add_apply, hpart, add_smul,
    Finset.sum_add_distrib]
  abel
/-- Pointwise homogeneity of `mixedVelocityExpansion` under constant scaling. -/
theorem mixedVelocityExpansion_smul (a : ℝ) (V : Fin N_p → Euc(d) → Euc(d)) (P : Fin N_p → Euc(d) →
    ℝ) (C : Fin N_c → Euc(d) → ℝ) (x : Euc(d)) : mixedVelocityExpansion φV φVP φVPGrad φVC (a • V)
    (a • P) (a • C) x = a • mixedVelocityExpansion φV φVP φVPGrad φVC V P C x := by
  have hpart : ∀ i m, cPart ((a • P) i) m x = a * cPart (P i) m x := fun i m ↦
    TauCeti.PDE.coordPartial_const_mul a (P i) m x
  have hsum_v : (∑ i : Fin N_p, ∑ s : Fin d, ((a • V) i x) s • φV i s x) =
      a • ∑ i : Fin N_p, ∑ s : Fin d, V i x s • φV i s x := by
    simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
  have hsum_p : (∑ i : Fin N_p, (a • P) i x • φVP i x) = a • ∑ i : Fin N_p, P i x • φVP i x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
  have hsum_pg : (∑ i : Fin N_p, ∑ m : Fin d, cPart ((a • P) i) m x • φVPGrad i m x) =
      a • ∑ i : Fin N_p, ∑ m : Fin d, cPart (P i) m x • φVPGrad i m x := by
    simp only [hpart, mul_smul, ← Finset.smul_sum]
  have hsum_c : (∑ i : Fin N_c, (a • C) i x • φVC i x) = a • ∑ i : Fin N_c, C i x • φVC i x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
  simp only [mixedVelocityExpansion_def, hsum_v, hsum_p, hsum_pg, hsum_c, ← smul_add]
end MixedExpansions

/-! ### Mixed RVE cell problems and smooth 2D harmonic witnesses -/
section MixedCellProblems
variable {d L N : ℕ}
/-- Weak $H(\mathrm{div}) \times H^1_{\mathrm{loc}}$ mixed RVE velocity-basis cell problem for
$(\phi_{is}^v, \phi_{is}^{pv})$ on $R_\omega$ (`paper6.tex`, eq. `\eqref{eq:constraint19}`). -/
def IsMixedVelCellSolutionOn (I : Fin N → Set ℝ) (R_ω : Set Euc(d)) (c : Euc(d) → ℝ)
    (mob : ℝ → Euc(d) → ℝ) (φV : Euc(d) → Euc(d)) (φPV : Euc(d) → ℝ)
    (i : Fin N) (s : Fin d) : Prop :=
  (TauCeti.HasWeakFDerivOn volume ⟨interior R_ω, isOpen_interior⟩ φPV (fderiv ℝ φPV) ∧
    LocallyIntegrableOn φV (interior R_ω) volume ∧
    (∀ᵐ x ∂volume, x ∈ R_ω →
      DifferentiableAt ℝ φPV x ∧ mob (c x) x ≠ 0 ∧
        (mob (c x) x)⁻¹ • φV x + gradient φPV x = 0) ∧
    ∀ q : 𝓓(⟨interior R_ω, isOpen_interior⟩, ℝ),
      ∫ x in interior R_ω, ⟪φV x, gradient (q : Euc(d) → ℝ) x⟫_ℝ = 0) ∧
    (∀ j k, (∫ x in R_ω, φV x k * cInd I j (c x)) =
      (if i = j then 1 else 0) * (if s = k then 1 else 0) * cVol I R_ω c j) ∧
    ∀ j, (∫ x in R_ω, φPV x * cInd I j (c x)) = 0

/-- Definitional formula for `IsMixedVelCellSolutionOn`. -/
theorem isMixedVelCellSolutionOn_def (I : Fin N → Set ℝ) (R_ω : Set Euc(d)) (c : Euc(d) → ℝ)
    (mob : ℝ → Euc(d) → ℝ) (φV : Euc(d) → Euc(d)) (φPV : Euc(d) → ℝ) (i : Fin N) (s : Fin d) :
    IsMixedVelCellSolutionOn I R_ω c mob φV φPV i s =
      ((TauCeti.HasWeakFDerivOn volume ⟨interior R_ω, isOpen_interior⟩ φPV (fderiv ℝ φPV) ∧
        LocallyIntegrableOn φV (interior R_ω) volume ∧
        (∀ᵐ x ∂volume, x ∈ R_ω →
          DifferentiableAt ℝ φPV x ∧ mob (c x) x ≠ 0 ∧
            (mob (c x) x)⁻¹ • φV x + gradient φPV x = 0) ∧
        ∀ q : 𝓓(⟨interior R_ω, isOpen_interior⟩, ℝ),
          ∫ x in interior R_ω, ⟪φV x, gradient (q : Euc(d) → ℝ) x⟫_ℝ = 0) ∧
        (∀ j k, (∫ x in R_ω, φV x k * cInd I j (c x)) =
          (if i = j then 1 else 0) * (if s = k then 1 else 0) * cVol I R_ω c j) ∧
        ∀ j, (∫ x in R_ω, φPV x * cInd I j (c x)) = 0) := rfl

/-- Unfolding characterization of `IsMixedVelCellSolutionOn`. -/
@[simp, grind =] theorem isMixedVelCellSolutionOn_iff {I : Fin N → Set ℝ} {R_ω : Set Euc(d)}
    {c : Euc(d) → ℝ} {mob : ℝ → Euc(d) → ℝ} {φV : Euc(d) → Euc(d)} {φPV : Euc(d) → ℝ}
    {i : Fin N} {s : Fin d} :
    IsMixedVelCellSolutionOn I R_ω c mob φV φPV i s ↔
      (TauCeti.HasWeakFDerivOn volume ⟨interior R_ω, isOpen_interior⟩ φPV (fderiv ℝ φPV) ∧
        LocallyIntegrableOn φV (interior R_ω) volume ∧
        (∀ᵐ x ∂volume, x ∈ R_ω →
          DifferentiableAt ℝ φPV x ∧ mob (c x) x ≠ 0 ∧
            (mob (c x) x)⁻¹ • φV x + gradient φPV x = 0) ∧
        ∀ q : 𝓓(⟨interior R_ω, isOpen_interior⟩, ℝ),
          ∫ x in interior R_ω, ⟪φV x, gradient (q : Euc(d) → ℝ) x⟫_ℝ = 0) ∧
        (∀ j k, (∫ x in R_ω, φV x k * cInd I j (c x)) =
          (if i = j then 1 else 0) * (if s = k then 1 else 0) * cVol I R_ω c j) ∧
        ∀ j, (∫ x in R_ω, φPV x * cInd I j (c x)) = 0 := Iff.rfl

/-- Weak $H(\mathrm{div}) \times H^1_{\mathrm{loc}}$ mixed RVE pressure-average cell problem for
$(\phi_i^{vp}, \phi_i^p)$ on $R_\omega$ (`paper6.tex`, eq. `\eqref{eq:constraint20}`). -/
def IsMixedPressAvgCellSolutionOn (I : Fin N → Set ℝ) (R_ω : Set Euc(d)) (c : Euc(d) → ℝ)
    (mob : ℝ → Euc(d) → ℝ) (φVP : Euc(d) → Euc(d)) (φP : Euc(d) → ℝ) (i : Fin N) : Prop :=
  (TauCeti.HasWeakFDerivOn volume ⟨interior R_ω, isOpen_interior⟩ φP (fderiv ℝ φP) ∧
    LocallyIntegrableOn φVP (interior R_ω) volume ∧
    (∀ᵐ x ∂volume, x ∈ R_ω →
      DifferentiableAt ℝ φP x ∧ mob (c x) x ≠ 0 ∧
        (mob (c x) x)⁻¹ • φVP x + gradient φP x = 0) ∧
    ∀ q : 𝓓(⟨interior R_ω, isOpen_interior⟩, ℝ),
      ∫ x in interior R_ω, ⟪φVP x, gradient (q : Euc(d) → ℝ) x⟫_ℝ = 0) ∧
    (∀ j k, (∫ x in R_ω, φVP x k * cInd I j (c x)) = 0) ∧
    ∀ j, (∫ x in R_ω, φP x * cInd I j (c x)) = (if i = j then 1 else 0) * cVol I R_ω c j

/-- Definitional formula for `IsMixedPressAvgCellSolutionOn`. -/
theorem isMixedPressAvgCellSolutionOn_def (I : Fin N → Set ℝ) (R_ω : Set Euc(d)) (c : Euc(d) → ℝ)
    (mob : ℝ → Euc(d) → ℝ) (φVP : Euc(d) → Euc(d)) (φP : Euc(d) → ℝ) (i : Fin N) :
    IsMixedPressAvgCellSolutionOn I R_ω c mob φVP φP i =
      ((TauCeti.HasWeakFDerivOn volume ⟨interior R_ω, isOpen_interior⟩ φP (fderiv ℝ φP) ∧
        LocallyIntegrableOn φVP (interior R_ω) volume ∧
        (∀ᵐ x ∂volume, x ∈ R_ω →
          DifferentiableAt ℝ φP x ∧ mob (c x) x ≠ 0 ∧
            (mob (c x) x)⁻¹ • φVP x + gradient φP x = 0) ∧
        ∀ q : 𝓓(⟨interior R_ω, isOpen_interior⟩, ℝ),
          ∫ x in interior R_ω, ⟪φVP x, gradient (q : Euc(d) → ℝ) x⟫_ℝ = 0) ∧
        (∀ j k, (∫ x in R_ω, φVP x k * cInd I j (c x)) = 0) ∧
        ∀ j, (∫ x in R_ω, φP x * cInd I j (c x)) =
          (if i = j then 1 else 0) * cVol I R_ω c j) := rfl

/-- Unfolding characterization of `IsMixedPressAvgCellSolutionOn`. -/
@[simp, grind =] theorem isMixedPressAvgCellSolutionOn_iff {I : Fin N → Set ℝ} {R_ω : Set Euc(d)}
    {c : Euc(d) → ℝ} {mob : ℝ → Euc(d) → ℝ} {φVP : Euc(d) → Euc(d)} {φP : Euc(d) → ℝ}
    {i : Fin N} :
    IsMixedPressAvgCellSolutionOn I R_ω c mob φVP φP i ↔
      (TauCeti.HasWeakFDerivOn volume ⟨interior R_ω, isOpen_interior⟩ φP (fderiv ℝ φP) ∧
        LocallyIntegrableOn φVP (interior R_ω) volume ∧
        (∀ᵐ x ∂volume, x ∈ R_ω →
          DifferentiableAt ℝ φP x ∧ mob (c x) x ≠ 0 ∧
            (mob (c x) x)⁻¹ • φVP x + gradient φP x = 0) ∧
        ∀ q : 𝓓(⟨interior R_ω, isOpen_interior⟩, ℝ),
          ∫ x in interior R_ω, ⟪φVP x, gradient (q : Euc(d) → ℝ) x⟫_ℝ = 0) ∧
        (∀ j k, (∫ x in R_ω, φVP x k * cInd I j (c x)) = 0) ∧
        ∀ j, (∫ x in R_ω, φP x * cInd I j (c x)) =
          (if i = j then 1 else 0) * cVol I R_ω c j := Iff.rfl

/-- Weak $H(\mathrm{div}) \times H^1_{\mathrm{loc}}$ mixed RVE pressure-gradient cell problem for
$(\phi_i^{vp,m}, \phi_i^{p,m})$ on $R_\omega$ with reference point $\tilde{x}$ (`paper6.tex`,
lines 531–532). -/
def IsMixedPressGradCellSolutionOn (I : Fin N → Set ℝ) (R_ω : Set Euc(d)) (c : Euc(d) → ℝ)
    (mob : ℝ → Euc(d) → ℝ) (φVPGrad : Euc(d) → Euc(d)) (φPGrad : Euc(d) → ℝ)
    (x_tilde : Fin d → ℝ) (i : Fin N) (m : Fin d) : Prop :=
  (TauCeti.HasWeakFDerivOn volume ⟨interior R_ω, isOpen_interior⟩ φPGrad (fderiv ℝ φPGrad) ∧
    LocallyIntegrableOn φVPGrad (interior R_ω) volume ∧
    (∀ᵐ x ∂volume, x ∈ R_ω →
      DifferentiableAt ℝ φPGrad x ∧ mob (c x) x ≠ 0 ∧
        (mob (c x) x)⁻¹ • φVPGrad x + gradient φPGrad x = 0) ∧
    ∀ q : 𝓓(⟨interior R_ω, isOpen_interior⟩, ℝ),
      ∫ x in interior R_ω, ⟪φVPGrad x, gradient (q : Euc(d) → ℝ) x⟫_ℝ = 0) ∧
    (∀ j k, (∫ x in R_ω, φVPGrad x k * cInd I j (c x)) = 0) ∧
    ∀ j, (∫ x in R_ω, φPGrad x * cInd I j (c x)) =
      (if i = j then 1 else 0) * ∫ x in R_ω, (x m - x_tilde m) * cInd I j (c x)

/-- Definitional formula for `IsMixedPressGradCellSolutionOn`. -/
theorem isMixedPressGradCellSolutionOn_def (I : Fin N → Set ℝ) (R_ω : Set Euc(d)) (c : Euc(d) → ℝ)
    (mob : ℝ → Euc(d) → ℝ) (φVPGrad : Euc(d) → Euc(d)) (φPGrad : Euc(d) → ℝ)
    (x_tilde : Fin d → ℝ) (i : Fin N) (m : Fin d) :
    IsMixedPressGradCellSolutionOn I R_ω c mob φVPGrad φPGrad x_tilde i m =
      ((TauCeti.HasWeakFDerivOn volume ⟨interior R_ω, isOpen_interior⟩ φPGrad (fderiv ℝ φPGrad) ∧
        LocallyIntegrableOn φVPGrad (interior R_ω) volume ∧
        (∀ᵐ x ∂volume, x ∈ R_ω →
          DifferentiableAt ℝ φPGrad x ∧ mob (c x) x ≠ 0 ∧
            (mob (c x) x)⁻¹ • φVPGrad x + gradient φPGrad x = 0) ∧
        ∀ q : 𝓓(⟨interior R_ω, isOpen_interior⟩, ℝ),
          ∫ x in interior R_ω, ⟪φVPGrad x, gradient (q : Euc(d) → ℝ) x⟫_ℝ = 0) ∧
        (∀ j k, (∫ x in R_ω, φVPGrad x k * cInd I j (c x)) = 0) ∧
        ∀ j, (∫ x in R_ω, φPGrad x * cInd I j (c x)) =
          (if i = j then 1 else 0) * ∫ x in R_ω, (x m - x_tilde m) * cInd I j (c x)) := rfl

/-- Unfolding characterization of `IsMixedPressGradCellSolutionOn`. -/
@[simp, grind =] theorem isMixedPressGradCellSolutionOn_iff {I : Fin N → Set ℝ} {R_ω : Set Euc(d)}
    {c : Euc(d) → ℝ} {mob : ℝ → Euc(d) → ℝ} {φVPGrad : Euc(d) → Euc(d)} {φPGrad : Euc(d) → ℝ}
    {x_tilde : Fin d → ℝ} {i : Fin N} {m : Fin d} :
    IsMixedPressGradCellSolutionOn I R_ω c mob φVPGrad φPGrad x_tilde i m ↔
      (TauCeti.HasWeakFDerivOn volume ⟨interior R_ω, isOpen_interior⟩ φPGrad (fderiv ℝ φPGrad) ∧
        LocallyIntegrableOn φVPGrad (interior R_ω) volume ∧
        (∀ᵐ x ∂volume, x ∈ R_ω →
          DifferentiableAt ℝ φPGrad x ∧ mob (c x) x ≠ 0 ∧
            (mob (c x) x)⁻¹ • φVPGrad x + gradient φPGrad x = 0) ∧
        ∀ q : 𝓓(⟨interior R_ω, isOpen_interior⟩, ℝ),
          ∫ x in interior R_ω, ⟪φVPGrad x, gradient (q : Euc(d) → ℝ) x⟫_ℝ = 0) ∧
        (∀ j k, (∫ x in R_ω, φVPGrad x k * cInd I j (c x)) = 0) ∧
        ∀ j, (∫ x in R_ω, φPGrad x * cInd I j (c x)) =
          (if i = j then 1 else 0) * ∫ x in R_ω, (x m - x_tilde m) * cInd I j (c x) := Iff.rfl

/-- Weak $H(\mathrm{div}) \times H^1_{\mathrm{loc}}$ mixed RVE concentration-driven cell problem
for $(\phi_i^{vc}, \phi_i^{pc}, \phi_i^c)$ on oversampled region $R_\omega^+ = \bigcup_l R_\omega^l$
with natural no-flow boundary conditions (`paper6.tex`, lines 533–542,
eq. `\eqref{eq:constraint22}`). -/
def IsMixedConcCellSolutionOn [NeZero d] (I : Fin N → Set ℝ) (R_layer : Fin L → Set Euc(d))
    (R_plus : Set Euc(d)) (c : Euc(d) → ℝ) (mob : ℝ → Euc(d) → ℝ) (v : Euc(d) → Euc(d))
    (Xi_test : Set (Euc(d) → ℝ)) (φVC : Euc(d) → Euc(d)) (φPC φC : Euc(d) → ℝ)
    (β : Fin N → Fin L → ℝ) (i : Fin N) : Prop :=
  (TauCeti.HasWeakFDerivOn volume ⟨interior R_plus, isOpen_interior⟩ φPC (fderiv ℝ φPC) ∧
    IntegrableOn φVC R_plus volume ∧
    (∀ᵐ x ∂volume, x ∈ R_plus →
      DifferentiableAt ℝ φPC x ∧ mob (c x) x ≠ 0 ∧
        (mob (c x) x)⁻¹ • φVC x + gradient φPC x - φC x • gVec d = 0) ∧
    ∀ q : Euc(d) → ℝ, ContDiff ℝ 1 q →
      ∫ x in R_plus, ⟪φVC x, gradient q x⟫_ℝ = 0) ∧
    (∀ ξ ∈ Xi_test,
      (∫ x in R_plus, φC x * ⟪v x, gradient ξ x⟫_ℝ) -
        ∑ j : Fin N, ∑ l : Fin L,
          (β j l / cVol I (R_layer l) c j) *
            (∫ x in R_layer l, ξ x * cInd I j (c x)) = 0) ∧
    ∀ j l, (∫ x in R_layer l, φC x * cInd I j (c x)) =
      (if i = j then 1 else 0) * cVol I (R_layer l) c j

/-- Definitional formula for `IsMixedConcCellSolutionOn`. -/
theorem isMixedConcCellSolutionOn_def [NeZero d] (I : Fin N → Set ℝ) (R_layer : Fin L → Set Euc(d))
    (R_plus : Set Euc(d)) (c : Euc(d) → ℝ) (mob : ℝ → Euc(d) → ℝ) (v : Euc(d) → Euc(d))
    (Xi_test : Set (Euc(d) → ℝ)) (φVC : Euc(d) → Euc(d)) (φPC φC : Euc(d) → ℝ)
    (β : Fin N → Fin L → ℝ) (i : Fin N) :
    IsMixedConcCellSolutionOn I R_layer R_plus c mob v Xi_test φVC φPC φC β i =
      ((TauCeti.HasWeakFDerivOn volume ⟨interior R_plus, isOpen_interior⟩ φPC (fderiv ℝ φPC) ∧
        IntegrableOn φVC R_plus volume ∧
        (∀ᵐ x ∂volume, x ∈ R_plus →
          DifferentiableAt ℝ φPC x ∧ mob (c x) x ≠ 0 ∧
            (mob (c x) x)⁻¹ • φVC x + gradient φPC x - φC x • gVec d = 0) ∧
        ∀ q : Euc(d) → ℝ, ContDiff ℝ 1 q →
          ∫ x in R_plus, ⟪φVC x, gradient q x⟫_ℝ = 0) ∧
        (∀ ξ ∈ Xi_test,
          (∫ x in R_plus, φC x * ⟪v x, gradient ξ x⟫_ℝ) -
            ∑ j : Fin N, ∑ l : Fin L,
              (β j l / cVol I (R_layer l) c j) *
                (∫ x in R_layer l, ξ x * cInd I j (c x)) = 0) ∧
        ∀ j l, (∫ x in R_layer l, φC x * cInd I j (c x)) =
          (if i = j then 1 else 0) * cVol I (R_layer l) c j) := rfl

/-- Unfolding characterization of `IsMixedConcCellSolutionOn`. -/
@[simp, grind =] theorem isMixedConcCellSolutionOn_iff [NeZero d] {I : Fin N → Set ℝ}
    {R_layer : Fin L → Set Euc(d)} {R_plus : Set Euc(d)} {c : Euc(d) → ℝ}
    {mob : ℝ → Euc(d) → ℝ} {v : Euc(d) → Euc(d)} {Xi_test : Set (Euc(d) → ℝ)}
    {φVC : Euc(d) → Euc(d)} {φPC φC : Euc(d) → ℝ} {β : Fin N → Fin L → ℝ} {i : Fin N} :
    IsMixedConcCellSolutionOn I R_layer R_plus c mob v Xi_test φVC φPC φC β i ↔
      (TauCeti.HasWeakFDerivOn volume ⟨interior R_plus, isOpen_interior⟩ φPC (fderiv ℝ φPC) ∧
        IntegrableOn φVC R_plus volume ∧
        (∀ᵐ x ∂volume, x ∈ R_plus →
          DifferentiableAt ℝ φPC x ∧ mob (c x) x ≠ 0 ∧
            (mob (c x) x)⁻¹ • φVC x + gradient φPC x - φC x • gVec d = 0) ∧
        ∀ q : Euc(d) → ℝ, ContDiff ℝ 1 q →
          ∫ x in R_plus, ⟪φVC x, gradient q x⟫_ℝ = 0) ∧
        (∀ ξ ∈ Xi_test,
          (∫ x in R_plus, φC x * ⟪v x, gradient ξ x⟫_ℝ) -
            ∑ j : Fin N, ∑ l : Fin L,
              (β j l / cVol I (R_layer l) c j) *
                (∫ x in R_layer l, ξ x * cInd I j (c x)) = 0) ∧
        ∀ j l, (∫ x in R_layer l, φC x * cInd I j (c x)) =
          (if i = j then 1 else 0) * cVol I (R_layer l) c j := Iff.rfl
/-- **Velocity basis partition-of-unity sum constraint.** -/
theorem sum_mixedVelCell_integral_eq {I : Fin N → Set ℝ} {R_ω : Set Euc(d)} {c : Euc(d) → ℝ} {mob :
    ℝ → Euc(d) → ℝ} {φV : Fin N → Fin d → Euc(d) → Euc(d)} {φPV : Fin N → Fin d → Euc(d) → ℝ} (s :
    Fin d) (hsol : ∀ i, IsMixedVelCellSolutionOn I R_ω c mob (φV i s) (φPV i s) i s) (hint : ∀ i j
    k, IntegrableOn (fun x ↦ φV i s x k * cInd I j (c x)) R_ω) (j : Fin N) (k : Fin d) : (∫ x in
    R_ω, (∑ i : Fin N, φV i s x k) * cInd I j (c x)) = (if s = k then 1 else 0) * cVol I R_ω c j :=
    by
  have hsum_fn : (fun x ↦ (∑ i : Fin N, φV i s x k) * cInd I j (c x)) =
      fun x ↦ ∑ i : Fin N, φV i s x k * cInd I j (c x) := by
    ext x; rw [Finset.sum_mul]
  rw [hsum_fn, MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hint i j k]
  simp_rw [fun i ↦ (hsol i).2.1 j k]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj
/-- **Pressure basis partition-of-unity sum constraint.** -/
theorem sum_mixedPressAvgCell_integral_eq {I : Fin N → Set ℝ} {R_ω : Set Euc(d)} {c : Euc(d) → ℝ}
    {mob : ℝ → Euc(d) → ℝ} {φVP : Fin N → Euc(d) → Euc(d)} {φP : Fin N → Euc(d) → ℝ} (hsol : ∀ i,
    IsMixedPressAvgCellSolutionOn I R_ω c mob (φVP i) (φP i) i) (hint : ∀ i j, IntegrableOn (fun x
    ↦ φP i x * cInd I j (c x)) R_ω) (j : Fin N) : (∫ x in R_ω, (∑ i : Fin N, φP i x) * cInd I j (c
    x)) = cVol I R_ω c j := by
  have hsum_fn : (fun x ↦ (∑ i : Fin N, φP i x) * cInd I j (c x)) =
      fun x ↦ ∑ i : Fin N, φP i x * cInd I j (c x) := by
    ext x; rw [Finset.sum_mul]
  rw [hsum_fn, MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hint i j]
  simp_rw [fun i ↦ (hsol i).2.2 j]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj
/-- **Elimination of $\phi^{vp}$ into $-\lambda \nabla \phi^p$.** -/
theorem eq_neg_mob_smul_gradient_of_mixedConstitutive {mob : ℝ → Euc(d) → ℝ} {c : Euc(d) → ℝ} {φVP
    : Euc(d) → Euc(d)} {φP : Euc(d) → ℝ} {x : Euc(d)} (hmob : mob (c x) x ≠ 0) (hconst : (mob (c x)
    x)⁻¹ • φVP x + gradient φP x = 0) : φVP x = -(mob (c x) x • gradient φP x) := by
  have h1 : (mob (c x) x)⁻¹ • φVP x = -gradient φP x := eq_neg_of_add_eq_zero_left hconst
  calc φVP x = mob (c x) x • ((mob (c x) x)⁻¹ • φVP x) := by
          rw [smul_smul, mul_inv_cancel₀ hmob, one_smul]
    _ = -(mob (c x) x • gradient φP x) := by rw [h1, smul_neg]
/-- Weak elliptic reduction for `IsMixedPressAvgCellSolutionOn`: eliminates $\phi_i^{vp}$ into
$-\lambda(c, \cdot)\nabla \phi_i^p$ almost everywhere on $R_\omega$ and yields the weak elliptic
divergence-free equation $\int_{\mathrm{int}(R_\omega)} \lambda(c, x)\langle \nabla \phi_i^p,
\nabla q \rangle = 0$ for all $q \in \mathcal{D}(\mathrm{int}(R_\omega), \mathbb{R})$. -/
theorem IsMixedPressAvgCellSolutionOn.elliptic_reduction {I : Fin N → Set ℝ} {R_ω : Set Euc(d)}
    {c : Euc(d) → ℝ} {mob : ℝ → Euc(d) → ℝ} {φVP : Euc(d) → Euc(d)} {φP : Euc(d) → ℝ} {i : Fin N}
    (hsol : IsMixedPressAvgCellSolutionOn I R_ω c mob φVP φP i) :
    (∀ᵐ x ∂volume, x ∈ R_ω → φVP x = -(mob (c x) x • gradient φP x)) ∧
      ∀ q : 𝓓(⟨interior R_ω, isOpen_interior⟩, ℝ),
        ∫ x in interior R_ω,
          mob (c x) x * ⟪gradient φP x, gradient (q : Euc(d) → ℝ) x⟫_ℝ = 0 := by
  refine ⟨?_, fun q ↦ ?_⟩
  · filter_upwards [hsol.1.2.2.1] with x hx hmem
    exact eq_neg_mob_smul_gradient_of_mixedConstitutive (hx hmem).2.1 (hx hmem).2.2
  · have h0 := hsol.1.2.2.2 q
    have hcongr : (∫ x in interior R_ω,
        mob (c x) x * ⟪gradient φP x, gradient (q : Euc(d) → ℝ) x⟫_ℝ) =
        -∫ x in interior R_ω, ⟪φVP x, gradient (q : Euc(d) → ℝ) x⟫_ℝ := by
      rw [← MeasureTheory.integral_neg]
      refine MeasureTheory.setIntegral_congr_ae isOpen_interior.measurableSet ?_
      filter_upwards [hsol.1.2.2.1] with x hx hmem
      have hvp := eq_neg_mob_smul_gradient_of_mixedConstitutive (hx (interior_subset hmem)).2.1
        (hx (interior_subset hmem)).2.2
      rw [hvp, inner_neg_left, real_inner_smul_left, neg_neg]
    rw [hcongr, h0, neg_zero]

/-- Bridge from a $C^1$ pointwise divergence-free field $F$ on $R_\omega$ to local integrability
and distributional divergence-freeness on $\mathrm{int}(R_\omega)$. -/
theorem weak_mixed_div_of_contDiff {R_ω : Set Euc(d)} {F : Euc(d) → Euc(d)}
    (hF : ContDiff ℝ 1 F) (hdiv : ∀ x ∈ R_ω, pDiv F x = 0) :
    LocallyIntegrableOn F (interior R_ω) volume ∧
      ∀ q : 𝓓(⟨interior R_ω, isOpen_interior⟩, ℝ),
        ∫ x in interior R_ω, ⟪F x, gradient (q : Euc(d) → ℝ) x⟫_ℝ = 0 := by
  let Ω : Opens Euc(d) := ⟨interior R_ω, isOpen_interior⟩
  refine ⟨hF.continuous.continuousOn.locallyIntegrableOn isOpen_interior.measurableSet, fun q ↦ ?_⟩
  have hF_loc : LocallyIntegrableOn (fderiv ℝ F) (Ω : Set Euc(d)) volume :=
    ((hF.continuous_fderiv one_ne_zero).continuousOn).locallyIntegrableOn Ω.isOpen.measurableSet
  have hweak : TauCeti.HasWeakFDerivOn volume Ω F (fderiv ℝ F) :=
    TauCeti.hasWeakFDerivOn_of_differentiableOn hF_loc
      (fun x _ ↦ hF.differentiable one_ne_zero x)
  have hibp := hweak.integral_inner_gradient_eq_neg_integral_smul_trace q
  have hlhs : (∫ x in interior R_ω, ⟪F x, gradient (q : Euc(d) → ℝ) x⟫_ℝ) =
      ∫ x, ⟪gradient (q : Euc(d) → ℝ) x, F x⟫_ℝ := by
    refine (MeasureTheory.setIntegral_congr_fun isOpen_interior.measurableSet
      fun x _ ↦ real_inner_comm _ _).trans ?_
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    rw [TauCeti.gradient_of_notMem_tsupport fun hm ↦ hx (q.tsupport_subset hm), inner_zero_left]
  have hrhs : -∫ x, (q : Euc(d) → ℝ) x •
      LinearMap.trace ℝ Euc(d) (fderiv ℝ F x).toLinearMap = 0 := by
    rw [← TauCeti.setIntegral_smul_eq_integral_smul q, neg_eq_zero]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [← TauCeti.PDE.pointwiseDiv_apply, hdiv x (interior_subset hx), smul_zero]
  rw [hlhs, hibp, hrhs]

/-! #### Smooth 2D dual-continuum harmonic cell witnesses on $[-1, 1]^2$ -/
/-- Smooth affine concentration profile $c(x) = (1 + x_0) / 2$ on $[-1, 1]^2$. -/
def planarAffineDualConc (x : Euc(2)) : ℝ := (1 + x 0) / 2
@[simp, grind =] theorem planarAffineDualConc_apply (x : Euc(2)) : planarAffineDualConc x = (1 + x
    0) / 2 := rfl
/-- Cubic harmonic polynomial $h(x) = x_0^3 - 3 x_0 x_1^2$ on $\mathbb{R}^2$. -/
def planarCubicHarmonic (x : Euc(2)) : ℝ := (x 0) ^ 3 - 3 * x 0 * (x 1) ^ 2
@[simp, grind =] theorem planarCubicHarmonic_apply (x : Euc(2)) : planarCubicHarmonic x = (x 0) ^ 3
    - 3 * x 0 * (x 1) ^ 2 := rfl
private lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
private lemma fin_one_eq_zero (i : Fin 1) : i = 0 := Subsingleton.elim i 0
private lemma hasGradientAt_proj_fin2 (m : Fin 2) (x : Euc(2)) : HasGradientAt (fun y : Euc(2) ↦ y
    m) (EuclideanSpace.single m 1) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (EuclideanSpace.proj (𝕜 := ℝ) m).hasFDerivAt.congr_fderiv ?_
  ext v
  simp only [toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_two, PiLp.single_apply, PiLp.proj_apply]
  fin_cases m <;> simp
private lemma hasGradientAt_planarCubicHarmonic (x : Euc(2)) : HasGradientAt planarCubicHarmonic
    ((3 * ((x 0) ^ 2 - (x 1) ^ 2)) • EuclideanSpace.single 0 1 + (-6 * x 0 * x 1) •
    EuclideanSpace.single 1 1) x := by
  have hpoly : planarCubicHarmonic = fun y ↦ y 0 * y 0 * y 0 - 3 * y 0 * (y 1 * y 1) := by
    ext y; simp [planarCubicHarmonic_apply]; ring
  have hx0 : HasFDerivAt (fun y : Euc(2) ↦ y 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hx1 : HasFDerivAt (fun y : Euc(2) ↦ y 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hf := ((hx0.fun_mul hx0).fun_mul hx0).fun_sub ((hx0.const_mul (3 : ℝ)).fun_mul (hx1.fun_mul
    hx1))
  rw [hasGradientAt_iff_hasFDerivAt, hpoly]
  refine hf.congr_fderiv ?_
  ext v; simp only [toDual_apply_apply, sub_apply, add_apply, smul_apply, PiLp.proj_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Fin.isValue, ↓reduceIte,
    zero_ne_one, one_ne_zero]
  ring
/-- Explicit gradient formula for `planarCubicHarmonic`. -/
theorem gradient_planarCubicHarmonic (x : Euc(2)) : gradient planarCubicHarmonic x = (3 * ((x
    0) ^ 2 - (x 1) ^ 2)) • EuclideanSpace.single 0 1 + (-6 * x 0 * x 1) • EuclideanSpace.single 1 1
    := (hasGradientAt_planarCubicHarmonic x).gradient
/-- Smoothness ($C^\infty$) of `planarCubicHarmonic`. -/
theorem contDiff_planarCubicHarmonic : ContDiff ℝ ∞ planarCubicHarmonic := by
  have hx0 : ContDiff ℝ ∞ (fun y : Euc(2) ↦ y 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin
    2)).contDiff
  have hx1 : ContDiff ℝ ∞ (fun y : Euc(2) ↦ y 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin
    2)).contDiff
  exact (hx0.pow 3).sub ((contDiff_const.mul hx0).mul (hx1.pow 2))
/-- Harmonicity $\mathrm{div}(-\nabla h) = 0$ of `planarCubicHarmonic`. -/
theorem pointwiseDiv_neg_grad_planarCubicHarmonic (x : Euc(2)) : pDiv (fun y ↦ -gradient
    planarCubicHarmonic y) x = 0 := by
  let F : Euc(2) → Euc(2) := fun y ↦ -gradient planarCubicHarmonic y
  have hF_eq : F = fun y ↦ (-3 * ((y 0) ^ 2 - (y 1) ^ 2)) • EuclideanSpace.single 0 1 +
        (6 * y 0 * y 1) • EuclideanSpace.single 1 1 := by
    ext y m; change (-gradient planarCubicHarmonic y) m = _; rw [gradient_planarCubicHarmonic]
    fin_cases m <;> simp
  have hx0_f : HasFDerivAt (fun y : Euc(2) ↦ y 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hx1_f : HasFDerivAt (fun y : Euc(2) ↦ y 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hF_diff : DifferentiableAt ℝ F x := by
    rw [hF_eq]; exact ((((differentiableAt_const (-3 : ℝ)).mul ((hx0_f.differentiableAt.pow 2).sub
      (hx1_f.differentiableAt.pow 2))).smul (differentiableAt_const _))).add
      ((((differentiableAt_const (6 : ℝ)).mul hx0_f.differentiableAt).mul
      hx1_f.differentiableAt).smul (differentiableAt_const _))
  rw [TauCeti.PDE.pointwiseDiv_eq_sum_coordPartial hF_diff, Fin.sum_univ_two]
  have hp0 : cPart (fun y ↦ F y 0) 0 x = -6 * x 0 := by
    have hfun : (fun y : Euc(2) ↦ F y 0) = fun y ↦ -3 * (y 0 * y 0 - y 1 * y 1) := by
      ext y; rw [hF_eq]; simp [sq]
    rw [hfun, TauCeti.PDE.coordPartial_def]
    rw [(((hx0_f.fun_mul hx0_f).fun_sub (hx1_f.fun_mul hx1_f)).const_mul (-3 : ℝ)).fderiv]
    simp; ring
  have hp1 : cPart (fun y ↦ F y 1) 1 x = 6 * x 0 := by
    have hfun : (fun y : Euc(2) ↦ F y 1) = fun y ↦ 6 * y 0 * y 1 := by ext y; rw [hF_eq]; simp
    rw [hfun, TauCeti.PDE.coordPartial_def, ((hx0_f.const_mul (6 : ℝ)).fun_mul hx1_f).fderiv]; simp
  rw [hp0, hp1]; ring
/-- Every continuous scalar function is integrable on `planarRect a₀ b₀ a₁ b₁`. -/
theorem integrableOn_planarRect_of_continuous {a₀ b₀ a₁ b₁ : ℝ} {g : Euc(2) → ℝ} (hg :
    Continuous g) : IntegrableOn g (planarRect a₀ b₀ a₁ b₁) := by
  have heq : planarRect a₀ b₀ a₁ b₁ = (fun p : ℝ × ℝ ↦ planarPt p.1 p.2) ''
      (Set.Icc a₀ b₀ ×ˢ Set.Icc a₁ b₁) := by
    ext x; refine ⟨fun hx ↦ ?_, ?_⟩
    · rw [mem_planarRect_iff] at hx; exact ⟨(x 0, x 1), hx, planarPt_eta x⟩
    · rintro ⟨⟨p₀, p₁⟩, hp, rfl⟩; exact ⟨by simpa using hp.1, by simpa using hp.2⟩
  let L : (ℝ × ℝ) →ₗ[ℝ] Euc(2) :=
    { toFun := fun p ↦ planarPt p.1 p.2
      map_add' := fun p q ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r p ↦ by ext i; fin_cases i <;> simp }
  exact hg.continuousOn.integrableOn_compact (heq ▸ (isCompact_Icc.prod isCompact_Icc).image
    L.toContinuousLinearMap.continuous)
/-- Interval integral of $t^n$ on $[a, b]$. -/
theorem intervalIntegral_pow_eq (n : ℕ) (a b : ℝ) : (∫ t in a..b, t ^ n) = (b ^ (n + 1) - a ^
    (n + 1)) / ((n : ℝ) + 1) := by
  have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun s : ℝ ↦ s ^ (n + 1) / ((n : ℝ) + 1)) (t ^ n) t :=
    fun t _ ↦ by
      have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
      refine ((hasDerivAt_pow (n + 1) t).div_const ((n : ℝ) + 1)).congr_deriv ?_
      push_cast; exact mul_div_cancel_left₀ _ hpos
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_pow n).intervalIntegrable a
    b)]; ring
/-- Reduction of the continuum-0 integral against `planarAffineDualConc` on $[-1,1]^2$ to
$[0,1] \times [-1,1]$. -/
theorem setIntegral_planarAffineDualConc_zero (g : Euc(2) → ℝ) : (∫ x in planarRect (-1) 1
    (-1) 1, g x * cInd dualContinuumIntervals 0 (planarAffineDualConc x)) = ∫ x in planarRect 0 1
    (-1) 1, g x := by
  have hsub : planarRect 0 1 (-1) 1 ⊆ planarRect (-1) 1 (-1) 1 := fun x hx ↦ by
    rw [mem_planarRect_iff] at hx ⊢; exact ⟨⟨by linarith [hx.1.1], hx.1.2⟩, hx.2⟩
  have hdiff : ∀ x ∈ planarRect (-1) 1 (-1) 1 \ planarRect 0 1 (-1) 1,
      g x * cInd dualContinuumIntervals 0 (planarAffineDualConc x) = 0 := by
    rintro x ⟨hxR, hxnot⟩; rw [mem_planarRect_iff] at hxR hxnot
    have hlt : x 0 < 0 := by by_contra hge; exact hxnot ⟨⟨not_lt.mp hge, hxR.1.2⟩, hxR.2⟩
    rw [continuumIndicator_notMem, mul_zero]; rw [dualContinuumIntervals_zero, Set.mem_Icc,
      planarAffineDualConc_apply]; intro hmem; linarith [hmem.1]
  rw [MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (measurableSet_planarRect _ _ _
    _).nullMeasurableSet hsub (Filter.Eventually.of_forall hdiff)]
  refine MeasureTheory.setIntegral_congr_fun (measurableSet_planarRect _ _ _ _) fun x hx ↦ ?_
  rw [mem_planarRect_iff] at hx; rw [continuumIndicator_mem, mul_one]; rw
    [dualContinuumIntervals_zero, Set.mem_Icc, planarAffineDualConc_apply]
  exact ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
/-- Reduction of the continuum-1 integral against `planarAffineDualConc` on $[-1,1]^2$ to
$[-1,0] \times [-1,1]$. -/
theorem setIntegral_planarAffineDualConc_one (g : Euc(2) → ℝ) : (∫ x in planarRect (-1) 1
    (-1) 1, g x * cInd dualContinuumIntervals 1 (planarAffineDualConc x)) = ∫ x in planarRect (-1)
    0 (-1) 1, g x := by
  let R_left : Set Euc(2) := {x | x 0 ∈ Set.Ico (-1) 0 ∧ x 1 ∈ Set.Icc (-1) 1}
  have hsub : R_left ⊆ planarRect (-1) 1 (-1) 1 := fun x hx ↦ by
    rw [mem_planarRect_iff]; exact ⟨⟨hx.1.1, le_trans hx.1.2.le zero_le_one⟩, hx.2⟩
  have hdiff : ∀ x ∈ planarRect (-1) 1 (-1) 1 \ R_left,
      g x * cInd dualContinuumIntervals 1 (planarAffineDualConc x) = 0 := by
    rintro x ⟨hxR, hxnot⟩; rw [mem_planarRect_iff] at hxR
    have hge : 0 ≤ x 0 := by by_contra hlt; exact hxnot ⟨⟨hxR.1.1, not_le.mp hlt⟩, hxR.2⟩
    rw [continuumIndicator_notMem, mul_zero]; rw [dualContinuumIntervals_one, Set.mem_Ico,
      planarAffineDualConc_apply]; intro hmem; linarith [hmem.2]
  have hmeas_left : MeasurableSet R_left := by
    have heq : R_left = {x : Euc(2) | -1 ≤ x 0} ∩ {x : Euc(2) | x 0 < 0} ∩
        {x : Euc(2) | x 1 ∈ Set.Icc (-1) 1} := by ext x; simp [R_left, Set.mem_Ico, and_assoc]
    rw [heq]; exact ((measurableSet_le measurable_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin
      2)).continuous.measurable).inter (measurableSet_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin
      2)).continuous.measurable measurable_const)).inter (isClosed_Icc.measurableSet.preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable)
  have hnull : volume {x : Euc(2) | x 0 = 0} = 0 := by
    let p : Euc(2) →ₗ[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap
    have hker : LinearMap.ker p ≠ ⊤ := fun htop ↦ by
      have hmem : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ LinearMap.ker p := by
        rw [htop]; trivial
      simp [p] at hmem
    have heq : {x : Euc(2) | x 0 = 0} = (LinearMap.ker p : Set _) := by ext x; simp [p]
    rw [heq]; exact MeasureTheory.Measure.addHaar_submodule volume (LinearMap.ker p) hker
  have hsub_lr : R_left ⊆ planarRect (-1) 0 (-1) 1 := fun x hx ↦ ⟨⟨hx.1.1, hx.1.2.le⟩, hx.2⟩
  have hae : R_left =ᵐ[volume] planarRect (-1) 0 (-1) 1 := by
    rw [MeasureTheory.ae_eq_set]; refine ⟨by rw [Set.sdiff_eq_empty.mpr hsub_lr, measure_empty],
      measure_mono_null (fun x ⟨⟨⟨ha, hb⟩, hx1⟩, hnot⟩ ↦ ?_) hnull⟩
    by_contra hne; exact hnot ⟨⟨ha, lt_of_le_of_ne hb hne⟩, hx1⟩
  have hsdiff : (∫ x in planarRect (-1) 1 (-1) 1, g x * cInd dualContinuumIntervals 1
    (planarAffineDualConc x)) = ∫ x in R_left, g x * cInd dualContinuumIntervals 1
    (planarAffineDualConc x) := MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    (measurableSet_planarRect _ _ _ _).nullMeasurableSet hsub (Filter.Eventually.of_forall hdiff)
  have hcongr : (∫ x in R_left, g x * cInd dualContinuumIntervals 1 (planarAffineDualConc x)) =
      ∫ x in R_left, g x := by
    refine MeasureTheory.setIntegral_congr_fun hmeas_left fun x hx ↦ ?_
    rw [continuumIndicator_mem, mul_one]; rw [dualContinuumIntervals_one, Set.mem_Ico,
      planarAffineDualConc_apply]; exact ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
  rw [hsdiff, hcongr]; exact MeasureTheory.setIntegral_congr_set hae
/-- Both continua have volume $2$ on $[-1, 1]^2$ under `planarAffineDualConc`. -/
theorem continuumVolume_planarAffineDualConc (j : Fin 2) : cVol dualContinuumIntervals
    (planarRect (-1) 1 (-1) 1) planarAffineDualConc j = 2 := by
  rw [continuumVolume_def]
  have heq : (∫ x in planarRect (-1) 1 (-1) 1, cInd dualContinuumIntervals j (planarAffineDualConc
    x)) = ∫ x in planarRect (-1) 1 (-1) 1, 1 * cInd dualContinuumIntervals j
      (planarAffineDualConc x) := by congr 1; ext x; rw [one_mul]
  rw [heq]; rcases fin_two_cases j with rfl | rfl
  · rw [setIntegral_planarAffineDualConc_zero, setIntegral_const_planarRect (by norm_num) (by
      norm_num)]; norm_num
  · rw [setIntegral_planarAffineDualConc_one, setIntegral_const_planarRect (by norm_num) (by
      norm_num)]; norm_num
private lemma setIntegral_planarCubicHarmonic_half (a₀ b₀ : ℝ) (hab : a₀ ≤ b₀) : (∫ x in planarRect
    a₀ b₀ (-1) 1, planarCubicHarmonic x) = (b₀ ^ 4 - a₀ ^ 4) / 2 - (b₀ ^ 2 - a₀ ^ 2) := by
  have hc1 : Continuous (fun x : Euc(2) ↦ (fun t : ℝ ↦ t ^ 3) (x 0) * (fun _ : ℝ ↦ (1 : ℝ)) (x 1))
    := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 3).fun_mul continuous_const
  have hc2 : Continuous (fun x : Euc(2) ↦ (fun t : ℝ ↦ -3 * t ^ 1) (x 0) * (fun s : ℝ ↦ s ^ 2) (x
    1)) := (continuous_const.fun_mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow
    1)).fun_mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.pow 2)
  have hfun : planarCubicHarmonic = fun x ↦ (fun t : ℝ ↦ t ^ 3) (x 0) * (fun _ : ℝ ↦ (1 : ℝ)) (x 1)
    +
        (fun t : ℝ ↦ -3 * t ^ 1) (x 0) * (fun s : ℝ ↦ s ^ 2) (x 1) := by
    ext x; simp [planarCubicHarmonic_apply]; ring
  rw [hfun, MeasureTheory.integral_add (integrableOn_planarRect_of_continuous hc1)
    (integrableOn_planarRect_of_continuous hc2), setIntegral_planarRect_sep hab (by norm_num) (fun
    t : ℝ ↦ t ^ 3) (fun _ : ℝ ↦ (1 : ℝ)), setIntegral_planarRect_sep hab (by norm_num) (fun t : ℝ ↦
    -3 * t ^ 1) (fun s : ℝ ↦ s ^ 2), intervalIntegral_pow_eq 3, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral_pow_eq 1, intervalIntegral_pow_eq 2,
    smul_eq_mul]
  ring
/-- Set integral of $c + m h(x)$ over $[a_0, b_0] \times [-1, 1]$. -/
theorem setIntegral_const_add_mul_cubic (c m a₀ b₀ : ℝ) (hab : a₀ ≤ b₀) : (∫ x in planarRect
    a₀ b₀ (-1) 1, c + m * planarCubicHarmonic x) = 2 * c * (b₀ - a₀) + m * ((b₀ ^ 4 - a₀ ^ 4) / 2 -
    (b₀ ^ 2 - a₀ ^ 2)) := by
  rw [MeasureTheory.integral_add (integrableOn_planarRect_of_continuous continuous_const)
    (integrableOn_planarRect_of_continuous (continuous_const.fun_mul
    contDiff_planarCubicHarmonic.continuous)), setIntegral_const_planarRect hab (by norm_num),
    MeasureTheory.integral_const_mul, setIntegral_planarCubicHarmonic_half a₀ b₀ hab]
  ring
/-- Vanishing half-cell integral of $-\nabla h$ on $[0, 1] \times [-1, 1]$ and
$[-1, 0] \times [-1, 1]$. -/
theorem setIntegral_neg_grad_planarCubicHarmonic_half (a₀ b₀ : ℝ) (hcases : (a₀ = 0 ∧ b₀ = 1)
    ∨ (a₀ = -1 ∧ b₀ = 0)) (k : Fin 2) : (∫ x in planarRect a₀ b₀ (-1) 1, (-gradient
    planarCubicHarmonic x) k) = 0 := by
  have hab : a₀ ≤ b₀ := by rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  rcases fin_two_cases k with rfl | rfl
  · have hfun : (fun x : Euc(2) ↦ (-gradient planarCubicHarmonic x) 0) = fun x ↦ (fun t : ℝ ↦ -3 *
      t ^ 2) (x 0) * (fun _ : ℝ ↦ (1 : ℝ)) (x 1) +
          (fun _ : ℝ ↦ (3 : ℝ)) (x 0) * (fun s : ℝ ↦ s ^ 2) (x 1) := by
      ext x; rw [PiLp.neg_apply, gradient_planarCubicHarmonic]; simp; ring
    have hc1 : Continuous (fun x : Euc(2) ↦ (fun t : ℝ ↦ -3 * t ^ 2) (x 0) * (fun _ : ℝ ↦ (1 : ℝ))
      (x 1)) := (continuous_const.fun_mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin
      2)).continuous.pow 2)).fun_mul continuous_const
    have hc2 : Continuous (fun x : Euc(2) ↦ (fun _ : ℝ ↦ (3 : ℝ)) (x 0) * (fun s : ℝ ↦ s ^ 2) (x
      1)) := continuous_const.fun_mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.pow 2)
    rw [hfun, MeasureTheory.integral_add (integrableOn_planarRect_of_continuous hc1)
      (integrableOn_planarRect_of_continuous hc2), setIntegral_planarRect_sep hab (by norm_num)
      (fun t : ℝ ↦ -3 * t ^ 2) (fun _ : ℝ ↦ (1 : ℝ)), setIntegral_planarRect_sep hab (by norm_num)
      (fun _ : ℝ ↦ (3 : ℝ)) (fun s : ℝ ↦ s ^ 2), intervalIntegral.integral_const_mul,
      intervalIntegral_pow_eq 2, intervalIntegral.integral_const, intervalIntegral.integral_const,
      intervalIntegral_pow_eq 2, smul_eq_mul, smul_eq_mul]
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  · have hfun : (fun x : Euc(2) ↦ (-gradient planarCubicHarmonic x) 1) =
        fun x ↦ (fun t : ℝ ↦ 6 * t) (x 0) * (fun s : ℝ ↦ s ^ 1) (x 1) := by
      ext x; rw [PiLp.neg_apply, gradient_planarCubicHarmonic]; simp
    rw [hfun, setIntegral_planarRect_sep hab (by norm_num) (fun t : ℝ ↦ 6 * t) (fun s : ℝ ↦ s ^ 1),
      intervalIntegral_pow_eq 1]
    norm_num
/-- Smooth 2D dual-continuum pressure-average basis $\phi_0^p = \frac{1}{2} - 2 h$ and $\phi_1^p =
\frac{1}{2} + 2 h$, where $h(x) = x_0^3 - 3 x_0 x_1^2$. -/
def planarHarmonicPressAvgBasis : Fin 2 → Euc(2) → ℝ
  | ⟨0, _⟩ => fun x ↦ 1 / 2 + (-2) * planarCubicHarmonic x
  | ⟨1, _⟩ => fun x ↦ 1 / 2 + 2 * planarCubicHarmonic x
/-- Smooth 2D dual-continuum pressure-gradient basis for direction $m = 0$: $\phi_0^{p,0} =
\frac{1}{4} - h$ and $\phi_1^{p,0} = -\frac{1}{4} - h$. -/
def planarHarmonicPressGradBasis0 : Fin 2 → Euc(2) → ℝ
  | ⟨0, _⟩ => fun x ↦ 1 / 4 + (-1) * planarCubicHarmonic x
  | ⟨1, _⟩ => fun x ↦ -1 / 4 + (-1) * planarCubicHarmonic x
/-- Continuum-0 evaluation formula for `planarHarmonicPressAvgBasis`. -/
theorem planarHarmonicPressAvgBasis_zero (x : Euc(2)) :
    planarHarmonicPressAvgBasis 0 x = 1 / 2 + (-2) * planarCubicHarmonic x := rfl
/-- Continuum-1 evaluation formula for `planarHarmonicPressAvgBasis`. -/
theorem planarHarmonicPressAvgBasis_one (x : Euc(2)) :
    planarHarmonicPressAvgBasis 1 x = 1 / 2 + 2 * planarCubicHarmonic x := rfl
/-- Continuum-0 evaluation formula for `planarHarmonicPressGradBasis0`. -/
theorem planarHarmonicPressGradBasis0_zero (x : Euc(2)) :
    planarHarmonicPressGradBasis0 0 x = 1 / 4 + (-1) * planarCubicHarmonic x := rfl
/-- Continuum-1 evaluation formula for `planarHarmonicPressGradBasis0`. -/
theorem planarHarmonicPressGradBasis0_one (x : Euc(2)) :
    planarHarmonicPressGradBasis0 1 x = -1 / 4 + (-1) * planarCubicHarmonic x := rfl
private lemma cubicHarmonic_affine_cell_props (c m : ℝ) :
    let R := planarRect (-1) 1 (-1) 1; let φP : Euc(2) → ℝ := fun x ↦ c + m * planarCubicHarmonic x;
    let φVP : Euc(2) → Euc(2) := fun x ↦ -gradient φP x;
    (TauCeti.HasWeakFDerivOn volume ⟨interior R, isOpen_interior⟩ φP (fderiv ℝ φP) ∧
      LocallyIntegrableOn φVP (interior R) volume ∧
      (∀ᵐ x ∂volume, x ∈ R → DifferentiableAt ℝ φP x ∧ (1 : ℝ) ≠ 0 ∧
        (1 : ℝ)⁻¹ • φVP x + gradient φP x = 0) ∧
      ∀ q : 𝓓(⟨interior R, isOpen_interior⟩, ℝ),
        ∫ x in interior R, ⟪φVP x, gradient (q : Euc(2) → ℝ) x⟫_ℝ = 0) ∧
    (∀ j k, (∫ x in R, φVP x k * cInd dualContinuumIntervals j (planarAffineDualConc x)) = 0) ∧
    ((∫ x in R, φP x * cInd dualContinuumIntervals 0 (planarAffineDualConc x)) = 2 * c - m / 2) ∧
    ((∫ x in R, φP x * cInd dualContinuumIntervals 1 (planarAffineDualConc x)) = 2 * c + m / 2) ∧
    (m ≠ 0 → φVP (planarPt 1 0) ≠ 0) := by
  intro R φP φVP
  have hgrad : ∀ x, gradient φP x = m • gradient planarCubicHarmonic x := fun x ↦ by
    have hfun : φP = (fun _ ↦ c) + (m • planarCubicHarmonic) := rfl
    have hc : gradient (fun _ : Euc(2) ↦ c) x = 0 := by simp [gradient]
    rw [hfun, TauCeti.gradient_add (differentiableAt_const _)
      ((contDiff_planarCubicHarmonic.differentiable (by simp) x).const_smul m), hc, zero_add,
      TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial]
  have hvp : φVP = fun x ↦ m • (-gradient planarCubicHarmonic x) :=
    funext fun x ↦ by dsimp [φVP]; rw [hgrad x, smul_neg]
  have hP_cd : ContDiff ℝ 1 φP :=
    contDiff_const.add (contDiff_const.mul (contDiff_planarCubicHarmonic.of_le (by simp)))
  have hVP_cd : ContDiff ℝ 1 φVP := by
    rw [hvp]
    exact ((contDiff_planarCubicHarmonic.gradient_right (m := 1) (by simp)).neg).const_smul m
  have hdiv_zero : ∀ x ∈ R, pDiv φVP x = 0 := fun x _ ↦ by
    rw [hvp]; simp only [TauCeti.PDE.pointwiseDiv_apply]
    have hf : fderiv ℝ (fun y ↦ m • (-gradient planarCubicHarmonic y)) x = m • fderiv ℝ (fun y ↦
      -gradient planarCubicHarmonic y) x := fderiv_const_smul
      ((contDiff_planarCubicHarmonic.gradient_right (m := 1) (by simp)).neg.differentiable (by
      simp) x) m
    rw [hf, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]
    have h0 := pointwiseDiv_neg_grad_planarCubicHarmonic x
    rw [TauCeti.PDE.pointwiseDiv_apply] at h0; rw [h0, mul_zero]
  have hwk_div := weak_mixed_div_of_contDiff hVP_cd hdiv_zero
  have hP_loc : LocallyIntegrableOn (fderiv ℝ φP) (interior R) volume :=
    ((hP_cd.continuous_fderiv one_ne_zero).continuousOn).locallyIntegrableOn
      isOpen_interior.measurableSet
  refine ⟨⟨TauCeti.hasWeakFDerivOn_of_differentiableOn hP_loc
      (fun x _ ↦ hP_cd.differentiable one_ne_zero x), hwk_div.1,
    Filter.Eventually.of_forall fun x _ ↦
      ⟨hP_cd.differentiable one_ne_zero x, one_ne_zero, by dsimp [φVP]; simp⟩,
    hwk_div.2⟩, fun j k ↦ ?_, ?_, ?_, fun hm0 hz ↦ ?_⟩
  · rw [hvp]
    have hm : (fun x ↦ (m • (-gradient planarCubicHarmonic x)) k * cInd dualContinuumIntervals j
      (planarAffineDualConc x)) = fun x ↦ m * ((-gradient planarCubicHarmonic x) k *
          cInd dualContinuumIntervals j (planarAffineDualConc x)) := by
      ext x; simp [mul_assoc]
    rw [hm, MeasureTheory.integral_const_mul]
    rcases fin_two_cases j with rfl | rfl
    · rw [setIntegral_planarAffineDualConc_zero, setIntegral_neg_grad_planarCubicHarmonic_half 0 1
        (Or.inl ⟨rfl, rfl⟩), mul_zero]
    · rw [setIntegral_planarAffineDualConc_one, setIntegral_neg_grad_planarCubicHarmonic_half (-1)
        0 (Or.inr ⟨rfl, rfl⟩), mul_zero]
  · rw [setIntegral_planarAffineDualConc_zero, setIntegral_const_add_mul_cubic c m 0 1 (by
      norm_num)]; ring
  · rw [setIntegral_planarAffineDualConc_one, setIntegral_const_add_mul_cubic c m (-1) 0 (by
      norm_num)]; ring
  · have hcomp := congrFun (congrArg WithLp.ofLp hz) 0
    change (φVP (planarPt 1 0)) 0 = 0 at hcomp
    rw [hvp] at hcomp; simp [gradient_planarCubicHarmonic, hm0] at hcomp
/-- **Joint smooth non-constant 2D dual-continuum witness for `IsMixedPressAvgCellSolutionOn`.** -/
theorem planarCubicHarmonic_pressAvg_witness :
    let R := planarRect (-1) 1 (-1) 1; let φP := planarHarmonicPressAvgBasis;
    let φVP : Fin 2 → Euc(2) → Euc(2) := fun i x ↦ -gradient (φP i) x;
    (∀ i, IsMixedPressAvgCellSolutionOn dualContinuumIntervals R planarAffineDualConc (fun _ _ ↦ 1)
    (φVP i) (φP i) i) ∧ (∀ i, φVP i (planarPt 1 0) ≠ 0) := by
  intro R φP φVP; have hp0 := cubicHarmonic_affine_cell_props (1 / 2) (-2)
  have hp1 := cubicHarmonic_affine_cell_props (1 / 2) 2
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rcases fin_two_cases i with rfl | rfl
    · refine ⟨hp0.1, hp0.2.1, fun j ↦ ?_⟩
      rw [continuumVolume_planarAffineDualConc j]
      rcases fin_two_cases j with rfl | rfl
      · exact hp0.2.2.1.trans (by norm_num)
      · exact hp0.2.2.2.1.trans (by simp [show (0 : Fin 2) = 1 ↔ False by decide])
    · refine ⟨hp1.1, hp1.2.1, fun j ↦ ?_⟩
      rw [continuumVolume_planarAffineDualConc j]
      rcases fin_two_cases j with rfl | rfl
      · exact hp1.2.2.1.trans (by simp [show (1 : Fin 2) = 0 ↔ False by decide])
      · exact hp1.2.2.2.1.trans (by norm_num)
  · rcases fin_two_cases i with rfl | rfl
    · exact hp0.2.2.2.2 (by norm_num)
    · exact hp1.2.2.2.2 (by norm_num)
/-- **Joint smooth non-constant 2D dual-continuum witness for `IsMixedPressGradCellSolutionOn`.** -/
theorem planarCubicHarmonic_pressGrad_witness :
    let R := planarRect (-1) 1 (-1) 1; let φPG := planarHarmonicPressGradBasis0;
    let φVPG : Fin 2 → Euc(2) → Euc(2) := fun i x ↦ -gradient (φPG i) x;
    (∀ i, IsMixedPressGradCellSolutionOn dualContinuumIntervals R planarAffineDualConc (fun _ _ ↦ 1)
    (φVPG i) (φPG i) 0 i 0) ∧ (∀ i, φVPG i (planarPt 1 0) ≠ 0) := by
  intro R φPG φVPG; have hp0 := cubicHarmonic_affine_cell_props (1 / 4) (-1)
  have hp1 := cubicHarmonic_affine_cell_props (-1 / 4) (-1)
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rcases fin_two_cases i with rfl | rfl
    · refine ⟨hp0.1, hp0.2.1, fun j ↦ ?_⟩
      simp only [Pi.zero_apply, sub_zero]
      rcases fin_two_cases j with rfl | rfl
      · rw [setIntegral_planarAffineDualConc_zero (fun x ↦ x 0), setIntegral_coord_zero_planarRect
          (by norm_num) (by norm_num)]
        exact hp0.2.2.1.trans (by norm_num)
      · rw [setIntegral_planarAffineDualConc_one (fun x ↦ x 0), setIntegral_coord_zero_planarRect
          (by norm_num) (by norm_num)]
        exact hp0.2.2.2.1.trans (by simp [show (0 : Fin 2) = 1 ↔ False by decide]; norm_num)
    · refine ⟨hp1.1, hp1.2.1, fun j ↦ ?_⟩
      simp only [Pi.zero_apply, sub_zero]
      rcases fin_two_cases j with rfl | rfl
      · rw [setIntegral_planarAffineDualConc_zero (fun x ↦ x 0), setIntegral_coord_zero_planarRect
          (by norm_num) (by norm_num)]
        exact hp1.2.2.1.trans (by simp [show (1 : Fin 2) = 0 ↔ False by decide]; norm_num)
      · rw [setIntegral_planarAffineDualConc_one (fun x ↦ x 0), setIntegral_coord_zero_planarRect
          (by norm_num) (by norm_num)]
        exact hp1.2.2.2.1.trans (by norm_num)
  · rcases fin_two_cases i with rfl | rfl
    · exact hp0.2.2.2.2 (by norm_num)
    · exact hp1.2.2.2.2 (by norm_num)
/-- **Single-continuum 2D witness for `IsMixedVelCellSolutionOn`.** -/
theorem planarUnit_velCell_witness :
    let R := planarRect (-1) 1 (-1) 1; let I : Fin 1 → Set ℝ := fun _ ↦ Set.Icc 0 1;
    ∀ s : Fin 2, IsMixedVelCellSolutionOn I R (fun _ ↦ 1) (fun _ _ ↦ 1)
      (fun _ ↦ EuclideanSpace.single s 1) (fun x ↦ -x s) 0 s := by
  intro R I s; have hind : cInd I 0 (1 : ℝ) = 1 := continuumIndicator_mem (by simp [I])
  have hvol : cVol I R (fun _ ↦ 1) 0 = 4 := by
    rw [continuumVolume_def]; simp_rw [hind]
    rw [setIntegral_const_planarRect (by norm_num) (by norm_num)]; norm_num
  have hPV_cd : ContDiff ℝ 1 (fun x : Euc(2) ↦ -x s) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) s).contDiff (n := 1)).neg
  have hPV_loc : LocallyIntegrableOn (fderiv ℝ (fun x : Euc(2) ↦ -x s)) (interior R) volume :=
    ((hPV_cd.continuous_fderiv one_ne_zero).continuousOn).locallyIntegrableOn
      isOpen_interior.measurableSet
  have hwk := weak_mixed_div_of_contDiff (R_ω := R)
    (contDiff_const (c := (EuclideanSpace.single s 1 : Euc(2))))
    (fun _ _ ↦ by simp [TauCeti.PDE.pointwiseDiv_apply])
  refine ⟨⟨TauCeti.hasWeakFDerivOn_of_differentiableOn hPV_loc
      (fun x _ ↦ hPV_cd.differentiable one_ne_zero x), hwk.1,
    Filter.Eventually.of_forall fun x _ ↦
      ⟨(EuclideanSpace.proj (𝕜 := ℝ) s).differentiableAt.neg, one_ne_zero, ?_⟩,
    hwk.2⟩, fun j k ↦ ?_, fun j ↦ ?_⟩
  · change (1 : ℝ)⁻¹ • (EuclideanSpace.single s 1 : Euc(2)) + gradient (-(fun y : Euc(2) ↦ y s)) x
      = 0
    rw [TauCeti.gradient_neg, (hasGradientAt_proj_fin2 s x).gradient]; simp
  · rw [fin_one_eq_zero j, hvol]
    simp only [hind, mul_one, PiLp.single_apply, ↓reduceIte, one_mul]
    by_cases hsk : s = k
    · subst hsk; simp only [↓reduceIte, one_mul]
      rw [setIntegral_const_planarRect (by norm_num) (by norm_num)]; norm_num
    · have hks : k ≠ s := Ne.symm hsk
      simp only [hsk, hks, ↓reduceIte, zero_mul, MeasureTheory.integral_zero]
  · rw [fin_one_eq_zero j]; simp only [hind, mul_one]
    rw [MeasureTheory.integral_neg]
    rcases fin_two_cases s with rfl | rfl
    · rw [setIntegral_coord_zero_planarRect (by norm_num) (by norm_num)]; norm_num
    · rw [setIntegral_coord_one_planarRect (by norm_num) (by norm_num)]; norm_num
end MixedCellProblems

/-! ### Mixed RVE variational pairings, effective tensors, and macroscopic PDEs -/
section MixedRveTensors
variable {d N_p N_c : ℕ} (R_ω : Set Euc(d)) (mob : ℝ → Euc(d) → ℝ) (c f : Euc(d) → ℝ) (φV : Fin N_p
  → Fin d → Euc(d) → Euc(d)) (φVP : Fin N_p → Euc(d) → Euc(d)) (φVPGrad : Fin N_p → Fin d → Euc(d)
  → Euc(d)) (φVC : Fin N_c → Euc(d) → Euc(d)) (φPV : Fin N_p → Fin d → Euc(d) → ℝ) (φP : Fin N_p →
  Euc(d) → ℝ) (φPGrad : Fin N_p → Fin d → Euc(d) → ℝ) (φC : Fin N_c → Euc(d) → ℝ)
/-- RVE-frozen mixed pressure variational pairing $\int_{R_\omega} S_p^T A M$. -/
def mixedPressRvePairing [NeZero d] (V : Fin N_p → Fin d → ℝ) (P : Fin N_p → ℝ) (G : Fin N_p → Fin
    d → ℝ) (C : Fin N_c → ℝ) (Q : Fin N_p → ℝ) (H : Fin N_p → Fin d → ℝ) : ℝ := ∫ x in R_ω, (⟪(∑ j,
    Q j • φVP j x) + ∑ j, ∑ n, H j n • φVPGrad j n x, (mob (c x) x)⁻¹ • ((∑ i, ∑ s, V i s • φV i s
    x) + (∑ i, P i • φVP i x) + (∑ i, ∑ m, G i m • φVPGrad i m x) + (∑ i, C i • φVC i x)) +
    gradient (fun y ↦ (∑ i, ∑ s, V i s * φPV i s y) + (∑ i, P i * φP i y) + (∑ i, ∑ m, G i m *
    φPGrad i m y)) x - (∑ i, C i * φC i x) • gVec d⟫_ℝ + ((∑ j, Q j * φP j x) + ∑ j, ∑ n, H j n *
    φPGrad j n x) * pDiv (fun y ↦ (∑ i, ∑ s, V i s • φV i s y) + (∑ i, P i • φVP i y) + (∑ i, ∑ m,
    G i m • φVPGrad i m y) + (∑ i, C i • φVC i y)) x)
@[simp, grind =] theorem mixedPressRvePairing_apply [NeZero d] (V : Fin N_p → Fin d → ℝ) (P : Fin
    N_p → ℝ) (G : Fin N_p → Fin d → ℝ) (C : Fin N_c → ℝ) (Q : Fin N_p → ℝ) (H : Fin N_p → Fin d →
    ℝ) : mixedPressRvePairing R_ω mob c φV φVP φVPGrad φVC φPV φP φPGrad φC V P G C Q H = ∫ x in
    R_ω, (⟪(∑ j, Q j • φVP j x) + ∑ j, ∑ n, H j n • φVPGrad j n x, (mob (c x) x)⁻¹ • ((∑ i, ∑ s, V
    i s • φV i s x) + (∑ i, P i • φVP i x) + (∑ i, ∑ m, G i m • φVPGrad i m x) + (∑ i, C i • φVC i
    x)) + gradient (fun y ↦ (∑ i, ∑ s, V i s * φPV i s y) + (∑ i, P i * φP i y) + (∑ i, ∑ m, G i m
    * φPGrad i m y)) x - (∑ i, C i * φC i x) • gVec d⟫_ℝ + ((∑ j, Q j * φP j x) + ∑ j, ∑ n, H j n *
    φPGrad j n x) * pDiv (fun y ↦ (∑ i, ∑ s, V i s • φV i s y) + (∑ i, P i • φVP i y) + (∑ i, ∑ m,
    G i m • φVPGrad i m y) + (∑ i, C i • φVC i y)) x) := rfl
alias mixedPressRvePairing_def := mixedPressRvePairing_apply
/-- RVE-frozen mixed velocity variational pairing $\int_{R_\omega} S_v^T A M$. -/
def mixedVelRvePairing [NeZero d] (V : Fin N_p → Fin d → ℝ) (P : Fin N_p → ℝ) (G : Fin N_p → Fin d
    → ℝ) (C : Fin N_c → ℝ) (W : Fin N_p → Fin d → ℝ) : ℝ := ∫ x in R_ω, (⟪∑ j, ∑ t, W j t • φV j t
    x, (mob (c x) x)⁻¹ • ((∑ i, ∑ s, V i s • φV i s x) + (∑ i, P i • φVP i x) + (∑ i, ∑ m, G i m •
    φVPGrad i m x) + (∑ i, C i • φVC i x)) + gradient (fun y ↦ (∑ i, ∑ s, V i s * φPV i s y) + (∑
    i, P i * φP i y) + (∑ i, ∑ m, G i m * φPGrad i m y)) x - (∑ i, C i * φC i x) • gVec d⟫_ℝ + (∑
    j, ∑ t, W j t * φPV j t x) * pDiv (fun y ↦ (∑ i, ∑ s, V i s • φV i s y) + (∑ i, P i • φVP i y)
    + (∑ i, ∑ m, G i m • φVPGrad i m y) + (∑ i, C i • φVC i y)) x)
@[simp, grind =] theorem mixedVelRvePairing_apply [NeZero d] (V : Fin N_p → Fin d → ℝ) (P : Fin N_p
    → ℝ) (G : Fin N_p → Fin d → ℝ) (C : Fin N_c → ℝ) (W : Fin N_p → Fin d → ℝ) : mixedVelRvePairing
    R_ω mob c φV φVP φVPGrad φVC φPV φP φPGrad φC V P G C W = ∫ x in R_ω, (⟪∑ j, ∑ t, W j t • φV j
    t x, (mob (c x) x)⁻¹ • ((∑ i, ∑ s, V i s • φV i s x) + (∑ i, P i • φVP i x) + (∑ i, ∑ m, G i m
    • φVPGrad i m x) + (∑ i, C i • φVC i x)) + gradient (fun y ↦ (∑ i, ∑ s, V i s * φPV i s y) + (∑
    i, P i * φP i y) + (∑ i, ∑ m, G i m * φPGrad i m y)) x - (∑ i, C i * φC i x) • gVec d⟫_ℝ + (∑
    j, ∑ t, W j t * φPV j t x) * pDiv (fun y ↦ (∑ i, ∑ s, V i s • φV i s y) + (∑ i, P i • φVP i y)
    + (∑ i, ∑ m, G i m • φVPGrad i m y) + (∑ i, C i • φVC i y)) x) := rfl
alias mixedVelRvePairing_def := mixedVelRvePairing_apply
/-- Normalized pressure–velocity coupling tensor $\alpha_{ij,s}^p$. -/
def mixedAlphaPress (i j : Fin N_p) (s : Fin d) : ℝ := (volume.real R_ω)⁻¹ * ∫ x in R_ω, (⟪(mob (c
    x) x)⁻¹ • φV i s x + gradient (φPV i s) x, φVP j x⟫_ℝ + φP j x * pDiv (φV i s) x)
@[simp, grind =] theorem mixedAlphaPress_apply (i j : Fin N_p) (s : Fin d) : mixedAlphaPress R_ω
    mob c φV φVP φPV φP i j s = (volume.real R_ω)⁻¹ * ∫ x in R_ω, (⟪(mob (c x) x)⁻¹ • φV i s x +
    gradient (φPV i s) x, φVP j x⟫_ℝ + φP j x * pDiv (φV i s) x) := rfl
alias mixedAlphaPress_def := mixedAlphaPress_apply
/-- Normalized pressure-gradient–velocity coupling tensor $\alpha_{ij,s}^{p,n}$. -/
def mixedAlphaPressGrad (i j : Fin N_p) (s n : Fin d) : ℝ := (volume.real R_ω)⁻¹ * ∫ x in R_ω,
    (⟪(mob (c x) x)⁻¹ • φV i s x + gradient (φPV i s) x, φVPGrad j n x⟫_ℝ + φPGrad j n x * pDiv (φV
    i s) x)
@[simp, grind =] theorem mixedAlphaPressGrad_apply (i j : Fin N_p) (s n : Fin d) :
    mixedAlphaPressGrad R_ω mob c φV φVPGrad φPV φPGrad i j s n = (volume.real R_ω)⁻¹ * ∫ x in R_ω,
    (⟪(mob (c x) x)⁻¹ • φV i s x + gradient (φPV i s) x, φVPGrad j n x⟫_ℝ + φPGrad j n x * pDiv (φV
    i s) x) := rfl
alias mixedAlphaPressGrad_def := mixedAlphaPressGrad_apply
/-- Normalized zeroth-order pressure coupling tensor $\beta_{ij}^p$. -/
def mixedBetaPress (i j : Fin N_p) : ℝ := (volume.real R_ω)⁻¹ * ∫ x in R_ω, (⟪(mob (c x) x)⁻¹ • φVP
    i x + gradient (φP i) x, φVP j x⟫_ℝ + φP j x * pDiv (φVP i) x)
@[simp, grind =] theorem mixedBetaPress_apply (i j : Fin N_p) : mixedBetaPress R_ω mob c φVP φP i j
    = (volume.real R_ω)⁻¹ * ∫ x in R_ω, (⟪(mob (c x) x)⁻¹ • φVP i x + gradient (φP i) x, φVP j x⟫_ℝ
    + φP j x * pDiv (φVP i) x) := rfl
alias mixedBetaPress_def := mixedBetaPress_apply
/-- Normalized pressure-to-test-gradient coupling tensor $\overline{\beta}_{ij}^{p,n}$. -/
def mixedBetaBarPress (i j : Fin N_p) (n : Fin d) : ℝ := (volume.real R_ω)⁻¹ * ∫ x in R_ω, (⟪(mob
    (c x) x)⁻¹ • φVP i x + gradient (φP i) x, φVPGrad j n x⟫_ℝ + φPGrad j n x * pDiv (φVP i) x)
@[simp, grind =] theorem mixedBetaBarPress_apply (i j : Fin N_p) (n : Fin d) : mixedBetaBarPress
    R_ω mob c φVP φVPGrad φP φPGrad i j n = (volume.real R_ω)⁻¹ * ∫ x in R_ω, (⟪(mob (c x) x)⁻¹ •
    φVP i x + gradient (φP i) x, φVPGrad j n x⟫_ℝ + φPGrad j n x * pDiv (φVP i) x) := rfl
alias mixedBetaBarPress_def := mixedBetaBarPress_apply
/-- Normalized trial-gradient-to-pressure coupling tensor $\beta_{ij}^{p,m}$. -/
def mixedBetaGradPress (i j : Fin N_p) (m : Fin d) : ℝ := (volume.real R_ω)⁻¹ * ∫ x in R_ω, (⟪(mob
    (c x) x)⁻¹ • φVPGrad i m x + gradient (φPGrad i m) x, φVP j x⟫_ℝ + φP j x * pDiv (φVPGrad i m)
    x)
@[simp, grind =] theorem mixedBetaGradPress_apply (i j : Fin N_p) (m : Fin d) : mixedBetaGradPress
    R_ω mob c φVP φVPGrad φP φPGrad i j m = (volume.real R_ω)⁻¹ * ∫ x in R_ω, (⟪(mob (c x) x)⁻¹ •
    φVPGrad i m x + gradient (φPGrad i m) x, φVP j x⟫_ℝ + φP j x * pDiv (φVPGrad i m) x) := rfl
alias mixedBetaGradPress_def := mixedBetaGradPress_apply
/-- Normalized second-order pressure-gradient diffusivity tensor $\beta_{ij}^{p,nm}$. -/
def mixedBetaGradGradPress (i j : Fin N_p) (n m : Fin d) : ℝ := (volume.real R_ω)⁻¹ * ∫ x in R_ω,
    (⟪(mob (c x) x)⁻¹ • φVPGrad i m x + gradient (φPGrad i m) x, φVPGrad j n x⟫_ℝ + φPGrad j n x *
    pDiv (φVPGrad i m) x)
@[simp, grind =] theorem mixedBetaGradGradPress_apply (i j : Fin N_p) (n m : Fin d) :
    mixedBetaGradGradPress R_ω mob c φVPGrad φPGrad i j n m = (volume.real R_ω)⁻¹ * ∫ x in R_ω,
    (⟪(mob (c x) x)⁻¹ • φVPGrad i m x + gradient (φPGrad i m) x, φVPGrad j n x⟫_ℝ + φPGrad j n x *
    pDiv (φVPGrad i m) x) := rfl
alias mixedBetaGradGradPress_def := mixedBetaGradGradPress_apply
/-- Normalized buoyancy–pressure coupling tensor $\gamma_{ij}^p$. -/
def mixedGammaPress [NeZero d] (i : Fin N_c) (j : Fin N_p) : ℝ := (volume.real R_ω)⁻¹ * ∫ x in R_ω,
    (-(φC i x * φVP j x 0) + ⟪(mob (c x) x)⁻¹ • φVC i x, φVP j x⟫_ℝ + φP j x * pDiv (φVC i) x)
@[simp, grind =] theorem mixedGammaPress_apply [NeZero d] (i : Fin N_c) (j : Fin N_p) :
    mixedGammaPress R_ω mob c φVP φVC φP φC i j = (volume.real R_ω)⁻¹ * ∫ x in R_ω, (-(φC i x * φVP
    j x 0) + ⟪(mob (c x) x)⁻¹ • φVC i x, φVP j x⟫_ℝ + φP j x * pDiv (φVC i) x) := rfl
alias mixedGammaPress_def := mixedGammaPress_apply
/-- Normalized buoyancy–pressure-gradient coupling tensor $\overline{\gamma}_{ij}^{p,n}$. -/
def mixedGammaBarPress [NeZero d] (i : Fin N_c) (j : Fin N_p) (n : Fin d) : ℝ := (volume.real
    R_ω)⁻¹ * ∫ x in R_ω, (-(φC i x * φVPGrad j n x 0) + ⟪(mob (c x) x)⁻¹ • φVC i x, φVPGrad j n
    x⟫_ℝ + φPGrad j n x * pDiv (φVC i) x)
@[simp, grind =] theorem mixedGammaBarPress_apply [NeZero d] (i : Fin N_c) (j : Fin N_p) (n : Fin
    d) : mixedGammaBarPress R_ω mob c φVPGrad φVC φPGrad φC i j n = (volume.real R_ω)⁻¹ * ∫ x in
    R_ω, (-(φC i x * φVPGrad j n x 0) + ⟪(mob (c x) x)⁻¹ • φVC i x, φVPGrad j n x⟫_ℝ + φPGrad j n x
    * pDiv (φVC i) x) := rfl
alias mixedGammaBarPress_def := mixedGammaBarPress_apply
/-- Normalized macroscopic pressure source moment $f_i^p = |R_\omega|^{-1} \int_{R_\omega} f
\phi_i^p$. -/
def mixedMacroPressForce (i : Fin N_p) : ℝ := (volume.real R_ω)⁻¹ * ∫ x in R_ω, f x * φP i x
@[simp, grind =] theorem mixedMacroPressForce_apply (i : Fin N_p) : mixedMacroPressForce R_ω f φP i
    = (volume.real R_ω)⁻¹ * ∫ x in R_ω, f x * φP i x := rfl
alias mixedMacroPressForce_def := mixedMacroPressForce_apply
/-- Normalized macroscopic pressure-gradient source moment $f_{in}^p = |R_\omega|^{-1}
\int_{R_\omega} f \phi_i^{p,n}$. -/
def mixedMacroPressGradForce (i : Fin N_p) (n : Fin d) : ℝ := (volume.real R_ω)⁻¹ * ∫ x in R_ω, f x
    * φPGrad i n x
@[simp, grind =] theorem mixedMacroPressGradForce_apply (i : Fin N_p) (n : Fin d) :
    mixedMacroPressGradForce R_ω f φPGrad i n = (volume.real R_ω)⁻¹ * ∫ x in R_ω, f x * φPGrad i n
    x := rfl
alias mixedMacroPressGradForce_def := mixedMacroPressGradForce_apply
/-- Normalized velocity–velocity coupling tensor $\alpha_{ij,st}^v$. -/
def mixedAlphaVel (i j : Fin N_p) (s t : Fin d) : ℝ := (volume.real R_ω)⁻¹ * ∫ x in R_ω, (⟪(mob (c
    x) x)⁻¹ • φV i s x + gradient (φPV i s) x, φV j t x⟫_ℝ + φPV j t x * pDiv (φV i s) x)
@[simp, grind =] theorem mixedAlphaVel_apply (i j : Fin N_p) (s t : Fin d) : mixedAlphaVel R_ω mob
    c φV φPV i j s t = (volume.real R_ω)⁻¹ * ∫ x in R_ω, (⟪(mob (c x) x)⁻¹ • φV i s x + gradient
    (φPV i s) x, φV j t x⟫_ℝ + φPV j t x * pDiv (φV i s) x) := rfl
alias mixedAlphaVel_def := mixedAlphaVel_apply
/-- Normalized pressure–velocity-test coupling tensor $\beta_{ij,t}^v$. -/
def mixedBetaVel (i j : Fin N_p) (t : Fin d) : ℝ := (volume.real R_ω)⁻¹ * ∫ x in R_ω, (⟪(mob (c x)
    x)⁻¹ • φVP i x + gradient (φP i) x, φV j t x⟫_ℝ + φPV j t x * pDiv (φVP i) x)
@[simp, grind =] theorem mixedBetaVel_apply (i j : Fin N_p) (t : Fin d) : mixedBetaVel R_ω mob c φV
    φVP φPV φP i j t = (volume.real R_ω)⁻¹ * ∫ x in R_ω, (⟪(mob (c x) x)⁻¹ • φVP i x + gradient (φP
    i) x, φV j t x⟫_ℝ + φPV j t x * pDiv (φVP i) x) := rfl
alias mixedBetaVel_def := mixedBetaVel_apply
/-- Normalized pressure-gradient–velocity-test coupling tensor $\beta_{ij,t}^{v,m}$. -/
def mixedBetaGradVel (i j : Fin N_p) (m t : Fin d) : ℝ := (volume.real R_ω)⁻¹ * ∫ x in R_ω, (⟪(mob
    (c x) x)⁻¹ • φVPGrad i m x + gradient (φPGrad i m) x, φV j t x⟫_ℝ + φPV j t x * pDiv (φVPGrad i
    m) x)
@[simp, grind =] theorem mixedBetaGradVel_apply (i j : Fin N_p) (m t : Fin d) : mixedBetaGradVel
    R_ω mob c φV φVPGrad φPV φPGrad i j m t = (volume.real R_ω)⁻¹ * ∫ x in R_ω, (⟪(mob (c x) x)⁻¹ •
    φVPGrad i m x + gradient (φPGrad i m) x, φV j t x⟫_ℝ + φPV j t x * pDiv (φVPGrad i m) x) := rfl
alias mixedBetaGradVel_def := mixedBetaGradVel_apply
/-- Normalized buoyancy–velocity-test coupling tensor $\gamma_{ij,t}^v$. -/
def mixedGammaVel [NeZero d] (i : Fin N_c) (j : Fin N_p) (t : Fin d) : ℝ := (volume.real R_ω)⁻¹ * ∫
    x in R_ω, (-(φC i x * φV j t x 0) + ⟪(mob (c x) x)⁻¹ • φVC i x, φV j t x⟫_ℝ + φPV j t x * pDiv
    (φVC i) x)
@[simp, grind =] theorem mixedGammaVel_apply [NeZero d] (i : Fin N_c) (j : Fin N_p) (t : Fin d) :
    mixedGammaVel R_ω mob c φV φVC φPV φC i j t = (volume.real R_ω)⁻¹ * ∫ x in R_ω, (-(φC i x * φV
    j t x 0) + ⟪(mob (c x) x)⁻¹ • φVC i x, φV j t x⟫_ℝ + φPV j t x * pDiv (φVC i) x) := rfl
alias mixedGammaVel_def := mixedGammaVel_apply
/-- Normalized macroscopic velocity source moment $f_{is}^v = |R_\omega|^{-1} \int_{R_\omega} f
\phi_{is}^{pv}$. -/
def mixedMacroVelForce (i : Fin N_p) (s : Fin d) : ℝ := (volume.real R_ω)⁻¹ * ∫ x in R_ω, f x * φPV
    i s x
@[simp, grind =] theorem mixedMacroVelForce_apply (i : Fin N_p) (s : Fin d) : mixedMacroVelForce
    R_ω f φPV i s = (volume.real R_ω)⁻¹ * ∫ x in R_ω, f x * φPV i s x := rfl
alias mixedMacroVelForce_def := mixedMacroVelForce_apply
/-- Normalized velocity resistance bilinear form. -/
def mixedVelResistanceBilinear (V W : Fin N_p → Fin d → ℝ) : ℝ := (volume.real R_ω)⁻¹ * ∫ x in R_ω,
    (mob (c x) x)⁻¹ * ⟪∑ i, ∑ s, V i s • φV i s x, ∑ j, ∑ t, W j t • φV j t x⟫_ℝ
@[simp, grind =] theorem mixedVelResistanceBilinear_apply (V W : Fin N_p → Fin d → ℝ) :
    mixedVelResistanceBilinear R_ω mob c φV V W = (volume.real R_ω)⁻¹ * ∫ x in R_ω, (mob (c x) x)⁻¹
    * ⟪∑ i, ∑ s, V i s • φV i s x, ∑ j, ∑ t, W j t • φV j t x⟫_ℝ := rfl
alias mixedVelResistanceBilinear_def := mixedVelResistanceBilinear_apply
/-- **Symmetry of the velocity resistance bilinear form.** -/
theorem mixedVelResistanceBilinear_symm (V W : Fin N_p → Fin d → ℝ) : mixedVelResistanceBilinear
    R_ω mob c φV V W = mixedVelResistanceBilinear R_ω mob c φV W V := by
  simp only [mixedVelResistanceBilinear_def, real_inner_comm]
end MixedRveTensors
section MixedRveProperties
variable {d N_p N_c : ℕ}
/-- **Positive semidefiniteness of the velocity resistance quadratic form.** -/
theorem mixedVelResistanceBilinear_nonneg {R_ω : Set Euc(d)} (hR : MeasurableSet R_ω) {mob : ℝ →
    Euc(d) → ℝ} {c : Euc(d) → ℝ} (hmob : ∀ x ∈ R_ω, 0 ≤ mob (c x) x) (φV : Fin N_p → Fin d → Euc(d)
    → Euc(d)) (V : Fin N_p → Fin d → ℝ) : 0 ≤ mixedVelResistanceBilinear R_ω mob c φV V V := by
  rw [mixedVelResistanceBilinear_def]
  refine mul_nonneg (inv_nonneg.mpr MeasureTheory.measureReal_nonneg) ?_
  exact MeasureTheory.setIntegral_nonneg hR fun x hx ↦ mul_nonneg (inv_nonneg.mpr (hmob x hx))
    real_inner_self_nonneg
/-- Reduction of `mixedAlphaVel` to the symmetric velocity resistance integral when
$\mathrm{div}\,\phi_{is}^v = 0$ and $\int_{R_\omega} \langle \nabla \phi_{is}^{pv}, \phi_{jt}^v
\rangle = 0$. -/
theorem mixedAlphaVel_eq_resistance_of_div_zero {R_ω : Set Euc(d)} (hR : MeasurableSet R_ω) {mob :
    ℝ → Euc(d) → ℝ} {c : Euc(d) → ℝ} {φV : Fin N_p → Fin d → Euc(d) → Euc(d)} {φPV : Fin N_p → Fin
    d → Euc(d) → ℝ} {i j : Fin N_p} {s t : Fin d} (hdiv : ∀ x ∈ R_ω, pDiv (φV i s) x = 0) (horth :
    (∫ x in R_ω, ⟪gradient (φPV i s) x, φV j t x⟫_ℝ) = 0) (hint1 : IntegrableOn (fun x ↦ (mob (c x)
    x)⁻¹ * ⟪φV i s x, φV j t x⟫_ℝ) R_ω) (hint2 : IntegrableOn (fun x ↦ ⟪gradient (φPV i s) x, φV j
    t x⟫_ℝ) R_ω) : mixedAlphaVel R_ω mob c φV φPV i j s t = (volume.real R_ω)⁻¹ * ∫ x in R_ω, (mob
    (c x) x)⁻¹ * ⟪φV i s x, φV j t x⟫_ℝ := by
  rw [mixedAlphaVel_def]; congr 1
  have hcongr : (∫ x in R_ω, (⟪(mob (c x) x)⁻¹ • φV i s x + gradient (φPV i s) x, φV j t x⟫_ℝ + φPV
    j t x * pDiv (φV i s) x)) = ∫ x in R_ω, ((mob (c x) x)⁻¹ * ⟪φV i s x, φV j t x⟫_ℝ + ⟪gradient
    (φPV i s) x, φV j t x⟫_ℝ) :=
    MeasureTheory.setIntegral_congr_fun hR fun x hx ↦ by
      rw [hdiv x hx, mul_zero, add_zero, inner_add_left, real_inner_smul_left]
  rw [hcongr, MeasureTheory.integral_add hint1 hint2, horth, add_zero]
private lemma integral_rve_sum_pair [NeZero d] {α β : Type*} [Fintype α] [Fintype β] {R_ω : Set
    Euc(d)} (hR : MeasurableSet R_ω) {mob : ℝ → Euc(d) → ℝ} {c : Euc(d) → ℝ} {v_fn : Euc(d) →
    Euc(d)} {p_fn : Euc(d) → ℝ} (u : α → ℝ) (w : β → ℝ) (Φv : α → Euc(d) → Euc(d)) (Φp Φc : α →
    Euc(d) → ℝ) (Ψv : β → Euc(d) → Euc(d)) (Ψp : β → Euc(d) → ℝ) (hv_eq : ∀ y, v_fn y = ∑ a, u a •
    Φv a y) (hp_eq : ∀ y, p_fn y = ∑ a, u a * Φp a y) (hΦv : ∀ a, ∀ x ∈ R_ω, DifferentiableAt ℝ (Φv
    a) x) (hΦp : ∀ a, ∀ x ∈ R_ω, DifferentiableAt ℝ (Φp a) x) (hint : ∀ a b, IntegrableOn (fun x ↦
    ⟪(mob (c x) x)⁻¹ • Φv a x + gradient (Φp a) x - Φc a x • gVec d, Ψv b x⟫_ℝ + Ψp b x * pDiv (Φv
    a) x) R_ω) : (∫ x in R_ω, (⟪∑ b, w b • Ψv b x, (mob (c x) x)⁻¹ • v_fn x + gradient p_fn x - (∑
    a, u a * Φc a x) • gVec d⟫_ℝ + (∑ b, w b * Ψp b x) * pDiv v_fn x)) = ∑ a, ∑ b, (∫ x in R_ω,
    (⟪(mob (c x) x)⁻¹ • Φv a x + gradient (Φp a) x - Φc a x • gVec d, Ψv b x⟫_ℝ + Ψp b x * pDiv (Φv
    a) x)) * u a * w b := by
  have hv_fun : v_fn = fun y ↦ ∑ a, u a • Φv a y := funext hv_eq
  have hp_fun : p_fn = fun y ↦ ∑ a, u a * Φp a y := funext hp_eq
  have hcongr : (∫ x in R_ω, (⟪∑ b, w b • Ψv b x, (mob (c x) x)⁻¹ • v_fn x + gradient p_fn x - (∑
    a, u a * Φc a x) • gVec d⟫_ℝ + (∑ b, w b * Ψp b x) * pDiv v_fn x)) = ∫ x in R_ω, ∑ a, ∑ b, (u a
    * w b) * (⟪(mob (c x) x)⁻¹ • Φv a x + gradient (Φp a) x - Φc a x • gVec d, Ψv b x⟫_ℝ +
          Ψp b x * pDiv (Φv a) x) := by
    refine MeasureTheory.setIntegral_congr_fun hR fun x hx ↦ ?_
    have hgrad : gradient p_fn x = ∑ a, u a • gradient (Φp a) x := by
      rw [hp_fun]
      have hfd : HasFDerivAt (fun y ↦ ∑ a, u a * Φp a y)
          ((toDual ℝ Euc(d)) (∑ a, u a • gradient (Φp a) x)) x := by
        rw [map_sum]; refine HasFDerivAt.fun_sum fun a _ ↦ ?_
        rw [map_smul]
        exact (hasGradientAt_iff_hasFDerivAt.mp (hΦp a x hx).hasGradientAt).const_mul (u a)
      exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
    have hdiv : pDiv v_fn x = ∑ a, u a * pDiv (Φv a) x := by
      rw [hv_fun, TauCeti.PDE.pointwiseDiv_apply]
      have hfd : HasFDerivAt (fun y ↦ ∑ a, u a • Φv a y) (∑ a, u a • fderiv ℝ (Φv a) x) x :=
        HasFDerivAt.fun_sum fun a _ ↦ (hΦv a x hx).hasFDerivAt.const_smul (u a)
      rw [hfd.fderiv]
      simp only [ContinuousLinearMap.toLinearMap_sum, ContinuousLinearMap.toLinearMap_smul,
        map_sum, map_smul, smul_eq_mul, TauCeti.PDE.pointwiseDiv_apply]
    rw [hv_eq x, hgrad, hdiv]
    have hmom : (mob (c x) x)⁻¹ • (∑ a, u a • Φv a x) + (∑ a, u a • gradient (Φp a) x) - (∑ a, u a
      * Φc a x) • gVec d = ∑ a, u a • ((mob (c x) x)⁻¹ • Φv a x + gradient (Φp a) x -
          Φc a x • gVec d) := by
      rw [Finset.smul_sum, Finset.sum_smul]
      simp_rw [smul_comm (mob (c x) x)⁻¹, mul_smul, smul_sub, smul_add, Finset.sum_sub_distrib,
        Finset.sum_add_distrib]
    rw [hmom, real_inner_comm, sum_inner]
    simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum,
      Finset.sum_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hcongr, MeasureTheory.integral_finsetSum Finset.univ fun a _ ↦
    MeasureTheory.integrable_finsetSum Finset.univ fun b _ ↦ (hint a b).const_mul _]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum Finset.univ fun b _ ↦ (hint a b).const_mul _]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [MeasureTheory.integral_const_mul]; ring
private lemma buoyancy_inner_eq [NeZero d] (a : ℝ) (v w : Euc(d)) : ⟪v + 0 - a • gVec d, w⟫_ℝ = -(a
    * w 0) + ⟪v, w⟫_ℝ := by
  have hs : ⟪(EuclideanSpace.single 0 1 : Euc(d)), w⟫_ℝ = w 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Pi.single_apply]
  rw [add_zero, inner_sub_left, real_inner_smul_left, gravityUnitVec_def, hs]; ring
section FrozenExpansion
variable [NeZero d] {R_ω : Set Euc(d)} {mob : ℝ → Euc(d) → ℝ} {c : Euc(d) → ℝ} {φV : Fin N_p → Fin
  d → Euc(d) → Euc(d)} {φVP : Fin N_p → Euc(d) → Euc(d)} {φVPGrad : Fin N_p → Fin d → Euc(d) →
  Euc(d)} {φVC : Fin N_c → Euc(d) → Euc(d)} {φPV : Fin N_p → Fin d → Euc(d) → ℝ} {φP : Fin N_p →
  Euc(d) → ℝ} {φPGrad : Fin N_p → Fin d → Euc(d) → ℝ} {φC : Fin N_c → Euc(d) → ℝ}
private lemma frozen_trial_rve_pair {β : Type*} [Fintype β] (hR : MeasurableSet R_ω) (V : Fin N_p →
    Fin d → ℝ) (P : Fin N_p → ℝ) (G : Fin N_p → Fin d → ℝ) (C : Fin N_c → ℝ) (w : β → ℝ) (Ψv : β →
    Euc(d) → Euc(d)) (Ψp : β → Euc(d) → ℝ) (hφV : ∀ i s, ∀ x ∈ R_ω, DifferentiableAt ℝ (φV i s) x)
    (hφVP : ∀ i, ∀ x ∈ R_ω, DifferentiableAt ℝ (φVP i) x) (hφVPG : ∀ i m, ∀ x ∈ R_ω,
    DifferentiableAt ℝ (φVPGrad i m) x) (hφVC : ∀ i, ∀ x ∈ R_ω, DifferentiableAt ℝ (φVC i) x) (hφPV
    : ∀ i s, ∀ x ∈ R_ω, DifferentiableAt ℝ (φPV i s) x) (hφP : ∀ i, ∀ x ∈ R_ω, DifferentiableAt ℝ
    (φP i) x) (hφPG : ∀ i m, ∀ x ∈ R_ω, DifferentiableAt ℝ (φPGrad i m) x) (hiV : ∀ i s b,
    IntegrableOn (fun x ↦ ⟪(mob (c x) x)⁻¹ • φV i s x + gradient (φPV i s) x, Ψv b x⟫_ℝ + Ψp b x *
    pDiv (φV i s) x) R_ω) (hiP : ∀ i b, IntegrableOn (fun x ↦ ⟪(mob (c x) x)⁻¹ • φVP i x + gradient
    (φP i) x, Ψv b x⟫_ℝ + Ψp b x * pDiv (φVP i) x) R_ω) (hiPG : ∀ i m b, IntegrableOn (fun x ↦
    ⟪(mob (c x) x)⁻¹ • φVPGrad i m x + gradient (φPGrad i m) x, Ψv b x⟫_ℝ + Ψp b x * pDiv (φVPGrad
    i m) x) R_ω) (hiC : ∀ i b, IntegrableOn (fun x ↦ -(φC i x * Ψv b x 0) + ⟪(mob (c x) x)⁻¹ • φVC
    i x, Ψv b x⟫_ℝ + Ψp b x * pDiv (φVC i) x) R_ω) : (∫ x in R_ω, (⟪∑ b, w b • Ψv b x, (mob (c x)
    x)⁻¹ • ((∑ i, ∑ s, V i s • φV i s x) + (∑ i, P i • φVP i x) + (∑ i, ∑ m, G i m • φVPGrad i m x)
    + (∑ i, C i • φVC i x)) + gradient (fun y ↦ (∑ i, ∑ s, V i s * φPV i s y) + (∑ i, P i * φP i y)
    + (∑ i, ∑ m, G i m * φPGrad i m y)) x - (∑ i, C i * φC i x) • gVec d⟫_ℝ + (∑ b, w b * Ψp b x) *
    pDiv (fun y ↦ (∑ i, ∑ s, V i s • φV i s y) + (∑ i, P i • φVP i y) + (∑ i, ∑ m, G i m • φVPGrad
    i m y) + (∑ i, C i • φVC i y)) x)) = (∑ i, ∑ s, ∑ b, (∫ x in R_ω, (⟪(mob (c x) x)⁻¹ • φV i s x
    + gradient (φPV i s) x, Ψv b x⟫_ℝ + Ψp b x * pDiv (φV i s) x)) * V i s * w b) + (∑ i, ∑ b, (∫ x
    in R_ω, (⟪(mob (c x) x)⁻¹ • φVP i x + gradient (φP i) x, Ψv b x⟫_ℝ + Ψp b x * pDiv (φVP i) x))
    * P i * w b) + ((∑ i, ∑ m, ∑ b, (∫ x in R_ω, (⟪(mob (c x) x)⁻¹ • φVPGrad i m x + gradient
    (φPGrad i m) x, Ψv b x⟫_ℝ + Ψp b x * pDiv (φVPGrad i m) x)) * G i m * w b) + (∑ i, ∑ b, (∫ x in
    R_ω, (-(φC i x * Ψv b x 0) + ⟪(mob (c x) x)⁻¹ • φVC i x, Ψv b x⟫_ℝ + Ψp b x * pDiv (φVC i) x))
    * C i * w b)) := by
  let αT := ((Fin N_p × Fin d) ⊕ Fin N_p) ⊕ ((Fin N_p × Fin d) ⊕ Fin N_c)
  let u : αT → ℝ := Sum.elim (Sum.elim (fun p ↦ V p.1 p.2) P) (Sum.elim (fun p ↦ G p.1 p.2) C)
  let Φv : αT → Euc(d) → Euc(d) := Sum.elim (Sum.elim (fun p ↦ φV p.1 p.2) φVP) (Sum.elim (fun p ↦
    φVPGrad p.1 p.2) φVC)
  let Φp : αT → Euc(d) → ℝ := Sum.elim (Sum.elim (fun p ↦ φPV p.1 p.2) φP) (Sum.elim (fun p ↦
    φPGrad p.1 p.2) (fun _ _ ↦ 0))
  let Φc : αT → Euc(d) → ℝ := Sum.elim (Sum.elim (fun _ _ ↦ 0) (fun _ _ ↦ 0)) (Sum.elim (fun _ _ ↦
    0) φC)
  have hgrad0 : ∀ x : Euc(d), gradient (fun _ : Euc(d) ↦ (0 : ℝ)) x = 0 := fun _ ↦ by
    simp [gradient]
  have hpair := integral_rve_sum_pair (α := αT) (β := β) hR u w Φv Φp Φc Ψv Ψp
    (v_fn := fun y ↦ (∑ i, ∑ s, V i s • φV i s y) + (∑ i, P i • φVP i y) +
      (∑ i, ∑ m, G i m • φVPGrad i m y) + (∑ i, C i • φVC i y))
    (p_fn := fun y ↦ (∑ i, ∑ s, V i s * φPV i s y) + (∑ i, P i * φP i y) +
      (∑ i, ∑ m, G i m * φPGrad i m y))
    (fun y ↦ by simp [αT, u, Φv, Fintype.sum_sum_type, Fintype.sum_prod_type, add_assoc])
    (fun y ↦ by simp [αT, u, Φp, Fintype.sum_sum_type, Fintype.sum_prod_type, add_assoc])
    (by rintro ((⟨i, s⟩ | i) | (⟨i, m⟩ | i)) <;> [exact hφV i s; exact hφVP i; exact hφVPG i m;
      exact hφVC i])
    (by rintro ((⟨i, s⟩ | i) | (⟨i, m⟩ | i)) <;> [exact hφPV i s; exact hφP i; exact hφPG i m;
      exact fun x _ ↦ differentiableAt_const 0])
    (by rintro ((⟨i, s⟩ | i) | (⟨i, m⟩ | i)) b
        · simpa [Φv, Φp, Φc] using hiV i s b
        · simpa [Φv, Φp, Φc] using hiP i b
        · simpa [Φv, Φp, Φc] using hiPG i m b
        · refine (hiC i b).congr_fun (fun x _ ↦ ?_) hR
          dsimp [Φv, Φp, Φc]; rw [hgrad0 x, buoyancy_inner_eq])
  have hc_sum : ∀ x, (∑ a : αT, u a * Φc a x) = ∑ i, C i * φC i x := fun x ↦ by
    simp [αT, u, Φc, Fintype.sum_sum_type]
  simp_rw [← hc_sum]; rw [hpair]
  simp only [αT, u, Φv, Φp, Φc, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl,
    Sum.elim_inr, zero_smul, sub_zero, hgrad0, buoyancy_inner_eq]
/-- **Frozen-macroscopic RVE velocity variational identity.** -/
theorem mixedVelRvePairing_frozen_eq (hR : MeasurableSet R_ω) (hvol : volume.real R_ω ≠ 0) (V W :
    Fin N_p → Fin d → ℝ) (P : Fin N_p → ℝ) (G : Fin N_p → Fin d → ℝ) (C : Fin N_c → ℝ) (hφV : ∀ i
    s, ∀ x ∈ R_ω, DifferentiableAt ℝ (φV i s) x) (hφVP : ∀ i, ∀ x ∈ R_ω, DifferentiableAt ℝ (φVP i)
    x) (hφVPG : ∀ i m, ∀ x ∈ R_ω, DifferentiableAt ℝ (φVPGrad i m) x) (hφVC : ∀ i, ∀ x ∈ R_ω,
    DifferentiableAt ℝ (φVC i) x) (hφPV : ∀ i s, ∀ x ∈ R_ω, DifferentiableAt ℝ (φPV i s) x) (hφP :
    ∀ i, ∀ x ∈ R_ω, DifferentiableAt ℝ (φP i) x) (hφPG : ∀ i m, ∀ x ∈ R_ω, DifferentiableAt ℝ
    (φPGrad i m) x) (hintV : ∀ i s j t, IntegrableOn (fun x ↦ ⟪(mob (c x) x)⁻¹ • φV i s x +
    gradient (φPV i s) x, φV j t x⟫_ℝ + φPV j t x * pDiv (φV i s) x) R_ω) (hintP : ∀ i j t,
    IntegrableOn (fun x ↦ ⟪(mob (c x) x)⁻¹ • φVP i x + gradient (φP i) x, φV j t x⟫_ℝ + φPV j t x *
    pDiv (φVP i) x) R_ω) (hintPG : ∀ i m j t, IntegrableOn (fun x ↦ ⟪(mob (c x) x)⁻¹ • φVPGrad i m
    x + gradient (φPGrad i m) x, φV j t x⟫_ℝ + φPV j t x * pDiv (φVPGrad i m) x) R_ω) (hintC : ∀ i
    j t, IntegrableOn (fun x ↦ -(φC i x * φV j t x 0) + ⟪(mob (c x) x)⁻¹ • φVC i x, φV j t x⟫_ℝ +
    φPV j t x * pDiv (φVC i) x) R_ω) : mixedVelRvePairing R_ω mob c φV φVP φVPGrad φVC φPV φP
    φPGrad φC V P G C W = volume.real R_ω * ((∑ i, ∑ j, ∑ s, ∑ t, mixedAlphaVel R_ω mob c φV φPV i
    j s t * V i s * W j t) + (∑ i, ∑ j, ∑ t, mixedBetaVel R_ω mob c φV φVP φPV φP i j t * P i * W j
    t) + (∑ i, ∑ j, ∑ m, ∑ t, mixedBetaGradVel R_ω mob c φV φVPGrad φPV φPGrad i j m t * G i m * W
    j t) + (∑ i, ∑ j, ∑ t, mixedGammaVel R_ω mob c φV φVC φPV φC i j t * C i * W j t)) := by
  have hW1 : ∀ x, (∑ j, ∑ t, W j t • φV j t x) = ∑ q : Fin N_p × Fin d, W q.1 q.2 • φV q.1 q.2 x :=
    fun x ↦ (Fintype.sum_prod_type' _).symm
  have hW2 : ∀ x, (∑ j, ∑ t, W j t * φPV j t x) = ∑ q : Fin N_p × Fin d, W q.1 q.2 * φPV q.1 q.2 x
    := fun x ↦ (Fintype.sum_prod_type' _).symm
  have hpair := frozen_trial_rve_pair (β := Fin N_p × Fin d) hR V P G C
    (fun q ↦ W q.1 q.2) (fun q ↦ φV q.1 q.2) (fun q ↦ φPV q.1 q.2)
    hφV hφVP hφVPG hφVC hφPV hφP hφPG
    (fun i s q ↦ hintV i s q.1 q.2) (fun i q ↦ hintP i q.1 q.2)
    (fun i m q ↦ hintPG i m q.1 q.2) (fun i q ↦ hintC i q.1 q.2)
  rw [mixedVelRvePairing_def]; simp_rw [hW1, hW2]; rw [hpair]
  simp only [Fintype.sum_prod_type, mixedAlphaVel_def, mixedBetaVel_def, mixedBetaGradVel_def,
    mixedGammaVel_def, mul_add, Finset.mul_sum]
  have hcancel : ∀ r a b : ℝ, volume.real R_ω * ((volume.real R_ω)⁻¹ * r * a * b) = r * a * b :=
    fun r a b ↦ by field_simp [hvol]
  simp_rw [hcancel]
  have s2 : ∀ f : Fin N_p → Fin d → Fin N_p → Fin d → ℝ, (∑ i, ∑ s, ∑ j, ∑ t, f i s j t) = ∑ i, ∑
    j, ∑ s, ∑ t, f i s j t := fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [s2, s2]; abel
/-- **Frozen-macroscopic RVE pressure variational identity.** -/
theorem mixedPressRvePairing_frozen_eq (hR : MeasurableSet R_ω) (hvol : volume.real R_ω ≠ 0) (V :
    Fin N_p → Fin d → ℝ) (P Q : Fin N_p → ℝ) (G H : Fin N_p → Fin d → ℝ) (C : Fin N_c → ℝ) (hφV : ∀
    i s, ∀ x ∈ R_ω, DifferentiableAt ℝ (φV i s) x) (hφVP : ∀ i, ∀ x ∈ R_ω, DifferentiableAt ℝ (φVP
    i) x) (hφVPG : ∀ i m, ∀ x ∈ R_ω, DifferentiableAt ℝ (φVPGrad i m) x) (hφVC : ∀ i, ∀ x ∈ R_ω,
    DifferentiableAt ℝ (φVC i) x) (hφPV : ∀ i s, ∀ x ∈ R_ω, DifferentiableAt ℝ (φPV i s) x) (hφP :
    ∀ i, ∀ x ∈ R_ω, DifferentiableAt ℝ (φP i) x) (hφPG : ∀ i m, ∀ x ∈ R_ω, DifferentiableAt ℝ
    (φPGrad i m) x) (hintVP : ∀ i s j, IntegrableOn (fun x ↦ ⟪(mob (c x) x)⁻¹ • φV i s x + gradient
    (φPV i s) x, φVP j x⟫_ℝ + φP j x * pDiv (φV i s) x) R_ω) (hintVG : ∀ i s j n, IntegrableOn (fun
    x ↦ ⟪(mob (c x) x)⁻¹ • φV i s x + gradient (φPV i s) x, φVPGrad j n x⟫_ℝ + φPGrad j n x * pDiv
    (φV i s) x) R_ω) (hintPP : ∀ i j, IntegrableOn (fun x ↦ ⟪(mob (c x) x)⁻¹ • φVP i x + gradient
    (φP i) x, φVP j x⟫_ℝ + φP j x * pDiv (φVP i) x) R_ω) (hintPG : ∀ i j n, IntegrableOn (fun x ↦
    ⟪(mob (c x) x)⁻¹ • φVP i x + gradient (φP i) x, φVPGrad j n x⟫_ℝ + φPGrad j n x * pDiv (φVP i)
    x) R_ω) (hintGP : ∀ i m j, IntegrableOn (fun x ↦ ⟪(mob (c x) x)⁻¹ • φVPGrad i m x + gradient
    (φPGrad i m) x, φVP j x⟫_ℝ + φP j x * pDiv (φVPGrad i m) x) R_ω) (hintGG : ∀ i m j n,
    IntegrableOn (fun x ↦ ⟪(mob (c x) x)⁻¹ • φVPGrad i m x + gradient (φPGrad i m) x, φVPGrad j n
    x⟫_ℝ + φPGrad j n x * pDiv (φVPGrad i m) x) R_ω) (hintCP : ∀ i j, IntegrableOn (fun x ↦ -(φC i
    x * φVP j x 0) + ⟪(mob (c x) x)⁻¹ • φVC i x, φVP j x⟫_ℝ + φP j x * pDiv (φVC i) x) R_ω) (hintCG
    : ∀ i j n, IntegrableOn (fun x ↦ -(φC i x * φVPGrad j n x 0) + ⟪(mob (c x) x)⁻¹ • φVC i x,
    φVPGrad j n x⟫_ℝ + φPGrad j n x * pDiv (φVC i) x) R_ω) : mixedPressRvePairing R_ω mob c φV φVP
    φVPGrad φVC φPV φP φPGrad φC V P G C Q H = volume.real R_ω * ((∑ i, ∑ j, ∑ s, mixedAlphaPress
    R_ω mob c φV φVP φPV φP i j s * V i s * Q j) + (∑ i, ∑ j, ∑ s, ∑ n, mixedAlphaPressGrad R_ω mob
    c φV φVPGrad φPV φPGrad i j s n * V i s * H j n) + (∑ i, ∑ j, mixedBetaPress R_ω mob c φVP φP i
    j * P i * Q j) + (∑ i, ∑ j, ∑ n, mixedBetaBarPress R_ω mob c φVP φVPGrad φP φPGrad i j n * P i
    * H j n) + (∑ i, ∑ j, ∑ m, mixedBetaGradPress R_ω mob c φVP φVPGrad φP φPGrad i j m * G i m * Q
    j) + (∑ i, ∑ j, ∑ m, ∑ n, mixedBetaGradGradPress R_ω mob c φVPGrad φPGrad i j n m * G i m * H j
    n) + (∑ i, ∑ j, mixedGammaPress R_ω mob c φVP φVC φP φC i j * C i * Q j) + (∑ i, ∑ j, ∑ n,
    mixedGammaBarPress R_ω mob c φVPGrad φVC φPGrad φC i j n * C i * H j n)) := by
  let βT := Fin N_p ⊕ (Fin N_p × Fin d)
  let w : βT → ℝ := Sum.elim Q (fun q ↦ H q.1 q.2)
  let Ψv : βT → Euc(d) → Euc(d) := Sum.elim φVP (fun q ↦ φVPGrad q.1 q.2)
  let Ψp : βT → Euc(d) → ℝ := Sum.elim φP (fun q ↦ φPGrad q.1 q.2)
  have hSv : ∀ x, (∑ b : βT, w b • Ψv b x) =
      (∑ j, Q j • φVP j x) + ∑ j, ∑ n, H j n • φVPGrad j n x := fun x ↦ by
    simp [βT, w, Ψv, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hSp : ∀ x, (∑ b : βT, w b * Ψp b x) =
      (∑ j, Q j * φP j x) + ∑ j, ∑ n, H j n * φPGrad j n x := fun x ↦ by
    simp [βT, w, Ψp, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hpair := frozen_trial_rve_pair (β := βT) hR V P G C w Ψv Ψp
    hφV hφVP hφVPG hφVC hφPV hφP hφPG
    (fun i s b ↦ Sum.casesOn b (fun j ↦ hintVP i s j) (fun q ↦ hintVG i s q.1 q.2))
    (fun i b ↦ Sum.casesOn b (fun j ↦ hintPP i j) (fun q ↦ hintPG i q.1 q.2))
    (fun i m b ↦ Sum.casesOn b (fun j ↦ hintGP i m j) (fun q ↦ hintGG i m q.1 q.2))
    (fun i b ↦ Sum.casesOn b (fun j ↦ hintCP i j) (fun q ↦ hintCG i q.1 q.2))
  rw [mixedPressRvePairing_def]; simp_rw [← hSv, ← hSp]; rw [hpair]
  simp only [βT, w, Ψv, Ψp, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl,
    Sum.elim_inr, mixedAlphaPress_def, mixedAlphaPressGrad_def, mixedBetaPress_def,
    mixedBetaBarPress_def, mixedBetaGradPress_def, mixedBetaGradGradPress_def, mixedGammaPress_def,
    mixedGammaBarPress_def, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
  have hcancel : ∀ r a b : ℝ, volume.real R_ω * ((volume.real R_ω)⁻¹ * r * a * b) = r * a * b :=
    fun r a b ↦ by field_simp [hvol]
  simp_rw [hcancel]
  have s1 : ∀ f : Fin N_p → Fin d → Fin N_p → ℝ, (∑ i, ∑ s, ∑ j, f i s j) = ∑ i, ∑ j, ∑ s, f i s j
    := fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have s2 : ∀ f : Fin N_p → Fin d → Fin N_p → Fin d → ℝ, (∑ i, ∑ s, ∑ j, ∑ n, f i s j n) = ∑ i, ∑
    j, ∑ s, ∑ n, f i s j n := fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [s1, s2, s1, s2]; abel
end FrozenExpansion
end MixedRveProperties
end Papers.arxiv_2511_11874
end
