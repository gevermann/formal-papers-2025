module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios Kastis, Derek Kitson, "The
   Rigid Unit Mode spectrum for symmetric frameworks", arXiv:2503.22457,
   https://arxiv.org/abs/2503.22457. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22457.GainFramework
public import Papers.arxiv_2503_22457.TwistedIntertwiners

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.GroupTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Twisted Almost Periodic Flexes and Characterizations of Almost Periodic Rigidity

This module formalizes Section 4.6 of the paper under standard Lean axioms. For a $\Gamma$-gain
framework $\mathcal{G}_0 = (G_0, m, \varphi, \tau)$, we introduce the Banach space
$\mathcal{T}(\mathcal{G}_0)$ of twisted almost periodic flexes, prove that the RUM spectrum
$\Omega(\mathcal{G}_0)$ coincides with the union of Bohr–Fourier spectra
$\bigcup_{g \in \mathcal{T}(\mathcal{G}_0)} \Lambda(T_{\tilde{\tau}}^{-1} g)$ while each
Fourier mode $z(\chi, \widehat{h}(\chi))$ is a bounded infinitesimal flex, deduce finite-spectrum
Fourier decomposition and dimension formulas for $\mathcal{T}(\mathcal{G}_0)$, characterize when
every twisted almost periodic flex is a translation, and specialize to pure-translation periodic
frameworks where $d\tau$ is trivial.

## Main declarations

- `GainFramework.twistedAPFlexSubmodule`, `GainFramework.IsTwistedAPFlex`,
  `GainFramework.twistedAPFlexSubmodule_isClosed`, `GainFramework.untwistAP`,
  `GainFramework.chiSymVec_mem_twistedAPFlexSubmodule`,
  `GainFramework.translationSubmodule_le_twistedAPFlexSubmodule`:
  the Banach space $\mathcal{T}(\mathcal{G}_0)$ of twisted almost periodic flexes, the untwisting
  map $T_{\tilde{\tau}}^{-1} : \mathcal{T}(\mathcal{G}_0) \to \mathrm{AP}(\Gamma, X^{V_0})$, and
  containment of $\chi$-symmetric flexes and translations.
- `GainFramework.chiSymVec_apFourierCoeff_isBoundedInfinitesimalFlex`,
  `GainFramework.apFourierCoeff_mem_ker_orbitMatrix`,
  `GainFramework.bohrFourierSpectrum_untwistAP_subset_rumSpectrum`,
  `GainFramework.rumSpectrum_eq_iUnion_bohrFourierSpectrum`:
  Bohr–Fourier spectral characterization of the RUM spectrum $\Omega(\mathcal{G}_0)$.
- `GainFramework.twistedAPFlex_eq_sum_chiSymVec_of_finite_rumSpectrum`,
  `GainFramework.twistedAPFlexEquivPiKer`,
  `GainFramework.finrank_twistedAPFlexSubmodule_eq_sum_finrank_ker_orbitMatrix`:
  finite-spectrum Fourier expansion, linear isomorphism with $\prod_{\chi \in \Omega(\mathcal{G}_0)}
  \ker O_{\mathcal{G}_0}(\chi)$, and dimension formula for $\mathcal{T}(\mathcal{G}_0)$.
- `GainFramework.twistedAPFlex_subset_translation_iff`,
  `GainFramework.twistedAPFlexSubmodule_eq_translationSubmodule_iff`:
  characterization of when every twisted almost periodic flex is a translation.
- `jointSpectralPoints_eq_singleton_one_of_dτ_eq_one`,
  `GainFramework.twistedAPFlex_subset_translation_iff_of_dτ_eq_one`,
  `GainFramework.twistedAPFlexSubmodule_eq_translationSubmodule_iff_of_dτ_eq_one`:
  specialization to pure-translation representations with $d\tau(\Gamma) = \{I\}$.

## Source correspondence

In `The_Rigid_Unit_Mode_spectrum_for_symmetric_frameworks.tex`
(Section 4.6, lines 1215–1277):
- Definition of $\mathcal{T}(\mathcal{G}_0)$ and inclusions of translations and $\chi$-symmetric
  flexes (lines 1215–1225): `GainFramework.twistedAPFlexSubmodule`,
  `GainFramework.IsTwistedAPFlex`, `GainFramework.twistedAPFlexSubmodule_isClosed`,
  `GainFramework.untwistAP`, `GainFramework.chiSymVec_mem_twistedAPFlexSubmodule`,
  `GainFramework.translationSubmodule_le_twistedAPFlexSubmodule`.
- Theorem 4.8 (`\label{t:bohr}`, lines 1228–1244):
  `GainFramework.chiSymVec_apFourierCoeff_isBoundedInfinitesimalFlex`,
  `GainFramework.apFourierCoeff_mem_ker_orbitMatrix`,
  `GainFramework.bohrFourierSpectrum_untwistAP_subset_rumSpectrum`,
  `GainFramework.rumSpectrum_eq_iUnion_bohrFourierSpectrum` (plus finite-spectrum corollaries
  `GainFramework.twistedAPFlex_eq_sum_chiSymVec_of_finite_rumSpectrum` and
  `GainFramework.finrank_twistedAPFlexSubmodule_eq_sum_finrank_ker_orbitMatrix`).
- Theorem 4.9 (`\label{t:apr}`, lines 1246–1266):
  `GainFramework.twistedAPFlex_subset_translation_iff`,
  `GainFramework.twistedAPFlexSubmodule_eq_translationSubmodule_iff`.
- Remark 4.10 (lines 1268–1277): `jointSpectralPoints_eq_singleton_one_of_dτ_eq_one`,
  `GainFramework.twistedAPFlex_subset_translation_iff_of_dτ_eq_one`,
  `GainFramework.twistedAPFlexSubmodule_eq_translationSubmodule_iff_of_dτ_eq_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

open BoundedContinuousFunction Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2503_22457

/-! ### The Banach space $\mathcal{T}(\mathcal{G}_0)$ of twisted almost periodic flexes -/

section TwistedAPFlexes

variable {Γ V₀ E₀ X Y : Type*} [AddCommGroup Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
variable [Fintype V₀] [Fintype E₀]
variable [NormedAddCommGroup X] [InnerProductSpace ℂ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

/-- The $\mathbb{C}$-subspace $\mathcal{T}(\mathcal{G}_0)$ of twisted almost periodic flexes of a
$\Gamma$-gain framework $\mathcal{G}_0$, consisting of all $\tilde{\tau}$-twisted almost periodic
bounded infinitesimal flexes. -/
def GainFramework.twistedAPFlexSubmodule (𝒢₀ : GainFramework Γ V₀ E₀ X Y) :
    Submodule ℂ (Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X)) :=
  twistedAPSubmodule (tildeTau V₀ 𝒢₀.τ) ⊓ 𝒢₀.boundedInfinitesimalFlexSubmodule

theorem GainFramework.twistedAPFlexSubmodule_def (𝒢₀ : GainFramework Γ V₀ E₀ X Y) :
    𝒢₀.twistedAPFlexSubmodule =
      twistedAPSubmodule (tildeTau V₀ 𝒢₀.τ) ⊓ 𝒢₀.boundedInfinitesimalFlexSubmodule := by rfl

/-- Predicate stating that $f \in \ell^\infty(\Gamma, X^{V_0})$ is a twisted almost periodic flex
of $\mathcal{G}_0$. -/
abbrev GainFramework.IsTwistedAPFlex (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    (f : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X)) : Prop :=
  f ∈ 𝒢₀.twistedAPFlexSubmodule

@[simp, grind =]
theorem GainFramework.mem_twistedAPFlexSubmodule_iff (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    {f : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X)} :
    f ∈ 𝒢₀.twistedAPFlexSubmodule ↔
      IsTwistedAlmostPeriodic (tildeTau V₀ 𝒢₀.τ) f ∧ 𝒢₀.IsBoundedInfinitesimalFlex f := by
  rw [twistedAPFlexSubmodule_def, Submodule.mem_inf, isTwistedAlmostPeriodic_def,
    𝒢₀.mem_boundedInfinitesimalFlexSubmodule_iff]

theorem GainFramework.isTwistedAPFlex_iff (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    {f : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X)} :
    𝒢₀.IsTwistedAPFlex f ↔
      IsTwistedAlmostPeriodic (tildeTau V₀ 𝒢₀.τ) f ∧ 𝒢₀.IsBoundedInfinitesimalFlex f :=
  𝒢₀.mem_twistedAPFlexSubmodule_iff

/-- The space $\ker \tilde{C}(\mathcal{G}_0)$ of bounded infinitesimal flexes is closed in
$\ell^\infty(\Gamma, X^{V_0})$. -/
theorem GainFramework.boundedInfinitesimalFlexSubmodule_isClosed (𝒢₀ : GainFramework Γ V₀ E₀ X Y) :
    IsClosed (𝒢₀.boundedInfinitesimalFlexSubmodule : Set (Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X))) := by
  have hpre : (𝒢₀.boundedInfinitesimalFlexSubmodule : Set (Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X))) =
      𝒢₀.gainFrameworkOp ⁻¹' {(0 : Γ →ᵇ PiLp 2 (fun _ : E₀ ↦ Y))} := by
    ext f
    simp [SetLike.mem_coe]
  rw [hpre]
  exact isClosed_singleton.preimage 𝒢₀.gainFrameworkOp.continuous

/-- The space $\mathcal{T}(\mathcal{G}_0)$ of twisted almost periodic flexes is closed in
$\ell^\infty(\Gamma, X^{V_0})$. -/
theorem GainFramework.twistedAPFlexSubmodule_isClosed (𝒢₀ : GainFramework Γ V₀ E₀ X Y) :
    IsClosed (𝒢₀.twistedAPFlexSubmodule : Set (Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X))) := by
  rw [𝒢₀.twistedAPFlexSubmodule_def, Submodule.coe_inf]
  exact (twistedAPSubmodule_isClosed (tildeTau V₀ 𝒢₀.τ)).inter
    𝒢₀.boundedInfinitesimalFlexSubmodule_isClosed

instance instCompleteSpaceTwistedAPFlexSubmodule [CompleteSpace X]
    (𝒢₀ : GainFramework Γ V₀ E₀ X Y) : CompleteSpace 𝒢₀.twistedAPFlexSubmodule :=
  𝒢₀.twistedAPFlexSubmodule_isClosed.completeSpace_coe

instance instCompleteSpaceTwistedAPFlexSubmoduleFiniteDimensional [FiniteDimensional ℂ X]
    (𝒢₀ : GainFramework Γ V₀ E₀ X Y) : CompleteSpace 𝒢₀.twistedAPFlexSubmodule := by
  have : CompleteSpace X := FiniteDimensional.completeSpace ℂ X
  infer_instance

/-- The untwisting map $g \mapsto T_{\tilde{\tau}}^{-1} g$ from $\mathcal{T}(\mathcal{G}_0)$ into
$\mathrm{AP}(\Gamma, X^{V_0})$. -/
def GainFramework.untwistAP (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    (g : 𝒢₀.twistedAPFlexSubmodule) :
    almostPeriodicSubmodule Γ (PiLp 2 (fun _ : V₀ ↦ X)) :=
  ⟨(twistIso (tildeTau V₀ 𝒢₀.τ)).symm (g : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X)),
    (mem_twistedAPSubmodule_iff_symm_mem (tildeTau V₀ 𝒢₀.τ) g.1).mp
      ((𝒢₀.mem_twistedAPFlexSubmodule_iff).mp g.2).1⟩

theorem GainFramework.untwistAP_def (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    (g : 𝒢₀.twistedAPFlexSubmodule) :
    𝒢₀.untwistAP g =
      ⟨(twistIso (tildeTau V₀ 𝒢₀.τ)).symm (g : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X)),
        (mem_twistedAPSubmodule_iff_symm_mem (tildeTau V₀ 𝒢₀.τ) g.1).mp
          ((𝒢₀.mem_twistedAPFlexSubmodule_iff).mp g.2).1⟩ := by rfl

@[simp, grind =]
theorem GainFramework.untwistAP_coe (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    (g : 𝒢₀.twistedAPFlexSubmodule) :
    ((𝒢₀.untwistAP g : almostPeriodicSubmodule Γ (PiLp 2 (fun _ : V₀ ↦ X))) :
        Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X)) =
      (twistIso (tildeTau V₀ 𝒢₀.τ)).symm (g : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X)) := by rfl

@[grind =]
theorem GainFramework.twistIso_untwistAP (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    (g : 𝒢₀.twistedAPFlexSubmodule) :
    twistIso (tildeTau V₀ 𝒢₀.τ)
        ((𝒢₀.untwistAP g : almostPeriodicSubmodule Γ (PiLp 2 (fun _ : V₀ ↦ X))) :
          Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X)) =
      (g : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X)) := by
  rw [𝒢₀.untwistAP_coe, LinearIsometryEquiv.apply_symm_apply]

@[simp]
theorem GainFramework.untwistAP_zero (𝒢₀ : GainFramework Γ V₀ E₀ X Y) :
    𝒢₀.untwistAP 0 = 0 := by
  ext γ
  simp

@[simp]
theorem GainFramework.untwistAP_add (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    (g₁ g₂ : 𝒢₀.twistedAPFlexSubmodule) :
    𝒢₀.untwistAP (g₁ + g₂) = 𝒢₀.untwistAP g₁ + 𝒢₀.untwistAP g₂ := by
  ext γ
  simp

@[simp]
theorem GainFramework.untwistAP_smul (𝒢₀ : GainFramework Γ V₀ E₀ X Y) (c : ℂ)
    (g : 𝒢₀.twistedAPFlexSubmodule) :
    𝒢₀.untwistAP (c • g) = c • 𝒢₀.untwistAP g := by
  ext γ
  simp

theorem GainFramework.untwistAP_injective (𝒢₀ : GainFramework Γ V₀ E₀ X Y) :
    Function.Injective 𝒢₀.untwistAP := by
  intro g₁ g₂ h
  apply Subtype.ext
  have h1 := congrArg (fun u : almostPeriodicSubmodule Γ (PiLp 2 (fun _ : V₀ ↦ X)) ↦
    twistIso (tildeTau V₀ 𝒢₀.τ) (u : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X))) h
  simpa only [𝒢₀.twistIso_untwistAP] using h1

omit [Fintype E₀] in
/-- Every $\chi$-symmetric vector $z(\chi, a) = T_{\tilde{\tau}}(\chi \otimes a)$ is a
$\tilde{\tau}$-twisted almost periodic function. -/
theorem GainFramework.chiSymVec_mem_twistedAPSubmodule (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    (χ : PontryaginDual (Multiplicative Γ)) (a : PiLp 2 (fun _ : V₀ ↦ X)) :
    𝒢₀.chiSymVec χ a ∈ twistedAPSubmodule (tildeTau V₀ 𝒢₀.τ) := by
  rw [𝒢₀.chiSymVec_def, twistIso_mem_twistedAPSubmodule_iff]
  exact charTensor_mem_almostPeriodic χ a

/-- Every $\chi$-symmetric flex of $\mathcal{G}_0$ belongs to $\mathcal{T}(\mathcal{G}_0)$. -/
theorem GainFramework.chiSymVec_mem_twistedAPFlexSubmodule (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    {χ : PontryaginDual (Multiplicative Γ)} {a : PiLp 2 (fun _ : V₀ ↦ X)}
    (hflex : 𝒢₀.IsChiSymFlex χ a) :
    𝒢₀.chiSymVec χ a ∈ 𝒢₀.twistedAPFlexSubmodule := by
  rw [𝒢₀.isChiSymFlex_def] at hflex
  exact (𝒢₀.mem_twistedAPFlexSubmodule_iff).mpr
    ⟨𝒢₀.chiSymVec_mem_twistedAPSubmodule χ a, hflex⟩

/-- Every translation of $\mathcal{G}_0$ is a twisted almost periodic flex of $\mathcal{G}_0$. -/
theorem GainFramework.translationSubmodule_le_twistedAPFlexSubmodule
    [FiniteDimensional ℂ X] [AddGroup.FG Γ] (𝒢₀ : GainFramework Γ V₀ E₀ X Y) :
    𝒢₀.translationSubmodule ≤ 𝒢₀.twistedAPFlexSubmodule := by
  rw [← 𝒢₀.span_isJointSpectralChiSymVec_eq_translationSubmodule, Submodule.span_le]
  intro f hf
  rw [Set.mem_ofPred_eq, 𝒢₀.isJointSpectralChiSymVec_def] at hf
  rcases hf with ⟨n, γs, hgen, μ, hμ, a, ha, rfl⟩
  exact 𝒢₀.chiSymVec_mem_twistedAPFlexSubmodule
    (𝒢₀.isChiSymFlex_jointSpectralChar_constVec hgen hμ ha)

theorem GainFramework.isTwistedAPFlex_of_isTranslation
    [FiniteDimensional ℂ X] [AddGroup.FG Γ] (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    {f : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X)} (hf : 𝒢₀.IsTranslation f) :
    𝒢₀.IsTwistedAPFlex f :=
  𝒢₀.translationSubmodule_le_twistedAPFlexSubmodule ((𝒢₀.mem_translationSubmodule_iff).mpr hf)

end TwistedAPFlexes

/-! ### Bohr–Fourier spectrum of twisted almost periodic flexes and the RUM spectrum -/

section BohrFourierRUM

variable {Γ V₀ E₀ X Y : Type*} [AddCommGroup Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
variable [Fintype V₀] [Fintype E₀]
variable [NormedAddCommGroup X] [InnerProductSpace ℂ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

/-- For every twisted almost periodic flex $T_{\tilde{\tau}} h \in \mathcal{T}(\mathcal{G}_0)$ and
every character $\chi \in \widehat{\Gamma}$, the $\chi$-symmetric vector
$z(\chi, \widehat{h}(\chi))$ is a bounded infinitesimal flex of $\mathcal{G}_0$. -/
theorem GainFramework.chiSymVec_apFourierCoeff_isBoundedInfinitesimalFlex
    [Countable Γ] [FiniteDimensional ℂ X] (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    (h : almostPeriodicSubmodule Γ (PiLp 2 (fun _ : V₀ ↦ X)))
    (hh : 𝒢₀.IsBoundedInfinitesimalFlex
      (twistIso (tildeTau V₀ 𝒢₀.τ) (h : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X))))
    (χ : PontryaginDual (Multiplicative Γ)) :
    𝒢₀.IsBoundedInfinitesimalFlex (𝒢₀.chiSymVec χ (apFourierCoeff h χ)) := by
  rw [𝒢₀.isBoundedInfinitesimalFlex_iff] at hh ⊢
  rw [𝒢₀.chiSymVec_def]
  exact (intertwiner_twisted_apply_eq_zero_iff_forall_charTensor
    (tildeTau V₀ 𝒢₀.τ) h 𝒢₀.isIntertwiner_gainFrameworkOp).mp hh χ

/-- Every Bohr–Fourier coefficient $\widehat{T_{\tilde{\tau}}^{-1} g}(\chi)$ of a twisted almost
periodic flex $g \in \mathcal{T}(\mathcal{G}_0)$ lies in $\ker O_{\mathcal{G}_0}(\chi)$. -/
theorem GainFramework.apFourierCoeff_mem_ker_orbitMatrix
    [Countable Γ] [FiniteDimensional ℂ X] (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    (g : 𝒢₀.twistedAPFlexSubmodule) (χ : PontryaginDual (Multiplicative Γ)) :
    apFourierCoeff (𝒢₀.untwistAP g) χ ∈ LinearMap.ker (𝒢₀.orbitMatrix χ).toLinearMap := by
  have hg : 𝒢₀.IsBoundedInfinitesimalFlex
      (twistIso (tildeTau V₀ 𝒢₀.τ) ((𝒢₀.untwistAP g :
        almostPeriodicSubmodule Γ (PiLp 2 (fun _ : V₀ ↦ X))) :
        Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X))) := by
    rw [𝒢₀.twistIso_untwistAP]
    exact ((𝒢₀.mem_twistedAPFlexSubmodule_iff).mp g.2).2
  have hflex : 𝒢₀.IsChiSymFlex χ (apFourierCoeff (𝒢₀.untwistAP g) χ) := by
    rw [𝒢₀.isChiSymFlex_def]
    exact 𝒢₀.chiSymVec_apFourierCoeff_isBoundedInfinitesimalFlex (𝒢₀.untwistAP g) hg χ
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  exact (𝒢₀.isChiSymFlex_iff).mp hflex

/-- For every twisted almost periodic flex $g \in \mathcal{T}(\mathcal{G}_0)$, the Bohr–Fourier
spectrum $\Lambda(T_{\tilde{\tau}}^{-1} g)$ is contained in the RUM spectrum
$\Omega(\mathcal{G}_0)$. -/
theorem GainFramework.bohrFourierSpectrum_untwistAP_subset_rumSpectrum
    [Countable Γ] [FiniteDimensional ℂ X] (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    (g : 𝒢₀.twistedAPFlexSubmodule) :
    bohrFourierSpectrum (𝒢₀.untwistAP g) ⊆ 𝒢₀.rumSpectrum := by
  intro χ hχ
  rw [mem_bohrFourierSpectrum_iff] at hχ
  rw [𝒢₀.mem_rumSpectrum_iff]
  exact ⟨apFourierCoeff (𝒢₀.untwistAP g) χ, hχ, 𝒢₀.apFourierCoeff_mem_ker_orbitMatrix g χ⟩

/-- The RUM spectrum $\Omega(\mathcal{G}_0)$ equals the union of the Bohr–Fourier spectra
$\Lambda(T_{\tilde{\tau}}^{-1} g)$ over all twisted almost periodic flexes
$g \in \mathcal{T}(\mathcal{G}_0)$. -/
theorem GainFramework.rumSpectrum_eq_iUnion_bohrFourierSpectrum
    [Countable Γ] [FiniteDimensional ℂ X] (𝒢₀ : GainFramework Γ V₀ E₀ X Y) :
    𝒢₀.rumSpectrum =
      ⋃ g : 𝒢₀.twistedAPFlexSubmodule, bohrFourierSpectrum (𝒢₀.untwistAP g) := by
  refine Subset.antisymm ?_ (iUnion_subset 𝒢₀.bohrFourierSpectrum_untwistAP_subset_rumSpectrum)
  intro χ hχ
  rw [𝒢₀.mem_rumSpectrum_iff] at hχ
  obtain ⟨a, ha_ne, ha_ker⟩ := hχ
  let g : 𝒢₀.twistedAPFlexSubmodule :=
    ⟨𝒢₀.chiSymVec χ a, 𝒢₀.chiSymVec_mem_twistedAPFlexSubmodule ((𝒢₀.isChiSymFlex_iff).mpr ha_ker)⟩
  have huntwist : 𝒢₀.untwistAP g = charVecAP χ a := by
    ext γ
    simp [g, 𝒢₀.chiSymVec_def, charVecAP_apply]
  refine Set.mem_iUnion.mpr ⟨g, ?_⟩
  rw [huntwist]
  exact mem_bohrFourierSpectrum_charVecAP ha_ne

/-- If the RUM spectrum $\Omega(\mathcal{G}_0)$ is contained in a finite set $S$, then every
twisted almost periodic flex $g \in \mathcal{T}(\mathcal{G}_0)$ decomposes as the finite Fourier
sum $\sum_{\chi \in S} z(\chi, \widehat{T_{\tilde{\tau}}^{-1} g}(\chi))$. -/
theorem GainFramework.twistedAPFlex_eq_sum_chiSymVec_of_rumSpectrum_subset
    [Countable Γ] [FiniteDimensional ℂ X] (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    {S : Finset (PontryaginDual (Multiplicative Γ))}
    (hS : 𝒢₀.rumSpectrum ⊆ (S : Set (PontryaginDual (Multiplicative Γ))))
    (g : 𝒢₀.twistedAPFlexSubmodule) :
    (g : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X)) =
      ∑ χ ∈ S, 𝒢₀.chiSymVec χ (apFourierCoeff (𝒢₀.untwistAP g) χ) := by
  have hsub :
      bohrFourierSpectrum (𝒢₀.untwistAP g) ⊆ (S : Set (PontryaginDual (Multiplicative Γ))) :=
    (𝒢₀.bohrFourierSpectrum_untwistAP_subset_rumSpectrum g).trans hS
  have hsum := sum_charTensor_of_bohrFourierSpectrum_subset hsub
  have htw := congrArg (twistIso (tildeTau V₀ 𝒢₀.τ)) hsum
  rw [𝒢₀.twistIso_untwistAP, map_sum] at htw
  simp_rw [← 𝒢₀.chiSymVec_def] at htw
  exact htw

/-- Finite-spectrum Fourier inversion for twisted almost periodic flexes when
$\Omega(\mathcal{G}_0)$ is finite. -/
theorem GainFramework.twistedAPFlex_eq_sum_chiSymVec_of_finite_rumSpectrum
    [Countable Γ] [FiniteDimensional ℂ X] (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    (hfin : 𝒢₀.rumSpectrum.Finite) (g : 𝒢₀.twistedAPFlexSubmodule) :
    (g : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X)) =
      ∑ χ ∈ hfin.toFinset, 𝒢₀.chiSymVec χ (apFourierCoeff (𝒢₀.untwistAP g) χ) :=
  𝒢₀.twistedAPFlex_eq_sum_chiSymVec_of_rumSpectrum_subset
    (fun _ hχ ↦ hfin.mem_toFinset.mpr hχ) g

/-- When $\Omega(\mathcal{G}_0)$ is finite, $\mathcal{T}(\mathcal{G}_0)$ is spanned by the
$\chi$-symmetric flexes $z(\chi, a)$ with $\chi \in \Omega(\mathcal{G}_0)$ and
$a \in \ker O_{\mathcal{G}_0}(\chi)$. -/
theorem GainFramework.twistedAPFlexSubmodule_eq_span_chiSymVec_of_finite_rumSpectrum
    [Countable Γ] [FiniteDimensional ℂ X] (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    (hfin : 𝒢₀.rumSpectrum.Finite) :
    𝒢₀.twistedAPFlexSubmodule =
      Submodule.span ℂ
        {f : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X) |
          ∃ χ ∈ 𝒢₀.rumSpectrum,
            ∃ a ∈ LinearMap.ker (𝒢₀.orbitMatrix χ).toLinearMap,
              f = 𝒢₀.chiSymVec χ a} := by
  refine le_antisymm ?_ ?_
  · intro f hf
    let g : 𝒢₀.twistedAPFlexSubmodule := ⟨f, hf⟩
    change (g : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X)) ∈ _
    rw [𝒢₀.twistedAPFlex_eq_sum_chiSymVec_of_finite_rumSpectrum hfin g]
    refine Submodule.sum_mem _ fun χ hχ ↦ Submodule.subset_span ?_
    exact ⟨χ, hfin.mem_toFinset.mp hχ, apFourierCoeff (𝒢₀.untwistAP g) χ,
      𝒢₀.apFourierCoeff_mem_ker_orbitMatrix g χ, rfl⟩
  · rw [Submodule.span_le]
    rintro f ⟨χ, _, a, ha, rfl⟩
    exact 𝒢₀.chiSymVec_mem_twistedAPFlexSubmodule ((𝒢₀.isChiSymFlex_iff).mpr ha)

private lemma apFourierCoeff_sum_charVecAP {ι : Type*}
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [FiniteDimensional ℂ Z]
    (s : Finset ι) (χ : ι → PontryaginDual (Multiplicative Γ)) (a : ι → Z)
    (ψ : PontryaginDual (Multiplicative Γ)) [DecidablePred fun i ↦ χ i = ψ] :
    apFourierCoeff (∑ i ∈ s, charVecAP (χ i) (a i)) ψ =
      ∑ i ∈ s, if χ i = ψ then a i else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, apFourierCoeff_add, apFourierCoeff_charVecAP, ih,
      Finset.sum_insert hi]

/-- Linear isomorphism $\mathcal{T}(\mathcal{G}_0) \simeq_{\mathbb{C}}
\prod_{\chi \in \Omega(\mathcal{G}_0)} \ker O_{\mathcal{G}_0}(\chi)$ when the RUM spectrum
$\Omega(\mathcal{G}_0)$ is finite. -/
def GainFramework.twistedAPFlexEquivPiKer
    [Countable Γ] [FiniteDimensional ℂ X] (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    (hfin : 𝒢₀.rumSpectrum.Finite) :
    𝒢₀.twistedAPFlexSubmodule ≃ₗ[ℂ]
      ((χ : hfin.toFinset) → LinearMap.ker (𝒢₀.orbitMatrix χ.1).toLinearMap) where
  toFun g χ := ⟨apFourierCoeff (𝒢₀.untwistAP g) χ.1, 𝒢₀.apFourierCoeff_mem_ker_orbitMatrix g χ.1⟩
  map_add' g₁ g₂ := by
    ext χ v
    simp [𝒢₀.untwistAP_add]
  map_smul' c g := by
    ext χ v
    simp [𝒢₀.untwistAP_smul]
  invFun v :=
    ⟨∑ χ : hfin.toFinset, 𝒢₀.chiSymVec χ.1 (v χ).1,
      Submodule.sum_mem _ fun χ _ ↦
        𝒢₀.chiSymVec_mem_twistedAPFlexSubmodule ((𝒢₀.isChiSymFlex_iff).mpr (v χ).2)⟩
  left_inv g := by
    apply Subtype.ext
    change ∑ χ : hfin.toFinset, 𝒢₀.chiSymVec χ.1 (apFourierCoeff (𝒢₀.untwistAP g) χ.1) = g.1
    rw [Finset.univ_eq_attach, Finset.sum_attach hfin.toFinset
      (fun χ ↦ 𝒢₀.chiSymVec χ (apFourierCoeff (𝒢₀.untwistAP g) χ))]
    exact (𝒢₀.twistedAPFlex_eq_sum_chiSymVec_of_finite_rumSpectrum hfin g).symm
  right_inv v := by
    classical
    funext ψ
    apply Subtype.ext
    have huntwist :
        𝒢₀.untwistAP
            ⟨∑ χ : hfin.toFinset, 𝒢₀.chiSymVec χ.1 (v χ).1,
              Submodule.sum_mem _ fun χ _ ↦
                𝒢₀.chiSymVec_mem_twistedAPFlexSubmodule ((𝒢₀.isChiSymFlex_iff).mpr (v χ).2)⟩ =
          ∑ χ : hfin.toFinset, charVecAP χ.1 (v χ).1 := by
      ext γ
      rw [𝒢₀.untwistAP_coe, map_sum]
      simp [𝒢₀.chiSymVec_def, charVecAP_def]
    change apFourierCoeff _ ψ.1 = (v ψ).1
    rw [huntwist, apFourierCoeff_sum_charVecAP]
    rw [Finset.sum_eq_single ψ]
    · simp
    · intro χ _ hne
      have hne' : χ.1 ≠ ψ.1 := fun h ↦ hne (Subtype.ext h)
      simp [hne']
    · intro h
      exact absurd (Finset.mem_univ ψ) h

@[simp, grind =]
theorem GainFramework.twistedAPFlexEquivPiKer_apply
    [Countable Γ] [FiniteDimensional ℂ X] (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    (hfin : 𝒢₀.rumSpectrum.Finite) (g : 𝒢₀.twistedAPFlexSubmodule) (χ : hfin.toFinset) :
    ((𝒢₀.twistedAPFlexEquivPiKer hfin g χ : LinearMap.ker (𝒢₀.orbitMatrix χ.1).toLinearMap) :
        PiLp 2 (fun _ : V₀ ↦ X)) =
      apFourierCoeff (𝒢₀.untwistAP g) χ.1 := by rfl

@[simp, grind =]
theorem GainFramework.twistedAPFlexEquivPiKer_symm_apply
    [Countable Γ] [FiniteDimensional ℂ X] (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    (hfin : 𝒢₀.rumSpectrum.Finite)
    (v : (χ : hfin.toFinset) → LinearMap.ker (𝒢₀.orbitMatrix χ.1).toLinearMap) :
    (((𝒢₀.twistedAPFlexEquivPiKer hfin).symm v : 𝒢₀.twistedAPFlexSubmodule) :
        Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X)) =
      ∑ χ : hfin.toFinset, 𝒢₀.chiSymVec χ.1 (v χ).1 := by rfl

/-- When $\Omega(\mathcal{G}_0)$ is finite, the space $\mathcal{T}(\mathcal{G}_0)$ is
finite-dimensional over $\mathbb{C}$. -/
theorem GainFramework.finiteDimensional_twistedAPFlexSubmodule_of_finite_rumSpectrum
    [Countable Γ] [FiniteDimensional ℂ X] (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    (hfin : 𝒢₀.rumSpectrum.Finite) :
    Module.Finite ℂ 𝒢₀.twistedAPFlexSubmodule :=
  Module.Finite.equiv (𝒢₀.twistedAPFlexEquivPiKer hfin).symm

/-- Dimension formula $\dim_{\mathbb{C}} \mathcal{T}(\mathcal{G}_0) =
\sum_{\chi \in \Omega(\mathcal{G}_0)} \dim_{\mathbb{C}} \ker O_{\mathcal{G}_0}(\chi)$ when the
RUM spectrum $\Omega(\mathcal{G}_0)$ is finite. -/
theorem GainFramework.finrank_twistedAPFlexSubmodule_eq_sum_finrank_ker_orbitMatrix
    [Countable Γ] [FiniteDimensional ℂ X] (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    (hfin : 𝒢₀.rumSpectrum.Finite) :
    Module.finrank ℂ 𝒢₀.twistedAPFlexSubmodule =
      ∑ χ ∈ hfin.toFinset, Module.finrank ℂ (LinearMap.ker (𝒢₀.orbitMatrix χ).toLinearMap) := by
  rw [(𝒢₀.twistedAPFlexEquivPiKer hfin).finrank_eq, Module.finrank_pi_fintype,
    Finset.univ_eq_attach, Finset.sum_attach hfin.toFinset
      (fun χ ↦ Module.finrank ℂ (LinearMap.ker (𝒢₀.orbitMatrix χ).toLinearMap))]

end BohrFourierRUM

/-! ### Characterization of twisted almost periodic rigidity -/

section AlmostPeriodicRigidity

variable {Γ V₀ E₀ X Y : Type*} [AddCommGroup Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
variable [Fintype V₀] [Fintype E₀]
variable [NormedAddCommGroup X] [InnerProductSpace ℂ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

omit [TopologicalSpace Γ] [DiscreteTopology Γ] in
private lemma countable_of_addGroup_fg [AddGroup.FG Γ] : Countable Γ := by
  classical
  have hfg : Group.FG (Multiplicative Γ) := AddGroup.fg_iff_mul_fg.mp inferInstance
  obtain ⟨_, S, -, hS⟩ := Group.fg_iff'.mp hfg
  let φ : (S → ℤ) → Γ := fun f ↦ ∑ x : S, f x • Multiplicative.toAdd (x : Multiplicative Γ)
  have hmem_surj : ∀ g : Multiplicative Γ,
      g ∈ Subgroup.closure (S : Set (Multiplicative Γ)) →
        ∃ f : S → ℤ, φ f = Multiplicative.toAdd g := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      refine ⟨Pi.single ⟨x, hx⟩ (1 : ℤ), ?_⟩
      dsimp [φ]
      rw [Finset.sum_eq_single ⟨x, hx⟩]
      · simp
      · intro y _ hy; simp [Pi.single_eq_of_ne hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    | one =>
      exact ⟨0, by simp [φ]⟩
    | mul x y _ _ hx hy =>
      rcases hx with ⟨fx, hfx⟩
      rcases hy with ⟨fy, hfy⟩
      refine ⟨fx + fy, ?_⟩
      change ∑ z : S, (fx z + fy z) • Multiplicative.toAdd (z : Multiplicative Γ) =
        Multiplicative.toAdd x + Multiplicative.toAdd y
      simp_rw [add_zsmul, Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) hfx hfy
    | inv x _ hx =>
      rcases hx with ⟨fx, hfx⟩
      refine ⟨-fx, ?_⟩
      change ∑ z : S, (-fx z) • Multiplicative.toAdd (z : Multiplicative Γ) =
        -Multiplicative.toAdd x
      simp_rw [neg_zsmul, Finset.sum_neg_distrib]
      exact congrArg (- ·) hfx
  have hsurj : Function.Surjective φ := fun γ ↦ by
    simpa using hmem_surj (Multiplicative.ofAdd γ) (by rw [hS]; trivial)
  exact hsurj.countable

/-- Every twisted almost periodic flex of $\mathcal{G}_0$ is a translation if and only if
$\Omega(\mathcal{G}_0) = \Omega_{js}(\tau)$ and every nonzero $\chi$-symmetric flex of
$\mathcal{G}_0$ is a translation. -/
theorem GainFramework.twistedAPFlex_subset_translation_iff
    [AddGroup.FG Γ] [FiniteDimensional ℂ X] [Nonempty V₀] (𝒢₀ : GainFramework Γ V₀ E₀ X Y) :
    (∀ f ∈ 𝒢₀.twistedAPFlexSubmodule, 𝒢₀.IsTranslation f) ↔
      𝒢₀.rumSpectrum = jointSpectralPoints 𝒢₀.τ ∧
        ∀ (χ : PontryaginDual (Multiplicative Γ)) (a : PiLp 2 (fun _ : V₀ ↦ X)),
          a ≠ 0 → 𝒢₀.IsChiSymFlex χ a → 𝒢₀.IsTranslation (𝒢₀.chiSymVec χ a) := by
  have : Countable Γ := countable_of_addGroup_fg
  constructor
  · intro hall
    have hchi : ∀ (χ : PontryaginDual (Multiplicative Γ)) (a : PiLp 2 (fun _ : V₀ ↦ X)),
        a ≠ 0 → 𝒢₀.IsChiSymFlex χ a → 𝒢₀.IsTranslation (𝒢₀.chiSymVec χ a) :=
      fun χ a _ hflex ↦ hall _ (𝒢₀.chiSymVec_mem_twistedAPFlexSubmodule hflex)
    refine ⟨Subset.antisymm ?_ 𝒢₀.jointSpectralPoints_subset_rumSpectrum, hchi⟩
    intro χ hχ
    rw [𝒢₀.mem_rumSpectrum_iff] at hχ
    obtain ⟨a, ha_ne, ha_ker⟩ := hχ
    have ht : 𝒢₀.IsTranslation (𝒢₀.chiSymVec χ a) :=
      hchi χ a ha_ne ((𝒢₀.isChiSymFlex_iff).mpr ha_ker)
    exact (𝒢₀.isJointSpectralChiSymVec_of_isTranslation_chiSymVec ha_ne ht).2
  · rintro ⟨_, hchi⟩ f hf
    let g : 𝒢₀.twistedAPFlexSubmodule := ⟨f, hf⟩
    let h : almostPeriodicSubmodule Γ (PiLp 2 (fun _ : V₀ ↦ X)) := 𝒢₀.untwistAP g
    have htw_h : twistIso (tildeTau V₀ 𝒢₀.τ) (h : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X)) = f :=
      𝒢₀.twistIso_untwistAP g
    have hmode_mem : ∀ χ : PontryaginDual (Multiplicative Γ),
        𝒢₀.chiSymVec χ (apFourierCoeff h χ) ∈ 𝒢₀.translationSubmodule := by
      intro χ
      by_cases h0 : apFourierCoeff h χ = 0
      · rw [h0, 𝒢₀.chiSymVec_def, charTensor_zero, map_zero]
        exact zero_mem _
      · have hflex : 𝒢₀.IsChiSymFlex χ (apFourierCoeff h χ) :=
          (𝒢₀.isChiSymFlex_iff).mpr (𝒢₀.apFourierCoeff_mem_ker_orbitMatrix g χ)
        exact (𝒢₀.mem_translationSubmodule_iff).mpr (hchi χ _ h0 hflex)
    have hbf_mem : ∀ idx : BochnerFejerIndex Γ,
        twistIso (tildeTau V₀ 𝒢₀.τ)
          ((bochnerFejerPoly idx h :
            almostPeriodicSubmodule Γ (PiLp 2 (fun _ : V₀ ↦ X))) :
            Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X)) ∈
          𝒢₀.translationSubmodule := by
      intro idx
      obtain ⟨N, a, χ, -, hpoly⟩ := bochnerFejerPoly_eq_sum idx
      rw [hpoly h, map_sum]
      refine Submodule.sum_mem _ fun k _ ↦ ?_
      rw [map_smul, ← 𝒢₀.chiSymVec_def]
      exact Submodule.smul_mem _ (a k) (hmode_mem (χ k))
    have hfin_tr : Module.Finite ℂ 𝒢₀.translationSubmodule := by
      rw [𝒢₀.translationSubmodule_def]
      exact Module.Finite.range (translationLinearMap (X := X) Γ V₀)
    have hclosed_tr :
        IsClosed (𝒢₀.translationSubmodule : Set (Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X))) :=
      Submodule.isClosed_of_finiteDimensional 𝒢₀.translationSubmodule
    have htend :
        Tendsto
          (fun idx : BochnerFejerIndex Γ ↦
            twistIso (tildeTau V₀ 𝒢₀.τ)
              ((bochnerFejerPoly idx h :
                almostPeriodicSubmodule Γ (PiLp 2 (fun _ : V₀ ↦ X))) :
                Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X)))
          atTop (𝓝 f) := by
      rw [← htw_h]
      exact ((twistIso (tildeTau V₀ 𝒢₀.τ)).continuous.tendsto _).comp
        ((continuous_subtype_val.tendsto _).comp (tendsto_bochnerFejerPoly h))
    exact (𝒢₀.mem_translationSubmodule_iff).mp
      (hclosed_tr.mem_of_tendsto htend (Eventually.of_forall hbf_mem))

/-- Submodule-equality form of the twisted almost periodic rigidity characterization:
$\mathcal{T}(\mathcal{G}_0) = Z_{\mathcal{G}_0}$ if and only if
$\Omega(\mathcal{G}_0) = \Omega_{js}(\tau)$ and every nonzero $\chi$-symmetric flex is a
translation. -/
theorem GainFramework.twistedAPFlexSubmodule_eq_translationSubmodule_iff
    [AddGroup.FG Γ] [FiniteDimensional ℂ X] [Nonempty V₀] (𝒢₀ : GainFramework Γ V₀ E₀ X Y) :
    𝒢₀.twistedAPFlexSubmodule = 𝒢₀.translationSubmodule ↔
      𝒢₀.rumSpectrum = jointSpectralPoints 𝒢₀.τ ∧
        ∀ (χ : PontryaginDual (Multiplicative Γ)) (a : PiLp 2 (fun _ : V₀ ↦ X)),
          a ≠ 0 → 𝒢₀.IsChiSymFlex χ a → 𝒢₀.IsTranslation (𝒢₀.chiSymVec χ a) := by
  rw [← 𝒢₀.twistedAPFlex_subset_translation_iff]
  constructor
  · intro heq f hf
    rw [heq] at hf
    exact (𝒢₀.mem_translationSubmodule_iff).mp hf
  · intro hall
    refine le_antisymm ?_ 𝒢₀.translationSubmodule_le_twistedAPFlexSubmodule
    intro f hf
    exact (𝒢₀.mem_translationSubmodule_iff).mpr (hall f hf)

end AlmostPeriodicRigidity

/-! ### Pure-translation periodic frameworks ($d\tau = I$) -/

section PureTranslation

variable {Γ : Type*} [AddCommGroup Γ] [TopologicalSpace Γ]
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

/-- If the linear part $d\tau(\gamma)$ of the affine isometric representation $\tau$ is the
identity for every $\gamma \in \Gamma$ and $X$ is nontrivial, then the joint spectral point set is
the singleton $\Omega_{js}(\tau) = \{1\}$. -/
theorem jointSpectralPoints_eq_singleton_one_of_dτ_eq_one [Nontrivial X]
    {τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)}
    (hτ : ∀ g : Multiplicative Γ, dτ τ g = LinearIsometryEquiv.refl ℂ X) :
    jointSpectralPoints τ = {1} := by
  ext χ
  rw [mem_jointSpectralPoints_iff_smul_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, ha_ne, ha_eq⟩
    ext g
    have hγ := ha_eq (Multiplicative.toAdd g)
    rw [ofAdd_toAdd, hτ g, LinearIsometryEquiv.coe_refl, id_eq] at hγ
    have h1 : (χ g : ℂ) = 1 :=
      smul_left_injective ℂ ha_ne (hγ.trans (one_smul ℂ a).symm)
    rw [PontryaginDual.one_apply, Circle.coe_one]
    exact h1
  · rintro rfl
    obtain ⟨a, ha_ne⟩ := exists_ne (0 : X)
    refine ⟨a, ha_ne, fun γ ↦ ?_⟩
    rw [hτ (Multiplicative.ofAdd γ), LinearIsometryEquiv.coe_refl, id_eq,
      PontryaginDual.one_apply, Circle.coe_one, one_smul]

variable {V₀ E₀ Y : Type*} [DiscreteTopology Γ] [Fintype V₀] [Fintype E₀]
variable [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

/-- Specialization of the twisted almost periodic rigidity characterization to pure-translation
representations ($d\tau(\gamma) = I$ for all $\gamma \in \Gamma$): every twisted almost periodic
flex of $\mathcal{G}_0$ is a translation if and only if $\Omega(\mathcal{G}_0) = \{1\}$ and every
nonzero $1$-symmetric flex is a translation. -/
theorem GainFramework.twistedAPFlex_subset_translation_iff_of_dτ_eq_one
    [AddGroup.FG Γ] [FiniteDimensional ℂ X] [Nontrivial X] [Nonempty V₀]
    (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    (hτ : ∀ g : Multiplicative Γ, dτ 𝒢₀.τ g = LinearIsometryEquiv.refl ℂ X) :
    (∀ f ∈ 𝒢₀.twistedAPFlexSubmodule, 𝒢₀.IsTranslation f) ↔
      𝒢₀.rumSpectrum = {1} ∧
        ∀ a : PiLp 2 (fun _ : V₀ ↦ X),
          a ≠ 0 → 𝒢₀.IsChiSymFlex 1 a → 𝒢₀.IsTranslation (𝒢₀.chiSymVec 1 a) := by
  rw [𝒢₀.twistedAPFlex_subset_translation_iff, jointSpectralPoints_eq_singleton_one_of_dτ_eq_one hτ]
  refine and_congr_right fun hrum ↦ ⟨fun h a ha hflex ↦ h 1 a ha hflex, fun h χ a ha hflex ↦ ?_⟩
  have hχ : χ ∈ 𝒢₀.rumSpectrum := ((𝒢₀.isChiSymFlex_iff_mem_rumSpectrum_and_ker ha).mp hflex).1
  rw [hrum, Set.mem_singleton_iff] at hχ
  subst hχ
  exact h a ha hflex

/-- Submodule-equality form for pure-translation representations ($d\tau(\gamma) = I$):
$\mathcal{T}(\mathcal{G}_0) = Z_{\mathcal{G}_0}$ if and only if $\Omega(\mathcal{G}_0) = \{1\}$
and every nonzero $1$-symmetric flex is a translation. -/
theorem GainFramework.twistedAPFlexSubmodule_eq_translationSubmodule_iff_of_dτ_eq_one
    [AddGroup.FG Γ] [FiniteDimensional ℂ X] [Nontrivial X] [Nonempty V₀]
    (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    (hτ : ∀ g : Multiplicative Γ, dτ 𝒢₀.τ g = LinearIsometryEquiv.refl ℂ X) :
    𝒢₀.twistedAPFlexSubmodule = 𝒢₀.translationSubmodule ↔
      𝒢₀.rumSpectrum = {1} ∧
        ∀ a : PiLp 2 (fun _ : V₀ ↦ X),
          a ≠ 0 → 𝒢₀.IsChiSymFlex 1 a → 𝒢₀.IsTranslation (𝒢₀.chiSymVec 1 a) := by
  rw [𝒢₀.twistedAPFlexSubmodule_eq_translationSubmodule_iff,
    jointSpectralPoints_eq_singleton_one_of_dτ_eq_one hτ]
  refine and_congr_right fun hrum ↦ ⟨fun h a ha hflex ↦ h 1 a ha hflex, fun h χ a ha hflex ↦ ?_⟩
  have hχ : χ ∈ 𝒢₀.rumSpectrum := ((𝒢₀.isChiSymFlex_iff_mem_rumSpectrum_and_ker ha).mp hflex).1
  rw [hrum, Set.mem_singleton_iff] at hχ
  subst hχ
  exact h a ha hflex

end PureTranslation

end Papers.arxiv_2503_22457
