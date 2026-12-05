module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajavardhan Talashila, "Uniqueness Theorem:
   With Normal Components Specified on External Spherical Surface", arXiv:2512.18486 (v1),
   https://arxiv.org/abs/2512.18486v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18486.MultipoleEquivalence

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Proposed Electromagnetic Uniqueness Theorem on Punctured Spherical Domains

This module formalizes the proposed time-harmonic electromagnetic uniqueness theorem of
`arXiv:2512.18486v1` Section 4 and Abstract on punctured spherical domains
$V = B(0, r_0) \setminus \bigcup_{j \in S} \overline{V_j} \subset \mathbb{R}^3$. By combining the
multipole boundary-characterization bridge on $S_e = \partial B(0, r_0)$
(`matchesTangentialOn_outerSphere_of_matchesRadialOnSphere` and
`tfae_exteriorCharacterization_of_isOutgoingMultipoleOnExterior`) with the conventional uniqueness
theorems (`ConventionalUniqueness`), specifying radial $(E_r, B_r)$ on $S_e$ together with
tangential electric or magnetic traces (or PEC conditions) on each obstacle $\partial V_j$
uniquely determines $(E, H, B)$ throughout $V$, and in the exterior outgoing-expansion regime
simultaneously determines the multipole coefficients $(a_E, a_M)$ and $(E, H, B)$ on all of
$\{y \in \mathbb{R}^3 : r_0 \le \|y\|_2\}$.

We also construct explicit $C^\infty$ nontrivial joint non-vacuity witnesses (`J 0 ≠ 0`,
`E 0 ≠ 0`) on the two-obstacle punctured sphere `isPuncturedSphericalDomain_twoBalls` for both
lossy (`proposed_uniqueness_lossy_joint_nonvacuity`) and vanishing-dissipation lossless
(`proposed_uniqueness_lossless_joint_nonvacuity`) regimes.

## Main declarations

* Interior proposed uniqueness on $V$:
  `Papers.arxiv_2512_18486.proposed_uniqueness_lossy`,
  `Papers.arxiv_2512_18486.proposed_uniqueness_lossy_pec`,
  `Papers.arxiv_2512_18486.proposed_uniqueness_lossless_dissipation_limit`,
  `Papers.arxiv_2512_18486.proposed_uniqueness_lossless_dissipation_limit_pec`.
* Simultaneous interior, exterior, and multipole uniqueness:
  `Papers.arxiv_2512_18486.proposed_uniqueness_interior_exterior_lossy`,
  `Papers.arxiv_2512_18486.proposed_uniqueness_interior_exterior_lossless_dissipation_limit`,
  `Papers.arxiv_2512_18486.proposed_uniqueness_interior_exterior_lossless_pec`,
  `Papers.arxiv_2512_18486.proposed_uniqueness_lossless_asymptotic_dissipation`.
* Genuine-domain joint non-vacuity witnesses:
  `Papers.arxiv_2512_18486.proposed_uniqueness_lossy_joint_nonvacuity`,
  `Papers.arxiv_2512_18486.proposed_uniqueness_lossless_joint_nonvacuity`.

## Source correspondence

Corresponds to `Unique_J_Sphere.tex` (`arXiv:2512.18486v1`),
Abstract (lines 41--58) and Section 4 `\label{sec:Proof}` (lines 299--338).

## Formalization Notes

None (see `MultipoleEquivalence` and `PaperVectorHarmonics` for upstream Section 3 errata).
-/

public section
noncomputable section

namespace Papers.arxiv_2512_18486

open Electromagnetism Filter MeasureTheory Metric Set
open scoped ContDiff Topology

/-! ### Proposed Uniqueness Theorem in Lossy and Lossless Media -/

/-- **Proposed uniqueness theorem in homogeneous lossy simple media**: on a punctured spherical
domain $V$ satisfying `IsPuncturedSphericalDomain`, any two $C^1$ time-harmonic solutions
with $\mu_0, \sigma_0 > 0$ and $\omega \ne 0$ sharing current $J$, admitting outgoing multipole
expansions on $S_e = \partial B(0, r_0)$ at nonzero real wavenumber $k_R$, matching radial
components $(E_r, B_r)$ on $S_e$, and matching tangential electric or magnetic induction ($E$ or
$B$) traces on each interior obstacle $\partial V_j$ satisfy $E_1 = E_2$, $H_1 = H_2$, and
$B_1 = B_2$ throughout $V$. -/
theorem proposed_uniqueness_lossy {r₀ : ℝ} {ι : Type*} {S : Finset ι}
    {holes : ι → Set (EuclideanSpace ℝ (Fin 3))} {holeBundles : ι → GaussGreenBundle 3}
    (hV : IsPuncturedSphericalDomain r₀ S holes holeBundles)
    {ε₀ μ₀ σ₀ angFreq kR : ℝ} (hμ₀ : 0 < μ₀) (hσ₀ : 0 < σ₀)
    (hangFreq : angFreq ≠ 0) (hkR : kR ≠ 0)
    {Z₀ : ℂ} {aE₁ aM₁ aE₂ aM₂ : ℕ → ℤ → ℂ}
    {J : Vec3R → Vec3C} {holeComp : ι → TangentialComponent} {E₁ H₁ E₂ H₂ : Vec3R → Vec3C}
    (hE₁ : ContDiff ℝ 1 E₁) (hH₁ : ContDiff ℝ 1 H₁)
    (hE₂ : ContDiff ℝ 1 E₂) (hH₂ : ContDiff ℝ 1 H₂)
    (hM₁ : SatisfiesMaxwellEquations (puncturedSphericalVolumeR r₀ S holes)
      (simpleScalarTensor ε₀) (simpleScalarTensor μ₀) (simpleScalarTensor σ₀) J angFreq E₁ H₁)
    (hM₂ : SatisfiesMaxwellEquations (puncturedSphericalVolumeR r₀ S holes)
      (simpleScalarTensor ε₀) (simpleScalarTensor μ₀) (simpleScalarTensor σ₀) J angFreq E₂ H₂)
    (hexp₁ : IsOutgoingMultipoleExpansionOnSphere r₀ Z₀ (kR : ℂ) aE₁ aM₁ E₁ H₁)
    (hexp₂ : IsOutgoingMultipoleExpansionOnSphere r₀ Z₀ (kR : ℂ) aE₂ aM₂ E₂ H₂)
    (hrad : MatchesRadialOnSphere r₀ E₁ (magneticInductionOf μ₀ H₁)
      E₂ (magneticInductionOf μ₀ H₂))
    (hHoles : ∀ j ∈ S, MatchesTangentialOn (holeComp j) (frontier (holes j))
      (holeBundles j).outwardNormal E₁ (magneticInductionOf μ₀ H₁)
      E₂ (magneticInductionOf μ₀ H₂)) :
    EqOn E₁ E₂ (puncturedSphericalVolumeR r₀ S holes) ∧
      EqOn H₁ H₂ (puncturedSphericalVolumeR r₀ S holes) ∧
      EqOn (magneticInductionOf μ₀ H₁) (magneticInductionOf μ₀ H₂)
        (puncturedSphericalVolumeR r₀ S holes) :=
  conventional_uniqueness_lossy hV hμ₀ hσ₀ hangFreq hE₁ hH₁ hE₂ hH₂ hM₁ hM₂
    (matchesTangentialOn_outerSphere_of_matchesRadialOnSphere .electric hμ₀.ne' hkR
      hexp₁ hexp₂ hrad)
    hHoles

/-- **Proposed uniqueness theorem in homogeneous lossy media with interior PEC obstacles**:
specializes `proposed_uniqueness_lossy` to perfect electric conductor boundaries
($\nu \times E = 0$) on every $\partial V_j$. -/
theorem proposed_uniqueness_lossy_pec {r₀ : ℝ} {ι : Type*} {S : Finset ι}
    {holes : ι → Set (EuclideanSpace ℝ (Fin 3))} {holeBundles : ι → GaussGreenBundle 3}
    (hV : IsPuncturedSphericalDomain r₀ S holes holeBundles)
    {ε₀ μ₀ σ₀ angFreq kR : ℝ} (hμ₀ : 0 < μ₀) (hσ₀ : 0 < σ₀)
    (hangFreq : angFreq ≠ 0) (hkR : kR ≠ 0)
    {Z₀ : ℂ} {aE₁ aM₁ aE₂ aM₂ : ℕ → ℤ → ℂ}
    {J : Vec3R → Vec3C} {E₁ H₁ E₂ H₂ : Vec3R → Vec3C}
    (hE₁ : ContDiff ℝ 1 E₁) (hH₁ : ContDiff ℝ 1 H₁)
    (hE₂ : ContDiff ℝ 1 E₂) (hH₂ : ContDiff ℝ 1 H₂)
    (hM₁ : SatisfiesMaxwellEquations (puncturedSphericalVolumeR r₀ S holes)
      (simpleScalarTensor ε₀) (simpleScalarTensor μ₀) (simpleScalarTensor σ₀) J angFreq E₁ H₁)
    (hM₂ : SatisfiesMaxwellEquations (puncturedSphericalVolumeR r₀ S holes)
      (simpleScalarTensor ε₀) (simpleScalarTensor μ₀) (simpleScalarTensor σ₀) J angFreq E₂ H₂)
    (hexp₁ : IsOutgoingMultipoleExpansionOnSphere r₀ Z₀ (kR : ℂ) aE₁ aM₁ E₁ H₁)
    (hexp₂ : IsOutgoingMultipoleExpansionOnSphere r₀ Z₀ (kR : ℂ) aE₂ aM₂ E₂ H₂)
    (hrad : MatchesRadialOnSphere r₀ E₁ (magneticInductionOf μ₀ H₁)
      E₂ (magneticInductionOf μ₀ H₂))
    (hPEC₁ : ∀ j ∈ S, IsPECBoundaryOn (frontier (holes j)) (holeBundles j).outwardNormal E₁)
    (hPEC₂ : ∀ j ∈ S, IsPECBoundaryOn (frontier (holes j)) (holeBundles j).outwardNormal E₂) :
    EqOn E₁ E₂ (puncturedSphericalVolumeR r₀ S holes) ∧
      EqOn H₁ H₂ (puncturedSphericalVolumeR r₀ S holes) ∧
      EqOn (magneticInductionOf μ₀ H₁) (magneticInductionOf μ₀ H₂)
        (puncturedSphericalVolumeR r₀ S holes) :=
  conventional_uniqueness_lossy_pec hV hμ₀ hσ₀ hangFreq hE₁ hH₁ hE₂ hH₂ hM₁ hM₂
    (matchesTangentialOn_outerSphere_of_matchesRadialOnSphere .electric hμ₀.ne' hkR
      hexp₁ hexp₂ hrad)
    hPEC₁ hPEC₂

/-- **Proposed uniqueness theorem in homogeneous lossless media via the $\sigma \to 0^+$
dissipation limit**: any two lossless dissipation-limit solutions along $\sigma_n \to 0^+$
($\mu_0 > 0$, $\omega \ne 0$, $k_R \ne 0$) sharing impressed current $J$, admitting outgoing
multipole expansions on $S_e$, matching $(E_r, B_r)$ on $S_e$, and matching tangential $E$ or
$B$ on each $\partial V_j$ coincide throughout $V$. -/
theorem proposed_uniqueness_lossless_dissipation_limit {r₀ : ℝ} {ι : Type*} {S : Finset ι}
    {holes : ι → Set (EuclideanSpace ℝ (Fin 3))} {holeBundles : ι → GaussGreenBundle 3}
    (hV : IsPuncturedSphericalDomain r₀ S holes holeBundles)
    {outerComp : TangentialComponent} {holeComp : ι → TangentialComponent}
    {ε₀ μ₀ angFreq kR : ℝ} (hμ₀ : 0 < μ₀) (hangFreq : angFreq ≠ 0) (hkR : kR ≠ 0)
    {Z₀ : ℂ} {aE₁ aM₁ aE₂ aM₂ : ℕ → ℤ → ℂ}
    {σSeq : ℕ → ℝ} {J E₁ H₁ E₂ H₂ : Vec3R → Vec3C}
    (hLim₁ : IsLosslessDissipationLimit r₀ S holes holeBundles outerComp holeComp
      ε₀ μ₀ σSeq J angFreq E₁ H₁)
    (hLim₂ : IsLosslessDissipationLimit r₀ S holes holeBundles outerComp holeComp
      ε₀ μ₀ σSeq J angFreq E₂ H₂)
    (hexp₁ : IsOutgoingMultipoleExpansionOnSphere r₀ Z₀ (kR : ℂ) aE₁ aM₁ E₁ H₁)
    (hexp₂ : IsOutgoingMultipoleExpansionOnSphere r₀ Z₀ (kR : ℂ) aE₂ aM₂ E₂ H₂)
    (hrad : MatchesRadialOnSphere r₀ E₁ (magneticInductionOf μ₀ H₁)
      E₂ (magneticInductionOf μ₀ H₂))
    (hHoles : ∀ j ∈ S, MatchesTangentialOn (holeComp j) (frontier (holes j))
      (holeBundles j).outwardNormal E₁ (magneticInductionOf μ₀ H₁)
      E₂ (magneticInductionOf μ₀ H₂)) :
    EqOn E₁ E₂ (puncturedSphericalVolumeR r₀ S holes) ∧
      EqOn H₁ H₂ (puncturedSphericalVolumeR r₀ S holes) ∧
      EqOn (magneticInductionOf μ₀ H₁) (magneticInductionOf μ₀ H₂)
        (puncturedSphericalVolumeR r₀ S holes) :=
  conventional_uniqueness_lossless_dissipation_limit hV hμ₀ hangFreq hLim₁ hLim₂
    (matchesTangentialOn_outerSphere_of_matchesRadialOnSphere outerComp hμ₀.ne' hkR
      hexp₁ hexp₂ hrad)
    hHoles

/-- **Proposed uniqueness theorem in homogeneous lossless media with interior PEC conductors**:
specializes `proposed_uniqueness_lossless_dissipation_limit` to `IsPECBoundaryOn` obstacles
($\nu \times E = 0$) with `holeComp := fun _ ↦ .electric`. -/
theorem proposed_uniqueness_lossless_dissipation_limit_pec {r₀ : ℝ} {ι : Type*} {S : Finset ι}
    {holes : ι → Set (EuclideanSpace ℝ (Fin 3))} {holeBundles : ι → GaussGreenBundle 3}
    (hV : IsPuncturedSphericalDomain r₀ S holes holeBundles)
    {outerComp : TangentialComponent}
    {ε₀ μ₀ angFreq kR : ℝ} (hμ₀ : 0 < μ₀) (hangFreq : angFreq ≠ 0) (hkR : kR ≠ 0)
    {Z₀ : ℂ} {aE₁ aM₁ aE₂ aM₂ : ℕ → ℤ → ℂ}
    {σSeq : ℕ → ℝ} {J E₁ H₁ E₂ H₂ : Vec3R → Vec3C}
    (hLim₁ : IsLosslessDissipationLimit r₀ S holes holeBundles outerComp (fun _ ↦ .electric)
      ε₀ μ₀ σSeq J angFreq E₁ H₁)
    (hLim₂ : IsLosslessDissipationLimit r₀ S holes holeBundles outerComp (fun _ ↦ .electric)
      ε₀ μ₀ σSeq J angFreq E₂ H₂)
    (hexp₁ : IsOutgoingMultipoleExpansionOnSphere r₀ Z₀ (kR : ℂ) aE₁ aM₁ E₁ H₁)
    (hexp₂ : IsOutgoingMultipoleExpansionOnSphere r₀ Z₀ (kR : ℂ) aE₂ aM₂ E₂ H₂)
    (hrad : MatchesRadialOnSphere r₀ E₁ (magneticInductionOf μ₀ H₁)
      E₂ (magneticInductionOf μ₀ H₂))
    (hPEC₁ : ∀ j ∈ S, IsPECBoundaryOn (frontier (holes j)) (holeBundles j).outwardNormal E₁)
    (hPEC₂ : ∀ j ∈ S, IsPECBoundaryOn (frontier (holes j)) (holeBundles j).outwardNormal E₂) :
    EqOn E₁ E₂ (puncturedSphericalVolumeR r₀ S holes) ∧
      EqOn H₁ H₂ (puncturedSphericalVolumeR r₀ S holes) ∧
      EqOn (magneticInductionOf μ₀ H₁) (magneticInductionOf μ₀ H₂)
        (puncturedSphericalVolumeR r₀ S holes) :=
  proposed_uniqueness_lossless_dissipation_limit hV hμ₀ hangFreq hkR hLim₁ hLim₂
    hexp₁ hexp₂ hrad fun j hj ↦
      matchesTangentialOn_of_pec (magneticInductionOf μ₀ H₁) (magneticInductionOf μ₀ H₂)
        (hPEC₁ j hj) (hPEC₂ j hj)

/-! ### Full Interior + Exterior + Multipole Coefficient Uniqueness -/

/-- **Full interior and exterior proposed uniqueness theorem in lossy media**: with exterior
expansions `IsOutgoingMultipoleExpansionOnExterior`, matching radial $(E_r, B_r)$
on $S_e$ and tangential $E$ or $B$ on each $\partial V_j$ simultaneously implies uniqueness of
$(E, H, B)$ throughout $V$, uniqueness of $(E, H, B)$ on $\{y : r_0 \le \|y\|_2\}$, and equality
of all multipole coefficients $(a_E, a_M)$. -/
theorem proposed_uniqueness_interior_exterior_lossy {r₀ : ℝ} {ι : Type*} {S : Finset ι}
    {holes : ι → Set (EuclideanSpace ℝ (Fin 3))} {holeBundles : ι → GaussGreenBundle 3}
    (hV : IsPuncturedSphericalDomain r₀ S holes holeBundles)
    {ε₀ μ₀ σ₀ angFreq kR : ℝ} (hμ₀ : 0 < μ₀) (hσ₀ : 0 < σ₀)
    (hangFreq : angFreq ≠ 0) (hkR : kR ≠ 0)
    {Z₀ : ℂ} {aE₁ aM₁ aE₂ aM₂ : ℕ → ℤ → ℂ}
    {J : Vec3R → Vec3C} {holeComp : ι → TangentialComponent} {E₁ H₁ E₂ H₂ : Vec3R → Vec3C}
    (hE₁ : ContDiff ℝ 1 E₁) (hH₁ : ContDiff ℝ 1 H₁)
    (hE₂ : ContDiff ℝ 1 E₂) (hH₂ : ContDiff ℝ 1 H₂)
    (hM₁ : SatisfiesMaxwellEquations (puncturedSphericalVolumeR r₀ S holes)
      (simpleScalarTensor ε₀) (simpleScalarTensor μ₀) (simpleScalarTensor σ₀) J angFreq E₁ H₁)
    (hM₂ : SatisfiesMaxwellEquations (puncturedSphericalVolumeR r₀ S holes)
      (simpleScalarTensor ε₀) (simpleScalarTensor μ₀) (simpleScalarTensor σ₀) J angFreq E₂ H₂)
    (hexp₁ : IsOutgoingMultipoleExpansionOnExterior r₀ Z₀ (kR : ℂ) aE₁ aM₁ E₁ H₁)
    (hexp₂ : IsOutgoingMultipoleExpansionOnExterior r₀ Z₀ (kR : ℂ) aE₂ aM₂ E₂ H₂)
    (hrad : MatchesRadialOnSphere r₀ E₁ (magneticInductionOf μ₀ H₁)
      E₂ (magneticInductionOf μ₀ H₂))
    (hHoles : ∀ j ∈ S, MatchesTangentialOn (holeComp j) (frontier (holes j))
      (holeBundles j).outwardNormal E₁ (magneticInductionOf μ₀ H₁)
      E₂ (magneticInductionOf μ₀ H₂)) :
    (EqOn E₁ E₂ (puncturedSphericalVolumeR r₀ S holes) ∧
      EqOn H₁ H₂ (puncturedSphericalVolumeR r₀ S holes) ∧
      EqOn (magneticInductionOf μ₀ H₁) (magneticInductionOf μ₀ H₂)
        (puncturedSphericalVolumeR r₀ S holes)) ∧
    (∀ y : Vec3R, r₀ ≤ euclidNormR y →
      E₁ y = E₂ y ∧ H₁ y = H₂ y ∧
        magneticInductionOf μ₀ H₁ y = magneticInductionOf μ₀ H₂ y) ∧
    (∀ l m, 1 ≤ l → m.natAbs ≤ l → aE₁ l m = aE₂ l m ∧ aM₁ l m = aM₂ l m) := by
  have hs₁ := ((isOutgoingMultipoleExpansionOnExterior_def _ _ _ _ _ _ _).mp hexp₁).2 r₀ le_rfl
  have hs₂ := ((isOutgoingMultipoleExpansionOnExterior_def _ _ _ _ _ _ _).mp hexp₂).2 r₀ le_rfl
  have ht :=
    tfae_exteriorCharacterization_of_isOutgoingMultipoleOnExterior hμ₀.ne' hkR hexp₁ hexp₂
  exact ⟨proposed_uniqueness_lossy hV hμ₀ hσ₀ hangFreq hkR hE₁ hH₁ hE₂ hH₂ hM₁ hM₂ hs₁ hs₂ hrad
    hHoles, (ht.out 1 5).mp hrad, (ht.out 1 4).mp hrad⟩

/-- **Full interior and exterior proposed uniqueness theorem in lossless media via the
$\sigma \to 0^+$ dissipation limit**: establishes simultaneous interior, exterior, and multipole
coefficient uniqueness for dissipation-limit solutions. -/
theorem proposed_uniqueness_interior_exterior_lossless_dissipation_limit
    {r₀ : ℝ} {ι : Type*} {S : Finset ι}
    {holes : ι → Set (EuclideanSpace ℝ (Fin 3))} {holeBundles : ι → GaussGreenBundle 3}
    (hV : IsPuncturedSphericalDomain r₀ S holes holeBundles)
    {outerComp : TangentialComponent} {holeComp : ι → TangentialComponent}
    {ε₀ μ₀ angFreq kR : ℝ} (hμ₀ : 0 < μ₀) (hangFreq : angFreq ≠ 0) (hkR : kR ≠ 0)
    {Z₀ : ℂ} {aE₁ aM₁ aE₂ aM₂ : ℕ → ℤ → ℂ}
    {σSeq : ℕ → ℝ} {J E₁ H₁ E₂ H₂ : Vec3R → Vec3C}
    (hLim₁ : IsLosslessDissipationLimit r₀ S holes holeBundles outerComp holeComp
      ε₀ μ₀ σSeq J angFreq E₁ H₁)
    (hLim₂ : IsLosslessDissipationLimit r₀ S holes holeBundles outerComp holeComp
      ε₀ μ₀ σSeq J angFreq E₂ H₂)
    (hexp₁ : IsOutgoingMultipoleExpansionOnExterior r₀ Z₀ (kR : ℂ) aE₁ aM₁ E₁ H₁)
    (hexp₂ : IsOutgoingMultipoleExpansionOnExterior r₀ Z₀ (kR : ℂ) aE₂ aM₂ E₂ H₂)
    (hrad : MatchesRadialOnSphere r₀ E₁ (magneticInductionOf μ₀ H₁)
      E₂ (magneticInductionOf μ₀ H₂))
    (hHoles : ∀ j ∈ S, MatchesTangentialOn (holeComp j) (frontier (holes j))
      (holeBundles j).outwardNormal E₁ (magneticInductionOf μ₀ H₁)
      E₂ (magneticInductionOf μ₀ H₂)) :
    (EqOn E₁ E₂ (puncturedSphericalVolumeR r₀ S holes) ∧
      EqOn H₁ H₂ (puncturedSphericalVolumeR r₀ S holes) ∧
      EqOn (magneticInductionOf μ₀ H₁) (magneticInductionOf μ₀ H₂)
        (puncturedSphericalVolumeR r₀ S holes)) ∧
    (∀ y : Vec3R, r₀ ≤ euclidNormR y →
      E₁ y = E₂ y ∧ H₁ y = H₂ y ∧
        magneticInductionOf μ₀ H₁ y = magneticInductionOf μ₀ H₂ y) ∧
    (∀ l m, 1 ≤ l → m.natAbs ≤ l → aE₁ l m = aE₂ l m ∧ aM₁ l m = aM₂ l m) := by
  have hs₁ := ((isOutgoingMultipoleExpansionOnExterior_def _ _ _ _ _ _ _).mp hexp₁).2 r₀ le_rfl
  have hs₂ := ((isOutgoingMultipoleExpansionOnExterior_def _ _ _ _ _ _ _).mp hexp₂).2 r₀ le_rfl
  have ht :=
    tfae_exteriorCharacterization_of_isOutgoingMultipoleOnExterior hμ₀.ne' hkR hexp₁ hexp₂
  exact ⟨proposed_uniqueness_lossless_dissipation_limit hV hμ₀ hangFreq hkR hLim₁ hLim₂
    hs₁ hs₂ hrad hHoles, (ht.out 1 5).mp hrad, (ht.out 1 4).mp hrad⟩

/-- **Full interior and exterior proposed uniqueness theorem in lossless media with interior PEC
conductors**: establishes simultaneous interior, exterior, and multipole coefficient uniqueness
when every interior obstacle satisfies `IsPECBoundaryOn`. -/
theorem proposed_uniqueness_interior_exterior_lossless_pec
    {r₀ : ℝ} {ι : Type*} {S : Finset ι}
    {holes : ι → Set (EuclideanSpace ℝ (Fin 3))} {holeBundles : ι → GaussGreenBundle 3}
    (hV : IsPuncturedSphericalDomain r₀ S holes holeBundles)
    {outerComp : TangentialComponent}
    {ε₀ μ₀ angFreq kR : ℝ} (hμ₀ : 0 < μ₀) (hangFreq : angFreq ≠ 0) (hkR : kR ≠ 0)
    {Z₀ : ℂ} {aE₁ aM₁ aE₂ aM₂ : ℕ → ℤ → ℂ}
    {σSeq : ℕ → ℝ} {J E₁ H₁ E₂ H₂ : Vec3R → Vec3C}
    (hLim₁ : IsLosslessDissipationLimit r₀ S holes holeBundles outerComp (fun _ ↦ .electric)
      ε₀ μ₀ σSeq J angFreq E₁ H₁)
    (hLim₂ : IsLosslessDissipationLimit r₀ S holes holeBundles outerComp (fun _ ↦ .electric)
      ε₀ μ₀ σSeq J angFreq E₂ H₂)
    (hexp₁ : IsOutgoingMultipoleExpansionOnExterior r₀ Z₀ (kR : ℂ) aE₁ aM₁ E₁ H₁)
    (hexp₂ : IsOutgoingMultipoleExpansionOnExterior r₀ Z₀ (kR : ℂ) aE₂ aM₂ E₂ H₂)
    (hrad : MatchesRadialOnSphere r₀ E₁ (magneticInductionOf μ₀ H₁)
      E₂ (magneticInductionOf μ₀ H₂))
    (hPEC₁ : ∀ j ∈ S, IsPECBoundaryOn (frontier (holes j)) (holeBundles j).outwardNormal E₁)
    (hPEC₂ : ∀ j ∈ S, IsPECBoundaryOn (frontier (holes j)) (holeBundles j).outwardNormal E₂) :
    (EqOn E₁ E₂ (puncturedSphericalVolumeR r₀ S holes) ∧
      EqOn H₁ H₂ (puncturedSphericalVolumeR r₀ S holes) ∧
      EqOn (magneticInductionOf μ₀ H₁) (magneticInductionOf μ₀ H₂)
        (puncturedSphericalVolumeR r₀ S holes)) ∧
    (∀ y : Vec3R, r₀ ≤ euclidNormR y →
      E₁ y = E₂ y ∧ H₁ y = H₂ y ∧
        magneticInductionOf μ₀ H₁ y = magneticInductionOf μ₀ H₂ y) ∧
    (∀ l m, 1 ≤ l → m.natAbs ≤ l → aE₁ l m = aE₂ l m ∧ aM₁ l m = aM₂ l m) :=
  proposed_uniqueness_interior_exterior_lossless_dissipation_limit hV hμ₀ hangFreq hkR
    hLim₁ hLim₂ hexp₁ hexp₂ hrad fun j hj ↦
      matchesTangentialOn_of_pec (magneticInductionOf μ₀ H₁) (magneticInductionOf μ₀ H₂)
        (hPEC₁ j hj) (hPEC₂ j hj)

/-- **Asymptotic-dissipation interior and exterior proposed uniqueness theorem**: connects
`conventional_uniqueness_lossless_asymptotic_dissipation` with exterior radial matching via
`IsOutgoingMultipoleExpansionOnExterior` and `MatchesRadialOnSphere`. -/
theorem proposed_uniqueness_lossless_asymptotic_dissipation
    {r₀ : ℝ} {ι : Type*} {S : Finset ι}
    {holes : ι → Set (EuclideanSpace ℝ (Fin 3))} {holeBundles : ι → GaussGreenBundle 3}
    (hV : IsPuncturedSphericalDomain r₀ S holes holeBundles)
    {ε₀ μ₀ angFreq kR : ℝ} (hμ₀ : 0 < μ₀) (hangFreq : angFreq ≠ 0) (hkR : kR ≠ 0)
    {Z₀ : ℂ} {aE₁ aM₁ aE₂ aM₂ : ℕ → ℤ → ℂ}
    {σSeq : ℕ → ℝ} (hσ_pos : ∀ n, 0 < σSeq n)
    {J E₁ H₁ E₂ H₂ : Vec3R → Vec3C}
    (hE₁ : ContDiff ℝ 1 E₁) (hH₁ : ContDiff ℝ 1 H₁)
    (hE₂ : ContDiff ℝ 1 E₂) (hH₂ : ContDiff ℝ 1 H₂)
    (hM₁ : SatisfiesMaxwellEquations (puncturedSphericalVolumeR r₀ S holes)
      (simpleScalarTensor ε₀) (simpleScalarTensor μ₀) (fun _ ↦ 0) J angFreq E₁ H₁)
    (hM₂ : SatisfiesMaxwellEquations (puncturedSphericalVolumeR r₀ S holes)
      (simpleScalarTensor ε₀) (simpleScalarTensor μ₀) (fun _ ↦ 0) J angFreq E₂ H₂)
    {ESeq₁ HSeq₁ ESeq₂ HSeq₂ : ℕ → Vec3R → Vec3C}
    (hSeq : ∀ n, ContDiff ℝ 1 (ESeq₁ n) ∧ ContDiff ℝ 1 (HSeq₁ n) ∧
      ContDiff ℝ 1 (ESeq₂ n) ∧ ContDiff ℝ 1 (HSeq₂ n) ∧
      SatisfiesMaxwellEquations (puncturedSphericalVolumeR r₀ S holes)
        (simpleScalarTensor ε₀) (simpleScalarTensor μ₀) (simpleScalarTensor (σSeq n))
        J angFreq (ESeq₁ n) (HSeq₁ n) ∧
      SatisfiesMaxwellEquations (puncturedSphericalVolumeR r₀ S holes)
        (simpleScalarTensor ε₀) (simpleScalarTensor μ₀) (simpleScalarTensor (σSeq n))
        J angFreq (ESeq₂ n) (HSeq₂ n))
    (hTendE₁ : ∀ y ∈ puncturedSphericalVolumeR r₀ S holes,
      Tendsto (fun n ↦ ESeq₁ n y) atTop (𝓝 (E₁ y)))
    (hTendE₂ : ∀ y ∈ puncturedSphericalVolumeR r₀ S holes,
      Tendsto (fun n ↦ ESeq₂ n y) atTop (𝓝 (E₂ y)))
    (hFlux : Tendsto (fun n ↦
      (boundaryPoyntingFlux r₀ S holes holeBundles
        (fun y ↦ ESeq₁ n y - ESeq₂ n y) (fun y ↦ HSeq₁ n y - HSeq₂ n y)).re / σSeq n)
      atTop (𝓝 0))
    (hexp₁ : IsOutgoingMultipoleExpansionOnExterior r₀ Z₀ (kR : ℂ) aE₁ aM₁ E₁ H₁)
    (hexp₂ : IsOutgoingMultipoleExpansionOnExterior r₀ Z₀ (kR : ℂ) aE₂ aM₂ E₂ H₂)
    (hrad : MatchesRadialOnSphere r₀ E₁ (magneticInductionOf μ₀ H₁)
      E₂ (magneticInductionOf μ₀ H₂)) :
    (EqOn E₁ E₂ (puncturedSphericalVolumeR r₀ S holes) ∧
      EqOn H₁ H₂ (puncturedSphericalVolumeR r₀ S holes) ∧
      EqOn (magneticInductionOf μ₀ H₁) (magneticInductionOf μ₀ H₂)
        (puncturedSphericalVolumeR r₀ S holes)) ∧
    (∀ y : Vec3R, r₀ ≤ euclidNormR y →
      E₁ y = E₂ y ∧ H₁ y = H₂ y ∧
        magneticInductionOf μ₀ H₁ y = magneticInductionOf μ₀ H₂ y) ∧
    (∀ l m, 1 ≤ l → m.natAbs ≤ l → aE₁ l m = aE₂ l m ∧ aM₁ l m = aM₂ l m) := by
  have ht :=
    tfae_exteriorCharacterization_of_isOutgoingMultipoleOnExterior hμ₀.ne' hkR hexp₁ hexp₂
  exact ⟨conventional_uniqueness_lossless_asymptotic_dissipation hV hμ₀ hangFreq hσ_pos
      hE₁ hH₁ hE₂ hH₂ hM₁ hM₂ hSeq hTendE₁ hTendE₂ hFlux,
    (ht.out 1 5).mp hrad, (ht.out 1 4).mp hrad⟩

/-! ### Genuine-Domain Joint Non-Vacuity Witnesses -/

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private lemma continuous_euclidNormR_local : Continuous euclidNormR := by
  have hfn : euclidNormR = fun y : Vec3R ↦ ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm y‖ := by
    ext y; rw [← norm_vec3RToEuclid3, vec3RToEuclid3_def]; rfl
  rw [hfn]; exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.norm

private lemma contDiff_bump_vec3R (b : ContDiffBump (0 : E3)) :
    ContDiff ℝ 3 (fun y : Vec3R ↦ b (vec3RToEuclid3 y)) := by
  rw [show vec3RToEuclid3 = (EuclideanSpace.equiv (Fin 3) ℝ).symm from funext vec3RToEuclid3_def]
  exact (b.contDiff (n := 3)).comp (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff

private lemma contDiff_grad3DC {φ : Vec3R → ℂ} (hφ : ContDiff ℝ 3 φ) :
    ContDiff ℝ 2 (grad3DC φ) := by
  refine contDiff_pi.mpr fun j ↦ ?_
  have hfn : (fun y ↦ grad3DC φ y j) = fun y ↦ fderiv ℝ φ y (stdBasisR j) := by
    ext y; rw [grad3DC_apply, partialDerivC_def]
  rw [hfn]
  exact (ContinuousLinearMap.apply ℝ ℂ (stdBasisR j)).contDiff.comp
    (hφ.fderiv_right (by norm_num))

private lemma contDiff_curl3DC {u : Vec3R → Vec3C} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (curl3DC u) := by
  have hcomp (i j : Fin 3) : ContDiff ℝ 1 (fun y ↦ partialDerivC i (fun z ↦ u z j) y) := by
    have hproj : ContDiff ℝ 2 (fun y ↦ u y j) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).contDiff.comp hu
    rw [show (fun y ↦ partialDerivC i (fun z ↦ u z j) y) =
        fun y ↦ fderiv ℝ (fun z ↦ u z j) y (stdBasisR i) from
      funext fun y ↦ partialDerivC_def _ _ y]
    exact (ContinuousLinearMap.apply ℝ ℂ (stdBasisR i)).contDiff.comp
      (hproj.fderiv_right (by norm_num))
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i
  · simpa [curl3DC_apply_zero] using (hcomp 1 2).sub (hcomp 2 1)
  · simpa [curl3DC_apply_one] using (hcomp 2 0).sub (hcomp 0 2)
  · simpa [curl3DC_apply_two] using (hcomp 0 1).sub (hcomp 1 0)

private lemma grad3DC_congr_nhds {φ ψ : Vec3R → ℂ} {x : Vec3R} (h : φ =ᶠ[𝓝 x] ψ) :
    grad3DC φ x = grad3DC ψ x := by
  ext i; exact partialDerivC_congr_nhds h i

private lemma grad3DC_coord_zero (x : Vec3R) :
    grad3DC (fun z : Vec3R ↦ (z 0 : ℂ)) x = realToComplexVec (stdBasisR 0) := by
  let L : Vec3R →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0)
  ext i
  rw [grad3DC_apply, partialDerivC_def, realToComplexVec_apply, stdBasisR_apply]
  change fderiv ℝ L x (stdBasisR i) = _
  rw [L.hasFDerivAt.fderiv]
  simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    Complex.ofRealCLM_apply, stdBasisR_apply]
  by_cases hi : i = 0 <;> simp [hi, eq_comm]

private lemma bump_zero_outside {b : ContDiffBump (0 : E3)} {r : ℝ} (hr : b.rOut ≤ r)
    {y : Vec3R} (hy : r ≤ euclidNormR y) : b (vec3RToEuclid3 y) = 0 :=
  b.zero_of_le_dist (by rw [dist_zero_right, norm_vec3RToEuclid3]; exact hr.trans hy)

private lemma bump_one_inside {b : ContDiffBump (0 : E3)} {r : ℝ} (hr : r ≤ b.rIn)
    {y : Vec3R} (hy : euclidNormR y ≤ r) : b (vec3RToEuclid3 y) = 1 :=
  b.one_of_mem_closedBall
    (by rw [mem_closedBall_zero_iff, norm_vec3RToEuclid3]; exact hy.trans hr)

private def corePotential (b₀ : ContDiffBump (0 : E3)) (y : Vec3R) : ℂ :=
  ((b₀ (vec3RToEuclid3 y) * y 0 : ℝ) : ℂ)

private lemma contDiff_corePotential (b₀ : ContDiffBump (0 : E3)) :
    ContDiff ℝ 3 (corePotential b₀) :=
  Complex.ofRealCLM.contDiff.comp ((contDiff_bump_vec3R b₀).mul
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).contDiff)

private lemma coreGrad_eq_coord_zero (b₀ : ContDiffBump (0 : E3)) {z : Vec3R}
    (hz : euclidNormR z < b₀.rIn) :
    grad3DC (corePotential b₀) z = realToComplexVec (stdBasisR 0) := by
  have hφ : corePotential b₀ =ᶠ[𝓝 z] fun w : Vec3R ↦ (w 0 : ℂ) := by
    filter_upwards [(isOpen_lt continuous_euclidNormR_local continuous_const).mem_nhds hz]
      with w hw
    simp [corePotential, bump_one_inside (b := b₀) le_rfl hw.le]
  rw [grad3DC_congr_nhds hφ, grad3DC_coord_zero]

private lemma coreGrad_eq_zero (b₀ : ContDiffBump (0 : E3)) {y : Vec3R}
    (hy : b₀.rOut < euclidNormR y) :
    grad3DC (corePotential b₀) y = 0 := by
  have hφ : corePotential b₀ =ᶠ[𝓝 y] 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_euclidNormR_local).mem_nhds hy]
      with w hw
    simp [corePotential, bump_zero_outside (b := b₀) le_rfl hw.le]
  rw [grad3DC_congr_nhds hφ, grad3DC_zero]

private lemma isOutgoingMultipoleExpansionOnExterior_congr {r₀ : ℝ} {Z₀ k : ℂ}
    {aE aM : ℕ → ℤ → ℂ} {E₁ H₁ E₂ H₂ : Vec3R → Vec3C}
    (hexp : IsOutgoingMultipoleExpansionOnExterior r₀ Z₀ k aE aM E₁ H₁)
    (hE : ∀ y : Vec3R, r₀ ≤ euclidNormR y → E₁ y = E₂ y)
    (hH : ∀ y : Vec3R, r₀ ≤ euclidNormR y → H₁ y = H₂ y) :
    IsOutgoingMultipoleExpansionOnExterior r₀ Z₀ k aE aM E₂ H₂ := by
  rcases (isOutgoingMultipoleExpansionOnExterior_def _ _ _ _ _ _ _).mp hexp with ⟨hr₀, hsp⟩
  refine (isOutgoingMultipoleExpansionOnExterior_def _ _ _ _ _ _ _).mpr ⟨hr₀, fun r hr ↦ ?_⟩
  rcases (isOutgoingMultipoleExpansionOnSphere_def _ _ _ _ _ _ _).mp (hsp r hr) with
    ⟨hrpos, hZ, hk, hEc, hHc, hL2E, hL2H⟩
  have hsph : ∀ (f g : Vec3R → Vec3C), (∀ y, r₀ ≤ euclidNormR y → f y = g y) →
      ∀ u : sphere (0 : E3) 1, f (r • u.1.ofLp) = g (r • u.1.ofLp) := fun f g hfg u ↦
    hfg _ (by rw [euclidNormR_smul_ofLp_unitSphere hrpos u]; exact hr)
  refine (isOutgoingMultipoleExpansionOnSphere_def _ _ _ _ _ _ _).mpr
    ⟨hrpos, hZ, hk, hEc.congr (fun y hy ↦ (hE y (hr.trans_eq hy.symm)).symm),
      hHc.congr (fun y hy ↦ (hH y (hr.trans_eq hy.symm)).symm),
      hL2E.congr' (Eventually.of_forall fun _ ↦
        integral_congr_ae (Eventually.of_forall fun u ↦ by dsimp only; rw [hsph E₁ E₂ hE u])),
      hL2H.congr' (Eventually.of_forall fun _ ↦
        integral_congr_ae (Eventually.of_forall fun u ↦ by dsimp only; rw [hsph H₁ H₂ hH u]))⟩

private lemma twoBalls_frontier_norm_bounds {r₀ : ℝ} (hr₀ : 0 < r₀) (j : Fin 2) {x : E3}
    (hx : x ∈ frontier (ball
      ((![-(r₀ / 2) • EuclideanSpace.single 0 1, (r₀ / 2) • EuclideanSpace.single 0 1] :
        Fin 2 → E3) j) (r₀ / 4))) :
    r₀ / 4 ≤ euclidNormR (euclid3ToVec3R x) ∧ euclidNormR (euclid3ToVec3R x) ≤ 3 / 4 * r₀ := by
  let c : Fin 2 → E3 :=
    ![-(r₀ / 2) • EuclideanSpace.single 0 1, (r₀ / 2) • EuclideanSpace.single 0 1]
  have he_norm : ‖(EuclideanSpace.single 0 1 : E3)‖ = 1 := by simp [PiLp.norm_single]
  have hc_norm : ‖c j‖ = r₀ / 2 := by
    fin_cases j <;> simp [c, norm_smul, he_norm, abs_of_pos hr₀]
  have hdist : ‖x - c j‖ ≤ r₀ / 4 := by
    have hcl : x ∈ closedBall (c j) (r₀ / 4) := by
      rw [← closure_ball (c j) (by positivity)]; exact frontier_subset_closure hx
    rwa [mem_closedBall, dist_eq_norm] at hcl
  have hlow : r₀ / 4 ≤ ‖x‖ := by
    have htri := norm_add_le x (c j - x)
    rw [add_sub_cancel, norm_sub_rev] at htri; linarith
  have hhigh : ‖x‖ ≤ 3 / 4 * r₀ := by
    have htri := norm_add_le (x - c j) (c j)
    rw [sub_add_cancel] at htri; linarith
  rw [euclidNormR_euclid3ToVec3R]; exact ⟨hlow, hhigh⟩

private lemma twoBalls_pec_of_annulus_zero {r₀ : ℝ} (hr₀ : 0 < r₀) {E : Vec3R → Vec3C}
    (hE : ∀ y : Vec3R, r₀ / 8 < euclidNormR y → euclidNormR y < 7 / 8 * r₀ → E y = 0) :
    let c : Fin 2 → E3 :=
      ![-(r₀ / 2) • EuclideanSpace.single 0 1, (r₀ / 2) • EuclideanSpace.single 0 1]
    ∀ j ∈ (Finset.univ : Finset (Fin 2)),
      IsPECBoundaryOn (frontier (ball (c j) (r₀ / 4)))
        (ballGaussGreenBundle3 (c j) (r₀ / 4)).outwardNormal E := by
  intro c j _
  refine isPECBoundaryOn_iff.mpr fun x hx ↦ ?_
  obtain ⟨hlow, hhigh⟩ := twoBalls_frontier_norm_bounds hr₀ j hx
  rw [hE _ (by linarith) (by linarith), LinearMap.map_zero]

private lemma medium_wave_nz {ε₀ μ₀ angFreq : ℝ}
    (hε₀ : 0 < ε₀) (hμ₀ : 0 < μ₀) (hangFreq : angFreq ≠ 0) :
    let Z₀ : ℂ := ((Real.sqrt (μ₀ / ε₀) : ℝ) : ℂ)
    let kR : ℝ := angFreq * Real.sqrt (μ₀ * ε₀)
    Z₀ ≠ 0 ∧ kR ≠ 0 ∧ (kR : ℂ) ≠ 0 ∧ (kR : ℂ) * Z₀ = (angFreq : ℂ) * (μ₀ : ℂ) := by
  intro Z₀ kR
  have hs1 : Real.sqrt (μ₀ / ε₀) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hμ₀ hε₀)).ne'
  have hs2 : Real.sqrt (μ₀ * ε₀) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hμ₀ hε₀)).ne'
  refine ⟨Complex.ofReal_ne_zero.mpr hs1, mul_ne_zero hangFreq hs2,
    Complex.ofReal_ne_zero.mpr (mul_ne_zero hangFreq hs2), ?_⟩
  dsimp only [Z₀, kR]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
  rw [mul_assoc, ← Real.sqrt_mul (mul_pos hμ₀ hε₀).le,
    show μ₀ * ε₀ * (μ₀ / ε₀) = μ₀ ^ 2 by field_simp [hε₀.ne'], Real.sqrt_sq hμ₀.le]

/-- **Joint non-vacuity witness for the lossy proposed uniqueness theorem**: for arbitrary
$r_0, \varepsilon_0, \mu_0, \sigma_0 > 0$ and $\omega \ne 0$, there exist genuine two-obstacle
punctured domain geometry `isPuncturedSphericalDomain_twoBalls`, a $C^1$ (indeed $C^\infty$)
Maxwell field $(E, H)$ with impressed current $J$, PEC obstacle boundaries `IsPECBoundaryOn`,
and a nontrivial exterior outgoing electric dipole expansion ($a_E(1,0) = 1 \ne 0$) satisfying all
hypotheses of `proposed_uniqueness_lossy_pec` and `proposed_uniqueness_interior_exterior_lossy`
with $J(0) \ne 0$ and $E(0) \ne 0$. -/
theorem proposed_uniqueness_lossy_joint_nonvacuity {r₀ ε₀ μ₀ σ₀ angFreq : ℝ}
    (hr₀ : 0 < r₀) (hε₀ : 0 < ε₀) (hμ₀ : 0 < μ₀) (hσ₀ : 0 < σ₀) (hangFreq : angFreq ≠ 0) :
    ∃ (holes : Fin 2 → Set (EuclideanSpace ℝ (Fin 3)))
      (holeBundles : Fin 2 → GaussGreenBundle 3)
      (J E H : Vec3R → Vec3C) (aE aM : ℕ → ℤ → ℂ),
      let Z₀ : ℂ := ((Real.sqrt (μ₀ / ε₀) : ℝ) : ℂ)
      let kR : ℝ := angFreq * Real.sqrt (μ₀ * ε₀)
      kR ≠ 0 ∧
      IsPuncturedSphericalDomain r₀ Finset.univ holes holeBundles ∧
      (0 : Vec3R) ∈ puncturedSphericalVolumeR r₀ Finset.univ holes ∧
      J 0 ≠ 0 ∧ E 0 ≠ 0 ∧ aE 1 0 ≠ 0 ∧
      ContDiff ℝ 1 E ∧ ContDiff ℝ 1 H ∧
      SatisfiesMaxwellEquations (puncturedSphericalVolumeR r₀ Finset.univ holes)
        (simpleScalarTensor ε₀) (simpleScalarTensor μ₀) (simpleScalarTensor σ₀) J angFreq E H ∧
      (∀ j ∈ (Finset.univ : Finset (Fin 2)),
        IsPECBoundaryOn (frontier (holes j)) (holeBundles j).outwardNormal E) ∧
      IsOutgoingMultipoleExpansionOnExterior r₀ Z₀ (kR : ℂ) aE aM E H ∧
      MatchesRadialOnSphere r₀ E (magneticInductionOf μ₀ H) E (magneticInductionOf μ₀ H) := by
  let c : Fin 2 → E3 :=
    ![-(r₀ / 2) • EuclideanSpace.single 0 1, (r₀ / 2) • EuclideanSpace.single 0 1]
  let holes : Fin 2 → Set E3 := fun j ↦ ball (c j) (r₀ / 4)
  let holeBundles : Fin 2 → GaussGreenBundle 3 := fun j ↦ ballGaussGreenBundle3 (c j) (r₀ / 4)
  obtain ⟨hV, h0V⟩ := isPuncturedSphericalDomain_twoBalls hr₀
  let b₁ : ContDiffBump (0 : E3) := ⟨7 / 8 * r₀, 15 / 16 * r₀, by linarith, by linarith⟩
  let b₀ : ContDiffBump (0 : E3) := ⟨r₀ / 16, r₀ / 8, by linarith, by linarith⟩
  let η : Vec3R → ℝ := fun y ↦ 1 - b₁ (vec3RToEuclid3 y)
  let Z₀ : ℂ := ((Real.sqrt (μ₀ / ε₀) : ℝ) : ℂ)
  let kR : ℝ := angFreq * Real.sqrt (μ₀ * ε₀)
  let k : ℂ := (kR : ℂ)
  let aE : ℕ → ℤ → ℂ := fun l m ↦ if l = 1 ∧ m = 0 then 1 else 0
  let aM : ℕ → ℤ → ℂ := 0
  let Edip : Vec3R → Vec3C := multipoleElectricSum 1 Z₀ k aE aM
  let Hdip : Vec3R → Vec3C := multipoleMagneticSum 1 k aE aM
  let E : Vec3R → Vec3C := fun y ↦ (η y : ℂ) • Edip y + grad3DC (corePotential b₀) y
  let γ : ℂ := Complex.I * (angFreq : ℂ) * (μ₀ : ℂ)
  let H : Vec3R → Vec3C := fun y ↦ γ⁻¹ • curl3DC E y
  let J : Vec3R → Vec3C := fun y ↦
    curl3DC H y - (-Complex.I * (angFreq : ℂ) * (ε₀ : ℂ) + (σ₀ : ℂ)) • E y
  obtain ⟨hZ, hkR, hk, hkZ⟩ := medium_wave_nz hε₀ hμ₀ hangFreq
  have hγ : γ ≠ 0 := mul_ne_zero (mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr hangFreq)) (Complex.ofReal_ne_zero.mpr hμ₀.ne')
  have hη_cd : ContDiff ℝ 3 η := contDiff_const.sub (contDiff_bump_vec3R b₁)
  have hηEdip_cd : ContDiff ℝ 2 (fun y ↦ (η y : ℂ) • Edip y) := by
    rw [contDiff_iff_contDiffAt]; intro x
    rcases lt_or_ge (euclidNormR x) (7 / 8 * r₀) with hxlt | hxge
    · refine (contDiffAt_const (c := (0 : Vec3C))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_euclidNormR_local continuous_const).mem_nhds hxlt]
        with z hz
      simp [η, bump_one_inside (b := b₁) (r := 7 / 8 * r₀) le_rfl hz.le]
    · have hx0 : x ≠ 0 := ne_zero_of_euclidNormR_pos (by linarith)
      exact ((Complex.ofRealCLM.contDiff.comp hη_cd).contDiffAt.of_le (by norm_num)).smul
        ((contDiffAt_multipoleElectricSum 1 Z₀ hk aE aM hx0).of_le (by norm_num))
  have hE_cd2 : ContDiff ℝ 2 E := hηEdip_cd.add (contDiff_grad3DC (contDiff_corePotential b₀))
  have hE_cd1 : ContDiff ℝ 1 E := hE_cd2.of_le (by norm_num)
  have hH_cd1 : ContDiff ℝ 1 H := (contDiff_curl3DC hE_cd2).const_smul γ⁻¹
  have hE_in : ∀ z : Vec3R, euclidNormR z < r₀ / 16 → E z = realToComplexVec (stdBasisR 0) := by
    intro z hz
    have hb1 : b₁ (vec3RToEuclid3 z) = 1 :=
      bump_one_inside (b := b₁) (r := 7 / 8 * r₀) le_rfl (by linarith)
    simp [E, η, hb1, coreGrad_eq_coord_zero b₀ hz]
  have hE0 : E 0 = realToComplexVec (stdBasisR 0) :=
    hE_in 0 (by simpa [euclidNormR_zero] using hr₀)
  have hE0_ne : E 0 ≠ 0 := fun h ↦ by have := congrFun h 0; simp [hE0] at this
  have hH_nhds0 : H =ᶠ[𝓝 0] 0 := by
    have hopen : IsOpen {w : Vec3R | euclidNormR w < r₀ / 16} :=
      isOpen_lt continuous_euclidNormR_local continuous_const
    filter_upwards [hopen.mem_nhds (show euclidNormR 0 < r₀ / 16 by
        simpa [euclidNormR_zero] using hr₀)] with z hz
    have hE_nhdsz := Filter.eventuallyEq_of_mem (hopen.mem_nhds hz) hE_in
    simp [H, (curl3DC_congr_nhds hE_nhdsz).trans (curl3DC_const _ z)]
  have hcurlH0 : curl3DC H 0 = 0 := (curl3DC_congr_nhds hH_nhds0).trans (curl3DC_zero 0)
  have hJ0_ne : J 0 ≠ 0 := by
    intro h0
    have hc := congrArg (fun v : Vec3C ↦ (v 0).re) h0
    simp only [J, hcurlH0, hE0, Pi.zero_apply, Pi.sub_apply, zero_sub, Pi.smul_apply,
      realToComplexVec_apply, stdBasisR_apply, ite_true, Complex.ofReal_one, smul_eq_mul, mul_one,
      Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at hc
    linarith
  have hMax : SatisfiesMaxwellEquations (puncturedSphericalVolumeR r₀ Finset.univ holes)
      (simpleScalarTensor ε₀) (simpleScalarTensor μ₀) (simpleScalarTensor σ₀) J angFreq E H := by
    rw [satisfiesMaxwellEquations_iff]; intro x _; refine ⟨?_, ?_⟩
    · simp only [H, simpleScalarTensor_apply, realToComplexMat_smul, realToComplexMat_one,
        Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
      rw [show (Complex.I * (angFreq : ℂ)) * ((μ₀ : ℂ) * γ⁻¹) = γ * γ⁻¹ by dsimp [γ]; ring,
        mul_inv_cancel₀ hγ, one_smul]
    · rw [← Matrix.smul_mulVec, neg_I_mul_omega_smul_relPermittivity _ _ hangFreq x]
      simp only [J, simpleScalarTensor_apply, realToComplexMat_smul,
        realToComplexMat_one, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, ← add_smul]
      abel
  have hPEC := twoBalls_pec_of_annulus_zero hr₀ (E := E) fun y hy1 hy2 ↦ by
    have hb1 := bump_one_inside (b := b₁) (r := 7 / 8 * r₀) le_rfl hy2.le
    simp [E, η, hb1, coreGrad_eq_zero b₀ (by dsimp [b₀]; exact hy1)]
  have hExt_eq : ∀ y : Vec3R, 15 / 16 * r₀ < euclidNormR y → E y = Edip y := fun y hy ↦ by
    have hb1 := bump_zero_outside (b := b₁) (r := 15 / 16 * r₀) le_rfl hy.le
    simp [E, η, hb1, coreGrad_eq_zero b₀ (y := y) (by dsimp [b₀]; linarith)]
  have hExt_H_eq : ∀ y : Vec3R, r₀ ≤ euclidNormR y → H y = Hdip y := by
    intro y hy
    have hE_nhds : E =ᶠ[𝓝 y] Edip := Filter.eventuallyEq_of_mem
      ((isOpen_lt continuous_const continuous_euclidNormR_local).mem_nhds
        (show 15 / 16 * r₀ < euclidNormR y by linarith)) hExt_eq
    have hy0 : y ≠ 0 := ne_zero_of_euclidNormR_pos (by linarith)
    have hcurl : curl3DC E y = γ • Hdip y := by
      rw [curl3DC_congr_nhds hE_nhds]; dsimp only [Edip, Hdip]
      rw [curl3DC_multipoleElectricSum 1 Z₀ hk aE aM hy0,
        show Complex.I * k * Z₀ = γ by dsimp [γ]; rw [mul_assoc, hkZ, mul_assoc]]
    simp [H, hcurl, smul_smul, inv_mul_cancel₀ hγ]
  have hexp_dip : IsOutgoingMultipoleExpansionOnExterior r₀ Z₀ k aE aM Edip Hdip :=
    isOutgoingMultipoleExpansionOnExterior_finite hr₀ hZ hk 1 fun l hl m ↦ by
      have hl1 : l ≠ 1 := by omega
      simp [aE, aM, hl1]
  have hexp : IsOutgoingMultipoleExpansionOnExterior r₀ Z₀ k aE aM E H :=
    isOutgoingMultipoleExpansionOnExterior_congr hexp_dip
      (fun y hy ↦ (hExt_eq y (by linarith)).symm) (fun y hy ↦ (hExt_H_eq y hy).symm)
  exact ⟨holes, holeBundles, J, E, H, aE, aM, hkR, hV, h0V, hJ0_ne, hE0_ne, by simp [aE],
    hE_cd1, hH_cd1, hMax, hPEC, hexp,
    (matchesRadialOnSphere_def _ _ _ _ _).mpr fun _ _ ↦ ⟨rfl, rfl⟩⟩

/-- **Joint non-vacuity witness for the lossless proposed uniqueness theorem**: for arbitrary
$r_0, \varepsilon_0, \mu_0 > 0$ and $\omega \ne 0$, there exist genuine two-obstacle punctured
domain geometry `isPuncturedSphericalDomain_twoBalls`, a $C^1$ (indeed $C^\infty$) conservative
field $(E, 0) = (\nabla \varphi, 0)$ with impressed current $J = i \omega \varepsilon_0 E$,
PEC obstacle boundaries `IsPECBoundaryOn`, a vanishing-dissipation lossy approximating sequence
establishing `IsLosslessDissipationLimit`, and an exterior outgoing multipole expansion
(`aE = 0`, `aM = 0`) satisfying all hypotheses of
`proposed_uniqueness_interior_exterior_lossless_pec` with $J(0) \ne 0$ and $E(0) \ne 0$. -/
theorem proposed_uniqueness_lossless_joint_nonvacuity {r₀ ε₀ μ₀ angFreq : ℝ}
    (hr₀ : 0 < r₀) (hε₀ : 0 < ε₀) (hμ₀ : 0 < μ₀) (hangFreq : angFreq ≠ 0) :
    ∃ (holes : Fin 2 → Set (EuclideanSpace ℝ (Fin 3)))
      (holeBundles : Fin 2 → GaussGreenBundle 3)
      (σSeq : ℕ → ℝ) (J E H : Vec3R → Vec3C) (aE aM : ℕ → ℤ → ℂ),
      let Z₀ : ℂ := ((Real.sqrt (μ₀ / ε₀) : ℝ) : ℂ)
      let kR : ℝ := angFreq * Real.sqrt (μ₀ * ε₀)
      kR ≠ 0 ∧
      IsPuncturedSphericalDomain r₀ Finset.univ holes holeBundles ∧
      (0 : Vec3R) ∈ puncturedSphericalVolumeR r₀ Finset.univ holes ∧
      J 0 ≠ 0 ∧ E 0 ≠ 0 ∧
      ContDiff ℝ 1 E ∧ ContDiff ℝ 1 H ∧
      IsLosslessDissipationLimit r₀ Finset.univ holes holeBundles .electric
        (fun _ ↦ .electric) ε₀ μ₀ σSeq J angFreq E H ∧
      (∀ j ∈ (Finset.univ : Finset (Fin 2)),
        IsPECBoundaryOn (frontier (holes j)) (holeBundles j).outwardNormal E) ∧
      IsOutgoingMultipoleExpansionOnExterior r₀ Z₀ (kR : ℂ) aE aM E H ∧
      MatchesRadialOnSphere r₀ E (magneticInductionOf μ₀ H) E (magneticInductionOf μ₀ H) := by
  let c : Fin 2 → E3 :=
    ![-(r₀ / 2) • EuclideanSpace.single 0 1, (r₀ / 2) • EuclideanSpace.single 0 1]
  let holes : Fin 2 → Set E3 := fun j ↦ ball (c j) (r₀ / 4)
  let holeBundles : Fin 2 → GaussGreenBundle 3 := fun j ↦ ballGaussGreenBundle3 (c j) (r₀ / 4)
  obtain ⟨hV, h0V⟩ := isPuncturedSphericalDomain_twoBalls hr₀
  let b₀ : ContDiffBump (0 : E3) := ⟨r₀ / 16, r₀ / 8, by linarith, by linarith⟩
  let E : Vec3R → Vec3C := grad3DC (corePotential b₀)
  let H : Vec3R → Vec3C := 0
  let α₀ : ℂ := -Complex.I * (angFreq : ℂ) * (ε₀ : ℂ)
  let σSeq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let ESeq : ℕ → Vec3R → Vec3C := fun n y ↦ (α₀ / (α₀ + (σSeq n : ℂ))) • E y
  let HSeq : ℕ → Vec3R → Vec3C := fun _ _ ↦ 0
  let J : Vec3R → Vec3C := fun y ↦ (-α₀) • E y
  let Z₀ : ℂ := ((Real.sqrt (μ₀ / ε₀) : ℝ) : ℂ)
  let kR : ℝ := angFreq * Real.sqrt (μ₀ * ε₀)
  let k : ℂ := (kR : ℂ)
  obtain ⟨hZ, hkR, hk, _⟩ := medium_wave_nz hε₀ hμ₀ hangFreq
  have hα₀ : α₀ ≠ 0 := mul_ne_zero
    (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hangFreq))
    (Complex.ofReal_ne_zero.mpr hε₀.ne')
  have hφ_cd := contDiff_corePotential b₀
  have hE_cd1 : ContDiff ℝ 1 E := (contDiff_grad3DC hφ_cd).of_le (by norm_num)
  have hcurlE : ∀ y : Vec3R, curl3DC E y = 0 := fun y ↦
    curl3DC_grad3DC (hφ_cd.contDiffAt.of_le (by norm_num))
  have hE_in0 : E 0 = realToComplexVec (stdBasisR 0) :=
    coreGrad_eq_coord_zero b₀ (by simpa [euclidNormR_zero] using b₀.rIn_pos)
  have hE0_ne : E 0 ≠ 0 := fun h ↦ by have := congrFun h 0; simp [hE_in0] at this
  have hJ0_ne : J 0 ≠ 0 := fun h ↦ by
    have hc := congrArg (fun v : Vec3C ↦ (v 0).im) h
    simp only [J, α₀, hE_in0, Pi.zero_apply, Pi.smul_apply, realToComplexVec_apply,
      stdBasisR_apply, ite_true, Complex.ofReal_one, smul_eq_mul, mul_one, Complex.neg_im,
      Complex.mul_im, Complex.neg_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_im] at hc
    exact hangFreq ((mul_eq_zero.mp (by linarith : angFreq * ε₀ = 0)).resolve_right hε₀.ne')
  have hE_zero_out : ∀ y : Vec3R, r₀ / 8 < euclidNormR y → E y = 0 := fun _ hy ↦
    coreGrad_eq_zero b₀ hy
  have hσ_pos : ∀ n, 0 < σSeq n := fun n ↦ inv_pos.mpr (by positivity)
  have hσ_lim : Tendsto σSeq atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hMax0 : SatisfiesMaxwellEquations (puncturedSphericalVolumeR r₀ Finset.univ holes)
      (simpleScalarTensor ε₀) (simpleScalarTensor μ₀) (fun _ ↦ 0) J angFreq E H := by
    rw [satisfiesMaxwellEquations_iff]; intro x _; refine ⟨by simp [H, hcurlE x], ?_⟩
    rw [curl3DC_zero, relPermittivity_zero_conductivity, simpleScalarTensor_apply,
      realToComplexMat_smul, realToComplexMat_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      smul_smul]
    dsimp only [J, α₀]
    rw [show -Complex.I * (angFreq : ℂ) * (ε₀ : ℂ) =
      -(-Complex.I * (angFreq : ℂ) * (ε₀ : ℂ)) * -1 by ring]
    simp
  have hPEC := twoBalls_pec_of_annulus_zero hr₀ (E := E) fun y hy _ ↦ hE_zero_out y hy
  have hLim : IsLosslessDissipationLimit r₀ Finset.univ holes holeBundles .electric
      (fun _ ↦ .electric) ε₀ μ₀ σSeq J angFreq E H := by
    refine isLosslessDissipationLimit_iff.mpr ⟨hσ_pos, hσ_lim, hMax0, ESeq, HSeq, ?_, ?_⟩
    · intro n
      have hαn : α₀ + (σSeq n : ℂ) ≠ 0 := by
        intro h0; have hre := congrArg Complex.re h0
        simp only [α₀, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.zero_re] at hre
        linarith [hσ_pos n]
      refine ⟨hE_cd1.const_smul _, contDiff_const, ?_, ?_, ?_⟩
      · rw [satisfiesMaxwellEquations_iff]; intro x _; refine ⟨?_, ?_⟩
        · have hc : curl3DC (ESeq n) x = 0 := by
            dsimp only [ESeq]
            rw [curl3DC_smul _ (hE_cd1.differentiable one_ne_zero x), hcurlE x, smul_zero]
          simp [HSeq, hc]
        · rw [show curl3DC (HSeq n) x = 0 from curl3DC_zero x, ← Matrix.smul_mulVec,
            neg_I_mul_omega_smul_relPermittivity _ _ hangFreq x]
          simp only [ESeq, J, simpleScalarTensor_apply, realToComplexMat_smul,
            realToComplexMat_one, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, ← add_smul]
          have hcalc : (-Complex.I * (angFreq : ℂ) * (ε₀ : ℂ) + (σSeq n : ℂ)) *
              (α₀ / (α₀ + (σSeq n : ℂ))) + -α₀ = 0 := by
            rw [show -Complex.I * (angFreq : ℂ) * (ε₀ : ℂ) = α₀ from rfl,
              mul_div_cancel₀ _ hαn, add_neg_cancel]
          rw [hcalc, zero_smul]
      · rw [matchesTangentialOn_electric_iff]; intro x hx
        rw [frontier_ball 0 hr₀.ne', mem_sphere_zero_iff_euclidNormR] at hx
        simp [ESeq, hE_zero_out (euclid3ToVec3R x) (by linarith)]
      · intro j _; rw [matchesTangentialOn_electric_iff]; intro x hx
        have hlow := (twoBalls_frontier_norm_bounds hr₀ j hx).1
        simp [ESeq, hE_zero_out (euclid3ToVec3R x) (by linarith)]
    · intro y _; refine ⟨?_, tendsto_const_nhds⟩
      have hadd : Tendsto (fun n ↦ α₀ + (σSeq n : ℂ)) atTop (𝓝 α₀) := by
        simpa using tendsto_const_nhds.add
          (Complex.continuous_ofReal.continuousAt.tendsto.comp hσ_lim)
      have hdiv : Tendsto (fun n ↦ α₀ / (α₀ + (σSeq n : ℂ))) atTop (𝓝 1) := by
        simpa [Pi.div_def, div_self hα₀] using (tendsto_const_nhds (x := α₀)).div hadd hα₀
      simpa [ESeq] using hdiv.smul_const (E y)
  have hexp0 : IsOutgoingMultipoleExpansionOnExterior r₀ Z₀ k 0 0
      (multipoleElectricSum 0 Z₀ k 0 0) (multipoleMagneticSum 0 k 0 0) :=
    isOutgoingMultipoleExpansionOnExterior_finite hr₀ hZ hk 0 fun _ _ _ ↦ ⟨rfl, rfl⟩
  have hexp : IsOutgoingMultipoleExpansionOnExterior r₀ Z₀ k 0 0 E H :=
    isOutgoingMultipoleExpansionOnExterior_congr hexp0
      (fun y hy ↦ by simp [multipoleElectricSum_apply, hE_zero_out y (by linarith)])
      (fun _ _ ↦ by simp [multipoleMagneticSum_apply, H])
  exact ⟨holes, holeBundles, σSeq, J, E, H, 0, 0, hkR, hV, h0V, hJ0_ne, hE0_ne,
    hE_cd1, contDiff_const, hLim, hPEC, hexp,
    (matchesRadialOnSphere_def _ _ _ _ _).mpr fun _ _ ↦ ⟨rfl, rfl⟩⟩

end Papers.arxiv_2512_18486

end
