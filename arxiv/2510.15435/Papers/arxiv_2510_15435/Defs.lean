module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luo Long, Coralia Cartis, Paz Fink Shustin,
   "Nonlinear Dimensionality Reduction Techniques for Bayesian Optimization", arXiv:2510.15435,
   https://arxiv.org/abs/2510.15435. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Mathlib.Analysis.Complex.Trigonometric
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Core Definitions, Diagonal Gaussian Identities, and Certificates for Fixed-VAE LSBO

This module formalizes the foundational mathematical objects, diagonal Gaussian encoder identities,
reconstruction certificates, and auxiliary diagnostics from Luo Long, Coralia Cartis, and Paz Fink
Shustin, *Nonlinear Dimensionality Reduction Techniques for Bayesian Optimization*
(`arXiv:2510.15435`).

## Main declarations

* Ambient and latent optimization objectives: `ambientInfimum`, `ambientMinimizers`,
  `domainRestrictionGap`, `domainRestrictionGap_nonneg`,
  `domainRestrictionGap_eq_zero_of_inter_nonempty`, `ambientMinimizers_compact_nonempty`,
  `latentObjective`, `latentInfimum`, `representationGap`, `representationGap_nonneg`,
  `ambientSimpleRegret_eq_add_representationGap_add_domainGap`,
  `ambientSimpleRegret_eq_add_representationGap`, `stochasticLatentObjective`,
  `ambientInfimum_le_stochasticLatentObjective`,
  `ambientInfimum_le_sInf_stochasticLatentObjective`.
* Diagonal Gaussian encoder, prior, KL divergence, and Wasserstein identities:
  `diagCovMatrix`, `posDef_diagCovMatrix`, `posSemidef_diagCovMatrix`, `diagGaussian`,
  `instIsProbabilityMeasureDiagGaussian`, `stdGaussianPrior`,
  `instIsProbabilityMeasureStdGaussianPrior`, `klDiv_diagGaussian_stdGaussianPrior_ne_top`,
  `toReal_klDiv_diagGaussian_stdGaussianPrior`, `gaussianWassersteinSq_diagCov`,
  `wassersteinEDist_two_diagGaussian`, `wassersteinEDist_one_diagGaussian_le`,
  `abs_norm_sub_decoder_le`, `lipschitzWith_norm_sub_decoder`.
* Certificate quantities and set distance: `setDist`, `setDist_nonneg`, `setDist_le_dist`,
  `le_setDist`, `setDist_eq_zero_of_inter_nonempty`, `exists_dist_eq_setDist`,
  `popReconLoss`, `popReconLoss_nonneg`, `popReconLoss_le_diam`,
  `integrable_norm_sub_decoder_diagGaussian`,
  `integrable_norm_sub_decoder_diagGaussian_of_lipschitzWith`, `empReconLoss`,
  `empReconLoss_nonneg`, `empReconLoss_le_diam`, `pacBayesBound`, `pacBayesBound_nonneg`,
  `truncPacBayesBound`, `truncPacBayesBound_nonneg`, `truncPacBayesBound_le_diam`,
  `truncPacBayesBound_le_pacBayesBound`, `avgToUniformInf`, `avgToUniformInf_nonneg`,
  `avgToUniformInf_le`, `le_avgToUniformInf`, `avgToUniformInf_mono_right`,
  `uniformReconCert`, `uniformReconCert_nonneg`, `uniformReconCert_le_diam`,
  `uniformReconCert_le_inv_mul_avgToUniformInf`.
* Preliminaries and diagnostics: `tripletSmooth`, `tendsto_tripletSmooth_nhdsWithin_zero`,
  `diagnosticRepFloor`, `diagnosticRepFloor_nonneg`, `diagnosticRepFloor_eq_image`,
  `diagnosticRepFloor_le`, `diagnosticRepFloor_le_finite_estimate`.

## Source correspondence

Formalizes the definitions and preliminary identities in
`sn-article.tex` (`arXiv:2510.15435`):

* Section 1:
  `ambientInfimum`, `ambientMinimizers`, `domainRestrictionGap`,
  `domainRestrictionGap_eq_zero_of_inter_nonempty`, `ambientMinimizers_compact_nonempty`.
* Section 2.2: `diagCovMatrix`, `diagGaussian`, `stdGaussianPrior`,
  `toReal_klDiv_diagGaussian_stdGaussianPrior`.
* Section 2.3: `tripletSmooth`, `tendsto_tripletSmooth_nhdsWithin_zero`.
* Section 3: `stochasticLatentObjective`,
  `ambientInfimum_le_stochasticLatentObjective`,
  `ambientInfimum_le_sInf_stochasticLatentObjective`.
* Section 3.2: `latentObjective`, `latentInfimum`,
  `representationGap`, `representationGap_nonneg`, `ambientSimpleRegret_eq_add_representationGap`,
  `setDist`, `empReconLoss`, `pacBayesBound`, `truncPacBayesBound`, `avgToUniformInf`,
  `uniformReconCert`.
* Section 4.3: `diagnosticRepFloor`,
  `diagnosticRepFloor_le_finite_estimate`.
* Appendix C.1:
  `popReconLoss`, `gaussianWassersteinSq_diagCov`, `wassersteinEDist_two_diagGaussian`,
  `wassersteinEDist_one_diagGaussian_le`, `abs_norm_sub_decoder_le`,
  `lipschitzWith_norm_sub_decoder`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2510_15435

/-! ### 1. Ambient and Latent Optimization Objectives -/

section OptimizationObjectives

variable {D d : ℕ}

/-- The infimum `f_Ω^* = inf_{x ∈ Ω} f(x)` of an ambient objective `f` over a domain `Ω ⊆ ℝ^D`. -/
noncomputable def ambientInfimum (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin D))) : ℝ :=
  sInf (f '' Ω)

/-- Definitional unfolding of `ambientInfimum`. -/
theorem ambientInfimum_def (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin D))) :
    ambientInfimum f Ω = sInf (f '' Ω) :=
  (rfl)

/-- Every point `x ∈ Ω` satisfies `ambientInfimum f Ω ≤ f x` whenever `f '' Ω` is bounded below. -/
theorem ambientInfimum_le {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin D))} {x : EuclideanSpace ℝ (Fin D)}
    (hbdd : BddBelow (f '' Ω)) (hx : x ∈ Ω) :
    ambientInfimum f Ω ≤ f x :=
  csInf_le hbdd (Set.mem_image_of_mem f hx)

/-- Any lower bound `c` for `f` on a nonempty domain `Ω` satisfies `c ≤ ambientInfimum f Ω`. -/
theorem le_ambientInfimum {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin D))} {c : ℝ}
    (hΩ : Ω.Nonempty) (hc : ∀ x ∈ Ω, c ≤ f x) :
    c ≤ ambientInfimum f Ω := by
  refine le_csInf (hΩ.image f) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hc x hx

/-- Restricting the domain to a nonempty subset `X ⊆ Ω` can only increase the infimum. -/
theorem ambientInfimum_le_ambientInfimum_of_subset {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {Ω X : Set (EuclideanSpace ℝ (Fin D))} (hXΩ : X ⊆ Ω) (hX : X.Nonempty)
    (hbdd : BddBelow (f '' Ω)) :
    ambientInfimum f Ω ≤ ambientInfimum f X :=
  le_ambientInfimum hX fun _ hx ↦ ambientInfimum_le hbdd (hXΩ hx)

/-- The set of ambient global minimisers `S_Ω^* = {x ∈ Ω | f x = inf_{y ∈ Ω} f y}`. -/
noncomputable def ambientMinimizers (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin D))) : Set (EuclideanSpace ℝ (Fin D)) :=
  {x ∈ Ω | f x = ambientInfimum f Ω}

/-- Definitional unfolding of `ambientMinimizers`. -/
theorem ambientMinimizers_def (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin D))) :
    ambientMinimizers f Ω = {x ∈ Ω | f x = ambientInfimum f Ω} :=
  (rfl)

/-- Membership characterization for `ambientMinimizers`. -/
@[simp]
theorem mem_ambientMinimizers_iff {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin D))} {x : EuclideanSpace ℝ (Fin D)} :
    x ∈ ambientMinimizers f Ω ↔ x ∈ Ω ∧ f x = ambientInfimum f Ω :=
  Iff.rfl

/-- Every minimiser in `ambientMinimizers f Ω` lies in `Ω`. -/
theorem ambientMinimizers_subset (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin D))) :
    ambientMinimizers f Ω ⊆ Ω :=
  fun _ hx ↦ hx.1

/-- On a nonempty compact domain `X`, a continuous objective `f` has a nonempty compact set of
global minimisers. -/
theorem ambientMinimizers_compact_nonempty {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin D))} (hX : IsCompact X) (hXne : X.Nonempty)
    (hf : ContinuousOn f X) :
    (ambientMinimizers f X).Nonempty ∧ IsCompact (ambientMinimizers f X) := by
  obtain ⟨x₀, hx₀X, hx₀min⟩ := hX.exists_isMinOn hXne hf
  have hbdd : BddBelow (f '' X) := ⟨f x₀, by rintro _ ⟨x, hx, rfl⟩; exact hx₀min hx⟩
  have hinf : ambientInfimum f X = f x₀ :=
    le_antisymm (ambientInfimum_le hbdd hx₀X) (le_ambientInfimum hXne fun x hx ↦ hx₀min hx)
  refine ⟨⟨x₀, hx₀X, hinf.symm⟩, ?_⟩
  have heq : ambientMinimizers f X = X ∩ f ⁻¹' {ambientInfimum f X} := by
    ext x
    simp only [mem_ambientMinimizers_iff, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
  rw [heq]
  exact hX.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed hX.isClosed isClosed_singleton) Set.inter_subset_left

/-- The computational-domain restriction gap `Δ_X = f_X^* - f_Ω^*`. -/
noncomputable def domainRestrictionGap (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (Ω X : Set (EuclideanSpace ℝ (Fin D))) : ℝ :=
  ambientInfimum f X - ambientInfimum f Ω

/-- Definitional unfolding of `domainRestrictionGap`. -/
theorem domainRestrictionGap_def (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (Ω X : Set (EuclideanSpace ℝ (Fin D))) :
    domainRestrictionGap f Ω X = ambientInfimum f X - ambientInfimum f Ω :=
  (rfl)

/-- The domain restriction gap is nonnegative for any nonempty subset `X ⊆ Ω` when `f '' Ω` is
bounded below. -/
theorem domainRestrictionGap_nonneg {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {Ω X : Set (EuclideanSpace ℝ (Fin D))} (hXΩ : X ⊆ Ω) (hX : X.Nonempty)
    (hbdd : BddBelow (f '' Ω)) :
    0 ≤ domainRestrictionGap f Ω X :=
  sub_nonneg.mpr (ambientInfimum_le_ambientInfimum_of_subset hXΩ hX hbdd)

/-- If the computational domain `X ⊆ Ω` contains at least one ambient global minimiser of `f`,
then the domain restriction gap vanishes (`f_X^* = f_Ω^*`). -/
theorem domainRestrictionGap_eq_zero_of_inter_nonempty {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {Ω X : Set (EuclideanSpace ℝ (Fin D))} (hXΩ : X ⊆ Ω)
    (hinter : (ambientMinimizers f Ω ∩ X).Nonempty) (hbdd : BddBelow (f '' Ω)) :
    domainRestrictionGap f Ω X = 0 := by
  obtain ⟨x, hxMin, hxX⟩ := hinter
  have hle : ambientInfimum f Ω ≤ ambientInfimum f X :=
    ambientInfimum_le_ambientInfimum_of_subset hXΩ ⟨x, hxX⟩ hbdd
  have hge : ambientInfimum f X ≤ ambientInfimum f Ω := by
    rw [← hxMin.2]
    exact ambientInfimum_le (hbdd.mono (Set.image_mono hXΩ)) hxX
  rw [domainRestrictionGap_def, le_antisymm hge hle, sub_self]

/-- The mean-decoded deterministic latent objective `g(z) = f(r(z))`. -/
def latentObjective (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f (r z)

/-- Definitional unfolding of `latentObjective`. -/
theorem latentObjective_def (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)) :
    latentObjective f r = fun z ↦ f (r z) :=
  (rfl)

/-- Pointwise evaluation of `latentObjective`. -/
@[simp]
theorem latentObjective_apply (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (z : EuclideanSpace ℝ (Fin d)) :
    latentObjective f r z = f (r z) :=
  (rfl)

/-- The infimum `g^* = inf_{z ∈ R₀} f(r(z))` of the deterministic latent objective over `R₀`. -/
noncomputable def latentInfimum (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (R₀ : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sInf (latentObjective f r '' R₀)

/-- Definitional unfolding of `latentInfimum`. -/
theorem latentInfimum_def (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (R₀ : Set (EuclideanSpace ℝ (Fin d))) :
    latentInfimum f r R₀ = sInf (latentObjective f r '' R₀) :=
  (rfl)

/-- Equivalence between `latentInfimum` and the infimum of the range of `latentObjective` on the
subtype `↥R₀`. -/
theorem latentInfimum_eq_sInf_range (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (R₀ : Set (EuclideanSpace ℝ (Fin d))) :
    latentInfimum f r R₀ = sInf (Set.range fun z : ↥R₀ ↦ latentObjective f r z.1) := by
  rw [latentInfimum_def, Set.image_eq_range]

/-- Boundedness below of `f '' X` transfers to `latentObjective f r '' R₀` whenever `r(R₀) ⊆ X`. -/
theorem bddBelow_latentObjective_image {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin D))}
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {R₀ : Set (EuclideanSpace ℝ (Fin d))}
    (hr : ∀ z ∈ R₀, r z ∈ X) (hbdd : BddBelow (f '' X)) :
    BddBelow (latentObjective f r '' R₀) := by
  refine hbdd.mono ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨r z, hr z hz, rfl⟩

/-- Every latent point `z ∈ R₀` satisfies `latentInfimum f r R₀ ≤ f (r z)` when the image is
bounded below. -/
theorem latentInfimum_le {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {R₀ : Set (EuclideanSpace ℝ (Fin d))} {z : EuclideanSpace ℝ (Fin d)}
    (hbdd : BddBelow (latentObjective f r '' R₀)) (hz : z ∈ R₀) :
    latentInfimum f r R₀ ≤ f (r z) :=
  csInf_le hbdd (Set.mem_image_of_mem (latentObjective f r) hz)

/-- Any lower bound `c` for `z ↦ f (r z)` on nonempty `R₀` satisfies `c ≤ latentInfimum f r R₀`. -/
theorem le_latentInfimum {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {R₀ : Set (EuclideanSpace ℝ (Fin d))} {c : ℝ}
    (hR₀ : R₀.Nonempty) (hc : ∀ z ∈ R₀, c ≤ f (r z)) :
    c ≤ latentInfimum f r R₀ := by
  refine le_csInf (hR₀.image (latentObjective f r)) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact hc z hz

/-- The fixed-VAE representation gap `Δ_rep = g^* - f_X^*`. -/
noncomputable def representationGap (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin D)))
    (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (R₀ : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  latentInfimum f r R₀ - ambientInfimum f X

/-- Definitional unfolding of `representationGap`. -/
theorem representationGap_def (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin D)))
    (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (R₀ : Set (EuclideanSpace ℝ (Fin d))) :
    representationGap f X r R₀ = latentInfimum f r R₀ - ambientInfimum f X :=
  (rfl)

/-- The representation gap is nonnegative whenever `R₀` is nonempty, `r(R₀) ⊆ X`, and `f '' X` is
bounded below. -/
theorem representationGap_nonneg {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin D))}
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {R₀ : Set (EuclideanSpace ℝ (Fin d))}
    (hR₀ : R₀.Nonempty) (hr : ∀ z ∈ R₀, r z ∈ X) (hbdd : BddBelow (f '' X)) :
    0 ≤ representationGap f X r R₀ :=
  sub_nonneg.mpr (le_latentInfimum hR₀ fun z hz ↦ ambientInfimum_le hbdd (hr z hz))

/-- Exact decomposition of ambient simple regret into latent optimization error, fixed-VAE
representation gap, and computational-domain restriction gap. -/
theorem ambientSimpleRegret_eq_add_representationGap_add_domainGap
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (Ω X : Set (EuclideanSpace ℝ (Fin D)))
    (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (R₀ : Set (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (hn : (Finset.univ : Finset (Fin n)).Nonempty)
    (z : Fin n → EuclideanSpace ℝ (Fin d)) :
    Finset.univ.inf' hn (fun i ↦ f (r (z i))) - ambientInfimum f Ω =
      (Finset.univ.inf' hn (fun i ↦ latentObjective f r (z i)) - latentInfimum f r R₀) +
        representationGap f X r R₀ + domainRestrictionGap f Ω X := by
  simp only [latentObjective_apply, representationGap_def, domainRestrictionGap_def]
  ring

/-- When the domain restriction gap vanishes (`f_X^* = f_Ω^*`), ambient simple regret splits
exactly into latent optimization error plus the fixed-VAE representation gap. -/
theorem ambientSimpleRegret_eq_add_representationGap
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (Ω X : Set (EuclideanSpace ℝ (Fin D)))
    (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (R₀ : Set (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (hn : (Finset.univ : Finset (Fin n)).Nonempty)
    (z : Fin n → EuclideanSpace ℝ (Fin d))
    (hgap : domainRestrictionGap f Ω X = 0) :
    Finset.univ.inf' hn (fun i ↦ f (r (z i))) - ambientInfimum f Ω =
      (Finset.univ.inf' hn (fun i ↦ latentObjective f r (z i)) - latentInfimum f r R₀) +
        representationGap f X r R₀ := by
  rw [ambientSimpleRegret_eq_add_representationGap_add_domainGap f Ω X r R₀ hn z, hgap, add_zero]

/-- The stochastic decoder-induced latent objective `f̄(z) = E_{x ~ pDec(z)}[f(x)]`. -/
noncomputable def stochasticLatentObjective (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (pDec : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin D)))
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x, f x ∂(pDec z)

/-- Definitional unfolding of `stochasticLatentObjective`. -/
theorem stochasticLatentObjective_def (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (pDec : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin D))) :
    stochasticLatentObjective f pDec = fun z ↦ ∫ x, f x ∂(pDec z) :=
  (rfl)

/-- Pointwise evaluation of `stochasticLatentObjective`. -/
@[simp]
theorem stochasticLatentObjective_apply (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (pDec : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin D)))
    (z : EuclideanSpace ℝ (Fin d)) :
    stochasticLatentObjective f pDec z = ∫ x, f x ∂(pDec z) :=
  (rfl)

/-- When the decoder probability law `pDec z` is supported on `X` and `f` is `pDec z`-integrable
and bounded below on `X`, the ambient infimum bounds `stochasticLatentObjective f pDec z` from
below. -/
theorem ambientInfimum_le_stochasticLatentObjective
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {X : Set (EuclideanSpace ℝ (Fin D))}
    {pDec : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin D))}
    {z : EuclideanSpace ℝ (Fin d)} [IsProbabilityMeasure (pDec z)]
    (hbdd : BddBelow (f '' X)) (hsupp : ∀ᵐ x ∂(pDec z), x ∈ X)
    (hint : Integrable f (pDec z)) :
    ambientInfimum f X ≤ stochasticLatentObjective f pDec z := by
  rw [stochasticLatentObjective_apply]
  calc
    ambientInfimum f X = ∫ _, ambientInfimum f X ∂(pDec z) := by simp
    _ ≤ ∫ x, f x ∂(pDec z) :=
      integral_mono_ae (integrable_const _) hint
        (hsupp.mono fun _ hx ↦ ambientInfimum_le hbdd hx)

/-- Taking the infimum over a nonempty latent region `R₀` preserves the lower bound
`f_X^* ≤ inf_{z ∈ R₀} f̄(z)`. -/
theorem ambientInfimum_le_sInf_stochasticLatentObjective
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {X : Set (EuclideanSpace ℝ (Fin D))}
    {pDec : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin D))}
    {R₀ : Set (EuclideanSpace ℝ (Fin d))} (hR₀ : R₀.Nonempty)
    (hprob : ∀ z ∈ R₀, IsProbabilityMeasure (pDec z))
    (hbdd : BddBelow (f '' X))
    (hsupp : ∀ z ∈ R₀, ∀ᵐ x ∂(pDec z), x ∈ X)
    (hint : ∀ z ∈ R₀, Integrable f (pDec z)) :
    ambientInfimum f X ≤ sInf (stochasticLatentObjective f pDec '' R₀) := by
  refine le_csInf (hR₀.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  have := hprob z hz
  exact ambientInfimum_le_stochasticLatentObjective hbdd (hsupp z hz) (hint z hz)

end OptimizationObjectives

/-! ### 2. Diagonal Gaussian VAE Encoder, Prior, KL Divergence, and Wasserstein-2 -/

section DiagonalGaussianVAE

variable {D d : ℕ}

/-- Diagonal covariance matrix `diag(s_1^2, ..., s_d^2)` associated with a standard-deviation
vector `s ∈ ℝ^d`. -/
def diagCovMatrix (s : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun j ↦ (s j) ^ 2

/-- Definitional unfolding of `diagCovMatrix`. -/
theorem diagCovMatrix_def (s : EuclideanSpace ℝ (Fin d)) :
    diagCovMatrix s = Matrix.diagonal fun j ↦ (s j) ^ 2 :=
  (rfl)

/-- Entrywise evaluation of `diagCovMatrix`. -/
@[simp]
theorem diagCovMatrix_apply (s : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    diagCovMatrix s i j = if i = j then (s i) ^ 2 else 0 := by
  rw [diagCovMatrix_def, Matrix.diagonal_apply]

/-- For every `s : EuclideanSpace ℝ (Fin d)`, `diagCovMatrix s` is positive semidefinite. -/
theorem posSemidef_diagCovMatrix (s : EuclideanSpace ℝ (Fin d)) :
    (diagCovMatrix s).PosSemidef := by
  rw [diagCovMatrix_def]
  exact Matrix.PosSemidef.diagonal fun j ↦ sq_nonneg (s j)

/-- When all standard deviations `s j` are strictly positive, `diagCovMatrix s` is positive
definite. -/
theorem posDef_diagCovMatrix {s : EuclideanSpace ℝ (Fin d)} (hs : ∀ j, 0 < s j) :
    (diagCovMatrix s).PosDef := by
  rw [diagCovMatrix_def]
  exact Matrix.PosDef.diagonal fun j ↦ sq_pos_of_pos (hs j)

/-- Diagonal Gaussian encoder posterior `N(m, diag(s^2))` on `ℝ^d`. -/
noncomputable def diagGaussian (m s : EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.multivariateGaussian m (diagCovMatrix s)

/-- Definitional unfolding of `diagGaussian`. -/
theorem diagGaussian_def (m s : EuclideanSpace ℝ (Fin d)) :
    diagGaussian m s = ProbabilityTheory.multivariateGaussian m (diagCovMatrix s) :=
  (rfl)

/-- Every diagonal Gaussian measure `diagGaussian m s` is a probability measure. -/
instance instIsProbabilityMeasureDiagGaussian (m s : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (diagGaussian m s) := by
  rw [diagGaussian_def]
  infer_instance

/-- Standard isotropic Gaussian prior `N(0, I_d)` on `ℝ^d`. -/
noncomputable def stdGaussianPrior (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.multivariateGaussian 0 1

/-- Definitional unfolding of `stdGaussianPrior`. -/
theorem stdGaussianPrior_def (d : ℕ) :
    stdGaussianPrior d = ProbabilityTheory.multivariateGaussian 0 1 :=
  (rfl)

/-- The standard Gaussian prior `stdGaussianPrior d` is a probability measure. -/
instance instIsProbabilityMeasureStdGaussianPrior (d : ℕ) :
    IsProbabilityMeasure (stdGaussianPrior d) := by
  rw [stdGaussianPrior_def]
  infer_instance

/-- The Kullback–Leibler divergence between a nondegenerate diagonal Gaussian encoder posterior
and the standard Gaussian prior is finite. -/
theorem klDiv_diagGaussian_stdGaussianPrior_ne_top (m : EuclideanSpace ℝ (Fin d))
    {s : EuclideanSpace ℝ (Fin d)} (hs : ∀ j, 0 < s j) :
    InformationTheory.klDiv (diagGaussian m s) (stdGaussianPrior d) ≠ ⊤ := by
  rw [diagGaussian_def, stdGaussianPrior_def]
  exact InformationTheory.klDiv_multivariateGaussian_ne_top
    (posDef_diagCovMatrix hs) Matrix.PosDef.one

/-- Closed-form Kullback–Leibler divergence between a diagonal Gaussian posterior
`N(m, diag(s^2))` (`∀ j, 0 < s j`) and the standard Gaussian prior `N(0, I_d)`. -/
theorem toReal_klDiv_diagGaussian_stdGaussianPrior (m : EuclideanSpace ℝ (Fin d))
    {s : EuclideanSpace ℝ (Fin d)} (hs : ∀ j, 0 < s j) :
    (InformationTheory.klDiv (diagGaussian m s) (stdGaussianPrior d)).toReal =
      (1 / 2) * ∑ j : Fin d, ((s j) ^ 2 + (m j) ^ 2 - 1 - Real.log ((s j) ^ 2)) := by
  rw [diagGaussian_def, stdGaussianPrior_def,
    InformationTheory.toReal_klDiv_multivariateGaussian m 0
      (posDef_diagCovMatrix hs) Matrix.PosDef.one]
  have hsq_ne : ∀ j : Fin d, (s j) ^ 2 ≠ 0 := fun j ↦ pow_ne_zero 2 (hs j).ne'
  have hdet : (diagCovMatrix s).det = ∏ j : Fin d, (s j) ^ 2 := by
    rw [diagCovMatrix_def, Matrix.det_diagonal]
  have hlog : Real.log ((1 : Matrix (Fin d) (Fin d) ℝ).det / (diagCovMatrix s).det) =
      -∑ j : Fin d, Real.log ((s j) ^ 2) := by
    rw [Matrix.det_one, hdet, one_div, Real.log_inv, Real.log_prod fun j _ ↦ hsq_ne j]
  have htrace : ((1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ * diagCovMatrix s).trace =
      ∑ j : Fin d, (s j) ^ 2 := by
    rw [inv_one, Matrix.one_mul, diagCovMatrix_def, Matrix.trace_diagonal]
  have hinner : ⟪(0 : EuclideanSpace ℝ (Fin d)) - m,
      (1 : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (0 - m)⟫ =
      ∑ j : Fin d, (m j) ^ 2 := by
    rw [zero_sub, inv_one, Matrix.toLpLin_one, LinearMap.id_apply,
      inner_neg_left, inner_neg_right, neg_neg, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, sq]
  have hcard : (Fintype.card (Fin d) : ℝ) = ∑ _j : Fin d, (1 : ℝ) := by
    simp
  rw [hlog, htrace, hinner, hcard]
  have hsum :
      -∑ j : Fin d, Real.log ((s j) ^ 2) - ∑ _j : Fin d, (1 : ℝ) +
          ∑ j : Fin d, (s j) ^ 2 + ∑ j : Fin d, (m j) ^ 2 =
        ∑ j : Fin d, ((s j) ^ 2 + (m j) ^ 2 - 1 - Real.log ((s j) ^ 2)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  rw [hsum, one_div]

private lemma cfc_sqrt_diagonal_sq {a : Fin d → ℝ} (ha : ∀ j, 0 ≤ a j) :
    CFC.sqrt (Matrix.diagonal fun j ↦ (a j) ^ 2) = Matrix.diagonal a := by
  have h1 : (0 : Matrix (Fin d) (Fin d) ℝ) ≤ Matrix.diagonal fun j ↦ (a j) ^ 2 :=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.diagonal fun j ↦ sq_nonneg (a j))
  have h2 : (0 : Matrix (Fin d) (Fin d) ℝ) ≤ Matrix.diagonal a :=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.diagonal ha)
  rw [CFC.sqrt_eq_iff _ _ h1 h2, Matrix.diagonal_mul_diagonal]
  congr 1
  funext j
  ring

/-- For diagonal covariances with nonnegative standard deviations `s₁, s₂`, the Bures–Wasserstein
squared distance simplifies to `‖m₁ - m₂‖² + ‖s₁ - s₂‖²`. -/
theorem gaussianWassersteinSq_diagCov (m₁ m₂ : EuclideanSpace ℝ (Fin d))
    {s₁ s₂ : EuclideanSpace ℝ (Fin d)} (hs₁ : ∀ j, 0 ≤ s₁ j) (hs₂ : ∀ j, 0 ≤ s₂ j) :
    TauCeti.gaussianWassersteinSq m₁ m₂ (diagCovMatrix s₁) (diagCovMatrix s₂) =
      ‖m₁ - m₂‖ ^ 2 + ‖s₁ - s₂‖ ^ 2 := by
  rw [TauCeti.gaussianWassersteinSq_def, diagCovMatrix_def, diagCovMatrix_def,
    cfc_sqrt_diagonal_sq hs₁]
  have hprod :
      Matrix.diagonal (fun j ↦ s₁ j) * Matrix.diagonal (fun j ↦ (s₂ j) ^ 2) *
          Matrix.diagonal (fun j ↦ s₁ j) =
        Matrix.diagonal (fun j ↦ (s₁ j * s₂ j) ^ 2) := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    ring
  rw [hprod, cfc_sqrt_diagonal_sq fun j ↦ mul_nonneg (hs₁ j) (hs₂ j),
    Matrix.trace_diagonal, Matrix.trace_diagonal, Matrix.trace_diagonal]
  have hnorm : ‖s₁ - s₂‖ ^ 2 = ∑ j : Fin d, (s₁ j - s₂ j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  have hcov :
      ∑ j : Fin d, (s₁ j) ^ 2 + ∑ j : Fin d, (s₂ j) ^ 2 -
          2 * ∑ j : Fin d, s₁ j * s₂ j =
        ∑ j : Fin d, (s₁ j - s₂ j) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  linarith

/-- Closed-form `2`-Wasserstein distance between two diagonal Gaussian measures with strictly
positive standard deviations. -/
theorem wassersteinEDist_two_diagGaussian (m₁ m₂ : EuclideanSpace ℝ (Fin d))
    {s₁ s₂ : EuclideanSpace ℝ (Fin d)} (hs₁ : ∀ j, 0 < s₁ j) (hs₂ : ∀ j, 0 < s₂ j) :
    TauCeti.wassersteinEDist 2 (diagGaussian m₁ s₁) (diagGaussian m₂ s₂) =
      ENNReal.ofReal (Real.sqrt (‖m₁ - m₂‖ ^ 2 + ‖s₁ - s₂‖ ^ 2)) := by
  rw [diagGaussian_def, diagGaussian_def,
    TauCeti.wassersteinEDist_two_multivariateGaussian
      (posDef_diagCovMatrix hs₁) (posSemidef_diagCovMatrix s₂),
    gaussianWassersteinSq_diagCov m₁ m₂ (fun j ↦ (hs₁ j).le) (fun j ↦ (hs₂ j).le)]

/-- The `1`-Wasserstein distance between two diagonal Gaussian measures is bounded above by the
Euclidean distance between their parameter vectors `(m₁, s₁)` and `(m₂, s₂)`. -/
theorem wassersteinEDist_one_diagGaussian_le_sqrt (m₁ m₂ : EuclideanSpace ℝ (Fin d))
    {s₁ s₂ : EuclideanSpace ℝ (Fin d)} (hs₁ : ∀ j, 0 < s₁ j) (hs₂ : ∀ j, 0 < s₂ j) :
    TauCeti.wassersteinEDist 1 (diagGaussian m₁ s₁) (diagGaussian m₂ s₂) ≤
      ENNReal.ofReal (Real.sqrt (‖m₁ - m₂‖ ^ 2 + ‖s₁ - s₂‖ ^ 2)) := by
  calc
    TauCeti.wassersteinEDist 1 (diagGaussian m₁ s₁) (diagGaussian m₂ s₂)
        ≤ TauCeti.wassersteinEDist 2 (diagGaussian m₁ s₁) (diagGaussian m₂ s₂) :=
          TauCeti.wassersteinEDist_mono_exponent one_le_two _ _
    _ = ENNReal.ofReal (Real.sqrt (‖m₁ - m₂‖ ^ 2 + ‖s₁ - s₂‖ ^ 2)) :=
          wassersteinEDist_two_diagGaussian m₁ m₂ hs₁ hs₂

/-- If the diagonal Gaussian encoder parameter map `x ↦ (m(x), s(x))` is `K_φ`-Lipschitz at
`x, y`, then the `1`-Wasserstein distance between the encoder posteriors is at most
`K_φ * ‖x - y‖`. -/
theorem wassersteinEDist_one_diagGaussian_le {x y : EuclideanSpace ℝ (Fin D)}
    {m₁ m₂ s₁ s₂ : EuclideanSpace ℝ (Fin d)} (hs₁ : ∀ j, 0 < s₁ j) (hs₂ : ∀ j, 0 < s₂ j)
    {K_φ : ℝ} (hLip : Real.sqrt (‖m₁ - m₂‖ ^ 2 + ‖s₁ - s₂‖ ^ 2) ≤ K_φ * ‖x - y‖) :
    TauCeti.wassersteinEDist 1 (diagGaussian m₁ s₁) (diagGaussian m₂ s₂) ≤
      ENNReal.ofReal (K_φ * ‖x - y‖) :=
  (wassersteinEDist_one_diagGaussian_le_sqrt m₁ m₂ hs₁ hs₂).trans (ENNReal.ofReal_le_ofReal hLip)

/-- For a `K_θ`-Lipschitz decoder `r` and fixed ambient point `x`, the pointwise reconstruction
loss `z ↦ ‖x - r z‖` varies by at most `K_θ * ‖z - z'‖`. -/
theorem abs_norm_sub_decoder_le {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {K_θ : NNReal} (hr : LipschitzWith K_θ r) (x : EuclideanSpace ℝ (Fin D))
    (z z' : EuclideanSpace ℝ (Fin d)) :
    |‖x - r z‖ - ‖x - r z'‖| ≤ (K_θ : ℝ) * ‖z - z'‖ := by
  calc
    |‖x - r z‖ - ‖x - r z'‖| ≤ ‖(x - r z) - (x - r z')‖ := abs_norm_sub_norm_le _ _
    _ = ‖r z - r z'‖ := by rw [sub_sub_sub_cancel_left, norm_sub_rev]
    _ ≤ (K_θ : ℝ) * ‖z - z'‖ := by simpa only [dist_eq_norm] using hr.dist_le_mul z z'

/-- For a `K_θ`-Lipschitz decoder `r` and fixed ambient point `x`, the function `z ↦ ‖x - r z‖`
is `K_θ`-Lipschitz. -/
theorem lipschitzWith_norm_sub_decoder {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {K_θ : NNReal} (hr : LipschitzWith K_θ r) (x : EuclideanSpace ℝ (Fin D)) :
    LipschitzWith K_θ (fun z ↦ ‖x - r z‖) :=
  LipschitzWith.of_dist_le_mul fun z z' ↦ by
    rw [Real.dist_eq, dist_eq_norm]
    exact abs_norm_sub_decoder_le hr x z z'

end DiagonalGaussianVAE

/-! ### 3. Certificate Quantities and Set Distance -/

section Certificates

variable {D d : ℕ}

/-- Distance between two subsets `A, B ⊆ ℝ^D`, defined as `inf {dist a b | a ∈ A, b ∈ B}`. -/
noncomputable def setDist (A B : Set (EuclideanSpace ℝ (Fin D))) : ℝ :=
  sInf (Set.image2 dist A B)

/-- Definitional unfolding of `setDist`. -/
theorem setDist_def (A B : Set (EuclideanSpace ℝ (Fin D))) :
    setDist A B = sInf (Set.image2 dist A B) :=
  (rfl)

/-- The set distance `setDist A B` is always nonnegative. -/
theorem setDist_nonneg (A B : Set (EuclideanSpace ℝ (Fin D))) :
    0 ≤ setDist A B := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨a, _, b, _, rfl⟩
  exact dist_nonneg

/-- For any `a ∈ A` and `b ∈ B`, `setDist A B ≤ dist a b`. -/
theorem setDist_le_dist {A B : Set (EuclideanSpace ℝ (Fin D))}
    {a b : EuclideanSpace ℝ (Fin D)} (ha : a ∈ A) (hb : b ∈ B) :
    setDist A B ≤ dist a b := by
  refine csInf_le ⟨0, ?_⟩ (Set.mem_image2_of_mem ha hb)
  rintro _ ⟨x, _, y, _, rfl⟩
  exact dist_nonneg

/-- Any lower bound `c` on all pairwise distances between nonempty sets `A` and `B` satisfies
`c ≤ setDist A B`. -/
theorem le_setDist {A B : Set (EuclideanSpace ℝ (Fin D))} {c : ℝ}
    (hA : A.Nonempty) (hB : B.Nonempty) (hc : ∀ a ∈ A, ∀ b ∈ B, c ≤ dist a b) :
    c ≤ setDist A B := by
  refine le_csInf (hA.image2 hB) ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact hc a ha b hb

/-- If `A` and `B` intersect, their set distance is zero. -/
theorem setDist_eq_zero_of_inter_nonempty {A B : Set (EuclideanSpace ℝ (Fin D))}
    (h : (A ∩ B).Nonempty) :
    setDist A B = 0 := by
  obtain ⟨x, hxA, hxB⟩ := h
  exact le_antisymm ((setDist_le_dist hxA hxB).trans_eq (dist_self x)) (setDist_nonneg A B)

private lemma exists_dist_eq_sInf_image2 {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    (hA : IsCompact A) (hAne : A.Nonempty) (hB : IsCompact B) (hBne : B.Nonempty) :
    ∃ a ∈ A, ∃ b ∈ B, dist a b = sInf (Set.image2 dist A B) := by
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hmin⟩ :=
    (hA.prod hB).exists_isMinOn (hAne.prod hBne) continuous_dist.continuousOn
  refine ⟨a, ha, b, hb, le_antisymm ?_ ?_⟩
  · refine le_csInf (hAne.image2 hBne) ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact hmin (Set.mk_mem_prod hx hy)
  · refine csInf_le ⟨0, ?_⟩ (Set.mem_image2_of_mem ha hb)
    rintro _ ⟨x, _, y, _, rfl⟩
    exact dist_nonneg

/-- On nonempty compact sets `A` and `B`, `setDist A B` is attained by a pair `a ∈ A`, `b ∈ B`. -/
theorem exists_dist_eq_setDist {A B : Set (EuclideanSpace ℝ (Fin D))}
    (hA : IsCompact A) (hAne : A.Nonempty) (hB : IsCompact B) (hBne : B.Nonempty) :
    ∃ a ∈ A, ∃ b ∈ B, dist a b = setDist A B := by
  rw [setDist_def]
  exact exists_dist_eq_sInf_image2 hA hAne hB hBne

/-- Population reconstruction loss `h(x) = E_{Z ~ q_φ(· | x)}[‖x - r(Z)‖]` for a diagonal Gaussian
encoder `(m, s)` and deterministic decoder `r`. -/
noncomputable def popReconLoss (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∫ z, ‖x - r z‖ ∂(diagGaussian (m x) (s x))

/-- Definitional unfolding of `popReconLoss`. -/
theorem popReconLoss_def (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d)) :
    popReconLoss r m s = fun x ↦ ∫ z, ‖x - r z‖ ∂(diagGaussian (m x) (s x)) :=
  (rfl)

/-- Pointwise evaluation of `popReconLoss`. -/
@[simp]
theorem popReconLoss_apply (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin D)) :
    popReconLoss r m s x = ∫ z, ‖x - r z‖ ∂(diagGaussian (m x) (s x)) :=
  (rfl)

/-- The population reconstruction loss `popReconLoss r m s x` is nonnegative. -/
theorem popReconLoss_nonneg (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin D)) :
    0 ≤ popReconLoss r m s x :=
  integral_nonneg fun _ ↦ norm_nonneg _

/-- For a continuous decoder `r` mapping into a bounded set `X`, `z ↦ ‖x - r z‖` is integrable
under every diagonal Gaussian measure. -/
theorem integrable_norm_sub_decoder_diagGaussian
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {X : Set (EuclideanSpace ℝ (Fin D))} (hr : Continuous r)
    (hrX : ∀ z, r z ∈ X) (hX : Bornology.IsBounded X)
    (x : EuclideanSpace ℝ (Fin D)) (m₀ s₀ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z ↦ ‖x - r z‖) (diagGaussian m₀ s₀) := by
  refine Integrable.of_bound
    (continuous_const.sub hr).norm.aestronglyMeasurable
    (‖x - r 0‖ + Metric.diam X) (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  calc
    ‖x - r z‖ = ‖(x - r 0) + (r 0 - r z)‖ := by abel_nf
    _ ≤ ‖x - r 0‖ + ‖r 0 - r z‖ := norm_add_le _ _
    _ = ‖x - r 0‖ + dist (r 0) (r z) := by rw [dist_eq_norm]
    _ ≤ ‖x - r 0‖ + Metric.diam X :=
      add_le_add le_rfl (Metric.dist_le_diam_of_mem hX (hrX 0) (hrX z))

/-- For a Lipschitz decoder `r`, `z ↦ ‖x - r z‖` is integrable under every diagonal Gaussian
measure. -/
theorem integrable_norm_sub_decoder_diagGaussian_of_lipschitzWith
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)} {K_θ : NNReal}
    (hr : LipschitzWith K_θ r) (x : EuclideanSpace ℝ (Fin D))
    (m₀ s₀ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z ↦ ‖x - r z‖) (diagGaussian m₀ s₀) := by
  have hgauss : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖) (diagGaussian m₀ s₀) := by
    rw [diagGaussian_def]
    exact (IsGaussian.integrable_id (μ := multivariateGaussian m₀ (diagCovMatrix s₀))).norm
  have hdom : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖x - r 0‖ + (K_θ : ℝ) * ‖z‖)
      (diagGaussian m₀ s₀) :=
    (integrable_const _).add (hgauss.const_mul _)
  refine hdom.mono' (continuous_const.sub hr.continuous).norm.aestronglyMeasurable (.of_forall ?_)
  intro z
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hsub := abs_norm_sub_decoder_le hr x z 0
  rw [sub_zero] at hsub
  linarith [(abs_le.mp hsub).2]

/-- If `x ∈ X`, `r` maps into `X`, and `X` is bounded, then `popReconLoss r m s x ≤ diam X`. -/
theorem popReconLoss_le_diam {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    (m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d))
    {X : Set (EuclideanSpace ℝ (Fin D))} {x : EuclideanSpace ℝ (Fin D)}
    (hx : x ∈ X) (hrX : ∀ z, r z ∈ X) (hX : Bornology.IsBounded X) :
    popReconLoss r m s x ≤ Metric.diam X := by
  rw [popReconLoss_apply]
  by_cases hint : Integrable (fun z ↦ ‖x - r z‖) (diagGaussian (m x) (s x))
  · calc
      ∫ z, ‖x - r z‖ ∂(diagGaussian (m x) (s x))
          ≤ ∫ _, Metric.diam X ∂(diagGaussian (m x) (s x)) :=
            integral_mono hint (integrable_const _) fun z ↦ by
              simpa only [dist_eq_norm] using Metric.dist_le_diam_of_mem hX hx (hrX z)
      _ = Metric.diam X := by simp
  · rw [integral_undef hint]
    exact Metric.diam_nonneg

/-- Empirical reconstruction loss `R̂_N = N⁻¹ ∑_{i=1}^N h(X_i)` evaluated on a certificate sample
`X_sample : Fin N → ℝ^D`. -/
noncomputable def empReconLoss (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d))
    {N : ℕ} (X_sample : Fin N → EuclideanSpace ℝ (Fin D)) : ℝ :=
  ((N : ℝ)⁻¹) * ∑ i : Fin N, popReconLoss r m s (X_sample i)

/-- Definitional unfolding of `empReconLoss`. -/
theorem empReconLoss_def (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d))
    {N : ℕ} (X_sample : Fin N → EuclideanSpace ℝ (Fin D)) :
    empReconLoss r m s X_sample =
      ((N : ℝ)⁻¹) * ∑ i : Fin N, popReconLoss r m s (X_sample i) :=
  (rfl)

/-- The empirical reconstruction loss is nonnegative. -/
theorem empReconLoss_nonneg (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d))
    {N : ℕ} (X_sample : Fin N → EuclideanSpace ℝ (Fin D)) :
    0 ≤ empReconLoss r m s X_sample := by
  rw [empReconLoss_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun i _ ↦ popReconLoss_nonneg r m s (X_sample i))

/-- If all sample points and decoded points lie in a bounded set `X`, then
`empReconLoss r m s X_sample ≤ diam X`. -/
theorem empReconLoss_le_diam {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    (m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d))
    {X : Set (EuclideanSpace ℝ (Fin D))} {N : ℕ}
    {X_sample : Fin N → EuclideanSpace ℝ (Fin D)}
    (hsample : ∀ i, X_sample i ∈ X) (hrX : ∀ z, r z ∈ X) (hX : Bornology.IsBounded X) :
    empReconLoss r m s X_sample ≤ Metric.diam X := by
  rw [empReconLoss_def]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Metric.diam_nonneg]
  · have hsum :
        ∑ i : Fin N, popReconLoss r m s (X_sample i) ≤ (N : ℝ) * Metric.diam X := by
      calc
        ∑ i : Fin N, popReconLoss r m s (X_sample i)
            ≤ ∑ _i : Fin N, Metric.diam X :=
              Finset.sum_le_sum fun i _ ↦ popReconLoss_le_diam m s (hsample i) hrX hX
        _ = (N : ℝ) * Metric.diam X := by simp
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    calc
      (N : ℝ)⁻¹ * ∑ i : Fin N, popReconLoss r m s (X_sample i)
          ≤ (N : ℝ)⁻¹ * ((N : ℝ) * Metric.diam X) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNpos.le)
      _ = Metric.diam X := inv_mul_cancel_left₀ hNpos.ne' (Metric.diam X)

/-- The PAC–Bayes population reconstruction bound `ε_N^{PB}`. -/
noncomputable def pacBayesBound (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d))
    (D_X K_φ K_θ lam η : ℝ) {N : ℕ} (X_sample : Fin N → EuclideanSpace ℝ (Fin D)) : ℝ :=
  empReconLoss r m s X_sample +
    lam⁻¹ *
      ((∑ i : Fin N,
        (InformationTheory.klDiv (diagGaussian (m (X_sample i)) (s (X_sample i)))
          (stdGaussianPrior d)).toReal) +
        lam * K_φ * K_θ * D_X + Real.log η⁻¹ + lam ^ 2 * D_X ^ 2 / (8 * (N : ℝ)))

/-- Definitional unfolding of `pacBayesBound`. -/
theorem pacBayesBound_def (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d))
    (D_X K_φ K_θ lam η : ℝ) {N : ℕ} (X_sample : Fin N → EuclideanSpace ℝ (Fin D)) :
    pacBayesBound r m s D_X K_φ K_θ lam η X_sample =
      empReconLoss r m s X_sample +
        lam⁻¹ *
          ((∑ i : Fin N,
            (InformationTheory.klDiv (diagGaussian (m (X_sample i)) (s (X_sample i)))
              (stdGaussianPrior d)).toReal) +
            lam * K_φ * K_θ * D_X + Real.log η⁻¹ + lam ^ 2 * D_X ^ 2 / (8 * (N : ℝ))) :=
  (rfl)

/-- The PAC–Bayes reconstruction bound is nonnegative under standard parameter sign assumptions
(`0 ≤ D_X`, `0 ≤ K_φ`, `0 ≤ K_θ`, `0 < lam`, `0 < η ≤ 1`). -/
theorem pacBayesBound_nonneg (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d))
    {D_X K_φ K_θ lam η : ℝ} (hDX : 0 ≤ D_X) (hKφ : 0 ≤ K_φ) (hKθ : 0 ≤ K_θ)
    (hlam : 0 < lam) (hη0 : 0 < η) (hη1 : η ≤ 1)
    {N : ℕ} (X_sample : Fin N → EuclideanSpace ℝ (Fin D)) :
    0 ≤ pacBayesBound r m s D_X K_φ K_θ lam η X_sample := by
  rw [pacBayesBound_def]
  have hemp : 0 ≤ empReconLoss r m s X_sample := empReconLoss_nonneg r m s X_sample
  have hkl : 0 ≤ ∑ i : Fin N,
      (InformationTheory.klDiv (diagGaussian (m (X_sample i)) (s (X_sample i)))
        (stdGaussianPrior d)).toReal :=
    Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hlog : 0 ≤ Real.log η⁻¹ := Real.log_nonneg ((one_le_inv₀ hη0).mpr hη1)
  have hterm : 0 ≤ lam * K_φ * K_θ * D_X := by positivity
  have hquad : 0 ≤ lam ^ 2 * D_X ^ 2 / (8 * (N : ℝ)) := by positivity
  have hbr : 0 ≤ (∑ i : Fin N,
        (InformationTheory.klDiv (diagGaussian (m (X_sample i)) (s (X_sample i)))
          (stdGaussianPrior d)).toReal) +
      lam * K_φ * K_θ * D_X + Real.log η⁻¹ + lam ^ 2 * D_X ^ 2 / (8 * (N : ℝ)) := by
    linarith
  exact add_nonneg hemp (mul_nonneg (inv_nonneg.mpr hlam.le) hbr)

/-- Truncated PAC–Bayes reconstruction bound `ε̄_N^{PB} = min(D_X, ε_N^{PB})`. -/
noncomputable def truncPacBayesBound (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d))
    (D_X K_φ K_θ lam η : ℝ) {N : ℕ} (X_sample : Fin N → EuclideanSpace ℝ (Fin D)) : ℝ :=
  min D_X (pacBayesBound r m s D_X K_φ K_θ lam η X_sample)

/-- Definitional unfolding of `truncPacBayesBound`. -/
theorem truncPacBayesBound_def (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d))
    (D_X K_φ K_θ lam η : ℝ) {N : ℕ} (X_sample : Fin N → EuclideanSpace ℝ (Fin D)) :
    truncPacBayesBound r m s D_X K_φ K_θ lam η X_sample =
      min D_X (pacBayesBound r m s D_X K_φ K_θ lam η X_sample) :=
  (rfl)

/-- The truncated PAC–Bayes bound is bounded above by the domain diameter `D_X`. -/
theorem truncPacBayesBound_le_diam (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d))
    (D_X K_φ K_θ lam η : ℝ) {N : ℕ} (X_sample : Fin N → EuclideanSpace ℝ (Fin D)) :
    truncPacBayesBound r m s D_X K_φ K_θ lam η X_sample ≤ D_X :=
  min_le_left _ _

/-- The truncated PAC–Bayes bound is bounded above by `pacBayesBound`. -/
theorem truncPacBayesBound_le_pacBayesBound
    (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d))
    (D_X K_φ K_θ lam η : ℝ) {N : ℕ} (X_sample : Fin N → EuclideanSpace ℝ (Fin D)) :
    truncPacBayesBound r m s D_X K_φ K_θ lam η X_sample ≤
      pacBayesBound r m s D_X K_φ K_θ lam η X_sample :=
  min_le_right _ _

/-- The truncated PAC–Bayes bound is nonnegative under standard parameter sign assumptions. -/
theorem truncPacBayesBound_nonneg (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d))
    {D_X K_φ K_θ lam η : ℝ} (hDX : 0 ≤ D_X) (hKφ : 0 ≤ K_φ) (hKθ : 0 ≤ K_θ)
    (hlam : 0 < lam) (hη0 : 0 < η) (hη1 : η ≤ 1)
    {N : ℕ} (X_sample : Fin N → EuclideanSpace ℝ (Fin D)) :
    0 ≤ truncPacBayesBound r m s D_X K_φ K_θ lam η X_sample :=
  le_min hDX (pacBayesBound_nonneg r m s hDX hKφ hKθ hlam hη0 hη1 X_sample)

/-- Infimum `inf_{0 < ρ ≤ ρ₀} (K_u * ρ + ε / (c_μ * ρ^m_dim))` used to convert an average
reconstruction bound into a uniform bound under a local lower-mass condition. -/
noncomputable def avgToUniformInf (K_u c_μ m_dim ρ₀ ε : ℝ) : ℝ :=
  sInf ((fun ρ : ℝ ↦ K_u * ρ + ε / (c_μ * ρ ^ m_dim)) '' Set.Ioc 0 ρ₀)

/-- Definitional unfolding of `avgToUniformInf`. -/
theorem avgToUniformInf_def (K_u c_μ m_dim ρ₀ ε : ℝ) :
    avgToUniformInf K_u c_μ m_dim ρ₀ ε =
      sInf ((fun ρ : ℝ ↦ K_u * ρ + ε / (c_μ * ρ ^ m_dim)) '' Set.Ioc 0 ρ₀) :=
  (rfl)

/-- `avgToUniformInf` is nonnegative whenever `0 ≤ K_u`, `0 ≤ c_μ`, and `0 ≤ ε`. -/
theorem avgToUniformInf_nonneg {K_u c_μ ε : ℝ} (m_dim ρ₀ : ℝ)
    (hKu : 0 ≤ K_u) (hc : 0 ≤ c_μ) (hε : 0 ≤ ε) :
    0 ≤ avgToUniformInf K_u c_μ m_dim ρ₀ ε := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨ρ, hρ, rfl⟩
  have hρpos : 0 < ρ := hρ.1
  have hrpow : 0 ≤ ρ ^ m_dim := Real.rpow_nonneg hρpos.le m_dim
  exact add_nonneg (mul_nonneg hKu hρpos.le) (div_nonneg hε (mul_nonneg hc hrpow))

/-- Every radius `ρ ∈ (0, ρ₀]` yields an upper bound on `avgToUniformInf`. -/
theorem avgToUniformInf_le {K_u c_μ m_dim ρ₀ ε ρ : ℝ}
    (hKu : 0 ≤ K_u) (hc : 0 ≤ c_μ) (hε : 0 ≤ ε) (hρ : ρ ∈ Set.Ioc 0 ρ₀) :
    avgToUniformInf K_u c_μ m_dim ρ₀ ε ≤ K_u * ρ + ε / (c_μ * ρ ^ m_dim) := by
  refine csInf_le ⟨0, ?_⟩ (Set.mem_image_of_mem _ hρ)
  rintro _ ⟨r, hr, rfl⟩
  have hrpos : 0 < r := hr.1
  exact add_nonneg (mul_nonneg hKu hrpos.le)
    (div_nonneg hε (mul_nonneg hc (Real.rpow_nonneg hrpos.le m_dim)))

/-- Any uniform lower bound over `ρ ∈ (0, ρ₀]` (`0 < ρ₀`) bounds `avgToUniformInf` from below. -/
theorem le_avgToUniformInf {K_u c_μ m_dim ρ₀ ε C : ℝ} (hρ₀ : 0 < ρ₀)
    (hC : ∀ ρ ∈ Set.Ioc 0 ρ₀, C ≤ K_u * ρ + ε / (c_μ * ρ ^ m_dim)) :
    C ≤ avgToUniformInf K_u c_μ m_dim ρ₀ ε := by
  refine le_csInf ((Set.nonempty_Ioc.mpr hρ₀).image _) ?_
  rintro _ ⟨ρ, hρ, rfl⟩
  exact hC ρ hρ

/-- `avgToUniformInf` is monotone in its average-error argument `ε`. -/
theorem avgToUniformInf_mono_right {K_u c_μ m_dim ρ₀ ε₁ ε₂ : ℝ}
    (hKu : 0 ≤ K_u) (hc : 0 ≤ c_μ) (hρ₀ : 0 < ρ₀) (hε₁ : 0 ≤ ε₁) (hle : ε₁ ≤ ε₂) :
    avgToUniformInf K_u c_μ m_dim ρ₀ ε₁ ≤ avgToUniformInf K_u c_μ m_dim ρ₀ ε₂ := by
  refine le_avgToUniformInf hρ₀ fun ρ hρ ↦ ?_
  have hden : 0 ≤ c_μ * ρ ^ m_dim := mul_nonneg hc (Real.rpow_nonneg hρ.1.le m_dim)
  exact (avgToUniformInf_le hKu hc hε₁ hρ).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right hle hden))

/-- The uniform reconstruction certificate
`ε_N^{cert} = min(D_X, β₀⁻¹ * inf_{0 < ρ ≤ ρ₀} [(1 + K_φ * K_θ) * ρ + ε_bar / (c_μ * ρ^m_dim)])`. -/
noncomputable def uniformReconCert (D_X β₀ K_φ K_θ c_μ m_dim ρ₀ ε_bar : ℝ) : ℝ :=
  min D_X (β₀⁻¹ * avgToUniformInf (1 + K_φ * K_θ) c_μ m_dim ρ₀ ε_bar)

/-- Definitional unfolding of `uniformReconCert`. -/
theorem uniformReconCert_def (D_X β₀ K_φ K_θ c_μ m_dim ρ₀ ε_bar : ℝ) :
    uniformReconCert D_X β₀ K_φ K_θ c_μ m_dim ρ₀ ε_bar =
      min D_X (β₀⁻¹ * avgToUniformInf (1 + K_φ * K_θ) c_μ m_dim ρ₀ ε_bar) :=
  (rfl)

/-- The uniform reconstruction certificate is bounded above by the domain diameter `D_X`. -/
theorem uniformReconCert_le_diam (D_X β₀ K_φ K_θ c_μ m_dim ρ₀ ε_bar : ℝ) :
    uniformReconCert D_X β₀ K_φ K_θ c_μ m_dim ρ₀ ε_bar ≤ D_X :=
  min_le_left _ _

/-- The uniform reconstruction certificate is bounded above by the scaled average-to-uniform
infimum. -/
theorem uniformReconCert_le_inv_mul_avgToUniformInf (D_X β₀ K_φ K_θ c_μ m_dim ρ₀ ε_bar : ℝ) :
    uniformReconCert D_X β₀ K_φ K_θ c_μ m_dim ρ₀ ε_bar ≤
      β₀⁻¹ * avgToUniformInf (1 + K_φ * K_θ) c_μ m_dim ρ₀ ε_bar :=
  min_le_right _ _

/-- The uniform reconstruction certificate is nonnegative whenever its parameters are
nonnegative. -/
theorem uniformReconCert_nonneg {D_X β₀ K_φ K_θ c_μ ε_bar : ℝ} (m_dim ρ₀ : ℝ)
    (hDX : 0 ≤ D_X) (hβ₀ : 0 ≤ β₀) (hKφ : 0 ≤ K_φ) (hKθ : 0 ≤ K_θ)
    (hc : 0 ≤ c_μ) (hε : 0 ≤ ε_bar) :
    0 ≤ uniformReconCert D_X β₀ K_φ K_θ c_μ m_dim ρ₀ ε_bar := by
  refine le_min hDX (mul_nonneg (inv_nonneg.mpr hβ₀) ?_)
  exact avgToUniformInf_nonneg m_dim ρ₀ (by positivity) hc hε

end Certificates

/-! ### 4. Preliminaries and Diagnostics -/

section PreliminariesAndDiagnostics

variable {D d : ℕ}

/-- Soft triplet-loss smoothing function `ψ_ν(t) = tanh(t / (2 * ν))`. -/
noncomputable def tripletSmooth (ν t : ℝ) : ℝ :=
  Real.tanh (t / (2 * ν))

/-- Definitional unfolding of `tripletSmooth`. -/
theorem tripletSmooth_def (ν t : ℝ) :
    tripletSmooth ν t = Real.tanh (t / (2 * ν)) :=
  (rfl)

/-- At `t = 0`, the smoothing function vanishes. -/
@[simp]
theorem tripletSmooth_zero_right (ν : ℝ) :
    tripletSmooth ν 0 = 0 := by
  rw [tripletSmooth_def, zero_div, Real.tanh_zero]

private lemma tanh_eq_one_sub_exp_div (u : ℝ) :
    Real.tanh u = (1 - Real.exp (-2 * u)) / (1 + Real.exp (-2 * u)) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hden1 : (Real.exp u + Real.exp (-u)) / 2 ≠ 0 := by positivity
  have hden2 : 1 + Real.exp (-2 * u) ≠ 0 := by positivity
  rw [div_eq_div_iff hden1 hden2]
  have hmul : Real.exp u * Real.exp (-2 * u) = Real.exp (-u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    (Real.exp u - Real.exp (-u)) / 2 * (1 + Real.exp (-2 * u))
        = (Real.exp u + Real.exp u * Real.exp (-2 * u) - Real.exp (-u) -
            Real.exp (-u) * Real.exp (-2 * u)) / 2 := by ring
    _ = (Real.exp u + Real.exp (-u) - Real.exp (-u) -
            Real.exp (-u) * Real.exp (-2 * u)) / 2 := by rw [hmul]
    _ = (Real.exp u - Real.exp (-u) * Real.exp (-2 * u)) / 2 := by ring
    _ = (Real.exp u + Real.exp (-u) - Real.exp u * Real.exp (-2 * u) -
            Real.exp (-u) * Real.exp (-2 * u)) / 2 := by rw [hmul]; ring
    _ = (1 - Real.exp (-2 * u)) * ((Real.exp u + Real.exp (-u)) / 2) := by ring

private lemma tendsto_tanh_atTop :
    Filter.Tendsto Real.tanh Filter.atTop (nhds 1) := by
  have hexp : Filter.Tendsto (fun u : ℝ ↦ Real.exp (-2 * u)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) Filter.tendsto_id)
  have hquot :
      Filter.Tendsto (fun u : ℝ ↦ (1 - Real.exp (-2 * u)) / (1 + Real.exp (-2 * u)))
        Filter.atTop (nhds ((1 - 0) / (1 + 0))) :=
    (tendsto_const_nhds.sub hexp).div (tendsto_const_nhds.add hexp) (by norm_num)
  have hfun : (fun u : ℝ ↦ (1 - Real.exp (-2 * u)) / (1 + Real.exp (-2 * u))) = Real.tanh :=
    funext fun u ↦ (tanh_eq_one_sub_exp_div u).symm
  simpa only [hfun, sub_zero, add_zero, div_one] using hquot

/-- For strictly positive `t`, the soft-triplet smoothing function `ψ_ν(t) = tanh(t / (2 * ν))`
converges to `1` as `ν → 0⁺`. -/
theorem tendsto_tripletSmooth_nhdsWithin_zero {t : ℝ} (ht : 0 < t) :
    Filter.Tendsto (fun ν ↦ tripletSmooth ν t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have h2 : Filter.Tendsto (fun ν : ℝ ↦ 2 * ν)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Filter.Tendsto (fun ν : ℝ ↦ 2 * ν) (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * 0)) :=
        (continuous_const_mul (2 : ℝ)).continuousWithinAt
      simpa only [mul_zero] using hc
    · exact eventually_nhdsWithin_of_forall fun ν hν ↦ mul_pos two_pos hν
  have harg : Filter.Tendsto (fun ν : ℝ ↦ t / (2 * ν))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    have hmul : Filter.Tendsto (fun ν : ℝ ↦ t * (2 * ν)⁻¹)
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
      Filter.Tendsto.const_mul_atTop ht (tendsto_inv_nhdsGT_zero.comp h2)
    simpa only [div_eq_mul_inv] using hmul
  simpa only [tripletSmooth_def, Function.comp_def] using tendsto_tanh_atTop.comp harg

/-- Diagnostic VAE-induced representation floor (decoder-support floor)
`Δ_rep = inf_{u ∈ U} max(f(xMap(u)) - fStar, 0)`. -/
noncomputable def diagnosticRepFloor (f : EuclideanSpace ℝ (Fin D) → ℝ) (fStar : ℝ)
    (xMap : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (U : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sInf ((fun u ↦ max (f (xMap u) - fStar) 0) '' U)

/-- Definitional unfolding of `diagnosticRepFloor`. -/
theorem diagnosticRepFloor_def (f : EuclideanSpace ℝ (Fin D) → ℝ) (fStar : ℝ)
    (xMap : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (U : Set (EuclideanSpace ℝ (Fin d))) :
    diagnosticRepFloor f fStar xMap U =
      sInf ((fun u ↦ max (f (xMap u) - fStar) 0) '' U) :=
  (rfl)

/-- The diagnostic representation floor is always nonnegative. -/
theorem diagnosticRepFloor_nonneg (f : EuclideanSpace ℝ (Fin D) → ℝ) (fStar : ℝ)
    (xMap : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (U : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ diagnosticRepFloor f fStar xMap U := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨_, _, rfl⟩
  exact le_max_right _ _

/-- The diagnostic representation floor equals the infimum over the decoder-supported ambient set
`xMap '' U`. -/
theorem diagnosticRepFloor_eq_image (f : EuclideanSpace ℝ (Fin D) → ℝ) (fStar : ℝ)
    (xMap : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (U : Set (EuclideanSpace ℝ (Fin d))) :
    diagnosticRepFloor f fStar xMap U =
      sInf ((fun x ↦ max (f x - fStar) 0) '' (xMap '' U)) := by
  rw [diagnosticRepFloor_def, Set.image_image]

/-- Every feasible latent candidate `u ∈ U` gives an upper bound on `diagnosticRepFloor`. -/
theorem diagnosticRepFloor_le {f : EuclideanSpace ℝ (Fin D) → ℝ} {fStar : ℝ}
    {xMap : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {U : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ U) :
    diagnosticRepFloor f fStar xMap U ≤ max (f (xMap u) - fStar) 0 := by
  refine csInf_le ⟨0, ?_⟩ (Set.mem_image_of_mem _ hu)
  rintro _ ⟨_, _, rfl⟩
  exact le_max_right _ _

/-- Any finite nonempty search over feasible points `S ⊆ U` yields a valid upper estimate of the
diagnostic representation floor. -/
theorem diagnosticRepFloor_le_finite_estimate {f : EuclideanSpace ℝ (Fin D) → ℝ} {fStar : ℝ}
    {xMap : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {U : Set (EuclideanSpace ℝ (Fin d))} {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hS : S.Nonempty) (hSU : ∀ u ∈ S, u ∈ U) :
    diagnosticRepFloor f fStar xMap U ≤
      S.inf' hS (fun u ↦ max (f (xMap u) - fStar) 0) :=
  Finset.le_inf' hS _ fun u hu ↦ diagnosticRepFloor_le (hSU u hu)

end PreliminariesAndDiagnostics

end Papers.arxiv_2510_15435
