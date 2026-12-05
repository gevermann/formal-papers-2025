module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shelby Cox, John Sabol, Roan Talbut, Ruriko
   Yoshida, "Tropical Fermat-Weber Points over Spaces of $M$-Ultrametrics", arXiv:2505.09584v1,
   https://arxiv.org/abs/2505.09584v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2505_09584.GaussianTropNorm
public import Papers.arxiv_2505_09584.SafetyRadius

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Tactic

/-!
# Stochastic Safety Radius of Tropical Fermat–Weber $M$-Ultrametrics

This module formalizes the stochastic safety radius for Fermat–Weber $M$-ultrametrics over Bergman
fans from *Tropical Fermat-Weber Points over Spaces of $M$-Ultrametrics* (`arXiv:2505.09584v1`,
Section 3.1) under standard Lean axioms:

1. **Borel measurability and law invariance of cone recovery**: $\sigma$-compactness of relative
   interiors of subsets of $\mathbb{R}^\iota$ and their quotient images in `TropProjTorus ι`, Borel
   measurability of the Fermat–Weber cone-recovery event
   $\{\varepsilon \mid \pi_M(\mathrm{FW}(v + \varepsilon)) \cap \mathrm{relint}\, K \neq
   \emptyset\}$, reindexing invariance across finite sample types, and exact pushforward
   invariance under mutually independent `HasLaw` Gaussian perturbation families on general
   probability spaces.
2. **Fermat–Weber $M$-ultrametric $\eta$-stochastic safety radius**: both the fixed-sample-size
   predicate `IsFWStochasticSafetyRadiusAt M η n s` and the sample-size-uniform predicate
   `IsFWStochasticSafetyRadius M η s`, together with monotonicity in $s$ and $\eta$, polymorphic
   sample-index and general probability-space application APIs, and the phylogenetic leaf-to-pair
   logarithmic scaling limit $\sqrt{\log \binom{p}{2}} / \sqrt{2 \log p} \to 1$.
3. **Positivity and $1 / 8$ asymptotic limit of the stochastic safety radius**: admissibility of
   the explicit Chebyshev threshold `gaussSafetyThreshold η n (Fintype.card ι)`, existence of a
   strictly positive stochastic safety radius $s > 0$ for every $\eta > 0$, $n \ge 1$, $q \ge 2$,
   and loopless connected matroid $M$ (both at fixed $n$ and uniformly across all $n \ge 1$), and
   existence of an $\eta$-stochastic safety radius $s > 1 / 8 - \delta$ for all sufficiently large
   ambient dimensions $q$ and sample sizes $n$, accompanied by intended-domain non-vacuity
   witnesses in rank $1$ ($U_{1,2}$) and rank $2$ ($U_{2,3} \cong M(K_3)$).

## Main declarations

* `Papers.arxiv_2505_09584.measurableSet_fwBergmanSet_add_inter_intrinsicInterior_nonempty`,
  `Papers.arxiv_2505_09584.measureReal_fwBergmanSet_add_inter_intrinsicInterior_of_iIndepFun`:
  Borel measurability and law invariance of the Fermat–Weber cone-recovery event.
* `Papers.arxiv_2505_09584.IsFWStochasticSafetyRadiusAt`,
  `Papers.arxiv_2505_09584.IsFWStochasticSafetyRadius`: fixed-sample-size and uniform
  $\eta$-stochastic safety radius predicates for Fermat–Weber $M$-ultrametrics.
* `Papers.arxiv_2505_09584.IsFWStochasticSafetyRadiusAt.apply_fintype`,
  `Papers.arxiv_2505_09584.IsFWStochasticSafetyRadiusAt.apply_iIndepFun`,
  `Papers.arxiv_2505_09584.IsFWStochasticSafetyRadius.apply_fintype`,
  `Papers.arxiv_2505_09584.IsFWStochasticSafetyRadius.apply_iIndepFun`: polymorphic finite-sample
  and abstract probability-space application theorems.
* `Papers.arxiv_2505_09584.tendsto_sqrt_log_choose_two_div_sqrt_two_mul_log`: asymptotic scaling
  $\sqrt{\log \binom{p}{2}} / \sqrt{2 \log p} \to 1$ as $p \to \infty$.
* `Papers.arxiv_2505_09584.isFWStochasticSafetyRadiusAt_gaussSafetyThreshold`,
  `Papers.arxiv_2505_09584.isFWStochasticSafetyRadius_gaussSafetyThreshold_one`: admissibility of
  the explicit Chebyshev stochastic safety threshold.
* `Papers.arxiv_2505_09584.exists_pos_isFWStochasticSafetyRadiusAt`,
  `Papers.arxiv_2505_09584.exists_pos_isFWStochasticSafetyRadius`: strict positivity of the
  $\eta$-stochastic safety radius.
* `Papers.arxiv_2505_09584.exists_isFWStochasticSafetyRadius_gt_one_div_eight_sub`,
  `Papers.arxiv_2505_09584.exists_fin_isFWStochasticSafetyRadiusAt_gt_one_div_eight_sub`:
  asymptotic $1 / 8 - \delta$ lower bound on the $\eta$-stochastic safety radius.

## Source correspondence

* `subsec:stochastic safety radius` (`prototype.tex`, lines 907–956):
  - Definition of FW $M$-ultrametric $\eta$-stochastic safety radius (lines 914–922):
    `IsFWStochasticSafetyRadiusAt`, `IsFWStochasticSafetyRadius`,
    `IsFWStochasticSafetyRadiusAtUnrepaired`, `IsFWStochasticSafetyRadiusUnrepaired`.
  - Phylogenetic dimension scaling $\sqrt{\log \binom{p}{2}} \approx \sqrt{2 \log p}$ (lines
    924–927): `tendsto_sqrt_log_choose_two_div_sqrt_two_mul_log`.
  - Main stochastic safety radius theorem and Chebyshev–extreme-value proof (lines 929–955):
    `isFWStochasticSafetyRadiusAt_gaussSafetyThreshold`,
    `isFWStochasticSafetyRadius_gaussSafetyThreshold_one`,
    `exists_pos_isFWStochasticSafetyRadiusAt`, `exists_pos_isFWStochasticSafetyRadius`,
    `exists_isFWStochasticSafetyRadius_gt_one_div_eight_sub`,
    `exists_fin_isFWStochasticSafetyRadiusAt_gt_one_div_eight_sub`.

## Formalization Notes

1. **Inherited relative-interior domain in $\widetilde{w}_{\min}$**: Following `SafetyRadius.lean`,
   `IsFWStochasticSafetyRadiusAt` and `IsFWStochasticSafetyRadius` use `fwConeClearance` (taking
   the supremum of $w_{\min}$ over $\pi_M(\mathrm{FW}(S)) \cap \mathrm{relint}\, K$, which equals
   the boundary-distance maximum); the literal un-repaired variants over $K$ are also recorded as
   `IsFWStochasticSafetyRadiusAtUnrepaired` and `IsFWStochasticSafetyRadiusUnrepaired`.
2. **Standing positivity hypotheses $n \ge 1$ and $q \ge 2$**: Consistent with the paper's standing
   assumptions of nonempty finite samples $S = \{v_1, \dots, v_n\}$ (`prototype.tex`, line 653) and
   ground sets of size $q \ge 2$ (`prototype.tex`, line 124), strict positivity of the stochastic
   safety threshold requires $1 \le n$ and $2 \le q$ (for $q \le 1$, $\log q = 0$ and
   $E(q) = V(q) = 0$).
-/

public section

namespace Papers.arxiv_2505_09584

open Filter MeasureTheory ProbabilityTheory Set Matroid
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Measurability and Law Invariance of Fermat–Weber Cone Recovery -/

section ConeRecoveryMeasurability

private lemma sSup_nonneg_of_forall_nonneg {s : Set ℝ} (h : ∀ x ∈ s, 0 ≤ x) : 0 ≤ sSup s := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · by_cases hbdd : BddAbove s
    · exact (h x hx).trans (le_csSup hbdd hx)
    · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Nonnegativity of the repaired Fermat–Weber cone clearance `fwConeClearance M v K`. -/
theorem fwConeClearance_nonneg {ι : Type*} (M : Matroid ι) [Fintype ι] {κ : Type*} [Fintype κ]
    (v : κ → TropProjTorus ι) (K : Set (ι → ℝ)) :
    0 ≤ fwConeClearance M v K := by
  rw [fwConeClearance_def]
  refine sSup_nonneg_of_forall_nonneg ?_
  rintro _ ⟨x, -, rfl⟩
  exact circuitGapTorus_nonneg M x

/-- Nonnegativity of the un-repaired cone clearance expression `fwConeClearanceUnrepaired M v K`. -/
theorem fwConeClearanceUnrepaired_nonneg {ι : Type*} (M : Matroid ι) [Fintype ι] {κ : Type*}
    [Fintype κ] (v : κ → TropProjTorus ι) (K : Set (ι → ℝ)) :
    0 ≤ fwConeClearanceUnrepaired M v K := by
  rw [fwConeClearanceUnrepaired_def]
  refine sSup_nonneg_of_forall_nonneg ?_
  rintro _ ⟨x, -, rfl⟩
  exact circuitGapTorus_nonneg M x

private lemma lipschitzWith_two_tropProjTorus_mk (ι : Type*) [Fintype ι] :
    LipschitzWith 2 (TropProjTorus.mk (ι := ι)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [TropProjTorus.dist_mk, tropDist_def, dist_comm, dist_eq_norm, NNReal.coe_ofNat]
  exact tropNorm_le_two_mul_norm (y - x)

@[fun_prop]
private lemma continuous_tropProjTorus_mk {ι : Type*} [Fintype ι] :
    Continuous (TropProjTorus.mk (ι := ι)) :=
  (lipschitzWith_two_tropProjTorus_mk ι).continuous

private lemma measurableSet_of_isSigmaCompact {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {s : Set X} (hs : IsSigmaCompact s) :
    MeasurableSet s := by
  obtain ⟨K, hcomp, rfl⟩ := hs
  exact MeasurableSet.iUnion fun n ↦ (hcomp n).isClosed.measurableSet

/-- For every subset `K : Set (ι → ℝ)` of a finite-dimensional coordinate space, its relative
interior `intrinsicInterior ℝ K` is $\sigma$-compact. -/
theorem isSigmaCompact_intrinsicInterior {ι : Type*} [Finite ι] (K : Set (ι → ℝ)) :
    IsSigmaCompact (intrinsicInterior ℝ K) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  unfold intrinsicInterior
  obtain ⟨W, hW_open, hVW⟩ := isOpen_induced_iff.1
    (isOpen_interior : IsOpen (interior ((↑) ⁻¹' K : Set (affineSpan ℝ K))))
  have himg : ((↑) '' interior ((↑) ⁻¹' K : Set (affineSpan ℝ K)) : Set (ι → ℝ)) =
      (affineSpan ℝ K : Set (ι → ℝ)) ∩ W := by
    rw [← hVW]
    ext x
    exact ⟨fun ⟨y, hy, hx⟩ ↦ hx ▸ ⟨y.2, hy⟩, fun ⟨hxK, hxW⟩ ↦ ⟨⟨x, hxK⟩, hxW, rfl⟩⟩
  rw [himg]
  have hF_closed : IsClosed (affineSpan ℝ K : Set (ι → ℝ)) :=
    AffineSubspace.isClosed_of_finiteDimensional (E := ι → ℝ) (s := affineSpan ℝ K)
  let _ : LocallyCompactSpace W := hW_open.locallyCompactSpace
  let S : Set W := (↑) ⁻¹' (affineSpan ℝ K : Set (ι → ℝ))
  have hS_closed : IsClosed S := hF_closed.preimage continuous_subtype_val
  have hS_sigma : IsSigmaCompact S :=
    isSigmaCompact_univ.of_isClosed_subset hS_closed (subset_univ _)
  have hSW : ((↑) '' S : Set (ι → ℝ)) = (affineSpan ℝ K : Set (ι → ℝ)) ∩ W := by
    rw [Subtype.image_preimage_coe, inter_comm]
  rw [← hSW]
  exact hS_sigma.image continuous_subtype_val

/-- Quotient image `TropProjTorus.mk '' intrinsicInterior ℝ K` in `TropProjTorus ι` is
$\sigma$-compact for every `K : Set (ι → ℝ)`. -/
theorem isSigmaCompact_image_mk_intrinsicInterior {ι : Type*} [Fintype ι] (K : Set (ι → ℝ)) :
    IsSigmaCompact (TropProjTorus.mk '' intrinsicInterior ℝ K) :=
  (isSigmaCompact_intrinsicInterior K).image continuous_tropProjTorus_mk

private lemma measurableSet_fwBergmanSet_add_inter_closed_nonempty {κ ι : Type*} [Fintype κ]
    [Fintype ι] (M : Matroid ι) (v : κ → TropProjTorus ι) {C : Set (TropProjTorus ι)}
    (hC : IsClosed C) :
    MeasurableSet {ε : κ → ι → ℝ |
      (fwBergmanSet M (fun j ↦ v j + TropProjTorus.mk (ε j)) ∩ C).Nonempty} := by
  let w : (κ → ι → ℝ) → κ → TropProjTorus ι := fun ε j ↦ v j + TropProjTorus.mk (ε j)
  have hfwFun_cont : Continuous (fun p : (κ → ι → ℝ) × TropProjTorus ι ↦
      fermatWeberFun (w p.1) p.2) := by
    simp only [fermatWeberFun_def, w]
    fun_prop
  have hfwFun_const_cont : ∀ z : TropProjTorus ι,
      Continuous (fun p : (κ → ι → ℝ) × TropProjTorus ι ↦ fermatWeberFun (w p.1) z) := fun z ↦ by
    simp only [fermatWeberFun_def, w]
    fun_prop
  let G : Set ((κ → ι → ℝ) × TropProjTorus ι) :=
    (⋂ z : TropProjTorus ι, {p | fermatWeberFun (w p.1) p.2 ≤ fermatWeberFun (w p.1) z}) ∩
      {p | bergmanProj M p.2 ∈ C}
  have hG_closed : IsClosed G :=
    (isClosed_iInter fun z ↦ isClosed_le hfwFun_cont (hfwFun_const_cont z)).inter
      (hC.preimage ((lipschitzWith_one_bergmanProj M).continuous.comp continuous_snd))
  have hG_sigma : IsSigmaCompact G :=
    isSigmaCompact_univ.of_isClosed_subset hG_closed (subset_univ _)
  have heq : {ε : κ → ι → ℝ | (fwBergmanSet M (w ε) ∩ C).Nonempty} = Prod.fst '' G := by
    ext ε
    simp only [G, Set.mem_ofPred_eq, Set.Nonempty, mem_inter_iff, mem_fwBergmanSet_iff,
      mem_fermatWeberSet_iff, mem_image, Prod.exists, mem_iInter]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, hxC⟩
      exact ⟨ε, x, ⟨hx, hxC⟩, rfl⟩
    · rintro ⟨_, x, ⟨hx, hxC⟩, rfl⟩
      exact ⟨bergmanProj M x, ⟨x, hx, rfl⟩, hxC⟩
  rw [heq]
  exact measurableSet_of_isSigmaCompact (hG_sigma.image continuous_fst)

/-- Borel measurability of the Fermat–Weber cone-recovery event
$\{\varepsilon \mid \pi_M(\mathrm{FW}(v + \varepsilon)) \cap \mathrm{relint}\, K \neq \emptyset\}$
on `κ → ι → ℝ`. -/
theorem measurableSet_fwBergmanSet_add_inter_intrinsicInterior_nonempty
    {κ ι : Type*} [Fintype κ] [Fintype ι] (M : Matroid ι)
    (v : κ → TropProjTorus ι) (K : Set (ι → ℝ)) :
    MeasurableSet {ε : κ → ι → ℝ |
      (fwBergmanSet M (fun j ↦ v j + TropProjTorus.mk (ε j)) ∩
        (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty} := by
  obtain ⟨C, hC_comp, hC_union⟩ := isSigmaCompact_image_mk_intrinsicInterior K
  have heq : {ε : κ → ι → ℝ |
      (fwBergmanSet M (fun j ↦ v j + TropProjTorus.mk (ε j)) ∩
        (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty} =
      ⋃ m : ℕ, {ε : κ → ι → ℝ |
        (fwBergmanSet M (fun j ↦ v j + TropProjTorus.mk (ε j)) ∩ C m).Nonempty} := by
    rw [← hC_union]
    ext ε
    simp only [inter_iUnion, nonempty_iUnion, mem_iUnion, Set.mem_ofPred_eq]
  rw [heq]
  exact MeasurableSet.iUnion fun m ↦
    measurableSet_fwBergmanSet_add_inter_closed_nonempty M v (hC_comp m).isClosed

/-- Reindexing sample indices along a bijection `e : κ₁ ≃ κ₂` via `ε ↦ ε ∘ e` preserves
`sampleGaussianPi`. -/
theorem measurePreserving_comp_equiv_sampleGaussianPi {κ₁ κ₂ ι : Type*} [Fintype κ₁] [Fintype κ₂]
    [Fintype ι] (e : κ₁ ≃ κ₂) (σ : ℝ) :
    MeasurePreserving (fun ε : κ₂ → ι → ℝ ↦ ε ∘ e)
      (sampleGaussianPi κ₂ ι σ) (sampleGaussianPi κ₁ ι σ) := by
  rw [sampleGaussianPi_def, sampleGaussianPi_def]
  convert measurePreserving_piCongrLeft (α := fun _ : κ₁ ↦ ι → ℝ)
    (fun _ : κ₁ ↦ isotropicGaussianPi ι σ) e.symm using 1
  ext ε j
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]

/-- Invariance of the Gaussian cone-recovery probability under bijective sample reindexing
`e : κ₁ ≃ κ₂`. -/
theorem measureReal_fwBergmanSet_add_inter_intrinsicInterior_comp_equiv
    {κ₁ κ₂ ι : Type*} [Fintype κ₁] [Fintype κ₂] [Fintype ι] (e : κ₁ ≃ κ₂)
    (M : Matroid ι) (v : κ₂ → TropProjTorus ι) (K : Set (ι → ℝ)) (σ : ℝ) :
    (sampleGaussianPi κ₁ ι σ).real {ε : κ₁ → ι → ℝ |
      (fwBergmanSet M (fun j ↦ (v ∘ e) j + TropProjTorus.mk (ε j)) ∩
        (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty} =
    (sampleGaussianPi κ₂ ι σ).real {ε : κ₂ → ι → ℝ |
      (fwBergmanSet M (fun j ↦ v j + TropProjTorus.mk (ε j)) ∩
        (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty} := by
  have hmp := measurePreserving_comp_equiv_sampleGaussianPi (ι := ι) e σ
  have hmeas := measurableSet_fwBergmanSet_add_inter_intrinsicInterior_nonempty M (v ∘ e) K
  rw [measureReal_def, measureReal_def, ← hmp.map_eq, Measure.map_apply hmp.measurable hmeas]
  congr 2
  ext ε
  simp only [mem_preimage, Set.mem_ofPred_eq, Function.comp_apply]
  rw [show (fun j : κ₁ ↦ v (e j) + TropProjTorus.mk (ε (e j))) =
    (fun j : κ₂ ↦ v j + TropProjTorus.mk (ε j)) ∘ e from rfl, fwBergmanSet_comp_equiv M e]

/-- Law invariance of the Fermat–Weber cone-recovery probability for any mutually independent
family `ε : κ → Ω → ι → ℝ` with marginal laws `isotropicGaussianPi ι σ`. -/
theorem measureReal_fwBergmanSet_add_inter_intrinsicInterior_of_iIndepFun
    {Ω κ ι : Type*} [MeasurableSpace Ω] [Fintype κ] [Fintype ι] {μ : Measure Ω}
    {ε : κ → Ω → ι → ℝ} {σ : ℝ}
    (hindep : iIndepFun ε μ) (hlaw : ∀ j : κ, HasLaw (ε j) (isotropicGaussianPi ι σ) μ)
    (M : Matroid ι) (v : κ → TropProjTorus ι) (K : Set (ι → ℝ)) :
    μ.real {ω : Ω |
      (fwBergmanSet M (fun j ↦ v j + TropProjTorus.mk (ε j ω)) ∩
        (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty} =
    (sampleGaussianPi κ ι σ).real {z : κ → ι → ℝ |
      (fwBergmanSet M (fun j ↦ v j + TropProjTorus.mk (z j)) ∩
        (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty} := by
  have hjoint := hasLaw_sampleGaussianPi_of_iIndepFun hindep hlaw
  have hmeas := measurableSet_fwBergmanSet_add_inter_intrinsicInterior_nonempty M v K
  rw [measureReal_def, measureReal_def, ← hjoint.map_eq,
    Measure.map_apply_of_aemeasurable hjoint.aemeasurable hmeas]
  rfl

end ConeRecoveryMeasurability

/-! ### 2. Definition and Structural API of the FW $M$-Ultrametric Stochastic Safety Radius -/

section StochasticSafetyRadiusDef

/-- Fixed-sample-size $\eta$-stochastic safety radius predicate for the Fermat–Weber
$M$-ultrametric method at sample size `n` over ground type `ι` ($q = |\iota|$): `0 ≤ s` and for
every sample `v : Fin n → TropProjTorus ι`, maximal nested cone `K` with
$\mathrm{FW}(v) \cap \mathrm{relint}\, K \neq \emptyset$, and noise scale
$0 \le \sigma < s \cdot \frac{\sqrt{2}\,\widetilde{w}_{\min}}{n\sqrt{\log q}}$, isotropic Gaussian
perturbations $\varepsilon \sim N(0, \sigma^2 I)^{\otimes n}$ satisfy
$\mathbb{P}(\pi_M(\mathrm{FW}(v + \varepsilon)) \cap \mathrm{relint}\, K \neq \emptyset) \ge
1 - \eta$. -/
def IsFWStochasticSafetyRadiusAt {ι : Type*} (M : Matroid ι) [Fintype ι] (η : ℝ) (n : ℕ)
    (s : ℝ) : Prop :=
  0 ≤ s ∧ ∀ (v : Fin n → TropProjTorus ι) (K : Set (ι → ℝ)),
    IsMaximalNestedCone M K →
    (fermatWeberSet v ∩ (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty →
    ∀ σ : ℝ, 0 ≤ σ →
      σ < s * (Real.sqrt 2 * fwConeClearance M v K /
        ((n : ℝ) * Real.sqrt (Real.log (Fintype.card ι)))) →
      1 - η ≤ (sampleGaussianPi (Fin n) ι σ).real
        {ε : Fin n → ι → ℝ |
          (fwBergmanSet M (fun j ↦ v j + TropProjTorus.mk (ε j)) ∩
            (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty}

theorem isFWStochasticSafetyRadiusAt_def {ι : Type*} (M : Matroid ι) [Fintype ι] (η : ℝ) (n : ℕ)
    (s : ℝ) :
    IsFWStochasticSafetyRadiusAt M η n s ↔
      0 ≤ s ∧ ∀ (v : Fin n → TropProjTorus ι) (K : Set (ι → ℝ)),
        IsMaximalNestedCone M K →
        (fermatWeberSet v ∩ (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty →
        ∀ σ : ℝ, 0 ≤ σ →
          σ < s * (Real.sqrt 2 * fwConeClearance M v K /
            ((n : ℝ) * Real.sqrt (Real.log (Fintype.card ι)))) →
          1 - η ≤ (sampleGaussianPi (Fin n) ι σ).real
            {ε : Fin n → ι → ℝ |
              (fwBergmanSet M (fun j ↦ v j + TropProjTorus.mk (ε j)) ∩
                (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty} := Iff.rfl

/-- Uniform $\eta$-stochastic safety radius predicate for the Fermat–Weber $M$-ultrametric method,
quantifying over all nonempty finite samples ($n \ge 1$). -/
def IsFWStochasticSafetyRadius {ι : Type*} (M : Matroid ι) [Fintype ι] (η : ℝ) (s : ℝ) : Prop :=
  0 ≤ s ∧ ∀ (n : ℕ) [NeZero n], IsFWStochasticSafetyRadiusAt M η n s

theorem isFWStochasticSafetyRadius_def {ι : Type*} (M : Matroid ι) [Fintype ι] (η : ℝ) (s : ℝ) :
    IsFWStochasticSafetyRadius M η s ↔
      0 ≤ s ∧ ∀ (n : ℕ) [NeZero n], IsFWStochasticSafetyRadiusAt M η n s := Iff.rfl

/-- Un-repaired fixed-sample-size $\eta$-stochastic safety radius predicate using
`fwConeClearanceUnrepaired` over `K`. -/
def IsFWStochasticSafetyRadiusAtUnrepaired {ι : Type*} (M : Matroid ι) [Fintype ι] (η : ℝ) (n : ℕ)
    (s : ℝ) : Prop :=
  0 ≤ s ∧ ∀ (v : Fin n → TropProjTorus ι) (K : Set (ι → ℝ)),
    IsMaximalNestedCone M K →
    (fermatWeberSet v ∩ (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty →
    ∀ σ : ℝ, 0 ≤ σ →
      σ < s * (Real.sqrt 2 * fwConeClearanceUnrepaired M v K /
        ((n : ℝ) * Real.sqrt (Real.log (Fintype.card ι)))) →
      1 - η ≤ (sampleGaussianPi (Fin n) ι σ).real
        {ε : Fin n → ι → ℝ |
          (fwBergmanSet M (fun j ↦ v j + TropProjTorus.mk (ε j)) ∩
            (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty}

theorem isFWStochasticSafetyRadiusAtUnrepaired_def {ι : Type*} (M : Matroid ι) [Fintype ι] (η : ℝ)
    (n : ℕ) (s : ℝ) :
    IsFWStochasticSafetyRadiusAtUnrepaired M η n s ↔
      0 ≤ s ∧ ∀ (v : Fin n → TropProjTorus ι) (K : Set (ι → ℝ)),
        IsMaximalNestedCone M K →
        (fermatWeberSet v ∩ (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty →
        ∀ σ : ℝ, 0 ≤ σ →
          σ < s * (Real.sqrt 2 * fwConeClearanceUnrepaired M v K /
            ((n : ℝ) * Real.sqrt (Real.log (Fintype.card ι)))) →
          1 - η ≤ (sampleGaussianPi (Fin n) ι σ).real
            {ε : Fin n → ι → ℝ |
              (fwBergmanSet M (fun j ↦ v j + TropProjTorus.mk (ε j)) ∩
                (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty} := Iff.rfl

/-- Un-repaired uniform $\eta$-stochastic safety radius predicate using
`fwConeClearanceUnrepaired` over `K`. -/
def IsFWStochasticSafetyRadiusUnrepaired {ι : Type*} (M : Matroid ι) [Fintype ι] (η : ℝ)
    (s : ℝ) : Prop :=
  0 ≤ s ∧ ∀ (n : ℕ) [NeZero n], IsFWStochasticSafetyRadiusAtUnrepaired M η n s

theorem isFWStochasticSafetyRadiusUnrepaired_def {ι : Type*} (M : Matroid ι) [Fintype ι] (η : ℝ)
    (s : ℝ) :
    IsFWStochasticSafetyRadiusUnrepaired M η s ↔
      0 ≤ s ∧ ∀ (n : ℕ) [NeZero n], IsFWStochasticSafetyRadiusAtUnrepaired M η n s := Iff.rfl

theorem IsFWStochasticSafetyRadiusAt.nonneg {ι : Type*} {M : Matroid ι} [Fintype ι] {η : ℝ}
    {n : ℕ} {s : ℝ} (h : IsFWStochasticSafetyRadiusAt M η n s) : 0 ≤ s := h.1

theorem IsFWStochasticSafetyRadius.nonneg {ι : Type*} {M : Matroid ι} [Fintype ι] {η s : ℝ}
    (h : IsFWStochasticSafetyRadius M η s) : 0 ≤ s := h.1

theorem IsFWStochasticSafetyRadius.at {ι : Type*} {M : Matroid ι} [Fintype ι] {η s : ℝ}
    (h : IsFWStochasticSafetyRadius M η s) (n : ℕ) [NeZero n] :
    IsFWStochasticSafetyRadiusAt M η n s := h.2 n

theorem IsFWStochasticSafetyRadius.at_of_one_le {ι : Type*} {M : Matroid ι} [Fintype ι] {η s : ℝ}
    (h : IsFWStochasticSafetyRadius M η s) {n : ℕ} (hn : 1 ≤ n) :
    IsFWStochasticSafetyRadiusAt M η n s := by
  have _ : NeZero n := ⟨by omega⟩
  exact h.2 n

/-- Zero is vacuously an $\eta$-stochastic safety radius at every sample size `n`. -/
theorem isFWStochasticSafetyRadiusAt_zero {ι : Type*} (M : Matroid ι) [Fintype ι] (η : ℝ)
    (n : ℕ) : IsFWStochasticSafetyRadiusAt M η n 0 := by
  refine ⟨le_rfl, fun _ _ _ _ σ hσ0 hσ_lt ↦ False.elim ?_⟩
  simp only [zero_mul] at hσ_lt
  linarith

/-- Zero is vacuously a uniform $\eta$-stochastic safety radius. -/
theorem isFWStochasticSafetyRadius_zero {ι : Type*} (M : Matroid ι) [Fintype ι] (η : ℝ) :
    IsFWStochasticSafetyRadius M η 0 :=
  ⟨le_rfl, fun n _ ↦ isFWStochasticSafetyRadiusAt_zero M η n⟩

/-- Downward monotonicity of `IsFWStochasticSafetyRadiusAt` in the safety radius `s`. -/
theorem IsFWStochasticSafetyRadiusAt.anti {ι : Type*} {M : Matroid ι} [Fintype ι] {η : ℝ} {n : ℕ}
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hle : s₁ ≤ s₂) (h₂ : IsFWStochasticSafetyRadiusAt M η n s₂) :
    IsFWStochasticSafetyRadiusAt M η n s₁ := by
  refine ⟨hs₁, fun v K hK hFW σ hσ0 hσ_lt ↦ h₂.2 v K hK hFW σ hσ0 (hσ_lt.trans_le ?_)⟩
  have hcl : 0 ≤ fwConeClearance M v K := fwConeClearance_nonneg M v K
  exact mul_le_mul_of_nonneg_right hle (by positivity)

/-- Downward monotonicity of `IsFWStochasticSafetyRadius` in the safety radius `s`. -/
theorem IsFWStochasticSafetyRadius.anti {ι : Type*} {M : Matroid ι} [Fintype ι] {η s₁ s₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (hle : s₁ ≤ s₂) (h₂ : IsFWStochasticSafetyRadius M η s₂) :
    IsFWStochasticSafetyRadius M η s₁ :=
  ⟨hs₁, fun n _ ↦ (h₂.2 n).anti hs₁ hle⟩

/-- Upward monotonicity of `IsFWStochasticSafetyRadiusAt` in the failure tolerance `η`. -/
theorem IsFWStochasticSafetyRadiusAt.mono_eta {ι : Type*} {M : Matroid ι} [Fintype ι] {η₁ η₂ : ℝ}
    {n : ℕ} {s : ℝ} (hη : η₁ ≤ η₂) (h₁ : IsFWStochasticSafetyRadiusAt M η₁ n s) :
    IsFWStochasticSafetyRadiusAt M η₂ n s :=
  ⟨h₁.1, fun v K hK hFW σ hσ0 hσ_lt ↦
    (by linarith : 1 - η₂ ≤ 1 - η₁).trans (h₁.2 v K hK hFW σ hσ0 hσ_lt)⟩

/-- Upward monotonicity of `IsFWStochasticSafetyRadius` in the failure tolerance `η`. -/
theorem IsFWStochasticSafetyRadius.mono_eta {ι : Type*} {M : Matroid ι} [Fintype ι]
    {η₁ η₂ s : ℝ} (hη : η₁ ≤ η₂) (h₁ : IsFWStochasticSafetyRadius M η₁ s) :
    IsFWStochasticSafetyRadius M η₂ s :=
  ⟨h₁.1, fun n _ ↦ (h₁.2 n).mono_eta hη⟩

/-- Polymorphic finite-sample transfer for `IsFWStochasticSafetyRadiusAt` to any finite sample
index type `κ` with `Fintype.card κ = n`. -/
theorem IsFWStochasticSafetyRadiusAt.apply_fintype {ι : Type*} {M : Matroid ι} [Fintype ι]
    {η s : ℝ} {κ : Type*} [Fintype κ]
    (hs : IsFWStochasticSafetyRadiusAt M η (Fintype.card κ) s)
    (v : κ → TropProjTorus ι) {K : Set (ι → ℝ)} (hK : IsMaximalNestedCone M K)
    (hFW : (fermatWeberSet v ∩ (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty)
    {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ_lt : σ < s * (Real.sqrt 2 * fwConeClearance M v K /
      ((Fintype.card κ : ℝ) * Real.sqrt (Real.log (Fintype.card ι))))) :
    1 - η ≤ (sampleGaussianPi κ ι σ).real
      {ε : κ → ι → ℝ |
        (fwBergmanSet M (fun j ↦ v j + TropProjTorus.mk (ε j)) ∩
          (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty} := by
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  have hFW' : (fermatWeberSet (v ∘ e) ∩ (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty := by
    rwa [fermatWeberSet_comp_equiv e v]
  have hσ_lt' : σ < s * (Real.sqrt 2 * fwConeClearance M (v ∘ e) K /
      (((Fintype.card κ : ℕ) : ℝ) * Real.sqrt (Real.log (Fintype.card ι)))) := by
    rwa [fwConeClearance_comp_equiv M e v K]
  have hres := hs.2 (v ∘ e) K hK hFW' σ hσ0 hσ_lt'
  rwa [measureReal_fwBergmanSet_add_inter_intrinsicInterior_comp_equiv e M v K σ] at hres

/-- Equivalence of `IsFWStochasticSafetyRadiusAt M η (Fintype.card κ) s` with the formulation
quantifying over `κ`-indexed samples `v : κ → TropProjTorus ι`. -/
theorem isFWStochasticSafetyRadiusAt_iff_fintype {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matroid ι) (η s : ℝ) :
    IsFWStochasticSafetyRadiusAt M η (Fintype.card κ) s ↔
      0 ≤ s ∧ ∀ (v : κ → TropProjTorus ι) (K : Set (ι → ℝ)),
        IsMaximalNestedCone M K →
        (fermatWeberSet v ∩ (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty →
        ∀ σ : ℝ, 0 ≤ σ →
          σ < s * (Real.sqrt 2 * fwConeClearance M v K /
            ((Fintype.card κ : ℝ) * Real.sqrt (Real.log (Fintype.card ι)))) →
          1 - η ≤ (sampleGaussianPi κ ι σ).real
            {ε : κ → ι → ℝ |
              (fwBergmanSet M (fun j ↦ v j + TropProjTorus.mk (ε j)) ∩
                (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty} := by
  refine ⟨fun hs ↦ ⟨hs.1, fun v K hK hFW σ hσ0 hσ_lt ↦
    hs.apply_fintype v hK hFW hσ0 hσ_lt⟩, fun ⟨hs0, hκ⟩ ↦ ⟨hs0, fun v K hK hFW σ hσ0 hσ_lt ↦ ?_⟩⟩
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  have hFW' : (fermatWeberSet (v ∘ e) ∩ (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty := by
    rwa [fermatWeberSet_comp_equiv e v]
  have hσ_lt' : σ < s * (Real.sqrt 2 * fwConeClearance M (v ∘ e) K /
      ((Fintype.card κ : ℝ) * Real.sqrt (Real.log (Fintype.card ι)))) := by
    rwa [fwConeClearance_comp_equiv M e v K]
  have hres := hκ (v ∘ e) K hK hFW' σ hσ0 hσ_lt'
  rwa [measureReal_fwBergmanSet_add_inter_intrinsicInterior_comp_equiv e M v K σ] at hres

/-- General probability-space application of `IsFWStochasticSafetyRadiusAt` for any mutually
independent perturbation family `ε : κ → Ω → ι → ℝ` with marginal laws
`isotropicGaussianPi ι σ`. -/
theorem IsFWStochasticSafetyRadiusAt.apply_iIndepFun {Ω κ ι : Type*} [MeasurableSpace Ω]
    [Fintype κ] [Fintype ι] {μ : Measure Ω} {ε : κ → Ω → ι → ℝ} {M : Matroid ι} {η s σ : ℝ}
    (hs : IsFWStochasticSafetyRadiusAt M η (Fintype.card κ) s)
    (hindep : iIndepFun ε μ) (hlaw : ∀ j : κ, HasLaw (ε j) (isotropicGaussianPi ι σ) μ)
    (v : κ → TropProjTorus ι) {K : Set (ι → ℝ)} (hK : IsMaximalNestedCone M K)
    (hFW : (fermatWeberSet v ∩ (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty)
    (hσ0 : 0 ≤ σ)
    (hσ_lt : σ < s * (Real.sqrt 2 * fwConeClearance M v K /
      ((Fintype.card κ : ℝ) * Real.sqrt (Real.log (Fintype.card ι))))) :
    1 - η ≤ μ.real
      {ω : Ω |
        (fwBergmanSet M (fun j ↦ v j + TropProjTorus.mk (ε j ω)) ∩
          (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty} := by
  rw [measureReal_fwBergmanSet_add_inter_intrinsicInterior_of_iIndepFun hindep hlaw M v K]
  exact hs.apply_fintype v hK hFW hσ0 hσ_lt

/-- Polymorphic finite-sample application of `IsFWStochasticSafetyRadius` to any nonempty finite
sample index type `κ`. -/
theorem IsFWStochasticSafetyRadius.apply_fintype {ι : Type*} {M : Matroid ι} [Fintype ι]
    {η s : ℝ} (hs : IsFWStochasticSafetyRadius M η s) {κ : Type*} [Fintype κ] [Nonempty κ]
    (v : κ → TropProjTorus ι) {K : Set (ι → ℝ)} (hK : IsMaximalNestedCone M K)
    (hFW : (fermatWeberSet v ∩ (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty)
    {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ_lt : σ < s * (Real.sqrt 2 * fwConeClearance M v K /
      ((Fintype.card κ : ℝ) * Real.sqrt (Real.log (Fintype.card ι))))) :
    1 - η ≤ (sampleGaussianPi κ ι σ).real
      {ε : κ → ι → ℝ |
        (fwBergmanSet M (fun j ↦ v j + TropProjTorus.mk (ε j)) ∩
          (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty} := by
  have _ : NeZero (Fintype.card κ) := ⟨Fintype.card_ne_zero⟩
  exact (hs.2 (Fintype.card κ)).apply_fintype v hK hFW hσ0 hσ_lt

/-- General probability-space application of `IsFWStochasticSafetyRadius` on any `(Ω, μ)` for any
nonempty finite sample index `κ` and mutually independent `isotropicGaussianPi ι σ` perturbations
`ε : κ → Ω → ι → ℝ`. -/
theorem IsFWStochasticSafetyRadius.apply_iIndepFun {Ω κ ι : Type*} [MeasurableSpace Ω]
    [Fintype κ] [Nonempty κ] [Fintype ι] {μ : Measure Ω} {ε : κ → Ω → ι → ℝ} {M : Matroid ι}
    {η s σ : ℝ} (hs : IsFWStochasticSafetyRadius M η s)
    (hindep : iIndepFun ε μ) (hlaw : ∀ j : κ, HasLaw (ε j) (isotropicGaussianPi ι σ) μ)
    (v : κ → TropProjTorus ι) {K : Set (ι → ℝ)} (hK : IsMaximalNestedCone M K)
    (hFW : (fermatWeberSet v ∩ (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty)
    (hσ0 : 0 ≤ σ)
    (hσ_lt : σ < s * (Real.sqrt 2 * fwConeClearance M v K /
      ((Fintype.card κ : ℝ) * Real.sqrt (Real.log (Fintype.card ι))))) :
    1 - η ≤ μ.real
      {ω : Ω |
        (fwBergmanSet M (fun j ↦ v j + TropProjTorus.mk (ε j ω)) ∩
          (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty} := by
  have _ : NeZero (Fintype.card κ) := ⟨Fintype.card_ne_zero⟩
  exact (hs.2 (Fintype.card κ)).apply_iIndepFun hindep hlaw v hK hFW hσ0 hσ_lt

/-- Phylogenetic leaf-to-pair dimension scaling motivating the $\sqrt{2}$ normalization factor:
for $q = \binom{p}{2}$, $\sqrt{\log \binom{p}{2}} / \sqrt{2 \log p} \to 1$ as $p \to \infty$. -/
theorem tendsto_sqrt_log_choose_two_div_sqrt_two_mul_log :
    Tendsto (fun p : ℕ ↦ Real.sqrt (Real.log (p.choose 2)) / Real.sqrt (2 * Real.log p))
      atTop (𝓝 1) := by
  have hlog_top : Tendsto (fun p : ℕ ↦ Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun p : ℕ ↦ Real.log (p.choose 2) / (2 * Real.log p)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun p : ℕ ↦ 1 - Real.log 2 / Real.log p)
      (h := fun _ : ℕ ↦ (1 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
    · simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := Real.log 2)).div_atTop hlog_top)
    · filter_upwards [eventually_ge_atTop 3] with p hp
      have hp_pos : (0 : ℝ) < p := by positivity
      have hp1_gt : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
      have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp1_gt
      have hchoose_ge : (p : ℝ) ^ 2 / 4 ≤ (p.choose 2 : ℝ) := by
        have hnat : p * (p - 1) = 2 * p.choose 2 := (Nat.choose_two_right p).symm ▸ by
          rw [Nat.mul_div_cancel' (Nat.even_mul_pred_self p).two_dvd]
        have hcast : (p : ℝ) * ((p : ℝ) - 1) = 2 * (p.choose 2 : ℝ) := by
          have h1 : ((p * (p - 1) : ℕ) : ℝ) = ((2 * p.choose 2 : ℕ) : ℝ) := by rw [hnat]
          rwa [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_mul,
            Nat.cast_ofNat] at h1
        have hp_ge : (3 : ℝ) ≤ p := by exact_mod_cast hp
        nlinarith
      have hlog_ge : 2 * Real.log (p : ℝ) - 2 * Real.log 2 ≤ Real.log (p.choose 2) := by
        have h := Real.log_le_log (by positivity) hchoose_ge
        rw [Real.log_div (pow_ne_zero 2 hp_pos.ne') (by norm_num), Real.log_pow,
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h
        push_cast at h
        linarith
      have hdiv := div_le_div_of_nonneg_right hlog_ge (by positivity : 0 ≤ 2 * Real.log (p : ℝ))
      refine (le_of_eq ?_).trans hdiv
      field_simp [hlog_pos.ne']
    · filter_upwards [eventually_ge_atTop 2] with p hp
      have hp1_gt : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
      have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp1_gt
      have hchoose_pos : 0 < p.choose 2 := Nat.choose_pos hp
      have hchoose_le : (p.choose 2 : ℝ) ≤ (p : ℝ) ^ 2 := by
        have hnat : p.choose 2 ≤ p * p := by
          rw [Nat.choose_two_right]
          exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left p (Nat.sub_le p 1))
        exact_mod_cast (hnat.trans_eq (sq p).symm)
      have hlog_le : Real.log (p.choose 2) ≤ 2 * Real.log (p : ℝ) := by
        have h := Real.log_le_log (by exact_mod_cast hchoose_pos) hchoose_le
        simpa [Real.log_pow] using h
      exact (div_le_one (by positivity)).2 hlog_le
  have hsqrt := (Real.continuous_sqrt.tendsto 1).comp hratio
  rw [Real.sqrt_one] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with p _
  dsimp only [Function.comp_apply]
  rw [Real.sqrt_div (Real.log_nonneg (by exact_mod_cast Nat.choose_pos ‹2 ≤ p›))]

end StochasticSafetyRadiusDef

/-! ### 3. Main Stochastic Safety Radius Theorems -/

section MainStochasticSafetyTheorems

/-- On any loopless connected finite matroid of rank `M.rank ≤ 1` (`M.E = Set.univ`, `Nonempty ι`),
every `s ≥ 0` is an $\eta$-stochastic safety radius at every positive sample size `n` whenever
`0 ≤ η`. -/
theorem isFWStochasticSafetyRadiusAt_of_rank_le_one {ι : Type*} [Fintype ι] [Nonempty ι]
    {M : Matroid ι} [M.Loopless] [M.Connected] (hE : M.E = Set.univ) (hrk : M.rank ≤ 1)
    {η : ℝ} (hη : 0 ≤ η) {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 ≤ s) :
    IsFWStochasticSafetyRadiusAt M η n s := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 (by omega)
  refine ⟨hs, fun v K hK _ σ _ _ ↦ ?_⟩
  have huniv : {ε : Fin n → ι → ℝ |
      (fwBergmanSet M (fun j ↦ v j + TropProjTorus.mk (ε j)) ∩
        (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty} = Set.univ := by
    ext ε
    simp only [Set.mem_ofPred_eq, mem_univ, iff_true]
    rw [(isMaximalNestedCone_iff_of_rank_le_one hrk).1 hK, intrinsicInterior_nestedCone_empty,
      ← bergmanFan_eq_nestedCone_empty_of_rank_le_one hE hrk, ← bergmanFanTorus_def]
    set v' : Fin n → TropProjTorus ι := fun j ↦ v j + TropProjTorus.mk (ε j)
    obtain ⟨y, hy⟩ := fwBergmanSet_nonempty M v'
    exact ⟨y, hy, fwBergmanSet_subset_bergmanFanTorus hE v' hy⟩
  rw [huniv, probReal_univ]
  linarith

/-- On any loopless connected finite matroid of rank `M.rank ≤ 1` (`M.E = Set.univ`, `Nonempty ι`),
every `s ≥ 0` is a uniform $\eta$-stochastic safety radius whenever `0 ≤ η`. -/
theorem isFWStochasticSafetyRadius_of_rank_le_one {ι : Type*} [Fintype ι] [Nonempty ι]
    {M : Matroid ι} [M.Loopless] [M.Connected] (hE : M.E = Set.univ) (hrk : M.rank ≤ 1)
    {η : ℝ} (hη : 0 ≤ η) {s : ℝ} (hs : 0 ≤ s) :
    IsFWStochasticSafetyRadius M η s :=
  ⟨hs, fun n _ ↦ isFWStochasticSafetyRadiusAt_of_rank_le_one hE hrk hη
    (Nat.one_le_iff_ne_zero.2 (NeZero.ne n)) hs⟩

/-- On the rank-`1` uniform matroid `uniformRankOneTwo` ($U_{1,2}$), every `s ≥ 0` satisfies
`IsFWStochasticSafetyRadius` for `0 ≤ η`. -/
theorem isFWStochasticSafetyRadius_uniformRankOneTwo {η : ℝ} (hη : 0 ≤ η) {s : ℝ} (hs : 0 ≤ s) :
    IsFWStochasticSafetyRadius uniformRankOneTwo η s :=
  isFWStochasticSafetyRadius_of_rank_le_one uniformRankOneTwo_ground uniformRankOneTwo_rank.le hη hs

/-- Monotonicity of `gaussSafetyThreshold η n q` with respect to sample size `1 ≤ n₁ ≤ n₂` for
`0 < η` and `2 ≤ q`. -/
theorem gaussSafetyThreshold_mono_sample {η : ℝ} (hη : 0 < η) {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁)
    (hle : n₁ ≤ n₂) {q : ℕ} (hq : 2 ≤ q) :
    gaussSafetyThreshold η n₁ q ≤ gaussSafetyThreshold η n₂ q := by
  rw [gaussSafetyThreshold_def, gaussSafetyThreshold_def]
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.2 hn₁
  have hn_le : (n₁ : ℝ) ≤ n₂ := by exact_mod_cast hle
  have hrad_le : Real.sqrt (gaussTropVar q / ((n₂ : ℝ) * η)) ≤
      Real.sqrt (gaussTropVar q / ((n₁ : ℝ) * η)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (gaussTropVar_nonneg q)
      (mul_pos hn₁_pos hη) (mul_le_mul_of_nonneg_right hn_le hη.le))
  have hden_pos : 0 < 2 * Real.sqrt 2 *
      (gaussTropMean q + Real.sqrt (gaussTropVar q / ((n₂ : ℝ) * η))) := by
    have hsum_pos : 0 < gaussTropMean q + Real.sqrt (gaussTropVar q / ((n₂ : ℝ) * η)) :=
      add_pos_of_pos_of_nonneg (gaussTropMean_pos hq) (Real.sqrt_nonneg _)
    positivity
  exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hden_pos
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/-- Monotonicity of `gaussSafetyThreshold η n q` with respect to failure tolerance `0 < η₁ ≤ η₂`
for `1 ≤ n` and `2 ≤ q`. -/
theorem gaussSafetyThreshold_mono_eta {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hle : η₁ ≤ η₂) {n q : ℕ}
    (hn : 1 ≤ n) (hq : 2 ≤ q) :
    gaussSafetyThreshold η₁ n q ≤ gaussSafetyThreshold η₂ n q := by
  rw [gaussSafetyThreshold_def, gaussSafetyThreshold_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hrad_le : Real.sqrt (gaussTropVar q / ((n : ℝ) * η₂)) ≤
      Real.sqrt (gaussTropVar q / ((n : ℝ) * η₁)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (gaussTropVar_nonneg q)
      (mul_pos hn_pos hη₁) (mul_le_mul_of_nonneg_left hle hn_pos.le))
  have hden_pos : 0 < 2 * Real.sqrt 2 *
      (gaussTropMean q + Real.sqrt (gaussTropVar q / ((n : ℝ) * η₂))) := by
    have hsum_pos : 0 < gaussTropMean q + Real.sqrt (gaussTropVar q / ((n : ℝ) * η₂)) :=
      add_pos_of_pos_of_nonneg (gaussTropMean_pos hq) (Real.sqrt_nonneg _)
    positivity
  exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hden_pos
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/-- **Admissibility of the explicit Chebyshev stochastic safety threshold** at sample size `n`:
for any loopless connected finite matroid `M` (`M.E = Set.univ`) on `2 ≤ Fintype.card ι`,
`0 < η`, and `1 ≤ n`, `gaussSafetyThreshold η n (Fintype.card ι)` is an $\eta$-stochastic safety
radius of `M` at sample size `n`. -/
theorem isFWStochasticSafetyRadiusAt_gaussSafetyThreshold {ι : Type*} [Fintype ι] {M : Matroid ι}
    [M.Loopless] [M.Connected] (hE : M.E = Set.univ) {η : ℝ} (hη : 0 < η) {n : ℕ} (hn : 1 ≤ n)
    (hq : 2 ≤ Fintype.card ι) :
    IsFWStochasticSafetyRadiusAt M η n (gaussSafetyThreshold η n (Fintype.card ι)) := by
  have _ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 (by omega)
  rcases le_or_gt M.rank 1 with hrk1 | hrk2
  · exact isFWStochasticSafetyRadiusAt_of_rank_le_one hE hrk1 hη.le hn
      (gaussSafetyThreshold_pos hη hn hq).le
  · have hrk : 2 ≤ M.rank := by omega
    refine ⟨(gaussSafetyThreshold_pos hη hn hq).le, fun v K hK hFW σ hσ0 hσ_lt ↦ ?_⟩
    set w := fwConeClearance M v K
    have hw : 0 ≤ w := (fwConeClearance_pos hE hrk hK hFW).le
    have hcheb : 1 - η ≤
        (sampleGaussianPi (Fin n) ι σ).real {ε : Fin n → ι → ℝ | ∑ j : Fin n, tropNorm (ε j) <
          w / 2} :=
      measureReal_sum_tropNorm_lt_half_ge_of_le_gaussSafetyThreshold (Fin n) ι
        (s := gaussSafetyThreshold η n (Fintype.card ι)) hη
        (by simpa using hn) hq hσ0 hw (by simp) (by simpa using hσ_lt)
    have hsub : {ε : Fin n → ι → ℝ | ∑ j : Fin n, tropNorm (ε j) < w / 2} ⊆
        {ε : Fin n → ι → ℝ |
          (fwBergmanSet M (fun j ↦ v j + TropProjTorus.mk (ε j)) ∩
            (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty} := fun ε hε ↦ by
      simp only [Set.mem_ofPred_eq] at hε ⊢
      exact fwBergmanSet_add_inter_intrinsicInterior_nonempty_of_lt_half hE v hK hFW ε
        (by linarith)
    exact hcheb.trans (measureReal_mono hsub)

/-- Every `s ∈ [0, gaussSafetyThreshold η n (Fintype.card ι)]` is an $\eta$-stochastic safety
radius of `M` at sample size `n`. -/
theorem isFWStochasticSafetyRadiusAt_of_le_gaussSafetyThreshold {ι : Type*} [Fintype ι]
    {M : Matroid ι} [M.Loopless] [M.Connected] (hE : M.E = Set.univ) {η s : ℝ} (hη : 0 < η)
    {n : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ Fintype.card ι) (hs0 : 0 ≤ s)
    (hs : s ≤ gaussSafetyThreshold η n (Fintype.card ι)) :
    IsFWStochasticSafetyRadiusAt M η n s :=
  (isFWStochasticSafetyRadiusAt_gaussSafetyThreshold hE hη hn hq).anti hs0 hs

/-- **Uniform Chebyshev stochastic safety threshold across all sample sizes**:
`gaussSafetyThreshold η 1 (Fintype.card ι)` is a uniform $\eta$-stochastic safety radius valid for
all nonempty finite samples ($n \ge 1$) simultaneously. -/
theorem isFWStochasticSafetyRadius_gaussSafetyThreshold_one {ι : Type*} [Fintype ι]
    {M : Matroid ι} [M.Loopless] [M.Connected] (hE : M.E = Set.univ) {η : ℝ} (hη : 0 < η)
    (hq : 2 ≤ Fintype.card ι) :
    IsFWStochasticSafetyRadius M η (gaussSafetyThreshold η 1 (Fintype.card ι)) := by
  refine ⟨(gaussSafetyThreshold_pos hη (n := 1) le_rfl hq).le, fun n _ ↦ ?_⟩
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  exact isFWStochasticSafetyRadiusAt_of_le_gaussSafetyThreshold hE hη hn hq
    (gaussSafetyThreshold_pos hη (n := 1) le_rfl hq).le
    (gaussSafetyThreshold_mono_sample hη le_rfl hn hq)

/-- Every `s ∈ [0, gaussSafetyThreshold η 1 (Fintype.card ι)]` is a uniform $\eta$-stochastic
safety radius of `M`. -/
theorem isFWStochasticSafetyRadius_of_le_gaussSafetyThreshold_one {ι : Type*} [Fintype ι]
    {M : Matroid ι} [M.Loopless] [M.Connected] (hE : M.E = Set.univ) {η s : ℝ} (hη : 0 < η)
    (hq : 2 ≤ Fintype.card ι) (hs0 : 0 ≤ s)
    (hs : s ≤ gaussSafetyThreshold η 1 (Fintype.card ι)) :
    IsFWStochasticSafetyRadius M η s :=
  (isFWStochasticSafetyRadius_gaussSafetyThreshold_one hE hη hq).anti hs0 hs

/-- **Existence of a strictly positive $\eta$-stochastic safety radius at sample size `n`**:
for every `0 < η`, `1 ≤ n`, `2 ≤ Fintype.card ι`, and loopless connected matroid `M`
(`M.E = Set.univ`), there exists `s > 0` satisfying `IsFWStochasticSafetyRadiusAt M η n s`. -/
theorem exists_pos_isFWStochasticSafetyRadiusAt {ι : Type*} [Fintype ι] {M : Matroid ι}
    [M.Loopless] [M.Connected] (hE : M.E = Set.univ) {η : ℝ} (hη : 0 < η) {n : ℕ} (hn : 1 ≤ n)
    (hq : 2 ≤ Fintype.card ι) :
    ∃ s > 0, IsFWStochasticSafetyRadiusAt M η n s :=
  ⟨gaussSafetyThreshold η n (Fintype.card ι), gaussSafetyThreshold_pos hη hn hq,
    isFWStochasticSafetyRadiusAt_gaussSafetyThreshold hE hη hn hq⟩

/-- **Existence of a strictly positive uniform $\eta$-stochastic safety radius**:
for every `0 < η`, `2 ≤ Fintype.card ι`, and loopless connected matroid `M` (`M.E = Set.univ`),
there exists a single `s > 0` satisfying `IsFWStochasticSafetyRadius M η s` across all sample
sizes `n ≥ 1`. -/
theorem exists_pos_isFWStochasticSafetyRadius {ι : Type*} [Fintype ι] {M : Matroid ι}
    [M.Loopless] [M.Connected] (hE : M.E = Set.univ) {η : ℝ} (hη : 0 < η)
    (hq : 2 ≤ Fintype.card ι) :
    ∃ s > 0, IsFWStochasticSafetyRadius M η s :=
  ⟨gaussSafetyThreshold η 1 (Fintype.card ι), gaussSafetyThreshold_pos hη (n := 1) le_rfl hq,
    isFWStochasticSafetyRadius_gaussSafetyThreshold_one hE hη hq⟩

/-- **Asymptotic $1 / 8 - \delta$ uniform $\eta$-stochastic safety radius**: for every `0 < η` and
`0 < δ`, there exists `Q₀ ≥ 2` such that for every finite ground type `ι` with
`Q₀ ≤ Fintype.card ι` and every loopless connected matroid `M : Matroid ι` (`M.E = Set.univ`),
there exists `s > 0` with `1 / 8 - δ < s` and `IsFWStochasticSafetyRadius M η s`. -/
theorem exists_isFWStochasticSafetyRadius_gt_one_div_eight_sub.{u} {η δ : ℝ} (hη : 0 < η)
    (hδ : 0 < δ) :
    ∃ Q₀ : ℕ, 2 ≤ Q₀ ∧
      ∀ {ι : Type u} [Fintype ι], Q₀ ≤ Fintype.card ι →
        ∀ (M : Matroid ι) [M.Loopless] [M.Connected], M.E = Set.univ →
          ∃ s > 0, 1 / 8 - δ < s ∧ IsFWStochasticSafetyRadius M η s := by
  obtain ⟨Q₀, hQ₀, hgt⟩ := exists_one_div_eight_sub_lt_gaussSafetyThreshold hη hδ
  refine ⟨Q₀, hQ₀, fun {ι} _ hcard M _ _ hE ↦
    ⟨gaussSafetyThreshold η 1 (Fintype.card ι),
      gaussSafetyThreshold_pos hη (n := 1) le_rfl (hQ₀.trans hcard),
      hgt hcard le_rfl,
      isFWStochasticSafetyRadius_gaussSafetyThreshold_one hE hη (hQ₀.trans hcard)⟩⟩

/-- **Asymptotic $1 / 8 - \delta$ $\eta$-stochastic safety radius (`Fin q` formulation)**: for
every `0 < η` and `0 < δ`, there exist `N₀, Q₀ : ℕ` such that for all `n ≥ N₀`, all `q ≥ Q₀`, and
every loopless connected matroid `M : Matroid (Fin q)` (`M.E = Set.univ`), there exists `s > 0`
with `1 / 8 - δ < s` and `IsFWStochasticSafetyRadiusAt M η n s`. -/
theorem exists_fin_isFWStochasticSafetyRadiusAt_gt_one_div_eight_sub {η δ : ℝ} (hη : 0 < η)
    (hδ : 0 < δ) :
    ∃ N₀ Q₀ : ℕ, ∀ n ≥ N₀, ∀ q ≥ Q₀,
      ∀ (M : Matroid (Fin q)) [M.Loopless] [M.Connected], M.E = Set.univ →
        ∃ s > 0, 1 / 8 - δ < s ∧ IsFWStochasticSafetyRadiusAt M η n s := by
  obtain ⟨Q₀, hQ₀, hgt⟩ := exists_one_div_eight_sub_lt_gaussSafetyThreshold hη hδ
  refine ⟨1, Q₀, fun n hn q hq M _ _ hE ↦ ?_⟩
  have hq2 : 2 ≤ Fintype.card (Fin q) := by simpa using hQ₀.trans hq
  refine ⟨gaussSafetyThreshold η n q, gaussSafetyThreshold_pos hη hn (hQ₀.trans hq),
    hgt hq hn, ?_⟩
  simpa using isFWStochasticSafetyRadiusAt_gaussSafetyThreshold hE hη hn hq2

/-! ### 4. Intended-Domain Non-Vacuity and Rank-`2` Matroid Instantiation -/

/-- Every maximal nested cone `K` of a finite matroid `M` on a nonempty ground set carries a
constant sample `v : κ → TropProjTorus ι` whose Fermat–Weber set meets
`TropProjTorus.mk '' intrinsicInterior ℝ K` (confirming non-vacuity of the sample hypothesis in
`IsFWStochasticSafetyRadiusAt`), with strictly positive noise clearance when `2 ≤ M.rank`. -/
theorem exists_sample_fermatWeberSet_inter_intrinsicInterior_nonempty {ι : Type*} [Fintype ι]
    [Nonempty ι] (M : Matroid ι) [M.Loopless] [M.Connected]
    {K : Set (ι → ℝ)} (hK : IsMaximalNestedCone M K)
    (κ : Type*) [Fintype κ] :
    ∃ v : κ → TropProjTorus ι,
      (fermatWeberSet v ∩ (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty := by
  obtain ⟨S, hS, hKS⟩ := hK.prop
  let w : ι → ℝ := (0 : ℝ) • (1 : ι → ℝ) - ∑ F ∈ (toFinite S).toFinset, (1 : ℝ) • indicatorVec F
  have hw : w ∈ intrinsicInterior ℝ K := by
    rw [hKS, hS.intrinsicInterior_nestedCone]
    exact ⟨0, fun _ ↦ 1, fun _ _ ↦ zero_lt_one, rfl⟩
  let v : κ → TropProjTorus ι := fun _ ↦ TropProjTorus.mk w
  have hv_fw : TropProjTorus.mk w ∈ fermatWeberSet v := by
    rw [mem_fermatWeberSet_iff]
    intro z
    have h0 : fermatWeberFun v (TropProjTorus.mk w) = 0 := by simp [fermatWeberFun_def, v]
    rw [h0]
    exact fermatWeberFun_nonneg v z
  exact ⟨v, TropProjTorus.mk w, hv_fw, mem_image_of_mem TropProjTorus.mk hw⟩

/-- The rank-`2` uniform matroid $U_{2,3}$ (`Matroid.unif 2 3`) on `Fin 3`, isomorphic to the
cycle matroid $M(K_3)$ of $3$-leaf equidistant phylogenetic trees. -/
def uniformRankTwoThree : Matroid (Fin 3) := Matroid.unif 2 3

theorem uniformRankTwoThree_def : uniformRankTwoThree = Matroid.unif 2 3 := by rfl

@[simp] theorem uniformRankTwoThree_ground : uniformRankTwoThree.E = Set.univ := by
  rw [uniformRankTwoThree_def]
  exact unif_ground 2 3

@[simp] theorem uniformRankTwoThree_rank : uniformRankTwoThree.rank = 2 := by
  simp [uniformRankTwoThree]

instance instLooplessUniformRankTwoThree : uniformRankTwoThree.Loopless := by
  refine loopless_iff_forall_isCircuit.2 fun C hC ↦ ?_
  rw [uniformRankTwoThree_def, unif_isCircuit_iff,
    show ((2 : ℕ) : ℕ∞) + 1 = 3 from rfl] at hC
  obtain ⟨a, b, ha, hb, hab⟩ := one_lt_encard_iff.1 (by rw [hC]; norm_num)
  exact ⟨a, ha, b, hb, hab⟩

instance instConnectedUniformRankTwoThree : uniformRankTwoThree.Connected := by
  rw [uniformRankTwoThree_def]
  exact unif_connected_iff.2 (Or.inr ⟨by omega, by omega⟩)

/-- Concrete rank-`2` instantiation ($U_{2,3} \cong M(K_3)$): for every `0 < η`, there exists a
strictly positive uniform $\eta$-stochastic safety radius `s > 0` together with a maximal nested
cone `K` and sample `v : Fin n → TropProjTorus (Fin 3)` having strictly positive noise clearance
`0 < fwConeClearance uniformRankTwoThree v K`. -/
theorem exists_pos_isFWStochasticSafetyRadius_uniformRankTwoThree {η : ℝ} (hη : 0 < η)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ s > 0, IsFWStochasticSafetyRadius uniformRankTwoThree η s ∧
      ∃ (K : Set (Fin 3 → ℝ)) (v : Fin n → TropProjTorus (Fin 3)),
        IsMaximalNestedCone uniformRankTwoThree K ∧
        (fermatWeberSet v ∩ (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty ∧
        0 < fwConeClearance uniformRankTwoThree v K := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 (by omega)
  obtain ⟨s, hs_pos, hs⟩ := exists_pos_isFWStochasticSafetyRadius
    uniformRankTwoThree_ground hη (by decide : 2 ≤ Fintype.card (Fin 3))
  obtain ⟨K, hK, -⟩ := exists_maximalNestedCone_superset (M := uniformRankTwoThree)
    ⟨∅, isNestedSet_empty uniformRankTwoThree, rfl⟩
  obtain ⟨v, hFW⟩ :=
    exists_sample_fermatWeberSet_inter_intrinsicInterior_nonempty uniformRankTwoThree hK (Fin n)
  refine ⟨s, hs_pos, hs, K, v, hK, hFW, ?_⟩
  exact fwConeClearance_pos uniformRankTwoThree_ground (by simp) hK hFW

end MainStochasticSafetyTheorems

end Papers.arxiv_2505_09584
