module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karol Bołbotowski, "Bi-martingale optimal
   transport and its applications", arXiv:2510.27451, https://arxiv.org/abs/2510.27451v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27451.QuadraticBimartingale

import Mathlib.Analysis.Convex.Function
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.MeasureTheory.OptimalTransport.Brenier
import TauCeti.MeasureTheory.OptimalTransport.Cost.Quadratic

/-!
# Convex-Order Characterization, Unified Duality, and Conditional Kernel Discrepancy

This module formalizes part `(iv)` of Proposition `\ref{prop:cvx_order_char}`
(`\eqref{eq:Gammabar_cvxorder}`, `\eqref{eq:ovGammaQ_char_order}`), the reverse-order symmetry
under coordinate swap (`\eqref{eq:Gamma_limit}` discussion), the unified 5-way duality Theorem
`\ref{thm:RK_reinvented}`, Proposition `\ref{prop:dispcrepancies}` (together with Proposition
`\ref{prop:discrepancy}`), and the conditional-discrepancy decomposition Corollary for Karol
Bołbotowski, *"Bi-martingale optimal transport and its applications"* (`arXiv:2510.27451v1`),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_27451.gradient_half_norm_sq`,
  `Papers.arxiv_2510_27451.ovZeta_half_norm_sq`,
  `Papers.arxiv_2510_27451.ovZeta_neg_half_norm_sq`,
  `Papers.arxiv_2510_27451.ovGamma_neg_half_norm_sq_eq`: explicit gradient and coupling-map
  identities for the quadratic Zolotarev potential $z \mapsto -\frac{1}{2}\|z\|^2$.
* `Papers.arxiv_2510_27451.convexOrder_iff_ovGamma_eq_martingale`,
  `Papers.arxiv_2510_27451.convexOrder_iff_optBimartingalePairs_eq`,
  `Papers.arxiv_2510_27451.ovZeta_neg_swap`,
  `Papers.arxiv_2510_27451.mem_ovGamma_iff_map_swap`,
  `Papers.arxiv_2510_27451.convexOrder_symm_iff_ovGamma_eq`: Proposition
  `\ref{prop:cvx_order_char}` part `(iv)` (`\eqref{eq:Gammabar_cvxorder}`,
  `\eqref{eq:ovGammaQ_char_order}`) and reverse-order swap symmetry.
* `Papers.arxiv_2510_27451.mem_optBimartingalePairs_iff_ae_eq_ovZeta`,
  `Papers.arxiv_2510_27451.mem_optBimartingalePairs_iff_mem_minQuadCommonDominants`,
  `Papers.arxiv_2510_27451.kantorovichRubinstein_bimartingale_duality`: Theorem
  `\ref{thm:RK_reinvented}` unifying the five characterizations `(i)`--`(v)` of optimal
  bi-martingale pairs.
* `Papers.arxiv_2510_27451.map_ovZeta_mem_zolotarevProj_of_mem_ovGamma`,
  `Papers.arxiv_2510_27451.ae_map_ovZeta_condKernel_eq_left`,
  `Papers.arxiv_2510_27451.integral_wassersteinEDist_sq_condKernel_left`,
  `Papers.arxiv_2510_27451.integral_wassersteinEDist_sq_condKernel_right`,
  `Papers.arxiv_2510_27451.zolotarev2Dist_eq_half_sum_integral_wassersteinEDist_sq`:
  Proposition `\ref{prop:dispcrepancies}`, Proposition `\ref{prop:discrepancy}`, and the
  conditional Wasserstein-discrepancy decomposition of $Z_2(\mu, \nu)$.

## Source correspondence

* Section `\label{sec:intro}` (`thm:RK_reinvented`, reverse-order symmetry after
  `\eqref{eq:Gamma_limit}`, `prop:discrepancy`).
* Section `\label{ssec:cvx_order_char}` (`prop:cvx_order_char` part `(iv)`,
  `\eqref{eq:Gammabar_cvxorder}`, `\eqref{eq:ovGammaQ_char_order}`).
* Section `\label{ssec:discrepancies}` (`prop:dispcrepancies` and its Corollary).

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2510_27451

/-! ### Proposition `\ref{prop:cvx_order_char}` part `(iv)` and swap symmetry -/

section ConvexOrderPartIV

section PotentialGrad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Gradient of the half-squared-norm potential $z \mapsto \frac{1}{2}\|z\|^2$:
$\nabla (\frac{1}{2}\|\cdot\|^2)(z) = z$. -/
theorem gradient_half_norm_sq (z : E) :
    gradient (fun w : E ↦ ‖w‖ ^ 2 / 2) z = z := by
  have h : (fun w : E ↦ ‖w‖ ^ 2 / 2) = fun w ↦ (1 : ℝ) / 2 * ‖w‖ ^ 2 + 0 := by
    ext w
    ring
  rw [h, TauCeti.gradient_mul_norm_sq_add, one_smul]

/-- Gradient of the negative half-squared-norm potential $z \mapsto -\frac{1}{2}\|z\|^2$:
$\nabla (-\frac{1}{2}\|\cdot\|^2)(z) = -z$. -/
private lemma gradient_neg_half_norm_sq (z : E) :
    gradient (fun w : E ↦ -(‖w‖ ^ 2 / 2)) z = -z := by
  change gradient (-(fun w : E ↦ ‖w‖ ^ 2 / 2)) z = -z
  rw [TauCeti.gradient_neg, gradient_half_norm_sq]

end PotentialGrad

section ZetaValues

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Optimal coupling map `ovZeta` for $u(z) = \frac{1}{2}\|z\|^2$:
`ovZeta (fun z ↦ ‖z‖ ^ 2 / 2) x y = x`. -/
lemma ovZeta_half_norm_sq (x y : E) :
    ovZeta (fun z : E ↦ ‖z‖ ^ 2 / 2) x y = x := by
  rw [ovZeta_apply, gradient_half_norm_sq x, gradient_half_norm_sq y]
  module

/-- Optimal coupling map `ovZeta` for $u(z) = -\frac{1}{2}\|z\|^2$:
`ovZeta (fun z ↦ -(‖z‖ ^ 2 / 2)) x y = y`. -/
lemma ovZeta_neg_half_norm_sq (x y : E) :
    ovZeta (fun z : E ↦ -(‖z‖ ^ 2 / 2)) x y = y := by
  rw [ovZeta_apply, gradient_neg_half_norm_sq x, gradient_neg_half_norm_sq y]
  module

/-- Swap symmetry of `ovZeta`: negating the potential exchanges the two arguments,
`ovZeta (fun z ↦ -u z) y x = ovZeta u x y`. -/
lemma ovZeta_neg_swap (u : E → ℝ) (x y : E) :
    ovZeta (fun z : E ↦ -u z) y x = ovZeta u x y := by
  rw [ovZeta_apply, ovZeta_apply]
  change (2 : ℝ)⁻¹ • (y + x) + (2 : ℝ)⁻¹ • (gradient (-u) y - gradient (-u) x) = _
  rw [TauCeti.gradient_neg, TauCeti.gradient_neg]
  module

end ZetaValues

section SwapHelpers

variable {α β δ E : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace δ]
  [NormedAddCommGroup E]

/-- Composition rule for `VectorMeasure.map` along measurable maps. -/
private lemma vectorMeasure_map_map (v : VectorMeasure α E) {f : α → β} {g : β → δ}
    (hf : Measurable f) (hg : Measurable g) :
    (v.map f).map g = v.map (g ∘ f) := by
  ext s hs
  rw [VectorMeasure.map_apply _ hg hs, VectorMeasure.map_apply _ hf (hg hs),
    VectorMeasure.map_apply _ (hg.comp hf) hs, Set.preimage_comp]

/-- Pushforward of a `withDensityᵥ` vector measure along `Prod.swap`. -/
private lemma map_swap_withDensityᵥ [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (γ : Measure (α × β)) {f : α × β → E}
    (hf : Measurable f) :
    (γ.withDensityᵥ f).map Prod.swap =
      (γ.map Prod.swap).withDensityᵥ (f ∘ Prod.swap) := by
  have hf_swap : Measurable (f ∘ Prod.swap) := hf.comp measurable_swap
  have hint_iff : Integrable f γ ↔ Integrable (f ∘ Prod.swap) (γ.map Prod.swap) := by
    constructor
    · intro h
      exact (integrable_map_measure hf_swap.aestronglyMeasurable
        measurable_swap.aemeasurable).mpr (by simpa [Function.comp_def] using h)
    · intro h
      have h' := (integrable_map_measure hf_swap.aestronglyMeasurable
        measurable_swap.aemeasurable).mp h
      simpa [Function.comp_def] using h'
  by_cases h_int : Integrable f γ
  · have h_swap_int : Integrable (f ∘ Prod.swap) (γ.map Prod.swap) := hint_iff.mp h_int
    ext s hs
    rw [VectorMeasure.map_apply _ measurable_swap hs,
      withDensityᵥ_apply h_int (measurable_swap hs), withDensityᵥ_apply h_swap_int hs,
      setIntegral_map hs hf_swap.aestronglyMeasurable measurable_swap.aemeasurable]
    simp only [Function.comp_apply, Prod.swap_swap]
  · have h_nint : ¬ Integrable (f ∘ Prod.swap) (γ.map Prod.swap) := by
      rwa [← hint_iff]
    rw [Measure.withDensityᵥ, dite_eq_right h_int, Measure.withDensityᵥ, dite_eq_right h_nint,
      VectorMeasure.map_zero]

end SwapHelpers

section OvGammaChar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For $u(z) = -\frac{1}{2}\|z\|^2$, `ovGamma u μ ν` is precisely the set of classical
martingale couplings from `μ` to `ν`. -/
theorem ovGamma_neg_half_norm_sq_eq {μ ν : Measure E}
    (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν) :
    ovGamma (fun z : E ↦ -(‖z‖ ^ 2 / 2)) μ ν =
      {γ : Measure (E × E) | IsMartingaleCouplingMeasure γ μ ν} := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  let u : E → ℝ := fun z ↦ -(‖z‖ ^ 2 / 2)
  have hζ : (fun p : E × E ↦ ovZeta u p.1 p.2) = Prod.snd := by
    ext p
    exact ovZeta_neg_half_norm_sq p.1 p.2
  ext γ
  rw [mem_ovGamma_iff_mem_bimartingalePairs, hζ, Set.mem_ofPred_eq]
  have hid_map : (γ.map fun p : E × E ↦ (p.1, p.2)) = γ := by
    rw [show (fun p : E × E ↦ (p.1, p.2)) = id from funext Prod.eta, Measure.map_id]
  constructor
  · intro hmem
    have hcoup : TauCeti.IsCoupling γ μ ν := (mem_bimartingalePairs_iff.mp hmem).1
    have h_int : Integrable (Prod.snd : E × E → E) γ :=
      hcoup.integrable_comp_snd hν.integrable_id
    have hbm := (isBimartingale_iff_mem_bimartingalePairs hμ hν measurable_snd h_int).mpr hmem
    have hm1 := (isBimartingale_def γ Prod.snd μ ν ▸ hbm).2.2.2.1
    have hsnd_map : γ.map Prod.snd = ν := by
      rw [← Measure.snd, hcoup.snd_eq]
    rwa [hid_map, hsnd_map] at hm1
  · intro hm
    have hcoup : TauCeti.IsCoupling γ μ ν := hm.isCoupling
    have h_int : Integrable (Prod.snd : E × E → E) γ := hm.integrable_snd
    refine (isBimartingale_iff_mem_bimartingalePairs hμ hν measurable_snd h_int).mp ?_
    rw [isBimartingale_def]
    have hsnd_map : γ.map Prod.snd = ν := by
      rw [← Measure.snd, hcoup.snd_eq]
    have hdiag_map : (γ.map fun p : E × E ↦ (p.2, p.2)) = ν.diagonalCoupling := by
      change γ.map ((fun y : E ↦ (y, y)) ∘ Prod.snd) = _
      rw [← Measure.map_map (measurable_id'.prodMk measurable_id') measurable_snd, hsnd_map,
        ν.measurePreserving_diagonal.map_eq]
    refine ⟨hcoup, measurable_snd, h_int, ?_, ?_⟩
    · rwa [hid_map, hsnd_map]
    · rw [hdiag_map, hsnd_map]
      exact isMartingaleCouplingMeasure_diagonalCoupling hν.integrable_id

/-- **Convex-order characterization via optimal coupling plans**:
for equal-mean $\mu, \nu \in \mathcal{P}_2(E)$ and any optimal `HasOneLipGrad` potential `u`,
$\mu \preceq_c \nu$ holds if and only if $\ov\Gamma(\mu, \nu) = \Gamma_{\mathrm{M}}(\mu, \nu)$. -/
theorem convexOrder_iff_ovGamma_eq_martingale {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν)
    {u : E → ℝ} (hu : HasOneLipGrad u)
    (hu_opt : (∫ x, u x ∂μ) - (∫ y, u y ∂ν) = zolotarev2Dist μ ν) :
    ConvexOrder μ ν ↔
      ovGamma u μ ν = {γ : Measure (E × E) | IsMartingaleCouplingMeasure γ μ ν} := by
  have hμ_ffm : HasFiniteFirstMoment μ :=
    hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hμ2.integrable one_le_two⟩
  have hν_ffm : HasFiniteFirstMoment ν :=
    hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hν2.integrable one_le_two⟩
  constructor
  · intro hcx
    have hv_opt : (∫ x, (-(‖x‖ ^ 2 / 2)) ∂μ) - (∫ y, (-(‖y‖ ^ 2 / 2)) ∂ν) =
        zolotarev2Dist μ ν :=
      (convexOrder_iff_zolotarev2Dist_eq hμ2 hν2 hmean).mp hcx
    rw [ovGamma_eq_of_isMaxOn hμ2 hν2 hmean hu hu_opt hasOneLipGrad_half_norm_sq.neg hv_opt]
    exact ovGamma_neg_half_norm_sq_eq hμ_ffm hν_ffm
  · intro heq
    obtain ⟨γ, hγ⟩ := nonempty_ovGamma hμ2 hν2 hmean hu hu_opt
    have hm : IsMartingaleCouplingMeasure γ μ ν := by
      rw [heq] at hγ
      exact hγ
    exact hm.convexOrder

/-- **Convex-order characterization via optimal bi-martingale measure pairs**:
for equal-mean $\mu, \nu \in \mathcal{P}_2(E)$, $\mu \preceq_c \nu$ if and only if
$\ov{\Gamma Q}(\mu, \nu) = \{(\gamma, y \gamma) : \gamma \in \Gamma_{\mathrm{M}}(\mu, \nu)\}$. -/
theorem convexOrder_iff_optBimartingalePairs_eq {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    ConvexOrder μ ν ↔
      optBimartingalePairs μ ν =
        {p : Measure (E × E) × VectorMeasure (E × E) E |
          IsMartingaleCouplingMeasure p.1 μ ν ∧ p.2 = p.1.withDensityᵥ Prod.snd} := by
  have hμ_ffm : HasFiniteFirstMoment μ :=
    hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hμ2.integrable one_le_two⟩
  have hν_ffm : HasFiniteFirstMoment ν :=
    hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hν2.integrable one_le_two⟩
  constructor
  · intro hcx
    let v : E → ℝ := fun z ↦ -(‖z‖ ^ 2 / 2)
    have hv_opt : (∫ x, v x ∂μ) - (∫ y, v y ∂ν) = zolotarev2Dist μ ν :=
      (convexOrder_iff_zolotarev2Dist_eq hμ2 hν2 hmean).mp hcx
    rw [optBimartingalePairs_eq_image_ovGamma hμ2 hν2 hmean
      hasOneLipGrad_half_norm_sq.neg hv_opt]
    have hζ : (fun z : E × E ↦ ovZeta v z.1 z.2) = Prod.snd := by
      ext z
      exact ovZeta_neg_half_norm_sq z.1 z.2
    rw [hζ, ovGamma_neg_half_norm_sq_eq hμ_ffm hν_ffm]
    ext p
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨γ, hm, rfl⟩
      exact ⟨hm, rfl⟩
    · rintro ⟨hm, hq⟩
      exact ⟨p.1, hm, Prod.ext rfl hq⟩
  · intro heq
    obtain ⟨p, hp⟩ := nonempty_optBimartingalePairs hμ2 hν2 hmean
    rw [heq] at hp
    exact hp.1.convexOrder

/-- Coordinate-swap invariance of `ovGamma`:
`γ ∈ ovGamma u μ ν ↔ γ.map Prod.swap ∈ ovGamma (fun z ↦ -u z) ν μ`. -/
theorem mem_ovGamma_iff_map_swap {u : E → ℝ} {μ ν : Measure E} {γ : Measure (E × E)} :
    γ ∈ ovGamma u μ ν ↔ γ.map Prod.swap ∈ ovGamma (fun z : E ↦ -u z) ν μ := by
  let ζ : E × E → E := fun p ↦ ovZeta u p.1 p.2
  have hζ_eq : ζ = fun p : E × E ↦
      (2 : ℝ)⁻¹ • (p.1 + p.2) + (2 : ℝ)⁻¹ • (gradient u p.1 - gradient u p.2) :=
    funext fun p ↦ ovZeta_apply u p.1 p.2
  have hζ_meas : Measurable ζ := by
    rw [hζ_eq]
    exact ((measurable_fst.add measurable_snd).const_smul _).add
      ((((TauCeti.measurable_gradient u).comp measurable_fst).sub
        ((TauCeti.measurable_gradient u).comp measurable_snd)).const_smul _)
  have hζ_swap : (fun p : E × E ↦ ovZeta (fun z : E ↦ -u z) p.1 p.2) = ζ ∘ Prod.swap := by
    ext p
    exact ovZeta_neg_swap u p.2 p.1
  have hwd : (γ.map Prod.swap).withDensityᵥ (ζ ∘ Prod.swap) = (γ.withDensityᵥ ζ).map Prod.swap :=
    (map_swap_withDensityᵥ γ hζ_meas).symm
  rw [mem_ovGamma_iff, mem_ovGamma_iff, TauCeti.isCoupling_map_swap_iff, hζ_swap, hwd]
  refine and_congr_right fun _ ↦ ?_
  rw [mem_couplingSpaceQ_iff, mem_couplingSpaceQ_iff,
    vectorMeasure_map_map _ measurable_swap measurable_fst,
    vectorMeasure_map_map _ measurable_swap measurable_snd]
  have hfst : (Prod.fst ∘ Prod.swap : E × E → E) = Prod.snd := rfl
  have hsnd : (Prod.snd ∘ Prod.swap : E × E → E) = Prod.fst := rfl
  rw [hfst, hsnd, and_comm]

/-- **Reverse convex-order symmetry under coordinate swap**: for equal-mean
$\mu, \nu \in \mathcal{P}_2(E)$ and any optimal `HasOneLipGrad` potential `u`,
$\nu \preceq_c \mu$ holds if and only if
$\ov\Gamma(\mu, \nu) = \mathrm{swap}_\# \Gamma_{\mathrm{M}}(\nu, \mu)$. -/
theorem convexOrder_symm_iff_ovGamma_eq {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν)
    {u : E → ℝ} (hu : HasOneLipGrad u)
    (hu_opt : (∫ x, u x ∂μ) - (∫ y, u y ∂ν) = zolotarev2Dist μ ν) :
    ConvexOrder ν μ ↔
      ovGamma u μ ν =
        (fun δ : Measure (E × E) ↦ δ.map Prod.swap) ''
          {δ : Measure (E × E) | IsMartingaleCouplingMeasure δ ν μ} := by
  have hu_neg_opt : (∫ y, (-u y) ∂ν) - (∫ x, (-u x) ∂μ) = zolotarev2Dist ν μ := by
    rw [integral_neg, integral_neg, zolotarev2Dist_comm ν μ, ← hu_opt]
    ring
  have hswap_id : (Prod.swap ∘ Prod.swap : E × E → E × E) = id := funext Prod.swap_swap
  rw [convexOrder_iff_ovGamma_eq_martingale hν2 hμ2 hmean.symm hu.neg hu_neg_opt]
  constructor
  · intro heq
    ext γ
    rw [mem_ovGamma_iff_map_swap, heq]
    constructor
    · intro hm
      refine ⟨γ.map Prod.swap, hm, ?_⟩
      dsimp only
      rw [Measure.map_map measurable_swap measurable_swap, hswap_id, Measure.map_id]
    · rintro ⟨δ, hδ, rfl⟩
      dsimp only
      rwa [Measure.map_map measurable_swap measurable_swap, hswap_id, Measure.map_id]
  · intro heq
    ext δ
    have hiff : δ ∈ ovGamma (fun z : E ↦ -u z) ν μ ↔
        δ.map Prod.swap ∈ ovGamma u μ ν := by
      rw [mem_ovGamma_iff_map_swap]
      simp only [neg_neg]
    rw [hiff, heq]
    constructor
    · rintro ⟨δ', hδ', hmap⟩
      have hinv := congrArg (fun m : Measure (E × E) ↦ m.map Prod.swap) hmap
      dsimp only at hinv
      rw [Measure.map_map measurable_swap measurable_swap, hswap_id, Measure.map_id,
        Measure.map_map measurable_swap measurable_swap, hswap_id, Measure.map_id] at hinv
      exact hinv ▸ hδ'
    · intro hδ
      exact ⟨δ, hδ, rfl⟩

/-- **Reverse convex-order symmetry (preimage form)**:
`ConvexOrder ν μ ↔ ovGamma u μ ν = {γ | IsMartingaleCouplingMeasure (γ.map Prod.swap) ν μ}`. -/
theorem convexOrder_symm_iff_ovGamma_eq_map_swap {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν)
    {u : E → ℝ} (hu : HasOneLipGrad u)
    (hu_opt : (∫ x, u x ∂μ) - (∫ y, u y ∂ν) = zolotarev2Dist μ ν) :
    ConvexOrder ν μ ↔
      ovGamma u μ ν =
        {γ : Measure (E × E) | IsMartingaleCouplingMeasure (γ.map Prod.swap) ν μ} := by
  have hswap_id : (Prod.swap ∘ Prod.swap : E × E → E × E) = id := funext Prod.swap_swap
  rw [convexOrder_symm_iff_ovGamma_eq hμ2 hν2 hmean hu hu_opt]
  have himg : ((fun δ : Measure (E × E) ↦ δ.map Prod.swap) ''
      {δ : Measure (E × E) | IsMartingaleCouplingMeasure δ ν μ}) =
      {γ : Measure (E × E) | IsMartingaleCouplingMeasure (γ.map Prod.swap) ν μ} := by
    ext γ
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨δ, hδ, rfl⟩
      rwa [Measure.map_map measurable_swap measurable_swap, hswap_id, Measure.map_id]
    · intro hγ
      refine ⟨γ.map Prod.swap, hγ, ?_⟩
      rw [Measure.map_map measurable_swap measurable_swap, hswap_id, Measure.map_id]
  rw [himg]

end OvGammaChar

end ConvexOrderPartIV

/-! ### Theorem `\ref{thm:RK_reinvented}`: unified 5-way characterization -/

section RKDualityTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Quadratic `(M²OT)` optimality iff `dq/dγ = ovZeta u` a.e.**: for any `p ∈ ΓQ(μ, ν)`, `p`
belongs to `optBimartingalePairs μ ν` iff `vecRnDeriv p.2 p.1 =ᵐ[p.1] ovZeta u` for every
optimal `HasOneLipGrad` potential `u`. -/
theorem mem_optBimartingalePairs_iff_ae_eq_ovZeta {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν)
    {p : Measure (E × E) × VectorMeasure (E × E) E} (hp : p ∈ bimartingalePairs μ ν) :
    p ∈ optBimartingalePairs μ ν ↔
      ∀ u : E → ℝ, HasOneLipGrad u →
        ((∫ x, u x ∂μ) - (∫ y, u y ∂ν) = zolotarev2Dist μ ν) →
          vecRnDeriv p.2 p.1 =ᵐ[p.1] (fun z : E × E ↦ ovZeta u z.1 z.2) := by
  constructor
  · intro hp_opt u hu hu_opt
    exact (ae_eq_ovZeta_of_mem_optBimartingalePairs hμ2 hν2 hmean hu hu_opt hp_opt).1
  · intro hfor
    obtain ⟨u, hu, hu_opt⟩ := exists_hasOneLipGrad_zolotarev2Dist_eq_sub_left hμ2 hν2 hmean
    have hae := hfor u hu hu_opt
    have hp_mem := mem_bimartingalePairs_iff.mp hp
    have hcoup : TauCeti.IsCoupling p.1 μ ν := hp_mem.1
    have := hcoup.isFiniteMeasure
    have hζ₀_int : Integrable (fun z : E × E ↦ ovZeta u z.1 z.2) p.1 :=
      (memLp_two_ovZeta hu hcoup hμ2 hν2).integrable one_le_two
    have hq_wd : p.1.withDensityᵥ (vecRnDeriv p.2 p.1) = p.2 :=
      (absolutelyContinuous_iff_withDensityᵥ_vecRnDeriv_eq p.2 p.1).mp hp_mem.2.2
    have hq_eq : p.2 = p.1.withDensityᵥ (fun z : E × E ↦ ovZeta u z.1 z.2) := by
      rw [← hq_wd]
      exact (integrable_vecRnDeriv p.2 p.1).withDensityᵥ_eq_iff hζ₀_int |>.mpr hae
    have hγ_mem : p.1 ∈ ovGamma u μ ν := mem_ovGamma_iff.mpr ⟨hcoup, hq_eq ▸ hp_mem.2.1⟩
    rw [optBimartingalePairs_eq_image_ovGamma hμ2 hν2 hmean hu hu_opt]
    exact ⟨p.1, hγ_mem, Prod.ext rfl hq_eq⟩

/-- **Quadratic `(M²OT)` optimality iff pushforward minimizes second moment**: for any `p ∈
ΓQ(μ, ν)`, `p` belongs to `optBimartingalePairs μ ν` iff `(dq/dγ)_# γ ∈ minQuadCommonDominants μ
ν`. -/
theorem mem_optBimartingalePairs_iff_mem_minQuadCommonDominants {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν)
    {p : Measure (E × E) × VectorMeasure (E × E) E} (hp : p ∈ bimartingalePairs μ ν) :
    p ∈ optBimartingalePairs μ ν ↔
      p.1.map (vecRnDeriv p.2 p.1) ∈ minQuadCommonDominants μ ν := by
  have hμ_ffm : HasFiniteFirstMoment μ :=
    hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hμ2.integrable one_le_two⟩
  have hν_ffm : HasFiniteFirstMoment ν :=
    hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hν2.integrable one_le_two⟩
  have hcoup : TauCeti.IsCoupling p.1 μ ν := (mem_bimartingalePairs_iff.mp hp).1
  have := hcoup.isFiniteMeasure
  let ζ := vecRnDeriv p.2 p.1
  let ρ := p.1.map ζ
  have hζ_meas : Measurable ζ := measurable_vecRnDeriv p.2 p.1
  constructor
  · intro hp_opt
    obtain ⟨hζ2, hC, _⟩ := memLp_and_integrals_of_mem_optBimartingalePairs hμ2 hν2 hmean hp_opt
    have hρ_lp : MemLp (id : E → E) 2 ρ :=
      (memLp_map_measure_iff continuous_id.aestronglyMeasurable hζ_meas.aemeasurable).mpr hζ2
    have hdom := (convexOrder_map_vecRnDeriv_of_mem_bimartingalePairs hμ_ffm hν_ffm hp).2
    refine mem_minQuadCommonDominants_of_eq hρ_lp hdom.1 hdom.2 ?_
    rw [probMoment_two_eq,
      integral_map (f := fun x : E ↦ ‖x‖ ^ 2) hζ_meas.aemeasurable
        (continuous_norm.pow 2).aestronglyMeasurable]
    exact hC
  · intro hρ_min
    have hρ_lp : MemLp (id : E → E) 2 ρ := (mem_minQuadCommonDominants_iff.mp hρ_min).1
    have hζ2 : MemLp ζ 2 p.1 :=
      (memLp_map_measure_iff continuous_id.aestronglyMeasurable hζ_meas.aemeasurable).mp hρ_lp
    have hmom := probMoment_two_eq_minDomQuadCost_of_mem hρ_min
    rw [probMoment_two_eq,
      integral_map (f := fun x : E ↦ ‖x‖ ^ 2) hζ_meas.aemeasurable
        (continuous_norm.pow 2).aestronglyMeasurable] at hmom
    have hcost_eq : m2otPairCost quadNormSqCost p = ((minDomQuadCost μ ν : ℝ) : EReal) := by
      rw [m2otPairCost_def]
      simp only [quadNormSqCost_apply]
      rw [erealIntegral_coe_of_integrable (hζ2.integrable_norm_pow two_ne_zero), hmom]
    exact (mem_optBimartingalePairs_iff_m2otPairCost_quadNormSqCost_eq hμ2 hν2 hmean).mpr
      ⟨hp, hcost_eq⟩

/-- **Quadratic `(M²OT)` optimality iff pushforward lies in `zolotarevProj μ ν`**: for any `p ∈
ΓQ(μ, ν)`, `p` belongs to `optBimartingalePairs μ ν` iff `(dq/dγ)_# γ ∈ zolotarevProj μ ν`. -/
theorem mem_optBimartingalePairs_iff_mem_zolotarevProj_left {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν)
    {p : Measure (E × E) × VectorMeasure (E × E) E} (hp : p ∈ bimartingalePairs μ ν) :
    p ∈ optBimartingalePairs μ ν ↔ p.1.map (vecRnDeriv p.2 p.1) ∈ zolotarevProj μ ν := by
  rw [zolotarevProj_eq_minQuadCommonDominants hμ2 hν2 hmean]
  exact mem_optBimartingalePairs_iff_mem_minQuadCommonDominants hμ2 hν2 hmean hp

/-- **Quadratic `(M²OT)` optimality iff pushforward lies in `zolotarevProj ν μ`**: for any `p ∈
ΓQ(μ, ν)`, `p` belongs to `optBimartingalePairs μ ν` iff `(dq/dγ)_# γ ∈ zolotarevProj ν μ`. -/
theorem mem_optBimartingalePairs_iff_mem_zolotarevProj_right {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν)
    {p : Measure (E × E) × VectorMeasure (E × E) E} (hp : p ∈ bimartingalePairs μ ν) :
    p ∈ optBimartingalePairs μ ν ↔ p.1.map (vecRnDeriv p.2 p.1) ∈ zolotarevProj ν μ := by
  rw [← zolotarevProj_comm hμ2 hν2 hmean]
  exact mem_optBimartingalePairs_iff_mem_zolotarevProj_left hμ2 hν2 hmean hp

/-- **Unified second-order Kantorovich--Rubinstein duality via `(M²OT)`**: for equal-mean $\mu,
\nu \in \mathcal{P}_2(E)$, $Z_2(\mu, \nu)$ and $\mathcal{C}(\mu, \nu)$ equal the minima of
`symQuadCost` and `quadNormSqCost` over `bimartingalePairs μ ν`, share the nonempty solution set
`optBimartingalePairs μ ν`, and any pair `p ∈ bimartingalePairs μ ν` satisfies `(i) ↔ (ii) ↔
(iii) ↔ (iv) ↔ (v)`. -/
theorem kantorovichRubinstein_bimartingale_duality {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    ((zolotarev2Dist μ ν : ℝ) : EReal) =
        ⨅ (p : Measure (E × E) × VectorMeasure (E × E) E) (_ : p ∈ bimartingalePairs μ ν),
          m2otPairCost symQuadCost p ∧
      ((minDomQuadCost μ ν : ℝ) : EReal) =
        ⨅ (p : Measure (E × E) × VectorMeasure (E × E) E) (_ : p ∈ bimartingalePairs μ ν),
          m2otPairCost quadNormSqCost p ∧
      (optBimartingalePairs μ ν).Nonempty ∧
      (∀ p,
        (p ∈ optBimartingalePairs μ ν ↔
          p ∈ bimartingalePairs μ ν ∧
            IsMinOn (m2otPairCost symQuadCost) (bimartingalePairs μ ν) p) ∧
        (p ∈ optBimartingalePairs μ ν ↔
          p ∈ bimartingalePairs μ ν ∧
            IsMinOn (m2otPairCost quadNormSqCost) (bimartingalePairs μ ν) p)) ∧
      (∀ p ∈ bimartingalePairs μ ν,
        (p ∈ optBimartingalePairs μ ν ↔
          ∀ u : E → ℝ, HasOneLipGrad u →
            ((∫ x, u x ∂μ) - (∫ y, u y ∂ν) = zolotarev2Dist μ ν) →
              vecRnDeriv p.2 p.1 =ᵐ[p.1] (fun z : E × E ↦ ovZeta u z.1 z.2)) ∧
        (p ∈ optBimartingalePairs μ ν ↔
          p.1.map (vecRnDeriv p.2 p.1) ∈ minQuadCommonDominants μ ν) ∧
        (p ∈ optBimartingalePairs μ ν ↔
          p.1.map (vecRnDeriv p.2 p.1) ∈ zolotarevProj μ ν) ∧
        (p ∈ optBimartingalePairs μ ν ↔
          p.1.map (vecRnDeriv p.2 p.1) ∈ zolotarevProj ν μ)) := by
  refine ⟨zolotarev2Dist_eq_iInf_m2otPairCost_symQuadCost hμ2 hν2 hmean,
    (minDomQuadCost_eq_m2otInf_quadNormSqCost hμ2 hν2 hmean).2,
    nonempty_optBimartingalePairs hμ2 hν2 hmean,
    fun p ↦ ⟨mem_optBimartingalePairs_iff_isMinOn_symQuadCost hμ2 hν2,
      mem_optBimartingalePairs_iff⟩,
    fun p hp ↦ ⟨mem_optBimartingalePairs_iff_ae_eq_ovZeta hμ2 hν2 hmean hp,
      mem_optBimartingalePairs_iff_mem_minQuadCommonDominants hμ2 hν2 hmean hp,
      mem_optBimartingalePairs_iff_mem_zolotarevProj_left hμ2 hν2 hmean hp,
      mem_optBimartingalePairs_iff_mem_zolotarevProj_right hμ2 hν2 hmean hp⟩⟩

end RKDualityTheorem

/-! ### Conditional kernel discrepancy (`prop:dispcrepancies`, Corollary, `prop:discrepancy`) -/

section KernelDiscrepancy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For any optimal `HasOneLipGrad` potential `u` and any `γ ∈ ovGamma u μ ν`, the pushforward
`ovρ = ovZeta u # γ` lies in both Zolotarev projections `zolotarevProj μ ν` and
`zolotarevProj ν μ`, and both `(π_1, ovZeta u) # γ` and `(π_2, ovZeta u) # γ` are classical
martingale couplings to `ovρ`. -/
theorem map_ovZeta_mem_zolotarevProj_of_mem_ovGamma {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν)
    {u : E → ℝ} (hu : HasOneLipGrad u)
    (hu_opt : (∫ x, u x ∂μ) - (∫ y, u y ∂ν) = zolotarev2Dist μ ν)
    {γ : Measure (E × E)} (hγ : γ ∈ ovGamma u μ ν) :
    (γ.map (fun z : E × E ↦ ovZeta u z.1 z.2) ∈ zolotarevProj μ ν) ∧
      (γ.map (fun z : E × E ↦ ovZeta u z.1 z.2) ∈ zolotarevProj ν μ) ∧
      IsMartingaleCouplingMeasure (γ.map fun z : E × E ↦ (z.1, ovZeta u z.1 z.2)) μ
        (γ.map fun z : E × E ↦ ovZeta u z.1 z.2) ∧
      IsMartingaleCouplingMeasure (γ.map fun z : E × E ↦ (z.2, ovZeta u z.1 z.2)) ν
        (γ.map fun z : E × E ↦ ovZeta u z.1 z.2) := by
  have hμ_ffm : HasFiniteFirstMoment μ :=
    hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hμ2.integrable one_le_two⟩
  have hν_ffm : HasFiniteFirstMoment ν :=
    hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hν2.integrable one_le_two⟩
  have hcoup : TauCeti.IsCoupling γ μ ν := (mem_ovGamma_iff.mp hγ).1
  have := hcoup.isFiniteMeasure
  let ζ₀ : E × E → E := fun z ↦ ovZeta u z.1 z.2
  have hζ₀_meas : Measurable ζ₀ := (continuous_ovZeta hu).measurable
  have hζ₀_int : Integrable ζ₀ γ := (memLp_two_ovZeta hu hcoup hμ2 hν2).integrable one_le_two
  let p := (γ, γ.withDensityᵥ ζ₀)
  have hp_mem : p ∈ bimartingalePairs μ ν := mem_ovGamma_iff_mem_bimartingalePairs.mp hγ
  have hp_opt : p ∈ optBimartingalePairs μ ν := by
    rw [optBimartingalePairs_eq_image_ovGamma hμ2 hν2 hmean hu hu_opt]
    exact ⟨γ, hγ, rfl⟩
  have hae : vecRnDeriv p.2 p.1 =ᵐ[γ] ζ₀ :=
    (ae_eq_vecRnDeriv_of_withDensityᵥ_eq hζ₀_int rfl).symm
  have hmap_eq : p.1.map (vecRnDeriv p.2 p.1) = γ.map ζ₀ := Measure.map_congr hae
  have hproj_l : γ.map ζ₀ ∈ zolotarevProj μ ν := by
    rw [← hmap_eq]
    exact (mem_optBimartingalePairs_iff_mem_zolotarevProj_left hμ2 hν2 hmean hp_mem).mp hp_opt
  have hproj_r : γ.map ζ₀ ∈ zolotarevProj ν μ := by
    rwa [← zolotarevProj_comm hμ2 hν2 hmean]
  have hbm := (isBimartingale_iff_mem_bimartingalePairs hμ_ffm hν_ffm hζ₀_meas hζ₀_int).mpr hp_mem
  rw [isBimartingale_def] at hbm
  exact ⟨hproj_l, hproj_r, hbm.2.2.2.1, hbm.2.2.2.2⟩

/-- For any coupling `γ ∈ Γ(μ, ν)` and any `HasOneLipGrad` potential `u`, the conditional kernel
of `γ₁ = (π_1, ovZeta u) # γ` at `x` equals the pushforward of `γ.condKernel x` by
`y ↦ ovZeta u x y` for `μ`-almost every `x`. -/
theorem ae_map_ovZeta_condKernel_eq_left {μ ν : Measure E} [IsProbabilityMeasure μ]
    {u : E → ℝ} (hu : HasOneLipGrad u) {γ : Measure (E × E)} [IsFiniteMeasure γ]
    (hcoup : TauCeti.IsCoupling γ μ ν) :
    ∀ᵐ x ∂μ, (γ.condKernel x).map (fun y : E ↦ ovZeta u x y) =
      (γ.map fun z : E × E ↦ (z.1, ovZeta u z.1 z.2)).condKernel x := by
  let ζ₀ : E × E → E := fun z ↦ ovZeta u z.1 z.2
  have hζ₀_meas : Measurable ζ₀ := (continuous_ovZeta hu).measurable
  let T : E × E → E × E := fun z ↦ (z.1, ζ₀ z)
  have hT_meas : Measurable T := measurable_fst.prodMk hζ₀_meas
  let γ₁ : Measure (E × E) := γ.map T
  let ovρ : Measure E := γ.map ζ₀
  have hcoup₁ : TauCeti.IsCoupling γ₁ μ ovρ :=
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst hT_meas]; exact hcoup.fst_eq,
     by rw [Measure.snd, Measure.map_map measurable_snd hT_meas]; rfl⟩
  let κ₁ : ProbabilityTheory.Kernel E E :=
    (ProbabilityTheory.Kernel.id ×ₖ γ.condKernel).map ζ₀
  have hκ₁_apply : ∀ x : E, κ₁ x = (γ.condKernel x).map (fun y : E ↦ ovZeta u x y) :=
    fun x ↦ by
    have hT_x : Measurable (fun y : E ↦ ovZeta u x y) := hζ₀_meas.comp measurable_prodMk_left
    rw [ProbabilityTheory.Kernel.map_apply _ hζ₀_meas x]
    ext s hs
    rw [Measure.map_apply hζ₀_meas hs,
      ProbabilityTheory.Kernel.id_prod_apply' _ x (hζ₀_meas hs), Measure.map_apply hT_x hs]
    rfl
  have hcomp : μ ⊗ₘ κ₁ = γ₁ := by
    ext s hs
    rw [Measure.compProd_apply hs]
    dsimp only [γ₁]
    rw [Measure.map_apply hT_meas hs, ← hcoup.compProd_condKernel,
      Measure.compProd_apply (hT_meas hs)]
    refine lintegral_congr fun x ↦ ?_
    have hT_x : Measurable (fun y : E ↦ ovZeta u x y) := hζ₀_meas.comp measurable_prodMk_left
    rw [hκ₁_apply x, Measure.map_apply hT_x (measurable_prodMk_left hs)]
    rfl
  have hae := (hcoup₁.ae_eq_condKernel_iff_compProd_eq κ₁).mpr hcomp
  filter_upwards [hae] with x hx
  rw [← hκ₁_apply x, hx]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Convexity and global differentiability of the Brenier potential
`y ↦ ⟪(2 : ℝ)⁻¹ • (x + gradient u x), y⟫ + (‖y‖ ^ 2 / 2 - u y) / 2` with gradient
`ovZeta u x`. -/
private lemma hasGradientAt_ovZeta_potential {u : E → ℝ} (hu : HasOneLipGrad u) (x y : E) :
    let ψ : E → ℝ := fun z ↦ ⟪(2 : ℝ)⁻¹ • (x + gradient u x), z⟫ + (‖z‖ ^ 2 / 2 - u z) / 2
    Convex ℝ {p : E × ℝ | (ψ p.1 : EReal) ≤ (p.2 : EReal)} ∧
      DifferentiableAt ℝ ψ y ∧ gradient ψ y = ovZeta u x y := by
  intro ψ
  have hconv_sub : ConvexOn ℝ Set.univ (fun z : E ↦ ‖z‖ ^ 2 / 2 - u z) :=
    (hasOneLipGrad_iff_convex_semiconcave.mp hu).1
  have hconv_half : ConvexOn ℝ Set.univ (fun z : E ↦ (‖z‖ ^ 2 / 2 - u z) / 2) := by
    simpa only [div_eq_inv_mul, smul_eq_mul] using
      hconv_sub.smul (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
  have hconv_lin : ConvexOn ℝ Set.univ
      (fun z : E ↦ ⟪(2 : ℝ)⁻¹ • (x + gradient u x), z⟫) :=
    (toDual ℝ E ((2 : ℝ)⁻¹ • (x + gradient u x))).toLinearMap.convexOn convex_univ
  have hconv_ψ : ConvexOn ℝ Set.univ ψ := hconv_lin.add hconv_half
  have hepi : Convex ℝ {p : E × ℝ | (ψ p.1 : EReal) ≤ (p.2 : EReal)} := by
    have h0 := hconv_ψ.convex_epigraph
    simpa only [Set.mem_univ, true_and, EReal.coe_le_coe_iff] using h0
  have hd_u : Differentiable ℝ u := (hasOneLipGrad_iff.mp hu).1.differentiable one_ne_zero
  let v : E := (2 : ℝ)⁻¹ • (x + gradient u x)
  have hfd_lin : HasFDerivAt (fun z : E ↦ ⟪v, z⟫) (toDual ℝ E v) y :=
    (toDual ℝ E v).hasFDerivAt
  have hfd_sq : HasFDerivAt (fun z : E ↦ ‖z‖ ^ 2 / 2) (toDual ℝ E y) y := by
    have h := (TauCeti.hasGradientAt_mul_norm_sq_add (1 : ℝ) 0 y).hasFDerivAt
    have h1 : (fun z : E ↦ (1 : ℝ) / 2 * ‖z‖ ^ 2 + 0) = fun z ↦ ‖z‖ ^ 2 / 2 := by
      ext z
      ring
    rwa [h1, one_smul] at h
  have hfd_u : HasFDerivAt u (toDual ℝ E (gradient u y)) y := by
    rw [toDual_gradient]
    exact (hd_u y).hasFDerivAt
  have hfd_half : HasFDerivAt (fun z : E ↦ (‖z‖ ^ 2 / 2 - u z) / 2)
      ((2 : ℝ)⁻¹ • (toDual ℝ E y - toDual ℝ E (gradient u y))) y := by
    convert (hfd_sq.sub hfd_u).const_mul (2 : ℝ)⁻¹ using 1
    ext z
    simp [div_eq_inv_mul]
  have hfd_ψ : HasFDerivAt ψ (toDual ℝ E (ovZeta u x y)) y := by
    have h := hfd_lin.add hfd_half
    refine h.congr_fderiv ?_
    ext w
    simp only [add_apply, _root_.smul_apply, sub_apply, toDual_apply_apply, smul_eq_mul, v,
      ovZeta_apply, inner_add_left, real_inner_smul_left, inner_sub_left]
    ring
  have hgrad := hasGradientAt_iff_hasFDerivAt.mpr hfd_ψ
  exact ⟨hepi, hgrad.differentiableAt, hgrad.gradient⟩

/-- Conditional `L^2`-moment regularity: for `γ ∈ Γ(μ, ν)` with `ν ∈ P₂` and `HasOneLipGrad u`,
both `γ.condKernel x` and `γ₁.condKernel x` lie in `L^2` for `μ`-a.e. `x`. -/
private lemma ae_memLp_two_condKernels_left {μ ν : Measure E} [IsProbabilityMeasure μ]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    {u : E → ℝ} (hu : HasOneLipGrad u) {γ : Measure (E × E)} [IsFiniteMeasure γ]
    (hcoup : TauCeti.IsCoupling γ μ ν) :
    (∀ᵐ x ∂μ, MemLp (id : E → E) 2 (γ.condKernel x)) ∧
      (∀ᵐ x ∂μ, MemLp (id : E → E) 2
        ((γ.map fun z : E × E ↦ (z.1, ovZeta u z.1 z.2)).condKernel x)) := by
  let ζ₀ : E × E → E := fun z ↦ ovZeta u z.1 z.2
  have hζ₀_meas : Measurable ζ₀ := (continuous_ovZeta hu).measurable
  let T : E × E → E × E := fun z ↦ (z.1, ζ₀ z)
  have hT_meas : Measurable T := measurable_fst.prodMk hζ₀_meas
  let γ₁ : Measure (E × E) := γ.map T
  let ovρ : Measure E := γ.map ζ₀
  have hcoup₁ : TauCeti.IsCoupling γ₁ μ ovρ :=
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst hT_meas]; exact hcoup.fst_eq,
     by rw [Measure.snd, Measure.map_map measurable_snd hT_meas]; rfl⟩
  have hγ_snd_lp : MemLp (Prod.snd : E × E → E) 2 γ :=
    (memLp_map_measure_iff continuous_id.aestronglyMeasurable
      measurable_snd.aemeasurable).mp (by rw [← Measure.snd, hcoup.snd_eq]; exact hν2)
  have hγ_sq : Integrable (fun z : E × E ↦ ‖z.2‖ ^ 2) (μ ⊗ₘ γ.condKernel) := by
    rw [hcoup.compProd_condKernel]
    exact hγ_snd_lp.integrable_norm_pow two_ne_zero
  have hζ₀_lp : MemLp ζ₀ 2 γ := memLp_two_ovZeta hu hcoup hμ2 hν2
  have hγ₁_sq : Integrable (fun z : E × E ↦ ‖z.2‖ ^ 2) (μ ⊗ₘ γ₁.condKernel) := by
    rw [hcoup₁.compProd_condKernel]
    refine (integrable_map_measure (g := fun z : E × E ↦ ‖z.2‖ ^ 2)
      ((continuous_norm.comp continuous_snd).pow 2).aestronglyMeasurable
      hT_meas.aemeasurable).mpr ?_
    simpa only [Function.comp_def, T] using hζ₀_lp.integrable_norm_pow two_ne_zero
  have hae₁ : ∀ᵐ x ∂μ, MemLp (id : E → E) 2 (γ.condKernel x) := by
    filter_upwards [(Measure.integrable_compProd_iff hγ_sq.aestronglyMeasurable).mp hγ_sq |>.1]
      with x hx
    exact (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).mpr hx
  have hae₂ : ∀ᵐ x ∂μ, MemLp (id : E → E) 2 (γ₁.condKernel x) := by
    filter_upwards [(Measure.integrable_compProd_iff hγ₁_sq.aestronglyMeasurable).mp hγ₁_sq |>.1]
      with x hx
    exact (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).mpr hx
  exact ⟨hae₁, hae₂⟩

/-- Pointwise Brenier optimality along the conditional kernels: for `μ`-a.e. `x`,
`W₂²(γ_x, γ₁_x) = ∫ y, ‖ovZeta u x y - y‖² dγ_x`. -/
private lemma ae_wassersteinEDist_sq_condKernel_eq_integral_left {μ ν : Measure E}
    [IsProbabilityMeasure μ]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    {u : E → ℝ} (hu : HasOneLipGrad u) {γ : Measure (E × E)} [IsFiniteMeasure γ]
    (hcoup : TauCeti.IsCoupling γ μ ν) :
    ∀ᵐ x ∂μ,
      (TauCeti.wassersteinEDist 2 (γ.condKernel x)
        ((γ.map fun z : E × E ↦ (z.1, ovZeta u z.1 z.2)).condKernel x)).toReal ^ 2 =
        ∫ y : E, ‖ovZeta u x y - y‖ ^ 2 ∂(γ.condKernel x) := by
  let γ₁ : Measure (E × E) := γ.map fun z : E × E ↦ (z.1, ovZeta u z.1 z.2)
  obtain ⟨hμ_cond, hν_cond⟩ := ae_memLp_two_condKernels_left hμ2 hν2 hu hcoup
  have hlaw_ae := ae_map_ovZeta_condKernel_eq_left hu hcoup
  filter_upwards [hμ_cond, hν_cond, hlaw_ae] with x hxμ hxν hmap
  let φ : E → EReal :=
    fun z ↦ ((⟪(2 : ℝ)⁻¹ • (x + gradient u x), z⟫ + (‖z‖ ^ 2 / 2 - u z) / 2 : ℝ) : EReal)
  have hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)} :=
    (hasGradientAt_ovZeta_potential hu x 0).1
  have hbot : ∀ y : E, φ y ≠ ⊥ := fun y ↦ EReal.coe_ne_bot _
  have hgrad_eq : (gradient fun y : E ↦ (φ y).toReal) = fun y ↦ ovZeta u x y := by
    ext y
    simpa only [φ, EReal.toReal_coe] using (hasGradientAt_ovZeta_potential hu x y).2.2
  have hdiff : ∀ᵐ y ∂(γ.condKernel x),
      φ y ≠ ⊤ ∧ DifferentiableAt ℝ (fun y' : E ↦ (φ y').toReal) y := by
    refine ae_of_all _ fun y ↦ ⟨EReal.coe_ne_top _, ?_⟩
    simpa only [φ, EReal.toReal_coe] using (hasGradientAt_ovZeta_potential hu x y).2.1
  have hT_meas : Measurable (fun y : E ↦ ovZeta u x y) :=
    (continuous_ovZeta hu).measurable.comp measurable_prodMk_left
  have hlaw : HasLaw (fun y : E ↦ ovZeta u x y) (γ₁.condKernel x) (γ.condKernel x) :=
    ⟨hT_meas.aemeasurable, hmap⟩
  have hopt_map := TauCeti.isKantorovichOptimalTransportMap_gradient hxμ hxν hconv hbot hdiff
    (hgrad_eq ▸ hlaw)
  rw [hgrad_eq] at hopt_map
  have hopt_half :=
    (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan hlaw
      TauCeti.continuous_ofReal_norm_sub_sq_div_two.measurable.aemeasurable).mp hopt_map
  have hopt_edist := TauCeti.isOptimalCoupling_edist_rpow_two_of_norm_sub_sq_div_two hopt_half
  have hW_rpow :=
    hopt_edist.lintegral_edist_rpow_eq measurable_edist two_ne_zero ENNReal.ofNat_ne_top
  simp only [ENNReal.toReal_ofNat] at hW_rpow
  have hT_lp : MemLp (fun y : E ↦ ovZeta u x y) 2 (γ.condKernel x) :=
    (memLp_map_measure_iff continuous_id.aestronglyMeasurable
      hT_meas.aemeasurable).mp (by rwa [hmap])
  have hint_sq : Integrable (fun y : E ↦ ‖ovZeta u x y - y‖ ^ 2) (γ.condKernel x) :=
    (hT_lp.sub hxμ).integrable_norm_pow two_ne_zero
  have hlin_graph : ∫⁻ z : E × E, edist z.1 z.2 ^ (2 : ℝ)
      ∂TauCeti.graphPlan (fun y : E ↦ ovZeta u x y) (γ.condKernel x) =
      ENNReal.ofReal (∫ y : E, ‖ovZeta u x y - y‖ ^ 2 ∂(γ.condKernel x)) := by
    rw [TauCeti.lintegral_graphPlan hT_meas.aemeasurable
        (measurable_edist.pow_const _).aemeasurable,
      ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun y ↦ ?_
    dsimp only
    rw [edist_dist, dist_eq_norm, norm_sub_rev y (ovZeta u x y),
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
  have hW_eq : TauCeti.wassersteinEDist 2 (γ.condKernel x) (γ₁.condKernel x) ^ (2 : ℝ) =
      ENNReal.ofReal (∫ y : E, ‖ovZeta u x y - y‖ ^ 2 ∂(γ.condKernel x)) :=
    hW_rpow.symm.trans hlin_graph
  have htoReal := congrArg ENNReal.toReal hW_eq
  rw [← ENNReal.toReal_rpow, Real.rpow_two,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at htoReal
  exact htoReal

/-- **Conditional Wasserstein-2 kernel discrepancy (first marginal)**: for any optimal
`HasOneLipGrad` potential `u` and any
`γ ∈ ovGamma u μ ν`, with $\ov\rho = \ov\zeta_\# \gamma$ and
$\gamma_1 = (\pi_1, \ov\zeta)_\# \gamma$,
$$\int_X W_2^2(\gamma_x, \gamma^1_x)\,\mu(\mathrm{d}x) = 2 Z_2(\nu, \ov\rho) =
2 \min_{\rho \succeq_c \mu} Z_2(\nu, \rho) = (1 - \alpha_{\succeq_c}(\nu \mid \mu))
Z_2(\mu, \nu).$$ -/
theorem integral_wassersteinEDist_sq_condKernel_left {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν)
    {u : E → ℝ} (hu : HasOneLipGrad u)
    (hu_opt : (∫ x, u x ∂μ) - (∫ y, u y ∂ν) = zolotarev2Dist μ ν)
    {γ : Measure (E × E)} [IsFiniteMeasure γ] (hγ : γ ∈ ovGamma u μ ν) :
    (∫ x, (TauCeti.wassersteinEDist 2 (γ.condKernel x)
        ((γ.map fun z : E × E ↦ (z.1, ovZeta u z.1 z.2)).condKernel x)).toReal ^ 2 ∂μ =
        2 * zolotarev2Dist ν (γ.map fun z : E × E ↦ ovZeta u z.1 z.2)) ∧
      (∫ x, (TauCeti.wassersteinEDist 2 (γ.condKernel x)
          ((γ.map fun z : E × E ↦ (z.1, ovZeta u z.1 z.2)).condKernel x)).toReal ^ 2 ∂μ =
        2 * sInf ((fun ρ : Measure E ↦ zolotarev2Dist ν ρ) ''
          {ρ : Measure E | MemLp (id : E → E) 2 ρ ∧ ConvexOrder μ ρ})) ∧
      (∫ x, (TauCeti.wassersteinEDist 2 (γ.condKernel x)
          ((γ.map fun z : E × E ↦ (z.1, ovZeta u z.1 z.2)).condKernel x)).toReal ^ 2 ∂μ =
        (1 - convexOrderIndex ν μ) * zolotarev2Dist μ ν) := by
  have hcoup : TauCeti.IsCoupling γ μ ν := (mem_ovGamma_iff.mp hγ).1
  let ζ₀ : E × E → E := fun z ↦ ovZeta u z.1 z.2
  let ovρ : Measure E := γ.map ζ₀
  let γ₁ : Measure (E × E) := γ.map fun z : E × E ↦ (z.1, ζ₀ z)
  have hζ₀_lp : MemLp ζ₀ 2 γ := memLp_two_ovZeta hu hcoup hμ2 hν2
  have h2_lp : MemLp (Prod.snd : E × E → E) 2 γ :=
    (memLp_map_measure_iff continuous_id.aestronglyMeasurable
      measurable_snd.aemeasurable).mp (by rw [← Measure.snd, hcoup.snd_eq]; exact hν2)
  have hsub_int : Integrable (fun z : E × E ↦ ‖ζ₀ z - z.2‖ ^ 2) (μ ⊗ₘ γ.condKernel) := by
    rw [hcoup.compProd_condKernel]
    exact (hζ₀_lp.sub h2_lp).integrable_norm_pow two_ne_zero
  have hW_int :
      ∫ x, (TauCeti.wassersteinEDist 2 (γ.condKernel x) (γ₁.condKernel x)).toReal ^ 2 ∂μ =
        ∫ z : E × E, ‖ζ₀ z - z.2‖ ^ 2 ∂γ := by
    rw [integral_congr_ae (ae_wassersteinEDist_sq_condKernel_eq_integral_left hμ2 hν2 hu hcoup),
      ← Measure.integral_compProd hsub_int, hcoup.compProd_condKernel]
  have hp_mem : (γ, γ.withDensityᵥ ζ₀) ∈ bimartingalePairs μ ν :=
    mem_ovGamma_iff_mem_bimartingalePairs.mp hγ
  have hae_rn : vecRnDeriv (γ.withDensityᵥ ζ₀) γ =ᵐ[γ] ζ₀ :=
    (ae_eq_vecRnDeriv_of_withDensityᵥ_eq (hζ₀_lp.integrable one_le_two) rfl).symm
  have hrn_lp : MemLp (vecRnDeriv (γ.withDensityᵥ ζ₀) γ) 2 γ := hζ₀_lp.ae_eq hae_rn.symm
  have hmix := (integral_sub_sq_div_two_eq_of_mem_bimartingalePairs hμ2 hν2 hp_mem hrn_lp).2.1
  have hsub_congr : ∫ z : E × E, ‖vecRnDeriv (γ.withDensityᵥ ζ₀) γ z - z.2‖ ^ 2 / 2 ∂γ =
      ∫ z : E × E, ‖ζ₀ z - z.2‖ ^ 2 / 2 ∂γ :=
    integral_congr_ae (hae_rn.mono fun z hz ↦ by dsimp only at hz ⊢; rw [hz])
  have hnorm_congr : ∫ z : E × E, ‖vecRnDeriv (γ.withDensityᵥ ζ₀) γ z‖ ^ 2 / 2 ∂γ =
      ∫ z : E × E, ‖ζ₀ z‖ ^ 2 / 2 ∂γ :=
    integral_congr_ae (hae_rn.mono fun z hz ↦ by dsimp only at hz ⊢; rw [hz])
  rw [hsub_congr, hnorm_congr, integral_div, integral_div,
    ← minDomQuadCost_eq_integral_ovZeta hμ2 hν2 hmean hu hu_opt hγ] at hmix
  have hC_mom : ∫ z : E × E, ‖ζ₀ z - z.2‖ ^ 2 ∂γ = minDomQuadCost μ ν - probMoment ν 2 := by
    linarith
  have hproj := (map_ovZeta_mem_zolotarevProj_of_mem_ovGamma hμ2 hν2 hmean hu hu_opt hγ).1
  have hmin_dom : ovρ ∈ minQuadCommonDominants μ ν := by
    rwa [← zolotarevProj_eq_minQuadCommonDominants hμ2 hν2 hmean]
  have hmom_ρ : probMoment ovρ 2 = minDomQuadCost μ ν :=
    probMoment_two_eq_minDomQuadCost_of_mem hmin_dom
  have hmin_dom' := mem_minQuadCommonDominants_iff.mp hmin_dom
  have : IsProbabilityMeasure ovρ :=
    hmin_dom'.2.2.1.hasFiniteFirstMoment_right.isProbabilityMeasure
  have hmean_νρ : measureMean ν = measureMean ovρ := by
    rw [measureMean_def, measureMean_def]
    exact hmin_dom'.2.2.1.integral_id_eq
  have hZ_νρ : zolotarev2Dist ν ovρ = (probMoment ovρ 2 - probMoment ν 2) / 2 :=
    (convexOrder_iff_zolotarev2Dist_eq_half_probMoment_sub hν2 hmin_dom'.1 hmean_νρ).mp
      hmin_dom'.2.2.1
  have hsInf := (sInf_zolotarev2Dist_convexOrder_left_eq hμ2 hν2 hmean hmin_dom).1
  have heq1 : ∫ x, (TauCeti.wassersteinEDist 2 (γ.condKernel x) (γ₁.condKernel x)).toReal ^ 2 ∂μ =
      2 * zolotarev2Dist ν ovρ := by
    rw [hW_int, hC_mom, hZ_νρ, hmom_ρ]
    ring
  have heq2 : ∫ x, (TauCeti.wassersteinEDist 2 (γ.condKernel x) (γ₁.condKernel x)).toReal ^ 2 ∂μ =
      2 * sInf ((fun ρ : Measure E ↦ zolotarev2Dist ν ρ) ''
        {ρ : Measure E | MemLp (id : E → E) 2 ρ ∧ ConvexOrder μ ρ}) := by
    rw [hW_int, hC_mom, hsInf, hmom_ρ]
    ring
  have heq3 : ∫ x, (TauCeti.wassersteinEDist 2 (γ.condKernel x) (γ₁.condKernel x)).toReal ^ 2 ∂μ =
      (1 - convexOrderIndex ν μ) * zolotarev2Dist μ ν := by
    by_cases hne : μ = ν
    · subst hne
      have hffm : HasFiniteFirstMoment μ :=
        hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hμ2.integrable one_le_two⟩
      have heq_self : ovρ = μ := eq_right_of_mem_minQuadCommonDominants_of_convexOrder
        (ConvexOrder.refl hffm) hμ2 hμ2 hmin_dom
      rw [heq1, heq_self, zolotarev2Dist_self, mul_zero, mul_zero]
    · have hZ_ne : zolotarev2Dist μ ν ≠ 0 := (zolotarev2Dist_pos_of_ne hμ2 hν2 hmean hne).ne'
      have hdiv := sInf_zolotarev2Dist_div_eq_sub_convexOrderIndex hμ2 hν2 hmean hne
      rw [heq2]
      calc 2 * sInf ((fun ρ : Measure E ↦ zolotarev2Dist ν ρ) ''
              {ρ : Measure E | MemLp (id : E → E) 2 ρ ∧ ConvexOrder μ ρ})
          = 2 * ((sInf ((fun ρ : Measure E ↦ zolotarev2Dist ν ρ) ''
              {ρ : Measure E | MemLp (id : E → E) 2 ρ ∧ ConvexOrder μ ρ}) / zolotarev2Dist μ ν) *
              zolotarev2Dist μ ν) := by rw [div_mul_cancel₀ _ hZ_ne]
        _ = 2 * ((1 - convexOrderIndex ν μ) / 2 * zolotarev2Dist μ ν) := by rw [hdiv]
        _ = (1 - convexOrderIndex ν μ) * zolotarev2Dist μ ν := by ring
  exact ⟨heq1, heq2, heq3⟩

/-- **Conditional Wasserstein-2 kernel discrepancy (second marginal)**: symmetric conditional
discrepancy over the second marginal `ν`, obtained via `(μ, ν, u, γ) ↦ (ν, μ, -u, swap_# γ)`. -/
theorem integral_wassersteinEDist_sq_condKernel_right {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν)
    {u : E → ℝ} (hu : HasOneLipGrad u)
    (hu_opt : (∫ x, u x ∂μ) - (∫ y, u y ∂ν) = zolotarev2Dist μ ν)
    {γ : Measure (E × E)} [IsFiniteMeasure γ] (hγ : γ ∈ ovGamma u μ ν) :
    (∫ y, (TauCeti.wassersteinEDist 2 ((γ.map Prod.swap).condKernel y)
        ((γ.map fun z : E × E ↦ (z.2, ovZeta u z.1 z.2)).condKernel y)).toReal ^ 2 ∂ν =
        2 * zolotarev2Dist μ (γ.map fun z : E × E ↦ ovZeta u z.1 z.2)) ∧
      (∫ y, (TauCeti.wassersteinEDist 2 ((γ.map Prod.swap).condKernel y)
          ((γ.map fun z : E × E ↦ (z.2, ovZeta u z.1 z.2)).condKernel y)).toReal ^ 2 ∂ν =
        2 * sInf ((fun ρ : Measure E ↦ zolotarev2Dist μ ρ) ''
          {ρ : Measure E | MemLp (id : E → E) 2 ρ ∧ ConvexOrder ν ρ})) ∧
      (∫ y, (TauCeti.wassersteinEDist 2 ((γ.map Prod.swap).condKernel y)
          ((γ.map fun z : E × E ↦ (z.2, ovZeta u z.1 z.2)).condKernel y)).toReal ^ 2 ∂ν =
        (1 + convexOrderIndex ν μ) * zolotarev2Dist μ ν) := by
  have hu_neg_opt : (∫ y, (-u y) ∂ν) - (∫ x, (-u x) ∂μ) = zolotarev2Dist ν μ := by
    rw [integral_neg, integral_neg, zolotarev2Dist_comm ν μ, ← hu_opt]
    ring
  have hγ_swap : γ.map Prod.swap ∈ ovGamma (fun z : E ↦ -u z) ν μ :=
    mem_ovGamma_iff_map_swap.mp hγ
  have hleft := integral_wassersteinEDist_sq_condKernel_left hν2 hμ2 hmean.symm hu.neg hu_neg_opt
    hγ_swap
  have hmap_proj : (γ.map Prod.swap).map (fun z : E × E ↦ ovZeta (fun w ↦ -u w) z.1 z.2) =
      γ.map (fun z : E × E ↦ ovZeta u z.1 z.2) := by
    have hm1 : Measurable (fun z : E × E ↦ ovZeta (fun w ↦ -u w) z.1 z.2) :=
      (continuous_ovZeta hu.neg).measurable
    rw [Measure.map_map hm1 measurable_swap]
    congr 1
    ext z
    exact ovZeta_neg_swap u z.1 z.2
  have hmap_plan : (γ.map Prod.swap).map (fun z : E × E ↦ (z.1, ovZeta (fun w ↦ -u w) z.1 z.2)) =
      γ.map (fun z : E × E ↦ (z.2, ovZeta u z.1 z.2)) := by
    have hm2 : Measurable (fun z : E × E ↦ (z.1, ovZeta (fun w ↦ -u w) z.1 z.2)) :=
      measurable_fst.prodMk (continuous_ovZeta hu.neg).measurable
    rw [Measure.map_map hm2 measurable_swap]
    congr 1
    funext z
    exact Prod.ext rfl (ovZeta_neg_swap u z.1 z.2)
  have hcond_eq :
      ((γ.map Prod.swap).map fun z : E × E ↦ (z.1, ovZeta (fun w ↦ -u w) z.1 z.2)).condKernel =
        (γ.map fun z : E × E ↦ (z.2, ovZeta u z.1 z.2)).condKernel := by
    congr 1
  rw [hmap_proj] at hleft
  simp_rw [hcond_eq] at hleft
  refine ⟨hleft.1, hleft.2.1, ?_⟩
  rw [hleft.2.2, convexOrderIndex_swap μ ν, zolotarev2Dist_comm ν μ]
  ring

/-- **Mean conditional Wasserstein-2 discrepancy formula for $Z_2(\mu, \nu)$**: for any optimal
`HasOneLipGrad` potential `u` and
any `γ ∈ ovGamma u μ ν`,
$$Z_2(\mu, \nu) = \int_X \frac{1}{2} W_2^2(\gamma_x, \gamma^1_x)\,\mu(\mathrm{d}x) +
\int_Y \frac{1}{2} W_2^2(\gamma_y, \gamma^2_y)\,\nu(\mathrm{d}y).$$ -/
theorem zolotarev2Dist_eq_half_sum_integral_wassersteinEDist_sq {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν)
    {u : E → ℝ} (hu : HasOneLipGrad u)
    (hu_opt : (∫ x, u x ∂μ) - (∫ y, u y ∂ν) = zolotarev2Dist μ ν)
    {γ : Measure (E × E)} [IsFiniteMeasure γ] (hγ : γ ∈ ovGamma u μ ν) :
    zolotarev2Dist μ ν =
      (∫ x, (TauCeti.wassersteinEDist 2 (γ.condKernel x)
          ((γ.map fun z : E × E ↦ (z.1, ovZeta u z.1 z.2)).condKernel x)).toReal ^ 2 / 2
        ∂μ) +
        (∫ y, (TauCeti.wassersteinEDist 2 ((γ.map Prod.swap).condKernel y)
          ((γ.map fun z : E × E ↦ (z.2, ovZeta u z.1 z.2)).condKernel y)).toReal ^ 2 / 2
          ∂ν) := by
  have hl := (integral_wassersteinEDist_sq_condKernel_left hμ2 hν2 hmean hu hu_opt hγ).1
  have hr := (integral_wassersteinEDist_sq_condKernel_right hμ2 hν2 hmean hu hu_opt hγ).1
  have hproj_l := (map_ovZeta_mem_zolotarevProj_of_mem_ovGamma hμ2 hν2 hmean hu hu_opt hγ).1
  have hmin_dom : (γ.map fun z : E × E ↦ ovZeta u z.1 z.2) ∈ minQuadCommonDominants μ ν := by
    rwa [← zolotarevProj_eq_minQuadCommonDominants hμ2 hν2 hmean]
  have htri := zolotarev2Dist_eq_add_of_mem_minQuadCommonDominants hμ2 hν2 hmean hmin_dom
  rw [integral_div, integral_div, hl, hr, zolotarev2Dist_comm ν]
  linarith

end KernelDiscrepancy

end Papers.arxiv_2510_27451
