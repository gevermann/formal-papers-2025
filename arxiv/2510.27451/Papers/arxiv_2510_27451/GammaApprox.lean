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
public import TauCeti.Topology.Semicontinuity.GammaConvergence

import PaperLib.MeasureTheory.OptimalTransport.MomentConvergence
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.OptimalTransport.Compactness

/-!
# $\Gamma$-Approximation Setup, Well-Posedness, Equicoerciveness, and $\Gamma$-$\liminf$

This module formalizes the setup, well-posedness, uniform upper bounds, equicoerciveness /
subsequential compactness of minimizers, and the $\Gamma$-$\liminf$ inequality for the
bi-martingale approximation $(\mathrm{M^2OT}_n)$ of martingale optimal transport
(`thm:approx_MOT_intro`, `cor:approx_MOT`, Section 6.1 `F_n` and `F`, and Section 6.2) in
Karol Bołbotowski, *"Bi-martingale optimal transport and its applications"*
(`arXiv:2510.27451v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_27451.HasGammaCostGrowth`: sub-quadratic $p$-growth and lower bound
  `\eqref{eq:quad_bound_cost}` on continuous costs $c : E \times E \to \mathbb{R}$.
* `Papers.arxiv_2510_27451.approxPenaltyCost`, `Papers.arxiv_2510_27451.isFeasiblePair`,
  `Papers.arxiv_2510_27451.m2otApproxFunctional`,
  `Papers.arxiv_2510_27451.m2otLimitFunctional`: penalized cost, feasibility predicate,
  approximate functional $F_n$, and limit functional $F$ supported on `\ov{\Gamma Q}(\mu, \nu)`.
* `Papers.arxiv_2510_27451.isAdmissibleCostOn_approxPenaltyCost`,
  `Papers.arxiv_2510_27451.exists_isMinOn_m2otApproxFunctional`,
  `Papers.arxiv_2510_27451.m2otApproxFunctional_le_of_isMinOn`: `(H1)`--`(H3)` admissibility,
  existence of minimizers for $(\mathrm{M^2OT}_n)$, and uniform upper bounds.
* `Papers.arxiv_2510_27451.tendsto_minDomQuadCost_of_tendsto_zolotarev2Dist`,
  `Papers.arxiv_2510_27451.equicoercive_m2otApproxFunctional`: stability of $\mathcal{C}$
  under $Z_2$-convergence and `TauCeti.Equicoercive` for `m2otApproxFunctional`.
* `Papers.arxiv_2510_27451.m2otLimitFunctional_le_liminf`,
  `Papers.arxiv_2510_27451.exists_subseq_tendsto_of_minimizers`: the $\Gamma$-$\liminf$
  inequality and subsequential weak convergence of minimizers into `\ov{\Gamma Q}(\mu, \nu)`.

## Source correspondence

* Section `\label{sec:intro}` (`\eqref{eq:quad_bound_cost}`, `thm:approx_MOT_intro`).
* Sections `\label{sec:MOT}` (Section 6.1 `F_n`, `F`, `thm:Gamma`, `cor:approx_MOT`) and
  `\label{ssec:liminf}` (Section 6.2 compactness of minimizers and $\liminf$ inequality).

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2510_27451

/-! ### Cost growth `\eqref{eq:quad_bound_cost}` and $\Gamma$-approximation functionals -/

section CostGrowth

variable {E : Type*} [NormedAddCommGroup E]

/-- Sub-quadratic $p$-growth and lower bound for the
$\Gamma$-approximation of $(\mathrm{MOT})$: $0 \le p < 2$, $D_1, D_2 > 0$, and
$-D_1 \le c(x, y) \le D_2(1 + \|x\|^p + \|y\|^p)$ everywhere on $E \times E$. -/
@[expose] def HasGammaCostGrowth (c : E × E → ℝ) (p D₁ D₂ : ℝ) : Prop :=
  0 ≤ p ∧ p < 2 ∧ 0 < D₁ ∧ 0 < D₂ ∧
    ∀ x y : E, -D₁ ≤ c (x, y) ∧ c (x, y) ≤ D₂ * (1 + ‖x‖ ^ p + ‖y‖ ^ p)

/-- Definitional unfolding of `HasGammaCostGrowth`. -/
lemma hasGammaCostGrowth_def (c : E × E → ℝ) (p D₁ D₂ : ℝ) :
    HasGammaCostGrowth c p D₁ D₂ ↔
      0 ≤ p ∧ p < 2 ∧ 0 < D₁ ∧ 0 < D₂ ∧
        ∀ x y : E, -D₁ ≤ c (x, y) ∧ c (x, y) ≤ D₂ * (1 + ‖x‖ ^ p + ‖y‖ ^ p) :=
  Iff.rfl

/-- Elementary quadratic domination `‖x‖ ^ p ≤ 1 + ‖x‖ ^ 2` for `0 ≤ p ≤ 2`. -/
lemma norm_rpow_le_one_add_sq {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 2) (x : E) :
    ‖x‖ ^ p ≤ 1 + ‖x‖ ^ 2 := by
  rcases le_total ‖x‖ 1 with hx | hx
  · exact le_add_of_le_of_nonneg (Real.rpow_le_one (norm_nonneg x) hx hp0) (sq_nonneg _)
  · calc ‖x‖ ^ p ≤ ‖x‖ ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hp2
      _ = ‖x‖ ^ 2 := Real.rpow_two ‖x‖
      _ ≤ 1 + ‖x‖ ^ 2 := le_add_of_nonneg_left zero_le_one

/-- For a continuous cost satisfying `HasGammaCostGrowth c p D₁ D₂`, `c` is integrable under every
coupling `γ` of second-moment probability measures `μ, ν` and satisfies the moment upper bound
`∫ z, c z ∂γ ≤ D₂ * (1 + ∫ x, ‖x‖ ^ p ∂μ + ∫ y, ‖y‖ ^ p ∂ν)`. -/
theorem integrable_cost_of_isCoupling [MeasurableSpace E] [SecondCountableTopology E]
    [OpensMeasurableSpace E] {c : E × E → ℝ} {p D₁ D₂ : ℝ} (hc_cont : Continuous c)
    (hc_growth : HasGammaCostGrowth c p D₁ D₂) {μ ν : Measure E} {γ : Measure (E × E)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hcoup : TauCeti.IsCoupling γ μ ν) :
    Integrable (fun z : E × E ↦ c z) γ ∧
      ∫ z : E × E, c z ∂γ ≤ D₂ * (1 + ∫ x, ‖x‖ ^ p ∂μ + ∫ y, ‖y‖ ^ p ∂ν) := by
  have := hcoup.isProbabilityMeasure
  rcases hc_growth with ⟨hp0, hp2, hD₁, hD₂, hbd⟩
  have hxp_μ : Integrable (fun x : E ↦ ‖x‖ ^ p) μ :=
    integrable_norm_rpow_of_memLp_two hμ2 hp0 hp2.le
  have hyp_ν : Integrable (fun y : E ↦ ‖y‖ ^ p) ν :=
    integrable_norm_rpow_of_memLp_two hν2 hp0 hp2.le
  have hxp_γ : Integrable (fun z : E × E ↦ ‖z.1‖ ^ p) γ :=
    (integrable_map_measure (continuous_norm.measurable.pow_const p).aestronglyMeasurable
      measurable_fst.aemeasurable).mp (by rwa [← Measure.fst, hcoup.fst_eq])
  have hyp_γ : Integrable (fun z : E × E ↦ ‖z.2‖ ^ p) γ :=
    (integrable_map_measure (continuous_norm.measurable.pow_const p).aestronglyMeasurable
      measurable_snd.aemeasurable).mp (by rwa [← Measure.snd, hcoup.snd_eq])
  have h1p_γ : Integrable (fun z : E × E ↦ 1 + ‖z.1‖ ^ p) γ :=
    ((integrable_const (1 : ℝ)).add hxp_γ).congr (ae_of_all γ fun _ ↦ rfl)
  have hrhs_int : Integrable (fun z : E × E ↦ D₂ * (1 + ‖z.1‖ ^ p + ‖z.2‖ ^ p)) γ :=
    (h1p_γ.add hyp_γ).const_mul D₂
  have hc_int : Integrable (fun z : E × E ↦ c z) γ := by
    refine ((integrable_const D₁).add hrhs_int).mono' hc_cont.aestronglyMeasurable
      (ae_of_all γ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    simp only [Pi.add_apply]
    have hzp := hbd z.1 z.2
    have hrhs_nn : 0 ≤ D₂ * (1 + ‖z.1‖ ^ p + ‖z.2‖ ^ p) := by
      have := Real.rpow_nonneg (norm_nonneg z.1) p
      have := Real.rpow_nonneg (norm_nonneg z.2) p
      positivity
    exact ⟨by linarith, by linarith⟩
  refine ⟨hc_int, ?_⟩
  have hmono := integral_mono hc_int hrhs_int fun z ↦ (hbd z.1 z.2).2
  have hx_eq : ∫ z : E × E, ‖z.1‖ ^ p ∂γ = ∫ x, ‖x‖ ^ p ∂μ := by
    rw [← hcoup.fst_eq, Measure.fst]
    exact (integral_map measurable_fst.aemeasurable
      (continuous_norm.measurable.pow_const p).aestronglyMeasurable).symm
  have hy_eq : ∫ z : E × E, ‖z.2‖ ^ p ∂γ = ∫ y, ‖y‖ ^ p ∂ν := by
    rw [← hcoup.snd_eq, Measure.snd]
    exact (integral_map measurable_snd.aemeasurable
      (continuous_norm.measurable.pow_const p).aestronglyMeasurable).symm
  calc ∫ z : E × E, c z ∂γ
      ≤ ∫ z : E × E, D₂ * (1 + ‖z.1‖ ^ p + ‖z.2‖ ^ p) ∂γ := hmono
    _ = D₂ * ∫ z : E × E, (1 + ‖z.1‖ ^ p + ‖z.2‖ ^ p) ∂γ := integral_const_mul _ _
    _ = D₂ * ((∫ z : E × E, (1 + ‖z.1‖ ^ p) ∂γ) + ∫ z : E × E, ‖z.2‖ ^ p ∂γ) := by
        rw [integral_add h1p_γ hyp_γ]
    _ = D₂ * (1 + ∫ x, ‖x‖ ^ p ∂μ + ∫ y, ‖y‖ ^ p ∂ν) := by
        rw [integral_add (integrable_const (1 : ℝ)) hxp_γ, integral_const, probReal_univ,
          one_smul, hx_eq, hy_eq]

/-- Elementary AM-GM bound `‖v‖ ≤ lam⁻¹ * ‖v‖ ^ 2 + lam` for any `lam > 0`. -/
private lemma norm_le_inv_mul_sq_add {lam : ℝ} (hlam : 0 < lam) (v : E) :
    ‖v‖ ≤ lam⁻¹ * ‖v‖ ^ 2 + lam := by
  rcases le_total ‖v‖ lam with hle | hle
  · exact le_add_of_nonneg_of_le (by positivity) hle
  · have h1 : ‖v‖ ≤ lam⁻¹ * ‖v‖ ^ 2 := by
      calc ‖v‖ = lam⁻¹ * (lam * ‖v‖) := by field_simp [hlam.ne']
        _ ≤ lam⁻¹ * (‖v‖ * ‖v‖) := by gcongr
        _ = lam⁻¹ * ‖v‖ ^ 2 := by rw [sq]
    exact le_add_of_le_of_nonneg h1 hlam.le

end CostGrowth

section PenaltyCostDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- Penalized three-point integrand for $(\mathrm{M^2OT}_n)$:
$(x, y, z) \mapsto c(x, y) + \frac{1}{2\varepsilon}(\|z\|^2 - C)$ in `EReal`. -/
@[expose] noncomputable def approxPenaltyCost (c : E × E → ℝ) (ε C : ℝ)
    (q : E × E × E) : EReal :=
  ((c (q.1, q.2.1) + (‖q.2.2‖ ^ 2 - C) / (2 * ε) : ℝ) : EReal)

/-- Pointwise evaluation of `approxPenaltyCost`. -/
@[simp, grind =] lemma approxPenaltyCost_apply (c : E × E → ℝ) (ε C : ℝ)
    (q : E × E × E) :
    approxPenaltyCost c ε C q =
      ((c (q.1, q.2.1) + (‖q.2.2‖ ^ 2 - C) / (2 * ε) : ℝ) : EReal) :=
  rfl

variable [NormedSpace ℝ E] [MeasurableSpace E]

/-- Feasibility predicate in `BimartingaleMeasurePair E` for `bimartingalePairs μ ν`. -/
@[expose] def isFeasiblePair (μ ν : Measure E) (p : BimartingaleMeasurePair E) : Prop :=
  ∃ γ : FiniteMeasure (E × E),
    p.gamma = (γ : Measure (E × E)).toSignedMeasure ∧
      ((γ : Measure (E × E)), p.q) ∈ bimartingalePairs μ ν

/-- Definitional unfolding of `isFeasiblePair`. -/
lemma isFeasiblePair_def (μ ν : Measure E) (p : BimartingaleMeasurePair E) :
    isFeasiblePair μ ν p ↔
      ∃ γ : FiniteMeasure (E × E),
        p.gamma = (γ : Measure (E × E)).toSignedMeasure ∧
          ((γ : Measure (E × E)), p.q) ∈ bimartingalePairs μ ν :=
  Iff.rfl

end PenaltyCostDefs

section FunctionalDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Unconstrained penalized bi-martingale functional $F_n$ on
`BimartingaleMeasurePair E`. -/
@[expose] noncomputable def m2otApproxFunctional (c : E × E → ℝ) (μ ν : Measure E)
    (ε : ℝ) (p : BimartingaleMeasurePair E) : EReal :=
  let := Classical.propDecidable
  if isFeasiblePair μ ν p then
    m2otFunctional Set.univ Set.univ (approxPenaltyCost c ε (minDomQuadCost μ ν)) p
  else
    ⊤

/-- Definitional unfolding of `m2otApproxFunctional`. -/
lemma m2otApproxFunctional_def (c : E × E → ℝ) (μ ν : Measure E) (ε : ℝ)
    (p : BimartingaleMeasurePair E) :
    m2otApproxFunctional c μ ν ε p =
      let := Classical.propDecidable
      if isFeasiblePair μ ν p then
        m2otFunctional Set.univ Set.univ (approxPenaltyCost c ε (minDomQuadCost μ ν)) p
      else
        ⊤ := by
  unfold m2otApproxFunctional; rfl

/-- Limiting bi-martingale functional $F$ on `BimartingaleMeasurePair E`,
restricted to `optBimartingalePairs μ ν`. -/
@[expose] noncomputable def m2otLimitFunctional (c : E × E → ℝ) (μ ν : Measure E)
    (p : BimartingaleMeasurePair E) : EReal :=
  let := Classical.propDecidable
  if ∃ γ : FiniteMeasure (E × E),
      p.gamma = (γ : Measure (E × E)).toSignedMeasure ∧
        ((γ : Measure (E × E)), p.q) ∈ optBimartingalePairs μ ν then
    m2otFunctional Set.univ Set.univ (fun q : E × E × E ↦ ((c (q.1, q.2.1) : ℝ) : EReal)) p
  else
    ⊤

/-- Definitional unfolding of `m2otLimitFunctional`. -/
lemma m2otLimitFunctional_def (c : E × E → ℝ) (μ ν : Measure E)
    (p : BimartingaleMeasurePair E) :
    m2otLimitFunctional c μ ν p =
      let := Classical.propDecidable
      if ∃ γ : FiniteMeasure (E × E),
          p.gamma = (γ : Measure (E × E)).toSignedMeasure ∧
            ((γ : Measure (E × E)), p.q) ∈ optBimartingalePairs μ ν then
        m2otFunctional Set.univ Set.univ (fun q : E × E × E ↦ ((c (q.1, q.2.1) : ℝ) : EReal)) p
      else
        ⊤ := by
  unfold m2otLimitFunctional; rfl

end FunctionalDefs

section FunctionalEval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
/-- Outside feasible bi-martingale pairs, `m2otApproxFunctional` takes the value `⊤`. -/
lemma m2otApproxFunctional_eq_top_of_not_isFeasiblePair (c : E × E → ℝ)
    {μ ν : Measure E} (ε : ℝ) {p : BimartingaleMeasurePair E}
    (hnot : ¬ isFeasiblePair μ ν p) :
    m2otApproxFunctional c μ ν ε p = ⊤ := by
  rw [m2otApproxFunctional_def, ite_eq_right fun h ↦ hnot h]

omit [BorelSpace E] in
/-- Evaluation of `m2otApproxFunctional` on a feasible pair via `m2otPairCost`. -/
lemma m2otApproxFunctional_eq_m2otPairCost (c : E × E → ℝ) {μ ν : Measure E} (ε : ℝ)
    {p : BimartingaleMeasurePair E} {γ : FiniteMeasure (E × E)}
    (hγ : p.gamma = (γ : Measure (E × E)).toSignedMeasure)
    (hmem : ((γ : Measure (E × E)), p.q) ∈ bimartingalePairs μ ν) :
    m2otApproxFunctional c μ ν ε p =
      m2otPairCost (approxPenaltyCost c ε (minDomQuadCost μ ν))
        ((γ : Measure (E × E)), p.q) := by
  have hfeas : isFeasiblePair μ ν p := ⟨γ, hγ, hmem⟩
  simp only [m2otApproxFunctional_def, hfeas, ↓reduceIte]
  have hp_eq : p = ⟨(γ : Measure (E × E)).toSignedMeasure, p.q⟩ :=
    BimartingaleMeasurePair.ext hγ rfl
  rw [hp_eq, m2otPairCost_def]
  exact m2otFunctional_eq_erealIntegral (X := Set.univ) (Y := Set.univ) (by simp)
    (mem_bimartingalePairs_iff.mp hmem).2.2

/-- Exact finite-valued evaluation of `m2otPairCost (approxPenaltyCost c ε C)` when
`vecRnDeriv q γ ∈ L²(γ)`. -/
lemma m2otPairCost_approxPenaltyCost_eq_of_memLp {c : E × E → ℝ} {r D₁ D₂ : ℝ}
    (hc_cont : Continuous c) (hc_growth : HasGammaCostGrowth c r D₁ D₂)
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (ε C : ℝ) {γ : Measure (E × E)} {q : VectorMeasure (E × E) E}
    (hmem : (γ, q) ∈ bimartingalePairs μ ν) (hζ2 : MemLp (vecRnDeriv q γ) 2 γ) :
    m2otPairCost (approxPenaltyCost c ε C) (γ, q) =
      ((∫ z : E × E, c z ∂γ +
        ((∫ z : E × E, ‖vecRnDeriv q γ z‖ ^ 2 ∂γ) - C) / (2 * ε) : ℝ) : EReal) := by
  have hcoup : TauCeti.IsCoupling γ μ ν := (mem_bimartingalePairs_iff.mp hmem).1
  have := hcoup.isProbabilityMeasure
  have hc_int : Integrable (fun z : E × E ↦ c z) γ :=
    (integrable_cost_of_isCoupling hc_cont hc_growth hμ2 hν2 hcoup).1
  have hζ_sq : Integrable (fun z : E × E ↦ ‖vecRnDeriv q γ z‖ ^ 2) γ :=
    hζ2.integrable_norm_pow two_ne_zero
  have hpen_int : Integrable (fun z : E × E ↦ (‖vecRnDeriv q γ z‖ ^ 2 - C) / (2 * ε)) γ :=
    (hζ_sq.sub (integrable_const C)).div_const (2 * ε)
  have hsum_int : Integrable
      (fun z : E × E ↦ c z + (‖vecRnDeriv q γ z‖ ^ 2 - C) / (2 * ε)) γ :=
    hc_int.add hpen_int
  rw [m2otPairCost_def]
  simp only [approxPenaltyCost_apply]
  rw [erealIntegral_coe_of_integrable hsum_int, integral_add hc_int hpen_int, integral_div,
    integral_sub hζ_sq (integrable_const C), integral_const, probReal_univ, one_smul]

/-- When `vecRnDeriv q γ ∉ L²(γ)` and `0 < ε`, `m2otPairCost (approxPenaltyCost c ε C)` equals
`⊤`. -/
lemma m2otPairCost_approxPenaltyCost_eq_top_of_not_memLp {c : E × E → ℝ} {r D₁ D₂ : ℝ}
    (hc_cont : Continuous c) (hc_growth : HasGammaCostGrowth c r D₁ D₂)
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    {ε : ℝ} (hε : 0 < ε) (C : ℝ) {γ : Measure (E × E)} {q : VectorMeasure (E × E) E}
    (hmem : (γ, q) ∈ bimartingalePairs μ ν) (hnot : ¬ MemLp (vecRnDeriv q γ) 2 γ) :
    m2otPairCost (approxPenaltyCost c ε C) (γ, q) = ⊤ := by
  have hcoup : TauCeti.IsCoupling γ μ ν := (mem_bimartingalePairs_iff.mp hmem).1
  have := hcoup.isProbabilityMeasure
  have hc_int : Integrable (fun z : E × E ↦ c z) γ :=
    (integrable_cost_of_isCoupling hc_cont hc_growth hμ2 hν2 hcoup).1
  let ζ := vecRnDeriv q γ
  have hζ_meas : Measurable ζ := measurable_vecRnDeriv q γ
  have hn_sq : ¬ Integrable (fun z : E × E ↦ ‖ζ z‖ ^ 2) γ := fun h ↦
    hnot ((memLp_two_iff_integrable_sq_norm hζ_meas.aestronglyMeasurable).mpr h)
  have hC₀_le : ∀ z : E × E, (-D₁ - C / (2 * ε) : ℝ) ≤
      c z + (‖ζ z‖ ^ 2 - C) / (2 * ε) := fun z ↦ by
    have hcz := (hc_growth.2.2.2.2 z.1 z.2).1
    have hsq_nn : 0 ≤ ‖ζ z‖ ^ 2 / (2 * ε) := by positivity
    nlinarith [show (‖ζ z‖ ^ 2 - C) / (2 * ε) = ‖ζ z‖ ^ 2 / (2 * ε) - C / (2 * ε) by ring]
  let g : E × E → ℝ := fun z ↦ (c z + (‖ζ z‖ ^ 2 - C) / (2 * ε)) - (-D₁ - C / (2 * ε))
  have hg_meas : Measurable g := (hc_cont.measurable.add
    (((hζ_meas.norm.pow_const 2).sub measurable_const).div_const (2 * ε))).sub measurable_const
  have hg_nn : ∀ z : E × E, 0 ≤ g z := fun z ↦ sub_nonneg.mpr (hC₀_le z)
  have hg_nint : ¬ Integrable g γ := fun hg ↦ hn_sq <| by
    have hadd : Integrable (fun z : E × E ↦ g z + (-D₁ - C / (2 * ε))) γ :=
      hg.add (integrable_const _)
    have hsum : Integrable (fun z : E × E ↦ c z + (‖ζ z‖ ^ 2 - C) / (2 * ε)) γ := by
      simpa only [g, sub_add_cancel] using hadd
    have hpen : Integrable (fun z : E × E ↦ (‖ζ z‖ ^ 2 - C) / (2 * ε)) γ :=
      (hsum.sub hc_int).congr
        (ae_of_all γ fun z ↦ by simp only [Pi.sub_apply, add_sub_cancel_left])
    have hmul : Integrable (fun z : E × E ↦ (‖ζ z‖ ^ 2 - C) / (2 * ε) * (2 * ε) + C) γ :=
      (hpen.mul_const (2 * ε)).add (integrable_const C)
    refine hmul.congr (ae_of_all γ fun z ↦ ?_)
    dsimp only; rw [div_mul_cancel₀ _ (by positivity), sub_add_cancel]
  have hshift := erealIntegral_eq_add_lintegral_sub_const
    (μ := γ) (f := fun z : E × E ↦ approxPenaltyCost c ε C (z.1, z.2, ζ z))
    ((hc_cont.measurable.add (((hζ_meas.norm.pow_const 2).sub measurable_const).div_const
      (2 * ε))).coe_real_ereal.aemeasurable)
    (fun z ↦ EReal.coe_le_coe_iff.mpr (hC₀_le z))
  have hlint_top : ∫⁻ z : E × E,
      (approxPenaltyCost c ε C (z.1, z.2, ζ z) -
        ((-D₁ - C / (2 * ε) : ℝ) : EReal)).toENNReal ∂γ = ⊤ := by
    by_contra hne
    apply hg_nint
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine (lt_top_iff_ne_top.mpr hne).trans_eq' (lintegral_congr fun z ↦ ?_)
    rw [approxPenaltyCost_apply, ← EReal.coe_sub, EReal.real_coe_toENNReal,
      Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nn z)]
  rw [m2otPairCost_def]
  change erealIntegral γ (fun z ↦ approxPenaltyCost c ε C (z.1, z.2, ζ z)) = ⊤
  rw [hshift, hlint_top, EReal.coe_ennreal_top, EReal.coe_add_top]

/-- On `optBimartingalePairs μ ν`, the penalty term in `m2otApproxFunctional` vanishes and
the objective reduces to the pure cost integral `∫ z, c z ∂γ`. -/
theorem m2otApproxFunctional_eq_of_opt {c : E × E → ℝ} {r D₁ D₂ : ℝ}
    (hc_cont : Continuous c) (hc_growth : HasGammaCostGrowth c r D₁ D₂)
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) (ε : ℝ)
    {p : BimartingaleMeasurePair E} {γ : FiniteMeasure (E × E)}
    (hγ : p.gamma = (γ : Measure (E × E)).toSignedMeasure)
    (hopt : ((γ : Measure (E × E)), p.q) ∈ optBimartingalePairs μ ν) :
    m2otApproxFunctional c μ ν ε p = ((∫ z : E × E, c z ∂(γ : Measure (E × E)) : ℝ) : EReal) := by
  have hmem : ((γ : Measure (E × E)), p.q) ∈ bimartingalePairs μ ν :=
    (mem_optBimartingalePairs_iff.mp hopt).1
  obtain ⟨hζ2, hC_int, _⟩ :=
    memLp_and_integrals_of_mem_optBimartingalePairs hμ2 hν2 hmean hopt
  rw [m2otApproxFunctional_eq_m2otPairCost c ε hγ hmem,
    m2otPairCost_approxPenaltyCost_eq_of_memLp hc_cont hc_growth hμ2 hν2 ε _ hmem hζ2, hC_int,
    sub_self, zero_div, add_zero]

/-- Uniform growth upper bound for `m2otApproxFunctional` evaluated on any pair in
`optBimartingalePairs μ ν`. -/
theorem m2otApproxFunctional_le_of_opt {c : E × E → ℝ} {r D₁ D₂ : ℝ}
    (hc_cont : Continuous c) (hc_growth : HasGammaCostGrowth c r D₁ D₂)
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) (ε : ℝ)
    {p : BimartingaleMeasurePair E} {γ : FiniteMeasure (E × E)}
    (hγ : p.gamma = (γ : Measure (E × E)).toSignedMeasure)
    (hopt : ((γ : Measure (E × E)), p.q) ∈ optBimartingalePairs μ ν) :
    m2otApproxFunctional c μ ν ε p ≤
      ((D₂ * (1 + ∫ x, ‖x‖ ^ r ∂μ + ∫ y, ‖y‖ ^ r ∂ν) : ℝ) : EReal) := by
  have hcoup : TauCeti.IsCoupling (γ : Measure (E × E)) μ ν :=
    (mem_bimartingalePairs_iff.mp (mem_optBimartingalePairs_iff.mp hopt).1).1
  rw [m2otApproxFunctional_eq_of_opt hc_cont hc_growth hμ2 hν2 hmean ε hγ hopt,
    EReal.coe_le_coe_iff]
  exact (integrable_cost_of_isCoupling hc_cont hc_growth hμ2 hν2 hcoup).2

omit [BorelSpace E] in
/-- Outside `optBimartingalePairs μ ν`, `m2otLimitFunctional` takes the value `⊤`. -/
lemma m2otLimitFunctional_eq_top_of_not_opt (c : E × E → ℝ) {μ ν : Measure E}
    {p : BimartingaleMeasurePair E}
    (hnot : ¬ ∃ γ : FiniteMeasure (E × E),
      p.gamma = (γ : Measure (E × E)).toSignedMeasure ∧
        ((γ : Measure (E × E)), p.q) ∈ optBimartingalePairs μ ν) :
    m2otLimitFunctional c μ ν p = ⊤ := by
  rw [m2otLimitFunctional_def, ite_eq_right fun h ↦ hnot h]

/-- Evaluation of `m2otLimitFunctional` on a quadratic-optimal pair `(γ, p.q)` in
`optBimartingalePairs μ ν`. -/
theorem m2otLimitFunctional_eq_integral {c : E × E → ℝ} {r D₁ D₂ : ℝ}
    (hc_cont : Continuous c) (hc_growth : HasGammaCostGrowth c r D₁ D₂)
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    {p : BimartingaleMeasurePair E} {γ : FiniteMeasure (E × E)}
    (hγ : p.gamma = (γ : Measure (E × E)).toSignedMeasure)
    (hopt : ((γ : Measure (E × E)), p.q) ∈ optBimartingalePairs μ ν) :
    m2otLimitFunctional c μ ν p = ((∫ z : E × E, c z ∂(γ : Measure (E × E)) : ℝ) : EReal) := by
  have hcond : ∃ γ' : FiniteMeasure (E × E),
      p.gamma = (γ' : Measure (E × E)).toSignedMeasure ∧
        ((γ' : Measure (E × E)), p.q) ∈ optBimartingalePairs μ ν := ⟨γ, hγ, hopt⟩
  simp only [m2otLimitFunctional_def, hcond, ↓reduceIte]
  have hmem := (mem_optBimartingalePairs_iff.mp hopt).1
  have hmem' := mem_bimartingalePairs_iff.mp hmem
  have hc_int : Integrable (fun z : E × E ↦ c z) (γ : Measure (E × E)) :=
    (integrable_cost_of_isCoupling hc_cont hc_growth hμ2 hν2 hmem'.1).1
  have hp_eq : p = ⟨(γ : Measure (E × E)).toSignedMeasure, p.q⟩ :=
    BimartingaleMeasurePair.ext hγ rfl
  rw [hp_eq, m2otFunctional_eq_erealIntegral (X := Set.univ) (Y := Set.univ) (by simp) hmem'.2.2]
  exact erealIntegral_coe_of_integrable hc_int

end FunctionalEval

/-! ### Admissibility and existence for $(\mathrm{M^2OT}_n)$ (`thm:approx_MOT_intro`) -/

section AdmissibilityAndExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convexity of `z ↦ ‖z‖ ^ 2` on any real normed vector space. -/
private lemma norm_sq_convex_comb {z₁ z₂ : E} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    ‖a • z₁ + b • z₂‖ ^ 2 ≤ a * ‖z₁‖ ^ 2 + b * ‖z₂‖ ^ 2 := by
  have htri : ‖a • z₁ + b • z₂‖ ≤ a * ‖z₁‖ + b * ‖z₂‖ :=
    (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hsq : ‖a • z₁ + b • z₂‖ ^ 2 ≤ (a * ‖z₁‖ + b * ‖z₂‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hid : a * ‖z₁‖ ^ 2 + b * ‖z₂‖ ^ 2 - (a * ‖z₁‖ + b * ‖z₂‖) ^ 2 =
      a * b * (‖z₁‖ - ‖z₂‖) ^ 2 := by
    rw [← mul_one (a * ‖z₁‖ ^ 2), ← mul_one (b * ‖z₂‖ ^ 2), ← hab]
    ring
  nlinarith [sq_nonneg (‖z₁‖ - ‖z₂‖), mul_nonneg ha hb]

/-- Admissibility `(H1)`--`(H3)` of `approxPenaltyCost c ε C` on `Set.univ ×ˢ Set.univ` whenever
`c` is continuous and bounded below and `0 < ε`. -/
theorem isAdmissibleCostOn_approxPenaltyCost {c : E × E → ℝ} {D₁ : ℝ}
    (hc_cont : Continuous c) (hc_bot : ∀ x y : E, -D₁ ≤ c (x, y))
    {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    IsAdmissibleCostOn Set.univ Set.univ (approxPenaltyCost c ε C) := by
  rw [isAdmissibleCostOn_def, hasCostH1_def, hasCostH2_def, hasCostH3_def]
  refine ⟨⟨?_, fun q ↦ EReal.coe_ne_bot _,
      ⟨-D₁ - C / (2 * ε), fun x _ y _ z ↦ ?_⟩⟩, ?_, ?_⟩
  · have hreal : Continuous fun q : (E × E) × E ↦
        c (q.1.1, q.1.2) + (‖q.2‖ ^ 2 - C) / (2 * ε) :=
      (hc_cont.comp continuous_fst).add
        (((continuous_norm.comp continuous_snd).pow 2 |>.sub continuous_const).div_const _)
    exact (continuous_coe_real_ereal.comp hreal).lowerSemicontinuous.lowerSemicontinuousOn _
  · rw [approxPenaltyCost_apply, EReal.coe_le_coe_iff]
    have hsq_nn : 0 ≤ ‖z‖ ^ 2 / (2 * ε) := by positivity
    linarith [hc_bot x y,
      show (‖z‖ ^ 2 - C) / (2 * ε) = ‖z‖ ^ 2 / (2 * ε) - C / (2 * ε) by ring]
  · rintro x _ y _ ⟨z₁, r₁⟩ hr₁ ⟨z₂, r₂⟩ hr₂ a b ha hb hab
    change approxPenaltyCost c ε C (x, y, z₁) ≤ (r₁ : EReal) at hr₁
    change approxPenaltyCost c ε C (x, y, z₂) ≤ (r₂ : EReal) at hr₂
    rw [approxPenaltyCost_apply, EReal.coe_le_coe_iff] at hr₁ hr₂
    change approxPenaltyCost c ε C (x, y, a • z₁ + b • z₂) ≤ ((a * r₁ + b * r₂ : ℝ) : EReal)
    rw [approxPenaltyCost_apply, EReal.coe_le_coe_iff]
    dsimp only at hr₁ hr₂ ⊢
    have hcv : ‖a • z₁ + b • z₂‖ ^ 2 ≤ a * ‖z₁‖ ^ 2 + b * ‖z₂‖ ^ 2 :=
      norm_sq_convex_comb ha hb hab
    have hdiv : (‖a • z₁ + b • z₂‖ ^ 2 - C) / (2 * ε) ≤
        a * ((‖z₁‖ ^ 2 - C) / (2 * ε)) + b * ((‖z₂‖ ^ 2 - C) / (2 * ε)) := by
      have hsub : ‖a • z₁ + b • z₂‖ ^ 2 - C ≤
          a * (‖z₁‖ ^ 2 - C) + b * (‖z₂‖ ^ 2 - C) := by
        have hC : a * C + b * C = C := by linear_combination C * hab
        linarith
      calc (‖a • z₁ + b • z₂‖ ^ 2 - C) / (2 * ε)
          ≤ (a * (‖z₁‖ ^ 2 - C) + b * (‖z₂‖ ^ 2 - C)) / (2 * ε) :=
            div_le_div_of_nonneg_right hsub (by positivity)
        _ = a * ((‖z₁‖ ^ 2 - C) / (2 * ε)) + b * ((‖z₂‖ ^ 2 - C) / (2 * ε)) := by ring
    have hc_eq : a * c (x, y) + b * c (x, y) = c (x, y) := by linear_combination c (x, y) * hab
    nlinarith [mul_le_mul_of_nonneg_left hr₁ ha, mul_le_mul_of_nonneg_left hr₂ hb]
  · let h : E → ℝ := fun z ↦ -D₁ + (‖z‖ ^ 2 - C) / (2 * ε)
    refine ⟨h, ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩, ?_, fun x _ y _ z ↦ ?_⟩
    · dsimp only [h]
      have hcv : ‖a • z₁ + b • z₂‖ ^ 2 ≤ a * ‖z₁‖ ^ 2 + b * ‖z₂‖ ^ 2 :=
        norm_sq_convex_comb ha hb hab
      have hC : a * C + b * C = C := by linear_combination C * hab
      have hD : a * (-D₁) + b * (-D₁) = -D₁ := by linear_combination (-D₁) * hab
      have hdiv : (‖a • z₁ + b • z₂‖ ^ 2 - C) / (2 * ε) ≤
          a * ((‖z₁‖ ^ 2 - C) / (2 * ε)) + b * ((‖z₂‖ ^ 2 - C) / (2 * ε)) := by
        calc (‖a • z₁ + b • z₂‖ ^ 2 - C) / (2 * ε)
            ≤ (a * (‖z₁‖ ^ 2 - C) + b * (‖z₂‖ ^ 2 - C)) / (2 * ε) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ = a * ((‖z₁‖ ^ 2 - C) / (2 * ε)) + b * ((‖z₂‖ ^ 2 - C) / (2 * ε)) := by ring
      simp only [smul_eq_mul]
      linarith
    · rw [isSuperlinearReal_def]
      intro M
      let R : ℝ := max 1 (2 * ε * max M 0 + 2 * ε * |D₁| + |C|)
      refine ⟨R, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun z hz ↦ ?_⟩
      have hz1 : 1 ≤ ‖z‖ := (le_max_left _ _).trans hz
      have hz2 : 2 * ε * max M 0 + 2 * ε * |D₁| + |C| ≤ ‖z‖ := (le_max_right _ _).trans hz
      have hsq : (2 * ε * max M 0) * ‖z‖ + (2 * ε * |D₁| + |C|) ≤ ‖z‖ ^ 2 := by
        have hm1 : (2 * ε * max M 0 + (2 * ε * |D₁| + |C|)) * ‖z‖ ≤ ‖z‖ * ‖z‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z)
        have hm2 : 2 * ε * |D₁| + |C| ≤ (2 * ε * |D₁| + |C|) * ‖z‖ :=
          le_mul_of_one_le_right (by positivity) hz1
        rw [sq]
        linarith
      have hM : M * ‖z‖ ≤ max M 0 * ‖z‖ :=
        mul_le_mul_of_nonneg_right (le_max_left M 0) (norm_nonneg z)
      have hreal : 2 * ε * (M * ‖z‖ + D₁) + C ≤ ‖z‖ ^ 2 := by
        nlinarith [le_abs_self D₁, le_abs_self C]
      have hdiv : M * ‖z‖ + D₁ ≤ (‖z‖ ^ 2 - C) / (2 * ε) :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mpr (by linarith)
      dsimp only [h]
      linarith
    · rw [approxPenaltyCost_apply, EReal.coe_le_coe_iff]
      exact add_le_add (hc_bot x y) le_rfl

end AdmissibilityAndExistence

section ExistenceMin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Uniform upper bound for any global minimizer of
`m2otApproxFunctional c μ ν ε`, bounded above by `D₂ * (1 + m_p(μ) + m_p(ν))` and
`D₂ * (3 + m_2(μ) + m_2(ν))`. -/
theorem m2otApproxFunctional_le_of_isMinOn {c : E × E → ℝ} {q D₁ D₂ : ℝ}
    (hc_cont : Continuous c) (hc_growth : HasGammaCostGrowth c q D₁ D₂)
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) (ε : ℝ)
    {p₀ : BimartingaleMeasurePair E}
    (hp₀_min : IsMinOn (m2otApproxFunctional c μ ν ε) Set.univ p₀) :
    m2otApproxFunctional c μ ν ε p₀ ≤
        ((D₂ * (1 + probMoment μ q + probMoment ν q) : ℝ) : EReal) ∧
      m2otApproxFunctional c μ ν ε p₀ ≤
        ((D₂ * (3 + probMoment μ 2 + probMoment ν 2) : ℝ) : EReal) := by
  obtain ⟨⟨γ_opt, q_opt⟩, hopt⟩ := nonempty_optBimartingalePairs hμ2 hν2 hmean
  have hfin : IsFiniteMeasure γ_opt :=
    (mem_bimartingalePairs_iff.mp (mem_optBimartingalePairs_iff.mp hopt).1).1.isFiniteMeasure
  let γf : FiniteMeasure (E × E) := ⟨γ_opt, hfin⟩
  let p_opt : BimartingaleMeasurePair E := ⟨γ_opt.toSignedMeasure, q_opt⟩
  have hle_opt : m2otApproxFunctional c μ ν ε p₀ ≤ m2otApproxFunctional c μ ν ε p_opt :=
    hp₀_min (mem_univ p_opt)
  have hbd1 : m2otApproxFunctional c μ ν ε p_opt ≤
      ((D₂ * (1 + probMoment μ q + probMoment ν q) : ℝ) : EReal) := by
    have hopt' : ((γf : Measure (E × E)), p_opt.q) ∈ optBimartingalePairs μ ν := hopt
    simpa only [probMoment_def] using
      m2otApproxFunctional_le_of_opt hc_cont hc_growth hμ2 hν2 hmean ε (γ := γf) rfl hopt'
  have hbd2 : D₂ * (1 + probMoment μ q + probMoment ν q) ≤
      D₂ * (3 + probMoment μ 2 + probMoment ν 2) := by
    have hm1 := probMoment_rpow_le_one_add_two hμ2 hc_growth.1 hc_growth.2.1.le
    have hm2 := probMoment_rpow_le_one_add_two hν2 hc_growth.1 hc_growth.2.1.le
    nlinarith [hc_growth.2.2.2.1.le]
  have h1 := hle_opt.trans hbd1
  exact ⟨h1, h1.trans (EReal.coe_le_coe_iff.mpr hbd2)⟩

/-- **Well-posedness of $(\mathrm{M^2OT}_n)$**: for a
continuous cost satisfying `HasGammaCostGrowth` and equal-mean $\mu, \nu \in \mathcal{P}_2(E)$
with $\varepsilon > 0$, `m2otApproxFunctional c μ ν ε` attains a finite global minimum on a
feasible pair `(γ₀, p₀.q) ∈ ΓQ(μ, ν)`. -/
theorem exists_isMinOn_m2otApproxFunctional {c : E × E → ℝ} {q D₁ D₂ : ℝ}
    (hc_cont : Continuous c) (hc_growth : HasGammaCostGrowth c q D₁ D₂)
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hmean : measureMean μ = measureMean ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p₀ : BimartingaleMeasurePair E) (γ₀ : FiniteMeasure (E × E)),
      p₀.gamma = (γ₀ : Measure (E × E)).toSignedMeasure ∧
        ((γ₀ : Measure (E × E)), p₀.q) ∈ bimartingalePairs μ ν ∧
        isFeasiblePair μ ν p₀ ∧
        m2otApproxFunctional c μ ν ε p₀ < ⊤ ∧
        IsMinOn (m2otApproxFunctional c μ ν ε) Set.univ p₀ ∧
        m2otPairCost (approxPenaltyCost c ε (minDomQuadCost μ ν))
            ((γ₀ : Measure (E × E)), p₀.q) =
          ⨅ (r : Measure (E × E) × VectorMeasure (E × E) E)
            (_ : r ∈ bimartingalePairs μ ν),
            m2otPairCost (approxPenaltyCost c ε (minDomQuadCost μ ν)) r ∧
        IsMinOn (m2otPairCost (approxPenaltyCost c ε (minDomQuadCost μ ν)))
          (bimartingalePairs μ ν) ((γ₀ : Measure (E × E)), p₀.q) := by
  have hadm := isAdmissibleCostOn_approxPenaltyCost hc_cont
    (fun x y ↦ (hc_growth.2.2.2.2 x y).1) hε (minDomQuadCost μ ν)
  obtain ⟨⟨γ_opt, q_opt⟩, hopt⟩ := nonempty_optBimartingalePairs hμ2 hν2 hmean
  have hfin_opt : IsFiniteMeasure γ_opt :=
    (mem_bimartingalePairs_iff.mp (mem_optBimartingalePairs_iff.mp hopt).1).1.isFiniteMeasure
  have hinf_lt : m2otInf Set.univ Set.univ
      (approxPenaltyCost c ε (minDomQuadCost μ ν)) μ ν < ⊤ := by
    let γf : FiniteMeasure (E × E) := ⟨γ_opt, hfin_opt⟩
    let p_opt : BimartingaleMeasurePair E := ⟨γ_opt.toSignedMeasure, q_opt⟩
    have hle := m2otInf_le_m2otPairCost isClosed_univ isClosed_univ (by simp) (by simp)
      (approxPenaltyCost c ε (minDomQuadCost μ ν)) (mem_optBimartingalePairs_iff.mp hopt).1
    have heq := (m2otApproxFunctional_eq_m2otPairCost c ε (p := p_opt) (γ := γf) rfl
      (mem_optBimartingalePairs_iff.mp hopt).1).symm.trans
      (m2otApproxFunctional_eq_of_opt hc_cont hc_growth hμ2 hν2 hmean ε
        (p := p_opt) (γ := γf) rfl hopt)
    exact hle.trans_lt (heq ▸ EReal.coe_lt_top _)
  obtain ⟨p₀, γ₀, hγ₀, hmem₀, hval₀, hmin₀⟩ := exists_isMinOn_m2otFunctional isClosed_univ
    isClosed_univ (hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hμ2.integrable one_le_two⟩)
    (hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hν2.integrable one_le_two⟩)
    (by simp) (by simp) hadm hinf_lt
  have hfeas₀ : isFeasiblePair μ ν p₀ := ⟨γ₀, hγ₀, hmem₀⟩
  have happrox_min : IsMinOn (m2otApproxFunctional c μ ν ε) Set.univ p₀ := fun r _ ↦ by
    change m2otApproxFunctional c μ ν ε p₀ ≤ m2otApproxFunctional c μ ν ε r
    by_cases hr : isFeasiblePair μ ν r
    · simp only [m2otApproxFunctional_def, hfeas₀, hr, ↓reduceIte]; exact hmin₀ hr
    · rw [m2otApproxFunctional_eq_top_of_not_isFeasiblePair c ε hr]; exact le_top
  have happrox_lt : m2otApproxFunctional c μ ν ε p₀ < ⊤ := by
    simp only [m2otApproxFunctional_def, hfeas₀, ↓reduceIte, hval₀]; exact hinf_lt
  have hcost_eq_inf : m2otPairCost (approxPenaltyCost c ε (minDomQuadCost μ ν))
      ((γ₀ : Measure (E × E)), p₀.q) =
      ⨅ (r : Measure (E × E) × VectorMeasure (E × E) E) (_ : r ∈ bimartingalePairs μ ν),
        m2otPairCost (approxPenaltyCost c ε (minDomQuadCost μ ν)) r := by
    rw [← m2otApproxFunctional_eq_m2otPairCost c ε hγ₀ hmem₀,
      show m2otApproxFunctional c μ ν ε p₀ = m2otFunctional Set.univ Set.univ
        (approxPenaltyCost c ε (minDomQuadCost μ ν)) p₀ by
          simp only [m2otApproxFunctional_def, hfeas₀, ↓reduceIte],
      hval₀, m2otInf_eq_iInf_bimartingalePairs isClosed_univ isClosed_univ (by simp) (by simp)]
  have hpair_min : IsMinOn (m2otPairCost (approxPenaltyCost c ε (minDomQuadCost μ ν)))
      (bimartingalePairs μ ν) ((γ₀ : Measure (E × E)), p₀.q) := fun r hr ↦ by
    change m2otPairCost _ ((γ₀ : Measure (E × E)), p₀.q) ≤ m2otPairCost _ r
    rw [hcost_eq_inf]; exact iInf₂_le r hr
  exact ⟨p₀, γ₀, hγ₀, hmem₀, hfeas₀, happrox_lt, happrox_min, hcost_eq_inf, hpair_min⟩

end ExistenceMin

/-! ### Stability of $\mathcal{C}(\mu_n, \nu_n)$ and equicoerciveness (Section 6.2) -/

section Equicoerciveness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Continuity of `minDomQuadCost` under `zolotarev2Dist` convergence of equal-mean marginals
in $\mathcal{P}_2^b(E)$ (`L1780-1783`). -/
theorem tendsto_minDomQuadCost_of_tendsto_zolotarev2Dist {ι : Type*} {L : Filter ι}
    {μ ν : Measure E} {μs νs : ι → Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hprob_μ : ∀ i, IsProbabilityMeasure (μs i))
    (hprob_ν : ∀ i, IsProbabilityMeasure (νs i))
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hμs2 : ∀ i, MemLp (id : E → E) 2 (μs i)) (hνs2 : ∀ i, MemLp (id : E → E) 2 (νs i))
    (hmean_μ : ∀ i, measureMean (μs i) = measureMean μ)
    (hmean_ν : ∀ i, measureMean (νs i) = measureMean ν)
    (hmean : measureMean μ = measureMean ν)
    (hZμ : Tendsto (fun i ↦ zolotarev2Dist μ (μs i)) L (𝓝 0))
    (hZν : Tendsto (fun i ↦ zolotarev2Dist ν (νs i)) L (𝓝 0)) :
    Tendsto (fun i ↦ minDomQuadCost (μs i) (νs i)) L (𝓝 (minDomQuadCost μ ν)) := by
  have hm2_μ := (tendsto_zolotarev2Dist_iff_weak_and_secondMoment hprob_μ hμ2 hμs2 hmean_μ).mp hZμ
  have hm2_ν := (tendsto_zolotarev2Dist_iff_weak_and_secondMoment hprob_ν hν2 hνs2 hmean_ν).mp hZν
  have hZ_mn : Tendsto (fun i ↦ zolotarev2Dist (μs i) (νs i)) L (𝓝 (zolotarev2Dist μ ν)) := by
    have hlo : ∀ i, zolotarev2Dist μ ν - (zolotarev2Dist μ (μs i) + zolotarev2Dist ν (νs i)) ≤
        zolotarev2Dist (μs i) (νs i) := fun i ↦ by
      have := hprob_μ i
      have := hprob_ν i
      have ht1 := zolotarev2Dist_triangle_of_measureMean_eq hμ2 (hμs2 i) hν2
        (hmean_μ i).symm ((hmean_μ i).trans hmean)
      have ht2 := zolotarev2Dist_triangle_of_measureMean_eq (hμs2 i) (hνs2 i) hν2
        ((hmean_μ i).trans (hmean.trans (hmean_ν i).symm)) (hmean_ν i)
      rw [zolotarev2Dist_comm (νs i) ν] at ht2
      linarith [ht1, ht2]
    have hhi : ∀ i, zolotarev2Dist (μs i) (νs i) ≤
        zolotarev2Dist μ ν + (zolotarev2Dist μ (μs i) + zolotarev2Dist ν (νs i)) := fun i ↦ by
      have := hprob_μ i
      have := hprob_ν i
      have ht1 := zolotarev2Dist_triangle_of_measureMean_eq (hμs2 i) hμ2 hν2
        (hmean_μ i) hmean
      have ht2 := zolotarev2Dist_triangle_of_measureMean_eq (hμs2 i) hν2 (hνs2 i)
        ((hmean_μ i).trans hmean) (hmean_ν i).symm
      rw [zolotarev2Dist_comm (μs i) μ] at ht1
      linarith [ht1, ht2]
    have hlo_lim : Tendsto
        (fun i ↦ zolotarev2Dist μ ν - (zolotarev2Dist μ (μs i) + zolotarev2Dist ν (νs i)))
        L (𝓝 (zolotarev2Dist μ ν)) := by
      simpa only [add_zero, sub_zero] using
        tendsto_const_nhds.sub (hZμ.add hZν)
    have hhi_lim : Tendsto
        (fun i ↦ zolotarev2Dist μ ν + (zolotarev2Dist μ (μs i) + zolotarev2Dist ν (νs i)))
        L (𝓝 (zolotarev2Dist μ ν)) := by
      simpa only [add_zero] using tendsto_const_nhds.add (hZμ.add hZν)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_lim hhi_lim hlo hhi
  have hC_eq : minDomQuadCost μ ν =
      zolotarev2Dist μ ν + (probMoment μ 2 + probMoment ν 2) / 2 := by
    linarith [zolotarev2Dist_eq_minDomQuadCost_sub hμ2 hν2 hmean]
  have hCi_eq : (fun i ↦ minDomQuadCost (μs i) (νs i)) =
      fun i ↦ zolotarev2Dist (μs i) (νs i) +
        (probMoment (μs i) 2 + probMoment (νs i) 2) / 2 := funext fun i ↦ by
    have := hprob_μ i
    have := hprob_ν i
    have hmean_i : measureMean (μs i) = measureMean (νs i) :=
      (hmean_μ i).trans (hmean.trans (hmean_ν i).symm)
    linarith [zolotarev2Dist_eq_minDomQuadCost_sub (hμs2 i) (hνs2 i) hmean_i]
  rw [hCi_eq, hC_eq]
  exact hZ_mn.add ((hm2_μ.2.add hm2_ν.2).div_const 2)

/-- Pointwise quadratic `L²`-derivative bound extracted from a finite sublevel of
`m2otApproxFunctional c μₙ νₙ εₙ`. -/
private lemma approx_sublevel_sq_bound_pointwise {c : E × E → ℝ} {r D₁ D₂ : ℝ}
    (hc_cont : Continuous c) (hc_growth : HasGammaCostGrowth c r D₁ D₂)
    {μₙ νₙ : Measure E} [IsProbabilityMeasure μₙ] [IsProbabilityMeasure νₙ]
    (hμ2 : MemLp (id : E → E) 2 μₙ) (hν2 : MemLp (id : E → E) 2 νₙ)
    {εₙ Mε MC t : ℝ} (hε_pos : 0 < εₙ) (hε_le : εₙ ≤ Mε)
    (hC_le : minDomQuadCost μₙ νₙ ≤ MC) {p : BimartingaleMeasurePair E}
    (hFn : m2otApproxFunctional c μₙ νₙ εₙ p ≤ (t : EReal)) :
    let γ : Measure (E × E) := p.gamma.toJordanDecomposition.posPart
    p.gamma = γ.toSignedMeasure ∧
      (γ, p.q) ∈ bimartingalePairs μₙ νₙ ∧
      IsProbabilityMeasure γ ∧
      MemLp (vecRnDeriv p.q γ) 2 γ ∧
      ∫ z : E × E, ‖vecRnDeriv p.q γ z‖ ^ 2 ∂γ ≤ max 0 (2 * Mε * max (t + D₁) 0 + MC) := by
  have hfeas : isFeasiblePair μₙ νₙ p := by
    by_contra hnot
    rw [m2otApproxFunctional_eq_top_of_not_isFeasiblePair c εₙ hnot] at hFn
    exact (EReal.coe_lt_top t).not_ge hFn
  rcases hfeas with ⟨γn, hγn, hmem_n⟩
  have hpos : p.gamma.toJordanDecomposition.posPart = (γn : Measure (E × E)) := by
    rw [hγn]
    exact toSignedMeasure_toJordanDecomposition_posPart (γn : Measure (E × E))
  have hprob_γ : IsProbabilityMeasure (γn : Measure (E × E)) :=
    (mem_bimartingalePairs_iff.mp hmem_n).1.isProbabilityMeasure
  rw [m2otApproxFunctional_eq_m2otPairCost c εₙ hγn hmem_n] at hFn
  have hζ2 : MemLp (vecRnDeriv p.q (γn : Measure (E × E))) 2 (γn : Measure (E × E)) := by
    by_contra hnot
    rw [m2otPairCost_approxPenaltyCost_eq_top_of_not_memLp hc_cont hc_growth hμ2 hν2 hε_pos
      (minDomQuadCost μₙ νₙ) hmem_n hnot] at hFn
    exact (EReal.coe_lt_top t).not_ge hFn
  rw [m2otPairCost_approxPenaltyCost_eq_of_memLp hc_cont hc_growth hμ2 hν2 εₙ
    (minDomQuadCost μₙ νₙ) hmem_n hζ2, EReal.coe_le_coe_iff] at hFn
  have hc_int := (integrable_cost_of_isCoupling hc_cont hc_growth hμ2 hν2
    (mem_bimartingalePairs_iff.mp hmem_n).1).1
  have h_bot : -D₁ ≤ ∫ z : E × E, c z ∂(γn : Measure (E × E)) := by
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_const (-D₁)) hc_int (fun z ↦ (hc_growth.2.2.2.2 z.1 z.2).1)
  have hpen_le : ((∫ z : E × E, ‖vecRnDeriv p.q (γn : Measure (E × E)) z‖ ^ 2
      ∂(γn : Measure (E × E))) - minDomQuadCost μₙ νₙ) / (2 * εₙ) ≤ t + D₁ := by linarith
  have h2ε_pos : 0 < 2 * εₙ := by positivity
  have hsq_le : ∫ z : E × E, ‖vecRnDeriv p.q (γn : Measure (E × E)) z‖ ^ 2
      ∂(γn : Measure (E × E)) ≤ 2 * εₙ * (t + D₁) + minDomQuadCost μₙ νₙ := by
    have hmul := (div_le_iff₀ h2ε_pos).mp hpen_le
    linarith
  have h_eps_mul : 2 * εₙ * (t + D₁) ≤ 2 * Mε * max (t + D₁) 0 :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) h2ε_pos.le).trans
      (mul_le_mul_of_nonneg_right (by linarith) (le_max_right _ _))
  have hB_le : 2 * εₙ * (t + D₁) + minDomQuadCost μₙ νₙ ≤
      max 0 (2 * Mε * max (t + D₁) 0 + MC) :=
    (add_le_add h_eps_mul hC_le).trans (le_max_right _ _)
  have h1 : p.gamma =
      (p.gamma.toJordanDecomposition.posPart : Measure (E × E)).toSignedMeasure := by
    ext s hs
    rw [Measure.toSignedMeasure_apply_measurable hs, hpos,
      ← Measure.toSignedMeasure_apply_measurable hs (μ := (γn : Measure (E × E))), ← hγn]
  refine ⟨h1, by rwa [hpos], by rwa [hpos], by rwa [hpos], ?_⟩
  simpa only [hpos] using hsq_le.trans hB_le

/-- Uniform total-variation mass bound and tightness for `p.q.variation` from a uniform `L²`
bound on `vecRnDeriv p.q γ` and tightness of `{γ}`. -/
private lemma variation_tight_of_sq_bound {S : Set (BimartingaleMeasurePair E)} {B : ℝ}
    (hB_nn : 0 ≤ B)
    (hprob : ∀ p ∈ S, IsProbabilityMeasure (p.gamma.toJordanDecomposition.posPart :
      Measure (E × E)))
    (hac : ∀ p ∈ S, p.q ≪ᵥ
      (p.gamma.toJordanDecomposition.posPart : Measure (E × E)).toENNRealVectorMeasure)
    (hL2 : ∀ p ∈ S, MemLp (vecRnDeriv p.q p.gamma.toJordanDecomposition.posPart) 2
      p.gamma.toJordanDecomposition.posPart)
    (hsq : ∀ p ∈ S, ∫ z : E × E,
        ‖vecRnDeriv p.q p.gamma.toJordanDecomposition.posPart z‖ ^ 2
        ∂p.gamma.toJordanDecomposition.posPart ≤ B)
    (hγ_tight : IsTightMeasureSet
      ((fun p : BimartingaleMeasurePair E ↦
        (p.gamma.toJordanDecomposition.posPart : Measure (E × E))) '' S)) :
    ∃ Cq : ℝ≥0,
      (∀ p ∈ S, p.q.variation Set.univ ≤ (Cq : ENNReal)) ∧
      IsTightMeasureSet ((fun p : BimartingaleMeasurePair E ↦ p.q.variation) '' S) := by
  let Cq : ℝ≥0 := ⟨B + 1, by positivity⟩
  have hvar_eq : ∀ p ∈ S,
      p.q.variation = (p.gamma.toJordanDecomposition.posPart : Measure (E × E)).withDensity
        (fun z ↦ ‖vecRnDeriv p.q p.gamma.toJordanDecomposition.posPart z‖ₑ) := fun p hp ↦ by
    have hq_wd := (absolutelyContinuous_iff_withDensityᵥ_vecRnDeriv_eq p.q
      p.gamma.toJordanDecomposition.posPart).mp (hac p hp)
    have hvar := Measure.variation_withDensityᵥ
      (integrable_vecRnDeriv p.q p.gamma.toJordanDecomposition.posPart)
    rwa [hq_wd] at hvar
  refine ⟨Cq, fun p hp ↦ ?_, ?_⟩
  · have := hprob p hp
    let γ : Measure (E × E) := p.gamma.toJordanDecomposition.posPart
    let ζ : E × E → E := vecRnDeriv p.q γ
    have hζ_sq : Integrable (fun z : E × E ↦ ‖ζ z‖ ^ 2) γ :=
      (hL2 p hp).integrable_norm_pow two_ne_zero
    have hpt : ∀ z : E × E, ‖ζ z‖ₑ ≤ ENNReal.ofReal (‖ζ z‖ ^ 2) + 1 := fun z ↦ by
      rw [← ofReal_norm, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add (sq_nonneg _) zero_le_one]
      exact ENNReal.ofReal_le_ofReal (by simpa using norm_le_inv_mul_sq_add zero_lt_one (ζ z))
    rw [hvar_eq p hp, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    calc ∫⁻ z : E × E, ‖ζ z‖ₑ ∂γ
        ≤ ∫⁻ z : E × E, (ENNReal.ofReal (‖ζ z‖ ^ 2) + 1) ∂γ := lintegral_mono hpt
      _ = (∫⁻ z : E × E, ENNReal.ofReal (‖ζ z‖ ^ 2) ∂γ) + 1 := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, one_mul]
      _ = ENNReal.ofReal (∫ z : E × E, ‖ζ z‖ ^ 2 ∂γ) + 1 := by
          rw [← ofReal_integral_eq_lintegral_ofReal hζ_sq (ae_of_all γ fun _ ↦ sq_nonneg _)]
      _ ≤ ENNReal.ofReal B + 1 := add_le_add (ENNReal.ofReal_le_ofReal (hsq p hp)) le_rfl
      _ = (Cq : ENNReal) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add hB_nn zero_le_one]
          exact ENNReal.ofReal_coe_nnreal (p := Cq)
  · rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    by_cases hε_top : ε = ⊤
    · subst hε_top
      exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
    let δ : ℝ := ε.toReal
    have hδ : 0 < δ := ENNReal.toReal_pos hε.ne' hε_top
    have hε_eq : ENNReal.ofReal δ = ε := ENNReal.ofReal_toReal hε_top
    let lam : ℝ := 2 * (B + 1) / δ
    have hlam : 0 < lam := by positivity
    let η : ℝ≥0∞ := ENNReal.ofReal (δ / (2 * lam))
    have hη : 0 < η := ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨K, hK_comp, hK_bd⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hγ_tight η hη
    refine ⟨K, hK_comp, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    dsimp only
    let γ : Measure (E × E) := p.gamma.toJordanDecomposition.posPart
    let ζ : E × E → E := vecRnDeriv p.q γ
    have hζ_meas : Measurable ζ := measurable_vecRnDeriv p.q γ
    have hζ_sq : Integrable (fun z : E × E ↦ ‖ζ z‖ ^ 2) γ :=
      (hL2 p hp).integrable_norm_pow two_ne_zero
    have hpt : ∀ z : E × E,
        ‖ζ z‖ₑ ≤ ENNReal.ofReal lam⁻¹ * ENNReal.ofReal (‖ζ z‖ ^ 2) + ENNReal.ofReal lam :=
      fun z ↦ by
        rw [← ofReal_norm, ← ENNReal.ofReal_mul (inv_nonneg.mpr hlam.le),
          ← ENNReal.ofReal_add (by positivity) hlam.le]
        exact ENNReal.ofReal_le_ofReal (norm_le_inv_mul_sq_add hlam (ζ z))
    have hγK : γ Kᶜ ≤ η := hK_bd γ ⟨p, hp, rfl⟩
    have hterm1 : ENNReal.ofReal lam⁻¹ * ∫⁻ z in Kᶜ, ENNReal.ofReal (‖ζ z‖ ^ 2) ∂γ ≤
        ENNReal.ofReal (δ / 2) := by
      calc ENNReal.ofReal lam⁻¹ * ∫⁻ z in Kᶜ, ENNReal.ofReal (‖ζ z‖ ^ 2) ∂γ
          ≤ ENNReal.ofReal lam⁻¹ * ∫⁻ z : E × E, ENNReal.ofReal (‖ζ z‖ ^ 2) ∂γ :=
            mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le
        _ = ENNReal.ofReal lam⁻¹ * ENNReal.ofReal (∫ z : E × E, ‖ζ z‖ ^ 2 ∂γ) := by
            rw [← ofReal_integral_eq_lintegral_ofReal hζ_sq (ae_of_all γ fun _ ↦ sq_nonneg _)]
        _ ≤ ENNReal.ofReal lam⁻¹ * ENNReal.ofReal B :=
            mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hsq p hp)) zero_le
        _ = ENNReal.ofReal (lam⁻¹ * B) :=
            (ENNReal.ofReal_mul (inv_nonneg.mpr hlam.le)).symm
        _ ≤ ENNReal.ofReal (δ / 2) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hinv : lam⁻¹ * B = δ * B / (2 * (B + 1)) := by
              dsimp only [lam]; field_simp [hδ.ne']
            rw [hinv, div_le_div_iff₀ (by positivity) two_pos]
            nlinarith [hδ.le, hB_nn]
    have hterm2 : ENNReal.ofReal lam * γ Kᶜ ≤ ENNReal.ofReal (δ / 2) := by
      calc ENNReal.ofReal lam * γ Kᶜ
          ≤ ENNReal.ofReal lam * η := mul_le_mul_of_nonneg_left hγK zero_le
        _ = ENNReal.ofReal (lam * (δ / (2 * lam))) := by
            rw [← ENNReal.ofReal_mul hlam.le]
        _ = ENNReal.ofReal (δ / 2) := by
            congr 1; field_simp [hlam.ne']
    rw [hvar_eq p hp, withDensity_apply _ hK_comp.isClosed.measurableSet.compl]
    calc ∫⁻ z in Kᶜ, ‖ζ z‖ₑ ∂γ
        ≤ ∫⁻ z in Kᶜ, (ENNReal.ofReal lam⁻¹ * ENNReal.ofReal (‖ζ z‖ ^ 2) +
            ENNReal.ofReal lam) ∂γ := lintegral_mono hpt
      _ = ENNReal.ofReal lam⁻¹ * ∫⁻ z in Kᶜ, ENNReal.ofReal (‖ζ z‖ ^ 2) ∂γ +
            ENNReal.ofReal lam * γ Kᶜ := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const,
            lintegral_const_mul _ ((hζ_meas.norm.pow_const 2).ennreal_ofReal)]
      _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add hterm1 hterm2
      _ = ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves, hε_eq]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Tightness of a weakly convergent sequence of probability measures on `E`. -/
private lemma isTightMeasureSet_range_of_weak_tendsto
    [SecondCountableTopology E] [CompleteSpace E]
    {μ : Measure E} {μs : ℕ → Measure E} [IsProbabilityMeasure μ]
    (hprob : ∀ n, IsProbabilityMeasure (μs n))
    (hweak : ∀ φ : E →ᵇ ℝ, Tendsto (fun n ↦ ∫ x, φ x ∂(μs n)) atTop (𝓝 (∫ x, φ x ∂μ))) :
    IsTightMeasureSet (Set.range μs) := by
  let Pμs : ℕ → ProbabilityMeasure E := fun n ↦ ⟨μs n, hprob n⟩
  let Pμ : ProbabilityMeasure E := ⟨μ, inferInstance⟩
  have hP : Tendsto Pμs atTop (𝓝 Pμ) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hweak
  have hcompact : IsCompact (insert Pμ (Set.range Pμs)) := hP.isCompact_insert_range
  refine (MeasureTheory.isTightMeasureSet_of_isCompact_closure
    (S := insert Pμ (Set.range Pμs)) (by rwa [hcompact.isClosed.closure_eq])).subset ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨Pμs n, mem_insert_of_mem _ (mem_range_self n), rfl⟩

/-- Shared tightness and uniform second-moment/total-variation bounds for any set `S` lying in a
sublevel of `fun n ↦ m2otApproxFunctional c (μs n) (νs n) (εs n)`. -/
private lemma approx_sublevel_tight_bounds {c : E × E → ℝ} {r D₁ D₂ : ℝ}
    (hc_cont : Continuous c) (hc_growth : HasGammaCostGrowth c r D₁ D₂)
    {μ ν : Measure E} {μs νs : ℕ → Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hprob_μ : ∀ n, IsProbabilityMeasure (μs n))
    (hprob_ν : ∀ n, IsProbabilityMeasure (νs n))
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hμs2 : ∀ n, MemLp (id : E → E) 2 (μs n)) (hνs2 : ∀ n, MemLp (id : E → E) 2 (νs n))
    (hmean_μ : ∀ n, measureMean (μs n) = measureMean μ)
    (hmean_ν : ∀ n, measureMean (νs n) = measureMean ν)
    (hmean : measureMean μ = measureMean ν)
    (hZμ : Tendsto (fun n ↦ zolotarev2Dist μ (μs n)) atTop (𝓝 0))
    (hZν : Tendsto (fun n ↦ zolotarev2Dist ν (νs n)) atTop (𝓝 0))
    {εs : ℕ → ℝ} (hε_pos : ∀ n, 0 < εs n) (hε_tend : Tendsto εs atTop (𝓝 0))
    {t : ℝ} {S : Set (BimartingaleMeasurePair E)}
    (hS : ∀ p ∈ S, ∃ n : ℕ, m2otApproxFunctional c (μs n) (νs n) (εs n) p ≤ (t : EReal)) :
    ∃ (Cγ Cq : ℝ≥0),
      let γOf : BimartingaleMeasurePair E → FiniteMeasure (E × E) :=
        fun p ↦ ⟨p.gamma.toJordanDecomposition.posPart, inferInstance⟩
      (∀ p ∈ S, p.gamma = (γOf p : Measure (E × E)).toSignedMeasure) ∧
      (∀ p ∈ S, (γOf p : Measure (E × E)) Set.univ ≤ (Cγ : ENNReal)) ∧
      IsTightMeasureSet ((fun p ↦ (γOf p : Measure (E × E))) '' S) ∧
      (∀ p ∈ S, p.q.variation Set.univ ≤ (Cq : ENNReal)) ∧
      IsTightMeasureSet ((fun p : BimartingaleMeasurePair E ↦ p.q.variation) '' S) := by
  have hμ_tight := isTightMeasureSet_range_of_weak_tendsto hprob_μ
    ((tendsto_zolotarev2Dist_iff_weak_and_secondMoment hprob_μ hμ2 hμs2 hmean_μ).mp hZμ).1
  have hν_tight := isTightMeasureSet_range_of_weak_tendsto hprob_ν
    ((tendsto_zolotarev2Dist_iff_weak_and_secondMoment hprob_ν hν2 hνs2 hmean_ν).mp hZν).1
  have hC_tend := tendsto_minDomQuadCost_of_tendsto_zolotarev2Dist hprob_μ hprob_ν hμ2 hν2 hμs2
    hνs2 hmean_μ hmean_ν hmean hZμ hZν
  obtain ⟨Mε, hMε⟩ := hε_tend.isCompact_insert_range.bddAbove
  obtain ⟨MC, hMC⟩ := hC_tend.isCompact_insert_range.bddAbove
  let B : ℝ := max 0 (2 * Mε * max (t + D₁) 0 + MC)
  have hB_nn : 0 ≤ B := le_max_left _ _
  have hpt : ∀ p ∈ S, ∃ n : ℕ,
      p.gamma = (p.gamma.toJordanDecomposition.posPart : Measure (E × E)).toSignedMeasure ∧
      (p.gamma.toJordanDecomposition.posPart, p.q) ∈ bimartingalePairs (μs n) (νs n) ∧
      IsProbabilityMeasure p.gamma.toJordanDecomposition.posPart ∧
      MemLp (vecRnDeriv p.q p.gamma.toJordanDecomposition.posPart) 2
        p.gamma.toJordanDecomposition.posPart ∧
      ∫ z : E × E, ‖vecRnDeriv p.q p.gamma.toJordanDecomposition.posPart z‖ ^ 2
        ∂p.gamma.toJordanDecomposition.posPart ≤ B := fun p hp ↦ by
    obtain ⟨n, hFn⟩ := hS p hp
    have := hprob_μ n
    have := hprob_ν n
    exact ⟨n, approx_sublevel_sq_bound_pointwise hc_cont hc_growth (hμs2 n) (hνs2 n)
      (hε_pos n) (hMε (mem_insert_of_mem _ (mem_range_self n)))
      (hMC (mem_insert_of_mem _ (mem_range_self n))) hFn⟩
  have hγ_tight : IsTightMeasureSet
      ((fun p : BimartingaleMeasurePair E ↦
        (p.gamma.toJordanDecomposition.posPart : Measure (E × E))) '' S) := by
    refine (TauCeti.isTightMeasureSet_setOfPred_exists_isCoupling hμ_tight hν_tight).subset ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨n, _, hmem', _, _, _⟩ := hpt p hp
    exact ⟨μs n, ⟨n, rfl⟩, νs n, ⟨n, rfl⟩, (mem_bimartingalePairs_iff.mp hmem').1⟩
  obtain ⟨Cq, hq_mass, hq_tight⟩ := variation_tight_of_sq_bound hB_nn
    (fun p hp ↦ (hpt p hp).choose_spec.2.2.1)
    (fun p hp ↦ (mem_bimartingalePairs_iff.mp (hpt p hp).choose_spec.2.1).2.2)
    (fun p hp ↦ (hpt p hp).choose_spec.2.2.2.1)
    (fun p hp ↦ (hpt p hp).choose_spec.2.2.2.2)
    hγ_tight
  exact ⟨1, Cq, fun p hp ↦ (hpt p hp).choose_spec.1, fun p hp ↦ by
    have := (hpt p hp).choose_spec.2.2.1; simp, hγ_tight, hq_mass, hq_tight⟩

/-- **Equicoerciveness of `m2otApproxFunctional`**: under `Continuous c`,
`HasGammaCostGrowth c r D₁ D₂`, $Z_2$-convergence $\mu_n \to \mu$, $\nu_n \to \nu$ in
$\mathcal{P}_2^b(E)$, and $\varepsilon_n \downarrow 0$, every sublevel set
`⋃ n, {p | F_n(p) ≤ t}` is contained in a single compact set of `BimartingaleMeasurePair E`. -/
theorem equicoercive_m2otApproxFunctional {c : E × E → ℝ} {r D₁ D₂ : ℝ}
    (hc_cont : Continuous c) (hc_growth : HasGammaCostGrowth c r D₁ D₂)
    {μ ν : Measure E} {μs νs : ℕ → Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hprob_μ : ∀ n, IsProbabilityMeasure (μs n))
    (hprob_ν : ∀ n, IsProbabilityMeasure (νs n))
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hμs2 : ∀ n, MemLp (id : E → E) 2 (μs n)) (hνs2 : ∀ n, MemLp (id : E → E) 2 (νs n))
    (hmean_μ : ∀ n, measureMean (μs n) = measureMean μ)
    (hmean_ν : ∀ n, measureMean (νs n) = measureMean ν)
    (hmean : measureMean μ = measureMean ν)
    (hZμ : Tendsto (fun n ↦ zolotarev2Dist μ (μs n)) atTop (𝓝 0))
    (hZν : Tendsto (fun n ↦ zolotarev2Dist ν (νs n)) atTop (𝓝 0))
    {εs : ℕ → ℝ} (hε_pos : ∀ n, 0 < εs n) (hε_tend : Tendsto εs atTop (𝓝 0)) :
    TauCeti.Equicoercive (fun n ↦ m2otApproxFunctional c (μs n) (νs n) (εs n)) := by
  rw [TauCeti.equicoercive_def]
  intro t
  let S : Set (BimartingaleMeasurePair E) :=
    {p : BimartingaleMeasurePair E | ∃ n : ℕ, m2otApproxFunctional c (μs n) (νs n) (εs n) p ≤ t}
  obtain ⟨Cγ, Cq, hγ_spec, hγ_mass, hγ_tight, hq_mass, hq_tight⟩ :=
    approx_sublevel_tight_bounds hc_cont hc_growth hprob_μ hprob_ν hμ2 hν2 hμs2 hνs2
      hmean_μ hmean_ν hmean hZμ hZν hε_pos hε_tend (S := S) (fun _ hp ↦ hp)
  exact ⟨closure S,
    isCompact_closure_bimartingaleMeasurePair_of_tight hγ_spec hγ_mass hγ_tight hq_mass hq_tight,
    fun n p hnp ↦ subset_closure ⟨n, hnp⟩⟩

end Equicoerciveness

/-! ### $\Gamma$-$\liminf$ inequality and subsequential convergence of minimizers (Section 6.2) -/

section GammaLiminf

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Bounded continuous linear-growth test convergence
$\int \langle \Phi(x), x\rangle\,\mathrm{d}\mu_n \to
  \int \langle \Phi(x), x\rangle\,\mathrm{d}\mu$ from $Z_2$-convergence. -/
private lemma tendsto_integral_inner_of_tendsto_zolotarev2Dist {μ : Measure E}
    {μs : ℕ → Measure E} [IsProbabilityMeasure μ] (hprob : ∀ n, IsProbabilityMeasure (μs n))
    (hμ2 : MemLp (id : E → E) 2 μ) (hμs2 : ∀ n, MemLp (id : E → E) 2 (μs n))
    (hmean : ∀ n, measureMean (μs n) = measureMean μ)
    (hZ : Tendsto (fun n ↦ zolotarev2Dist μ (μs n)) atTop (𝓝 0)) (Φ : E →ᵇ E) :
    Tendsto (fun n ↦ ∫ x, ⟪Φ x, x⟫ ∂(μs n)) atTop (𝓝 (∫ x, ⟪Φ x, x⟫ ∂μ)) := by
  have hW := tendsto_wassersteinEDist_two_of_tendsto_zolotarev2Dist hprob hμ2 hμs2 hmean hZ
  have hμ_mom : TauCeti.HasFiniteMoment 2 μ :=
    (TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : E))
      measurable_edist_right.aestronglyMeasurable).mpr <|
      (memLp_congr_eNorm aestronglyMeasurable_id measurable_edist_right.aestronglyMeasurable
        (ae_of_all μ fun x ↦ by simp [eDist_eq_eNorm_sub])).1 hμ2
  refine tendsto_integral_of_tendsto_wassersteinEDist one_le_two ENNReal.ofNat_ne_top
    (Eventually.of_forall hprob) hμ_mom hW (0 : E) (q := 1) (C := ‖Φ‖)
    zero_le_one (by norm_num) (Φ.continuous.inner continuous_id) fun y ↦ ?_
  rw [Real.norm_eq_abs, Real.rpow_one, dist_zero_right]
  calc |⟪Φ y, y⟫| ≤ ‖Φ y‖ * ‖y‖ := abs_real_inner_le_norm (Φ y) y
    _ ≤ ‖Φ‖ * ‖y‖ := mul_le_mul_of_nonneg_right (Φ.norm_coe_le_norm y) (norm_nonneg y)
    _ ≤ ‖Φ‖ * (1 + ‖y‖) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
        (norm_nonneg Φ)

/-- **$\Gamma$-$\liminf$ inequality**: under `Continuous c`,
`HasGammaCostGrowth c r D₁ D₂`, $Z_2$-convergence $\mu_n \to \mu$, $\nu_n \to \nu$ in
$\mathcal{P}_2^b(E)$, and $\varepsilon_n \downarrow 0$, for every weak limit `ps n → p₀` in
`BimartingaleMeasurePair E`,
`m2otLimitFunctional c μ ν p₀ ≤ liminf (fun n ↦ m2otApproxFunctional c (μs n) (νs n) (εs n)
  (ps n)) atTop`. -/
theorem m2otLimitFunctional_le_liminf {c : E × E → ℝ} {r D₁ D₂ : ℝ}
    (hc_cont : Continuous c) (hc_growth : HasGammaCostGrowth c r D₁ D₂)
    {μ ν : Measure E} {μs νs : ℕ → Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hprob_μ : ∀ n, IsProbabilityMeasure (μs n))
    (hprob_ν : ∀ n, IsProbabilityMeasure (νs n))
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hμs2 : ∀ n, MemLp (id : E → E) 2 (μs n)) (hνs2 : ∀ n, MemLp (id : E → E) 2 (νs n))
    (hmean_μ : ∀ n, measureMean (μs n) = measureMean μ)
    (hmean_ν : ∀ n, measureMean (νs n) = measureMean ν)
    (hmean : measureMean μ = measureMean ν)
    (hZμ : Tendsto (fun n ↦ zolotarev2Dist μ (μs n)) atTop (𝓝 0))
    (hZν : Tendsto (fun n ↦ zolotarev2Dist ν (νs n)) atTop (𝓝 0))
    {εs : ℕ → ℝ} (hε_pos : ∀ n, 0 < εs n) (hε_tend : Tendsto εs atTop (𝓝 0))
    {p₀ : BimartingaleMeasurePair E} {ps : ℕ → BimartingaleMeasurePair E}
    (hps : Tendsto ps atTop (𝓝 p₀)) :
    m2otLimitFunctional c μ ν p₀ ≤
      Filter.liminf (fun n ↦ m2otApproxFunctional c (μs n) (νs n) (εs n) (ps n)) atTop := by
  suffices h_main : ∀ R : ℝ,
      Filter.liminf (fun n ↦ m2otApproxFunctional c (μs n) (νs n) (εs n) (ps n)) atTop <
        (R : EReal) →
      m2otLimitFunctional c μ ν p₀ ≤ (R : EReal) by
    by_contra hlt
    rw [not_le] at hlt
    induction hL : Filter.liminf
        (fun n ↦ m2otApproxFunctional c (μs n) (νs n) (εs n) (ps n)) atTop using EReal.rec with
    | bot =>
      induction hF : m2otLimitFunctional c μ ν p₀ using EReal.rec with
      | bot => rw [hL, hF] at hlt; exact lt_irrefl _ hlt
      | top => exact (EReal.coe_lt_top 0).not_ge (hF ▸ h_main 0 (hL ▸ EReal.bot_lt_coe 0))
      | coe v =>
        have hv : ((v - 1 : ℝ) : EReal) < (v : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
        exact hv.not_ge (hF ▸ h_main (v - 1) (hL ▸ EReal.bot_lt_coe _))
    | top => rw [hL] at hlt; exact hlt.not_ge le_top
    | coe l =>
      induction hF : m2otLimitFunctional c μ ν p₀ using EReal.rec with
      | bot => rw [hF] at hlt; exact not_lt_bot hlt
      | top =>
        have hl : (l : EReal) < ((l + 1 : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
        exact (EReal.coe_lt_top _).not_ge (hF ▸ h_main (l + 1) (hL ▸ hl))
      | coe v =>
        rw [hL, hF, EReal.coe_lt_coe_iff] at hlt
        have h1 : Filter.liminf
            (fun n ↦ m2otApproxFunctional c (μs n) (νs n) (εs n) (ps n)) atTop <
            (((l + v) / 2 : ℝ) : EReal) :=
          hL ▸ EReal.coe_lt_coe_iff.mpr (by linarith)
        have h2 := EReal.coe_le_coe_iff.mp (hF ▸ h_main ((l + v) / 2) h1)
        linarith
  intro R hd
  have hfreq : ∃ᶠ n in atTop,
      m2otApproxFunctional c (μs n) (νs n) (εs n) (ps n) < (R : EReal) :=
    frequently_lt_of_liminf_lt (by isBoundedDefault) hd
  obtain ⟨φ, hφ_mono, hφ_lt⟩ := extraction_of_frequently_atTop hfreq
  have hps_φ : Tendsto (ps ∘ φ) atTop (𝓝 p₀) := hps.comp hφ_mono.tendsto_atTop
  have hfeas_φ : ∀ k, isFeasiblePair (μs (φ k)) (νs (φ k)) (ps (φ k)) := fun k ↦ by
    by_contra hnot
    have htop := m2otApproxFunctional_eq_top_of_not_isFeasiblePair c (εs (φ k)) hnot
    exact (EReal.coe_lt_top R).not_ge (htop ▸ (hφ_lt k).le)
  have hnn_p₀ : ∀ ψ : (E × E) →ᵇ ℝ, (∀ z, 0 ≤ ψ z) →
      0 ≤ ∫ᵛ z, ψ z ∂[ContinuousLinearMap.mul ℝ ℝ; p₀.gamma] := fun ψ hψ ↦ by
    have ht := (tendsto_bimartingaleMeasurePair_iff.mp hps_φ).1 ψ
    refine ge_of_tendsto ht (Eventually.of_forall fun k ↦ ?_)
    rcases hfeas_φ k with ⟨γk, hγk, _⟩
    dsimp only [Function.comp_apply]
    rw [hγk, VectorMeasure.integral_mul_toSignedMeasure]
    exact integral_nonneg hψ
  obtain ⟨_, hp₀_pos⟩ := signedMeasure_eq_posPart_of_nonneg_bcf_integral p₀.gamma hnn_p₀
  let γ₀_fm : FiniteMeasure (E × E) := ⟨p₀.gamma.toJordanDecomposition.posPart, inferInstance⟩
  let γ₀ : Measure (E × E) := γ₀_fm
  have hp₀_eq : p₀ = ⟨γ₀.toSignedMeasure, p₀.q⟩ := BimartingaleMeasurePair.ext hp₀_pos rfl
  have hps_φ' : Tendsto (ps ∘ φ) atTop (𝓝 ⟨γ₀.toSignedMeasure, p₀.q⟩) := hp₀_eq ▸ hps_φ
  have hμ_weak :=
    ((tendsto_zolotarev2Dist_iff_weak_and_secondMoment hprob_μ hμ2 hμs2 hmean_μ).mp hZμ).1
  have hν_weak :=
    ((tendsto_zolotarev2Dist_iff_weak_and_secondMoment hprob_ν hν2 hνs2 hmean_ν).mp hZν).1
  obtain ⟨hcoup₀, hq₀⟩ := isCoupling_and_mem_couplingSpaceQ_of_tendsto (F := atTop)
    (p := ps ∘ φ) (μs := μs ∘ φ) (νs := νs ∘ φ)
    (Eventually.of_forall fun k ↦ by
      rcases hfeas_φ k with ⟨γk, hγk, hmem_k⟩
      rw [mem_bimartingalePairs_iff] at hmem_k
      exact ⟨γk, hγk, hmem_k.1, hmem_k.2.1⟩)
    (Eventually.of_forall fun k ↦ hasFiniteFirstMoment_iff.mpr
      ⟨hprob_μ (φ k), (hμs2 (φ k)).integrable one_le_two⟩)
    (Eventually.of_forall fun k ↦ hasFiniteFirstMoment_iff.mpr
      ⟨hprob_ν (φ k), (hνs2 (φ k)).integrable one_le_two⟩)
    (hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hμ2.integrable one_le_two⟩)
    (hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hν2.integrable one_le_two⟩)
    (fun ψ ↦ (hμ_weak ψ).comp hφ_mono.tendsto_atTop)
    (fun ψ ↦ (hν_weak ψ).comp hφ_mono.tendsto_atTop)
    (fun Φ ↦ (tendsto_integral_inner_of_tendsto_zolotarev2Dist
      hprob_μ hμ2 hμs2 hmean_μ hZμ Φ).comp hφ_mono.tendsto_atTop)
    (fun Φ ↦ (tendsto_integral_inner_of_tendsto_zolotarev2Dist
      hprob_ν hν2 hνs2 hmean_ν hZν Φ).comp hφ_mono.tendsto_atTop)
    hps_φ'
  have hC_tend : Tendsto (fun k ↦ minDomQuadCost (μs (φ k)) (νs (φ k))) atTop
      (𝓝 (minDomQuadCost μ ν)) :=
    (tendsto_minDomQuadCost_of_tendsto_zolotarev2Dist hprob_μ hprob_ν hμ2 hν2 hμs2 hνs2
      hmean_μ hmean_ν hmean hZμ hZν).comp hφ_mono.tendsto_atTop
  have hε_φ : Tendsto (fun k ↦ εs (φ k)) atTop (𝓝 0) := hε_tend.comp hφ_mono.tendsto_atTop
  have hpen_le : ∀ {ε : ℝ}, 0 < ε →
      m2otFunctional Set.univ Set.univ (approxPenaltyCost c ε (minDomQuadCost μ ν)) p₀ ≤
        (R : EReal) := fun {ε} hε ↦ by
    have hadm := isAdmissibleCostOn_approxPenaltyCost hc_cont
      (fun x y ↦ (hc_growth.2.2.2.2 x y).1) hε (minDomQuadCost μ ν)
    have hlsc := lowerSemicontinuous_m2otFunctional isClosed_univ isClosed_univ hadm
    have h_delta : ∀ {δ : ℝ}, 0 < δ →
        m2otFunctional Set.univ Set.univ (approxPenaltyCost c ε (minDomQuadCost μ ν)) p₀ ≤
          ((R + δ : ℝ) : EReal) := fun {δ} hδ ↦ by
      have hclosed := hlsc.isClosed_preimage ((R + δ : ℝ) : EReal)
      have hev_ε : ∀ᶠ k in atTop, εs (φ k) ≤ ε := hε_φ.eventually (Iic_mem_nhds hε)
      have hev_C : ∀ᶠ k in atTop,
          (minDomQuadCost (μs (φ k)) (νs (φ k)) - minDomQuadCost μ ν) / (2 * ε) ≤ δ := by
        have ht : Tendsto (fun k ↦
            (minDomQuadCost (μs (φ k)) (νs (φ k)) - minDomQuadCost μ ν) / (2 * ε))
            atTop (𝓝 0) := by
          simpa only [sub_self, zero_div] using
            (hC_tend.sub (tendsto_const_nhds (x := minDomQuadCost μ ν))).div_const (2 * ε)
        exact ht.eventually (Iic_mem_nhds hδ)
      refine hclosed.mem_of_tendsto hps_φ ?_
      filter_upwards [hev_ε, hev_C] with k hk_ε hk_C
      change m2otFunctional Set.univ Set.univ
        (approxPenaltyCost c ε (minDomQuadCost μ ν)) (ps (φ k)) ≤ ((R + δ : ℝ) : EReal)
      rcases hfeas_φ k with ⟨γk, hγk, hmem_k⟩
      have := hprob_μ (φ k)
      have := hprob_ν (φ k)
      have hfk := hφ_lt k
      rw [m2otApproxFunctional_eq_m2otPairCost c (εs (φ k)) hγk hmem_k] at hfk
      have hζk2 : MemLp (vecRnDeriv (ps (φ k)).q (γk : Measure (E × E))) 2
          (γk : Measure (E × E)) := by
        by_contra hnot
        rw [m2otPairCost_approxPenaltyCost_eq_top_of_not_memLp hc_cont hc_growth
          (hμs2 (φ k)) (hνs2 (φ k)) (hε_pos (φ k)) _ hmem_k hnot] at hfk
        exact (EReal.coe_lt_top R).not_ge hfk.le
      rw [m2otPairCost_approxPenaltyCost_eq_of_memLp hc_cont hc_growth
        (hμs2 (φ k)) (hνs2 (φ k)) _ _ hmem_k hζk2, EReal.coe_lt_coe_iff] at hfk
      have hmean_k : measureMean (μs (φ k)) = measureMean (νs (φ k)) :=
        (hmean_μ (φ k)).trans (hmean.trans (hmean_ν (φ k)).symm)
      have hCk_le : minDomQuadCost (μs (φ k)) (νs (φ k)) ≤
          ∫ z : E × E, ‖vecRnDeriv (ps (φ k)).q (γk : Measure (E × E)) z‖ ^ 2
            ∂(γk : Measure (E × E)) := by
        have hCeq := (minDomQuadCost_eq_m2otInf_quadNormSqCost (hμs2 (φ k)) (hνs2 (φ k))
          hmean_k).2
        have hinf_le : ((minDomQuadCost (μs (φ k)) (νs (φ k)) : ℝ) : EReal) ≤
            m2otPairCost quadNormSqCost ((γk : Measure (E × E)), (ps (φ k)).q) := by
          rw [hCeq]; exact iInf₂_le _ hmem_k
        rw [m2otPairCost_def] at hinf_le
        simp only [quadNormSqCost_apply] at hinf_le
        rw [erealIntegral_coe_of_integrable (hζk2.integrable_norm_pow two_ne_zero),
          EReal.coe_le_coe_iff] at hinf_le
        exact hinf_le
      have hpen_mono :
          ((∫ z : E × E, ‖vecRnDeriv (ps (φ k)).q (γk : Measure (E × E)) z‖ ^ 2
            ∂(γk : Measure (E × E))) - minDomQuadCost (μs (φ k)) (νs (φ k))) / (2 * ε) ≤
          ((∫ z : E × E, ‖vecRnDeriv (ps (φ k)).q (γk : Measure (E × E)) z‖ ^ 2
            ∂(γk : Measure (E × E))) - minDomQuadCost (μs (φ k)) (νs (φ k))) /
            (2 * εs (φ k)) :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr hCk_le)
          (mul_pos two_pos (hε_pos (φ k))) (by linarith)
      have heval_ε : m2otFunctional Set.univ Set.univ
          (approxPenaltyCost c ε (minDomQuadCost μ ν)) (ps (φ k)) =
          ((∫ z : E × E, c z ∂(γk : Measure (E × E)) +
            ((∫ z : E × E, ‖vecRnDeriv (ps (φ k)).q (γk : Measure (E × E)) z‖ ^ 2
              ∂(γk : Measure (E × E))) - minDomQuadCost μ ν) / (2 * ε) : ℝ) : EReal) := by
        have hp_eq' : ps (φ k) = ⟨(γk : Measure (E × E)).toSignedMeasure, (ps (φ k)).q⟩ :=
          BimartingaleMeasurePair.ext hγk rfl
        have hcost := m2otPairCost_approxPenaltyCost_eq_of_memLp hc_cont hc_growth
          (hμs2 (φ k)) (hνs2 (φ k)) ε (minDomQuadCost μ ν) hmem_k hζk2
        rw [m2otPairCost_def] at hcost
        rw [hp_eq', m2otFunctional_eq_erealIntegral (X := Set.univ) (Y := Set.univ) (by simp)
          (mem_bimartingalePairs_iff.mp hmem_k).2.2, hcost]
      rw [heval_ε, EReal.coe_le_coe_iff]
      have hsplit : (∫ z : E × E, ‖vecRnDeriv (ps (φ k)).q (γk : Measure (E × E)) z‖ ^ 2
            ∂(γk : Measure (E × E)) - minDomQuadCost μ ν) / (2 * ε) =
          (∫ z : E × E, ‖vecRnDeriv (ps (φ k)).q (γk : Measure (E × E)) z‖ ^ 2
            ∂(γk : Measure (E × E)) - minDomQuadCost (μs (φ k)) (νs (φ k))) / (2 * ε) +
          (minDomQuadCost (μs (φ k)) (νs (φ k)) - minDomQuadCost μ ν) / (2 * ε) := by
        ring
      linarith
    induction hval : m2otFunctional Set.univ Set.univ
        (approxPenaltyCost c ε (minDomQuadCost μ ν)) p₀ using EReal.rec with
    | bot => exact bot_le
    | top => exact absurd (hval ▸ h_delta zero_lt_one) (not_le.mpr (EReal.coe_lt_top _))
    | coe v =>
      rw [EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      exact EReal.coe_le_coe_iff.mp (hval ▸ h_delta hδ)
  have h1_le := hpen_le zero_lt_one
  have hac₀ : p₀.q ≪ᵥ γ₀.toENNRealVectorMeasure := by
    by_contra hnot
    have htop : m2otFunctional Set.univ Set.univ
        (approxPenaltyCost c 1 (minDomQuadCost μ ν)) p₀ = ⊤ := by
      rw [m2otFunctional_def, ite_eq_right fun ⟨_, _, h⟩ ↦ hnot h]
    rw [htop] at h1_le
    exact (EReal.coe_lt_top R).not_ge h1_le
  have hmem₀ : (γ₀, p₀.q) ∈ bimartingalePairs μ ν :=
    mem_bimartingalePairs_iff.mpr ⟨hcoup₀, hq₀, hac₀⟩
  have hζ₀2 : MemLp (vecRnDeriv p₀.q γ₀) 2 γ₀ := by
    by_contra hnot
    have htop := m2otPairCost_approxPenaltyCost_eq_top_of_not_memLp hc_cont hc_growth hμ2 hν2
      zero_lt_one (minDomQuadCost μ ν) hmem₀ hnot
    rw [m2otPairCost_def] at htop
    rw [hp₀_eq, m2otFunctional_eq_erealIntegral (X := Set.univ) (Y := Set.univ) (by simp) hac₀,
      htop] at h1_le
    exact (EReal.coe_lt_top R).not_ge h1_le
  have heval₀ : ∀ {ε : ℝ}, 0 < ε →
      ∫ z : E × E, c z ∂γ₀ +
        ((∫ z : E × E, ‖vecRnDeriv p₀.q γ₀ z‖ ^ 2 ∂γ₀) - minDomQuadCost μ ν) / (2 * ε) ≤ R :=
    fun {ε} hε ↦ by
      have hle := hpen_le hε
      have hcost := m2otPairCost_approxPenaltyCost_eq_of_memLp hc_cont hc_growth hμ2 hν2
        ε (minDomQuadCost μ ν) hmem₀ hζ₀2
      rw [m2otPairCost_def] at hcost
      rw [hp₀_eq, m2otFunctional_eq_erealIntegral (X := Set.univ) (Y := Set.univ) (by simp) hac₀,
        hcost, EReal.coe_le_coe_iff] at hle
      exact hle
  have hC₀_le : minDomQuadCost μ ν ≤ ∫ z : E × E, ‖vecRnDeriv p₀.q γ₀ z‖ ^ 2 ∂γ₀ := by
    have hCeq := (minDomQuadCost_eq_m2otInf_quadNormSqCost hμ2 hν2 hmean).2
    have hinf_le : ((minDomQuadCost μ ν : ℝ) : EReal) ≤
        m2otPairCost quadNormSqCost (γ₀, p₀.q) := by
      rw [hCeq]; exact iInf₂_le _ hmem₀
    rw [m2otPairCost_def] at hinf_le
    simp only [quadNormSqCost_apply] at hinf_le
    rw [erealIntegral_coe_of_integrable (hζ₀2.integrable_norm_pow two_ne_zero),
      EReal.coe_le_coe_iff] at hinf_le
    exact hinf_le
  have hc_int₀ := (integrable_cost_of_isCoupling hc_cont hc_growth hμ2 hν2 hcoup₀).1
  have h_bot₀ : -D₁ ≤ ∫ z : E × E, c z ∂γ₀ := by
    have := hcoup₀.isProbabilityMeasure
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_const (-D₁)) hc_int₀
        (fun z ↦ (hc_growth.2.2.2.2 z.1 z.2).1)
  have hC₀_eq : ∫ z : E × E, ‖vecRnDeriv p₀.q γ₀ z‖ ^ 2 ∂γ₀ = minDomQuadCost μ ν := by
    by_contra hne
    have hgap : 0 < ∫ z : E × E, ‖vecRnDeriv p₀.q γ₀ z‖ ^ 2 ∂γ₀ - minDomQuadCost μ ν :=
      sub_pos.mpr (lt_of_le_of_ne hC₀_le (Ne.symm hne))
    let M : ℝ := max (R + D₁ + 1) 1
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let ε : ℝ :=
      (∫ z : E × E, ‖vecRnDeriv p₀.q γ₀ z‖ ^ 2 ∂γ₀ - minDomQuadCost μ ν) / (2 * M)
    have hε : 0 < ε := div_pos hgap (by positivity)
    have hbound := heval₀ hε
    have hdiv_eq : (∫ z : E × E, ‖vecRnDeriv p₀.q γ₀ z‖ ^ 2 ∂γ₀ - minDomQuadCost μ ν) /
        (2 * ε) = M := by
      dsimp only [ε]; field_simp [hM.ne']
    linarith [le_max_left (R + D₁ + 1) 1]
  have hopt₀ : (γ₀, p₀.q) ∈ optBimartingalePairs μ ν := by
    rw [mem_optBimartingalePairs_iff_m2otPairCost_quadNormSqCost_eq hμ2 hν2 hmean]
    refine ⟨hmem₀, ?_⟩
    rw [m2otPairCost_def]
    simp only [quadNormSqCost_apply]
    rw [erealIntegral_coe_of_integrable (hζ₀2.integrable_norm_pow two_ne_zero), hC₀_eq]
  have hc_le : ∫ z : E × E, c z ∂γ₀ ≤ R := by
    simpa only [hC₀_eq, sub_self, zero_div, add_zero] using heval₀ zero_lt_one
  rw [m2otLimitFunctional_eq_integral hc_cont hc_growth hμ2 hν2 hp₀_pos hopt₀,
    EReal.coe_le_coe_iff]
  exact hc_le

/-- **Subsequential convergence of minimizers**:
under `Continuous c`, `HasGammaCostGrowth c r D₁ D₂`, $Z_2$-convergence $\mu_n \to \mu$,
$\nu_n \to \nu$ in $\mathcal{P}_2^b(E)$, and $\varepsilon_n \downarrow 0$, any sequence
`ps n` of global minimizers of `m2otApproxFunctional c (μs n) (νs n) (εs n)` admits a weakly
convergent subsequence `ps (φ k) → p₀` whose limit lies in `optBimartingalePairs μ ν`. -/
theorem exists_subseq_tendsto_of_minimizers {c : E × E → ℝ} {r D₁ D₂ : ℝ}
    (hc_cont : Continuous c) (hc_growth : HasGammaCostGrowth c r D₁ D₂)
    {μ ν : Measure E} {μs νs : ℕ → Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hprob_μ : ∀ n, IsProbabilityMeasure (μs n))
    (hprob_ν : ∀ n, IsProbabilityMeasure (νs n))
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν)
    (hμs2 : ∀ n, MemLp (id : E → E) 2 (μs n)) (hνs2 : ∀ n, MemLp (id : E → E) 2 (νs n))
    (hmean_μ : ∀ n, measureMean (μs n) = measureMean μ)
    (hmean_ν : ∀ n, measureMean (νs n) = measureMean ν)
    (hmean : measureMean μ = measureMean ν)
    (hZμ : Tendsto (fun n ↦ zolotarev2Dist μ (μs n)) atTop (𝓝 0))
    (hZν : Tendsto (fun n ↦ zolotarev2Dist ν (νs n)) atTop (𝓝 0))
    {εs : ℕ → ℝ} (hε_pos : ∀ n, 0 < εs n) (hε_tend : Tendsto εs atTop (𝓝 0))
    {ps : ℕ → BimartingaleMeasurePair E}
    (hps_min : ∀ n, IsMinOn (m2otApproxFunctional c (μs n) (νs n) (εs n)) Set.univ (ps n)) :
    ∃ (p₀ : BimartingaleMeasurePair E) (γ₀ : FiniteMeasure (E × E)) (φ : ℕ → ℕ),
      StrictMono φ ∧
        p₀.gamma = (γ₀ : Measure (E × E)).toSignedMeasure ∧
        ((γ₀ : Measure (E × E)), p₀.q) ∈ optBimartingalePairs μ ν ∧
        Tendsto (ps ∘ φ) atTop (𝓝 p₀) := by
  have hm2_μ :=
    ((tendsto_zolotarev2Dist_iff_weak_and_secondMoment hprob_μ hμ2 hμs2 hmean_μ).mp hZμ).2
  have hm2_ν :=
    ((tendsto_zolotarev2Dist_iff_weak_and_secondMoment hprob_ν hν2 hνs2 hmean_ν).mp hZν).2
  obtain ⟨Mμ, hMμ⟩ := hm2_μ.isCompact_insert_range.bddAbove
  obtain ⟨Mν, hMν⟩ := hm2_ν.isCompact_insert_range.bddAbove
  let t : ℝ := D₂ * (3 + Mμ + Mν)
  have ht_bd : ∀ n, m2otApproxFunctional c (μs n) (νs n) (εs n) (ps n) ≤ (t : EReal) :=
    fun n ↦ by
      have := hprob_μ n
      have := hprob_ν n
      have hmean_n : measureMean (μs n) = measureMean (νs n) :=
        (hmean_μ n).trans (hmean.trans (hmean_ν n).symm)
      have hmin_bd := (m2otApproxFunctional_le_of_isMinOn hc_cont hc_growth (hμs2 n) (hνs2 n)
        hmean_n (εs n) (hps_min n)).2
      have hm1 : probMoment (μs n) 2 ≤ Mμ := hMμ (mem_insert_of_mem _ (mem_range_self n))
      have hm2 : probMoment (νs n) 2 ≤ Mν := hMν (mem_insert_of_mem _ (mem_range_self n))
      exact hmin_bd.trans (EReal.coe_le_coe_iff.mpr (by nlinarith [hc_growth.2.2.2.1.le]))
  let S : Set (BimartingaleMeasurePair E) := Set.range ps
  obtain ⟨Cγ, Cq, hγ_spec, hγ_mass, hγ_tight, hq_mass, hq_tight⟩ :=
    approx_sublevel_tight_bounds hc_cont hc_growth hprob_μ hprob_ν hμ2 hν2 hμs2 hνs2
      hmean_μ hmean_ν hmean hZμ hZν hε_pos hε_tend (S := S)
      (by rintro _ ⟨n, rfl⟩; exact ⟨n, ht_bd n⟩)
  let γOf : BimartingaleMeasurePair E → FiniteMeasure (E × E) :=
    fun p ↦ ⟨p.gamma.toJordanDecomposition.posPart, inferInstance⟩
  let γs : ℕ → Measure (E × E) := fun n ↦ (γOf (ps n) : Measure (E × E))
  let qs : ℕ → VectorMeasure (E × E) E := fun n ↦ (ps n).q
  have hγs_mass : ∀ n, γs n Set.univ ≤ (Cγ : ENNReal) := fun n ↦ hγ_mass (ps n) ⟨n, rfl⟩
  have hγs_tight : IsTightMeasureSet (Set.range γs) :=
    hγ_tight.subset (by rintro _ ⟨n, rfl⟩; exact ⟨ps n, ⟨n, rfl⟩, rfl⟩)
  have hqs_mass : ∀ n, (qs n).variation Set.univ ≤ (Cq : ENNReal) :=
    fun n ↦ hq_mass (ps n) ⟨n, rfl⟩
  have hqs_tight : IsTightMeasureSet (Set.range fun n ↦ (qs n).variation) :=
    hq_tight.subset (by rintro _ ⟨n, rfl⟩; exact ⟨ps n, ⟨n, rfl⟩, rfl⟩)
  obtain ⟨γ₀, q₀, φ, hφ_mono, _, hφ_tend⟩ :=
    bimartingaleMeasurePair_subseq_limit hγs_mass hγs_tight hqs_mass hqs_tight
  let p₀ : BimartingaleMeasurePair E := ⟨(γ₀ : Measure (E × E)).toSignedMeasure, q₀⟩
  have hps_φ_tend : Tendsto (ps ∘ φ) atTop (𝓝 p₀) := by
    refine hφ_tend.congr fun k ↦ ?_
    exact BimartingaleMeasurePair.ext (hγ_spec (ps (φ k)) ⟨φ k, rfl⟩).symm rfl
  have hlim_le : m2otLimitFunctional c μ ν p₀ ≤ (t : EReal) := by
    have hli := m2otLimitFunctional_le_liminf hc_cont hc_growth
      (fun k ↦ hprob_μ (φ k)) (fun k ↦ hprob_ν (φ k)) hμ2 hν2
      (fun k ↦ hμs2 (φ k)) (fun k ↦ hνs2 (φ k))
      (fun k ↦ hmean_μ (φ k)) (fun k ↦ hmean_ν (φ k)) hmean
      (hZμ.comp hφ_mono.tendsto_atTop) (hZν.comp hφ_mono.tendsto_atTop)
      (fun k ↦ hε_pos (φ k)) (hε_tend.comp hφ_mono.tendsto_atTop) hps_φ_tend
    exact hli.trans <| (liminf_le_liminf (Eventually.of_forall fun k ↦ ht_bd (φ k))).trans_eq
      (liminf_const _)
  have hopt_ex : ∃ γ' : FiniteMeasure (E × E),
      p₀.gamma = (γ' : Measure (E × E)).toSignedMeasure ∧
        ((γ' : Measure (E × E)), p₀.q) ∈ optBimartingalePairs μ ν := by
    by_contra hnot
    rw [m2otLimitFunctional_eq_top_of_not_opt c hnot] at hlim_le
    exact (EReal.coe_lt_top t).not_ge hlim_le
  rcases hopt_ex with ⟨γ', hγ', hopt'⟩
  exact ⟨p₀, γ', φ, hφ_mono, hγ', hopt', hps_φ_tend⟩

end GammaLiminf

end Papers.arxiv_2510_27451
