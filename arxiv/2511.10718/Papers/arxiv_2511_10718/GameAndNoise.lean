module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Bracale, Moulinath Banerjee, Cong
   Shi, Yuekai Sun, "Online Price Competition under Generalized Linear Demands",
   arXiv:2511.10718 (v1), https://arxiv.org/abs/2511.10718. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10718.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Unique
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Problem Setting Properties, Demand Examples, Noise Sub-Gaussianity, and Nash Equilibrium

This module develops the foundational structural results from Section 2,
Section 2.1, and Appendix E of Bracale, Banerjee, Shi, and Sun
(`arXiv:2511.10718v1`):

1. **Compactness and single-index domain (`main.tex:214, 245-264`)**: nonemptiness and compactness
   of individual price intervals $\mathcal{P}_i$ and joint price box $\mathcal{P}$, Euclidean norm
   bound $\lVert \mathbf{p} \rVert_2 \le B_p$, Cauchy–Schwarz bound $|\langle \boldsymbol{\theta},
   \mathbf{p} \rangle| \le B_{\theta_i} B_p$, finiteness and attainment of $u_i^{\min}$ and
   $u_i^{\max}$, and domain restriction for `SmoothLink`.
2. **Canonical demand models (`main.tex:235-241`)**: logistic binary response (`logisticCumulant`,
   `logisticLink`, `logisticSmoothLink`, and valuation threshold identity under $\mathbb{P}(\delta
   \ge x) = \mu(-x)$) and linear regression link (`linearCumulant`, `linearLink`,
   `linearSmoothLink`).
3. **Conditional sub-Gaussianity of demand noise (`\label{lemma:subgaussian_noise}`,
   `main.tex:269-271, 1020-1075`)**: measurability, exponential moment integrability, conditional
   Laplace transform derived directly from `condLaw_eq_expFamilyMeasure`, conditional unbiasedness
   $\mathbb{E}[\eta_i^{(t+1)} \mid \mathcal{F}_i^{(t)}] = 0$ and
   $\mathbb{E}[\eta_i^{(t+1)} \mid \mathcal{H}_i^{(t)}] = 0$, and conditional
   $L_{\mu_i}$-sub-Gaussian MGF bounds via Taylor's remainder theorem on $b_i$.
4. **Nash equilibrium and quadratic revenue curvature (`main.tex:312, 634-645, 805-813`)**:
   existence and uniqueness of constrained pure Nash equilibrium (`existsUnique_nashEquilibrium`),
   strong concavity lower bound (`strong_concavity_revenue_gap`, `\eqref{ineq:strong_conc_star}`),
   and $C^2$ smoothness upper bound (`smoothness_revenue_upper_bound`, `\eqref{eq:rev_diff}`).

## Main declarations

- `Papers.arxiv_2511_10718.priceSet_isCompact`,
  `Papers.arxiv_2511_10718.jointPriceSet_isCompact`,
  `Papers.arxiv_2511_10718.euclNorm_le_priceNormBound`,
  `Papers.arxiv_2511_10718.abs_innerVec_le_thetaBound_mul_priceNormBound`,
  `Papers.arxiv_2511_10718.exists_indexMin_attained`,
  `Papers.arxiv_2511_10718.exists_indexMax_attained`,
  `Papers.arxiv_2511_10718.SmoothLink.of_ball_bound`.
- `Papers.arxiv_2511_10718.logisticCumulant`, `Papers.arxiv_2511_10718.logisticLink`,
  `Papers.arxiv_2511_10718.logisticSmoothLink`,
  `Papers.arxiv_2511_10718.prob_price_le_valuation_eq_logisticLink_neg`,
  `Papers.arxiv_2511_10718.linearCumulant`, `Papers.arxiv_2511_10718.linearLink`,
  `Papers.arxiv_2511_10718.linearSmoothLink`.
- `Papers.arxiv_2511_10718.demandNoise_stronglyMeasurable`,
  `Papers.arxiv_2511_10718.integrable_exp_demandNoise`,
  `Papers.arxiv_2511_10718.integrable_demandNoise`,
  `Papers.arxiv_2511_10718.condExp_exp_demandNoise_augFilt_eq`,
  `Papers.arxiv_2511_10718.condExp_demand_eq_mu`,
  `Papers.arxiv_2511_10718.condExp_demandNoise_augFilt_eq_zero`,
  `Papers.arxiv_2511_10718.condExp_demandNoise_histFilt_eq_zero`,
  `Papers.arxiv_2511_10718.condExp_exp_demandNoise_augFilt_le`,
  `Papers.arxiv_2511_10718.condExp_exp_demandNoise_histFilt_le`.
- `Papers.arxiv_2511_10718.existsUnique_nashEquilibrium`,
  `Papers.arxiv_2511_10718.strong_concavity_revenue_gap`,
  `Papers.arxiv_2511_10718.revSecondDerivBound`,
  `Papers.arxiv_2511_10718.smoothness_revenue_upper_bound`.

## Source correspondence

- `main.tex` (`arXiv:2511.10718v1`):
  - Section 2, Example 2.1 (`logisticSmoothLink`,
    `prob_price_le_valuation_eq_logisticLink_neg`), Example 2.2 (`linearSmoothLink`),
    Assumptions 2.3 & 2.4 (`SmoothLink.of_ball_bound`).
  - Lemma 2.5 & Appendix E:
    `condExp_exp_demandNoise_augFilt_eq`, `condExp_demand_eq_mu`,
    `condExp_demandNoise_augFilt_eq_zero`, `condExp_demandNoise_histFilt_eq_zero`,
    `condExp_exp_demandNoise_augFilt_le`, `condExp_exp_demandNoise_histFilt_le`.
  - Section 2.1: `existsUnique_nashEquilibrium`.
  - Appendix B (`\eqref{ineq:strong_conc_star}`): `strong_concavity_revenue_gap`.
  - Appendix D (`\eqref{eq:rev_diff}`): `revSecondDerivBound`, `smoothness_revenue_upper_bound`.

## Formalization Notes

See `README.md#formalization-notes` for Example 2.1's valuation survival sign convention
(`main.tex:236`) and interior best-response regularity in `\eqref{eq:rev_diff}`
(`main.tex:806-813`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_10718

/-! ### 1. Box compactness, norm bounds, and single-index domain -/

section DomainGeometry

variable {N : ℕ}

/-- Nonemptiness of seller $i$'s feasible price interval $\mathcal{P}_i = [\underline{p}_i,
\bar{p}_i]$ when $\underline{p}_i \le \bar{p}_i$. -/
lemma priceSet_nonempty {pMin pMax : Fin N → ℝ} {i : Fin N} (hp : pMin i ≤ pMax i) :
    (priceSet pMin pMax i).Nonempty :=
  ⟨pMin i, mem_priceSet_iff.mpr ⟨le_rfl, hp⟩⟩

/-- Compactness of seller $i$'s feasible price interval $\mathcal{P}_i$. -/
lemma priceSet_isCompact (pMin pMax : Fin N → ℝ) (i : Fin N) :
    IsCompact (priceSet pMin pMax i) := by
  rw [priceSet_def]; exact isCompact_Icc

/-- Convexity of seller $i$'s feasible price interval $\mathcal{P}_i$. -/
lemma priceSet_convex (pMin pMax : Fin N → ℝ) (i : Fin N) :
    Convex ℝ (priceSet pMin pMax i) := by
  rw [priceSet_def]; exact convex_Icc (pMin i) (pMax i)

/-- Nonemptiness of the joint price box $\mathcal{P} = \prod_{i \in [N]} \mathcal{P}_i$. -/
lemma jointPriceSet_nonempty {pMin pMax : Fin N → ℝ} (hp : ∀ i, pMin i ≤ pMax i) :
    (jointPriceSet pMin pMax).Nonempty :=
  ⟨pMin, mem_jointPriceSet_iff.mpr fun i ↦ mem_priceSet_iff.mpr ⟨le_rfl, hp i⟩⟩

/-- Compactness of the joint price box $\mathcal{P}$. -/
lemma jointPriceSet_isCompact (pMin pMax : Fin N → ℝ) :
    IsCompact (jointPriceSet pMin pMax) := by
  rw [jointPriceSet_def]; exact isCompact_univ_pi fun _ ↦ priceSet_isCompact pMin pMax _

/-- Convexity of the joint price box $\mathcal{P}$. -/
lemma jointPriceSet_convex (pMin pMax : Fin N → ℝ) :
    Convex ℝ (jointPriceSet pMin pMax) := by
  rw [jointPriceSet_def]; exact convex_pi fun _ _ ↦ priceSet_convex pMin pMax _

/-- Nonnegativity of the global price norm bound $B_p = (\sum_i \bar{p}_i^2)^{1/2}$. -/
lemma priceNormBound_nonneg (pMax : Fin N → ℝ) : 0 ≤ priceNormBound pMax := by
  rw [priceNormBound_def]; exact Real.sqrt_nonneg _

/-- Explicit sum-of-squares formula for the Euclidean norm `euclNorm v`. -/
lemma euclNorm_eq_sqrt_sum_sq (v : Fin N → ℝ) :
    euclNorm v = Real.sqrt (∑ i : Fin N, v i ^ 2) := by
  rw [euclNorm_def, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toEucl_apply, Real.norm_eq_abs, sq_abs]

/-- Nonnegativity of `euclNorm v`. -/
lemma euclNorm_nonneg (v : Fin N → ℝ) : 0 ≤ euclNorm v := by
  rw [euclNorm_def]; exact norm_nonneg _

/-- Uniform Euclidean norm bound $\lVert \mathbf{p} \rVert_2 \le B_p$ on the joint price box
$\mathcal{P}$ when all lower price limits are nonnegative. -/
theorem euclNorm_le_priceNormBound {pMin pMax p : Fin N → ℝ}
    (hpMin : ∀ i, 0 ≤ pMin i) (hp : p ∈ jointPriceSet pMin pMax) :
    euclNorm p ≤ priceNormBound pMax := by
  rw [euclNorm_eq_sqrt_sum_sq, priceNormBound_def]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  obtain ⟨hlo, hhi⟩ := mem_priceSet_iff.mp (mem_jointPriceSet_iff.mp hp i)
  have hpi : 0 ≤ p i := (hpMin i).trans hlo
  nlinarith

/-- Nonemptiness of seller $i$'s admissible parameter set $\Theta_i$ in `BoundedParamSpace`. -/
lemma BoundedParamSpace.thetaSet_nonempty (B : BoundedParamSpace N) (i : Fin N) :
    (B.thetaSet i).Nonempty :=
  ⟨B.thetaTrue i, B.thetaTrue_mem i⟩

/-- Cauchy–Schwarz inequality $|\langle \mathbf{u}, \mathbf{v} \rangle| \le \lVert \mathbf{u}
\rVert_2 \lVert \mathbf{v} \rVert_2$ on `Fin N → ℝ`. -/
theorem abs_innerVec_le_mul_euclNorm (u v : Fin N → ℝ) :
    |innerVec u v| ≤ euclNorm u * euclNorm v := by
  have hinner : innerVec u v = inner ℝ (toEucl u) (toEucl v) := by
    rw [innerVec_def, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [toEucl_apply, toEucl_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hinner, euclNorm_def, euclNorm_def]
  exact abs_real_inner_le_norm (toEucl u) (toEucl v)

/-- Uniform single-index bound $|\langle \boldsymbol{\theta}, \mathbf{p} \rangle| \le
B_{\theta_i} B_p$ for $\boldsymbol{\theta} \in \Theta_i$ and $\mathbf{p} \in \mathcal{P}$. -/
theorem abs_innerVec_le_thetaBound_mul_priceNormBound (B : BoundedParamSpace N)
    {pMin pMax : Fin N → ℝ} (hpMin : ∀ i, 0 ≤ pMin i) (i : Fin N)
    {θ p : Fin N → ℝ} (hθ : θ ∈ B.thetaSet i) (hp : p ∈ jointPriceSet pMin pMax) :
    |innerVec θ p| ≤ B.thetaBound i * priceNormBound pMax :=
  (abs_innerVec_le_mul_euclNorm θ p).trans
    (mul_le_mul (B.thetaBound_spec i θ hθ) (euclNorm_le_priceNormBound hpMin hp)
      (euclNorm_nonneg p) (B.thetaBound_pos i).le)

/-- Continuity of `fun p ↦ innerVec θ p` for fixed `θ : Fin N → ℝ`. -/
private lemma continuous_innerVec_right (θ : Fin N → ℝ) :
    Continuous (fun p : Fin N → ℝ ↦ innerVec θ p) := by
  simp_rw [innerVec_def]; exact continuous_finsetSum _ fun _ _ ↦ by fun_prop

/-- Joint continuity of the Euclidean inner product $(\boldsymbol{\theta}, \mathbf{p}) \mapsto
\langle \boldsymbol{\theta}, \mathbf{p} \rangle$. -/
lemma continuous_innerVec :
    Continuous (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦ innerVec x.1 x.2) := by
  simp_rw [innerVec_def]; exact continuous_finsetSum _ fun _ _ ↦ by fun_prop

/-- Boundedness below of the single-index image over compact sets $\Theta \times \mathcal{P}$. -/
lemma bddBelow_innerVec_image {Θ P : Set (Fin N → ℝ)} (hΘ : IsCompact Θ) (hP : IsCompact P) :
    BddBelow ((fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦ innerVec x.1 x.2) '' (Θ ×ˢ P)) :=
  ((hΘ.prod hP).image continuous_innerVec).bddBelow

/-- Boundedness above of the single-index image over compact sets $\Theta \times \mathcal{P}$. -/
lemma bddAbove_innerVec_image {Θ P : Set (Fin N → ℝ)} (hΘ : IsCompact Θ) (hP : IsCompact P) :
    BddAbove ((fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦ innerVec x.1 x.2) '' (Θ ×ˢ P)) :=
  ((hΘ.prod hP).image continuous_innerVec).bddAbove

/-- Lower endpoint inequality $u^{\min} \le \langle \boldsymbol{\theta}, \mathbf{p} \rangle$
for $(\boldsymbol{\theta}, \mathbf{p}) \in \Theta \times \mathcal{P}$. -/
lemma indexMin_le_innerVec {Θ P : Set (Fin N → ℝ)} (hΘ : IsCompact Θ) (hP : IsCompact P)
    {θ p : Fin N → ℝ} (hθ : θ ∈ Θ) (hp : p ∈ P) :
    indexMin Θ P ≤ innerVec θ p := by
  rw [indexMin_def]
  exact csInf_le (bddBelow_innerVec_image hΘ hP) ⟨(θ, p), ⟨hθ, hp⟩, rfl⟩

/-- Upper endpoint inequality $\langle \boldsymbol{\theta}, \mathbf{p} \rangle \le u^{\max}$
for $(\boldsymbol{\theta}, \mathbf{p}) \in \Theta \times \mathcal{P}$. -/
lemma innerVec_le_indexMax {Θ P : Set (Fin N → ℝ)} (hΘ : IsCompact Θ) (hP : IsCompact P)
    {θ p : Fin N → ℝ} (hθ : θ ∈ Θ) (hp : p ∈ P) :
    innerVec θ p ≤ indexMax Θ P := by
  rw [indexMax_def]
  exact le_csSup (bddAbove_innerVec_image hΘ hP) ⟨(θ, p), ⟨hθ, hp⟩, rfl⟩

/-- Membership $\langle \boldsymbol{\theta}, \mathbf{p} \rangle \in \mathcal{U}$ for
$(\boldsymbol{\theta}, \mathbf{p}) \in \Theta \times \mathcal{P}$. -/
theorem innerVec_mem_indexInterval {Θ P : Set (Fin N → ℝ)} (hΘ : IsCompact Θ) (hP : IsCompact P)
    {θ p : Fin N → ℝ} (hθ : θ ∈ Θ) (hp : p ∈ P) :
    innerVec θ p ∈ indexInterval Θ P :=
  mem_indexInterval_iff.mpr ⟨indexMin_le_innerVec hΘ hP hθ hp, innerVec_le_indexMax hΘ hP hθ hp⟩

/-- Attainment of $u^{\min}$ on compact nonempty $\Theta \times \mathcal{P}$. -/
theorem exists_indexMin_attained {Θ P : Set (Fin N → ℝ)} (hΘc : IsCompact Θ) (hΘne : Θ.Nonempty)
    (hPc : IsCompact P) (hPne : P.Nonempty) :
    ∃ θ ∈ Θ, ∃ p ∈ P, innerVec θ p = indexMin Θ P := by
  have hne : ((fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦ innerVec x.1 x.2) '' (Θ ×ˢ P)).Nonempty :=
    (hΘne.prod hPne).image _
  obtain ⟨⟨θ, p⟩, ⟨hθ, hp⟩, heq⟩ := ((hΘc.prod hPc).image continuous_innerVec).sInf_mem hne
  rw [indexMin_def]; exact ⟨θ, hθ, p, hp, heq⟩

/-- Attainment of $u^{\max}$ on compact nonempty $\Theta \times \mathcal{P}$. -/
theorem exists_indexMax_attained {Θ P : Set (Fin N → ℝ)} (hΘc : IsCompact Θ) (hΘne : Θ.Nonempty)
    (hPc : IsCompact P) (hPne : P.Nonempty) :
    ∃ θ ∈ Θ, ∃ p ∈ P, innerVec θ p = indexMax Θ P := by
  have hne : ((fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦ innerVec x.1 x.2) '' (Θ ×ˢ P)).Nonempty :=
    (hΘne.prod hPne).image _
  obtain ⟨⟨θ, p⟩, ⟨hθ, hp⟩, heq⟩ := ((hΘc.prod hPc).image continuous_innerVec).sSup_mem hne
  rw [indexMax_def]; exact ⟨θ, hθ, p, hp, heq⟩

/-- Inclusion of the single-index domain $\mathcal{U}_i$ inside the symmetric ball-bound interval
$[-B_{\theta_i} B_p, B_{\theta_i} B_p]$. -/
theorem indexInterval_subset_Icc (B : BoundedParamSpace N) {pMin pMax : Fin N → ℝ}
    (hpMin : ∀ i, 0 ≤ pMin i) (hp : ∀ i, pMin i ≤ pMax i) (i : Fin N) :
    indexInterval (B.thetaSet i) (jointPriceSet pMin pMax) ⊆
      Set.Icc (-B.thetaBound i * priceNormBound pMax) (B.thetaBound i * priceNormBound pMax) := by
  intro u hu
  obtain ⟨hlo, hhi⟩ := mem_indexInterval_iff.mp hu
  obtain ⟨θ₁, hθ₁, p₁, hp₁, heq₁⟩ := exists_indexMin_attained
    (B.thetaSet_compact i) (B.thetaSet_nonempty i)
    (jointPriceSet_isCompact pMin pMax) (jointPriceSet_nonempty hp)
  obtain ⟨θ₂, hθ₂, p₂, hp₂, heq₂⟩ := exists_indexMax_attained
    (B.thetaSet_compact i) (B.thetaSet_nonempty i)
    (jointPriceSet_isCompact pMin pMax) (jointPriceSet_nonempty hp)
  have hb₁ := abs_le.mp (abs_innerVec_le_thetaBound_mul_priceNormBound B hpMin i hθ₁ hp₁)
  have hb₂ := abs_le.mp (abs_innerVec_le_thetaBound_mul_priceNormBound B hpMin i hθ₂ hp₂)
  exact ⟨by linarith [hb₁.1], by linarith [hb₂.2]⟩

/-- Domain restriction for `SmoothLink`: any `SmoothLink` on supersets $U_i \supseteq V_i$
restricts to $V_i$. -/
def SmoothLink.mono {U V : Fin N → Set ℝ} (hVU : ∀ i, V i ⊆ U i)
    (link : SmoothLink N U) : SmoothLink N V where
  cumulant := link.cumulant
  mu := link.mu
  demandBound := link.demandBound
  cMu := link.cMu
  lMu := link.lMu
  secondDerivBound := link.secondDerivBound
  cumulant_contDiff := link.cumulant_contDiff
  mu_contDiffOn := fun i ↦ (link.mu_contDiffOn i).mono (hVU i)
  mu_eq_deriv := link.mu_eq_deriv
  demandBound_pos := link.demandBound_pos
  cMu_pos := link.cMu_pos
  lMu_pos := link.lMu_pos
  secondDerivBound_pos := link.secondDerivBound_pos
  mu_nonneg_on i u hu := link.mu_nonneg_on i u (hVU i hu)
  mu_le_on i u hu := link.mu_le_on i u (hVU i hu)
  deriv_mu_ge_on i u hu := link.deriv_mu_ge_on i u (hVU i hu)
  abs_second_deriv_le_on i u hu := link.abs_second_deriv_le_on i u (hVU i hu)
  deriv_mu_nonneg := link.deriv_mu_nonneg
  deriv_mu_le := link.deriv_mu_le

/-- Restrict a `SmoothLink` verified on $[-B_{\theta_i} B_p, B_{\theta_i} B_p]$ to the exact
single-index domain $\mathcal{U}_i = [u_i^{\min}, u_i^{\max}]$. -/
noncomputable def SmoothLink.of_ball_bound (B : BoundedParamSpace N) {pMin pMax : Fin N → ℝ}
    (hpMin : ∀ i, 0 ≤ pMin i) (hp : ∀ i, pMin i ≤ pMax i)
    (link : SmoothLink N (fun i ↦
      Set.Icc (-B.thetaBound i * priceNormBound pMax) (B.thetaBound i * priceNormBound pMax))) :
    SmoothLink N (fun i ↦ indexInterval (B.thetaSet i) (jointPriceSet pMin pMax)) :=
  link.mono (indexInterval_subset_Icc B hpMin hp)

end DomainGeometry

/-! ### 2. Canonical Examples: Binary Response and Linear Regression Models -/

section CanonicalExamples

/-- Logistic cumulant $b(u) = \log(1 + e^u)$ for binary response (Example 2.1). -/
@[expose] noncomputable def logisticCumulant (u : ℝ) : ℝ :=
  Real.log (1 + Real.exp u)

/-- Unfolding formula for `logisticCumulant`. -/
lemma logisticCumulant_def (u : ℝ) : logisticCumulant u = Real.log (1 + Real.exp u) :=
  rfl

/-- Standard logistic inverse link function $\mu(u) = (1 + e^{-u})^{-1}$ (Example 2.1). -/
@[expose] noncomputable def logisticLink (u : ℝ) : ℝ :=
  1 / (1 + Real.exp (-u))

/-- Unfolding formula for `logisticLink`. -/
lemma logisticLink_def (u : ℝ) : logisticLink u = 1 / (1 + Real.exp (-u)) :=
  rfl

/-- Equivalent ratio form $\mu(u) = e^u / (1 + e^u)$ of the logistic link. -/
lemma logisticLink_eq_exp_div (u : ℝ) :
    logisticLink u = Real.exp u / (1 + Real.exp u) := by
  rw [logisticLink_def, Real.exp_neg]
  have hexp : Real.exp u ≠ 0 := Real.exp_ne_zero u
  have h1 : 1 + (Real.exp u)⁻¹ ≠ 0 := by positivity
  have h2 : 1 + Real.exp u ≠ 0 := by positivity
  field_simp; ring

/-- Strict positivity $0 < \mu(u)$ of the logistic link. -/
lemma logisticLink_pos (u : ℝ) : 0 < logisticLink u := by
  rw [logisticLink_def]; positivity

/-- Strict upper bound $\mu(u) < 1$ of the logistic link. -/
lemma logisticLink_lt_one (u : ℝ) : logisticLink u < 1 := by
  rw [logisticLink_def, div_lt_one (by positivity)]
  linarith [Real.exp_pos (-u)]

/-- Derivative of `logisticCumulant` at $u$ is `logisticLink u`. -/
lemma hasDerivAt_logisticCumulant (u : ℝ) :
    HasDerivAt logisticCumulant (logisticLink u) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp x) (Real.exp u) u :=
    (Real.hasDerivAt_exp u).const_add 1
  have h2 : HasDerivAt logisticCumulant (Real.exp u / (1 + Real.exp u)) u :=
    h1.log (by positivity)
  rwa [← logisticLink_eq_exp_div] at h2

/-- Pointwise derivative identity $b'(u) = \mu(u)$ for the logistic cumulant. -/
theorem deriv_logisticCumulant (u : ℝ) : deriv logisticCumulant u = logisticLink u :=
  (hasDerivAt_logisticCumulant u).deriv

/-- Derivative of `logisticLink` at $u$ is $\mu(u)(1 - \mu(u))$. -/
lemma hasDerivAt_logisticLink (u : ℝ) :
    HasDerivAt logisticLink (logisticLink u * (1 - logisticLink u)) u := by
  have hneg : HasDerivAt (fun x : ℝ ↦ -x) (-1) u := (hasDerivAt_id u).neg
  have hexp : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp (-x)) (-Real.exp (-u)) u := by
    simpa using ((Real.hasDerivAt_exp (-u)).comp u hneg).const_add 1
  have hinv : HasDerivAt (fun x : ℝ ↦ (1 + Real.exp (-x))⁻¹)
      (-(-Real.exp (-u)) / (1 + Real.exp (-u)) ^ 2) u :=
    hexp.inv (by positivity)
  have hfn : (fun x : ℝ ↦ (1 + Real.exp (-x))⁻¹) = logisticLink := by
    ext x; rw [logisticLink_def, one_div]
  rw [hfn] at hinv
  have hval : -(-Real.exp (-u)) / (1 + Real.exp (-u)) ^ 2 =
      logisticLink u * (1 - logisticLink u) := by
    rw [logisticLink_def]
    have hpos : 1 + Real.exp (-u) ≠ 0 := by positivity
    field_simp; ring
  rwa [hval] at hinv

/-- Pointwise derivative identity $\mu'(u) = \mu(u)(1 - \mu(u))$ for the logistic link. -/
theorem deriv_logisticLink (u : ℝ) :
    deriv logisticLink u = logisticLink u * (1 - logisticLink u) :=
  (hasDerivAt_logisticLink u).deriv

/-- Strict positivity $0 < \mu'(u)$ of the logistic link derivative. -/
lemma deriv_logisticLink_pos (u : ℝ) : 0 < deriv logisticLink u := by
  rw [deriv_logisticLink]
  exact mul_pos (logisticLink_pos u) (sub_pos.mpr (logisticLink_lt_one u))

/-- Sharp global Lipschitz bound $\mu'(u) \le 1/4$ for the logistic link. -/
theorem deriv_logisticLink_le_quarter (u : ℝ) : deriv logisticLink u ≤ 1 / 4 := by
  rw [deriv_logisticLink]
  nlinarith [sq_nonneg (logisticLink u - 1 / 2)]

/-- Second derivative of `logisticLink` at $u$. -/
lemma hasDerivAt_deriv_logisticLink (u : ℝ) :
    HasDerivAt (deriv logisticLink)
      (logisticLink u * (1 - logisticLink u) * (1 - 2 * logisticLink u)) u := by
  have hfn : deriv logisticLink = fun x ↦ logisticLink x * (1 - logisticLink x) :=
    funext deriv_logisticLink
  rw [hfn]
  have hp := hasDerivAt_logisticLink u
  have hq : HasDerivAt (fun x ↦ 1 - logisticLink x)
      (-(logisticLink u * (1 - logisticLink u))) u := by
    simpa using hp.const_sub 1
  convert hp.mul hq using 1; ring

/-- Pointwise second derivative identity for the logistic link. -/
theorem deriv_deriv_logisticLink (u : ℝ) :
    deriv (deriv logisticLink) u =
      logisticLink u * (1 - logisticLink u) * (1 - 2 * logisticLink u) :=
  (hasDerivAt_deriv_logisticLink u).deriv

/-- Second-derivative bound $|\mu''(u)| \le 1/4$ for the logistic link. -/
theorem abs_deriv_deriv_logisticLink_le_quarter (u : ℝ) :
    |deriv (deriv logisticLink) u| ≤ 1 / 4 := by
  rw [deriv_deriv_logisticLink, abs_mul]
  have h0 : 0 ≤ logisticLink u * (1 - logisticLink u) :=
    mul_nonneg (logisticLink_pos u).le (sub_nonneg.mpr (logisticLink_lt_one u).le)
  have h1 : logisticLink u * (1 - logisticLink u) ≤ 1 / 4 := by
    rw [← deriv_logisticLink]; exact deriv_logisticLink_le_quarter u
  have h2 : |1 - 2 * logisticLink u| ≤ 1 :=
    abs_le.mpr ⟨by linarith [logisticLink_lt_one u], by linarith [logisticLink_pos u]⟩
  rw [abs_of_nonneg h0]
  exact (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)).trans_eq (mul_one _)

/-- Smoothness of `logisticCumulant` of order 2 (`ContDiff ℝ 2`). -/
lemma contDiff_logisticCumulant : ContDiff ℝ 2 logisticCumulant :=
  (contDiff_const.add Real.contDiff_exp).log fun _ ↦ by positivity

/-- Smoothness of `logisticLink` of order 2 (`ContDiff ℝ 2`). -/
lemma contDiff_logisticLink : ContDiff ℝ 2 logisticLink :=
  contDiff_const.div (contDiff_const.add (Real.contDiff_exp.comp contDiff_neg)) fun _ ↦ by
    positivity

/-- Instantiation of `SmoothLink` for the logistic binary response model on any coordinate-wise
bounded domain $U_i \subseteq [a_i, b_i]$ (Example 2.1). -/
noncomputable def logisticSmoothLink {N : ℕ} {U : Fin N → Set ℝ} (a b : Fin N → ℝ)
    (hU : ∀ i, ∀ u ∈ U i, a i ≤ u ∧ u ≤ b i) :
    SmoothLink N U where
  cumulant := fun _ ↦ logisticCumulant
  mu := fun _ ↦ logisticLink
  demandBound := fun _ ↦ 1
  cMu := fun i ↦ logisticLink (a i) * (1 - logisticLink (b i))
  lMu := fun _ ↦ 1 / 4
  secondDerivBound := fun _ ↦ 1 / 4
  cumulant_contDiff := fun _ ↦ contDiff_logisticCumulant
  mu_contDiffOn := fun _ ↦ contDiff_logisticLink.contDiffOn
  mu_eq_deriv := fun _ u ↦ (deriv_logisticCumulant u).symm
  demandBound_pos := fun _ ↦ zero_lt_one
  cMu_pos := fun i ↦ mul_pos (logisticLink_pos (a i)) (sub_pos.mpr (logisticLink_lt_one (b i)))
  lMu_pos := fun _ ↦ by norm_num
  secondDerivBound_pos := fun _ ↦ by norm_num
  mu_nonneg_on := fun _ u _ ↦ (logisticLink_pos u).le
  mu_le_on := fun _ u _ ↦ (logisticLink_lt_one u).le
  deriv_mu_ge_on := fun i u hu ↦ by
    obtain ⟨hau, hub⟩ := hU i u hu
    rw [deriv_logisticLink]
    have hdiff : Differentiable ℝ logisticLink :=
      fun x ↦ (hasDerivAt_logisticLink x).differentiableAt
    have hmono : Monotone logisticLink :=
      monotone_of_deriv_nonneg hdiff fun x ↦ (deriv_logisticLink_pos x).le
    exact mul_le_mul (hmono hau) (sub_le_sub_left (hmono hub) 1)
      (sub_nonneg.mpr (logisticLink_lt_one (b i)).le) (logisticLink_pos u).le
  abs_second_deriv_le_on := fun _ u _ ↦ abs_deriv_deriv_logisticLink_le_quarter u
  deriv_mu_nonneg := fun _ u ↦ (deriv_logisticLink_pos u).le
  deriv_mu_le := fun _ u ↦ deriv_logisticLink_le_quarter u

@[simp] lemma logisticSmoothLink_cumulant {N : ℕ} {U : Fin N → Set ℝ} (a b : Fin N → ℝ)
    (hU : ∀ i, ∀ u ∈ U i, a i ≤ u ∧ u ≤ b i) :
    (logisticSmoothLink a b hU).cumulant = fun _ ↦ logisticCumulant := by rfl

@[simp] lemma logisticSmoothLink_mu {N : ℕ} {U : Fin N → Set ℝ} (a b : Fin N → ℝ)
    (hU : ∀ i, ∀ u ∈ U i, a i ≤ u ∧ u ≤ b i) :
    (logisticSmoothLink a b hU).mu = fun _ ↦ logisticLink := by rfl

@[simp] lemma logisticSmoothLink_demandBound {N : ℕ} {U : Fin N → Set ℝ} (a b : Fin N → ℝ)
    (hU : ∀ i, ∀ u ∈ U i, a i ≤ u ∧ u ≤ b i) :
    (logisticSmoothLink a b hU).demandBound = fun _ ↦ 1 := by rfl

@[simp] lemma logisticSmoothLink_cMu {N : ℕ} {U : Fin N → Set ℝ} (a b : Fin N → ℝ)
    (hU : ∀ i, ∀ u ∈ U i, a i ≤ u ∧ u ≤ b i) :
    (logisticSmoothLink a b hU).cMu = fun i ↦ logisticLink (a i) * (1 - logisticLink (b i)) := by
  rfl

@[simp] lemma logisticSmoothLink_lMu {N : ℕ} {U : Fin N → Set ℝ} (a b : Fin N → ℝ)
    (hU : ∀ i, ∀ u ∈ U i, a i ≤ u ∧ u ≤ b i) :
    (logisticSmoothLink a b hU).lMu = fun _ ↦ 1 / 4 := by rfl

@[simp] lemma logisticSmoothLink_secondDerivBound {N : ℕ} {U : Fin N → Set ℝ} (a b : Fin N → ℝ)
    (hU : ∀ i, ∀ u ∈ U i, a i ≤ u ∧ u ≤ b i) :
    (logisticSmoothLink a b hU).secondDerivBound = fun _ ↦ 1 / 4 := by rfl

/-- Algebraic coordinate shift identity $p_i - \langle \widetilde{\boldsymbol{\theta}}, \mathbf{p}
\rangle = \langle (-\widetilde{\boldsymbol{\theta}})[i \mapsto 1 - \widetilde{\theta}_i],
\mathbf{p} \rangle$ from Example 2.1 (`main.tex:236`). -/
theorem innerVec_update_neg {N : ℕ} (thetaTilde p : Fin N → ℝ) (i : Fin N) :
    innerVec (Function.update (-thetaTilde) i (1 - thetaTilde i)) p =
      p i - innerVec thetaTilde p := by
  rw [innerVec_def, innerVec_def,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  have herase :
      ∑ j ∈ Finset.univ.erase i, Function.update (-thetaTilde) i (1 - thetaTilde i) j * p j =
        -(∑ j ∈ Finset.univ.erase i, thetaTilde j * p j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), Pi.neg_apply]; ring
  rw [herase]; ring

/-- Valuation threshold link identity (Example 2.1, `main.tex:236`) under the survival sign
convention $\mathbb{P}(\delta \ge x) = \mu(-x)$ appropriate for an increasing link $\mu$: if
$v = \langle \widetilde{\boldsymbol{\theta}}, \mathbf{p} \rangle + \delta$, then
$\mathbb{P}(p_i \le v) = \mu(\langle \widetilde{\boldsymbol{\theta}}, \mathbf{p} \rangle - p_i)$.
-/
theorem prob_price_le_valuation_eq_logisticLink_neg {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (thetaTilde p : Fin N → ℝ) (i : Fin N) (δ : Ω → ℝ)
    (hsurv : ∀ x : ℝ, P {ω | x ≤ δ ω} = ENNReal.ofReal (logisticLink (-x))) :
    P {ω | p i ≤ innerVec thetaTilde p + δ ω} =
      ENNReal.ofReal
        (logisticLink (-innerVec (Function.update (-thetaTilde) i (1 - thetaTilde i)) p)) := by
  have hevent : {ω | p i ≤ innerVec thetaTilde p + δ ω} =
      {ω | innerVec (Function.update (-thetaTilde) i (1 - thetaTilde i)) p ≤ δ ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, innerVec_update_neg]; constructor <;> intro h <;> linarith
  rw [hevent, hsurv]

/-- Gaussian linear-regression cumulant $b(u) = \alpha_0 u + u^2 / 2$ (Example 2.2). -/
@[expose] noncomputable def linearCumulant (α₀ u : ℝ) : ℝ :=
  α₀ * u + u ^ 2 / 2

/-- Unfolding formula for `linearCumulant`. -/
lemma linearCumulant_def (α₀ u : ℝ) : linearCumulant α₀ u = α₀ * u + u ^ 2 / 2 :=
  rfl

/-- Affine inverse link function $\mu(u) = \alpha_0 + u$ (Example 2.2). -/
@[expose] def linearLink (α₀ u : ℝ) : ℝ :=
  α₀ + u

/-- Unfolding formula for `linearLink`. -/
lemma linearLink_def (α₀ u : ℝ) : linearLink α₀ u = α₀ + u :=
  rfl

/-- Derivative of `linearCumulant α₀` at $u$ is `linearLink α₀ u`. -/
lemma hasDerivAt_linearCumulant (α₀ u : ℝ) :
    HasDerivAt (linearCumulant α₀) (linearLink α₀ u) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ α₀ * x) (α₀ * 1) u := (hasDerivAt_id u).const_mul α₀
  have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) ((2 * u ^ 1) / 2) u :=
    (hasDerivAt_pow 2 u).div_const 2
  have hsum : HasDerivAt (fun x : ℝ ↦ α₀ * x + x ^ 2 / 2) (α₀ * 1 + (2 * u ^ 1) / 2) u :=
    h1.add h2
  convert hsum using 1
  · ext x; exact linearCumulant_def α₀ x
  · rw [linearLink_def]; ring

/-- Pointwise derivative identity $b'(u) = \alpha_0 + u$ for the linear cumulant. -/
theorem deriv_linearCumulant (α₀ u : ℝ) : deriv (linearCumulant α₀) u = linearLink α₀ u :=
  (hasDerivAt_linearCumulant α₀ u).deriv

/-- Derivative of `linearLink α₀` at $u$ is $1$. -/
lemma hasDerivAt_linearLink (α₀ u : ℝ) : HasDerivAt (linearLink α₀) 1 u := by
  have hfn : (fun x : ℝ ↦ α₀ + x) = linearLink α₀ := by ext x; rfl
  rw [← hfn]
  simpa using (hasDerivAt_id u).const_add α₀

/-- Pointwise first derivative $\mu'(u) = 1$ for the linear link. -/
theorem deriv_linearLink (α₀ u : ℝ) : deriv (linearLink α₀) u = 1 :=
  (hasDerivAt_linearLink α₀ u).deriv

/-- Pointwise second derivative $\mu''(u) = 0$ for the linear link. -/
theorem deriv_deriv_linearLink (α₀ u : ℝ) : deriv (deriv (linearLink α₀)) u = 0 := by
  have hfn : deriv (linearLink α₀) = fun _ ↦ (1 : ℝ) := funext (deriv_linearLink α₀)
  rw [hfn, deriv_const]

/-- Instantiation of `SmoothLink` for the linear regression model on any domain $U_i$ where
$0 \le \alpha_{i,0} + u \le B_i$ (Example 2.2). -/
noncomputable def linearSmoothLink {N : ℕ} {U : Fin N → Set ℝ} (α₀ B : Fin N → ℝ)
    (hB : ∀ i, 0 < B i)
    (hU : ∀ i, ∀ u ∈ U i, 0 ≤ linearLink (α₀ i) u ∧ linearLink (α₀ i) u ≤ B i) :
    SmoothLink N U where
  cumulant := fun i ↦ linearCumulant (α₀ i)
  mu := fun i ↦ linearLink (α₀ i)
  demandBound := B
  cMu := fun _ ↦ 1
  lMu := fun _ ↦ 1
  secondDerivBound := fun _ ↦ 1
  cumulant_contDiff := fun i ↦
    (contDiff_const.mul contDiff_id).add ((contDiff_id.pow 2).div_const 2)
  mu_contDiffOn := fun _ ↦ (contDiff_const.add contDiff_id).contDiffOn
  mu_eq_deriv := fun i u ↦ (deriv_linearCumulant (α₀ i) u).symm
  demandBound_pos := hB
  cMu_pos := fun _ ↦ zero_lt_one
  lMu_pos := fun _ ↦ zero_lt_one
  secondDerivBound_pos := fun _ ↦ zero_lt_one
  mu_nonneg_on := fun i u hu ↦ (hU i u hu).1
  mu_le_on := fun i u hu ↦ (hU i u hu).2
  deriv_mu_ge_on := fun i u _ ↦ by rw [deriv_linearLink]
  abs_second_deriv_le_on := fun i u _ ↦ by rw [deriv_deriv_linearLink, abs_zero]; exact zero_le_one
  deriv_mu_nonneg := fun i u ↦ by rw [deriv_linearLink]; exact zero_le_one
  deriv_mu_le := fun i u ↦ by rw [deriv_linearLink]

@[simp] lemma linearSmoothLink_cumulant {N : ℕ} {U : Fin N → Set ℝ} (α₀ B : Fin N → ℝ)
    (hB : ∀ i, 0 < B i)
    (hU : ∀ i, ∀ u ∈ U i, 0 ≤ linearLink (α₀ i) u ∧ linearLink (α₀ i) u ≤ B i) :
    (linearSmoothLink α₀ B hB hU).cumulant = fun i ↦ linearCumulant (α₀ i) := by rfl

@[simp] lemma linearSmoothLink_mu {N : ℕ} {U : Fin N → Set ℝ} (α₀ B : Fin N → ℝ)
    (hB : ∀ i, 0 < B i)
    (hU : ∀ i, ∀ u ∈ U i, 0 ≤ linearLink (α₀ i) u ∧ linearLink (α₀ i) u ≤ B i) :
    (linearSmoothLink α₀ B hB hU).mu = fun i ↦ linearLink (α₀ i) := by rfl

@[simp] lemma linearSmoothLink_demandBound {N : ℕ} {U : Fin N → Set ℝ} (α₀ B : Fin N → ℝ)
    (hB : ∀ i, 0 < B i)
    (hU : ∀ i, ∀ u ∈ U i, 0 ≤ linearLink (α₀ i) u ∧ linearLink (α₀ i) u ≤ B i) :
    (linearSmoothLink α₀ B hB hU).demandBound = B := by rfl

@[simp] lemma linearSmoothLink_cMu {N : ℕ} {U : Fin N → Set ℝ} (α₀ B : Fin N → ℝ)
    (hB : ∀ i, 0 < B i)
    (hU : ∀ i, ∀ u ∈ U i, 0 ≤ linearLink (α₀ i) u ∧ linearLink (α₀ i) u ≤ B i) :
    (linearSmoothLink α₀ B hB hU).cMu = fun _ ↦ 1 := by rfl

@[simp] lemma linearSmoothLink_lMu {N : ℕ} {U : Fin N → Set ℝ} (α₀ B : Fin N → ℝ)
    (hB : ∀ i, 0 < B i)
    (hU : ∀ i, ∀ u ∈ U i, 0 ≤ linearLink (α₀ i) u ∧ linearLink (α₀ i) u ≤ B i) :
    (linearSmoothLink α₀ B hB hU).lMu = fun _ ↦ 1 := by rfl

@[simp] lemma linearSmoothLink_secondDerivBound {N : ℕ} {U : Fin N → Set ℝ} (α₀ B : Fin N → ℝ)
    (hB : ∀ i, 0 < B i)
    (hU : ∀ i, ∀ u ∈ U i, 0 ≤ linearLink (α₀ i) u ∧ linearLink (α₀ i) u ≤ B i) :
    (linearSmoothLink α₀ B hB hU).secondDerivBound = fun _ ↦ 1 := by rfl

end CanonicalExamples

/-! ### 3. Conditional Sub-Gaussianity of Demand Noise (Lemma 2.5) -/

section SubGaussianNoise

variable {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {U : Fin N → Set ℝ} {thetaTrue : Fin N → (Fin N → ℝ)}

/-- Continuity of `link.mu i` deduced from `link.cumulant_contDiff i`. -/
private lemma smoothLink_continuous_mu (link : SmoothLink N U) (i : Fin N) :
    Continuous (link.mu i) := by
  have hfn : link.mu i = deriv (link.cumulant i) := funext (link.mu_eq_deriv i)
  rw [hfn]; exact (link.cumulant_contDiff i).continuous_deriv (by norm_num)

/-- Strong measurability of `ω ↦ link.mu i (innerVec (thetaTrue i) (M.price (t + 1) ω))`
with respect to `M.augFilt i t`. -/
private lemma smoothLink_mu_augFilt_measurable (link : SmoothLink N U)
    (M : CanonicalExpFamilyModel N mΩ P link.cumulant thetaTrue) (i : Fin N) (t : ℕ) :
    StronglyMeasurable[M.augFilt i t]
      (fun ω ↦ link.mu i (innerVec (thetaTrue i) (M.price (t + 1) ω))) :=
  ((smoothLink_continuous_mu link i).comp
    (continuous_innerVec_right (thetaTrue i))).comp_stronglyMeasurable
    (M.price_succ_measurable i t)

/-- Strong measurability of $\eta_i^{(t+1)}$ with respect to $\mathcal{F}_i^{(t+1)}$. -/
theorem demandNoise_stronglyMeasurable_augFilt (link : SmoothLink N U)
    (M : CanonicalExpFamilyModel N mΩ P link.cumulant thetaTrue) (i : Fin N) (t : ℕ) :
    StronglyMeasurable[M.augFilt i (t + 1)]
      (demandNoise link.mu thetaTrue M.price M.demand (t + 1) i) := by
  have hd_meas : StronglyMeasurable[M.augFilt i (t + 1)] (M.demand (t + 1) i) :=
    (M.demand_succ_measurable i t).mono (M.hist_le_aug i (t + 1))
  have hmu_meas : StronglyMeasurable[M.augFilt i (t + 1)]
      (fun ω ↦ link.mu i (innerVec (thetaTrue i) (M.price (t + 1) ω))) :=
    (smoothLink_mu_augFilt_measurable link M i t).mono ((M.augFilt i).mono' (Nat.le_succ t))
  have heq : demandNoise link.mu thetaTrue M.price M.demand (t + 1) i =
      fun ω ↦ M.demand (t + 1) i ω - link.mu i (innerVec (thetaTrue i) (M.price (t + 1) ω)) := by
    ext ω; exact demandNoise_def link.mu thetaTrue M.price M.demand (t + 1) i ω
  rw [heq]; exact hd_meas.sub hmu_meas

/-- Strong measurability of $\eta_i^{(t+1)}$ with respect to $\mathcal{H}_i^{(t+1)}$. -/
theorem demandNoise_stronglyMeasurable (link : SmoothLink N U)
    (M : CanonicalExpFamilyModel N mΩ P link.cumulant thetaTrue) (i : Fin N) (t : ℕ) :
    StronglyMeasurable[M.histFilt i (t + 1)]
      (demandNoise link.mu thetaTrue M.price M.demand (t + 1) i) := by
  have hmu_meas := (smoothLink_mu_augFilt_measurable link M i t).mono (M.aug_le_hist_succ i t)
  have heq : demandNoise link.mu thetaTrue M.price M.demand (t + 1) i =
      fun ω ↦ M.demand (t + 1) i ω - link.mu i (innerVec (thetaTrue i) (M.price (t + 1) ω)) := by
    ext ω; exact demandNoise_def link.mu thetaTrue M.price M.demand (t + 1) i ω
  rw [heq]; exact (M.demand_succ_measurable i t).sub hmu_meas

/-- Second-order cumulant remainder bound $b_i(w + \alpha) - b_i(w) - b_i'(w)\alpha \le
L_{\mu_i} \alpha^2 / 2$ for all $w, \alpha \in \mathbb{R}$. -/
private lemma cumulant_taylor_upper (link : SmoothLink N U) (i : Fin N) (w α : ℝ) :
    link.cumulant i (w + α) - link.cumulant i w - link.mu i w * α ≤ link.lMu i * α ^ 2 / 2 := by
  have hc2 : ContDiff ℝ 2 (link.cumulant i) := link.cumulant_contDiff i
  have hrem := TauCeti.abs_sub_taylorWithinEval_le (f := link.cumulant i) (n := 1)
    (M := link.lMu i) (x₀ := w) (x := w + α)
    (fun t _ ↦ hc2.contDiffAt)
    (fun t _ ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hfn : deriv (link.cumulant i) = link.mu i :=
        funext fun u ↦ (link.mu_eq_deriv i u).symm
      rw [hfn, abs_of_nonneg (link.deriv_mu_nonneg i t)]
      exact link.deriv_mu_le i t)
  have hpoly : taylorWithinEval (link.cumulant i) 1 Set.univ w (w + α) =
      link.cumulant i w + link.mu i w * α := by
    simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
      iteratedDeriv_one, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one, smul_eq_mul,
      link.mu_eq_deriv]
    ring
  rw [hpoly] at hrem
  have habs : link.lMu i * |(w + α) - w| ^ (1 + 1) / (Nat.factorial (1 + 1) : ℝ) =
      link.lMu i * α ^ 2 / 2 := by
    have hsub : (w + α) - w = α := by ring
    rw [hsub, sq_abs]; norm_num
  rw [habs] at hrem
  linarith [(abs_le.mp hrem).2]

private lemma expFamilyIntegrand_canonical_eq {b : Fin N → ℝ → ℝ}
    (M : CanonicalExpFamilyModel N mΩ P b thetaTrue) (i : Fin N) (w y : ℝ) :
    ProbabilityTheory.expFamilyIntegrand (fun z ↦ Real.exp (M.carrierLogDensity i z))
        (fun z (_ : Fin 1) ↦ z) (fun _ ↦ w) y =
      Real.exp (b i w) * Real.exp (y * w - b i w + M.carrierLogDensity i y) := by
  simp only [ProbabilityTheory.expFamilyIntegrand_apply, Fin.sum_univ_one]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1; ring

private lemma canonical_expFamilyPDFReal_eq {b : Fin N → ℝ → ℝ}
    (M : CanonicalExpFamilyModel N mΩ P b thetaTrue) (i : Fin N) (w : ℝ) :
    (fun _ : Fin 1 ↦ w) ∈ ProbabilityTheory.naturalParamDomain (M.refMeas i)
        (fun z ↦ Real.exp (M.carrierLogDensity i z)) (fun z (_ : Fin 1) ↦ z) ∧
      ∀ y : ℝ, ProbabilityTheory.expFamilyPDFReal (M.refMeas i)
          (fun z ↦ Real.exp (M.carrierLogDensity i z)) (fun z (_ : Fin 1) ↦ z)
          (fun _ ↦ w) y =
        Real.exp (y * w - b i w + M.carrierLogDensity i y) := by
  let a : ℝ → ℝ := fun z ↦ Real.exp (M.carrierLogDensity i z)
  let T : ℝ → Fin 1 → ℝ := fun z _ ↦ z
  have hfun : ProbabilityTheory.expFamilyIntegrand a T (fun _ ↦ w) =
      fun y ↦ Real.exp (b i w) * Real.exp (y * w - b i w + M.carrierLogDensity i y) :=
    funext (expFamilyIntegrand_canonical_eq M i w)
  have hint : Integrable (ProbabilityTheory.expFamilyIntegrand a T (fun _ ↦ w)) (M.refMeas i) := by
    rw [hfun]; exact (M.expFamily_integrable i w).const_mul (Real.exp (b i w))
  have hZ : ProbabilityTheory.partitionFn (M.refMeas i) a T (fun _ ↦ w) = Real.exp (b i w) := by
    rw [ProbabilityTheory.partitionFn_apply, hfun, integral_const_mul,
      M.expFamily_normalizing i w, mul_one]
  have hmem : (fun _ : Fin 1 ↦ w) ∈ ProbabilityTheory.naturalParamDomain (M.refMeas i) a T :=
    ⟨hint, hZ ▸ Real.exp_pos (b i w)⟩
  refine ⟨hmem, fun y ↦ ?_⟩
  rw [ProbabilityTheory.expFamilyPDFReal_apply, ProbabilityTheory.logPartition_apply, hZ,
    Real.log_exp]
  simp only [Fin.sum_univ_one, ← Real.exp_add]
  congr 1; ring

private lemma lintegral_exp_demandNoise_set_eq [IsFiniteMeasure P] (link : SmoothLink N U)
    (M : CanonicalExpFamilyModel N mΩ P link.cumulant thetaTrue) (i : Fin N) (t : ℕ) (α : ℝ)
    {A : Set Ω} (hA : MeasurableSet[M.augFilt i t] A) :
    ∫⁻ ω in A, ENNReal.ofReal
        (Real.exp (α * demandNoise link.mu thetaTrue M.price M.demand (t + 1) i ω)) ∂P =
      ∫⁻ ω in A, ENNReal.ofReal
        (Real.exp (link.cumulant i (innerVec (thetaTrue i) (M.price (t + 1) ω) + α) -
          link.cumulant i (innerVec (thetaTrue i) (M.price (t + 1) ω)) -
          link.mu i (innerVec (thetaTrue i) (M.price (t + 1) ω)) * α)) ∂P := by
  let m : MeasurableSpace Ω := M.augFilt i t
  let mProd : MeasurableSpace (Ω × ℝ) := @Prod.instMeasurableSpace Ω ℝ m _
  have hm : m ≤ mΩ := (M.augFilt i).le' t
  let μ₀ : Measure ℝ := M.refMeas i
  have : SigmaFinite μ₀ := M.refMeas_sigmaFinite i
  let a : ℝ → ℝ := fun z ↦ Real.exp (M.carrierLogDensity i z)
  let T : ℝ → Fin 1 → ℝ := fun z _ ↦ z
  let W : Ω → ℝ := fun ω ↦ innerVec (thetaTrue i) (M.price (t + 1) ω)
  have hW_meas : Measurable[m] W :=
    ((continuous_innerVec_right (thetaTrue i)).comp_stronglyMeasurable
      (M.price_succ_measurable i t)).measurable
  have hW1 : @Measurable (Ω × ℝ) ℝ mProd _ (fun p ↦ W p.1) :=
    @Measurable.comp (Ω × ℝ) Ω ℝ mProd m _ W Prod.fst hW_meas (@measurable_fst Ω ℝ m _)
  have ha_nn : ∀ z, 0 ≤ a z := fun z ↦ (Real.exp_pos _).le
  have hk_meas :
      Measurable[m] (fun ω ↦ ProbabilityTheory.expFamilyMeasure μ₀ a T (fun _ ↦ W ω)) := by
    refine @Measure.measurable_of_measurable_coe ℝ Ω _ m _ fun S hS ↦ ?_
    let g : Ω × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (Real.exp
      (p.2 * W p.1 - link.cumulant i (W p.1) + M.carrierLogDensity i p.2))
    have hg : @Measurable (Ω × ℝ) ℝ≥0∞ mProd _ g := ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp ((((@measurable_snd Ω ℝ m _).mul hW1).sub
        ((link.cumulant_contDiff i).continuous.measurable.comp hW1)).add
        ((M.carrierLogDensity_measurable i).comp (@measurable_snd Ω ℝ m _))))
    have hfn : (fun ω ↦ ProbabilityTheory.expFamilyMeasure μ₀ a T (fun _ ↦ W ω) S) =
        fun ω ↦ ∫⁻ y, (Set.univ ×ˢ S).indicator g (ω, y) ∂μ₀ := by
      ext ω
      rw [ProbabilityTheory.expFamilyMeasure_def, withDensity_apply _ hS, ← lintegral_indicator hS]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ S
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (Set.mk_mem_prod (Set.mem_univ _) hy)]
        dsimp only [μ₀, a, T]; rw [(canonical_expFamilyPDFReal_eq M i (W ω)).2 y]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem fun h ↦ hy (Set.mem_prod.mp h).2]
    rw [hfn]
    exact @Measurable.lintegral_prod_right Ω ℝ m _ μ₀ _ _
      (hg.indicator ((@MeasurableSet.univ Ω m).prod hS))
  let κ : Kernel[m] Ω ℝ :=
    ⟨fun ω ↦ ProbabilityTheory.expFamilyMeasure μ₀ a T (fun _ ↦ W ω), hk_meas⟩
  have : IsMarkovKernel κ := ⟨fun ω ↦
    ProbabilityTheory.isProbabilityMeasure_expFamilyMeasure ha_nn
      (canonical_expFamilyPDFReal_eq M i (W ω)).1⟩
  have : IsFiniteMeasure (P.trim hm) :=
    ⟨by rw [trim_measurableSet_eq hm MeasurableSet.univ]; exact measure_lt_top P Set.univ⟩
  have : IsFiniteMeasure ((P.trim hm) ⊗ₘ κ) :=
    ⟨by rw [Measure.compProd_apply_univ]; exact measure_lt_top (P.trim hm) Set.univ⟩
  let φ : Ω → Ω × ℝ := fun ω ↦ (ω, M.demand (t + 1) i ω)
  have hφ_meas : @Measurable Ω (Ω × ℝ) mΩ mProd φ := (measurable_id.mono hm le_rfl).prod
    (((M.demand_succ_measurable i t).mono ((M.histFilt i).le' (t + 1))).measurable)
  have hcomp_eq : (P.trim hm) ⊗ₘ κ = @Measure.map Ω (Ω × ℝ) mΩ mProd φ P := by
    refine @Measure.ext_prod Ω ℝ m _ _ _ _ fun {s} {r} hs hr ↦ ?_
    rw [@Measure.compProd_apply_prod Ω ℝ m _ (P.trim hm) κ _ _ s r hs hr,
      setLIntegral_trim hm (Kernel.measurable_coe κ hr) hs]
    change (∫⁻ ω in s, ProbabilityTheory.expFamilyMeasure (M.refMeas i)
      (fun z ↦ Real.exp (M.carrierLogDensity i z)) (fun z _ ↦ z)
      (fun _ ↦ innerVec (thetaTrue i) (M.price (t + 1) ω)) r ∂P) = _
    rw [← M.condLaw_eq_expFamilyMeasure i t s hs r hr,
      @Measure.map_apply Ω (Ω × ℝ) mΩ mProd P φ hφ_meas (s ×ˢ r) (hs.prod hr)]; rfl
  let F : Ω × ℝ → ℝ≥0∞ := fun p ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 *
    ENNReal.ofReal (Real.exp (α * (p.2 - link.mu i (W p.1))))
  have hF_meas : @Measurable (Ω × ℝ) ℝ≥0∞ mProd _ F :=
    ((measurable_one.indicator hA).comp (@measurable_fst Ω ℝ m _)).mul
      (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_const.mul
        ((@measurable_snd Ω ℝ m _).sub ((smoothLink_continuous_mu link i).measurable.comp hW1)))))
  have hmap_int : ∫⁻ p, F p ∂(@Measure.map Ω (Ω × ℝ) mΩ mProd φ P) =
      ∫⁻ ω in A, ENNReal.ofReal
        (Real.exp (α * demandNoise link.mu thetaTrue M.price M.demand (t + 1) i ω)) ∂P := by
    rw [@lintegral_map Ω (Ω × ℝ) mΩ mProd P F φ hF_meas hφ_meas, ← lintegral_indicator (hm _ hA)]
    exact lintegral_congr fun ω ↦ by by_cases hω : ω ∈ A <;> simp [F, φ, hω, demandNoise_def, W]
  have hcp_int : ∫⁻ p, F p ∂((P.trim hm) ⊗ₘ κ) =
      ∫⁻ ω in A, ENNReal.ofReal
        (Real.exp (link.cumulant i (W ω + α) - link.cumulant i (W ω) -
          link.mu i (W ω) * α)) ∂P := by
    rw [@Measure.lintegral_compProd Ω ℝ m _ (P.trim hm) κ _ _ F hF_meas]
    have hinner : ∀ ω : Ω, ∫⁻ y, F (ω, y) ∂(κ ω) = A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω *
        ENNReal.ofReal (Real.exp (link.cumulant i (W ω + α) - link.cumulant i (W ω) -
          link.mu i (W ω) * α)) := fun ω ↦ by
      have hm1 : Measurable fun y : ℝ ↦ ENNReal.ofReal (Real.exp (α * (y - link.mu i (W ω)))) :=
        by fun_prop
      let d_fn : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal
        (Real.exp (y * W ω - link.cumulant i (W ω) + M.carrierLogDensity i y))
      have hd_meas : Measurable d_fn := ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (((measurable_id.mul measurable_const).sub
          measurable_const).add (M.carrierLogDensity_measurable i)))
      have hk_eq : κ ω = μ₀.withDensity d_fn := by
        change ProbabilityTheory.expFamilyMeasure μ₀ a T (fun _ ↦ W ω) = _
        rw [ProbabilityTheory.expFamilyMeasure_def]
        congr 1; ext y; dsimp only [μ₀, a, T]; rw [(canonical_expFamilyPDFReal_eq M i (W ω)).2 y]
      have hprod : (fun y ↦ d_fn y * ENNReal.ofReal (Real.exp (α * (y - link.mu i (W ω))))) =
          fun y ↦ ENNReal.ofReal (Real.exp (link.cumulant i (W ω + α) - link.cumulant i (W ω) -
            link.mu i (W ω) * α)) * ENNReal.ofReal (Real.exp (y * (W ω + α) -
              link.cumulant i (W ω + α) + M.carrierLogDensity i y)) := funext fun y ↦ by
        simp only [d_fn, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
      have hm2 : Measurable fun y : ℝ ↦ ENNReal.ofReal
          (Real.exp (y * (W ω + α) - link.cumulant i (W ω + α) + M.carrierLogDensity i y)) :=
        ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (((measurable_id.mul measurable_const).sub measurable_const).add
            (M.carrierLogDensity_measurable i)))
      dsimp only [F]
      rw [lintegral_const_mul _ hm1]; congr 1
      rw [hk_eq, lintegral_withDensity_eq_lintegral_mul μ₀ hd_meas hm1, Pi.mul_def, hprod,
        lintegral_const_mul _ hm2, ← ofReal_integral_eq_lintegral_ofReal
          (M.expFamily_integrable i (W ω + α)) (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
        M.expFamily_normalizing i (W ω + α), ENNReal.ofReal_one, mul_one]
    simp_rw [hinner]
    let g : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal
      (Real.exp (link.cumulant i (W ω + α) - link.cumulant i (W ω) - link.mu i (W ω) * α))
    have hg_meas : Measurable[m] g := ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp
        ((((link.cumulant_contDiff i).continuous.measurable.comp (hW_meas.add measurable_const)).sub
          ((link.cumulant_contDiff i).continuous.measurable.comp hW_meas)).sub
          (((smoothLink_continuous_mu link i).measurable.comp hW_meas).mul measurable_const)))
    have hind : (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω * g ω) = A.indicator g := by
      ext ω; by_cases hω : ω ∈ A <;> simp [hω]
    rw [hind, lintegral_indicator hA, setLIntegral_trim hm hg_meas hA]
  rw [← hmap_int, ← hcomp_eq, hcp_int]

/-- Exponential moment integrability $\mathbb{E}[\exp(\alpha \eta_i^{(t+1)})] < \infty$ for all
$\alpha \in \mathbb{R}$, derived from `\eqref{eq:expon_model}` and `cumulant_taylor_upper`. -/
theorem integrable_exp_demandNoise [IsFiniteMeasure P] (link : SmoothLink N U)
    (M : CanonicalExpFamilyModel N mΩ P link.cumulant thetaTrue) (i : Fin N) (t : ℕ) (α : ℝ) :
    Integrable (fun ω ↦
      Real.exp (α * demandNoise link.mu thetaTrue M.price M.demand (t + 1) i ω)) P := by
  let f : Ω → ℝ := fun ω ↦
    Real.exp (α * demandNoise link.mu thetaTrue M.price M.demand (t + 1) i ω)
  have hf_meas : AEStronglyMeasurable f P :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul
      ((demandNoise_stronglyMeasurable_augFilt link M i t).mono
        ((M.augFilt i).le' (t + 1))).measurable)).aestronglyMeasurable
  have hlin : ∫⁻ ω, ‖f ω‖ₑ ∂P < ⊤ := by
    have hnorm : (fun ω ↦ ‖f ω‖ₑ) = fun ω ↦ ENNReal.ofReal (f ω) := by
      ext ω; rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]
    rw [hnorm, ← setLIntegral_univ]
    rw [lintegral_exp_demandNoise_set_eq link M i t α MeasurableSet.univ]
    have hle : ∫⁻ ω in Set.univ, ENNReal.ofReal
        (Real.exp (link.cumulant i (innerVec (thetaTrue i) (M.price (t + 1) ω) + α) -
          link.cumulant i (innerVec (thetaTrue i) (M.price (t + 1) ω)) -
          link.mu i (innerVec (thetaTrue i) (M.price (t + 1) ω)) * α)) ∂P ≤
        ∫⁻ _ in Set.univ, ENNReal.ofReal (Real.exp (link.lMu i * α ^ 2 / 2)) ∂P :=
      setLIntegral_mono' MeasurableSet.univ fun ω _ ↦ ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.mpr (cumulant_taylor_upper link i _ α))
    rw [setLIntegral_const] at hle
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P Set.univ))
  exact ⟨hf_meas, hlin⟩

/-- Integrability of $\eta_i^{(t+1)}$ deduced from exponential integrability at $\alpha = \pm 1$. -/
theorem integrable_demandNoise [IsFiniteMeasure P] (link : SmoothLink N U)
    (M : CanonicalExpFamilyModel N mΩ P link.cumulant thetaTrue) (i : Fin N) (t : ℕ) :
    Integrable (demandNoise link.mu thetaTrue M.price M.demand (t + 1) i) P := by
  have hmeas : AEStronglyMeasurable
      (demandNoise link.mu thetaTrue M.price M.demand (t + 1) i) P :=
    ((demandNoise_stronglyMeasurable_augFilt link M i t).mono
      ((M.augFilt i).le' (t + 1))).aestronglyMeasurable
  have hint1 := integrable_exp_demandNoise link M i t 1
  have hint2 := integrable_exp_demandNoise link M i t (-1)
  refine (hint1.add hint2).mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_le, Pi.add_apply]
  have hx1 := Real.add_one_le_exp (demandNoise link.mu thetaTrue M.price M.demand (t + 1) i ω)
  have hx2 := Real.add_one_le_exp (-demandNoise link.mu thetaTrue M.price M.demand (t + 1) i ω)
  have he1 : 0 ≤ Real.exp (1 * demandNoise link.mu thetaTrue M.price M.demand (t + 1) i ω) :=
    Real.exp_nonneg _
  have he2 : 0 ≤ Real.exp ((-1) * demandNoise link.mu thetaTrue M.price M.demand (t + 1) i ω) :=
    Real.exp_nonneg _
  simp only [one_mul, neg_mul] at he1 he2 ⊢
  constructor <;> linarith

/-- Elementary upper bound $\exp(u) \le 1 + 2u$ for $0 \le u \le 1 / 2$. -/
private lemma exp_le_one_add_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + 2 * u := by
  have h1u : 0 < 1 - u := by linarith
  have hprod1 : (1 - u) * Real.exp u ≤ 1 := by
    calc
      (1 - u) * Real.exp u ≤ Real.exp (-u) * Real.exp u :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-u)]) (Real.exp_nonneg u)
      _ = Real.exp (-u + u) := (Real.exp_add (-u) u).symm
      _ = 1 := by simp
  have hprod2 : 1 ≤ (1 - u) * (1 + 2 * u) := by nlinarith
  exact le_of_mul_le_mul_left (hprod1.trans hprod2) h1u

/-- Conditional Laplace transform identity (`main.tex:1048-1051`):
$\mathbb{E}[\exp(\alpha \eta_i^{(t+1)}) \mid \mathcal{F}_i^{(t)}] =
\exp(b_i(w_i^{(t+1)} + \alpha) - b_i(w_i^{(t+1)}) - \mu_i(w_i^{(t+1)}) \alpha)$ a.s. -/
theorem condExp_exp_demandNoise_augFilt_eq [IsFiniteMeasure P] (link : SmoothLink N U)
    (M : CanonicalExpFamilyModel N mΩ P link.cumulant thetaTrue) (i : Fin N) (t : ℕ) (α : ℝ) :
    P[fun ω ↦ Real.exp (α * demandNoise link.mu thetaTrue M.price M.demand (t + 1) i ω) |
        M.augFilt i t] =ᵐ[P]
      fun ω ↦ Real.exp (link.cumulant i (innerVec (thetaTrue i) (M.price (t + 1) ω) + α) -
        link.cumulant i (innerVec (thetaTrue i) (M.price (t + 1) ω)) -
        link.mu i (innerVec (thetaTrue i) (M.price (t + 1) ω)) * α) := by
  let hm := (M.augFilt i).le' t
  let g : Ω → ℝ := fun ω ↦ Real.exp
    (link.cumulant i (innerVec (thetaTrue i) (M.price (t + 1) ω) + α) -
      link.cumulant i (innerVec (thetaTrue i) (M.price (t + 1) ω)) -
      link.mu i (innerVec (thetaTrue i) (M.price (t + 1) ω)) * α)
  have hg_smeas : StronglyMeasurable[M.augFilt i t] g := by
    have hW_meas : Measurable[M.augFilt i t]
        (fun ω ↦ innerVec (thetaTrue i) (M.price (t + 1) ω)) :=
      ((continuous_innerVec_right (thetaTrue i)).comp_stronglyMeasurable
        (M.price_succ_measurable i t)).measurable
    exact (Real.continuous_exp.measurable.comp
      ((((link.cumulant_contDiff i).continuous.measurable.comp (hW_meas.add measurable_const)).sub
        ((link.cumulant_contDiff i).continuous.measurable.comp hW_meas)).sub
        (((smoothLink_continuous_mu link i).measurable.comp hW_meas).mul
          measurable_const))).stronglyMeasurable
  have hg_int : Integrable g P :=
    Integrable.of_bound (hg_smeas.mono hm).aestronglyMeasurable
      (Real.exp (link.lMu i * α ^ 2 / 2))
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (cumulant_taylor_upper link i _ α))
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm (integrable_exp_demandNoise link M i t α)
    (fun s _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_) hg_smeas.aestronglyMeasurable).symm
  have hlin := lintegral_exp_demandNoise_set_eq link M i t α hs
  have hint_lhs := (integrable_exp_demandNoise link M i t α).integrableOn (s := s)
  have hint_rhs := hg_int.integrableOn (s := s)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_lhs
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
    ← ofReal_integral_eq_lintegral_ofReal hint_rhs
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
    ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      (integral_nonneg fun _ ↦ (Real.exp_pos _).le)] at hlin
  exact hlin.symm

/-- Conditional sub-Gaussian MGF bound given $\mathcal{F}_i^{(t)}$ (`main.tex:1067`):
$\mathbb{E}[\exp(\alpha \eta_i^{(t+1)}) \mid \mathcal{F}_i^{(t)}] \le \exp(L_{\mu_i} \alpha^2 / 2)$
a.s. for all $\alpha \in \mathbb{R}$. -/
theorem condExp_exp_demandNoise_augFilt_le [IsFiniteMeasure P] (link : SmoothLink N U)
    (M : CanonicalExpFamilyModel N mΩ P link.cumulant thetaTrue) (i : Fin N) (t : ℕ) (α : ℝ) :
    P[fun ω ↦ Real.exp (α * demandNoise link.mu thetaTrue M.price M.demand (t + 1) i ω) |
        M.augFilt i t] ≤ᵐ[P]
      fun _ ↦ Real.exp (link.lMu i * α ^ 2 / 2) := by
  filter_upwards [condExp_exp_demandNoise_augFilt_eq link M i t α] with ω hω
  rw [hω]
  exact Real.exp_le_exp.mpr
    (cumulant_taylor_upper link i (innerVec (thetaTrue i) (M.price (t + 1) ω)) α)

/-- Conditional sub-Gaussian MGF bound given $\mathcal{H}_i^{(t)}$ (Lemma 2.5, `main.tex:270,
1071`):
$\mathbb{E}[\exp(\alpha \eta_i^{(t+1)}) \mid \mathcal{H}_i^{(t)}] \le \exp(L_{\mu_i} \alpha^2 / 2)$
a.s. for all $\alpha \in \mathbb{R}$. -/
theorem condExp_exp_demandNoise_histFilt_le [IsFiniteMeasure P] (link : SmoothLink N U)
    (M : CanonicalExpFamilyModel N mΩ P link.cumulant thetaTrue) (i : Fin N) (t : ℕ) (α : ℝ) :
    P[fun ω ↦ Real.exp (α * demandNoise link.mu thetaTrue M.price M.demand (t + 1) i ω) |
        M.histFilt i t] ≤ᵐ[P]
      fun _ ↦ Real.exp (link.lMu i * α ^ 2 / 2) := by
  have htower := condExp_condExp_of_le (μ := P) (m₀ := mΩ)
    (f := fun ω ↦ Real.exp (α * demandNoise link.mu thetaTrue M.price M.demand (t + 1) i ω))
    (M.hist_le_aug i t) ((M.augFilt i).le' t)
  have hmono : P[P[fun ω ↦
      Real.exp (α * demandNoise link.mu thetaTrue M.price M.demand (t + 1) i ω) |
      M.augFilt i t] | M.histFilt i t] ≤ᵐ[P]
    P[fun _ : Ω ↦ Real.exp (link.lMu i * α ^ 2 / 2) | M.histFilt i t] :=
    condExp_mono integrable_condExp (integrable_const _)
      (condExp_exp_demandNoise_augFilt_le link M i t α)
  rw [condExp_const ((M.histFilt i).le' t) _] at hmono
  exact htower.symm.trans_le hmono

/-- Conditional zero-mean property $\mathbb{E}[\eta_i^{(t+1)} \mid \mathcal{F}_i^{(t)}] = 0$ a.s.
(`main.tex:1034`). -/
theorem condExp_demandNoise_augFilt_eq_zero [IsFiniteMeasure P] (link : SmoothLink N U)
    (M : CanonicalExpFamilyModel N mΩ P link.cumulant thetaTrue) (i : Fin N) (t : ℕ) :
    P[demandNoise link.mu thetaTrue M.price M.demand (t + 1) i | M.augFilt i t] =ᵐ[P] 0 := by
  have hint_eta := integrable_demandNoise link M i t
  have hlin : ∀ α : ℝ,
      (fun _ : Ω ↦ (1 : ℝ)) + α • P[demandNoise link.mu thetaTrue M.price M.demand (t + 1) i |
        M.augFilt i t] ≤ᵐ[P]
      fun _ : Ω ↦ Real.exp (link.lMu i * α ^ 2 / 2) := by
    intro α
    have hexp_int := integrable_exp_demandNoise link M i t α
    have hpt : (fun _ : Ω ↦ (1 : ℝ)) +
        α • demandNoise link.mu thetaTrue M.price M.demand (t + 1) i ≤ᵐ[P]
        fun ω ↦ Real.exp (α * demandNoise link.mu thetaTrue M.price M.demand (t + 1) i ω) :=
      Eventually.of_forall fun ω ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith [Real.add_one_le_exp
          (α * demandNoise link.mu thetaTrue M.price M.demand (t + 1) i ω)]
    have hce := condExp_mono (m := M.augFilt i t)
      ((integrable_const (1 : ℝ)).add (hint_eta.smul α)) hexp_int hpt
    have hadd := condExp_add (integrable_const (1 : ℝ)) (hint_eta.smul α) (M.augFilt i t)
    have hsmul := condExp_smul (μ := P) (m₀ := mΩ) α
      (demandNoise link.mu thetaTrue M.price M.demand (t + 1) i) (M.augFilt i t)
    rw [condExp_const ((M.augFilt i).le' t) (1 : ℝ)] at hadd
    filter_upwards [hce, hadd, hsmul,
      condExp_exp_demandNoise_augFilt_le link M i t α] with ω h1 h2 h3 h4
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 ⊢; linarith
  have hall_pos : ∀ᵐ ω ∂P, ∀ n : ℕ,
      1 + (1 / (n + 1 : ℝ)) *
        P[demandNoise link.mu thetaTrue M.price M.demand (t + 1) i | M.augFilt i t] ω ≤
      Real.exp (link.lMu i * (1 / (n + 1 : ℝ)) ^ 2 / 2) :=
    ae_all_iff.mpr fun n ↦ by
      filter_upwards [hlin (1 / (n + 1 : ℝ))] with ω hω
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hω
  have hall_neg : ∀ᵐ ω ∂P, ∀ n : ℕ,
      1 + (-(1 / (n + 1 : ℝ))) *
        P[demandNoise link.mu thetaTrue M.price M.demand (t + 1) i | M.augFilt i t] ω ≤
      Real.exp (link.lMu i * (-(1 / (n + 1 : ℝ))) ^ 2 / 2) :=
    ae_all_iff.mpr fun n ↦ by
      filter_upwards [hlin (-(1 / (n + 1 : ℝ)))] with ω hω
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hω
  filter_upwards [hall_pos, hall_neg] with ω hpos hneg
  simp only [Pi.zero_apply]
  have hbound : ∀ (s : ℝ),
      (∀ n : ℕ, 1 + (1 / (n + 1 : ℝ)) * s ≤ Real.exp (link.lMu i * (1 / (n + 1 : ℝ)) ^ 2 / 2)) →
      s ≤ 0 := by
    intro s hs
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlMu : 0 < link.lMu i := link.lMu_pos i
    have hc : 0 < min (ε / link.lMu i) (1 / (link.lMu i + 1)) :=
      lt_min (div_pos hε hlMu) (one_div_pos.mpr (by linarith))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hc
    have hn1 : (0 : ℝ) < n + 1 := Nat.cast_add_one_pos n
    let step : ℝ := 1 / (n + 1 : ℝ)
    have hstep_pos : 0 < step := one_div_pos.mpr hn1
    have hstep_le1 : step ≤ 1 := div_le_one_of_le₀ (by linarith) hn1.le
    have hstep_lt1 : step < ε / link.lMu i := lt_of_lt_of_le hn (min_le_left _ _)
    have hstep_lt2 : step < 1 / (link.lMu i + 1) := lt_of_lt_of_le hn (min_le_right _ _)
    have hmul_lt1 : link.lMu i * step < 1 := by
      rw [lt_div_iff₀ (by linarith)] at hstep_lt2; nlinarith
    have hexp_le : Real.exp (link.lMu i * step ^ 2 / 2) ≤ 1 + link.lMu i * step ^ 2 := by
      linarith [exp_le_one_add_two_mul (by positivity : 0 ≤ link.lMu i * step ^ 2 / 2)
        (by nlinarith : link.lMu i * step ^ 2 / 2 ≤ 1 / 2)]
    have hstep_s : step * s ≤ step * (link.lMu i * step) := by
      have hsn := hs n; change 1 + step * s ≤ Real.exp (link.lMu i * step ^ 2 / 2) at hsn; nlinarith
    have hs_le : s ≤ link.lMu i * step := le_of_mul_le_mul_left hstep_s hstep_pos
    have hls_lt : link.lMu i * step < ε := by
      rw [mul_comm]; exact (lt_div_iff₀ hlMu).mp hstep_lt1
    linarith
  have h1 := hbound _ hpos
  have h2 := hbound (-P[demandNoise link.mu thetaTrue M.price M.demand (t + 1) i | M.augFilt i t] ω)
    fun n ↦ by simpa [neg_sq, mul_neg, neg_mul] using hneg n
  linarith

/-- Conditional zero-mean property $\mathbb{E}[\eta_i^{(t+1)} \mid \mathcal{H}_i^{(t)}] = 0$ a.s.
(`main.tex:1035`). -/
theorem condExp_demandNoise_histFilt_eq_zero [IsFiniteMeasure P] (link : SmoothLink N U)
    (M : CanonicalExpFamilyModel N mΩ P link.cumulant thetaTrue) (i : Fin N) (t : ℕ) :
    P[demandNoise link.mu thetaTrue M.price M.demand (t + 1) i | M.histFilt i t] =ᵐ[P] 0 := by
  have htower := condExp_condExp_of_le (μ := P) (m₀ := mΩ)
    (f := demandNoise link.mu thetaTrue M.price M.demand (t + 1) i)
    (M.hist_le_aug i t) ((M.augFilt i).le' t)
  have hzero : P[P[demandNoise link.mu thetaTrue M.price M.demand (t + 1) i | M.augFilt i t] |
      M.histFilt i t] =ᵐ[P] P[0 | M.histFilt i t] :=
    condExp_congr_ae (condExp_demandNoise_augFilt_eq_zero link M i t)
  rw [condExp_zero] at hzero
  exact htower.symm.trans hzero

/-- Conditional mean demand identity $\mathbb{E}[y_i^{(t+1)} \mid \mathcal{F}_i^{(t)}] =
\mu_i(\langle \boldsymbol{\theta}_{i,0}, \mathbf{p}^{(t+1)} \rangle)$ a.s. (`main.tex:231, 1037`).
-/
theorem condExp_demand_eq_mu [IsFiniteMeasure P] {pMin pMax : Fin N → ℝ}
    (B : BoundedParamSpace N) (link : SmoothLink N U)
    (hU : ∀ i, indexInterval (B.thetaSet i) (jointPriceSet pMin pMax) ⊆ U i)
    (M : CanonicalExpFamilyModel N mΩ P link.cumulant B.thetaTrue) (i : Fin N) (t : ℕ)
    (hp_mem : ∀ ω, M.price (t + 1) ω ∈ jointPriceSet pMin pMax) :
    P[fun ω ↦ M.demand (t + 1) i ω | M.augFilt i t] =ᵐ[P]
      fun ω ↦ link.mu i (innerVec (B.thetaTrue i) (M.price (t + 1) ω)) := by
  have hmu_meas := smoothLink_mu_augFilt_measurable link M i t
  have hint_mu : Integrable (fun ω ↦
      link.mu i (innerVec (B.thetaTrue i) (M.price (t + 1) ω))) P :=
    Integrable.of_bound (hmu_meas.mono ((M.augFilt i).le' t)).aestronglyMeasurable
      (link.demandBound i) (Eventually.of_forall fun ω ↦ by
        have hu : innerVec (B.thetaTrue i) (M.price (t + 1) ω) ∈ U i :=
          hU i (innerVec_mem_indexInterval (B.thetaSet_compact i)
            (jointPriceSet_isCompact pMin pMax) (B.thetaTrue_mem i) (hp_mem ω))
        rw [Real.norm_of_nonneg (link.mu_nonneg_on i _ hu)]
        exact link.mu_le_on i _ hu)
  have hint_eta := integrable_demandNoise link M i t
  have hsplit : (fun ω ↦ M.demand (t + 1) i ω) =
      demandNoise link.mu B.thetaTrue M.price M.demand (t + 1) i +
        fun ω ↦ link.mu i (innerVec (B.thetaTrue i) (M.price (t + 1) ω)) := by
    ext ω; simp only [Pi.add_apply, demandNoise_def]; ring
  rw [hsplit]
  have hadd := condExp_add hint_eta hint_mu (M.augFilt i t)
  have hpull := condExp_of_stronglyMeasurable ((M.augFilt i).le' t) hmu_meas hint_mu
  filter_upwards [hadd, condExp_demandNoise_augFilt_eq_zero link M i t] with ω h1 h2
  rw [h1, hpull, Pi.add_apply, h2, Pi.zero_apply, zero_add]

end SubGaussianNoise

/-! ### 4. Constrained Nash Equilibrium and Quadratic Revenue Curvature -/

section NashAndRevenueCurvature

variable {N : ℕ}

/-- Strong concavity quadratic optimality gap (`\eqref{ineq:strong_conc_star}`, `main.tex:644`):
$(\xi_i / 2)(y - \Gamma_i(\mathbf{p}_{-i}))^2 \le \mathrm{rev}_i(\Gamma_i(\mathbf{p}_{-i}) \mid
\mathbf{p}_{-i}) - \mathrm{rev}_i(y \mid \mathbf{p}_{-i})$ for any $y \in \mathcal{P}_i$. -/
theorem strong_concavity_revenue_gap
    {pMin pMax : Fin N → ℝ} {mu : Fin N → ℝ → ℝ} {thetaTrue : Fin N → (Fin N → ℝ)}
    (game : StrongConcaveContractionGame N pMin pMax mu thetaTrue)
    {i : Fin N} {p : Fin N → ℝ} (hp : p ∈ jointPriceSet pMin pMax)
    {y : ℝ} (hy : y ∈ priceSet pMin pMax i) :
    (game.xi i / 2) * (y - game.gamma i p) ^ 2 ≤
      unilateralRevenue mu thetaTrue i p (game.gamma i p) -
        unilateralRevenue mu thetaTrue i p y := by
  let f : ℝ → ℝ := unilateralRevenue mu thetaTrue i p
  let xStar : ℝ := game.gamma i p
  have hsc : StrongConcaveOn (priceSet pMin pMax i) (game.xi i) f :=
    game.rev_strongConcave i p hp
  have hbr := isBestResponseMap_iff.mp game.gamma_isBestResponse i p hp
  have hxStar : xStar ∈ priceSet pMin pMax i := hbr.mem
  have hmod_nonneg : 0 ≤ (game.xi i / 2) * (y - xStar) ^ 2 := by positivity [game.xi_pos i]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hc : 0 < min 1 (ε / ((game.xi i / 2) * (y - xStar) ^ 2 + 1)) :=
    lt_min zero_lt_one (div_pos hε (by linarith))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hc
  have hn1 : (0 : ℝ) < n + 1 := Nat.cast_add_one_pos n
  let step : ℝ := 1 / (n + 1 : ℝ)
  have hstep_pos : 0 < step := one_div_pos.mpr hn1
  have hstep_lt1 : step < 1 := lt_of_lt_of_le hn (min_le_left _ _)
  have ha : 0 ≤ 1 - step := by linarith
  have hb : 0 ≤ step := hstep_pos.le
  have hab : (1 - step) + step = 1 := by ring
  have hz_mem : (1 - step) • xStar + step • y ∈ priceSet pMin pMax i :=
    hsc.1 hxStar hy ha hb hab
  have hmax : f ((1 - step) • xStar + step • y) ≤ f xStar := by
    simpa only [f, unilateralRevenue_def] using hbr.le hz_mem
  simp only [smul_eq_mul] at hmax
  have hconc := hsc.2 hxStar hy ha hb hab
  simp only [smul_eq_mul] at hconc
  have hnorm : ‖xStar - y‖ ^ 2 = (y - xStar) ^ 2 := by rw [Real.norm_eq_abs, sq_abs]; ring
  rw [hnorm] at hconc
  have hstep_mul : step * ((1 - step) * (game.xi i / 2 * (y - xStar) ^ 2)) ≤
      step * (f xStar - f y) := by nlinarith
  have h1step : (1 - step) * (game.xi i / 2 * (y - xStar) ^ 2) ≤ f xStar - f y :=
    le_of_mul_le_mul_left hstep_mul hstep_pos
  have hstep_lt_eps : step < ε / ((game.xi i / 2) * (y - xStar) ^ 2 + 1) :=
    lt_of_lt_of_le hn (min_le_right _ _)
  have hstep_err : step * ((game.xi i / 2) * (y - xStar) ^ 2) < ε := by
    rw [lt_div_iff₀ (by linarith)] at hstep_lt_eps; nlinarith
  linarith

/-- Existence and uniqueness of a constrained pure Nash equilibrium on $\mathcal{P}$
(`\eqref{eq:NASH}`, `main.tex:312`) under uniform strong concavity and contraction of the joint
best-response operator $\boldsymbol{\Gamma}$. -/
theorem existsUnique_nashEquilibrium
    {pMin pMax : Fin N → ℝ} {mu : Fin N → ℝ → ℝ} {thetaTrue : Fin N → (Fin N → ℝ)}
    (game : StrongConcaveContractionGame N pMin pMax mu thetaTrue)
    (hp : ∀ i, pMin i ≤ pMax i) :
    ∃! pStar : Fin N → ℝ,
      GameTheory.IsNashEquilibriumOn (priceSet pMin pMax)
        (expectedRevenue mu thetaTrue) pStar := by
  let S : Set (EuclideanSpace ℝ (Fin N)) := toEucl '' jointPriceSet pMin pMax
  have htoEucl_cont : Continuous (toEucl : (Fin N → ℝ) → EuclideanSpace ℝ (Fin N)) := by
    have heq : (toEucl : (Fin N → ℝ) → EuclideanSpace ℝ (Fin N)) =
        (EuclideanSpace.equiv (Fin N) ℝ).symm := funext toEucl_def
    rw [heq]; exact (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous
  have hS_comp : IsCompact S := (jointPriceSet_isCompact pMin pMax).image htoEucl_cont
  have hS_complete : IsComplete S := hS_comp.isComplete
  let F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun x ↦ toEucl (jointBestResponse game.gamma (fun i ↦ x.ofLp i))
  have hofLp_toEucl : ∀ p : Fin N → ℝ, (fun i ↦ (toEucl p).ofLp i) = p := fun p ↦ by
    ext i; exact toEucl_apply p i
  have htoEucl_ofLp : ∀ x : EuclideanSpace ℝ (Fin N), toEucl (fun i ↦ x.ofLp i) = x := fun x ↦ by
    rw [toEucl_def]; exact (EuclideanSpace.equiv (Fin N) ℝ).symm_apply_apply x
  have hbr_map := isBestResponseMap_iff.mp game.gamma_isBestResponse
  have hMaps : Set.MapsTo F S S := by
    rintro x ⟨p, hp_mem, rfl⟩
    refine ⟨jointBestResponse game.gamma p, ?_, ?_⟩
    · rw [mem_jointPriceSet_iff]
      intro i; rw [jointBestResponse_apply]; exact (hbr_map i p hp_mem).mem
    · simp only [F, hofLp_toEucl]
  let K : ℝ≥0 := ⟨game.contractionConst, game.contractionConst_nonneg⟩
  have hK : K < 1 := game.contractionConst_lt_one
  have hContr : ContractingWith K (hMaps.restrict F S S) := by
    refine ⟨hK, fun x y ↦ ?_⟩
    obtain ⟨p, hp_mem, hxp⟩ := x.2
    obtain ⟨q, hq_mem, hyq⟩ := y.2
    have hFx : F x.1 = toEucl (jointBestResponse game.gamma p) := by
      simp only [F, ← hxp, hofLp_toEucl]
    have hFy : F y.1 = toEucl (jointBestResponse game.gamma q) := by
      simp only [F, ← hyq, hofLp_toEucl]
    change edist (⟨F x.1, hMaps x.2⟩ : ↥S) ⟨F y.1, hMaps y.2⟩ ≤ (K : ℝ≥0∞) * edist x y
    rw [Subtype.edist_eq, Subtype.edist_eq, edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (K.coe_nonneg)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdistF : dist (F x.1) (F y.1) =
        euclNorm (fun i ↦ jointBestResponse game.gamma p i - jointBestResponse game.gamma q i) := by
      rw [hFx, hFy, dist_eq_norm, euclNorm_def]
      congr 1; ext i; simp only [PiLp.sub_apply, toEucl_apply]
    have hdistxy : dist x.1 y.1 = euclNorm (fun i ↦ p i - q i) := by
      rw [← hxp, ← hyq, dist_eq_norm, euclNorm_def]
      congr 1; ext i; simp only [PiLp.sub_apply, toEucl_apply]
    rw [hdistF, hdistxy]
    exact game.gamma_contraction p hp_mem q hq_mem
  obtain ⟨p₀, hp₀⟩ := jointPriceSet_nonempty hp
  obtain ⟨xStar, hxStarS, hfp, _⟩ :=
    hContr.exists_fixedPoint' hS_complete hMaps (x := toEucl p₀) ⟨p₀, hp₀, rfl⟩ (edist_ne_top _ _)
  rw [Function.IsFixedPt] at hfp
  let pStar : Fin N → ℝ := fun i ↦ xStar.ofLp i
  have hpStar_eucl : toEucl pStar = xStar := htoEucl_ofLp xStar
  have hpStar_mem : pStar ∈ jointPriceSet pMin pMax := by
    obtain ⟨p, hp_mem, hxp⟩ := hxStarS
    have heq : pStar = p := by ext i; simp only [pStar, ← hxp, toEucl_apply]
    rwa [heq]
  have hpStar_br : ∀ i, pStar i = game.gamma i pStar := fun i ↦ by
    have hcoord : (F xStar).ofLp i = xStar.ofLp i := congrArg (fun v ↦ v.ofLp i) hfp
    simpa only [F, pStar, toEucl_apply, jointBestResponse_apply] using hcoord.symm
  refine ⟨pStar, ?_, ?_⟩
  · dsimp only
    rw [GameTheory.isNashEquilibriumOn_iff_forall_isBestResponseOn]
    intro i; rw [hpStar_br i]; exact hbr_map i pStar hpStar_mem
  · intro q hq
    have hq_mem : q ∈ jointPriceSet pMin pMax := mem_jointPriceSet_iff.mpr hq.mem
    have hq_br : ∀ i, q i = game.gamma i q := fun i ↦ by
      have hbr_q := GameTheory.isNashEquilibriumOn_iff_forall_isBestResponseOn.mp hq i
      have hbr_g := hbr_map i q hq_mem
      have hgap := strong_concavity_revenue_gap game hq_mem hbr_q.mem
      have hopt : unilateralRevenue mu thetaTrue i q (game.gamma i q) ≤
          unilateralRevenue mu thetaTrue i q (q i) := by
        simpa only [unilateralRevenue_def] using hbr_q.le hbr_g.mem
      have hsq : (game.xi i / 2) * (q i - game.gamma i q) ^ 2 ≤ 0 := by linarith
      have hsq0 : (q i - game.gamma i q) ^ 2 ≤ 0 :=
        nonpos_of_mul_nonpos_right hsq (half_pos (game.xi_pos i))
      nlinarith [sq_nonneg (q i - game.gamma i q)]
    have hFq : F (toEucl q) = toEucl q := by
      simp only [F, hofLp_toEucl]; congr 1; ext i; rw [jointBestResponse_apply, hq_br i]
    let qS : ↥S := ⟨toEucl q, ⟨q, hq_mem, rfl⟩⟩
    let xS : ↥S := ⟨xStar, hxStarS⟩
    have hle_edist : edist qS xS ≤ (K : ℝ≥0∞) * edist qS xS := by
      have h1 := hContr.2 qS xS
      change edist (⟨F (toEucl q), _⟩ : ↥S) ⟨F xStar, _⟩ ≤ (K : ℝ≥0∞) * edist qS xS at h1
      simpa only [hFq, hfp] using h1
    have hed0 : edist qS xS = 0 := by
      by_contra hne0
      have hpos : 0 < edist qS xS := pos_iff_ne_zero.mpr hne0
      have hlt : (K : ℝ≥0∞) * edist qS xS < 1 * edist qS xS := by
        rw [mul_comm (K : ℝ≥0∞) _, mul_comm (1 : ℝ≥0∞) _]
        exact ENNReal.mul_lt_mul_right hpos.ne' (edist_ne_top qS xS) (ENNReal.coe_lt_one_iff.mpr hK)
      rw [one_mul] at hlt; exact not_lt_of_ge hle_edist hlt
    have hq_eq_xStar : toEucl q = xStar := eq_of_edist_eq_zero hed0
    ext i
    have hi : (toEucl q).ofLp i = (toEucl pStar).ofLp i :=
      congrArg (fun v ↦ v.ofLp i) (hq_eq_xStar.trans hpStar_eucl.symm)
    simpa only [toEucl_apply] using hi

/-- Second-derivative curvature upper bound $C_{i,1} = 2 \bar{\beta}_i L_{\mu_i} +
\bar{\beta}_i^2 \bar{p}_i B_i''$ for seller $i$'s univariate revenue (`main.tex:812`). -/
@[expose] def revSecondDerivBound {U : Fin N → Set ℝ} (B : BoundedParamSpace N)
    (link : SmoothLink N U) (pMax : Fin N → ℝ) (i : Fin N) : ℝ :=
  2 * B.betaMax i * link.lMu i + B.betaMax i ^ 2 * pMax i * link.secondDerivBound i

/-- Unfolding formula for `revSecondDerivBound`. -/
lemma revSecondDerivBound_def {U : Fin N → Set ℝ} (B : BoundedParamSpace N)
    (link : SmoothLink N U) (pMax : Fin N → ℝ) (i : Fin N) :
    revSecondDerivBound B link pMax i =
      2 * B.betaMax i * link.lMu i + B.betaMax i ^ 2 * pMax i * link.secondDerivBound i :=
  rfl

/-- Nonnegativity of $C_{i,1}$ when $\bar{p}_i \ge 0$. -/
lemma revSecondDerivBound_nonneg {U : Fin N → Set ℝ} (B : BoundedParamSpace N)
    (link : SmoothLink N U) {pMax : Fin N → ℝ} {i : Fin N} (hpMax : 0 ≤ pMax i) :
    0 ≤ revSecondDerivBound B link pMax i := by
  rw [revSecondDerivBound_def]
  have hb : 0 ≤ B.betaMax i := (B.betaMin_pos i).le.trans (B.betaMin_le_betaMax i)
  have hl : 0 ≤ link.lMu i := (link.lMu_pos i).le
  have hs : 0 ≤ link.secondDerivBound i := (link.secondDerivBound_pos i).le
  positivity

theorem smoothness_revenue_upper_bound {U : Fin N → Set ℝ} {pMin pMax : Fin N → ℝ}
    (B : BoundedParamSpace N) (link : SmoothLink N U)
    (hU : ∀ i, indexInterval (B.thetaSet i) (jointPriceSet pMin pMax) ⊆ U i)
    (game : StrongConcaveContractionGame N pMin pMax link.mu B.thetaTrue)
    (hpMin : ∀ i, 0 ≤ pMin i) {i : Fin N} {p : Fin N → ℝ} (hp : p ∈ jointPriceSet pMin pMax)
    (hint : game.gamma i p ∈ Set.Ioo (pMin i) (pMax i))
    {y : ℝ} (hy : y ∈ priceSet pMin pMax i) :
    unilateralRevenue link.mu B.thetaTrue i p (game.gamma i p) -
      unilateralRevenue link.mu B.thetaTrue i p y ≤
        revSecondDerivBound B link pMax i * (game.gamma i p - y) ^ 2 := by
  let xStar : ℝ := game.gamma i p
  by_cases hxy : xStar = y
  · dsimp only [xStar] at hxy
    rw [hxy, sub_self, sub_self, sq, mul_zero, mul_zero]
  let θi : Fin N → ℝ := B.thetaTrue i
  let c₀ : ℝ := ∑ j ∈ Finset.univ.erase i, θi j * p j
  let u : ℝ → ℝ := fun x ↦ c₀ + θi i * x
  have hu_eq : ∀ x : ℝ, innerVec θi (Function.update p i x) = u x := fun x ↦ by
    rw [innerVec_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self, u, c₀]
    have herase : ∑ j ∈ Finset.univ.erase i, θi j * Function.update p i x j =
        ∑ j ∈ Finset.univ.erase i, θi j * p j :=
      Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [herase]; ring
  let g : ℝ → ℝ := fun x ↦ x * link.mu i (u x)
  have hg_eq : ∀ x : ℝ, unilateralRevenue link.mu B.thetaTrue i p x = g x := fun x ↦ by
    rw [unilateralRevenue_def, expectedRevenue_def, Function.update_self, hu_eq]
  obtain ⟨hθ_lo, hθ_hi⟩ := B.own_sensitivity_mem i θi (B.thetaTrue_mem i)
  have hθ_neg : θi i < 0 := lt_of_le_of_lt hθ_hi (neg_lt_zero.mpr (B.betaMin_pos i))
  have hup_mem : ∀ {z : ℝ}, z ∈ priceSet pMin pMax i → u z ∈ U i := fun {z} hz ↦ by
    have hpz_mem : Function.update p i z ∈ jointPriceSet pMin pMax := by
      rw [mem_jointPriceSet_iff]
      intro j
      by_cases hji : j = i
      · subst hji; simpa only [Function.update_self] using hz
      · rw [Function.update_of_ne hji]; exact mem_jointPriceSet_iff.mp hp j
    rw [← hu_eq z]
    exact hU i (innerVec_mem_indexInterval (B.thetaSet_compact i)
      (jointPriceSet_isCompact pMin pMax) (B.thetaTrue_mem i) hpz_mem)
  let S_open : Set ℝ := Set.Ioo (u (pMax i)) (u (pMin i))
  have hS_sub : S_open ⊆ U i := fun w ⟨hw_lo, hw_hi⟩ ↦ by
    let z : ℝ := (w - c₀) / θi i
    have hzw : u z = w := by dsimp only [u, z]; field_simp [hθ_neg.ne]; ring
    have hz_mem : z ∈ priceSet pMin pMax i := by
      have h1 : θi i * pMax i < θi i * z := by dsimp only [u] at hw_lo; linarith
      have h2 : θi i * z < θi i * pMin i := by dsimp only [u] at hw_hi; linarith
      have hz1 : z < pMax i := lt_of_mul_lt_mul_of_nonpos_left h1 hθ_neg.le
      have hz2 : pMin i < z := lt_of_mul_lt_mul_of_nonpos_left h2 hθ_neg.le
      exact mem_priceSet_iff.mpr ⟨hz2.le, hz1.le⟩
    exact hzw ▸ hup_mem hz_mem
  have hu_open : ∀ {x : ℝ}, x ∈ Set.Ioo (pMin i) (pMax i) → u x ∈ S_open := fun {x} hx ↦
    ⟨by dsimp only [u]; nlinarith [hx.2, hθ_neg], by dsimp only [u]; nlinarith [hx.1, hθ_neg]⟩
  have hmu_c2_open : ContDiffOn ℝ 2 (link.mu i) S_open := (link.mu_contDiffOn i).mono hS_sub
  have hmu_d1_open : ContDiffOn ℝ 1 (deriv (link.mu i)) S_open :=
    hmu_c2_open.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hderiv_u : ∀ x : ℝ, HasDerivAt u (θi i) x := fun x ↦ by
    simpa [u] using ((hasDerivAt_id x).const_mul (θi i)).const_add c₀
  have hderiv_g_open : ∀ {x : ℝ}, x ∈ Set.Ioo (pMin i) (pMax i) →
      HasDerivAt g (link.mu i (u x) + x * deriv (link.mu i) (u x) * θi i) x := fun {x} hx ↦ by
    have hca : ContDiffAt ℝ 2 (link.mu i) (u x) :=
      hmu_c2_open.contDiffAt (isOpen_Ioo.mem_nhds (hu_open hx))
    have hm : HasDerivAt (fun z ↦ link.mu i (u z)) (deriv (link.mu i) (u x) * θi i) x :=
      ((hca.differentiableAt (by norm_num)).hasDerivAt).comp x (hderiv_u x)
    exact (((hasDerivAt_id x).mul hm).congr_deriv (by simp; ring) :
      HasDerivAt g (link.mu i (u x) + x * deriv (link.mu i) (u x) * θi i) x)
  have hbr := isBestResponseMap_iff.mp game.gamma_isBestResponse i p hp
  have hxStar : xStar ∈ priceSet pMin pMax i := hbr.mem
  have hIoo_sub : Set.uIoo xStar y ⊆ Set.Ioo (pMin i) (pMax i) := fun z hz ↦ by
    obtain ⟨hy_lo, hy_hi⟩ := mem_priceSet_iff.mp hy
    rcases hz with ⟨hz_lo, hz_hi⟩
    exact ⟨lt_of_le_of_lt (le_inf hint.1.le hy_lo) hz_lo,
      lt_of_lt_of_le hz_hi (sup_le hint.2.le hy_hi)⟩
  have hu_c2 : ContDiff ℝ 2 u := contDiff_const.add (contDiff_const.mul contDiff_id)
  have hg_c2_uIcc : ContDiffOn ℝ 2 g (Set.uIcc xStar y) :=
    contDiffOn_id.mul ((link.mu_contDiffOn i).comp hu_c2.contDiffOn fun z hz ↦
      hup_mem ((priceSet_convex pMin pMax i).ordConnected.uIcc_subset hxStar hy hz))
  obtain ⟨z, hz_oo, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hxy hg_c2_uIcc
  have hz_Ioo : z ∈ Set.Ioo (pMin i) (pMax i) := hIoo_sub hz_oo
  have hderiv2_g : deriv (deriv g) z = 2 * θi i * deriv (link.mu i) (u z) +
      θi i ^ 2 * z * deriv (deriv (link.mu i)) (u z) := by
    have hca0 : ContDiffAt ℝ 2 (link.mu i) (u z) :=
      hmu_c2_open.contDiffAt (isOpen_Ioo.mem_nhds (hu_open hz_Ioo))
    have hca1 : ContDiffAt ℝ 1 (deriv (link.mu i)) (u z) :=
      hmu_d1_open.contDiffAt (isOpen_Ioo.mem_nhds (hu_open hz_Ioo))
    have h1 : HasDerivAt (fun x ↦ link.mu i (u x)) (deriv (link.mu i) (u z) * θi i) z :=
      ((hca0.differentiableAt (by norm_num)).hasDerivAt).comp z (hderiv_u z)
    have h2 : HasDerivAt (fun x ↦ deriv (link.mu i) (u x))
        (deriv (deriv (link.mu i)) (u z) * θi i) z :=
      ((hca1.differentiableAt (by norm_num)).hasDerivAt).comp z (hderiv_u z)
    have h3 : HasDerivAt (fun x ↦ x * deriv (link.mu i) (u x) * θi i)
        ((1 * deriv (link.mu i) (u z) +
          z * (deriv (deriv (link.mu i)) (u z) * θi i)) * θi i) z :=
      ((hasDerivAt_id z).mul h2).mul_const (θi i)
    have hsum : HasDerivAt (fun x ↦ link.mu i (u x) + x * deriv (link.mu i) (u x) * θi i)
        (2 * θi i * deriv (link.mu i) (u z) +
          θi i ^ 2 * z * deriv (deriv (link.mu i)) (u z)) z := by
      convert h1.add h3 using 1; ring
    have hev : deriv g =ᶠ[𝓝 z] fun x ↦ link.mu i (u x) + x * deriv (link.mu i) (u x) * θi i :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz_Ioo) fun x hx ↦
        (hderiv_g_open hx).deriv
    exact (hsum.congr_of_eventuallyEq hev).deriv
  have h2nd_bound : |iteratedDeriv 2 g z| ≤ revSecondDerivBound B link pMax i := by
    have hz_mem : z ∈ priceSet pMin pMax i := mem_priceSet_iff.mpr ⟨hz_Ioo.1.le, hz_Ioo.2.le⟩
    have hz_nonneg : 0 ≤ z := (hpMin i).trans hz_Ioo.1.le
    have hpMax_nonneg : 0 ≤ pMax i := hz_nonneg.trans hz_Ioo.2.le
    have hβ_nonneg : 0 ≤ B.betaMax i := (B.betaMin_pos i).le.trans (B.betaMin_le_betaMax i)
    have hθ_abs : |θi i| ≤ B.betaMax i := abs_le.mpr ⟨hθ_lo, by linarith [B.betaMin_pos i]⟩
    have hθ_sq : θi i ^ 2 ≤ B.betaMax i ^ 2 := by
      nlinarith [(abs_le.mp hθ_abs).1, (abs_le.mp hθ_abs).2]
    have hmu1_abs : |deriv (link.mu i) (u z)| ≤ link.lMu i := by
      rw [abs_of_nonneg (link.deriv_mu_nonneg i (u z))]; exact link.deriv_mu_le i (u z)
    have hmu2_abs : |deriv (deriv (link.mu i)) (u z)| ≤ link.secondDerivBound i :=
      link.abs_second_deriv_le_on i (u z) (hup_mem hz_mem)
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv2_g, revSecondDerivBound_def]
    calc
      |2 * θi i * deriv (link.mu i) (u z) +
          θi i ^ 2 * z * deriv (deriv (link.mu i)) (u z)|
        ≤ |2 * θi i * deriv (link.mu i) (u z)| +
            |θi i ^ 2 * z * deriv (deriv (link.mu i)) (u z)| := abs_add_le _ _
      _ = 2 * |θi i| * |deriv (link.mu i) (u z)| +
            θi i ^ 2 * z * |deriv (deriv (link.mu i)) (u z)| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos,
            abs_of_nonneg (sq_nonneg (θi i)), abs_of_nonneg hz_nonneg]
      _ ≤ 2 * B.betaMax i * link.lMu i +
            B.betaMax i ^ 2 * pMax i * link.secondDerivBound i := by
          have hz_le : z ≤ pMax i := hz_Ioo.2.le
          gcongr
  have hdiff_g : DifferentiableAt ℝ g xStar := (hderiv_g_open hint).differentiableAt
  have hmax_g : ∀ w ∈ priceSet pMin pMax i, g w ≤ g xStar := fun w hw ↦ by
    rw [← hg_eq w, ← hg_eq xStar, unilateralRevenue_def, unilateralRevenue_def]
    exact hbr.le hw
  have hderiv_zero : deriv g xStar = 0 := IsLocalMax.deriv_eq_zero <|
    Eventually.mono (isOpen_Ioo.mem_nhds hint) fun w hw ↦
      hmax_g w (mem_priceSet_iff.mpr (Set.Ioo_subset_Icc_self hw))
  have hd_within : derivWithin g (Set.uIcc xStar y) xStar = deriv g xStar :=
    (hdiff_g.hasDerivAt.hasDerivWithinAt).derivWithin
      ((uniqueDiffOn_uIcc hxy) xStar Set.left_mem_uIcc)
  have hpoly : taylorWithinEval g 1 (Set.uIcc xStar y) xStar y =
      g xStar + deriv g xStar * (y - xStar) := by
    simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one,
      Nat.factorial_zero, Nat.cast_one, zero_add, pow_one, smul_eq_mul, hd_within]
    ring
  rw [hpoly, hderiv_zero, zero_mul, add_zero] at hrem
  have hC1_nonneg : 0 ≤ revSecondDerivBound B link pMax i := by
    obtain ⟨hlo, hhi⟩ := mem_priceSet_iff.mp hy
    exact revSecondDerivBound_nonneg B link ((hpMin i).trans (hlo.trans hhi))
  have hsq : 0 ≤ revSecondDerivBound B link pMax i * (xStar - y) ^ 2 := by positivity
  have hfinal : g xStar - g y ≤ revSecondDerivBound B link pMax i * (xStar - y) ^ 2 := by
    rw [show (1 + 1 : ℕ) = 2 by rfl, Nat.factorial_two, Nat.cast_ofNat] at hrem
    have h1 : g xStar - g y = -(iteratedDeriv 2 g z * (y - xStar) ^ 2 / 2) := by linarith
    have habs_le : g xStar - g y ≤ |iteratedDeriv 2 g z| * (xStar - y) ^ 2 / 2 := by
      rw [h1]
      refine (neg_le_abs _).trans_eq ?_
      rw [abs_div, abs_mul, show |(2 : ℝ)| = 2 by norm_num,
        abs_of_nonneg (sq_nonneg (y - xStar)), show (y - xStar) ^ 2 = (xStar - y) ^ 2 by ring]
    calc
      g xStar - g y ≤ |iteratedDeriv 2 g z| * (xStar - y) ^ 2 / 2 := habs_le
      _ ≤ revSecondDerivBound B link pMax i * (xStar - y) ^ 2 / 2 := by gcongr
      _ ≤ revSecondDerivBound B link pMax i * (xStar - y) ^ 2 := half_le_self hsq
  rw [hg_eq xStar, hg_eq y]
  exact hfinal

end NashAndRevenueCurvature

end Papers.arxiv_2511_10718
