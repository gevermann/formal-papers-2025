module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Gheorghe, Adrian Petrușel,
   "Strict fixed point problem, stability results and retraction displacement condition for
   Picard operators", arXiv:2503.00207, https://arxiv.org/abs/2503.00207. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00207.Defs

/-!
# Main Results for Multivalued Ćirić Type Contractions

This module formalizes Section 2 ("Main results for multivalued Ćirić type contractions",
`main.tex` lines 142–372) of Cristina Gheorghe and Adrian Petrușel, *"Strict fixed point problem,
stability results and retraction displacement condition for Picard operators"* (`arXiv:2503.00207`):

- **Automatic boundedness and strict-fixed-point Hausdorff estimates**: every nonempty-valued (or
  nonempty-closed-valued) multivalued Ćirić contraction admitting a strict fixed point $x^*$ is
  automatically bounded-valued (`ciric_isNonemptyBoundedValued`, `ciric_isClosedBoundedValued`)
  and satisfies $H(T(x), \{x^*\}) \le \frac{\alpha + \beta}{1 - \gamma} d(x, x^*)$
  (`ciric_hausdorffDist_strictFixedPt_le`).
- **Theorem 2.1**: uniqueness of fixed and strict fixed points
  $\mathrm{Fix}(T) = \mathrm{SFix}(T) = \{x^*\}$
  (`ciric_fixedPoints_eq_strictFixedPoints_eq_singleton`), set-image contraction (`\label{eq}`,
  `ciric_hausdorffDist_setImage_le`), geometric decay of set iterates and multivalued Picard
  ($\mathcal{MP}$) convergence (`ciric_hausdorffDist_iterate_le_pow`,
  `ciric_tendsto_iterate_hausdorffEDist`, `ciric_tendsto_iterate_hausdorffDist`,
  `ciric_isMultivaluedPicard`), near-minimizer selection (`\label{dr}`,
  `exists_mem_dist_le_inv_mul_infDist`), pointwise strict-fixed-point displacement (`\label{st}`,
  `ciric_one_sub_mul_dist_le_one_add_mul_dist`), strong retraction-displacement
  (`ciric_dist_strictFixedPt_le_retraction_displacement`, `ciric_isPsiMultivaluedPicard`,
  `ciric_hasStrongRetractionDisplacement`), and a compiling counterexample on $\mathbb{R}$ refuting
  the literal $(1 - \alpha - \beta)\xi$ denominator when $\gamma > 0$
  (`ciric_retraction_displacement_literal_counterexample`).
- **Theorem 2.3**: well-posedness of the strict fixed point problem in the sense of Reich and
  Zaslavski (`ciric_dist_strictFixedPt_le_one_add_beta_div`, `ciric_isReichZaslavskiWellPosed`,
  `ciric_isMultivaluedWellPosed`).
- **Lemma 2.5 & Theorem 2.6**: the Cauchy–Toeplitz convolution lemma (`tendsto_cauchy_toeplitz`),
  one-step Ostrowski recurrence (`ciric_ostrowski_step_le`), and Ostrowski stability
  (`ciric_hasOstrowskiStability`).
- **Theorem 2.8, Theorem 2.10, Remark 2.11 & Theorem 2.14**: data dependence
  (`ciric_hasStrictDataDependence`), Ulam–Hyers stability (`ciric_isUlamHyersStable`), fixed-point
  data dependence (`ciric_data_dependence_for_fixedPoints`), and the multivalued strong
  quasi-contraction property (`ciric_isMultivaluedStrongQuasiContraction`).
- **Non-vacuous intended-domain witness**: the genuinely multivalued operator
  $T(x) = \overline{B}(0, |x|/4)$ on $\mathbb{R}$ (`isNonemptyClosedValued_closedBall_abs_div_four`,
  `zero_mem_strictFixedPoints_closedBall_abs_div_four`, `nontrivial_closedBall_abs_div_four_one`,
  `isMultivaluedCiricContraction_closedBall_abs_div_four`).

## Main declarations

- `Papers.arxiv_2503_00207.ciric_hausdorffEDist_strictFixedPt_ne_top`,
  `Papers.arxiv_2503_00207.ciric_hausdorffEDist_singleton_strictFixedPt_ne_top`,
  `Papers.arxiv_2503_00207.ciric_isNonemptyBoundedValued`,
  `Papers.arxiv_2503_00207.ciric_isClosedBoundedValued`,
  `Papers.arxiv_2503_00207.ciric_hausdorffDist_strictFixedPt_le`,
  `Papers.arxiv_2503_00207.ciric_infDist_strictFixedPt_le`,
  `Papers.arxiv_2503_00207.ciric_hausdorffEDist_strictFixedPt_le`
- `Papers.arxiv_2503_00207.ciric_multivaluedFixedPoints_eq_singleton`,
  `Papers.arxiv_2503_00207.ciric_strictMultivaluedFixedPoints_eq_singleton`,
  `Papers.arxiv_2503_00207.ciric_fixedPoints_eq_strictFixedPoints_eq_singleton`,
  `Papers.arxiv_2503_00207.ciric_fixedPoints_eq_singleton_of_closedValued`
- `Papers.arxiv_2503_00207.ciric_hausdorffEDist_setImage_le`,
  `Papers.arxiv_2503_00207.ciric_hausdorffDist_setImage_le`,
  `Papers.arxiv_2503_00207.ciric_hausdorffEDist_iterate_le_pow`,
  `Papers.arxiv_2503_00207.ciric_hausdorffDist_iterate_le_pow`,
  `Papers.arxiv_2503_00207.ciric_tendsto_iterate_hausdorffDist`,
  `Papers.arxiv_2503_00207.ciric_tendsto_iterate_hausdorffEDist`,
  `Papers.arxiv_2503_00207.ciric_isMultivaluedPicard`,
  `Papers.arxiv_2503_00207.ciric_isMultivaluedPicard_of_closedValued`
- `Papers.arxiv_2503_00207.exists_mem_dist_le_inv_mul_infDist`,
  `Papers.arxiv_2503_00207.ciric_one_sub_mul_dist_le_one_add_mul_dist`,
  `Papers.arxiv_2503_00207.ciric_dist_strictFixedPt_le_retraction_displacement`,
  `Papers.arxiv_2503_00207.ciric_dist_strictFixedPt_le_retraction_displacement_gamma_zero`,
  `Papers.arxiv_2503_00207.ciric_isPsiMultivaluedPicard`,
  `Papers.arxiv_2503_00207.ciric_hasStrongRetractionDisplacement`,
  `Papers.arxiv_2503_00207.ciric_retraction_displacement_literal_counterexample`
- `Papers.arxiv_2503_00207.ciric_dist_strictFixedPt_le_one_add_beta_div`,
  `Papers.arxiv_2503_00207.ciric_isReichZaslavskiWellPosed`,
  `Papers.arxiv_2503_00207.ciric_isReichZaslavskiWellPosed_of_nonemptyValued`,
  `Papers.arxiv_2503_00207.ciric_isMultivaluedWellPosed`
- `Papers.arxiv_2503_00207.tendsto_cauchy_toeplitz_of_nonneg`,
  `Papers.arxiv_2503_00207.tendsto_cauchy_toeplitz`,
  `Papers.arxiv_2503_00207.ciric_ostrowski_step_le`,
  `Papers.arxiv_2503_00207.ciric_hasOstrowskiStability`,
  `Papers.arxiv_2503_00207.ciric_hasOstrowskiStability_of_closedValued`
- `Papers.arxiv_2503_00207.ciric_strictDataDependence_of_xi`,
  `Papers.arxiv_2503_00207.ciric_hasStrictDataDependence`,
  `Papers.arxiv_2503_00207.ciric_isUlamHyersStable`,
  `Papers.arxiv_2503_00207.ciric_data_dependence_for_fixedPoints`,
  `Papers.arxiv_2503_00207.ciric_isMultivaluedStrongQuasiContraction`
- `Papers.arxiv_2503_00207.isNonemptyClosedValued_closedBall_abs_div_four`,
  `Papers.arxiv_2503_00207.zero_mem_strictFixedPoints_closedBall_abs_div_four`,
  `Papers.arxiv_2503_00207.nontrivial_closedBall_abs_div_four_one`,
  `Papers.arxiv_2503_00207.isMultivaluedCiricContraction_closedBall_abs_div_four`
-/

public section

namespace Papers.arxiv_2503_00207

open Bornology Filter Function Metric Set
open scoped ENNReal NNReal Topology

/-! ### Automatic Boundedness and Contraction Estimates Around a Strict Fixed Point -/

section StrictFixedPointEstimates

variable {X : Type*} [PseudoMetricSpace X] {α β γ : ℝ} {T : X → Set X} {x_star : X}

private lemma ciric_alpha_nonneg (hC : IsMultivaluedCiricContraction α β γ T) : 0 ≤ α :=
  (isMultivaluedCiricContraction_iff.mp hC).1

private lemma ciric_beta_nonneg (hC : IsMultivaluedCiricContraction α β γ T) : 0 ≤ β :=
  (isMultivaluedCiricContraction_iff.mp hC).2.1

private lemma ciric_gamma_nonneg (hC : IsMultivaluedCiricContraction α β γ T) : 0 ≤ γ :=
  (isMultivaluedCiricContraction_iff.mp hC).2.2.1

private lemma ciric_sum_lt_one (hC : IsMultivaluedCiricContraction α β γ T) : α + β + γ < 1 :=
  (isMultivaluedCiricContraction_iff.mp hC).2.2.2.1

private lemma ciric_one_sub_sum_pos (hC : IsMultivaluedCiricContraction α β γ T) :
    0 < 1 - α - β - γ := by linarith [ciric_sum_lt_one hC]

private lemma ciric_one_sub_gamma_pos (hC : IsMultivaluedCiricContraction α β γ T) :
    0 < 1 - γ := by linarith [ciric_alpha_nonneg hC, ciric_beta_nonneg hC, ciric_sum_lt_one hC]

private lemma ciric_ratio_nonneg (hC : IsMultivaluedCiricContraction α β γ T) :
    0 ≤ (α + β) / (1 - γ) :=
  div_nonneg (add_nonneg (ciric_alpha_nonneg hC) (ciric_beta_nonneg hC))
    (ciric_one_sub_gamma_pos hC).le

private lemma ciric_ratio_lt_one (hC : IsMultivaluedCiricContraction α β γ T) :
    (α + β) / (1 - γ) < 1 := by
  rw [div_lt_one (ciric_one_sub_gamma_pos hC)]; linarith [ciric_sum_lt_one hC]

/-- If $x^* \in \mathrm{SFix}(T)$ and $T$ satisfies the multivalued Ćirić contraction inequality,
then $H_e(T(x), \{x^*\}) \ne \top$ for every $x \in X$. -/
theorem ciric_hausdorffEDist_strictFixedPt_ne_top
    (hx_star : x_star ∈ Function.strictMultivaluedFixedPoints T)
    (hC : IsMultivaluedCiricContraction α β γ T) (x : X) :
    Metric.hausdorffEDist (T x) {x_star} ≠ ⊤ := by
  rw [← Function.mem_strictMultivaluedFixedPoints.mp hx_star]
  exact hC.hausdorffEDist_ne_top x x_star

/-- Symmetric form $H_e(\{x^*\}, T(x)) \ne \top$ around a strict fixed point $x^*$. -/
theorem ciric_hausdorffEDist_singleton_strictFixedPt_ne_top
    (hx_star : x_star ∈ Function.strictMultivaluedFixedPoints T)
    (hC : IsMultivaluedCiricContraction α β γ T) (x : X) :
    Metric.hausdorffEDist {x_star} (T x) ≠ ⊤ := by
  rw [Metric.hausdorffEDist_comm]; exact ciric_hausdorffEDist_strictFixedPt_ne_top hx_star hC x

/-- Every nonempty-valued multivalued Ćirić contraction admitting a strict fixed point $x^*$ is
automatically bounded-valued ($T : X \to P_b(X)$). -/
theorem ciric_isNonemptyBoundedValued (hT : IsNonemptyValued T)
    (hx_star : x_star ∈ Function.strictMultivaluedFixedPoints T)
    (hC : IsMultivaluedCiricContraction α β γ T) : IsNonemptyBoundedValued T :=
  isNonemptyBoundedValued_iff.mpr fun x ↦ ⟨hT.nonempty x,
    Metric.isBounded_of_hausdorffEDist_singleton_ne_top
      (ciric_hausdorffEDist_singleton_strictFixedPt_ne_top hx_star hC x)⟩

/-- Every nonempty-closed-valued multivalued Ćirić contraction admitting a strict fixed point
$x^*$ is automatically closed-bounded-valued ($T : X \to CB(X)$). -/
theorem ciric_isClosedBoundedValued (hT : Metric.IsNonemptyClosedValued T)
    (hx_star : x_star ∈ Function.strictMultivaluedFixedPoints T)
    (hC : IsMultivaluedCiricContraction α β γ T) : Metric.IsClosedBoundedValued T :=
  Metric.isClosedBoundedValued_iff.mpr fun x ↦ Metric.isClosedBounded_iff.mpr
    ⟨hT.nonempty x, hT.isClosed x, Metric.isBounded_of_hausdorffEDist_singleton_ne_top
      (ciric_hausdorffEDist_singleton_strictFixedPt_ne_top hx_star hC x)⟩

/-- Point-to-singleton Pompeiu–Hausdorff contraction estimate around a strict fixed point $x^*$:
$H(T(x), \{x^*\}) \le \frac{\alpha + \beta}{1 - \gamma} d(x, x^*)$. -/
theorem ciric_hausdorffDist_strictFixedPt_le
    (hx_star : x_star ∈ Function.strictMultivaluedFixedPoints T)
    (hC : IsMultivaluedCiricContraction α β γ T) (x : X) :
    Metric.hausdorffDist (T x) {x_star} ≤ ((α + β) / (1 - γ)) * dist x x_star := by
  have h1γ : 0 < 1 - γ := ciric_one_sub_gamma_pos hC
  have hγ : 0 ≤ γ := ciric_gamma_nonneg hC
  have htx : T x_star = {x_star} := Function.mem_strictMultivaluedFixedPoints.mp hx_star
  have hfin := ciric_hausdorffEDist_singleton_strictFixedPt_ne_top hx_star hC x
  have hinf : Metric.infDist x_star (T x) ≤ Metric.hausdorffDist (T x) {x_star} := by
    rw [Metric.hausdorffDist_comm]
    exact infDist_le_hausdorffDist_of_mem (mem_singleton x_star) hfin
  have hstep : Metric.hausdorffDist (T x) {x_star} ≤
      α * dist x x_star + β * dist x x_star + γ * Metric.infDist x_star (T x) := by
    have hle := hC.hausdorffDist_le x x_star; rwa [htx, Metric.infDist_singleton] at hle
  rw [div_mul_eq_mul_div, le_div_iff₀ h1γ]; nlinarith

/-- Gap distance contraction estimate around a strict fixed point $x^*$:
$D(x^*, T(x)) \le \frac{\alpha + \beta}{1 - \gamma} d(x, x^*)$. -/
theorem ciric_infDist_strictFixedPt_le
    (hx_star : x_star ∈ Function.strictMultivaluedFixedPoints T)
    (hC : IsMultivaluedCiricContraction α β γ T) (x : X) :
    Metric.infDist x_star (T x) ≤ ((α + β) / (1 - γ)) * dist x x_star := by
  have hfin := ciric_hausdorffEDist_singleton_strictFixedPt_ne_top hx_star hC x
  calc Metric.infDist x_star (T x)
      ≤ Metric.hausdorffDist {x_star} (T x) :=
        infDist_le_hausdorffDist_of_mem (mem_singleton x_star) hfin
    _ = Metric.hausdorffDist (T x) {x_star} := Metric.hausdorffDist_comm
    _ ≤ ((α + β) / (1 - γ)) * dist x x_star := ciric_hausdorffDist_strictFixedPt_le hx_star hC x

/-- Extended Pompeiu–Hausdorff contraction estimate around a strict fixed point $x^*$:
$H_e(T(x), \{x^*\}) \le \mathrm{ofReal}\!\left(\frac{\alpha + \beta}{1 - \gamma}
d(x, x^*)\right)$. -/
theorem ciric_hausdorffEDist_strictFixedPt_le
    (hx_star : x_star ∈ Function.strictMultivaluedFixedPoints T)
    (hC : IsMultivaluedCiricContraction α β γ T) (x : X) :
    Metric.hausdorffEDist (T x) {x_star} ≤
      ENNReal.ofReal (((α + β) / (1 - γ)) * dist x x_star) := by
  rw [← ENNReal.ofReal_toReal (ciric_hausdorffEDist_strictFixedPt_ne_top hx_star hC x)]
  exact ENNReal.ofReal_le_ofReal (ciric_hausdorffDist_strictFixedPt_le hx_star hC x)

end StrictFixedPointEstimates

/-! ### Theorem 2.1: Uniqueness of Fixed Points, Picard Convergence, and Retraction-Displacement -/

section Theorem21

variable {X : Type*}

/-- If $x^* \in \mathrm{SFix}(T)$ and $T$ satisfies the multivalued Ćirić contraction inequality
on a metric space, then $\mathrm{Fix}(T) = \{x^*\}$. -/
theorem ciric_multivaluedFixedPoints_eq_singleton [MetricSpace X] {α β γ : ℝ} {T : X → Set X}
    {x_star : X} (hx_star : x_star ∈ Function.strictMultivaluedFixedPoints T)
    (hC : IsMultivaluedCiricContraction α β γ T) :
    Function.multivaluedFixedPoints T = {x_star} := by
  ext x; rw [Function.mem_multivaluedFixedPoints, mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun h ↦ h ▸
    Function.strictMultivaluedFixedPoints_subset_multivaluedFixedPoints T hx_star⟩
  have hfin := ciric_hausdorffEDist_strictFixedPt_ne_top hx_star hC x
  have hd := (dist_le_hausdorffDist_singleton_right hx hfin).trans
    (ciric_hausdorffDist_strictFixedPt_le hx_star hC x)
  have hlt := ciric_ratio_lt_one hC
  exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := x) (y := x_star)])

/-- If $x^* \in \mathrm{SFix}(T)$ and $T$ satisfies the multivalued Ćirić contraction inequality
on a metric space, then $\mathrm{SFix}(T) = \{x^*\}$. -/
theorem ciric_strictMultivaluedFixedPoints_eq_singleton [MetricSpace X] {α β γ : ℝ}
    {T : X → Set X} {x_star : X} (hx_star : x_star ∈ Function.strictMultivaluedFixedPoints T)
    (hC : IsMultivaluedCiricContraction α β γ T) :
    Function.strictMultivaluedFixedPoints T = {x_star} :=
  Subset.antisymm ((Function.strictMultivaluedFixedPoints_subset_multivaluedFixedPoints T).trans_eq
    (ciric_multivaluedFixedPoints_eq_singleton hx_star hC)) (singleton_subset_iff.mpr hx_star)

/-- Uniqueness of fixed and strict fixed points for a nonempty-valued multivalued Ćirić contraction
with $\mathrm{SFix}(T) \ne \emptyset$: $\mathrm{Fix}(T) = \mathrm{SFix}(T) = \{x^*\}$. -/
theorem ciric_fixedPoints_eq_strictFixedPoints_eq_singleton [MetricSpace X] {α β γ : ℝ}
    {T : X → Set X} (hT : IsNonemptyValued T)
    (hSFix : (Function.strictMultivaluedFixedPoints T).Nonempty)
    (hC : IsMultivaluedCiricContraction α β γ T) :
    ∃ x_star : X, Function.multivaluedFixedPoints T = {x_star} ∧
      Function.strictMultivaluedFixedPoints T = {x_star} := by
  rcases hSFix with ⟨x_star, hx_star⟩
  have hTb := ciric_isNonemptyBoundedValued hT hx_star hC
  refine ⟨x_star, ?_, ciric_strictMultivaluedFixedPoints_eq_singleton hx_star hC⟩
  ext x; rw [Function.mem_multivaluedFixedPoints, mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun h ↦ h ▸
    Function.strictMultivaluedFixedPoints_subset_multivaluedFixedPoints T hx_star⟩
  have hfin : Metric.hausdorffEDist (T x) {x_star} ≠ ⊤ := by
    rw [Metric.hausdorffEDist_comm]; exact hTb.hausdorffEDist_singleton_ne_top x_star x
  have hd := (dist_le_hausdorffDist_singleton_right hx hfin).trans
    (ciric_hausdorffDist_strictFixedPt_le hx_star hC x)
  have hlt := ciric_ratio_lt_one hC
  exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := x) (y := x_star)])

/-- Uniqueness of fixed and strict fixed points for a nonempty-closed-valued multivalued Ćirić
contraction with $\mathrm{SFix}(T) \ne \emptyset$. -/
theorem ciric_fixedPoints_eq_singleton_of_closedValued [MetricSpace X] {α β γ : ℝ}
    {T : X → Set X} (hT : Metric.IsNonemptyClosedValued T)
    (hSFix : (Function.strictMultivaluedFixedPoints T).Nonempty)
    (hC : IsMultivaluedCiricContraction α β γ T) :
    ∃ x_star : X, Function.multivaluedFixedPoints T = {x_star} ∧
      Function.strictMultivaluedFixedPoints T = {x_star} :=
  ciric_fixedPoints_eq_strictFixedPoints_eq_singleton
    (isNonemptyValued_of_isNonemptyClosedValued hT) hSFix hC

/-- Extended Pompeiu–Hausdorff set-image contraction estimate: for any nonempty bounded set
$Y \subseteq X$, $H_e(T(Y), \{x^*\}) \le \mathrm{ofReal}\!\left(\frac{\alpha + \beta}{1 - \gamma}
H(Y, \{x^*\})\right)$. -/
theorem ciric_hausdorffEDist_setImage_le [PseudoMetricSpace X] {α β γ : ℝ} {T : X → Set X}
    (hT : IsNonemptyValued T) {x_star : X}
    (hx_star : x_star ∈ Function.strictMultivaluedFixedPoints T)
    (hC : IsMultivaluedCiricContraction α β γ T) {Y : Set X} (hY : Y.Nonempty)
    (hY_bdd : Bornology.IsBounded Y) :
    Metric.hausdorffEDist (multivaluedSetImage T Y) {x_star} ≤
      ENNReal.ofReal (((α + β) / (1 - γ)) * Metric.hausdorffDist Y {x_star}) := by
  have hY_fin : Metric.hausdorffEDist Y {x_star} ≠ ⊤ := by
    rw [Metric.hausdorffEDist_comm, Metric.hausdorffEDist_singleton_ne_top_iff]; exact ⟨hY, hY_bdd⟩
  refine hausdorffEDist_singleton_right_le_of_forall_dist_le
    (hT.nonempty_multivaluedSetImage hY) fun v hv ↦ ?_
  rcases mem_multivaluedSetImage_iff.mp hv with ⟨u, huY, hvu⟩
  exact ((dist_le_hausdorffDist_singleton_right hvu
    (ciric_hausdorffEDist_strictFixedPt_ne_top hx_star hC u)).trans
    (ciric_hausdorffDist_strictFixedPt_le hx_star hC u)).trans
    (mul_le_mul_of_nonneg_left (dist_le_hausdorffDist_singleton_right huY hY_fin)
      (ciric_ratio_nonneg hC))

/-- Real Pompeiu–Hausdorff set-image contraction estimate: for any nonempty bounded set
$Y \subseteq X$, $H(T(Y), \{x^*\}) \le \frac{\alpha + \beta}{1 - \gamma} H(Y, \{x^*\})$. -/
theorem ciric_hausdorffDist_setImage_le [PseudoMetricSpace X] {α β γ : ℝ} {T : X → Set X}
    (hT : IsNonemptyValued T) {x_star : X}
    (hx_star : x_star ∈ Function.strictMultivaluedFixedPoints T)
    (hC : IsMultivaluedCiricContraction α β γ T) {Y : Set X} (hY : Y.Nonempty)
    (hY_bdd : Bornology.IsBounded Y) :
    Metric.hausdorffDist (multivaluedSetImage T Y) {x_star} ≤
      ((α + β) / (1 - γ)) * Metric.hausdorffDist Y {x_star} := by
  have hC_nonneg : 0 ≤ ((α + β) / (1 - γ)) * Metric.hausdorffDist Y {x_star} :=
    mul_nonneg (ciric_ratio_nonneg hC) Metric.hausdorffDist_nonneg
  rw [Metric.hausdorffDist]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (ciric_hausdorffEDist_setImage_le hT hx_star hC hY hY_bdd)).trans
    (by rw [ENNReal.toReal_ofReal hC_nonneg])

private lemma ciric_isBounded_multivaluedIterate [PseudoMetricSpace X] {α β γ : ℝ} {T : X → Set X}
    (hT : IsNonemptyValued T) {x_star : X}
    (hx_star : x_star ∈ Function.strictMultivaluedFixedPoints T)
    (hC : IsMultivaluedCiricContraction α β γ T) (n : ℕ) (x : X) :
    Bornology.IsBounded (multivaluedIterate T n x) := by
  induction n with
  | zero => exact isBounded_singleton
  | succ k ih =>
    have hed := ciric_hausdorffEDist_setImage_le hT hx_star hC
      (hT.nonempty_multivaluedIterate k x) ih
    refine Metric.isBounded_of_hausdorffEDist_singleton_ne_top (x := x_star) ?_
    rw [Metric.hausdorffEDist_comm, multivaluedIterate_succ]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hed

/-- Geometric decay of multivalued set iterates in real Pompeiu–Hausdorff distance:
$H(T^n(x), \{x^*\}) \le \left(\frac{\alpha + \beta}{1 - \gamma}\right)^n d(x, x^*)$. -/
theorem ciric_hausdorffDist_iterate_le_pow [PseudoMetricSpace X] {α β γ : ℝ} {T : X → Set X}
    (hT : IsNonemptyValued T) {x_star : X}
    (hx_star : x_star ∈ Function.strictMultivaluedFixedPoints T)
    (hC : IsMultivaluedCiricContraction α β γ T) (x : X) (n : ℕ) :
    Metric.hausdorffDist (multivaluedIterate T n x) {x_star} ≤
      ((α + β) / (1 - γ)) ^ n * dist x x_star := by
  induction n with
  | zero => simp [multivaluedIterate_zero, Metric.hausdorffDist_singleton]
  | succ k ih =>
    rw [multivaluedIterate_succ, pow_succ']
    calc Metric.hausdorffDist (multivaluedSetImage T (multivaluedIterate T k x)) {x_star}
        ≤ ((α + β) / (1 - γ)) * Metric.hausdorffDist (multivaluedIterate T k x) {x_star} :=
          ciric_hausdorffDist_setImage_le hT hx_star hC (hT.nonempty_multivaluedIterate k x)
            (ciric_isBounded_multivaluedIterate hT hx_star hC k x)
      _ ≤ ((α + β) / (1 - γ)) * (((α + β) / (1 - γ)) ^ k * dist x x_star) :=
          mul_le_mul_of_nonneg_left ih (ciric_ratio_nonneg hC)
      _ = ((α + β) / (1 - γ)) * ((α + β) / (1 - γ)) ^ k * dist x x_star := by ring

/-- Geometric decay of multivalued set iterates in extended Pompeiu–Hausdorff distance:
$H_e(T^n(x), \{x^*\}) \le \mathrm{ofReal}\!\left(\left(\frac{\alpha + \beta}{1 - \gamma}\right)^n
d(x, x^*)\right)$. -/
theorem ciric_hausdorffEDist_iterate_le_pow [PseudoMetricSpace X] {α β γ : ℝ} {T : X → Set X}
    (hT : IsNonemptyValued T) {x_star : X}
    (hx_star : x_star ∈ Function.strictMultivaluedFixedPoints T)
    (hC : IsMultivaluedCiricContraction α β γ T) (x : X) (n : ℕ) :
    Metric.hausdorffEDist (multivaluedIterate T n x) {x_star} ≤
      ENNReal.ofReal (((α + β) / (1 - γ)) ^ n * dist x x_star) := by
  have hfin : Metric.hausdorffEDist (multivaluedIterate T n x) {x_star} ≠ ⊤ := by
    rw [Metric.hausdorffEDist_comm, Metric.hausdorffEDist_singleton_ne_top_iff]
    exact ⟨hT.nonempty_multivaluedIterate n x, ciric_isBounded_multivaluedIterate hT hx_star hC n x⟩
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal (ciric_hausdorffDist_iterate_le_pow hT hx_star hC x n)

/-- Convergence of multivalued set iterates $H(T^n(x), \{x^*\}) \to 0$ as $n \to \infty$. -/
theorem ciric_tendsto_iterate_hausdorffDist [PseudoMetricSpace X] {α β γ : ℝ} {T : X → Set X}
    (hT : IsNonemptyValued T) {x_star : X}
    (hx_star : x_star ∈ Function.strictMultivaluedFixedPoints T)
    (hC : IsMultivaluedCiricContraction α β γ T) (x : X) :
    Filter.Tendsto (fun n ↦ Metric.hausdorffDist (multivaluedIterate T n x) {x_star})
      Filter.atTop (nhds 0) := by
  have hrhs : Filter.Tendsto (fun n : ℕ ↦ ((α + β) / (1 - γ)) ^ n * dist x x_star)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (ciric_ratio_nonneg hC) (ciric_ratio_lt_one hC)).mul_const (dist x x_star)
  exact squeeze_zero (fun _ ↦ Metric.hausdorffDist_nonneg)
    (ciric_hausdorffDist_iterate_le_pow hT hx_star hC x) hrhs

/-- Convergence of multivalued set iterates $H_e(T^n(x), \{x^*\}) \to 0$ as $n \to \infty$. -/
theorem ciric_tendsto_iterate_hausdorffEDist [PseudoMetricSpace X] {α β γ : ℝ} {T : X → Set X}
    (hT : IsNonemptyValued T) {x_star : X}
    (hx_star : x_star ∈ Function.strictMultivaluedFixedPoints T)
    (hC : IsMultivaluedCiricContraction α β γ T) (x : X) :
    Filter.Tendsto (fun n ↦ Metric.hausdorffEDist (multivaluedIterate T n x) {x_star})
      Filter.atTop (nhds 0) := by
  have hfin : ∀ᶠ n in Filter.atTop,
      Metric.hausdorffEDist (multivaluedIterate T n x) {x_star} ≠ ⊤ :=
    Filter.Eventually.of_forall fun n ↦ by
      rw [Metric.hausdorffEDist_comm, Metric.hausdorffEDist_singleton_ne_top_iff]
      exact ⟨hT.nonempty_multivaluedIterate n x,
        ciric_isBounded_multivaluedIterate hT hx_star hC n x⟩
  exact (Metric.tendsto_hausdorffEDist_zero_iff_tendsto_hausdorffDist_zero hfin).mpr
    (ciric_tendsto_iterate_hausdorffDist hT hx_star hC x)

/-- Every nonempty-valued multivalued Ćirić contraction with $\mathrm{SFix}(T) \ne \emptyset$ is a
multivalued Picard ($\mathcal{MP}$) operator. -/
theorem ciric_isMultivaluedPicard [MetricSpace X] {α β γ : ℝ} {T : X → Set X}
    (hT : IsNonemptyValued T) (hSFix : (Function.strictMultivaluedFixedPoints T).Nonempty)
    (hC : IsMultivaluedCiricContraction α β γ T) : IsMultivaluedPicard T := by
  rcases hSFix with ⟨x_star, hx_star⟩
  exact isMultivaluedPicard_iff.mpr
    ⟨hT, x_star, ciric_strictMultivaluedFixedPoints_eq_singleton hx_star hC,
      ciric_multivaluedFixedPoints_eq_singleton hx_star hC,
      ciric_tendsto_iterate_hausdorffEDist hT hx_star hC⟩

/-- Every nonempty-closed-valued multivalued Ćirić contraction with $\mathrm{SFix}(T) \ne \emptyset$
is a multivalued Picard ($\mathcal{MP}$) operator. -/
theorem ciric_isMultivaluedPicard_of_closedValued [MetricSpace X] {α β γ : ℝ}
    {T : X → Set X} (hT : Metric.IsNonemptyClosedValued T)
    (hSFix : (Function.strictMultivaluedFixedPoints T).Nonempty)
    (hC : IsMultivaluedCiricContraction α β γ T) : IsMultivaluedPicard T :=
  ciric_isMultivaluedPicard (isNonemptyValued_of_isNonemptyClosedValued hT) hSFix hC

/-- Near-minimizer selection for a nonempty-closed-valued operator $T : X \to P_{cl}(X)$: for any
$x \in X$ and $\xi \in (0, 1)$, there exists $\widetilde{y} \in T(x)$ such that
$\xi d(x, \widetilde{y}) \le D(x, T(x))$ and $d(x, \widetilde{y}) \le \frac{1}{\xi} D(x, T(x))$. -/
theorem exists_mem_dist_le_inv_mul_infDist [PseudoMetricSpace X] {T : X → Set X}
    (hT : Metric.IsNonemptyClosedValued T) (x : X) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ y_tilde ∈ T x, ξ * dist x y_tilde ≤ Metric.infDist x (T x) ∧
      dist x y_tilde ≤ (1 / ξ) * Metric.infDist x (T x) := by
  rcases hξ with ⟨hξ0, hξ1⟩
  by_cases hzero : Metric.infDist x (T x) = 0
  · refine ⟨x, ((hT.isClosed x).mem_iff_infDist_zero (hT.nonempty x)).mpr hzero, ?_, ?_⟩ <;>
      simp [hzero]
  · have hpos := lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hzero)
    obtain ⟨y_tilde, hy_mem, hy_dist⟩ := (Metric.infDist_lt_iff (hT.nonempty x)).mp
      (lt_mul_of_one_lt_left hpos (one_lt_one_div hξ0 hξ1))
    refine ⟨y_tilde, hy_mem, ?_, hy_dist.le⟩
    calc ξ * dist x y_tilde
        ≤ ξ * ((1 / ξ) * Metric.infDist x (T x)) := mul_le_mul_of_nonneg_left hy_dist.le hξ0.le
      _ = Metric.infDist x (T x) := by field_simp [hξ0.ne']

/-- Pointwise displacement bound around a strict fixed point: for $x^* \in \mathrm{SFix}(T)$,
$x \in X$, and $\widetilde{y} \in T(x)$,
$(1 - \alpha - \beta - \gamma) d(x, x^*) \le (1 + \gamma) d(x, \widetilde{y})$. -/
theorem ciric_one_sub_mul_dist_le_one_add_mul_dist [PseudoMetricSpace X] {α β γ : ℝ}
    {T : X → Set X} {x_star : X} (hx_star : x_star ∈ Function.strictMultivaluedFixedPoints T)
    (hC : IsMultivaluedCiricContraction α β γ T) (x : X) {y_tilde : X} (hy : y_tilde ∈ T x) :
    (1 - α - β - γ) * dist x x_star ≤ (1 + γ) * dist x y_tilde := by
  have htx : T x_star = {x_star} := Function.mem_strictMultivaluedFixedPoints.mp hx_star
  have hfin := ciric_hausdorffEDist_strictFixedPt_ne_top hx_star hC x
  have hγ := ciric_gamma_nonneg hC
  have htri1 := dist_triangle x y_tilde x_star
  have hy_le := dist_le_hausdorffDist_singleton_right hy hfin
  have hH_le : Metric.hausdorffDist (T x) {x_star} ≤
      α * dist x x_star + β * dist x x_star + γ * Metric.infDist x_star (T x) := by
    have hle := hC.hausdorffDist_le x x_star; rwa [htx, Metric.infDist_singleton] at hle
  have hinf_le : Metric.infDist x_star (T x) ≤ dist y_tilde x_star := by
    rw [dist_comm]; exact Metric.infDist_le_dist_of_mem hy
  have htri2 := dist_triangle_left y_tilde x_star x
  nlinarith

/-- Strong retraction-displacement inequality for a nonempty-closed-valued multivalued Ćirić
contraction with $x^* \in \mathrm{SFix}(T)$ and $\xi \in (0, 1)$:
$d(x, x^*) \le \frac{1 + \gamma}{(1 - \alpha - \beta - \gamma)\xi} D(x, T(x))$. -/
theorem ciric_dist_strictFixedPt_le_retraction_displacement [PseudoMetricSpace X] {α β γ : ℝ}
    {T : X → Set X} (hT : Metric.IsNonemptyClosedValued T) {x_star : X}
    (hx_star : x_star ∈ Function.strictMultivaluedFixedPoints T)
    (hC : IsMultivaluedCiricContraction α β γ T) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) (x : X) :
    dist x x_star ≤ ((1 + γ) / ((1 - α - β - γ) * ξ)) * Metric.infDist x (T x) := by
  obtain ⟨y_tilde, hy_mem, -, hy_dist⟩ := exists_mem_dist_le_inv_mul_infDist hT x hξ
  have hst := ciric_one_sub_mul_dist_le_one_add_mul_dist hx_star hC x hy_mem
  have h1abc := ciric_one_sub_sum_pos hC
  have hγ := ciric_gamma_nonneg hC
  have hξ0 := hξ.1
  have hmul : (1 - α - β - γ) * dist x x_star ≤
      (1 + γ) * ((1 / ξ) * Metric.infDist x (T x)) :=
    hst.trans (mul_le_mul_of_nonneg_left hy_dist (by linarith))
  calc dist x x_star
      ≤ ((1 + γ) * ((1 / ξ) * Metric.infDist x (T x))) / (1 - α - β - γ) :=
        (le_div_iff₀' h1abc).mpr hmul
    _ = ((1 + γ) / ((1 - α - β - γ) * ξ)) * Metric.infDist x (T x) := by
        field_simp [h1abc.ne', hξ0.ne']

/-- Specialization of the retraction-displacement inequality when $\gamma = 0$. -/
theorem ciric_dist_strictFixedPt_le_retraction_displacement_gamma_zero
    [PseudoMetricSpace X] {α β γ : ℝ} {T : X → Set X} (hT : Metric.IsNonemptyClosedValued T)
    {x_star : X} (hx_star : x_star ∈ Function.strictMultivaluedFixedPoints T)
    (hC : IsMultivaluedCiricContraction α β γ T) (hγ0 : γ = 0) {ξ : ℝ}
    (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) (x : X) :
    dist x x_star ≤ ((1 + γ) / ((1 - α - β) * ξ)) * Metric.infDist x (T x) := by
  simpa [hγ0] using ciric_dist_strictFixedPt_le_retraction_displacement hT hx_star hC hξ x

/-- Every nonempty-closed-valued multivalued Ćirić contraction with $\mathrm{SFix}(T) \ne \emptyset$
is a $\Psi$-$\mathcal{MP}$ operator with linear comparison function
$\Psi(t) = \frac{1 + \gamma}{(1 - \alpha - \beta - \gamma)\xi} t$ for any $\xi \in (0, 1)$. -/
theorem ciric_isPsiMultivaluedPicard [MetricSpace X] {α β γ : ℝ} {T : X → Set X}
    (hT : Metric.IsNonemptyClosedValued T)
    (hSFix : (Function.strictMultivaluedFixedPoints T).Nonempty)
    (hC : IsMultivaluedCiricContraction α β γ T) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    IsPsiMultivaluedPicard (fun t : ℝ ↦ ((1 + γ) / ((1 - α - β - γ) * ξ)) * t) T := by
  rcases hSFix with ⟨x_star, hx_star⟩
  have h1abc := ciric_one_sub_sum_pos hC
  have hγ := ciric_gamma_nonneg hC
  have hcoeff : 0 ≤ (1 + γ) / ((1 - α - β - γ) * ξ) :=
    div_nonneg (by linarith) (mul_pos h1abc hξ.1).le
  exact isPsiMultivaluedPicard_iff.mpr
    ⟨isComparisonPsi_mul_const hcoeff, isNonemptyValued_of_isNonemptyClosedValued hT, x_star,
      ciric_strictMultivaluedFixedPoints_eq_singleton hx_star hC,
      ciric_multivaluedFixedPoints_eq_singleton hx_star hC,
      ciric_tendsto_iterate_hausdorffEDist
        (isNonemptyValued_of_isNonemptyClosedValued hT) hx_star hC,
      ciric_dist_strictFixedPt_le_retraction_displacement hT hx_star hC hξ⟩

/-- Every nonempty-closed-valued multivalued Ćirić contraction with $\mathrm{SFix}(T) \ne \emptyset$
satisfies `HasStrongRetractionDisplacement`. -/
theorem ciric_hasStrongRetractionDisplacement [MetricSpace X] {α β γ : ℝ} {T : X → Set X}
    (hT : Metric.IsNonemptyClosedValued T)
    (hSFix : (Function.strictMultivaluedFixedPoints T).Nonempty)
    (hC : IsMultivaluedCiricContraction α β γ T) : HasStrongRetractionDisplacement T :=
  (ciric_isPsiMultivaluedPicard hT hSFix hC
    (ξ := 1 / 2) ⟨by norm_num, by norm_num⟩).hasStrongRetractionDisplacement

/-- Concrete counterexample on $\mathbb{R}$ showing that the literal denominator
$(1 - \alpha - \beta)\xi$ in the retraction-displacement bound fails when $\gamma > 0$: for
$T(x) = \{\frac{4}{5} x\}$, $\alpha = 0$, $\beta = \gamma = \frac{4}{9}$, $\xi = \frac{9}{10}$,
$x = 1$, and $x^* = 0$, all hypotheses hold while
$d(1, 0) = 1 > \frac{26}{45} = \frac{1 + \gamma}{(1 - \alpha - \beta)\xi} D(1, T(1))$. -/
theorem ciric_retraction_displacement_literal_counterexample :
    let T : ℝ → Set ℝ := fun x ↦ {(4 / 5 : ℝ) * x}
    let α : ℝ := 0
    let β : ℝ := 4 / 9
    let γ : ℝ := 4 / 9
    let ξ : ℝ := 9 / 10
    Metric.IsNonemptyClosedValued T ∧
      (0 : ℝ) ∈ Function.strictMultivaluedFixedPoints T ∧
      IsMultivaluedCiricContraction α β γ T ∧
      ξ ∈ Set.Ioo (0 : ℝ) 1 ∧
      dist (1 : ℝ) 0 > ((1 + γ) / ((1 - α - β) * ξ)) * Metric.infDist (1 : ℝ) (T 1) := by
  dsimp only
  refine ⟨Metric.isNonemptyClosedValued_singleton _, by simp [Function.IsFixedPt],
    isMultivaluedCiricContraction_iff.mpr ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      fun x y ↦ ?_⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  · rw [Metric.hausdorffEDist_singleton, edist_dist, Metric.infDist_singleton,
      Metric.infDist_singleton]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [Real.dist_eq, zero_mul, zero_add]
    have htri := abs_sub (x - 4 / 5 * y) (y - 4 / 5 * x)
    have hid1 : (x - 4 / 5 * y) - (y - 4 / 5 * x) = (9 / 5 : ℝ) * (x - y) := by ring
    have hid2 : (4 / 5 : ℝ) * x - 4 / 5 * y = (4 / 5 : ℝ) * (x - y) := by ring
    rw [hid1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 5)] at htri
    rw [hid2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]; linarith
  · rw [Metric.infDist_singleton, Real.dist_eq, Real.dist_eq]; norm_num

end Theorem21

/-! ### Theorem 2.3: Well-Posedness in the Sense of Reich and Zaslavski -/

section Theorem23

variable {X : Type*}

private lemma dist_strictFixedPt_le_infDist_add_hausdorffDist [PseudoMetricSpace X] {α β γ : ℝ}
    {T : X → Set X} {x_star : X} (hx_star : x_star ∈ Function.strictMultivaluedFixedPoints T)
    (hC : IsMultivaluedCiricContraction α β γ T) (u v : X) :
    dist u x_star ≤ Metric.infDist u (T v) + Metric.hausdorffDist (T v) (T x_star) := by
  have hne : (T v).Nonempty := (Metric.hausdorffEDist_singleton_ne_top_iff.mp
    (ciric_hausdorffEDist_singleton_strictFixedPt_ne_top hx_star hC v)).1
  have hinf : Metric.infEDist u (T v) ≠ ⊤ := Metric.infEDist_ne_top hne
  have hH : Metric.hausdorffEDist (T v) (T x_star) ≠ ⊤ := hC.hausdorffEDist_ne_top v x_star
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hinf, hH⟩)
    (Metric.infEDist_le_infEDist_add_hausdorffEDist (x := u) (s := T v) (t := T x_star))
  rw [ENNReal.toReal_add hinf hH, ← Metric.infDist, ← Metric.infDist,
    ← Metric.hausdorffDist] at hreal
  have hdu : Metric.infDist u (T x_star) = dist u x_star := by
    rw [Function.mem_strictMultivaluedFixedPoints.mp hx_star, Metric.infDist_singleton]
  rwa [hdu] at hreal

/-- Direct strict-fixed-point error bound: for any $x^* \in \mathrm{SFix}(T)$ and $u \in X$,
$d(u, x^*) \le \frac{\beta + 1}{1 - \alpha - \beta - \gamma} D(u, T(u))$. -/
theorem ciric_dist_strictFixedPt_le_one_add_beta_div [PseudoMetricSpace X] {α β γ : ℝ}
    {T : X → Set X} {x_star : X} (hx_star : x_star ∈ Function.strictMultivaluedFixedPoints T)
    (hC : IsMultivaluedCiricContraction α β γ T) (u : X) :
    dist u x_star ≤ ((β + 1) / (1 - α - β - γ)) * Metric.infDist u (T u) := by
  have h1 := dist_strictFixedPt_le_infDist_add_hausdorffDist hx_star hC u u
  have hdu : Metric.infDist u (T x_star) = dist u x_star := by
    rw [Function.mem_strictMultivaluedFixedPoints.mp hx_star, Metric.infDist_singleton]
  have h2 : Metric.hausdorffDist (T u) (T x_star) ≤
      α * dist u x_star + β * Metric.infDist x_star (T u) + γ * dist u x_star := by
    rw [Metric.hausdorffDist_comm]
    have hle := hC.hausdorffDist_le x_star u; rwa [hdu, dist_comm x_star u] at hle
  have h3 : Metric.infDist x_star (T u) ≤ Metric.infDist u (T u) + dist u x_star := by
    simpa [dist_comm] using Metric.infDist_le_infDist_add_dist (x := x_star) (y := u) (s := T u)
  have hβ := ciric_beta_nonneg hC
  have h1abc := ciric_one_sub_sum_pos hC
  rw [div_mul_eq_mul_div, le_div_iff₀ h1abc]; nlinarith

/-- Well-posedness in the sense of Reich and Zaslavski for a nonempty-closed-valued multivalued
Ćirić contraction with $\mathrm{SFix}(T) \ne \emptyset$. -/
theorem ciric_isReichZaslavskiWellPosed [MetricSpace X] {α β γ : ℝ} {T : X → Set X}
    (hT : Metric.IsNonemptyClosedValued T)
    (hSFix : (Function.strictMultivaluedFixedPoints T).Nonempty)
    (hC : IsMultivaluedCiricContraction α β γ T) : IsReichZaslavskiWellPosed T :=
  (ciric_hasStrongRetractionDisplacement hT hSFix hC).isReichZaslavskiWellPosed

/-- Well-posedness in the sense of Reich and Zaslavski for a general nonempty-valued multivalued
Ćirić contraction with $\mathrm{SFix}(T) \ne \emptyset$. -/
theorem ciric_isReichZaslavskiWellPosed_of_nonemptyValued [MetricSpace X] {α β γ : ℝ}
    {T : X → Set X} (hT : IsNonemptyValued T)
    (hSFix : (Function.strictMultivaluedFixedPoints T).Nonempty)
    (hC : IsMultivaluedCiricContraction α β γ T) : IsReichZaslavskiWellPosed T := by
  obtain ⟨x_star, -, hsfix⟩ := ciric_fixedPoints_eq_strictFixedPoints_eq_singleton hT hSFix hC
  have hx_star : x_star ∈ Function.strictMultivaluedFixedPoints T := by
    rw [hsfix]; exact mem_singleton x_star
  refine isReichZaslavskiWellPosed_iff.mpr
    ⟨x_star, hsfix, fun u hu ↦ tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have hrhs : Filter.Tendsto
      (fun n ↦ ((β + 1) / (1 - α - β - γ)) * Metric.infDist (u n) (T (u n)))
      Filter.atTop (nhds 0) := by simpa using hu.const_mul ((β + 1) / (1 - α - β - γ))
  exact squeeze_zero (fun _ ↦ dist_nonneg)
    (fun n ↦ ciric_dist_strictFixedPt_le_one_add_beta_div hx_star hC (u n)) hrhs

/-- Pompeiu–Hausdorff endpoint well-posedness (`Metric.IsMultivaluedWellPosed`) for a multivalued
Ćirić contraction with $\mathrm{SFix}(T) \ne \emptyset$. -/
theorem ciric_isMultivaluedWellPosed [MetricSpace X] {α β γ : ℝ} {T : X → Set X}
    (hT : Metric.IsNonemptyClosedValued T)
    (hSFix : (Function.strictMultivaluedFixedPoints T).Nonempty)
    (hC : IsMultivaluedCiricContraction α β γ T) : Metric.IsMultivaluedWellPosed T :=
  (ciric_isReichZaslavskiWellPosed hT hSFix hC).isMultivaluedWellPosed

end Theorem23

/-! ### Lemma 2.5 (Cauchy–Toeplitz Lemma) and Theorem 2.6 (Ostrowski Stability) -/

section OstrowskiStability

/-- Cauchy–Toeplitz convolution lemma (nonnegative version): if $(a_n)$ is a summable sequence of
nonnegative reals and $(b_n)$ is a nonnegative sequence converging to $0$, then
$\lim_{n \to \infty} \sum_{k=0}^n a_{n-k} b_k = 0$. -/
theorem tendsto_cauchy_toeplitz_of_nonneg {a b : ℕ → ℝ} (ha_nonneg : ∀ n, 0 ≤ a n)
    (ha_sum : Summable a) (hb_nonneg : ∀ n, 0 ≤ b n)
    (hb_zero : Filter.Tendsto b Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), a (n - k) * b k)
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let A : ℝ := (∑' m, a m) + 1
  have htsum_nonneg : 0 ≤ ∑' m, a m := tsum_nonneg ha_nonneg
  have hA_pos : 0 < A := by dsimp [A]; linarith
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hb_zero) (ε / (2 * A)) (by positivity)
  let B : ℝ := (∑ k ∈ Finset.range K, b k) + 1
  have hB_sum_nonneg : 0 ≤ ∑ k ∈ Finset.range K, b k := Finset.sum_nonneg fun k _ ↦ hb_nonneg k
  have hB_pos : 0 < B := by dsimp [B]; linarith
  obtain ⟨M, hM⟩ :=
    (Metric.tendsto_atTop.mp ha_sum.tendsto_atTop_zero) (ε / (2 * B)) (by positivity)
  refine ⟨K + M, fun n hn ↦ ?_⟩
  have hterm_nonneg : 0 ≤ ∑ k ∈ Finset.range (n + 1), a (n - k) * b k :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha_nonneg _) (hb_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hterm_nonneg]
  have hsplit : Finset.range (n + 1) = Finset.range K ∪ Finset.Ico K (n + 1) := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range K) (Finset.Ico K (n + 1)) :=
    Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
      rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hhead : ∑ k ∈ Finset.range K, a (n - k) * b k < ε / 2 := by
    have hle : ∑ k ∈ Finset.range K, a (n - k) * b k ≤
        (ε / (2 * B)) * ∑ k ∈ Finset.range K, b k := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have ha_lt := hM (n - k) (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nonneg _)] at ha_lt
      exact mul_le_mul_of_nonneg_right ha_lt.le (hb_nonneg k)
    have hlt : (ε / (2 * B)) * (∑ k ∈ Finset.range K, b k) < (ε / (2 * B)) * B :=
      mul_lt_mul_of_pos_left (by dsimp [B]; linarith) (by positivity)
    exact hle.trans_lt (hlt.trans_eq (by field_simp [hB_pos.ne']))
  have htail : ∑ k ∈ Finset.Ico K (n + 1), a (n - k) * b k < ε / 2 := by
    have hle : ∑ k ∈ Finset.Ico K (n + 1), a (n - k) * b k ≤
        (∑ k ∈ Finset.Ico K (n + 1), a (n - k)) * (ε / (2 * A)) := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      have hb_lt := hK k hk.1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hb_nonneg k)] at hb_lt
      exact mul_le_mul_of_nonneg_left hb_lt.le (ha_nonneg _)
    have hinj : Set.InjOn (fun k ↦ n - k) (Finset.Ico K (n + 1)) := by
      intro k₁ hk₁ k₂ hk₂ heq; dsimp only at heq
      rw [Finset.mem_coe, Finset.mem_Ico] at hk₁ hk₂; omega
    have hsum_le : ∑ k ∈ Finset.Ico K (n + 1), a (n - k) < A := by
      rw [← Finset.sum_image hinj]
      have htsum := ha_sum.sum_le_tsum ((Finset.Ico K (n + 1)).image (fun k ↦ n - k))
        (fun m _ ↦ ha_nonneg m)
      dsimp [A]; linarith
    have hlt : (∑ k ∈ Finset.Ico K (n + 1), a (n - k)) * (ε / (2 * A)) < A * (ε / (2 * A)) :=
      mul_lt_mul_of_pos_right hsum_le (by positivity)
    exact hle.trans_lt (hlt.trans_eq (by field_simp [hA_pos.ne']))
  linarith

/-- Cauchy–Toeplitz convolution lemma: if $(a_n)$ is a summable sequence of positive real numbers
and $(b_n)$ is a nonnegative sequence converging to $0$, then
$\lim_{n \to \infty} \sum_{k=0}^n a_{n-k} b_k = 0$. -/
theorem tendsto_cauchy_toeplitz {a b : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha_sum : Summable a)
    (hb_nonneg : ∀ n, 0 ≤ b n) (hb_zero : Filter.Tendsto b Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), a (n - k) * b k)
      Filter.atTop (nhds 0) :=
  tendsto_cauchy_toeplitz_of_nonneg (fun n ↦ (ha_pos n).le) ha_sum hb_nonneg hb_zero

/-- One-step Ostrowski recurrence: for any sequence $(v_n)$ in $X$ and $x^* \in \mathrm{SFix}(T)$,
$d(v_{n+1}, x^*) \le \frac{1 + \gamma}{1 - \gamma} D(v_{n+1}, T(v_n)) +
\frac{\alpha + \beta}{1 - \gamma} d(v_n, x^*)$. -/
theorem ciric_ostrowski_step_le {X : Type*} [PseudoMetricSpace X] {α β γ : ℝ} {T : X → Set X}
    {x_star : X} (hx_star : x_star ∈ Function.strictMultivaluedFixedPoints T)
    (hC : IsMultivaluedCiricContraction α β γ T) (v : ℕ → X) (n : ℕ) :
    dist (v (n + 1)) x_star ≤
      ((1 + γ) / (1 - γ)) * Metric.infDist (v (n + 1)) (T (v n)) +
      ((α + β) / (1 - γ)) * dist (v n) x_star := by
  have h1 := dist_strictFixedPt_le_infDist_add_hausdorffDist hx_star hC (v (n + 1)) (v n)
  have hdv : Metric.infDist (v n) (T x_star) = dist (v n) x_star := by
    rw [Function.mem_strictMultivaluedFixedPoints.mp hx_star, Metric.infDist_singleton]
  have h2 : Metric.hausdorffDist (T (v n)) (T x_star) ≤
      (α + β) * dist (v n) x_star + γ * Metric.infDist x_star (T (v n)) := by
    have hle := hC.hausdorffDist_le (v n) x_star; rw [hdv] at hle; linarith
  have h3 : Metric.infDist x_star (T (v n)) ≤
      dist (v (n + 1)) x_star + Metric.infDist (v (n + 1)) (T (v n)) := by
    simpa [dist_comm, add_comm] using
      Metric.infDist_le_infDist_add_dist (x := x_star) (y := v (n + 1)) (s := T (v n))
  have hγ := ciric_gamma_nonneg hC
  have h1γ := ciric_one_sub_gamma_pos hC
  have hdiv : dist (v (n + 1)) x_star ≤
      ((1 + γ) * Metric.infDist (v (n + 1)) (T (v n)) + (α + β) * dist (v n) x_star) /
        (1 - γ) := (le_div_iff₀' h1γ).mpr (by nlinarith)
  exact hdiv.trans_eq (by ring)

private lemma ciric_ostrowski_dist_le_sum {X : Type*} [PseudoMetricSpace X] {α β γ : ℝ}
    {T : X → Set X} {x_star : X} (hx_star : x_star ∈ Function.strictMultivaluedFixedPoints T)
    (hC : IsMultivaluedCiricContraction α β γ T) (v : ℕ → X) (n : ℕ) :
    let k : ℝ := (α + β) / (1 - γ)
    dist (v (n + 1)) x_star ≤
      ((1 + γ) / (1 - γ)) *
        (∑ j ∈ Finset.range (n + 1), k ^ (n - j) * Metric.infDist (v (j + 1)) (T (v j))) +
      k ^ (n + 1) * dist (v 0) x_star := by
  intro k
  have hk0 : 0 ≤ k := ciric_ratio_nonneg hC
  induction n with
  | zero => simpa [k] using ciric_ostrowski_step_le hx_star hC v 0
  | succ m ih =>
    have hstep := ciric_ostrowski_step_le hx_star hC v (m + 1)
    have hsum_succ :
        ∑ j ∈ Finset.range (m + 2), k ^ (m + 1 - j) * Metric.infDist (v (j + 1)) (T (v j)) =
          k * (∑ j ∈ Finset.range (m + 1), k ^ (m - j) * Metric.infDist (v (j + 1)) (T (v j))) +
            Metric.infDist (v (m + 2)) (T (v (m + 1))) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
      refine congrArg (· + Metric.infDist (v (m + 2)) (T (v (m + 1))))
        (Finset.sum_congr rfl fun j hj ↦ ?_)
      rw [Finset.mem_range] at hj
      rw [show m + 1 - j = (m - j) + 1 by omega, pow_succ']; ring
    rw [hsum_succ]
    calc dist (v (m + 2)) x_star
        ≤ ((1 + γ) / (1 - γ)) * Metric.infDist (v (m + 2)) (T (v (m + 1))) +
            k * dist (v (m + 1)) x_star := hstep
      _ ≤ ((1 + γ) / (1 - γ)) * Metric.infDist (v (m + 2)) (T (v (m + 1))) +
            k * (((1 + γ) / (1 - γ)) *
              (∑ j ∈ Finset.range (m + 1), k ^ (m - j) * Metric.infDist (v (j + 1)) (T (v j))) +
              k ^ (m + 1) * dist (v 0) x_star) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hk0)
      _ = ((1 + γ) / (1 - γ)) *
            (k * (∑ j ∈ Finset.range (m + 1), k ^ (m - j) * Metric.infDist (v (j + 1)) (T (v j))) +
              Metric.infDist (v (m + 2)) (T (v (m + 1)))) +
            k ^ (m + 2) * dist (v 0) x_star := by rw [pow_succ' k (m + 1)]; ring

/-- Ostrowski stability property for a nonempty-valued multivalued Ćirić contraction with
$\mathrm{SFix}(T) \ne \emptyset$. -/
theorem ciric_hasOstrowskiStability {X : Type*} [MetricSpace X] {α β γ : ℝ} {T : X → Set X}
    (hT : IsNonemptyValued T) (hSFix : (Function.strictMultivaluedFixedPoints T).Nonempty)
    (hC : IsMultivaluedCiricContraction α β γ T) : HasOstrowskiStability T := by
  obtain ⟨x_star, -, hsfix⟩ := ciric_fixedPoints_eq_strictFixedPoints_eq_singleton hT hSFix hC
  have hx_star : x_star ∈ Function.strictMultivaluedFixedPoints T := by
    rw [hsfix]; exact mem_singleton x_star
  refine hasOstrowskiStability_iff.mpr ⟨x_star, hsfix, fun v hv ↦ ?_⟩
  let k : ℝ := (α + β) / (1 - γ)
  have hk0 : 0 ≤ k := ciric_ratio_nonneg hC
  have hk1 : k < 1 := ciric_ratio_lt_one hC
  have hconv := tendsto_cauchy_toeplitz_of_nonneg (fun n ↦ pow_nonneg hk0 n)
    (summable_geometric_of_lt_one hk0 hk1) (fun _ ↦ Metric.infDist_nonneg) hv
  have hpow : Filter.Tendsto (fun n : ℕ ↦ k ^ (n + 1) * dist (v 0) x_star)
      Filter.atTop (nhds 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hk0 hk1).comp
      (tendsto_add_atTop_nat 1)).mul_const (dist (v 0) x_star)
  have hrhs : Filter.Tendsto
      (fun n ↦ ((1 + γ) / (1 - γ)) *
        (∑ j ∈ Finset.range (n + 1), k ^ (n - j) * Metric.infDist (v (j + 1)) (T (v j))) +
        k ^ (n + 1) * dist (v 0) x_star) Filter.atTop (nhds 0) := by
    simpa using (hconv.const_mul ((1 + γ) / (1 - γ))).add hpow
  have hsucc := squeeze_zero (fun _ ↦ dist_nonneg) (ciric_ostrowski_dist_le_sum hx_star hC v) hrhs
  exact (tendsto_add_atTop_iff_nat 1).mp (tendsto_iff_dist_tendsto_zero.mpr hsucc)

/-- Ostrowski stability property for a nonempty-closed-valued multivalued Ćirić contraction with
$\mathrm{SFix}(T) \ne \emptyset$. -/
theorem ciric_hasOstrowskiStability_of_closedValued {X : Type*} [MetricSpace X]
    {α β γ : ℝ} {T : X → Set X} (hT : Metric.IsNonemptyClosedValued T)
    (hSFix : (Function.strictMultivaluedFixedPoints T).Nonempty)
    (hC : IsMultivaluedCiricContraction α β γ T) : HasOstrowskiStability T :=
  ciric_hasOstrowskiStability (isNonemptyValued_of_isNonemptyClosedValued hT) hSFix hC

end OstrowskiStability

/-! ### Theorem 2.8 (Data Dependence), Theorem 2.10 (Ulam–Hyers), and Theorem 2.14 -/

section DataDependenceAndUlamHyers

variable {X : Type*} [PseudoMetricSpace X] {α β γ : ℝ} {T : X → Set X}

/-- Quantitative data dependence estimate: for any $\xi \in (0, 1)$, any $F : X \to \mathcal{P}(X)$
with $H_e(T(x), F(x)) \le \mathrm{ofReal}(\eta)$ ($\eta \ge 0$), any $x^* \in \mathrm{SFix}(T)$,
and any $u^* \in \mathrm{SFix}(F)$,
$d(x^*, u^*) \le \frac{1 + \gamma}{(1 - \alpha - \beta - \gamma)\xi} \eta$. -/
theorem ciric_strictDataDependence_of_xi (hT : Metric.IsNonemptyClosedValued T)
    (hC : IsMultivaluedCiricContraction α β γ T) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1)
    {F : X → Set X} {η : ℝ} (hη : 0 ≤ η)
    (hTF : ∀ x : X, Metric.hausdorffEDist (T x) (F x) ≤ ENNReal.ofReal η)
    {x_star : X} (hx_star : x_star ∈ Function.strictMultivaluedFixedPoints T)
    {u_star : X} (hu_star : u_star ∈ Function.strictMultivaluedFixedPoints F) :
    dist x_star u_star ≤ ((1 + γ) / ((1 - α - β - γ) * ξ)) * η := by
  have h1abc := ciric_one_sub_sum_pos hC
  have hγ := ciric_gamma_nonneg hC
  have hL : 0 ≤ (1 + γ) / ((1 - α - β - γ) * ξ) :=
    div_nonneg (by linarith) (mul_pos h1abc hξ.1).le
  have hfu := Function.strictMultivaluedFixedPoints_subset_multivaluedFixedPoints F hu_star
  have hinf_edist : Metric.infEDist u_star (T u_star) ≤ ENNReal.ofReal η := by
    calc Metric.infEDist u_star (T u_star)
        ≤ Metric.hausdorffEDist (F u_star) (T u_star) :=
          Metric.infEDist_le_hausdorffEDist_of_mem hfu
      _ = Metric.hausdorffEDist (T u_star) (F u_star) := Metric.hausdorffEDist_comm
      _ ≤ ENNReal.ofReal η := hTF u_star
  have hinf_dist : Metric.infDist u_star (T u_star) ≤ η := by
    rw [Metric.infDist]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hinf_edist).trans
      (by rw [ENNReal.toReal_ofReal hη])
  rw [dist_comm]
  exact (ciric_dist_strictFixedPt_le_retraction_displacement hT hx_star hC hξ u_star).trans
    (mul_le_mul_of_nonneg_left hinf_dist hL)

/-- Data dependence property (`HasStrictDataDependence`) for a nonempty-closed-valued multivalued
Ćirić contraction with $\mathrm{SFix}(T) \ne \emptyset$. -/
theorem ciric_hasStrictDataDependence (hT : Metric.IsNonemptyClosedValued T)
    (hSFix : (Function.strictMultivaluedFixedPoints T).Nonempty)
    (hC : IsMultivaluedCiricContraction α β γ T) : HasStrictDataDependence T := by
  rcases hSFix with ⟨x₀, hx₀⟩
  have hTb := ciric_isClosedBoundedValued hT hx₀ hC
  have h1abc := ciric_one_sub_sum_pos hC
  have hγ := ciric_gamma_nonneg hC
  have hξ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine hasStrictDataDependence_iff.mpr
    ⟨(1 + γ) / ((1 - α - β - γ) * (1 / 2)), div_pos (by linarith) (by positivity),
      fun F _ hSFixF η hη hTF x_star hx_star ↦ ?_⟩
  rcases hSFixF with ⟨u_star, hu_star⟩
  exact ⟨u_star, hu_star,
    ciric_strictDataDependence_of_xi hTb.isNonemptyClosedValued hC hξ hη.le hTF hx_star hu_star⟩

/-- Ulam–Hyers stability (`IsUlamHyersStable`) with constant
$c = \frac{1 + \beta}{1 - \alpha - \beta - \gamma}$ for a nonempty-valued multivalued Ćirić
contraction with $\mathrm{SFix}(T) \ne \emptyset$. -/
theorem ciric_isUlamHyersStable (hT : IsNonemptyValued T)
    (hSFix : (Function.strictMultivaluedFixedPoints T).Nonempty)
    (hC : IsMultivaluedCiricContraction α β γ T) : IsUlamHyersStable T := by
  rcases hSFix with ⟨x_star, hx_star⟩
  have h1abc := ciric_one_sub_sum_pos hC
  have hβ := ciric_beta_nonneg hC
  refine isUlamHyersStable_iff.mpr
    ⟨(1 + β) / (1 - α - β - γ), div_pos (by linarith) h1abc,
      fun ε _ y_star hy_star ↦ ⟨x_star, hx_star, ?_⟩⟩
  have hinf_fin : Metric.infEDist y_star (T y_star) ≠ ⊤ :=
    Metric.infEDist_ne_top (hT.nonempty y_star)
  have hH_fin : Metric.hausdorffEDist (T y_star) (T x_star) ≠ ⊤ :=
    hC.hausdorffEDist_ne_top y_star x_star
  have htx : T x_star = {x_star} := Function.mem_strictMultivaluedFixedPoints.mp hx_star
  have h1 : dist y_star x_star ≤
      Metric.infDist y_star (T y_star) + Metric.hausdorffDist (T y_star) {x_star} := by
    have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hinf_fin, hH_fin⟩)
      (Metric.infEDist_le_infEDist_add_hausdorffEDist (x := y_star) (s := T y_star)
        (t := T x_star))
    rw [ENNReal.toReal_add hinf_fin hH_fin, ← Metric.infDist, ← Metric.infDist,
      ← Metric.hausdorffDist, htx, Metric.infDist_singleton] at hreal
    exact hreal
  have h2 : Metric.hausdorffDist (T y_star) {x_star} ≤
      α * dist y_star x_star + β * Metric.infDist x_star (T y_star) + γ * dist y_star x_star := by
    rw [Metric.hausdorffDist_comm]
    have hle := hC.hausdorffDist_le x_star y_star
    rwa [htx, Metric.infDist_singleton, dist_comm x_star y_star] at hle
  have h3 : Metric.infDist x_star (T y_star) ≤
      Metric.infDist y_star (T y_star) + dist y_star x_star := by
    simpa [dist_comm] using
      Metric.infDist_le_infDist_add_dist (x := x_star) (y := y_star) (s := T y_star)
  rw [div_mul_eq_mul_div, le_div_iff₀ h1abc]
  nlinarith

/-- Data dependence with respect to fixed points of a perturbed operator: for any
$F : X \to \mathcal{P}(X)$ with $\mathrm{Fix}(F) \ne \emptyset$ and
$H_e(T(x), F(x)) \le \mathrm{ofReal}(\eta)$ ($\eta > 0$), for each $x^* \in \mathrm{SFix}(T)$ there
exists $\widetilde{u} \in \mathrm{Fix}(F)$ with
$d(x^*, \widetilde{u}) \le \frac{1 + \beta}{1 - \alpha - \beta - \gamma} \eta$. -/
theorem ciric_data_dependence_for_fixedPoints (hC : IsMultivaluedCiricContraction α β γ T)
    {F : X → Set X} (hFixF : (Function.multivaluedFixedPoints F).Nonempty)
    {η : ℝ} (hη : 0 < η)
    (hTF : ∀ x : X, Metric.hausdorffEDist (T x) (F x) ≤ ENNReal.ofReal η)
    {x_star : X} (hx_star : x_star ∈ Function.strictMultivaluedFixedPoints T) :
    ∃ u_tilde ∈ Function.multivaluedFixedPoints F,
      dist x_star u_tilde ≤ ((1 + β) / (1 - α - β - γ)) * η := by
  rcases hFixF with ⟨u_tilde, hu_tilde⟩
  have h1abc := ciric_one_sub_sum_pos hC
  have hβ := ciric_beta_nonneg hC
  have hc_nonneg : 0 ≤ (1 + β) / (1 - α - β - γ) := div_nonneg (by linarith) h1abc.le
  have hinf_edist : Metric.infEDist u_tilde (T u_tilde) ≤ ENNReal.ofReal η := by
    calc Metric.infEDist u_tilde (T u_tilde)
        ≤ Metric.hausdorffEDist (F u_tilde) (T u_tilde) :=
          Metric.infEDist_le_hausdorffEDist_of_mem (Function.mem_multivaluedFixedPoints.mp hu_tilde)
      _ = Metric.hausdorffEDist (T u_tilde) (F u_tilde) := Metric.hausdorffEDist_comm
      _ ≤ ENNReal.ofReal η := hTF u_tilde
  have hinf_dist : Metric.infDist u_tilde (T u_tilde) ≤ η := by
    rw [Metric.infDist]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hinf_edist).trans
      (by rw [ENNReal.toReal_ofReal hη.le])
  refine ⟨u_tilde, hu_tilde, ?_⟩
  rw [dist_comm]
  have hle := ciric_dist_strictFixedPt_le_one_add_beta_div hx_star hC u_tilde
  rw [add_comm β 1] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left hinf_dist hc_nonneg)

/-- Every nonempty-valued multivalued Ćirić contraction with $\mathrm{SFix}(T) \ne \emptyset$ is a
multivalued strong quasi-contraction. -/
theorem ciric_isMultivaluedStrongQuasiContraction (hT : IsNonemptyValued T)
    (hSFix : (Function.strictMultivaluedFixedPoints T).Nonempty)
    (hC : IsMultivaluedCiricContraction α β γ T) : IsMultivaluedStrongQuasiContraction T := by
  rcases hSFix with ⟨x₀, hx₀⟩
  have hTb := ciric_isNonemptyBoundedValued hT hx₀ hC
  let k : ℝ := (α + β) / (1 - γ)
  have hk0 : 0 ≤ k := ciric_ratio_nonneg hC
  have hk1 : k < 1 := ciric_ratio_lt_one hC
  refine isMultivaluedStrongQuasiContraction_iff.mpr
    ⟨⟨x₀, hx₀⟩, (k + 1) / 2, ⟨by linarith, by linarith⟩, fun x_star hx_star x ↦ ?_⟩
  have hfin := hTb.hausdorffEDist_singleton_ne_top x_star x
  have hkle : k ≤ (k + 1) / 2 := by linarith
  calc Metric.infDist x_star (T x)
      ≤ Metric.hausdorffDist {x_star} (T x) :=
        infDist_le_hausdorffDist_of_mem (mem_singleton x_star) hfin
    _ = Metric.hausdorffDist (T x) {x_star} := Metric.hausdorffDist_comm
    _ ≤ k * dist x x_star := ciric_hausdorffDist_strictFixedPt_le hx_star hC x
    _ ≤ ((k + 1) / 2) * dist x x_star := mul_le_mul_of_nonneg_right hkle dist_nonneg

end DataDependenceAndUlamHyers

/-! ### Non-Vacuous Intended-Domain Witness on $\mathbb{R}$ -/

section Witness

private lemma exists_mem_closedBall_zero_dist_le_abs_sub {a b u : ℝ} (hb : 0 ≤ b)
    (hu : u ∈ Metric.closedBall (0 : ℝ) a) :
    ∃ v ∈ Metric.closedBall (0 : ℝ) b, dist u v ≤ |a - b| := by
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hu
  refine ⟨max (-b) (min b u), ?_, ?_⟩
  · rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · rw [Real.dist_eq, abs_le]
    rcases le_total b u with hbu | hub
    · rw [min_eq_left hbu, max_eq_right (by linarith)]
      exact ⟨by linarith [abs_nonneg (a - b)], by linarith [le_abs_self (a - b)]⟩
    · rw [min_eq_right hub]
      rcases le_total (-b) u with hnbu | hunb
      · rw [max_eq_right hnbu]
        exact ⟨by linarith [abs_nonneg (a - b)], by linarith [abs_nonneg (a - b)]⟩
      · rw [max_eq_left hunb]
        exact ⟨by linarith [le_abs_self (a - b)], by linarith [abs_nonneg (a - b)]⟩

/-- The genuinely multivalued operator $T(x) = \overline{B}(0, |x|/4)$ on $\mathbb{R}$ is
nonempty-closed-valued ($T : \mathbb{R} \to P_{cl}(\mathbb{R})$). -/
theorem isNonemptyClosedValued_closedBall_abs_div_four :
    Metric.IsNonemptyClosedValued (fun x : ℝ ↦ Metric.closedBall 0 (|x| / 4)) :=
  Metric.isNonemptyClosedValued_iff.mpr fun x ↦
    ⟨Metric.nonempty_closedBall.mpr (by positivity), Metric.isClosed_closedBall⟩

/-- The origin $0 \in \mathbb{R}$ is a strict fixed point of $T(x) = \overline{B}(0, |x|/4)$. -/
theorem zero_mem_strictFixedPoints_closedBall_abs_div_four :
    (0 : ℝ) ∈ Function.strictMultivaluedFixedPoints
      (fun x : ℝ ↦ Metric.closedBall 0 (|x| / 4)) := by
  simp [Function.mem_strictMultivaluedFixedPoints]

/-- At $x = 1$, the value $T(1) = \overline{B}(0, 1/4) = [-1/4, 1/4]$ is nontrivial (contains at
least two distinct points), confirming that $T$ is genuinely multivalued. -/
theorem nontrivial_closedBall_abs_div_four_one :
    (Metric.closedBall (0 : ℝ) (|(1 : ℝ)| / 4)).Nontrivial :=
  ⟨0, by norm_num [Real.dist_eq], 1 / 4, by norm_num [Real.dist_eq], by norm_num⟩

/-- The genuinely multivalued operator $T(x) = \overline{B}(0, |x|/4)$ on $\mathbb{R}$ satisfies
`IsMultivaluedCiricContraction (1 / 4) 0 0 T`. -/
theorem isMultivaluedCiricContraction_closedBall_abs_div_four :
    IsMultivaluedCiricContraction (1 / 4) 0 0
      (fun x : ℝ ↦ Metric.closedBall 0 (|x| / 4)) := by
  have hcb : Metric.IsClosedBoundedValued (fun x : ℝ ↦ Metric.closedBall 0 (|x| / 4)) :=
    fun _ ↦ Metric.isClosedBounded_closedBall (by positivity)
  rw [isMultivaluedCiricContraction_iff_hausdorffDist
    (fun x y ↦ (hcb.isClosedBounded x).hausdorffEDist_ne_top (hcb.isClosedBounded y))]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun x y ↦ ?_⟩
  simp only [zero_mul, add_zero]
  have hrad : |(|x| / 4 - |y| / 4)| ≤ (1 / 4 : ℝ) * dist x y := by
    rw [Real.dist_eq]
    have hsub : |x| / 4 - |y| / 4 = (|x| - |y|) / 4 := by ring
    rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (abs_abs_sub_abs_le_abs_sub x y) (by norm_num)
  refine Metric.hausdorffDist_le_of_mem_dist (by positivity) (fun u hu ↦ ?_) (fun v hv ↦ ?_)
  · obtain ⟨v, hv, huv⟩ :=
      exists_mem_closedBall_zero_dist_le_abs_sub (b := |y| / 4) (by positivity) hu
    exact ⟨v, hv, huv.trans hrad⟩
  · obtain ⟨u, hu, hvu⟩ :=
      exists_mem_closedBall_zero_dist_le_abs_sub (b := |x| / 4) (by positivity) hv
    rw [abs_sub_comm] at hvu; exact ⟨u, hu, hvu.trans hrad⟩

end Witness

end Papers.arxiv_2503_00207
