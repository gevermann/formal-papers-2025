module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Emma Caizergues, François Durand, Marc Noy,
Élie de Panafieu, and Vlady Ravelomanana, "Probability of a Condorcet Winner for Large
Electorates: An Analytic Combinatorics Approach", arXiv:2505.06028 (v1),
https://arxiv.org/abs/2505.06028. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Analytic.Multivariate.CumulantDaffodil
public import PaperLib.Combinatorics.Analytic.Multivariate.Defs
public import PaperLib.Combinatorics.Analytic.Multivariate.RankPeriodicity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2505_06028.Defs

/-!
# Saddle-Point Method, Cumulant Geometry, and Coordinate Inversion for GIC (`arXiv:2505.06028`)

Formalization of Sections 3.3 and 7.1 and Appendix B (Sections B.1, B.2, and B.3) of
Emma Caizergues, François Durand, Marc Noy, Élie de Panafieu, and Vlady Ravelomanana,
*Probability of a Condorcet Winner for Large Electorates: An Analytic Combinatorics Approach*
(`arXiv:2505.06028v1`).

## Main declarations

- `Culture.cumulantGF`, `Culture.cumulantGrad`, `Culture.cumulantHessian`,
  `Culture.IsLogSaddlePoint`, `Culture.charPolyFirstDeriv`, `Culture.charPolyHessian`,
  `Culture.cumulantGrad_eq_mul_charPolyFirstDeriv_div`,
  `Culture.cumulantHessian_eq_at_logSaddlePoint`: cumulant generating function
  $K(\bm{t}) = \log P(e^{\bm{t}})$, log saddle point $\nabla K(\bm{\tau}) = \bm{\beta}$,
  first derivatives and Hessian $\mathcal{H}_P$ of the characteristic polynomial, and the
  Hessian decomposition identity.
- `Culture.zero_mem_coeffSupport_charSeries`, `Culture.single_mem_coeffSupport_charSeries`,
  `Culture.charSeries_ne_zero`, `Culture.hasFullRank_charSeries`,
  `Culture.isAperiodic_charSeries`, `Culture.posDef_cumulantHessian`,
  `Culture.det_cumulantHessian_pos`, `Culture.log_subsetProb_add_le_cumulantGF_sub`,
  `Culture.coercive_cumulantGF_sub`, `Culture.cumulantGF_sub_lt_of_isLogSaddlePoint`,
  `Culture.eq_of_isLogSaddlePoint`, `Culture.evalReal_div_prod_rpow_gt_of_isLogSaddlePoint`,
  `Culture.evalReal_div_prod_rpow_lt_one_of_isLogSaddlePoint`: Appendix B.1 verification of full
  support rank, aperiodicity, positive-definiteness of $\mathcal{H}_K$, coercivity of
  $K(\bm{t}) - \bm{\lambda}^{\mathsf{T}} \bm{t}$, and strict global optimality and uniqueness of
  the saddle point.
- `Culture.correlationScalingVec`, `Culture.correlationScalingMatrix`,
  `Culture.pairwiseCorrelationMatrix`, `Culture.pairwiseCorrelationMatrix_eq_four_smul`,
  `Culture.correlationScalingMatrix_eq_one_of_condorcet`,
  `Culture.pairwiseCorrelationMatrix_eq_four_smul_of_condorcet`: Appendix B.2 relation
  $R_m = 4 D \mathcal{H}_K(\bm{\tau}) D$ between the cumulant Hessian matrix and the
  Niemi-Weisberg / Krishnamoorthy-Raghavarao pairwise correlation matrix.
- `transformedExponents`, `Culture.transformedCharPoly`, `Culture.transformedCharSeries`,
  `Culture.transformedCharPoly_univ_empty`, `Culture.eval_transformedCharPoly_erase_insert`,
  `transformedThreshold`, `Culture.transformedObjective`,
  `Culture.transformedObjective_erase_insert`,
  `Culture.cumulantGrad_transformedCharSeries_erase_insert`,
  `Culture.cumulantGrad_transformedCharSeries_erase_insert_eq_iff`: Section 7.1 and Appendix B.3
  transformed characteristic polynomial $P_{\mathcal{Y}}^{\mathcal{X}}$, the flip-flop identity,
  and Lemma 2
  on saddle-point coordinate inversion.

## Source correspondence

- `arxiv.tex`:
  - Section 3.3 (`\label{sec_saddle-point-method}`, Definition `\label{def_K-tau-etc}`, Equation
    `\label{eq_hessian-of-K-in-tau}`, lines 602–732): `Culture.cumulantGF`, `Culture.cumulantGrad`,
    `Culture.cumulantHessian`, `Culture.IsLogSaddlePoint`, `Culture.charPolyFirstDeriv`,
    `Culture.charPolyHessian`, `Culture.cumulantGrad_eq_mul_charPolyFirstDeriv_div`,
    `Culture.cumulantHessian_eq_at_logSaddlePoint`.
  - Section 4.1 (line 749) and Appendix B.1 (`\label{sec_P_theorem_conditions}`, Lemma
    `\label{th_conditions-P-satisfied}`, lines 4396–4474):
    `Culture.zero_mem_coeffSupport_charSeries`, `Culture.single_mem_coeffSupport_charSeries`,
    `Culture.hasFullRank_charSeries`, `Culture.isAperiodic_charSeries`,
    `Culture.posDef_cumulantHessian`, `Culture.det_cumulantHessian_pos`,
    `Culture.log_subsetProb_add_le_cumulantGF_sub`, `Culture.coercive_cumulantGF_sub`,
    `Culture.cumulantGF_sub_lt_of_isLogSaddlePoint`, `Culture.eq_of_isLogSaddlePoint`,
    `Culture.evalReal_div_prod_rpow_gt_of_isLogSaddlePoint`,
    `Culture.evalReal_div_prod_rpow_lt_one_of_isLogSaddlePoint`.
  - Appendix B.2 (`\label{sec_link-matrices}`, lines 4477–4528):
    `Culture.correlationScalingVec`, `Culture.correlationScalingMatrix`,
    `Culture.pairwiseCorrelationMatrix`, `Culture.pairwiseCorrelationMatrix_eq_four_smul`,
    `Culture.correlationScalingMatrix_eq_one_of_condorcet`,
    `Culture.pairwiseCorrelationMatrix_eq_four_smul_of_condorcet`.
  - Section 7.1 (`\label{sec_supercritical-theoretical-result}`, Lemma
    `\label{th_supercritical-becomes-subcritical}`, lines 1341–1370) and Appendix B.3
    (`\label{sec_appendix-flip-flop}`, Equation `\label{eq_polynomials-flip-flap}`,
    lines 4532–4558): `transformedExponents`, `Culture.transformedCharPoly`,
    `Culture.transformedCharSeries`, `Culture.transformedCharPoly_univ_empty`,
    `Culture.eval_transformedCharPoly_erase_insert`, `transformedThreshold`,
    `Culture.transformedObjective`, `Culture.transformedObjective_erase_insert`,
    `Culture.cumulantGrad_transformedCharSeries_erase_insert`,
    `Culture.cumulantGrad_transformedCharSeries_erase_insert_eq_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_06028

/-! ### 1. Cumulant Generating Function, Log Saddle Point, and Hessian Identity (Section 3.3) -/

/-- The indicator exponent multi-index of the empty subset $\emptyset$ is $0$. -/
@[simp]
theorem indicatorExponents_empty {d : ℕ} :
    indicatorExponents (∅ : Finset (Fin d)) = 0 := by
  ext j
  simp

/-- The indicator exponent multi-index of a singleton subset $\{j\}$ is `Finsupp.single j 1`. -/
@[simp]
theorem indicatorExponents_singleton {d : ℕ} (j : Fin d) :
    indicatorExponents ({j} : Finset (Fin d)) = Finsupp.single j 1 := by
  ext l
  simp [Finsupp.single_apply, eq_comm]

/-- For any vector $x \in \mathbb{R}^d$ and subset $X \subseteq \{1, \dots, d\}$, the monomial
product $\prod_l x_l^{(\bm{1}_X)_l}$ equals $\prod_{l \in X} x_l$. -/
theorem prod_pow_indicatorExponents {d : ℕ} (X : Finset (Fin d)) (x : Fin d → ℝ) :
    (∏ l : Fin d, x l ^ (indicatorExponents X l)) = ∏ l ∈ X, x l := by
  have hcongr :
      (∏ l : Fin d, x l ^ (indicatorExponents X l)) =
        ∏ l : Fin d, (if l ∈ X then x l else 1) := by
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [indicatorExponents_apply]
    split_ifs <;> simp
  rw [hcongr, ← Finset.prod_filter]
  simp

namespace Culture

/-- For any exponent map $e$ on subsets and any function $g$ on multi-indices, summing
$([x^n] \sum_S p_S x^{e(S)}) g(n)$ over all multi-indices $n$ reduces to the finite sum
$\sum_S p_S g(e(S))$. -/
theorem tsum_coeff_sum_monomial_subsetProb_mul {m : ℕ} [NeZero m] (C : Culture m)
    (e : Finset (Fin (m - 1)) → (Fin (m - 1) →₀ ℕ))
    (g : (Fin (m - 1) →₀ ℕ) → ℝ) :
    (∑' n : Fin (m - 1) →₀ ℕ,
      MvPowerSeries.coeff n
        ((∑ S : Finset (Fin (m - 1)), MvPolynomial.monomial (e S) (C.subsetProb S) :
          MvPolynomial (Fin (m - 1)) ℝ) : MvPowerSeries (Fin (m - 1)) ℝ) * g n) =
      ∑ S : Finset (Fin (m - 1)), C.subsetProb S * g (e S) := by
  classical
  let F : Finset (Fin (m - 1) →₀ ℕ) := Finset.univ.image e
  rw [tsum_eq_sum (s := F)]
  · simp_rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hmem : e S ∈ F := Finset.mem_image_of_mem e (Finset.mem_univ S)
    rw [Finset.sum_eq_single (e S)]
    · simp
    · intro n _ hne
      simp [hne.symm]
    · intro hn
      exact False.elim (hn hmem)
  · intro n hn
    have hzero :
        MvPowerSeries.coeff n
          ((∑ S : Finset (Fin (m - 1)), MvPolynomial.monomial (e S) (C.subsetProb S) :
            MvPolynomial (Fin (m - 1)) ℝ) : MvPowerSeries (Fin (m - 1)) ℝ) = 0 := by
      rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun S _ ↦ ?_
      rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
      intro heq
      exact False.elim (hn (heq ▸ Finset.mem_image_of_mem e (Finset.mem_univ S)))
    rw [hzero, zero_mul]

/-- Summing $([x^n] P(x)) g(n)$ over all multi-indices $n$ reduces to the subset sum
$\sum_{X \subseteq \mathcal{A}} p_X g(\bm{1}_X)$. -/
theorem tsum_coeff_charSeries_mul {m : ℕ} [NeZero m] (C : Culture m)
    (g : (Fin (m - 1) →₀ ℕ) → ℝ) :
    (∑' n : Fin (m - 1) →₀ ℕ, MvPowerSeries.coeff n C.charSeries * g n) =
      ∑ X : Finset (Fin (m - 1)), C.subsetProb X * g (indicatorExponents X) := by
  rw [charSeries_def, charPoly_def]
  exact C.tsum_coeff_sum_monomial_subsetProb_mul indicatorExponents g

/-- Explicit subset expansion of the characteristic polynomial evaluation:
$P(\bm{x}) = \sum_{\mathcal{X} \subseteq \mathcal{A}} p_{\mathcal{X}}
\prod_{l \in \mathcal{X}} x_l$. -/
theorem evalReal_charSeries_eq_sum_subsetProb {m : ℕ} [NeZero m] (C : Culture m)
    (x : Fin (m - 1) → ℝ) :
    C.charSeries.evalReal x =
      ∑ X : Finset (Fin (m - 1)), C.subsetProb X * ∏ l ∈ X, x l := by
  rw [MvPowerSeries.evalReal_def, C.tsum_coeff_charSeries_mul]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [prod_pow_indicatorExponents]

/-- Evaluating the characteristic formal power series `C.charSeries` at $\bm{1} = (1, \dots, 1)$
gives $1$. -/
@[simp]
theorem evalReal_one_charSeries {m : ℕ} [NeZero m] (C : Culture m) :
    C.charSeries.evalReal (fun _ ↦ 1) = 1 := by
  rw [charSeries_def, MvPowerSeries.evalReal_coe_mvPolynomial, eval_one_charPoly]

/-- The characteristic polynomial `C.charPoly` of any culture is nonzero. -/
theorem charPoly_ne_zero {m : ℕ} [NeZero m] (C : Culture m) :
    C.charPoly ≠ 0 := by
  intro h
  have h1 := C.eval_one_charPoly
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- The characteristic formal power series `C.charSeries` of any culture is nonzero. -/
theorem charSeries_ne_zero {m : ℕ} [NeZero m] (C : Culture m) :
    C.charSeries ≠ 0 := by
  rw [charSeries_def]
  exact MvPowerSeries.coe_mvPolynomial_ne_zero_iff.mpr C.charPoly_ne_zero

/-- The characteristic series `C.charSeries` converges absolutely on every closed polydisc. -/
theorem onClosedPolydisc_charSeries {m : ℕ} [NeZero m] (C : Culture m)
    (r : Fin (m - 1) → ℝ) :
    C.charSeries.OnClosedPolydisc r := by
  rw [charSeries_def]
  exact MvPowerSeries.onClosedPolydisc_coe_mvPolynomial C.charPoly r

/-- For any positive vector $x \in (0, \infty)^{m-1}$, the characteristic series evaluation
`C.charSeries.evalReal x` is strictly positive. -/
theorem evalReal_charSeries_pos {m : ℕ} [NeZero m] (C : Culture m)
    {x : Fin (m - 1) → ℝ} (hx : ∀ j, 0 < x j) :
    0 < C.charSeries.evalReal x :=
  MvPowerSeries.evalReal_pos_of_ne_zero C.charSeries_ne_zero
    (C.onClosedPolydisc_charSeries x) hx

/-- For any tilt vector $t \in \mathbb{R}^{m-1}$, `C.charSeries.evalReal (Real.expVec t)` is
strictly positive. -/
theorem evalReal_expVec_charSeries_pos {m : ℕ} [NeZero m] (C : Culture m)
    (t : Fin (m - 1) → ℝ) :
    0 < C.charSeries.evalReal (Real.expVec t) :=
  C.evalReal_charSeries_pos (Real.expVec_pos t)

/-- Expectation of any function $g(n)$ under the Boltzmann distribution of `C.charSeries` at tilt
parameter $t$ reduces to a finite sum over subsets $X \subseteq \mathcal{A}$. -/
theorem tsum_boltzmannProb_charSeries_mul {m : ℕ} [NeZero m] (C : Culture m)
    (t : Fin (m - 1) → ℝ) (g : (Fin (m - 1) →₀ ℕ) → ℝ) :
    (∑' n : Fin (m - 1) →₀ ℕ, C.charSeries.boltzmannProb t n * g n) =
      (∑ X : Finset (Fin (m - 1)),
        C.subsetProb X * (∏ l ∈ X, Real.expVec t l) * g (indicatorExponents X)) /
        C.charSeries.evalReal (Real.expVec t) := by
  have hrewrite :
      (fun n : Fin (m - 1) →₀ ℕ ↦ C.charSeries.boltzmannProb t n * g n) =
        fun n ↦ (MvPowerSeries.coeff n C.charSeries *
          ((∏ l : Fin (m - 1), (Real.expVec t l) ^ (n l)) * g n)) /
          C.charSeries.evalReal (Real.expVec t) := by
    ext n
    rw [MvPowerSeries.boltzmannProb_def, MvPowerSeries.boltzmannWeight_eq_coeff_mul_prod_exp]
    simp only [Real.expVec_apply]
    ring
  rw [hrewrite, tsum_div_const, C.tsum_coeff_charSeries_mul]
  congr 1
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [prod_pow_indicatorExponents, mul_assoc]

/-- The cumulant generating function $K(\bm{t}) = \log P(e^{\bm{t}})$ of a General Independent
Culture $C$. -/
noncomputable def cumulantGF {m : ℕ} [NeZero m] (C : Culture m) (t : Fin (m - 1) → ℝ) : ℝ :=
  C.charSeries.cumulantGF t

/-- Unfolding definition of `Culture.cumulantGF`. -/
theorem cumulantGF_def {m : ℕ} [NeZero m] (C : Culture m) (t : Fin (m - 1) → ℝ) :
    C.cumulantGF t = C.charSeries.cumulantGF t := by
  rfl

/-- The gradient $\nabla K(\bm{t})$ of the cumulant generating function of a culture $C$. -/
noncomputable def cumulantGrad {m : ℕ} [NeZero m] (C : Culture m)
    (t : Fin (m - 1) → ℝ) : Fin (m - 1) → ℝ :=
  C.charSeries.cumulantGrad t

/-- Unfolding definition of `Culture.cumulantGrad`. -/
theorem cumulantGrad_def {m : ℕ} [NeZero m] (C : Culture m) (t : Fin (m - 1) → ℝ) :
    C.cumulantGrad t = C.charSeries.cumulantGrad t := by
  rfl

@[simp, grind =]
theorem cumulantGrad_apply {m : ℕ} [NeZero m] (C : Culture m)
    (t : Fin (m - 1) → ℝ) (j : Fin (m - 1)) :
    C.cumulantGrad t j = C.charSeries.cumulantGrad t j := by
  rfl

/-- The Hessian matrix $\mathcal{H}_K(\bm{t})$ of the cumulant generating function of a culture
$C$. -/
noncomputable def cumulantHessian {m : ℕ} [NeZero m] (C : Culture m)
    (t : Fin (m - 1) → ℝ) : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ :=
  C.charSeries.cumulantHessian t

/-- Unfolding definition of `Culture.cumulantHessian`. -/
theorem cumulantHessian_def {m : ℕ} [NeZero m] (C : Culture m) (t : Fin (m - 1) → ℝ) :
    C.cumulantHessian t = C.charSeries.cumulantHessian t := by
  rfl

@[simp, grind =]
theorem cumulantHessian_apply {m : ℕ} [NeZero m] (C : Culture m)
    (t : Fin (m - 1) → ℝ) (j k : Fin (m - 1)) :
    C.cumulantHessian t j k = C.charSeries.cumulantHessian t j k := by
  rfl

/-- Predicate asserting that $\bm{\tau} \in \mathbb{R}^{m-1}$ is a log saddle point of culture $C$
for victory threshold vector $\bm{\alpha}$, i.e.,
$\nabla K(\bm{\tau}) = \bm{\beta} = \bm{1} - \bm{\alpha}$. -/
def IsLogSaddlePoint {m : ℕ} [NeZero m] (C : Culture m)
    (α : Fin (m - 1) → ℝ) (τ : Fin (m - 1) → ℝ) : Prop :=
  C.cumulantGrad τ = complementThreshold α

/-- Unfolding definition of `Culture.IsLogSaddlePoint`. -/
theorem isLogSaddlePoint_def {m : ℕ} [NeZero m] (C : Culture m)
    (α : Fin (m - 1) → ℝ) (τ : Fin (m - 1) → ℝ) :
    C.IsLogSaddlePoint α τ ↔ C.cumulantGrad τ = complementThreshold α := by
  rfl

@[simp, grind =]
theorem isLogSaddlePoint_iff {m : ℕ} [NeZero m] {C : Culture m}
    {α : Fin (m - 1) → ℝ} {τ : Fin (m - 1) → ℝ} :
    C.IsLogSaddlePoint α τ ↔ C.cumulantGrad τ = complementThreshold α := by
  rfl

/-- First partial derivative
$\frac{\partial P}{\partial x_j}(\bm{x}) =
\sum_{\mathcal{X} \ni j} p_{\mathcal{X}} \prod_{l \in \mathcal{X} \setminus \{j\}} x_l$
of the characteristic polynomial $P(\bm{x})$ at $\bm{x} \in \mathbb{R}^{m-1}$. -/
noncomputable def charPolyFirstDeriv {m : ℕ} [NeZero m] (C : Culture m)
    (x : Fin (m - 1) → ℝ) (j : Fin (m - 1)) : ℝ :=
  ∑ X ∈ Finset.univ.filter (fun X : Finset (Fin (m - 1)) ↦ j ∈ X),
    C.subsetProb X * ∏ l ∈ X.erase j, x l

/-- Unfolding definition of `Culture.charPolyFirstDeriv`. -/
theorem charPolyFirstDeriv_def {m : ℕ} [NeZero m] (C : Culture m)
    (x : Fin (m - 1) → ℝ) (j : Fin (m - 1)) :
    C.charPolyFirstDeriv x j =
      ∑ X ∈ Finset.univ.filter (fun X : Finset (Fin (m - 1)) ↦ j ∈ X),
        C.subsetProb X * ∏ l ∈ X.erase j, x l := by
  rfl

/-- Hessian matrix $\mathcal{H}_P(\bm{x})$ of second partial derivatives of the multilinear
characteristic polynomial $P(\bm{x})$ at $\bm{x} \in \mathbb{R}^{m-1}$. -/
noncomputable def charPolyHessian {m : ℕ} [NeZero m] (C : Culture m)
    (x : Fin (m - 1) → ℝ) : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ :=
  fun j k ↦
    if j = k then 0
    else
      ∑ X ∈ Finset.univ.filter (fun X : Finset (Fin (m - 1)) ↦ j ∈ X ∧ k ∈ X),
        C.subsetProb X * ∏ l ∈ (X.erase j).erase k, x l

/-- Unfolding definition of `Culture.charPolyHessian`. -/
theorem charPolyHessian_def {m : ℕ} [NeZero m] (C : Culture m)
    (x : Fin (m - 1) → ℝ) :
    C.charPolyHessian x =
      fun j k ↦
        if j = k then 0
        else
          ∑ X ∈ Finset.univ.filter (fun X : Finset (Fin (m - 1)) ↦ j ∈ X ∧ k ∈ X),
            C.subsetProb X * ∏ l ∈ (X.erase j).erase k, x l := by
  rfl

@[simp, grind =]
theorem charPolyHessian_apply {m : ℕ} [NeZero m] (C : Culture m)
    (x : Fin (m - 1) → ℝ) (j k : Fin (m - 1)) :
    C.charPolyHessian x j k =
      if j = k then 0
      else
        ∑ X ∈ Finset.univ.filter (fun X : Finset (Fin (m - 1)) ↦ j ∈ X ∧ k ∈ X),
          C.subsetProb X * ∏ l ∈ (X.erase j).erase k, x l := by
  rfl

/-- Expression of the cumulant gradient in terms of the first partial derivative of $P$:
$\frac{\partial K}{\partial t_j}(\bm{t}) =
\frac{e^{t_j} \partial_j P(e^{\bm{t}})}{P(e^{\bm{t}})}$. -/
theorem cumulantGrad_eq_mul_charPolyFirstDeriv_div {m : ℕ} [NeZero m] (C : Culture m)
    (t : Fin (m - 1) → ℝ) (j : Fin (m - 1)) :
    C.cumulantGrad t j =
      Real.expVec t j * C.charPolyFirstDeriv (Real.expVec t) j /
        C.charSeries.evalReal (Real.expVec t) := by
  rw [cumulantGrad_apply, MvPowerSeries.cumulantGrad_apply, C.tsum_boltzmannProb_charSeries_mul]
  congr 1
  simp only [indicatorExponents_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_ite,
    mul_one, mul_zero, ← Finset.sum_filter]
  rw [charPolyFirstDeriv_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun X hX ↦ ?_
  rw [Finset.mem_filter] at hX
  rw [← Finset.mul_prod_erase X (Real.expVec t) hX.2]
  ring

/-- General decomposition of the cumulant Hessian $\mathcal{H}_K(\bm{t})$ in terms of the
characteristic polynomial Hessian $\mathcal{H}_P(e^{\bm{t}})$ and the mean vector
$\bm{\mu} = \nabla K(\bm{t})$. -/
theorem cumulantHessian_eq {m : ℕ} [NeZero m] (C : Culture m) (t : Fin (m - 1) → ℝ) :
    C.cumulantHessian t =
      (1 / C.charSeries.evalReal (Real.expVec t)) •
        (Matrix.diagonal (Real.expVec t) * C.charPolyHessian (Real.expVec t) *
          Matrix.diagonal (Real.expVec t)) +
        Matrix.diagonal (C.cumulantGrad t) -
        Matrix.vecMulVec (C.cumulantGrad t) (C.cumulantGrad t) := by
  set ζ := Real.expVec t
  set μ := C.cumulantGrad t
  ext j k
  have hEntry :
      C.cumulantHessian t j k =
        ∑' n : Fin (m - 1) →₀ ℕ,
          C.charSeries.boltzmannProb t n *
            (((n j : ℝ) - μ j) * ((n k : ℝ) - μ k)) := by
    rw [cumulantHessian_apply, MvPowerSeries.cumulantHessian_apply]
    refine tsum_congr fun n ↦ ?_
    dsimp [μ]
    rw [cumulantGrad_apply, cumulantGrad_apply]
    ring
  rw [hEntry, C.tsum_boltzmannProb_charSeries_mul]
  have hsum_one :
      (∑ X : Finset (Fin (m - 1)), C.subsetProb X * ∏ l ∈ X, ζ l) =
        C.charSeries.evalReal ζ :=
    (C.evalReal_charSeries_eq_sum_subsetProb ζ).symm
  have hsum_j :
      (∑ X : Finset (Fin (m - 1)),
        C.subsetProb X * (∏ l ∈ X, ζ l) * (indicatorExponents X j : ℝ)) =
        μ j * C.charSeries.evalReal ζ := by
    have hgj := C.tsum_boltzmannProb_charSeries_mul t (fun n ↦ (n j : ℝ))
    rw [← MvPowerSeries.cumulantGrad_apply, ← cumulantGrad_apply] at hgj
    exact (div_eq_iff (C.evalReal_expVec_charSeries_pos t).ne').mp hgj.symm
  have hsum_k :
      (∑ X : Finset (Fin (m - 1)),
        C.subsetProb X * (∏ l ∈ X, ζ l) * (indicatorExponents X k : ℝ)) =
        μ k * C.charSeries.evalReal ζ := by
    have hgk := C.tsum_boltzmannProb_charSeries_mul t (fun n ↦ (n k : ℝ))
    rw [← MvPowerSeries.cumulantGrad_apply, ← cumulantGrad_apply] at hgk
    exact (div_eq_iff (C.evalReal_expVec_charSeries_pos t).ne').mp hgk.symm
  have hexpand :
      (∑ X : Finset (Fin (m - 1)),
        C.subsetProb X * (∏ l ∈ X, ζ l) *
          (((indicatorExponents X j : ℝ) - μ j) * ((indicatorExponents X k : ℝ) - μ k))) =
        (∑ X : Finset (Fin (m - 1)),
          C.subsetProb X * (∏ l ∈ X, ζ l) *
            ((indicatorExponents X j : ℝ) * (indicatorExponents X k : ℝ))) -
          μ j * μ k * C.charSeries.evalReal ζ := by
    have hsplit :
        ∀ X : Finset (Fin (m - 1)),
          C.subsetProb X * (∏ l ∈ X, ζ l) *
            (((indicatorExponents X j : ℝ) - μ j) * ((indicatorExponents X k : ℝ) - μ k)) =
            C.subsetProb X * (∏ l ∈ X, ζ l) *
              ((indicatorExponents X j : ℝ) * (indicatorExponents X k : ℝ)) -
              μ k * (C.subsetProb X * (∏ l ∈ X, ζ l) * (indicatorExponents X j : ℝ)) -
              μ j * (C.subsetProb X * (∏ l ∈ X, ζ l) * (indicatorExponents X k : ℝ)) +
              (μ j * μ k) * (C.subsetProb X * ∏ l ∈ X, ζ l) := by
      intro X
      ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hsum_j, hsum_k, hsum_one]
    ring
  rw [hexpand, sub_div, mul_div_cancel_right₀ _ (C.evalReal_expVec_charSeries_pos t).ne']
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.vecMulVec_apply, charPolyHessian_apply]
  by_cases hjk : j = k
  · subst k
    have hsq :
        ∀ X : Finset (Fin (m - 1)),
          (indicatorExponents X j : ℝ) * (indicatorExponents X j : ℝ) =
            (indicatorExponents X j : ℝ) := by
      intro X
      rw [indicatorExponents_apply]
      split_ifs <;> norm_num
    simp_rw [hsq]
    rw [hsum_j, mul_div_cancel_right₀ _ (C.evalReal_expVec_charSeries_pos t).ne',
      Matrix.diagonal_apply_eq]
    simp only [ite_true]
    ring
  · have hprod_ind :
        (∑ X : Finset (Fin (m - 1)),
          C.subsetProb X * (∏ l ∈ X, ζ l) *
            ((indicatorExponents X j : ℝ) * (indicatorExponents X k : ℝ))) =
          ζ j *
            (∑ X ∈ Finset.univ.filter (fun X : Finset (Fin (m - 1)) ↦ j ∈ X ∧ k ∈ X),
              C.subsetProb X * ∏ l ∈ (X.erase j).erase k, ζ l) * ζ k := by
      have hite :
          ∀ X : Finset (Fin (m - 1)),
            (indicatorExponents X j : ℝ) * (indicatorExponents X k : ℝ) =
              if j ∈ X ∧ k ∈ X then 1 else 0 := by
        intro X
        simp only [indicatorExponents_apply]
        by_cases hj : j ∈ X <;> by_cases hk : k ∈ X <;> simp [hj, hk]
      simp_rw [hite, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.mul_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun X hX ↦ ?_
      rw [Finset.mem_filter] at hX
      have hjX : j ∈ X := hX.2.1
      have hk_erase : k ∈ X.erase j := Finset.mem_erase.mpr ⟨Ne.symm hjk, hX.2.2⟩
      rw [← Finset.mul_prod_erase X ζ hjX, ← Finset.mul_prod_erase (X.erase j) ζ hk_erase]
      ring
    rw [hprod_ind, Matrix.diagonal_apply_ne _ hjk]
    simp only [hjk, ite_false]
    ring

/-- Equation (6) (`\label{eq_hessian-of-K-in-tau}`, line 649): at a log saddle point
$\nabla K(\bm{\tau}) = \bm{\beta}$, with $\bm{\zeta} = e^{\bm{\tau}}$,
$\mathcal{H}_K(\bm{\tau}) = \frac{1}{P(\bm{\zeta})} \mathrm{diag}(\bm{\zeta})
\mathcal{H}_P(\bm{\zeta}) \mathrm{diag}(\bm{\zeta}) + \mathrm{diag}(\bm{\beta}) -
\bm{\beta} \bm{\beta}^{\mathsf{T}}$. -/
theorem cumulantHessian_eq_at_logSaddlePoint {m : ℕ} [NeZero m] (C : Culture m)
    {α τ : Fin (m - 1) → ℝ} (hτ : C.IsLogSaddlePoint α τ) :
    C.cumulantHessian τ =
      (1 / C.charSeries.evalReal (Real.expVec τ)) •
        (Matrix.diagonal (Real.expVec τ) * C.charPolyHessian (Real.expVec τ) *
          Matrix.diagonal (Real.expVec τ)) +
        Matrix.diagonal (complementThreshold α) -
        Matrix.vecMulVec (complementThreshold α) (complementThreshold α) := by
  rw [C.cumulantHessian_eq τ, hτ]

/-- Specialization of Equation (6) when $\bm{\tau} = \bm{0}$ (line 1097): if $\bm{\tau} = \bm{0}$
is a log saddle point for $\bm{\alpha}$, then
$\mathcal{H}_K(\bm{0}) = \mathcal{H}_P(\bm{1}) + \mathrm{diag}(\bm{\beta}) -
\bm{\beta} \bm{\beta}^{\mathsf{T}}$. -/
theorem cumulantHessian_zero_eq_of_isLogSaddlePoint {m : ℕ} [NeZero m] (C : Culture m)
    {α : Fin (m - 1) → ℝ} (h0 : C.IsLogSaddlePoint α 0) :
    C.cumulantHessian 0 =
      C.charPolyHessian (fun _ ↦ 1) +
        Matrix.diagonal (complementThreshold α) -
        Matrix.vecMulVec (complementThreshold α) (complementThreshold α) := by
  rw [C.cumulantHessian_eq_at_logSaddlePoint h0, Real.expVec_zero, C.evalReal_one_charSeries,
    div_one, one_smul, Matrix.diagonal_one, one_mul, mul_one]

/-! ### 2. Satisfying the Conditions of the Asymptotic Theorems (Appendix B.1) -/

/-- For a generic culture $C$, every subset exponent vector $\bm{1}_{\mathcal{X}}$ lies in the
coefficient support of `C.charSeries`. -/
theorem indicatorExponents_mem_coeffSupport_charSeries {m : ℕ} [NeZero m]
    (C : Culture m) [C.IsGeneric] (X : Finset (Fin (m - 1))) :
    indicatorExponents X ∈ C.charSeries.coeffSupport := by
  rw [MvPowerSeries.mem_coeffSupport_iff, charSeries_def, MvPolynomial.coeff_coe,
    coeff_charPoly_indicatorExponents]
  exact (C.subsetProb_pos_of_isGeneric X).ne'

/-- For a generic culture $C$, the zero multi-index $\bm{0}$ lies in the coefficient support of
`C.charSeries` (`\label{th_conditions-P-satisfied}`, line 4428). -/
theorem zero_mem_coeffSupport_charSeries {m : ℕ} [NeZero m]
    (C : Culture m) [C.IsGeneric] :
    (0 : Fin (m - 1) →₀ ℕ) ∈ C.charSeries.coeffSupport := by
  rw [← indicatorExponents_empty]
  exact C.indicatorExponents_mem_coeffSupport_charSeries ∅

/-- For a generic culture $C$, every standard basis multi-index $\bm{e}_j$ lies in the coefficient
support of `C.charSeries` (`\label{th_conditions-P-satisfied}`, line 4428). -/
theorem single_mem_coeffSupport_charSeries {m : ℕ} [NeZero m]
    (C : Culture m) [C.IsGeneric] (j : Fin (m - 1)) :
    Finsupp.single j 1 ∈ C.charSeries.coeffSupport := by
  rw [← indicatorExponents_singleton j]
  exact C.indicatorExponents_mem_coeffSupport_charSeries {j}

/-- Lemma `\label{th_conditions-P-satisfied}` (part 1): for any generic culture $C$, the
characteristic series `C.charSeries` has full support rank $m - 1$. -/
theorem hasFullRank_charSeries {m : ℕ} [NeZero m] (C : Culture m) [C.IsGeneric] :
    C.charSeries.HasFullRank :=
  MvPowerSeries.hasFullRank_of_zero_and_single_mem_coeffSupport
    C.zero_mem_coeffSupport_charSeries C.single_mem_coeffSupport_charSeries

/-- Lemma `\label{th_conditions-P-satisfied}` (part 2): for any generic culture $C$, the
characteristic series `C.charSeries` is aperiodic. -/
theorem isAperiodic_charSeries {m : ℕ} [NeZero m] (C : Culture m) [C.IsGeneric] :
    C.charSeries.IsAperiodic :=
  MvPowerSeries.isAperiodic_of_zero_and_single_mem_coeffSupport
    C.zero_mem_coeffSupport_charSeries C.single_mem_coeffSupport_charSeries

/-- For any generic culture $C$, the cumulant Hessian matrix $\mathcal{H}_K(\bm{t})$ is positive
definite at every tilt parameter $\bm{t} \in \mathbb{R}^{m-1}$. -/
theorem posDef_cumulantHessian {m : ℕ} [NeZero m] (C : Culture m) [C.IsGeneric]
    (t : Fin (m - 1) → ℝ) :
    (C.cumulantHessian t).PosDef := by
  have : (C.charPoly : MvPowerSeries (Fin (m - 1)) ℝ).HasNonnegCoeffs := by
    rw [← charSeries_def]
    infer_instance
  have hrank : (C.charPoly : MvPowerSeries (Fin (m - 1)) ℝ).HasFullRank := by
    rw [← charSeries_def]
    exact C.hasFullRank_charSeries
  rw [cumulantHessian_def, charSeries_def]
  exact MvPowerSeries.posDef_cumulantHessian_of_hasFullRank C.charPoly_ne_zero hrank t

/-- For any generic culture $C$, the determinant $\det \mathcal{H}_K(\bm{t})$ is strictly positive
at every tilt parameter $\bm{t} \in \mathbb{R}^{m-1}$. -/
theorem det_cumulantHessian_pos {m : ℕ} [NeZero m] (C : Culture m) [C.IsGeneric]
    (t : Fin (m - 1) → ℝ) :
    0 < (C.cumulantHessian t).det :=
  (C.posDef_cumulantHessian t).det_pos

/-- Subset lower bound for the tilted cumulant objective (`\label{th_conditions-P-satisfied}`,
lines 4441–4456): for any generic culture $C$, subset $\mathcal{X} \subseteq \mathcal{A}$, and
vectors $\bm{t}, \bm{\lambda} \in \mathbb{R}^{m-1}$,
$\log p_{\mathcal{X}} + (\bm{1}_{\mathcal{X}} - \bm{\lambda})^{\mathsf{T}} \bm{t} \le
K(\bm{t}) - \bm{\lambda}^{\mathsf{T}} \bm{t}$. -/
theorem log_subsetProb_add_le_cumulantGF_sub {m : ℕ} [NeZero m] (C : Culture m) [C.IsGeneric]
    (X : Finset (Fin (m - 1))) (t lam : Fin (m - 1) → ℝ) :
    Real.log (C.subsetProb X) +
        (∑ j : Fin (m - 1), ((if j ∈ X then (1 : ℝ) else 0) - lam j) * t j) ≤
      C.cumulantGF t - ∑ j : Fin (m - 1), lam j * t j := by
  have hp_pos : 0 < C.subsetProb X := C.subsetProb_pos_of_isGeneric X
  have hsum_eq :
      (∑ j : Fin (m - 1), (if j ∈ X then (1 : ℝ) else 0) * t j) = ∑ l ∈ X, t l := by
    simp [ite_mul]
  have hexp_eq :
      Real.exp (∑ j : Fin (m - 1), (if j ∈ X then (1 : ℝ) else 0) * t j) =
        ∏ l ∈ X, Real.expVec t l := by
    rw [hsum_eq, Real.exp_sum]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [Real.expVec_apply]
  have hterm_le :
      C.subsetProb X * Real.exp (∑ j : Fin (m - 1), (if j ∈ X then (1 : ℝ) else 0) * t j) ≤
        C.charSeries.evalReal (Real.expVec t) := by
    rw [hexp_eq, C.evalReal_charSeries_eq_sum_subsetProb]
    exact Finset.single_le_sum
      (f := fun Y : Finset (Fin (m - 1)) ↦ C.subsetProb Y * ∏ l ∈ Y, Real.expVec t l)
      (fun Y _ ↦ mul_nonneg (C.subsetProb_nonneg Y)
        (Finset.prod_nonneg fun l _ ↦ (Real.expVec_pos t l).le))
      (Finset.mem_univ X)
  have hlog_le :=
    Real.log_le_log (mul_pos hp_pos (Real.exp_pos _)) hterm_le
  rw [Real.log_mul hp_pos.ne' (Real.exp_pos _).ne', Real.log_exp,
    ← MvPowerSeries.cumulantGF_def, ← cumulantGF_def] at hlog_le
  have hlin :
      (∑ j : Fin (m - 1), ((if j ∈ X then (1 : ℝ) else 0) - lam j) * t j) =
        (∑ j : Fin (m - 1), (if j ∈ X then (1 : ℝ) else 0) * t j) -
          ∑ j : Fin (m - 1), lam j * t j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  linarith

/-- Coercivity of the tilted cumulant objective $K(\bm{t}) - \bm{\lambda}^{\mathsf{T}} \bm{t}$ for
$\bm{\lambda} \in (0, 1)^{m-1}$ (`\label{th_conditions-P-satisfied}`, lines 4441–4465): there exist
constants $c \in \mathbb{R}$ and $\eta > 0$ such that
$c + \eta \sum_j |t_j| \le K(\bm{t}) - \bm{\lambda}^{\mathsf{T}} \bm{t}$ for all
$\bm{t} \in \mathbb{R}^{m-1}$. -/
theorem coercive_cumulantGF_sub {m : ℕ} [NeZero m] (C : Culture m) [C.IsGeneric]
    {lam : Fin (m - 1) → ℝ} (hlam : ∀ j : Fin (m - 1), lam j ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c η : ℝ, 0 < η ∧ ∀ t : Fin (m - 1) → ℝ,
      c + η * (∑ j : Fin (m - 1), |t j|) ≤ C.cumulantGF t - ∑ j : Fin (m - 1), lam j * t j := by
  classical
  let c : ℝ :=
    Finset.univ.inf' Finset.univ_nonempty
      (fun X : Finset (Fin (m - 1)) ↦ Real.log (C.subsetProb X))
  let S : Finset ℝ :=
    insert (1 / 2 : ℝ) (Finset.univ.image (fun j : Fin (m - 1) ↦ min (lam j) (1 - lam j)))
  let η : ℝ := S.min' (Finset.insert_nonempty _ _)
  have hη_pos : 0 < η := by
    rw [Finset.lt_min'_iff]
    intro y hy
    rw [Finset.mem_insert, Finset.mem_image] at hy
    rcases hy with rfl | ⟨j, _, rfl⟩
    · norm_num
    · exact lt_min (hlam j).1 (sub_pos.mpr (hlam j).2)
  refine ⟨c, η, hη_pos, fun t ↦ ?_⟩
  let X : Finset (Fin (m - 1)) := Finset.univ.filter (fun j : Fin (m - 1) ↦ 0 ≤ t j)
  have hc_le : c ≤ Real.log (C.subsetProb X) :=
    Finset.inf'_le _ (Finset.mem_univ X)
  have hη_le :
      η * (∑ j : Fin (m - 1), |t j|) ≤
        ∑ j : Fin (m - 1), ((if j ∈ X then (1 : ℝ) else 0) - lam j) * t j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hη_min : η ≤ min (lam j) (1 - lam j) :=
      Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    have hη_left : η ≤ lam j := hη_min.trans (min_le_left _ _)
    have hη_right : η ≤ 1 - lam j := hη_min.trans (min_le_right _ _)
    by_cases htj : 0 ≤ t j
    · have hjX : j ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_univ j, htj⟩
      simp only [hjX, ite_true, abs_of_nonneg htj]
      exact mul_le_mul_of_nonneg_right hη_right htj
    · have hjX : j ∉ X := fun h ↦ htj (Finset.mem_filter.mp h).2
      have htj_lt : t j < 0 := not_le.mp htj
      simp only [hjX, ite_false, abs_of_neg htj_lt, zero_sub]
      nlinarith
  have hbound := C.log_subsetProb_add_le_cumulantGF_sub X t lam
  linarith

/-- Strict global optimality of the log saddle point (`\label{def_K-tau-etc}` and
`\label{th_conditions-P-satisfied}`): for any generic culture $C$, if
`C.IsLogSaddlePoint α τ`, then
$K(\bm{\tau}) - \bm{\beta}^{\mathsf{T}} \bm{\tau} < K(\bm{t}) - \bm{\beta}^{\mathsf{T}} \bm{t}$
for every $\bm{t} \neq \bm{\tau}$. -/
theorem cumulantGF_sub_lt_of_isLogSaddlePoint {m : ℕ} [NeZero m] (C : Culture m) [C.IsGeneric]
    {α τ t : Fin (m - 1) → ℝ} (hτ : C.IsLogSaddlePoint α τ) (ht : t ≠ τ) :
    C.cumulantGF τ - ∑ j : Fin (m - 1), complementThreshold α j * τ j <
      C.cumulantGF t - ∑ j : Fin (m - 1), complementThreshold α j * t j := by
  have : (C.charPoly : MvPowerSeries (Fin (m - 1)) ℝ).HasNonnegCoeffs := by
    rw [← charSeries_def]
    infer_instance
  have hrank : (C.charPoly : MvPowerSeries (Fin (m - 1)) ℝ).HasFullRank := by
    rw [← charSeries_def]
    exact C.hasFullRank_charSeries
  have hgrad :
      (C.charPoly : MvPowerSeries (Fin (m - 1)) ℝ).cumulantGrad τ = complementThreshold α := by
    rw [← charSeries_def, ← cumulantGrad_def]
    exact hτ
  rw [cumulantGF_def, cumulantGF_def, charSeries_def]
  exact MvPowerSeries.cumulantGF_sub_lt_of_cumulantGrad_eq
    C.charPoly_ne_zero hrank hgrad ht

/-- For any generic culture $C$, the cumulant gradient map $\bm{\tau} \mapsto \nabla K(\bm{\tau})$
is injective. -/
theorem cumulantGrad_injective {m : ℕ} [NeZero m] (C : Culture m) [C.IsGeneric] :
    Function.Injective C.cumulantGrad := by
  intro τ₁ τ₂ h
  by_contra hne
  have h1 := C.cumulantGF_sub_lt_of_isLogSaddlePoint (α := fun j ↦ 1 - C.cumulantGrad τ₁ j)
    (τ := τ₁) (t := τ₂) (by rw [isLogSaddlePoint_iff]; ext j; simp) (Ne.symm hne)
  have h2 := C.cumulantGF_sub_lt_of_isLogSaddlePoint (α := fun j ↦ 1 - C.cumulantGrad τ₁ j)
    (τ := τ₂) (t := τ₁) (by rw [isLogSaddlePoint_iff, ← h]; ext j; simp) hne
  exact lt_asymm h1 h2

/-- Uniqueness of the log saddle point (`\label{th_conditions-P-satisfied}`, line 4422): for any
generic culture $C$ and threshold vector $\bm{\alpha}$, there is at most one log saddle point
$\bm{\tau}$. -/
theorem eq_of_isLogSaddlePoint {m : ℕ} [NeZero m] (C : Culture m) [C.IsGeneric]
    {α τ₁ τ₂ : Fin (m - 1) → ℝ} (h₁ : C.IsLogSaddlePoint α τ₁) (h₂ : C.IsLogSaddlePoint α τ₂) :
    τ₁ = τ₂ :=
  C.cumulantGrad_injective (h₁.trans h₂.symm)

/-- Exponential identity connecting the additive cumulant objective
$K(\bm{s}) - \bm{\beta}^{\mathsf{T}} \bm{s}$ and the multiplicative saddle-point objective
$P(e^{\bm{s}}) / \prod_j (e^{s_j})^{\beta_j}$. -/
theorem exp_cumulantGF_sub_eq_evalReal_div_prod_rpow {m : ℕ} [NeZero m] (C : Culture m)
    (α s : Fin (m - 1) → ℝ) :
    Real.exp (C.cumulantGF s - ∑ j : Fin (m - 1), complementThreshold α j * s j) =
      C.charSeries.evalReal (Real.expVec s) /
        ∏ j : Fin (m - 1), (Real.expVec s j) ^ (complementThreshold α j) := by
  rw [Real.exp_sub, cumulantGF_def, MvPowerSeries.cumulantGF_def,
    Real.exp_log (C.evalReal_expVec_charSeries_pos s), Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Real.expVec_apply, Real.rpow_def_of_pos (Real.exp_pos (s j)), Real.log_exp, mul_comm]

/-- Multiplicative saddle-point optimality (`\label{def_K-tau-etc}`, line 645): at a log saddle
point `C.IsLogSaddlePoint α τ`, the saddle point $\bm{\zeta} = e^{\bm{\tau}}$ uniquely minimizes
$\bm{x} \mapsto P(\bm{x}) / \prod_j x_j^{\beta_j}$ over $(0, \infty)^{m-1}$. -/
theorem evalReal_div_prod_rpow_gt_of_isLogSaddlePoint {m : ℕ} [NeZero m]
    (C : Culture m) [C.IsGeneric] {α τ x : Fin (m - 1) → ℝ}
    (hτ : C.IsLogSaddlePoint α τ) (hx : ∀ j : Fin (m - 1), 0 < x j)
    (hne : x ≠ Real.expVec τ) :
    C.charSeries.evalReal (Real.expVec τ) /
        (∏ j : Fin (m - 1), (Real.expVec τ j) ^ (complementThreshold α j)) <
      C.charSeries.evalReal x /
        (∏ j : Fin (m - 1), x j ^ (complementThreshold α j)) := by
  let t : Fin (m - 1) → ℝ := fun j ↦ Real.log (x j)
  have hexp_t : Real.expVec t = x := by
    ext j
    rw [Real.expVec_apply]
    exact Real.exp_log (hx j)
  have ht_ne : t ≠ τ := by
    intro h
    apply hne
    rw [← hexp_t, h]
  have hlt := Real.exp_lt_exp.mpr (C.cumulantGF_sub_lt_of_isLogSaddlePoint hτ ht_ne)
  rw [C.exp_cumulantGF_sub_eq_evalReal_div_prod_rpow α τ,
    C.exp_cumulantGF_sub_eq_evalReal_div_prod_rpow α t, hexp_t] at hlt
  exact hlt

/-- When the saddle point $\bm{\zeta} = e^{\bm{\tau}}$ satisfies $\bm{\zeta} \neq \bm{1}$, the
saddle-point ratio $P(\bm{\zeta}) / \prod_j \zeta_j^{\beta_j}$ is strictly less than $1$
(Section 4.1, line 749). -/
theorem evalReal_div_prod_rpow_lt_one_of_isLogSaddlePoint {m : ℕ} [NeZero m]
    (C : Culture m) [C.IsGeneric] {α τ : Fin (m - 1) → ℝ}
    (hτ : C.IsLogSaddlePoint α τ) (hne : Real.expVec τ ≠ fun _ ↦ 1) :
    C.charSeries.evalReal (Real.expVec τ) /
        (∏ j : Fin (m - 1), (Real.expVec τ j) ^ (complementThreshold α j)) < 1 := by
  have hlt :=
    C.evalReal_div_prod_rpow_gt_of_isLogSaddlePoint hτ (x := fun _ ↦ 1) (fun _ ↦ zero_lt_one)
      hne.symm
  simpa [Real.one_rpow] using hlt

/-! ### 3. Connection Between the Hessian Matrix and the Correlation Matrix (Appendix B.2) -/

/-- Diagonal scaling vector $D_{j, j} = (1 - (2 \nabla K(\bm{\tau})_j - 1)^2)^{-1/2}$ linking the
cumulant Hessian $\mathcal{H}_K(\bm{\tau})$ to the pairwise correlation matrix $R_m$
(`\label{sec_link-matrices}`, line 4511). -/
noncomputable def correlationScalingVec {m : ℕ} [NeZero m] (C : Culture m)
    (τ : Fin (m - 1) → ℝ) (j : Fin (m - 1)) : ℝ :=
  1 / Real.sqrt (1 - (2 * C.cumulantGrad τ j - 1) ^ 2)

/-- Unfolding definition of `Culture.correlationScalingVec`. -/
theorem correlationScalingVec_def {m : ℕ} [NeZero m] (C : Culture m)
    (τ : Fin (m - 1) → ℝ) (j : Fin (m - 1)) :
    C.correlationScalingVec τ j = 1 / Real.sqrt (1 - (2 * C.cumulantGrad τ j - 1) ^ 2) := by
  rfl

/-- Diagonal scaling matrix $D = \mathrm{diag}((1 - \mathbb{E}[Y_j]^2)^{-1/2})$ from Appendix B.2
(`\label{sec_link-matrices}`, line 4510). -/
noncomputable def correlationScalingMatrix {m : ℕ} [NeZero m] (C : Culture m)
    (τ : Fin (m - 1) → ℝ) : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ :=
  Matrix.diagonal (C.correlationScalingVec τ)

/-- Unfolding definition of `Culture.correlationScalingMatrix`. -/
theorem correlationScalingMatrix_def {m : ℕ} [NeZero m] (C : Culture m)
    (τ : Fin (m - 1) → ℝ) :
    C.correlationScalingMatrix τ = Matrix.diagonal (C.correlationScalingVec τ) := by
  rfl

/-- The pairwise correlation matrix $R_m$ of $\bm{Y} = 2\bm{X} - \bm{1}$ under the tilted
distribution at $\bm{\tau}$ (`\label{sec_link-matrices}`, lines 4496–4509). -/
noncomputable def pairwiseCorrelationMatrix {m : ℕ} [NeZero m] (C : Culture m)
    (τ : Fin (m - 1) → ℝ) : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ :=
  fun j k ↦
    4 * C.cumulantHessian τ j k /
      (Real.sqrt (1 - (2 * C.cumulantGrad τ j - 1) ^ 2) *
        Real.sqrt (1 - (2 * C.cumulantGrad τ k - 1) ^ 2))

/-- Unfolding definition of `Culture.pairwiseCorrelationMatrix`. -/
theorem pairwiseCorrelationMatrix_def {m : ℕ} [NeZero m] (C : Culture m)
    (τ : Fin (m - 1) → ℝ) :
    C.pairwiseCorrelationMatrix τ =
      fun j k ↦
        4 * C.cumulantHessian τ j k /
          (Real.sqrt (1 - (2 * C.cumulantGrad τ j - 1) ^ 2) *
            Real.sqrt (1 - (2 * C.cumulantGrad τ k - 1) ^ 2)) := by
  rfl

@[simp, grind =]
theorem pairwiseCorrelationMatrix_apply {m : ℕ} [NeZero m] (C : Culture m)
    (τ : Fin (m - 1) → ℝ) (j k : Fin (m - 1)) :
    C.pairwiseCorrelationMatrix τ j k =
      4 * C.cumulantHessian τ j k /
        (Real.sqrt (1 - (2 * C.cumulantGrad τ j - 1) ^ 2) *
          Real.sqrt (1 - (2 * C.cumulantGrad τ k - 1) ^ 2)) := by
  rfl

/-- Matrix Congruence Identity (`\label{sec_link-matrices}`, line 4514):
$R_m = 4 D \mathcal{H}_K(\bm{\tau}) D$. -/
theorem pairwiseCorrelationMatrix_eq_four_smul {m : ℕ} [NeZero m] (C : Culture m)
    (τ : Fin (m - 1) → ℝ) :
    C.pairwiseCorrelationMatrix τ =
      (4 : ℝ) •
        (C.correlationScalingMatrix τ * C.cumulantHessian τ * C.correlationScalingMatrix τ) := by
  ext j k
  simp only [pairwiseCorrelationMatrix_apply, correlationScalingMatrix_def,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, Matrix.diagonal_mul,
    correlationScalingVec_def]
  ring

/-- At a Condorcet log saddle point ($\bm{\alpha} = (1/2, \dots, 1/2)$), the scaling vector
`C.correlationScalingVec τ` is identically $1$. -/
theorem correlationScalingVec_eq_one_of_condorcet {m : ℕ} [NeZero m] (C : Culture m)
    {τ : Fin (m - 1) → ℝ} (hτ : C.IsLogSaddlePoint (condorcetThreshold m) τ) :
    C.correlationScalingVec τ = fun _ ↦ 1 := by
  ext j
  have hgrad : C.cumulantGrad τ j = 1 / 2 := by
    rw [hτ, complementThreshold_apply, condorcetThreshold_apply]
    norm_num
  rw [correlationScalingVec_def, hgrad]
  norm_num

/-- At a Condorcet log saddle point, the diagonal scaling matrix $D$ equals the identity matrix
$I_{m-1}$. -/
theorem correlationScalingMatrix_eq_one_of_condorcet {m : ℕ} [NeZero m] (C : Culture m)
    {τ : Fin (m - 1) → ℝ} (hτ : C.IsLogSaddlePoint (condorcetThreshold m) τ) :
    C.correlationScalingMatrix τ = 1 := by
  rw [correlationScalingMatrix_def, C.correlationScalingVec_eq_one_of_condorcet hτ,
    Matrix.diagonal_one]

/-- At a Condorcet log saddle point, the pairwise correlation matrix satisfies
$R_m = 4 \mathcal{H}_K(\bm{\tau})$. -/
theorem pairwiseCorrelationMatrix_eq_four_smul_of_condorcet {m : ℕ} [NeZero m] (C : Culture m)
    {τ : Fin (m - 1) → ℝ} (hτ : C.IsLogSaddlePoint (condorcetThreshold m) τ) :
    C.pairwiseCorrelationMatrix τ = (4 : ℝ) • C.cumulantHessian τ := by
  rw [C.pairwiseCorrelationMatrix_eq_four_smul τ,
    C.correlationScalingMatrix_eq_one_of_condorcet hτ, one_mul, mul_one]

end Culture

export Culture (tsum_coeff_sum_monomial_subsetProb_mul tsum_coeff_charSeries_mul
  evalReal_charSeries_eq_sum_subsetProb evalReal_one_charSeries charPoly_ne_zero
  charSeries_ne_zero onClosedPolydisc_charSeries evalReal_charSeries_pos
  evalReal_expVec_charSeries_pos tsum_boltzmannProb_charSeries_mul cumulantGF cumulantGF_def
  cumulantGrad cumulantGrad_def cumulantGrad_apply cumulantHessian cumulantHessian_def
  cumulantHessian_apply IsLogSaddlePoint isLogSaddlePoint_def isLogSaddlePoint_iff
  charPolyFirstDeriv charPolyFirstDeriv_def charPolyHessian charPolyHessian_def
  charPolyHessian_apply cumulantGrad_eq_mul_charPolyFirstDeriv_div cumulantHessian_eq
  cumulantHessian_eq_at_logSaddlePoint cumulantHessian_zero_eq_of_isLogSaddlePoint
  indicatorExponents_mem_coeffSupport_charSeries zero_mem_coeffSupport_charSeries
  single_mem_coeffSupport_charSeries hasFullRank_charSeries isAperiodic_charSeries
  posDef_cumulantHessian det_cumulantHessian_pos log_subsetProb_add_le_cumulantGF_sub
  coercive_cumulantGF_sub cumulantGF_sub_lt_of_isLogSaddlePoint cumulantGrad_injective
  eq_of_isLogSaddlePoint exp_cumulantGF_sub_eq_evalReal_div_prod_rpow
  evalReal_div_prod_rpow_gt_of_isLogSaddlePoint evalReal_div_prod_rpow_lt_one_of_isLogSaddlePoint
  correlationScalingVec correlationScalingVec_def correlationScalingMatrix
  correlationScalingMatrix_def pairwiseCorrelationMatrix pairwiseCorrelationMatrix_def
  pairwiseCorrelationMatrix_apply pairwiseCorrelationMatrix_eq_four_smul
  correlationScalingVec_eq_one_of_condorcet correlationScalingMatrix_eq_one_of_condorcet
  pairwiseCorrelationMatrix_eq_four_smul_of_condorcet)

/-! ### 4. Transformed Characteristic Polynomial $P_{\mathcal{Y}}^{\mathcal{X}}$ and Saddle-Point
Coordinate Inversion (Section 7.1 and Appendix B.3) -/

/-- Transformed exponent multi-index for a subset $S \subseteq \mathcal{A}$ relative to disjoint
adversary sets $\mathcal{X}$ and $\mathcal{Y}$ (Section 7.1, lines 1341–1351):
coordinate $j \in \mathcal{X}$ records $1_{j \in S}$, coordinate $j \in \mathcal{Y}$ records
$1_{j \notin S}$, and coordinate $j \notin \mathcal{X} \cup \mathcal{Y}$ is set to $0$. -/
noncomputable def transformedExponents {d : ℕ} (X Y S : Finset (Fin d)) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm
    (fun j ↦
      if j ∈ X then (if j ∈ S then 1 else 0)
      else if j ∈ Y then (if j ∉ S then 1 else 0)
      else 0)

/-- Unfolding definition of `transformedExponents`. -/
theorem transformedExponents_def {d : ℕ} (X Y S : Finset (Fin d)) :
    transformedExponents X Y S =
      Finsupp.equivFunOnFinite.symm
        (fun j ↦
          if j ∈ X then (if j ∈ S then 1 else 0)
          else if j ∈ Y then (if j ∉ S then 1 else 0)
          else 0) := by
  rfl

@[simp, grind =]
theorem transformedExponents_apply {d : ℕ} (X Y S : Finset (Fin d)) (j : Fin d) :
    transformedExponents X Y S j =
      if j ∈ X then (if j ∈ S then 1 else 0)
      else if j ∈ Y then (if j ∉ S then 1 else 0)
      else 0 := by
  rfl

/-- When $\mathcal{X} = \mathcal{A}$ and $\mathcal{Y} = \emptyset$, `transformedExponents` agrees
with `indicatorExponents`. -/
@[simp]
theorem transformedExponents_univ_empty {d : ℕ} (S : Finset (Fin d)) :
    transformedExponents Finset.univ ∅ S = indicatorExponents S := by
  ext j
  simp

/-- Transferring $j \in \mathcal{X}$ from $\mathcal{X}$ to $\mathcal{Y}$ leaves
`transformedExponents` unchanged at all coordinates $k \neq j$. -/
theorem transformedExponents_erase_insert_of_ne {d : ℕ} (X Y S : Finset (Fin d))
    {j k : Fin d} (hk : k ≠ j) :
    transformedExponents (X.erase j) (insert j Y) S k = transformedExponents X Y S k := by
  simp [hk]

/-- Transferring $j \in \mathcal{X}$ from $\mathcal{X}$ to $\mathcal{Y}$ (with $\mathcal{X}$ and
$\mathcal{Y}$ disjoint) flips the $j$-th exponent between $1_{j \in S}$ and $1_{j \notin S}$. -/
theorem transformedExponents_erase_insert_self {d : ℕ} {X Y : Finset (Fin d)}
    (S : Finset (Fin d)) {j : Fin d} :
    transformedExponents (X.erase j) (insert j Y) S j = if j ∉ S then 1 else 0 := by
  simp

/-- Threshold vector $(\bm{\beta}_{\mathcal{X}}, \bm{\alpha}_{\mathcal{Y}}, \bm{0})$ associated to
the mixed outcome event
$m \succ_{\bm{\alpha}} \mathcal{X} \land m \preccurlyeq_{\bm{\alpha}} \mathcal{Y}$
(Section 7.1, line 1361). -/
def transformedThreshold {m : ℕ} (α : Fin (m - 1) → ℝ)
    (X Y : Finset (Fin (m - 1))) (j : Fin (m - 1)) : ℝ :=
  if j ∈ X then complementThreshold α j else if j ∈ Y then α j else 0

/-- Unfolding definition of `transformedThreshold`. -/
theorem transformedThreshold_def {m : ℕ} (α : Fin (m - 1) → ℝ)
    (X Y : Finset (Fin (m - 1))) (j : Fin (m - 1)) :
    transformedThreshold α X Y j =
      if j ∈ X then complementThreshold α j else if j ∈ Y then α j else 0 := by
  rfl

@[simp, grind =]
theorem transformedThreshold_apply {m : ℕ} (α : Fin (m - 1) → ℝ)
    (X Y : Finset (Fin (m - 1))) (j : Fin (m - 1)) :
    transformedThreshold α X Y j =
      if j ∈ X then complementThreshold α j else if j ∈ Y then α j else 0 := by
  rfl

@[simp]
theorem transformedThreshold_univ_empty {m : ℕ} (α : Fin (m - 1) → ℝ) :
    transformedThreshold α Finset.univ ∅ = complementThreshold α := by
  ext j
  simp

/-- Transferring $j \in \mathcal{X}$ from $\mathcal{X}$ to $\mathcal{Y}$ replaces the $j$-th
component of `transformedThreshold α X Y` by
$1 - \mathrm{transformedThreshold}(\bm{\alpha}, \mathcal{X}, \mathcal{Y})_j = \alpha_j$
and preserves all other components. -/
theorem transformedThreshold_erase_insert {m : ℕ} (α : Fin (m - 1) → ℝ)
    {X Y : Finset (Fin (m - 1))} {j : Fin (m - 1)} (hj : j ∈ X) :
    transformedThreshold α (X.erase j) (insert j Y) =
      Function.update (transformedThreshold α X Y) j (1 - transformedThreshold α X Y j) := by
  ext k
  by_cases hkj : k = j
  · subst hkj
    simp [hj, complementThreshold_apply]
  · simp [hkj]

namespace Culture

/-- The transformed characteristic polynomial
$P_{\mathcal{Y}}^{\mathcal{X}}(\bm{x}_{\mathcal{X}}, \bm{y}_{\mathcal{Y}})$ encoding the joint
comparison outcomes on disjoint adversary sets $\mathcal{X}$ and $\mathcal{Y}$
(Section 7.1, lines 1341–1356). -/
noncomputable def transformedCharPoly {m : ℕ} [NeZero m] (C : Culture m)
    (X Y : Finset (Fin (m - 1))) : MvPolynomial (Fin (m - 1)) ℝ :=
  ∑ S : Finset (Fin (m - 1)),
    MvPolynomial.monomial (transformedExponents X Y S) (C.subsetProb S)

/-- Unfolding definition of `Culture.transformedCharPoly`. -/
theorem transformedCharPoly_def {m : ℕ} [NeZero m] (C : Culture m)
    (X Y : Finset (Fin (m - 1))) :
    C.transformedCharPoly X Y =
      ∑ S : Finset (Fin (m - 1)),
        MvPolynomial.monomial (transformedExponents X Y S) (C.subsetProb S) := by
  rfl

/-- The transformed characteristic polynomial $P_{\mathcal{Y}}^{\mathcal{X}}$ viewed as a
multivariate formal power series. -/
noncomputable def transformedCharSeries {m : ℕ} [NeZero m] (C : Culture m)
    (X Y : Finset (Fin (m - 1))) : MvPowerSeries (Fin (m - 1)) ℝ :=
  (C.transformedCharPoly X Y : MvPowerSeries (Fin (m - 1)) ℝ)

/-- Unfolding definition of `Culture.transformedCharSeries`. -/
theorem transformedCharSeries_def {m : ℕ} [NeZero m] (C : Culture m)
    (X Y : Finset (Fin (m - 1))) :
    C.transformedCharSeries X Y =
      (C.transformedCharPoly X Y : MvPowerSeries (Fin (m - 1)) ℝ) := by
  rfl

/-- For $\mathcal{X} = \mathcal{A}$ and $\mathcal{Y} = \emptyset$, the transformed characteristic
polynomial $P_{\emptyset}^{\mathcal{A}}$ recovers $P(\bm{x})$ (Section 7.1, line 1356). -/
@[simp]
theorem transformedCharPoly_univ_empty {m : ℕ} [NeZero m] (C : Culture m) :
    C.transformedCharPoly Finset.univ ∅ = C.charPoly := by
  rw [transformedCharPoly_def, charPoly_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [transformedExponents_univ_empty]

/-- For $\mathcal{X} = \mathcal{A}$ and $\mathcal{Y} = \emptyset$, `C.transformedCharSeries`
recovers `C.charSeries`. -/
@[simp]
theorem transformedCharSeries_univ_empty {m : ℕ} [NeZero m] (C : Culture m) :
    C.transformedCharSeries Finset.univ ∅ = C.charSeries := by
  rw [transformedCharSeries_def, transformedCharPoly_univ_empty, charSeries_def]

/-- Explicit subset expansion of `MvPolynomial.eval z (C.transformedCharPoly X Y)`. -/
theorem eval_transformedCharPoly {m : ℕ} [NeZero m] (C : Culture m)
    (X Y : Finset (Fin (m - 1))) (z : Fin (m - 1) → ℝ) :
    MvPolynomial.eval z (C.transformedCharPoly X Y) =
      ∑ S : Finset (Fin (m - 1)),
        C.subsetProb S * ∏ k : Fin (m - 1), z k ^ (transformedExponents X Y S k) := by
  rw [transformedCharPoly_def, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [MvPolynomial.eval_monomial]
  congr 1
  exact Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun k _ ↦ pow_zero (z k))

/-- Subset-wise coordinate inversion identity: for $j \in \mathcal{X}$ and $z_j \neq 0$,
evaluating the $S$-monomial of $P_{\mathcal{Y} \cup \{j\}}^{\mathcal{X} \setminus \{j\}}$ at $z$
equals $z_j$ times the $S$-monomial of $P_{\mathcal{Y}}^{\mathcal{X}}$ evaluated at
$\mathrm{update}(z, j, z_j^{-1})$. -/
theorem prod_pow_transformedExponents_erase_insert {d : ℕ} {X Y : Finset (Fin d)}
    (S : Finset (Fin d)) {j : Fin d} (hj : j ∈ X) {z : Fin d → ℝ} (hzj : z j ≠ 0) :
    (∏ k : Fin d, z k ^ (transformedExponents (X.erase j) (insert j Y) S k)) =
      z j * ∏ k : Fin d,
        (Function.update z j (z j)⁻¹ k) ^ (transformedExponents X Y S k) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ
      (fun k ↦ (Function.update z j (z j)⁻¹ k) ^ (transformedExponents X Y S k))
      (Finset.mem_univ j),
     ← mul_assoc]
  congr 1
  · simp only [transformedExponents_apply, Finset.mem_erase, ne_eq, not_true_eq_false,
      false_and, ite_false, Finset.mem_insert, true_or, ite_true, hj, Function.update_self]
    by_cases hjS : j ∈ S
    · simp [hjS, mul_inv_cancel₀ hzj]
    · simp [hjS]
  · refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    rw [Function.update_of_ne hkj, transformedExponents_erase_insert_of_ne X Y S hkj]

/-- Algebraic flip-flop identity (Equation (10) `\label{eq_polynomials-flip-flap}`, line 4543):
for $j \in \mathcal{X}$ and $z_j \neq 0$,
$P_{\mathcal{Y} \cup \{j\}}^{\mathcal{X} \setminus \{j\}}(\bm{z}) =
z_j P_{\mathcal{Y}}^{\mathcal{X}}(z_1, \dots, z_j^{-1}, \dots, z_{m-1})$. -/
theorem eval_transformedCharPoly_erase_insert {m : ℕ} [NeZero m] (C : Culture m)
    {X Y : Finset (Fin (m - 1))} {j : Fin (m - 1)} (hj : j ∈ X)
    {z : Fin (m - 1) → ℝ} (hzj : z j ≠ 0) :
    MvPolynomial.eval z (C.transformedCharPoly (X.erase j) (insert j Y)) =
      z j * MvPolynomial.eval (Function.update z j (z j)⁻¹) (C.transformedCharPoly X Y) := by
  rw [C.eval_transformedCharPoly, C.eval_transformedCharPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [prod_pow_transformedExponents_erase_insert S hj hzj]
  ring

/-- The tilted saddle-point objective
$\frac{P_{\mathcal{Y}}^{\mathcal{X}}(\bm{z})}{\prod_{k \in \mathcal{X} \cup \mathcal{Y}}
z_k^{\tilde{\theta}_k}}$
whose minimizer over $(0, \infty)^{m-1}$ is the saddle point $\tilde{\bm{\zeta}}$ associated with
$\mathbb{P}(m \succ_{\bm{\alpha}} \mathcal{X} \land m \preccurlyeq_{\bm{\alpha}} \mathcal{Y})$
(Appendix B.3, lines 4550–4554). -/
noncomputable def transformedObjective {m : ℕ} [NeZero m] (C : Culture m)
    (α : Fin (m - 1) → ℝ) (X Y : Finset (Fin (m - 1))) (z : Fin (m - 1) → ℝ) : ℝ :=
  MvPolynomial.eval z (C.transformedCharPoly X Y) /
    ∏ k ∈ X ∪ Y, z k ^ (transformedThreshold α X Y k)

/-- Unfolding definition of `Culture.transformedObjective`. -/
theorem transformedObjective_def {m : ℕ} [NeZero m] (C : Culture m)
    (α : Fin (m - 1) → ℝ) (X Y : Finset (Fin (m - 1))) (z : Fin (m - 1) → ℝ) :
    C.transformedObjective α X Y z =
      MvPolynomial.eval z (C.transformedCharPoly X Y) /
        ∏ k ∈ X ∪ Y, z k ^ (transformedThreshold α X Y k) := by
  rfl

/-- Lemma 2 (`\label{th_supercritical-becomes-subcritical}`, lines 1367 & 4550–4556),
objective invariance under coordinate inversion: for disjoint $\mathcal{X}, \mathcal{Y}$,
$j \in \mathcal{X}$, and $\bm{z} \in (0, \infty)^{m-1}$, inverting the $j$-th coordinate
$z_j \mapsto z_j^{-1}$ preserves the tilted saddle-point objective when $j$ is transferred from
$\mathcal{X}$ to $\mathcal{Y}$. -/
theorem transformedObjective_erase_insert {m : ℕ} [NeZero m] (C : Culture m)
    (α : Fin (m - 1) → ℝ) {X Y : Finset (Fin (m - 1))} {j : Fin (m - 1)}
    (hj : j ∈ X) {z : Fin (m - 1) → ℝ} (hz : ∀ k : Fin (m - 1), 0 < z k) :
    C.transformedObjective α (X.erase j) (insert j Y) (Function.update z j (z j)⁻¹) =
      C.transformedObjective α X Y z := by
  rw [transformedObjective_def, transformedObjective_def]
  set z' := Function.update z j (z j)⁻¹
  have hzj_pos : 0 < z j := hz j
  have hzj_ne : z j ≠ 0 := hzj_pos.ne'
  have hz'j : z' j = (z j)⁻¹ := Function.update_self j (z j)⁻¹ z
  have hz'j_ne : z' j ≠ 0 := by
    rw [hz'j]
    exact inv_ne_zero hzj_ne
  have hupdate_z' : Function.update z' j (z' j)⁻¹ = z := by
    ext k
    by_cases hkj : k = j
    · subst hkj
      simp [z']
    · simp [z', hkj]
  have hnum :
      MvPolynomial.eval z' (C.transformedCharPoly (X.erase j) (insert j Y)) =
        (z j)⁻¹ * MvPolynomial.eval z (C.transformedCharPoly X Y) := by
    rw [C.eval_transformedCharPoly_erase_insert hj hz'j_ne, hupdate_z', hz'j]
  have hunion : X.erase j ∪ insert j Y = X ∪ Y := by
    ext k
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
    by_cases hkj : k = j
    · subst hkj
      simp [hj]
    · simp [hkj]
  have hj_union : j ∈ X ∪ Y := Finset.mem_union_left Y hj
  have hden :
      (∏ k ∈ X.erase j ∪ insert j Y,
        z' k ^ (transformedThreshold α (X.erase j) (insert j Y) k)) =
        (z j)⁻¹ * ∏ k ∈ X ∪ Y, z k ^ (transformedThreshold α X Y k) := by
    rw [hunion,
      ← Finset.mul_prod_erase (X ∪ Y)
        (fun k ↦ z' k ^ (transformedThreshold α (X.erase j) (insert j Y) k)) hj_union,
      ← Finset.mul_prod_erase (X ∪ Y)
        (fun k ↦ z k ^ (transformedThreshold α X Y k)) hj_union,
      ← mul_assoc]
    congr 1
    · rw [hz'j]
      simp only [transformedThreshold_apply, Finset.mem_erase, ne_eq, not_true_eq_false,
        false_and, ite_false, Finset.mem_insert, true_or, ite_true, hj, complementThreshold_apply]
      rw [Real.inv_rpow hzj_pos.le, ← Real.rpow_neg hzj_pos.le,
        ← Real.rpow_neg_one (z j), ← Real.rpow_add hzj_pos]
      congr 1
      ring
    · refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hz'k : z' k = z k := Function.update_of_ne hkj (z j)⁻¹ z
      rw [hz'k, transformedThreshold_erase_insert α hj, Function.update_of_ne hkj]
  rw [hnum, hden, mul_div_mul_left _ _ (inv_ne_zero hzj_ne)]

/-- Explicit subset expansion of the partition function of `C.transformedCharSeries X Y` at tilt
parameter $\bm{\tau}$. -/
theorem evalReal_transformedCharSeries_expVec {m : ℕ} [NeZero m] (C : Culture m)
    (X Y : Finset (Fin (m - 1))) (τ : Fin (m - 1) → ℝ) :
    (C.transformedCharSeries X Y).evalReal (Real.expVec τ) =
      ∑ S : Finset (Fin (m - 1)),
        C.subsetProb S *
          ∏ k : Fin (m - 1), (Real.expVec τ k) ^ (transformedExponents X Y S k) := by
  rw [transformedCharSeries_def, MvPowerSeries.evalReal_coe_mvPolynomial,
    C.eval_transformedCharPoly]

/-- Expectation of any function $g(n)$ under the Boltzmann distribution of
`C.transformedCharSeries X Y` at tilt parameter $\bm{\tau}$ reduces to a finite sum over subsets
$S \subseteq \mathcal{A}$. -/
theorem tsum_boltzmannProb_transformedCharSeries_mul {m : ℕ} [NeZero m] (C : Culture m)
    (X Y : Finset (Fin (m - 1))) (τ : Fin (m - 1) → ℝ)
    (g : (Fin (m - 1) →₀ ℕ) → ℝ) :
    (∑' n : Fin (m - 1) →₀ ℕ, (C.transformedCharSeries X Y).boltzmannProb τ n * g n) =
      (∑ S : Finset (Fin (m - 1)),
        C.subsetProb S *
          (∏ k : Fin (m - 1), (Real.expVec τ k) ^ (transformedExponents X Y S k)) *
          g (transformedExponents X Y S)) /
        (C.transformedCharSeries X Y).evalReal (Real.expVec τ) := by
  have hrewrite :
      (fun n : Fin (m - 1) →₀ ℕ ↦ (C.transformedCharSeries X Y).boltzmannProb τ n * g n) =
        fun n ↦ (MvPowerSeries.coeff n (C.transformedCharSeries X Y) *
          ((∏ k : Fin (m - 1), (Real.expVec τ k) ^ (n k)) * g n)) /
          (C.transformedCharSeries X Y).evalReal (Real.expVec τ) := by
    ext n
    rw [MvPowerSeries.boltzmannProb_def, MvPowerSeries.boltzmannWeight_eq_coeff_mul_prod_exp]
    simp only [Real.expVec_apply]
    ring
  rw [hrewrite, tsum_div_const, transformedCharSeries_def, transformedCharPoly_def,
    C.tsum_coeff_sum_monomial_subsetProb_mul (transformedExponents X Y)]
  congr 1
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  ring

/-- Transformation of the cumulant gradient under transferring $j \in \mathcal{X}$ to
$\mathcal{Y}$ and negating $\tau_j \mapsto -\tau_j$: the $j$-th gradient coordinate is replaced by
$1 - \nabla \tilde{K}(\bm{\tau})_j$ and all other coordinates are preserved. -/
theorem cumulantGrad_transformedCharSeries_erase_insert {m : ℕ} [NeZero m] (C : Culture m)
    {X Y : Finset (Fin (m - 1))} {j : Fin (m - 1)} (hj : j ∈ X) (τ : Fin (m - 1) → ℝ) :
    (C.transformedCharSeries (X.erase j) (insert j Y)).cumulantGrad (Function.update τ j (-τ j)) =
      Function.update ((C.transformedCharSeries X Y).cumulantGrad τ) j
        (1 - (C.transformedCharSeries X Y).cumulantGrad τ j) := by
  set τ' := Function.update τ j (-τ j)
  set ζ := Real.expVec τ
  have hexp_update : Real.expVec τ' = Function.update ζ j (ζ j)⁻¹ := by
    ext k
    by_cases hkj : k = j
    · subst k
      simp [τ', ζ, Real.exp_neg]
    · simp [τ', ζ, hkj]
  have hupdate_inv : Function.update (Real.expVec τ') j (Real.expVec τ' j)⁻¹ = ζ := by
    rw [hexp_update]
    ext k
    by_cases hkj : k = j
    · subst k
      simp
    · simp [hkj]
  have hζj_ne : Real.expVec τ' j ≠ 0 := (Real.expVec_pos τ' j).ne'
  have hweight :
      ∀ S : Finset (Fin (m - 1)),
        (∏ k : Fin (m - 1),
          (Real.expVec τ' k) ^ (transformedExponents (X.erase j) (insert j Y) S k)) =
          (ζ j)⁻¹ * ∏ k : Fin (m - 1), (ζ k) ^ (transformedExponents X Y S k) := by
    intro S
    rw [prod_pow_transformedExponents_erase_insert S hj hζj_ne, hupdate_inv]
    have hτ'j : Real.expVec τ' j = (ζ j)⁻¹ := by
      rw [hexp_update, Function.update_self]
    rw [hτ'j]
  have heval_pos : 0 < (C.transformedCharSeries X Y).evalReal ζ := by
    rw [C.evalReal_transformedCharSeries_expVec]
    have hnonneg :
        ∀ S : Finset (Fin (m - 1)),
          0 ≤ C.subsetProb S * ∏ k : Fin (m - 1), (ζ k) ^ (transformedExponents X Y S k) :=
      fun S ↦ mul_nonneg (C.subsetProb_nonneg S)
        (Finset.prod_nonneg fun k _ ↦ pow_nonneg (Real.expVec_pos τ k).le _)
    have hsum_pos : 0 < ∑ S : Finset (Fin (m - 1)), C.subsetProb S := by
      rw [C.sum_subsetProb_eq_one]
      exact zero_lt_one
    obtain ⟨S₀, _, hS₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_pos.ne'
    have hS₀_pos : 0 < C.subsetProb S₀ :=
      lt_of_le_of_ne (C.subsetProb_nonneg S₀) (Ne.symm hS₀)
    refine lt_of_lt_of_le
      (mul_pos hS₀_pos (Finset.prod_pos fun k _ ↦ pow_pos (Real.expVec_pos τ k) _))
      (Finset.single_le_sum (fun S _ ↦ hnonneg S) (Finset.mem_univ S₀))
  have heval :
      (C.transformedCharSeries (X.erase j) (insert j Y)).evalReal (Real.expVec τ') =
        (ζ j)⁻¹ * (C.transformedCharSeries X Y).evalReal ζ := by
    rw [C.evalReal_transformedCharSeries_expVec, C.evalReal_transformedCharSeries_expVec,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [hweight S]
    ring
  have hζj_inv_ne : (ζ j)⁻¹ ≠ 0 := inv_ne_zero (Real.expVec_pos τ j).ne'
  ext k
  rw [MvPowerSeries.cumulantGrad_apply,
    C.tsum_boltzmannProb_transformedCharSeries_mul (X.erase j) (insert j Y) τ']
  by_cases hkj : k = j
  · subst k
    rw [Function.update_self, MvPowerSeries.cumulantGrad_apply,
      C.tsum_boltzmannProb_transformedCharSeries_mul X Y τ, heval]
    have hnum_j :
        (∑ S : Finset (Fin (m - 1)),
          C.subsetProb S *
            (∏ l : Fin (m - 1),
              (Real.expVec τ' l) ^ (transformedExponents (X.erase j) (insert j Y) S l)) *
            (transformedExponents (X.erase j) (insert j Y) S j : ℝ)) =
          (ζ j)⁻¹ *
            ((C.transformedCharSeries X Y).evalReal ζ -
              ∑ S : Finset (Fin (m - 1)),
                C.subsetProb S *
                  (∏ l : Fin (m - 1), (ζ l) ^ (transformedExponents X Y S l)) *
                  (transformedExponents X Y S j : ℝ)) := by
      rw [C.evalReal_transformedCharSeries_expVec, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [hweight S]
      have hexp_j :
          (transformedExponents (X.erase j) (insert j Y) S j : ℝ) =
            1 - (transformedExponents X Y S j : ℝ) := by
        simp only [transformedExponents_apply, Finset.mem_erase, ne_eq, not_true_eq_false,
          false_and, ite_false, Finset.mem_insert, true_or, ite_true, hj]
        by_cases hjS : j ∈ S <;> simp [hjS]
      rw [hexp_j]
      ring
    rw [hnum_j, mul_div_mul_left _ _ hζj_inv_ne, sub_div, div_self heval_pos.ne']
  · rw [Function.update_of_ne hkj, MvPowerSeries.cumulantGrad_apply,
      C.tsum_boltzmannProb_transformedCharSeries_mul X Y τ, heval]
    have hnum_k :
        (∑ S : Finset (Fin (m - 1)),
          C.subsetProb S *
            (∏ l : Fin (m - 1),
              (Real.expVec τ' l) ^ (transformedExponents (X.erase j) (insert j Y) S l)) *
            (transformedExponents (X.erase j) (insert j Y) S k : ℝ)) =
          (ζ j)⁻¹ *
            ∑ S : Finset (Fin (m - 1)),
              C.subsetProb S *
                (∏ l : Fin (m - 1), (ζ l) ^ (transformedExponents X Y S l)) *
                (transformedExponents X Y S k : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [hweight S, transformedExponents_erase_insert_of_ne X Y S hkj]
      ring
    rw [hnum_k, mul_div_mul_left _ _ hζj_inv_ne]

/-- Lemma 2 (`\label{th_supercritical-becomes-subcritical}`, lines 1367–1370 & 4535–4557),
log saddle-point gradient equivalence under coordinate negation $\tau_j \mapsto -\tau_j$
($\zeta_j \mapsto \zeta_j^{-1}$): for $j \in \mathcal{X}$, $\mathrm{update}(\bm{\tau}, j, -\tau_j)$
solves the log saddle-point equation for $(\mathcal{X} \setminus \{j\}, \mathcal{Y} \cup \{j\})$ if
and only if $\bm{\tau}$ solves the log saddle-point equation for $(\mathcal{X}, \mathcal{Y})$. -/
theorem cumulantGrad_transformedCharSeries_erase_insert_eq_iff {m : ℕ} [NeZero m]
    (C : Culture m) (α : Fin (m - 1) → ℝ) {X Y : Finset (Fin (m - 1))}
    {j : Fin (m - 1)} (hj : j ∈ X) (τ : Fin (m - 1) → ℝ) :
    (C.transformedCharSeries (X.erase j) (insert j Y)).cumulantGrad (Function.update τ j (-τ j)) =
        transformedThreshold α (X.erase j) (insert j Y) ↔
      (C.transformedCharSeries X Y).cumulantGrad τ = transformedThreshold α X Y := by
  rw [C.cumulantGrad_transformedCharSeries_erase_insert hj τ,
    transformedThreshold_erase_insert α hj]
  constructor
  · intro h
    ext k
    have hk := congr_fun h k
    by_cases hkj : k = j
    · subst k
      simp only [Function.update_self] at hk
      linarith
    · simpa [hkj] using hk
  · intro h
    rw [h]

end Culture

export Culture (transformedCharPoly transformedCharPoly_def transformedCharSeries
  transformedCharSeries_def transformedCharPoly_univ_empty transformedCharSeries_univ_empty
  eval_transformedCharPoly prod_pow_transformedExponents_erase_insert
  eval_transformedCharPoly_erase_insert transformedObjective transformedObjective_def
  transformedObjective_erase_insert evalReal_transformedCharSeries_expVec
  tsum_boltzmannProb_transformedCharSeries_mul
  cumulantGrad_transformedCharSeries_erase_insert
  cumulantGrad_transformedCharSeries_erase_insert_eq_iff)

end Papers.arxiv_2505_06028

end
