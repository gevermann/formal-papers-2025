module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harrison Katz, "Centered-Innovation MA for
   Bayesian Dirichlet ARMA: Theoretical Equivalence and an Application to Bank-Asset Shares",
   arXiv:2510.18903 (v1), https://arxiv.org/abs/2510.18903, DOI:
   https://doi.org/10.1002/for.70205. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.StdSimplex
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import TauCeti.Probability.Distributions.Dirichlet.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Additive Log-Ratio Link, Dirichlet Log-Moments, and Centered Innovations

This module formalizes Section 2.1, Section 2.2, and the Section 3.1 simplex probability-floor
preprocessing of Harrison Katz, *"Centered-Innovation MA for Bayesian Dirichlet ARMA: Theoretical
Equivalence and an Application to Bank-Asset Shares"* (`arXiv:2510.18903v1`).

## Main declarations

* `Papers.arxiv_2510_18903.NonRefIdx`: the non-reference index subtype `{j : ι // j ≠ jStar}` of
  cardinality $K = J - 1$.
* `Papers.arxiv_2510_18903.openSimplex`: the strictly positive open simplex
  $\mathring{\Delta}^{J-1} = \{y \in (0, 1)^J : \sum_j y_j = 1\}$.
* `Papers.arxiv_2510_18903.interiorSimplex`: the $\epsilon$-interior simplex
  $\{\mu \in \Delta^{J-1} : \min_j \mu_j \ge \epsilon\}$.
* `Papers.arxiv_2510_18903.alr` and `Papers.arxiv_2510_18903.alrInv`: the additive log-ratio
  transform $\mathrm{alr}_{j^\star}(y)_j = \log(y_j / y_{j^\star})$ and its softmax inverse
  $\mathrm{alr}_{j^\star}^{-1}(\eta)$, bundled as the equivalence
  `Papers.arxiv_2510_18903.alrEquiv` on `openSimplex ι`.
* `Papers.arxiv_2510_18903.condALRMean`: the Dirichlet conditional ALR mean function
  $\mathbf{g}(\mu, \phi)_j = \psi(\phi \mu_j) - \psi(\phi \mu_{j^\star})$ (equation (3)).
* `Papers.arxiv_2510_18903.digammaLink`: the digamma-link evaluation
  $H(\eta, \phi) = \mathbf{g}(\mathrm{alr}^{-1}(\eta), \phi)$.
* `Papers.arxiv_2510_18903.centeredInnovation`, `Papers.arxiv_2510_18903.rawInnovation`, and
  `Papers.arxiv_2510_18903.rawInnovationBias`: the centered MA innovation
  $\epsilon_t^\circ = \mathrm{alr}(y_t) - \mathbf{g}(\mu_t, \phi_t)$ (equation (2)), the
  raw residual $\epsilon_t^{\mathrm{raw}} = \mathrm{alr}(y_t) - \eta_t$, and the finite-precision
  bias $b_t = \mathbf{g}(\mu_t, \phi_t) - \eta_t$.
* `Papers.arxiv_2510_18903.integral_log_eval_dirichletMeasure` and
  `Papers.arxiv_2510_18903.integral_log_eval_of_hasLaw_dirichletMeasure`: the Dirichlet
  log-moment identity $\mathbb{E}[\log Y_j] = \psi(\alpha_j) - \psi(\alpha_0)$ (Lemma 1).
* `Papers.arxiv_2510_18903.integral_alr_eval_dirichletMeasure` and
  `Papers.arxiv_2510_18903.integral_alr_dirichletMeasure`: the conditional ALR mean identity
  $\mathbb{E}[\mathrm{alr}(Y_t) \mid \mu_t, \phi_t] = \mathbf{g}(\mu_t, \phi_t)$ (Proposition 1).
* `Papers.arxiv_2510_18903.renormalizeFlooredShare` and
  `Papers.arxiv_2510_18903.sum_flooredShare_sub_le`: the Section 3.1 probability-floor
  renormalization into `openSimplex ι` with total injected mass at most
  $J \varepsilon_{\mathrm{prob}}$.

## Source correspondence

* Section 2.1, equations (2)--(3)
* Section 2.2, Lemma 1
* Section 2.2, Proposition 1
* Section 3.1
-/

public section

noncomputable section

namespace Papers.arxiv_2510_18903

open Convexity MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Non-reference coordinates and open simplex -/

section BasicDefs

variable {ι : Type*}

/-- The subtype of non-reference component indices $\{j \in \iota : j \neq j^\star\}$, of
cardinality $K = J - 1$ when $|\iota| = J$. -/
abbrev NonRefIdx (jStar : ι) : Type _ := {j : ι // j ≠ jStar}

/-- Apply a componentwise probability floor $\tilde y_j = \max(y_j^{\mathrm{raw}}, \varepsilon)$
to a raw share vector. -/
def floorShare (ε : ℝ) (yRaw : ι → ℝ) (j : ι) : ℝ :=
  max (yRaw j) ε

@[simp]
theorem floorShare_apply (ε : ℝ) (yRaw : ι → ℝ) (j : ι) :
    floorShare ε yRaw j = max (yRaw j) ε := by
  simp [floorShare]

/-- Each floored share is at least $\varepsilon$, hence strictly positive when $\varepsilon > 0$. -/
theorem le_floorShare (ε : ℝ) (yRaw : ι → ℝ) (j : ι) :
    ε ≤ floorShare ε yRaw j := by
  rw [floorShare_apply]
  exact le_max_right _ _

/-- Each floored share is strictly positive when the probability floor $\varepsilon$ is positive. -/
theorem floorShare_pos {ε : ℝ} (hε : 0 < ε) (yRaw : ι → ℝ) (j : ι) :
    0 < floorShare ε yRaw j :=
  hε.trans_le (le_floorShare ε yRaw j)

/-- The additive log-ratio (ALR) transform $\mathrm{alr}_{j^\star} : \Delta^{J-1} \to \mathbb{R}^K$
with reference component $j^\star$, defined by
$\mathrm{alr}_{j^\star}(y)_j = \log(y_j / y_{j^\star})$ for $j \neq j^\star$
(`main.tex`, Section 2.1). -/
def alr (jStar : ι) (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ (NonRefIdx jStar) :=
  (EuclideanSpace.equiv (NonRefIdx jStar) ℝ).symm fun j ↦ Real.log (y j.1 / y jStar)

@[simp]
theorem alr_apply (jStar : ι) (y : EuclideanSpace ℝ ι) (j : NonRefIdx jStar) :
    alr jStar y j = Real.log (y j.1 / y jStar) := by
  simp [alr]

/-- At a vector with strictly positive coordinates, each ALR coordinate is the difference of log
coordinates $\log y_j - \log y_{j^\star}$. -/
theorem alr_apply_of_pos (jStar : ι) {y : EuclideanSpace ℝ ι} (hy : ∀ k, 0 < y k)
    (j : NonRefIdx jStar) :
    alr jStar y j = Real.log (y j.1) - Real.log (y jStar) := by
  rw [alr_apply, Real.log_div (hy j.1).ne' (hy jStar).ne']

/-- The Dirichlet conditional ALR mean function
$\mathbf{g}(\mu, \phi)_j = \psi(\phi \mu_j) - \psi(\phi \mu_{j^\star})$ for $j \neq j^\star$
(`main.tex`, equation (3)). -/
def condALRMean (jStar : ι) (μ : EuclideanSpace ℝ ι) (ϕ : ℝ) :
    EuclideanSpace ℝ (NonRefIdx jStar) :=
  (EuclideanSpace.equiv (NonRefIdx jStar) ℝ).symm fun j ↦
    Real.digamma (ϕ * μ j.1) - Real.digamma (ϕ * μ jStar)

@[simp]
theorem condALRMean_apply (jStar : ι) (μ : EuclideanSpace ℝ ι) (ϕ : ℝ)
    (j : NonRefIdx jStar) :
    condALRMean jStar μ ϕ j = Real.digamma (ϕ * μ j.1) - Real.digamma (ϕ * μ jStar) := by
  simp [condALRMean]

/-- The raw B-DARMA moving-average residual
$\epsilon_t^{\mathrm{raw}} = \mathrm{alr}(y_t) - \eta_t$
(`main.tex`, Section 2.1). -/
def rawInnovation (jStar : ι) (y : EuclideanSpace ℝ ι)
    (η : EuclideanSpace ℝ (NonRefIdx jStar)) : EuclideanSpace ℝ (NonRefIdx jStar) :=
  alr jStar y - η

theorem rawInnovation_def (jStar : ι) (y : EuclideanSpace ℝ ι)
    (η : EuclideanSpace ℝ (NonRefIdx jStar)) :
    rawInnovation jStar y η = alr jStar y - η := by
  simp [rawInnovation]

@[simp]
theorem rawInnovation_apply (jStar : ι) (y : EuclideanSpace ℝ ι)
    (η : EuclideanSpace ℝ (NonRefIdx jStar)) (j : NonRefIdx jStar) :
    rawInnovation jStar y η j = alr jStar y j - η j := by
  simp [rawInnovation]

/-- The centered B-DARMA moving-average innovation
$\epsilon_t^\circ = \mathrm{alr}(y_t) - \mathbf{g}(\mu_t, \phi_t)$
(`main.tex`, equation (2)). -/
def centeredInnovation (jStar : ι) (y μ : EuclideanSpace ℝ ι) (ϕ : ℝ) :
    EuclideanSpace ℝ (NonRefIdx jStar) :=
  alr jStar y - condALRMean jStar μ ϕ

theorem centeredInnovation_def (jStar : ι) (y μ : EuclideanSpace ℝ ι) (ϕ : ℝ) :
    centeredInnovation jStar y μ ϕ = alr jStar y - condALRMean jStar μ ϕ := by
  simp [centeredInnovation]

@[simp]
theorem centeredInnovation_apply (jStar : ι) (y μ : EuclideanSpace ℝ ι) (ϕ : ℝ)
    (j : NonRefIdx jStar) :
    centeredInnovation jStar y μ ϕ j = alr jStar y j - condALRMean jStar μ ϕ j := by
  simp [centeredInnovation]

/-- The finite-precision conditional mean bias of the raw MA residual,
$b_t = \mathbf{g}(\mu_t, \phi_t) - \eta_t$
(`main.tex`, Proposition 3(ii)). -/
def rawInnovationBias (jStar : ι) (μ : EuclideanSpace ℝ ι) (ϕ : ℝ)
    (η : EuclideanSpace ℝ (NonRefIdx jStar)) : EuclideanSpace ℝ (NonRefIdx jStar) :=
  condALRMean jStar μ ϕ - η

theorem rawInnovationBias_def (jStar : ι) (μ : EuclideanSpace ℝ ι) (ϕ : ℝ)
    (η : EuclideanSpace ℝ (NonRefIdx jStar)) :
    rawInnovationBias jStar μ ϕ η = condALRMean jStar μ ϕ - η := by
  simp [rawInnovationBias]

@[simp]
theorem rawInnovationBias_apply (jStar : ι) (μ : EuclideanSpace ℝ ι) (ϕ : ℝ)
    (η : EuclideanSpace ℝ (NonRefIdx jStar)) (j : NonRefIdx jStar) :
    rawInnovationBias jStar μ ϕ η j = condALRMean jStar μ ϕ j - η j := by
  simp [rawInnovationBias]

/-- The raw MA residual decomposes as the centered MA innovation plus the deterministic bias
$b_t = \mathbf{g}(\mu_t, \phi_t) - \eta_t$. -/
theorem rawInnovation_eq_centeredInnovation_add_bias (jStar : ι) (y μ : EuclideanSpace ℝ ι)
    (ϕ : ℝ) (η : EuclideanSpace ℝ (NonRefIdx jStar)) :
    rawInnovation jStar y η =
      centeredInnovation jStar y μ ϕ + rawInnovationBias jStar μ ϕ η := by
  ext j
  simp [rawInnovation_apply, centeredInnovation_apply, rawInnovationBias_apply]

end BasicDefs

section FiniteSimplex

variable {ι : Type*} [Fintype ι]

variable (ι) in
/-- The open simplex $\mathring{\Delta}^{J-1} = \{y \in (0, 1)^J : \sum_j y_j = 1\}$ in
`EuclideanSpace ℝ ι`, on which the additive log-ratio transform is bijective. -/
def openSimplex : Set (EuclideanSpace ℝ ι) :=
  {y | (∀ j, 0 < y j) ∧ ∑ j, y j = 1}

@[simp]
theorem mem_openSimplex_iff {y : EuclideanSpace ℝ ι} :
    y ∈ openSimplex ι ↔ (∀ j, 0 < y j) ∧ ∑ j, y j = 1 := by
  simp [openSimplex]

/-- Every point of the open simplex lies in the weight range of `Convexity.StdSimplex ℝ ι`. -/
theorem openSimplex_subset_stdSimplex {y : EuclideanSpace ℝ ι} (hy : y ∈ openSimplex ι) :
    (EuclideanSpace.equiv ι ℝ) y ∈
      Set.range (fun p : StdSimplex ℝ ι ↦ (p.weights : ι → ℝ)) := by
  rw [StdSimplex.mem_range_toFun_comp_weights_iff]
  exact ⟨fun j ↦ (hy.1 j).le, hy.2⟩

variable (ι) in
/-- The $\epsilon$-interior simplex $\{\mu \in \Delta^{J-1} : \min_j \mu_j \ge \epsilon\}$ used in
the uniform digamma expansion and Assumption 1. -/
def interiorSimplex (ε : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {μ | (∀ j, ε ≤ μ j) ∧ ∑ j, μ j = 1}

@[simp]
theorem mem_interiorSimplex_iff {ε : ℝ} {μ : EuclideanSpace ℝ ι} :
    μ ∈ interiorSimplex ι ε ↔ (∀ j, ε ≤ μ j) ∧ ∑ j, μ j = 1 := by
  simp [interiorSimplex]

/-- For $\epsilon > 0$, the $\epsilon$-interior simplex is contained in the open simplex. -/
theorem interiorSimplex_subset_openSimplex {ε : ℝ} (hε : 0 < ε) :
    interiorSimplex ι ε ⊆ openSimplex ι :=
  fun _ hμ ↦ ⟨fun j ↦ hε.trans_le (hμ.1 j), hμ.2⟩

/-! ### Section 3.1 probability-floor preprocessing and simplex renormalization -/

/-- For nonnegative raw shares, the total injected mass $\sum_j (\tilde y_j - y_j^{\mathrm{raw}})$
from applying the floor $\varepsilon \ge 0$ is at most $|\iota| \varepsilon$. -/
theorem sum_flooredShare_sub_le {ε : ℝ} (hε : 0 ≤ ε) {yRaw : ι → ℝ} (hy : ∀ j, 0 ≤ yRaw j) :
    ∑ j, (floorShare ε yRaw j - yRaw j) ≤ (Fintype.card ι : ℝ) * ε := by
  have hterm : ∀ j : ι, floorShare ε yRaw j - yRaw j ≤ ε := by
    intro j
    rw [floorShare_apply, sub_le_iff_le_add]
    exact max_le (by linarith [hε]) (by linarith [hy j])
  calc
    ∑ j, (floorShare ε yRaw j - yRaw j) ≤ ∑ _j : ι, ε :=
      Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (Fintype.card ι : ℝ) * ε := by
      simp

/-- Renormalize the floored share vector $\tilde y / \sum_j \tilde y_j$ into `EuclideanSpace ℝ
ι`. -/
def renormalizeFlooredShare (ε : ℝ) (yRaw : ι → ℝ) : EuclideanSpace ℝ ι :=
  dirichletNormalize (floorShare ε yRaw)

@[simp]
theorem renormalizeFlooredShare_apply (ε : ℝ) (yRaw : ι → ℝ) (j : ι) :
    renormalizeFlooredShare ε yRaw j =
      max (yRaw j) ε / ∑ k, max (yRaw k) ε := by
  simp [renormalizeFlooredShare]

/-- For a nonempty index type and positive floor $\varepsilon > 0$, the floored-and-renormalized
share vector lies in the open simplex $\mathring{\Delta}^{J-1}$. -/
theorem renormalizeFlooredShare_mem_openSimplex [Nonempty ι] {ε : ℝ} (hε : 0 < ε)
    (yRaw : ι → ℝ) :
    renormalizeFlooredShare ε yRaw ∈ openSimplex ι := by
  have hsum : 0 < ∑ k, floorShare ε yRaw k :=
    Finset.sum_pos (fun k _ ↦ floorShare_pos hε yRaw k) Finset.univ_nonempty
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [renormalizeFlooredShare, dirichletNormalize_apply]
    exact div_pos (floorShare_pos hε yRaw j) hsum
  · rw [renormalizeFlooredShare]
    exact sum_dirichletNormalize hsum.ne'

/-! ### Section 2.1 Inverse ALR (softmax) link and simplex equivalence -/

omit [Fintype ι] in
/-- The ALR transform is measurable on a finite index type. -/
@[fun_prop]
theorem measurable_alr [Finite ι] (jStar : ι) : Measurable (alr jStar) := by
  classical
  have := Fintype.ofFinite ι
  refine (EuclideanSpace.equiv (NonRefIdx jStar) ℝ).symm.continuous.measurable.comp
    (Measurable.of_eval fun j ↦ ?_)
  exact Real.measurable_log.comp
    (((EuclideanSpace.proj j.1).continuous.measurable).div
      ((EuclideanSpace.proj jStar).continuous.measurable))

variable [DecidableEq ι]

/-- The softmax denominator $1 + \sum_{k \neq j^\star} \exp(\eta_k)$ of the inverse ALR link. -/
def alrInvDenom (jStar : ι) (η : EuclideanSpace ℝ (NonRefIdx jStar)) : ℝ :=
  1 + ∑ k : NonRefIdx jStar, Real.exp (η k)

theorem alrInvDenom_def (jStar : ι) (η : EuclideanSpace ℝ (NonRefIdx jStar)) :
    alrInvDenom jStar η = 1 + ∑ k : NonRefIdx jStar, Real.exp (η k) := by
  rfl

/-- The softmax denominator $1 + \sum_{k \neq j^\star} \exp(\eta_k)$ is strictly positive. -/
theorem alrInvDenom_pos (jStar : ι) (η : EuclideanSpace ℝ (NonRefIdx jStar)) :
    0 < alrInvDenom jStar η := by
  unfold alrInvDenom
  have hsum : 0 ≤ ∑ k : NonRefIdx jStar, Real.exp (η k) :=
    Finset.sum_nonneg fun k _ ↦ (Real.exp_pos (η k)).le
  linarith

/-- The inverse additive log-ratio (softmax) map $\mathrm{alr}_{j^\star}^{-1} : \mathbb{R}^K \to
\Delta^{J-1}$, defined by $\mathrm{alr}^{-1}(\eta)_j = \exp(\eta_j) / (1 + \sum_{k \neq j^\star}
\exp(\eta_k))$ for $j \neq j^\star$ and $\mathrm{alr}^{-1}(\eta)_{j^\star} = 1 / (1 +
\sum_{k \neq j^\star} \exp(\eta_k))$ (`main.tex`, Section 2.1). -/
def alrInv (jStar : ι) (η : EuclideanSpace ℝ (NonRefIdx jStar)) : EuclideanSpace ℝ ι :=
  (EuclideanSpace.equiv ι ℝ).symm fun j ↦
    if hj : j = jStar then
      1 / alrInvDenom jStar η
    else
      Real.exp (η ⟨j, hj⟩) / alrInvDenom jStar η

@[simp]
theorem alrInv_apply_self (jStar : ι) (η : EuclideanSpace ℝ (NonRefIdx jStar)) :
    alrInv jStar η jStar = 1 / alrInvDenom jStar η := by
  simp [alrInv]

@[simp]
theorem alrInv_apply_ne (jStar : ι) (η : EuclideanSpace ℝ (NonRefIdx jStar)) {j : ι}
    (hj : j ≠ jStar) :
    alrInv jStar η j = Real.exp (η ⟨j, hj⟩) / alrInvDenom jStar η := by
  simp [alrInv, hj]

@[simp]
theorem alrInv_apply_coe (jStar : ι) (η : EuclideanSpace ℝ (NonRefIdx jStar))
    (j : NonRefIdx jStar) :
    alrInv jStar η j.1 = Real.exp (η j) / alrInvDenom jStar η := by
  simp [alrInv, j.2]

/-- Every coordinate of $\mathrm{alr}_{j^\star}^{-1}(\eta)$ is strictly positive. -/
theorem alrInv_pos (jStar : ι) (η : EuclideanSpace ℝ (NonRefIdx jStar)) (j : ι) :
    0 < alrInv jStar η j := by
  rcases eq_or_ne j jStar with rfl | hj
  · rw [alrInv_apply_self]
    exact div_pos one_pos (alrInvDenom_pos j η)
  · rw [alrInv_apply_ne jStar η hj]
    exact div_pos (Real.exp_pos _) (alrInvDenom_pos jStar η)

/-- The coordinates of $\mathrm{alr}_{j^\star}^{-1}(\eta)$ sum to $1$. -/
@[simp]
theorem sum_alrInv (jStar : ι) (η : EuclideanSpace ℝ (NonRefIdx jStar)) :
    ∑ j, alrInv jStar η j = 1 := by
  have hsplit := Fintype.sum_eq_add_sum_subtype_ne (fun j ↦ alrInv jStar η j) jStar
  rw [hsplit, alrInv_apply_self]
  have hsub :
      (∑ j : NonRefIdx jStar, alrInv jStar η j.1) =
        (∑ j : NonRefIdx jStar, Real.exp (η j)) / alrInvDenom jStar η := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact alrInv_apply_coe jStar η j
  rw [hsub, ← add_div]
  have hnum : 1 + ∑ j : NonRefIdx jStar, Real.exp (η j) = alrInvDenom jStar η := rfl
  rw [hnum]
  exact div_self (alrInvDenom_pos jStar η).ne'

/-- For every $\eta \in \mathbb{R}^K$, $\mathrm{alr}_{j^\star}^{-1}(\eta)$ belongs to the open
simplex $\mathring{\Delta}^{J-1}$. -/
theorem alrInv_mem_openSimplex (jStar : ι) (η : EuclideanSpace ℝ (NonRefIdx jStar)) :
    alrInv jStar η ∈ openSimplex ι :=
  ⟨alrInv_pos jStar η, sum_alrInv jStar η⟩

/-- For every $\eta \in \mathbb{R}^K$, $\mathrm{alr}_{j^\star}^{-1}(\eta)$ belongs to the weight
range of `Convexity.StdSimplex ℝ ι`. -/
theorem alrInv_mem_stdSimplex (jStar : ι) (η : EuclideanSpace ℝ (NonRefIdx jStar)) :
    (EuclideanSpace.equiv ι ℝ) (alrInv jStar η) ∈
      Set.range (fun p : StdSimplex ℝ ι ↦ (p.weights : ι → ℝ)) :=
  openSimplex_subset_stdSimplex (alrInv_mem_openSimplex jStar η)

/-- The ALR transform is a left inverse to $\mathrm{alr}_{j^\star}^{-1}$ on all of
$\mathbb{R}^K$. -/
@[simp]
theorem alr_alrInv (jStar : ι) (η : EuclideanSpace ℝ (NonRefIdx jStar)) :
    alr jStar (alrInv jStar η) = η := by
  ext j
  have hden : alrInvDenom jStar η ≠ 0 := (alrInvDenom_pos jStar η).ne'
  rw [alr_apply, alrInv_apply_coe, alrInv_apply_self, div_div_div_cancel_right₀ hden, div_one,
    Real.log_exp]

/-- The softmax inverse $\mathrm{alr}_{j^\star}^{-1}$ is a right inverse to $\mathrm{alr}_{j^\star}$
on the open simplex $\mathring{\Delta}^{J-1}$. -/
theorem alrInv_alr (jStar : ι) {y : EuclideanSpace ℝ ι} (hy : y ∈ openSimplex ι) :
    alrInv jStar (alr jStar y) = y := by
  obtain ⟨hpos, hsum⟩ := hy
  have hyStar : y jStar ≠ 0 := (hpos jStar).ne'
  have hden : alrInvDenom jStar (alr jStar y) = 1 / y jStar := by
    unfold alrInvDenom
    have hsub :
        (∑ k : NonRefIdx jStar, Real.exp (alr jStar y k)) =
          (∑ k : NonRefIdx jStar, y k.1) / y jStar := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [alr_apply, Real.exp_log (div_pos (hpos k.1) (hpos jStar))]
    rw [hsub]
    have hsplit := Fintype.sum_eq_add_sum_subtype_ne (fun k ↦ y k) jStar
    have hrest : ∑ k : NonRefIdx jStar, y k.1 = 1 - y jStar := by linarith
    rw [hrest]
    field_simp
    ring
  ext j
  rcases eq_or_ne j jStar with rfl | hj
  · rw [alrInv_apply_self, hden, one_div_one_div]
  · rw [alrInv_apply_ne jStar _ hj, hden, alr_apply,
      Real.exp_log (div_pos (hpos j) (hpos jStar))]
    field_simp

/-- The additive log-ratio bijection between the open simplex $\mathring{\Delta}^{J-1}$ and
$\mathbb{R}^K$. -/
def alrEquiv (jStar : ι) : openSimplex ι ≃ EuclideanSpace ℝ (NonRefIdx jStar) where
  toFun y := alr jStar y.1
  invFun η := ⟨alrInv jStar η, alrInv_mem_openSimplex jStar η⟩
  left_inv y := Subtype.ext (alrInv_alr jStar y.2)
  right_inv η := alr_alrInv jStar η

@[simp]
theorem alrEquiv_apply (jStar : ι) (y : openSimplex ι) :
    alrEquiv jStar y = alr jStar y.1 := by
  simp [alrEquiv]

@[simp]
theorem alrEquiv_symm_apply (jStar : ι) (η : EuclideanSpace ℝ (NonRefIdx jStar)) :
    ((alrEquiv jStar).symm η : EuclideanSpace ℝ ι) = alrInv jStar η := by
  simp [alrEquiv]

/-- The digamma-link evaluation $H_t(\eta) \equiv \mathbf{g}(\mathrm{alr}^{-1}(\eta), \phi_t)$
(`main.tex`, Section 2.4). -/
def digammaLink (jStar : ι) (ϕ : ℝ) (η : EuclideanSpace ℝ (NonRefIdx jStar)) :
    EuclideanSpace ℝ (NonRefIdx jStar) :=
  condALRMean jStar (alrInv jStar η) ϕ

theorem digammaLink_def (jStar : ι) (ϕ : ℝ) (η : EuclideanSpace ℝ (NonRefIdx jStar)) :
    digammaLink jStar ϕ η = condALRMean jStar (alrInv jStar η) ϕ := by
  simp [digammaLink]

@[simp]
theorem digammaLink_apply (jStar : ι) (ϕ : ℝ) (η : EuclideanSpace ℝ (NonRefIdx jStar))
    (j : NonRefIdx jStar) :
    digammaLink jStar ϕ η j =
      Real.digamma (ϕ * alrInv jStar η j.1) - Real.digamma (ϕ * alrInv jStar η jStar) := by
  simp [digammaLink]

end FiniteSimplex

/-! ### Section 2.2 Dirichlet log-moment identity and conditional ALR mean -/

section DirichletMoments

variable {ι : Type*} [Fintype ι]

/-- The log multivariate Beta function
$\log B(\alpha) = \sum_{k=1}^J \log \Gamma(\alpha_k) - \log \Gamma(\sum_{k=1}^J \alpha_k)$
appearing in the normalizing constant of the Dirichlet density in Lemma 1
(`main.tex`, proof of `\label{lem:dirichlet-log-moment}`). -/
def logMultivariateBeta (α : ι → ℝ) : ℝ :=
  (∑ k, Real.log (Real.Gamma (α k))) - Real.log (Real.Gamma (∑ k, α k))

/-- Partial derivative identity for the log multivariate Beta normalizing constant in the proof of
Lemma 1:
$\frac{\partial}{\partial \alpha_j} \log B(\alpha) = \psi(\alpha_j) - \psi(\sum_k \alpha_k)$. -/
theorem hasDerivAt_logMultivariateBeta [DecidableEq ι] {α : ι → ℝ} (hα : ∀ k, 0 < α k) (j : ι) :
    HasDerivAt (fun t ↦ logMultivariateBeta (Function.update α j t))
      (Real.digamma (α j) - Real.digamma (∑ k, α k)) (α j) := by
  have hne (x : ℝ) (hx : 0 < x) : ∀ m : ℕ, x ≠ -(m : ℝ) := by
    intro m
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hsum_pos : 0 < ∑ k, α k :=
    Finset.sum_pos (fun k _ ↦ hα k) ⟨j, Finset.mem_univ j⟩
  have hterm :
      HasDerivAt (fun t ↦ ∑ k, Real.log (Real.Gamma (Function.update α j t k)))
        (Real.digamma (α j)) (α j) := by
    have hsplit :
        (fun t ↦ ∑ k, Real.log (Real.Gamma (Function.update α j t k))) =
          fun t ↦ Real.log (Real.Gamma t) +
            ∑ k ∈ Finset.univ.erase j, Real.log (Real.Gamma (α k)) := by
      funext t
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [hsplit]
    simpa using (Real.hasDerivAt_log_Gamma (hne (α j) (hα j))).add_const
      (∑ k ∈ Finset.univ.erase j, Real.log (Real.Gamma (α k)))
  have htotal :
      HasDerivAt (fun t ↦ Real.log (Real.Gamma (∑ k, Function.update α j t k)))
        (Real.digamma (∑ k, α k)) (α j) := by
    have hsum_eq (t : ℝ) :
        (∑ k, Function.update α j t k) = t + ∑ k ∈ Finset.univ.erase j, α k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    have hself_sum : α j + ∑ k ∈ Finset.univ.erase j, α k = ∑ k, α k :=
      Finset.add_sum_erase _ _ (Finset.mem_univ j)
    simp_rw [hsum_eq]
    have hinner : HasDerivAt (fun t ↦ t + ∑ k ∈ Finset.univ.erase j, α k) 1 (α j) :=
      (hasDerivAt_id (α j)).add_const _
    have houter :
        HasDerivAt (Real.log ∘ Real.Gamma) (Real.digamma (∑ k, α k))
          (α j + ∑ k ∈ Finset.univ.erase j, α k) := by
      rw [hself_sum]
      exact Real.hasDerivAt_log_Gamma (hne (∑ k, α k) hsum_pos)
    simpa [Function.comp_def] using houter.comp (α j) hinner
  exact hterm.sub htotal

/-- Under a Gamma distribution with positive shape $a > 0$ and rate $r > 0$, $\log X$ belongs to
$L^p$ for every finite $p$. -/
theorem memLp_log_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (p : ℝ≥0) :
    MemLp Real.log p (gammaMeasure a r) := by
  apply memLp_of_mem_interior_integrableExpSet
  apply interior_mono (s := Ioi (-a))
  · intro t ht
    rw [integrableExpSet]
    refine ((integrable_rpow_gammaMeasure_iff ha hr t).2 ht).congr ?_
    filter_upwards [ae_pos_gammaMeasure a r] with x hx
    rw [Real.rpow_def_of_pos hx]
    congr 1
    ring
  · simp [ha]

/-- Under a Gamma distribution with positive shape $a > 0$ and rate $r > 0$, $\log X$ is
integrable. -/
theorem integrable_log_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Integrable Real.log (gammaMeasure a r) :=
  memLp_one_iff_integrable.mp (memLp_log_gammaMeasure ha hr 1)

/-- The expectation of $\log X$ under a unit-rate Gamma distribution $\mathrm{Gamma}(a, 1)$ with
$a > 0$ is the digamma value $\psi(a)$. -/
theorem integral_log_gammaMeasure_one {a : ℝ} (ha : 0 < a) :
    ∫ x, Real.log x ∂gammaMeasure a 1 = Real.digamma a := by
  rw [integral_gammaMeasure_eq_integral_Ioi ha one_pos]
  simp only [Real.one_rpow, one_mul, smul_eq_mul]
  have hcongr :
      (fun x : ℝ ↦ 1 / Real.Gamma a * x ^ (a - 1) * Real.exp (-x) * Real.log x) =
        fun x : ℝ ↦ (Real.Gamma a)⁻¹ * (x ^ (a - 1) * (Real.log x * Real.exp (-x))) := by
    funext x
    ring
  rw [hcongr, integral_const_mul, ← (Real.hasDerivAt_Gamma_of_pos ha).deriv, Real.digamma_def,
    logDeriv_apply, div_eq_inv_mul]

/-- Under a Dirichlet distribution $\mathrm{Dir}(\alpha)$ with positive concentration parameters
$\alpha_k > 0$, each log coordinate $\log Y_j$ is integrable
(`main.tex`, Lemma 1). -/
theorem integrable_log_eval_dirichletMeasure {α : ι → ℝ} (hα : ∀ k, 0 < α k) (j : ι) :
    Integrable (fun y : EuclideanSpace ℝ ι ↦ Real.log (y j)) (dirichletMeasure α) := by
  let _ : Nonempty ι := ⟨j⟩
  let _ (k : ι) : IsProbabilityMeasure (gammaMeasure (α k) 1) :=
    isProbabilityMeasure_gammaMeasure (hα k) one_pos
  have hsum_pos : 0 < ∑ k, α k := Finset.sum_pos (fun k _ ↦ hα k) Finset.univ_nonempty
  let P : Measure (ι → ℝ) := Measure.pi fun k ↦ gammaMeasure (α k) 1
  have hm : Measurable (fun y : EuclideanSpace ℝ ι ↦ Real.log (y j)) :=
    Real.measurable_log.comp (EuclideanSpace.proj j).continuous.measurable
  rw [dirichletMeasure_of_pos hα,
    integrable_map_measure hm.aestronglyMeasurable measurable_dirichletNormalize.aemeasurable]
  have hcoord : Integrable (fun x : ι → ℝ ↦ Real.log (x j)) P := by
    have hpres := (measurePreserving_eval (fun k ↦ gammaMeasure (α k) 1) j).map_eq
    have hint : Integrable Real.log (P.map (fun x : ι → ℝ ↦ x j)) := by
      rw [hpres]
      exact integrable_log_gammaMeasure (hα j) one_pos
    exact (integrable_map_measure Real.measurable_log.aestronglyMeasurable
      (measurable_pi_apply j).aemeasurable).mp hint
  have htot : Integrable (fun x : ι → ℝ ↦ Real.log (∑ k, x k)) P := by
    have hpres := map_sum_pi_gammaMeasure hα one_pos
    have hint : Integrable Real.log (P.map (fun x : ι → ℝ ↦ ∑ k, x k)) := by
      rw [hpres]
      exact integrable_log_gammaMeasure hsum_pos one_pos
    exact (integrable_map_measure Real.measurable_log.aestronglyMeasurable
      (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k).aemeasurable).mp hint
  refine (hcoord.sub htot).congr ?_
  filter_upwards [ae_pos_pi_gammaMeasure α (fun _ ↦ 1),
    ae_pos_sum_pi_gammaMeasure α (fun _ ↦ 1)] with x hx hsum
  simp only [Pi.sub_apply, Function.comp_apply, dirichletNormalize_apply]
  exact (Real.log_div (hx j).ne' hsum.ne').symm

/-- **Dirichlet log-moment identity** (`main.tex`, Lemma 1).
If $Y \sim \mathrm{Dir}(\alpha)$ with $\alpha_k > 0$ and $\alpha_0 = \sum_{k=1}^J \alpha_k$, then
$\mathbb{E}[\log Y_j] = \psi(\alpha_j) - \psi(\alpha_0)$ for every $j = 1, \dots, J$. -/
theorem integral_log_eval_dirichletMeasure {α : ι → ℝ} (hα : ∀ k, 0 < α k) (j : ι) :
    ∫ y, Real.log (y j) ∂dirichletMeasure α =
      Real.digamma (α j) - Real.digamma (∑ k, α k) := by
  let _ : Nonempty ι := ⟨j⟩
  let _ (k : ι) : IsProbabilityMeasure (gammaMeasure (α k) 1) :=
    isProbabilityMeasure_gammaMeasure (hα k) one_pos
  have hsum_pos : 0 < ∑ k, α k := Finset.sum_pos (fun k _ ↦ hα k) Finset.univ_nonempty
  let P : Measure (ι → ℝ) := Measure.pi fun k ↦ gammaMeasure (α k) 1
  have hm : Measurable (fun y : EuclideanSpace ℝ ι ↦ Real.log (y j)) :=
    Real.measurable_log.comp (EuclideanSpace.proj j).continuous.measurable
  rw [dirichletMeasure_of_pos hα,
    integral_map measurable_dirichletNormalize.aemeasurable hm.aestronglyMeasurable]
  have hcoord_int : Integrable (fun x : ι → ℝ ↦ Real.log (x j)) P := by
    have hpres := (measurePreserving_eval (fun k ↦ gammaMeasure (α k) 1) j).map_eq
    have hint : Integrable Real.log (P.map (fun x : ι → ℝ ↦ x j)) := by
      rw [hpres]
      exact integrable_log_gammaMeasure (hα j) one_pos
    exact (integrable_map_measure Real.measurable_log.aestronglyMeasurable
      (measurable_pi_apply j).aemeasurable).mp hint
  have htot_int : Integrable (fun x : ι → ℝ ↦ Real.log (∑ k, x k)) P := by
    have hpres := map_sum_pi_gammaMeasure hα one_pos
    have hint : Integrable Real.log (P.map (fun x : ι → ℝ ↦ ∑ k, x k)) := by
      rw [hpres]
      exact integrable_log_gammaMeasure hsum_pos one_pos
    exact (integrable_map_measure Real.measurable_log.aestronglyMeasurable
      (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k).aemeasurable).mp hint
  have hae :
      (fun x : ι → ℝ ↦ Real.log (dirichletNormalize x j)) =ᵐ[P]
        fun x : ι → ℝ ↦ Real.log (x j) - Real.log (∑ k, x k) := by
    filter_upwards [ae_pos_pi_gammaMeasure α (fun _ ↦ 1),
      ae_pos_sum_pi_gammaMeasure α (fun _ ↦ 1)] with x hx hsum
    rw [dirichletNormalize_apply, Real.log_div (hx j).ne' hsum.ne']
  rw [integral_congr_ae hae, integral_sub hcoord_int htot_int]
  have hmeas_eval : AEMeasurable (fun x : ι → ℝ ↦ x j) P :=
    (measurable_pi_apply j).aemeasurable
  have h1 : ∫ x, Real.log (x j) ∂P = Real.digamma (α j) := by
    rw [← integral_map hmeas_eval Real.measurable_log.aestronglyMeasurable,
      (measurePreserving_eval (fun k ↦ gammaMeasure (α k) 1) j).map_eq,
      integral_log_gammaMeasure_one (hα j)]
  have h2 : ∫ x, Real.log (∑ k, x k) ∂P = Real.digamma (∑ k, α k) := by
    rw [← integral_map
      (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k).aemeasurable
      Real.measurable_log.aestronglyMeasurable,
      map_sum_pi_gammaMeasure hα one_pos,
      integral_log_gammaMeasure_one hsum_pos]
  rw [h1, h2]

/-- Random-variable formulation of the **Dirichlet log-moment identity**
(`main.tex`, Lemma 1). -/
theorem integral_log_eval_of_hasLaw_dirichletMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → EuclideanSpace ℝ ι}
    {α : ι → ℝ} (hα : ∀ k, 0 < α k) (hY : HasLaw Y (dirichletMeasure α) P) (j : ι) :
    ∫ ω, Real.log (Y ω j) ∂P = Real.digamma (α j) - Real.digamma (∑ k, α k) := by
  have hm : Measurable (fun y : EuclideanSpace ℝ ι ↦ Real.log (y j)) :=
    Real.measurable_log.comp (EuclideanSpace.proj j).continuous.measurable
  rw [← integral_log_eval_dirichletMeasure hα j, ← hY.map_eq,
    integral_map hY.aemeasurable hm.aestronglyMeasurable]

/-- For $Y \sim \mathrm{Dir}(\phi \mu)$ with $\phi > 0$ and $\mu \in \mathring{\Delta}^{J-1}$,
$\mathbb{E}[\log Y_j] = \psi(\phi \mu_j) - \psi(\phi)$
(`main.tex`, proof of Proposition 1). -/
theorem integral_log_eval_dirichletMeasure_smul {μ : EuclideanSpace ℝ ι}
    (hμ : μ ∈ openSimplex ι) {ϕ : ℝ} (hϕ : 0 < ϕ) (j : ι) :
    ∫ y, Real.log (y j) ∂dirichletMeasure (fun k ↦ ϕ * μ k) =
      Real.digamma (ϕ * μ j) - Real.digamma ϕ := by
  have hα : ∀ k, 0 < ϕ * μ k := fun k ↦ mul_pos hϕ (hμ.1 k)
  rw [integral_log_eval_dirichletMeasure hα j, ← Finset.mul_sum, hμ.2, mul_one]

/-- Under $\mathrm{Dir}(\phi \mu)$ with $\phi > 0$ and $\mu_k > 0$, each ALR coordinate
$\mathrm{alr}_{j^\star}(Y)_j$ is integrable. -/
theorem integrable_alr_eval_dirichletMeasure (jStar : ι) {μ : EuclideanSpace ℝ ι}
    (hμ : ∀ k, 0 < μ k) {ϕ : ℝ} (hϕ : 0 < ϕ) (j : NonRefIdx jStar) :
    Integrable (fun y : EuclideanSpace ℝ ι ↦ alr jStar y j)
      (dirichletMeasure (fun k ↦ ϕ * μ k)) := by
  have hα : ∀ k, 0 < ϕ * μ k := fun k ↦ mul_pos hϕ (hμ k)
  refine ((integrable_log_eval_dirichletMeasure hα j.1).sub
    (integrable_log_eval_dirichletMeasure hα jStar)).congr ?_
  filter_upwards [ae_pos_dirichletMeasure (a := fun k ↦ ϕ * μ k)] with y hy
  simp only [Pi.sub_apply]
  exact (alr_apply_of_pos jStar hy j).symm

/-- Under $\mathrm{Dir}(\phi \mu)$ with $\phi > 0$ and $\mu_k > 0$, the vector-valued ALR
transform $\mathrm{alr}_{j^\star}(Y)$ is Bochner integrable. -/
theorem integrable_alr_dirichletMeasure [DecidableEq ι] (jStar : ι) {μ : EuclideanSpace ℝ ι}
    (hμ : ∀ k, 0 < μ k) {ϕ : ℝ} (hϕ : 0 < ϕ) :
    Integrable (alr jStar) (dirichletMeasure (fun k ↦ ϕ * μ k)) := by
  have hdecomp :
      alr jStar =
        fun y : EuclideanSpace ℝ ι ↦
          ∑ j : NonRefIdx jStar,
            (alr jStar y j) • EuclideanSpace.single j (1 : ℝ) := by
    funext y
    ext j
    simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
  have hsum :
      ∀ s : Finset (NonRefIdx jStar),
        Integrable
          (fun y : EuclideanSpace ℝ ι ↦
            ∑ j ∈ s, (alr jStar y j) • EuclideanSpace.single j (1 : ℝ))
          (dirichletMeasure (fun k ↦ ϕ * μ k)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]
      exact ((integrable_alr_eval_dirichletMeasure jStar hμ hϕ j).smul_const _).add ih
  exact hdecomp ▸ hsum Finset.univ

/-- **Conditional ALR mean (componentwise form)**
(`main.tex`, Proposition 1).
With $Y_t \mid \mu_t, \phi_t \sim \mathrm{Dir}(\phi_t \mu_t)$ and reference $j^\star$,
$\mathbb{E}[\mathrm{alr}(Y_t) \mid \mu_t, \phi_t]_j = \psi(\phi_t \mu_{tj}) -
\psi(\phi_t \mu_{t j^\star}) = \mathbf{g}(\mu_t, \phi_t)_j$ for every $j \neq j^\star$. -/
theorem integral_alr_eval_dirichletMeasure (jStar : ι) {μ : EuclideanSpace ℝ ι}
    (hμ : ∀ k, 0 < μ k) {ϕ : ℝ} (hϕ : 0 < ϕ) (j : NonRefIdx jStar) :
    ∫ y, alr jStar y j ∂dirichletMeasure (fun k ↦ ϕ * μ k) =
      condALRMean jStar μ ϕ j := by
  have hα : ∀ k, 0 < ϕ * μ k := fun k ↦ mul_pos hϕ (hμ k)
  have hae :
      (fun y : EuclideanSpace ℝ ι ↦ alr jStar y j) =ᵐ[dirichletMeasure (fun k ↦ ϕ * μ k)]
        fun y : EuclideanSpace ℝ ι ↦ Real.log (y j.1) - Real.log (y jStar) := by
    filter_upwards [ae_pos_dirichletMeasure (a := fun k ↦ ϕ * μ k)] with y hy
    exact alr_apply_of_pos jStar hy j
  rw [integral_congr_ae hae,
    integral_sub (integrable_log_eval_dirichletMeasure hα j.1)
      (integrable_log_eval_dirichletMeasure hα jStar),
    integral_log_eval_dirichletMeasure hα j.1,
    integral_log_eval_dirichletMeasure hα jStar,
    condALRMean_apply]
  ring

/-- **Conditional ALR mean (vector Bochner-integral form)**
(`main.tex`, Proposition 1).
With $Y_t \mid \mu_t, \phi_t \sim \mathrm{Dir}(\phi_t \mu_t)$ and reference $j^\star$,
$\mathbb{E}[\mathrm{alr}(Y_t) \mid \mu_t, \phi_t] = \mathbf{g}(\mu_t, \phi_t)$. -/
theorem integral_alr_dirichletMeasure [DecidableEq ι] (jStar : ι) {μ : EuclideanSpace ℝ ι}
    (hμ : ∀ k, 0 < μ k) {ϕ : ℝ} (hϕ : 0 < ϕ) :
    ∫ y, alr jStar y ∂dirichletMeasure (fun k ↦ ϕ * μ k) =
      condALRMean jStar μ ϕ := by
  ext j
  let L : EuclideanSpace ℝ (NonRefIdx jStar) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) j).comp
      (EuclideanSpace.equiv (NonRefIdx jStar) ℝ).toContinuousLinearMap
  have hproj := L.integral_comp_comm (integrable_alr_dirichletMeasure jStar hμ hϕ)
  change L (∫ y, alr jStar y ∂dirichletMeasure (fun k ↦ ϕ * μ k)) = condALRMean jStar μ ϕ j
  rw [← hproj]
  exact integral_alr_eval_dirichletMeasure jStar hμ hϕ j

/-- Random-variable formulation of **Proposition 1**
(`main.tex`). -/
theorem integral_alr_of_hasLaw_dirichletMeasure [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → EuclideanSpace ℝ ι}
    (jStar : ι) {μ : EuclideanSpace ℝ ι} (hμ : ∀ k, 0 < μ k) {ϕ : ℝ} (hϕ : 0 < ϕ)
    (hY : HasLaw Y (dirichletMeasure (fun k ↦ ϕ * μ k)) P) :
    ∫ ω, alr jStar (Y ω) ∂P = condALRMean jStar μ ϕ := by
  rw [← integral_alr_dirichletMeasure jStar hμ hϕ, ← hY.map_eq,
    integral_map hY.aemeasurable (measurable_alr jStar).aestronglyMeasurable]

end DirichletMoments

end Papers.arxiv_2510_18903
