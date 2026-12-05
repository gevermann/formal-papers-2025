module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Magnanini, Giacomo Passuello, "A
   standard CLT for triangles in a class of ERGs", arXiv:2507.17484,
   https://arxiv.org/abs/2507.17484, DOI: https://doi.org/10.30757/ALEA.v23-07. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2507_17484.Defs

import PaperLib.Probability.CentralLimitTheorem.MgfConvergence
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Unconditional Erdős–Rényi Triangle Central Limit Theorem and Free-Energy Asymptotics

This module establishes the unconditional specialization of `arXiv:2507.17484v1` (*A standard CLT
for triangles in a class of ERGs*, by Elena Magnanini and Giacomo Passuello) along the Erdős–Rényi
slice $\alpha = 0$, $h \in \mathbb{R}$ (and $\beta_2 = \beta_3 = 0$, $\beta_1 \in \mathbb{R}$ in
the 3-parameter model), proved under standard Lean axioms without any external Yang–Lee or
free-energy analyticity assumption. At $\alpha = 0$, `modMeasure n 0 h` equals
`SimpleGraph.binomialRandom (Fin n)` with edge probability $p(h) = e^h / (1 + e^h) \in (0, 1)$.

## Main declarations

* `Papers.arxiv_2507_17484.erProb`, `Papers.arxiv_2507_17484.centeredEdge`: Erdős–Rényi edge
  probability $p(h) = e^h / (1 + e^h)$ and centered edge indicator $x_e(G) - p(h)$.
* `Papers.arxiv_2507_17484.integral_prod_graphAdjEquiv_modMeasure_zero`,
  `Papers.arxiv_2507_17484.integral_triangleCount_modMeasure_zero`,
  `Papers.arxiv_2507_17484.variance_triangleCount_modMeasure_zero`: product-expectation identity
  and exact finite-$n$ mean and variance of `triangleCount` under `modMeasure n 0 h`.
* `Papers.arxiv_2507_17484.tendsto_six_mul_deriv_modFreeEnergy_zero`,
  `Papers.arxiv_2507_17484.tendsto_six_mul_deriv_deriv_modFreeEnergy_zero`,
  `Papers.arxiv_2507_17484.not_tendsto_six_div_sq_mul_deriv_modFreeEnergy_zero`,
  `Papers.arxiv_2507_17484.not_tendsto_six_div_sq_mul_deriv_deriv_modFreeEnergy_zero`:
  unconditional free-energy derivative limits and disproof of the extra $1/n^2$ factor.
* `Papers.arxiv_2507_17484.erLinearTriangleProj`, `Papers.arxiv_2507_17484.erTriangleRem`,
  `Papers.arxiv_2507_17484.normLinearTriangleStat`,
  `Papers.arxiv_2507_17484.normRemTriangleStat`: Hoeffding decomposition of centered and
  normalized triangle statistics, with closed-form linear MGF and pairwise remainder orthogonality.
* `Papers.arxiv_2507_17484.tendstoInDistribution_normTriangleStat_zero`,
  `Papers.arxiv_2507_17484.tendstoInDistribution_normFloorTriangleStat_zero`,
  `Papers.arxiv_2507_17484.tendstoInDistribution_normTriangleStat3p_zero_zero`,
  `Papers.arxiv_2507_17484.not_tendstoInDistribution_normTriangleStat3p_zero_claimed`:
  unconditional central limit theorems with variance $3 p^5 (1 - p)$ and disproof of the
  3-parameter variance prefactor $18 u^{*2} \partial_{\beta_2} u^*$.

## Source correspondence

* `\label{thm_CLT}` at $\alpha = 0$, $h \in \mathbb{R}$ —
  `tendstoInDistribution_normTriangleStat_zero`, `tendstoInDistribution_normFloorTriangleStat_zero`.
* `\label{thm_CLT3p}` at $\beta_2 = \beta_3 = 0$, $\beta_1 \in \mathbb{R}$ (repaired variance
  $\frac{1}{2} u^{*2} \partial_{\beta_2} u^* = 3 p(2\beta_1)^5 (1 - p(2\beta_1))$) —
  `tendstoInDistribution_normTriangleStat3p_zero_zero`.
* `\label{lim_secd}`, `\label{derivc}` at $\alpha = 0$, $h \in \mathbb{R}$ —
  `tendsto_six_mul_deriv_modFreeEnergy_zero`, `tendsto_six_mul_deriv_deriv_modFreeEnergy_zero`,
  `tendsto_deriv_scaledCGF_zero_zero`, `tendsto_deriv_deriv_scaledCGF_zero_zero`.

## Formalization Notes

* In Section 4, Corollary 4.4 (`\label{lim_secd}`, line 519 of `arXiv:2507.17484v1`) and Remark 4.6
  (line 543), the displayed limits carry a duplicate factor $1/n^2$ in front of
  $\partial_\alpha \hat{f}_{n;\alpha,h}$ and $\partial_{\alpha\alpha} \hat{f}_{n;\alpha,h}$. At
  $(\alpha, h) = (0, 0)$, $(6/n^2) \partial_\alpha \hat{f}_{n;0,0}$ and
  $(6/n^2) \partial_{\alpha\alpha} \hat{f}_{n;0,0}$ converge to $0$ rather than $1/8$ and $3/64$
  (`not_tendsto_six_div_sq_mul_deriv_modFreeEnergy_zero`,
  `not_tendsto_six_div_sq_mul_deriv_deriv_modFreeEnergy_zero`).
* In Section 3, Theorem 3.2 (`\label{thm_CLT3p}`, line 395 of `arXiv:2507.17484v1`), the limiting
  variance is written as $18 u^{*2} \partial_{\beta_2} u^*$ rather than
  $\frac{1}{2} u^{*2} \partial_{\beta_2} u^*$ (as
  $\partial_{\beta_2} u^* = 6 \partial_\alpha u^*$ for $\beta_2 = \alpha / 6$). At
  $(\beta_1, \beta_2, \beta_3) = (0, 0, 0)$, the claimed variance is $27/16$ while
  `normTriangleStat3p` converges to $\mathcal{N}(0, 3/64)$ for every finite $H_3$
  (`not_tendstoInDistribution_normTriangleStat3p_zero_claimed`,
  `not_tendstoInDistribution_normTriangleStat3p_complete_fin_four`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2507_17484

/-! ### Section 1: Product-measure moment identities and exact finite-$n$ triangle variance -/

section ErdosRenyiMoments

/-- Edge probability $p(h) = e^h / (1 + e^h)$ of the Erdős–Rényi model at $\alpha = 0$. -/
noncomputable def erProb (h : ℝ) : ℝ := Real.exp h / (1 + Real.exp h)
theorem erProb_def (h : ℝ) : erProb h = Real.exp h / (1 + Real.exp h) := by rfl

theorem erProb_pos (h : ℝ) : 0 < erProb h := by rw [erProb_def]; positivity

theorem erProb_lt_one (h : ℝ) : erProb h < 1 := by
  rw [erProb_def, div_lt_one (by positivity)]; linarith

theorem one_sub_erProb (h : ℝ) : 1 - erProb h = 1 / (1 + Real.exp h) := by
  rw [erProb_def]; have hpos : 1 + Real.exp h ≠ 0 := by positivity
  field_simp; ring

theorem one_sub_erProb_pos (h : ℝ) : 0 < 1 - erProb h := sub_pos.2 (erProb_lt_one h)

theorem erProb_mem_unitInterval (h : ℝ) : erProb h ∈ I := exp_div_one_add_exp_mem_unitInterval h

@[simp, grind =]
theorem erProb_zero : erProb 0 = 1 / 2 := by rw [erProb_def, Real.exp_zero]; norm_num

/-- Positivity of the asymptotic Gaussian variance $3 p(h)^5 (1 - p(h))$ at $\alpha = 0$. -/
theorem erAsympVar_pos (h : ℝ) : 0 < 3 * erProb h ^ 5 * (1 - erProb h) :=
  mul_pos (mul_pos (by positivity) (pow_pos (erProb_pos h) 5)) (one_sub_erProb_pos h)

/-- Nonnegativity of $3 p(h)^5 (1 - p(h))$ for constructing `ℝ≥0` Gaussian variance parameters. -/
theorem erAsympVar_nonneg (h : ℝ) : 0 ≤ 3 * erProb h ^ 5 * (1 - erProb h) :=
  (erAsympVar_pos h).le

/-- Specialization of `modMeasure n 0 h` to `SimpleGraph.binomialRandom` with parameter
`erProb h`. -/
theorem modMeasure_zero_eq_binomialRandom_erProb (n : ℕ) (h : ℝ) :
    modMeasure n 0 h = SimpleGraph.binomialRandom (Fin n) ⟨erProb h, erProb_mem_unitInterval h⟩ :=
  modMeasure_zero_eq_binomialRandom n h

private noncomputable def edgeBernWeight (h : ℝ) (b : Fin 2) : ℝ :=
  Real.exp (h * ((b : ℕ) : ℝ)) / (1 + Real.exp h)

private theorem edgeBernWeight_zero (h : ℝ) : edgeBernWeight h 0 = 1 - erProb h := by
  simp [edgeBernWeight, one_sub_erProb]

private theorem edgeBernWeight_one (h : ℝ) : edgeBernWeight h 1 = erProb h := by
  simp [edgeBernWeight, erProb_def]

private theorem modDensity_zero_eq_prod (n : ℕ) (h : ℝ) (G : SimpleGraph (Fin n)) :
    modDensity n 0 h G = ∏ e : completeEdgeType n, edgeBernWeight h (graphAdjEquiv n G e) := by
  rw [modDensity_def, modHamiltonian_def, modPartitionFun_zero, zero_mul, zero_add,
    ← sum_adjConfig_eq_edgeCount G, Finset.mul_sum, Real.exp_sum]
  have hden : (1 + Real.exp h) ^ n.choose 2 = ∏ _e : completeEdgeType n, (1 + Real.exp h) := by
    rw [Finset.prod_const, Finset.card_univ, card_completeEdgeType]
  rw [hden, ← Finset.prod_div_distrib]; rfl

/-- Master product-expectation identity under `modMeasure n 0 h`: independent edge indicators
$x_e(G) \in \{0, 1\}$ factorize expectations over any subset $S \subseteq \mathcal{E}_n$ into
products of $\mathrm{Bernoulli}(p(h))$ single-edge expectations. -/
theorem integral_prod_graphAdjEquiv_modMeasure_zero (n : ℕ) (h : ℝ)
    (S : Finset (completeEdgeType n)) (f : completeEdgeType n → Fin 2 → ℝ) :
    ∫ G, (∏ e ∈ S, f e (graphAdjEquiv n G e)) ∂modMeasure n 0 h =
      ∏ e ∈ S, ((1 - erProb h) * f e 0 + erProb h * f e 1) := by
  rw [integral_modMeasure]
  have hterm (G : SimpleGraph (Fin n)) : modDensity n 0 h G *
      (∏ e ∈ S, f e (graphAdjEquiv n G e)) = ∏ e : completeEdgeType n,
        (edgeBernWeight h (graphAdjEquiv n G e) *
          if e ∈ S then f e (graphAdjEquiv n G e) else 1) := by
    rw [modDensity_zero_eq_prod, Finset.prod_mul_distrib]
    congr 1; symm; rw [Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [hterm]
  rw [Equiv.sum_comp (graphAdjEquiv n) (fun x : AdjConfig n ↦
    ∏ e : completeEdgeType n, (edgeBernWeight h (x e) * if e ∈ S then f e (x e) else 1)),
    ← Fintype.prod_sum (fun (e : completeEdgeType n) (b : Fin 2) ↦
      edgeBernWeight h b * if e ∈ S then f e b else 1)]
  have hfac (e : completeEdgeType n) :
      (∑ b : Fin 2, edgeBernWeight h b * if e ∈ S then f e b else 1) =
        if e ∈ S then (1 - erProb h) * f e 0 + erProb h * f e 1 else 1 := by
    rw [Fin.sum_univ_two, edgeBernWeight_zero, edgeBernWeight_one]; split_ifs <;> ring
  simp_rw [hfac]; rw [Finset.prod_ite_mem, Finset.univ_inter]

/-- Expectation of a monomial $\prod_{e \in S} x_e(G)$ of raw edge indicators under
`modMeasure n 0 h`. -/
theorem integral_prod_edge_modMeasure_zero (n : ℕ) (h : ℝ) (S : Finset (completeEdgeType n)) :
    ∫ G, (∏ e ∈ S, ((graphAdjEquiv n G e : ℕ) : ℝ)) ∂modMeasure n 0 h = erProb h ^ #S := by
  simpa using integral_prod_graphAdjEquiv_modMeasure_zero n h S (fun _ b ↦ ((b : ℕ) : ℝ))

/-- For any triangle $\tau \in \mathcal{T}_n$, the probability that all three edges of $\tau$ are
present under `modMeasure n 0 h` is $p(h)^3$. -/
theorem integral_prod_triangle_modMeasure_zero {n : ℕ} (h : ℝ) {τ : Finset (completeEdgeType n)}
    (hτ : τ ∈ triangleEdgeSet n) :
    ∫ G, (∏ e ∈ τ, ((graphAdjEquiv n G e : ℕ) : ℝ)) ∂modMeasure n 0 h = erProb h ^ 3 := by
  rw [integral_prod_edge_modMeasure_zero, card_of_mem_triangleEdgeSet hτ]

/-- Exact finite-$n$ expectation $\hat{\mathbb{E}}_{n;0,h}[T_n] = \binom{n}{3} p(h)^3$. -/
theorem integral_triangleCount_modMeasure_zero (n : ℕ) (h : ℝ) :
    ∫ G, (triangleCount G : ℝ) ∂modMeasure n 0 h = (n.choose 3 : ℝ) * erProb h ^ 3 := by
  have hfun : (fun G : SimpleGraph (Fin n) ↦ (triangleCount G : ℝ)) =
      fun G ↦ ∑ τ ∈ triangleEdgeSet n, ∏ e ∈ τ, ((graphAdjEquiv n G e : ℕ) : ℝ) :=
    funext fun G ↦ (sum_prod_triangleEdgeSet_eq_triangleCount G).symm
  rw [hfun, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite),
    Finset.sum_congr rfl (fun τ hτ ↦ integral_prod_triangle_modMeasure_zero h hτ),
    Finset.sum_const, card_triangleEdgeSet, nsmul_eq_mul]

/-- Centered edge indicator $y_e(G) = x_e(G) - p(h)$ under the Erdős–Rényi specialization. -/
noncomputable def centeredEdge (n : ℕ) (h : ℝ) (G : SimpleGraph (Fin n))
    (e : completeEdgeType n) : ℝ :=
  ((graphAdjEquiv n G e : ℕ) : ℝ) - erProb h
theorem centeredEdge_def (n : ℕ) (h : ℝ) (G : SimpleGraph (Fin n)) (e : completeEdgeType n) :
    centeredEdge n h G e = ((graphAdjEquiv n G e : ℕ) : ℝ) - erProb h := by rfl

/-- Every centered edge indicator satisfies $|y_e(G)| \le 1$. -/
theorem abs_centeredEdge_le_one (n : ℕ) (h : ℝ) (G : SimpleGraph (Fin n))
    (e : completeEdgeType n) : |centeredEdge n h G e| ≤ 1 := by
  rw [centeredEdge_def]
  have hp0 := (erProb_pos h).le; have hp1 := (erProb_lt_one h).le
  rcases Fin.eq_zero_or_eq_succ (graphAdjEquiv n G e) with h0 | ⟨j, hj⟩
  · rw [h0]; simp only [Fin.val_zero, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg hp0]
    exact hp1
  · rw [hj, Subsingleton.elim j 0]; simp only [Fin.succ_zero_eq_one, Fin.val_one, Nat.cast_one]
    rw [abs_of_nonneg (by linarith)]; linarith

/-- Any nonempty product of distinct centered edge indicators has mean $0$ under
`modMeasure n 0 h`. -/
theorem integral_prod_centeredEdge_of_nonempty {n : ℕ} (h : ℝ) {S : Finset (completeEdgeType n)}
    (hS : S.Nonempty) :
    ∫ G, (∏ e ∈ S, centeredEdge n h G e) ∂modMeasure n 0 h = 0 := by
  have h1 := integral_prod_graphAdjEquiv_modMeasure_zero n h S
    (fun _ b ↦ ((b : ℕ) : ℝ) - erProb h)
  simp only [← centeredEdge_def] at h1; rw [h1]
  obtain ⟨e₀, he₀⟩ := hS
  exact Finset.prod_eq_zero he₀ (by simp; ring)

/-- Every centered edge indicator has mean $0$ under `modMeasure n 0 h`. -/
theorem integral_centeredEdge (n : ℕ) (h : ℝ) (e : completeEdgeType n) :
    ∫ G, centeredEdge n h G e ∂modMeasure n 0 h = 0 := by
  simpa using integral_prod_centeredEdge_of_nonempty h (Finset.singleton_nonempty e)

/-- Second moment $\hat{\mathbb{E}}_{n;0,h}[y_e^2] = p(h)(1 - p(h))$ of a centered edge
indicator. -/
theorem integral_sq_centeredEdge (n : ℕ) (h : ℝ) (e : completeEdgeType n) :
    ∫ G, (centeredEdge n h G e) ^ 2 ∂modMeasure n 0 h = erProb h * (1 - erProb h) := by
  have h1 := integral_prod_graphAdjEquiv_modMeasure_zero n h {e}
    (fun _ b ↦ (((b : ℕ) : ℝ) - erProb h) ^ 2)
  simp only [Finset.prod_singleton, ← centeredEdge_def, Fin.val_zero, Nat.cast_zero, Fin.val_one,
    Nat.cast_one] at h1
  rw [h1]; ring

/-- Variance $\mathrm{Var}_{n;0,h}(y_e) = p(h)(1 - p(h))$ of a centered edge indicator. -/
theorem variance_centeredEdge (n : ℕ) (h : ℝ) (e : completeEdgeType n) :
    ProbabilityTheory.variance (fun G ↦ centeredEdge n h G e) (modMeasure n 0 h) =
      erProb h * (1 - erProb h) := by
  rw [ProbabilityTheory.variance_eq_sub MemLp.of_discrete, integral_centeredEdge]
  simpa using integral_sq_centeredEdge n h e

/-- Pairwise Walsh orthogonality: for distinct edge subsets $A_1 \ne A_2$, the centered monomials
$\prod_{e \in A_1} y_e$ and $\prod_{e \in A_2} y_e$ are orthogonal in
$L^2(\hat{\mathbb{P}}_{n;0,h})$
because every edge in their nonempty symmetric difference appears linearly. -/
theorem integral_prod_centeredEdge_mul_eq_zero_of_ne {n : ℕ} (h : ℝ)
    {A₁ A₂ : Finset (completeEdgeType n)} (hne : A₁ ≠ A₂) :
    ∫ G, (∏ e ∈ A₁, centeredEdge n h G e) * (∏ e ∈ A₂, centeredEdge n h G e)
        ∂modMeasure n 0 h = 0 := by
  set K := A₁ ∩ A₂; set D := (A₁ \ A₂) ∪ (A₂ \ A₁)
  have hdisj_diff : Disjoint (A₁ \ A₂) (A₂ \ A₁) := by rw [Finset.disjoint_left]; simp; tauto
  have hdisj_KD : Disjoint K D := by rw [Finset.disjoint_left]; simp [K, D]; tauto
  have hD_nonempty : D.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hempty
    apply hne; apply Finset.Subset.antisymm <;> rw [← Finset.sdiff_eq_empty_iff_subset]
    · exact Finset.subset_empty.1 (hempty ▸ Finset.subset_union_left)
    · exact Finset.subset_empty.1 (hempty ▸ Finset.subset_union_right)
  have hprod (G : SimpleGraph (Fin n)) :
      (∏ e ∈ A₁, centeredEdge n h G e) * (∏ e ∈ A₂, centeredEdge n h G e) =
        ∏ e ∈ K ∪ D,
          (if e ∈ K then (centeredEdge n h G e) ^ 2 else centeredEdge n h G e) := by
    have hA1 : ∏ e ∈ A₁, centeredEdge n h G e =
        (∏ e ∈ A₁ \ A₂, centeredEdge n h G e) * (∏ e ∈ K, centeredEdge n h G e) := by
      have hp := (Finset.prod_sdiff (s₁ := K) (s₂ := A₁) Finset.inter_subset_left
        (f := fun e ↦ centeredEdge n h G e)).symm
      rwa [Finset.sdiff_inter_self_left] at hp
    have hA2 : ∏ e ∈ A₂, centeredEdge n h G e =
        (∏ e ∈ A₂ \ A₁, centeredEdge n h G e) * (∏ e ∈ K, centeredEdge n h G e) := by
      have hp := (Finset.prod_sdiff (s₁ := K) (s₂ := A₂) Finset.inter_subset_right
        (f := fun e ↦ centeredEdge n h G e)).symm
      have hs : A₂ \ K = A₂ \ A₁ := by ext x; simp [K]
      rwa [hs] at hp
    rw [hA1, hA2, show ((∏ e ∈ A₁ \ A₂, centeredEdge n h G e) * ∏ e ∈ K, centeredEdge n h G e) *
        ((∏ e ∈ A₂ \ A₁, centeredEdge n h G e) * ∏ e ∈ K, centeredEdge n h G e) =
        ((∏ e ∈ K, centeredEdge n h G e) * ∏ e ∈ K, centeredEdge n h G e) *
          ((∏ e ∈ A₁ \ A₂, centeredEdge n h G e) * ∏ e ∈ A₂ \ A₁, centeredEdge n h G e) by ring,
      ← Finset.prod_mul_distrib, ← Finset.prod_union hdisj_diff, Finset.prod_union hdisj_KD]
    simp_rw [← sq]
    congr 1
    · exact Finset.prod_congr rfl fun e he ↦ by simp [he]
    · exact Finset.prod_congr rfl fun e he ↦ by simp [Finset.disjoint_right.1 hdisj_KD he]
  simp_rw [hprod]
  let f : completeEdgeType n → Fin 2 → ℝ := fun e b ↦
    if e ∈ K then (((b : ℕ) : ℝ) - erProb h) ^ 2 else ((b : ℕ) : ℝ) - erProb h
  have hrew (G : SimpleGraph (Fin n)) :
      (∏ e ∈ K ∪ D, if e ∈ K then (centeredEdge n h G e) ^ 2 else centeredEdge n h G e) =
        ∏ e ∈ K ∪ D, f e (graphAdjEquiv n G e) :=
    Finset.prod_congr rfl fun e _ ↦ by simp [f, centeredEdge_def]
  simp_rw [hrew]
  rw [integral_prod_graphAdjEquiv_modMeasure_zero]
  obtain ⟨e₀, he₀⟩ := hD_nonempty
  refine Finset.prod_eq_zero (Finset.mem_union_right K he₀) ?_
  simp [f, Finset.disjoint_right.1 hdisj_KD he₀]; ring

/-! #### Combinatorics of pairs of triangles in `triangleEdgeSet n` -/

private def triEdges {n : ℕ} (s : Finset (Fin n)) : Finset (completeEdgeType n) :=
  Finset.univ.filter (fun e : completeEdgeType n ↦ ∀ v ∈ e.1, v ∈ s)

private theorem mem_triEdges {n : ℕ} {s : Finset (Fin n)} {e : completeEdgeType n} :
    e ∈ triEdges s ↔ ∀ v ∈ e.1, v ∈ s := by simp [triEdges]

private theorem triangleEdgeSet_eq_image_triEdges (n : ℕ) :
    triangleEdgeSet n = ((Finset.univ : Finset (Fin n)).powersetCard 3).image triEdges := by
  rw [triangleEdgeSet_def]; rfl

private theorem triEdges_inter {n : ℕ} (s₁ s₂ : Finset (Fin n)) :
    triEdges s₁ ∩ triEdges s₂ = triEdges (s₁ ∩ s₂) := by
  ext e; simp only [Finset.mem_inter, mem_triEdges]
  exact ⟨fun ⟨h1, h2⟩ v hv ↦ ⟨h1 v hv, h2 v hv⟩,
    fun h ↦ ⟨fun v hv ↦ (h v hv).1, fun v hv ↦ (h v hv).2⟩⟩

private theorem card_triEdges {n : ℕ} (s : Finset (Fin n)) :
    #(triEdges s) = (#s).choose 2 := by
  rw [← Finset.card_powersetCard 2 s]
  refine Finset.card_bij (fun e _ ↦ e.1.toFinset)
    (fun e he ↦ Finset.mem_powersetCard.2
      ⟨fun v hv ↦ (mem_triEdges.1 he) v (Sym2.mem_toFinset.1 hv),
        Sym2.card_toFinset_of_not_isDiag e.1 e.2⟩)
    (fun _ _ _ _ hto ↦ Subtype.ext
      (Sym2.ext fun v ↦ by rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset, hto])) fun t ht ↦ ?_
  rcases Finset.mem_powersetCard.1 ht with ⟨hts, ht2⟩
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 ht2
  have hnd : ¬(s(u, v) : Sym2 (Fin n)).IsDiag := by rw [Sym2.mk_isDiag_iff]; exact huv
  refine ⟨⟨s(u, v), hnd⟩, mem_triEdges.2 fun w hw ↦ ?_, by ext w; simp [Sym2.mem_toFinset]⟩
  rcases Sym2.mem_iff.1 hw with hw' | hw' <;> subst hw'
  · exact hts (Finset.mem_insert_self w {v})
  · exact hts (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))

private theorem injOn_triEdges (n : ℕ) :
    Set.InjOn (triEdges (n := n)) ((Finset.univ : Finset (Fin n)).powersetCard 3) := by
  intro s₁ hs₁ s₂ hs₂ h12; rw [Finset.mem_coe, Finset.mem_powersetCard] at hs₁ hs₂
  have hinter : #(triEdges (s₁ ∩ s₂)) = 3 := by
    rw [← triEdges_inter, h12, Finset.inter_self, card_triEdges, hs₂.2]; decide
  rw [card_triEdges] at hinter
  have hle : #(s₁ ∩ s₂) ≤ 3 := (Finset.card_le_card Finset.inter_subset_left).trans_eq hs₁.2
  have hc3 : #(s₁ ∩ s₂) = 3 := by
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · interval_cases #(s₁ ∩ s₂) <;> simp at hinter
    · exact heq
  exact (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm.trans
    (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega))

/-- Any two distinct triangles $\tau_1 \ne \tau_2$ in $\mathcal{T}_n$ share at most one edge. -/
theorem card_inter_le_one_of_mem_triangleEdgeSet_of_ne {n : ℕ}
    {τ₁ τ₂ : Finset (completeEdgeType n)} (hτ₁ : τ₁ ∈ triangleEdgeSet n)
    (hτ₂ : τ₂ ∈ triangleEdgeSet n) (hne : τ₁ ≠ τ₂) : #(τ₁ ∩ τ₂) ≤ 1 := by
  rw [triangleEdgeSet_eq_image_triEdges] at hτ₁ hτ₂
  obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.1 hτ₁; obtain ⟨s₂, hs₂, rfl⟩ := Finset.mem_image.1 hτ₂
  have hs_ne : s₁ ≠ s₂ := fun h ↦ hne (congrArg triEdges h)
  have hs₁3 := (Finset.mem_powersetCard.1 hs₁).2; have hs₂3 := (Finset.mem_powersetCard.1 hs₂).2
  have hle3 : #(s₁ ∩ s₂) ≤ 3 := (Finset.card_le_card Finset.inter_subset_left).trans_eq hs₁3
  have hne3 : #(s₁ ∩ s₂) ≠ 3 := fun hc3 ↦ hs_ne <|
    (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm.trans
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega))
  have hle2 : #(s₁ ∩ s₂) ≤ 2 := by omega
  rw [triEdges_inter, card_triEdges]; interval_cases #(s₁ ∩ s₂) <;> decide

private theorem prod_edge_mul_prod_edge {n : ℕ} (G : SimpleGraph (Fin n))
    (S₁ S₂ : Finset (completeEdgeType n)) :
    (∏ e ∈ S₁, ((graphAdjEquiv n G e : ℕ) : ℝ)) * (∏ e ∈ S₂, ((graphAdjEquiv n G e : ℕ) : ℝ)) =
      ∏ e ∈ S₁ ∪ S₂, ((graphAdjEquiv n G e : ℕ) : ℝ) := by
  have hidem (e : completeEdgeType n) :
      ((graphAdjEquiv n G e : ℕ) : ℝ) * ((graphAdjEquiv n G e : ℕ) : ℝ) =
        ((graphAdjEquiv n G e : ℕ) : ℝ) := by
    rcases Fin.eq_zero_or_eq_succ (graphAdjEquiv n G e) with h0 | ⟨j, hj⟩
    · simp [h0]
    · rw [hj, Subsingleton.elim j 0]; norm_num
  have hsplit : ∏ e ∈ S₁ ∪ S₂, ((graphAdjEquiv n G e : ℕ) : ℝ) =
      (∏ e ∈ (S₁ ∪ S₂) \ (S₁ ∩ S₂), ((graphAdjEquiv n G e : ℕ) : ℝ)) *
        (∏ e ∈ S₁ ∩ S₂, ((graphAdjEquiv n G e : ℕ) : ℝ)) :=
    (Finset.prod_sdiff Finset.inter_subset_union).symm
  rw [← Finset.prod_union_inter, hsplit, mul_assoc, ← Finset.prod_mul_distrib]; simp_rw [hidem]

private theorem insert_inter_insert_of_ne {α : Type*} [DecidableEq α] {a : Finset α} {u v : α}
    (hvu : v ≠ u) : insert u a ∩ insert v a = a := by
  ext x; simp only [Finset.mem_inter, Finset.mem_insert]
  refine ⟨?_, fun hx ↦ ⟨Or.inr hx, Or.inr hx⟩⟩
  rintro ⟨rfl | hx, hux | hx'⟩
  · exact (hvu hux.symm).elim
  · exact hx'
  · exact hx
  · exact hx

private theorem eq_of_insert_eq_insert_of_notMem {α : Type*} [DecidableEq α] {a : Finset α}
    {u₁ u₂ : α} (hu₁ : u₁ ∉ a) (heq : insert u₁ a = insert u₂ a) : u₁ = u₂ := by
  rcases Finset.mem_insert.1 (heq ▸ Finset.mem_insert_self u₁ a) with rfl | hmem
  · rfl
  · exact (hu₁ hmem).elim

private theorem card_pairs_inter_eq_three (n : ℕ) :
    #{p ∈ ((Finset.univ : Finset (Fin n)).powersetCard 3) ×ˢ
        ((Finset.univ : Finset (Fin n)).powersetCard 3) | #(p.1 ∩ p.2) = 3} = n.choose 3 := by
  let P₃ := (Finset.univ : Finset (Fin n)).powersetCard 3
  have hfilter : {p ∈ P₃ ×ˢ P₃ | #(p.1 ∩ p.2) = 3} = P₃.image (fun s ↦ (s, s)) := by
    ext ⟨s₁, s₂⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
    refine ⟨fun ⟨⟨hs₁, hs₂⟩, hc⟩ ↦ ?_, fun ⟨s, hs, h1, h2⟩ ↦
      ⟨⟨h1 ▸ hs, h2 ▸ hs⟩, by rw [← h1, ← h2, Finset.inter_self, (Finset.mem_powersetCard.1 hs).2]⟩⟩
    have h1 := (Finset.mem_powersetCard.1 hs₁).2; have h2 := (Finset.mem_powersetCard.1 hs₂).2
    exact ⟨s₁, hs₁, rfl,
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm.trans
        (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega))⟩
  change #{p ∈ P₃ ×ˢ P₃ | #(p.1 ∩ p.2) = 3} = n.choose 3
  rw [hfilter, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private theorem card_pairs_inter_eq_two (n : ℕ) :
    #{p ∈ ((Finset.univ : Finset (Fin n)).powersetCard 3) ×ˢ
        ((Finset.univ : Finset (Fin n)).powersetCard 3) | #(p.1 ∩ p.2) = 2} =
      n.choose 2 * (n - 2) * (n - 3) := by
  let P₃ := (Finset.univ : Finset (Fin n)).powersetCard 3
  let P₂ := (Finset.univ : Finset (Fin n)).powersetCard 2
  let idx := P₂.sigma fun a ↦ (Finset.univ \ a).sigma fun u ↦ (Finset.univ \ a).erase u
  have hcard_idx : #idx = n.choose 2 * (n - 2) * (n - 3) := by
    rw [Finset.card_sigma]
    have hinner (a : Finset (Fin n)) (ha : a ∈ P₂) :
        #((Finset.univ \ a).sigma fun u ↦ (Finset.univ \ a).erase u) = (n - 2) * (n - 3) := by
      have ha2 := (Finset.mem_powersetCard.1 ha).2
      have hsdiff : #(Finset.univ \ a) = n - 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ a), Finset.card_univ,
          Fintype.card_fin, ha2]
      rw [Finset.card_sigma, Finset.sum_const_nat (m := n - 3) fun u hu ↦ by
        rw [Finset.card_erase_of_mem hu, hsdiff]; omega, hsdiff]
    rw [Finset.sum_const_nat hinner, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, mul_assoc]
  change #{p ∈ P₃ ×ˢ P₃ | #(p.1 ∩ p.2) = 2} = n.choose 2 * (n - 2) * (n - 3)
  rw [← hcard_idx]; symm
  refine Finset.card_bij (fun q _ ↦ (insert q.2.1 q.1, insert q.2.2 q.1)) ?_ ?_ ?_
  · rintro ⟨a, u, v⟩ hq
    simp only [idx, Finset.mem_sigma, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_erase] at hq
    rcases hq with ⟨ha, hu, hvu, hv⟩; have ha2 := (Finset.mem_powersetCard.1 ha).2
    simp only [Finset.mem_filter, Finset.mem_product, P₃, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    exact ⟨⟨by rw [Finset.card_insert_of_notMem hu, ha2],
      by rw [Finset.card_insert_of_notMem hv, ha2]⟩, by rw [insert_inter_insert_of_ne hvu, ha2]⟩
  · rintro ⟨a₁, u₁, v₁⟩ hq₁ ⟨a₂, u₂, v₂⟩ hq₂ heq
    simp only [idx, Finset.mem_sigma, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_erase] at hq₁ hq₂
    rcases hq₁ with ⟨_, hu₁, hvu₁, hv₁⟩; rcases hq₂ with ⟨_, _, hvu₂, _⟩
    injection heq with h1 h2
    have ha_eq : a₁ = a₂ := by
      rw [← insert_inter_insert_of_ne (a := a₁) hvu₁, ← insert_inter_insert_of_ne (a := a₂) hvu₂,
        h1, h2]
    subst ha_eq
    have hu_eq := eq_of_insert_eq_insert_of_notMem hu₁ h1
    have hv_eq := eq_of_insert_eq_insert_of_notMem hv₁ h2
    subst hu_eq hv_eq; rfl
  · rintro ⟨s₁, s₂⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, P₃, Finset.mem_powersetCard,
      Finset.subset_univ, true_and] at hp
    rcases hp with ⟨⟨hs₁3, hs₂3⟩, hint2⟩; set a := s₁ ∩ s₂
    have hc1 : #(s₁ \ a) = 1 := by
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, hs₁3, hint2]
    have hc2 : #(s₂ \ a) = 1 := by
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hs₂3, hint2]
    obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hc1; obtain ⟨v, hv⟩ := Finset.card_eq_one.1 hc2
    have hu_mem : u ∈ s₁ \ a := hu ▸ Finset.mem_singleton_self u
    have hv_mem : v ∈ s₂ \ a := hv ▸ Finset.mem_singleton_self v
    rw [Finset.mem_sdiff] at hu_mem hv_mem
    have hvu : v ≠ u := fun h ↦ hu_mem.2 (Finset.mem_inter.2 ⟨hu_mem.1, h ▸ hv_mem.1⟩)
    have hs₁_eq : insert u a = s₁ := by
      rw [← Finset.singleton_union, ← hu, Finset.sdiff_union_of_subset Finset.inter_subset_left]
    have hs₂_eq : insert v a = s₂ := by
      rw [← Finset.singleton_union, ← hv, Finset.sdiff_union_of_subset Finset.inter_subset_right]
    refine ⟨⟨a, u, v⟩, ?_, Prod.ext hs₁_eq hs₂_eq⟩
    simp only [idx, P₂, Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase]
    exact ⟨hint2, hu_mem.2, hvu, hv_mem.2⟩

/-- Exact finite-$n$ variance of `triangleCount` under `modMeasure n 0 h`:
$\mathrm{Var}_{n;0,h}(T_n) = \binom{n}{3}(p^3 - p^6) + \binom{n}{2}(n-2)(n-3)(p^5 - p^6)$. -/
theorem variance_triangleCount_modMeasure_zero (n : ℕ) (h : ℝ) :
    ProbabilityTheory.variance (fun G ↦ (triangleCount G : ℝ)) (modMeasure n 0 h) =
      (n.choose 3 : ℝ) * (erProb h ^ 3 - erProb h ^ 6) +
        (n.choose 2 : ℝ) * ((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ) *
          (erProb h ^ 5 - erProb h ^ 6) := by
  set p := erProb h
  rw [ProbabilityTheory.variance_eq_sub MemLp.of_discrete, integral_triangleCount_modMeasure_zero]
  have hsq : (fun G : SimpleGraph (Fin n) ↦ (triangleCount G : ℝ)) ^ 2 =
      fun G ↦ ∑ τ₁ ∈ triangleEdgeSet n, ∑ τ₂ ∈ triangleEdgeSet n,
        ∏ e ∈ τ₁ ∪ τ₂, ((graphAdjEquiv n G e : ℕ) : ℝ) := by
    ext G; simp only [Pi.pow_apply, sq, ← sum_prod_triangleEdgeSet_eq_triangleCount G,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ₂ _ ↦ prod_edge_mul_prod_edge G τ₁ τ₂
  rw [hsq, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  have hrow (τ₁ : Finset (completeEdgeType n)) (_ : τ₁ ∈ triangleEdgeSet n) :
      (∫ G, (∑ τ₂ ∈ triangleEdgeSet n, ∏ e ∈ τ₁ ∪ τ₂, ((graphAdjEquiv n G e : ℕ) : ℝ))
          ∂modMeasure n 0 h) = ∑ τ₂ ∈ triangleEdgeSet n, p ^ #(τ₁ ∪ τ₂) := by
    rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
    exact Finset.sum_congr rfl fun τ₂ _ ↦ integral_prod_edge_modMeasure_zero n h (τ₁ ∪ τ₂)
  rw [Finset.sum_congr rfl hrow]
  have hmean_sq : ((n.choose 3 : ℝ) * p ^ 3) ^ 2 =
      ∑ _τ₁ ∈ triangleEdgeSet n, ∑ _τ₂ ∈ triangleEdgeSet n, p ^ 6 := by
    simp only [Finset.sum_const, card_triangleEdgeSet, nsmul_eq_mul]; ring
  rw [hmean_sq, ← Finset.sum_sub_distrib]; simp_rw [← Finset.sum_sub_distrib]
  let P₃ := (Finset.univ : Finset (Fin n)).powersetCard 3
  rw [triangleEdgeSet_eq_image_triEdges, Finset.sum_image (injOn_triEdges n)]
  simp_rw [Finset.sum_image (injOn_triEdges n), ← Finset.sum_product']
  have hval : ∀ q ∈ P₃ ×ˢ P₃,
      p ^ #(triEdges q.1 ∪ triEdges q.2) - p ^ 6 =
        (if #(q.1 ∩ q.2) = 3 then p ^ 3 - p ^ 6 else 0) +
          (if #(q.1 ∩ q.2) = 2 then p ^ 5 - p ^ 6 else 0) := by
    rintro ⟨s₁, s₂⟩ hq; rcases Finset.mem_product.1 hq with ⟨hs₁, hs₂⟩
    have hs₁3 := (Finset.mem_powersetCard.1 hs₁).2; have hs₂3 := (Finset.mem_powersetCard.1 hs₂).2
    have hu : #(triEdges s₁ ∪ triEdges s₂) = 6 - (#(s₁ ∩ s₂)).choose 2 := by
      have hcard := Finset.card_union_add_card_inter (triEdges s₁) (triEdges s₂)
      rw [card_triEdges, card_triEdges, hs₁3, hs₂3, triEdges_inter, card_triEdges] at hcard
      have : (3 : ℕ).choose 2 = 3 := by decide
      omega
    have hle3 : #(s₁ ∩ s₂) ≤ 3 := (Finset.card_le_card Finset.inter_subset_left).trans_eq hs₁3
    rw [hu]; interval_cases #(s₁ ∩ s₂) <;> norm_num
  rw [Finset.sum_congr rfl hval, Finset.sum_add_distrib]
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [card_pairs_inter_eq_three n, card_pairs_inter_eq_two n]; push_cast; ring

end ErdosRenyiMoments

/-! ### Section 2: Unconditional free-energy derivative limits and double-normalization disproof -/

section FreeEnergyAsymptotics

private theorem six_mul_choose_three (n : ℕ) : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  have hd := (Nat.descFactorial_eq_factorial_mul_choose n 3).symm
  rw [show (3 : ℕ).factorial = 6 by decide] at hd
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one] at hd
  exact hd.trans (by ac_rfl)

private theorem two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  have hd := (Nat.descFactorial_eq_factorial_mul_choose n 2).symm
  rw [show (2 : ℕ).factorial = 2 by decide] at hd
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one] at hd
  exact hd.trans (mul_comm _ _)

private theorem tendsto_const_div_natCast (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c / (n : ℝ)) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using
    tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) _ _))

private theorem tendsto_one_sub_const_div_natCast (c : ℝ) :
    Tendsto (fun n : ℕ ↦ 1 - c / (n : ℝ)) atTop (𝓝 1) := by
  simpa using tendsto_const_nhds.sub (tendsto_const_div_natCast c)

private theorem tendsto_inv_natCast_sq :
    Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0)] using (tendsto_const_div_natCast 1).pow 2
  exact h1.congr fun n ↦ one_div_pow (n : ℝ) 2

private theorem tendsto_six_mul_choose_three_div_cube :
    Tendsto (fun n : ℕ ↦ 6 * (n.choose 3 : ℝ) / (n : ℝ) ^ 3) atTop (𝓝 1) := by
  have hlim : Tendsto (fun n : ℕ ↦ (1 - 1 / (n : ℝ)) * (1 - 2 / (n : ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_one_sub_const_div_natCast 1).mul (tendsto_one_sub_const_div_natCast 2)
  refine hlim.congr' ((eventually_ge_atTop 2).mono fun n hn ↦ ?_)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h6 : 6 * (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    have hc : ((6 * n.choose 3 : ℕ) : ℝ) = ((n * (n - 1) * (n - 2) : ℕ) : ℝ) :=
      congrArg Nat.cast (six_mul_choose_three n)
    push_cast at hc; rw [Nat.cast_sub (by omega), Nat.cast_sub hn] at hc; push_cast at hc; exact hc
  dsimp only; rw [h6]; field_simp [hn0]

private theorem tendsto_six_mul_choose_three_div_pow_four :
    Tendsto (fun n : ℕ ↦ 6 * (n.choose 3 : ℝ) / (n : ℝ) ^ 4) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ (6 * (n.choose 3 : ℝ) / (n : ℝ) ^ 3) * (1 / (n : ℝ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_six_mul_choose_three_div_cube.mul (tendsto_const_div_natCast 1)
  exact hlim.congr fun n ↦ by ring

private theorem tendsto_six_mul_pair_count_div_pow_four :
    Tendsto (fun n : ℕ ↦
      6 * (n.choose 2 : ℝ) * ((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ) / (n : ℝ) ^ 4)
      atTop (𝓝 3) := by
  have hlim : Tendsto (fun n : ℕ ↦
      3 * (1 - 1 / (n : ℝ)) * (1 - 2 / (n : ℝ)) * (1 - 3 / (n : ℝ))) atTop (𝓝 3) := by
    simpa using ((tendsto_const_nhds.mul (tendsto_one_sub_const_div_natCast 1)).mul
      (tendsto_one_sub_const_div_natCast 2)).mul (tendsto_one_sub_const_div_natCast 3)
  refine hlim.congr' ((eventually_ge_atTop 3).mono fun n hn ↦ ?_)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h2 : 2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have hc : ((2 * n.choose 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) :=
      congrArg Nat.cast (two_mul_choose_two n)
    push_cast at hc; rw [Nat.cast_sub (by omega)] at hc; push_cast at hc; exact hc
  have h6 : 6 * (n.choose 2 : ℝ) = 3 * ((n : ℝ) * ((n : ℝ) - 1)) := by linarith
  dsimp only; rw [h6, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub hn]; push_cast; field_simp [hn0]

/-- Unconditional asymptotic variance limit
$\lim_{n \to \infty} 6 \mathrm{Var}_{n;0,h}(T_n) / n^4 = 3 p(h)^5 (1 - p(h))$. -/
theorem tendsto_six_mul_variance_triangleCount_div_pow_four (h : ℝ) :
    Tendsto (fun n : ℕ ↦
      6 * ProbabilityTheory.variance (fun G ↦ (triangleCount G : ℝ)) (modMeasure n 0 h) /
        (n : ℝ) ^ 4) atTop (𝓝 (3 * erProb h ^ 5 * (1 - erProb h))) := by
  set p := erProb h
  have hsum := (tendsto_six_mul_choose_three_div_pow_four.mul_const (p ^ 3 - p ^ 6)).add
    (tendsto_six_mul_pair_count_div_pow_four.mul_const (p ^ 5 - p ^ 6))
  rw [show 0 * (p ^ 3 - p ^ 6) + 3 * (p ^ 5 - p ^ 6) = 3 * p ^ 5 * (1 - p) by ring] at hsum
  exact hsum.congr fun n ↦ by rw [variance_triangleCount_modMeasure_zero]; ring

/-- Unconditional limit $\lim_{n \to \infty} 6 \partial_\alpha \hat{f}_{n;0,h} = p(h)^3$ for every
$h \in \mathbb{R}$. -/
theorem tendsto_six_mul_deriv_modFreeEnergy_zero (h : ℝ) :
    Tendsto (fun n : ℕ ↦ 6 * deriv (fun a ↦ modFreeEnergy n a h) 0) atTop (𝓝 (erProb h ^ 3)) := by
  have hmain := tendsto_six_mul_choose_three_div_cube.mul_const (erProb h ^ 3)
  rw [one_mul] at hmain
  have herr : Tendsto (fun n : ℕ ↦
      6 * (∫ G, fractTriangleRV n G ∂modMeasure n 0 h) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    have h6sq : Tendsto (fun n : ℕ ↦ 6 * (1 / (n : ℝ) ^ 2)) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_inv_natCast_sq.const_mul 6
    refine squeeze_zero
      (fun n ↦ div_nonneg (mul_nonneg (by positivity)
        (integral_nonneg fun G ↦ fractTriangleRV_nonneg n G)) (sq_nonneg _))
      (fun n ↦ ?_) h6sq
    have hint_le : ∫ G, fractTriangleRV n G ∂modMeasure n 0 h ≤ 1 :=
      (integral_mono Integrable.of_finite (integrable_const 1)
        fun G ↦ (fractTriangleRV_lt_one n G).le).trans_eq (by simp)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hint_le (by positivity))
      (sq_nonneg _)).trans_eq (by ring)
  have hdiff : Tendsto (fun n : ℕ ↦ 6 * (n.choose 3 : ℝ) / (n : ℝ) ^ 3 * erProb h ^ 3 -
      6 * (∫ G, fractTriangleRV n G ∂modMeasure n 0 h) / (n : ℝ) ^ 2)
      atTop (𝓝 (erProb h ^ 3)) := by simpa only [sub_zero] using hmain.sub herr
  refine hdiff.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  dsimp only; rw [deriv_modFreeEnergy]
  have hfl : (fun G : SimpleGraph (Fin n) ↦ floorTriangleRV n G) =
      fun G ↦ (triangleCount G : ℝ) / (n : ℝ) - fractTriangleRV n G :=
    funext fun G ↦ eq_sub_of_add_eq (floorTriangleRV_add_fractTriangleRV n G)
  rw [hfl, integral_sub Integrable.of_finite Integrable.of_finite, integral_div,
    integral_triangleCount_modMeasure_zero]
  field_simp [hn0]

/-- Unconditional limit $\lim_{n \to \infty} c'_n(0) = p(h)^3$ of the scaled cumulant generating
function at $\alpha = 0$. -/
theorem tendsto_deriv_scaledCGF_zero_zero (h : ℝ) :
    Tendsto (fun n : ℕ ↦ deriv (scaledCGF n 0 h) 0) atTop (𝓝 (erProb h ^ 3)) := by
  simp_rw [deriv_scaledCGF_zero]; exact tendsto_six_mul_deriv_modFreeEnergy_zero h

private theorem abs_variance_floorTriangleRV_sub_le (n : ℕ) (α h : ℝ) :
    |ProbabilityTheory.variance (floorTriangleRV n) (modMeasure n α h) -
        ProbabilityTheory.variance (fun G ↦ (triangleCount G : ℝ) / (n : ℝ))
          (modMeasure n α h)| ≤
      2 * Real.sqrt (ProbabilityTheory.variance (fun G ↦ (triangleCount G : ℝ) / (n : ℝ))
        (modMeasure n α h)) + 1 := by
  set μ := modMeasure n α h
  let X : SimpleGraph (Fin n) → ℝ := fun G ↦ (triangleCount G : ℝ) / (n : ℝ)
  let Y : SimpleGraph (Fin n) → ℝ := floorTriangleRV n
  let F : SimpleGraph (Fin n) → ℝ := fractTriangleRV n
  set mX := ∫ G, X G ∂μ; set mY := ∫ G, Y G ∂μ; set mF := ∫ G, F G ∂μ
  have hXYF (G : SimpleGraph (Fin n)) : Y G = X G - F G :=
    eq_sub_of_add_eq (floorTriangleRV_add_fractTriangleRV n G)
  have hmY : mY = mX - mF := by
    simp only [mY, mX, mF, funext hXYF]
    exact integral_sub Integrable.of_finite Integrable.of_finite
  have hmF0 : 0 ≤ mF := integral_nonneg fun G ↦ fractTriangleRV_nonneg n G
  have hmF1 : mF ≤ 1 :=
    (integral_mono Integrable.of_finite (integrable_const 1)
      fun G ↦ (fractTriangleRV_lt_one n G).le).trans_eq (by simp)
  have hF_abs (G : SimpleGraph (Fin n)) : |F G - mF| ≤ 1 :=
    abs_le.2 ⟨by linarith [fractTriangleRV_nonneg n G], by linarith [fractTriangleRV_lt_one n G]⟩
  have hvarX : ProbabilityTheory.variance X μ = ∫ G, (X G - mX) ^ 2 ∂μ :=
    ProbabilityTheory.variance_eq_integral Measurable.of_discrete.aemeasurable
  have hvarY : ProbabilityTheory.variance Y μ = ∫ G, (Y G - mY) ^ 2 ∂μ :=
    ProbabilityTheory.variance_eq_integral Measurable.of_discrete.aemeasurable
  have hdiff_int : ProbabilityTheory.variance Y μ - ProbabilityTheory.variance X μ =
      -2 * (∫ G, (X G - mX) * (F G - mF) ∂μ) + ∫ G, (F G - mF) ^ 2 ∂μ := by
    rw [hvarY, hvarX, ← integral_sub Integrable.of_finite Integrable.of_finite,
      show (fun G ↦ (Y G - mY) ^ 2 - (X G - mX) ^ 2) =
        fun G ↦ -2 * ((X G - mX) * (F G - mF)) + (F G - mF) ^ 2 from
        funext fun G ↦ by rw [hXYF G, hmY]; ring,
      integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul]
  have hL1_sq : (∫ G, |X G - mX| ∂μ) ^ 2 ≤ ProbabilityTheory.variance X μ := by
    have h0 : 0 ≤ ProbabilityTheory.variance (fun G ↦ |X G - mX|) μ :=
      ProbabilityTheory.variance_nonneg _ _
    rw [ProbabilityTheory.variance_eq_sub MemLp.of_discrete,
      show (fun G ↦ |X G - mX|) ^ 2 = fun G ↦ (X G - mX) ^ 2 by ext G; simp [sq_abs],
      ← hvarX] at h0
    linarith
  have hcross : |∫ G, (X G - mX) * (F G - mF) ∂μ| ≤
      Real.sqrt (ProbabilityTheory.variance X μ) := by
    calc |∫ G, (X G - mX) * (F G - mF) ∂μ|
        ≤ ∫ G, |(X G - mX) * (F G - mF)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ G, |X G - mX| ∂μ :=
          integral_mono Integrable.of_finite Integrable.of_finite fun G ↦ by
            rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hF_abs G)
      _ ≤ Real.sqrt (ProbabilityTheory.variance X μ) := by
          rw [← Real.sqrt_sq (integral_nonneg fun G ↦ abs_nonneg (X G - mX))]
          exact Real.sqrt_le_sqrt hL1_sq
  have hF2_nonneg : 0 ≤ ∫ G, (F G - mF) ^ 2 ∂μ := integral_nonneg fun G ↦ sq_nonneg _
  have hF2_le : ∫ G, (F G - mF) ^ 2 ∂μ ≤ 1 :=
    (integral_mono Integrable.of_finite (integrable_const 1) fun G ↦ by
      rw [← sq_abs]; exact pow_le_one₀ (n := 2) (abs_nonneg _) (hF_abs G)).trans_eq (by simp)
  rw [hdiff_int]
  calc |-2 * (∫ G, (X G - mX) * (F G - mF) ∂μ) + ∫ G, (F G - mF) ^ 2 ∂μ|
      ≤ |-2 * (∫ G, (X G - mX) * (F G - mF) ∂μ)| + |∫ G, (F G - mF) ^ 2 ∂μ| := abs_add_le _ _
    _ = 2 * |∫ G, (X G - mX) * (F G - mF) ∂μ| + ∫ G, (F G - mF) ^ 2 ∂μ := by
        rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num, abs_of_nonneg hF2_nonneg]
    _ ≤ 2 * Real.sqrt (ProbabilityTheory.variance X μ) + 1 := by linarith

/-- Unconditional limit
$\lim_{n \to \infty} 6 \partial_{\alpha\alpha} \hat{f}_{n;0,h} = 3 p(h)^5 (1 - p(h))$ for every
$h \in \mathbb{R}$. -/
theorem tendsto_six_mul_deriv_deriv_modFreeEnergy_zero (h : ℝ) :
    Tendsto (fun n : ℕ ↦ 6 * deriv (deriv (fun a ↦ modFreeEnergy n a h)) 0) atTop
      (𝓝 (3 * erProb h ^ 5 * (1 - erProb h))) := by
  let V : ℕ → ℝ := fun n ↦
    6 * ProbabilityTheory.variance (fun G ↦ (triangleCount G : ℝ) / (n : ℝ))
      (modMeasure n 0 h) / (n : ℝ) ^ 2
  have hV : Tendsto V atTop (𝓝 (3 * erProb h ^ 5 * (1 - erProb h))) := by
    refine (tendsto_six_mul_variance_triangleCount_div_pow_four h).congr fun n ↦ ?_
    dsimp only [V]
    have hfun : (fun G : SimpleGraph (Fin n) ↦ (triangleCount G : ℝ) / (n : ℝ)) =
        fun G ↦ (n : ℝ)⁻¹ * (triangleCount G : ℝ) := funext fun G ↦ div_eq_inv_mul _ _
    rw [hfun, ProbabilityTheory.variance_const_mul]; ring
  let D : ℕ → ℝ := fun n ↦ 6 * deriv (deriv (fun a ↦ modFreeEnergy n a h)) 0 - V n
  have hD : Tendsto D atTop (𝓝 0) := by
    let B : ℕ → ℝ := fun n ↦ 2 * Real.sqrt (6 * V n) * (1 / (n : ℝ)) + 6 * (1 / (n : ℝ) ^ 2)
    have hB : Tendsto B atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ 2 * Real.sqrt (6 * V n) * (1 / (n : ℝ))) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          ((hV.const_mul 6).sqrt.const_mul 2).mul (tendsto_const_div_natCast 1)
      have h2 : Tendsto (fun n : ℕ ↦ 6 * (1 / (n : ℝ) ^ 2)) atTop (𝓝 0) := by
        simpa only [mul_zero] using tendsto_inv_natCast_sq.const_mul 6
      simpa only [add_zero] using h1.add h2
    refine tendsto_zero_iff_norm_tendsto_zero.2 <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((eventually_ge_atTop 1).mono fun n hn ↦ ?_) hB
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    simp only [Real.norm_eq_abs, D, V, deriv_deriv_modFreeEnergy]
    rw [show 6 * (ProbabilityTheory.variance (floorTriangleRV n) (modMeasure n 0 h) /
            (n : ℝ) ^ 2) -
          6 * ProbabilityTheory.variance (fun G ↦ (triangleCount G : ℝ) / (n : ℝ))
            (modMeasure n 0 h) / (n : ℝ) ^ 2 =
        6 * (ProbabilityTheory.variance (floorTriangleRV n) (modMeasure n 0 h) -
          ProbabilityTheory.variance (fun G ↦ (triangleCount G : ℝ) / (n : ℝ))
            (modMeasure n 0 h)) / (n : ℝ) ^ 2 by ring,
      abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 6), abs_of_pos (sq_pos_of_pos hn_pos)]
    have habs := abs_variance_floorTriangleRV_sub_le n 0 h
    set vX := ProbabilityTheory.variance (fun G ↦ (triangleCount G : ℝ) / (n : ℝ))
      (modMeasure n 0 h)
    have hsqrt_id : 6 * Real.sqrt vX / (n : ℝ) ^ 2 =
        Real.sqrt (6 * (6 * vX / (n : ℝ) ^ 2)) * (1 / (n : ℝ)) := by
      rw [show 6 * (6 * vX / (n : ℝ) ^ 2) = (6 / (n : ℝ)) ^ 2 * vX by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
    calc 6 * |ProbabilityTheory.variance (floorTriangleRV n) (modMeasure n 0 h) - vX| /
            (n : ℝ) ^ 2
        ≤ 6 * (2 * Real.sqrt vX + 1) / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left habs (by positivity)) (sq_nonneg _)
      _ = 2 * (6 * Real.sqrt vX / (n : ℝ) ^ 2) + 6 * (1 / (n : ℝ) ^ 2) := by ring
      _ = B n := by rw [hsqrt_id]; dsimp only [B, V, vX]; ring
  have hsum : Tendsto (fun n : ℕ ↦ V n + D n) atTop
      (𝓝 (3 * erProb h ^ 5 * (1 - erProb h))) := by simpa only [add_zero] using hV.add hD
  exact hsum.congr fun n ↦ by dsimp only [D]; ring

/-- Unconditional limit $\lim_{n \to \infty} c''_n(0) = 3 p(h)^5 (1 - p(h))$ of the second
derivative of `scaledCGF` at $\alpha = 0$. -/
theorem tendsto_deriv_deriv_scaledCGF_zero_zero (h : ℝ) :
    Tendsto (fun n : ℕ ↦ deriv (deriv (scaledCGF n 0 h)) 0) atTop
      (𝓝 (3 * erProb h ^ 5 * (1 - erProb h))) := by
  simp_rw [deriv_deriv_scaledCGF_zero]; exact tendsto_six_mul_deriv_deriv_modFreeEnergy_zero h

/-- At $(\alpha, h) = (0, 0)$, the doubly normalized first derivative
$(6 / n^2) \partial_\alpha \hat{f}_{n;0,0}$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_six_div_sq_mul_deriv_modFreeEnergy_zero :
    Tendsto (fun n : ℕ ↦ (6 / (n : ℝ) ^ 2) * deriv (fun a ↦ modFreeEnergy n a 0) 0)
      atTop (𝓝 0) := by
  have hlim : Tendsto
      (fun n : ℕ ↦ (1 / (n : ℝ) ^ 2) * (6 * deriv (fun a ↦ modFreeEnergy n a 0) 0))
      atTop (𝓝 0) := by
    simpa only [zero_mul] using
      tendsto_inv_natCast_sq.mul (tendsto_six_mul_deriv_modFreeEnergy_zero 0)
  exact hlim.congr fun n ↦ by ring

/-- Disproof of the duplicate $1/n^2$ factor in the first-derivative limit at
$(\alpha, h) = (0, 0)$ (where $u^*_{0,0} = 1/2$ and $u^{*3}_{0,0} = 1/8$). -/
theorem not_tendsto_six_div_sq_mul_deriv_modFreeEnergy_zero :
    ¬ Tendsto (fun n : ℕ ↦ (6 / (n : ℝ) ^ 2) * deriv (fun a ↦ modFreeEnergy n a 0) 0)
        atTop (𝓝 (1 / 8 : ℝ)) := fun hbad ↦ by
  have heq := tendsto_nhds_unique tendsto_six_div_sq_mul_deriv_modFreeEnergy_zero hbad
  norm_num at heq

/-- At $(\alpha, h) = (0, 0)$, the doubly normalized second derivative
$(6 / n^2) \partial_{\alpha\alpha} \hat{f}_{n;0,0}$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_six_div_sq_mul_deriv_deriv_modFreeEnergy_zero :
    Tendsto (fun n : ℕ ↦ (6 / (n : ℝ) ^ 2) * deriv (deriv (fun a ↦ modFreeEnergy n a 0)) 0)
      atTop (𝓝 0) := by
  have hlim : Tendsto
      (fun n : ℕ ↦ (1 / (n : ℝ) ^ 2) * (6 * deriv (deriv (fun a ↦ modFreeEnergy n a 0)) 0))
      atTop (𝓝 0) := by
    simpa only [zero_mul] using
      tendsto_inv_natCast_sq.mul (tendsto_six_mul_deriv_deriv_modFreeEnergy_zero 0)
  exact hlim.congr fun n ↦ by ring

/-- Disproof of the duplicate $1/n^2$ factor in the second-derivative limit at
$(\alpha, h) = (0, 0)$ (where $v(0, 0) = 3 (1/2)^5 (1/2) = 3/64$). -/
theorem not_tendsto_six_div_sq_mul_deriv_deriv_modFreeEnergy_zero :
    ¬ Tendsto (fun n : ℕ ↦ (6 / (n : ℝ) ^ 2) * deriv (deriv (fun a ↦ modFreeEnergy n a 0)) 0)
        atTop (𝓝 (3 / 64 : ℝ)) := fun hbad ↦ by
  have heq := tendsto_nhds_unique tendsto_six_div_sq_mul_deriv_deriv_modFreeEnergy_zero hbad
  norm_num at heq

/-- Finite-$n$ disproof of the doubly normalized formulas for $c'_n(0)$ and $c''_n(0)$ at
$(\alpha, h) = (0, 0)$ for all sufficiently large $n$. -/
theorem eventually_scaledCGF_derivs_ne_six_div_sq :
    ∀ᶠ n : ℕ in atTop,
      deriv (scaledCGF n 0 0) 0 ≠ (6 / (n : ℝ) ^ 2) * deriv (fun a ↦ modFreeEnergy n a 0) 0 ∧
        deriv (deriv (scaledCGF n 0 0)) 0 ≠
          (6 / (n : ℝ) ^ 2) * deriv (deriv (fun a ↦ modFreeEnergy n a 0)) 0 := by
  have h1 := ((tendsto_deriv_scaledCGF_zero_zero 0).sub
    tendsto_six_div_sq_mul_deriv_modFreeEnergy_zero).eventually_ne
    (by rw [erProb_zero]; norm_num : erProb 0 ^ 3 - 0 ≠ 0)
  have h2 := ((tendsto_deriv_deriv_scaledCGF_zero_zero 0).sub
    tendsto_six_div_sq_mul_deriv_deriv_modFreeEnergy_zero).eventually_ne
    (by rw [erProb_zero]; norm_num : 3 * erProb 0 ^ 5 * (1 - erProb 0) - 0 ≠ 0)
  exact (h1.and h2).mono fun _ ⟨hn1, hn2⟩ ↦ ⟨sub_ne_zero.1 hn1, sub_ne_zero.1 hn2⟩

end FreeEnergyAsymptotics

/-! ### Section 3: Unconditional Erdős–Rényi triangle Central Limit Theorem -/

section ErdosRenyiTriangleCLT

/-- Linear edge-fluctuation projection
$L_n(G) = (n - 2) p(h)^2 \sum_{e \in \mathcal{E}_n} (x_e(G) - p(h))$ of the centered triangle
count at $\alpha = 0$. -/
noncomputable def erLinearTriangleProj (n : ℕ) (h : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  ((n : ℝ) - 2) * erProb h ^ 2 * ∑ e : completeEdgeType n, centeredEdge n h G e
theorem erLinearTriangleProj_def (n : ℕ) (h : ℝ) (G : SimpleGraph (Fin n)) :
    erLinearTriangleProj n h G =
      ((n : ℝ) - 2) * erProb h ^ 2 * ∑ e : completeEdgeType n, centeredEdge n h G e := by rfl

/-- Per-triangle quadratic-and-cubic centered fluctuation
$Q_\tau(G) = \prod_{e \in \tau} x_e(G) - p(h)^3 - p(h)^2 \sum_{e \in \tau} y_e(G)$. -/
noncomputable def erTriangleRemTerm (n : ℕ) (h : ℝ) (G : SimpleGraph (Fin n))
    (τ : Finset (completeEdgeType n)) : ℝ :=
  (∏ e ∈ τ, ((graphAdjEquiv n G e : ℕ) : ℝ)) - erProb h ^ 3 -
    erProb h ^ 2 * ∑ e ∈ τ, centeredEdge n h G e
theorem erTriangleRemTerm_def (n : ℕ) (h : ℝ) (G : SimpleGraph (Fin n))
    (τ : Finset (completeEdgeType n)) :
    erTriangleRemTerm n h G τ =
      (∏ e ∈ τ, ((graphAdjEquiv n G e : ℕ) : ℝ)) - erProb h ^ 3 -
        erProb h ^ 2 * ∑ e ∈ τ, centeredEdge n h G e := by rfl

/-- Total quadratic-and-cubic remainder $R_n(G) = \sum_{\tau \in \mathcal{T}_n} Q_\tau(G)$ in the
Hoeffding decomposition of `triangleCount` at $\alpha = 0$. -/
noncomputable def erTriangleRem (n : ℕ) (h : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  ∑ τ ∈ triangleEdgeSet n, erTriangleRemTerm n h G τ
theorem erTriangleRem_def (n : ℕ) (h : ℝ) (G : SimpleGraph (Fin n)) :
    erTriangleRem n h G = ∑ τ ∈ triangleEdgeSet n, erTriangleRemTerm n h G τ := by rfl

private theorem card_triangles_containing_edge {n : ℕ} (e : completeEdgeType n) :
    #{τ ∈ triangleEdgeSet n | e ∈ τ} = n - 2 := by
  rw [triangleEdgeSet_eq_image_triEdges, Finset.filter_image,
    Finset.card_image_of_injOn ((injOn_triEdges n).mono fun _ h ↦ (Finset.mem_filter.1 h).1)]
  let a := e.1.toFinset
  have ha2 : #a = 2 := Sym2.card_toFinset_of_not_isDiag e.1 e.2
  have hsdiff : #(Finset.univ \ a) = n - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ a), Finset.card_univ, Fintype.card_fin, ha2]
  rw [← hsdiff]; symm
  refine Finset.card_bij (fun w _ ↦ insert w a) ?_ ?_ ?_
  · intro w hw
    have hw_not : w ∉ a := (Finset.mem_sdiff.1 hw).2
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      mem_triEdges]
    exact ⟨by rw [Finset.card_insert_of_notMem hw_not, ha2],
      fun v hv ↦ Finset.mem_insert_of_mem (Sym2.mem_toFinset.2 hv)⟩
  · exact fun _ hw₁ _ _ heq ↦ eq_of_insert_eq_insert_of_notMem (Finset.mem_sdiff.1 hw₁).2 heq
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      mem_triEdges] at hs
    rcases hs with ⟨hs3, he_s⟩
    have ha_sub : a ⊆ s := fun v hv ↦ he_s v (Sym2.mem_toFinset.1 hv)
    have hc1 : #(s \ a) = 1 := by rw [Finset.card_sdiff_of_subset ha_sub, hs3, ha2]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.1 hc1
    have hw_mem : w ∈ s \ a := hw ▸ Finset.mem_singleton_self w
    rw [Finset.mem_sdiff] at hw_mem
    refine ⟨w, Finset.mem_sdiff.2 ⟨Finset.mem_univ w, hw_mem.2⟩, ?_⟩
    rw [← Finset.singleton_union, ← hw, Finset.sdiff_union_of_subset ha_sub]

private theorem sum_triangleEdgeSet_sum_eq (n : ℕ) (φ : completeEdgeType n → ℝ) :
    (∑ τ ∈ triangleEdgeSet n, ∑ e ∈ τ, φ e) = ((n : ℝ) - 2) * ∑ e : completeEdgeType n, φ e := by
  rcases lt_or_ge n 2 with hn2 | hn2
  · have hc3 : #(triangleEdgeSet n) = 0 := by
      rw [card_triangleEdgeSet]; interval_cases n <;> decide
    have hc2 : #(Finset.univ : Finset (completeEdgeType n)) = 0 := by
      rw [Finset.card_univ, card_completeEdgeType]; interval_cases n <;> decide
    rw [Finset.card_eq_zero.1 hc3, Finset.card_eq_zero.1 hc2]; simp
  · have hswap : (∑ τ ∈ triangleEdgeSet n, ∑ e ∈ τ, φ e) =
        ∑ e : completeEdgeType n, ∑ _τ ∈ (triangleEdgeSet n).filter (e ∈ ·), φ e := by
      calc (∑ τ ∈ triangleEdgeSet n, ∑ e ∈ τ, φ e)
          = ∑ τ ∈ triangleEdgeSet n, ∑ e : completeEdgeType n, if e ∈ τ then φ e else 0 :=
            Finset.sum_congr rfl fun τ _ ↦ by symm; rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ e : completeEdgeType n, ∑ τ ∈ triangleEdgeSet n, if e ∈ τ then φ e else 0 :=
            Finset.sum_comm
        _ = ∑ e : completeEdgeType n, ∑ _τ ∈ (triangleEdgeSet n).filter (e ∈ ·), φ e :=
            Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_filter _ _).symm
    rw [hswap]
    have hinner (e : completeEdgeType n) :
        (∑ _τ ∈ (triangleEdgeSet n).filter (e ∈ ·), φ e) = ((n : ℝ) - 2) * φ e := by
      rw [Finset.sum_const, card_triangles_containing_edge e, nsmul_eq_mul, Nat.cast_sub hn2]
      push_cast; ring
    simp_rw [hinner, ← Finset.mul_sum]

/-- Exact Hoeffding decomposition
$T_n(G) - \binom{n}{3} p(h)^3 = L_n(G) + R_n(G)$ for all $n \in \mathbb{N}$. -/
theorem triangleCount_sub_mean_eq_linear_add_rem (n : ℕ) (h : ℝ) (G : SimpleGraph (Fin n)) :
    (triangleCount G : ℝ) - (n.choose 3 : ℝ) * erProb h ^ 3 =
      erLinearTriangleProj n h G + erTriangleRem n h G := by
  rw [erTriangleRem_def]; simp_rw [erTriangleRemTerm_def]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_prod_triangleEdgeSet_eq_triangleCount,
    Finset.sum_const, card_triangleEdgeSet, nsmul_eq_mul, ← Finset.mul_sum,
    sum_triangleEdgeSet_sum_eq, erLinearTriangleProj_def]
  ring

/-- Rescaled linear projection $W_{\mathrm{lin}, n}(G) = \sqrt{6}\, L_n(G) / n^2$ of the normalized
triangle statistic at $\alpha = 0$. -/
noncomputable def normLinearTriangleStat (n : ℕ) (h : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  Real.sqrt 6 * erLinearTriangleProj n h G / (n : ℝ) ^ 2
theorem normLinearTriangleStat_def (n : ℕ) (h : ℝ) (G : SimpleGraph (Fin n)) :
    normLinearTriangleStat n h G =
      Real.sqrt 6 * erLinearTriangleProj n h G / (n : ℝ) ^ 2 := by rfl

/-- Rescaled quadratic-cubic remainder $W_{\mathrm{rem}, n}(G) = \sqrt{6}\, R_n(G) / n^2$ of the
normalized triangle statistic at $\alpha = 0$. -/
noncomputable def normRemTriangleStat (n : ℕ) (h : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  Real.sqrt 6 * erTriangleRem n h G / (n : ℝ) ^ 2
theorem normRemTriangleStat_def (n : ℕ) (h : ℝ) (G : SimpleGraph (Fin n)) :
    normRemTriangleStat n h G = Real.sqrt 6 * erTriangleRem n h G / (n : ℝ) ^ 2 := by rfl

/-- Exact decomposition `normTriangleStat n 0 h G = normLinearTriangleStat n h G +
normRemTriangleStat n h G` for all $n \in \mathbb{N}$. -/
theorem normTriangleStat_zero_eq_linear_add_rem (n : ℕ) (h : ℝ) (G : SimpleGraph (Fin n)) :
    normTriangleStat n 0 h G = normLinearTriangleStat n h G + normRemTriangleStat n h G := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [normTriangleStat_def, normLinearTriangleStat_def, normRemTriangleStat_def]
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    rw [normTriangleStat_def, integral_div, integral_triangleCount_modMeasure_zero,
      normLinearTriangleStat_def, normRemTriangleStat_def]
    have hdec := triangleCount_sub_mean_eq_linear_add_rem n h G
    field_simp [hn0]; linarith

/-- Closed-form moment generating function of `normLinearTriangleStat n h` under
`modMeasure n 0 h` for all $n \in \mathbb{N}$ and $h, t \in \mathbb{R}$. -/
theorem mgf_normLinearTriangleStat (n : ℕ) (h t : ℝ) :
    mgf (normLinearTriangleStat n h) (modMeasure n 0 h) t =
      (let p := erProb h
       let s := t * Real.sqrt 6 * ((n : ℝ) - 2) * p ^ 2 / (n : ℝ) ^ 2
       ((1 - p) * Real.exp (-s * p) + p * Real.exp (s * (1 - p))) ^ n.choose 2) := by
  set p := erProb h; set s := t * Real.sqrt 6 * ((n : ℝ) - 2) * p ^ 2 / (n : ℝ) ^ 2
  rw [mgf]
  have hfun (G : SimpleGraph (Fin n)) :
      Real.exp (t * normLinearTriangleStat n h G) =
        ∏ e : completeEdgeType n, Real.exp (s * (((graphAdjEquiv n G e : ℕ) : ℝ) - p)) := by
    rw [normLinearTriangleStat_def, erLinearTriangleProj_def]
    have hexp : t * (Real.sqrt 6 * (((n : ℝ) - 2) * p ^ 2 *
        ∑ e : completeEdgeType n, centeredEdge n h G e) / (n : ℝ) ^ 2) =
        ∑ e : completeEdgeType n, s * (((graphAdjEquiv n G e : ℕ) : ℝ) - p) := by
      rw [← Finset.mul_sum]; simp only [s, centeredEdge_def]; ring
    rw [hexp, Real.exp_sum]
  simp_rw [hfun]
  rw [integral_prod_graphAdjEquiv_modMeasure_zero n h Finset.univ
    (fun _ b ↦ Real.exp (s * (((b : ℕ) : ℝ) - p))), Finset.prod_const, Finset.card_univ,
    card_completeEdgeType]
  simp only [Fin.val_zero, Nat.cast_zero, zero_sub, mul_neg, Fin.val_one, Nat.cast_one]
  dsimp only [p, s]; ring_nf

private noncomputable def bernCenteredMgf (p s : ℝ) : ℝ :=
  (1 - p) * Real.exp (-s * p) + p * Real.exp (s * (1 - p))

private theorem bernCenteredMgf_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (s : ℝ) :
    0 < bernCenteredMgf p s :=
  add_pos (mul_pos (sub_pos.2 hp1) (Real.exp_pos _)) (mul_pos hp0 (Real.exp_pos _))

private noncomputable def bernCenteredMgfDeriv (p s : ℝ) : ℝ :=
  -(p * (1 - p)) * Real.exp (-s * p) + p * (1 - p) * Real.exp (s * (1 - p))

private theorem hasDerivAt_bernCenteredMgf (p s : ℝ) :
    HasDerivAt (bernCenteredMgf p) (bernCenteredMgfDeriv p s) s := by
  unfold bernCenteredMgf bernCenteredMgfDeriv
  have h1 : HasDerivAt (fun u : ℝ ↦ -u * p) (-p) s := by
    simpa using (hasDerivAt_id s).neg.mul_const p
  have h2 : HasDerivAt (fun u : ℝ ↦ u * (1 - p)) (1 - p) s := by
    simpa using (hasDerivAt_id s).mul_const (1 - p)
  convert (h1.exp.const_mul (1 - p)).add (h2.exp.const_mul p) using 1; ring

private theorem hasDerivAt_bernCenteredMgfDeriv_zero (p : ℝ) :
    HasDerivAt (bernCenteredMgfDeriv p) (p * (1 - p)) 0 := by
  unfold bernCenteredMgfDeriv
  have h1 : HasDerivAt (fun u : ℝ ↦ -u * p) (-p) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).neg.mul_const p
  have h2 : HasDerivAt (fun u : ℝ ↦ u * (1 - p)) (1 - p) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (1 - p)
  convert (h1.exp.const_mul (-(p * (1 - p)))).add (h2.exp.const_mul (p * (1 - p))) using 1
  simp; ring

private theorem isLittleO_log_bernCenteredMgf_sub_quad {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (fun s : ℝ ↦ Real.log (bernCenteredMgf p s) - (1 / 2) * (p * (1 - p)) * s ^ 2) =o[𝓝 0]
      (fun s : ℝ ↦ s ^ 2) := by
  let g : ℝ → ℝ := fun s ↦ Real.log (bernCenteredMgf p s) - (1 / 2) * (p * (1 - p)) * s ^ 2
  let g' : ℝ → ℝ := fun s ↦ bernCenteredMgfDeriv p s / bernCenteredMgf p s - p * (1 - p) * s
  have hg0 : g 0 = 0 := by simp [g, bernCenteredMgf]
  have hg'0 : g' 0 = 0 := by simp [g', bernCenteredMgf, bernCenteredMgfDeriv]
  have hderiv_g (s : ℝ) : HasDerivAt g (g' s) s := by
    have hlog := (hasDerivAt_bernCenteredMgf p s).log (bernCenteredMgf_pos hp0 hp1 s).ne'
    have hquad : HasDerivAt (fun u : ℝ ↦ (1 / 2) * (p * (1 - p)) * u ^ 2) (p * (1 - p) * s) s := by
      convert ((hasDerivAt_pow 2 s).const_mul ((1 / 2) * (p * (1 - p)))) using 1; ring
    exact hlog.sub hquad
  have hderiv_g'0 : HasDerivAt g' 0 0 := by
    have hquot := (hasDerivAt_bernCenteredMgfDeriv_zero p).div (hasDerivAt_bernCenteredMgf p 0)
      (bernCenteredMgf_pos hp0 hp1 0).ne'
    have hlin : HasDerivAt (fun u : ℝ ↦ p * (1 - p) * u) (p * (1 - p)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (p * (1 - p))
    exact (hquot.sub hlin).congr_deriv (by simp [bernCenteredMgf, bernCenteredMgfDeriv])
  have hg'_o : g' =o[𝓝[Set.univ] (0 : ℝ)] (fun s : ℝ ↦ (s - 0) ^ 1) := by
    simpa [nhdsWithin_univ, hg'0] using hderiv_g'0.isLittleO
  have hg_o := Convex.isLittleO_pow_succ_real convex_univ (Set.mem_univ (0 : ℝ))
    (fun s _ ↦ (hderiv_g s).hasDerivWithinAt) hg'_o
  rw [nhdsWithin_univ, hg0] at hg_o; simpa only [sub_zero] using hg_o

/-- Pointwise convergence of the moment generating function of `normLinearTriangleStat n h` to the
Gaussian MGF $\exp(\frac{1}{2} (3 p(h)^5 (1 - p(h))) t^2)$ for every $h, t \in \mathbb{R}$. -/
theorem tendsto_mgf_normLinearTriangleStat (h t : ℝ) :
    Tendsto (fun n : ℕ ↦ mgf (normLinearTriangleStat n h) (modMeasure n 0 h) t) atTop
      (𝓝 (Real.exp ((1 / 2) * (3 * erProb h ^ 5 * (1 - erProb h)) * t ^ 2))) := by
  set p := erProb h; have hp0 : 0 < p := erProb_pos h; have hp1 : p < 1 := erProb_lt_one h
  let s : ℕ → ℝ := fun n ↦ t * Real.sqrt 6 * ((n : ℝ) - 2) * p ^ 2 / (n : ℝ) ^ 2
  have hs_lim : Tendsto s atTop (𝓝 0) := by
    have hrew : ∀ᶠ n : ℕ in atTop,
        s n = t * Real.sqrt 6 * p ^ 2 * (1 - 2 / (n : ℝ)) * (1 / (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega); dsimp only [s]; field_simp [hn0]
    have hlim : Tendsto (fun n : ℕ ↦ t * Real.sqrt 6 * p ^ 2 * (1 - 2 / (n : ℝ)) * (1 / (n : ℝ)))
        atTop (𝓝 0) := by
      simpa only [mul_one, mul_zero] using
        ((tendsto_one_sub_const_div_natCast 2).const_mul (t * Real.sqrt 6 * p ^ 2)).mul
          (tendsto_const_div_natCast 1)
    exact hlim.congr' (hrew.mono fun _ h ↦ h.symm)
  have hns_lim : Tendsto (fun n : ℕ ↦ (n.choose 2 : ℝ) * (s n) ^ 2) atTop
      (𝓝 (3 * p ^ 4 * t ^ 2)) := by
    have hlim : Tendsto (fun n : ℕ ↦ 3 * p ^ 4 * t ^ 2 * (1 - 1 / (n : ℝ)) * (1 - 2 / (n : ℝ)) ^ 2)
        atTop (𝓝 (3 * p ^ 4 * t ^ 2)) := by
      simpa using ((tendsto_one_sub_const_div_natCast 1).const_mul (3 * p ^ 4 * t ^ 2)).mul
        ((tendsto_one_sub_const_div_natCast 2).pow 2)
    refine hlim.congr' ((eventually_ge_atTop 2).mono fun n hn ↦ ?_)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have h2 : 2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have hc : ((2 * n.choose 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) :=
        congrArg Nat.cast (two_mul_choose_two n)
      push_cast at hc; rw [Nat.cast_sub (by omega)] at hc; push_cast at hc; exact hc
    have hc2 : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by linarith
    dsimp only [s]; rw [hc2]; field_simp [hn0]; rw [Real.sq_sqrt (by positivity)]; ring
  let g : ℝ → ℝ := fun u ↦ Real.log (bernCenteredMgf p u) - (1 / 2) * (p * (1 - p)) * u ^ 2
  have hg_comp : Tendsto (fun n : ℕ ↦ g (s n) / (s n) ^ 2) atTop (𝓝 0) :=
    (isLittleO_log_bernCenteredMgf_sub_quad hp0 hp1).tendsto_div_nhds_zero.comp hs_lim
  have hlog_id (u : ℝ) :
      Real.log (bernCenteredMgf p u) = u ^ 2 * ((1 / 2) * (p * (1 - p)) + g u / u ^ 2) := by
    by_cases hu : u = 0
    · simp [hu, bernCenteredMgf]
    · have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu; dsimp only [g]; field_simp [hu2]; ring
  have hexp_arg : Tendsto (fun n : ℕ ↦ (n.choose 2 : ℝ) * Real.log (bernCenteredMgf p (s n)))
      atTop (𝓝 ((1 / 2) * (3 * p ^ 5 * (1 - p)) * t ^ 2)) := by
    have hprod := hns_lim.mul ((tendsto_const_nhds (x := (1 / 2 : ℝ) * (p * (1 - p)))).add hg_comp)
    rw [show (3 * p ^ 4 * t ^ 2) * ((1 / 2) * (p * (1 - p)) + 0) =
      (1 / 2) * (3 * p ^ 5 * (1 - p)) * t ^ 2 by ring] at hprod
    exact hprod.congr fun n ↦ by rw [hlog_id (s n)]; ring
  refine (Real.continuous_exp.tendsto _ |>.comp hexp_arg).congr fun n ↦ ?_
  symm; rw [mgf_normLinearTriangleStat]
  change (bernCenteredMgf p (s n)) ^ n.choose 2 =
    Real.exp ((n.choose 2 : ℝ) * Real.log (bernCenteredMgf p (s n)))
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (bernCenteredMgf_pos hp0 hp1 (s n)), mul_comm]

/-- Central limit theorem for the linear projection `normLinearTriangleStat n h` under
`modMeasure n 0 h`. -/
theorem tendstoInDistribution_normLinearTriangleStat (h : ℝ) :
    TendstoInDistribution (fun n ↦ normLinearTriangleStat n h) atTop id (fun n ↦ modMeasure n 0 h)
      (gaussianReal 0 (NNReal.mk (3 * erProb h ^ 5 * (1 - erProb h)) (erAsympVar_nonneg h))) := by
  refine ProbabilityTheory.tendstoInDistribution_of_tendsto_mgf
    (fun _ ↦ Measurable.of_discrete.aemeasurable) aemeasurable_id zero_lt_one
    (fun t _ ↦ integrable_exp_mul_gaussianReal t)
    (fun _ _ ↦ Eventually.of_forall fun _ ↦ Integrable.of_finite) fun t _ ↦ ?_
  rw [mgf_id_gaussianReal]
  have hlim : (fun u ↦ Real.exp (0 * u +
      ((NNReal.mk (3 * erProb h ^ 5 * (1 - erProb h)) (erAsympVar_nonneg h) : ℝ≥0) : ℝ) *
        u ^ 2 / 2)) t = Real.exp ((1 / 2) * (3 * erProb h ^ 5 * (1 - erProb h)) * t ^ 2) := by
    simp only [NNReal.coe_mk]; congr 1; ring
  rw [hlim]; exact tendsto_mgf_normLinearTriangleStat h t

private theorem erTriangleRemTerm_eq_walsh {n : ℕ} (h : ℝ) (G : SimpleGraph (Fin n))
    {e₁ e₂ e₃ : completeEdgeType n} (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) :
    erTriangleRemTerm n h G {e₁, e₂, e₃} =
      erProb h * (∏ e ∈ ({e₁, e₂} : Finset _), centeredEdge n h G e) +
        erProb h * (∏ e ∈ ({e₁, e₃} : Finset _), centeredEdge n h G e) +
        erProb h * (∏ e ∈ ({e₂, e₃} : Finset _), centeredEdge n h G e) +
        ∏ e ∈ ({e₁, e₂, e₃} : Finset _), centeredEdge n h G e := by
  have he1 : e₁ ∉ ({e₂, e₃} : Finset _) := by simp [h12, h13]
  have hx (e : completeEdgeType n) :
      ((graphAdjEquiv n G e : ℕ) : ℝ) = erProb h + centeredEdge n h G e := by
    rw [centeredEdge_def]; ring
  rw [erTriangleRemTerm_def]
  simp only [Finset.prod_insert he1, Finset.prod_pair h23, Finset.prod_pair h12,
    Finset.prod_pair h13, Finset.sum_insert he1, Finset.sum_pair h23, hx]; ring

/-- Pairwise $L^2$-orthogonality of per-triangle quadratic-cubic remainders $Q_{\tau_1}$ and
$Q_{\tau_2}$ for distinct triangles $\tau_1 \ne \tau_2$ in $\mathcal{T}_n$. -/
theorem integral_erTriangleRemTerm_mul_eq_zero_of_ne {n : ℕ} (h : ℝ)
    {τ₁ τ₂ : Finset (completeEdgeType n)} (hτ₁ : τ₁ ∈ triangleEdgeSet n)
    (hτ₂ : τ₂ ∈ triangleEdgeSet n) (hne : τ₁ ≠ τ₂) :
    ∫ G, erTriangleRemTerm n h G τ₁ * erTriangleRemTerm n h G τ₂ ∂modMeasure n 0 h = 0 := by
  have hint_le := card_inter_le_one_of_mem_triangleEdgeSet_of_ne hτ₁ hτ₂ hne
  have horth {A₁ A₂ : Finset (completeEdgeType n)} (hsub1 : A₁ ⊆ τ₁) (hc1 : 2 ≤ #A₁)
      (hsub2 : A₂ ⊆ τ₂) (c₁ c₂ : ℝ) :
      ∫ G, (c₁ * ∏ e ∈ A₁, centeredEdge n h G e) * (c₂ * ∏ e ∈ A₂, centeredEdge n h G e)
          ∂modMeasure n 0 h = 0 := by
    have hA_ne : A₁ ≠ A₂ := fun heq ↦ by
      have := (Finset.card_le_card (Finset.subset_inter hsub1 (heq ▸ hsub2))).trans hint_le; omega
    have hrew (G : SimpleGraph (Fin n)) :
        (c₁ * ∏ e ∈ A₁, centeredEdge n h G e) * (c₂ * ∏ e ∈ A₂, centeredEdge n h G e) =
          (c₁ * c₂) * ((∏ e ∈ A₁, centeredEdge n h G e) * ∏ e ∈ A₂, centeredEdge n h G e) := by
      ring
    simp_rw [hrew]
    rw [integral_const_mul, integral_prod_centeredEdge_mul_eq_zero_of_ne h hA_ne, mul_zero]
  obtain ⟨e₁, e₂, e₃, h12, h13, h23, rfl⟩ :=
    Finset.card_eq_three.1 (card_of_mem_triangleEdgeSet hτ₁)
  obtain ⟨f₁, f₂, f₃, hf12, hf13, hf23, rfl⟩ :=
    Finset.card_eq_three.1 (card_of_mem_triangleEdgeSet hτ₂)
  let τ₁' : Finset (completeEdgeType n) := {e₁, e₂, e₃}
  let τ₂' : Finset (completeEdgeType n) := {f₁, f₂, f₃}
  let u : Fin 4 → ℝ × Finset (completeEdgeType n)
    | 0 => (erProb h, {e₁, e₂}) | 1 => (erProb h, {e₁, e₃})
    | 2 => (erProb h, {e₂, e₃}) | 3 => (1, τ₁')
  let v : Fin 4 → ℝ × Finset (completeEdgeType n)
    | 0 => (erProb h, {f₁, f₂}) | 1 => (erProb h, {f₁, f₃})
    | 2 => (erProb h, {f₂, f₃}) | 3 => (1, τ₂')
  have hu_prop : ∀ i : Fin 4, (u i).2 ⊆ τ₁' ∧ 2 ≤ #(u i).2 := by
    intro i; fin_cases i
    · exact ⟨by intro x hx; simp [u, τ₁'] at hx ⊢; tauto, by simp [u, Finset.card_pair h12]⟩
    · exact ⟨by intro x hx; simp [u, τ₁'] at hx ⊢; tauto, by simp [u, Finset.card_pair h13]⟩
    · exact ⟨by intro x hx; simp [u, τ₁'] at hx ⊢; tauto, by simp [u, Finset.card_pair h23]⟩
    · refine ⟨Finset.Subset.refl _, ?_⟩
      have hc : #τ₁' = 3 := card_of_mem_triangleEdgeSet hτ₁; change 2 ≤ #τ₁'; omega
  have hv_prop : ∀ j : Fin 4, (v j).2 ⊆ τ₂' := by
    intro j; fin_cases j <;> (intro x hx; simp [v, τ₂'] at hx ⊢; tauto)
  have hexp1 (G : SimpleGraph (Fin n)) : erTriangleRemTerm n h G τ₁' =
      ∑ i : Fin 4, (u i).1 * ∏ e ∈ (u i).2, centeredEdge n h G e := by
    rw [Fin.sum_univ_four, erTriangleRemTerm_eq_walsh h G h12 h13 h23]; simp [u, τ₁']
  have hexp2 (G : SimpleGraph (Fin n)) : erTriangleRemTerm n h G τ₂' =
      ∑ j : Fin 4, (v j).1 * ∏ e ∈ (v j).2, centeredEdge n h G e := by
    rw [Fin.sum_univ_four, erTriangleRemTerm_eq_walsh h G hf12 hf13 hf23]; simp [v, τ₂']
  change ∫ G, erTriangleRemTerm n h G τ₁' * erTriangleRemTerm n h G τ₂' ∂modMeasure n 0 h = 0
  simp_rw [hexp1, hexp2, Finset.sum_mul]; rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp_rw [Finset.mul_sum]; rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  exact Finset.sum_eq_zero fun j _ ↦ horth (hu_prop i).1 (hu_prop i).2 (hv_prop j) (u i).1 (v j).1

private theorem abs_erTriangleRemTerm_le_four {n : ℕ} (h : ℝ) (G : SimpleGraph (Fin n))
    {τ : Finset (completeEdgeType n)} (hτ : τ ∈ triangleEdgeSet n) :
    |erTriangleRemTerm n h G τ| ≤ 4 := by
  rw [erTriangleRemTerm_def]
  have hp0 := (erProb_pos h).le; have hp1 := (erProb_lt_one h).le
  have hp3_0 := pow_nonneg hp0 3; have hp3_1 : erProb h ^ 3 ≤ 1 := pow_le_one₀ hp0 hp1
  have hp2_1 : erProb h ^ 2 ≤ 1 := pow_le_one₀ hp0 hp1
  have hedge (e : completeEdgeType n) :
      0 ≤ ((graphAdjEquiv n G e : ℕ) : ℝ) ∧ ((graphAdjEquiv n G e : ℕ) : ℝ) ≤ 1 := by
    rcases Fin.eq_zero_or_eq_succ (graphAdjEquiv n G e) with h0 | ⟨j, hj⟩
    · simp [h0]
    · rw [hj, Subsingleton.elim j 0]; norm_num
  have hprod_bounds : 0 ≤ ∏ e ∈ τ, ((graphAdjEquiv n G e : ℕ) : ℝ) ∧
      ∏ e ∈ τ, ((graphAdjEquiv n G e : ℕ) : ℝ) ≤ 1 := by
    obtain ⟨e₁, e₂, e₃, h12, h13, h23, rfl⟩ :=
      Finset.card_eq_three.1 (card_of_mem_triangleEdgeSet hτ)
    rw [Finset.prod_insert (by simp [h12, h13]), Finset.prod_pair h23]
    rcases hedge e₁ with ⟨h1a, h1b⟩; rcases hedge e₂ with ⟨h2a, h2b⟩
    rcases hedge e₃ with ⟨h3a, h3b⟩
    have h23_le : ((graphAdjEquiv n G e₂ : ℕ) : ℝ) * ((graphAdjEquiv n G e₃ : ℕ) : ℝ) ≤ 1 := by
      nlinarith
    exact ⟨by positivity, by nlinarith⟩
  have hdiff1 : |(∏ e ∈ τ, ((graphAdjEquiv n G e : ℕ) : ℝ)) - erProb h ^ 3| ≤ 1 :=
    abs_le.2 ⟨by linarith [hprod_bounds.1], by linarith [hprod_bounds.2]⟩
  have hsum_le : |∑ e ∈ τ, centeredEdge n h G e| ≤ 3 :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun e _ ↦ abs_centeredEdge_le_one n h G e).trans_eq
        (by rw [Finset.sum_const, card_of_mem_triangleEdgeSet hτ]; norm_num)
  calc |(∏ e ∈ τ, ((graphAdjEquiv n G e : ℕ) : ℝ)) - erProb h ^ 3 -
          erProb h ^ 2 * ∑ e ∈ τ, centeredEdge n h G e|
      ≤ |(∏ e ∈ τ, ((graphAdjEquiv n G e : ℕ) : ℝ)) - erProb h ^ 3| +
          |erProb h ^ 2 * ∑ e ∈ τ, centeredEdge n h G e| := abs_sub _ _
    _ = |(∏ e ∈ τ, ((graphAdjEquiv n G e : ℕ) : ℝ)) - erProb h ^ 3| +
          erProb h ^ 2 * |∑ e ∈ τ, centeredEdge n h G e| := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (erProb h))]
    _ ≤ 1 + 1 * 3 := by nlinarith
    _ = 4 := by norm_num

/-- Second-moment bound $\hat{\mathbb{E}}_{n;0,h}[R_n^2] \le 16 \binom{n}{3}$ on the total
quadratic-cubic remainder. -/
theorem integral_sq_erTriangleRem_le (n : ℕ) (h : ℝ) :
    ∫ G, (erTriangleRem n h G) ^ 2 ∂modMeasure n 0 h ≤ (n.choose 3 : ℝ) * 16 := by
  have hexp (G : SimpleGraph (Fin n)) :
      (erTriangleRem n h G) ^ 2 = ∑ τ₁ ∈ triangleEdgeSet n, ∑ τ₂ ∈ triangleEdgeSet n,
        erTriangleRemTerm n h G τ₁ * erTriangleRemTerm n h G τ₂ := by
    rw [erTriangleRem_def, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexp]; rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  have hdiag : ∀ τ₁ ∈ triangleEdgeSet n,
      (∫ G, (∑ τ₂ ∈ triangleEdgeSet n,
          erTriangleRemTerm n h G τ₁ * erTriangleRemTerm n h G τ₂) ∂modMeasure n 0 h) =
        ∫ G, (erTriangleRemTerm n h G τ₁) ^ 2 ∂modMeasure n 0 h := fun τ₁ hτ₁ ↦ by
    rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite),
      Finset.sum_eq_single τ₁
        (fun τ₂ hτ₂ hne ↦ integral_erTriangleRemTerm_mul_eq_zero_of_ne h hτ₁ hτ₂ hne.symm)
        (fun hnot ↦ (hnot hτ₁).elim)]
    simp_rw [sq]
  rw [Finset.sum_congr rfl hdiag]
  refine (Finset.sum_le_sum fun τ₁ hτ₁ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, card_triangleEdgeSet, nsmul_eq_mul])
  refine (integral_mono Integrable.of_finite (integrable_const 16) fun G ↦ ?_).trans_eq (by simp)
  rw [← sq_abs (erTriangleRemTerm n h G τ₁)]
  exact (pow_le_pow_left₀ (abs_nonneg _) (abs_erTriangleRemTerm_le_four h G hτ₁) 2).trans_eq
    (by norm_num)

/-- $L^2$-convergence to $0$ of `normRemTriangleStat n h` under `modMeasure n 0 h`. -/
theorem tendsto_integral_sq_normRemTriangleStat (h : ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ G, (normRemTriangleStat n h G) ^ 2 ∂modMeasure n 0 h)
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ 6 * (n.choose 3 : ℝ) / (n : ℝ) ^ 4 * 16) atTop (𝓝 0) := by
    simpa only [zero_mul] using tendsto_six_mul_choose_three_div_pow_four.mul_const 16
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hlim
  have hrew (G : SimpleGraph (Fin n)) :
      (normRemTriangleStat n h G) ^ 2 = (6 / (n : ℝ) ^ 4) * (erTriangleRem n h G) ^ 2 := by
    rw [normRemTriangleStat_def, div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  simp_rw [hrew, integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (integral_sq_erTriangleRem_le n h) (by positivity)).trans_eq
    (by ring)

/-- Convergence in probability to $0$ of `normRemTriangleStat n h` under `modMeasure n 0 h`. -/
theorem tendsto_measureReal_abs_normRemTriangleStat_ge (h : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (modMeasure n 0 h).real {G | ε ≤ |normRemTriangleStat n h G|})
      atTop (𝓝 0) := by
  have hlim : Tendsto
      (fun n : ℕ ↦ (∫ G, (normRemTriangleStat n h G) ^ 2 ∂modMeasure n 0 h) / ε ^ 2)
      atTop (𝓝 0) := by
    simpa only [zero_div] using (tendsto_integral_sq_normRemTriangleStat h).div_const (ε ^ 2)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hlim
  let S : Set (SimpleGraph (Fin n)) := {G | ε ≤ |normRemTriangleStat n h G|}
  refine (le_div_iff₀' (sq_pos_of_pos hε)).2 ?_
  calc ε ^ 2 * (modMeasure n 0 h).real S
      = ∫ _G in S, ε ^ 2 ∂modMeasure n 0 h := by
        simp [integral_const, MeasurableSet.univ, measureReal_restrict_apply, mul_comm]
    _ ≤ ∫ G in S, (normRemTriangleStat n h G) ^ 2 ∂modMeasure n 0 h :=
        setIntegral_mono_on Integrable.of_finite Integrable.of_finite
          MeasurableSet.of_discrete fun G hG ↦ by
            rw [← sq_abs (normRemTriangleStat n h G)]; exact pow_le_pow_left₀ hε.le hG 2
    _ ≤ ∫ G, (normRemTriangleStat n h G) ^ 2 ∂modMeasure n 0 h :=
        setIntegral_le_integral Integrable.of_finite (Eventually.of_forall fun _ ↦ sq_nonneg _)

/-- Unconditional central limit theorem for normalized triangle counts `normTriangleStat n 0 h`
under `modMeasure n 0 h` at $\alpha = 0$, $h \in \mathbb{R}$. -/
theorem tendstoInDistribution_normTriangleStat_zero (h : ℝ) :
    TendstoInDistribution (fun n ↦ normTriangleStat n 0 h) atTop id (fun n ↦ modMeasure n 0 h)
      (gaussianReal 0 (NNReal.mk (3 * erProb h ^ 5 * (1 - erProb h)) (erAsympVar_nonneg h))) := by
  refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge
    (tendstoInDistribution_normLinearTriangleStat h)
    (fun _ ↦ Measurable.of_discrete.aemeasurable) fun ε hε ↦
    (tendsto_measureReal_abs_normRemTriangleStat_ge h hε).congr fun n ↦ ?_
  congr 1; ext G; simp only [Set.mem_ofPred_eq, Real.dist_eq,
    normTriangleStat_zero_eq_linear_add_rem, add_sub_cancel_left]

/-- Unconditional central limit theorem for the integer-part normalized triangle statistic
`normFloorTriangleStat n 0 h` under `modMeasure n 0 h`. -/
theorem tendstoInDistribution_normFloorTriangleStat_zero (h : ℝ) :
    TendstoInDistribution (fun n ↦ normFloorTriangleStat n 0 h) atTop id (fun n ↦ modMeasure n 0 h)
      (gaussianReal 0 (NNReal.mk (3 * erProb h ^ 5 * (1 - erProb h)) (erAsympVar_nonneg h))) := by
  refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge
    (tendstoInDistribution_normTriangleStat_zero h)
    (fun _ ↦ Measurable.of_discrete.aemeasurable) fun ε hε ↦ ?_
  have hlim : Tendsto (fun n : ℕ ↦ Real.sqrt 6 * (1 / (n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_div_natCast 1).const_mul (Real.sqrt 6)
  refine tendsto_const_nhds.congr'
    (((eventually_ge_atTop 1).and (hlim.eventually (gt_mem_nhds hε))).mono fun n ⟨hn, hlt⟩ ↦ ?_)
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hm0 : 0 ≤ ∫ G', fractTriangleRV n G' ∂modMeasure n 0 h :=
    integral_nonneg fun G' ↦ fractTriangleRV_nonneg n G'
  have hm1 : ∫ G', fractTriangleRV n G' ∂modMeasure n 0 h ≤ 1 :=
    (integral_mono Integrable.of_finite (integrable_const 1)
      fun G' ↦ (fractTriangleRV_lt_one n G').le).trans_eq (by simp)
  have hset : {G | ε ≤ dist (normFloorTriangleStat n 0 h G) (normTriangleStat n 0 h G)} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun G hge ↦ ?_
    have habs : |fractTriangleRV n G - ∫ G', fractTriangleRV n G' ∂modMeasure n 0 h| ≤ 1 :=
      abs_le.2 ⟨by linarith [fractTriangleRV_nonneg n G], by linarith [fractTriangleRV_lt_one n G]⟩
    have hdist : dist (normFloorTriangleStat n 0 h G) (normTriangleStat n 0 h G) ≤
        Real.sqrt 6 * (1 / (n : ℝ)) := by
      rw [Real.dist_eq, normTriangleStat_eq_add_fract, sub_add_cancel_left, abs_neg, abs_div,
        abs_mul, abs_of_nonneg (Real.sqrt_nonneg 6), abs_of_pos hn_pos]
      exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left habs (Real.sqrt_nonneg 6)) hn_pos.le).trans_eq (by ring)
    exact not_lt_of_ge hge (hdist.trans_lt hlt)
  simpa only [Set.mem_ofPred_eq] using
    ((congrArg (modMeasure n 0 h).real hset).trans measureReal_empty).symm

/-- Unconditional central limit theorem for `normTriangleStat n 0 h` under the unmodified
edge-triangle measure `edgeTriangleMeasure n 0 h` at $\alpha = 0$. -/
theorem tendstoInDistribution_normTriangleStat_edgeTriangleMeasure_zero (h : ℝ) :
    TendstoInDistribution (fun n ↦ normTriangleStat n 0 h) atTop id
      (fun n ↦ edgeTriangleMeasure n 0 h)
      (gaussianReal 0 (NNReal.mk (3 * erProb h ^ 5 * (1 - erProb h)) (erAsympVar_nonneg h))) := by
  simp_rw [edgeTriangleMeasure_zero_eq_modMeasure_zero]
  exact tendstoInDistribution_normTriangleStat_zero h

/-- Unconditional central limit theorem for `normTriangleStat3p n H₃ β₁ 0 0` under
`modMeasure3p n H₃ β₁ 0 0` for any finite graph `H₃` and any $\beta_1 \in \mathbb{R}$, with the
repaired limiting Gaussian variance
$\frac{1}{2} u^{*2} \partial_{\beta_2} u^* = 3 p(2\beta_1)^5 (1 - p(2\beta_1))$. -/
theorem tendstoInDistribution_normTriangleStat3p_zero_zero {V₃ : Type*} [Fintype V₃]
    (H₃ : SimpleGraph V₃) (β₁ : ℝ) :
    TendstoInDistribution (fun n ↦ normTriangleStat3p n H₃ β₁ 0 0) atTop id
      (fun n ↦ modMeasure3p n H₃ β₁ 0 0)
      (gaussianReal 0 (NNReal.mk (3 * erProb (2 * β₁) ^ 5 * (1 - erProb (2 * β₁)))
        (erAsympVar_nonneg (2 * β₁)))) := by
  have hstat (n : ℕ) : normTriangleStat3p n H₃ β₁ 0 0 = normTriangleStat n 0 (2 * β₁) := by
    funext G
    rw [normTriangleStat3p_def, normTriangleStat_def, modMeasure3p_zero_zero_eq_modMeasure]
  simp_rw [hstat, modMeasure3p_zero_zero_eq_modMeasure]
  exact tendstoInDistribution_normTriangleStat_zero (2 * β₁)

end ErdosRenyiTriangleCLT

/-! ### Section 4: Unconditional disproof of the 3-parameter variance prefactor -/

section ThreeParamVarianceDisproof

/-- Nonnegativity of the scaled quantity $108 p(h)^5 (1 - p(h))$. -/
theorem erClaimedVar3p_nonneg (h : ℝ) : 0 ≤ 108 * erProb h ^ 5 * (1 - erProb h) := by
  linarith [erAsympVar_pos h]

/-- For every finite simple graph $H_3$ and every $\beta_1 \in \mathbb{R}$, the normalized
triangle statistic `normTriangleStat3p n H₃ β₁ 0 0` does not converge in distribution to the
Gaussian law with variance $18 u^{*2} \partial_{\beta_2} u^* = 108 p(2\beta_1)^5 (1 - p(2\beta_1))$
at $(\beta_1, 0, 0)$. -/
theorem not_tendstoInDistribution_normTriangleStat3p_claimed_var {V₃ : Type*} [Fintype V₃]
    (H₃ : SimpleGraph V₃) (β₁ : ℝ) :
    ¬ TendstoInDistribution (fun n ↦ normTriangleStat3p n H₃ β₁ 0 0) atTop id
        (fun n ↦ modMeasure3p n H₃ β₁ 0 0)
        (gaussianReal 0 (NNReal.mk (108 * erProb (2 * β₁) ^ 5 * (1 - erProb (2 * β₁)))
          (erClaimedVar3p_nonneg (2 * β₁)))) := by
  intro hbad
  have hpm := tendsto_nhds_unique
    (tendstoInDistribution_normTriangleStat3p_zero_zero H₃ β₁).tendsto hbad.tendsto
  have hmeas := congrArg ProbabilityMeasure.toMeasure hpm
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at hmeas
  have hv := congrArg NNReal.toReal (gaussianReal_ext_iff.1 hmeas).2
  simp only [NNReal.coe_mk] at hv
  linarith [erAsympVar_pos (2 * β₁)]

/-- Unconditional disproof of the variance prefactor $18 u^{*2} \partial_{\beta_2} u^*$ at
$(\beta_1, \beta_2, \beta_3) = (0, 0, 0)$ (where $u^* = 1/2$, $\partial_{\beta_2} u^* = 3/8$,
$18 u^{*2} \partial_{\beta_2} u^* = 27/16$, and the true limiting variance is $3/64$) for any
finite simple graph $H_3$. -/
theorem not_tendstoInDistribution_normTriangleStat3p_zero_claimed {V₃ : Type*} [Fintype V₃]
    (H₃ : SimpleGraph V₃) :
    ¬ TendstoInDistribution (fun n ↦ normTriangleStat3p n H₃ 0 0 0) atTop id
        (fun n ↦ modMeasure3p n H₃ 0 0 0)
        (gaussianReal 0 (27 / 16 : ℝ≥0)) := by
  have hgen := not_tendstoInDistribution_normTriangleStat3p_claimed_var H₃ 0
  have hv_eq : NNReal.mk (108 * erProb (2 * 0) ^ 5 * (1 - erProb (2 * 0)))
      (erClaimedVar3p_nonneg (2 * 0)) = (27 / 16 : ℝ≥0) := by
    ext; simp [erProb_zero]; norm_num
  rwa [hv_eq] at hgen

/-- Concrete instantiation of the 3-parameter variance counterexample on $H_3 = K_4$
(`⊤ : SimpleGraph (Fin 4)`), which has $q = 6 \in [3, 14]$ edges and satisfies all standing
hypotheses of the 3-parameter theorem at $(\beta_1, \beta_2, \beta_3) = (0, 0, 0)$. -/
theorem not_tendstoInDistribution_normTriangleStat3p_complete_fin_four :
    edgeCount (⊤ : SimpleGraph (Fin 4)) ∈ Set.Icc 3 14 ∧
      TendstoInDistribution (fun n ↦ normTriangleStat3p n (⊤ : SimpleGraph (Fin 4)) 0 0 0)
        atTop id (fun n ↦ modMeasure3p n (⊤ : SimpleGraph (Fin 4)) 0 0 0)
        (gaussianReal 0 (3 / 64 : ℝ≥0)) ∧
      ¬ TendstoInDistribution (fun n ↦ normTriangleStat3p n (⊤ : SimpleGraph (Fin 4)) 0 0 0)
        atTop id (fun n ↦ modMeasure3p n (⊤ : SimpleGraph (Fin 4)) 0 0 0)
        (gaussianReal 0 (27 / 16 : ℝ≥0)) := by
  refine ⟨by rw [edgeCount_top]; decide, ?_,
    not_tendstoInDistribution_normTriangleStat3p_zero_claimed (⊤ : SimpleGraph (Fin 4))⟩
  have htrue := tendstoInDistribution_normTriangleStat3p_zero_zero (⊤ : SimpleGraph (Fin 4)) 0
  have hv_eq : NNReal.mk (3 * erProb (2 * 0) ^ 5 * (1 - erProb (2 * 0)))
      (erAsympVar_nonneg (2 * 0)) = (3 / 64 : ℝ≥0) := by
    ext; simp [erProb_zero]; norm_num
  rwa [hv_eq] at htrue

end ThreeParamVarianceDisproof

end Papers.arxiv_2507_17484
end
