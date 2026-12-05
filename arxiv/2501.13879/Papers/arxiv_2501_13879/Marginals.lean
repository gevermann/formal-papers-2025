module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André F. B. Menezes, Andrew C. Parnell,
   Keefe Murphy, "Finite mixture representations of zero-and-$N$-inflated distributions for
   count-compositional data", arXiv:2501.13879 (v2), https://arxiv.org/abs/2501.13879, DOI:
   https://doi.org/10.1016/j.jmva.2025.105492. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.Probability.Distributions.BetaBinomial.Basic
public import TauCeti.Probability.Distributions.Multinomial.Marginal
public import Papers.arxiv_2501_13879.ZanimDerivation
public import Papers.arxiv_2501_13879.ZanidmDerivation
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Probability.Distributions.DirichletMultinomial.Aggregation

/-!
# Marginal Distributions of $\mathrm{ZANIM}$ and $\mathrm{ZANIDM}$

This module formalizes the univariate coordinate marginal distributions of the
zero-and-$N$-inflated multinomial ($\mathrm{ZANIM}$) and zero-and-$N$-inflated
Dirichlet-multinomial ($\mathrm{ZANIDM}$) laws, their $(2^{d-1} + 1)$-component finite-mixture
structure, closed-form marginal probability mass functions, large-$N$ boundary-point asymptotics,
and $d = 2$ zero-and-$N$-inflated binomial and beta-binomial specializations from
`arXiv:2501.13879v2`, verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_13879.card_marginalMixtureComponents`,
  `Papers.arxiv_2501_13879.map_eval_diracZeroMeasure`, and
  `Papers.arxiv_2501_13879.map_eval_singleCategoryMeasure`.
* `Papers.arxiv_2501_13879.map_eval_zanimMeasure` and
  `Papers.arxiv_2501_13879.zanimMeasure_marginal_real_singleton` (with `_of_eq_zero`,
  `_of_eq_self`, `_of_pos_of_lt`, and `_eq_binomial_of_pos_of_lt`).
* `Papers.arxiv_2501_13879.alphaOtherSum_pos`,
  `Papers.arxiv_2501_13879.alphaMarginalSubsetSum_pos`,
  `Papers.arxiv_2501_13879.map_eval_reducedDirichletMultinomialMeasure_of_mem`,
  `Papers.arxiv_2501_13879.map_eval_reducedDirichletMultinomialMeasure_marginal`, and
  `Papers.arxiv_2501_13879.map_eval_zanidmMeasure`.
* `Papers.arxiv_2501_13879.zanidmMeasure_marginal_real_singleton` (with `_of_eq_zero`,
  `_of_eq_self`, and `_of_pos_of_lt`) and
  `Papers.arxiv_2501_13879.zanidmMarginal_at_N_source_formula_ne_witness`.
* `Papers.arxiv_2501_13879.tendsto_zanimMarginal_zero_atTop`,
  `Papers.arxiv_2501_13879.tendsto_zanimMarginal_self_atTop`,
  `Papers.arxiv_2501_13879.zanimMarginal_tendsto_boundary_counterexample`,
  `Papers.arxiv_2501_13879.tendsto_zanidmMarginal_zero_atTop`, and
  `Papers.arxiv_2501_13879.tendsto_zanidmMarginal_self_atTop`.
* `Papers.arxiv_2501_13879.alphaOtherSum_two`,
  `Papers.arxiv_2501_13879.map_eval_zanimMeasure_two`,
  `Papers.arxiv_2501_13879.map_eval_zanidmMeasure_two`,
  `Papers.arxiv_2501_13879.zanimMeasure_two_real_singleton`,
  `Papers.arxiv_2501_13879.zanidmMeasure_two_real_singleton`,
  `Papers.arxiv_2501_13879.zanimMeasure_marginal_two_real_singleton`, and
  `Papers.arxiv_2501_13879.zanidmMeasure_marginal_two_real_singleton`.

## Source correspondence

* Special cases ($d = 2$, $\mathrm{ZANIB}$ and $\mathrm{ZANIBB}$): Remark 4
  `\label{remark:special_cases}` (`00__main_arXiv.tex` L486–491).
* Marginal subset family $\mathfrak{S}_j$ and $(2^{d-1} + 1)$-component structure:
  `\label{sec:marginal_Y_j}`, Definition 5 `\label{def:set_Sj}` (`00__main_arXiv.tex` L502–528,
  L587–590).
* Marginal PMFs: Proposition 4 (`\label{prop:marginal_yj_zanim}`, `00__main_arXiv.tex` L530–552)
  and Proposition 5 (`\label{prop:marginal_yj_zanidm}`, `00__main_arXiv.tex` L554–580).
* Large-$N$ asymptotics: Remark 5 `\label{remark:prob0_probN}` (`00__main_arXiv.tex` L582–585).

## Formalization notes

* In Proposition 5 (`\label{prop:marginal_yj_zanidm}`, `00__main_arXiv.tex` L564), the $k = N$
  branch prints
  $\eta_d \mathrm{B}(\alpha_j, N + \alpha_s^{(j)}) / \mathrm{B}(\alpha_j, \alpha_s^{(j)})$ instead
  of $\eta_d \mathrm{B}(\alpha_j + N, \alpha_s^{(j)}) / \mathrm{B}(\alpha_j, \alpha_s^{(j)})$
  (`zanidmMarginal_at_N_source_formula_ne_witness`; `Papers/arxiv_2501_13879/README.md`
  `## Formalization Notes`).
* The $N \to \infty$ limits for $\mathrm{ZANIM}$ in Remark 5 (`\label{remark:prob0_probN}`,
  `00__main_arXiv.tex` L582–585) require interior simplex weights $\theta_i > 0$
  (`zanimMarginal_tendsto_boundary_counterexample`).
-/
public section
noncomputable section
namespace Papers.arxiv_2501_13879

open Convexity Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology unitInterval

/-! ### Marginal component count and degenerate-component marginals -/

/-- For $d \ge 2$, the coordinate marginal mixture of $\mathrm{ZANIM}$ or $\mathrm{ZANIDM}$ has
$\lvert \mathfrak{S}_j \rvert + 3 = 2^{d - 1} + 1$ components. -/
theorem card_marginalMixtureComponents {d : ℕ} (hd : 2 ≤ d) (j : Fin d) :
    (marginalZeroSubsets j).card + 3 = 2 ^ (d - 1) + 1 := by
  have h := card_marginalZeroSubsets_add hd j; omega

/-- Projecting $\delta_{\mathbf{0}_d}$ onto coordinate $j$ yields $\delta_0$ on $\mathbb{N}$. -/
@[simp] theorem map_eval_diracZeroMeasure (d : ℕ) (j : Fin d) :
    (diracZeroMeasure d).map (fun y ↦ y j) = Measure.dirac 0 := by
  rw [diracZeroMeasure_def, Measure.map_dirac' (measurable_pi_apply j)]; rfl

/-- Projecting $N\mathbf{e}_d^{(k)}$ onto coordinate $j$ yields $\delta_N$ when $k = j$ and
$\delta_0$ when $k \neq j$. -/
theorem map_eval_singleCategoryMeasure {d : ℕ} (N : ℕ) (k j : Fin d) :
    (singleCategoryMeasure N k).map (fun y ↦ y j) =
      if k = j then Measure.dirac N else Measure.dirac 0 := by
  rw [singleCategoryMeasure_def, Measure.map_dirac' (measurable_pi_apply j)]
  by_cases hkj : k = j <;> simp [hkj]

private lemma map_finset_sum {X Y κ : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (s : Finset κ) (μ : κ → Measure X) {f : X → Y} (hf : Measurable f) :
    (∑ x ∈ s, μ x).map f = ∑ x ∈ s, (μ x).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Measure.map_add _ _ hf, ih, Finset.sum_insert ha]

private lemma map_eval_four_group_mixture {d : ℕ} (N : ℕ) (ζ : Fin d → I) (j : Fin d)
    (μFull : Measure (Fin d → ℕ)) (μRed : Finset (Fin d) → Measure (Fin d → ℕ))
    (hRedMem : ∀ K ∈ zeroInflationSubsets d, j ∈ K →
      (μRed K).map (fun y ↦ y j) = Measure.dirac 0) :
    (ENNReal.ofReal (etaAllZero (zetaReal ζ)) • diracZeroMeasure d +
      (∑ k : Fin d, ENNReal.ofReal (etaSingleActive (zetaReal ζ) k) • singleCategoryMeasure N k) +
      ENNReal.ofReal (etaAllActive (zetaReal ζ)) • μFull +
      ∑ K ∈ zeroInflationSubsets d,
        ENNReal.ofReal (etaSubset (zetaReal ζ) K) • μRed K).map (fun y ↦ y j) =
      ENNReal.ofReal (zetaReal ζ j) • Measure.dirac 0 +
      ENNReal.ofReal (etaSingleActive (zetaReal ζ) j) • Measure.dirac N +
      ENNReal.ofReal (etaAllActive (zetaReal ζ)) • μFull.map (fun y ↦ y j) +
      ∑ S ∈ marginalZeroSubsets j,
        ENNReal.ofReal (etaSubset (zetaReal ζ) S) • (μRed S).map (fun y ↦ y j) := by
  have hf : Measurable (fun y : Fin d → ℕ ↦ y j) := measurable_pi_apply j
  have hζ := zetaReal_mem_Icc ζ
  simp only [Measure.map_add _ _ hf, map_finset_sum _ _ hf, Measure.map_smul _ hf.aemeasurable,
    map_eval_diracZeroMeasure]
  have hSingle : (∑ k : Fin d, ENNReal.ofReal (etaSingleActive (zetaReal ζ) k) •
        (singleCategoryMeasure N k).map (fun y ↦ y j)) =
      ENNReal.ofReal (etaSingleActive (zetaReal ζ) j) • Measure.dirac N +
        (∑ k ∈ Finset.univ.erase j, ENNReal.ofReal (etaSingleActive (zetaReal ζ) k)) •
          Measure.dirac 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), map_eval_singleCategoryMeasure,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finset.sum_smul]
    exact congrArg _ (Finset.sum_congr rfl fun k hk ↦ by
      rw [map_eval_singleCategoryMeasure,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_erase.mp hk).1)])
  have hRedSplit : (∑ K ∈ zeroInflationSubsets d,
        ENNReal.ofReal (etaSubset (zetaReal ζ) K) • (μRed K).map (fun y ↦ y j)) =
      (∑ K ∈ (zeroInflationSubsets d).filter (fun K ↦ j ∈ K),
        ENNReal.ofReal (etaSubset (zetaReal ζ) K)) • Measure.dirac 0 +
      ∑ S ∈ marginalZeroSubsets j,
        ENNReal.ofReal (etaSubset (zetaReal ζ) S) • (μRed S).map (fun y ↦ y j) := by
    rw [marginalZeroSubsets_def,
      ← Finset.sum_filter_add_sum_filter_not (zeroInflationSubsets d) (fun K ↦ j ∈ K),
      Finset.sum_smul]
    exact congrArg (· + _) (Finset.sum_congr rfl fun K hK ↦ by
      rcases Finset.mem_filter.mp hK with ⟨hK0, hjK⟩; rw [hRedMem K hK0 hjK])
  have h0sum : ENNReal.ofReal (etaAllZero (zetaReal ζ)) +
      (∑ k ∈ Finset.univ.erase j, ENNReal.ofReal (etaSingleActive (zetaReal ζ) k)) +
      (∑ K ∈ (zeroInflationSubsets d).filter (fun K ↦ j ∈ K),
        ENNReal.ofReal (etaSubset (zetaReal ζ) K)) = ENNReal.ofReal (zetaReal ζ j) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ etaSingleActive_nonneg hζ k),
      ← ENNReal.ofReal_sum_of_nonneg (fun K _ ↦ etaSubset_nonneg hζ K),
      ← ENNReal.ofReal_add (etaAllZero_nonneg hζ)
        (Finset.sum_nonneg fun k _ ↦ etaSingleActive_nonneg hζ k),
      ← ENNReal.ofReal_add (add_nonneg (etaAllZero_nonneg hζ)
          (Finset.sum_nonneg fun k _ ↦ etaSingleActive_nonneg hζ k))
        (Finset.sum_nonneg fun K _ ↦ etaSubset_nonneg hζ K),
      etaAllZero_add_sum_etaSingleActive_ne_add_mem_eq]
  rw [hSingle, hRedSplit, show ∀ (a b₁ b₂ c d₁ d₂ : Measure ℕ),
    a + (b₁ + b₂) + c + (d₁ + d₂) = (a + b₂ + d₁) + b₁ + c + d₂ by intros; abel,
    ← add_smul, ← add_smul, h0sum]

private lemma dirac_real_singleton_nat (m k : ℕ) :
    (Measure.dirac m).real ({k} : Set ℕ) = if k = m then 1 else 0 := by
  rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton k)]
  by_cases h : k = m <;> simp [h]

private lemma marginalMixture_real_singleton_ite {κ : Type*} {N : ℕ} (hN : 1 ≤ N)
    {c₀ cN cFull : ℝ} (hc₀ : 0 ≤ c₀) (hcN : 0 ≤ cN) (hcFull : 0 ≤ cFull)
    (μFull : Measure ℕ) [IsProbabilityMeasure μFull] (s : Finset κ) (w : κ → ℝ)
    (hw : ∀ x ∈ s, 0 ≤ w x) (ν : κ → Measure ℕ) (hν : ∀ x ∈ s, IsProbabilityMeasure (ν x))
    (hgtFull : ∀ m, N < m → μFull.real {m} = 0)
    (hgtS : ∀ x ∈ s, ∀ m, N < m → (ν x).real {m} = 0) (k : ℕ) :
    (ENNReal.ofReal c₀ • Measure.dirac 0 + ENNReal.ofReal cN • Measure.dirac N +
      ENNReal.ofReal cFull • μFull + ∑ x ∈ s, ENNReal.ofReal (w x) • ν x).real {k} =
      if k = 0 then c₀ + cFull * μFull.real {0} + ∑ x ∈ s, w x * (ν x).real {0}
      else if k = N then cN + cFull * μFull.real {N} + ∑ x ∈ s, w x * (ν x).real {N}
      else if k < N then cFull * μFull.real {k} + ∑ x ∈ s, w x * (ν x).real {k}
      else 0 := by
  simp only [measureReal_def, FunLike.coe_add, FunLike.coe_sum, FunLike.coe_smul,
    Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hf₀ : ENNReal.ofReal c₀ * Measure.dirac (0 : ℕ) {k} ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hfN : ENNReal.ofReal cN * Measure.dirac N {k} ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hfF : ENNReal.ofReal cFull * μFull {k} ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hfS : ∀ x ∈ s, ENNReal.ofReal (w x) * ν x {k} ≠ ⊤ := fun x hx ↦ by
    have _ := hν x hx; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hf₀, hfN⟩, hfF⟩)
      (ENNReal.sum_lt_top.mpr fun x hx ↦ (hfS x hx).lt_top).ne,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hf₀, hfN⟩) hfF, ENNReal.toReal_add hf₀ hfN,
    ENNReal.toReal_sum hfS, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc₀, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hcN, ENNReal.toReal_mul, ENNReal.toReal_ofReal hcFull]
  simp_rw [← measureReal_def, dirac_real_singleton_nat]
  rw [show (∑ x ∈ s, (ENNReal.ofReal (w x) * ν x {k}).toReal) = ∑ x ∈ s, w x * (ν x).real {k} from
    Finset.sum_congr rfl fun x hx ↦ by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw x hx), measureReal_def]]
  by_cases hk0 : k = 0
  · subst k; simp [show (0 : ℕ) ≠ N by omega]
  · by_cases hkN : k = N
    · subst k; simp [hk0]
    · by_cases hlt : k < N
      · simp [hk0, hkN, hlt]
      · simp only [hk0, hkN, hlt, ↓reduceIte, mul_zero, add_zero, zero_add,
          hgtFull k (by omega : N < k)]
        exact Finset.sum_eq_zero fun x hx ↦ by rw [hgtS x hx k (by omega), mul_zero]

/-! ### Marginal distribution of $Y_j$ under $\mathrm{ZANIM}$ -/

private lemma binomial_prob_zero (N : ℕ) : binomial N (0 : I) = Measure.dirac 0 := by
  apply Measure.ext_of_singleton; intro k
  rw [binomial_singleton, Measure.dirac_apply' _ (measurableSet_singleton k)]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk, zero_pow hk]

private lemma binomial_prob_one (N : ℕ) : binomial N (1 : I) = Measure.dirac N := by
  apply Measure.ext_of_singleton; intro k
  rw [binomial_singleton, Measure.dirac_apply' _ (measurableSet_singleton k)]
  by_cases hk : k = N
  · subst hk; simp
  · simp only [Set.mem_singleton_iff, Ne.symm hk, not_false_eq_true, Set.indicator_of_notMem,
      Set.Icc.coe_one, sub_self]
    by_cases hle : k ≤ N
    · rw [zero_pow (by omega : N - k ≠ 0), mul_zero, ENNReal.ofReal_zero]
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hle)]; simp

/-- For $\mathcal{S} \in \mathfrak{S}_j$ and $\theta_i > 0$, the $j$-th cell probability of
`reducedSimplexOrSelf θ S` equals `reducedTheta θ S j`. -/
theorem coe_multinomialCellProbability_reducedSimplexOrSelf_of_mem {d : ℕ}
    {θ : StdSimplex ℝ≥0 (Fin d)} (hθ : ∀ i, 0 < θ.weights i) {j : Fin d}
    {S : Finset (Fin d)} (hS : S ∈ marginalZeroSubsets j) :
    (((reducedSimplexOrSelf θ S).multinomialCellProbability j : I) : ℝ) = reducedTheta θ S j := by
  rcases Finset.mem_filter.mp (marginalZeroSubsets_def j ▸ hS) with ⟨hSK, hjS⟩
  rw [StdSimplex.coe_multinomialCellProbability, reducedSimplexOrSelf_weights_apply hθ
    (nonempty_and_ne_univ_of_mem_zeroInflationSubsets hSK).2 j, reducedThetaZero_of_notMem θ hjS]

/-- Coordinate marginal law of $Y_j$ under $\mathrm{ZANIM}_d[N, \bm{\theta}, \bm{\zeta}]$ for
$d \ge 2$ and strictly positive $\bm{\theta}$: a $(2^{d-1} + 1)$-component mixture of $\delta_0$,
$\delta_N$, $\mathrm{Binomial}[N, \theta_j]$, and reduced binomials over $\mathfrak{S}_j$. -/
theorem map_eval_zanimMeasure {d : ℕ} (hd : 2 ≤ d) (N : ℕ) (θ : StdSimplex ℝ≥0 (Fin d))
    (hθ : ∀ i, 0 < θ.weights i) (ζ : Fin d → I) (j : Fin d) :
    (zanimMeasure N θ ζ).map (fun y ↦ y j) =
      ENNReal.ofReal (zetaReal ζ j) • Measure.dirac 0 +
      ENNReal.ofReal (etaSingleActive (zetaReal ζ) j) • Measure.dirac N +
      ENNReal.ofReal (etaAllActive (zetaReal ζ)) • binomial N (θ.multinomialCellProbability j) +
      ∑ S ∈ marginalZeroSubsets j, ENNReal.ofReal (etaSubset (zetaReal ζ) S) •
        binomial N ((reducedSimplexOrSelf θ S).multinomialCellProbability j) := by
  rw [zanimMeasure_eq_finiteMixture hd N θ hθ ζ, map_eval_four_group_mixture N ζ j
    (multinomialMeasure N θ) (fun K ↦ multinomialMeasure N (reducedSimplexOrSelf θ K))]
  · simp only [map_eval_multinomialMeasure]
  · intro K hK hjK
    rw [map_eval_multinomialMeasure, StdSimplex.multinomialCellProbability_eq_zero_iff.mpr
      (reducedSimplexOrSelf_weights_of_mem hθ
        (nonempty_and_ne_univ_of_mem_zeroInflationSubsets hK).2 hjK), binomial_prob_zero]

private lemma binomial_real_singleton_of_gt {N m : ℕ} (p : I) (hgt : N < m) :
    (binomial N p).real {m} = 0 := by
  have hch : (N.choose m : ℝ) = 0 := by exact_mod_cast Nat.choose_eq_zero_of_lt hgt
  simp [binomial_real_singleton, hch]

/-- Closed-form marginal probability mass function $\Pr[Y_j = k]$ of
$\mathrm{ZANIM}_d[N, \bm{\theta}, \bm{\zeta}]$ for $d \ge 2$, $N \ge 1$, and $\theta_i > 0$. -/
theorem zanimMeasure_marginal_real_singleton {d : ℕ} (hd : 2 ≤ d) {N : ℕ} (hN : 1 ≤ N)
    (θ : StdSimplex ℝ≥0 (Fin d)) (hθ : ∀ i, 0 < θ.weights i) (ζ : Fin d → I) (j : Fin d) (k : ℕ) :
    ((zanimMeasure N θ ζ).map (fun y ↦ y j)).real {k} =
      if k = 0 then
        zetaReal ζ j + etaAllActive (zetaReal ζ) * (1 - (θ.weights j : ℝ)) ^ N +
          ∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S * (1 - reducedTheta θ S j) ^ N
      else if k = N then
        etaSingleActive (zetaReal ζ) j + etaAllActive (zetaReal ζ) * (θ.weights j : ℝ) ^ N +
          ∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S * (reducedTheta θ S j) ^ N
      else if k < N then
        etaAllActive (zetaReal ζ) *
            ((N.choose k : ℝ) * (θ.weights j : ℝ) ^ k * (1 - (θ.weights j : ℝ)) ^ (N - k)) +
          ∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S *
            ((N.choose k : ℝ) * (reducedTheta θ S j) ^ k * (1 - reducedTheta θ S j) ^ (N - k))
      else 0 := by
  have hζ := zetaReal_mem_Icc ζ
  rw [map_eval_zanimMeasure hd N θ hθ ζ j, marginalMixture_real_singleton_ite hN (hζ j).1
    (etaSingleActive_nonneg hζ j) (etaAllActive_nonneg hζ) _ (marginalZeroSubsets j) _
    (fun S _ ↦ etaSubset_nonneg hζ S) _ (fun _ _ ↦ inferInstance)
    (fun _ ↦ binomial_real_singleton_of_gt _) (fun _ _ _ ↦ binomial_real_singleton_of_gt _) k]
  split_ifs
  · rw [binomial_real_zero, StdSimplex.coe_multinomialCellProbability]
    exact congrArg _ (Finset.sum_congr rfl fun S hS ↦ by
      rw [binomial_real_zero, coe_multinomialCellProbability_reducedSimplexOrSelf_of_mem hθ hS])
  · rw [binomial_real_self, StdSimplex.coe_multinomialCellProbability]
    exact congrArg _ (Finset.sum_congr rfl fun S hS ↦ by
      rw [binomial_real_self, coe_multinomialCellProbability_reducedSimplexOrSelf_of_mem hθ hS])
  · rw [binomial_real_singleton, StdSimplex.coe_multinomialCellProbability]
    exact congrArg _ (Finset.sum_congr rfl fun _ hS ↦ by
      rw [binomial_real_singleton,
        coe_multinomialCellProbability_reducedSimplexOrSelf_of_mem hθ hS])
  · rfl

/-- Marginal zero-count probability $\Pr[Y_j = 0]$ under
$\mathrm{ZANIM}_d[N, \bm{\theta}, \bm{\zeta}]$ for $d \ge 2$ and $N \ge 1$. -/
theorem zanimMeasure_marginal_real_singleton_of_eq_zero {d : ℕ} (hd : 2 ≤ d) {N : ℕ} (hN : 1 ≤ N)
    (θ : StdSimplex ℝ≥0 (Fin d)) (hθ : ∀ i, 0 < θ.weights i) (ζ : Fin d → I) (j : Fin d) :
    ((zanimMeasure N θ ζ).map (fun y ↦ y j)).real {0} =
      zetaReal ζ j + etaAllActive (zetaReal ζ) * (1 - (θ.weights j : ℝ)) ^ N +
        ∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S * (1 - reducedTheta θ S j) ^ N := by
  rw [zanimMeasure_marginal_real_singleton hd hN θ hθ ζ j 0]; simp

/-- Marginal $N$-count probability $\Pr[Y_j = N]$ under
$\mathrm{ZANIM}_d[N, \bm{\theta}, \bm{\zeta}]$ for $d \ge 2$ and $N \ge 1$. -/
theorem zanimMeasure_marginal_real_singleton_of_eq_self {d : ℕ} (hd : 2 ≤ d) {N : ℕ} (hN : 1 ≤ N)
    (θ : StdSimplex ℝ≥0 (Fin d)) (hθ : ∀ i, 0 < θ.weights i) (ζ : Fin d → I) (j : Fin d) :
    ((zanimMeasure N θ ζ).map (fun y ↦ y j)).real {N} =
      etaSingleActive (zetaReal ζ) j + etaAllActive (zetaReal ζ) * (θ.weights j : ℝ) ^ N +
        ∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S * (reducedTheta θ S j) ^ N := by
  rw [zanimMeasure_marginal_real_singleton hd hN θ hθ ζ j N]; simp [show N ≠ 0 by omega]

/-- Interior-count marginal probability $\Pr[Y_j = k]$ ($1 \le k \le N - 1$) under
$\mathrm{ZANIM}_d[N, \bm{\theta}, \bm{\zeta}]$ in explicit binomial-coefficient form. -/
theorem zanimMeasure_marginal_real_singleton_of_pos_of_lt {d : ℕ} (hd : 2 ≤ d)
    (θ : StdSimplex ℝ≥0 (Fin d)) (hθ : ∀ i, 0 < θ.weights i) (ζ : Fin d → I) (j : Fin d)
    {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N - 1) :
    ((zanimMeasure N θ ζ).map (fun y ↦ y j)).real {k} =
      etaAllActive (zetaReal ζ) *
          ((N.choose k : ℝ) * (θ.weights j : ℝ) ^ k * (1 - (θ.weights j : ℝ)) ^ (N - k)) +
        ∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S *
          ((N.choose k : ℝ) * (reducedTheta θ S j) ^ k * (1 - reducedTheta θ S j) ^ (N - k)) := by
  rw [zanimMeasure_marginal_real_singleton hd (by omega) θ hθ ζ j k]
  split_ifs <;> first | rfl | omega

/-- Interior-count marginal probability $\Pr[Y_j = k]$ ($1 \le k \le N - 1$) under
$\mathrm{ZANIM}_d[N, \bm{\theta}, \bm{\zeta}]$ expressed directly via `binomial` singleton
masses. -/
theorem zanimMeasure_marginal_real_singleton_eq_binomial_of_pos_of_lt {d : ℕ} (hd : 2 ≤ d)
    (θ : StdSimplex ℝ≥0 (Fin d)) (hθ : ∀ i, 0 < θ.weights i) (ζ : Fin d → I) (j : Fin d)
    {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N - 1) :
    ((zanimMeasure N θ ζ).map (fun y ↦ y j)).real {k} =
      etaAllActive (zetaReal ζ) * (binomial N (θ.multinomialCellProbability j)).real {k} +
        ∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S *
          (binomial N ((reducedSimplexOrSelf θ S).multinomialCellProbability j)).real {k} := by
  rw [zanimMeasure_marginal_real_singleton_of_pos_of_lt hd θ hθ ζ j hk1 hkN,
    binomial_real_singleton, StdSimplex.coe_multinomialCellProbability]
  exact congrArg _ (Finset.sum_congr rfl fun S hS ↦ by
    rw [binomial_real_singleton, coe_multinomialCellProbability_reducedSimplexOrSelf_of_mem hθ hS])

/-! ### Marginal distribution of $Y_j$ under $\mathrm{ZANIDM}$ -/

/-- For $d \ge 2$ and $\alpha_i > 0$, the leave-one-out concentration sum $\alpha_s^{(j)}$ is
strictly positive. -/
theorem alphaOtherSum_pos {d : ℕ} (hd : 2 ≤ d) {α : Fin d → ℝ} (hα : ∀ i, 0 < α i) (j : Fin d) :
    0 < alphaOtherSum α j := by
  rw [alphaOtherSum_def]; refine Finset.sum_pos (fun k _ ↦ hα k) ?_
  rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
    Fintype.card_fin]; omega

/-- For $\mathcal{S} \in \mathfrak{S}_j$ and $\alpha_i > 0$, the marginal reduced concentration sum
$\alpha_s^{\mathcal{S}_j}$ is strictly positive. -/
theorem alphaMarginalSubsetSum_pos {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, 0 < α i) {j : Fin d}
    {S : Finset (Fin d)} (hS : S ∈ marginalZeroSubsets j) :
    0 < alphaMarginalSubsetSum α j S := by
  rcases mem_marginalZeroSubsets_iff.mp hS with ⟨_, hcard, hjS⟩
  have hsub : S ⊆ Finset.univ.erase j := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun hxj ↦ hjS (hxj ▸ hx), Finset.mem_univ x⟩
  rw [alphaMarginalSubsetSum_def]; refine Finset.sum_pos (fun k _ ↦ hα k) ?_
  rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
    Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]; omega

/-- Whenever $j \in \mathcal{K}$ and $\alpha_i > 0$, the $j$-th coordinate marginal of
`reducedDirichletMultinomialMeasure N α K` is $\delta_0$. -/
theorem map_eval_reducedDirichletMultinomialMeasure_of_mem {d : ℕ} (N : ℕ) {α : Fin d → ℝ}
    (hα : ∀ i, 0 < α i) {K : Finset (Fin d)} {j : Fin d} (hj : j ∈ K) :
    (reducedDirichletMultinomialMeasure N α K).map (fun y ↦ y j) = Measure.dirac 0 := by
  rw [reducedDirichletMultinomialMeasure_def]; split_ifs with hne
  · rw [Measure.map_map (measurable_pi_apply j) Measurable.of_discrete,
      show ((fun y : Fin d → ℕ ↦ y j) ∘ zeroExtendCount K) = fun _ ↦ (0 : ℕ) from
        funext fun ySub ↦ zeroExtendCount_of_mem ySub hj]
    have _ := @isProbabilityMeasure_dirichletMultinomialMeasure _ _ hne _ (fun i ↦ hα i.1) N
    rw [Measure.map_const, measure_univ, one_smul]
  · exact map_eval_diracZeroMeasure d j

/-- For $\mathcal{S} \in \mathfrak{S}_j$ and $\alpha_i > 0$, the $j$-th coordinate marginal of
`reducedDirichletMultinomialMeasure N α S` is
`betaBinomialMeasure N (α j) (alphaMarginalSubsetSum α j S)`. -/
theorem map_eval_reducedDirichletMultinomialMeasure_marginal {d : ℕ} (N : ℕ)
    {α : Fin d → ℝ} (hα : ∀ i, 0 < α i) {j : Fin d} {S : Finset (Fin d)}
    (hS : S ∈ marginalZeroSubsets j) :
    (reducedDirichletMultinomialMeasure N α S).map (fun y ↦ y j) =
      betaBinomialMeasure N (α j) (alphaMarginalSubsetSum α j S) := by
  rcases mem_marginalZeroSubsets_iff.mp hS with ⟨_, hcard, hjS⟩
  let ι := {i : Fin d // i ∉ S}
  have hne : Nonempty ι := ⟨⟨j, hjS⟩⟩
  have hnt : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by
    have hc : Sᶜ.card + S.card = d := by rw [add_comm, Finset.card_add_card_compl, Fintype.card_fin]
    have hb : Fintype.card ι = Sᶜ.card := by rw [Fintype.card_subtype]; congr 1; ext i; simp
    omega)
  rw [reducedDirichletMultinomialMeasure_def, dite_eq_left_of_eq_true (eq_true hne),
    Measure.map_map (measurable_pi_apply j) Measurable.of_discrete,
    show ((fun y : Fin d → ℕ ↦ y j) ∘ zeroExtendCount S) = fun ySub : ι → ℕ ↦ ySub ⟨j, hjS⟩ from
      funext fun ySub ↦ zeroExtendCount_of_notMem ySub hjS,
    @map_eval_dirichletMultinomialMeasure ι _ _ hnt (fun i : ι ↦ α i.1) (fun i ↦ hα i.1) N
      ⟨j, hjS⟩, alphaMarginalSubsetSum_def]
  exact congrArg _ (Finset.sum_bij (fun (i : ι) _ ↦ i.1)
    (fun i hi ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_filter.mp hi).2 (Subtype.ext h), Finset.mem_univ _⟩, i.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun k hk ↦ by
      rcases Finset.mem_sdiff.mp hk with ⟨hker, hkS⟩
      exact ⟨⟨k, hkS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun h ↦ (Finset.mem_erase.mp hker).1 (congrArg Subtype.val h)⟩, rfl⟩)
    (fun _ _ ↦ rfl))

/-- Coordinate marginal law of $Y_j$ under $\mathrm{ZANIDM}_d[N, \bm{\alpha}, \bm{\zeta}]$ for
$d \ge 2$ and $\alpha_i > 0$: a $(2^{d-1} + 1)$-component mixture of $\delta_0$, $\delta_N$,
$\mathrm{BetaBinomial}[N, \alpha_j, \alpha_s^{(j)}]$, and reduced beta-binomials over
$\mathfrak{S}_j$. -/
theorem map_eval_zanidmMeasure {d : ℕ} (hd : 2 ≤ d) (N : ℕ) {α : Fin d → ℝ}
    (hα : ∀ i, 0 < α i) (ζ : Fin d → I) (j : Fin d) :
    (zanidmMeasure N α ζ).map (fun y ↦ y j) =
      ENNReal.ofReal (zetaReal ζ j) • Measure.dirac 0 +
      ENNReal.ofReal (etaSingleActive (zetaReal ζ) j) • Measure.dirac N +
      ENNReal.ofReal (etaAllActive (zetaReal ζ)) •
        betaBinomialMeasure N (α j) (alphaOtherSum α j) +
      ∑ S ∈ marginalZeroSubsets j, ENNReal.ofReal (etaSubset (zetaReal ζ) S) •
        betaBinomialMeasure N (α j) (alphaMarginalSubsetSum α j S) := by
  have _ : NeZero d := ⟨by omega⟩
  have _ : Nontrivial (Fin d) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  rw [zanidmMeasure_eq_finiteMixture hd N hα ζ, map_eval_four_group_mixture N ζ j
    (dirichletMultinomialMeasure N α) (fun K ↦ reducedDirichletMultinomialMeasure N α K)
    (fun K _ hjK ↦ map_eval_reducedDirichletMultinomialMeasure_of_mem N hα hjK),
    map_eval_dirichletMultinomialMeasure hα N j,
    show (∑ k with k ≠ j, α k) = alphaOtherSum α j by
      rw [alphaOtherSum_def]
      exact Finset.sum_congr (by ext k; simp [Finset.mem_erase]) fun _ _ ↦ rfl]
  exact congrArg _ (Finset.sum_congr rfl fun S hS ↦
    congrArg (_ • ·) (map_eval_reducedDirichletMultinomialMeasure_marginal N hα hS))

/-! ### Repaired $\mathrm{ZANIDM}$ marginal PMF and $k = N$ source-discrepancy witness -/

private lemma betaBinomialMeasure_real_of_gt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {N m : ℕ}
    (hgt : N < m) : (betaBinomialMeasure N a b).real {m} = 0 := by
  have hch : (N.choose m : ℝ) = 0 := by exact_mod_cast Nat.choose_eq_zero_of_lt hgt
  rw [betaBinomialMeasure_real_singleton ha hb N m, hch, zero_mul, zero_div]

/-- Repaired closed-form marginal probability mass function $\Pr[Y_j = k]$ of
$\mathrm{ZANIDM}_d[N, \bm{\alpha}, \bm{\zeta}]$ for $d \ge 2$, $N \ge 1$, and $\alpha_i > 0$,
with $\mathrm{B}(\alpha_j + N, \alpha_s^{(j)}) / \mathrm{B}(\alpha_j, \alpha_s^{(j)})$ in the
$k = N$ branch. -/
theorem zanidmMeasure_marginal_real_singleton {d : ℕ} (hd : 2 ≤ d) {N : ℕ} (hN : 1 ≤ N)
    {α : Fin d → ℝ} (hα : ∀ i, 0 < α i) (ζ : Fin d → I) (j : Fin d) (k : ℕ) :
    ((zanidmMeasure N α ζ).map (fun y ↦ y j)).real {k} =
      if k = 0 then
        zetaReal ζ j + etaAllActive (zetaReal ζ) *
            (beta (α j) ((N : ℝ) + alphaOtherSum α j) / beta (α j) (alphaOtherSum α j)) +
          ∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S *
            (beta (α j) ((N : ℝ) + alphaMarginalSubsetSum α j S) /
              beta (α j) (alphaMarginalSubsetSum α j S))
      else if k = N then
        etaSingleActive (zetaReal ζ) j + etaAllActive (zetaReal ζ) *
            (beta (α j + (N : ℝ)) (alphaOtherSum α j) / beta (α j) (alphaOtherSum α j)) +
          ∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S *
            (beta (α j + (N : ℝ)) (alphaMarginalSubsetSum α j S) /
              beta (α j) (alphaMarginalSubsetSum α j S))
      else if k < N then
        etaAllActive (zetaReal ζ) * (betaBinomialMeasure N (α j) (alphaOtherSum α j)).real {k} +
          ∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S *
            (betaBinomialMeasure N (α j) (alphaMarginalSubsetSum α j S)).real {k}
      else 0 := by
  have hζ := zetaReal_mem_Icc ζ
  have hb₀ : 0 < alphaOtherSum α j := alphaOtherSum_pos hd hα j
  have _ := isProbabilityMeasure_betaBinomialMeasure (hα j) hb₀ N
  rw [map_eval_zanidmMeasure hd N hα ζ j, marginalMixture_real_singleton_ite hN (hζ j).1
    (etaSingleActive_nonneg hζ j) (etaAllActive_nonneg hζ) _ (marginalZeroSubsets j) _
    (fun S _ ↦ etaSubset_nonneg hζ S) _
    (fun S hS ↦ isProbabilityMeasure_betaBinomialMeasure (hα j)
      (alphaMarginalSubsetSum_pos hα hS) N)
    (fun _ ↦ betaBinomialMeasure_real_of_gt (hα j) hb₀)
    (fun S hS _ ↦ betaBinomialMeasure_real_of_gt (hα j) (alphaMarginalSubsetSum_pos hα hS)) k]
  split_ifs
  · rw [betaBinomialMeasure_real_singleton (hα j) hb₀ N 0]; simp only [Nat.choose_zero_right,
      Nat.cast_one, Nat.cast_zero, add_zero, sub_zero, one_mul, add_comm (alphaOtherSum α j)]
    exact congrArg _ (Finset.sum_congr rfl fun S hS ↦ by
      rw [betaBinomialMeasure_real_singleton (hα j) (alphaMarginalSubsetSum_pos hα hS) N 0]
      simp [add_comm _ (N : ℝ)])
  · rw [betaBinomialMeasure_real_singleton (hα j) hb₀ N N]; simp only [Nat.choose_self,
      Nat.cast_one, sub_self, add_zero, one_mul]
    exact congrArg _ (Finset.sum_congr rfl fun S hS ↦ by
      rw [betaBinomialMeasure_real_singleton (hα j) (alphaMarginalSubsetSum_pos hα hS) N N]; simp)
  · rfl
  · rfl

/-- Marginal zero-count probability $\Pr[Y_j = 0]$ under
$\mathrm{ZANIDM}_d[N, \bm{\alpha}, \bm{\zeta}]$ for $d \ge 2$, $N \ge 1$, and $\alpha_i > 0$. -/
theorem zanidmMeasure_marginal_real_singleton_of_eq_zero {d : ℕ} (hd : 2 ≤ d) {N : ℕ}
    (hN : 1 ≤ N) {α : Fin d → ℝ} (hα : ∀ i, 0 < α i) (ζ : Fin d → I) (j : Fin d) :
    ((zanidmMeasure N α ζ).map (fun y ↦ y j)).real {0} =
      zetaReal ζ j + etaAllActive (zetaReal ζ) *
          (beta (α j) ((N : ℝ) + alphaOtherSum α j) / beta (α j) (alphaOtherSum α j)) +
        ∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S *
          (beta (α j) ((N : ℝ) + alphaMarginalSubsetSum α j S) /
            beta (α j) (alphaMarginalSubsetSum α j S)) := by
  rw [zanidmMeasure_marginal_real_singleton hd hN hα ζ j 0]; simp

/-- Repaired marginal $N$-count probability $\Pr[Y_j = N]$ under
$\mathrm{ZANIDM}_d[N, \bm{\alpha}, \bm{\zeta}]$ for $d \ge 2$, $N \ge 1$, and $\alpha_i > 0$. -/
theorem zanidmMeasure_marginal_real_singleton_of_eq_self {d : ℕ} (hd : 2 ≤ d) {N : ℕ}
    (hN : 1 ≤ N) {α : Fin d → ℝ} (hα : ∀ i, 0 < α i) (ζ : Fin d → I) (j : Fin d) :
    ((zanidmMeasure N α ζ).map (fun y ↦ y j)).real {N} =
      etaSingleActive (zetaReal ζ) j + etaAllActive (zetaReal ζ) *
          (beta (α j + (N : ℝ)) (alphaOtherSum α j) / beta (α j) (alphaOtherSum α j)) +
        ∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S *
          (beta (α j + (N : ℝ)) (alphaMarginalSubsetSum α j S) /
            beta (α j) (alphaMarginalSubsetSum α j S)) := by
  rw [zanidmMeasure_marginal_real_singleton hd hN hα ζ j N]; simp [show N ≠ 0 by omega]

/-- Interior-count marginal probability $\Pr[Y_j = k]$ ($1 \le k \le N - 1$) under
$\mathrm{ZANIDM}_d[N, \bm{\alpha}, \bm{\zeta}]$ for $d \ge 2$ and $\alpha_i > 0$. -/
theorem zanidmMeasure_marginal_real_singleton_of_pos_of_lt {d : ℕ} (hd : 2 ≤ d)
    {α : Fin d → ℝ} (hα : ∀ i, 0 < α i) (ζ : Fin d → I) (j : Fin d)
    {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N - 1) :
    ((zanidmMeasure N α ζ).map (fun y ↦ y j)).real {k} =
      etaAllActive (zetaReal ζ) * (betaBinomialMeasure N (α j) (alphaOtherSum α j)).real {k} +
        ∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S *
          (betaBinomialMeasure N (α j) (alphaMarginalSubsetSum α j S)).real {k} := by
  rw [zanidmMeasure_marginal_real_singleton hd (by omega) hα ζ j k]
  split_ifs <;> first | rfl | omega

/-- Counterexample witness at $d = 2$, $N = 1$, $\bm{\alpha} = (1, 2)$, $\bm{\zeta} = (1/2, 1/2)$,
and $j = 0$: all standing positivity and interior-unit-interval assumptions hold, the true
marginal mass $\Pr[Y_0 = 1]$ under `zanidmMeasure` equals $1/3$, whereas the printed $k = N$
expression with $\mathrm{B}(\alpha_0, N + \alpha_s^{(0)}) / \mathrm{B}(\alpha_0, \alpha_s^{(0)})$
evaluates to $5/12 \neq 1/3$. -/
theorem zanidmMarginal_at_N_source_formula_ne_witness :
    let α : Fin 2 → ℝ := ![1, 2]
    let ζ : Fin 2 → I := fun _ ↦ ⟨1 / 2, by norm_num⟩
    let j : Fin 2 := 0
    let printedAtN : ℝ :=
      etaSingleActive (zetaReal ζ) j + etaAllActive (zetaReal ζ) *
          (beta (α j) ((1 : ℝ) + alphaOtherSum α j) / beta (α j) (alphaOtherSum α j)) +
        ∑ S ∈ marginalZeroSubsets j, etaSubset (zetaReal ζ) S *
          (beta (α j + (1 : ℝ)) (alphaMarginalSubsetSum α j S) /
            beta (α j) (alphaMarginalSubsetSum α j S))
    (∀ i : Fin 2, 0 < α i) ∧ (∀ i : Fin 2, 0 < (ζ i : ℝ) ∧ (ζ i : ℝ) < 1) ∧
      ((zanidmMeasure 1 α ζ).map (fun y ↦ y j)).real {1} = 1 / 3 ∧ printedAtN = 5 / 12 ∧
      printedAtN ≠ ((zanidmMeasure 1 α ζ).map (fun y ↦ y j)).real {1} := by
  intro α ζ j printedAtN
  have hα : ∀ i : Fin 2, 0 < α i := fun i ↦ by fin_cases i <;> simp [α]
  have hother : alphaOtherSum α j = 2 := by
    rw [alphaOtherSum_def, show Finset.univ.erase (0 : Fin 2) = {1} by decide]; simp [α]
  have hb12 : beta 1 2 = 1 / 2 := beta_one_left (by norm_num)
  have hb22 : beta 2 2 = 1 / 6 := by
    have h := beta_add_one_left (a := 1) (b := 2) (by norm_num) (by norm_num); linarith
  have hetaN : etaSingleActive (zetaReal ζ) j = 1 / 4 := by
    rw [etaSingleActive_def, show Finset.univ.erase (0 : Fin 2) = {1} by decide]
    simp only [Finset.prod_singleton, zetaReal_apply, ζ]; norm_num
  have hetaAll : etaAllActive (zetaReal ζ) = 1 / 4 := by
    rw [etaAllActive_def, Fin.prod_univ_two]; simp only [zetaReal_apply, ζ]; norm_num
  have htrue : ((zanidmMeasure 1 α ζ).map (fun y ↦ y j)).real {1} = 1 / 3 := by
    rw [zanidmMeasure_marginal_real_singleton_of_eq_self (by decide) (by decide) hα ζ j,
      marginalZeroSubsets_eq_empty_of_le_two (le_refl 2) j, hetaN, hetaAll, hother]
    simp only [Finset.sum_empty, add_zero, j, α, Matrix.cons_val_zero]; norm_num [hb12, hb22]
  have hprint : printedAtN = 5 / 12 := by
    simp only [printedAtN, marginalZeroSubsets_eq_empty_of_le_two (le_refl 2) j, Finset.sum_empty,
      add_zero, hetaN, hetaAll, hother, j, α, Matrix.cons_val_zero]
    norm_num [hb12, beta_one_left (show (0 : ℝ) < 3 by norm_num)]
  exact ⟨hα, fun _ ↦ by change 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1; norm_num, htrue, hprint,
    by linarith⟩

/-! ### Large-$N$ asymptotics of $\Pr[Y_j = 0]$ and $\Pr[Y_j = N]$ -/

private lemma weights_mem_Ioo_of_pos {d : ℕ} (hd : 2 ≤ d) {θ : StdSimplex ℝ≥0 (Fin d)}
    (hθ : ∀ i, 0 < θ.weights i) (j : Fin d) :
    0 < (θ.weights j : ℝ) ∧ (θ.weights j : ℝ) < 1 := by
  have htot : ∑ i : Fin d, (θ.weights i : ℝ) = 1 := by exact_mod_cast θ.total_of_fintype
  have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ (θ.weights i : ℝ)) (Finset.mem_univ j)
  have hrem : 0 < ∑ i ∈ Finset.univ.erase j, (θ.weights i : ℝ) :=
    Finset.sum_pos (fun i _ ↦ NNReal.coe_pos.mpr (hθ i)) (by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_fin]; omega)
  exact ⟨NNReal.coe_pos.mpr (hθ j), by linarith⟩

private lemma reducedTheta_mem_Ioo_of_mem_marginalZeroSubsets {d : ℕ}
    {θ : StdSimplex ℝ≥0 (Fin d)} (hθ : ∀ i, 0 < θ.weights i) {j : Fin d} {S : Finset (Fin d)}
    (hS : S ∈ marginalZeroSubsets j) :
    0 < reducedTheta θ S j ∧ reducedTheta θ S j < 1 := by
  rcases mem_marginalZeroSubsets_iff.mp hS with ⟨_, hcard, hjS⟩
  rw [reducedTheta_def, one_sub_sum_weights_eq_sum_compl]
  have hjc : j ∈ Sᶜ := Finset.mem_compl.mpr hjS
  have hsplit := Finset.add_sum_erase Sᶜ (fun i ↦ (θ.weights i : ℝ)) hjc
  have hrem : 0 < ∑ i ∈ Sᶜ.erase j, (θ.weights i : ℝ) :=
    Finset.sum_pos (fun i _ ↦ NNReal.coe_pos.mpr (hθ i)) (by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hjc]
      have hadd := Finset.card_add_card_compl S; rw [Fintype.card_fin] at hadd; omega)
  have hden_pos : 0 < ∑ i ∈ Sᶜ, (θ.weights i : ℝ) := by
    have := NNReal.coe_pos.mpr (hθ j); linarith
  exact ⟨div_pos (NNReal.coe_pos.mpr (hθ j)) hden_pos, (div_lt_one hden_pos).mpr (by linarith)⟩

private lemma tendsto_finset_sum_nat {κ : Type*} (s : Finset κ) (f : κ → ℕ → ℝ)
    (h : ∀ x ∈ s, Tendsto (f x) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ∑ x ∈ s, f x N) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (h a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx))

private lemma tendsto_marginal_limit {κ : Type*} (c a : ℝ) (s : Finset κ) (w : κ → ℝ)
    {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) {g : κ → ℕ → ℝ}
    (hg : ∀ x ∈ s, Tendsto (g x) atTop (𝓝 0)) {u : ℕ → ℝ}
    (hev : ∀ N, 1 ≤ N → u N = c + a * f N + ∑ x ∈ s, w x * g x N) :
    Tendsto u atTop (𝓝 c) := by
  refine Tendsto.congr'
    (by filter_upwards [eventually_ge_atTop 1] with N hN using (hev N hN).symm) ?_
  have h1 : Tendsto (fun N ↦ a * f N) atTop (𝓝 0) := by simpa using hf.const_mul a
  have h2 : Tendsto (fun N ↦ ∑ x ∈ s, w x * g x N) atTop (𝓝 0) :=
    tendsto_finset_sum_nat s _ fun x hx ↦ by simpa using (hg x hx).const_mul (w x)
  simpa using (tendsto_const_nhds.add h1).add h2

/-- Under $d \ge 2$ and $\theta_i > 0$, the marginal zero probability $\Pr[Y_j = 0]$ under
$\mathrm{ZANIM}_d[N, \bm{\theta}, \bm{\zeta}]$ converges to $\zeta_j$ as $N \to \infty$. -/
theorem tendsto_zanimMarginal_zero_atTop {d : ℕ} (hd : 2 ≤ d) (θ : StdSimplex ℝ≥0 (Fin d))
    (hθ : ∀ i, 0 < θ.weights i) (ζ : Fin d → I) (j : Fin d) :
    Tendsto (fun N : ℕ ↦ ((zanimMeasure N θ ζ).map (fun y ↦ y j)).real {0})
      atTop (𝓝 (zetaReal ζ j)) := by
  rcases weights_mem_Ioo_of_pos hd hθ j with ⟨hθ0, hθ1⟩
  refine tendsto_marginal_limit _ _ _ _
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith))
    (fun S hS ↦ ?_) (fun _ hN ↦ zanimMeasure_marginal_real_singleton_of_eq_zero hd hN θ hθ ζ j)
  rcases reducedTheta_mem_Ioo_of_mem_marginalZeroSubsets hθ hS with ⟨hr0, hr1⟩
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)

/-- Under $d \ge 2$ and $\theta_i > 0$, the marginal $N$-count probability $\Pr[Y_j = N]$ under
$\mathrm{ZANIM}_d[N, \bm{\theta}, \bm{\zeta}]$ converges to $\eta_N^{(j)}$ as $N \to \infty$. -/
theorem tendsto_zanimMarginal_self_atTop {d : ℕ} (hd : 2 ≤ d) (θ : StdSimplex ℝ≥0 (Fin d))
    (hθ : ∀ i, 0 < θ.weights i) (ζ : Fin d → I) (j : Fin d) :
    Tendsto (fun N : ℕ ↦ ((zanimMeasure N θ ζ).map (fun y ↦ y j)).real {N})
      atTop (𝓝 (etaSingleActive (zetaReal ζ) j)) := by
  rcases weights_mem_Ioo_of_pos hd hθ j with ⟨hθ0, hθ1⟩
  refine tendsto_marginal_limit _ _ _ _ (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1)
    (fun S hS ↦ ?_) (fun _ hN ↦ zanimMeasure_marginal_real_singleton_of_eq_self hd hN θ hθ ζ j)
  rcases reducedTheta_mem_Ioo_of_mem_marginalZeroSubsets hθ hS with ⟨hr0, hr1⟩
  exact tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1

/-- Simplex-boundary counterexample at $d = 2$ for $\bm{\theta} = (0, 1)$
(`StdSimplex.single (1 : Fin 2)`) and $\bm{\zeta} = (1/2, 1/2)$: for every $N \ge 1$,
$\Pr[Y_0 = 0] = 1 \neq 1/2 = \zeta_0$ and $\Pr[Y_1 = N] = 1/2 \neq 1/4 = \eta_N^{(1)}$, so
neither boundary-point limit holds without strict interior simplex weights $\theta_i > 0$. -/
theorem zanimMarginal_tendsto_boundary_counterexample :
    let θ : StdSimplex ℝ≥0 (Fin 2) := StdSimplex.single 1
    let ζ : Fin 2 → I := fun _ ↦ ⟨1 / 2, by norm_num⟩
    (∀ N : ℕ, 1 ≤ N → ((zanimMeasure N θ ζ).map (fun y ↦ y 0)).real {0} = 1) ∧
      ¬ Tendsto (fun N : ℕ ↦ ((zanimMeasure N θ ζ).map (fun y ↦ y 0)).real {0})
          atTop (𝓝 (zetaReal ζ 0)) ∧
      (∀ N : ℕ, 1 ≤ N → ((zanimMeasure N θ ζ).map (fun y ↦ y 1)).real {N} = 1 / 2) ∧
      ¬ Tendsto (fun N : ℕ ↦ ((zanimMeasure N θ ζ).map (fun y ↦ y 1)).real {N})
          atTop (𝓝 (etaSingleActive (zetaReal ζ) 1)) := by
  intro θ ζ
  have hw0 : θ.weights 0 = 0 := Finsupp.single_eq_of_ne (by decide)
  have hw1 : θ.weights 1 = 1 := Finsupp.single_eq_same
  have hcomp_s0 : ∀ N : ℕ, zanimSubsetComponent N θ {0} = multinomialMeasure N θ := fun N ↦ by
    have hpos : 0 < ∑ j ∈ ({0} : Finset (Fin 2))ᶜ, θ.weights j := by
      rw [show ({0} : Finset (Fin 2))ᶜ = {1} by decide, Finset.sum_singleton, hw1]
      exact zero_lt_one
    rw [zanimSubsetComponent_def, dite_eq_left_of_eq_true (eq_true hpos)]
    congr 1; apply StdSimplex.weights_inj.mp; ext j; rw [reducedSimplexOfPos_weights_apply]
    fin_cases j <;> dsimp
    · rw [reducedThetaZero_of_mem θ (by decide), hw0, NNReal.coe_zero]
    · rw [reducedThetaZero_of_notMem θ (by decide), reducedTheta_def, Finset.sum_singleton, hw0,
        hw1]; norm_num
  have hcomp_s1 : ∀ N : ℕ, zanimSubsetComponent N θ {1} = diracZeroMeasure 2 := fun N ↦ by
    have hnot : ¬ 0 < ∑ j ∈ ({1} : Finset (Fin 2))ᶜ, θ.weights j := by
      rw [show ({1} : Finset (Fin 2))ᶜ = {0} by decide, Finset.sum_singleton, hw0]
      exact lt_irrefl 0
    rw [zanimSubsetComponent_def, dite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
  have hq4 : ENNReal.ofReal (1 / 4 : ℝ) + ENNReal.ofReal (1 / 4 : ℝ) =
      ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hmap : ∀ (N : ℕ) (j : Fin 2), (zanimMeasure N θ ζ).map (fun y ↦ y j) =
      ENNReal.ofReal (1 / 2 : ℝ) • binomial N (θ.multinomialCellProbability j) +
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 0 := fun N j ↦ by
    have hsw : ∀ S : Finset (Fin 2), subsetWeight (zetaReal ζ) S = 1 / 4 := fun S ↦ by
      rw [subsetWeight_def, Finset.prod_congr rfl (fun k (_ : k ∈ S) ↦ by rw [zetaReal_apply] :
          ∀ k ∈ S, zetaReal ζ k = (1 / 2 : ℝ)),
        Finset.prod_congr rfl (fun i (_ : i ∈ Sᶜ) ↦ by
          rw [zetaReal_apply]; change 1 - (1 / 2 : ℝ) = 1 / 2; norm_num :
          ∀ i ∈ Sᶜ, 1 - zetaReal ζ i = (1 / 2 : ℝ)),
        Finset.prod_const, Finset.prod_const, ← pow_add, Finset.card_add_card_compl,
        Fintype.card_fin]; norm_num
    rw [zanimMeasure_def, map_finset_sum _ _ (measurable_pi_apply j)]
    change ∑ S ∈ (Finset.univ : Finset (Finset (Fin 2))), _ = _
    rw [show (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, Finset.univ} by decide]
    simp only [Finset.sum_insert (by decide : (∅ : Finset (Fin 2)) ∉ ({({0} : Finset (Fin 2)),
        {1}, Finset.univ} : Finset (Finset (Fin 2)))),
      Finset.sum_insert (by decide : ({0} : Finset (Fin 2)) ∉ ({{1}, Finset.univ} : Finset _)),
      Finset.sum_insert (by decide : ({1} : Finset (Fin 2)) ∉ ({Finset.univ} : Finset _)),
      Finset.sum_singleton, Measure.map_smul _ (measurable_pi_apply j).aemeasurable, hsw,
      zanimSubsetComponent_empty, hcomp_s0, hcomp_s1, zanimSubsetComponent_univ,
      map_eval_multinomialMeasure, map_eval_diracZeroMeasure, ← add_assoc, ← add_smul, hq4]
  have hval0 : ∀ N, 1 ≤ N → ((zanimMeasure N θ ζ).map (fun y ↦ y 0)).real {0} = 1 := fun N _ ↦ by
    rw [hmap N 0, StdSimplex.multinomialCellProbability_eq_zero_iff.mpr hw0, binomial_prob_zero,
      ← add_smul, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.ofReal_one, one_smul,
      dirac_real_singleton_nat]; simp
  have hval1 : ∀ N, 1 ≤ N → ((zanimMeasure N θ ζ).map (fun y ↦ y 1)).real {N} = 1 / 2 :=
    fun N hN ↦ by
      rw [hmap N 1, StdSimplex.multinomialCellProbability_eq_one_iff.mpr hw1, binomial_prob_one,
        measureReal_def]
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton N), Set.mem_singleton_iff,
        show (0 : ℕ) ≠ N by omega, Set.indicator_of_mem, Set.indicator_of_notMem, not_false_eq_true,
        Pi.one_apply, mul_one, mul_zero, add_zero]
      exact ENNReal.toReal_ofReal (by norm_num)
  refine ⟨hval0, fun htend ↦ ?_, hval1, fun htend ↦ ?_⟩
  · have hlim := tendsto_nhds_unique (tendsto_const_nhds.congr'
      (by filter_upwards [eventually_ge_atTop 1] with N hN using (hval0 N hN).symm)) htend
    rw [zetaReal_apply] at hlim; change (1 : ℝ) = 1 / 2 at hlim; norm_num at hlim
  · have hlim := tendsto_nhds_unique (tendsto_const_nhds.congr'
      (by filter_upwards [eventually_ge_atTop 1] with N hN using (hval1 N hN).symm)) htend
    rw [etaSingleActive_def, show Finset.univ.erase (1 : Fin 2) = {0} by decide] at hlim
    simp only [Finset.prod_singleton, zetaReal_apply, ζ] at hlim; norm_num at hlim

private lemma beta_add_nat_div_beta_eq_gamma {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (N : ℕ) :
    beta (a + (N : ℝ)) b / beta a b = (Real.Gamma (a + b) / Real.Gamma a) *
      (Real.Gamma ((N : ℝ) + a) / Real.Gamma ((N : ℝ) + (a + b))) := by
  have hint1 := integral_rpow_mul_one_sub_rpow_betaMeasure (q := (N : ℝ)) (s := 0) ha hb
    (add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg N)) (by simpa using hb)
  rw [show (fun x : ℝ ↦ x ^ (N : ℝ) * (1 - x) ^ (0 : ℝ)) = fun x : ℝ ↦ x ^ N by
    ext x; rw [Real.rpow_natCast, Real.rpow_zero, mul_one], add_zero] at hint1
  rw [← hint1, integral_pow_betaMeasure ha hb N, add_comm a (N : ℝ), add_comm (a + b) (N : ℝ)]; ring

private lemma tendsto_beta_add_nat_left_div_beta_atTop {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun N : ℕ ↦ beta (a + (N : ℝ)) b / beta a b) atTop (𝓝 0) := by
  simp_rw [beta_add_nat_div_beta_eq_gamma ha hb]
  simpa using (Real.tendsto_Gamma_natCast_add_div_Gamma_natCast_add_atTop
    (lt_add_of_pos_right a hb)).const_mul (Real.Gamma (a + b) / Real.Gamma a)

private lemma tendsto_beta_add_nat_right_div_beta_atTop {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun N : ℕ ↦ beta a ((N : ℝ) + b) / beta a b) atTop (𝓝 0) := by
  rw [show (fun N : ℕ ↦ beta a ((N : ℝ) + b) / beta a b) =
    fun N : ℕ ↦ beta (b + (N : ℝ)) a / beta b a from funext fun N ↦ by
      rw [beta_comm a ((N : ℝ) + b), beta_comm a b, add_comm (N : ℝ) b]]
  exact tendsto_beta_add_nat_left_div_beta_atTop hb ha

/-- Under $d \ge 2$ and $\alpha_i > 0$, the marginal zero probability $\Pr[Y_j = 0]$ under
$\mathrm{ZANIDM}_d[N, \bm{\alpha}, \bm{\zeta}]$ converges to $\zeta_j$ as $N \to \infty$. -/
theorem tendsto_zanidmMarginal_zero_atTop {d : ℕ} (hd : 2 ≤ d) {α : Fin d → ℝ}
    (hα : ∀ i, 0 < α i) (ζ : Fin d → I) (j : Fin d) :
    Tendsto (fun N : ℕ ↦ ((zanidmMeasure N α ζ).map (fun y ↦ y j)).real {0})
      atTop (𝓝 (zetaReal ζ j)) :=
  tendsto_marginal_limit _ _ _ _
    (tendsto_beta_add_nat_right_div_beta_atTop (hα j) (alphaOtherSum_pos hd hα j))
    (fun _ hS ↦ tendsto_beta_add_nat_right_div_beta_atTop (hα j) (alphaMarginalSubsetSum_pos hα hS))
    (fun _ hN ↦ zanidmMeasure_marginal_real_singleton_of_eq_zero hd hN hα ζ j)

/-- Under $d \ge 2$ and $\alpha_i > 0$, the marginal $N$-count probability $\Pr[Y_j = N]$ under
$\mathrm{ZANIDM}_d[N, \bm{\alpha}, \bm{\zeta}]$ converges to $\eta_N^{(j)}$ as $N \to \infty$. -/
theorem tendsto_zanidmMarginal_self_atTop {d : ℕ} (hd : 2 ≤ d) {α : Fin d → ℝ}
    (hα : ∀ i, 0 < α i) (ζ : Fin d → I) (j : Fin d) :
    Tendsto (fun N : ℕ ↦ ((zanidmMeasure N α ζ).map (fun y ↦ y j)).real {N})
      atTop (𝓝 (etaSingleActive (zetaReal ζ) j)) :=
  tendsto_marginal_limit _ _ _ _
    (tendsto_beta_add_nat_left_div_beta_atTop (hα j) (alphaOtherSum_pos hd hα j))
    (fun _ hS ↦ tendsto_beta_add_nat_left_div_beta_atTop (hα j) (alphaMarginalSubsetSum_pos hα hS))
    (fun _ hN ↦ zanidmMeasure_marginal_real_singleton_of_eq_self hd hN hα ζ j)

/-! ### Two-category ($d = 2$) zero-and-$N$-inflated binomial and beta-binomial specializations -/

/-- At $d = 2$, the leave-one-out concentration $\alpha_s^{(j)}$ equals $\alpha_{1 - j}$. -/
@[simp] theorem alphaOtherSum_two (α : Fin 2 → ℝ) (j : Fin 2) :
    alphaOtherSum α j = α (1 - j) := by
  fin_cases j <;> dsimp <;> rw [alphaOtherSum_def]
  · rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide]; simp
  · rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide]; simp

/-- When $d = 2$ and $\theta_i > 0$, the coordinate marginal of
$\mathrm{ZANIM}_2[N, \bm{\theta}, \bm{\zeta}]$ is the three-component zero-and-$N$-inflated
binomial law. -/
theorem map_eval_zanimMeasure_two (N : ℕ) (θ : StdSimplex ℝ≥0 (Fin 2)) (hθ : ∀ i, 0 < θ.weights i)
    (ζ : Fin 2 → I) (j : Fin 2) : (zanimMeasure N θ ζ).map (fun y ↦ y j) =
      ENNReal.ofReal (zetaReal ζ j) • Measure.dirac 0 +
      ENNReal.ofReal (etaSingleActive (zetaReal ζ) j) • Measure.dirac N +
      ENNReal.ofReal (etaAllActive (zetaReal ζ)) • binomial N (θ.multinomialCellProbability j) := by
  rw [map_eval_zanimMeasure (le_refl 2) N θ hθ ζ j,
    marginalZeroSubsets_eq_empty_of_le_two (le_refl 2) j, Finset.sum_empty, add_zero]

/-- When $d = 2$ and $\alpha_i > 0$, the coordinate marginal of
$\mathrm{ZANIDM}_2[N, \bm{\alpha}, \bm{\zeta}]$ is the three-component zero-and-$N$-inflated
beta-binomial law. -/
theorem map_eval_zanidmMeasure_two (N : ℕ) {α : Fin 2 → ℝ} (hα : ∀ i, 0 < α i) (ζ : Fin 2 → I)
    (j : Fin 2) : (zanidmMeasure N α ζ).map (fun y ↦ y j) =
      ENNReal.ofReal (zetaReal ζ j) • Measure.dirac 0 +
      ENNReal.ofReal (etaSingleActive (zetaReal ζ) j) • Measure.dirac N +
      ENNReal.ofReal (etaAllActive (zetaReal ζ)) • betaBinomialMeasure N (α j) (α (1 - j)) := by
  rw [map_eval_zanidmMeasure (le_refl 2) N hα ζ j, alphaOtherSum_two,
    marginalZeroSubsets_eq_empty_of_le_two (le_refl 2) j, Finset.sum_empty, add_zero]

/-- Specialization of Theorem 1 to $d = 2$: joint $\mathrm{ZANIB}$
PMF on $\mathbb{N}^2$ with the empty $\mathfrak{K}$-sum discarded. -/
theorem zanimMeasure_two_real_singleton (N : ℕ) (θ : StdSimplex ℝ≥0 (Fin 2))
    (hθ : ∀ i, 0 < θ.weights i) (ζ : Fin 2 → I) (y : Fin 2 → ℕ) :
    (zanimMeasure N θ ζ).real {y} =
      (if ∑ j, y j = N then
        etaAllActive (zetaReal ζ) *
          ((Nat.multinomial Finset.univ y : ℝ) * ∏ j, (θ.weights j : ℝ) ^ y j) +
        ∑ j : Fin 2, etaSingleActive (zetaReal ζ) j *
          (if ∑ k ∈ Finset.univ.erase j, y k = 0 then 1 else 0)
      else 0) +
      etaAllZero (zetaReal ζ) * ∏ j : Fin 2, (if y j = 0 then 1 else 0) := by
  rw [zanimMeasure_real_singleton (le_refl 2) N θ hθ ζ y,
    zeroInflationSubsets_eq_empty_of_le_two (le_refl 2), Finset.sum_empty, add_zero]

/-- Specialization of Theorem 2 to $d = 2$: joint $\mathrm{ZANIBB}$
PMF on $\mathbb{N}^2$ with the empty $\mathfrak{K}$-sum discarded. -/
theorem zanidmMeasure_two_real_singleton (N : ℕ) {α : Fin 2 → ℝ} (hα : ∀ i, 0 < α i)
    (ζ : Fin 2 → I) (y : Fin 2 → ℕ) :
    (zanidmMeasure N α ζ).real {y} =
      (if ∑ j, y j = N then
        etaAllActive (zetaReal ζ) *
          ((Real.Gamma (alphaSum α) * Real.Gamma ((N : ℝ) + 1) /
              Real.Gamma ((N : ℝ) + alphaSum α)) *
            ∏ j : Fin 2, (Real.Gamma ((y j : ℝ) + α j) /
              (Real.Gamma (α j) * Real.Gamma ((y j : ℝ) + 1)))) +
        ∑ j : Fin 2, etaSingleActive (zetaReal ζ) j *
          (if ∑ k ∈ Finset.univ.erase j, y k = 0 then 1 else 0)
      else 0) +
      etaAllZero (zetaReal ζ) * ∏ j : Fin 2, (if y j = 0 then 1 else 0) := by
  have hζ := zetaReal_mem_Icc ζ
  have _ := isProbabilityMeasure_dirichletMultinomialMeasure hα N
  rw [zanidmMeasure_eq_finiteMixture (le_refl 2) N hα ζ,
    zeroInflationSubsets_eq_empty_of_le_two (le_refl 2), Finset.sum_empty, add_zero]
  have h0_ne : ENNReal.ofReal (etaAllZero (zetaReal ζ)) * diracZeroMeasure 2 {y} ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hS_ne : ∀ j ∈ (Finset.univ : Finset (Fin 2)),
      ENNReal.ofReal (etaSingleActive (zetaReal ζ) j) * singleCategoryMeasure N j {y} ≠ ⊤ :=
    fun _ _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hSum_ne : (∑ j : Fin 2,
      ENNReal.ofReal (etaSingleActive (zetaReal ζ) j) * singleCategoryMeasure N j {y}) ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun j hj ↦ (hS_ne j hj).lt_top).ne
  have hF_ne : ENNReal.ofReal (etaAllActive (zetaReal ζ)) *
      dirichletMultinomialMeasure N α {y} ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  simp only [measureReal_def, FunLike.coe_add, FunLike.coe_sum, FunLike.coe_smul,
    Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨h0_ne, hSum_ne⟩) hF_ne,
    ENNReal.toReal_add h0_ne hSum_ne, ENNReal.toReal_sum hS_ne,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (etaAllZero_nonneg hζ),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (etaAllActive_nonneg hζ)]
  simp_rw [← measureReal_def]
  rw [show (∑ j : Fin 2,
      (ENNReal.ofReal (etaSingleActive (zetaReal ζ) j) *
        singleCategoryMeasure N j {y}).toReal) =
      ∑ j : Fin 2, etaSingleActive (zetaReal ζ) j * (singleCategoryMeasure N j).real {y} from
    Finset.sum_congr rfl fun j _ ↦ by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (etaSingleActive_nonneg hζ j), measureReal_def]]
  have hzero : (diracZeroMeasure 2).real {y} = ∏ j : Fin 2, (if y j = 0 then (1 : ℝ) else 0) := by
    rw [diracZeroMeasure_real_singleton, Fin.prod_univ_two]
    by_cases hy0 : y 0 = 0 <;> by_cases hy1 : y 1 = 0 <;>
      simp [funext_iff, Fin.forall_fin_two, hy0, hy1]
  have hsingle (j : Fin 2) : (singleCategoryMeasure N j).real {y} =
      if ∑ i, y i = N then (if ∑ k ∈ Finset.univ.erase j, y k = 0 then 1 else 0) else 0 := by
    rw [singleCategoryMeasure_real_singleton]
    rcases (by fin_cases j <;> [left; right] <;> rfl : j = 0 ∨ j = 1) with rfl | rfl
    · rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sum_singleton,
        Fin.sum_univ_two]
      by_cases h0 : y 0 = N <;> by_cases h1 : y 1 = 0 <;>
        simp [funext_iff, Fin.forall_fin_two, h0, h1]
    · rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.sum_singleton,
        Fin.sum_univ_two]
      by_cases h0 : y 0 = 0 <;> by_cases h1 : y 1 = N <;>
        simp [funext_iff, Fin.forall_fin_two, h0, h1]
  rw [hzero, dirichletMultinomialMeasure_real_singleton hα N y]
  simp_rw [hsingle]
  by_cases hyN : ∑ j, y j = N
  · simp only [hyN, ↓reduceIte]
    have hdm : ((N.factorial : ℝ) / ∏ i : Fin 2, ((y i).factorial : ℝ)) *
          (Real.Gamma (∑ i, α i) / Real.Gamma ((∑ i, α i) + (N : ℝ)) *
            ∏ i : Fin 2, (Real.Gamma (α i + (y i : ℝ)) / Real.Gamma (α i))) =
        (Real.Gamma (alphaSum α) * Real.Gamma ((N : ℝ) + 1) /
            Real.Gamma ((N : ℝ) + alphaSum α)) *
          ∏ j : Fin 2, (Real.Gamma ((y j : ℝ) + α j) /
            (Real.Gamma (α j) * Real.Gamma ((y j : ℝ) + 1))) := by
      rw [← Real.Gamma_nat_eq_factorial N,
        Finset.prod_congr rfl fun i _ ↦ (Real.Gamma_nat_eq_factorial (y i)).symm,
        show (∏ i : Fin 2, Real.Gamma ((y i : ℝ) + α i) /
            (Real.Gamma (α i) * Real.Gamma ((y i : ℝ) + 1))) =
          (∏ i : Fin 2, Real.Gamma (α i + (y i : ℝ)) / Real.Gamma (α i)) /
            ∏ i : Fin 2, Real.Gamma ((y i : ℝ) + 1) by
          rw [← Finset.prod_div_distrib]
          exact Finset.prod_congr rfl fun i _ ↦ by rw [div_div, add_comm],
        ← alphaSum_def α, add_comm (N : ℝ) (alphaSum α)]
      ring
    rw [hdm]; ring
  · simp only [hyN, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero, zero_add]

/-- Closed-form univariate $\mathrm{ZANIB}$ marginal PMF $\Pr[Y_j = k]$ for $d = 2$ and $N \ge
1$. -/
theorem zanimMeasure_marginal_two_real_singleton {N : ℕ} (hN : 1 ≤ N)
    (θ : StdSimplex ℝ≥0 (Fin 2)) (hθ : ∀ i, 0 < θ.weights i) (ζ : Fin 2 → I)
    (j : Fin 2) (k : ℕ) :
    ((zanimMeasure N θ ζ).map (fun y ↦ y j)).real {k} =
      if k = 0 then
        zetaReal ζ j + etaAllActive (zetaReal ζ) * (1 - (θ.weights j : ℝ)) ^ N
      else if k = N then
        etaSingleActive (zetaReal ζ) j + etaAllActive (zetaReal ζ) * (θ.weights j : ℝ) ^ N
      else if k < N then
        etaAllActive (zetaReal ζ) *
          ((N.choose k : ℝ) * (θ.weights j : ℝ) ^ k * (1 - (θ.weights j : ℝ)) ^ (N - k))
      else 0 := by
  rw [zanimMeasure_marginal_real_singleton (le_refl 2) hN θ hθ ζ j k,
    marginalZeroSubsets_eq_empty_of_le_two (le_refl 2) j]
  simp only [Finset.sum_empty, add_zero]

/-- Closed-form univariate $\mathrm{ZANIBB}$ marginal PMF $\Pr[Y_j = k]$ for $d = 2$ and
$N \ge 1$. -/
theorem zanidmMeasure_marginal_two_real_singleton {N : ℕ} (hN : 1 ≤ N)
    {α : Fin 2 → ℝ} (hα : ∀ i, 0 < α i) (ζ : Fin 2 → I) (j : Fin 2) (k : ℕ) :
    ((zanidmMeasure N α ζ).map (fun y ↦ y j)).real {k} =
      if k = 0 then
        zetaReal ζ j + etaAllActive (zetaReal ζ) *
          (beta (α j) ((N : ℝ) + α (1 - j)) / beta (α j) (α (1 - j)))
      else if k = N then
        etaSingleActive (zetaReal ζ) j + etaAllActive (zetaReal ζ) *
          (beta (α j + (N : ℝ)) (α (1 - j)) / beta (α j) (α (1 - j)))
      else if k < N then
        etaAllActive (zetaReal ζ) * (betaBinomialMeasure N (α j) (α (1 - j))).real {k}
      else 0 := by
  rw [zanidmMeasure_marginal_real_singleton (le_refl 2) hN hα ζ j k,
    marginalZeroSubsets_eq_empty_of_le_two (le_refl 2) j, alphaOtherSum_two]
  simp only [Finset.sum_empty, add_zero]

end Papers.arxiv_2501_13879
