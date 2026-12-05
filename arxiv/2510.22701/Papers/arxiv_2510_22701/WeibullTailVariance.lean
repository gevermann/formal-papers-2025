module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ahlberg, Maria Deijfen, Tiffany Y.
   Y. Lo, "Gaussian and non-Gaussian fluctuations in mean field stable matchings",
   arXiv:2510.22701v2, https://arxiv.org/abs/2510.22701. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Independence.PositiveAssociation
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2510_22701.Defs
public import Papers.arxiv_2510_22701.ExpConcentration
public import Papers.arxiv_2510_22701.IncompleteBeta

import PaperLib.Statistics.Dependence.Correlation
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Tail Variance Bounds and Positive Covariance for Weibull Matched Costs

Three-part Weibull matching cost decomposition, $L^p$ integrability, variance asymptotics for the
cheapest matched edges $W_{n,1}$, uniform variance upper bounds for the most expensive matched
edges $W_{n,3}$, positive association of $(\widetilde{Y}_k)_{k \in \mathbb{N}}$, non-negative
pairwise covariances among $(W_{n,1}, W_{n,2}, W_{n,3})$, and variance sandwich bounds proved
under standard Lean axioms (`arXiv:2510.22701v2`).

## Main declarations

* `Papers.arxiv_2510_22701.memLp_weibullMatchedCost`,
  `Papers.arxiv_2510_22701.memLp_cheapCost`,
  `Papers.arxiv_2510_22701.memLp_bulkCost_p`,
  `Papers.arxiv_2510_22701.memLp_expensiveCost`,
  `Papers.arxiv_2510_22701.sum_weibullMatchedCost_eq_cheap_add_bulk_add_expensive`:
  $L^p$ membership for finite $p$ and three-part decomposition
  $\sum_{k=1}^n \widetilde{Y}_k = W_{n,1} + W_{n,2} + W_{n,3}$.
* `Papers.arxiv_2510_22701.tendsto_variance_cheapCost_div`,
  `Papers.arxiv_2510_22701.variance_cheapCost_isLittleO`,
  `Papers.arxiv_2510_22701.tendsto_variance_cheapCost_zero`:
  negligibility $\mathrm{Var}(W_{n,1}) = o(n^{1 - 2/d})$ for $d > 1$ and vanishing variance for
  $1 < d \le 2$.
* `Papers.arxiv_2510_22701.integral_expMatchedCost_mul_eq`,
  `Papers.arxiv_2510_22701.expMean_sub_le`,
  `Papers.arxiv_2510_22701.integral_sq_expMatchedCost_sub_le`,
  `Papers.arxiv_2510_22701.sum_expStepMean_Icc_eq`,
  `Papers.arxiv_2510_22701.sum_expStepMean_Icc_le`,
  `Papers.arxiv_2510_22701.covariance_weibullMatchedCost_sub_le`,
  `Papers.arxiv_2510_22701.variance_expensiveCost_le`:
  product-moment identity, harmonic tail estimates, pairwise covariance bound, and
  $\mathrm{Var}(W_{n,3}) \le C \kappa^{2(1 - 1/d)}$ for $d > 1$.
* `Papers.arxiv_2510_22701.isPosAssociated_weibullMatchedCost`,
  `Papers.arxiv_2510_22701.covariance_weibullMatchedCost_nonneg`,
  `Papers.arxiv_2510_22701.covariance_cheapCost_bulkCost_nonneg`,
  `Papers.arxiv_2510_22701.covariance_cheapCost_expensiveCost_nonneg`,
  `Papers.arxiv_2510_22701.covariance_bulkCost_expensiveCost_nonneg`,
  `Papers.arxiv_2510_22701.variance_bulkCost_le_variance_sum`,
  `Papers.arxiv_2510_22701.variance_sum_le_sq_sum_sqrt`:
  positive association, non-negative covariances, and Cauchy–Schwarz variance bounds.

## Source correspondence

Corresponds to `matching_rev_11092026.tex` (`arXiv:2510.22701v2`):
* Section 3 equation (3.3):
  `sum_weibullMatchedCost_eq_cheap_add_bulk_add_expensive`.
* Section 4 Lemma 4.3 (`\label{LFv}`, equation `\label{v1}`) and Remark on line 780:
  `tendsto_variance_cheapCost_div`, `variance_cheapCost_isLittleO`,
  `tendsto_variance_cheapCost_zero`.
* Section 4 global $O(\kappa^{2(1 - 1/d)})$ expensive-edge variance bound:
  `integral_expMatchedCost_mul_eq`, `expMean_sub_le`, `integral_sq_expMatchedCost_sub_le`,
  `sum_expStepMean_Icc_eq`, `sum_expStepMean_Icc_le`, `covariance_weibullMatchedCost_sub_le`, and
  `variance_expensiveCost_le` (providing the global $O(\kappa^{2(1 - 1/d)})$ bound, while the
  sharper Lemma 4.4 `\label{LvarL}` and Lemma 4.5 `\label{Lexed}` bounds live in
  `Papers/arxiv_2510_22701/WeibullExpensiveVariance.lean`).
* Section 4 equations (4.10)–(4.11):
  `isPosAssociated_weibullMatchedCost`, `covariance_cheapCost_bulkCost_nonneg`,
  `covariance_cheapCost_expensiveCost_nonneg`, `covariance_bulkCost_expensiveCost_nonneg`,
  `variance_bulkCost_le_variance_sum`, `variance_sum_le_sq_sum_sqrt`.
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_22701
open scoped Papers.arxiv_2510_22701

/-! ### Three-Part Weibull Cost Decomposition and `MemLp` Integrability -/

/-- Measurability of the cheap-edge Weibull cost `cheapCost d α`. -/
theorem measurable_cheapCost {n : ℕ} (d α : ℝ) : Measurable (cheapCost (n := n) d α) := by
  rw [funext (cheapCost_def d α)]
  exact Finset.measurable_sum _ fun k _ ↦ measurable_weibullMatchedCost d k

/-- Measurability of the bulk-edge Weibull cost `bulkCost d α κ`. -/
theorem measurable_bulkCost_weibull {n : ℕ} (d α : ℝ) (κ : ℕ) :
    Measurable (bulkCost (n := n) d α κ) := by
  rw [funext (bulkCost_def d α κ)]
  exact Finset.measurable_sum _ fun k _ ↦ measurable_weibullMatchedCost d k

/-- Measurability of the expensive-edge Weibull cost `expensiveCost d κ`. -/
theorem measurable_expensiveCost {n : ℕ} (d : ℝ) (κ : ℕ) :
    Measurable (expensiveCost (n := n) d κ) := by
  rw [funext (expensiveCost_def d κ)]
  exact Finset.measurable_sum _ fun k _ ↦ measurable_weibullMatchedCost d k

/-- Finite-exponent $L^p$ integrability of each Weibull$(d)$ matched edge cost $\widetilde{Y}_k$
under `expResampleMeasure n` for $d > 0$ and $p \neq \infty$. -/
theorem memLp_weibullMatchedCost {d : ℝ} (hd : 0 < d) (n k : ℕ) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (weibullMatchedCost (n := n) d k) p (expResampleMeasure n) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · exact memLp_zero_iff_aestronglyMeasurable.mpr
      (measurable_weibullMatchedCost d k).aestronglyMeasurable
  · have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    have hint : Integrable (fun ω ↦ ‖weibullMatchedCost (n := n) d k ω‖ ^ p.toReal)
        (expResampleMeasure n) := by
      refine (integrable_weibullMatchedCost_rpow hpos hd k).congr ?_
      filter_upwards [ae_nonneg_expMatchedCost (n := n) k] with ω hω
      rw [Real.norm_of_nonneg (by rw [weibullMatchedCost_def]; exact Real.rpow_nonneg hω _)]
    have h1 : MemLp (fun ω ↦ ‖weibullMatchedCost (n := n) d k ω‖ ^ p.toReal) (p / p)
        (expResampleMeasure n) := by
      rw [ENNReal.div_self hp0 hp]; exact memLp_one_iff_integrable.mpr hint
    exact (memLp_norm_rpow_iff (measurable_weibullMatchedCost d k).aestronglyMeasurable hp0 hp).mp
      h1

/-- Finite-exponent $L^p$ integrability of the cheap-edge Weibull cost $W_{n,1}$. -/
theorem memLp_cheapCost {d : ℝ} (hd : 0 < d) (α : ℝ) (n : ℕ) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (cheapCost (n := n) d α) p (expResampleMeasure n) := by
  rw [funext (cheapCost_def d α)]
  exact memLp_finsetSum _ fun k _ ↦ memLp_weibullMatchedCost hd n k p hp

/-- Finite-exponent $L^p$ integrability of the bulk-edge Weibull cost $W_{n,2}$. -/
theorem memLp_bulkCost_p {d : ℝ} (hd : 0 < d) (α : ℝ) (n κ : ℕ) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (bulkCost (n := n) d α κ) p (expResampleMeasure n) := by
  rw [funext (bulkCost_def d α κ)]
  exact memLp_finsetSum _ fun k _ ↦ memLp_weibullMatchedCost hd n k p hp

/-- Finite-exponent $L^p$ integrability of the expensive-edge Weibull cost $W_{n,3}$. -/
theorem memLp_expensiveCost {d : ℝ} (hd : 0 < d) (n κ : ℕ) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (expensiveCost (n := n) d κ) p (expResampleMeasure n) := by
  rw [funext (expensiveCost_def d κ)]
  exact memLp_finsetSum _ fun k _ ↦ memLp_weibullMatchedCost hd n k p hp

/-- Three-part decomposition of the total Weibull$(d)$ matched edge cost into cheap, bulk, and
expensive contributions whenever $1 \le \lambda_n$, $\lambda_n - 1 \le m_n$, and $m_n \le n$. -/
theorem sum_weibullMatchedCost_eq_cheap_add_bulk_add_expensive {n κ : ℕ} (d α : ℝ)
    (hlam1 : 1 ≤ lambdaCutoff α n) (hlam_bulk : lambdaCutoff α n - 1 ≤ bulkCutoff n κ)
    (hbulk_n : bulkCutoff n κ ≤ n) (ω : ExpResampleSample n) :
    ∑ k ∈ Finset.Icc 1 n, weibullMatchedCost d k ω =
      cheapCost d α ω + bulkCost d α κ ω + expensiveCost d κ ω := by
  have hAB : Disjoint (Finset.Icc 1 (lambdaCutoff α n - 1))
      (Finset.Icc (lambdaCutoff α n) (bulkCutoff n κ)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2; rw [Finset.mem_Icc] at hk1 hk2; omega
  have hABC : Disjoint
      (Finset.Icc 1 (lambdaCutoff α n - 1) ∪ Finset.Icc (lambdaCutoff α n) (bulkCutoff n κ))
      (Finset.Icc (bulkCutoff n κ + 1) n) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [Finset.mem_union, Finset.mem_Icc] at hk1 hk2; omega
  have hunion : Finset.Icc 1 n =
      (Finset.Icc 1 (lambdaCutoff α n - 1) ∪ Finset.Icc (lambdaCutoff α n) (bulkCutoff n κ)) ∪
        Finset.Icc (bulkCutoff n κ + 1) n := by
    ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [cheapCost_def, bulkCost_def, expensiveCost_def, hunion, Finset.sum_union hABC,
    Finset.sum_union hAB]

/-! ### Cumulative Exponential Second Moments, Concave Jensen, and Lemma 4.3 -/

private lemma integrable_finset_sum_fun {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    rw [integral_add (hf a (Finset.mem_cons_self a s))
      (integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

private lemma indepFun_expMatchedCost_expStep {n a i : ℕ} (hai : a < i) (hin : i ≤ n) :
    IndepFun (expMatchedCost (n := n) a) (expStep (n := n) i) (expResampleMeasure n) := by
  let i₀ : Fin n := ⟨i - 1, by omega⟩
  let S : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ u.1 + 1 ≤ a
  let T : Finset (Fin n) := {i₀}
  have hST : Disjoint S T := by
    rw [Finset.disjoint_singleton_right, Finset.mem_filter]
    rintro ⟨_, hu⟩; change i - 1 + 1 ≤ a at hu; omega
  have hind := (iIndepFun_expStep n).indepFun_finset S T hST
    (fun u ↦ measurable_expStep (u.1 + 1))
  let φ : (S → ℝ) → ℝ := fun f ↦ ∑ u : S, f u
  let ψ : (T → ℝ) → ℝ := fun g ↦ g ⟨i₀, Finset.mem_singleton_self i₀⟩
  have hcomp := hind.comp (Finset.measurable_sum Finset.univ fun u _ ↦ measurable_pi_apply u)
    (measurable_pi_apply ⟨i₀, Finset.mem_singleton_self i₀⟩)
  have hleft : (φ ∘ fun ω (u : S) ↦ expStep (n := n) (u.1.1 + 1) ω) =
      expMatchedCost (n := n) a := by
    funext ω; simp only [Function.comp_apply, φ]
    rw [Finset.sum_coe_sort S (fun u ↦ expStep (n := n) (u.1 + 1) ω), expMatchedCost_def]
    refine Finset.sum_bij (fun u _ ↦ u.1 + 1)
      (fun u hu ↦ Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_filter.mp hu).2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by omega)) (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
    rw [Finset.mem_Icc] at hm
    refine ⟨⟨m - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩ <;>
      (dsimp; omega)
  have hright : (ψ ∘ fun ω (v : T) ↦ expStep (n := n) (v.1.1 + 1) ω) = expStep (n := n) i := by
    funext ω; simp only [Function.comp_apply, ψ, i₀]; rw [show i - 1 + 1 = i by omega]
  rwa [hleft, hright] at hcomp

private lemma memLp_two_expStep (n k : ℕ) :
    MemLp (expStep (n := n) k) 2 (expResampleMeasure n) :=
  (memLp_two_iff_integrable_sq (measurable_expStep k).aestronglyMeasurable).mpr
    (integrable_pow_expStep n k 2)

private lemma memLp_two_expMatchedCost (n k : ℕ) :
    MemLp (expMatchedCost (n := n) k) 2 (expResampleMeasure n) := by
  rw [funext (expMatchedCost_def k)]
  exact memLp_finsetSum _ fun i _ ↦ memLp_two_expStep n i

private lemma variance_expStep_eq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    Var[expStep (n := n) k; expResampleMeasure n] = (((n - k + 1 : ℕ) : ℝ) ^ 4)⁻¹ := by
  rw [variance_eq_integral (measurable_expStep k).aemeasurable, integral_expStep n k]
  exact integral_sub_mean_sq_expStep hk1 hkn

private lemma variance_expMatchedCost {n m : ℕ} (hmn : m ≤ n) :
    Var[expMatchedCost (n := n) m; expResampleMeasure n] =
      ∑ i ∈ Finset.Icc 1 m, (((n - i + 1 : ℕ) : ℝ) ^ 4)⁻¹ := by
  induction m with
  | zero =>
    rw [show expMatchedCost (n := n) 0 = 0 from funext expMatchedCost_zero, variance_zero]; simp
  | succ m ih =>
    have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp [Finset.mem_Icc]; omega
    have hsplit : expMatchedCost (n := n) (m + 1) =
        fun ω ↦ expMatchedCost (n := n) m ω + expStep (n := n) (m + 1) ω := by
      funext ω; rw [expMatchedCost_def, expMatchedCost_def, hins, Finset.sum_insert (by simp),
        add_comm]
    have hind := indepFun_expMatchedCost_expStep (n := n) (Nat.lt_succ_self m) hmn
    rw [hsplit, hind.variance_fun_add (memLp_two_expMatchedCost n m)
      (memLp_two_expStep n (m + 1)), ih (by omega), variance_expStep_eq (by omega) hmn, hins,
      Finset.sum_insert (by simp), add_comm]

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_cons_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    nlinarith [ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

private lemma integral_sq_expMatchedCost_le {n m : ℕ} (hmn : m ≤ n) :
    ∫ ω, (expMatchedCost (n := n) m ω) ^ 2 ∂expResampleMeasure n ≤ 2 * (expMean n m) ^ 2 := by
  have hvar := variance_eq_sub (memLp_two_expMatchedCost n m)
  rw [variance_expMatchedCost hmn, integral_expMatchedCost n m] at hvar
  change (∑ i ∈ Finset.Icc 1 m, (((n - i + 1 : ℕ) : ℝ) ^ 4)⁻¹) =
    (∫ ω, (expMatchedCost (n := n) m ω) ^ 2 ∂expResampleMeasure n) - (expMean n m) ^ 2 at hvar
  have hrew : ∑ i ∈ Finset.Icc 1 m, (((n - i + 1 : ℕ) : ℝ) ^ 4)⁻¹ =
      ∑ i ∈ Finset.Icc 1 m, (expStepMean n i) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hk : 1 ≤ i ∧ i ≤ n := ⟨hi.1, le_trans hi.2 hmn⟩
    simp only [expStepMean_def, hk, and_self, ite_true]; ring
  have hsq := sum_sq_le_sq_sum (Finset.Icc 1 m) (expStepMean n) fun i _ ↦ by
    rw [expStepMean_def]; split_ifs <;> positivity
  rw [← expMean_def] at hsq
  linarith

private lemma integral_rpow_inv_le_rpow_integral {n : ℕ} {d : ℝ} (hd : 1 < d)
    {Z : ExpResampleSample n → ℝ} (hZm : Measurable Z)
    (hZ_nn : ∀ᵐ ω ∂expResampleMeasure n, 0 ≤ Z ω)
    (hZ_int : Integrable Z (expResampleMeasure n)) :
    ∫ ω, (Z ω) ^ (1 / d) ∂expResampleMeasure n ≤
      (∫ ω, Z ω ∂expResampleMeasure n) ^ (1 / d) := by
  have hp0 : 0 < 1 / d := div_pos one_pos (by linarith)
  have hp1 : 1 / d ≤ 1 := div_le_one_of_le₀ hd.le (by positivity)
  have hdom : Integrable (fun ω ↦ 1 + Z ω) (expResampleMeasure n) :=
    (integrable_const (1 : ℝ)).add hZ_int
  have hZr_int : Integrable ((fun x : ℝ ↦ x ^ (1 / d)) ∘ Z) (expResampleMeasure n) := by
    refine hdom.mono' (hZm.pow_const (1 / d)).aestronglyMeasurable ?_
    filter_upwards [hZ_nn] with ω hω
    simp only [Function.comp_apply, Real.norm_of_nonneg (Real.rpow_nonneg hω _)]
    rcases le_or_gt (Z ω) 1 with hle1 | hgt1
    · linarith [Real.rpow_le_one hω hle1 hp0.le]
    · have h1 := Real.rpow_le_rpow_of_exponent_le hgt1.le hp1
      rw [Real.rpow_one] at h1; linarith
  exact (Real.concaveOn_rpow hp0.le hp1).le_map_integral
    (Real.continuous_rpow_const hp0.le).continuousOn isClosed_Ici hZ_nn hZ_int hZr_int

/-- Lemma 4.3: scaled variance of the cheap-edge Weibull cost $W_{n,1}$ tends
to $0$ as $n \to \infty$ whenever $d > 1$ and $0 < \alpha < (2(d + 1))^{-1}$:
$\mathrm{Var}(W_{n,1}) / n^{1 - 2/d} \to 0$. -/
theorem tendsto_variance_cheapCost_div {d α : ℝ} (hd : 1 < d) (hα0 : 0 < α)
    (hα : α < 1 / (2 * (d + 1))) :
    Tendsto (fun n : ℕ ↦
      Var[cheapCost (n := n) d α; expResampleMeasure n] / (n : ℝ) ^ (1 - 2 / d))
      atTop (𝓝 0) := by
  have hd0 : 0 < d := by linarith
  let β : ℝ := (1 : ℝ) / 2 + α
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  have h1β_pos : 0 < 1 - β := by
    have hα_lt : α < 1 / 4 :=
      hα.trans (one_div_lt_one_div_of_lt (by positivity) (by linarith : (4 : ℝ) < 2 * (d + 1)))
    dsimp [β]; linarith
  have hev_ratio : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(1 - β)) < 1 / 4 :=
    ((tendsto_rpow_neg_atTop h1β_pos).comp tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds (by positivity))
  let η : ℝ := (1 - 2 * α * (d + 1)) / d
  have hη_pos : 0 < η := by
    have h1 := (lt_div_iff₀ (by positivity : 0 < 2 * (d + 1))).mp hα
    exact div_pos (by linarith) hd0
  let K : ℝ := 4 * (32 : ℝ) ^ (1 / d)
  have htend_upper : Tendsto (fun n : ℕ ↦ K * (n : ℝ) ^ (-η)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      ((tendsto_rpow_neg_atTop hη_pos).comp tendsto_natCast_atTop_atTop).const_mul K
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_upper
    (Filter.Eventually.of_forall fun n ↦
      div_nonneg (variance_nonneg _ _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)) ?_
  filter_upwards [eventually_ge_atTop 4, hev_ratio] with n hn hrat
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  set L : ℕ := lambdaCutoff α n
  have hnβ_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ β := Real.one_le_rpow hn_ge1 hβ_pos.le
  have hL_ge1 : 1 ≤ L := by
    rw [show L = Nat.ceil ((n : ℝ) ^ β) from lambdaCutoff_def α n]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hL_le : (L : ℝ) ≤ 2 * (n : ℝ) ^ β := by
    linarith [show (L : ℝ) < (n : ℝ) ^ β + 1 by
      rw [show L = Nat.ceil ((n : ℝ) ^ β) from lambdaCutoff_def α n]
      exact Nat.ceil_lt_add_one (by positivity)]
  have hL_half : (L : ℝ) ≤ (n : ℝ) / 2 := by
    have hrew : (n : ℝ) ^ β = (n : ℝ) * (n : ℝ) ^ (-(1 - β)) := by
      rw [← Real.rpow_one_add' hn_pos.le (by linarith)]; congr 1; ring
    nlinarith
  have hL_lt_n : L < n := by exact_mod_cast (by linarith : (L : ℝ) < (n : ℝ))
  have hvar_le_sq : Var[cheapCost (n := n) d α; expResampleMeasure n] ≤
      ∫ ω, (cheapCost (n := n) d α ω) ^ 2 ∂expResampleMeasure n :=
    variance_le_expectation_sq (measurable_cheapCost d α).aestronglyMeasurable
  have hpt_ae : ∀ᵐ ω ∂expResampleMeasure n,
      (cheapCost (n := n) d α ω) ^ 2 ≤
        (L : ℝ) ^ 2 * ((expMatchedCost (n := n) L ω) ^ 2) ^ (1 / d) := by
    filter_upwards [ae_all_iff.mpr fun i ↦ ae_nonneg_expStep (n := n) i] with ω hω
    have hY_nn : ∀ k, 0 ≤ expMatchedCost (n := n) k ω := fun k ↦ by
      rw [expMatchedCost_def]; exact Finset.sum_nonneg fun i _ ↦ hω i
    have hW_nn : 0 ≤ cheapCost (n := n) d α ω := by
      rw [cheapCost_def]
      exact Finset.sum_nonneg fun k _ ↦ by
        rw [weibullMatchedCost_def]; exact Real.rpow_nonneg (hY_nn k) _
    have hW_le : cheapCost (n := n) d α ω ≤ (L : ℝ) * weibullMatchedCost (n := n) d L ω := by
      rw [cheapCost_def]
      have hterm : ∀ k ∈ Finset.Icc 1 (L - 1),
          weibullMatchedCost (n := n) d k ω ≤ weibullMatchedCost (n := n) d L ω := by
        intro k hk; rw [Finset.mem_Icc] at hk; rw [weibullMatchedCost_def, weibullMatchedCost_def]
        refine Real.rpow_le_rpow (hY_nn k) ?_ (div_pos one_pos hd0).le
        rw [expMatchedCost_def, expMatchedCost_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc_right (by omega)) fun i _ _ ↦ hω i
      have hcard : ((Finset.Icc 1 (L - 1)).card : ℝ) ≤ (L : ℝ) := by
        rw [Nat.card_Icc]; exact_mod_cast (by omega : L - 1 + 1 - 1 ≤ L)
      calc ∑ k ∈ Finset.Icc 1 (L - 1), weibullMatchedCost (n := n) d k ω
          ≤ ((Finset.Icc 1 (L - 1)).card : ℝ) * weibullMatchedCost (n := n) d L ω := by
            simpa [nsmul_eq_mul] using Finset.sum_le_sum hterm
        _ ≤ (L : ℝ) * weibullMatchedCost (n := n) d L ω :=
            mul_le_mul_of_nonneg_right hcard
              (by rw [weibullMatchedCost_def]; exact Real.rpow_nonneg (hY_nn L) _)
    have hrpow_id : (weibullMatchedCost (n := n) d L ω) ^ 2 =
        ((expMatchedCost (n := n) L ω) ^ 2) ^ (1 / d) := by
      rw [weibullMatchedCost_def, ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (hY_nn L), ← Real.rpow_mul (hY_nn L), mul_comm]
    have hsq := pow_le_pow_left₀ hW_nn hW_le 2
    rwa [mul_pow, hrpow_id] at hsq
  have hint_Wsq := (memLp_cheapCost hd0 α n 2 (by simp)).integrable_sq
  have hint_YLsq := (memLp_two_expMatchedCost n L).integrable_sq
  have hint_YLrpow : Integrable (fun ω ↦ ((expMatchedCost (n := n) L ω) ^ 2) ^ (1 / d))
      (expResampleMeasure n) := by
    refine (integrable_weibullMatchedCost_rpow two_pos hd0 L).congr ?_
    filter_upwards [ae_nonneg_expMatchedCost (n := n) L] with ω hω
    rw [weibullMatchedCost_def, Real.rpow_two, ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul hω, ← Real.rpow_mul hω, mul_comm]
  have hjensen := integral_rpow_inv_le_rpow_integral hd
    ((measurable_expMatchedCost L).pow_const 2) (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    hint_YLsq
  have hmean_bound : expMean n L ≤ 4 * (n : ℝ) ^ (α - (3 : ℝ) / 2) := by
    have hup := expMean_upper_bound hL_ge1 hL_lt_n
    have hsub_ge : (n : ℝ) / 2 ≤ ((n - L : ℕ) : ℝ) := by rw [Nat.cast_sub hL_lt_n.le]; linarith
    have hinv_le : 1 / ((n - L : ℕ) : ℝ) - 1 / (n : ℝ) ≤ (L : ℝ) / ((n : ℝ) * ((n : ℝ) / 2)) := by
      have hnl_pos : (0 : ℝ) < ((n - L : ℕ) : ℝ) := by linarith
      rw [div_sub_div _ _ hnl_pos.ne' hn_pos.ne', one_mul, mul_one, Nat.cast_sub hL_lt_n.le,
        show (n : ℝ) - ((n : ℝ) - (L : ℝ)) = (L : ℝ) by ring]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg L) (by positivity)
        (by nlinarith [show (n : ℝ) / 2 ≤ (n : ℝ) - (L : ℝ) by linarith])
    have halg : (2 * (n : ℝ) ^ β) / ((n : ℝ) * ((n : ℝ) / 2)) =
        4 * (n : ℝ) ^ (α - (3 : ℝ) / 2) := by
      have hdiv : (2 * (n : ℝ) ^ β) / ((n : ℝ) * ((n : ℝ) / 2)) =
          4 * ((n : ℝ) ^ β / (n : ℝ) ^ (2 : ℝ)) := by
        rw [Real.rpow_two]; field_simp; ring
      rw [hdiv, ← Real.rpow_sub hn_pos]; congr 2; dsimp [β]; ring
    exact (hup.trans hinv_le).trans
      ((div_le_div_of_nonneg_right hL_le (by positivity)).trans_eq halg)
  have hY2_bound : ∫ ω, (expMatchedCost (n := n) L ω) ^ 2 ∂expResampleMeasure n ≤
      32 * (n : ℝ) ^ (2 * α - 3) := by
    have h1 := integral_sq_expMatchedCost_le hL_lt_n.le
    have h2 := pow_le_pow_left₀ (expMean_nonneg n L) hmean_bound 2
    have hrp : ((n : ℝ) ^ (α - (3 : ℝ) / 2)) ^ 2 = (n : ℝ) ^ (2 * α - 3) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]; congr 1; ring
    linarith [show 2 * (4 * (n : ℝ) ^ (α - (3 : ℝ) / 2)) ^ 2 = 32 * (n : ℝ) ^ (2 * α - 3) by
      rw [← hrp]; ring]
  have hvar_bound : Var[cheapCost (n := n) d α; expResampleMeasure n] ≤
      K * (n : ℝ) ^ (1 + 2 * α + (2 * α - 3) / d) := by
    have hint_mono := integral_mono_ae hint_Wsq (hint_YLrpow.const_mul ((L : ℝ) ^ 2)) hpt_ae
    rw [integral_const_mul] at hint_mono
    have hrpow_le : (∫ ω, (expMatchedCost (n := n) L ω) ^ 2 ∂expResampleMeasure n) ^ (1 / d) ≤
        (32 : ℝ) ^ (1 / d) * (n : ℝ) ^ ((2 * α - 3) / d) := by
      calc (∫ ω, (expMatchedCost (n := n) L ω) ^ 2 ∂expResampleMeasure n) ^ (1 / d)
          ≤ (32 * (n : ℝ) ^ (2 * α - 3)) ^ (1 / d) :=
            Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hY2_bound
              (div_pos one_pos hd0).le
        _ = (32 : ℝ) ^ (1 / d) * (n : ℝ) ^ ((2 * α - 3) / d) := by
            rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hn_pos.le _),
              ← Real.rpow_mul hn_pos.le, mul_one_div]
    have hLsq_le : (L : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ (1 + 2 * α) := by
      have hrp : ((n : ℝ) ^ β) ^ 2 = (n : ℝ) ^ (1 + 2 * α) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]; congr 1; dsimp [β]; ring
      linarith [pow_le_pow_left₀ (Nat.cast_nonneg L) hL_le 2,
        show (2 * (n : ℝ) ^ β) ^ 2 = 4 * (n : ℝ) ^ (1 + 2 * α) by rw [← hrp]; ring]
    calc Var[cheapCost (n := n) d α; expResampleMeasure n]
        ≤ (L : ℝ) ^ 2 * ∫ ω, ((expMatchedCost (n := n) L ω) ^ 2) ^ (1 / d)
            ∂expResampleMeasure n := hvar_le_sq.trans hint_mono
      _ ≤ (4 * (n : ℝ) ^ (1 + 2 * α)) *
          ((32 : ℝ) ^ (1 / d) * (n : ℝ) ^ ((2 * α - 3) / d)) :=
            mul_le_mul hLsq_le (hjensen.trans hrpow_le)
              (integral_nonneg fun _ ↦ Real.rpow_nonneg (sq_nonneg _) _) (by positivity)
      _ = K * (n : ℝ) ^ (1 + 2 * α + (2 * α - 3) / d) := by
          rw [Real.rpow_add hn_pos (1 + 2 * α) ((2 * α - 3) / d)]; dsimp [K]; ring
  calc Var[cheapCost (n := n) d α; expResampleMeasure n] / (n : ℝ) ^ (1 - 2 / d)
      ≤ (K * (n : ℝ) ^ (1 + 2 * α + (2 * α - 3) / d)) / (n : ℝ) ^ (1 - 2 / d) :=
        div_le_div_of_nonneg_right hvar_bound (Real.rpow_nonneg hn_pos.le _)
    _ = K * (n : ℝ) ^ (-η) := by
        rw [mul_div_assoc, ← Real.rpow_sub hn_pos]; congr 2; dsimp [η]; field_simp; ring

/-- Lemma 4.3: little-$o$ asymptotic $\mathrm{Var}(W_{n,1}) = o(n^{1 - 2/d})$ for
the cheap-edge Weibull cost when $d > 1$ and $0 < \alpha < (2(d + 1))^{-1}$. -/
theorem variance_cheapCost_isLittleO {d α : ℝ} (hd : 1 < d) (hα0 : 0 < α)
    (hα : α < 1 / (2 * (d + 1))) :
    (fun n : ℕ ↦ Var[cheapCost (n := n) d α; expResampleMeasure n]) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (1 - 2 / d)) := by
  refine (isLittleO_iff_tendsto' ?_).mpr (tendsto_variance_cheapCost_div hd hα0 hα)
  filter_upwards [eventually_ge_atTop 1] with n hn hzero
  exact False.elim ((Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne' hzero)

/-- Corollary of Lemma 4.3: in the regime $1 < d \le 2$ with
$0 < \alpha < (2(d + 1))^{-1}$, the variance $\mathrm{Var}(W_{n,1})$ of the cheap-edge Weibull
cost converges to $0$ as $n \to \infty$. -/
theorem tendsto_variance_cheapCost_zero {d α : ℝ} (hd1 : 1 < d) (hd2 : d ≤ 2) (hα0 : 0 < α)
    (hα : α < 1 / (2 * (d + 1))) :
    Tendsto (fun n : ℕ ↦ Var[cheapCost (n := n) d α; expResampleMeasure n]) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_variance_cheapCost_div hd1 hα0 hα)
    (Filter.Eventually.of_forall fun n ↦ variance_nonneg _ _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hexp_nonpos : 1 - 2 / d ≤ 0 := by
    linarith [(one_le_div (by linarith : 0 < d)).mpr hd2]
  exact le_div_self (variance_nonneg _ _) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
    (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) hexp_nonpos)

/-! ### Expensive-Edge Moment Identities, Pairwise Covariances, and Global Variance Bound -/

/-- Exact product-moment decomposition for cumulative exponential greedy costs: for $j \le k < n$,
$\mathbb{E}[Y_{n-j} Y_{n-k}] = \mathbb{E}[Y_{n-k}^2] + \mathbb{E}[Y_{n-k}] \sum_{i = n-k+1}^{n-j}
\mathbb{E}[X_i]$. -/
theorem integral_expMatchedCost_mul_eq {n j k : ℕ} (hjk : j ≤ k) (hkn : k < n) :
    ∫ ω, expMatchedCost (n := n) (n - j) ω * expMatchedCost (n := n) (n - k) ω
        ∂expResampleMeasure n =
      (∫ ω, (expMatchedCost (n := n) (n - k) ω) ^ 2 ∂expResampleMeasure n) +
        expMean n (n - k) * ∑ i ∈ Finset.Icc (n - k + 1) (n - j), expStepMean n i := by
  have hsplit_set : Finset.Icc 1 (n - j) =
      Finset.Icc 1 (n - k) ∪ Finset.Icc (n - k + 1) (n - j) := by
    ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 (n - k)) (Finset.Icc (n - k + 1) (n - j)) := by
    rw [Finset.disjoint_left]; intro m hm1 hm2; rw [Finset.mem_Icc] at hm1 hm2; omega
  have hfun : (fun ω : ExpResampleSample n ↦
      expMatchedCost (n := n) (n - j) ω * expMatchedCost (n := n) (n - k) ω) =
      fun ω ↦ (expMatchedCost (n := n) (n - k) ω) ^ 2 +
        ∑ i ∈ Finset.Icc (n - k + 1) (n - j),
          expMatchedCost (n := n) (n - k) ω * expStep (n := n) i ω := by
    funext ω
    have hsum : expMatchedCost (n := n) (n - j) ω =
        expMatchedCost (n := n) (n - k) ω +
          ∑ i ∈ Finset.Icc (n - k + 1) (n - j), expStep (n := n) i ω := by
      rw [expMatchedCost_def, expMatchedCost_def, hsplit_set, Finset.sum_union hdisj]
    rw [hsum, add_mul, sq, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hint_sq := (memLp_two_expMatchedCost n (n - k)).integrable_sq
  have hint_term : ∀ i ∈ Finset.Icc (n - k + 1) (n - j),
      Integrable (fun ω ↦ expMatchedCost (n := n) (n - k) ω * expStep (n := n) i ω)
        (expResampleMeasure n) :=
    fun i _ ↦ (memLp_two_expMatchedCost n (n - k)).integrable_mul (memLp_two_expStep n i)
  rw [hfun, integral_add hint_sq (integrable_finset_sum_fun _ hint_term),
    integral_finset_sum_fun _ hint_term, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hind := indepFun_expMatchedCost_expStep (n := n) (a := n - k) (i := i)
    (by omega) (by omega)
  rw [hind.integral_fun_mul_eq_mul_integral
    (measurable_expMatchedCost (n - k)).aestronglyMeasurable
    (measurable_expStep i).aestronglyMeasurable,
    integral_expMatchedCost n (n - k), integral_expStep n i]

/-- Uniform harmonic upper bound $\mathbb{E} Y_{n-k} \le 2 / (k + 1)$ for all $0 \le k < n$. -/
theorem expMean_sub_le {n k : ℕ} (hkn : k < n) :
    expMean n (n - k) ≤ 2 / ((k + 1 : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [Nat.sub_zero, Nat.zero_add, Nat.cast_one, div_one]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkn) with rfl | hn2
    · simp [expMean_def, expStepMean_def]
    · have hsplit : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
        ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hmem : n ∉ Finset.Icc 1 (n - 1) := by simp [Finset.mem_Icc]; omega
      have hmean_eq : expMean n n = expMean n (n - 1) + 1 := by
        rw [expMean_def, expMean_def, hsplit, Finset.sum_insert hmem, add_comm]
        congr 1; simp [expStepMean_def, show 1 ≤ n by omega]
      have hup := expMean_upper_bound (n := n) (k := n - 1) (by omega) (by omega)
      rw [show n - (n - 1) = 1 by omega, Nat.cast_one, div_one] at hup
      linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]
  · have hup := expMean_upper_bound (n := n) (k := n - k) (by omega) (by omega)
    rw [show n - (n - k) = k by omega] at hup
    have hk_cast : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    have h1 : 1 / (k : ℝ) ≤ 2 / ((k + 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), Nat.cast_add_one]; linarith
    linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]

/-- Uniform second-moment upper bound $\mathbb{E}[Y_{n-k}^2] \le 8 / (k + 1)^2$ for $0 \le k < n$.
-/
theorem integral_sq_expMatchedCost_sub_le {n k : ℕ} (hkn : k < n) :
    ∫ ω, (expMatchedCost (n := n) (n - k) ω) ^ 2 ∂expResampleMeasure n ≤
      8 / (((k + 1 : ℕ) : ℝ) ^ 2) := by
  calc ∫ ω, (expMatchedCost (n := n) (n - k) ω) ^ 2 ∂expResampleMeasure n
      ≤ 2 * (expMean n (n - k)) ^ 2 := integral_sq_expMatchedCost_le (Nat.sub_le n k)
    _ ≤ 2 * (2 / ((k + 1 : ℕ) : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (expMean_nonneg n (n - k)) (expMean_sub_le hkn) 2) (by positivity)
    _ = 8 / (((k + 1 : ℕ) : ℝ) ^ 2) := by ring

/-- Reindexing identity $\sum_{i = n-k+1}^{n-j} \mathbb{E}[X_i] = \sum_{m = j+1}^k m^{-2}$ for
$j \le k < n$. -/
theorem sum_expStepMean_Icc_eq {n j k : ℕ} (hjk : j ≤ k) (hkn : k < n) :
    ∑ i ∈ Finset.Icc (n - k + 1) (n - j), expStepMean n i =
      ∑ m ∈ Finset.Icc (j + 1) k, ((m : ℝ) ^ 2)⁻¹ := by
  refine Finset.sum_bij (fun i _ ↦ n - i + 1)
    (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega)
    (fun _ h₁ _ h₂ _ ↦ by rw [Finset.mem_Icc] at h₁ h₂; omega)
    (fun m hm ↦ ⟨n - m + 1, Finset.mem_Icc.mpr ⟨by rw [Finset.mem_Icc] at hm; omega,
      by rw [Finset.mem_Icc] at hm; omega⟩, by rw [Finset.mem_Icc] at hm; omega⟩)
    fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hk : 1 ≤ i ∧ i ≤ n := ⟨by omega, by omega⟩
  simp [expStepMean_def, hk]

/-- Harmonic tail upper bound $\sum_{i = n-k+1}^{n-j} \mathbb{E}[X_i] \le 2 / (j + 1)$ for
$j \le k < n$. -/
theorem sum_expStepMean_Icc_le {n j k : ℕ} (hjk : j ≤ k) (hkn : k < n) :
    ∑ i ∈ Finset.Icc (n - k + 1) (n - j), expStepMean n i ≤ 2 / ((j + 1 : ℕ) : ℝ) := by
  have hsub : Finset.Icc (n - k + 1) (n - j) ⊆ Finset.Icc 1 (n - j) := fun i hi ↦ by
    rw [Finset.mem_Icc] at hi ⊢; omega
  have hle : ∑ i ∈ Finset.Icc (n - k + 1) (n - j), expStepMean n i ≤ expMean n (n - j) := by
    rw [expMean_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ by
      rw [expStepMean_def]; split_ifs <;> positivity
  exact hle.trans (expMean_sub_le (lt_of_le_of_lt hjk hkn))

private lemma covariance_weibullMatchedCost_sub_le_of_le {d : ℝ} (hd : 1 < d) {n j k : ℕ}
    (hjk : j ≤ k) (hkn : k < n) :
    cov[weibullMatchedCost (n := n) d (n - j), weibullMatchedCost (n := n) d (n - k);
        expResampleMeasure n] ≤
      (12 : ℝ) ^ (1 / d) /
        ((((j + 1 : ℕ) : ℝ) ^ (1 / d)) * (((k + 1 : ℕ) : ℝ) ^ (1 / d))) := by
  have hd0 : 0 < d := by linarith
  have hcov_sub := covariance_eq_sub (memLp_weibullMatchedCost hd0 n (n - j) 2 (by simp))
    (memLp_weibullMatchedCost hd0 n (n - k) 2 (by simp))
  have hmean_nn : ∀ m : ℕ, 0 ≤ ∫ ω, weibullMatchedCost (n := n) d m ω ∂expResampleMeasure n :=
    fun m ↦ integral_nonneg_of_ae <|
      (ae_nonneg_expMatchedCost (n := n) m).mono fun _ hω ↦ by
        rw [weibullMatchedCost_def]; exact Real.rpow_nonneg hω _
  have hprod_ae : (fun ω ↦ weibullMatchedCost (n := n) d (n - j) ω *
      weibullMatchedCost (n := n) d (n - k) ω) =ᵐ[expResampleMeasure n]
      fun ω ↦ (expMatchedCost (n := n) (n - j) ω *
        expMatchedCost (n := n) (n - k) ω) ^ (1 / d) := by
    filter_upwards [ae_nonneg_expMatchedCost (n := n) (n - j),
      ae_nonneg_expMatchedCost (n := n) (n - k)] with _ hj hk
    rw [weibullMatchedCost_def, weibullMatchedCost_def, ← Real.mul_rpow hj hk]
  have hint_prod := (memLp_two_expMatchedCost n (n - j)).integrable_mul
    (memLp_two_expMatchedCost n (n - k))
  have hprod_nn : ∀ᵐ ω ∂expResampleMeasure n,
      0 ≤ expMatchedCost (n := n) (n - j) ω * expMatchedCost (n := n) (n - k) ω := by
    filter_upwards [ae_nonneg_expMatchedCost (n := n) (n - j),
      ae_nonneg_expMatchedCost (n := n) (n - k)] with _ hj hk using mul_nonneg hj hk
  have hjensen := integral_rpow_inv_le_rpow_integral hd
    ((measurable_expMatchedCost (n - j)).mul (measurable_expMatchedCost (n - k)))
    hprod_nn hint_prod
  have hYjk_le : ∫ ω, expMatchedCost (n := n) (n - j) ω * expMatchedCost (n := n) (n - k) ω
      ∂expResampleMeasure n ≤ 12 / (((j + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
    have hjk_cast : ((j + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    have hsq_le : 8 / (((k + 1 : ℕ) : ℝ) ^ 2) ≤
        8 / (((j + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by nlinarith [(Nat.cast_pos.mpr (Nat.succ_pos k) : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))])
    have hmul_le : expMean n (n - k) * ∑ i ∈ Finset.Icc (n - k + 1) (n - j), expStepMean n i ≤
        (2 / ((k + 1 : ℕ) : ℝ)) * (2 / ((j + 1 : ℕ) : ℝ)) :=
      mul_le_mul (expMean_sub_le hkn) (sum_expStepMean_Icc_le hjk hkn)
        (Finset.sum_nonneg fun i _ ↦ by rw [expStepMean_def]; split_ifs <;> positivity)
        (by positivity)
    calc ∫ ω, expMatchedCost (n := n) (n - j) ω * expMatchedCost (n := n) (n - k) ω
          ∂expResampleMeasure n
        = (∫ ω, (expMatchedCost (n := n) (n - k) ω) ^ 2 ∂expResampleMeasure n) +
            expMean n (n - k) * ∑ i ∈ Finset.Icc (n - k + 1) (n - j), expStepMean n i :=
          integral_expMatchedCost_mul_eq hjk hkn
      _ ≤ 8 / (((j + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) +
            (2 / ((k + 1 : ℕ) : ℝ)) * (2 / ((j + 1 : ℕ) : ℝ)) :=
          add_le_add ((integral_sq_expMatchedCost_sub_le hkn).trans hsq_le) hmul_le
      _ = 12 / (((j + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) := by ring
  calc cov[weibullMatchedCost (n := n) d (n - j), weibullMatchedCost (n := n) d (n - k);
          expResampleMeasure n]
      ≤ ∫ ω, weibullMatchedCost (n := n) d (n - j) ω *
          weibullMatchedCost (n := n) d (n - k) ω ∂expResampleMeasure n := by
        rw [hcov_sub]; simp only [Pi.mul_apply]
        linarith [mul_nonneg (hmean_nn (n - j)) (hmean_nn (n - k))]
    _ = ∫ ω, (expMatchedCost (n := n) (n - j) ω * expMatchedCost (n := n) (n - k) ω) ^ (1 / d)
          ∂expResampleMeasure n := integral_congr_ae hprod_ae
    _ ≤ (12 / (((j + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ))) ^ (1 / d) :=
        hjensen.trans
          (Real.rpow_le_rpow (integral_nonneg_of_ae hprod_nn) hYjk_le (div_pos one_pos hd0).le)
    _ = (12 : ℝ) ^ (1 / d) /
          ((((j + 1 : ℕ) : ℝ) ^ (1 / d)) * (((k + 1 : ℕ) : ℝ) ^ (1 / d))) := by
        rw [Real.div_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity)]

/-- Symmetric pairwise covariance upper bound for the top Weibull matched costs: for $d > 1$ and
all $0 \le j, k < n$,
$\mathrm{cov}[\widetilde{Y}_{n-j}, \widetilde{Y}_{n-k}] \le 12^{1/d} / ((j + 1)(k + 1))^{1/d}$. -/
theorem covariance_weibullMatchedCost_sub_le {d : ℝ} (hd : 1 < d) {n j k : ℕ}
    (hjn : j < n) (hkn : k < n) :
    cov[weibullMatchedCost (n := n) d (n - j), weibullMatchedCost (n := n) d (n - k);
        expResampleMeasure n] ≤
      (12 : ℝ) ^ (1 / d) /
        ((((j + 1 : ℕ) : ℝ) ^ (1 / d)) * (((k + 1 : ℕ) : ℝ) ^ (1 / d))) := by
  rcases le_total j k with hjk | hkj
  · exact covariance_weibullMatchedCost_sub_le_of_le hd hjk hkn
  · rw [covariance_comm, mul_comm (((j + 1 : ℕ) : ℝ) ^ (1 / d))]
    exact covariance_weibullMatchedCost_sub_le_of_le hd hkj hjn

private lemma sum_range_rpow_neg_inv_le {d : ℝ} (hd : 1 < d) (κ : ℕ) :
    ∑ j ∈ Finset.range κ, (((j + 1 : ℕ) : ℝ) ^ (1 / d))⁻¹ ≤
      1 / (1 - 1 / d) * (κ : ℝ) ^ (1 - 1 / d) := by
  let θ : ℝ := 1 - 1 / d
  have h1d_pos : 0 < 1 / d := div_pos one_pos (by linarith)
  have h1d_lt1 : 1 / d < 1 := (div_lt_one (by linarith)).mpr hd
  have hθ_pos : 0 < θ := by dsimp [θ]; linarith
  have hθ_lt1 : θ < 1 := by dsimp [θ]; linarith
  have hterm : ∀ j : ℕ, (((j + 1 : ℕ) : ℝ) ^ (1 / d))⁻¹ ≤
      1 / θ * (((j + 1 : ℕ) : ℝ) ^ θ - (j : ℝ) ^ θ) := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · simp only [Nat.zero_add, Nat.cast_one, Nat.cast_zero, Real.one_rpow, inv_one,
        Real.zero_rpow hθ_pos.ne', sub_zero, mul_one]
      exact (one_le_div hθ_pos).mpr hθ_lt1.le
    · have hj_cast : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj_pos
      have hlt : (j : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self j
      have hderiv : ∀ x ∈ Ioo (j : ℝ) ((j + 1 : ℕ) : ℝ),
          HasDerivAt (fun u : ℝ ↦ u ^ θ) (θ * x ^ (θ - 1)) x := fun x hx ↦
        Real.hasDerivAt_rpow_const (Or.inl (lt_trans hj_cast hx.1).ne')
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ θ) _ hlt
        (Real.continuous_rpow_const hθ_pos.le).continuousOn hderiv
      rw [show ((j + 1 : ℕ) : ℝ) - (j : ℝ) = 1 by push_cast; ring, div_one] at hslope
      have hc_pos : 0 < c := lt_trans hj_cast hc.1
      have hc_pow : (((j + 1 : ℕ) : ℝ) ^ (1 / d))⁻¹ ≤ c ^ (θ - 1) := by
        rw [show θ - 1 = -(1 / d) by dsimp [θ]; ring, Real.rpow_neg hc_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos _)
          (Real.rpow_le_rpow hc_pos.le hc.2.le h1d_pos.le)
      have hθ_mul : θ * (((j + 1 : ℕ) : ℝ) ^ (1 / d))⁻¹ ≤
          ((j + 1 : ℕ) : ℝ) ^ θ - (j : ℝ) ^ θ := by
        rw [← hslope]; exact mul_le_mul_of_nonneg_left hc_pow hθ_pos.le
      exact ((le_div_iff₀' hθ_pos).mpr hθ_mul).trans_eq (by ring)
  calc ∑ j ∈ Finset.range κ, (((j + 1 : ℕ) : ℝ) ^ (1 / d))⁻¹
      ≤ ∑ j ∈ Finset.range κ, 1 / θ * (((j + 1 : ℕ) : ℝ) ^ θ - (j : ℝ) ^ θ) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = 1 / θ * ∑ j ∈ Finset.range κ, (((j + 1 : ℕ) : ℝ) ^ θ - (j : ℝ) ^ θ) :=
        (Finset.mul_sum _ _ _).symm
    _ = 1 / θ * ((κ : ℝ) ^ θ - ((0 : ℕ) : ℝ) ^ θ) := by
        rw [Finset.sum_range_sub (fun j : ℕ ↦ (j : ℝ) ^ θ) κ]
    _ = 1 / (1 - 1 / d) * (κ : ℝ) ^ (1 - 1 / d) := by
        rw [Nat.cast_zero, Real.zero_rpow hθ_pos.ne', sub_zero]

/-- Uniform variance upper bound for the expensive-edge Weibull cost $W_{n,3}$: for every $d > 1$,
there exists $C > 0$ such that $\mathrm{Var}(W_{n,3}) \le C \kappa^{2(1 - 1/d)}$ for all
$n \in \mathbb{N}$ and $\kappa \ge 1$. -/
theorem variance_expensiveCost_le {d : ℝ} (hd : 1 < d) :
    ∃ C > 0, ∀ (n κ : ℕ), 1 ≤ κ →
      Var[expensiveCost (n := n) d κ; expResampleMeasure n] ≤
        C * (κ : ℝ) ^ (2 * (1 - 1 / d)) := by
  have hd0 : 0 < d := by linarith
  have hθ_pos : 0 < 1 - 1 / d := by linarith [(div_lt_one hd0).mpr hd]
  let C : ℝ := (12 : ℝ) ^ (1 / d) / (1 - 1 / d) ^ 2
  refine ⟨C, by positivity, fun n κ hκ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hzero : expensiveCost (n := 0) d κ = 0 := by
      funext ω; simp [expensiveCost_def, bulkCutoff_def]
    rw [hzero, variance_zero]; positivity
  · let J : Finset ℕ := Finset.range (min κ n)
    have hexp_eq : expensiveCost (n := n) d κ =
        fun ω ↦ ∑ j ∈ J, weibullMatchedCost (n := n) d (n - j) ω := by
      funext ω; rw [expensiveCost_def, bulkCutoff_def]; symm
      refine Finset.sum_bij (fun j _ ↦ n - j)
        (fun j hj ↦ by
          rw [Finset.mem_range, lt_min_iff] at hj
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun _ h₁ _ h₂ _ ↦ by rw [Finset.mem_range, lt_min_iff] at h₁ h₂; omega)
        (fun m hm ↦ ⟨n - m, Finset.mem_range.mpr (lt_min_iff.mpr
          ⟨by rw [Finset.mem_Icc] at hm; omega, by rw [Finset.mem_Icc] at hm; omega⟩),
          by rw [Finset.mem_Icc] at hm; omega⟩)
        (fun _ _ ↦ rfl)
    rw [hexp_eq, variance_fun_sum' fun j _ ↦ memLp_weibullMatchedCost hd0 n (n - j) 2 (by simp)]
    have hcov_sum : ∑ j ∈ J, ∑ k ∈ J,
        cov[weibullMatchedCost (n := n) d (n - j), weibullMatchedCost (n := n) d (n - k);
          expResampleMeasure n] ≤
        (12 : ℝ) ^ (1 / d) * (∑ j ∈ J, (((j + 1 : ℕ) : ℝ) ^ (1 / d))⁻¹) ^ 2 := by
      calc ∑ j ∈ J, ∑ k ∈ J,
            cov[weibullMatchedCost (n := n) d (n - j), weibullMatchedCost (n := n) d (n - k);
              expResampleMeasure n]
          ≤ ∑ j ∈ J, ∑ k ∈ J,
              (12 : ℝ) ^ (1 / d) /
                ((((j + 1 : ℕ) : ℝ) ^ (1 / d)) * (((k + 1 : ℕ) : ℝ) ^ (1 / d))) :=
            Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun k hk ↦
              covariance_weibullMatchedCost_sub_le hd
                (lt_min_iff.mp (Finset.mem_range.mp hj)).2
                (lt_min_iff.mp (Finset.mem_range.mp hk)).2
        _ = (12 : ℝ) ^ (1 / d) * (∑ j ∈ J, (((j + 1 : ℕ) : ℝ) ^ (1 / d))⁻¹) ^ 2 := by
            rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum_bound : ∑ j ∈ J, (((j + 1 : ℕ) : ℝ) ^ (1 / d))⁻¹ ≤
        1 / (1 - 1 / d) * (κ : ℝ) ^ (1 - 1 / d) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.min_le_left κ n))
        fun _ _ _ ↦ by positivity).trans (sum_range_rpow_neg_inv_le hd κ)
    have hsq_bound := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_bound 2
    have hrpow_sq : ((κ : ℝ) ^ (1 - 1 / d)) ^ 2 = (κ : ℝ) ^ (2 * (1 - 1 / d)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg κ)]
      congr 1; push_cast; ring
    calc ∑ j ∈ J, ∑ k ∈ J,
          cov[weibullMatchedCost (n := n) d (n - j), weibullMatchedCost (n := n) d (n - k);
            expResampleMeasure n]
        ≤ (12 : ℝ) ^ (1 / d) * (1 / (1 - 1 / d) * (κ : ℝ) ^ (1 - 1 / d)) ^ 2 :=
          hcov_sum.trans (mul_le_mul_of_nonneg_left hsq_bound (by positivity))
      _ = C * ((κ : ℝ) ^ (1 - 1 / d)) ^ 2 := by
          have hne : 1 - 1 / d ≠ 0 := hθ_pos.ne'
          dsimp [C]; field_simp
      _ = C * (κ : ℝ) ^ (2 * (1 - 1 / d)) := by rw [hrpow_sq]

/-! ### Positive Association, Non-Negative Covariances, and Variance Sandwich Bounds -/

/-- Positive association of the sequence $(\widetilde{Y}_k)_{k \in \mathbb{N}}$ of Weibull$(d)$
matched edge costs under `expResampleMeasure n` for any $d > 0$. -/
theorem isPosAssociated_weibullMatchedCost {d : ℝ} (hd : 0 < d) (n : ℕ) :
    IsPosAssociated (fun k : ℕ ↦ weibullMatchedCost (n := n) d k) (expResampleMeasure n) := by
  have hind_pa : IsPosAssociated (fun i : Fin n ↦ expStep (n := n) (i.1 + 1))
      (expResampleMeasure n) :=
    (iIndepFun_expStep n).isPosAssociated fun i ↦ (measurable_expStep (i.1 + 1)).aemeasurable
  let Φ : ℕ → (Fin n → ℝ) → ℝ := fun k x ↦
    (∑ i : Fin n, if i.1 + 1 ≤ k then max (x i) 0 else 0) ^ (1 / d)
  have hΦ_mono : ∀ k : ℕ, Monotone (Φ k) := fun k _ _ hxy ↦
    Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ ↦ by split_ifs; exacts [le_max_right _ _, le_rfl])
      (Finset.sum_le_sum fun i _ ↦ by split_ifs; exacts [max_le_max_right 0 (hxy i), le_rfl])
      (div_pos one_pos hd).le
  have hΦ_meas : ∀ k : ℕ, Measurable (Φ k) := fun k ↦
    (Finset.measurable_sum Finset.univ fun i _ ↦ by
      by_cases hi : i.1 + 1 ≤ k
      · simpa [hi] using (measurable_pi_apply i).max measurable_const
      · simp [hi]).pow_const (1 / d)
  refine (hind_pa.comp_monotone Φ hΦ_mono hΦ_meas).congr fun k ↦ ?_
  filter_upwards [ae_all_iff.mpr fun i : Fin n ↦ ae_nonneg_expStep (n := n) (i.1 + 1)] with ω hω
  dsimp only [Φ]; rw [weibullMatchedCost_def]; congr 1
  have hmax : (∑ i : Fin n, if i.1 + 1 ≤ k then max (expStep (n := n) (i.1 + 1) ω) 0 else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 + 1 ≤ k), expStep (n := n) (i.1 + 1) ω := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ ↦ by rw [max_eq_left (hω i)]
  have htrunc : ∑ m ∈ Finset.Icc 1 k, expStep (n := n) m ω =
      ∑ m ∈ Finset.Icc 1 (min k n), expStep (n := n) m ω := by
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.min_le_left k n)) fun m hm hnm ↦ ?_
    rw [Finset.mem_Icc] at hm hnm
    have hnot : ¬ (1 ≤ m ∧ m ≤ n) := by omega
    simp [expStep_def, hnot]
  rw [hmax, expMatchedCost_def, htrunc]
  refine Finset.sum_bij (fun i _ ↦ i.1 + 1)
    (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, le_min (Finset.mem_filter.mp hi).2 i.2⟩)
    (fun _ _ _ _ _ ↦ Fin.ext (by omega)) (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
  rw [Finset.mem_Icc] at hm
  have hmn : m ≤ n := hm.2.trans (Nat.min_le_right k n)
  have hmk : m ≤ k := hm.2.trans (Nat.min_le_left k n)
  refine ⟨⟨m - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩ <;> (dsimp; omega)

/-- Pairwise non-negative covariance $\mathrm{cov}[\widetilde{Y}_j, \widetilde{Y}_k] \ge 0$ for
any Weibull$(d)$ matched edge costs ($d > 0$). -/
theorem covariance_weibullMatchedCost_nonneg {d : ℝ} (hd : 0 < d) (n j k : ℕ) :
    0 ≤ cov[weibullMatchedCost (n := n) d j, weibullMatchedCost (n := n) d k;
      expResampleMeasure n] :=
  (isPosAssociated_weibullMatchedCost hd n).covariance_nonneg j k
    (memLp_weibullMatchedCost hd n j 2 (by simp))
    (memLp_weibullMatchedCost hd n k 2 (by simp))

private lemma isPosAssociated_weibullCostTriple {d : ℝ} (hd : 0 < d) (α : ℝ) (n κ : ℕ) :
    IsPosAssociated
      ![cheapCost (n := n) d α, bulkCost (n := n) d α κ, expensiveCost (n := n) d κ]
      (expResampleMeasure n) := by
  let s : Fin 3 → Finset ℕ :=
    ![Finset.Icc 1 (lambdaCutoff α n - 1),
      Finset.Icc (lambdaCutoff α n) (bulkCutoff n κ),
      Finset.Icc (bulkCutoff n κ + 1) n]
  refine ((isPosAssociated_weibullMatchedCost hd n).finsetSum s).congr
    fun r ↦ Filter.Eventually.of_forall fun ω ↦ ?_
  fin_cases r
  exacts [(cheapCost_def d α ω).symm, (bulkCost_def d α κ ω).symm, (expensiveCost_def d κ ω).symm]

/-- Non-negative covariance $\mathrm{cov}[W_{n,1}, W_{n,2}] \ge 0$ between the cheap-edge and
bulk-edge Weibull costs for any $d > 0$. -/
theorem covariance_cheapCost_bulkCost_nonneg {d : ℝ} (hd : 0 < d) (α : ℝ) (n κ : ℕ) :
    0 ≤ cov[cheapCost (n := n) d α, bulkCost (n := n) d α κ; expResampleMeasure n] :=
  (isPosAssociated_weibullCostTriple hd α n κ).covariance_nonneg 0 1
    (memLp_cheapCost hd α n 2 (by simp)) (memLp_bulkCost_p hd α n κ 2 (by simp))

/-- Non-negative covariance $\mathrm{cov}[W_{n,1}, W_{n,3}] \ge 0$ between the cheap-edge and
expensive-edge Weibull costs for any $d > 0$. -/
theorem covariance_cheapCost_expensiveCost_nonneg {d : ℝ} (hd : 0 < d) (α : ℝ) (n κ : ℕ) :
    0 ≤ cov[cheapCost (n := n) d α, expensiveCost (n := n) d κ; expResampleMeasure n] :=
  (isPosAssociated_weibullCostTriple hd α n κ).covariance_nonneg 0 2
    (memLp_cheapCost hd α n 2 (by simp)) (memLp_expensiveCost hd n κ 2 (by simp))

/-- Non-negative covariance $\mathrm{cov}[W_{n,2}, W_{n,3}] \ge 0$ between the bulk-edge and
expensive-edge Weibull costs for any $d > 0$. -/
theorem covariance_bulkCost_expensiveCost_nonneg {d : ℝ} (hd : 0 < d) (α : ℝ) (n κ : ℕ) :
    0 ≤ cov[bulkCost (n := n) d α κ, expensiveCost (n := n) d κ; expResampleMeasure n] :=
  (isPosAssociated_weibullCostTriple hd α n κ).covariance_nonneg 1 2
    (memLp_bulkCost_p hd α n κ 2 (by simp)) (memLp_expensiveCost hd n κ 2 (by simp))

/-- Variance lower bound $\mathrm{Var}(W_{n,2}) \le \mathrm{Var}(W_{n,1} + W_{n,2} + W_{n,3})$
from positive association of the three Weibull cost components ($d > 0$). -/
theorem variance_bulkCost_le_variance_sum {d : ℝ} (hd : 0 < d) (α : ℝ) (n κ : ℕ) :
    Var[bulkCost (n := n) d α κ; expResampleMeasure n] ≤
      Var[cheapCost (n := n) d α + bulkCost (n := n) d α κ + expensiveCost (n := n) d κ;
        expResampleMeasure n] := by
  have h1 := memLp_cheapCost hd α n 2 (by simp)
  have h2 := memLp_bulkCost_p hd α n κ 2 (by simp)
  have h3 := memLp_expensiveCost hd n κ 2 (by simp)
  rw [variance_add (h1.add h2) h3, variance_add h1 h2, covariance_add_left h1 h2 h3]
  linarith [variance_nonneg (cheapCost (n := n) d α) (expResampleMeasure n),
    variance_nonneg (expensiveCost (n := n) d κ) (expResampleMeasure n),
    covariance_cheapCost_bulkCost_nonneg hd α n κ,
    covariance_cheapCost_expensiveCost_nonneg hd α n κ,
    covariance_bulkCost_expensiveCost_nonneg hd α n κ]

/-- Cauchy–Schwarz variance upper bound
$\mathrm{Var}(W_{n,1} + W_{n,2} + W_{n,3}) \le
(\sqrt{\mathrm{Var}(W_{n,1})} + \sqrt{\mathrm{Var}(W_{n,2})} + \sqrt{\mathrm{Var}(W_{n,3})})^2$
for any $d > 0$. -/
theorem variance_sum_le_sq_sum_sqrt {d : ℝ} (hd : 0 < d) (α : ℝ) (n κ : ℕ) :
    Var[cheapCost (n := n) d α + bulkCost (n := n) d α κ + expensiveCost (n := n) d κ;
        expResampleMeasure n] ≤
      (Real.sqrt (Var[cheapCost (n := n) d α; expResampleMeasure n]) +
        Real.sqrt (Var[bulkCost (n := n) d α κ; expResampleMeasure n]) +
        Real.sqrt (Var[expensiveCost (n := n) d κ; expResampleMeasure n])) ^ 2 := by
  have h1 := memLp_cheapCost hd α n 2 (by simp)
  have h2 := memLp_bulkCost_p hd α n κ 2 (by simp)
  have h3 := memLp_expensiveCost hd n κ 2 (by simp)
  rw [variance_add (h1.add h2) h3, variance_add h1 h2, covariance_add_left h1 h2 h3]
  linarith [(le_abs_self _).trans (abs_covariance_le_sqrt_variance_mul h1 h2),
    (le_abs_self _).trans (abs_covariance_le_sqrt_variance_mul h1 h3),
    (le_abs_self _).trans (abs_covariance_le_sqrt_variance_mul h2 h3),
    Real.sq_sqrt (variance_nonneg (cheapCost (n := n) d α) (expResampleMeasure n)),
    Real.sq_sqrt (variance_nonneg (bulkCost (n := n) d α κ) (expResampleMeasure n)),
    Real.sq_sqrt (variance_nonneg (expensiveCost (n := n) d κ) (expResampleMeasure n))]

end Papers.arxiv_2510_22701
