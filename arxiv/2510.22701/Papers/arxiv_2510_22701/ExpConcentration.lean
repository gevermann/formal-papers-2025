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

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2510_22701.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Moments.IntegrableExpMul
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Resampling Symmetry and Moment Bounds for Greedy Matched Costs

Independence, resampling symmetry, and Gamma-domination moment bounds (Lemma 3.7) for the
exponential greedy recursion $Y_k = \sum_{i=1}^k X_i$ and Weibull$(d)$ matched costs
$\widetilde{Y}_k = Y_k^{1/d}$ under standard Lean axioms (`arXiv:2510.22701v2`). Exponential
concentration tail bounds (Lemma 3.2) live in `Papers.arxiv_2510_22701.ExpTailBounds`.

## Main declarations

* `Papers.arxiv_2510_22701.hasLaw_expStep`, `Papers.arxiv_2510_22701.hasLaw_expStepCopy`,
  `Papers.arxiv_2510_22701.iIndepFun_expStep`, `Papers.arxiv_2510_22701.ae_pos_expStep`,
  `Papers.arxiv_2510_22701.ae_nonneg_expMatchedCost`: marginal exponential laws, mutual
  independence, and almost-sure positivity of the greedy increments and cumulative costs.
* `Papers.arxiv_2510_22701.expSwap`, `Papers.arxiv_2510_22701.measurePreserving_expSwap`,
  `Papers.arxiv_2510_22701.identDistrib_expMatchedCostResampled_seq`,
  `Papers.arxiv_2510_22701.expMatchedCost_sub_expMatchedCostResampled`: measure-preserving
  resampling swap between $X_k$ and $X_k'$, equality in law of the resampled process
  $(Y_j^k)_{j}$, and the difference identity $Y_j - Y_j^k = X_k - X_k'$.
* `Papers.arxiv_2510_22701.integrable_weibullMatchedCost_rpow`,
  `Papers.arxiv_2510_22701.integral_expMatchedCost_rpow_le_gamma`,
  `Papers.arxiv_2510_22701.integral_weibullMatchedCost_rpow_le`,
  `Papers.arxiv_2510_22701.integral_weibullMatchedCost_rpow_le_poly`: Lemma 3.7
  via Gamma stochastic domination and log-convexity of $\Gamma$.

## Source correspondence

Corresponds to `matching_rev_11092026.tex` (`arXiv:2510.22701v2`):
Section 3 resampling identities around `\label{YYk}` and Lemma 3.7.
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_22701
open scoped Papers.arxiv_2510_22701

/-! ### Section 1: Measurability, Marginal Laws, Independence, and Resampling Symmetry -/

/-- Measurability of the exponential greedy increment `expStep k`. -/
theorem measurable_expStep {n : ℕ} (k : ℕ) : Measurable (expStep (n := n) k) := by
  have hfun : (expStep (n := n) k) =
      fun ω ↦ if hk : 1 ≤ k ∧ k ≤ n then ω.1 ⟨k - 1, by omega⟩ else 0 := by
    funext ω; exact expStep_def k ω
  rw [hfun]
  by_cases hk : 1 ≤ k ∧ k ≤ n
  · simp only [hk]
    exact (measurable_pi_apply (⟨k - 1, by omega⟩ : Fin n)).comp measurable_fst
  · simp only [hk, dite_false]
    exact measurable_const

/-- Measurability of the resampled exponential increment `expStepCopy k`. -/
theorem measurable_expStepCopy {n : ℕ} (k : ℕ) : Measurable (expStepCopy (n := n) k) := by
  have hfun : (expStepCopy (n := n) k) =
      fun ω ↦ if hk : 1 ≤ k ∧ k ≤ n then ω.2 ⟨k - 1, by omega⟩ else 0 := by
    funext ω; exact expStepCopy_def k ω
  rw [hfun]
  by_cases hk : 1 ≤ k ∧ k ≤ n
  · simp only [hk]
    exact (measurable_pi_apply (⟨k - 1, by omega⟩ : Fin n)).comp measurable_snd
  · simp only [hk, dite_false]
    exact measurable_const

/-- Measurability of the cumulative exponential cost `expMatchedCost k`. -/
theorem measurable_expMatchedCost {n : ℕ} (k : ℕ) : Measurable (expMatchedCost (n := n) k) := by
  have hfun : (expMatchedCost (n := n) k) = fun ω ↦ ∑ i ∈ Finset.Icc 1 k, expStep i ω := by
    funext ω; exact expMatchedCost_def k ω
  rw [hfun]
  exact Finset.measurable_sum _ fun i _ ↦ measurable_expStep i

/-- Measurability of the resampled cumulative exponential cost `expMatchedCostResampled k j`. -/
theorem measurable_expMatchedCostResampled {n : ℕ} (k j : ℕ) :
    Measurable (expMatchedCostResampled (n := n) k j) := by
  have hfun : (expMatchedCostResampled (n := n) k j) =
      fun ω ↦ if j < k then expMatchedCost j ω
        else (∑ i ∈ (Finset.Icc 1 j).erase k, expStep i ω) + expStepCopy k ω := by
    funext ω; exact expMatchedCostResampled_def k j ω
  rw [hfun]
  by_cases hjk : j < k
  · simp only [hjk, ite_true]
    exact measurable_expMatchedCost j
  · simp only [hjk, ite_false]
    exact (Finset.measurable_sum _ fun i _ ↦ measurable_expStep i).add (measurable_expStepCopy k)

/-- Measurability of the Weibull$(d)$ matched cost `weibullMatchedCost d k`. -/
theorem measurable_weibullMatchedCost {n : ℕ} (d : ℝ) (k : ℕ) :
    Measurable (weibullMatchedCost (n := n) d k) := by
  have hfun : (weibullMatchedCost (n := n) d k) = fun ω ↦ (expMatchedCost k ω) ^ (1 / d) := by
    funext ω; exact weibullMatchedCost_def d k ω
  rw [hfun]
  exact (measurable_expMatchedCost k).pow_const (1 / d)

private lemma rate_eq_nat_sub_add_one {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ((n : ℝ) - ((⟨k - 1, by omega⟩ : Fin n).1 : ℝ)) ^ 2 = (((n - k + 1 : ℕ) : ℝ)) ^ 2 := by
  congr 1
  have h1 : n - k + 1 = n - (k - 1) := by omega
  have h2 : ((⟨k - 1, by omega⟩ : Fin n).1 : ℝ) = ((k - 1 : ℕ) : ℝ) := rfl
  rw [h1, h2, Nat.cast_sub (by omega : k - 1 ≤ n)]

/-- Marginal law of $X_k$ under `expResampleMeasure n`: for $1 \le k \le n$,
$X_k \sim \mathrm{Exp}((n - k + 1)^2)$. -/
theorem hasLaw_expStep {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    HasLaw (expStep (n := n) k) (expMeasure ((((n - k + 1 : ℕ) : ℝ)) ^ 2))
      (expResampleMeasure n) := by
  have hk : 1 ≤ k ∧ k ≤ n := ⟨hk1, hkn⟩
  let i : Fin n := ⟨k - 1, by omega⟩
  have hfun : expStep (n := n) k = (Function.eval i) ∘ Prod.fst := by
    funext ω
    rw [expStep_def]
    simp [hk, i]
  have hprob : ∀ j : Fin n, IsProbabilityMeasure (expMeasure (((n - j.1 : ℝ)) ^ 2)) := fun j ↦ by
    have hpos : (0 : ℝ) < ((n - j.1 : ℝ)) ^ 2 := by
      have hj : (j.1 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr j.2
      positivity
    exact isProbabilityMeasure_expMeasure hpos
  have hmp1 : MeasurePreserving Prod.fst (expResampleMeasure n) (expIncrementMeasure n) := by
    rw [expResampleMeasure_def]
    exact measurePreserving_fst
  have hmp2 : MeasurePreserving (Function.eval i) (expIncrementMeasure n)
      (expMeasure (((n - i.1 : ℝ)) ^ 2)) := by
    rw [expIncrementMeasure_def]
    exact measurePreserving_eval (fun j : Fin n ↦ expMeasure (((n - j.1 : ℝ)) ^ 2)) i
  have hmp := hmp2.comp hmp1
  rw [rate_eq_nat_sub_add_one hk1 hkn] at hmp
  refine ⟨(measurable_expStep k).aemeasurable, ?_⟩
  rw [hfun]
  exact hmp.map_eq

/-- Marginal law of the resampled copy $X_k'$ under `expResampleMeasure n`: for $1 \le k \le n$,
$X_k' \sim \mathrm{Exp}((n - k + 1)^2)$. -/
theorem hasLaw_expStepCopy {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    HasLaw (expStepCopy (n := n) k) (expMeasure ((((n - k + 1 : ℕ) : ℝ)) ^ 2))
      (expResampleMeasure n) := by
  have hk : 1 ≤ k ∧ k ≤ n := ⟨hk1, hkn⟩
  let i : Fin n := ⟨k - 1, by omega⟩
  have hfun : expStepCopy (n := n) k = (Function.eval i) ∘ Prod.snd := by
    funext ω
    rw [expStepCopy_def]
    simp [hk, i]
  have hprob : ∀ j : Fin n, IsProbabilityMeasure (expMeasure (((n - j.1 : ℝ)) ^ 2)) := fun j ↦ by
    have hpos : (0 : ℝ) < ((n - j.1 : ℝ)) ^ 2 := by
      have hj : (j.1 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr j.2
      positivity
    exact isProbabilityMeasure_expMeasure hpos
  have hmp1 : MeasurePreserving Prod.snd (expResampleMeasure n) (expIncrementMeasure n) := by
    rw [expResampleMeasure_def]
    exact measurePreserving_snd
  have hmp2 : MeasurePreserving (Function.eval i) (expIncrementMeasure n)
      (expMeasure (((n - i.1 : ℝ)) ^ 2)) := by
    rw [expIncrementMeasure_def]
    exact measurePreserving_eval (fun j : Fin n ↦ expMeasure (((n - j.1 : ℝ)) ^ 2)) i
  have hmp := hmp2.comp hmp1
  rw [rate_eq_nat_sub_add_one hk1 hkn] at hmp
  refine ⟨(measurable_expStepCopy k).aemeasurable, ?_⟩
  rw [hfun]
  exact hmp.map_eq

/-- Almost-sure strict positivity of $X_k$ for $1 \le k \le n$. -/
theorem ae_pos_expStep {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∀ᵐ ω ∂expResampleMeasure n, 0 < expStep (n := n) k ω :=
  TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hasLaw_expStep hk1 hkn)

/-- Almost-sure strict positivity of $X_k'$ for $1 \le k \le n$. -/
theorem ae_pos_expStepCopy {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∀ᵐ ω ∂expResampleMeasure n, 0 < expStepCopy (n := n) k ω :=
  TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hasLaw_expStepCopy hk1 hkn)

/-- Almost-sure non-negativity of `expStep k` for all $k \in \mathbb{N}$. -/
theorem ae_nonneg_expStep {n : ℕ} (k : ℕ) :
    ∀ᵐ ω ∂expResampleMeasure n, 0 ≤ expStep (n := n) k ω := by
  by_cases hk : 1 ≤ k ∧ k ≤ n
  · filter_upwards [ae_pos_expStep hk.1 hk.2] with ω hω using hω.le
  · refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [expStep_def]
    simp [hk]

/-- Almost-sure non-negativity of `expStepCopy k` for all $k \in \mathbb{N}$. -/
theorem ae_nonneg_expStepCopy {n : ℕ} (k : ℕ) :
    ∀ᵐ ω ∂expResampleMeasure n, 0 ≤ expStepCopy (n := n) k ω := by
  by_cases hk : 1 ≤ k ∧ k ≤ n
  · filter_upwards [ae_pos_expStepCopy hk.1 hk.2] with ω hω using hω.le
  · refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [expStepCopy_def]
    simp [hk]

/-- Almost-sure non-negativity of `expMatchedCost k` for all $k \in \mathbb{N}$. -/
theorem ae_nonneg_expMatchedCost {n : ℕ} (k : ℕ) :
    ∀ᵐ ω ∂expResampleMeasure n, 0 ≤ expMatchedCost (n := n) k ω := by
  have hall : ∀ᵐ ω ∂expResampleMeasure n, ∀ i ∈ Finset.Icc 1 k, 0 ≤ expStep (n := n) i ω :=
    (ae_all_iff.mpr fun i ↦ ae_nonneg_expStep (n := n) i).mono fun ω hω i _ ↦ hω i
  filter_upwards [hall] with ω hω
  rw [expMatchedCost_def]
  exact Finset.sum_nonneg hω

/-- Almost-sure strict positivity of `expMatchedCost k` for $1 \le k$ and $1 \le n$. -/
theorem ae_pos_expMatchedCost {n k : ℕ} (hk1 : 1 ≤ k) (hn1 : 1 ≤ n) :
    ∀ᵐ ω ∂expResampleMeasure n, 0 < expMatchedCost (n := n) k ω := by
  have hall : ∀ᵐ ω ∂expResampleMeasure n, ∀ i ∈ Finset.Icc 1 k, 0 ≤ expStep (n := n) i ω :=
    (ae_all_iff.mpr fun i ↦ ae_nonneg_expStep (n := n) i).mono fun ω hω i _ ↦ hω i
  filter_upwards [hall, ae_pos_expStep (n := n) (k := 1) le_rfl hn1] with ω hω h1
  rw [expMatchedCost_def]
  exact Finset.sum_pos' hω ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk1⟩, h1⟩

/-- Almost-sure non-negativity of `expMatchedCostResampled k j` for all $k, j \in \mathbb{N}$. -/
theorem ae_nonneg_expMatchedCostResampled {n : ℕ} (k j : ℕ) :
    ∀ᵐ ω ∂expResampleMeasure n, 0 ≤ expMatchedCostResampled (n := n) k j ω := by
  have hall : ∀ᵐ ω ∂expResampleMeasure n, ∀ i ∈ Finset.Icc 1 j, 0 ≤ expStep (n := n) i ω :=
    (ae_all_iff.mpr fun i ↦ ae_nonneg_expStep (n := n) i).mono fun ω hω i _ ↦ hω i
  filter_upwards [hall, ae_nonneg_expStepCopy (n := n) k, ae_nonneg_expMatchedCost (n := n) j]
    with ω hω hk hj
  rw [expMatchedCostResampled_def]
  split_ifs
  · exact hj
  · exact add_nonneg (Finset.sum_nonneg fun i hi ↦ hω i (Finset.mem_of_mem_erase hi)) hk

/-- Mutual independence of the $n$ exponential increments $(X_1, \dots, X_n)$ under
`expResampleMeasure n`. -/
theorem iIndepFun_expStep (n : ℕ) :
    iIndepFun (fun i : Fin n ↦ expStep (n := n) (i.1 + 1)) (expResampleMeasure n) := by
  have hprob : ∀ j : Fin n, IsProbabilityMeasure (expMeasure (((n - j.1 : ℝ)) ^ 2)) := fun j ↦ by
    have hpos : (0 : ℝ) < ((n - j.1 : ℝ)) ^ 2 := by
      have hj : (j.1 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr j.2
      positivity
    exact isProbabilityMeasure_expMeasure hpos
  have hind_pi : iIndepFun (fun i : Fin n ↦ fun x : ExpSample n ↦ x i) (expIncrementMeasure n) := by
    rw [expIncrementMeasure_def]
    exact iIndepFun_pi fun i ↦ measurable_id.aemeasurable
  have hmp : MeasurePreserving Prod.fst (expResampleMeasure n) (expIncrementMeasure n) := by
    rw [expResampleMeasure_def]
    exact measurePreserving_fst
  have hfun : (fun i : Fin n ↦ expStep (n := n) (i.1 + 1)) =
      fun i ω ↦ (Prod.fst ω) i := by
    funext i ω
    have hi : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ n := ⟨by omega, by omega⟩
    rw [expStep_def]
    simp [hi]
  rw [hfun, iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hpre : ∀ i, (fun ω : ExpResampleSample n ↦ ω.1 i) ⁻¹' sets i =
      Prod.fst ⁻¹' ((fun x : ExpSample n ↦ x i) ⁻¹' sets i) := fun _ ↦ rfl
  have hinter : (⋂ i ∈ S, (fun ω : ExpResampleSample n ↦ ω.1 i) ⁻¹' sets i) =
      Prod.fst ⁻¹' (⋂ i ∈ S, (fun x : ExpSample n ↦ x i) ⁻¹' sets i) := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage]
  have hmeas_inter : MeasurableSet (⋂ i ∈ S, (fun x : ExpSample n ↦ x i) ⁻¹' sets i) :=
    Finset.measurableSet_biInter S fun i hi ↦ (hsets i hi).preimage (measurable_pi_apply i)
  rw [hinter, hmp.measure_preimage hmeas_inter.nullMeasurableSet]
  have heq := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind_pi) S hsets
  rw [heq]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [hpre i,
    hmp.measure_preimage ((hsets i hi).preimage (measurable_pi_apply i)).nullMeasurableSet]

/-- Coordinate swap map exchanging $X_k$ and $X_k'$ on `ExpResampleSample n` when $1 \le k \le n$
(and acting as the identity otherwise). -/
def expSwap (n k : ℕ) (ω : ExpResampleSample n) : ExpResampleSample n :=
  if hk : 1 ≤ k ∧ k ≤ n then
    (fun i ↦ if i = (⟨k - 1, by omega⟩ : Fin n) then ω.2 ⟨k - 1, by omega⟩ else ω.1 i,
     fun i ↦ if i = (⟨k - 1, by omega⟩ : Fin n) then ω.1 ⟨k - 1, by omega⟩ else ω.2 i)
  else ω

theorem expSwap_def (n k : ℕ) (ω : ExpResampleSample n) :
    expSwap n k ω =
      if hk : 1 ≤ k ∧ k ≤ n then
        (fun i ↦ if i = (⟨k - 1, by omega⟩ : Fin n) then ω.2 ⟨k - 1, by omega⟩ else ω.1 i,
         fun i ↦ if i = (⟨k - 1, by omega⟩ : Fin n) then ω.1 ⟨k - 1, by omega⟩ else ω.2 i)
      else ω := by rfl

/-- Swapping $X_k$ and $X_k'$ preserves `expResampleMeasure n`. -/
theorem measurePreserving_expSwap (n k : ℕ) :
    MeasurePreserving (expSwap n k) (expResampleMeasure n) (expResampleMeasure n) := by
  by_cases hk : 1 ≤ k ∧ k ≤ n
  · let i₀ : Fin n := ⟨k - 1, by omega⟩
    let μ : Fin n → Measure ℝ := fun j ↦ expMeasure (((n - j.1 : ℝ)) ^ 2)
    have hprob : ∀ j : Fin n, IsProbabilityMeasure (μ j) := fun j ↦ by
      have hpos : (0 : ℝ) < ((n - j.1 : ℝ)) ^ 2 := by
        have hj : (j.1 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr j.2
        positivity
      exact isProbabilityMeasure_expMeasure hpos
    let μsum : Fin n ⊕ Fin n → Measure ℝ := Sum.elim μ μ
    have hprob_sum : ∀ s : Fin n ⊕ Fin n, IsProbabilityMeasure (μsum s) := by
      rintro (j | j) <;> exact hprob j
    let e : (Fin n ⊕ Fin n → ℝ) ≃ᵐ ExpResampleSample n :=
      MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n ↦ ℝ)
    let σ : Fin n ⊕ Fin n ≃ Fin n ⊕ Fin n := Equiv.swap (Sum.inl i₀) (Sum.inr i₀)
    have hμσ : (fun s ↦ μsum (σ s)) = μsum := by
      funext s
      rcases s with j | j
      · by_cases hj : j = i₀
        · subst hj; simp [σ, μsum]
        · have hne1 : Sum.inl j ≠ (Sum.inl i₀ : Fin n ⊕ Fin n) := by simp [hj]
          have hne2 : Sum.inl j ≠ (Sum.inr i₀ : Fin n ⊕ Fin n) := by simp
          simp [σ, Equiv.swap_apply_of_ne_of_ne hne1 hne2, μsum]
      · by_cases hj : j = i₀
        · subst hj; simp [σ, μsum]
        · have hne1 : Sum.inr j ≠ (Sum.inl i₀ : Fin n ⊕ Fin n) := by simp
          have hne2 : Sum.inr j ≠ (Sum.inr i₀ : Fin n ⊕ Fin n) := by simp [hj]
          simp [σ, Equiv.swap_apply_of_ne_of_ne hne1 hne2, μsum]
    have hmp_e : MeasurePreserving e (Measure.pi μsum) (expResampleMeasure n) := by
      rw [expResampleMeasure_def, expIncrementMeasure_def]
      exact measurePreserving_sumPiEquivProdPi μsum
    have hmp_esymm : MeasurePreserving e.symm (expResampleMeasure n) (Measure.pi μsum) := by
      rw [expResampleMeasure_def, expIncrementMeasure_def]
      exact measurePreserving_sumPiEquivProdPi_symm μsum
    have hmp_σ : MeasurePreserving
        (MeasurableEquiv.piCongrLeft (fun _ : Fin n ⊕ Fin n ↦ ℝ) σ)
        (Measure.pi μsum) (Measure.pi μsum) := by
      have h := measurePreserving_piCongrLeft (α := fun _ : Fin n ⊕ Fin n ↦ ℝ) μsum σ
      rwa [hμσ] at h
    have hcomp : expSwap n k =
        e ∘ (MeasurableEquiv.piCongrLeft (fun _ : Fin n ⊕ Fin n ↦ ℝ) σ) ∘ e.symm := by
      funext ω
      rw [expSwap_def]
      simp only [hk, Function.comp_apply]
      have he_inl : ∀ i : Fin n, e.symm ω (Sum.inl i) = ω.1 i := fun i ↦ by
        change (Equiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n ↦ ℝ)).symm ω (Sum.inl i) = ω.1 i
        rfl
      have he_inr : ∀ i : Fin n, e.symm ω (Sum.inr i) = ω.2 i := fun i ↦ by
        change (Equiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n ↦ ℝ)).symm ω (Sum.inr i) = ω.2 i
        rfl
      apply Prod.ext <;> funext i
      · change (if i = i₀ then ω.2 i₀ else ω.1 i) =
          (e (MeasurableEquiv.piCongrLeft (fun _ : Fin n ⊕ Fin n ↦ ℝ) σ (e.symm ω))).1 i
        have hrhs : (e (MeasurableEquiv.piCongrLeft (fun _ : Fin n ⊕ Fin n ↦ ℝ) σ
            (e.symm ω))).1 i = e.symm ω (σ.symm (Sum.inl i)) := by
          simp only [e, MeasurableEquiv.coe_sumPiEquivProdPi, MeasurableEquiv.piCongrLeft,
            MeasurableEquiv.coe_mk, Equiv.sumPiEquivProdPi]
          exact Equiv.piCongrLeft_apply_eq_cast (P := fun _ : Fin n ⊕ Fin n ↦ ℝ) (e := σ)
            (e.symm ω) (Sum.inl i)
        rw [hrhs]
        by_cases hi : i = i₀
        · subst hi; simp [σ, he_inr]
        · have hne1 : Sum.inl i ≠ (Sum.inl i₀ : Fin n ⊕ Fin n) := by simp [hi]
          have hne2 : Sum.inl i ≠ (Sum.inr i₀ : Fin n ⊕ Fin n) := by simp
          simp [σ, hi, Equiv.swap_apply_of_ne_of_ne hne1 hne2, he_inl]
      · change (if i = i₀ then ω.1 i₀ else ω.2 i) =
          (e (MeasurableEquiv.piCongrLeft (fun _ : Fin n ⊕ Fin n ↦ ℝ) σ (e.symm ω))).2 i
        have hrhs : (e (MeasurableEquiv.piCongrLeft (fun _ : Fin n ⊕ Fin n ↦ ℝ) σ
            (e.symm ω))).2 i = e.symm ω (σ.symm (Sum.inr i)) := by
          simp only [e, MeasurableEquiv.coe_sumPiEquivProdPi, MeasurableEquiv.piCongrLeft,
            MeasurableEquiv.coe_mk, Equiv.sumPiEquivProdPi]
          exact Equiv.piCongrLeft_apply_eq_cast (P := fun _ : Fin n ⊕ Fin n ↦ ℝ) (e := σ)
            (e.symm ω) (Sum.inr i)
        rw [hrhs]
        by_cases hi : i = i₀
        · subst hi; simp [σ, he_inl]
        · have hne1 : Sum.inr i ≠ (Sum.inl i₀ : Fin n ⊕ Fin n) := by simp
          have hne2 : Sum.inr i ≠ (Sum.inr i₀ : Fin n ⊕ Fin n) := by simp [hi]
          simp [σ, hi, Equiv.swap_apply_of_ne_of_ne hne1 hne2, he_inr]
    rw [hcomp]
    exact hmp_e.comp (hmp_σ.comp hmp_esymm)
  · have hid : expSwap n k = id := by
      funext ω; rw [expSwap_def]; simp [hk]
    rw [hid]
    exact MeasurePreserving.id _

private lemma expMatchedCost_comp_expSwap {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (j : ℕ)
    (ω : ExpResampleSample n) :
    expMatchedCost (n := n) j (expSwap n k ω) = expMatchedCostResampled (n := n) k j ω := by
  have hk : 1 ≤ k ∧ k ≤ n := ⟨hk1, hkn⟩
  have hstep : ∀ i : ℕ, expStep (n := n) i (expSwap n k ω) =
      if i = k then expStepCopy (n := n) k ω else expStep (n := n) i ω := by
    intro i
    by_cases hik : i = k
    · subst hik
      rw [expStep_def, expStepCopy_def, expSwap_def]
      simp [hk]
    · rw [expStep_def, expStep_def]
      by_cases hi : 1 ≤ i ∧ i ≤ n
      · rw [expSwap_def]
        have hne : (⟨i - 1, by omega⟩ : Fin n) ≠ ⟨k - 1, by omega⟩ := by
          intro heq
          have : i - 1 = k - 1 := congrArg Fin.val heq
          omega
        simp [hik, hi, hk, hne]
      · simp [hik, hi]
  rw [expMatchedCost_def, expMatchedCostResampled_def]
  by_cases hjk : j < k
  · simp only [hjk, ite_true]
    rw [expMatchedCost_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≠ k := by
      have := (Finset.mem_Icc.mp hi).2
      omega
    rw [hstep i]
    simp [hik]
  · simp only [hjk, ite_false]
    have hmem : k ∈ Finset.Icc 1 j := Finset.mem_Icc.mpr ⟨hk1, by omega⟩
    rw [← Finset.sum_erase_add _ _ hmem, hstep k]
    simp only [ite_true]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hstep i]
    simp [Finset.ne_of_mem_erase hi]

/-- Resampling symmetry of the full process: for $1 \le k \le n$, the resampled sequence
$(Y_j^k)_{j \in \mathbb{N}}$ has the exact same law as $(Y_j)_{j \in \mathbb{N}}$ under
`expResampleMeasure n`. -/
theorem identDistrib_expMatchedCostResampled_seq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    IdentDistrib (fun ω j ↦ expMatchedCostResampled (n := n) k j ω)
      (fun ω j ↦ expMatchedCost (n := n) j ω)
      (expResampleMeasure n) (expResampleMeasure n) := by
  have hmeas_res : Measurable (fun ω j ↦ expMatchedCostResampled (n := n) k j ω) :=
    Measurable.of_eval fun j ↦ measurable_expMatchedCostResampled k j
  have hmeas_orig : Measurable (fun ω j ↦ expMatchedCost (n := n) j ω) :=
    Measurable.of_eval fun j ↦ measurable_expMatchedCost j
  refine ⟨hmeas_res.aemeasurable, hmeas_orig.aemeasurable, ?_⟩
  have hcomp : (fun ω j ↦ expMatchedCostResampled (n := n) k j ω) =
      (fun ω j ↦ expMatchedCost (n := n) j ω) ∘ expSwap n k := by
    funext ω j
    exact (expMatchedCost_comp_expSwap hk1 hkn j ω).symm
  rw [hcomp, ← Measure.map_map hmeas_orig (measurePreserving_expSwap n k).measurable,
    (measurePreserving_expSwap n k).map_eq]

/-- Marginal resampling symmetry: for $1 \le k \le n$ and any $j \in \mathbb{N}$, $Y_j^k$ and $Y_j$
are identically distributed under `expResampleMeasure n`. -/
theorem identDistrib_expMatchedCostResampled {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (j : ℕ) :
    IdentDistrib (expMatchedCostResampled (n := n) k j) (expMatchedCost (n := n) j)
      (expResampleMeasure n) (expResampleMeasure n) :=
  (identDistrib_expMatchedCostResampled_seq hk1 hkn).comp (measurable_pi_apply j)

/-- Resampling difference formula: for $1 \le k \le j$, $Y_j - Y_j^k = X_k - X_k'$. -/
theorem expMatchedCost_sub_expMatchedCostResampled {n k j : ℕ} (hk1 : 1 ≤ k) (hkj : k ≤ j)
    (ω : ExpResampleSample n) :
    expMatchedCost (n := n) j ω - expMatchedCostResampled (n := n) k j ω =
      expStep (n := n) k ω - expStepCopy (n := n) k ω := by
  have hnot : ¬ j < k := by omega
  rw [expMatchedCost_def, expMatchedCostResampled_def]
  simp only [hnot, ite_false]
  have hmem : k ∈ Finset.Icc 1 j := Finset.mem_Icc.mpr ⟨hk1, hkj⟩
  rw [← Finset.sum_erase_add _ _ hmem]
  ring

/-- Resampling difference formula below index $k$: for $j < k$, $Y_j - Y_j^k = 0$. -/
theorem expMatchedCost_sub_expMatchedCostResampled_of_lt {n k j : ℕ} (hjk : j < k)
    (ω : ExpResampleSample n) :
    expMatchedCost (n := n) j ω - expMatchedCostResampled (n := n) k j ω = 0 := by
  rw [expMatchedCostResampled_def]
  simp [hjk]

/-! ### Section 2: Lemma 3.7 Moment Bounds via Gamma Domination -/

private noncomputable def unitExpPi (n : ℕ) : Measure (ExpSample n) :=
  Measure.pi fun _ : Fin n ↦ expMeasure 1

private instance instIsProbabilityMeasureUnitExpPi (n : ℕ) :
    IsProbabilityMeasure (unitExpPi n) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  unfold unitExpPi
  infer_instance

private noncomputable def expScaleMap (n : ℕ) (z : ExpSample n) : ExpSample n :=
  fun i ↦ (((n - i.1 : ℝ)) ^ 2)⁻¹ * z i

private lemma measurePreserving_expScaleMap (n : ℕ) :
    MeasurePreserving (expScaleMap n) (unitExpPi n) (expIncrementMeasure n) := by
  have h1 : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hprob : ∀ i : Fin n, IsProbabilityMeasure (expMeasure (((n - i.1 : ℝ)) ^ 2)) := fun i ↦ by
    have hpos : (0 : ℝ) < ((n - i.1 : ℝ)) ^ 2 := by
      have hi : (i.1 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr i.2
      positivity
    exact isProbabilityMeasure_expMeasure hpos
  have hmp_coord : ∀ i : Fin n,
      MeasurePreserving (fun x : ℝ ↦ (((n - i.1 : ℝ)) ^ 2)⁻¹ * x)
        (expMeasure 1) (expMeasure (((n - i.1 : ℝ)) ^ 2)) := by
    intro i
    have hpos : (0 : ℝ) < ((n - i.1 : ℝ)) ^ 2 := by
      have hi : (i.1 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr i.2
      positivity
    have hc : (0 : ℝ) < (((n - i.1 : ℝ)) ^ 2)⁻¹ := inv_pos.mpr hpos
    refine ⟨measurable_const_mul _, ?_⟩
    rw [TauCeti.Probability.expMeasure_map_const_mul hc, div_inv_eq_mul, one_mul]
  have hpi := measurePreserving_pi (fun _ : Fin n ↦ expMeasure 1)
    (fun i : Fin n ↦ expMeasure (((n - i.1 : ℝ)) ^ 2)) hmp_coord
  rw [unitExpPi, expIncrementMeasure_def]
  exact hpi

private lemma expMatchedCost_eq_sum_fin {n k : ℕ} (hkn : k ≤ n) (ω : ExpResampleSample n) :
    expMatchedCost (n := n) k ω =
      ∑ i : Fin n, if i.1 < k then ω.1 i else 0 := by
  rw [expMatchedCost_def]
  have hcard : (Finset.Icc 1 k) = (Finset.range k).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hm1, hmk⟩
      exact ⟨m - 1, by omega, by omega⟩
    · rintro ⟨j, hjk, rfl⟩
      omega
  rw [hcard, Finset.sum_map]
  symm
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ ↦ i.1) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  · intro i₁ _ i₂ _ h
    exact Fin.ext h
  · intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩, rfl⟩
  · intro i hi
    have hik : i.1 < k := (Finset.mem_filter.mp hi).2
    have h1 : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ n := ⟨by omega, by omega⟩
    simp only [Function.Embedding.coeFn_mk]
    rw [expStep_def]
    simp [h1]

private lemma expMatchedCost_of_gt {n k : ℕ} (hkn : n < k) (ω : ExpResampleSample n) :
    expMatchedCost (n := n) k ω = expMatchedCost (n := n) n ω := by
  rw [expMatchedCost_def, expMatchedCost_def]
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hkn.le) fun i hi hni ↦ ?_
  have h1 : ¬ (1 ≤ i ∧ i ≤ n) := by
    simp only [Finset.mem_Icc] at hi hni
    omega
  rw [expStep_def]
  simp [h1]

private lemma map_sum_unitExpPi_succ (k : ℕ) :
    (unitExpPi (k + 1)).map (fun z ↦ ∑ j : Fin (k + 1), z j) =
      expMeasure 1 ∗ ((unitExpPi k).map (fun z ↦ ∑ j : Fin k, z j)) := by
  have h1 : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ expMeasure 1) 0
  have hsum_m : Measurable (fun u : Fin k → ℝ ↦ ∑ j : Fin k, u j) :=
    Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j
  have hprod_m : Measurable (Prod.map (id : ℝ → ℝ) (fun u : Fin k → ℝ ↦ ∑ j : Fin k, u j)) :=
    measurable_id.prodMap hsum_m
  have hadd_m : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := measurable_fst.add measurable_snd
  have hsum : (fun z : Fin (k + 1) → ℝ ↦ ∑ j : Fin (k + 1), z j) =
      (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘
        Prod.map id (fun u : Fin k → ℝ ↦ ∑ j : Fin k, u j) ∘
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0 := by
    funext z
    simp [Fin.sum_univ_succ, MeasurableEquiv.piFinSuccAbove, Fin.tail]
  rw [unitExpPi, unitExpPi, hsum,
    ← Measure.map_map hadd_m (hprod_m.comp (MeasurableEquiv.piFinSuccAbove _ 0).measurable),
    ← Measure.map_map hprod_m (MeasurableEquiv.piFinSuccAbove _ 0).measurable,
    hmp.map_eq, ← Measure.map_prod_map _ _ measurable_id hsum_m, Measure.map_id]
  rfl

private lemma map_sum_unitExpPi_eq_gammaMeasure {n : ℕ} (hn : 1 ≤ n) :
    (unitExpPi n).map (fun z : ExpSample n ↦ ∑ i : Fin n, z i) = gammaMeasure (n : ℝ) 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction m with
  | zero =>
    have h1 : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    have hfun : (fun z : Fin 1 → ℝ ↦ ∑ j : Fin 1, z j) =
        MeasurableEquiv.funUnique (Fin 1) ℝ := by
      funext z; simp [MeasurableEquiv.funUnique]
    rw [unitExpPi, hfun]
    exact (measurePreserving_funUnique (expMeasure 1) (Fin 1)).map_eq.trans (by simp [expMeasure])
  | succ m ih =>
    have h1 : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    rw [map_sum_unitExpPi_succ (m + 1), ih (by omega),
      show expMeasure 1 = gammaMeasure 1 1 from rfl,
      TauCeti.Probability.gammaMeasure_conv_gammaMeasure one_pos (by positivity) one_pos]
    congr 1
    push_cast
    ring

private lemma integrable_sum_unitExpPi_rpow {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : 0 < q) :
    Integrable (fun z : ExpSample n ↦ (∑ i : Fin n, z i) ^ q) (unitExpPi n) := by
  have hsum_m : Measurable (fun z : ExpSample n ↦ ∑ i : Fin n, z i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
  have hmap : (unitExpPi n).map (fun z : ExpSample n ↦ ∑ i : Fin n, z i) =
      gammaMeasure (n : ℝ) 1 :=
    map_sum_unitExpPi_eq_gammaMeasure hn
  have hint_g : Integrable (fun x : ℝ ↦ x ^ q) (gammaMeasure (n : ℝ) 1) := by
    rw [TauCeti.Probability.integrable_rpow_gammaMeasure_iff (by positivity) one_pos]
    have : (0 : ℝ) < (n : ℝ) := by positivity
    linarith
  rw [← hmap] at hint_g
  exact (integrable_map_measure hint_g.aestronglyMeasurable hsum_m.aemeasurable).mp hint_g

private lemma integral_sum_unitExpPi_rpow {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : 0 < q) :
    ∫ z : ExpSample n, (∑ i : Fin n, z i) ^ q ∂unitExpPi n =
      Real.Gamma ((n : ℝ) + q) / Real.Gamma (n : ℝ) := by
  have hsum_m : Measurable (fun z : ExpSample n ↦ ∑ i : Fin n, z i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
  have hmap : (unitExpPi n).map (fun z : ExpSample n ↦ ∑ i : Fin n, z i) =
      gammaMeasure (n : ℝ) 1 :=
    map_sum_unitExpPi_eq_gammaMeasure hn
  have hint_g : Integrable (fun x : ℝ ↦ x ^ q) (gammaMeasure (n : ℝ) 1) := by
    rw [TauCeti.Probability.integrable_rpow_gammaMeasure_iff (by positivity) one_pos]
    have : (0 : ℝ) < (n : ℝ) := by positivity
    linarith
  have heq : ∫ x : ℝ, x ^ q ∂((unitExpPi n).map (fun z : ExpSample n ↦ ∑ i : Fin n, z i)) =
      ∫ z : ExpSample n, (∑ i : Fin n, z i) ^ q ∂unitExpPi n :=
    integral_map hsum_m.aemeasurable (hmap ▸ hint_g.aestronglyMeasurable)
  have hnq : -(n : ℝ) < q := by
    have : (0 : ℝ) < (n : ℝ) := by positivity
    linarith
  rw [← heq, hmap, TauCeti.Probability.integral_rpow_gammaMeasure (by positivity) one_pos hnq]
  simp

private lemma ae_nonneg_unitExpPi (n : ℕ) :
    ∀ᵐ z ∂unitExpPi n, ∀ i : Fin n, 0 ≤ z i := by
  have h1 : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [ae_all_iff]
  intro i
  have hmp : MeasurePreserving (Function.eval i) (unitExpPi n) (expMeasure 1) :=
    measurePreserving_eval (fun _ : Fin n ↦ expMeasure 1) i
  have hpos : ∀ᵐ z ∂unitExpPi n, 0 < z i :=
    hmp.quasiMeasurePreserving.ae (TauCeti.Probability.ae_pos_expMeasure 1)
  filter_upwards [hpos] with z hz using hz.le

/-- Exact identity $\mathbb{E}[\widetilde{Y}_k^r] = \mathbb{E}[Y_k^{r/d}]$ for $d > 0$ and any
$r \in \mathbb{R}$. -/
theorem integral_weibullMatchedCost_rpow_eq {n : ℕ} {d r : ℝ} (k : ℕ) :
    ∫ ω, (weibullMatchedCost (n := n) d k ω) ^ r ∂expResampleMeasure n =
      ∫ ω, (expMatchedCost (n := n) k ω) ^ (r / d) ∂expResampleMeasure n := by
  refine integral_congr_ae ?_
  filter_upwards [ae_nonneg_expMatchedCost (n := n) k] with ω hω
  rw [weibullMatchedCost_def, ← Real.rpow_mul hω, one_div_mul_eq_div]

/-- Integrability of $(Y_k)^q$ for all $q > 0$, $n, k \in \mathbb{N}$. -/
theorem integrable_expMatchedCost_rpow {n : ℕ} {q : ℝ} (hq : 0 < q) (k : ℕ) :
    Integrable (fun ω ↦ (expMatchedCost (n := n) k ω) ^ q) (expResampleMeasure n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : (fun ω : ExpResampleSample 0 ↦ (expMatchedCost (n := 0) k ω) ^ q) =
        fun _ ↦ 0 := by
      funext ω
      have h0 : expMatchedCost (n := 0) k ω = 0 := by
        rw [expMatchedCost_def]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [expStep_def]
        split_ifs with h
        · omega
        · rfl
      rw [h0, Real.zero_rpow hq.ne']
    rw [hzero]
    exact integrable_zero _ _ _
  · let k' := min k n
    have hkeq : (fun ω ↦ (expMatchedCost (n := n) k ω) ^ q) =
        fun ω ↦ (expMatchedCost (n := n) k' ω) ^ q := by
      funext ω
      by_cases hkn : k ≤ n
      · simp [k', min_eq_left hkn]
      · simp [k', min_eq_right (le_of_not_ge hkn), expMatchedCost_of_gt (lt_of_not_ge hkn)]
    rw [hkeq]
    have hmp_fst : MeasurePreserving Prod.fst (expResampleMeasure n) (expIncrementMeasure n) := by
      rw [expResampleMeasure_def]; exact measurePreserving_fst
    have hmp_sc := measurePreserving_expScaleMap n
    let g : ExpSample n → ℝ := fun x ↦ (∑ i : Fin n, if i.1 < k' then x i else 0) ^ q
    have hg_m : Measurable g :=
      (Finset.measurable_sum Finset.univ fun i _ ↦ by
        by_cases hi : i.1 < k'
        · simpa [hi] using measurable_pi_apply i
        · simp [hi]).pow_const q
    have hcomp : (fun ω ↦ (expMatchedCost (n := n) k' ω) ^ q) = g ∘ Prod.fst := by
      funext ω
      simp only [g, Function.comp_apply]
      rw [expMatchedCost_eq_sum_fin (Nat.min_le_right k n)]
    rw [hcomp]
    refine (hmp_fst.integrable_comp_of_integrable ?_)
    have hdom : Integrable (fun z : ExpSample n ↦ (∑ i : Fin n, z i) ^ q) (unitExpPi n) :=
      integrable_sum_unitExpPi_rpow hn hq
    have hint_z : Integrable (g ∘ expScaleMap n) (unitExpPi n) := by
      refine hdom.mono' (hg_m.comp hmp_sc.measurable).aestronglyMeasurable ?_
      filter_upwards [ae_nonneg_unitExpPi n] with z hz
      have hsum_nonneg : 0 ≤ ∑ i : Fin n, if i.1 < k' then expScaleMap n z i else 0 := by
        refine Finset.sum_nonneg fun i _ ↦ ?_
        split_ifs
        · exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (hz i)
        · exact le_rfl
      have hsum_le : ∑ i : Fin n, (if i.1 < k' then expScaleMap n z i else 0) ≤
          ∑ i : Fin n, z i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs
        · have hge1 : (1 : ℝ) ≤ ((n - i.1 : ℝ)) ^ 2 := by
            have : (1 : ℝ) ≤ (n : ℝ) - (i.1 : ℝ) := by
              have hi : i.1 + 1 ≤ n := i.2
              have : ((i.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hi
              push_cast at this; linarith
            nlinarith
          have hinv : (((n - i.1 : ℝ)) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
          simpa [expScaleMap] using mul_le_of_le_one_left (hz i) hinv
        · exact hz i
      rw [Function.comp_apply, Real.norm_of_nonneg (Real.rpow_nonneg hsum_nonneg _)]
      exact Real.rpow_le_rpow hsum_nonneg hsum_le hq.le
    have heq_map := hmp_sc.map_eq
    rw [← heq_map]
    exact (integrable_map_measure hg_m.aestronglyMeasurable
      hmp_sc.measurable.aemeasurable).mpr hint_z

/-- Integrability of $\widetilde{Y}_k^r$ for all $r > 0$, $d > 0$, and $n, k \in \mathbb{N}$. -/
theorem integrable_weibullMatchedCost_rpow {n : ℕ} {r d : ℝ} (hr : 0 < r) (hd : 0 < d) (k : ℕ) :
    Integrable (fun ω ↦ (weibullMatchedCost (n := n) d k ω) ^ r) (expResampleMeasure n) := by
  have hq : 0 < r / d := div_pos hr hd
  refine (integrable_expMatchedCost_rpow hq k).congr ?_
  filter_upwards [ae_nonneg_expMatchedCost (n := n) k] with ω hω
  rw [weibullMatchedCost_def, ← Real.rpow_mul hω, one_div_mul_eq_div]

/-- Non-asymptotic Gamma domination bound of Lemma 3.7: for $q > 0$, $n \ge 1$,
and $0 \le k < n$,
$\mathbb{E}[Y_{n-k}^q] \le \Gamma(n + q) / (\Gamma(n) (k + 1)^{2q})$. -/
theorem integral_expMatchedCost_rpow_le_gamma {n k : ℕ} {q : ℝ} (hq : 0 < q) (hn : 1 ≤ n)
    (hk : k < n) :
    ∫ ω, (expMatchedCost (n := n) (n - k) ω) ^ q ∂expResampleMeasure n ≤
      Real.Gamma ((n : ℝ) + q) / (Real.Gamma (n : ℝ) * (((k + 1 : ℕ) : ℝ) ^ (2 * q))) := by
  have hmp_fst : MeasurePreserving Prod.fst (expResampleMeasure n) (expIncrementMeasure n) := by
    rw [expResampleMeasure_def]; exact measurePreserving_fst
  have hmp_sc := measurePreserving_expScaleMap n
  let g : ExpSample n → ℝ := fun x ↦ (∑ i : Fin n, if i.1 < n - k then x i else 0) ^ q
  have hg_m : Measurable g :=
    (Finset.measurable_sum Finset.univ fun i _ ↦ by
      by_cases hi : i.1 < n - k
      · simpa [hi] using measurable_pi_apply i
      · simp [hi]).pow_const q
  have hcomp : (fun ω ↦ (expMatchedCost (n := n) (n - k) ω) ^ q) = g ∘ Prod.fst := by
    funext ω
    simp only [g, Function.comp_apply]
    rw [expMatchedCost_eq_sum_fin (Nat.sub_le n k)]
  have hmap_comp : (unitExpPi n).map (expScaleMap n) = expIncrementMeasure n := hmp_sc.map_eq
  have hmap_fst : (expResampleMeasure n).map Prod.fst = expIncrementMeasure n := hmp_fst.map_eq
  have hint_g : Integrable g (expIncrementMeasure n) := by
    rw [← hmap_fst]
    exact (integrable_map_measure hg_m.aestronglyMeasurable hmp_fst.measurable.aemeasurable).mpr
      (hcomp ▸ integrable_expMatchedCost_rpow hq (n - k))
  have hint_eq1 : ∫ ω, (expMatchedCost (n := n) (n - k) ω) ^ q ∂expResampleMeasure n =
      ∫ x, g x ∂expIncrementMeasure n := by
    rw [hcomp, ← hmap_fst]
    exact (integral_map hmp_fst.measurable.aemeasurable
      (hmap_fst ▸ hint_g.aestronglyMeasurable)).symm
  have hint_eq2 : ∫ x, g x ∂expIncrementMeasure n =
      ∫ z, g (expScaleMap n z) ∂unitExpPi n := by
    rw [← hmap_comp]
    exact integral_map hmp_sc.measurable.aemeasurable (hmap_comp ▸ hint_g.aestronglyMeasurable)
  rw [hint_eq1, hint_eq2]
  have hint_gz : Integrable (fun z ↦ g (expScaleMap n z)) (unitExpPi n) := by
    rw [← hmap_comp] at hint_g
    exact (integrable_map_measure hint_g.aestronglyMeasurable hmp_sc.measurable.aemeasurable).mp
      hint_g
  let c : ℝ := ((((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ q
  have hint_dom : Integrable (fun z : ExpSample n ↦ c * (∑ i : Fin n, z i) ^ q) (unitExpPi n) :=
    (integrable_sum_unitExpPi_rpow hn hq).const_mul c
  have hle_ae : ∀ᵐ z ∂unitExpPi n,
      g (expScaleMap n z) ≤ c * (∑ i : Fin n, z i) ^ q := by
    filter_upwards [ae_nonneg_unitExpPi n] with z hz
    have hsum_nonneg : 0 ≤ ∑ i : Fin n, if i.1 < n - k then expScaleMap n z i else 0 := by
      refine Finset.sum_nonneg fun i _ ↦ ?_
      split_ifs
      · exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (hz i)
      · exact le_rfl
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have hsum_le : ∑ i : Fin n, (if i.1 < n - k then expScaleMap n z i else 0) ≤
        (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, z i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs with hi
      · have hge : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) - (i.1 : ℝ) := by
          have : k + 1 + i.1 ≤ n := by omega
          have hcast : ((k + 1 + i.1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr this
          push_cast at hcast ⊢; linarith
        have hsq : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ ((n : ℝ) - (i.1 : ℝ)) ^ 2 :=
          sq_le_sq' (by linarith) hge
        have hinv : (((n : ℝ) - (i.1 : ℝ)) ^ 2)⁻¹ ≤ (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
          inv_anti₀ hk_pos hsq
        exact mul_le_mul_of_nonneg_right hinv (hz i)
      · exact mul_nonneg (inv_nonneg.mpr hk_pos.le) (hz i)
    have hpow := Real.rpow_le_rpow hsum_nonneg hsum_le hq.le
    rw [Real.mul_rpow (inv_nonneg.mpr hk_pos.le) (Finset.sum_nonneg fun i _ ↦ hz i)] at hpow
    exact hpow
  calc ∫ z, g (expScaleMap n z) ∂unitExpPi n
      ≤ ∫ z, c * (∑ i : Fin n, z i) ^ q ∂unitExpPi n :=
        integral_mono_ae hint_gz hint_dom hle_ae
    _ = c * (Real.Gamma ((n : ℝ) + q) / Real.Gamma (n : ℝ)) := by
        rw [integral_const_mul, integral_sum_unitExpPi_rpow hn hq]
    _ = Real.Gamma ((n : ℝ) + q) / (Real.Gamma (n : ℝ) * (((k + 1 : ℕ) : ℝ) ^ (2 * q))) := by
        have hk_nn : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
        have hc_eq : c = ((((k + 1 : ℕ) : ℝ) ^ (2 * q)))⁻¹ := by
          simp only [c, Real.inv_rpow (sq_nonneg _), ← Real.rpow_natCast (((k + 1 : ℕ) : ℝ)) 2,
            ← Real.rpow_mul hk_nn]
          norm_num
        rw [hc_eq]
        ring

private lemma gamma_add_frac_le {s θ : ℝ} (hs : 0 < s) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Real.Gamma (s + θ) ≤ s ^ θ * Real.Gamma s := by
  have hconv := Real.convexOn_log_Gamma
  have hmem1 : s ∈ Ioi (0 : ℝ) := hs
  have hmem2 : s + 1 ∈ Ioi (0 : ℝ) := by
    change (0 : ℝ) < s + 1; linarith
  have h1θ : 0 ≤ 1 - θ := by linarith
  have hsum : (1 - θ) + θ = 1 := by ring
  have hineq := hconv.2 hmem1 hmem2 h1θ hθ0 hsum
  have hpt : (1 - θ) • s + θ • (s + 1) = s + θ := by
    simp only [smul_eq_mul]; ring
  rw [hpt] at hineq
  simp only [Function.comp_apply, smul_eq_mul] at hineq
  have hgs : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs
  have hgsθ : 0 < Real.Gamma (s + θ) := Real.Gamma_pos_of_pos (by linarith)
  have hg1 : Real.Gamma (s + 1) = s * Real.Gamma s := Real.Gamma_add_one hs.ne'
  rw [hg1, Real.log_mul hs.ne' hgs.ne'] at hineq
  have hlog : Real.log (Real.Gamma (s + θ)) ≤ Real.log (s ^ θ * Real.Gamma s) := by
    rw [Real.log_mul (Real.rpow_pos_of_pos hs θ).ne' hgs.ne', Real.log_rpow hs]
    linarith
  exact (Real.log_le_log_iff hgsθ (mul_pos (Real.rpow_pos_of_pos hs θ) hgs)).mp hlog

private lemma gamma_add_nat_eq (s : ℝ) (hs : 0 < s) (m : ℕ) :
    Real.Gamma (s + m) = (∏ j ∈ Finset.range m, (s + j)) * Real.Gamma s := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsm : s + m ≠ 0 := by positivity
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hsm, ih, Finset.prod_range_succ]
    ring

/-- Log-convexity upper bound for the Gamma ratio: for every $q > 0$, there exists $C > 0$ such
that $\Gamma(n + q) / (n^q \Gamma(n)) \le 1 + C / n$ for all $n \ge 1$. -/
theorem gamma_ratio_le {q : ℝ} (hq : 0 < q) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      Real.Gamma ((n : ℝ) + q) / ((n : ℝ) ^ q * Real.Gamma (n : ℝ)) ≤ 1 + C / (n : ℝ) := by
  let M : ℝ := q ^ 2 * (1 + q) ^ q
  refine ⟨M, by positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hgn : 0 < Real.Gamma (n : ℝ) := Real.Gamma_pos_of_pos hn_pos
  let k₀ : ℕ := Nat.floor q
  let θ : ℝ := q - (k₀ : ℝ)
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le hq.le)
  have hθ1 : θ ≤ 1 := by
    have : q < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one q
    linarith
  have hgamma_le : Real.Gamma ((n : ℝ) + q) ≤ ((n : ℝ) + q) ^ q * Real.Gamma (n : ℝ) := by
    have hsplit : (n : ℝ) + q = ((n : ℝ) + θ) + (k₀ : ℝ) := by linarith
    have hprod_le : ∏ j ∈ Finset.range k₀, ((n : ℝ) + θ + (j : ℝ)) ≤ ((n : ℝ) + q) ^ k₀ := by
      have hgen : ∀ m : ℕ, m ≤ k₀ →
          ∏ j ∈ Finset.range m, ((n : ℝ) + θ + (j : ℝ)) ≤ ((n : ℝ) + q) ^ m := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.prod_range_succ, pow_succ]
          have h1 : (n : ℝ) + θ + (m : ℝ) ≤ (n : ℝ) + q := by
            have : (m : ℝ) ≤ (k₀ : ℝ) := Nat.cast_le.mpr (by omega)
            linarith
          exact mul_le_mul (ih (by omega)) h1 (by positivity) (by positivity)
      exact hgen k₀ le_rfl
    have hfrac := gamma_add_frac_le hn_pos hθ0 hθ1
    have hpow_θ : (n : ℝ) ^ θ ≤ ((n : ℝ) + q) ^ θ :=
      Real.rpow_le_rpow hn_pos.le (by linarith) hθ0
    have hmul : (∏ j ∈ Finset.range k₀, ((n : ℝ) + θ + (j : ℝ))) * Real.Gamma ((n : ℝ) + θ) ≤
        ((n : ℝ) + q) ^ k₀ * (((n : ℝ) + q) ^ θ * Real.Gamma (n : ℝ)) :=
      mul_le_mul hprod_le (hfrac.trans (mul_le_mul_of_nonneg_right hpow_θ hgn.le))
        (Real.Gamma_pos_of_pos (by linarith)).le (by positivity)
    calc Real.Gamma ((n : ℝ) + q)
        = (∏ j ∈ Finset.range k₀, ((n : ℝ) + θ + (j : ℝ))) * Real.Gamma ((n : ℝ) + θ) := by
          rw [hsplit, gamma_add_nat_eq ((n : ℝ) + θ) (by linarith) k₀]
      _ ≤ ((n : ℝ) + q) ^ k₀ * (((n : ℝ) + q) ^ θ * Real.Gamma (n : ℝ)) := hmul
      _ = ((n : ℝ) + q) ^ q * Real.Gamma (n : ℝ) := by
          rw [← mul_assoc, ← Real.rpow_natCast ((n : ℝ) + q) k₀,
            ← Real.rpow_add (by linarith), show (k₀ : ℝ) + θ = q by linarith]
  have hdiv : Real.Gamma ((n : ℝ) + q) / ((n : ℝ) ^ q * Real.Gamma (n : ℝ)) ≤
      (1 + q / (n : ℝ)) ^ q := by
    have hnq : ((n : ℝ) + q) ^ q = (n : ℝ) ^ q * (1 + q / (n : ℝ)) ^ q := by
      rw [← Real.mul_rpow hn_pos.le (by positivity)]
      congr 1; field_simp
    rw [div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos hn_pos q) hgn)]
    calc Real.Gamma ((n : ℝ) + q)
        ≤ ((n : ℝ) + q) ^ q * Real.Gamma (n : ℝ) := hgamma_le
      _ = (1 + q / (n : ℝ)) ^ q * ((n : ℝ) ^ q * Real.Gamma (n : ℝ)) := by rw [hnq]; ring
  have hmvt : (1 + q / (n : ℝ)) ^ q - 1 ≤ M / (n : ℝ) := by
    let x : ℝ := q / (n : ℝ)
    have hx_pos : 0 < x := div_pos hq hn_pos
    have hx_le : x ≤ q := div_le_self hq.le hn_ge1
    let f : ℝ → ℝ := fun t ↦ (1 + t) ^ q
    have hcont : ContinuousOn f (Icc 0 x) := fun t ht ↦
      ((continuousAt_const.add continuousAt_id).rpow_const
        (Or.inl (by dsimp; linarith [ht.1]))).continuousWithinAt
    have hderiv : ∀ t ∈ Ioo 0 x, HasDerivAt f (q * (1 + t) ^ (q - 1)) t := fun t ht ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := (hasDerivAt_id t).const_add 1
      simpa using h1.rpow_const (Or.inl (by linarith [ht.1]))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f _ hx_pos hcont hderiv
    have hdiff : f x - f 0 = q * (1 + c) ^ (q - 1) * x := by
      rw [sub_zero] at hslope
      have := (div_eq_iff hx_pos.ne').mp hslope.symm
      linarith
    have hc_le : 1 + c ≤ 1 + q := by linarith [hc.2]
    have h1c_pos : 0 < 1 + c := by linarith [hc.1]
    have h1c_ge1 : 1 ≤ 1 + c := by linarith [hc.1]
    have hpow_le : (1 + c) ^ (q - 1) ≤ (1 + q) ^ q := by
      calc (1 + c) ^ (q - 1)
          ≤ (1 + c) ^ q := Real.rpow_le_rpow_of_exponent_le h1c_ge1 (by linarith)
        _ ≤ (1 + q) ^ q := Real.rpow_le_rpow h1c_pos.le hc_le hq.le
    calc (1 + q / (n : ℝ)) ^ q - 1 = f x - f 0 := by simp [f, x]
      _ = q * (1 + c) ^ (q - 1) * (q / (n : ℝ)) := hdiff
      _ ≤ q * (1 + q) ^ q * (q / (n : ℝ)) := by gcongr
      _ = M / (n : ℝ) := by simp only [M]; ring
  linarith

/-- Lemma 3.7: for any $r > 0$ and $d > 0$, there exists $C > 0$ such that for
all $n \ge 1$ and $0 \le k < n$,
$\mathbb{E}[\widetilde{Y}_{n-k}^r] \le (n / (k + 1)^2)^{r/d} (1 + C / n)$. -/
theorem integral_weibullMatchedCost_rpow_le {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ k < n,
      ∫ ω, (weibullMatchedCost (n := n) d (n - k) ω) ^ r ∂expResampleMeasure n ≤
        ((n : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) ^ (r / d) * (1 + C / (n : ℝ)) := by
  have hq : 0 < r / d := div_pos hr hd
  obtain ⟨C, hC, hratio⟩ := gamma_ratio_le hq
  refine ⟨C, hC, fun n hn k hk ↦ ?_⟩
  rw [integral_weibullMatchedCost_rpow_eq]
  have hgam := integral_expMatchedCost_rpow_le_gamma hq hn hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hgn : 0 < Real.Gamma (n : ℝ) := Real.Gamma_pos_of_pos hn_pos
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hpow_div : ((n : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) ^ (r / d) =
      (n : ℝ) ^ (r / d) / ((k + 1 : ℕ) : ℝ) ^ (2 * (r / d)) := by
    rw [Real.div_rpow hn_pos.le (sq_nonneg _),
      ← Real.rpow_natCast ((k + 1 : ℕ) : ℝ) 2, ← Real.rpow_mul hk_pos.le]
    norm_num
  have hrew : Real.Gamma ((n : ℝ) + r / d) /
      (Real.Gamma (n : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (2 * (r / d))) =
      ((n : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) ^ (r / d) *
        (Real.Gamma ((n : ℝ) + r / d) / ((n : ℝ) ^ (r / d) * Real.Gamma (n : ℝ))) := by
    rw [hpow_div]
    have h1 : (n : ℝ) ^ (r / d) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have h2 : Real.Gamma (n : ℝ) ≠ 0 := hgn.ne'
    have h3 : ((k + 1 : ℕ) : ℝ) ^ (2 * (r / d)) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
    field_simp
  calc ∫ ω, (expMatchedCost (n := n) (n - k) ω) ^ (r / d) ∂expResampleMeasure n
      ≤ Real.Gamma ((n : ℝ) + r / d) /
          (Real.Gamma (n : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (2 * (r / d))) := hgam
    _ = ((n : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) ^ (r / d) *
          (Real.Gamma ((n : ℝ) + r / d) / ((n : ℝ) ^ (r / d) * Real.Gamma (n : ℝ))) := hrew
    _ ≤ ((n : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) ^ (r / d) * (1 + C / (n : ℝ)) := by
        exact mul_le_mul_of_nonneg_left (hratio n hn) (by positivity)

/-- Uniform polynomial moment bound from Lemma 3.7: for any $r > 0$ and $d > 0$, there exists
$C > 0$ such that for all $n \ge 1$ and $k \le n$,
$\mathbb{E}[\widetilde{Y}_k^r] \le C n^{r/d}$. -/
theorem integral_weibullMatchedCost_rpow_le_poly {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ k ≤ n,
      ∫ ω, (weibullMatchedCost (n := n) d k ω) ^ r ∂expResampleMeasure n ≤
        C * (n : ℝ) ^ (r / d) := by
  obtain ⟨C₀, hC₀, hbound⟩ := integral_weibullMatchedCost_rpow_le hr hd
  refine ⟨1 + C₀, by positivity, fun n hn k hkn ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hzero : (fun ω : ExpResampleSample n ↦ (weibullMatchedCost (n := n) d 0 ω) ^ r) =
        fun _ ↦ 0 := by
      funext ω
      rw [weibullMatchedCost_def, expMatchedCost_zero,
        Real.zero_rpow (div_pos one_pos hd).ne', Real.zero_rpow hr.ne']
    rw [hzero, integral_zero]
    positivity
  · have hm : n - k < n := by omega
    have hkeq : n - (n - k) = k := by omega
    have h1 := hbound n hn (n - k) hm
    rw [hkeq] at h1
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hfac1 : (1 : ℝ) + C₀ / (n : ℝ) ≤ 1 + C₀ := by
      have : C₀ / (n : ℝ) ≤ C₀ := div_le_self hC₀.le hn_ge1
      linarith
    have hfac2 : ((n : ℝ) / (((n - k) + 1 : ℕ) : ℝ) ^ 2) ^ (r / d) ≤ (n : ℝ) ^ (r / d) := by
      have hge1 : (1 : ℝ) ≤ (((n - k) + 1 : ℕ) : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (((n - k) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (n - k)
        nlinarith
      exact Real.rpow_le_rpow (by positivity) (div_le_self (by positivity) hge1)
        (div_pos hr hd).le
    calc ∫ ω, (weibullMatchedCost (n := n) d k ω) ^ r ∂expResampleMeasure n
        ≤ ((n : ℝ) / (((n - k) + 1 : ℕ) : ℝ) ^ 2) ^ (r / d) * (1 + C₀ / (n : ℝ)) := h1
      _ ≤ (n : ℝ) ^ (r / d) * (1 + C₀) :=
          mul_le_mul hfac2 hfac1 (by positivity) (by positivity)
      _ = (1 + C₀) * (n : ℝ) ^ (r / d) := mul_comm _ _

end Papers.arxiv_2510_22701
