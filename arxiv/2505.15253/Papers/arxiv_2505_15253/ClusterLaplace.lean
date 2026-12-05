module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théo Leblanc, "Exponential moments for
   Hawkes processes under minimal assumptions", arXiv:2505.15253 (v1),
   https://arxiv.org/abs/2505.15253v1, DOI: https://doi.org/10.1214/24-ECP625. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15253.ClusterTree
public import TauCeti.Analysis.SpecialFunctions.Exp.Negative

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Cluster Laplace Functional and Backward Nonlinear Volterra Equation (`arXiv:2505.15253v1`)

Marked cluster linear functionals, negative-exponential Laplace functionals, backward nonlinear
Volterra integral equation, and global `L¹(ℝ)` defect integrability for multitype
`Pois(h)`-clusters in Théo Leblanc, *Exponential moments for Hawkes processes under minimal
assumptions* (`moment_exp_ECP_post_print.tex`, Section 2,
lines 200–217):

* Extended marked cluster linear functional `clusterMarkedFunctionalENN`, its
  joint measurability in `(t₀, γ)`, finite-tree sum formula, and root-plus-subtrees decomposition.
* Cluster Laplace functional `clusterLaplace`, negative log
  `clusterLaplaceLog`, and defect `clusterLaplaceDefect`,
  together with positivity, `[0, 1]` bounds, measurability, and support vanishing.
* Multivariate backward nonlinear Volterra integral equation
  `clusterLaplace_eq_exp_neg_backward_volterra`,
  `clusterLaplaceLog_eq_backward_volterra`, and bounded-support variant
  `clusterLaplaceLog_eq_backward_volterra_Ioc`.
* Global `L¹(ℝ)` integrability `integrable_clusterLaplaceDefect` under
  `SatisfiesAssumptionOne h` and `L¹` test functions `φ`.

## Main declarations

* `clusterMarkedFunctionalENN`,
  `clusterMarkedFunctionalENN_def`,
  `measurable_clusterMarkedFunctionalENN_uncurry`,
  `clusterMarkedFunctionalENN_eq_sum_of_finite`,
  `clusterMarkedFunctionalENN_eq_add_sum_children`.
* `clusterLaplace`, `clusterLaplace_def`,
  `clusterLaplaceLog`, `clusterLaplaceLog_def`,
  `clusterLaplaceDefect`, `clusterLaplaceDefect_def`,
  `clusterLaplace_nonneg`, `clusterLaplace_le_one`,
  `clusterLaplaceDefect_nonneg`,
  `clusterLaplaceDefect_le_one`, `clusterLaplace_pos`,
  `exp_neg_clusterLaplaceLog`,
  `one_sub_exp_neg_clusterLaplaceLog`,
  `clusterLaplaceLog_nonneg`,
  `clusterLaplace_eq_one_of_support_le`,
  `clusterLaplaceLog_eq_zero_of_support_le`,
  `clusterLaplaceDefect_eq_zero_of_support_le`,
  `measurable_clusterLaplace`,
  `measurable_clusterLaplaceLog`,
  `measurable_clusterLaplaceDefect`.
* `clusterLaplace_eq_exp_neg_backward_volterra`,
  `clusterLaplaceLog_eq_backward_volterra`,
  `clusterLaplaceLog_eq_backward_volterra_Ioc`.
* `integrable_clusterLaplaceDefect`.

## Source correspondence

* `moment_exp_ECP_post_print.tex`:
  * Section 2, lines 200–217: multitype `Pois(h)`-cluster Laplace
    functional, backward nonlinear Volterra fixed-point equation, and global `L¹` defect
    integrability used to identify the cluster superposition law with a Hawkes process.
-/

@[expose] public section

noncomputable section

open Bornology Filter Function MeasureTheory Set TauCeti.Probability ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2505_15253

/-! ### 1. Marked cluster linear functional -/

section MarkedClusterFunctional

variable {M : Type*} [Fintype M]

/-- Extended nonnegative (`ℝ≥0∞`) marked cluster linear functional summing
`ENNReal.ofReal (φ (clusterType m₀ γ u) (clusterBirthDate m₀ t₀ γ u))` over all vertices
`u ∈ clusterTree m₀ γ`. -/
def clusterMarkedFunctionalENN (m₀ : M) (t₀ : ℝ) (φ : M → ℝ → ℝ) (γ : ClusterSample M) : ℝ≥0∞ :=
  ∑' u : List ℕ, {γ' : ClusterSample M | u ∈ clusterTree m₀ γ'}.indicator
    (fun γ' ↦ ENNReal.ofReal (φ (clusterType m₀ γ' u) (clusterBirthDate m₀ t₀ γ' u))) γ

theorem clusterMarkedFunctionalENN_def (m₀ : M) (t₀ : ℝ) (φ : M → ℝ → ℝ) (γ : ClusterSample M) :
    clusterMarkedFunctionalENN m₀ t₀ φ γ =
      ∑' u : List ℕ, {γ' : ClusterSample M | u ∈ clusterTree m₀ γ'}.indicator
        (fun γ' ↦ ENNReal.ofReal (φ (clusterType m₀ γ' u) (clusterBirthDate m₀ t₀ γ' u))) γ := rfl

/-- Joint measurability of `(t₀, γ) ↦ clusterMarkedFunctionalENN m₀ t₀ φ γ` on
`ℝ × ClusterSample M` whenever `∀ m, Measurable (φ m)`. -/
theorem measurable_clusterMarkedFunctionalENN_uncurry (m₀ : M)
    {φ : M → ℝ → ℝ} (hφ : ∀ m : M, Measurable (φ m)) :
    Measurable fun p : ℝ × ClusterSample M ↦ clusterMarkedFunctionalENN m₀ p.1 φ p.2 := by
  classical
  refine Measurable.tsum fun u ↦ ?_
  let S (m : M) : Set (ℝ × ClusterSample M) :=
    Set.univ ×ˢ {γ' : ClusterSample M | u ∈ clusterTree m₀ γ' ∧ clusterType m₀ γ' u = m}
  have heq : (fun p : ℝ × ClusterSample M ↦
        {γ' : ClusterSample M | u ∈ clusterTree m₀ γ'}.indicator
          (fun γ' ↦ ENNReal.ofReal (φ (clusterType m₀ γ' u)
            (clusterBirthDate m₀ p.1 γ' u))) p.2) =
      fun p : ℝ × ClusterSample M ↦ ∑ m : M, (S m).indicator
        (fun q : ℝ × ClusterSample M ↦ ENNReal.ofReal (φ m
          (({γ' | u ∈ clusterTree m₀ γ'}.indicator (fun γ' ↦ clusterBirthDate m₀ 0 γ' u) q.2) +
            q.1))) p := by
    ext ⟨t₀, γ⟩
    by_cases hu : u ∈ clusterTree m₀ γ
    · have hγ : γ ∈ {γ' : ClusterSample M | u ∈ clusterTree m₀ γ'} := hu
      rw [indicator_of_mem hγ, Finset.sum_eq_single (clusterType m₀ γ u)]
      · have hmem : (t₀, γ) ∈ S (clusterType m₀ γ u) := ⟨trivial, hu, rfl⟩
        rw [indicator_of_mem hmem, indicator_of_mem hγ, ← clusterBirthDate_eq_add]
      · exact fun m _ hm ↦ indicator_of_notMem (fun h : (t₀, γ) ∈ S m ↦ hm h.2.2.symm) _
      · exact fun h ↦ False.elim (h (Finset.mem_univ _))
    · have hnγ : γ ∉ {γ' : ClusterSample M | u ∈ clusterTree m₀ γ'} := hu
      rw [indicator_of_notMem hnγ]
      exact (Finset.sum_eq_zero fun m _ ↦
        indicator_of_notMem (fun h : (t₀, γ) ∈ S m ↦ hu h.2.1) _).symm
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun m _ ↦ ?_
  have harg : Measurable fun q : ℝ × ClusterSample M ↦
      ({γ' | u ∈ clusterTree m₀ γ'}.indicator (fun γ' ↦ clusterBirthDate m₀ 0 γ' u) q.2) + q.1 :=
    ((measurable_indicator_clusterBirthDate m₀ 0 u).comp measurable_snd).add measurable_fst
  exact (ENNReal.measurable_ofReal.comp ((hφ m).comp harg)).indicator
    (MeasurableSet.univ.prod (measurableSet_clusterTree_type m₀ u m))

/-- Measurability of `γ ↦ clusterMarkedFunctionalENN m₀ t₀ φ γ` for fixed `t₀`. -/
theorem measurable_clusterMarkedFunctionalENN (m₀ : M) (t₀ : ℝ)
    {φ : M → ℝ → ℝ} (hφ : ∀ m : M, Measurable (φ m)) :
    Measurable (clusterMarkedFunctionalENN m₀ t₀ φ) :=
  (measurable_clusterMarkedFunctionalENN_uncurry m₀ hφ).comp (measurable_const.prodMk measurable_id)

/-- On finite trees `(clusterTree m₀ γ).Finite`, `clusterMarkedFunctionalENN m₀ t₀ φ γ` reduces
to the finite sum over `hfin.toFinset`. -/
theorem clusterMarkedFunctionalENN_eq_sum_of_finite {m₀ : M} {t₀ : ℝ} {φ : M → ℝ → ℝ}
    {γ : ClusterSample M} (hfin : (clusterTree m₀ γ).Finite) :
    clusterMarkedFunctionalENN m₀ t₀ φ γ =
      ∑ u ∈ hfin.toFinset,
        ENNReal.ofReal (φ (clusterType m₀ γ u) (clusterBirthDate m₀ t₀ γ u)) := by
  rw [clusterMarkedFunctionalENN_def, tsum_eq_sum (s := hfin.toFinset)]
  · refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hmem : γ ∈ {γ' : ClusterSample M | u ∈ clusterTree m₀ γ'} := hfin.mem_toFinset.mp hu
    exact indicator_of_mem hmem _
  · intro u hu
    have hnmem : γ ∉ {γ' : ClusterSample M | u ∈ clusterTree m₀ γ'} :=
      fun h ↦ hu (hfin.mem_toFinset.mpr h)
    exact indicator_of_notMem hnmem _

/-- Root-plus-subtrees decomposition of `clusterMarkedFunctionalENN m₀ t₀ φ γ`: the functional
equals the root contribution `ENNReal.ofReal (φ m₀ t₀)` plus the finite sum over all root children
`i < ∑ m', γ.1 [] m₀ m'` of the marked functional evaluated on the `i`-th pruned child subtree. -/
theorem clusterMarkedFunctionalENN_eq_add_sum_children (m₀ : M) (t₀ : ℝ) (φ : M → ℝ → ℝ)
    (γ : ClusterSample M) :
    clusterMarkedFunctionalENN m₀ t₀ φ γ =
      ENNReal.ofReal (φ m₀ t₀) +
        ∑ i ∈ Finset.range (∑ m' : M, γ.1 [] m₀ m'),
          clusterMarkedFunctionalENN (clusterType m₀ γ [i])
            (t₀ + (γ.2 [i] m₀ (clusterType m₀ γ [i]) : ℝ)) φ (clusterSubtreePruned i γ) := by
  let f : List ℕ → ℝ≥0∞ := fun u ↦
    {γ' : ClusterSample M | u ∈ clusterTree m₀ γ'}.indicator
      (fun γ' ↦ ENNReal.ofReal (φ (clusterType m₀ γ' u) (clusterBirthDate m₀ t₀ γ' u))) γ
  have hnil : f [] = ENNReal.ofReal (φ m₀ t₀) := by simp [f]
  let e : {u : List ℕ // u ≠ []} ≃ ℕ × List ℕ :=
    { toFun := fun u ↦ match u with | ⟨[], h⟩ => False.elim (h rfl) | ⟨i :: w, _⟩ => (i, w)
      invFun := fun p ↦ ⟨p.1 :: p.2, List.cons_ne_nil p.1 p.2⟩
      left_inv := fun ⟨u, h⟩ ↦ by cases u with | nil => exact False.elim (h rfl) | cons _ _ => rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hsplit : ∑' u : List ℕ, f u = f [] + ∑' p : ℕ × List ℕ, f (p.1 :: p.2) := by
    rw [tsum_eq_add_tsum_ite (b := ([] : List ℕ))]
    congr 1
    have hind : (fun u : List ℕ ↦ @ite ℝ≥0∞ (u = []) (Classical.propDecidable _) 0 (f u)) =
        {u : List ℕ | u ≠ []}.indicator f := by ext u; by_cases hu : u = [] <;> simp [hu]
    rw [hind, ← tsum_subtype]
    exact (e.symm.tsum_eq fun u : {u : List ℕ // u ≠ []} ↦ f u.1).symm
  rw [clusterMarkedFunctionalENN_def]
  change ∑' u : List ℕ, f u = _
  rw [hsplit, hnil, tsum_prod']
  congr 1
  rw [tsum_eq_sum (s := Finset.range (∑ m' : M, γ.1 [] m₀ m'))]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < ∑ m' : M, γ.1 [] m₀ m' := Finset.mem_range.mp hi
    rw [clusterMarkedFunctionalENN_def]
    refine tsum_congr fun w ↦ ?_
    change f ([i] ++ w) = _
    by_cases hw : [i] ++ w ∈ clusterTree m₀ γ
    · have h1 : γ ∈ {γ' : ClusterSample M | [i] ++ w ∈ clusterTree m₀ γ'} := hw
      have h2 : clusterSubtreePruned i γ ∈ {γ' : ClusterSample M |
          w ∈ clusterTree (clusterType m₀ γ [i]) γ'} :=
        ((mem_clusterTree_cons_iff m₀ γ i w).mp hw).2
      simp only [f, indicator_of_mem h1, indicator_of_mem h2,
        clusterType_cons_of_mem m₀ γ hw, clusterBirthDate_cons_of_mem m₀ t₀ γ hw]
    · have h1 : γ ∉ {γ' : ClusterSample M | [i] ++ w ∈ clusterTree m₀ γ'} := hw
      have h2 : clusterSubtreePruned i γ ∉ {γ' : ClusterSample M |
          w ∈ clusterTree (clusterType m₀ γ [i]) γ'} :=
        fun h ↦ hw ((mem_clusterTree_cons_iff m₀ γ i w).mpr ⟨hi_lt, h⟩)
      simp only [f, indicator_of_notMem h1, indicator_of_notMem h2]
  · intro i hi
    have hnot : ¬ i < ∑ m' : M, γ.1 [] m₀ m' := fun h ↦ hi (Finset.mem_range.mpr h)
    refine tsum_eq_zero_iff.mpr fun w ↦ ?_
    change f ([i] ++ w) = 0
    exact indicator_of_notMem
      (fun h : γ ∈ {γ' : ClusterSample M | [i] ++ w ∈ clusterTree m₀ γ'} ↦
        hnot ((mem_clusterTree_cons_iff m₀ γ i w).mp h).1) _

end MarkedClusterFunctional

/-! ### 2. Cluster Laplace functional, negative log, and defect -/

section ClusterLaplaceDefs

variable {M : Type*} [Fintype M]

/-- Cluster Laplace functional `E[exp(-∑_{u ∈ T} φ(tp(u), bd(u)))]` for a canonical
`Pois(h)`-cluster rooted at `(m₀, t₀)`, defined via `ENNReal.expNeg` to avoid `toReal`
junk values on infinite trees. -/
def clusterLaplace (h : M → M → ℝ≥0 → ℝ≥0) (φ : M → ℝ → ℝ) (m₀ : M) (t₀ : ℝ) : ℝ :=
  ∫ γ, ((ENNReal.expNeg (clusterMarkedFunctionalENN m₀ t₀ φ γ) : ℝ≥0) : ℝ)
    ∂poissonClusterMeasure h

theorem clusterLaplace_def (h : M → M → ℝ≥0 → ℝ≥0) (φ : M → ℝ → ℝ) (m₀ : M) (t₀ : ℝ) :
    clusterLaplace h φ m₀ t₀ =
      ∫ γ, ((ENNReal.expNeg (clusterMarkedFunctionalENN m₀ t₀ φ γ) : ℝ≥0) : ℝ)
        ∂poissonClusterMeasure h := rfl

/-- Negative log of the cluster Laplace functional: `-log (clusterLaplace h φ m₀ t₀)`. -/
def clusterLaplaceLog (h : M → M → ℝ≥0 → ℝ≥0) (φ : M → ℝ → ℝ) (m₀ : M) (t₀ : ℝ) : ℝ :=
  -Real.log (clusterLaplace h φ m₀ t₀)

theorem clusterLaplaceLog_def (h : M → M → ℝ≥0 → ℝ≥0) (φ : M → ℝ → ℝ) (m₀ : M) (t₀ : ℝ) :
    clusterLaplaceLog h φ m₀ t₀ = -Real.log (clusterLaplace h φ m₀ t₀) := rfl

/-- Cluster Laplace defect `1 - clusterLaplace h φ m₀ t₀ ∈ [0, 1]`. -/
def clusterLaplaceDefect (h : M → M → ℝ≥0 → ℝ≥0) (φ : M → ℝ → ℝ) (m₀ : M) (t₀ : ℝ) : ℝ :=
  1 - clusterLaplace h φ m₀ t₀

theorem clusterLaplaceDefect_def (h : M → M → ℝ≥0 → ℝ≥0) (φ : M → ℝ → ℝ) (m₀ : M) (t₀ : ℝ) :
    clusterLaplaceDefect h φ m₀ t₀ = 1 - clusterLaplace h φ m₀ t₀ := rfl

private lemma integrable_expNeg_clusterMarkedFunctionalENN (h : M → M → ℝ≥0 → ℝ≥0) (m₀ : M)
    (t₀ : ℝ) {φ : M → ℝ → ℝ} (hφ : ∀ m : M, Measurable (φ m)) :
    Integrable (fun γ : ClusterSample M ↦
      ((ENNReal.expNeg (clusterMarkedFunctionalENN m₀ t₀ φ γ) : ℝ≥0) : ℝ))
      (poissonClusterMeasure h) :=
  Integrable.of_bound ((NNReal.continuous_coe.measurable.comp (ENNReal.measurable_expNeg.comp
    (measurable_clusterMarkedFunctionalENN m₀ t₀ hφ))).aestronglyMeasurable) 1
    (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]; exact_mod_cast ENNReal.expNeg_le_one _)

/-- `0 ≤ clusterLaplace h φ m₀ t₀`. -/
theorem clusterLaplace_nonneg (h : M → M → ℝ≥0 → ℝ≥0) (φ : M → ℝ → ℝ) (m₀ : M) (t₀ : ℝ) :
    0 ≤ clusterLaplace h φ m₀ t₀ :=
  integral_nonneg fun _ ↦ NNReal.coe_nonneg _

/-- `clusterLaplace h φ m₀ t₀ ≤ 1`. -/
theorem clusterLaplace_le_one (h : M → M → ℝ≥0 → ℝ≥0) (φ : M → ℝ → ℝ) (m₀ : M) (t₀ : ℝ) :
    clusterLaplace h φ m₀ t₀ ≤ 1 := by
  by_cases hint : Integrable (fun γ : ClusterSample M ↦
      ((ENNReal.expNeg (clusterMarkedFunctionalENN m₀ t₀ φ γ) : ℝ≥0) : ℝ))
      (poissonClusterMeasure h)
  · simpa [clusterLaplace_def] using integral_mono hint (integrable_const (1 : ℝ))
      fun _ ↦ NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _)
  · rw [clusterLaplace_def, integral_undef hint]; exact zero_le_one

/-- `0 ≤ clusterLaplaceDefect h φ m₀ t₀`. -/
theorem clusterLaplaceDefect_nonneg (h : M → M → ℝ≥0 → ℝ≥0) (φ : M → ℝ → ℝ) (m₀ : M) (t₀ : ℝ) :
    0 ≤ clusterLaplaceDefect h φ m₀ t₀ :=
  sub_nonneg.mpr (clusterLaplace_le_one h φ m₀ t₀)

/-- `clusterLaplaceDefect h φ m₀ t₀ ≤ 1`. -/
theorem clusterLaplaceDefect_le_one (h : M → M → ℝ≥0 → ℝ≥0) (φ : M → ℝ → ℝ) (m₀ : M) (t₀ : ℝ) :
    clusterLaplaceDefect h φ m₀ t₀ ≤ 1 :=
  sub_le_self 1 (clusterLaplace_nonneg h φ m₀ t₀)

private lemma ae_finite_clusterTree_of_satisfiesAssumptionOne {h : M → M → ℝ≥0 → ℝ≥0}
    (hA1 : SatisfiesAssumptionOne h) (m₀ : M) :
    ∀ᵐ γ ∂poissonClusterMeasure h, (clusterTree m₀ γ).Finite := by
  obtain ⟨r, K, _, hr0, hr1, _, hGe⟩ := hA1.exists_hawkesMatrixInGe
  exact ae_finite_of_isPoissonGWTree (isPoissonGWTree_clusterTree h m₀) hr0 hr1 hGe.inGelfandClass

/-- Under `SatisfiesAssumptionOne h` and measurable `φ`, `0 < clusterLaplace h φ m₀ t₀`. -/
theorem clusterLaplace_pos {h : M → M → ℝ≥0 → ℝ≥0} (hA1 : SatisfiesAssumptionOne h)
    {φ : M → ℝ → ℝ} (hφ : ∀ m : M, Measurable (φ m)) (m₀ : M) (t₀ : ℝ) :
    0 < clusterLaplace h φ m₀ t₀ := by
  have hint := integrable_expNeg_clusterMarkedFunctionalENN h m₀ t₀ hφ
  rw [clusterLaplace_def, integral_pos_iff_support_of_nonneg (fun _ ↦ NNReal.coe_nonneg _) hint]
  have hae_pos : ∀ᵐ γ ∂poissonClusterMeasure h,
      γ ∈ Function.support fun γ' : ClusterSample M ↦
        ((ENNReal.expNeg (clusterMarkedFunctionalENN m₀ t₀ φ γ') : ℝ≥0) : ℝ) := by
    filter_upwards [ae_finite_clusterTree_of_satisfiesAssumptionOne hA1 m₀] with γ hfin
    rw [Function.mem_support, ne_eq, NNReal.coe_eq_zero, ENNReal.expNeg_eq_zero_iff,
      clusterMarkedFunctionalENN_eq_sum_of_finite hfin]
    exact (ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top).ne
  have hcompl : poissonClusterMeasure h (Function.support fun γ' : ClusterSample M ↦
      ((ENNReal.expNeg (clusterMarkedFunctionalENN m₀ t₀ φ γ') : ℝ≥0) : ℝ))ᶜ = 0 :=
    ae_iff.mp hae_pos
  have hmeas_s : MeasurableSet (Function.support fun γ' : ClusterSample M ↦
      ((ENNReal.expNeg (clusterMarkedFunctionalENN m₀ t₀ φ γ') : ℝ≥0) : ℝ)) :=
    measurableSet_support (NNReal.continuous_coe.measurable.comp
      (ENNReal.measurable_expNeg.comp (measurable_clusterMarkedFunctionalENN m₀ t₀ hφ)))
  have hadd := measure_add_measure_compl hmeas_s (μ := poissonClusterMeasure h)
  rw [hcompl, add_zero, measure_univ] at hadd
  rw [hadd]; exact zero_lt_one

/-- Under `SatisfiesAssumptionOne h` and measurable `φ`,
`Real.exp (-clusterLaplaceLog h φ m₀ t₀) = clusterLaplace h φ m₀ t₀`. -/
theorem exp_neg_clusterLaplaceLog {h : M → M → ℝ≥0 → ℝ≥0} (hA1 : SatisfiesAssumptionOne h)
    {φ : M → ℝ → ℝ} (hφ : ∀ m : M, Measurable (φ m)) (m₀ : M) (t₀ : ℝ) :
    Real.exp (-clusterLaplaceLog h φ m₀ t₀) = clusterLaplace h φ m₀ t₀ := by
  rw [clusterLaplaceLog_def, neg_neg, Real.exp_log (clusterLaplace_pos hA1 hφ m₀ t₀)]

/-- Under `SatisfiesAssumptionOne h` and measurable `φ`,
`1 - Real.exp (-clusterLaplaceLog h φ m₀ t₀) = clusterLaplaceDefect h φ m₀ t₀`. -/
theorem one_sub_exp_neg_clusterLaplaceLog {h : M → M → ℝ≥0 → ℝ≥0} (hA1 : SatisfiesAssumptionOne h)
    {φ : M → ℝ → ℝ} (hφ : ∀ m : M, Measurable (φ m)) (m₀ : M) (t₀ : ℝ) :
    1 - Real.exp (-clusterLaplaceLog h φ m₀ t₀) = clusterLaplaceDefect h φ m₀ t₀ := by
  rw [exp_neg_clusterLaplaceLog hA1 hφ m₀ t₀, clusterLaplaceDefect_def]

/-- Under `SatisfiesAssumptionOne h` and measurable `φ`, `0 ≤ clusterLaplaceLog h φ m₀ t₀`. -/
theorem clusterLaplaceLog_nonneg {h : M → M → ℝ≥0 → ℝ≥0} (hA1 : SatisfiesAssumptionOne h)
    {φ : M → ℝ → ℝ} (hφ : ∀ m : M, Measurable (φ m)) (m₀ : M) (t₀ : ℝ) :
    0 ≤ clusterLaplaceLog h φ m₀ t₀ := by
  rw [clusterLaplaceLog_def, neg_nonneg]
  exact Real.log_nonpos (clusterLaplace_pos hA1 hφ m₀ t₀).le (clusterLaplace_le_one h φ m₀ t₀)

/-- If `φ m t = 0` for all `t > b` and `b < t₀`, then `clusterLaplace h φ m₀ t₀ = 1`. -/
theorem clusterLaplace_eq_one_of_support_le (h : M → M → ℝ≥0 → ℝ≥0) {φ : M → ℝ → ℝ} {b t₀ : ℝ}
    (hsupp : ∀ m t, b < t → φ m t = 0) (ht₀ : b < t₀) (m₀ : M) :
    clusterLaplace h φ m₀ t₀ = 1 := by
  have hzero : ∀ γ : ClusterSample M, clusterMarkedFunctionalENN m₀ t₀ φ γ = 0 := fun γ ↦ by
    rw [clusterMarkedFunctionalENN_def, tsum_eq_zero_iff]
    intro u
    by_cases hu : u ∈ clusterTree m₀ γ
    · have hmem : γ ∈ {γ' : ClusterSample M | u ∈ clusterTree m₀ γ'} := hu
      rw [indicator_of_mem hmem,
        hsupp _ _ (ht₀.trans_le (le_clusterBirthDate m₀ t₀ γ u)), ENNReal.ofReal_zero]
    · have hnot : γ ∉ {γ' : ClusterSample M | u ∈ clusterTree m₀ γ'} := hu
      exact indicator_of_notMem hnot _
  simp [clusterLaplace_def, hzero]

/-- If `φ m t = 0` for all `t > b` and `b < t₀`, then `clusterLaplaceLog h φ m₀ t₀ = 0`. -/
theorem clusterLaplaceLog_eq_zero_of_support_le (h : M → M → ℝ≥0 → ℝ≥0) {φ : M → ℝ → ℝ} {b t₀ : ℝ}
    (hsupp : ∀ m t, b < t → φ m t = 0) (ht₀ : b < t₀) (m₀ : M) :
    clusterLaplaceLog h φ m₀ t₀ = 0 := by
  rw [clusterLaplaceLog_def, clusterLaplace_eq_one_of_support_le h hsupp ht₀ m₀, Real.log_one,
    neg_zero]

/-- If `φ m t = 0` for all `t > b` and `b < t₀`, then `clusterLaplaceDefect h φ m₀ t₀ = 0`. -/
theorem clusterLaplaceDefect_eq_zero_of_support_le (h : M → M → ℝ≥0 → ℝ≥0) {φ : M → ℝ → ℝ}
    {b t₀ : ℝ} (hsupp : ∀ m t, b < t → φ m t = 0) (ht₀ : b < t₀) (m₀ : M) :
    clusterLaplaceDefect h φ m₀ t₀ = 0 := by
  rw [clusterLaplaceDefect_def, clusterLaplace_eq_one_of_support_le h hsupp ht₀ m₀, sub_self]

/-- Measurability of `t₀ ↦ clusterLaplace h φ m₀ t₀` for measurable `φ`. -/
theorem measurable_clusterLaplace (h : M → M → ℝ≥0 → ℝ≥0) {φ : M → ℝ → ℝ}
    (hφ : ∀ m : M, Measurable (φ m)) (m₀ : M) :
    Measurable (clusterLaplace h φ m₀) := by
  have hm : Measurable fun p : ℝ × ClusterSample M ↦
      ((ENNReal.expNeg (clusterMarkedFunctionalENN m₀ p.1 φ p.2) : ℝ≥0) : ℝ) :=
    NNReal.continuous_coe.measurable.comp
      (ENNReal.measurable_expNeg.comp (measurable_clusterMarkedFunctionalENN_uncurry m₀ hφ))
  exact hm.stronglyMeasurable.integral_prod_right.measurable

/-- Measurability of `t₀ ↦ clusterLaplaceLog h φ m₀ t₀` for measurable `φ`. -/
theorem measurable_clusterLaplaceLog (h : M → M → ℝ≥0 → ℝ≥0) {φ : M → ℝ → ℝ}
    (hφ : ∀ m : M, Measurable (φ m)) (m₀ : M) :
    Measurable (clusterLaplaceLog h φ m₀) :=
  (Real.measurable_log.comp (measurable_clusterLaplace h hφ m₀)).neg

/-- Measurability of `t₀ ↦ clusterLaplaceDefect h φ m₀ t₀` for measurable `φ`. -/
theorem measurable_clusterLaplaceDefect (h : M → M → ℝ≥0 → ℝ≥0) {φ : M → ℝ → ℝ}
    (hφ : ∀ m : M, Measurable (φ m)) (m₀ : M) :
    Measurable (clusterLaplaceDefect h φ m₀) :=
  measurable_const.sub (measurable_clusterLaplace h hφ m₀)

end ClusterLaplaceDefs

/-! ### 3. Multivariate cluster Laplace backward nonlinear Volterra equation -/

section BackwardVolterra

variable {M : Type*} [Fintype M]

private def rootChildType (m₀ : M) (c : M → M → ℕ) (i : ℕ) : M :=
  clusterType m₀ (fun _ ↦ c, fun _ _ _ ↦ 0) [i]

private lemma clusterType_singleton_eq_rootChildType (m₀ : M) (γ : ClusterSample M) (i : ℕ) :
    clusterType m₀ γ [i] = rootChildType m₀ (γ.1 []) i :=
  clusterType_singleton_congr (γ₁ := γ) (γ₂ := (fun _ ↦ γ.1 [], fun _ _ _ ↦ 0)) m₀ rfl i

private lemma card_filter_rootChildType_eq [DecidableEq M] (m₀ : M) (c : M → M → ℕ) (m' : M) :
    ((Finset.range (∑ m : M, c m₀ m)).filter fun i ↦ rootChildType m₀ c i = m').card =
      c m₀ m' := by
  let γ₀ : ClusterSample M := (fun _ ↦ c, fun _ _ _ ↦ 0)
  have hcnt := ulamHarrisChildCount_clusterTree m₀ γ₀ (nil_mem_clusterTree m₀ γ₀) m'
  rw [clusterType_nil, ulamHarrisChildCount_def] at hcnt
  have hset : ((Finset.range (∑ m : M, c m₀ m)).filter fun i ↦ rootChildType m₀ c i = m' : Set ℕ) =
      {i : ℕ | [] ++ [i] ∈ clusterTree m₀ γ₀ ∧ clusterType m₀ γ₀ ([] ++ [i]) = m'} := by
    ext i
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, mem_ofPred_eq]
    rw [mem_clusterTree_snoc_iff]
    simp [nil_mem_clusterTree, clusterType_nil, rootChildType, γ₀]
  rw [← Set.ncard_coe_finset, hset]
  exact hcnt

private lemma prod_range_rootChildType (m₀ : M) (c : M → M → ℕ) (f : M → ℝ) :
    ∏ i ∈ Finset.range (∑ m : M, c m₀ m), f (rootChildType m₀ c i) =
      ∏ m' : M, f m' ^ (c m₀ m') := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to (g := rootChildType m₀ c)
    (t := (Finset.univ : Finset M)) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun m' _ ↦ ?_
  have hconst : ∏ i ∈ (Finset.range (∑ m : M, c m₀ m)).filter (fun i ↦ rootChildType m₀ c i = m'),
      f (rootChildType m₀ c i) =
      ∏ _ ∈ (Finset.range (∑ m : M, c m₀ m)).filter (fun i ↦ rootChildType m₀ c i = m'), f m' :=
    Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  rw [hconst, Finset.prod_const, card_filter_rootChildType_eq m₀ c m']

private lemma finset_prod_le_one_of_mem_Icc {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat]
    have ht0 : ∀ i ∈ t, 0 ≤ f i := fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have ht1 : ∀ i ∈ t, f i ≤ 1 := fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi)
    exact (mul_le_mul_of_nonneg_right (h1 a (Finset.mem_insert_self a t))
      (Finset.prod_nonneg ht0)).trans (by simpa using ih ht0 ht1)

private lemma measurable_prod_range_root {α : Type*} [MeasurableSpace α] (m₀ : M)
    (cnt : α → M → M → ℕ) (hcnt : Measurable cnt) (a₀ : ℝ)
    (term : ℕ → α → ℝ) (hterm : ∀ i : ℕ, Measurable (term i)) :
    Measurable fun x : α ↦ a₀ * ∏ i ∈ Finset.range (∑ m' : M, cnt x m₀ m'), term i x := by
  have hm_piece : ∀ n : ℕ, Measurable
      ({q : α | ∑ m' : M, cnt q m₀ m' = n}.indicator
        (fun q ↦ a₀ * ∏ i ∈ Finset.range n, term i q)) := fun n ↦
    (measurable_const.mul (Finset.measurable_prod (Finset.range n) fun i _ ↦ hterm i)).indicator
      (((measurable_of_countable (fun c : M → M → ℕ ↦ ∑ m' : M, c m₀ m')).comp hcnt)
        (measurableSet_singleton n))
  exact measurable_of_tendsto_metrizable (f := fun N x ↦ ∑ n ∈ Finset.range N,
    {q : α | ∑ m' : M, cnt q m₀ m' = n}.indicator
      (fun q ↦ a₀ * ∏ i ∈ Finset.range n, term i q) x)
    (fun N ↦ Finset.measurable_sum _ fun n _ ↦ hm_piece n)
    (tendsto_pi_nhds.mpr fun x ↦ tendsto_atTop_of_eventually_const
      (i₀ := (∑ m' : M, cnt x m₀ m') + 1) fun N hN ↦ by
        rw [Finset.sum_eq_single (∑ m' : M, cnt x m₀ m')]
        · exact indicator_of_mem rfl _
        · exact fun n _ hn ↦ indicator_of_notMem (fun h : ∑ m', cnt x m₀ m' = n ↦ hn h.symm) _
        · exact fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (by omega))))

private lemma measurable_rootChildType_dispatch {α : Type*} [MeasurableSpace α] (m₀ : M)
    (cnt : α → M → M → ℕ) (hcnt : Measurable cnt) (i : ℕ)
    (F : M → α → ℝ) (hF : ∀ m : M, Measurable (F m)) :
    Measurable fun x : α ↦ F (rootChildType m₀ (cnt x) i) x := by
  classical
  have hsum : (fun x : α ↦ F (rootChildType m₀ (cnt x) i) x) =
      fun x : α ↦ ∑ m : M, {q : α | rootChildType m₀ (cnt q) i = m}.indicator (F m) x := by
    ext x
    rw [Finset.sum_eq_single (rootChildType m₀ (cnt x) i)]
    · exact (indicator_of_mem rfl _).symm
    · exact fun m _ hm ↦ indicator_of_notMem (fun h : rootChildType m₀ (cnt x) i = m ↦ hm h.symm) _
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  rw [hsum]
  refine Finset.measurable_sum Finset.univ fun m _ ↦ ?_
  have hset : MeasurableSet {q : α | rootChildType m₀ (cnt q) i = m} := by
    let _ : MeasurableSpace M := ⊤
    exact ((measurable_of_countable (fun c : M → M → ℕ ↦ rootChildType m₀ c i)).comp hcnt)
      (t := {m}) trivial
  exact (hF m).indicator hset

private lemma hawkesMatrix_mul_one_sub_integral_delayMeasure {h : M → M → ℝ≥0 → ℝ≥0}
    (hh : ∀ m₁ m₂, Measurable (h m₁ m₂)) (hfin : ∀ m₁ m₂, hawkesL1NormENN h m₁ m₂ < ⊤)
    {φ : M → ℝ → ℝ} (hφ : ∀ m : M, Measurable (φ m)) (m₀ m' : M) (t₀ : ℝ) :
    hawkesMatrix h m₀ m' *
        (1 - ∫ δ : ℝ≥0, clusterLaplace h φ m' (t₀ + (δ : ℝ)) ∂delayMeasure h m₀ m') =
      ∫ s in Set.Ioi t₀,
        (h m' m₀ (Real.toNNReal (s - t₀)) : ℝ) * clusterLaplaceDefect h φ m' s := by
  have hint_L : Integrable (fun δ : ℝ≥0 ↦ clusterLaplace h φ m' (t₀ + (δ : ℝ)))
      (delayMeasure h m₀ m') :=
    Integrable.of_bound ((measurable_clusterLaplace h hφ m').comp
      (measurable_const.add NNReal.continuous_coe.measurable)).aestronglyMeasurable 1
      (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (clusterLaplace_nonneg h φ m' _)]
        exact clusterLaplace_le_one h φ m' _)
  have h1sub : 1 - ∫ δ : ℝ≥0, clusterLaplace h φ m' (t₀ + (δ : ℝ)) ∂delayMeasure h m₀ m' =
      ∫ δ : ℝ≥0, clusterLaplaceDefect h φ m' (t₀ + (δ : ℝ)) ∂delayMeasure h m₀ m' := by
    simpa [clusterLaplaceDefect_def] using (integral_sub (integrable_const (1 : ℝ)) hint_L).symm
  rw [h1sub]
  have hrhs_nn : ∫ s in Set.Ioi t₀,
        (h m' m₀ (Real.toNNReal (s - t₀)) : ℝ) * clusterLaplaceDefect h φ m' s =
      ∫ δ : ℝ≥0, (h m' m₀ δ : ℝ) * clusterLaplaceDefect h φ m' (t₀ + (δ : ℝ))
        ∂TauCeti.nnvolume := by
    have hm_add : Measurable fun x : ℝ ↦ t₀ + x := measurable_const.add measurable_id
    have hshift : ((volume : Measure ℝ).restrict (Set.Ici (0 : ℝ))).map (fun x : ℝ ↦ t₀ + x) =
        (volume : Measure ℝ).restrict (Set.Ici t₀) := by
      have hpre : (fun x : ℝ ↦ t₀ + x) ⁻¹' Set.Ici t₀ = Set.Ici (0 : ℝ) := by ext x; simp
      rw [← hpre, ← Measure.restrict_map hm_add measurableSet_Ici,
        (measurePreserving_add_left volume t₀).map_eq]
    have hmap_nn : TauCeti.nnvolume.map (fun δ : ℝ≥0 ↦ t₀ + (δ : ℝ)) =
        (volume : Measure ℝ).restrict (Set.Ici t₀) := by
      change Measure.map ((fun x : ℝ ↦ t₀ + x) ∘ ((↑) : ℝ≥0 → ℝ)) TauCeti.nnvolume = _
      rw [← Measure.map_map hm_add NNReal.continuous_coe.measurable,
        TauCeti.map_coe_nnvolume, hshift]
    have hm_add_nn : Measurable fun δ : ℝ≥0 ↦ t₀ + (δ : ℝ) :=
      hm_add.comp NNReal.continuous_coe.measurable
    have hm_rhs : Measurable fun s : ℝ ↦
        (h m' m₀ (Real.toNNReal (s - t₀)) : ℝ) * clusterLaplaceDefect h φ m' s :=
      (NNReal.continuous_coe.measurable.comp ((hh m' m₀).comp
        (continuous_real_toNNReal.measurable.comp (measurable_id.sub measurable_const)))).mul
        (measurable_clusterLaplaceDefect h hφ m')
    rw [Measure.restrict_congr_set Ioi_ae_eq_Ici, ← hmap_nn,
      integral_map hm_add_nn.aemeasurable hm_rhs.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun δ ↦ by simp [Real.toNNReal_coe])
  rw [hrhs_nn]
  by_cases hpos : 0 < hawkesL1NormENN h m₀ m'
  · have hlt : hawkesL1NormENN h m₀ m' < ⊤ := hfin m₀ m'
    rw [delayMeasure_of_pos_of_lt_top hpos hlt, integral_smul_measure, smul_eq_mul,
      integral_withDensity_eq_integral_smul (hh m' m₀)]
    simp_rw [NNReal.smul_def, smul_eq_mul]
    rw [← mul_assoc, hawkesMatrix_apply, ENNReal.toReal_inv,
      mul_inv_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hpos.ne', hlt.ne⟩), one_mul]
  · have hzero : hawkesL1NormENN h m₀ m' = 0 := le_antisymm (not_lt.mp hpos) bot_le
    rw [hawkesMatrix_apply, hzero, ENNReal.toReal_zero, zero_mul]
    have hae_h0 : (fun s : ℝ≥0 ↦ (h m' m₀ s : ℝ≥0∞)) =ᵐ[TauCeti.nnvolume] 0 :=
      (lintegral_eq_zero_iff (ENNReal.continuous_coe.measurable.comp (hh m' m₀))).mp hzero
    symm
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae_h0] with δ hδ
    have hδ0 : h m' m₀ δ = 0 := by simpa using hδ
    simp [hδ0]

private lemma integral_prod_expNeg_pruned (h : M → M → ℝ≥0 → ℝ≥0) {φ : M → ℝ → ℝ}
    (hφ : ∀ m : M, Measurable (φ m)) (m₀ : M) (t₀ : ℝ) (c : M → M → ℕ)
    (d : ℕ → M → M → ℝ≥0) :
    ∫ γ, ∏ i ∈ Finset.range (∑ m' : M, c m₀ m'),
        ((ENNReal.expNeg (clusterMarkedFunctionalENN (rootChildType m₀ c i)
          (t₀ + (d i m₀ (rootChildType m₀ c i) : ℝ)) φ (clusterSubtreePruned i γ)) : ℝ≥0) : ℝ)
        ∂poissonClusterMeasure h =
      ∏ i ∈ Finset.range (∑ m' : M, c m₀ m'),
        clusterLaplace h φ (rootChildType m₀ c i)
          (t₀ + (d i m₀ (rootChildType m₀ c i) : ℝ)) := by
  let N := ∑ m' : M, c m₀ m'
  let f : ℕ → ClusterSample M → ℝ := fun i γ' ↦
    ((ENNReal.expNeg (clusterMarkedFunctionalENN (rootChildType m₀ c i)
      (t₀ + (d i m₀ (rootChildType m₀ c i) : ℝ)) φ γ') : ℝ≥0) : ℝ)
  have hpruned_eq : ∀ (i : ℕ) (γ : ClusterSample M),
      clusterMarkedFunctionalENN (rootChildType m₀ c i)
        (t₀ + (d i m₀ (rootChildType m₀ c i) : ℝ)) φ (clusterSubtreePruned i γ) =
      clusterMarkedFunctionalENN (rootChildType m₀ c i)
        (t₀ + (d i m₀ (rootChildType m₀ c i) : ℝ)) φ (clusterSubtreeSample i γ) := fun i γ ↦ by
    rw [clusterMarkedFunctionalENN_def, clusterMarkedFunctionalENN_def]
    refine tsum_congr fun u ↦ ?_
    by_cases hu : u ∈ clusterTree (rootChildType m₀ c i) (clusterSubtreeSample i γ)
    · have h1 : clusterSubtreePruned i γ ∈ {γ' : ClusterSample M |
          u ∈ clusterTree (rootChildType m₀ c i) γ'} := hu
      have h2 : clusterSubtreeSample i γ ∈ {γ' : ClusterSample M |
          u ∈ clusterTree (rootChildType m₀ c i) γ'} := hu
      rw [indicator_of_mem h1, indicator_of_mem h2,
        clusterType_clusterSubtreePruned, clusterBirthDate_clusterSubtreePruned]
    · have h1 : clusterSubtreePruned i γ ∉ {γ' : ClusterSample M |
          u ∈ clusterTree (rootChildType m₀ c i) γ'} := hu
      have h2 : clusterSubtreeSample i γ ∉ {γ' : ClusterSample M |
          u ∈ clusterTree (rootChildType m₀ c i) γ'} := hu
      rw [indicator_of_notMem h1, indicator_of_notMem h2]
  have hprod_fin : ∀ γ : ClusterSample M,
      (∏ i ∈ Finset.range N, ((ENNReal.expNeg (clusterMarkedFunctionalENN (rootChildType m₀ c i)
        (t₀ + (d i m₀ (rootChildType m₀ c i) : ℝ)) φ (clusterSubtreePruned i γ)) : ℝ≥0) : ℝ)) =
        ∏ i : Fin N, f i.1 (clusterSubtreeSample i.1 γ) := fun γ ↦ by
    rw [Fin.prod_univ_eq_prod_range (fun i ↦ f i (clusterSubtreeSample i γ)) N]
    exact Finset.prod_congr rfl fun i _ ↦ by dsimp only [f]; rw [hpruned_eq i γ]
  have hm_f : ∀ i : ℕ, Measurable (f i) := fun i ↦
    NNReal.continuous_coe.measurable.comp
      (ENNReal.measurable_expNeg.comp (measurable_clusterMarkedFunctionalENN _ _ hφ))
  have hsub_ind : iIndepFun (fun (i : Fin N) (γ : ClusterSample M) ↦
      f i.1 (clusterSubtreeSample i.1 γ)) (poissonClusterMeasure h) :=
    ((iIndepFun_clusterSubtreeSample h).precomp (g := (Fin.val : Fin N → ℕ))
      Fin.val_injective).comp (fun i : Fin N ↦ f i.1) (fun i : Fin N ↦ hm_f i.1)
  change ∫ γ, (∏ i ∈ Finset.range N, ((ENNReal.expNeg (clusterMarkedFunctionalENN
      (rootChildType m₀ c i) (t₀ + (d i m₀ (rootChildType m₀ c i) : ℝ)) φ
        (clusterSubtreePruned i γ)) : ℝ≥0) : ℝ)) ∂poissonClusterMeasure h = _
  simp_rw [hprod_fin]
  rw [hsub_ind.integral_fun_prod_eq_prod_integral (fun i ↦
    ((hm_f i.1).comp (measurable_clusterSubtreeSample i.1)).aestronglyMeasurable),
    Fin.prod_univ_eq_prod_range (fun i ↦ ∫ γ, f i (clusterSubtreeSample i γ)
      ∂poissonClusterMeasure h) N]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← integral_map (measurable_clusterSubtreeSample i).aemeasurable (hm_f i).aestronglyMeasurable,
    (measurePreserving_clusterSubtreeSample h i).map_eq]
  rfl

private lemma map_root_counts_poissonClusterMeasure (h : M → M → ℝ≥0 → ℝ≥0) :
    (poissonClusterMeasure h).map (fun γ : ClusterSample M ↦ γ.1 []) =
      Measure.pi fun m₁ : M ↦ Measure.pi fun m₂ : M ↦
        poissonMeasure (Real.toNNReal (hawkesMatrix h m₁ m₂)) := by
  change Measure.map ((fun ω : PoissonGWSample M ↦ ω []) ∘ Prod.fst) (poissonClusterMeasure h) = _
  rw [← Measure.map_map (measurable_pi_apply []) measurable_fst, poissonClusterMeasure_def,
    measurePreserving_fst.map_eq, poissonGWMeasure_def, Measure.infinitePi_map_eval]

private lemma map_root_delays_poissonClusterMeasure (h : M → M → ℝ≥0 → ℝ≥0) :
    (poissonClusterMeasure h).map (fun γ : ClusterSample M ↦ fun j : ℕ ↦ γ.2 [j]) =
      Measure.infinitePi fun _ : ℕ ↦
        Measure.pi fun m₁ : M ↦ Measure.pi fun m₂ : M ↦ delayMeasure h m₁ m₂ := by
  change Measure.map ((fun δ : List ℕ → M → M → ℝ≥0 ↦ fun j : ℕ ↦ δ [j]) ∘ Prod.snd)
    (poissonClusterMeasure h) = _
  rw [← Measure.map_map (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply [j]) measurable_snd,
    poissonClusterMeasure_def, measurePreserving_snd.map_eq]
  exact Measure.map_infinitePi_infinitePi_of_inj (fun _ _ hEq ↦ by simpa using hEq)

private lemma measurable_rootPrunedKernel {φ : M → ℝ → ℝ}
    (hφ_m : ∀ m : M, Measurable (φ m)) (m₀ : M) (t₀ : ℝ) :
    Measurable fun p : ((M → M → ℕ) × (ℕ → M → M → ℝ≥0)) × (ℕ → ClusterSample M) ↦
      Real.exp (-(φ m₀ t₀)) * ∏ i ∈ Finset.range (∑ m' : M, p.1.1 m₀ m'),
        ((ENNReal.expNeg (clusterMarkedFunctionalENN (rootChildType m₀ p.1.1 i)
          (t₀ + (p.1.2 i m₀ (rootChildType m₀ p.1.1 i) : ℝ)) φ (p.2 i)) : ℝ≥0) : ℝ) :=
  measurable_prod_range_root m₀
    (fun p : ((M → M → ℕ) × (ℕ → M → M → ℝ≥0)) × (ℕ → ClusterSample M) ↦ p.1.1)
    (measurable_fst.comp measurable_fst) (Real.exp (-(φ m₀ t₀))) _ fun i ↦
      measurable_rootChildType_dispatch m₀
        (fun p : ((M → M → ℕ) × (ℕ → M → M → ℝ≥0)) × (ℕ → ClusterSample M) ↦ p.1.1)
        (measurable_fst.comp measurable_fst) i
        (fun m (q : ((M → M → ℕ) × (ℕ → M → M → ℝ≥0)) × (ℕ → ClusterSample M)) ↦
          ((ENNReal.expNeg (clusterMarkedFunctionalENN m
            (t₀ + (q.1.2 i m₀ m : ℝ)) φ (q.2 i)) : ℝ≥0) : ℝ)) fun m ↦
        NNReal.continuous_coe.measurable.comp (ENNReal.measurable_expNeg.comp
          ((measurable_clusterMarkedFunctionalENN_uncurry m hφ_m).comp
            ((measurable_const.add (NNReal.continuous_coe.measurable.comp
              ((measurable_pi_apply m).comp ((measurable_pi_apply m₀).comp
                ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)))))).prodMk
              ((measurable_pi_apply i).comp measurable_snd))))

private lemma clusterLaplace_eq_integral_root (h : M → M → ℝ≥0 → ℝ≥0) {φ : M → ℝ → ℝ}
    (hφ_m : ∀ m : M, Measurable (φ m)) (hφ_nn : ∀ m t, 0 ≤ φ m t) (m₀ : M) (t₀ : ℝ) :
    clusterLaplace h φ m₀ t₀ =
      ∫ r : (M → M → ℕ) × (ℕ → M → M → ℝ≥0),
        (Real.exp (-(φ m₀ t₀)) * ∏ i ∈ Finset.range (∑ m' : M, r.1 m₀ m'),
          clusterLaplace h φ (rootChildType m₀ r.1 i)
            (t₀ + (r.2 i m₀ (rootChildType m₀ r.1 i) : ℝ)))
        ∂((Measure.pi fun m₁ : M ↦ Measure.pi fun m₂ : M ↦
            poissonMeasure (Real.toNNReal (hawkesMatrix h m₁ m₂))).prod
          (Measure.infinitePi fun _ : ℕ ↦
            Measure.pi fun m₁ : M ↦ Measure.pi fun m₂ : M ↦ delayMeasure h m₁ m₂)) := by
  let rootFun : ClusterSample M → (M → M → ℕ) × (ℕ → M → M → ℝ≥0) :=
    fun γ ↦ (γ.1 [], fun j ↦ γ.2 [j])
  let prunedFun : ClusterSample M → (ℕ → ClusterSample M) :=
    fun γ i ↦ clusterSubtreePruned i γ
  let G : ((M → M → ℕ) × (ℕ → M → M → ℝ≥0)) × (ℕ → ClusterSample M) → ℝ :=
    fun p ↦ Real.exp (-(φ m₀ t₀)) *
      ∏ i ∈ Finset.range (∑ m' : M, p.1.1 m₀ m'),
        ((ENNReal.expNeg (clusterMarkedFunctionalENN (rootChildType m₀ p.1.1 i)
          (t₀ + (p.1.2 i m₀ (rootChildType m₀ p.1.1 i) : ℝ)) φ (p.2 i)) : ℝ≥0) : ℝ)
  have hpoint : ∀ γ : ClusterSample M,
      ((ENNReal.expNeg (clusterMarkedFunctionalENN m₀ t₀ φ γ) : ℝ≥0) : ℝ) =
        G (rootFun γ, prunedFun γ) := fun γ ↦ by
    rw [clusterMarkedFunctionalENN_eq_add_sum_children, ENNReal.expNeg_add, ENNReal.expNeg_sum,
      NNReal.coe_mul, NNReal.coe_prod]
    have hroot : ((ENNReal.expNeg (ENNReal.ofReal (φ m₀ t₀)) : ℝ≥0) : ℝ) =
        Real.exp (-(φ m₀ t₀)) := by
      have hnn : ENNReal.ofReal (φ m₀ t₀) = ((Real.toNNReal (φ m₀ t₀) : ℝ≥0) : ℝ≥0∞) := rfl
      rw [hnn, ENNReal.expNeg_coe, Real.coe_toNNReal _ (Real.exp_pos _).le,
        Real.coe_toNNReal _ (hφ_nn m₀ t₀)]
    rw [hroot]
    dsimp only [G, rootFun, prunedFun]
    exact congrArg (Real.exp (-(φ m₀ t₀)) * ·)
      (Finset.prod_congr rfl fun i _ ↦ by rw [clusterType_singleton_eq_rootChildType m₀ γ i])
  have hm_root : Measurable rootFun :=
    ((measurable_pi_apply []).comp measurable_fst).prodMk
      (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply [j]).comp measurable_snd)
  have hm_pruned : Measurable prunedFun := measurable_pi_iff.mpr fun i ↦
    (measurable_pi_iff.mpr fun w ↦ (measurable_pi_apply ([i] ++ w)).comp measurable_fst).prodMk
      (measurable_pi_iff.mpr fun w ↦ by
        by_cases hw : w = []
        · simp only [hw, ite_true]; exact measurable_const
        · simp only [hw, ite_false]; exact (measurable_pi_apply ([i] ++ w)).comp measurable_snd)
  have hm_G : Measurable G := measurable_rootPrunedKernel hφ_m m₀ t₀
  let μ_root := (poissonClusterMeasure h).map rootFun
  let μ_pruned := (poissonClusterMeasure h).map prunedFun
  have _ : IsProbabilityMeasure μ_root :=
    ⟨by rw [Measure.map_apply hm_root MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure μ_pruned :=
    ⟨by rw [Measure.map_apply hm_pruned MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hG_int : Integrable G (μ_root.prod μ_pruned) :=
    Integrable.of_bound hm_G.aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (Finset.prod_nonneg fun _ _ ↦ NNReal.coe_nonneg _))]
      have h2 := finset_prod_le_one_of_mem_Icc (Finset.range (∑ m' : M, p.1.1 m₀ m'))
        (f := fun i ↦ ((ENNReal.expNeg (clusterMarkedFunctionalENN (rootChildType m₀ p.1.1 i)
          (t₀ + (p.1.2 i m₀ (rootChildType m₀ p.1.1 i) : ℝ)) φ (p.2 i)) : ℝ≥0) : ℝ))
        (fun _ _ ↦ NNReal.coe_nonneg _)
        (fun _ _ ↦ NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _))
      exact (mul_le_mul_of_nonneg_right
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hφ_nn m₀ t₀)))
        (Finset.prod_nonneg fun _ _ ↦ NNReal.coe_nonneg _)).trans (by simpa using h2))
  have hμ_root : μ_root =
      (Measure.pi fun m₁ : M ↦ Measure.pi fun m₂ : M ↦
        poissonMeasure (Real.toNNReal (hawkesMatrix h m₁ m₂))).prod
      (Measure.infinitePi fun _ : ℕ ↦
        Measure.pi fun m₁ : M ↦ Measure.pi fun m₂ : M ↦ delayMeasure h m₁ m₂) := by
    have hprod := ((indepFun_fst_snd_poissonClusterMeasure h).comp (measurable_pi_apply [])
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply [j])).map_prod_eq_prod_map_map
        ((measurable_pi_apply []).comp measurable_fst).aemeasurable
        ((measurable_pi_iff.mpr fun j ↦ measurable_pi_apply [j]).comp measurable_snd).aemeasurable
    change (poissonClusterMeasure h).map rootFun =
        ((poissonClusterMeasure h).map fun γ : ClusterSample M ↦ γ.1 []).prod
          ((poissonClusterMeasure h).map fun γ : ClusterSample M ↦ fun j : ℕ ↦ γ.2 [j]) at hprod
    rwa [map_root_counts_poissonClusterMeasure, map_root_delays_poissonClusterMeasure] at hprod
  rw [← hμ_root, clusterLaplace_def]
  simp_rw [hpoint]
  rw [← integral_map (hm_root.prodMk hm_pruned).aemeasurable hm_G.aestronglyMeasurable,
    (indepFun_root_clusterSubtreePruned h).map_prod_eq_prod_map_map
      hm_root.aemeasurable hm_pruned.aemeasurable,
    integral_prod G hG_int]
  refine integral_congr_ae (Eventually.of_forall fun ⟨c, d⟩ ↦ ?_)
  have hm_slice : Measurable fun q : ℕ → ClusterSample M ↦ G ((c, d), q) :=
    hm_G.comp (measurable_const.prodMk measurable_id)
  change ∫ q : ℕ → ClusterSample M, G ((c, d), q) ∂((poissonClusterMeasure h).map prunedFun) = _
  rw [integral_map hm_pruned.aemeasurable hm_slice.aestronglyMeasurable]
  change ∫ γ : ClusterSample M, Real.exp (-(φ m₀ t₀)) *
      ∏ i ∈ Finset.range (∑ m' : M, c m₀ m'),
        ((ENNReal.expNeg (clusterMarkedFunctionalENN (rootChildType m₀ c i)
          (t₀ + (d i m₀ (rootChildType m₀ c i) : ℝ)) φ (clusterSubtreePruned i γ)) : ℝ≥0) : ℝ)
      ∂poissonClusterMeasure h = _
  rw [integral_const_mul, integral_prod_expNeg_pruned h hφ_m m₀ t₀ c d]

private lemma measurable_rootDelayKernel (h : M → M → ℝ≥0 → ℝ≥0) {φ : M → ℝ → ℝ}
    (hφ_m : ∀ m : M, Measurable (φ m)) (m₀ : M) (t₀ : ℝ) :
    Measurable fun r : (M → M → ℕ) × (ℕ → M → M → ℝ≥0) ↦
      Real.exp (-(φ m₀ t₀)) * ∏ i ∈ Finset.range (∑ m' : M, r.1 m₀ m'),
        clusterLaplace h φ (rootChildType m₀ r.1 i)
          (t₀ + (r.2 i m₀ (rootChildType m₀ r.1 i) : ℝ)) :=
  measurable_prod_range_root m₀ (fun r : (M → M → ℕ) × (ℕ → M → M → ℝ≥0) ↦ r.1) measurable_fst
    (Real.exp (-(φ m₀ t₀))) _ fun i ↦ measurable_rootChildType_dispatch m₀
      (fun r : (M → M → ℕ) × (ℕ → M → M → ℝ≥0) ↦ r.1) measurable_fst i
      (fun m (q : (M → M → ℕ) × (ℕ → M → M → ℝ≥0)) ↦
        clusterLaplace h φ m (t₀ + (q.2 i m₀ m : ℝ))) fun m ↦
      (measurable_clusterLaplace h hφ_m m).comp (measurable_const.add
        (NNReal.continuous_coe.measurable.comp ((measurable_pi_apply m).comp
          ((measurable_pi_apply m₀).comp ((measurable_pi_apply i).comp measurable_snd)))))

private lemma integral_prod_rootDelay (h : M → M → ℝ≥0 → ℝ≥0) {φ : M → ℝ → ℝ}
    (hφ_m : ∀ m : M, Measurable (φ m)) (m₀ : M) (t₀ : ℝ) (c : M → M → ℕ) :
    ∫ d : ℕ → M → M → ℝ≥0,
        (∏ i ∈ Finset.range (∑ m' : M, c m₀ m'),
          clusterLaplace h φ (rootChildType m₀ c i)
            (t₀ + (d i m₀ (rootChildType m₀ c i) : ℝ)))
        ∂(Measure.infinitePi fun _ : ℕ ↦
          Measure.pi fun m₁ : M ↦ Measure.pi fun m₂ : M ↦ delayMeasure h m₁ m₂) =
      ∏ m' : M, (∫ δ : ℝ≥0, clusterLaplace h φ m' (t₀ + (δ : ℝ))
        ∂delayMeasure h m₀ m') ^ (c m₀ m') := by
  let μ_word : Measure (M → M → ℝ≥0) :=
    Measure.pi fun m₁ : M ↦ Measure.pi fun m₂ : M ↦ delayMeasure h m₁ m₂
  let μ_del : Measure (ℕ → M → M → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦ μ_word
  let S : Finset ℕ := Finset.range (∑ m' : M, c m₀ m')
  let f : S → (M → M → ℝ≥0) → ℝ := fun i w ↦
    clusterLaplace h φ (rootChildType m₀ c i.1) (t₀ + (w m₀ (rootChildType m₀ c i.1) : ℝ))
  have hm_f : ∀ i : S, Measurable (f i) := fun i ↦
    (measurable_clusterLaplace h hφ_m _).comp (measurable_const.add
      (NNReal.continuous_coe.measurable.comp
        ((measurable_pi_apply _).comp (measurable_pi_apply m₀))))
  let G_prod : (S → M → M → ℝ≥0) → ℝ := fun x ↦ ∏ i : S, f i (x i)
  have hm_prod : Measurable G_prod :=
    Finset.measurable_prod Finset.univ fun i _ ↦ (hm_f i).comp (measurable_pi_apply i)
  have hprod_res : ∀ d : ℕ → M → M → ℝ≥0,
      (∏ i ∈ S, clusterLaplace h φ (rootChildType m₀ c i)
        (t₀ + (d i m₀ (rootChildType m₀ c i) : ℝ))) = G_prod (S.restrict d) := fun d ↦
    (Finset.prod_coe_sort S fun i ↦ clusterLaplace h φ (rootChildType m₀ c i)
      (t₀ + (d i m₀ (rootChildType m₀ c i) : ℝ))).symm
  change ∫ d : ℕ → M → M → ℝ≥0, (∏ i ∈ S, clusterLaplace h φ (rootChildType m₀ c i)
      (t₀ + (d i m₀ (rootChildType m₀ c i) : ℝ))) ∂μ_del = _
  simp_rw [hprod_res]
  rw [← integral_map (Finset.measurable_restrict S).aemeasurable hm_prod.aestronglyMeasurable,
    Measure.infinitePi_map_restrict]
  dsimp only [G_prod]
  rw [integral_fintype_prod_eq_prod]
  have hterm : ∀ i : S,
      (∫ w : M → M → ℝ≥0, f i w ∂μ_word) =
        ∫ δ : ℝ≥0, clusterLaplace h φ (rootChildType m₀ c i.1) (t₀ + (δ : ℝ))
          ∂delayMeasure h m₀ (rootChildType m₀ c i.1) := fun i ↦ by
    have hlaw : μ_word.map (fun w : M → M → ℝ≥0 ↦ w m₀ (rootChildType m₀ c i.1)) =
        delayMeasure h m₀ (rootChildType m₀ c i.1) := by
      change Measure.map ((fun q : M → ℝ≥0 ↦ q (rootChildType m₀ c i.1)) ∘
        fun w : M → M → ℝ≥0 ↦ w m₀) μ_word = _
      rw [← Measure.map_map (measurable_pi_apply _) (measurable_pi_apply m₀),
        (measurePreserving_eval _ m₀).map_eq, (measurePreserving_eval _ _).map_eq]
    have hm_e : Measurable fun w : M → M → ℝ≥0 ↦ w m₀ (rootChildType m₀ c i.1) :=
      (measurable_pi_apply _).comp (measurable_pi_apply m₀)
    have hm_L : Measurable fun δ : ℝ≥0 ↦
        clusterLaplace h φ (rootChildType m₀ c i.1) (t₀ + (δ : ℝ)) :=
      (measurable_clusterLaplace h hφ_m _).comp
        (measurable_const.add NNReal.continuous_coe.measurable)
    rw [← hlaw, integral_map hm_e.aemeasurable hm_L.aestronglyMeasurable]
  simp_rw [hterm]
  rw [Finset.prod_coe_sort S fun i ↦ ∫ δ : ℝ≥0,
    clusterLaplace h φ (rootChildType m₀ c i) (t₀ + (δ : ℝ))
      ∂delayMeasure h m₀ (rootChildType m₀ c i)]
  exact prod_range_rootChildType m₀ c
    (fun m' ↦ ∫ δ : ℝ≥0, clusterLaplace h φ m' (t₀ + (δ : ℝ)) ∂delayMeasure h m₀ m')

private lemma integral_root_eq_exp_mul_integral_counts (h : M → M → ℝ≥0 → ℝ≥0) {φ : M → ℝ → ℝ}
    (hφ_m : ∀ m : M, Measurable (φ m)) (hφ_nn : ∀ m t, 0 ≤ φ m t) (m₀ : M) (t₀ : ℝ) :
    ∫ r : (M → M → ℕ) × (ℕ → M → M → ℝ≥0),
        (Real.exp (-(φ m₀ t₀)) * ∏ i ∈ Finset.range (∑ m' : M, r.1 m₀ m'),
          clusterLaplace h φ (rootChildType m₀ r.1 i)
            (t₀ + (r.2 i m₀ (rootChildType m₀ r.1 i) : ℝ)))
        ∂((Measure.pi fun m₁ : M ↦ Measure.pi fun m₂ : M ↦
            poissonMeasure (Real.toNNReal (hawkesMatrix h m₁ m₂))).prod
          (Measure.infinitePi fun _ : ℕ ↦
            Measure.pi fun m₁ : M ↦ Measure.pi fun m₂ : M ↦ delayMeasure h m₁ m₂)) =
      Real.exp (-(φ m₀ t₀)) *
        ∫ c : M → M → ℕ,
          (∏ m' : M, (∫ δ : ℝ≥0, clusterLaplace h φ m' (t₀ + (δ : ℝ))
            ∂delayMeasure h m₀ m') ^ (c m₀ m'))
          ∂(Measure.pi fun m₁ : M ↦ Measure.pi fun m₂ : M ↦
            poissonMeasure (Real.toNNReal (hawkesMatrix h m₁ m₂))) := by
  let μ_cnt : Measure (M → M → ℕ) :=
    Measure.pi fun m₁ : M ↦ Measure.pi fun m₂ : M ↦
      poissonMeasure (Real.toNNReal (hawkesMatrix h m₁ m₂))
  let μ_del : Measure (ℕ → M → M → ℝ≥0) :=
    Measure.infinitePi fun _ : ℕ ↦
      Measure.pi fun m₁ : M ↦ Measure.pi fun m₂ : M ↦ delayMeasure h m₁ m₂
  let F_cd : (M → M → ℕ) × (ℕ → M → M → ℝ≥0) → ℝ := fun r ↦
    Real.exp (-(φ m₀ t₀)) * ∏ i ∈ Finset.range (∑ m' : M, r.1 m₀ m'),
      clusterLaplace h φ (rootChildType m₀ r.1 i)
        (t₀ + (r.2 i m₀ (rootChildType m₀ r.1 i) : ℝ))
  have hFcd_int : Integrable F_cd (μ_cnt.prod μ_del) :=
    Integrable.of_bound (measurable_rootDelayKernel h hφ_m m₀ t₀).aestronglyMeasurable 1
      (Eventually.of_forall fun r ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
          (Finset.prod_nonneg fun _ _ ↦ clusterLaplace_nonneg h φ _ _))]
        have h2 := finset_prod_le_one_of_mem_Icc (Finset.range (∑ m' : M, r.1 m₀ m'))
          (f := fun i ↦ clusterLaplace h φ (rootChildType m₀ r.1 i)
            (t₀ + (r.2 i m₀ (rootChildType m₀ r.1 i) : ℝ)))
          (fun _ _ ↦ clusterLaplace_nonneg h φ _ _)
          (fun _ _ ↦ clusterLaplace_le_one h φ _ _)
        exact (mul_le_mul_of_nonneg_right
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hφ_nn m₀ t₀)))
          (Finset.prod_nonneg fun _ _ ↦ clusterLaplace_nonneg h φ _ _)).trans (by simpa using h2))
  change ∫ r, F_cd r ∂(μ_cnt.prod μ_del) = _
  rw [integral_prod F_cd hFcd_int, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun c ↦ ?_)
  dsimp only [F_cd]
  rw [integral_const_mul, integral_prod_rootDelay h hφ_m m₀ t₀ c]

/-- **Main Theorem 1 (Exponential Form)**: Multivariate cluster Laplace backward nonlinear
Volterra integral equation. Under `SatisfiesAssumptionOne h` and measurable nonnegative `φ`,
`clusterLaplace h φ m₀ t₀` equals
`exp(-(φ m₀ t₀ + ∑ m', ∫_{s > t₀} h m' m₀ (s - t₀) * (1 - L(m', s)) ds))`. -/
theorem clusterLaplace_eq_exp_neg_backward_volterra {h : M → M → ℝ≥0 → ℝ≥0}
    (hh : ∀ m₁ m₂, Measurable (h m₁ m₂)) (hA1 : SatisfiesAssumptionOne h) {φ : M → ℝ → ℝ}
    (hφ_m : ∀ m : M, Measurable (φ m)) (hφ_nn : ∀ m t, 0 ≤ φ m t) (m₀ : M) (t₀ : ℝ) :
    clusterLaplace h φ m₀ t₀ =
      Real.exp (-(φ m₀ t₀ + ∑ m' : M, ∫ s in Set.Ioi t₀,
        (h m' m₀ (Real.toNNReal (s - t₀)) : ℝ) * clusterLaplaceDefect h φ m' s)) := by
  let g : M → ℝ := fun m' ↦ ∫ δ : ℝ≥0, clusterLaplace h φ m' (t₀ + (δ : ℝ)) ∂delayMeasure h m₀ m'
  let μ_cnt : Measure (M → M → ℕ) :=
    Measure.pi fun m₁ : M ↦ Measure.pi fun m₂ : M ↦
      poissonMeasure (Real.toNNReal (hawkesMatrix h m₁ m₂))
  have hstep2 : clusterLaplace h φ m₀ t₀ =
      Real.exp (-(φ m₀ t₀)) * ∫ c : M → M → ℕ, (∏ m' : M, g m' ^ (c m₀ m')) ∂μ_cnt :=
    (clusterLaplace_eq_integral_root h hφ_m hφ_nn m₀ t₀).trans
      (integral_root_eq_exp_mul_integral_counts h hφ_m hφ_nn m₀ t₀)
  have hstep3 : ∫ c : M → M → ℕ, (∏ m' : M, g m' ^ (c m₀ m')) ∂μ_cnt =
      ∏ m' : M, Real.exp (-(hawkesMatrix h m₀ m' * (1 - g m'))) := by
    have hmp_row := measurePreserving_eval
      (fun m₁ : M ↦ Measure.pi fun m₂ : M ↦
        poissonMeasure (Real.toNNReal (hawkesMatrix h m₁ m₂))) m₀
    have hmeas_k : Measurable fun k : M → ℕ ↦ ∏ m' : M, g m' ^ (k m') :=
      Finset.measurable_prod Finset.univ fun m' _ ↦
        (measurable_of_countable (fun n : ℕ ↦ g m' ^ n)).comp (measurable_pi_apply m')
    have heq_row : ∫ c : M → M → ℕ, (∏ m' : M, g m' ^ (c m₀ m')) ∂μ_cnt =
        ∫ k : M → ℕ, (∏ m' : M, g m' ^ (k m')) ∂(Measure.pi fun m' : M ↦
          poissonMeasure (Real.toNNReal (hawkesMatrix h m₀ m'))) := by
      rw [← hmp_row.map_eq, integral_map (measurable_pi_apply m₀).aemeasurable
        hmeas_k.aestronglyMeasurable]
    rw [heq_row, integral_fintype_prod_eq_prod]
    refine Finset.prod_congr rfl fun m' _ ↦ ?_
    have hpgf := pgf_poissonMeasure (Real.toNNReal (hawkesMatrix h m₀ m')) (g m')
    rw [pgf_def] at hpgf
    simp only [id_eq] at hpgf
    rw [hpgf, Real.coe_toNNReal _ (hawkesMatrix_nonneg h m₀ m')]
    congr 1; ring
  rw [hstep2, hstep3, ← Real.exp_sum, ← Real.exp_add]
  congr 1
  have hconv : ∀ m' : M, -(hawkesMatrix h m₀ m' * (1 - g m')) =
      -(∫ s in Set.Ioi t₀,
        (h m' m₀ (Real.toNNReal (s - t₀)) : ℝ) * clusterLaplaceDefect h φ m' s) := fun m' ↦
    congrArg Neg.neg (hawkesMatrix_mul_one_sub_integral_delayMeasure hh
      hA1.hawkesL1NormENN_lt_top hφ_m m₀ m' t₀)
  simp_rw [hconv, Finset.sum_neg_distrib]
  ring

/-- **Main Theorem 1 (Logarithmic Form)**: Under `SatisfiesAssumptionOne h` and measurable
nonnegative `φ`, `clusterLaplaceLog h φ m₀ t₀` solves the multivariate backward nonlinear Volterra
equation. -/
theorem clusterLaplaceLog_eq_backward_volterra {h : M → M → ℝ≥0 → ℝ≥0}
    (hh : ∀ m₁ m₂, Measurable (h m₁ m₂)) (hA1 : SatisfiesAssumptionOne h) {φ : M → ℝ → ℝ}
    (hφ_m : ∀ m : M, Measurable (φ m)) (hφ_nn : ∀ m t, 0 ≤ φ m t) (m₀ : M) (t₀ : ℝ) :
    clusterLaplaceLog h φ m₀ t₀ =
      φ m₀ t₀ + ∑ m' : M, ∫ s in Set.Ioi t₀,
        (h m' m₀ (Real.toNNReal (s - t₀)) : ℝ) * clusterLaplaceDefect h φ m' s := by
  rw [clusterLaplaceLog_def,
    clusterLaplace_eq_exp_neg_backward_volterra hh hA1 hφ_m hφ_nn m₀ t₀, Real.log_exp, neg_neg]

/-- Bounded-support variant of the multivariate backward nonlinear Volterra equation: if
`φ m t = 0` for all `t > b`, the Volterra integral restricts to `Set.Ioc t₀ b` for every `t₀`. -/
theorem clusterLaplaceLog_eq_backward_volterra_Ioc {h : M → M → ℝ≥0 → ℝ≥0}
    (hh : ∀ m₁ m₂, Measurable (h m₁ m₂)) (hA1 : SatisfiesAssumptionOne h) {φ : M → ℝ → ℝ}
    (hφ_m : ∀ m : M, Measurable (φ m)) (hφ_nn : ∀ m t, 0 ≤ φ m t)
    {b : ℝ} (hsupp : ∀ m t, b < t → φ m t = 0) (m₀ : M) (t₀ : ℝ) :
    clusterLaplaceLog h φ m₀ t₀ =
      φ m₀ t₀ + ∑ m' : M, ∫ s in Set.Ioc t₀ b,
        (h m' m₀ (Real.toNNReal (s - t₀)) : ℝ) * clusterLaplaceDefect h φ m' s := by
  rw [clusterLaplaceLog_eq_backward_volterra hh hA1 hφ_m hφ_nn m₀ t₀]
  congr 1
  refine Finset.sum_congr rfl fun m' _ ↦
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun _ hx ↦ hx.1) fun s hs ↦ ?_
  have hgt : b < s := by by_contra hle; exact hs.2 ⟨hs.1, not_lt.mp hle⟩
  rw [clusterLaplaceDefect_eq_zero_of_support_le h hsupp hgt m', mul_zero]

end BackwardVolterra

/-! ### 4. Global `L¹(ℝ)` integrability of `clusterLaplaceDefect` -/

section DefectIntegrability

private lemma ofReal_one_sub_expNeg_le (x : ℝ≥0∞) :
    ENNReal.ofReal (1 - ((ENNReal.expNeg x : ℝ≥0) : ℝ)) ≤ x := by
  induction x using ENNReal.recTopCoe with
  | top => exact le_top
  | coe r =>
    rw [ENNReal.expNeg_coe, Real.coe_toNNReal _ (Real.exp_pos _).le, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-(r : ℝ))])

/-- **Main Theorem 2**: Under `SatisfiesAssumptionOne h`, if `φ m` is measurable, nonnegative, and
integrable on `ℝ` for every `m : M`, then `clusterLaplaceDefect h φ m₀` is integrable on `ℝ`. -/
theorem integrable_clusterLaplaceDefect {M : Type*} [Fintype M] {h : M → M → ℝ≥0 → ℝ≥0}
    (hA1 : SatisfiesAssumptionOne h) {φ : M → ℝ → ℝ}
    (hφ_m : ∀ m : M, Measurable (φ m)) (hφ_nn : ∀ m t, 0 ≤ φ m t)
    (hφ_int : ∀ m : M, Integrable (φ m) volume) (m₀ : M) :
    Integrable (clusterLaplaceDefect h φ m₀) volume := by
  refine ⟨(measurable_clusterLaplaceDefect h hφ_m m₀).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  simp_rw [fun t ↦ Real.eNorm_eq_ofReal (clusterLaplaceDefect_nonneg h φ m₀ t)]
  have hpt : ∀ t : ℝ, ENNReal.ofReal (clusterLaplaceDefect h φ m₀ t) ≤
      ∫⁻ γ, clusterMarkedFunctionalENN m₀ t φ γ ∂poissonClusterMeasure h := fun t ↦ by
    have hint_e := integrable_expNeg_clusterMarkedFunctionalENN h m₀ t hφ_m
    have hdef_eq : clusterLaplaceDefect h φ m₀ t =
        ∫ γ, (1 - ((ENNReal.expNeg (clusterMarkedFunctionalENN m₀ t φ γ) : ℝ≥0) : ℝ))
          ∂poissonClusterMeasure h := by
      simpa [clusterLaplaceDefect_def, clusterLaplace_def] using
        (integral_sub (integrable_const (1 : ℝ)) hint_e).symm
    have hint_sub : Integrable (fun γ : ClusterSample M ↦
        1 - ((ENNReal.expNeg (clusterMarkedFunctionalENN m₀ t φ γ) : ℝ≥0) : ℝ))
        (poissonClusterMeasure h) := (integrable_const (1 : ℝ)).sub hint_e
    rw [hdef_eq, ofReal_integral_eq_lintegral_ofReal hint_sub
      (Eventually.of_forall fun _ ↦
        sub_nonneg.mpr (NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _)))]
    exact lintegral_mono fun _ ↦ ofReal_one_sub_expNeg_le _
  let C : ℝ≥0∞ := ∑ m : M, ∫⁻ s : ℝ, ENNReal.ofReal (φ m s) ∂volume
  have hC_lt : C < ⊤ := ENNReal.sum_lt_top.mpr fun m _ ↦ by
    have hfin := (hφ_int m).hasFiniteIntegral
    rw [hasFiniteIntegral_iff_eNorm] at hfin
    simpa only [Real.eNorm_eq_ofReal (hφ_nn m _)] using hfin
  have hinner : ∀ᵐ γ ∂poissonClusterMeasure h,
      ∫⁻ t : ℝ, clusterMarkedFunctionalENN m₀ t φ γ ∂volume ≤
        C * ((clusterTree m₀ γ).ncard : ℝ≥0∞) := by
    filter_upwards [ae_finite_clusterTree_of_satisfiesAssumptionOne hA1 m₀] with γ hfin
    have hEq : (fun t : ℝ ↦ clusterMarkedFunctionalENN m₀ t φ γ) =
        fun t : ℝ ↦ ∑ u ∈ hfin.toFinset,
          ENNReal.ofReal (φ (clusterType m₀ γ u) (clusterBirthDate m₀ 0 γ u + t)) :=
      funext fun t ↦ by
        rw [clusterMarkedFunctionalENN_eq_sum_of_finite hfin]
        exact Finset.sum_congr rfl fun u _ ↦ by rw [clusterBirthDate_eq_add]
    have hm_u : ∀ u ∈ hfin.toFinset, Measurable fun t : ℝ ↦
        ENNReal.ofReal (φ (clusterType m₀ γ u) (clusterBirthDate m₀ 0 γ u + t)) := fun u _ ↦
      ENNReal.measurable_ofReal.comp ((hφ_m _).comp (measurable_const.add measurable_id))
    rw [hEq, lintegral_finsetSum hfin.toFinset hm_u]
    calc
      ∑ u ∈ hfin.toFinset, ∫⁻ t : ℝ,
          ENNReal.ofReal (φ (clusterType m₀ γ u) (clusterBirthDate m₀ 0 γ u + t)) ∂volume
          ≤ ∑ _u ∈ hfin.toFinset, C := Finset.sum_le_sum fun u _ ↦ by
            rw [lintegral_add_left_eq_self
              (fun s ↦ ENNReal.ofReal (φ (clusterType m₀ γ u) s)) (clusterBirthDate m₀ 0 γ u)]
            exact Finset.single_le_sum (f := fun m : M ↦ ∫⁻ s : ℝ, ENNReal.ofReal (φ m s) ∂volume)
              (fun _ _ ↦ bot_le) (Finset.mem_univ (clusterType m₀ γ u))
      _ = C * ((clusterTree m₀ γ).ncard : ℝ≥0∞) := by
            rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card (clusterTree m₀ γ) hfin,
              mul_comm]
  obtain ⟨r, K, _, hr0, hr1, _, hGe⟩ := hA1.exists_hawkesMatrixInGe
  have hxi_pos : 0 < hawkesXi r K := hawkesXi_pos hr0 hr1 hGe.inGelfandClass.K_nonneg
  have hexp_int := integrable_exp_mul_ncard_of_isPoissonGWTree (isPoissonGWTree_clusterTree h m₀)
    hr0 hr1 hGe.inGelfandClass (t := hawkesXi r K) le_rfl
  have hncard_lt : ∫⁻ γ, ((clusterTree m₀ γ).ncard : ℝ≥0∞) ∂poissonClusterMeasure h < ⊤ := by
    have hle : ∀ γ : ClusterSample M, ((clusterTree m₀ γ).ncard : ℝ≥0∞) ≤
        ENNReal.ofReal (hawkesXi r K)⁻¹ *
          ENNReal.ofReal (Real.exp (hawkesXi r K * ((clusterTree m₀ γ).ncard : ℝ))) := fun γ ↦ by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.mpr hxi_pos.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : hawkesXi r K * ((clusterTree m₀ γ).ncard : ℝ) ≤
          Real.exp (hawkesXi r K * ((clusterTree m₀ γ).ncard : ℝ)) := by
        linarith [Real.add_one_le_exp (hawkesXi r K * ((clusterTree m₀ γ).ncard : ℝ))]
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hxi_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hxi_pos.ne', one_mul] at h2
    calc
      ∫⁻ γ, ((clusterTree m₀ γ).ncard : ℝ≥0∞) ∂poissonClusterMeasure h
          ≤ ENNReal.ofReal (hawkesXi r K)⁻¹ *
              ∫⁻ γ, ENNReal.ofReal (Real.exp (hawkesXi r K * ((clusterTree m₀ γ).ncard : ℝ)))
                ∂poissonClusterMeasure h :=
            (lintegral_mono hle).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by
            have hfin := hexp_int.hasFiniteIntegral
            rw [hasFiniteIntegral_iff_eNorm] at hfin
            simpa only [Real.eNorm_eq_ofReal (Real.exp_pos _).le] using hfin)
  calc
    ∫⁻ t : ℝ, ENNReal.ofReal (clusterLaplaceDefect h φ m₀ t) ∂volume
        ≤ ∫⁻ t : ℝ, ∫⁻ γ, clusterMarkedFunctionalENN m₀ t φ γ ∂poissonClusterMeasure h ∂volume :=
          lintegral_mono hpt
    _ = ∫⁻ γ, ∫⁻ t : ℝ, clusterMarkedFunctionalENN m₀ t φ γ ∂volume ∂poissonClusterMeasure h :=
          lintegral_lintegral_swap
            (measurable_clusterMarkedFunctionalENN_uncurry m₀ hφ_m).aemeasurable
    _ ≤ C * ∫⁻ γ, ((clusterTree m₀ γ).ncard : ℝ≥0∞) ∂poissonClusterMeasure h :=
          (lintegral_mono_ae hinner).trans_eq (lintegral_const_mul' C _ hC_lt.ne)
    _ < ⊤ := ENNReal.mul_lt_top hC_lt hncard_lt

end DefectIntegrability

end Papers.arxiv_2505_15253
