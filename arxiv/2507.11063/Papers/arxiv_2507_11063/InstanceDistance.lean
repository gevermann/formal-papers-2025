module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gwen Maudet, Grégoire Danoy, "A Distance
   Metric for Mixed Integer Programming Instances", arXiv:2507.11063 (v1),
   https://arxiv.org/abs/2507.11063v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11063.PairAndConstraintDistance

/-!
# Distance Between Normalized MILP Instances (Theorem 3)

This module formalizes the instance-level distance $d_{\mathbf{P}}$ introduced in Section 3.4 of
Gwen Maudet and Grégoire Danoy, *A Distance Metric for Mixed Integer Programming Instances*
(`arXiv:2507.11063v1`, Eq. (5), Eq. (5.1), Theorem 3):
$$d_{\mathbf{P}}(\mathbf{P}_s, \mathbf{P}_t) =
  \min_{f} \sum_{i_s \in \mathbb{M}(\mathbf{P}_s)} \sum_{i_t \in \mathbb{M}(\mathbf{P}_t)}
    d_c(c_{i_s}(\mathbf{P}_s), c_{i_t}(\mathbf{P}_t)) \cdot f(i_s, i_t)
  + \zeta d_c(c_0(\mathbf{P}_s), c_0(\mathbf{P}_t)).$$

We prove the exact equivalence between the linear-program infimum in Eq. (5)
and `OptimalTransport.FiniteProbMeasure.wassersteinDist` over `MetricNormConstraint`, establish
attainment of the optimal instance transport plan ($\min$), construct the `MetricSpace` instance
realizing Theorem 3, prove scale-invariance under constraint replication, and verify strict
positivity on two concrete mixed-integer optimization instances.

## Main declarations

- `Papers.arxiv_2507_11063.IsInstanceTransportPlan`,
  `Papers.arxiv_2507_11063.instanceTransportCost`,
  `Papers.arxiv_2507_11063.instanceDist`: instance transport polytope
  Eq. (5.1) and instance distance $d_{\mathbf{P}}$
  (Eq. (5)).
- `Papers.arxiv_2507_11063.instanceDist_eq_wassersteinDist_add`,
  `Papers.arxiv_2507_11063.exists_optimal_instanceTransportPlan`: exact identification with
  finite $1$-Wasserstein distance and attainment of the minimum.
- `Papers.arxiv_2507_11063.MetricNormMILPInstance`,
  `Papers.arxiv_2507_11063.MetricNormMILPInstance.instMetricSpace`: `MetricSpace` structure on
  normalized MILP instances (Eq. (2)) for $\alpha, \beta, \gamma, \zeta > 0$
  (Theorem 3).
- `Papers.arxiv_2507_11063.instanceDist_replicateConstraints_eq_zero`: zero distance under
  uniform constraint replication.
- `Papers.arxiv_2507_11063.knapsackExample`, `Papers.arxiv_2507_11063.continuousBoundExample`,
  `Papers.arxiv_2507_11063.instanceDist_knapsack_continuousBound_pos`: concrete non-degenerate
  MILP instances with nonempty feasible sets and strictly positive instance distance.

## Source correspondence

- `main.tex` (`arXiv:2507.11063v1`):
  - Section 3.4, *Distance Between Instances* (Eq. (5),
    Eq. (5.1), Theorem 3, lines 345–375): `IsInstanceTransportPlan`,
    `instanceTransportCost`, `instanceDist`, `instanceDist_eq_wassersteinDist_add`,
    `exists_optimal_instanceTransportPlan`, `MetricNormMILPInstance`,
    `MetricNormMILPInstance.instMetricSpace`, `instanceDist_replicateConstraints_eq_zero`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2507_11063

/-! ### 1. Instance Transport Polytope and Instance Distance (Eq. (5)) -/

/-- Feasibility predicate Eq. (5.1) for a constraint-proportion transfer
table `f : NormConstraint → NormConstraint → ℝ` supported on
`P₁.constraintDist.support ×ˢ P₂.constraintDist.support`. -/
def IsInstanceTransportPlan (P₁ P₂ : NormMILPInstance)
    (f : NormConstraint → NormConstraint → ℝ) : Prop :=
  (∀ c₁ c₂, 0 ≤ f c₁ c₂) ∧
  (∀ c₁ c₂, c₁ ∉ P₁.constraintDist.support ∨ c₂ ∉ P₂.constraintDist.support → f c₁ c₂ = 0) ∧
  (∀ c₁ ∈ P₁.constraintDist.support,
    ∑ c₂ ∈ P₂.constraintDist.support, f c₁ c₂ = P₁.constraintDist.toFun c₁) ∧
  (∀ c₂ ∈ P₂.constraintDist.support,
    ∑ c₁ ∈ P₁.constraintDist.support, f c₁ c₂ = P₂.constraintDist.toFun c₂)

/-- Definitional equation for `IsInstanceTransportPlan`. -/
theorem isInstanceTransportPlan_def (P₁ P₂ : NormMILPInstance)
    (f : NormConstraint → NormConstraint → ℝ) :
    IsInstanceTransportPlan P₁ P₂ f =
      ((∀ c₁ c₂, 0 ≤ f c₁ c₂) ∧
       (∀ c₁ c₂, c₁ ∉ P₁.constraintDist.support ∨ c₂ ∉ P₂.constraintDist.support → f c₁ c₂ = 0) ∧
       (∀ c₁ ∈ P₁.constraintDist.support,
         ∑ c₂ ∈ P₂.constraintDist.support, f c₁ c₂ = P₁.constraintDist.toFun c₁) ∧
       (∀ c₂ ∈ P₂.constraintDist.support,
         ∑ c₁ ∈ P₁.constraintDist.support, f c₁ c₂ = P₂.constraintDist.toFun c₂)) := by
  unfold IsInstanceTransportPlan
  exact (rfl : ((∀ c₁ c₂, 0 ≤ f c₁ c₂) ∧
    (∀ c₁ c₂, c₁ ∉ P₁.constraintDist.support ∨ c₂ ∉ P₂.constraintDist.support → f c₁ c₂ = 0) ∧
    (∀ c₁ ∈ P₁.constraintDist.support,
      ∑ c₂ ∈ P₂.constraintDist.support, f c₁ c₂ = P₁.constraintDist.toFun c₁) ∧
    (∀ c₂ ∈ P₂.constraintDist.support,
      ∑ c₁ ∈ P₁.constraintDist.support, f c₁ c₂ = P₂.constraintDist.toFun c₂)) = _)

/-- Total constraint-mismatch transfer cost $\sum_{i_s \in \mathbb{M}(\mathbf{P}_s)}
\sum_{i_t \in \mathbb{M}(\mathbf{P}_t)} d_c(c_{i_s}(\mathbf{P}_s), c_{i_t}(\mathbf{P}_t))
f(i_s, i_t)$ of an instance transport table `f`. -/
noncomputable def instanceTransportCost (α β γ : ℝ) (P₁ P₂ : NormMILPInstance)
    (f : NormConstraint → NormConstraint → ℝ) : ℝ :=
  ∑ c₁ ∈ P₁.constraintDist.support, ∑ c₂ ∈ P₂.constraintDist.support,
    constraintDist α β γ c₁ c₂ * f c₁ c₂

/-- Definitional equation for `instanceTransportCost`. -/
theorem instanceTransportCost_def (α β γ : ℝ) (P₁ P₂ : NormMILPInstance)
    (f : NormConstraint → NormConstraint → ℝ) :
    instanceTransportCost α β γ P₁ P₂ f =
      ∑ c₁ ∈ P₁.constraintDist.support, ∑ c₂ ∈ P₂.constraintDist.support,
        constraintDist α β γ c₁ c₂ * f c₁ c₂ := by
  unfold instanceTransportCost
  exact (rfl : (∑ c₁ ∈ P₁.constraintDist.support, ∑ c₂ ∈ P₂.constraintDist.support,
    constraintDist α β γ c₁ c₂ * f c₁ c₂) = _)

/-- Exact distance $d_{\mathbf{P}}(\mathbf{P}_s, \mathbf{P}_t)$ between two normalized MILP
instances (Eq. (5)), defined as the infimal constraint transport cost over
Eq. (5.1) plus $\zeta d_c(c_0(\mathbf{P}_s), c_0(\mathbf{P}_t))$. -/
noncomputable def instanceDist (α β γ ζ : ℝ) (P₁ P₂ : NormMILPInstance) : ℝ :=
  sInf {r : ℝ | ∃ f, IsInstanceTransportPlan P₁ P₂ f ∧ instanceTransportCost α β γ P₁ P₂ f = r} +
    ζ * constraintDist α β γ P₁.objNormConstraint P₂.objNormConstraint

/-- Definitional equation for `instanceDist`. -/
theorem instanceDist_def (α β γ ζ : ℝ) (P₁ P₂ : NormMILPInstance) :
    instanceDist α β γ ζ P₁ P₂ =
      sInf {r : ℝ | ∃ f, IsInstanceTransportPlan P₁ P₂ f ∧
        instanceTransportCost α β γ P₁ P₂ f = r} +
        ζ * constraintDist α β γ P₁.objNormConstraint P₂.objNormConstraint := by
  unfold instanceDist; rfl

/-- Pushforward of a `FiniteProbMeasure NormConstraint` to `MetricNormConstraint α β γ hα hβ hγ`. -/
noncomputable def toMetricConstraintDist (α β γ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (μ : OptimalTransport.FiniteProbMeasure NormConstraint) :
    OptimalTransport.FiniteProbMeasure (MetricNormConstraint α β γ hα hβ hγ) :=
  μ.map MetricNormConstraint.mk

/-- Pointwise evaluation of `toMetricConstraintDist`. -/
@[simp]
theorem toMetricConstraintDist_apply (α β γ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (μ : OptimalTransport.FiniteProbMeasure NormConstraint)
    (x : MetricNormConstraint α β γ hα hβ hγ) :
    (toMetricConstraintDist α β γ hα hβ hγ μ).toFun x = μ.toFun x.val := by
  classical
  unfold toMetricConstraintDist
  rw [OptimalTransport.FiniteProbMeasure.map_toFun, Finsupp.mapDomain, Finsupp.sum_apply]
  simp [Finsupp.single_apply, MetricNormConstraint.ext_iff, eq_comm]

private noncomputable def instPlanToFinsupp (α β γ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (P₁ P₂ : NormMILPInstance) (f : NormConstraint → NormConstraint → ℝ) :
    MetricNormConstraint α β γ hα hβ hγ × MetricNormConstraint α β γ hα hβ hγ →₀ ℝ :=
  ∑ c₁ ∈ P₁.constraintDist.support, ∑ c₂ ∈ P₂.constraintDist.support,
    Finsupp.single (⟨c₁⟩, ⟨c₂⟩) (f c₁ c₂)

private theorem instPlanToFinsupp_apply (α β γ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (P₁ P₂ : NormMILPInstance) (f : NormConstraint → NormConstraint → ℝ)
    (hf_supp : ∀ c₁ c₂,
      c₁ ∉ P₁.constraintDist.support ∨ c₂ ∉ P₂.constraintDist.support → f c₁ c₂ = 0)
    (x y : MetricNormConstraint α β γ hα hβ hγ) :
    instPlanToFinsupp α β γ hα hβ hγ P₁ P₂ f (x, y) = f x.val y.val := by
  classical
  unfold instPlanToFinsupp
  rw [Finsupp.finsetSum_apply]
  by_cases hx : x.val ∈ P₁.constraintDist.support
  · rw [Finset.sum_eq_single x.val]
    · rw [Finsupp.finsetSum_apply]
      by_cases hy : y.val ∈ P₂.constraintDist.support
      · rw [Finset.sum_eq_single y.val]
        · simp
        · intro c₂ _ hc₂
          have hne : ((⟨x.val⟩, ⟨c₂⟩) :
              MetricNormConstraint α β γ hα hβ hγ ×
                MetricNormConstraint α β γ hα hβ hγ) ≠ (x, y) := by
            intro h
            exact hc₂ (congrArg (fun z ↦ z.2.val) h)
          simp [hne]
        · intro hns
          exact absurd hy hns
      · rw [hf_supp x.val y.val (Or.inr hy)]
        refine Finset.sum_eq_zero fun c₂ hc₂ ↦ ?_
        have hne : ((⟨x.val⟩, ⟨c₂⟩) :
            MetricNormConstraint α β γ hα hβ hγ ×
              MetricNormConstraint α β γ hα hβ hγ) ≠ (x, y) := by
          intro h
          exact hy ((congrArg (fun z ↦ z.2.val) h) ▸ hc₂)
        simp [hne]
    · intro c₁ _ hc₁
      rw [Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun c₂ _ ↦ ?_
      have hne : ((⟨c₁⟩, ⟨c₂⟩) :
          MetricNormConstraint α β γ hα hβ hγ ×
            MetricNormConstraint α β γ hα hβ hγ) ≠ (x, y) := by
        intro h
        exact hc₁ (congrArg (fun z ↦ z.1.val) h)
      simp [hne]
    · intro hns
      exact absurd hx hns
  · rw [hf_supp x.val y.val (Or.inl hx)]
    refine Finset.sum_eq_zero fun c₁ hc₁ ↦ ?_
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun c₂ _ ↦ ?_
    have hne : ((⟨c₁⟩, ⟨c₂⟩) :
        MetricNormConstraint α β γ hα hβ hγ ×
          MetricNormConstraint α β γ hα hβ hγ) ≠ (x, y) := by
      intro h
      exact hx ((congrArg (fun z ↦ z.1.val) h) ▸ hc₁)
    simp [hne]

private theorem isInstanceTransportPlan_iff_isCoupling (α β γ : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (P₁ P₂ : NormMILPInstance) (f : NormConstraint → NormConstraint → ℝ) :
    IsInstanceTransportPlan P₁ P₂ f ↔
      (∀ c₁ c₂,
        c₁ ∉ P₁.constraintDist.support ∨ c₂ ∉ P₂.constraintDist.support → f c₁ c₂ = 0) ∧
      OptimalTransport.FiniteProbMeasure.IsCoupling
        (toMetricConstraintDist α β γ hα hβ hγ P₁.constraintDist)
        (toMetricConstraintDist α β γ hα hβ hγ P₂.constraintDist)
        (instPlanToFinsupp α β γ hα hβ hγ P₁ P₂ f) := by
  classical
  have hcollapse1 (a : MetricNormConstraint α β γ hα hβ hγ) (w : NormConstraint → ℝ) :
      ∑ c₂ ∈ P₂.constraintDist.support, Finsupp.single a (w c₂) =
        Finsupp.single a (∑ c₂ ∈ P₂.constraintDist.support, w c₂) :=
    (map_sum (Finsupp.singleAddHom a) w P₂.constraintDist.support).symm
  have hcollapse2 (a : MetricNormConstraint α β γ hα hβ hγ) (w : NormConstraint → ℝ) :
      ∑ c₁ ∈ P₁.constraintDist.support, Finsupp.single a (w c₁) =
        Finsupp.single a (∑ c₁ ∈ P₁.constraintDist.support, w c₁) :=
    (map_sum (Finsupp.singleAddHom a) w P₁.constraintDist.support).symm
  have hfst : (instPlanToFinsupp α β γ hα hβ hγ P₁ P₂ f).mapDomain Prod.fst =
      ∑ c₁ ∈ P₁.constraintDist.support,
        Finsupp.single ⟨c₁⟩ (∑ c₂ ∈ P₂.constraintDist.support, f c₁ c₂) := by
    simp only [instPlanToFinsupp, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single, hcollapse1]
  have hsnd : (instPlanToFinsupp α β γ hα hβ hγ P₁ P₂ f).mapDomain Prod.snd =
      ∑ c₂ ∈ P₂.constraintDist.support,
        Finsupp.single ⟨c₂⟩ (∑ c₁ ∈ P₁.constraintDist.support, f c₁ c₂) := by
    simp only [instPlanToFinsupp, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]
    rw [Finset.sum_comm]
    simp_rw [hcollapse2]
  rw [isInstanceTransportPlan_def, OptimalTransport.FiniteProbMeasure.isCoupling_iff]
  constructor
  · rintro ⟨hnonneg, hsupp, hrow, hcol⟩
    refine ⟨hsupp, fun ⟨x, y⟩ ↦ ?_, ?_, ?_⟩
    · rw [instPlanToFinsupp_apply α β γ hα hβ hγ P₁ P₂ f hsupp]
      exact hnonneg x.val y.val
    · ext x
      rw [hfst, Finsupp.finsetSum_apply, toMetricConstraintDist_apply]
      by_cases hx : x.val ∈ P₁.constraintDist.support
      · rw [Finset.sum_eq_single x.val]
        · simp [hrow x.val hx]
        · intro c₁ _ hc₁
          have hne : (⟨c₁⟩ : MetricNormConstraint α β γ hα hβ hγ) ≠ x :=
            fun h ↦ hc₁ (congrArg MetricNormConstraint.val h)
          simp [hne]
        · intro hns
          exact absurd hx hns
      · rw [Finsupp.notMem_support_iff.1 hx]
        refine Finset.sum_eq_zero fun c₁ hc₁ ↦ ?_
        have hne : (⟨c₁⟩ : MetricNormConstraint α β γ hα hβ hγ) ≠ x :=
          fun h ↦ hx ((congrArg MetricNormConstraint.val h) ▸ hc₁)
        simp [hne]
    · ext y
      rw [hsnd, Finsupp.finsetSum_apply, toMetricConstraintDist_apply]
      by_cases hy : y.val ∈ P₂.constraintDist.support
      · rw [Finset.sum_eq_single y.val]
        · simp [hcol y.val hy]
        · intro c₂ _ hc₂
          have hne : (⟨c₂⟩ : MetricNormConstraint α β γ hα hβ hγ) ≠ y :=
            fun h ↦ hc₂ (congrArg MetricNormConstraint.val h)
          simp [hne]
        · intro hns
          exact absurd hy hns
      · rw [Finsupp.notMem_support_iff.1 hy]
        refine Finset.sum_eq_zero fun c₂ hc₂ ↦ ?_
        have hne : (⟨c₂⟩ : MetricNormConstraint α β γ hα hβ hγ) ≠ y :=
          fun h ↦ hy ((congrArg MetricNormConstraint.val h) ▸ hc₂)
        simp [hne]
  · rintro ⟨hsupp, hnonneg, hrow, hcol⟩
    refine ⟨fun c₁ c₂ ↦ ?_, hsupp, fun c₁ hc₁ ↦ ?_, fun c₂ hc₂ ↦ ?_⟩
    · have h := hnonneg (⟨c₁⟩, ⟨c₂⟩)
      rwa [instPlanToFinsupp_apply α β γ hα hβ hγ P₁ P₂ f hsupp] at h
    · have h := congrArg (fun g ↦ g ⟨c₁⟩) hrow
      rw [hfst, Finsupp.finsetSum_apply, toMetricConstraintDist_apply,
        Finset.sum_eq_single c₁] at h
      · simpa using h
      · intro q _ hq
        have hne : (⟨q⟩ : MetricNormConstraint α β γ hα hβ hγ) ≠ ⟨c₁⟩ :=
          fun heq ↦ hq (congrArg MetricNormConstraint.val heq)
        simp [hne]
      · intro hn
        exact absurd hc₁ hn
    · have h := congrArg (fun g ↦ g ⟨c₂⟩) hcol
      rw [hsnd, Finsupp.finsetSum_apply, toMetricConstraintDist_apply,
        Finset.sum_eq_single c₂] at h
      · simpa using h
      · intro q _ hq
        have hne : (⟨q⟩ : MetricNormConstraint α β γ hα hβ hγ) ≠ ⟨c₂⟩ :=
          fun heq ↦ hq (congrArg MetricNormConstraint.val heq)
        simp [hne]
      · intro hn
        exact absurd hc₂ hn

private theorem instanceTransportCost_eq_planSum (α β γ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (P₁ P₂ : NormMILPInstance) (f : NormConstraint → NormConstraint → ℝ) :
    instanceTransportCost α β γ P₁ P₂ f =
      (instPlanToFinsupp α β γ hα hβ hγ P₁ P₂ f).sum (fun p w ↦ w * dist p.1 p.2) := by
  classical
  let h : MetricNormConstraint α β γ hα hβ hγ × MetricNormConstraint α β γ hα hβ hγ → ℝ → ℝ :=
    fun p w ↦ w * dist p.1 p.2
  change instanceTransportCost α β γ P₁ P₂ f =
    (instPlanToFinsupp α β γ hα hβ hγ P₁ P₂ f).sum h
  unfold instPlanToFinsupp instanceTransportCost
  rw [← Finsupp.sum_finsetSum_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
  rw [← Finsupp.sum_finsetSum_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
  rw [Finsupp.sum_single_index (zero_mul _)]
  simp only [h, MetricNormConstraint.dist_eq, mul_comm]

/-- Equivalence between the linear-programming instance distance (Eq. (5))
and the canonical finite-support $1$-Wasserstein / Earth mover's distance
`OptimalTransport.FiniteProbMeasure.wassersteinDist` on `MetricNormConstraint` plus the
objective-function distance term. -/
theorem instanceDist_eq_wassersteinDist_add (α β γ ζ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (P₁ P₂ : NormMILPInstance) :
    instanceDist α β γ ζ P₁ P₂ =
      OptimalTransport.FiniteProbMeasure.wassersteinDist
        (toMetricConstraintDist α β γ hα hβ hγ P₁.constraintDist)
        (toMetricConstraintDist α β γ hα hβ hγ P₂.constraintDist) +
      ζ * constraintDist α β γ P₁.objNormConstraint P₂.objNormConstraint := by
  classical
  rw [instanceDist_def, OptimalTransport.FiniteProbMeasure.wassersteinDist_def]
  congr 1
  have hset :
      {r : ℝ | ∃ f, IsInstanceTransportPlan P₁ P₂ f ∧ instanceTransportCost α β γ P₁ P₂ f = r} =
      {r : ℝ | ∃ π, OptimalTransport.FiniteProbMeasure.IsCoupling
        (toMetricConstraintDist α β γ hα hβ hγ P₁.constraintDist)
        (toMetricConstraintDist α β γ hα hβ hγ P₂.constraintDist) π ∧
        π.sum (fun p w ↦ w * dist p.1 p.2) = r} := by
    ext r
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨instPlanToFinsupp α β γ hα hβ hγ P₁ P₂ f,
        ((isInstanceTransportPlan_iff_isCoupling α β γ hα hβ hγ P₁ P₂ f).1 hf).2,
        (instanceTransportCost_eq_planSum α β γ hα hβ hγ P₁ P₂ f).symm⟩
    · rintro ⟨π, hπ, rfl⟩
      let f : NormConstraint → NormConstraint → ℝ := fun c₁ c₂ ↦
        if c₁ ∈ P₁.constraintDist.support ∧ c₂ ∈ P₂.constraintDist.support then
          π (⟨c₁⟩, ⟨c₂⟩)
        else 0
      have hf_supp : ∀ c₁ c₂,
          c₁ ∉ P₁.constraintDist.support ∨ c₂ ∉ P₂.constraintDist.support → f c₁ c₂ = 0 := by
        intro c₁ c₂ hc
        dsimp only [f]
        rw [ite_eq_right]
        intro hmem
        rcases hc with hc₁ | hc₂
        · exact absurd hmem.1 hc₁
        · exact absurd hmem.2 hc₂
      have hπ_eq : instPlanToFinsupp α β γ hα hβ hγ P₁ P₂ f = π := by
        ext ⟨x, y⟩
        rw [instPlanToFinsupp_apply α β γ hα hβ hγ P₁ P₂ f hf_supp]
        dsimp only [f]
        by_cases hx : x.val ∈ P₁.constraintDist.support
        · by_cases hy : y.val ∈ P₂.constraintDist.support
          · simp [hx, hy]
          · have hy' : y ∉ (toMetricConstraintDist α β γ hα hβ hγ P₂.constraintDist).support := by
              rw [OptimalTransport.FiniteProbMeasure.mem_support_iff,
                toMetricConstraintDist_apply]
              simp [Finsupp.notMem_support_iff.1 hy]
            have hcol := congrArg (fun g ↦ g y) hπ.2.2
            rw [Finsupp.notMem_support_iff.1 hy', Finsupp.mapDomain, Finsupp.sum_apply] at hcol
            have hzero : π (x, y) = 0 := by
              by_contra hne
              have hmem : (x, y) ∈ π.support := Finsupp.mem_support_iff.2 hne
              have hle : π (x, y) ≤ π.sum (fun p w ↦ (Finsupp.single p.2 w) y) := by
                rw [Finsupp.sum, ← Finsupp.single_eq_same (a := y) (b := π (x, y))]
                refine Finset.single_le_sum (f := fun p ↦ (Finsupp.single p.2 (π p)) y)
                  (fun p _ ↦ ?_) hmem
                rw [Finsupp.single_apply]
                split_ifs
                · exact hπ.1 p
                · exact le_rfl
              rw [hcol] at hle
              exact absurd (le_antisymm hle (hπ.1 (x, y))) hne
            simp [hy, hzero]
        · have hx' : x ∉ (toMetricConstraintDist α β γ hα hβ hγ P₁.constraintDist).support := by
            rw [OptimalTransport.FiniteProbMeasure.mem_support_iff, toMetricConstraintDist_apply]
            simp [Finsupp.notMem_support_iff.1 hx]
          have hrow := congrArg (fun g ↦ g x) hπ.2.1
          rw [Finsupp.notMem_support_iff.1 hx', Finsupp.mapDomain, Finsupp.sum_apply] at hrow
          have hzero : π (x, y) = 0 := by
            by_contra hne
            have hmem : (x, y) ∈ π.support := Finsupp.mem_support_iff.2 hne
            have hle : π (x, y) ≤ π.sum (fun p w ↦ (Finsupp.single p.1 w) x) := by
              rw [Finsupp.sum, ← Finsupp.single_eq_same (a := x) (b := π (x, y))]
              refine Finset.single_le_sum (f := fun p ↦ (Finsupp.single p.1 (π p)) x)
                (fun p _ ↦ ?_) hmem
              rw [Finsupp.single_apply]
              split_ifs
              · exact hπ.1 p
              · exact le_rfl
            rw [hrow] at hle
            exact absurd (le_antisymm hle (hπ.1 (x, y))) hne
          simp [hx, hzero]
      refine ⟨f, ?_, ?_⟩
      · rw [isInstanceTransportPlan_iff_isCoupling α β γ hα hβ hγ P₁ P₂ f, hπ_eq]
        exact ⟨hf_supp, hπ⟩
      · rw [instanceTransportCost_eq_planSum α β γ hα hβ hγ P₁ P₂ f, hπ_eq]
  rw [hset]

/-- Attainment of the minimum in Eq. (5): for every pair of normalized MILP
instances `P₁, P₂`, there exists an optimal feasible constraint-transport plan `f` achieving
`instanceDist α β γ ζ P₁ P₂`. -/
theorem exists_optimal_instanceTransportPlan (α β γ ζ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (P₁ P₂ : NormMILPInstance) :
    ∃ f, IsInstanceTransportPlan P₁ P₂ f ∧
      instanceTransportCost α β γ P₁ P₂ f +
        ζ * constraintDist α β γ P₁.objNormConstraint P₂.objNormConstraint =
          instanceDist α β γ ζ P₁ P₂ := by
  classical
  let M₁ := P₁.constraintDist.support
  let M₂ := P₂.constraintDist.support
  let embed : (M₁ × M₂ → ℝ) → (NormConstraint → NormConstraint → ℝ) := fun g c₁ c₂ ↦
    if h : c₁ ∈ M₁ ∧ c₂ ∈ M₂ then g (⟨c₁, h.1⟩, ⟨c₂, h.2⟩) else 0
  let S : Set (M₁ × M₂ → ℝ) :=
    {g | (∀ p, 0 ≤ g p) ∧
      (∀ i : M₁, ∑ j : M₂, g (i, j) = P₁.constraintDist.toFun i.1) ∧
      (∀ j : M₂, ∑ i : M₁, g (i, j) = P₂.constraintDist.toFun j.1)}
  have hS_ne : S.Nonempty := by
    refine ⟨fun p ↦ P₁.constraintDist.toFun p.1.1 * P₂.constraintDist.toFun p.2.1, ?_, ?_, ?_⟩
    · intro p
      exact mul_nonneg (P₁.constraintDist.nonneg p.1.1) (P₂.constraintDist.nonneg p.2.1)
    · intro i
      dsimp only
      rw [← Finset.mul_sum, Finset.sum_coe_sort M₂ (fun c ↦ P₂.constraintDist.toFun c),
        P₂.constraintDist.sum_support_eq_one, mul_one]
    · intro j
      dsimp only
      rw [← Finset.sum_mul, Finset.sum_coe_sort M₁ (fun c ↦ P₁.constraintDist.toFun c),
        P₁.constraintDist.sum_support_eq_one, one_mul]
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {g : M₁ × M₂ → ℝ | ∀ p, 0 ≤ g p} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun p ↦ isClosed_le continuous_const (by fun_prop)
    have h2 : IsClosed {g : M₁ × M₂ → ℝ |
        ∀ i : M₁, ∑ j : M₂, g (i, j) = P₁.constraintDist.toFun i.1} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_eq (by fun_prop) continuous_const
    have h3 : IsClosed {g : M₁ × M₂ → ℝ |
        ∀ j : M₂, ∑ i : M₁, g (i, j) = P₂.constraintDist.toFun j.1} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun j ↦ isClosed_eq (by fun_prop) continuous_const
    exact h1.inter (h2.inter h3)
  have hS_sub : S ⊆ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 := by
    rintro g ⟨hnonneg, hrow, _⟩ ⟨i, j⟩ _
    refine ⟨hnonneg (i, j), ?_⟩
    have hle_row : g (i, j) ≤ ∑ j' : M₂, g (i, j') :=
      Finset.single_le_sum (fun j' _ ↦ hnonneg (i, j')) (Finset.mem_univ j)
    rw [hrow i] at hle_row
    have hle_one : P₁.constraintDist.toFun i.1 ≤ 1 := by
      rw [← P₁.constraintDist.sum_support_eq_one]
      exact Finset.single_le_sum (fun c _ ↦ P₁.constraintDist.nonneg c) i.2
    exact hle_row.trans hle_one
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hS_closed hS_sub
  let obj : (M₁ × M₂ → ℝ) → ℝ := fun g ↦
    ∑ i : M₁, ∑ j : M₂, constraintDist α β γ i.1 j.1 * g (i, j)
  have hcont : Continuous obj := by
    unfold obj
    fun_prop
  obtain ⟨g₀, hg₀, hmin⟩ := hS_compact.exists_isMinOn hS_ne hcont.continuousOn
  have hembed_plan : ∀ g ∈ S, IsInstanceTransportPlan P₁ P₂ (embed g) := by
    rintro g ⟨hnonneg, hrow, hcol⟩
    refine ⟨fun c₁ c₂ ↦ ?_, fun c₁ c₂ hc ↦ ?_, fun c₁ hc₁ ↦ ?_, fun c₂ hc₂ ↦ ?_⟩
    · dsimp only [embed]
      split_ifs
      · exact hnonneg _
      · exact le_rfl
    · dsimp only [embed]
      refine dite_eq_right fun ⟨hc₁, hc₂⟩ ↦ ?_
      rcases hc with h1 | h2
      · exact absurd hc₁ h1
      · exact absurd hc₂ h2
    · have hsum : ∑ c₂ ∈ M₂, embed g c₁ c₂ = ∑ j : M₂, g (⟨c₁, hc₁⟩, j) := by
        rw [← Finset.sum_coe_sort M₂ (fun c₂ ↦ embed g c₁ c₂)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [embed]
        exact dite_eq_left ⟨hc₁, j.2⟩
      rw [hsum]
      exact hrow ⟨c₁, hc₁⟩
    · have hsum : ∑ c₁ ∈ M₁, embed g c₁ c₂ = ∑ i : M₁, g (i, ⟨c₂, hc₂⟩) := by
        rw [← Finset.sum_coe_sort M₁ (fun c₁ ↦ embed g c₁ c₂)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [embed]
        exact dite_eq_left ⟨i.2, hc₂⟩
      rw [hsum]
      exact hcol ⟨c₂, hc₂⟩
  have hembed_cost : ∀ g, instanceTransportCost α β γ P₁ P₂ (embed g) = obj g := by
    intro g
    unfold instanceTransportCost obj
    rw [← Finset.sum_coe_sort M₁]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_coe_sort M₂]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [embed]
    rw [dite_eq_left ⟨i.2, j.2⟩]
  refine ⟨embed g₀, hembed_plan g₀ hg₀, ?_⟩
  rw [instanceDist_def]
  congr 1
  refine le_antisymm ?_ ?_
  · refine le_csInf ?_ ?_
    · exact ⟨instanceTransportCost α β γ P₁ P₂ (embed g₀), embed g₀, hembed_plan g₀ hg₀, rfl⟩
    · rintro r ⟨f, hf, rfl⟩
      let g : M₁ × M₂ → ℝ := fun p ↦ f p.1.1 p.2.1
      have hg : g ∈ S := by
        refine ⟨fun p ↦ hf.1 p.1.1 p.2.1, fun i ↦ ?_, fun j ↦ ?_⟩
        · rw [Finset.sum_coe_sort M₂ (fun c₂ ↦ f i.1 c₂)]
          exact hf.2.2.1 i.1 i.2
        · rw [Finset.sum_coe_sort M₁ (fun c₁ ↦ f c₁ j.1)]
          exact hf.2.2.2 j.1 j.2
      have hcost_f : instanceTransportCost α β γ P₁ P₂ f = obj g := by
        unfold instanceTransportCost obj g
        rw [← Finset.sum_coe_sort M₁]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_coe_sort M₂]
      rw [hembed_cost, hcost_f]
      exact hmin hg
  · refine csInf_le ?_ ⟨embed g₀, hembed_plan g₀ hg₀, rfl⟩
    refine ⟨0, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    exact Finset.sum_nonneg fun c₁ _ ↦ Finset.sum_nonneg fun c₂ _ ↦
      mul_nonneg (constraintDist_nonneg hα hβ hγ.le c₁ c₂) (hf.1 c₁ c₂)

/-! ### 2. Metric Properties of `instanceDist` (Theorem 3) -/

/-- `instanceDist α β γ ζ P P = 0` for `0 < α`, `0 < β`, and `0 < γ`. -/
@[simp]
theorem instanceDist_self {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (ζ : ℝ)
    (P : NormMILPInstance) :
    instanceDist α β γ ζ P P = 0 := by
  rw [instanceDist_eq_wassersteinDist_add α β γ ζ hα hβ hγ P P,
    ← OptimalTransport.FiniteProbMeasure.dist_def]
  simp [hα, hβ]

/-- `instanceDist` is symmetric for `0 < α`, `0 < β`, and `0 < γ`. -/
theorem instanceDist_comm {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (ζ : ℝ)
    (P₁ P₂ : NormMILPInstance) :
    instanceDist α β γ ζ P₁ P₂ = instanceDist α β γ ζ P₂ P₁ := by
  rw [instanceDist_eq_wassersteinDist_add α β γ ζ hα hβ hγ,
    instanceDist_eq_wassersteinDist_add α β γ ζ hα hβ hγ,
    ← OptimalTransport.FiniteProbMeasure.dist_def,
    ← OptimalTransport.FiniteProbMeasure.dist_def,
    dist_comm, constraintDist_comm hα hβ]

/-- `instanceDist` is nonnegative for `0 < α`, `0 < β`, `0 < γ`, and `0 ≤ ζ`. -/
theorem instanceDist_nonneg {α β γ ζ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hζ : 0 ≤ ζ)
    (P₁ P₂ : NormMILPInstance) :
    0 ≤ instanceDist α β γ ζ P₁ P₂ := by
  rw [instanceDist_eq_wassersteinDist_add α β γ ζ hα hβ hγ,
    ← OptimalTransport.FiniteProbMeasure.dist_def]
  exact add_nonneg dist_nonneg
    (mul_nonneg hζ (constraintDist_nonneg hα hβ hγ.le _ _))

/-- `instanceDist` satisfies the triangle inequality for `0 < α`, `0 < β`, `0 < γ`, and `0 ≤ ζ`. -/
theorem instanceDist_triangle {α β γ ζ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hζ : 0 ≤ ζ)
    (P₁ P₂ P₃ : NormMILPInstance) :
    instanceDist α β γ ζ P₁ P₃ ≤ instanceDist α β γ ζ P₁ P₂ + instanceDist α β γ ζ P₂ P₃ := by
  rw [instanceDist_eq_wassersteinDist_add α β γ ζ hα hβ hγ,
    instanceDist_eq_wassersteinDist_add α β γ ζ hα hβ hγ,
    instanceDist_eq_wassersteinDist_add α β γ ζ hα hβ hγ,
    ← OptimalTransport.FiniteProbMeasure.dist_def,
    ← OptimalTransport.FiniteProbMeasure.dist_def,
    ← OptimalTransport.FiniteProbMeasure.dist_def]
  have h1 := dist_triangle
    (toMetricConstraintDist α β γ hα hβ hγ P₁.constraintDist)
    (toMetricConstraintDist α β γ hα hβ hγ P₂.constraintDist)
    (toMetricConstraintDist α β γ hα hβ hγ P₃.constraintDist)
  have h2 := mul_le_mul_of_nonneg_left
    (constraintDist_triangle hα hβ hγ.le
      P₁.objNormConstraint P₂.objNormConstraint P₃.objNormConstraint) hζ
  linarith

/-- For strictly positive parameters `0 < α`, `0 < β`, `0 < γ`, `0 < ζ`,
`instanceDist α β γ ζ P₁ P₂ = 0` if and only if `P₁ = P₂`. -/
theorem instanceDist_eq_zero_iff {α β γ ζ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hζ : 0 < ζ) (P₁ P₂ : NormMILPInstance) :
    instanceDist α β γ ζ P₁ P₂ = 0 ↔ P₁ = P₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ instanceDist_self hα hβ hγ ζ P₁⟩
  rw [instanceDist_eq_wassersteinDist_add α β γ ζ hα hβ hγ,
    ← OptimalTransport.FiniteProbMeasure.dist_def] at h
  have hw_nonneg : 0 ≤ dist (toMetricConstraintDist α β γ hα hβ hγ P₁.constraintDist)
      (toMetricConstraintDist α β γ hα hβ hγ P₂.constraintDist) := dist_nonneg
  have ho_nonneg : 0 ≤ ζ * constraintDist α β γ P₁.objNormConstraint P₂.objNormConstraint :=
    mul_nonneg hζ.le (constraintDist_nonneg hα hβ hγ.le _ _)
  have hw0 : dist (toMetricConstraintDist α β γ hα hβ hγ P₁.constraintDist)
      (toMetricConstraintDist α β γ hα hβ hγ P₂.constraintDist) = 0 := by linarith
  have ho0 : ζ * constraintDist α β γ P₁.objNormConstraint P₂.objNormConstraint = 0 := by
    linarith
  have hc_scaled := dist_eq_zero.1 hw0
  have hc : P₁.constraintDist = P₂.constraintDist := by
    ext c
    have hc_pt := congrArg (fun μ ↦ μ.toFun ⟨c⟩) hc_scaled
    simpa using hc_pt
  have hobj_c : P₁.objNormConstraint = P₂.objNormConstraint :=
    (constraintDist_eq_zero_iff hα hβ hγ _ _).1 ((mul_eq_zero.1 ho0).resolve_left hζ.ne')
  rw [NormMILPInstance.objNormConstraint_def, NormMILPInstance.objNormConstraint_def] at hobj_c
  have hobj : P₁.objDist = P₂.objDist := congrArg NormConstraint.pairDist hobj_c
  exact NormMILPInstance.ext hobj hc

/-- Carrier copy of `NormMILPInstance` equipped with the instance distance `instanceDist α β γ ζ`
for strictly positive parameters `0 < α`, `0 < β`, `0 < γ`, `0 < ζ` (Theorem 3). -/
@[ext]
structure MetricNormMILPInstance (α β γ ζ : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hζ : 0 < ζ) where
  /-- Underlying normalized MILP instance representation. -/
  val : NormMILPInstance

/-- Theorem 3: for `α > 0`, `β > 0`, `γ > 0`, and `ζ > 0`, `instanceDist α β γ ζ` defines a
metric space structure on normalized MILP instances (Eq. (2)). -/
noncomputable instance MetricNormMILPInstance.instMetricSpace (α β γ ζ : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hζ : 0 < ζ) :
    MetricSpace (MetricNormMILPInstance α β γ ζ hα hβ hγ hζ) where
  dist x y := instanceDist α β γ ζ x.val y.val
  dist_self x := instanceDist_self hα hβ hγ ζ x.val
  dist_comm x y := instanceDist_comm hα hβ hγ ζ x.val y.val
  dist_triangle x y z := instanceDist_triangle hα hβ hγ hζ.le x.val y.val z.val
  eq_of_dist_eq_zero h :=
    MetricNormMILPInstance.ext ((instanceDist_eq_zero_iff hα hβ hγ hζ _ _).1 h)

/-- Definitional distance formula on `MetricNormMILPInstance α β γ ζ hα hβ hγ hζ`. -/
theorem MetricNormMILPInstance.dist_eq (α β γ ζ : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hζ : 0 < ζ)
    (x y : MetricNormMILPInstance α β γ ζ hα hβ hγ hζ) :
    dist x y = instanceDist α β γ ζ x.val y.val :=
  rfl

/-- Scale invariance (Section 3.4(ii)): replicating every constraint of a MILP instance `P` `k`
times (`0 < k`) yields zero instance distance to `P`. -/
theorem instanceDist_replicateConstraints_eq_zero (P : MILPInstance) (k : ℕ) (hk : 0 < k)
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (ζ : ℝ) :
    instanceDist α β γ ζ (P.replicateConstraints k hk).normalize P.normalize = 0 := by
  rw [MILPInstance.normalize_replicateConstraints]
  exact instanceDist_self hα hβ hγ ζ P.normalize

/-! ### 3. Concrete Non-Degenerate MILP Instances and Strict Separation -/

/-- A concrete 1-variable binary knapsack MILP instance: minimize `-x₀` subject to `x₀ ≤ 1`,
`x₀ ∈ {0, 1}`. -/
def knapsackExample : MILPInstance where
  numVars := 1
  varClass := fun _ ↦ .binary
  objective :=
    { support := {0}
      support_nonempty := Finset.singleton_nonempty 0
      weight := fun _ ↦ -1
      weight_ne_zero := fun _ _ ↦ by norm_num }
  numConstraints := 1
  numConstraints_pos := Nat.one_pos
  constraints := fun _ ↦
    { support := {0}
      support_nonempty := Finset.singleton_nonempty 0
      weight := fun _ ↦ 1
      weight_ne_zero := fun _ _ ↦ one_ne_zero
      rhs := 1 }

/-- A concrete 1-variable continuous upper-bound instance: minimize `2 x₀` subject to `-x₀ ≤ 0`,
`x₀ ∈ ℝ`. -/
def continuousBoundExample : MILPInstance where
  numVars := 1
  varClass := fun _ ↦ .continuous
  objective :=
    { support := {0}
      support_nonempty := Finset.singleton_nonempty 0
      weight := fun _ ↦ 2
      weight_ne_zero := fun _ _ ↦ by norm_num }
  numConstraints := 1
  numConstraints_pos := Nat.one_pos
  constraints := fun _ ↦
    { support := {0}
      support_nonempty := Finset.singleton_nonempty 0
      weight := fun _ ↦ -1
      weight_ne_zero := fun _ _ ↦ by norm_num
      rhs := 0 }

/-- Both concrete MILP instances have nonempty feasible sets (`x = 0` is feasible for both). -/
theorem knapsackExample_and_continuousBoundExample_feasible :
    (fun _ ↦ (0 : ℝ)) ∈ knapsackExample.feasibleSet ∧
      (fun _ ↦ (0 : ℝ)) ∈ continuousBoundExample.feasibleSet := by
  rw [MILPInstance.mem_feasibleSet_iff, MILPInstance.mem_feasibleSet_iff]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro j _
    exact ⟨0, Int.cast_zero⟩
  · intro j _
    exact Or.inl rfl
  · intro i
    rw [MILPInstance.evalConstraint_def]
    simp [knapsackExample]
  · intro j hj
    rw [MILPInstance.mem_integerVarSet_iff] at hj
    simp [continuousBoundExample] at hj
  · intro j hj
    rw [MILPInstance.mem_binaryVarSet_iff] at hj
    simp [continuousBoundExample] at hj
  · intro i
    rw [MILPInstance.evalConstraint_def]
    simp [continuousBoundExample]

/-- Joint non-vacuity and strict separation: the normalized representations of `knapsackExample`
and `continuousBoundExample` are distinct, so their instance distance is strictly positive for
all `α > 0`, `β > 0`, `γ > 0`, `ζ > 0`. -/
theorem instanceDist_knapsack_continuousBound_pos {α β γ ζ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hζ : 0 < ζ) :
    0 < instanceDist α β γ ζ knapsackExample.normalize continuousBoundExample.normalize := by
  refine lt_of_le_of_ne (instanceDist_nonneg hα hβ hγ hζ.le _ _) ?_
  intro hzero
  have heq := (instanceDist_eq_zero_iff hα hβ hγ hζ _ _).1 hzero.symm
  have hobj := congrArg (fun P ↦ P.objDist.toFun (.negOne, .binary)) heq
  simp only [MILPInstance.normalize_objDist, MILPObjective.normalize_apply, pairProp_def,
    pairCount_def, featurePair_def] at hobj
  unfold knapsackExample continuousBoundExample at hobj
  simp at hobj

end Papers.arxiv_2507_11063
