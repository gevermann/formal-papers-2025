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

public import Papers.arxiv_2507_11063.NormalizedRepresentation

/-!
# Distances Between Weight-Variable Pairs and Between Constraints

This module formalizes the first two levels of the hierarchical MILP metric introduced in
Section 3.4 of Gwen Maudet and Grégoire Danoy, *A Distance Metric for Mixed Integer Programming
Instances* (`arXiv:2507.11063v1`):

1. **Weight-variable pair distance** $d_{w,v}$ (Eq. (3), Theorem 1):
   $$d_{w,v}((\hat{w}_j, \hat{v}_k), (\hat{w}_l, \hat{v}_o)) =
     \alpha \mathbbm{1}(\hat{w}_j \neq \hat{w}_l) + \beta \mathbbm{1}(\hat{v}_k \neq \hat{v}_o).$$
2. **Constraint distance** $d_c$ (Eq. (4), Eq. (4.1),
   Theorem 2): optimal transport / Earth mover's distance between weight-variable pair
   distributions plus $\gamma \mathbbm{1}(t(b_q) \neq t(b_r))$.

We equate the linear-program infimum in Eq. (4) with
`OptimalTransport.FiniteProbMeasure.wassersteinDist`, prove attainment of the optimal transport
plan ($\min$), and construct `MetricSpace` instances realizing Theorem 1 and Theorem 2.

## Main declarations

- `Papers.arxiv_2507_11063.pairDist`, `Papers.arxiv_2507_11063.ScaledWeightVarPair`:
  weight-variable pair distance $d_{w,v}$ (Eq. (3)) and its `MetricSpace`
  instance (Theorem 1).
- `Papers.arxiv_2507_11063.IsConstraintTransportPlan`,
  `Papers.arxiv_2507_11063.constraintTransportCost`,
  `Papers.arxiv_2507_11063.constraintDist`,
  `Papers.arxiv_2507_11063.constraintDist_eq_wassersteinDist_add`,
  `Papers.arxiv_2507_11063.exists_optimal_constraintTransportPlan`,
  `Papers.arxiv_2507_11063.MetricNormConstraint`: constraint transport polytope
  Eq. (4.1), constraint distance $d_c$ (Eq. (4)),
  equivalence with finite $1$-Wasserstein distance, attainment of the minimum, and the
  `MetricSpace` instance realizing Theorem 2.

## Source correspondence

- `main.tex` (`arXiv:2507.11063v1`):
  - Section 3.4, *Distance between Weight-Variable Pairs* (Eq. (3), Theorem 1,
    lines 299–311): `pairDist`, `ScaledWeightVarPair`, `ScaledWeightVarPair.instMetricSpace`.
  - Section 3.4, *Distance Between Constraints* (Eq. (4),
    Eq. (4.1), Theorem 2, lines 314–342): `IsConstraintTransportPlan`,
    `constraintTransportCost`, `constraintDist`, `constraintDist_eq_wassersteinDist_add`,
    `exists_optimal_constraintTransportPlan`, `MetricNormConstraint`,
    `MetricNormConstraint.instMetricSpace`.

## Formalization Notes

- **Explicit positivity precondition `0 < γ` in Theorem 2**: Section 3.4 of `main.tex` states
  $\alpha > 0$, $\beta > 0$ for Theorem 1 and $\zeta > 0$ for Theorem 3 while leaving $\gamma > 0$
  implicit when introducing $d_c$ (`main.tex:315`). Strict positivity `0 < γ` is mathematically
  necessary for identity of indiscernibles (`constraintDist_eq_zero_iff`,
  `MetricNormConstraint.instMetricSpace`), whereas nonnegativity and the triangle inequality
  (`constraintDist_nonneg`, `constraintDist_triangle`) hold for all `0 ≤ γ`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2507_11063

/-! ### 1. Weight-Variable Pair Distance (Eq. (3), Theorem 1) -/

/-- Distance $d_{w,v}((\hat{w}_j, \hat{v}_k), (\hat{w}_l, \hat{v}_o)) =
\alpha \mathbbm{1}(\hat{w}_j \neq \hat{w}_l) + \beta \mathbbm{1}(\hat{v}_k \neq \hat{v}_o)$
between classified weight-variable pairs (Eq. (3)). -/
def pairDist (α β : ℝ) (p₁ p₂ : WeightVarPair) : ℝ :=
  α * classIndicator p₁.1 p₂.1 + β * classIndicator p₁.2 p₂.2

/-- Definitional equation for `pairDist`. -/
theorem pairDist_def (α β : ℝ) (p₁ p₂ : WeightVarPair) :
    pairDist α β p₁ p₂ = α * classIndicator p₁.1 p₂.1 + β * classIndicator p₁.2 p₂.2 := by
  unfold pairDist; rfl

/-- `pairDist α β p p = 0`. -/
@[simp]
theorem pairDist_self (α β : ℝ) (p : WeightVarPair) : pairDist α β p p = 0 := by
  simp [pairDist]

/-- `pairDist` is symmetric. -/
theorem pairDist_comm (α β : ℝ) (p₁ p₂ : WeightVarPair) :
    pairDist α β p₁ p₂ = pairDist α β p₂ p₁ := by
  simp only [pairDist, classIndicator_comm]

/-- `pairDist` is nonnegative whenever `0 ≤ α` and `0 ≤ β`. -/
theorem pairDist_nonneg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (p₁ p₂ : WeightVarPair) :
    0 ≤ pairDist α β p₁ p₂ :=
  add_nonneg (mul_nonneg hα (classIndicator_nonneg _ _))
    (mul_nonneg hβ (classIndicator_nonneg _ _))

/-- `pairDist` satisfies the triangle inequality whenever `0 ≤ α` and `0 ≤ β`. -/
theorem pairDist_triangle {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (p₁ p₂ p₃ : WeightVarPair) :
    pairDist α β p₁ p₃ ≤ pairDist α β p₁ p₂ + pairDist α β p₂ p₃ := by
  unfold pairDist
  have h1 := mul_le_mul_of_nonneg_left (classIndicator_triangle p₁.1 p₂.1 p₃.1) hα
  have h2 := mul_le_mul_of_nonneg_left (classIndicator_triangle p₁.2 p₂.2 p₃.2) hβ
  linarith

/-- For strictly positive weights `0 < α` and `0 < β`, `pairDist α β p₁ p₂ = 0` iff `p₁ = p₂`. -/
theorem pairDist_eq_zero_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (p₁ p₂ : WeightVarPair) :
    pairDist α β p₁ p₂ = 0 ↔ p₁ = p₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ pairDist_self α β p₁⟩
  unfold pairDist at h
  have hw_nonneg : 0 ≤ α * classIndicator p₁.1 p₂.1 :=
    mul_nonneg hα.le (classIndicator_nonneg _ _)
  have hv_nonneg : 0 ≤ β * classIndicator p₁.2 p₂.2 :=
    mul_nonneg hβ.le (classIndicator_nonneg _ _)
  have hw0 : α * classIndicator p₁.1 p₂.1 = 0 := by linarith
  have hv0 : β * classIndicator p₁.2 p₂.2 = 0 := by linarith
  have hw_eq : p₁.1 = p₂.1 :=
    (classIndicator_eq_zero_iff _ _).1 ((mul_eq_zero.1 hw0).resolve_left hα.ne')
  have hv_eq : p₁.2 = p₂.2 :=
    (classIndicator_eq_zero_iff _ _).1 ((mul_eq_zero.1 hv0).resolve_left hβ.ne')
  exact Prod.ext hw_eq hv_eq

/-- Carrier copy of `WeightVarPair` equipped with the weighted discrete metric `pairDist α β` for
strictly positive parameters `0 < α` and `0 < β` (Theorem 1). -/
@[ext]
structure ScaledWeightVarPair (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) where
  /-- Underlying classified weight-variable pair. -/
  val : WeightVarPair

/-- `Fintype` instance on `ScaledWeightVarPair α β hα hβ`. -/
instance ScaledWeightVarPair.instFintype (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    Fintype (ScaledWeightVarPair α β hα hβ) :=
  Fintype.ofEquiv WeightVarPair
    { toFun := fun p ↦ ⟨p⟩
      invFun := ScaledWeightVarPair.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Theorem 1: for `α > 0` and `β > 0`, `pairDist α β` defines a metric space structure on
$\mathcal{C}(w) \times \mathcal{C}(v)$. -/
instance ScaledWeightVarPair.instMetricSpace (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    MetricSpace (ScaledWeightVarPair α β hα hβ) where
  dist x y := pairDist α β x.val y.val
  dist_self x := pairDist_self α β x.val
  dist_comm x y := pairDist_comm α β x.val y.val
  dist_triangle x y z := pairDist_triangle hα.le hβ.le x.val y.val z.val
  eq_of_dist_eq_zero h :=
    ScaledWeightVarPair.ext ((pairDist_eq_zero_iff hα hβ _ _).1 h)

/-- Definitional distance formula on `ScaledWeightVarPair α β hα hβ`. -/
theorem ScaledWeightVarPair.dist_eq (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (x y : ScaledWeightVarPair α β hα hβ) :
    dist x y = pairDist α β x.val y.val :=
  rfl

/-! ### 2. Constraint Transport Polytope and Distance (Eq. (4), Theorem 2) -/

/-- Feasibility predicate Eq. (4.1) for a proportion transfer table
`f : WeightVarPair → WeightVarPair → ℝ` between normalized constraints `c₁` and `c₂`. -/
def IsConstraintTransportPlan (c₁ c₂ : NormConstraint)
    (f : WeightVarPair → WeightVarPair → ℝ) : Prop :=
  (∀ p₁ p₂, 0 ≤ f p₁ p₂) ∧
  (∀ p₁, ∑ p₂ : WeightVarPair, f p₁ p₂ = c₁.pairDist.toFun p₁) ∧
  (∀ p₂, ∑ p₁ : WeightVarPair, f p₁ p₂ = c₂.pairDist.toFun p₂)

/-- Definitional equation for `IsConstraintTransportPlan`. -/
theorem isConstraintTransportPlan_def (c₁ c₂ : NormConstraint)
    (f : WeightVarPair → WeightVarPair → ℝ) :
    IsConstraintTransportPlan c₁ c₂ f =
      ((∀ p₁ p₂, 0 ≤ f p₁ p₂) ∧
       (∀ p₁, ∑ p₂ : WeightVarPair, f p₁ p₂ = c₁.pairDist.toFun p₁) ∧
       (∀ p₂, ∑ p₁ : WeightVarPair, f p₁ p₂ = c₂.pairDist.toFun p₂)) := by
  unfold IsConstraintTransportPlan; rfl

/-- Total pair-mismatch transfer cost $\sum_{\hat{w}_j, \hat{v}_k} \sum_{\hat{w}_l, \hat{v}_o}
d_{w,v}(\hat{w}_j, \hat{v}_k, \hat{w}_l, \hat{v}_o) f(\hat{w}_j, \hat{v}_k, \hat{w}_l, \hat{v}_o)$
of a transport table `f`. -/
def constraintTransportCost (α β : ℝ) (f : WeightVarPair → WeightVarPair → ℝ) : ℝ :=
  ∑ p₁ : WeightVarPair, ∑ p₂ : WeightVarPair, pairDist α β p₁ p₂ * f p₁ p₂

/-- Definitional equation for `constraintTransportCost`. -/
theorem constraintTransportCost_def (α β : ℝ) (f : WeightVarPair → WeightVarPair → ℝ) :
    constraintTransportCost α β f =
      ∑ p₁ : WeightVarPair, ∑ p₂ : WeightVarPair, pairDist α β p₁ p₂ * f p₁ p₂ := by
  unfold constraintTransportCost; rfl

/-- Exact distance $d_c(c_q, c_r)$ between two normalized constraints
(Eq. (4)), defined as the infimal transport cost over
Eq. (4.1) plus $\gamma \mathbbm{1}(t(b_q) \neq t(b_r))$. -/
noncomputable def constraintDist (α β γ : ℝ) (c₁ c₂ : NormConstraint) : ℝ :=
  sInf {r : ℝ | ∃ f, IsConstraintTransportPlan c₁ c₂ f ∧ constraintTransportCost α β f = r} +
    γ * classIndicator c₁.rhsClass c₂.rhsClass

/-- Definitional equation for `constraintDist`. -/
theorem constraintDist_def (α β γ : ℝ) (c₁ c₂ : NormConstraint) :
    constraintDist α β γ c₁ c₂ =
      sInf {r : ℝ | ∃ f, IsConstraintTransportPlan c₁ c₂ f ∧ constraintTransportCost α β f = r} +
        γ * classIndicator c₁.rhsClass c₂.rhsClass := by
  unfold constraintDist; rfl

/-- Pushforward of a `FiniteProbMeasure WeightVarPair` to `ScaledWeightVarPair α β hα hβ`. -/
noncomputable def toScaledPairDist (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (μ : OptimalTransport.FiniteProbMeasure WeightVarPair) :
    OptimalTransport.FiniteProbMeasure (ScaledWeightVarPair α β hα hβ) :=
  μ.map ScaledWeightVarPair.mk

/-- Pointwise evaluation of `toScaledPairDist`. -/
@[simp]
theorem toScaledPairDist_apply (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (μ : OptimalTransport.FiniteProbMeasure WeightVarPair)
    (x : ScaledWeightVarPair α β hα hβ) :
    (toScaledPairDist α β hα hβ μ).toFun x = μ.toFun x.val := by
  classical
  unfold toScaledPairDist
  rw [OptimalTransport.FiniteProbMeasure.map_toFun]
  rw [Finsupp.mapDomain, Finsupp.sum_apply]
  simp [Finsupp.single_apply, ScaledWeightVarPair.ext_iff, eq_comm]

private noncomputable def planToFinsupp (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (f : WeightVarPair → WeightVarPair → ℝ) :
    ScaledWeightVarPair α β hα hβ × ScaledWeightVarPair α β hα hβ →₀ ℝ :=
  ∑ p₁ : WeightVarPair, ∑ p₂ : WeightVarPair, Finsupp.single (⟨p₁⟩, ⟨p₂⟩) (f p₁ p₂)

private theorem planToFinsupp_apply (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (f : WeightVarPair → WeightVarPair → ℝ)
    (x y : ScaledWeightVarPair α β hα hβ) :
    planToFinsupp α β hα hβ f (x, y) = f x.val y.val := by
  classical
  unfold planToFinsupp
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single x.val]
  · rw [Finsupp.finsetSum_apply, Finset.sum_eq_single y.val]
    · simp
    · intro p₂ _ hp₂
      have hne : ((⟨x.val⟩, ⟨p₂⟩) :
          ScaledWeightVarPair α β hα hβ × ScaledWeightVarPair α β hα hβ) ≠ (x, y) := by
        intro h
        exact hp₂ (congrArg (fun z ↦ z.2.val) h)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro p₁ _ hp₁
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun p₂ _ ↦ ?_
    have hne : ((⟨p₁⟩, ⟨p₂⟩) :
        ScaledWeightVarPair α β hα hβ × ScaledWeightVarPair α β hα hβ) ≠ (x, y) := by
      intro h
      exact hp₁ (congrArg (fun z ↦ z.1.val) h)
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem isConstraintTransportPlan_iff_isCoupling (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (c₁ c₂ : NormConstraint) (f : WeightVarPair → WeightVarPair → ℝ) :
    IsConstraintTransportPlan c₁ c₂ f ↔
      OptimalTransport.FiniteProbMeasure.IsCoupling
        (toScaledPairDist α β hα hβ c₁.pairDist)
        (toScaledPairDist α β hα hβ c₂.pairDist)
        (planToFinsupp α β hα hβ f) := by
  classical
  have hcollapse1 (a : ScaledWeightVarPair α β hα hβ) (w : WeightVarPair → ℝ) :
      ∑ p₂ : WeightVarPair, Finsupp.single a (w p₂) = Finsupp.single a (∑ p₂, w p₂) :=
    (map_sum (Finsupp.singleAddHom a) w Finset.univ).symm
  have hfst : (planToFinsupp α β hα hβ f).mapDomain Prod.fst =
      ∑ p₁ : WeightVarPair, Finsupp.single ⟨p₁⟩ (∑ p₂ : WeightVarPair, f p₁ p₂) := by
    simp only [planToFinsupp, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single, hcollapse1]
  have hsnd : (planToFinsupp α β hα hβ f).mapDomain Prod.snd =
      ∑ p₂ : WeightVarPair, Finsupp.single ⟨p₂⟩ (∑ p₁ : WeightVarPair, f p₁ p₂) := by
    simp only [planToFinsupp, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]
    rw [Finset.sum_comm]
    simp_rw [hcollapse1]
  rw [isConstraintTransportPlan_def, OptimalTransport.FiniteProbMeasure.isCoupling_iff]
  constructor
  · rintro ⟨hnonneg, hrow, hcol⟩
    refine ⟨fun ⟨x, y⟩ ↦ ?_, ?_, ?_⟩
    · rw [planToFinsupp_apply]
      exact hnonneg x.val y.val
    · ext x
      rw [hfst, Finsupp.finsetSum_apply, toScaledPairDist_apply, Finset.sum_eq_single x.val]
      · simp [hrow x.val]
      · intro p₁ _ hp₁
        have hne : (⟨p₁⟩ : ScaledWeightVarPair α β hα hβ) ≠ x :=
          fun h ↦ hp₁ (congrArg ScaledWeightVarPair.val h)
        simp [hne]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · ext y
      rw [hsnd, Finsupp.finsetSum_apply, toScaledPairDist_apply, Finset.sum_eq_single y.val]
      · simp [hcol y.val]
      · intro p₂ _ hp₂
        have hne : (⟨p₂⟩ : ScaledWeightVarPair α β hα hβ) ≠ y :=
          fun h ↦ hp₂ (congrArg ScaledWeightVarPair.val h)
        simp [hne]
      · intro h
        exact absurd (Finset.mem_univ _) h
  · rintro ⟨hnonneg, hrow, hcol⟩
    refine ⟨fun p₁ p₂ ↦ ?_, fun p₁ ↦ ?_, fun p₂ ↦ ?_⟩
    · have h := hnonneg (⟨p₁⟩, ⟨p₂⟩)
      rwa [planToFinsupp_apply] at h
    · have h := congrArg (fun g ↦ g ⟨p₁⟩) hrow
      rw [hfst, Finsupp.finsetSum_apply, toScaledPairDist_apply, Finset.sum_eq_single p₁] at h
      · simpa using h
      · intro q _ hq
        have hne : (⟨q⟩ : ScaledWeightVarPair α β hα hβ) ≠ ⟨p₁⟩ :=
          fun heq ↦ hq (congrArg ScaledWeightVarPair.val heq)
        simp [hne]
      · intro hn
        exact absurd (Finset.mem_univ _) hn
    · have h := congrArg (fun g ↦ g ⟨p₂⟩) hcol
      rw [hsnd, Finsupp.finsetSum_apply, toScaledPairDist_apply, Finset.sum_eq_single p₂] at h
      · simpa using h
      · intro q _ hq
        have hne : (⟨q⟩ : ScaledWeightVarPair α β hα hβ) ≠ ⟨p₂⟩ :=
          fun heq ↦ hq (congrArg ScaledWeightVarPair.val heq)
        simp [hne]
      · intro hn
        exact absurd (Finset.mem_univ _) hn

private theorem constraintTransportCost_eq_planSum (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (f : WeightVarPair → WeightVarPair → ℝ) :
    constraintTransportCost α β f =
      (planToFinsupp α β hα hβ f).sum (fun p w ↦ w * dist p.1 p.2) := by
  classical
  let h : ScaledWeightVarPair α β hα hβ × ScaledWeightVarPair α β hα hβ → ℝ → ℝ :=
    fun p w ↦ w * dist p.1 p.2
  change constraintTransportCost α β f = (planToFinsupp α β hα hβ f).sum h
  unfold planToFinsupp constraintTransportCost
  rw [← Finsupp.sum_finsetSum_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
  rw [← Finsupp.sum_finsetSum_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
  rw [Finsupp.sum_single_index (zero_mul _)]
  simp only [h, ScaledWeightVarPair.dist_eq, mul_comm]

/-- Equivalence between the linear-programming constraint distance (Eq. (4))
and the canonical finite-support $1$-Wasserstein / Earth mover's distance
`OptimalTransport.FiniteProbMeasure.wassersteinDist` plus the right-hand side penalty. -/
theorem constraintDist_eq_wassersteinDist_add (α β γ : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (c₁ c₂ : NormConstraint) :
    constraintDist α β γ c₁ c₂ =
      OptimalTransport.FiniteProbMeasure.wassersteinDist
        (toScaledPairDist α β hα hβ c₁.pairDist)
        (toScaledPairDist α β hα hβ c₂.pairDist) +
      γ * classIndicator c₁.rhsClass c₂.rhsClass := by
  rw [constraintDist_def, OptimalTransport.FiniteProbMeasure.wassersteinDist_def]
  congr 1
  have hset :
      {r : ℝ | ∃ f, IsConstraintTransportPlan c₁ c₂ f ∧ constraintTransportCost α β f = r} =
      {r : ℝ | ∃ π, OptimalTransport.FiniteProbMeasure.IsCoupling
        (toScaledPairDist α β hα hβ c₁.pairDist)
        (toScaledPairDist α β hα hβ c₂.pairDist) π ∧
        π.sum (fun p w ↦ w * dist p.1 p.2) = r} := by
    ext r
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨planToFinsupp α β hα hβ f,
        (isConstraintTransportPlan_iff_isCoupling α β hα hβ c₁ c₂ f).1 hf,
        (constraintTransportCost_eq_planSum α β hα hβ f).symm⟩
    · rintro ⟨π, hπ, rfl⟩
      let f : WeightVarPair → WeightVarPair → ℝ := fun p₁ p₂ ↦ π (⟨p₁⟩, ⟨p₂⟩)
      have hπ_eq : planToFinsupp α β hα hβ f = π := by
        ext ⟨x, y⟩
        rw [planToFinsupp_apply]
      refine ⟨f, ?_, ?_⟩
      · rw [isConstraintTransportPlan_iff_isCoupling α β hα hβ c₁ c₂ f, hπ_eq]
        exact hπ
      · rw [constraintTransportCost_eq_planSum α β hα hβ f, hπ_eq]
  rw [hset]

/-- Attainment of the minimum in Eq. (4): for every pair of normalized
constraints `c₁, c₂`, there exists an optimal feasible transport plan `f` achieving
`constraintDist α β γ c₁ c₂`. -/
theorem exists_optimal_constraintTransportPlan (α β γ : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (c₁ c₂ : NormConstraint) :
    ∃ f, IsConstraintTransportPlan c₁ c₂ f ∧
      constraintTransportCost α β f + γ * classIndicator c₁.rhsClass c₂.rhsClass =
        constraintDist α β γ c₁ c₂ := by
  let S : Set (WeightVarPair → WeightVarPair → ℝ) :=
    {f | IsConstraintTransportPlan c₁ c₂ f}
  have hS_ne : S.Nonempty := by
    refine ⟨fun p₁ p₂ ↦ c₁.pairDist.toFun p₁ * c₂.pairDist.toFun p₂, ?_, ?_, ?_⟩
    · intro p₁ p₂
      exact mul_nonneg (c₁.pairDist.nonneg p₁) (c₂.pairDist.nonneg p₂)
    · intro p₁
      rw [← Finset.mul_sum]
      have hsum : ∑ p₂ : WeightVarPair, c₂.pairDist.toFun p₂ = 1 := by
        rw [← Finset.sum_subset (Finset.subset_univ _)
          (fun x _ hx ↦ Finsupp.notMem_support_iff.1 hx)]
        exact c₂.pairDist.sum_support_eq_one
      rw [hsum, mul_one]
    · intro p₂
      rw [← Finset.sum_mul]
      have hsum : ∑ p₁ : WeightVarPair, c₁.pairDist.toFun p₁ = 1 := by
        rw [← Finset.sum_subset (Finset.subset_univ _)
          (fun x _ hx ↦ Finsupp.notMem_support_iff.1 hx)]
        exact c₁.pairDist.sum_support_eq_one
      rw [hsum, one_mul]
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {f : WeightVarPair → WeightVarPair → ℝ | ∀ p₁ p₂, 0 ≤ f p₁ p₂} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun p₁ ↦ isClosed_iInter fun p₂ ↦
        isClosed_le continuous_const (by fun_prop)
    have h2 : IsClosed {f : WeightVarPair → WeightVarPair → ℝ |
        ∀ p₁, ∑ p₂ : WeightVarPair, f p₁ p₂ = c₁.pairDist.toFun p₁} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun p₁ ↦ isClosed_eq (by fun_prop) continuous_const
    have h3 : IsClosed {f : WeightVarPair → WeightVarPair → ℝ |
        ∀ p₂, ∑ p₁ : WeightVarPair, f p₁ p₂ = c₂.pairDist.toFun p₂} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun p₂ ↦ isClosed_eq (by fun_prop) continuous_const
    exact h1.inter (h2.inter h3)
  have hS_sub : S ⊆ Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 := by
    rintro f ⟨hnonneg, hrow, _⟩ p₁ _ p₂ _
    refine ⟨hnonneg p₁ p₂, ?_⟩
    have hle_row : f p₁ p₂ ≤ ∑ q : WeightVarPair, f p₁ q :=
      Finset.single_le_sum (fun q _ ↦ hnonneg p₁ q) (Finset.mem_univ p₂)
    rw [hrow p₁] at hle_row
    have hle_one : c₁.pairDist.toFun p₁ ≤ 1 := by
      rw [← c₁.pairDist.sum_support_eq_one]
      by_cases hp₁ : p₁ ∈ c₁.pairDist.support
      · exact Finset.single_le_sum (fun q _ ↦ c₁.pairDist.nonneg q) hp₁
      · rw [Finsupp.notMem_support_iff.1 hp₁]
        exact Finset.sum_nonneg fun q _ ↦ c₁.pairDist.nonneg q
    exact hle_row.trans hle_one
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
      hS_closed hS_sub
  have hcont : Continuous (constraintTransportCost α β) := by
    unfold constraintTransportCost
    fun_prop
  obtain ⟨f₀, hf₀, hmin⟩ := hS_compact.exists_isMinOn hS_ne hcont.continuousOn
  refine ⟨f₀, hf₀, ?_⟩
  rw [constraintDist_def]
  congr 1
  refine le_antisymm ?_ ?_
  · refine le_csInf ?_ ?_
    · exact ⟨constraintTransportCost α β f₀, f₀, hf₀, rfl⟩
    · rintro r ⟨f, hf, rfl⟩
      exact hmin hf
  · refine csInf_le ?_ ⟨f₀, hf₀, rfl⟩
    refine ⟨0, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    exact Finset.sum_nonneg fun p₁ _ ↦ Finset.sum_nonneg fun p₂ _ ↦
      mul_nonneg (pairDist_nonneg hα.le hβ.le _ _) (hf.1 p₁ p₂)

/-! ### 3. Metric Properties of `constraintDist` (Theorem 2) -/

/-- `constraintDist α β γ c c = 0` for `0 < α` and `0 < β`. -/
@[simp]
theorem constraintDist_self {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (γ : ℝ) (c : NormConstraint) :
    constraintDist α β γ c c = 0 := by
  rw [constraintDist_eq_wassersteinDist_add α β γ hα hβ c c,
    ← OptimalTransport.FiniteProbMeasure.dist_def]
  simp

/-- `constraintDist` is symmetric for `0 < α` and `0 < β`. -/
theorem constraintDist_comm {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (γ : ℝ)
    (c₁ c₂ : NormConstraint) :
    constraintDist α β γ c₁ c₂ = constraintDist α β γ c₂ c₁ := by
  rw [constraintDist_eq_wassersteinDist_add α β γ hα hβ,
    constraintDist_eq_wassersteinDist_add α β γ hα hβ,
    ← OptimalTransport.FiniteProbMeasure.dist_def,
    ← OptimalTransport.FiniteProbMeasure.dist_def,
    dist_comm, classIndicator_comm]

/-- `constraintDist` is nonnegative for `0 < α`, `0 < β`, and `0 ≤ γ`. -/
theorem constraintDist_nonneg {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 ≤ γ)
    (c₁ c₂ : NormConstraint) :
    0 ≤ constraintDist α β γ c₁ c₂ := by
  rw [constraintDist_eq_wassersteinDist_add α β γ hα hβ,
    ← OptimalTransport.FiniteProbMeasure.dist_def]
  exact add_nonneg dist_nonneg (mul_nonneg hγ (classIndicator_nonneg _ _))

/-- `constraintDist` satisfies the triangle inequality for `0 < α`, `0 < β`, and `0 ≤ γ`. -/
theorem constraintDist_triangle {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 ≤ γ)
    (c₁ c₂ c₃ : NormConstraint) :
    constraintDist α β γ c₁ c₃ ≤ constraintDist α β γ c₁ c₂ + constraintDist α β γ c₂ c₃ := by
  rw [constraintDist_eq_wassersteinDist_add α β γ hα hβ,
    constraintDist_eq_wassersteinDist_add α β γ hα hβ,
    constraintDist_eq_wassersteinDist_add α β γ hα hβ,
    ← OptimalTransport.FiniteProbMeasure.dist_def,
    ← OptimalTransport.FiniteProbMeasure.dist_def,
    ← OptimalTransport.FiniteProbMeasure.dist_def]
  have h1 := dist_triangle
    (toScaledPairDist α β hα hβ c₁.pairDist)
    (toScaledPairDist α β hα hβ c₂.pairDist)
    (toScaledPairDist α β hα hβ c₃.pairDist)
  have h2 := mul_le_mul_of_nonneg_left
    (classIndicator_triangle c₁.rhsClass c₂.rhsClass c₃.rhsClass) hγ
  linarith

/-- For strictly positive parameters `0 < α`, `0 < β`, `0 < γ`, `constraintDist α β γ c₁ c₂ = 0`
if and only if `c₁ = c₂`. -/
theorem constraintDist_eq_zero_iff {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (c₁ c₂ : NormConstraint) :
    constraintDist α β γ c₁ c₂ = 0 ↔ c₁ = c₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ constraintDist_self hα hβ γ c₁⟩
  rw [constraintDist_eq_wassersteinDist_add α β γ hα hβ,
    ← OptimalTransport.FiniteProbMeasure.dist_def] at h
  have hw_nonneg : 0 ≤ dist (toScaledPairDist α β hα hβ c₁.pairDist)
      (toScaledPairDist α β hα hβ c₂.pairDist) := dist_nonneg
  have hr_nonneg : 0 ≤ γ * classIndicator c₁.rhsClass c₂.rhsClass :=
    mul_nonneg hγ.le (classIndicator_nonneg _ _)
  have hw0 : dist (toScaledPairDist α β hα hβ c₁.pairDist)
      (toScaledPairDist α β hα hβ c₂.pairDist) = 0 := by linarith
  have hr0 : γ * classIndicator c₁.rhsClass c₂.rhsClass = 0 := by linarith
  have hpair_scaled := dist_eq_zero.1 hw0
  have hpair : c₁.pairDist = c₂.pairDist := by
    ext p
    have hp := congrArg (fun μ ↦ μ.toFun ⟨p⟩) hpair_scaled
    simpa using hp
  have hrhs : c₁.rhsClass = c₂.rhsClass :=
    (classIndicator_eq_zero_iff _ _).1 ((mul_eq_zero.1 hr0).resolve_left hγ.ne')
  exact NormConstraint.ext hpair hrhs

/-- Carrier copy of `NormConstraint` equipped with the constraint distance `constraintDist α β γ`
for strictly positive parameters `0 < α`, `0 < β`, `0 < γ` (Theorem 2). -/
@[ext]
structure MetricNormConstraint (α β γ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) where
  /-- Underlying normalized constraint representation. -/
  val : NormConstraint

/-- Theorem 2: for `α > 0`, `β > 0`, and `γ > 0`, `constraintDist α β γ` defines a metric space
structure on normalized constraints (Eq. (2)). -/
noncomputable instance MetricNormConstraint.instMetricSpace (α β γ : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    MetricSpace (MetricNormConstraint α β γ hα hβ hγ) where
  dist x y := constraintDist α β γ x.val y.val
  dist_self x := constraintDist_self hα hβ γ x.val
  dist_comm x y := constraintDist_comm hα hβ γ x.val y.val
  dist_triangle x y z := constraintDist_triangle hα hβ hγ.le x.val y.val z.val
  eq_of_dist_eq_zero h :=
    MetricNormConstraint.ext ((constraintDist_eq_zero_iff hα hβ hγ _ _).1 h)

/-- Definitional distance formula on `MetricNormConstraint α β γ hα hβ hγ`. -/
theorem MetricNormConstraint.dist_eq (α β γ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (x y : MetricNormConstraint α β γ hα hβ hγ) :
    dist x y = constraintDist α β γ x.val y.val :=
  rfl

/-- Scale invariance (Section 3.4(i)): replicating every variable of a constraint `k` times
(`0 < k`) yields zero constraint distance. -/
theorem constraintDist_replicateVars_eq_zero {n : ℕ} (c : MILPConstraint n)
    (varClass : Fin n → VarClass) (k : ℕ) (hk : 0 < k) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (γ : ℝ) :
    constraintDist α β γ
      ((c.replicateVars k hk).normalize (fun idx ↦ varClass (finProdFinEquiv.symm idx).1))
      (c.normalize varClass) = 0 := by
  rw [MILPConstraint.normalize_replicateVars]
  exact constraintDist_self hα hβ γ (c.normalize varClass)

end Papers.arxiv_2507_11063
