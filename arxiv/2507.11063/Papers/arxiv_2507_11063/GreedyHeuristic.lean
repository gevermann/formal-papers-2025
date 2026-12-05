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

public import Papers.arxiv_2507_11063.InstanceDistance

/-!
# Greedy Minimum-Cost Matching Heuristic and Evaluation Retrieval Accuracy

This module formalizes the two-level greedy minimum-cost matching heuristic introduced in
Section 3.4 (*Greedy Heuristic for Distance Computation*, lines 376–409) and the top-$k$
nearest-neighbor class retrieval accuracy defined in Section 4 (lines 419–425) of Gwen Maudet
and Grégoire Danoy, *A Distance Metric for Mixed Integer Programming Instances*
(`arXiv:2507.11063v1`).

At each step of the greedy transport algorithm between two finite probability distributions
`μ, ν : OptimalTransport.FiniteProbMeasure X` on a metric space `X`, a pair `(x*, y*)` in the
remaining active support minimizing `dist x y` is matched with mass
$\delta = \min(r_1(x^*), r_2(y^*)) > 0$, strictly reducing the combined active support size until
both residual mass vectors vanish.

## Main declarations

- `Papers.arxiv_2507_11063.greedyCoupling`, `Papers.arxiv_2507_11063.greedyTransportCost`:
  iterative minimum-distance greedy coupling and its transport cost on any metric space `X`.
- `Papers.arxiv_2507_11063.isCoupling_greedyCoupling`,
  `Papers.arxiv_2507_11063.wassersteinDist_le_greedyTransportCost`,
  `Papers.arxiv_2507_11063.greedyTransportCost_self`,
  `Papers.arxiv_2507_11063.greedyCoupling_support_card_le`: feasibility of the greedy coupling,
  universal upper-bound guarantee $W_1(\mu, \nu) \leq d_{\mathrm{greedy}}(\mu, \nu)$, vanishing
  on identical distributions, and support-size bound $|\mathrm{supp}(\pi_{\mathrm{greedy}})| \leq
  |\mathrm{supp}(\mu)| + |\mathrm{supp}(\nu)|$.
- `Papers.arxiv_2507_11063.greedyConstraintDist`, `Papers.arxiv_2507_11063.greedyInstanceDist`,
  `Papers.arxiv_2507_11063.constraintDist_le_greedyConstraintDist`,
  `Papers.arxiv_2507_11063.instanceDist_le_greedyInstanceDist`: two-level greedy MILP distance
  and its exact upper-bound guarantees $d_c \leq d_c^{\mathrm{greedy}}$ and
  $d_{\mathbf{P}} \leq d_{\mathbf{P}}^{\mathrm{greedy}}$.
- `Papers.arxiv_2507_11063.topKAccuracy`, `Papers.arxiv_2507_11063.topKAccuracy_nonneg`,
  `Papers.arxiv_2507_11063.topKAccuracy_le_one`: top-$k$ class retrieval accuracy from Section 4.

## Source correspondence

- `main.tex` (`arXiv:2507.11063v1`):
  - Section 3.4, *Greedy Heuristic for Distance Computation* (lines 376–409): `greedyCoupling`,
    `greedyTransportCost`, `isCoupling_greedyCoupling`, `wassersteinDist_le_greedyTransportCost`,
    `greedyTransportCost_self`, `greedyCoupling_support_card_le`, `greedyConstraintDist`,
    `greedyInstanceDist`, `constraintDist_le_greedyConstraintDist`,
    `instanceDist_le_greedyInstanceDist`.
  - Section 4, *Evaluation* (lines 419–425): `topKAccuracy`, `topKAccuracy_nonneg`,
    `topKAccuracy_le_one`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2507_11063

/-! ### 1. Iterative Greedy Minimum-Cost Transport Coupling -/

section GreedyTransport

variable {X : Type*}

private theorem residual_eq_zero_of_nonneg_sum_eq_zero {r : X →₀ ℝ} (hr_nonneg : ∀ x, 0 ≤ r x)
    (hr_sum : r.sum (fun _ w ↦ w) = 0) : r = 0 := by
  ext x
  by_contra hx
  have hmem : x ∈ r.support := Finsupp.mem_support_iff.2 hx
  have hpos : 0 < r x := lt_of_le_of_ne (hr_nonneg x) (Ne.symm hx)
  have hle : r x ≤ r.sum (fun _ w ↦ w) :=
    Finset.single_le_sum (fun y _ ↦ hr_nonneg y) hmem
  linarith

private theorem residual_sub_single_nonneg {r : X →₀ ℝ} (hr_nonneg : ∀ x, 0 ≤ r x)
    {x₀ : X} {δ : ℝ} (hδ_le : δ ≤ r x₀) :
    ∀ x, 0 ≤ (r - Finsupp.single x₀ δ) x := by
  classical
  intro x
  rw [Finsupp.sub_apply, Finsupp.single_apply]
  split_ifs with h
  · subst h
    linarith
  · simpa using hr_nonneg x

private theorem residual_sub_single_sum {r : X →₀ ℝ} (x₀ : X) (δ : ℝ) :
    (r - Finsupp.single x₀ δ).sum (fun _ w ↦ w) = r.sum (fun _ w ↦ w) - δ := by
  rw [Finsupp.sum_sub_index (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]

private theorem residual_sub_single_support_subset {r : X →₀ ℝ}
    {x₀ : X} {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ r x₀) :
    (r - Finsupp.single x₀ δ).support ⊆ r.support := by
  classical
  intro x hx
  rw [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.single_apply] at hx
  rw [Finsupp.mem_support_iff]
  split_ifs at hx with h
  · subst h
    linarith
  · simpa using hx

private theorem residual_sub_single_notMem_support {r : X →₀ ℝ} (x₀ : X) :
    x₀ ∉ (r - Finsupp.single x₀ (r x₀)).support := by
  simp

variable [MetricSpace X]

private noncomputable def greedyStepChoice (r₁ r₂ : X →₀ ℝ)
    (h₁ : r₁.support.Nonempty) (h₂ : r₂.support.Nonempty) : X × X :=
  (Finset.exists_min_image (r₁.support ×ˢ r₂.support) (fun p ↦ dist p.1 p.2)
    (h₁.product h₂)).choose

private theorem greedyStepChoice_mem (r₁ r₂ : X →₀ ℝ)
    (h₁ : r₁.support.Nonempty) (h₂ : r₂.support.Nonempty) :
    greedyStepChoice r₁ r₂ h₁ h₂ ∈ r₁.support ×ˢ r₂.support :=
  (Finset.exists_min_image (r₁.support ×ˢ r₂.support) (fun p ↦ dist p.1 p.2)
    (h₁.product h₂)).choose_spec.1

private theorem greedyStepChoice_min (r₁ r₂ : X →₀ ℝ)
    (h₁ : r₁.support.Nonempty) (h₂ : r₂.support.Nonempty)
    {p : X × X} (hp : p ∈ r₁.support ×ˢ r₂.support) :
    dist (greedyStepChoice r₁ r₂ h₁ h₂).1 (greedyStepChoice r₁ r₂ h₁ h₂).2 ≤ dist p.1 p.2 :=
  (Finset.exists_min_image (r₁.support ×ˢ r₂.support) (fun q ↦ dist q.1 q.2)
    (h₁.product h₂)).choose_spec.2 p hp

private theorem greedyStep_measure_lt {r₁ r₂ : X →₀ ℝ}
    (hr₁ : ∀ x, 0 ≤ r₁ x) (hr₂ : ∀ y, 0 ≤ r₂ y)
    (h₁ : r₁.support.Nonempty) (h₂ : r₂.support.Nonempty) :
    let p := greedyStepChoice r₁ r₂ h₁ h₂
    let δ := min (r₁ p.1) (r₂ p.2)
    (r₁ - Finsupp.single p.1 δ).support.card + (r₂ - Finsupp.single p.2 δ).support.card <
      r₁.support.card + r₂.support.card := by
  intro p δ
  have hp_mem := greedyStepChoice_mem r₁ r₂ h₁ h₂
  rcases Finset.mem_product.1 hp_mem with ⟨hp₁, hp₂⟩
  have hr₁_pos : 0 < r₁ p.1 := lt_of_le_of_ne (hr₁ p.1) (Ne.symm (Finsupp.mem_support_iff.1 hp₁))
  have hr₂_pos : 0 < r₂ p.2 := lt_of_le_of_ne (hr₂ p.2) (Ne.symm (Finsupp.mem_support_iff.1 hp₂))
  have hδ_pos : 0 < δ := lt_min hr₁_pos hr₂_pos
  have hsub₁ := residual_sub_single_support_subset hδ_pos (min_le_left _ _)
  have hsub₂ := residual_sub_single_support_subset hδ_pos (min_le_right _ _)
  have hle₁ := Finset.card_le_card hsub₁
  have hle₂ := Finset.card_le_card hsub₂
  rcases le_total (r₁ p.1) (r₂ p.2) with h12 | h21
  · have hδ_eq : δ = r₁ p.1 := min_eq_left h12
    have hssub : (r₁ - Finsupp.single p.1 δ).support ⊂ r₁.support := by
      refine ⟨hsub₁, fun hsub' ↦ ?_⟩
      have hmem' := hsub' hp₁
      rw [hδ_eq] at hmem'
      exact residual_sub_single_notMem_support p.1 hmem'
    exact Nat.add_lt_add_of_lt_of_le (Finset.card_lt_card hssub) hle₂
  · have hδ_eq : δ = r₂ p.2 := min_eq_right h21
    have hssub : (r₂ - Finsupp.single p.2 δ).support ⊂ r₂.support := by
      refine ⟨hsub₂, fun hsub' ↦ ?_⟩
      have hmem' := hsub' hp₂
      rw [hδ_eq] at hmem'
      exact residual_sub_single_notMem_support p.2 hmem'
    exact Nat.add_lt_add_of_le_of_lt hle₁ (Finset.card_lt_card hssub)

private noncomputable def greedyCouplingAux (r₁ r₂ : X →₀ ℝ)
    (hr₁ : ∀ x, 0 ≤ r₁ x) (hr₂ : ∀ y, 0 ≤ r₂ y)
    (hsum : r₁.sum (fun _ w ↦ w) = r₂.sum (fun _ w ↦ w)) : X × X →₀ ℝ :=
  if h₁ : r₁.support.Nonempty then
    if h₂ : r₂.support.Nonempty then
      let p := greedyStepChoice r₁ r₂ h₁ h₂
      let δ := min (r₁ p.1) (r₂ p.2)
      let r₁' := r₁ - Finsupp.single p.1 δ
      let r₂' := r₂ - Finsupp.single p.2 δ
      Finsupp.single p δ +
        greedyCouplingAux r₁' r₂'
          (residual_sub_single_nonneg hr₁ (min_le_left _ _))
          (residual_sub_single_nonneg hr₂ (min_le_right _ _))
          (by rw [residual_sub_single_sum, residual_sub_single_sum, hsum])
    else 0
  else 0
termination_by r₁.support.card + r₂.support.card
decreasing_by
  exact greedyStep_measure_lt hr₁ hr₂ h₁ h₂

private theorem greedyCouplingAux_props (r₁ r₂ : X →₀ ℝ)
    (hr₁ : ∀ x, 0 ≤ r₁ x) (hr₂ : ∀ y, 0 ≤ r₂ y)
    (hsum : r₁.sum (fun _ w ↦ w) = r₂.sum (fun _ w ↦ w)) :
    let π := greedyCouplingAux r₁ r₂ hr₁ hr₂ hsum
    (∀ p, 0 ≤ π p) ∧
    π.mapDomain Prod.fst = r₁ ∧
    π.mapDomain Prod.snd = r₂ ∧
    π.support.card ≤ r₁.support.card + r₂.support.card ∧
    (r₁ = r₂ → π.sum (fun p w ↦ w * dist p.1 p.2) = 0) := by
  classical
  unfold greedyCouplingAux
  split_ifs with h₁ h₂
  · set p := greedyStepChoice r₁ r₂ h₁ h₂
    set δ := min (r₁ p.1) (r₂ p.2)
    set r₁' := r₁ - Finsupp.single p.1 δ
    set r₂' := r₂ - Finsupp.single p.2 δ
    have hr₁' := residual_sub_single_nonneg hr₁ (min_le_left (r₁ p.1) (r₂ p.2))
    have hr₂' := residual_sub_single_nonneg hr₂ (min_le_right (r₁ p.1) (r₂ p.2))
    have hsum' : r₁'.sum (fun _ w ↦ w) = r₂'.sum (fun _ w ↦ w) := by
      rw [residual_sub_single_sum, residual_sub_single_sum, hsum]
    have ih := greedyCouplingAux_props r₁' r₂' hr₁' hr₂' hsum'
    rcases ih with ⟨hnonneg_rec, hfst_rec, hsnd_rec, hcard_rec, hdiag_rec⟩
    rcases Finset.mem_product.1 (greedyStepChoice_mem r₁ r₂ h₁ h₂) with ⟨hp₁, hp₂⟩
    have hr₁_pos : 0 < r₁ p.1 :=
      lt_of_le_of_ne (hr₁ p.1) (Ne.symm (Finsupp.mem_support_iff.1 hp₁))
    have hr₂_pos : 0 < r₂ p.2 :=
      lt_of_le_of_ne (hr₂ p.2) (Ne.symm (Finsupp.mem_support_iff.1 hp₂))
    have hδ_pos : 0 < δ := lt_min hr₁_pos hr₂_pos
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro q
      rw [Finsupp.add_apply, Finsupp.single_apply]
      split_ifs
      · exact add_nonneg hδ_pos.le (hnonneg_rec q)
      · exact add_nonneg le_rfl (hnonneg_rec q)
    · rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, hfst_rec]
      exact add_sub_cancel _ _
    · rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, hsnd_rec]
      exact add_sub_cancel _ _
    · have hsupp_sub :
          (Finsupp.single p δ + greedyCouplingAux r₁' r₂' hr₁' hr₂' hsum').support ⊆
            insert p (greedyCouplingAux r₁' r₂' hr₁' hr₂' hsum').support :=
        (Finsupp.support_add).trans (Finset.union_subset
          (Finset.Subset.trans Finsupp.support_single_subset
            (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)))
          (Finset.subset_insert _ _))
      have hmeas := greedyStep_measure_lt hr₁ hr₂ h₁ h₂
      calc (Finsupp.single p δ + greedyCouplingAux r₁' r₂' hr₁' hr₂' hsum').support.card
          ≤ (insert p (greedyCouplingAux r₁' r₂' hr₁' hr₂' hsum').support).card :=
            Finset.card_le_card hsupp_sub
        _ ≤ (greedyCouplingAux r₁' r₂' hr₁' hr₂' hsum').support.card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (r₁'.support.card + r₂'.support.card) + 1 := Nat.add_le_add_right hcard_rec 1
        _ ≤ r₁.support.card + r₂.support.card := hmeas
    · intro heq
      have hp_diag : (p.1, p.1) ∈ r₁.support ×ˢ r₂.support :=
        Finset.mem_product.2 ⟨hp₁, heq ▸ hp₁⟩
      have hmin0 : dist p.1 p.2 ≤ 0 := by
        simpa [dist_self] using greedyStepChoice_min r₁ r₂ h₁ h₂ hp_diag
      have hdist0 : dist p.1 p.2 = 0 := le_antisymm hmin0 dist_nonneg
      have hp_eq : p.1 = p.2 := dist_eq_zero.1 hdist0
      have hr'_eq : r₁' = r₂' := by
        simp [r₁', r₂', heq, hp_eq]
      rw [Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
        Finsupp.sum_single_index (zero_mul _), hdist0, mul_zero, zero_add, hdiag_rec hr'_eq]
  · exfalso
    have hr₂_zero : r₂ = 0 := Finsupp.support_eq_empty.1 (Finset.not_nonempty_iff_eq_empty.1 h₂)
    have hr₁_zero : r₁ = 0 := residual_eq_zero_of_nonneg_sum_eq_zero hr₁ (by simp [hsum, hr₂_zero])
    rw [Finsupp.support_nonempty_iff] at h₁
    exact h₁ hr₁_zero
  · have hr₁_zero : r₁ = 0 := Finsupp.support_eq_empty.1 (Finset.not_nonempty_iff_eq_empty.1 h₁)
    have hr₂_zero : r₂ = 0 :=
      residual_eq_zero_of_nonneg_sum_eq_zero hr₂ (by simp [← hsum, hr₁_zero])
    refine ⟨fun _ ↦ le_rfl, ?_, ?_, ?_, ?_⟩
    · simp [hr₁_zero]
    · simp [hr₂_zero]
    · simp
    · intro _
      simp
termination_by r₁.support.card + r₂.support.card
decreasing_by
  exact greedyStep_measure_lt hr₁ hr₂ h₁ h₂

/-- Greedy minimum-cost transport coupling `greedyCoupling μ ν : X × X →₀ ℝ` constructed by
iteratively matching closest remaining support elements `(x*, y*)` with mass
`min (r₁ x*) (r₂ y*)` (Section 3.4). -/
noncomputable def greedyCoupling (μ ν : OptimalTransport.FiniteProbMeasure X) : X × X →₀ ℝ :=
  greedyCouplingAux μ.toFun ν.toFun μ.nonneg ν.nonneg (μ.sum_eq_one.trans ν.sum_eq_one.symm)

/-- Total transport cost of `greedyCoupling μ ν`. -/
noncomputable def greedyTransportCost (μ ν : OptimalTransport.FiniteProbMeasure X) : ℝ :=
  (greedyCoupling μ ν).sum (fun p w ↦ w * dist p.1 p.2)

/-- Definitional equation for `greedyTransportCost`. -/
theorem greedyTransportCost_def (μ ν : OptimalTransport.FiniteProbMeasure X) :
    greedyTransportCost μ ν = (greedyCoupling μ ν).sum (fun p w ↦ w * dist p.1 p.2) := by
  unfold greedyTransportCost; rfl

/-- The greedy transport plan `greedyCoupling μ ν` is always a valid coupling of `μ` and `ν`. -/
theorem isCoupling_greedyCoupling (μ ν : OptimalTransport.FiniteProbMeasure X) :
    OptimalTransport.FiniteProbMeasure.IsCoupling μ ν (greedyCoupling μ ν) := by
  have h := greedyCouplingAux_props μ.toFun ν.toFun μ.nonneg ν.nonneg
    (μ.sum_eq_one.trans ν.sum_eq_one.symm)
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Upper-bound guarantee: the exact finite $1$-Wasserstein / Earth mover's distance never exceeds
the greedy matching transport cost. -/
theorem wassersteinDist_le_greedyTransportCost (μ ν : OptimalTransport.FiniteProbMeasure X) :
    OptimalTransport.FiniteProbMeasure.wassersteinDist μ ν ≤ greedyTransportCost μ ν := by
  rw [← OptimalTransport.FiniteProbMeasure.dist_def]
  exact OptimalTransport.FiniteProbMeasure.dist_le_of_coupling (isCoupling_greedyCoupling μ ν)

/-- On identical distributions, `greedyTransportCost μ μ = 0`. -/
@[simp]
theorem greedyTransportCost_self (μ : OptimalTransport.FiniteProbMeasure X) :
    greedyTransportCost μ μ = 0 := by
  have h := greedyCouplingAux_props μ.toFun μ.toFun μ.nonneg μ.nonneg rfl
  exact h.2.2.2.2 rfl

/-- Support-size bound (Section 3.4): the greedy coupling uses at most
`|μ.support| + |ν.support|` matched pairs. -/
theorem greedyCoupling_support_card_le (μ ν : OptimalTransport.FiniteProbMeasure X) :
    (greedyCoupling μ ν).support.card ≤ μ.support.card + ν.support.card := by
  have h := greedyCouplingAux_props μ.toFun ν.toFun μ.nonneg ν.nonneg
    (μ.sum_eq_one.trans ν.sum_eq_one.symm)
  exact h.2.2.2.1

end GreedyTransport

/-! ### 2. Two-Level Greedy MILP Constraint and Instance Distances (Section 3.4) -/

/-- Greedy heuristic constraint distance $d_c^{\mathrm{greedy}}(c_q, c_r)$ (Section 3.4),
replacing the exact EMD in `\eqref{distance_constraints}` with greedy minimum-distance matching
of weight-variable pairs plus $\gamma \mathbbm{1}(t(b_q) \neq t(b_r))$. -/
noncomputable def greedyConstraintDist (α β γ : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (c₁ c₂ : NormConstraint) : ℝ :=
  greedyTransportCost
      (toScaledPairDist α β hα hβ c₁.pairDist)
      (toScaledPairDist α β hα hβ c₂.pairDist) +
    γ * classIndicator c₁.rhsClass c₂.rhsClass

/-- Definitional equation for `greedyConstraintDist`. -/
theorem greedyConstraintDist_def (α β γ : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (c₁ c₂ : NormConstraint) :
    greedyConstraintDist α β γ hα hβ c₁ c₂ =
      greedyTransportCost
          (toScaledPairDist α β hα hβ c₁.pairDist)
          (toScaledPairDist α β hα hβ c₂.pairDist) +
        γ * classIndicator c₁.rhsClass c₂.rhsClass := by
  unfold greedyConstraintDist; rfl

/-- The exact constraint distance $d_c$ is bounded above by the greedy constraint distance
$d_c^{\mathrm{greedy}}$. -/
theorem constraintDist_le_greedyConstraintDist (α β γ : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (c₁ c₂ : NormConstraint) :
    constraintDist α β γ c₁ c₂ ≤ greedyConstraintDist α β γ hα hβ c₁ c₂ := by
  rw [constraintDist_eq_wassersteinDist_add α β γ hα hβ, greedyConstraintDist_def]
  exact add_le_add_left (wassersteinDist_le_greedyTransportCost _ _) _

/-- `greedyConstraintDist α β γ hα hβ c c = 0`. -/
@[simp]
theorem greedyConstraintDist_self (α β γ : ℝ) (hα : 0 < α) (hβ : 0 < β) (c : NormConstraint) :
    greedyConstraintDist α β γ hα hβ c c = 0 := by
  simp [greedyConstraintDist_def]

/-- Greedy heuristic MILP instance distance $d_{\mathbf{P}}^{\mathrm{greedy}}(\mathbf{P}_s,
\mathbf{P}_t)$ (Section 3.4), matching constraints greedily with respect to $d_c$ plus
$\zeta d_c^{\mathrm{greedy}}(c_0(\mathbf{P}_s), c_0(\mathbf{P}_t))$. -/
noncomputable def greedyInstanceDist (α β γ ζ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (P₁ P₂ : NormMILPInstance) : ℝ :=
  greedyTransportCost
      (toMetricConstraintDist α β γ hα hβ hγ P₁.constraintDist)
      (toMetricConstraintDist α β γ hα hβ hγ P₂.constraintDist) +
    ζ * greedyConstraintDist α β γ hα hβ P₁.objNormConstraint P₂.objNormConstraint

/-- Definitional equation for `greedyInstanceDist`. -/
theorem greedyInstanceDist_def (α β γ ζ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (P₁ P₂ : NormMILPInstance) :
    greedyInstanceDist α β γ ζ hα hβ hγ P₁ P₂ =
      greedyTransportCost
          (toMetricConstraintDist α β γ hα hβ hγ P₁.constraintDist)
          (toMetricConstraintDist α β γ hα hβ hγ P₂.constraintDist) +
        ζ * greedyConstraintDist α β γ hα hβ P₁.objNormConstraint P₂.objNormConstraint := by
  unfold greedyInstanceDist; rfl

/-- For `0 ≤ ζ`, the exact MILP instance distance $d_{\mathbf{P}}$ is bounded above by the greedy
heuristic instance distance $d_{\mathbf{P}}^{\mathrm{greedy}}$. -/
theorem instanceDist_le_greedyInstanceDist (α β γ ζ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hζ : 0 ≤ ζ) (P₁ P₂ : NormMILPInstance) :
    instanceDist α β γ ζ P₁ P₂ ≤ greedyInstanceDist α β γ ζ hα hβ hγ P₁ P₂ := by
  rw [instanceDist_eq_wassersteinDist_add α β γ ζ hα hβ hγ, greedyInstanceDist_def]
  exact add_le_add
    (wassersteinDist_le_greedyTransportCost _ _)
    (mul_le_mul_of_nonneg_left (constraintDist_le_greedyConstraintDist α β γ hα hβ _ _) hζ)

/-- `greedyInstanceDist α β γ ζ hα hβ hγ P P = 0`. -/
@[simp]
theorem greedyInstanceDist_self (α β γ ζ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (P : NormMILPInstance) :
    greedyInstanceDist α β γ ζ hα hβ hγ P P = 0 := by
  simp [greedyInstanceDist_def]

/-! ### 3. Top-`k` Nearest-Neighbor Retrieval Accuracy (Section 4) -/

/-- Top-`k` class retrieval accuracy $|I_c| / k$ from Section 4 (lines 420–425), measuring the
fraction of selected reference instances `selected` (of size `k > 0`) sharing the target class
`targetClass`. -/
noncomputable def topKAccuracy {ι Class : Type*} (refClass : ι → Class) (targetClass : Class)
    (selected : Finset ι) (k : ℕ) : ℝ := by
  classical
  exact ((selected.filter (fun j ↦ refClass j = targetClass)).card : ℝ) / (k : ℝ)

/-- Top-`k` retrieval accuracy is always nonnegative. -/
theorem topKAccuracy_nonneg {ι Class : Type*} (refClass : ι → Class) (targetClass : Class)
    (selected : Finset ι) (k : ℕ) :
    0 ≤ topKAccuracy refClass targetClass selected k := by
  unfold topKAccuracy
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- When `selected.card = k` and `0 < k`, top-`k` retrieval accuracy is at most `1`. -/
theorem topKAccuracy_le_one {ι Class : Type*} (refClass : ι → Class) (targetClass : Class)
    (selected : Finset ι) (k : ℕ) (hk : 0 < k) (hcard : selected.card = k) :
    topKAccuracy refClass targetClass selected k ≤ 1 := by
  classical
  unfold topKAccuracy
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  rw [div_le_one hk_pos]
  exact Nat.cast_le.2 ((Finset.card_filter_le selected _).trans_eq hcard)

end Papers.arxiv_2507_11063
