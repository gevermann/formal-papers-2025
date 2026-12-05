module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, Gabriele Loli, Marco
   Veneroni, "On the computation of the infinity Wasserstein distance and the Wasserstein
   Projection Problem", arXiv:2508.10589v1, https://arxiv.org/abs/2508.10589. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10589.DiscreteTransport
public import Papers.arxiv_2508_10589.NearbyFlow
public import Papers.arxiv_2508_10589.ProjectionProblem

/-!
# Truncated Transport, A-Posteriori Error Bounds, and Wasserstein Projections

This module formalizes Section 3.2 of Auricchio, Loli, and Veneroni (*On the computation of the
infinity Wasserstein distance and the Wasserstein Projection Problem*, `arXiv:2508.10589v1`),
connecting truncated optimal transport costs, the Maximum Nearby Flow (MNF) problem with the
complementary cost utility `compCostUtility`, a-posteriori approximation bounds for `W_1`, and the
solution of the Wasserstein projection problem onto `upperBoundedProbSet f` (`1 ≤ p ≤ ∞`) under
standard Lean axioms.

## Main declarations

1. **Truncated cost and `p`-Wasserstein distances**:
   `truncCost`, `truncWassersteinCost`, `truncWassersteinPow`, `truncWasserstein`,
   `truncWassersteinCost_le_discreteWassersteinCost`, `truncWasserstein_le_discreteWasserstein`,
   `truncWasserstein_one_eq_truncWassersteinCost`.
2. **MNF equivalence and a-posteriori error bounds**:
   `complementarity_of_isMaxNearbyFlow_compCost`, `reconstructedResidual`, `reconstructedPlan`,
   `isDiscreteCoupling_reconstructedPlan`, `truncWassersteinCost_eq_sub_nearbyMaxValue`,
   `truncWasserstein_one_eq_sub_nearbyMaxValue`, `truncWassersteinPow_eq_sub_nearbyMaxValue`,
   `truncWassersteinCost_eq_discreteWassersteinCost_of_exists_isMaxNearbyFlow`,
   `truncWasserstein_one_eq_discreteWasserstein_of_exists_isMaxNearbyFlow`,
   `discreteWassersteinCost_sub_truncWassersteinCost_le`,
   `discreteWasserstein_one_sub_truncWasserstein_one_le`, and the relative-error bounds
   `abs_discreteWassersteinCost_sub_truncWassersteinCost_div_le` and
   `abs_discreteWasserstein_one_sub_truncWasserstein_one_div_le`.
3. **Solving the Wasserstein projection problem via MNF**:
   `restrictNearby`, `isWassersteinProjection_one_of_isMaxNearbyFlow`,
   `isWassersteinProjection_one_of_ballFlow`, general-cost and `W_p` projections
   (`discreteWassersteinCost_proj_of_isMaxNearbyFlow`,
   `isWassersteinProjection_ofReal_of_isMaxNearbyFlow`), general `W_{c,∞}` and `PiLp` `W_∞`
   characterizations, and the `W_∞` projection theorem
   (`isGLB_minSaturationThreshold_constUtility_image_upperBoundedProbSet`,
   `isWassersteinProjection_top_of_isMaxNearbyFlow`, `isWassersteinProjection_top_of_ballFlow`).
4. **Non-vacuity witnesses on `threePointSet`**:
   explicit verification of the error bounds, `W_1` projection, `W_∞` projection, and
   non-uniqueness on `threePointSet = {0, 1, 2}`.

## Source correspondence

- `main.tex` (Section 3.2, lines 1117–1520):
  - Truncated norm and `W_p^{(t)}` (Eq. (17)), Remark 1 (Eq. (18)).
  - Theorem 2 (Eqs. (19)–(21) and the unnumbered absolute-error display), Remark 2 (Eq. (22)).
  - Theorem 3 (Eqs. (23)–(26)), Remark 3, Corollary 1 (Eqs. (27)–(28)), and Remark 4.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2508_10589

/-! ### 1. Truncated cost and truncated Wasserstein distances -/

section TruncatedTransport

variable {ι κ α : Type*}

/-- The `t`-truncated cost matrix `(i, j) ↦ min (c i j) t`. -/
def truncCost (c : ι → κ → ℝ) (t : ℝ) : ι → κ → ℝ := fun i j ↦ min (c i j) t

/-- Definitional equation for `truncCost`. -/
theorem truncCost_def (c : ι → κ → ℝ) (t : ℝ) :
    truncCost c t = fun i j ↦ min (c i j) t :=
  rfl

/-- Evaluation of `truncCost`. -/
@[simp, grind =]
theorem truncCost_apply (c : ι → κ → ℝ) (t : ℝ) (i : ι) (j : κ) :
    truncCost c t i j = min (c i j) t :=
  rfl

/-- When both `c` and `t` are nonnegative, `truncCost c t` is entrywise nonnegative. -/
theorem truncCost_nonneg {c : ι → κ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hc : ∀ i j, 0 ≤ c i j)
    (i : ι) (j : κ) : 0 ≤ truncCost c t i j :=
  le_min (hc i j) ht

/-- Every entry of `truncCost c t` is bounded above by `c i j`. -/
theorem truncCost_le (c : ι → κ → ℝ) (t : ℝ) (i : ι) (j : κ) : truncCost c t i j ≤ c i j :=
  min_le_left _ _

/-- Every entry of `truncCost c t` is bounded above by the threshold `t`. -/
theorem truncCost_le_threshold (c : ι → κ → ℝ) (t : ℝ) (i : ι) (j : κ) :
    truncCost c t i j ≤ t :=
  min_le_right _ _

variable [Fintype ι] [Fintype κ]

/-- The optimal discrete transportation cost between `w` and `v` for the `t`-truncated cost
`truncCost c t`. -/
def truncWassersteinCost (c : ι → κ → ℝ) (t : ℝ) (w : ι → ℝ) (v : κ → ℝ) : ℝ :=
  discreteWassersteinCost (truncCost c t) w v

/-- Definitional equation for `truncWassersteinCost`. -/
theorem truncWassersteinCost_def (c : ι → κ → ℝ) (t : ℝ) (w : ι → ℝ) (v : κ → ℝ) :
    truncWassersteinCost c t w v = discreteWassersteinCost (truncCost c t) w v :=
  rfl

/-- Nonnegativity of `truncWassersteinCost` when `t` and `c` are nonnegative. -/
theorem truncWassersteinCost_nonneg {c : ι → κ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hc : ∀ i j, 0 ≤ c i j) (w : ι → ℝ) (v : κ → ℝ) :
    0 ≤ truncWassersteinCost c t w v :=
  discreteWassersteinCost_nonneg (truncCost_nonneg ht hc) w v

/-- Monotonicity of truncation: `truncWassersteinCost c t w v ≤ discreteWassersteinCost c w v`
whenever the transportation polytope is nonempty. -/
theorem truncWassersteinCost_le_discreteWassersteinCost {c : ι → κ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hc : ∀ i j, 0 ≤ c i j) {w : ι → ℝ} {v : κ → ℝ}
    (hne : {W : ι → κ → ℝ | MeasureTheory.IsDiscreteCoupling w v W}.Nonempty) :
    truncWassersteinCost c t w v ≤ discreteWassersteinCost c w v := by
  obtain ⟨W, hW, hWeq⟩ := exists_isDiscreteCoupling_discreteTransportCost_eq c hne
  have hle : discreteTransportCost (truncCost c t) W ≤ discreteTransportCost c W := by
    rw [discreteTransportCost_def, discreteTransportCost_def]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (truncCost_le c t i j) (hW.nonneg i j)
  exact (discreteWassersteinCost_le_of_isDiscreteCoupling (truncCost_nonneg ht hc) hW).trans
    (hle.trans_eq hWeq)

/-- The `p`-th power `(W_p^{(t)})^p(w, v)` of the `t`-truncated `p`-Wasserstein distance on a
pseudometric space. -/
def truncWassersteinPow [PseudoMetricSpace α] (p t : ℝ) (x : ι → α) (y : κ → α)
    (w : ι → ℝ) (v : κ → ℝ) : ℝ :=
  discreteWassersteinCost (fun i j ↦ min (dist (x i) (y j)) t ^ p) w v

/-- Definitional equation for `truncWassersteinPow`. -/
theorem truncWassersteinPow_def [PseudoMetricSpace α] (p t : ℝ) (x : ι → α) (y : κ → α)
    (w : ι → ℝ) (v : κ → ℝ) :
    truncWassersteinPow p t x y w v =
      discreteWassersteinCost (fun i j ↦ min (dist (x i) (y j)) t ^ p) w v :=
  rfl

/-- Nonnegativity of `truncWassersteinPow` for `0 ≤ t`. -/
theorem truncWassersteinPow_nonneg [PseudoMetricSpace α] (p : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (x : ι → α) (y : κ → α) (w : ι → ℝ) (v : κ → ℝ) :
    0 ≤ truncWassersteinPow p t x y w v :=
  discreteWassersteinCost_nonneg (fun _ _ ↦ Real.rpow_nonneg (le_min dist_nonneg ht) p) w v

/-- Rewrites `truncWassersteinPow p t` as `truncWassersteinCost` at threshold `t ^ p` for
`0 ≤ p` and `0 ≤ t`. -/
theorem truncWassersteinPow_eq_truncWassersteinCost [PseudoMetricSpace α] {p t : ℝ} (hp : 0 ≤ p)
    (ht : 0 ≤ t) (x : ι → α) (y : κ → α) (w : ι → ℝ) (v : κ → ℝ) :
    truncWassersteinPow p t x y w v =
      truncWassersteinCost (fun i j ↦ dist (x i) (y j) ^ p) (t ^ p) w v := by
  rw [truncWassersteinPow_def, truncWassersteinCost_def]
  congr 1
  ext i j
  rw [truncCost_apply]
  rcases le_total (dist (x i) (y j)) t with hle | hle
  · rw [min_eq_left hle, min_eq_left (Real.rpow_le_rpow dist_nonneg hle hp)]
  · rw [min_eq_right hle, min_eq_right (Real.rpow_le_rpow ht hle hp)]

/-- The `t`-truncated `p`-Wasserstein distance `W_p^{(t)}(w, v)`. -/
def truncWasserstein [PseudoMetricSpace α] (p t : ℝ) (x : ι → α) (y : κ → α)
    (w : ι → ℝ) (v : κ → ℝ) : ℝ :=
  truncWassersteinPow p t x y w v ^ (1 / p)

/-- Definitional equation for `truncWasserstein`. -/
theorem truncWasserstein_def [PseudoMetricSpace α] (p t : ℝ) (x : ι → α) (y : κ → α)
    (w : ι → ℝ) (v : κ → ℝ) :
    truncWasserstein p t x y w v = truncWassersteinPow p t x y w v ^ (1 / p) :=
  rfl

/-- Nonnegativity of `truncWasserstein` for `0 ≤ t`. -/
theorem truncWasserstein_nonneg [PseudoMetricSpace α] (p : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (x : ι → α) (y : κ → α) (w : ι → ℝ) (v : κ → ℝ) :
    0 ≤ truncWasserstein p t x y w v :=
  Real.rpow_nonneg (truncWassersteinPow_nonneg p ht x y w v) (1 / p)

/-- For `0 ≤ t`, `truncWasserstein 1 t` equals `truncWassersteinCost` for `dist`. -/
theorem truncWasserstein_one_eq_truncWassersteinCost [PseudoMetricSpace α] {t : ℝ} (ht : 0 ≤ t)
    (x : ι → α) (y : κ → α) (w : ι → ℝ) (v : κ → ℝ) :
    truncWasserstein 1 t x y w v = truncWassersteinCost (fun i j ↦ dist (x i) (y j)) t w v := by
  rw [truncWasserstein_def, truncWassersteinPow_eq_truncWassersteinCost zero_le_one ht]
  simp

/-- For `0 ≤ t`, `discreteWasserstein 1` equals `discreteWassersteinCost` for `dist`. -/
theorem discreteWasserstein_one_eq_discreteWassersteinCost [PseudoMetricSpace α]
    (x : ι → α) (y : κ → α) (w : ι → ℝ) (v : κ → ℝ) :
    discreteWasserstein 1 x y w v = discreteWassersteinCost (fun i j ↦ dist (x i) (y j)) w v := by
  rw [discreteWasserstein_def, discreteWassersteinPow_def]
  simp

/-- Truncated Wasserstein distance is bounded above by the untruncated `p`-Wasserstein distance
for `0 ≤ p` and `0 ≤ t`. -/
theorem truncWasserstein_le_discreteWasserstein [PseudoMetricSpace α] {p t : ℝ} (hp : 0 ≤ p)
    (ht : 0 ≤ t) (x : ι → α) (y : κ → α) {w : ι → ℝ} {v : κ → ℝ}
    (hne : {W : ι → κ → ℝ | MeasureTheory.IsDiscreteCoupling w v W}.Nonempty) :
    truncWasserstein p t x y w v ≤ discreteWasserstein p x y w v := by
  rw [truncWasserstein_def, discreteWasserstein_def]
  refine Real.rpow_le_rpow (truncWassersteinPow_nonneg p ht x y w v) ?_ (by positivity)
  rw [truncWassersteinPow_eq_truncWassersteinCost hp ht, discreteWassersteinPow_def]
  exact truncWassersteinCost_le_discreteWassersteinCost (Real.rpow_nonneg ht p)
    (fun _ _ ↦ Real.rpow_nonneg dist_nonneg p) hne

end TruncatedTransport

/-! ### 2. Complementary slackness, MNF equivalence, and a-posteriori error bounds -/

section EquivalenceAndErrorBounds

variable {ι κ α : Type*} [Fintype ι] [Fintype κ]

/-- **Complementary slackness** for an optimal nearby flow under `compCostUtility`: whenever
`c i j < t`, either the `j`-th column marginal `ν j` or the `i`-th row marginal `μ i` is
saturated. -/
theorem complementarity_of_isMaxNearbyFlow_compCost {c : ι → κ → ℝ} {t : ℝ} {μ : ι → ℝ}
    {ν : κ → ℝ} {η : ι → κ → ℝ} (hη : IsMaxNearbyFlow c t (compCostUtility c t) μ ν η)
    {i : ι} {j : κ} (hlt : c i j < t) :
    ∑ i', η i' j = ν j ∨ ∑ j', η i j' = μ i := by
  classical
  by_contra hnot
  push Not at hnot
  have hcol : ∑ i', η i' j < ν j := lt_of_le_of_ne (hη.isNearbyFlow.sum_fst_le j) hnot.1
  have hrow : ∑ j', η i j' < μ i := lt_of_le_of_ne (hη.isNearbyFlow.sum_snd_le i) hnot.2
  let m : ℝ := min (ν j - ∑ i', η i' j) (μ i - ∑ j', η i j')
  let ε : ℝ := m / 2
  have hm_pos : 0 < m := lt_min (sub_pos.2 hcol) (sub_pos.2 hrow)
  have hε_pos : 0 < ε := half_pos hm_pos
  have hε_col : ε ≤ ν j - ∑ a, η a j := (half_le_self hm_pos.le).trans (min_le_left _ _)
  have hε_row : ε ≤ μ i - ∑ b, η i b := (half_le_self hm_pos.le).trans (min_le_right _ _)
  let η' : ι → κ → ℝ := fun a b ↦ if a = i ∧ b = j then η a b + ε else η a b
  have hη'_flow : IsNearbyFlow c t μ ν η' := by
    refine ⟨fun a b ↦ ?_, fun a b hgt ↦ ?_, fun b ↦ ?_, fun a ↦ ?_⟩
    · dsimp only [η']; split_ifs <;> [exact add_nonneg (hη.isNearbyFlow.nonneg a b) hε_pos.le;
        exact hη.isNearbyFlow.nonneg a b]
    · dsimp only [η']; split_ifs with hab
      · rcases hab with ⟨rfl, rfl⟩; exact absurd hlt (not_lt_of_ge hgt.le)
      · exact hη.isNearbyFlow.eq_zero_of_lt hgt
    · by_cases hbj : b = j
      · have hsum : ∑ a, η' a b = (∑ a, η a b) + ε := by
          have hpt : ∀ a, η' a b = η a b + (if a = i then ε else 0) := fun a ↦ by
            dsimp only [η']; split_ifs with h1 h2 <;> simp_all
          simp [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']
        rw [hsum, hbj]; linarith
      · simpa [η', hbj] using hη.isNearbyFlow.sum_fst_le b
    · by_cases hai : a = i
      · have hsum : ∑ b, η' a b = (∑ b, η a b) + ε := by
          have hpt : ∀ b, η' a b = η a b + (if b = j then ε else 0) := fun b ↦ by
            dsimp only [η']; split_ifs with h1 h2 <;> simp_all
          simp [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']
        rw [hsum, hai]; linarith
      · simpa [η', hai] using hη.isNearbyFlow.sum_snd_le a
  have hobj_lt : nearbyObjective c t (compCostUtility c t) η <
      nearbyObjective c t (compCostUtility c t) η' := by
    rw [nearbyObjective_eq_sum_of_isNearbyFlow hη.isNearbyFlow,
      nearbyObjective_eq_sum_of_isNearbyFlow hη'_flow]
    have hdiff : ∑ a, ∑ b, compCostUtility c t a b * η' a b =
        (∑ a, ∑ b, compCostUtility c t a b * η a b) + ε * (t - c i j) := by
      have hterm : ∀ a b, compCostUtility c t a b * η' a b = compCostUtility c t a b * η a b +
          (if a = i then (if b = j then ε * (t - c i j) else 0) else 0) := fun a b ↦ by
        by_cases ha : a = i <;> by_cases hb : b = j <;>
          simp [η', compCostUtility_apply, ha, hb, mul_add, mul_comm]
      simp_rw [hterm, Finset.sum_add_distrib]
      simp [Finset.sum_ite_eq']
    rw [hdiff]
    linarith [mul_pos hε_pos (sub_pos.2 hlt)]
  exact not_le_of_gt hobj_lt (hη.le_objective hη'_flow)

/-- Pseudometric specialization of complementary slackness for `compCostUtility`. -/
theorem complementarity_dist_of_isMaxNearbyFlow_compCost [PseudoMetricSpace α] (x : ι → α)
    (y : κ → α) {t : ℝ} {μ : ι → ℝ} {ν : κ → ℝ} {η : ι → κ → ℝ}
    (hη : IsMaxNearbyFlow (fun i j ↦ dist (x i) (y j)) t
      (compCostUtility (fun i j ↦ dist (x i) (y j)) t) μ ν η)
    {i : ι} {j : κ} (hlt : dist (x i) (y j) < t) :
    ∑ i', η i' j = ν j ∨ ∑ j', η i j' = μ i :=
  complementarity_of_isMaxNearbyFlow_compCost hη hlt

/-- The independent faraway residual kernel
`(μ i - ∑ j', η i j') * (ν j - ∑ i', η i' j) / (1 - matrixMass η)`. -/
def reconstructedResidual (μ : ι → ℝ) (ν : κ → ℝ) (η : ι → κ → ℝ) (i : ι) (j : κ) : ℝ :=
  (μ i - ∑ j', η i j') * (ν j - ∑ i', η i' j) / (1 - matrixMass η)

/-- Definitional equation for `reconstructedResidual`. -/
theorem reconstructedResidual_def (μ : ι → ℝ) (ν : κ → ℝ) (η : ι → κ → ℝ) (i : ι) (j : κ) :
    reconstructedResidual μ ν η i j =
      (μ i - ∑ j', η i j') * (ν j - ∑ i', η i' j) / (1 - matrixMass η) :=
  rfl

/-- The reconstructed transportation plan `η + reconstructedResidual μ ν η`. -/
def reconstructedPlan (μ : ι → ℝ) (ν : κ → ℝ) (η : ι → κ → ℝ) : ι → κ → ℝ :=
  fun i j ↦ η i j + reconstructedResidual μ ν η i j

/-- Definitional equation for `reconstructedPlan`. -/
theorem reconstructedPlan_def (μ : ι → ℝ) (ν : κ → ℝ) (η : ι → κ → ℝ) :
    reconstructedPlan μ ν η = fun i j ↦ η i j + reconstructedResidual μ ν η i j :=
  rfl

/-- Nonnegativity of `reconstructedResidual` for any nearby flow with `matrixMass η < 1`. -/
theorem reconstructedResidual_nonneg {c : ι → κ → ℝ} {t : ℝ} {μ : ι → ℝ} {ν : κ → ℝ}
    {η : ι → κ → ℝ} (hη : IsNearbyFlow c t μ ν η) (hmass : matrixMass η < 1) (i : ι) (j : κ) :
    0 ≤ reconstructedResidual μ ν η i j := by
  rw [reconstructedResidual_def]
  exact div_nonneg
    (mul_nonneg (sub_nonneg.2 (hη.sum_snd_le i)) (sub_nonneg.2 (hη.sum_fst_le j)))
    (sub_pos.2 hmass).le

/-- The total mass of `reconstructedResidual μ ν η` equals `1 - matrixMass η` for weight vectors
`μ` and `ν` whenever `matrixMass η < 1`. -/
theorem sum_reconstructedResidual {μ : ι → ℝ} {ν : κ → ℝ} {η : ι → κ → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) (hν : MeasureTheory.IsWeightVec ν)
    (hmass : matrixMass η < 1) :
    ∑ i, ∑ j, reconstructedResidual μ ν η i j = 1 - matrixMass η := by
  have hcol : ∑ j, (ν j - ∑ i', η i' j) = 1 - matrixMass η := by
    rw [Finset.sum_sub_distrib, hν.sum_eq_one, Finset.sum_comm, matrixMass_def]
  have hrow : ∑ i, (μ i - ∑ j', η i j') = 1 - matrixMass η := by
    rw [Finset.sum_sub_distrib, hμ.sum_eq_one, matrixMass_def]
  simp_rw [reconstructedResidual_def, ← Finset.sum_div, ← Finset.mul_sum, hcol, ← Finset.sum_mul,
    hrow]
  exact mul_div_cancel_right₀ _ (sub_pos.2 hmass).ne'

/-- The reconstructed plan `η + reconstructedResidual μ ν η` is a valid discrete coupling between
`μ` and `ν`. -/
theorem isDiscreteCoupling_reconstructedPlan {c : ι → κ → ℝ} {t : ℝ} {μ : ι → ℝ} {ν : κ → ℝ}
    {η : ι → κ → ℝ} (hη : IsNearbyFlow c t μ ν η) (hμ : MeasureTheory.IsWeightVec μ)
    (hν : MeasureTheory.IsWeightVec ν) (hmass : matrixMass η < 1) :
    MeasureTheory.IsDiscreteCoupling μ ν (reconstructedPlan μ ν η) := by
  have hden : 1 - matrixMass η ≠ 0 := (sub_pos.2 hmass).ne'
  have hrow : ∑ i, (μ i - ∑ j', η i j') = 1 - matrixMass η := by
    rw [Finset.sum_sub_distrib, hμ.sum_eq_one, matrixMass_def]
  have hcol : ∑ j, (ν j - ∑ i', η i' j) = 1 - matrixMass η := by
    rw [Finset.sum_sub_distrib, hν.sum_eq_one, Finset.sum_comm, matrixMass_def]
  refine ⟨fun i j ↦ add_nonneg (hη.nonneg i j) (reconstructedResidual_nonneg hη hmass i j),
    fun i ↦ ?_, fun j ↦ ?_⟩
  · simp_rw [reconstructedPlan_def, Finset.sum_add_distrib, reconstructedResidual_def,
      ← Finset.sum_div, ← Finset.mul_sum, hcol, mul_div_cancel_right₀ _ hden]; ring
  · simp_rw [reconstructedPlan_def, Finset.sum_add_distrib, reconstructedResidual_def,
      ← Finset.sum_div, ← Finset.sum_mul, hrow, mul_comm (1 - matrixMass η),
      mul_div_cancel_right₀ _ hden]; ring

private lemma reconstructedResidual_eq_zero_of_lt {c : ι → κ → ℝ} {t : ℝ} {μ : ι → ℝ}
    {ν : κ → ℝ} {η : ι → κ → ℝ} (hη : IsMaxNearbyFlow c t (compCostUtility c t) μ ν η)
    {i : ι} {j : κ} (hlt : c i j < t) :
    reconstructedResidual μ ν η i j = 0 := by
  rw [reconstructedResidual_def]
  rcases complementarity_of_isMaxNearbyFlow_compCost hη hlt with hcol | hrow
  · simp [hcol]
  · simp [hrow]

private lemma sum_cost_mul_nearbyFlow {c : ι → κ → ℝ} {t : ℝ} {μ : ι → ℝ} {ν : κ → ℝ}
    {η : ι → κ → ℝ} (hη : IsNearbyFlow c t μ ν η) :
    ∑ i, ∑ j, c i j * η i j =
      t * matrixMass η - nearbyObjective c t (compCostUtility c t) η := by
  rw [nearbyObjective_eq_sum_of_isNearbyFlow hη, matrixMass_def, Finset.mul_sum]
  simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [compCostUtility_apply]
  ring

private lemma discreteTransportCost_truncCost_reconstructedPlan {c : ι → κ → ℝ} {t : ℝ}
    {μ : ι → ℝ} {ν : κ → ℝ} {η : ι → κ → ℝ}
    (hη : IsMaxNearbyFlow c t (compCostUtility c t) μ ν η)
    (hμ : MeasureTheory.IsWeightVec μ) (hν : MeasureTheory.IsWeightVec ν)
    (hmass : matrixMass η < 1) :
    discreteTransportCost (truncCost c t) (reconstructedPlan μ ν η) =
      t - nearbyObjective c t (compCostUtility c t) η := by
  rw [discreteTransportCost_def]
  have hterm : ∀ i j,
      truncCost c t i j * reconstructedPlan μ ν η i j =
        c i j * η i j + t * reconstructedResidual μ ν η i j := fun i j ↦ by
    rw [reconstructedPlan_def, mul_add, truncCost_apply]
    congr 1
    · rcases le_or_gt (c i j) t with hle | hlt
      · rw [min_eq_left hle]
      · rw [hη.isNearbyFlow.eq_zero_of_lt hlt, mul_zero, mul_zero]
    · rcases lt_or_ge (c i j) t with hlt | hle
      · rw [reconstructedResidual_eq_zero_of_lt hη hlt, mul_zero, mul_zero]
      · rw [min_eq_right hle]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_reconstructedResidual hμ hν hmass, sum_cost_mul_nearbyFlow hη.isNearbyFlow]
  ring

/-- **MNF characterization of truncated transport cost.** For `0 ≤ t`, nonnegative ground cost
`c`, and weight vectors `μ` and `ν`, `truncWassersteinCost c t μ ν` equals `t` minus the optimal
value of the Maximum Nearby Flow problem under `compCostUtility c t`. -/
theorem truncWassersteinCost_eq_sub_nearbyMaxValue {c : ι → κ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hc : ∀ i j, 0 ≤ c i j) {μ : ι → ℝ} {ν : κ → ℝ} (hμ : MeasureTheory.IsWeightVec μ)
    (hν : MeasureTheory.IsWeightVec ν) :
    truncWassersteinCost c t μ ν = t - nearbyMaxValue c t (compCostUtility c t) μ ν := by
  refine le_antisymm ?_ ?_
  · obtain ⟨η, hη⟩ := exists_isMaxNearbyFlow c t (compCostUtility c t) hμ.nonneg hν.nonneg
    rw [← hη.nearbyObjective_eq]
    rcases lt_or_eq_of_le (hη.isNearbyFlow.sum_le_one hμ) with hlt | heq
    · have hmass : matrixMass η < 1 := by rwa [matrixMass_def]
      refine (discreteWassersteinCost_le_of_isDiscreteCoupling (truncCost_nonneg ht hc)
        (isDiscreteCoupling_reconstructedPlan hη.isNearbyFlow hμ hν hmass)).trans_eq ?_
      exact discreteTransportCost_truncCost_reconstructedPlan hη hμ hν hmass
    · have hηcoup : MeasureTheory.IsDiscreteCoupling μ ν η :=
        hη.isNearbyFlow.isDiscreteCoupling_of_sum_eq_one hμ hν heq
      refine (discreteWassersteinCost_le_of_isDiscreteCoupling (truncCost_nonneg ht hc)
        hηcoup).trans_eq ?_
      have hterm : ∀ i j, truncCost c t i j * η i j = c i j * η i j := fun i j ↦ by
        rw [truncCost_apply]
        rcases le_or_gt (c i j) t with hle | hlt
        · rw [min_eq_left hle]
        · rw [hη.isNearbyFlow.eq_zero_of_lt hlt, mul_zero, mul_zero]
      rw [discreteTransportCost_def]
      simp_rw [hterm, sum_cost_mul_nearbyFlow hη.isNearbyFlow, matrixMass_def, heq, mul_one]
  · obtain ⟨W, hW, hWeq⟩ := exists_isDiscreteCoupling_discreteTransportCost_eq
      (truncCost c t) (nonempty_setOf_isDiscreteCoupling hμ hν)
    let η : ι → κ → ℝ := fun i j ↦ if c i j ≤ t then W i j else 0
    have hη_flow : IsNearbyFlow c t μ ν η := by
      refine ⟨fun i j ↦ ?_, fun i j hlt ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
      · dsimp only [η]; split_ifs <;> [exact hW.nonneg i j; exact le_rfl]
      · simp [η, not_le.2 hlt]
      · refine (Finset.sum_le_sum fun i _ ↦ ?_).trans (hW.sum_fst j).le
        dsimp only [η]; split_ifs <;> [exact le_rfl; exact hW.nonneg i j]
      · refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (hW.sum_snd i).le
        dsimp only [η]; split_ifs <;> [exact le_rfl; exact hW.nonneg i j]
    have hle := nearbyObjective_le_nearbyMaxValue (s := compCostUtility c t) hη_flow
    have heq_cost :
        t - nearbyObjective c t (compCostUtility c t) η =
          discreteTransportCost (truncCost c t) W := by
      rw [nearbyObjective_eq_sum_ite, discreteTransportCost_def]
      have hsum1 : ∑ i, ∑ j, W i j = 1 := hW.sum_sum_eq_one hμ
      calc
        t - ∑ i, ∑ j, (if c i j ≤ t then compCostUtility c t i j * η i j else 0)
            = t * ∑ i, ∑ j, W i j -
                ∑ i, ∑ j, (if c i j ≤ t then (t - c i j) * W i j else 0) := by
              rw [hsum1, mul_one]
              congr 1
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              dsimp only [η]
              split_ifs with h <;> simp
        _ = ∑ i, ∑ j, (t * W i j - if c i j ≤ t then (t - c i j) * W i j else 0) := by
              rw [Finset.mul_sum]
              simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        _ = ∑ i, ∑ j, truncCost c t i j * W i j := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [truncCost_apply]
              split_ifs with h
              · rw [min_eq_left h]; ring
              · rw [min_eq_right (not_le.1 h).le]; ring
    rw [truncWassersteinCost_def, ← hWeq, ← heq_cost]
    linarith

/-- Specialization of the MNF equivalence to `truncWasserstein 1`. -/
theorem truncWasserstein_one_eq_sub_nearbyMaxValue [PseudoMetricSpace α] {t : ℝ} (ht : 0 ≤ t)
    (x : ι → α) (y : κ → α) {μ : ι → ℝ} {ν : κ → ℝ} (hμ : MeasureTheory.IsWeightVec μ)
    (hν : MeasureTheory.IsWeightVec ν) :
    truncWasserstein 1 t x y μ ν =
      t - nearbyMaxValue (fun i j ↦ dist (x i) (y j)) t
        (compCostUtility (fun i j ↦ dist (x i) (y j)) t) μ ν := by
  rw [truncWasserstein_one_eq_truncWassersteinCost ht]
  exact truncWassersteinCost_eq_sub_nearbyMaxValue ht (fun _ _ ↦ dist_nonneg) hμ hν

/-- MNF equivalence for `truncWassersteinPow p` (`0 < p`). -/
theorem truncWassersteinPow_eq_sub_nearbyMaxValue [PseudoMetricSpace α] {p t : ℝ} (hp : 0 < p)
    (ht : 0 ≤ t) (x : ι → α) (y : κ → α) {μ : ι → ℝ} {ν : κ → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) (hν : MeasureTheory.IsWeightVec ν) :
    truncWassersteinPow p t x y μ ν =
      t ^ p - nearbyMaxValue (fun i j ↦ dist (x i) (y j) ^ p) (t ^ p)
        (compCostUtility (fun i j ↦ dist (x i) (y j) ^ p) (t ^ p)) μ ν := by
  rw [truncWassersteinPow_eq_truncWassersteinCost hp.le ht]
  exact truncWassersteinCost_eq_sub_nearbyMaxValue (Real.rpow_nonneg ht p)
    (fun _ _ ↦ Real.rpow_nonneg dist_nonneg p) hμ hν

/-- MNF equivalence for `truncWasserstein p` (`0 < p`). -/
theorem truncWasserstein_eq_sub_nearbyMaxValue [PseudoMetricSpace α] {p t : ℝ} (hp : 0 < p)
    (ht : 0 ≤ t) (x : ι → α) (y : κ → α) {μ : ι → ℝ} {ν : κ → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) (hν : MeasureTheory.IsWeightVec ν) :
    truncWasserstein p t x y μ ν =
      (t ^ p - nearbyMaxValue (fun i j ↦ dist (x i) (y j) ^ p) (t ^ p)
        (compCostUtility (fun i j ↦ dist (x i) (y j) ^ p) (t ^ p)) μ ν) ^ (1 / p) := by
  rw [truncWasserstein_def, truncWassersteinPow_eq_sub_nearbyMaxValue hp ht x y hμ hν]

/-- **Exactness under unit-mass optimal nearby flow (general cost).** If an optimal nearby flow
under `compCostUtility c t` has total mass `1`, then `truncWassersteinCost c t μ ν` equals
`discreteWassersteinCost c μ ν`. -/
theorem truncWassersteinCost_eq_discreteWassersteinCost_of_exists_isMaxNearbyFlow
    {c : ι → κ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hc : ∀ i j, 0 ≤ c i j) {μ : ι → ℝ} {ν : κ → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) (hν : MeasureTheory.IsWeightVec ν)
    (hex : ∃ η, IsMaxNearbyFlow c t (compCostUtility c t) μ ν η ∧ matrixMass η = 1) :
    truncWassersteinCost c t μ ν = discreteWassersteinCost c μ ν := by
  obtain ⟨η, hη, hmass⟩ := hex
  have hηcoup : MeasureTheory.IsDiscreteCoupling μ ν η :=
    hη.isNearbyFlow.isDiscreteCoupling_of_sum_eq_one hμ hν (by rwa [← matrixMass_def])
  refine le_antisymm
    (truncWassersteinCost_le_discreteWassersteinCost ht hc
      (nonempty_setOf_isDiscreteCoupling hμ hν))
    ?_
  calc
    discreteWassersteinCost c μ ν ≤ discreteTransportCost c η :=
      discreteWassersteinCost_le_of_isDiscreteCoupling hc hηcoup
    _ = t - nearbyObjective c t (compCostUtility c t) η := by
      rw [discreteTransportCost_def, sum_cost_mul_nearbyFlow hη.isNearbyFlow, hmass, mul_one]
    _ = t - nearbyMaxValue c t (compCostUtility c t) μ ν := by
      rw [hη.nearbyObjective_eq]
    _ = truncWassersteinCost c t μ ν :=
      (truncWassersteinCost_eq_sub_nearbyMaxValue ht hc hμ hν).symm

/-- **Exactness under unit-mass optimal nearby flow (`W_1`).** If an optimal nearby flow under
`compCostUtility` has total mass `1`, then `truncWasserstein 1 t x y μ ν` equals
`discreteWasserstein 1 x y μ ν`. -/
theorem truncWasserstein_one_eq_discreteWasserstein_of_exists_isMaxNearbyFlow
    [PseudoMetricSpace α] {t : ℝ} (ht : 0 ≤ t) (x : ι → α) (y : κ → α)
    {μ : ι → ℝ} {ν : κ → ℝ} (hμ : MeasureTheory.IsWeightVec μ) (hν : MeasureTheory.IsWeightVec ν)
    (hex : ∃ η, IsMaxNearbyFlow (fun i j ↦ dist (x i) (y j)) t
      (compCostUtility (fun i j ↦ dist (x i) (y j)) t) μ ν η ∧ matrixMass η = 1) :
    truncWasserstein 1 t x y μ ν = discreteWasserstein 1 x y μ ν := by
  rw [truncWasserstein_one_eq_truncWassersteinCost ht,
    discreteWasserstein_one_eq_discreteWassersteinCost]
  exact truncWassersteinCost_eq_discreteWassersteinCost_of_exists_isMaxNearbyFlow
    ht (fun _ _ ↦ dist_nonneg) hμ hν hex

/-- **A-posteriori absolute error bound (general cost).** For any optimal nearby flow `η` under
`compCostUtility c t` with `matrixMass η < 1`, the truncation error
`discreteWassersteinCost c μ ν - truncWassersteinCost c t μ ν` is bounded above by the residual
excess-cost sum. -/
theorem discreteWassersteinCost_sub_truncWassersteinCost_le {c : ι → κ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hc : ∀ i j, 0 ≤ c i j) {μ : ι → ℝ} {ν : κ → ℝ} (hμ : MeasureTheory.IsWeightVec μ)
    (hν : MeasureTheory.IsWeightVec ν) {η : ι → κ → ℝ}
    (hη : IsMaxNearbyFlow c t (compCostUtility c t) μ ν η) (hmass : matrixMass η < 1) :
    discreteWassersteinCost c μ ν - truncWassersteinCost c t μ ν ≤
      ∑ i, ∑ j, max (c i j - t) 0 *
        ((μ i - ∑ j', η i j') * (ν j - ∑ i', η i' j) / (1 - matrixMass η)) := by
  have hπ : MeasureTheory.IsDiscreteCoupling μ ν (reconstructedPlan μ ν η) :=
    isDiscreteCoupling_reconstructedPlan hη.isNearbyFlow hμ hν hmass
  have hsplit : ∀ i j,
      c i j * reconstructedPlan μ ν η i j =
        max (c i j - t) 0 * reconstructedResidual μ ν η i j +
          truncCost c t i j * reconstructedPlan μ ν η i j := fun i j ↦ by
    rw [reconstructedPlan_def, truncCost_apply]
    rcases le_or_gt (c i j) t with hle | hlt
    · rw [max_eq_right (sub_nonpos.2 hle), min_eq_left hle, zero_mul, zero_add]
    · dsimp only
      rw [max_eq_left (sub_nonneg.2 hlt.le), min_eq_right hlt.le,
        hη.isNearbyFlow.eq_zero_of_lt hlt, zero_add]
      ring
  have hle_cost :
      discreteWassersteinCost c μ ν ≤
        (∑ i, ∑ j, max (c i j - t) 0 * reconstructedResidual μ ν η i j) +
          truncWassersteinCost c t μ ν := by
    refine (discreteWassersteinCost_le_of_isDiscreteCoupling hc hπ).trans_eq ?_
    rw [discreteTransportCost_def]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    rw [← discreteTransportCost_def,
      discreteTransportCost_truncCost_reconstructedPlan hη hμ hν hmass,
      hη.nearbyObjective_eq, truncWassersteinCost_eq_sub_nearbyMaxValue ht hc hμ hν]
  have hrw :
      (∑ i, ∑ j, max (c i j - t) 0 * reconstructedResidual μ ν η i j) =
        ∑ i, ∑ j, max (c i j - t) 0 *
          ((μ i - ∑ j', η i j') * (ν j - ∑ i', η i' j) / (1 - matrixMass η)) := by
    simp_rw [reconstructedResidual_def]
  linarith

/-- **A-posteriori absolute error bound (`W_1`).** For any optimal nearby flow `η` under
`compCostUtility` with `matrixMass η < 1`, bounds `W_1(μ, ν) - W_1^{(t)}(μ, ν)`. -/
theorem discreteWasserstein_one_sub_truncWasserstein_one_le [PseudoMetricSpace α] {t : ℝ}
    (ht : 0 ≤ t) (x : ι → α) (y : κ → α) {μ : ι → ℝ} {ν : κ → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) (hν : MeasureTheory.IsWeightVec ν) {η : ι → κ → ℝ}
    (hη : IsMaxNearbyFlow (fun i j ↦ dist (x i) (y j)) t
      (compCostUtility (fun i j ↦ dist (x i) (y j)) t) μ ν η)
    (hmass : matrixMass η < 1) :
    discreteWasserstein 1 x y μ ν - truncWasserstein 1 t x y μ ν ≤
      ∑ i, ∑ j, max (dist (x i) (y j) - t) 0 *
        ((μ i - ∑ j', η i j') * (ν j - ∑ i', η i' j) / (1 - matrixMass η)) := by
  rw [discreteWasserstein_one_eq_discreteWassersteinCost,
    truncWasserstein_one_eq_truncWassersteinCost ht]
  exact discreteWassersteinCost_sub_truncWassersteinCost_le ht (fun _ _ ↦ dist_nonneg)
    hμ hν hη hmass

/-- **A-posteriori relative error bound (general cost).** Guarded by
`0 < truncWassersteinCost c t μ ν`, bounds
`|W_c(μ, ν) - W_c^{(t)}(μ, ν)| / W_c(μ, ν)`. -/
theorem abs_discreteWassersteinCost_sub_truncWassersteinCost_div_le {c : ι → κ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hc : ∀ i j, 0 ≤ c i j) {μ : ι → ℝ} {ν : κ → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) (hν : MeasureTheory.IsWeightVec ν)
    (htpos : 0 < truncWassersteinCost c t μ ν) {η : ι → κ → ℝ}
    (hη : IsMaxNearbyFlow c t (compCostUtility c t) μ ν η) (hmass : matrixMass η < 1) :
    |discreteWassersteinCost c μ ν - truncWassersteinCost c t μ ν| /
        discreteWassersteinCost c μ ν ≤
      (∑ i, ∑ j, max (c i j - t) 0 * ((μ i - ∑ j', η i j') * (ν j - ∑ i', η i' j))) /
        ((1 - matrixMass η) * truncWassersteinCost c t μ ν) := by
  have hle_w : truncWassersteinCost c t μ ν ≤ discreteWassersteinCost c μ ν :=
    truncWassersteinCost_le_discreteWassersteinCost ht hc
      (nonempty_setOf_isDiscreteCoupling hμ hν)
  have hwpos : 0 < discreteWassersteinCost c μ ν := lt_of_lt_of_le htpos hle_w
  have hden_pos : 0 < 1 - matrixMass η := sub_pos.2 hmass
  have hnum_nonneg :
      0 ≤ ∑ i, ∑ j, max (c i j - t) 0 * ((μ i - ∑ j', η i j') * (ν j - ∑ i', η i' j)) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (le_max_right _ _)
        (mul_nonneg (sub_nonneg.2 (hη.isNearbyFlow.sum_snd_le i))
          (sub_nonneg.2 (hη.isNearbyFlow.sum_fst_le j)))
  have habs :
      |discreteWassersteinCost c μ ν - truncWassersteinCost c t μ ν| =
        discreteWassersteinCost c μ ν - truncWassersteinCost c t μ ν :=
    abs_of_nonneg (sub_nonneg.2 hle_w)
  have hrhs_eq :
      ∑ i, ∑ j, max (c i j - t) 0 *
          ((μ i - ∑ j', η i j') * (ν j - ∑ i', η i' j) / (1 - matrixMass η)) =
        (∑ i, ∑ j, max (c i j - t) 0 * ((μ i - ∑ j', η i j') * (ν j - ∑ i', η i' j))) /
          (1 - matrixMass η) := by
    simp_rw [mul_div_assoc', ← Finset.sum_div]
  have hstep1 := discreteWassersteinCost_sub_truncWassersteinCost_le ht hc hμ hν hη hmass
  rw [habs]
  calc
    (discreteWassersteinCost c μ ν - truncWassersteinCost c t μ ν) /
        discreteWassersteinCost c μ ν
        ≤ ((∑ i, ∑ j, max (c i j - t) 0 * ((μ i - ∑ j', η i j') * (ν j - ∑ i', η i' j))) /
            (1 - matrixMass η)) / discreteWassersteinCost c μ ν := by
          rw [← hrhs_eq]
          exact div_le_div_of_nonneg_right hstep1 hwpos.le
    _ = (∑ i, ∑ j, max (c i j - t) 0 * ((μ i - ∑ j', η i j') * (ν j - ∑ i', η i' j))) /
          ((1 - matrixMass η) * discreteWassersteinCost c μ ν) := by
          rw [div_div]
    _ ≤ (∑ i, ∑ j, max (c i j - t) 0 * ((μ i - ∑ j', η i j') * (ν j - ∑ i', η i' j))) /
          ((1 - matrixMass η) * truncWassersteinCost c t μ ν) := by
          refine div_le_div_of_nonneg_left hnum_nonneg (mul_pos hden_pos htpos) ?_
          exact mul_le_mul_of_nonneg_left hle_w hden_pos.le

/-- **A-posteriori relative error bound (`W_1`).** Guarded by `0 < truncWasserstein 1 t x y μ ν`,
bounds `|W_1(μ, ν) - W_1^{(t)}(μ, ν)| / W_1(μ, ν)`. -/
theorem abs_discreteWasserstein_one_sub_truncWasserstein_one_div_le [PseudoMetricSpace α] {t : ℝ}
    (ht : 0 ≤ t) (x : ι → α) (y : κ → α) {μ : ι → ℝ} {ν : κ → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) (hν : MeasureTheory.IsWeightVec ν)
    (htpos : 0 < truncWasserstein 1 t x y μ ν) {η : ι → κ → ℝ}
    (hη : IsMaxNearbyFlow (fun i j ↦ dist (x i) (y j)) t
      (compCostUtility (fun i j ↦ dist (x i) (y j)) t) μ ν η)
    (hmass : matrixMass η < 1) :
    |discreteWasserstein 1 x y μ ν - truncWasserstein 1 t x y μ ν| /
        discreteWasserstein 1 x y μ ν ≤
      (∑ i, ∑ j, max (dist (x i) (y j) - t) 0 *
          ((μ i - ∑ j', η i j') * (ν j - ∑ i', η i' j))) /
        ((1 - matrixMass η) * truncWasserstein 1 t x y μ ν) := by
  rw [truncWasserstein_one_eq_truncWassersteinCost ht] at htpos
  rw [discreteWasserstein_one_eq_discreteWassersteinCost,
    truncWasserstein_one_eq_truncWassersteinCost ht]
  exact abs_discreteWassersteinCost_sub_truncWassersteinCost_div_le ht (fun _ _ ↦ dist_nonneg)
    hμ hν htpos hη hmass

end EquivalenceAndErrorBounds

/-! ### 3. Solving the Wasserstein Projection Problem via MNF -/

section ProjectionViaMNF

section RestrictionBridge

variable {ι κ : Type*}

/-- Restriction of a matrix `η` to `nearbyPairs c t`. -/
def restrictNearby (c : ι → κ → ℝ) (t : ℝ) (η : ι → κ → ℝ) : ι → κ → ℝ :=
  fun i j ↦ if c i j ≤ t then η i j else 0

/-- Definitional equation for `restrictNearby`. -/
theorem restrictNearby_def (c : ι → κ → ℝ) (t : ℝ) (η : ι → κ → ℝ) :
    restrictNearby c t η = fun i j ↦ if c i j ≤ t then η i j else 0 :=
  rfl

/-- Evaluation of `restrictNearby`. -/
@[simp, grind =]
theorem restrictNearby_apply (c : ι → κ → ℝ) (t : ℝ) (η : ι → κ → ℝ) (i : ι) (j : κ) :
    restrictNearby c t η i j = if c i j ≤ t then η i j else 0 :=
  rfl

/-- The incoming ball sum over `nearbyBallRight c t j` equals the full column sum of
`restrictNearby c t η`. -/
theorem sum_nearbyBallRight_eq_sum_restrictNearby [Fintype ι] (c : ι → κ → ℝ) (t : ℝ)
    (η : ι → κ → ℝ) (j : κ) :
    ∑ i ∈ nearbyBallRight c t j, η i j = ∑ i, restrictNearby c t η i j := by
  rw [nearbyBallRight_def, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [restrictNearby_apply]

variable [Fintype ι] [Fintype κ]

/-- Restricting a matrix to `nearbyPairs c t` preserves `nearbyObjective`. -/
theorem nearbyObjective_restrictNearby (c : ι → κ → ℝ) (t : ℝ) (s : ι → κ → ℝ)
    (η : ι → κ → ℝ) :
    nearbyObjective c t s (restrictNearby c t η) = nearbyObjective c t s η := by
  rw [nearbyObjective_def, nearbyObjective_def]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [mem_nearbyPairs] at hp
  simp [hp]

/-- The sum of `η` over `nearbyPairs c t` equals `matrixMass (restrictNearby c t η)`. -/
theorem sum_nearbyPairs_eq_matrixMass_restrictNearby (c : ι → κ → ℝ) (t : ℝ) (η : ι → κ → ℝ) :
    ∑ p ∈ nearbyPairs c t, η p.1 p.2 = matrixMass (restrictNearby c t η) := by
  rw [nearbyPairs_def, Finset.sum_filter, Fintype.sum_prod_type, matrixMass_def]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    simp [restrictNearby_apply]

/-- A nonnegative matrix `η` restricts to a nearby flow iff its outgoing and incoming radius-`t`
ball sums satisfy the marginal capacity bounds. -/
theorem isNearbyFlow_restrictNearby_iff {c : ι → κ → ℝ} {t : ℝ} {μ : ι → ℝ} {f : κ → ℝ}
    {η : ι → κ → ℝ} (hη : ∀ i j, 0 ≤ η i j) :
    IsNearbyFlow c t μ f (restrictNearby c t η) ↔
      (∀ i, ∑ j ∈ nearbyBallLeft c t i, η i j ≤ μ i) ∧
        (∀ j, ∑ i ∈ nearbyBallRight c t j, η i j ≤ f j) := by
  have hcol : ∀ j, ∑ i, restrictNearby c t η i j = ∑ i ∈ nearbyBallRight c t j, η i j :=
    fun j ↦ (sum_nearbyBallRight_eq_sum_restrictNearby c t η j).symm
  have hrow : ∀ i, ∑ j, restrictNearby c t η i j = ∑ j ∈ nearbyBallLeft c t i, η i j := by
    intro i; rw [nearbyBallLeft_def, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [restrictNearby_apply]
  refine ⟨fun h ↦ ⟨fun i ↦ hrow i ▸ h.sum_snd_le i, fun j ↦ hcol j ▸ h.sum_fst_le j⟩,
    fun ⟨hL, hR⟩ ↦ ⟨fun i j ↦ ?_, fun i j hlt ↦ ?_,
      fun j ↦ (hcol j).symm ▸ hR j, fun i ↦ (hrow i).symm ▸ hL i⟩⟩
  · rw [restrictNearby_apply]; split_ifs <;> [exact hη i j; exact le_rfl]
  · simp [restrictNearby_apply, not_le.2 hlt]

/-- Every unit-mass nearby flow between `μ` and `f` certifies `IsPosMeasure f` and
`1 ≤ posMeasureMass f`. -/
theorem isPosMeasure_and_one_le_mass_of_isNearbyFlow_sum_eq_one {c : ι → κ → ℝ} {t : ℝ}
    {μ : ι → ℝ} {f : κ → ℝ} {η : ι → κ → ℝ} (hη : IsNearbyFlow c t μ f η)
    (hmass : matrixMass η = 1) :
    IsPosMeasure f ∧ 1 ≤ posMeasureMass f := by
  refine ⟨fun j ↦ (Finset.sum_nonneg fun i _ ↦ hη.nonneg i j).trans (hη.sum_fst_le j), ?_⟩
  rw [posMeasureMass_def, ← hmass, matrixMass_def, Finset.sum_comm]
  exact Finset.sum_le_sum fun j _ ↦ hη.sum_fst_le j

end RestrictionBridge

section GeneralCostAndWpProjection

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private lemma nearbyMaxValue_mono_right {c : ι → κ → ℝ} {t : ℝ} (s : ι → κ → ℝ) {μ : ι → ℝ}
    {f g : κ → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hf : ∀ j, 0 ≤ f j) (hfg : ∀ j, f j ≤ g j) :
    nearbyMaxValue c t s μ f ≤ nearbyMaxValue c t s μ g := by
  obtain ⟨η₀, hη₀⟩ := exists_isMaxNearbyFlow c t s hμ hf
  have hη₀_g : IsNearbyFlow c t μ g η₀ :=
    ⟨hη₀.isNearbyFlow.nonneg, fun _ _ ↦ hη₀.isNearbyFlow.eq_zero_of_lt,
      fun j ↦ (hη₀.isNearbyFlow.sum_fst_le j).trans (hfg j), hη₀.isNearbyFlow.sum_snd_le⟩
  rw [← hη₀.nearbyObjective_eq]
  exact nearbyObjective_le_nearbyMaxValue hη₀_g

private lemma isMaxNearbyFlow_restrictNearby_of_ballFlow {n : ℕ}
    {X : Finset (EuclideanSpace ℝ (Fin n))} {t : ℝ} {s μ f : _} {η : ↥X → ↥X → ℝ}
    (hη0 : ∀ x y, 0 ≤ η x y) (hηL : ∀ x, ∑ y ∈ nearbyBall X t x, η x y ≤ μ x)
    (hηR : ∀ y, ∑ x ∈ nearbyBall X t y, η x y ≤ f y)
    (hηmax : ∀ η', (∀ x y, 0 ≤ η' x y) → (∀ x, ∑ y ∈ nearbyBall X t x, η' x y ≤ μ x) →
      (∀ y, ∑ x ∈ nearbyBall X t y, η' x y ≤ f y) →
      nearbyObjective (fun a b : ↥X ↦ dist (a : EuclideanSpace ℝ (Fin n)) b) t s η' ≤
        nearbyObjective (fun a b : ↥X ↦ dist (a : EuclideanSpace ℝ (Fin n)) b) t s η) :
    IsMaxNearbyFlow (fun a b : ↥X ↦ dist (a : EuclideanSpace ℝ (Fin n)) b) t s μ f
      (restrictNearby (fun a b : ↥X ↦ dist (a : EuclideanSpace ℝ (Fin n)) b) t η) := by
  let c : ↥X → ↥X → ℝ := fun a b ↦ dist (a : EuclideanSpace ℝ (Fin n)) b
  refine ⟨(isNearbyFlow_restrictNearby_iff hη0).2 ⟨fun x ↦ ?_, fun y ↦ ?_⟩, fun η' hη' ↦ ?_⟩
  · simpa only [c, nearbyBallLeft_dist_eq] using hηL x
  · simpa only [c, nearbyBallRight_dist_eq] using hηR y
  · rw [nearbyObjective_restrictNearby]
    exact hηmax η' hη'.nonneg
      (fun x ↦ by simpa only [c, nearbyBallLeft_dist_eq] using hη'.sum_nearbyBallLeft_le x)
      (fun y ↦ by simpa only [c, nearbyBallRight_dist_eq] using hη'.sum_nearbyBallRight_le y)

/-- **General-cost projection theorem via MNF.** For `0 ≤ t`, nonnegative ground cost `c`,
weight vector `μ`, and an optimal nearby flow `η` under `compCostUtility c t` with
`matrixMass η = 1`, the second marginal `ζ j := ∑ i ∈ nearbyBallRight c t j, η i j` belongs to
`upperBoundedProbSet f` and minimizes `discreteWassersteinCost c μ ·` over
`upperBoundedProbSet f`. Note that `IsPosMeasure f` and `1 ≤ posMeasureMass f` follow from `hη`
and `hmass`. -/
theorem discreteWassersteinCost_proj_of_isMaxNearbyFlow {c : ι → κ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hc : ∀ i j, 0 ≤ c i j) {μ : ι → ℝ} {f : κ → ℝ} (hμ : MeasureTheory.IsWeightVec μ)
    {η : ι → κ → ℝ} (hη : IsMaxNearbyFlow c t (compCostUtility c t) μ f η)
    (hmass : matrixMass η = 1) :
    let ζ : κ → ℝ := fun j ↦ ∑ i ∈ nearbyBallRight c t j, η i j
    ζ ∈ upperBoundedProbSet f ∧
      ∀ ρ ∈ upperBoundedProbSet f,
        discreteWassersteinCost c μ ζ ≤ discreteWassersteinCost c μ ρ := by
  intro ζ
  have hζ_eq : ζ = fun j ↦ ∑ i, η i j := funext fun j ↦ hη.isNearbyFlow.sum_nearbyBallRight_eq j
  obtain ⟨hcoup, hle_f⟩ := hη.isNearbyFlow.isDiscreteCoupling_marginals_of_sum_eq_one hμ
    (by rwa [← matrixMass_def])
  have hcoupζ : MeasureTheory.IsDiscreteCoupling μ ζ η := by rwa [hζ_eq]
  have hζ_vec : MeasureTheory.IsWeightVec ζ := by
    refine ⟨fun j ↦ ?_, ?_⟩
    · rw [← hcoupζ.sum_fst j]
      exact Finset.sum_nonneg fun i _ ↦ hcoupζ.nonneg i j
    · rw [← hcoupζ.sum_sum_eq_sum_right, hcoupζ.sum_sum_eq_one hμ]
  have hζ_mem : ζ ∈ upperBoundedProbSet f := by
    rw [mem_upperBoundedProbSet_iff]
    exact ⟨hζ_vec, fun j ↦ by simpa [hζ_eq] using hle_f j⟩
  have hη_flowζ : IsNearbyFlow c t μ ζ η :=
    isNearbyFlow_of_isDiscreteCoupling hcoupζ (fun _ _ hlt ↦ hη.isNearbyFlow.eq_zero_of_lt hlt)
  have hη_maxζ : IsMaxNearbyFlow c t (compCostUtility c t) μ ζ η := by
    refine ⟨hη_flowζ, fun η' hη' ↦ ?_⟩
    exact hη.le_objective ⟨hη'.nonneg, fun _ _ ↦ hη'.eq_zero_of_lt,
      fun j ↦ (hη'.sum_fst_le j).trans (hζ_mem.2 j), hη'.sum_snd_le⟩
  refine ⟨hζ_mem, fun ρ hρ ↦ ?_⟩
  rw [mem_upperBoundedProbSet_iff] at hρ
  calc
    discreteWassersteinCost c μ ζ
        = truncWassersteinCost c t μ ζ :=
          (truncWassersteinCost_eq_discreteWassersteinCost_of_exists_isMaxNearbyFlow
            ht hc hμ hζ_vec ⟨η, hη_maxζ, hmass⟩).symm
    _ = t - nearbyMaxValue c t (compCostUtility c t) μ ζ :=
          truncWassersteinCost_eq_sub_nearbyMaxValue ht hc hμ hζ_vec
    _ = t - nearbyObjective c t (compCostUtility c t) η := by
          rw [hη_maxζ.nearbyObjective_eq]
    _ = t - nearbyMaxValue c t (compCostUtility c t) μ f := by
          rw [hη.nearbyObjective_eq]
    _ ≤ t - nearbyMaxValue c t (compCostUtility c t) μ ρ :=
          sub_le_sub_left
            (nearbyMaxValue_mono_right (compCostUtility c t) hμ.nonneg hρ.1.nonneg hρ.2) t
    _ = truncWassersteinCost c t μ ρ :=
          (truncWassersteinCost_eq_sub_nearbyMaxValue ht hc hμ hρ.1).symm
    _ ≤ discreteWassersteinCost c μ ρ :=
          truncWassersteinCost_le_discreteWassersteinCost ht hc
            (nonempty_setOf_isDiscreteCoupling hμ hρ.1)

/-- **Solving the `W_1` projection problem via MNF.** For `0 ≤ t`, a probability weight vector `μ`,
and an optimal nearby flow `η` under `compCostUtility` with `matrixMass η = 1`, the second
marginal `ζ y := ∑ x ∈ nearbyBall X t y, η x y` is a `W_1`-projection of `μ` onto
`upperBoundedProbSet f`. -/
theorem isWassersteinProjection_one_of_isMaxNearbyFlow {n : ℕ}
    {X : Finset (EuclideanSpace ℝ (Fin n))} {t : ℝ} (ht : 0 ≤ t) {μ f : ↥X → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) {η : ↥X → ↥X → ℝ}
    (hη : IsMaxNearbyFlow (fun a b : ↥X ↦ dist (a : EuclideanSpace ℝ (Fin n)) b) t
      (compCostUtility (fun a b : ↥X ↦ dist (a : EuclideanSpace ℝ (Fin n)) b) t) μ f η)
    (hmass : matrixMass η = 1) :
    let ζ : ↥X → ℝ := fun y ↦ ∑ x ∈ nearbyBall X t y, η x y
    ζ ∈ upperBoundedProbSet f ∧ IsWassersteinProjection 1 (upperBoundedProbSet f) μ ζ := by
  intro ζ
  let c : ↥X → ↥X → ℝ := fun a b ↦ dist (a : EuclideanSpace ℝ (Fin n)) b
  have hζ_eq : ζ = fun y ↦ ∑ x ∈ nearbyBallRight c t y, η x y := by
    ext y; rw [nearbyBallRight_dist_eq]
  obtain ⟨hζ_mem, hproj⟩ := discreteWassersteinCost_proj_of_isMaxNearbyFlow ht
    (fun _ _ ↦ dist_nonneg) hμ hη hmass
  rw [← hζ_eq] at hζ_mem hproj
  refine ⟨hζ_mem, ?_⟩
  rw [← ENNReal.ofReal_one, isWassersteinProjection_ofReal_iff zero_lt_one _ hμ]
  refine ⟨hζ_mem.1, hζ_mem, fun ρ hρ _ ↦ ?_⟩
  rw [discreteWasserstein_one_eq_discreteWassersteinCost,
    discreteWasserstein_one_eq_discreteWassersteinCost]
  exact hproj ρ hρ

/-- **Ball-constrained formulation of the `W_1` projection theorem.** Any nonnegative matrix `η`
satisfying the incoming/outgoing radius-`t` ball bounds, maximizing the complementary cost
objective over ball-bounded matrices, and having mass `1` on `euclidNearbyPairs X t` induces a
`W_1`-projection `ζ y := ∑ x ∈ nearbyBall X t y, η x y` onto `upperBoundedProbSet f`. -/
theorem isWassersteinProjection_one_of_ballFlow {n : ℕ}
    {X : Finset (EuclideanSpace ℝ (Fin n))} {t : ℝ} (ht : 0 ≤ t) {μ f : ↥X → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) {η : ↥X → ↥X → ℝ} (hη0 : ∀ x y, 0 ≤ η x y)
    (hηL : ∀ x, ∑ y ∈ nearbyBall X t x, η x y ≤ μ x)
    (hηR : ∀ y, ∑ x ∈ nearbyBall X t y, η x y ≤ f y)
    (hηmax : ∀ η', (∀ x y, 0 ≤ η' x y) → (∀ x, ∑ y ∈ nearbyBall X t x, η' x y ≤ μ x) →
      (∀ y, ∑ x ∈ nearbyBall X t y, η' x y ≤ f y) →
      nearbyObjective (fun a b : ↥X ↦ dist (a : EuclideanSpace ℝ (Fin n)) b) t
        (compCostUtility (fun a b : ↥X ↦ dist (a : EuclideanSpace ℝ (Fin n)) b) t) η' ≤
      nearbyObjective (fun a b : ↥X ↦ dist (a : EuclideanSpace ℝ (Fin n)) b) t
        (compCostUtility (fun a b : ↥X ↦ dist (a : EuclideanSpace ℝ (Fin n)) b) t) η)
    (hη1 : ∑ p ∈ euclidNearbyPairs X t, η p.1 p.2 = 1) :
    let ζ : ↥X → ℝ := fun y ↦ ∑ x ∈ nearbyBall X t y, η x y
    ζ ∈ upperBoundedProbSet f ∧ IsWassersteinProjection 1 (upperBoundedProbSet f) μ ζ := by
  let c : ↥X → ↥X → ℝ := fun a b ↦ dist (a : EuclideanSpace ℝ (Fin n)) b
  have hηr_max := isMaxNearbyFlow_restrictNearby_of_ballFlow hη0 hηL hηR hηmax
  have hηr1 : matrixMass (restrictNearby c t η) = 1 := by
    rw [← sum_nearbyPairs_eq_matrixMass_restrictNearby, ← euclidNearbyPairs_def]; exact hη1
  have hball_eq : (fun y ↦ ∑ x ∈ nearbyBall X t y, restrictNearby c t η x y) =
      fun y ↦ ∑ x ∈ nearbyBall X t y, η x y := by
    ext y; refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [mem_nearbyBall, dist_comm] at hx; simp [restrictNearby_apply, c, hx]
  obtain ⟨hmem, hproj⟩ := isWassersteinProjection_one_of_isMaxNearbyFlow ht hμ hηr_max hηr1
  rw [hball_eq] at hmem hproj
  exact ⟨hmem, hproj⟩

/-- **Existence of a `W_1`-projection realized at `minSaturationThreshold` for `compCostUtility`.**
For any weight vector `μ` and positive measure `f` with `1 ≤ posMeasureMass f`, the minimal
saturation threshold under `compCostUtility` yields an optimal unit-mass nearby flow whose second
marginal is a `W_1`-projection of `μ` onto `upperBoundedProbSet f`. -/
theorem exists_isWassersteinProjection_one_via_compCost {n : ℕ}
    {X : Finset (EuclideanSpace ℝ (Fin n))} {μ f : ↥X → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) (hf : IsPosMeasure f) (hmass : 1 ≤ posMeasureMass f) :
    let c : ↥X → ↥X → ℝ := fun a b ↦ dist (a : EuclideanSpace ℝ (Fin n)) b
    let τ : ℝ := minSaturationThreshold c (compCostUtility c) μ f
    ∃ η, IsMaxNearbyFlow c τ (compCostUtility c τ) μ f η ∧ matrixMass η = 1 ∧
      (fun y ↦ ∑ x ∈ nearbyBall X τ y, η x y) ∈ upperBoundedProbSet f ∧
      IsWassersteinProjection 1 (upperBoundedProbSet f) μ
        (fun y ↦ ∑ x ∈ nearbyBall X τ y, η x y) := by
  intro c τ
  obtain ⟨η, hη, hsum⟩ := exists_isMaxNearbyFlow_compCost_minSaturationThreshold
    c hμ hf.nonneg hmass
  have hη1 : matrixMass η = 1 := by rwa [matrixMass_def]
  obtain ⟨hmem, hproj⟩ := isWassersteinProjection_one_of_isMaxNearbyFlow
    (minSaturationThreshold_nonneg c (compCostUtility c) μ f) hμ hη hη1
  exact ⟨η, hη, hη1, hmem, hproj⟩

/-- **Solving the `W_p` projection problem (`0 < p < ∞`) via MNF.** Using ground cost `dist ^ p`
at threshold `t ^ p`, any unit-mass optimal nearby flow under `compCostUtility` yields a
`W_p`-projection `ζ y := ∑ x ∈ nearbyBall X t y, η x y` onto `upperBoundedProbSet f`. -/
theorem isWassersteinProjection_ofReal_of_isMaxNearbyFlow {n : ℕ}
    {X : Finset (EuclideanSpace ℝ (Fin n))} {p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t)
    {μ f : ↥X → ℝ} (hμ : MeasureTheory.IsWeightVec μ) {η : ↥X → ↥X → ℝ}
    (hη : IsMaxNearbyFlow (fun a b : ↥X ↦ dist (a : EuclideanSpace ℝ (Fin n)) b ^ p) (t ^ p)
      (compCostUtility (fun a b : ↥X ↦ dist (a : EuclideanSpace ℝ (Fin n)) b ^ p) (t ^ p))
      μ f η)
    (hmass : matrixMass η = 1) :
    let ζ : ↥X → ℝ := fun y ↦ ∑ x ∈ nearbyBall X t y, η x y
    ζ ∈ upperBoundedProbSet f ∧
      IsWassersteinProjection (ENNReal.ofReal p) (upperBoundedProbSet f) μ ζ := by
  intro ζ
  let c : ↥X → ↥X → ℝ := fun a b ↦ dist (a : EuclideanSpace ℝ (Fin n)) b ^ p
  have hball_eq : ∀ y, nearbyBallRight c (t ^ p) y = nearbyBall X t y := fun y ↦ by
    ext x; rw [mem_nearbyBallRight, mem_nearbyBall, dist_comm]
    exact Real.rpow_le_rpow_iff dist_nonneg ht hp
  have hζ_eq : ζ = fun y ↦ ∑ x ∈ nearbyBallRight c (t ^ p) y, η x y := by
    ext y; rw [hball_eq y]
  obtain ⟨hζ_mem, hproj⟩ := discreteWassersteinCost_proj_of_isMaxNearbyFlow
    (Real.rpow_nonneg ht p) (fun _ _ ↦ Real.rpow_nonneg dist_nonneg p) hμ hη hmass
  rw [← hζ_eq] at hζ_mem hproj
  refine ⟨hζ_mem, ?_⟩
  rw [isWassersteinProjection_ofReal_iff hp _ hμ]
  refine ⟨hζ_mem.1, hζ_mem, fun ρ hρ _ ↦ ?_⟩
  rw [discreteWasserstein_def, discreteWasserstein_def, discreteWassersteinPow_def,
    discreteWassersteinPow_def]
  exact Real.rpow_le_rpow
    (discreteWassersteinCost_nonneg (fun _ _ ↦ Real.rpow_nonneg dist_nonneg p) μ ζ)
    (hproj ρ hρ) (one_div_nonneg.2 hp.le)

end GeneralCostAndWpProjection

section GeneralInfAndPiLp

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **General-cost `W_{c,∞}` MNF characterization.** For any nonnegative cost matrix `c` and two
weight vectors `μ` and `ν`, `minSaturationThreshold c (fun _ ↦ constUtility) μ ν` equals
`discreteWassersteinInfCost c μ ν`. -/
theorem minSaturationThreshold_constUtility_eq_discreteWassersteinInfCost {c : ι → κ → ℝ}
    (hc : ∀ i j, 0 ≤ c i j) {μ : ι → ℝ} {ν : κ → ℝ} (hμ : MeasureTheory.IsWeightVec μ)
    (hν : MeasureTheory.IsWeightVec ν) :
    minSaturationThreshold c (fun _ ↦ constUtility) μ ν = discreteWassersteinInfCost c μ ν := by
  rw [minSaturationThreshold_constUtility_eq_sInf hc hμ hν]
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, fun r ⟨W, hW, hsupp⟩ ↦ ?_⟩
      ((discreteWassersteinInfCost_le_iff c hμ hν _).1 le_rfl)
    by_contra hlt; rw [not_le] at hlt
    have h0 : ∀ i j, W i j = 0 := fun i j ↦ hsupp i j (hlt.trans_le (hc i j))
    have h1 := hW.sum_sum_eq_one hμ
    simp [h0] at h1
  · exact le_csInf ⟨discreteWassersteinInfCost c μ ν,
        (discreteWassersteinInfCost_le_iff c hμ hν _).1 le_rfl⟩
      fun r hr ↦ (discreteWassersteinInfCost_le_iff c hμ hν r).2 hr

/-- **`ℓ_p`-norm specialization of the `W_∞` MNF characterization.** For any `d` and `1 ≤ q ≤ ∞`,
`ENNReal.ofReal` of `minSaturationThreshold` for `constUtility` over `PiLp q (fun _ : Fin d ↦ ℝ)`
equals `TauCeti.wassersteinEDist ∞`. -/
theorem ennreal_ofReal_minSaturationThreshold_constUtility_piLp_eq {d : ℕ} {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (x : ι → PiLp q (fun _ : Fin d ↦ ℝ)) (y : κ → PiLp q (fun _ : Fin d ↦ ℝ))
    {μ : ι → ℝ} {ν : κ → ℝ} (hμ : MeasureTheory.IsWeightVec μ) (hν : MeasureTheory.IsWeightVec ν) :
    ENNReal.ofReal
        (minSaturationThreshold (fun i j ↦ dist (x i) (y j)) (fun _ ↦ constUtility) μ ν) =
      TauCeti.wassersteinEDist ∞ (MeasureTheory.finiteProbMeasure x μ)
        (MeasureTheory.finiteProbMeasure y ν) :=
  ennreal_ofReal_minSaturationThreshold_constUtility_eq_wassersteinEDist_top x y hμ hν

/-- Real-valued `ℓ_p`-norm specialization of the `W_∞` MNF characterization. -/
theorem minSaturationThreshold_constUtility_piLp_eq {d : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (x : ι → PiLp q (fun _ : Fin d ↦ ℝ)) (y : κ → PiLp q (fun _ : Fin d ↦ ℝ))
    {μ : ι → ℝ} {ν : κ → ℝ} (hμ : MeasureTheory.IsWeightVec μ) (hν : MeasureTheory.IsWeightVec ν) :
    minSaturationThreshold (fun i j ↦ dist (x i) (y j)) (fun _ ↦ constUtility) μ ν =
      (TauCeti.wassersteinEDist ∞ (MeasureTheory.finiteProbMeasure x μ)
        (MeasureTheory.finiteProbMeasure y ν)).toReal :=
  minSaturationThreshold_constUtility_eq_toReal_wassersteinEDist_top x y hμ hν

end GeneralInfAndPiLp

section InfinityProjectionCorollary

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Lower bound for `W_{c,∞}` over `K_f`.** For every `ν ∈ upperBoundedProbSet f`,
`minSaturationThreshold c (fun _ ↦ constUtility) μ f ≤ discreteWassersteinInfCost c μ ν`. -/
theorem minSaturationThreshold_constUtility_le_discreteWassersteinInfCost {c : ι → κ → ℝ}
    (hc : ∀ i j, 0 ≤ c i j) {μ f ν : _} (hμ : MeasureTheory.IsWeightVec μ)
    (hν : ν ∈ upperBoundedProbSet f) :
    minSaturationThreshold c (fun _ ↦ constUtility) μ f ≤ discreteWassersteinInfCost c μ ν := by
  obtain ⟨W, hW, hWeq⟩ := exists_isDiscreteCoupling_discreteSupCost_eq c
    (nonempty_setOf_isDiscreteCoupling hμ hν.1)
  set r : ℝ := discreteWassersteinInfCost c μ ν
  have hsupp : ∀ i j, r < c i j → W i j = 0 :=
    (discreteSupCost_le_iff_eq_zero hW.nonneg (exists_pos_of_isDiscreteCoupling hμ hW) r).1
      hWeq.le
  have hflow : IsNearbyFlow c r μ f W :=
    ⟨hW.nonneg, hsupp, fun j ↦ (hW.sum_fst j).le.trans (hν.2 j), fun i ↦ (hW.sum_snd i).le⟩
  have hmax : IsMaxNearbyFlow c r constUtility μ f W := by
    refine ⟨hflow, fun η' hη' ↦ ?_⟩
    rw [nearbyObjective_constUtility_of_isNearbyFlow hη',
      nearbyObjective_constUtility_of_isNearbyFlow hflow, hW.sum_sum_eq_one hμ]
    exact hη'.sum_le_one hμ
  exact minSaturationThreshold_le ⟨discreteWassersteinInfCost_nonneg hc μ ν, W, hmax,
    hW.sum_sum_eq_one hμ⟩

/-- **Automatic unit mass at the minimal saturation threshold.** Every optimal nearby flow at
`T = minSaturationThreshold c (fun _ ↦ constUtility) μ f` under `constUtility` automatically
satisfies `matrixMass η = 1`. -/
theorem matrixMass_eq_one_of_isMaxNearbyFlow_constUtility_minSaturationThreshold (c : ι → κ → ℝ)
    {μ : ι → ℝ} {f : κ → ℝ} (hμ : MeasureTheory.IsWeightVec μ) (hf : IsPosMeasure f)
    (hmass : 1 ≤ posMeasureMass f) {η : ι → κ → ℝ}
    (hη : IsMaxNearbyFlow c (minSaturationThreshold c (fun _ ↦ constUtility) μ f)
      constUtility μ f η) :
    matrixMass η = 1 := by
  obtain ⟨η₀, hη₀, hsum₀⟩ := exists_isMaxNearbyFlow_constUtility_minSaturationThreshold
    c hμ hf.nonneg hmass
  have hobj_eq := le_antisymm (hη₀.le_objective hη.isNearbyFlow) (hη.le_objective hη₀.isNearbyFlow)
  rw [nearbyObjective_constUtility_of_isNearbyFlow hη.isNearbyFlow,
    nearbyObjective_constUtility_of_isNearbyFlow hη₀.isNearbyFlow] at hobj_eq
  rw [matrixMass_def, hobj_eq, hsum₀]

/-- **General-cost `W_{c,∞}` projection theorem.** For any optimal nearby flow `η` at
`T := minSaturationThreshold c (fun _ ↦ constUtility) μ f` under `constUtility`, its second
marginal `ζ j := ∑ i ∈ nearbyBallRight c T j, η i j` lies in `upperBoundedProbSet f`, achieves
`discreteWassersteinInfCost c μ ζ = T`, and minimizes `discreteWassersteinInfCost c μ ·` over
`upperBoundedProbSet f`. -/
theorem discreteWassersteinInfCost_proj_of_minSaturationThreshold {c : ι → κ → ℝ}
    (hc : ∀ i j, 0 ≤ c i j) {μ : ι → ℝ} {f : κ → ℝ} (hμ : MeasureTheory.IsWeightVec μ)
    (hf : IsPosMeasure f) (hmass : 1 ≤ posMeasureMass f) {η : ι → κ → ℝ}
    (hη : IsMaxNearbyFlow c (minSaturationThreshold c (fun _ ↦ constUtility) μ f)
      constUtility μ f η) :
    let T : ℝ := minSaturationThreshold c (fun _ ↦ constUtility) μ f
    let ζ : κ → ℝ := fun j ↦ ∑ i ∈ nearbyBallRight c T j, η i j
    ζ ∈ upperBoundedProbSet f ∧ discreteWassersteinInfCost c μ ζ = T ∧
      ∀ ρ ∈ upperBoundedProbSet f,
        discreteWassersteinInfCost c μ ζ ≤ discreteWassersteinInfCost c μ ρ := by
  intro T ζ
  have hη1 : matrixMass η = 1 :=
    matrixMass_eq_one_of_isMaxNearbyFlow_constUtility_minSaturationThreshold c hμ hf hmass hη
  have hζ_eq : ζ = fun j ↦ ∑ i, η i j := funext fun j ↦ hη.isNearbyFlow.sum_nearbyBallRight_eq j
  obtain ⟨hcoup, hle_f⟩ := hη.isNearbyFlow.isDiscreteCoupling_marginals_of_sum_eq_one hμ
    (by rwa [← matrixMass_def])
  have hcoupζ : MeasureTheory.IsDiscreteCoupling μ ζ η := by rwa [hζ_eq]
  have hζ_vec : MeasureTheory.IsWeightVec ζ := by
    refine ⟨fun j ↦ ?_, ?_⟩
    · rw [← hcoupζ.sum_fst j]; exact Finset.sum_nonneg fun i _ ↦ hcoupζ.nonneg i j
    · rw [← hcoupζ.sum_sum_eq_sum_right, hcoupζ.sum_sum_eq_one hμ]
  have hζ_mem : ζ ∈ upperBoundedProbSet f := by
    rw [mem_upperBoundedProbSet_iff]
    exact ⟨hζ_vec, fun j ↦ by simpa [hζ_eq] using hle_f j⟩
  have hle_T : discreteWassersteinInfCost c μ ζ ≤ T := by
    rw [discreteWassersteinInfCost_le_iff c hμ hζ_vec T]
    exact ⟨η, hcoupζ, fun i j hlt ↦ hη.isNearbyFlow.eq_zero_of_lt hlt⟩
  have hTeq : discreteWassersteinInfCost c μ ζ = T :=
    le_antisymm hle_T
      (minSaturationThreshold_constUtility_le_discreteWassersteinInfCost hc hμ hζ_mem)
  exact ⟨hζ_mem, hTeq, fun ρ hρ ↦
    hTeq.le.trans (minSaturationThreshold_constUtility_le_discreteWassersteinInfCost hc hμ hρ)⟩

/-- **GLB characterization of the minimal saturation threshold (`W_∞`).** On a finite Euclidean
support `X`, `minSaturationThreshold ... constUtility μ f` is the greatest lower bound of
`discreteWassersteinInf Subtype.val Subtype.val μ ·` over `upperBoundedProbSet f`. -/
theorem isGLB_minSaturationThreshold_constUtility_image_upperBoundedProbSet {n : ℕ}
    {X : Finset (EuclideanSpace ℝ (Fin n))} {μ f : ↥X → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) (hf : IsPosMeasure f) (hmass : 1 ≤ posMeasureMass f) :
    IsGLB ((fun ν ↦ discreteWassersteinInf Subtype.val Subtype.val μ ν) ''
      upperBoundedProbSet f)
      (minSaturationThreshold (fun a b : ↥X ↦ dist (a : EuclideanSpace ℝ (Fin n)) b)
        (fun _ ↦ constUtility) μ f) := by
  let c : ↥X → ↥X → ℝ := fun a b ↦ dist (a : EuclideanSpace ℝ (Fin n)) b
  obtain ⟨η, hη, _⟩ := exists_isMaxNearbyFlow_constUtility_minSaturationThreshold
    c hμ hf.nonneg hmass
  obtain ⟨hζ_mem, hζ_eq, _⟩ := discreteWassersteinInfCost_proj_of_minSaturationThreshold
    (fun _ _ ↦ dist_nonneg) hμ hf hmass hη
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨ρ, hρ, rfl⟩
    exact minSaturationThreshold_constUtility_le_discreteWassersteinInfCost
      (fun _ _ ↦ dist_nonneg) hμ hρ
  · have hb_le := hb ⟨_, hζ_mem, rfl⟩
    dsimp only at hb_le
    rwa [discreteWassersteinInf_def, hζ_eq] at hb_le

/-- **Infimum equality for `W_∞` projection.** -/
theorem minSaturationThreshold_constUtility_eq_sInf_upperBoundedProbSet {n : ℕ}
    {X : Finset (EuclideanSpace ℝ (Fin n))} {μ f : ↥X → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) (hf : IsPosMeasure f) (hmass : 1 ≤ posMeasureMass f) :
    minSaturationThreshold (fun a b : ↥X ↦ dist (a : EuclideanSpace ℝ (Fin n)) b)
        (fun _ ↦ constUtility) μ f =
      sInf ((fun ν ↦ discreteWassersteinInf Subtype.val Subtype.val μ ν) ''
        upperBoundedProbSet f) :=
  (isGLB_minSaturationThreshold_constUtility_image_upperBoundedProbSet hμ hf hmass).csInf_eq
    (((nonempty_upperBoundedProbSet_iff f).2 ⟨hf, hmass⟩).image _) |>.symm

/-- **Minimum attainment for `W_∞` projection.** There exists `ν ∈ upperBoundedProbSet f`
whose `W_∞` distance to `μ` equals `minSaturationThreshold ... constUtility μ f`. -/
theorem exists_mem_upperBoundedProbSet_discreteWassersteinInf_eq_minSaturationThreshold {n : ℕ}
    {X : Finset (EuclideanSpace ℝ (Fin n))} {μ f : ↥X → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) (hf : IsPosMeasure f) (hmass : 1 ≤ posMeasureMass f) :
    ∃ ν ∈ upperBoundedProbSet f,
      discreteWassersteinInf Subtype.val Subtype.val μ ν =
        minSaturationThreshold (fun a b : ↥X ↦ dist (a : EuclideanSpace ℝ (Fin n)) b)
          (fun _ ↦ constUtility) μ f := by
  let c : ↥X → ↥X → ℝ := fun a b ↦ dist (a : EuclideanSpace ℝ (Fin n)) b
  obtain ⟨η, hη, _⟩ := exists_isMaxNearbyFlow_constUtility_minSaturationThreshold
    c hμ hf.nonneg hmass
  obtain ⟨hζ_mem, hζ_eq, _⟩ := discreteWassersteinInfCost_proj_of_minSaturationThreshold
    (fun _ _ ↦ dist_nonneg) hμ hf hmass hη
  exact ⟨_, hζ_mem, hζ_eq⟩

/-- **Solving the `W_∞` projection problem via MNF.** For any optimal nearby flow `η` at
`T := minSaturationThreshold ... constUtility μ f` under `constUtility`, `matrixMass η = 1`
holds automatically and `ζ y := ∑ x ∈ nearbyBall X T y, η x y` is a `W_∞`-projection of `μ` onto
`upperBoundedProbSet f`. -/
theorem isWassersteinProjection_top_of_isMaxNearbyFlow {n : ℕ}
    {X : Finset (EuclideanSpace ℝ (Fin n))} {μ f : ↥X → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) (hf : IsPosMeasure f) (hmass : 1 ≤ posMeasureMass f)
    {η : ↥X → ↥X → ℝ}
    (hη : IsMaxNearbyFlow (fun a b : ↥X ↦ dist (a : EuclideanSpace ℝ (Fin n)) b)
      (minSaturationThreshold (fun a b : ↥X ↦ dist (a : EuclideanSpace ℝ (Fin n)) b)
        (fun _ ↦ constUtility) μ f) constUtility μ f η) :
    let T : ℝ := minSaturationThreshold
      (fun a b : ↥X ↦ dist (a : EuclideanSpace ℝ (Fin n)) b) (fun _ ↦ constUtility) μ f
    let ζ : ↥X → ℝ := fun y ↦ ∑ x ∈ nearbyBall X T y, η x y
    matrixMass η = 1 ∧ ζ ∈ upperBoundedProbSet f ∧
      IsWassersteinProjection ∞ (upperBoundedProbSet f) μ ζ := by
  intro T ζ
  let c : ↥X → ↥X → ℝ := fun a b ↦ dist (a : EuclideanSpace ℝ (Fin n)) b
  have hη1 := matrixMass_eq_one_of_isMaxNearbyFlow_constUtility_minSaturationThreshold
    c hμ hf hmass hη
  have hζ_eq : ζ = fun y ↦ ∑ x ∈ nearbyBallRight c T y, η x y := by
    ext y; rw [nearbyBallRight_dist_eq]
  obtain ⟨hζ_mem, _, hproj⟩ := discreteWassersteinInfCost_proj_of_minSaturationThreshold
    (fun _ _ ↦ dist_nonneg) hμ hf hmass hη
  rw [← hζ_eq] at hζ_mem hproj
  refine ⟨hη1, hζ_mem, ?_⟩
  rw [isWassersteinProjection_top_iff _ hμ]
  exact ⟨hζ_mem.1, hζ_mem, fun ρ hρ _ ↦ hproj ρ hρ⟩

/-- **Ball-constrained formulation of the `W_∞` projection theorem.** Any nonnegative matrix `η`
satisfying the incoming/outgoing radius-`T` ball bounds at
`T := minSaturationThreshold ... constUtility μ f` and maximizing `nearbyObjective ... constUtility`
yields a `W_∞`-projection `ζ y := ∑ x ∈ nearbyBall X T y, η x y` onto `upperBoundedProbSet f`. -/
theorem isWassersteinProjection_top_of_ballFlow {n : ℕ}
    {X : Finset (EuclideanSpace ℝ (Fin n))} {μ f : ↥X → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) (hf : IsPosMeasure f) (hmass : 1 ≤ posMeasureMass f)
    {η : ↥X → ↥X → ℝ} (hη0 : ∀ x y, 0 ≤ η x y)
    (hηL : ∀ x, ∑ y ∈ nearbyBall X (minSaturationThreshold
      (fun a b : ↥X ↦ dist (a : EuclideanSpace ℝ (Fin n)) b) (fun _ ↦ constUtility) μ f) x,
      η x y ≤ μ x)
    (hηR : ∀ y, ∑ x ∈ nearbyBall X (minSaturationThreshold
      (fun a b : ↥X ↦ dist (a : EuclideanSpace ℝ (Fin n)) b) (fun _ ↦ constUtility) μ f) y,
      η x y ≤ f y)
    (hηmax : ∀ η', (∀ x y, 0 ≤ η' x y) →
      (∀ x, ∑ y ∈ nearbyBall X (minSaturationThreshold
        (fun a b : ↥X ↦ dist (a : EuclideanSpace ℝ (Fin n)) b) (fun _ ↦ constUtility) μ f) x,
        η' x y ≤ μ x) →
      (∀ y, ∑ x ∈ nearbyBall X (minSaturationThreshold
        (fun a b : ↥X ↦ dist (a : EuclideanSpace ℝ (Fin n)) b) (fun _ ↦ constUtility) μ f) y,
        η' x y ≤ f y) →
      nearbyObjective (fun a b : ↥X ↦ dist (a : EuclideanSpace ℝ (Fin n)) b)
        (minSaturationThreshold (fun a b : ↥X ↦ dist (a : EuclideanSpace ℝ (Fin n)) b)
          (fun _ ↦ constUtility) μ f) constUtility η' ≤
      nearbyObjective (fun a b : ↥X ↦ dist (a : EuclideanSpace ℝ (Fin n)) b)
        (minSaturationThreshold (fun a b : ↥X ↦ dist (a : EuclideanSpace ℝ (Fin n)) b)
          (fun _ ↦ constUtility) μ f) constUtility η) :
    let T : ℝ := minSaturationThreshold
      (fun a b : ↥X ↦ dist (a : EuclideanSpace ℝ (Fin n)) b) (fun _ ↦ constUtility) μ f
    let ζ : ↥X → ℝ := fun y ↦ ∑ x ∈ nearbyBall X T y, η x y
    ζ ∈ upperBoundedProbSet f ∧ IsWassersteinProjection ∞ (upperBoundedProbSet f) μ ζ := by
  intro T ζ
  let c : ↥X → ↥X → ℝ := fun a b ↦ dist (a : EuclideanSpace ℝ (Fin n)) b
  have hηr_max := isMaxNearbyFlow_restrictNearby_of_ballFlow hη0 hηL hηR hηmax
  have hball_eq : (fun y ↦ ∑ x ∈ nearbyBall X T y, restrictNearby c T η x y) = ζ := by
    ext y; refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [mem_nearbyBall, dist_comm] at hx; simp [restrictNearby_apply, c, hx]
  obtain ⟨_, hmem, hproj⟩ := isWassersteinProjection_top_of_isMaxNearbyFlow hμ hf hmass hηr_max
  rw [hball_eq] at hmem hproj
  exact ⟨hmem, hproj⟩

end InfinityProjectionCorollary

end ProjectionViaMNF

/-! ### 4. Non-vacuity and benchmark witnesses on `threePointSet` -/

section Witnesses

private lemma pt1D_01 : pt1D 0 ≠ pt1D 1 := fun h ↦ by have := pt1D_injective h; norm_num at this
private lemma pt1D_02 : pt1D 0 ≠ pt1D 2 := fun h ↦ by have := pt1D_injective h; norm_num at this
private lemma pt1D_12 : pt1D 1 ≠ pt1D 2 := fun h ↦ by have := pt1D_injective h; norm_num at this

private abbrev tp0 : ↥threePointSet := ⟨pt1D 0, pt1D_zero_mem⟩
private abbrev tp1 : ↥threePointSet := ⟨pt1D 1, pt1D_one_mem⟩
private abbrev tp2 : ↥threePointSet := ⟨pt1D 2, pt1D_two_mem⟩

private lemma univ_threePointSet_eq :
    (Finset.univ : Finset ↥threePointSet) = {tp0, tp1, tp2} := by
  have hmass := posMeasureMass_threePointBound
  rw [posMeasureMass_def] at hmass
  simp_rw [threePointBound_def, Finset.sum_const, nsmul_eq_mul] at hmass
  have hcard : (Finset.univ : Finset ↥threePointSet).card = 3 := by
    have hmul : ((Finset.univ : Finset ↥threePointSet).card : ℝ) = 3 := by linarith
    exact_mod_cast hmul
  refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
  rw [hcard, Finset.card_insert_of_notMem (by simp [tp0, tp1, tp2, pt1D_01, pt1D_02]),
    Finset.card_insert_of_notMem (by simp [tp1, tp2, pt1D_12]), Finset.card_singleton]

private lemma sum_threePointSet (g : ↥threePointSet → ℝ) :
    ∑ x : ↥threePointSet, g x = g tp0 + g tp1 + g tp2 := by
  rw [univ_threePointSet_eq, Finset.sum_insert (by simp [tp0, tp1, tp2, pt1D_01, pt1D_02]),
    Finset.sum_insert (by simp [tp1, tp2, pt1D_12]), Finset.sum_singleton]; ring

private lemma sum_matrix_threePointSet (M : ↥threePointSet → ↥threePointSet → ℝ) :
    ∑ x : ↥threePointSet, ∑ y : ↥threePointSet, M x y =
      (M tp0 tp0 + M tp0 tp1 + M tp0 tp2) + (M tp1 tp0 + M tp1 tp1 + M tp1 tp2) +
        (M tp2 tp0 + M tp2 tp1 + M tp2 tp2) := by
  simp_rw [sum_threePointSet]

private lemma threePoint_mem_cases (x : ↥threePointSet) : x = tp0 ∨ x = tp1 ∨ x = tp2 := by
  have hx : x ∈ ({tp0, tp1, tp2} : Finset ↥threePointSet) :=
    univ_threePointSet_eq ▸ Finset.mem_univ x
  simpa using hx

/-- **Non-vacuity witness for sub-unit optimal flow error bounds.** On `threePointSet = {0, 1, 2}`
with `μ = δ_1`, `ν = threePointNu 0`, and threshold `t = 1 / 2`, the optimal nearby flow supported
at `(1, 1)` has `matrixMass = 1 / 2 < 1`, yielding `W_1^{(1/2)} = 1 / 4 < 1 / 2 = W_1`. -/
theorem truncWasserstein_one_threePoint_sub_unit_witness :
    let c : ↥threePointSet → ↥threePointSet → ℝ :=
      fun a b ↦ dist (a : EuclideanSpace ℝ (Fin 1)) b
    let η : ↥threePointSet → ↥threePointSet → ℝ := fun x y ↦
      if x.1 = pt1D 1 ∧ y.1 = pt1D 1 then 1 / 2 else 0
    IsMaxNearbyFlow c (1 / 2) (compCostUtility c (1 / 2)) threePointMu (threePointNu 0) η ∧
      matrixMass η = 1 / 2 ∧
      truncWasserstein 1 (1 / 2) Subtype.val Subtype.val threePointMu (threePointNu 0) = 1 / 4 ∧
      discreteWasserstein 1 Subtype.val Subtype.val threePointMu (threePointNu 0) = 1 / 2 := by
  intro c η
  have hν0 : MeasureTheory.IsWeightVec (threePointNu 0) :=
    (threePointNu_mem_upperBoundedProbSet ⟨le_rfl, zero_le_one⟩).1
  have hflow : IsNearbyFlow c (1 / 2) threePointMu (threePointNu 0) η := by
    refine ⟨fun x y ↦ by dsimp only [η]; split_ifs <;> norm_num, fun x y hlt ↦ ?_,
      fun y ↦ ?_, fun x ↦ ?_⟩
    · rcases threePoint_mem_cases x with rfl | rfl | rfl <;>
        rcases threePoint_mem_cases y with rfl | rfl | rfl <;>
        simp [η, c, pt1D_01, pt1D_12.symm] at hlt ⊢; norm_num at hlt
    · rw [sum_threePointSet]; rcases threePoint_mem_cases y with rfl | rfl | rfl <;>
        simp [η, threePointNu_def, pt1D_01, pt1D_01.symm, pt1D_02.symm, pt1D_12.symm]
    · rw [sum_threePointSet]; rcases threePoint_mem_cases x with rfl | rfl | rfl <;>
        simp [η, threePointMu_def, pt1D_01, pt1D_12.symm]; norm_num
  have hmax : IsMaxNearbyFlow c (1 / 2) (compCostUtility c (1 / 2))
      threePointMu (threePointNu 0) η := by
    refine ⟨hflow, fun η' hη' ↦ ?_⟩
    rw [nearbyObjective_eq_sum_of_isNearbyFlow hη', nearbyObjective_eq_sum_of_isNearbyFlow hflow]
    have h00 : η' tp0 tp0 = 0 :=
      le_antisymm ((hη'.le_left _ _).trans (by simp [threePointMu_def, pt1D_01])) (hη'.nonneg _ _)
    have h22 : η' tp2 tp2 = 0 := le_antisymm
      ((hη'.le_left _ _).trans (by simp [threePointMu_def, pt1D_12.symm])) (hη'.nonneg _ _)
    have h11 : η' tp1 tp1 ≤ 1 / 2 :=
      (hη'.le_right _ _).trans (by simp [threePointNu_def, pt1D_01.symm])
    have hkill : ∀ x y : ↥threePointSet, x ≠ y → η' x y = 0 := fun x y hxy ↦ hη'.eq_zero_of_lt (by
      rcases threePoint_mem_cases x with rfl | rfl | rfl <;>
        rcases threePoint_mem_cases y with rfl | rfl | rfl <;>
        simp [c] at hxy ⊢ <;> norm_num at hxy ⊢)
    have h01 := hkill tp0 tp1 (by simp [pt1D_01])
    have h02 := hkill tp0 tp2 (by simp [pt1D_02])
    have h10 := hkill tp1 tp0 (by simp [pt1D_01.symm])
    have h12 := hkill tp1 tp2 (by simp [pt1D_12])
    have h20 := hkill tp2 tp0 (by simp [pt1D_02.symm])
    have h21 := hkill tp2 tp1 (by simp [pt1D_12.symm])
    simp only [sum_matrix_threePointSet, compCostUtility_apply, c, η, h00, h22, h01, h02, h10,
      h12, h20, h21, dist_self, sub_zero, mul_zero, add_zero, zero_add, pt1D_01, pt1D_12.symm,
      false_and, and_false, and_self, ↓reduceIte]
    linarith
  have hmass : matrixMass η = 1 / 2 := by
    rw [matrixMass_def, sum_matrix_threePointSet]; simp [η, pt1D_01, pt1D_12.symm]
  have htrunc : truncWasserstein 1 (1 / 2) Subtype.val Subtype.val
      threePointMu (threePointNu 0) = 1 / 4 := by
    rw [truncWasserstein_one_eq_sub_nearbyMaxValue (by norm_num) _ _ isWeightVec_threePointMu hν0]
    change 1 / 2 - nearbyMaxValue c (1 / 2) (compCostUtility c (1 / 2))
      threePointMu (threePointNu 0) = 1 / 4
    rw [← hmax.nearbyObjective_eq, nearbyObjective_eq_sum_of_isNearbyFlow hflow,
      sum_matrix_threePointSet]
    simp [compCostUtility_apply, c, η, pt1D_01, pt1D_12.symm]; norm_num
  have hW1 :=
    discreteWasserstein_threePointMu_threePointNu zero_lt_one (t := 0) ⟨le_rfl, zero_le_one⟩
  norm_num at hW1
  exact ⟨hmax, hmass, htrunc, hW1⟩

/-- **Non-vacuity witness for `W_1` and `W_∞` projections via MNF and non-uniqueness.**
On `threePointSet` with `μ = threePointMu` and `f = threePointBound`, the minimal saturation
threshold for `constUtility` equals `1`, and two distinct unit-mass optimal nearby flows at
threshold `1` induce the distinct projections `threePointNu 0` and `threePointNu 1`. -/
theorem minSaturationThreshold_threePoint_and_nonuniqueness_witness :
    let c : ↥threePointSet → ↥threePointSet → ℝ :=
      fun a b ↦ dist (a : EuclideanSpace ℝ (Fin 1)) b
    minSaturationThreshold c (fun _ ↦ constUtility) threePointMu threePointBound = 1 ∧
      ∃ η₀ η₁ : ↥threePointSet → ↥threePointSet → ℝ,
        IsMaxNearbyFlow c 1 (compCostUtility c 1) threePointMu threePointBound η₀ ∧
        matrixMass η₀ = 1 ∧
        IsMaxNearbyFlow c 1 constUtility threePointMu threePointBound η₀ ∧
        IsMaxNearbyFlow c 1 constUtility threePointMu threePointBound η₁ ∧
        (fun y ↦ ∑ x ∈ nearbyBall threePointSet 1 y, η₀ x y) = threePointNu 0 ∧
        (fun y ↦ ∑ x ∈ nearbyBall threePointSet 1 y, η₁ x y) = threePointNu 1 ∧
        threePointNu 0 ≠ threePointNu 1 := by
  intro c
  have hmass : 1 ≤ posMeasureMass threePointBound := by
    rw [posMeasureMass_threePointBound]; norm_num
  have hT_eq :
      minSaturationThreshold c (fun _ ↦ constUtility) threePointMu threePointBound = 1 := by
    rw [minSaturationThreshold_constUtility_eq_sInf_upperBoundedProbSet
      isWeightVec_threePointMu isPosMeasure_threePointBound hmass]
    have hproj0 := (isWassersteinProjection_top_iff _ isWeightVec_threePointMu).1
      (isWassersteinProjection_threePointNu ENNReal.top_ne_zero ⟨le_rfl, zero_le_one⟩)
    have hval0 := discreteWassersteinInf_threePointMu_threePointNu ⟨le_rfl, zero_le_one⟩
    refine le_antisymm ?_ (le_csInf ⟨1, threePointNu 0, hproj0.2.1, hval0⟩ ?_)
    · exact csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ discreteWassersteinInf_nonneg _ _ _ _⟩
        ⟨threePointNu 0, hproj0.2.1, hval0⟩
    · rintro _ ⟨ρ, hρ, rfl⟩; rw [← hval0]; exact hproj0.2.2 ρ hρ hρ.1
  let η₀ : ↥threePointSet → ↥threePointSet → ℝ := fun x y ↦
    if x.1 = pt1D 1 ∧ (y.1 = pt1D 1 ∨ y.1 = pt1D 2) then 1 / 2 else 0
  let η₁ : ↥threePointSet → ↥threePointSet → ℝ := fun x y ↦
    if x.1 = pt1D 1 ∧ (y.1 = pt1D 0 ∨ y.1 = pt1D 1) then 1 / 2 else 0
  have mk_flow : ∀ (g : ↥threePointSet → ↥threePointSet → ℝ) (ybad : ↥threePointSet),
      (∀ x y, g x y = if x.1 = pt1D 1 ∧ y ≠ ybad then 1 / 2 else 0) →
      IsNearbyFlow c 1 threePointMu threePointBound g ∧ matrixMass g = 1 ∧
        IsMaxNearbyFlow c 1 constUtility threePointMu threePointBound g := by
    intro g ybad hg
    have hflow : IsNearbyFlow c 1 threePointMu threePointBound g := by
      refine ⟨fun x y ↦ by rw [hg]; split_ifs <;> norm_num, fun x y hlt ↦ ?_,
        fun y ↦ ?_, fun x ↦ ?_⟩
      · dsimp only [c] at hlt
        rcases threePoint_mem_cases x with rfl | rfl | rfl <;>
          rcases threePoint_mem_cases y with rfl | rfl | rfl <;>
          simp [hg, pt1D_01, pt1D_12.symm] at hlt ⊢ <;> norm_num at hlt
      · rw [sum_threePointSet]; simp_rw [hg]; simp [pt1D_01, pt1D_12.symm]
        split_ifs <;> simp [threePointBound_def]
      · rw [sum_threePointSet]; simp_rw [hg]
        rcases threePoint_mem_cases x with rfl | rfl | rfl <;>
          rcases threePoint_mem_cases ybad with rfl | rfl | rfl <;>
          simp [threePointMu_def, pt1D_01, pt1D_02, pt1D_12, pt1D_01.symm, pt1D_02.symm,
            pt1D_12.symm] <;> norm_num
    have hmass_g : matrixMass g = 1 := by
      rw [matrixMass_def, sum_matrix_threePointSet]; simp_rw [hg]
      rcases threePoint_mem_cases ybad with rfl | rfl | rfl <;>
        simp [pt1D_01, pt1D_02, pt1D_12, pt1D_01.symm, pt1D_02.symm, pt1D_12.symm] <;> norm_num
    refine ⟨hflow, hmass_g, hflow, fun η' hη' ↦ ?_⟩
    rw [nearbyObjective_constUtility_of_isNearbyFlow hη',
      nearbyObjective_constUtility_of_isNearbyFlow hflow, ← matrixMass_def, ← matrixMass_def,
      hmass_g]
    exact hη'.sum_le_one isWeightVec_threePointMu
  obtain ⟨hflow₀, hmass₀, hmax₀_const⟩ := mk_flow η₀ tp0 (fun x y ↦ by
    rcases threePoint_mem_cases y with rfl | rfl | rfl <;>
      simp [η₀, pt1D_01, pt1D_02, pt1D_01.symm, pt1D_02.symm])
  obtain ⟨hflow₁, _, hmax₁_const⟩ := mk_flow η₁ tp2 (fun x y ↦ by
    rcases threePoint_mem_cases y with rfl | rfl | rfl <;>
      simp [η₁, pt1D_02, pt1D_12, pt1D_02.symm, pt1D_12.symm])
  have hmax₀_comp : IsMaxNearbyFlow c 1 (compCostUtility c 1) threePointMu threePointBound η₀ := by
    refine ⟨hflow₀, fun η' hη' ↦ ?_⟩
    rw [nearbyObjective_eq_sum_of_isNearbyFlow hη', nearbyObjective_eq_sum_of_isNearbyFlow hflow₀]
    have hdiag0 : η' tp0 tp0 = 0 :=
      le_antisymm ((hη'.le_left _ _).trans (by simp [threePointMu_def, pt1D_01])) (hη'.nonneg _ _)
    have hdiag2 : η' tp2 tp2 = 0 := le_antisymm
      ((hη'.le_left _ _).trans (by simp [threePointMu_def, pt1D_12.symm])) (hη'.nonneg _ _)
    have hdiag1 : η' tp1 tp1 ≤ 1 / 2 :=
      (hη'.le_right _ _).trans (by simp [threePointBound_def])
    have h02 : η' tp0 tp2 = 0 := hη'.eq_zero_of_lt (by simp [c])
    have h20 : η' tp2 tp0 = 0 := hη'.eq_zero_of_lt (by simp [c])
    simp only [sum_matrix_threePointSet, compCostUtility_apply, c, η₀, hdiag0, hdiag2, h02, h20,
      dist_pt1D, dist_self, pt1D_01, pt1D_02, pt1D_12.symm]
    norm_num; linarith
  have hball₀ : (fun y ↦ ∑ x ∈ nearbyBall threePointSet 1 y, η₀ x y) = threePointNu 0 := by
    ext y; rw [← nearbyBallRight_dist_eq]
    change ∑ x ∈ nearbyBallRight c 1 y, η₀ x y = threePointNu 0 y
    rw [hflow₀.sum_nearbyBallRight_eq, sum_threePointSet]
    rcases threePoint_mem_cases y with rfl | rfl | rfl <;>
      simp [η₀, threePointNu_def, pt1D_01, pt1D_02, pt1D_12, pt1D_01.symm, pt1D_02.symm,
        pt1D_12.symm]
  have hball₁ : (fun y ↦ ∑ x ∈ nearbyBall threePointSet 1 y, η₁ x y) = threePointNu 1 := by
    ext y; rw [← nearbyBallRight_dist_eq]
    change ∑ x ∈ nearbyBallRight c 1 y, η₁ x y = threePointNu 1 y
    rw [hflow₁.sum_nearbyBallRight_eq, sum_threePointSet]
    rcases threePoint_mem_cases y with rfl | rfl | rfl <;>
      simp [η₁, threePointNu_def, pt1D_01, pt1D_01.symm, pt1D_02.symm, pt1D_12.symm]
  exact ⟨hT_eq, η₀, η₁, hmax₀_comp, hmass₀, hmax₀_const, hmax₁_const, hball₀, hball₁,
    threePointNu_zero_ne_one⟩

end Witnesses

end Papers.arxiv_2508_10589
