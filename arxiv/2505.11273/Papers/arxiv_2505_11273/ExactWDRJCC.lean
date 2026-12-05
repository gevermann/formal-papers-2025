module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxin Xia, Yihong Zhou, Iacopo Savelli,
   Thomas Morstyn, "Bilevel Transmission Expansion Planning with Joint Chance-Constrained
   Dispatch", arXiv:2505.11273, https://arxiv.org/abs/2505.11273. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11273.WDRJCCDefs
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact 1-Wasserstein DRJCC Reformulation and Strengthening

Exact deterministic reformulations of the right-hand-side 1-Wasserstein distributionally robust
joint chance constraint (RHS-WDRJCC) from Xia, Zhou, Savelli, and Morstyn (`arXiv:2505.11273`,
Section 3 and Appendices B and D), proved under standard Lean axioms.

## Main results

* `Papers.arxiv_2505_11273.unsafeDist_eq_inf'_max`,
  `Papers.arxiv_2505_11273.unsafeDist_eq_max_inf'`,
  `Papers.arxiv_2505_11273.infDist_openSafetySet_compl_eq_unsafeDist`:
  Analytical dual-norm distance to the complement of the polyhedral safety set (eq. `eq:dist_anal`).
* `Papers.arxiv_2505_11273.orderStatistic_maximizes_linear_slack`:
  Order-statistic optimality engine for the linear slack maximization over sample distances.
* `Papers.arxiv_2505_11273.lemma1_exact_orderStatistic`:
  Lemma 1 (`lemma:1`), showing `s^*` attains the `(⌊ε N⌋₊ + 1)`-th smallest sample distance.
* `Papers.arxiv_2505_11273.theorem1_exactFeasibleSet_eq_exactStrenFeasibleSet`:
  Theorem 1 (`prop:1`), proving equivalence of `X_Exact` and the quantile-strengthened set.
* `Papers.arxiv_2505_11273.openWdrjcc_eq_exactFeasibleSet`,
  `Papers.arxiv_2505_11273.wdrjccFeasibleSet_eq_exactFeasibleSet`:
  Exact equivalence of the 1-Wasserstein DRJCC (`constr:wdrjcc`) and `X_Exact` (`eq:exact1`).
* `Papers.arxiv_2505_11273.exactMilpFeasibleSet_subset_exactFeasibleSet`,
  `Papers.arxiv_2505_11273.exactFeasibleSet_eq_exactMilpFeasibleSet`:
  Big-M MILP reformulation equivalence (Appendix B, eq. `eq:exact_MILP`).
* `Papers.arxiv_2505_11273.erratum_sup_jcc_not_equiv_wdrjcc`,
  `Papers.arxiv_2505_11273.inf_safety_iff_mem_wdrjccFeasibleSet`:
  Counterexample refuting `\sup` in eq. `eq:JCC:bilevel` and sharp `\inf` repair.
* `Papers.arxiv_2505_11273.exactStrenFeasibleSet_nonempty_witness`:
  Concrete non-vacuity witness on `ℝ²` showing `exactFeasibleSet = exactStrenFeasibleSet` is
  nonempty and a proper subset of `Set.univ`.
-/

public section

namespace Papers.arxiv_2505_11273

open MeasureTheory
open scoped ENNReal

section AnalyticalDistance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {L N P : ℕ}

private theorem exists_lt_of_ne_zero {φ : StrongDual ℝ E} (hφ : φ ≠ 0) (c : ℝ) :
    ∃ z : E, c < φ z := by
  have hne : ∃ u : E, φ u ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hφ (ContinuousLinearMap.ext hall)
  rcases hne with ⟨u, hu⟩
  have hpos : ∃ v : E, 0 < φ v := by
    rcases lt_or_gt_of_ne hu with hlt | hgt
    · exact ⟨-u, by simp [hlt]⟩
    · exact ⟨u, hgt⟩
  rcases hpos with ⟨v, hv⟩
  refine ⟨((|c| + 1) / φ v) • v, ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv.ne']
  linarith [le_abs_self c]

omit [NormedSpace ℝ E] in
private theorem infDist_iUnion_eq_inf' [NeZero P] (s : Fin P → Set E)
    (hs : ∀ p, (s p).Nonempty) (y : E) :
    Metric.infDist y (⋃ p : Fin P, s p) =
      Finset.univ.inf' Finset.univ_nonempty (fun p ↦ Metric.infDist y (s p)) := by
  apply le_antisymm
  · exact Finset.le_inf' _ _ fun p _ ↦
      Metric.infDist_le_infDist_of_subset (Set.subset_iUnion s p) (hs p)
  · refine (Metric.le_infDist (Set.nonempty_iUnion.mpr ⟨0, hs 0⟩)).mpr fun z hz ↦ ?_
    rcases Set.mem_iUnion.mp hz with ⟨p, hzp⟩
    exact (Finset.inf'_le (fun q ↦ Metric.infDist y (s q)) (Finset.mem_univ p)).trans
      (Metric.infDist_le_dist_of_mem hzp)

private theorem safetySet_compl_eq_iUnion (a : Fin P → EuclideanSpace ℝ (Fin L))
    (b : Fin P → StrongDual ℝ E) (d : Fin P → ℝ) (x : EuclideanSpace ℝ (Fin L)) :
    (safetySet a b d x)ᶜ =
      ⋃ p : Fin P, {ζ : E | d p - inner ℝ (a p) x < (-b p) ζ} := by
  ext ζ
  simp only [Set.mem_compl_iff, mem_safetySet_iff, Set.mem_iUnion, Set.mem_ofPred_eq, neg_apply]
  push Not
  constructor <;> rintro ⟨p, hp⟩ <;> exact ⟨p, by linarith⟩

private theorem openSafetySet_compl_eq_iUnion (a : Fin P → EuclideanSpace ℝ (Fin L))
    (b : Fin P → StrongDual ℝ E) (d : Fin P → ℝ) (x : EuclideanSpace ℝ (Fin L)) :
    (openSafetySet a b d x)ᶜ =
      ⋃ p : Fin P, ChanceConstrained.closedHalfspace (-b p) (d p - inner ℝ (a p) x) := by
  ext ζ
  simp only [Set.mem_compl_iff, mem_openSafetySet_iff, Set.mem_iUnion,
    ChanceConstrained.mem_closedHalfspace_iff, neg_apply]
  push Not
  constructor <;> rintro ⟨p, hp⟩ <;> exact ⟨p, by linarith⟩

private theorem max_div_norm_neg_eq (a : Fin P → EuclideanSpace ℝ (Fin L))
    (b : Fin P → StrongDual ℝ E) (d : Fin P → ℝ) (x : EuclideanSpace ℝ (Fin L))
    (ζ : E) (p : Fin P) :
    max (d p - inner ℝ (a p) x - (-b p) ζ) 0 / ‖-b p‖ =
      max 0 ((b p ζ + d p - inner ℝ (a p) x) / ‖b p‖) := by
  rw [norm_neg, neg_apply]
  have heq : d p - inner ℝ (a p) x - -(b p ζ) = b p ζ + d p - inner ℝ (a p) x := by ring
  rw [heq]
  rcases le_total (b p ζ + d p - inner ℝ (a p) x) 0 with h | h
  · rw [max_eq_right h, zero_div, max_eq_left (div_nonpos_of_nonpos_of_nonneg h (norm_nonneg _))]
  · rw [max_eq_left h, max_eq_right (div_nonneg h (norm_nonneg _))]

private theorem unsafeDist_eq_inf'_aux [NeZero P] [Nontrivial E]
    (a : Fin P → EuclideanSpace ℝ (Fin L)) (b : Fin P → StrongDual ℝ E)
    (d : Fin P → ℝ) (hb : ∀ p, b p ≠ 0) (x : EuclideanSpace ℝ (Fin L)) (ζ : E) :
    unsafeDist a b d x ζ =
      Finset.univ.inf' Finset.univ_nonempty
        (fun p ↦ max 0 ((b p ζ + d p - inner ℝ (a p) x) / ‖b p‖)) := by
  rw [unsafeDist_def, safetySet_compl_eq_iUnion, infDist_iUnion_eq_inf']
  · congr 1
    funext p
    rw [ChanceConstrained.infDist_strictHalfspace_eq (neg_ne_zero.mpr (hb p)), max_div_norm_neg_eq]
  · intro p
    exact exists_lt_of_ne_zero (neg_ne_zero.mpr (hb p)) (d p - inner ℝ (a p) x)

/-- Analytical dual-norm distance from a sample `ξ i` to the unsafe set `(safetySet a b d x)ᶜ`
(`manuscript.tex`, eq. `eq:dist_anal`). -/
theorem unsafeDist_eq_inf'_max [NeZero P] [Nontrivial E]
    (a : Fin P → EuclideanSpace ℝ (Fin L)) (b : Fin P → StrongDual ℝ E)
    (d : Fin P → ℝ) (ξ : Fin N → E) (hb : ∀ p, b p ≠ 0)
    (x : EuclideanSpace ℝ (Fin L)) (i : Fin N) :
    unsafeDist a b d x (ξ i) =
      Finset.univ.inf' Finset.univ_nonempty (fun p ↦ max 0 (margin a b d ξ x i p)) := by
  simpa [margin_apply] using unsafeDist_eq_inf'_aux a b d hb x (ξ i)

/-- Pulling `max 0` outside the finite minimum in the analytical distance formula
(`manuscript.tex`, eq. `eq:dist_anal`). -/
theorem unsafeDist_eq_max_inf' [NeZero P] [Nontrivial E]
    (a : Fin P → EuclideanSpace ℝ (Fin L)) (b : Fin P → StrongDual ℝ E)
    (d : Fin P → ℝ) (ξ : Fin N → E) (hb : ∀ p, b p ≠ 0)
    (x : EuclideanSpace ℝ (Fin L)) (i : Fin N) :
    unsafeDist a b d x (ξ i) =
      max 0 (Finset.univ.inf' Finset.univ_nonempty (fun p ↦ margin a b d ξ x i p)) := by
  rw [unsafeDist_eq_inf'_max a b d ξ hb x i]
  apply le_antisymm
  · obtain ⟨p₀, -, hp₀⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun p ↦ margin a b d ξ x i p)
    rw [hp₀]
    exact Finset.inf'_le (fun p ↦ max 0 (margin a b d ξ x i p)) (Finset.mem_univ p₀)
  · refine max_le (Finset.le_inf' _ _ fun p _ ↦ le_max_left _ _) ?_
    exact Finset.le_inf' _ _ fun p _ ↦
      (Finset.inf'_le (fun q ↦ margin a b d ξ x i q) (Finset.mem_univ p)).trans (le_max_right _ _)

/-- The distance to `(openSafetySet a b d x)ᶜ` equals `unsafeDist a b d x ζ`. -/
theorem infDist_openSafetySet_compl_eq_unsafeDist [NeZero P] [Nontrivial E]
    (a : Fin P → EuclideanSpace ℝ (Fin L)) (b : Fin P → StrongDual ℝ E)
    (d : Fin P → ℝ) (hb : ∀ p, b p ≠ 0) (x : EuclideanSpace ℝ (Fin L)) (ζ : E) :
    Metric.infDist ζ (openSafetySet a b d x)ᶜ = unsafeDist a b d x ζ := by
  rw [unsafeDist_eq_inf'_aux a b d hb x ζ, openSafetySet_compl_eq_iUnion, infDist_iUnion_eq_inf']
  · congr 1
    funext p
    rw [ChanceConstrained.infDist_closedHalfspace_eq (neg_ne_zero.mpr (hb p)), max_div_norm_neg_eq]
  · intro p
    obtain ⟨z, hz⟩ := exists_lt_of_ne_zero (neg_ne_zero.mpr (hb p)) (d p - inner ℝ (a p) x)
    exact ⟨z, hz.le⟩

end AnalyticalDistance

section OrderStatisticEngine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {L N P : ℕ}

/-- The `(⌊ε N⌋₊ + 1)`-th order statistic maximizes the linear slack objective
`ε * N * s - ∑ i, r i` over all `r i ≥ max 0 (s - val i)`. -/
theorem orderStatistic_maximizes_linear_slack {ε : ℝ}
    (hN : 0 < N) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (val : Fin N → ℝ)
    (s : ℝ) (r : Fin N → ℝ) (hr : ∀ i, 0 ≤ r i) (hbound : ∀ i, s - r i ≤ val i) :
    ε * (N : ℝ) * s - ∑ i, r i ≤
      ε * (N : ℝ) * TauCeti.orderStatistic (rankIdx hN hε) val -
        ∑ i, max 0 (TauCeti.orderStatistic (rankIdx hN hε) val - val i) := by
  classical
  set sStar : ℝ := TauCeti.orderStatistic (rankIdx hN hε) val
  have hsum_r : ∑ i, max 0 (s - val i) ≤ ∑ i, r i :=
    Finset.sum_le_sum fun i _ ↦ max_le (hr i) (by linarith [hbound i])
  suffices hred :
      ε * (N : ℝ) * s - ∑ i, max 0 (s - val i) ≤
        ε * (N : ℝ) * sStar - ∑ i, max 0 (sStar - val i) by
    linarith
  rcases le_total sStar s with hge | hle
  · set A : Finset (Fin N) := Finset.univ.filter fun i ↦ val i ≤ sStar
    have hcard_gt : (rankIdx hN hε : ℕ) < A.card :=
      (TauCeti.orderStatistic_le_iff (rankIdx hN hε) val sStar).mp le_rfl
    have hεN_le : ε * (N : ℝ) ≤ (A.card : ℝ) := by
      have h1 : ε * (N : ℝ) < (⌊ε * (N : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : ⌊ε * (N : ℝ)⌋₊ + 1 ≤ A.card := by simpa [rankIdx_val] using hcard_gt
      have h3 : (⌊ε * (N : ℝ)⌋₊ : ℝ) + 1 ≤ (A.card : ℝ) := by exact_mod_cast h2
      linarith
    have hdiff_ge :
        (A.card : ℝ) * (s - sStar) ≤
          ∑ i : Fin N, (max 0 (s - val i) - max 0 (sStar - val i)) := by
      calc (A.card : ℝ) * (s - sStar)
          = ∑ _i ∈ A, (s - sStar) := by simp; ring
        _ = ∑ i ∈ A, (max 0 (s - val i) - max 0 (sStar - val i)) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hvi : val i ≤ sStar := (Finset.mem_filter.mp hi).2
            rw [max_eq_right (by linarith), max_eq_right (by linarith)]
            ring
        _ ≤ ∑ i ∈ Finset.univ, (max 0 (s - val i) - max 0 (sStar - val i)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun i _ _ ↦ by
              linarith [max_le_max_left (0 : ℝ) (show sStar - val i ≤ s - val i by linarith)]
    have hsum_sub :
        ∑ i : Fin N, (max 0 (s - val i) - max 0 (sStar - val i)) =
          ∑ i, max 0 (s - val i) - ∑ i, max 0 (sStar - val i) := Finset.sum_sub_distrib _ _
    have hmul : ε * (N : ℝ) * (s - sStar) ≤ (A.card : ℝ) * (s - sStar) :=
      mul_le_mul_of_nonneg_right hεN_le (by linarith)
    linarith
  · set B : Finset (Fin N) := Finset.univ.filter fun i ↦ val i < sStar
    have hcard_le : B.card ≤ (rankIdx hN hε : ℕ) := by
      have hnot : ¬ ((rankIdx hN hε : ℕ) < B.card) := by
        rw [← TauCeti.orderStatistic_lt_iff (rankIdx hN hε) val sStar]
        exact lt_irrefl sStar
      exact le_of_not_gt hnot
    have hB_le : (B.card : ℝ) ≤ ε * (N : ℝ) := by
      have h1 : (B.card : ℝ) ≤ (⌊ε * (N : ℝ)⌋₊ : ℝ) := by
        simpa [rankIdx_val] using (Nat.cast_le (α := ℝ)).mpr hcard_le
      have h2 : (⌊ε * (N : ℝ)⌋₊ : ℝ) ≤ ε * (N : ℝ) :=
        Nat.floor_le (mul_nonneg hε.1.le (Nat.cast_nonneg N))
      linarith
    have hdiff_le :
        ∑ i : Fin N, (max 0 (sStar - val i) - max 0 (s - val i)) ≤
          (B.card : ℝ) * (sStar - s) := by
      calc ∑ i : Fin N, (max 0 (sStar - val i) - max 0 (s - val i))
          = ∑ i ∈ B, (max 0 (sStar - val i) - max 0 (s - val i)) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ B) fun i _ hi ↦ ?_
            have hvi : sStar ≤ val i := not_lt.mp (by simpa [B] using hi)
            rw [max_eq_left (by linarith), max_eq_left (by linarith), sub_self]
        _ ≤ ∑ _i ∈ B, (sStar - s) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hvi : val i < sStar := (Finset.mem_filter.mp hi).2
            rw [max_eq_right (by linarith)]
            linarith [le_max_right 0 (s - val i)]
        _ = (B.card : ℝ) * (sStar - s) := by simp; ring
    have hsum_sub :
        ∑ i : Fin N, (max 0 (sStar - val i) - max 0 (s - val i)) =
          ∑ i, max 0 (sStar - val i) - ∑ i, max 0 (s - val i) := Finset.sum_sub_distrib _ _
    have hmul : (B.card : ℝ) * (sStar - s) ≤ ε * (N : ℝ) * (sStar - s) :=
      mul_le_mul_of_nonneg_right hB_le (by linarith)
    linarith

/-- Lemma 1 (`manuscript.tex`, `lemma:1`): for any `x ∈ exactFeasibleSet`, the `(⌊ε N⌋₊ + 1)`-th
smallest sample distance `s` with slacks `r i = max 0 (s - unsafeDist a b d x (ξ i))` certifies
membership in `exactFeasibleSet`. -/
theorem lemma1_exact_orderStatistic [NeZero P] [Nontrivial E]
    {X : Set (EuclideanSpace ℝ (Fin L))} {a : Fin P → EuclideanSpace ℝ (Fin L)}
    {b : Fin P → StrongDual ℝ E} {d : Fin P → ℝ} {ξ : Fin N → E} {ε θ : ℝ}
    {x : EuclideanSpace ℝ (Fin L)}
    (hN : 0 < N) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hb : ∀ p, b p ≠ 0)
    (hx : x ∈ exactFeasibleSet X a b d ξ ε θ) :
    ∃ (s : ℝ) (r : Fin N → ℝ),
      s = TauCeti.orderStatistic (rankIdx hN hε) (fun i ↦ unsafeDist a b d x (ξ i)) ∧
      r = (fun i ↦ max 0 (s - unsafeDist a b d x (ξ i))) ∧
      0 ≤ s ∧ (∀ i, 0 ≤ r i) ∧
      θ * (N : ℝ) ≤ ε * (N : ℝ) * s - ∑ i, r i ∧
      ∀ i p, s - r i ≤ max 0 (margin a b d ξ x i p) := by
  rcases mem_exactFeasibleSet_iff.mp hx with ⟨_, s₀, r₀, _, hr₀, hbudget₀, hmargin₀⟩
  set val : Fin N → ℝ := fun i ↦ unsafeDist a b d x (ξ i)
  set s : ℝ := TauCeti.orderStatistic (rankIdx hN hε) val
  set r : Fin N → ℝ := fun i ↦ max 0 (s - val i)
  have hbound₀ : ∀ i, s₀ - r₀ i ≤ val i := fun i ↦ by
    change s₀ - r₀ i ≤ unsafeDist a b d x (ξ i)
    rw [unsafeDist_eq_inf'_max a b d ξ hb x i]
    exact Finset.le_inf' _ _ fun p _ ↦ hmargin₀ i p
  have hs0 : 0 ≤ s := by
    rw [show s = val (Tuple.sort val (rankIdx hN hε)) from TauCeti.orderStatistic_def _ _]
    change 0 ≤ unsafeDist a b d x (ξ _)
    rw [unsafeDist_def]
    exact Metric.infDist_nonneg
  refine ⟨s, r, rfl, rfl, hs0, fun i ↦ le_max_left _ _,
    hbudget₀.trans (orderStatistic_maximizes_linear_slack hN hε val s₀ r₀ hr₀ hbound₀),
    fun i p ↦ ?_⟩
  have h1 : s - r i ≤ val i := by linarith [le_max_right (0 : ℝ) (s - val i)]
  have h2 : val i ≤ max 0 (margin a b d ξ x i p) := by
    change unsafeDist a b d x (ξ i) ≤ _
    rw [unsafeDist_eq_inf'_max a b d ξ hb x i]
    exact Finset.inf'_le (fun q ↦ max 0 (margin a b d ξ x i q)) (Finset.mem_univ p)
  exact h1.trans h2

private theorem quantileMargin_eq_orderStatistic {ε : ℝ}
    (hN : 0 < N) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (a : Fin P → EuclideanSpace ℝ (Fin L)) (b : Fin P → StrongDual ℝ E)
    (d : Fin P → ℝ) (ξ : Fin N → E) (x : EuclideanSpace ℝ (Fin L)) (p : Fin P) :
    quantileMargin hN hε a b d ξ x p =
      TauCeti.orderStatistic (rankIdx hN hε) (fun i ↦ margin a b d ξ x i p) := by
  let g : ℝ → ℝ := fun t ↦ (t + d p - inner ℝ (a p) x) / ‖b p‖
  have hg : Monotone g := fun _ _ ht ↦ div_le_div_of_nonneg_right (by linarith) (norm_nonneg (b p))
  have hcomp := TauCeti.orderStatistic_comp_of_monotone g hg (rankIdx hN hε) (fun i ↦ b p (ξ i))
  simpa [quantileMargin_def, quantile_def, margin_apply, Function.comp_def, g] using hcomp.symm

/-- Theorem 1 (`manuscript.tex`, `prop:1`): adding the quantile inequalities `s ≤ f_p^*(x)` leaves
the exact feasible set unchanged when `θ > 0`. -/
theorem theorem1_exactFeasibleSet_eq_exactStrenFeasibleSet [NeZero P] [Nontrivial E]
    {ε θ : ℝ} (hN : 0 < N) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hθ : 0 < θ)
    (X : Set (EuclideanSpace ℝ (Fin L)))
    (a : Fin P → EuclideanSpace ℝ (Fin L)) (b : Fin P → StrongDual ℝ E)
    (d : Fin P → ℝ) (ξ : Fin N → E) (hb : ∀ p, b p ≠ 0) :
    exactFeasibleSet X a b d ξ ε θ = exactStrenFeasibleSet hN hε X a b d ξ θ := by
  classical
  apply Set.Subset.antisymm
  · intro x hx
    have hxX : x ∈ X := (mem_exactFeasibleSet_iff.mp hx).1
    obtain ⟨s, r, hs_eq, _, hs0, hr0, hbudget, hmargin⟩ :=
      lemma1_exact_orderStatistic hN hε hb hx
    refine mem_exactStrenFeasibleSet_iff.mpr ⟨hxX, s, r, hs0, hr0, hbudget, hmargin, fun p ↦ ?_⟩
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hs_pos : 0 < s := by
      have hsum0 : 0 ≤ ∑ i, r i := Finset.sum_nonneg fun i _ ↦ hr0 i
      have hεN_pos : 0 < ε * (N : ℝ) := mul_pos hε.1 hN_pos
      have hprod_pos : 0 < ε * (N : ℝ) * s := by nlinarith
      nlinarith
    rw [quantileMargin_eq_orderStatistic hN hε a b d ξ x p]
    by_contra hnot
    have hcard_lt :
        (rankIdx hN hε : ℕ) < (Finset.univ.filter fun i ↦ margin a b d ξ x i p < s).card :=
      (TauCeti.orderStatistic_lt_iff (rankIdx hN hε) _ s).mp (lt_of_not_ge hnot)
    have hsub :
        (Finset.univ.filter fun i ↦ margin a b d ξ x i p < s) ⊆
          (Finset.univ.filter fun i ↦ unsafeDist a b d x (ξ i) < s) := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      rw [unsafeDist_eq_inf'_max a b d ξ hb x i]
      exact (Finset.inf'_le (fun q ↦ max 0 (margin a b d ξ x i q)) (Finset.mem_univ p)).trans_lt
        (max_lt hs_pos (Finset.mem_filter.mp hi).2)
    have hs_lt : TauCeti.orderStatistic (rankIdx hN hε) (fun i ↦ unsafeDist a b d x (ξ i)) < s :=
      (TauCeti.orderStatistic_lt_iff (rankIdx hN hε) _ s).mpr
        (hcard_lt.trans_le (Finset.card_le_card hsub))
    linarith
  · intro x hx
    rcases mem_exactStrenFeasibleSet_iff.mp hx with ⟨hxX, s, r, hs0, hr0, hbudget, hmargin, _⟩
    exact mem_exactFeasibleSet_iff.mpr ⟨hxX, s, r, hs0, hr0, hbudget, hmargin⟩

end OrderStatisticEngine

section WassersteinExactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {L N P : ℕ}

private theorem isOpen_openSafetySet (a : Fin P → EuclideanSpace ℝ (Fin L))
    (b : Fin P → StrongDual ℝ E) (d : Fin P → ℝ) (x : EuclideanSpace ℝ (Fin L)) :
    IsOpen (openSafetySet a b d x) := by
  have heq : openSafetySet a b d x =
      ⋂ p : Fin P, ChanceConstrained.openHalfspace (-b p) (d p - inner ℝ (a p) x) := by
    ext ζ
    simp only [mem_openSafetySet_iff, Set.mem_iInter, ChanceConstrained.mem_openHalfspace_iff,
      neg_apply]
    constructor <;> intro h p <;> linarith [h p]
  rw [heq]
  exact isOpen_iInter_of_finite fun p ↦ ChanceConstrained.isOpen_openHalfspace _ _

private theorem isClosed_safetySet (a : Fin P → EuclideanSpace ℝ (Fin L))
    (b : Fin P → StrongDual ℝ E) (d : Fin P → ℝ) (x : EuclideanSpace ℝ (Fin L)) :
    IsClosed (safetySet a b d x) := by
  have heq : safetySet a b d x =
      ⋂ p : Fin P, {ζ : E | 0 ≤ b p ζ + d p - inner ℝ (a p) x} := by
    ext ζ; simp
  rw [heq]
  exact isClosed_iInter fun p ↦
    isClosed_le continuous_const (((b p).continuous.add continuous_const).sub continuous_const)

private theorem openSafetySet_compl_nonempty [NeZero P]
    (a : Fin P → EuclideanSpace ℝ (Fin L)) (b : Fin P → StrongDual ℝ E)
    (d : Fin P → ℝ) (hb : ∀ p, b p ≠ 0) (x : EuclideanSpace ℝ (Fin L)) :
    (openSafetySet a b d x)ᶜ.Nonempty := by
  obtain ⟨z, hz⟩ := exists_lt_of_ne_zero (neg_ne_zero.mpr (hb 0)) (d 0 - inner ℝ (a 0) x)
  exact ⟨z, by rw [openSafetySet_compl_eq_iUnion]; exact Set.mem_iUnion.mpr ⟨0, hz.le⟩⟩

/-- Exact deterministic reformulation of the open-safety-set 1-Wasserstein DRJCC. -/
theorem openWdrjcc_eq_exactFeasibleSet [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] [NeZero P]
    {ε θ : ℝ} (hN : 0 < N) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hθ : 0 < θ)
    (X : Set (EuclideanSpace ℝ (Fin L)))
    (a : Fin P → EuclideanSpace ℝ (Fin L)) (b : Fin P → StrongDual ℝ E)
    (d : Fin P → ℝ) (ξ : Fin N → E) (hb : ∀ p, b p ≠ 0) :
    {x ∈ X | ∀ P_meas ∈ ChanceConstrained.empiricalWassersteinBall 1 Set.univ ξ θ,
      P_meas.real (openSafetySet a b d x)ᶜ ≤ ε} =
      exactFeasibleSet X a b d ξ ε θ := by
  ext x
  simp only [Set.mem_ofPred_eq, mem_exactFeasibleSet_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [ChanceConstrained.drcc_iff_exists_deterministic hN ξ
    (isOpen_openSafetySet a b d x) (openSafetySet_compl_nonempty a b d hb x) hθ hε]
  constructor
  · rintro ⟨s, hs0, r, hr0, hbudget, hdist⟩
    refine ⟨s, r, hs0, hr0, by linarith, fun i p ↦ ?_⟩
    have hi := hdist i
    rw [infDist_openSafetySet_compl_eq_unsafeDist a b d hb x (ξ i),
      unsafeDist_eq_inf'_max a b d ξ hb x i] at hi
    exact hi.trans (Finset.inf'_le (fun q ↦ max 0 (margin a b d ξ x i q)) (Finset.mem_univ p))
  · rintro ⟨s, r, hs0, hr0, hbudget, hmargin⟩
    refine ⟨s, hs0, r, hr0, by linarith, fun i ↦ ?_⟩
    rw [infDist_openSafetySet_compl_eq_unsafeDist a b d hb x (ξ i),
      unsafeDist_eq_inf'_max a b d ξ hb x i]
    exact Finset.le_inf' _ _ fun p _ ↦ hmargin i p

private noncomputable def piecewiseShift :
    ∀ {m : ℕ}, (Fin m → Set E) → (Fin m → E) → E → E
  | 0, _, _, ζ => ζ
  | _ + 1, A, v, ζ =>
      by
        classical
        exact if ζ ∈ A 0 then ζ + v 0
          else piecewiseShift (fun p ↦ A p.succ) (fun p ↦ v p.succ) ζ

omit [NormedSpace ℝ E] in
private theorem measurable_piecewiseShift [MeasurableSpace E] [BorelSpace E] :
    ∀ {m : ℕ} (A : Fin m → Set E) (v : Fin m → E),
      (∀ p, MeasurableSet (A p)) → Measurable (piecewiseShift A v)
  | 0, _, _, _ => measurable_id
  | _ + 1, A, v, hA => by
      classical
      simpa [piecewiseShift] using Measurable.ite (hA 0)
        (continuous_id.add continuous_const).measurable
        (measurable_piecewiseShift (fun p ↦ A p.succ) (fun p ↦ v p.succ) (fun p ↦ hA p.succ))

omit [NormedSpace ℝ E] in
private theorem edist_piecewiseShift_le {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ {m : ℕ} (A : Fin m → Set E) (v : Fin m → E),
      (∀ p, ‖v p‖ ≤ δ) → ∀ ζ : E, edist ζ (piecewiseShift A v ζ) ≤ ENNReal.ofReal δ
  | 0, _, _, _, ζ => by simp [piecewiseShift]
  | _ + 1, A, v, hv, ζ => by
      classical
      simp only [piecewiseShift]
      split_ifs with h0
      · rw [edist_dist, dist_eq_norm, sub_add_cancel_left, norm_neg]
        exact ENNReal.ofReal_le_ofReal (hv 0)
      · exact edist_piecewiseShift_le hδ (fun p ↦ A p.succ) (fun p ↦ v p.succ)
          (fun p ↦ hv p.succ) ζ

omit [NormedSpace ℝ E] in
private theorem piecewiseShift_mem_of_mem_iUnion :
    ∀ {m : ℕ} (A : Fin m → Set E) (v : Fin m → E) {ζ : E},
      ζ ∈ ⋃ p, A p → ∃ p : Fin m, ζ ∈ A p ∧ piecewiseShift A v ζ = ζ + v p
  | 0, _, _, _, hζ => by simp at hζ
  | m + 1, A, v, ζ, hζ => by
      classical
      by_cases h0 : ζ ∈ A 0
      · exact ⟨0, h0, by simp [piecewiseShift, h0]⟩
      · have hrest : ζ ∈ ⋃ p : Fin m, A p.succ := by
          rcases Set.mem_iUnion.mp hζ with ⟨p, hp⟩
          exact Fin.cases (fun h ↦ False.elim (h0 h))
            (fun q hq ↦ Set.mem_iUnion.mpr ⟨q, hq⟩) p hp
        obtain ⟨q, hqA, hqshift⟩ :=
          piecewiseShift_mem_of_mem_iUnion (fun p : Fin m ↦ A p.succ) (fun p : Fin m ↦ v p.succ)
            hrest
        exact ⟨q.succ, hqA, by simp [piecewiseShift, h0, hqshift]⟩

private theorem exists_neg_shift {φ : StrongDual ℝ E} (hφ : φ ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : E, ‖v‖ ≤ δ ∧ φ v < 0 := by
  obtain ⟨u, hu⟩ := exists_lt_of_ne_zero (neg_ne_zero.mpr hφ) 0
  have hφu : φ u < 0 := by simpa using hu
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hφu; exact lt_irrefl 0 hφu
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  refine ⟨(δ / ‖u‖) • u, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hδ.le hnorm_pos.le),
      div_mul_cancel₀ _ hnorm_pos.ne']
  · rw [map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (div_pos hδ hnorm_pos) hφu

/-- Exact equivalence of the 1-Wasserstein DRJCC feasible set (eq. `constr:wdrjcc`) and the
deterministic exact feasible set `exactFeasibleSet` (eq. `eq:exact1`). -/
theorem wdrjccFeasibleSet_eq_exactFeasibleSet [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] [NeZero P]
    {ε θ : ℝ} (hN : 0 < N) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hθ : 0 < θ)
    (X : Set (EuclideanSpace ℝ (Fin L)))
    (a : Fin P → EuclideanSpace ℝ (Fin L)) (b : Fin P → StrongDual ℝ E)
    (d : Fin P → ℝ) (ξ : Fin N → E) (hb : ∀ p, b p ≠ 0) :
    wdrjccFeasibleSet X a b d ξ ε θ = exactFeasibleSet X a b d ξ ε θ := by
  apply Set.Subset.antisymm
  · intro x hx
    rcases mem_wdrjccFeasibleSet_iff.mp hx with ⟨hxX, hx_ball⟩
    have hsub_exact : ∀ θ' ∈ Set.Ioo (0 : ℝ) θ, x ∈ exactFeasibleSet X a b d ξ ε θ' := by
      intro θ' hθ'
      rw [← openWdrjcc_eq_exactFeasibleSet hN hε hθ'.1 X a b d ξ hb]
      refine ⟨hxX, fun P_meas hP ↦ ?_⟩
      let δ : ℝ := (θ - θ') / 2
      have hδ : 0 < δ := by dsimp [δ]; linarith [hθ'.2]
      choose v hv_norm hv_neg using fun p : Fin P ↦ exists_neg_shift (hb p) hδ
      let A : Fin P → Set E :=
        fun p ↦ ChanceConstrained.closedHalfspace (-b p) (d p - inner ℝ (a p) x)
      let T : E → E := piecewiseShift A v
      have hT_meas : Measurable T :=
        measurable_piecewiseShift A v fun p ↦
          (ChanceConstrained.isClosed_closedHalfspace _ _).measurableSet
      have : IsProbabilityMeasure P_meas := hP.1
      set Q : Measure E := P_meas.map T
      have hQ_prob : IsProbabilityMeasure Q :=
        ⟨by rw [Measure.map_apply hT_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have hQ_ball : Q ∈ ChanceConstrained.empiricalWassersteinBall 1 Set.univ ξ θ := by
        refine ⟨hQ_prob, by simp, ?_⟩
        have htri := TauCeti.wassersteinEDist_triangle measurable_edist le_rfl Q P_meas
          (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure E)
        have hcomm := TauCeti.wassersteinEDist_comm measurable_edist 1 Q P_meas
        have hmap := TauCeti.wassersteinEDist_map_le (μ := P_meas) measurable_edist
          hT_meas.aemeasurable 1
        have hed_meas : Measurable fun ζ : E ↦ edist ζ (T ζ) :=
          measurable_edist.comp (measurable_id.prodMk hT_meas)
        have heLp : eLpNorm (fun ζ ↦ edist ζ (T ζ)) 1 P_meas ≤ ENNReal.ofReal δ := by
          rw [eLpNorm_one_eq_lintegral_eNorm hed_meas.aestronglyMeasurable]
          calc ∫⁻ ζ, ‖edist ζ (T ζ)‖ₑ ∂P_meas
              ≤ ∫⁻ _ζ, ENNReal.ofReal δ ∂P_meas := lintegral_mono fun ζ ↦ by
                simpa using edist_piecewiseShift_le hδ.le A v hv_norm ζ
            _ = ENNReal.ofReal δ * P_meas Set.univ := lintegral_const _
            _ = ENNReal.ofReal δ := by simp
        calc TauCeti.wassersteinEDist 1 Q
              (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure E)
            ≤ TauCeti.wassersteinEDist 1 Q P_meas +
              TauCeti.wassersteinEDist 1 P_meas
                (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure E) := htri
          _ = TauCeti.wassersteinEDist 1 P_meas Q +
              TauCeti.wassersteinEDist 1 P_meas
                (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure E) := by rw [hcomm]
          _ ≤ ENNReal.ofReal δ + ENNReal.ofReal θ' := add_le_add (hmap.trans heLp) hP.2.2
          _ = ENNReal.ofReal (δ + θ') := (ENNReal.ofReal_add hδ.le hθ'.1.le).symm
          _ ≤ ENNReal.ofReal θ := ENNReal.ofReal_le_ofReal (by dsimp [δ]; linarith [hθ'.2])
      have hpre : (openSafetySet a b d x)ᶜ ⊆ T ⁻¹' (safetySet a b d x)ᶜ := by
        intro ζ hζ
        rw [openSafetySet_compl_eq_iUnion] at hζ
        obtain ⟨p, hpA, hpT⟩ := piecewiseShift_mem_of_mem_iUnion A v hζ
        change T ζ ∈ (safetySet a b d x)ᶜ
        rw [Set.mem_compl_iff, mem_safetySet_iff]
        push Not
        refine ⟨p, ?_⟩
        have hbp : d p - inner ℝ (a p) x ≤ -b p ζ := by simpa [A] using hpA
        dsimp only [T]
        rw [hpT, map_add]
        linarith [hv_neg p]
      have hmeas_le : P_meas (openSafetySet a b d x)ᶜ ≤ Q (safetySet a b d x)ᶜ :=
        (measure_mono hpre).trans_eq
          (Measure.map_apply hT_meas (isClosed_safetySet a b d x).measurableSet.compl).symm
      exact (ENNReal.toReal_mono (measure_ne_top Q _) hmeas_le).trans (hx_ball Q hQ_ball)
    have hx_half : x ∈ exactFeasibleSet X a b d ξ ε (θ / 2) :=
      hsub_exact (θ / 2) ⟨by linarith, by linarith⟩
    obtain ⟨s, r, hs_eq, hr_eq, hs0, hr0, _, hmargin⟩ :=
      lemma1_exact_orderStatistic hN hε hb hx_half
    refine mem_exactFeasibleSet_iff.mpr ⟨hxX, s, r, hs0, hr0, ?_, hmargin⟩
    by_contra hlt
    push Not at hlt
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    set rhs : ℝ := ε * (N : ℝ) * s - ∑ i, r i
    have hrhs_div : rhs / (N : ℝ) < θ := (div_lt_iff₀ hN_pos).mpr hlt
    set θ' : ℝ := max (θ / 2) ((θ + rhs / (N : ℝ)) / 2)
    have hx' : x ∈ exactFeasibleSet X a b d ξ ε θ' :=
      hsub_exact θ' ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _),
        max_lt (by linarith) (by linarith)⟩
    obtain ⟨s', r', hs'_eq, hr'_eq, _, _, hbudget', _⟩ :=
      lemma1_exact_orderStatistic hN hε hb hx'
    have hss' : s' = s := hs'_eq.trans hs_eq.symm
    have hrr' : r' = r := by rw [hr'_eq, hr_eq, hss']
    rw [hss', hrr'] at hbudget'
    have hmul : rhs < θ' * (N : ℝ) :=
      (div_lt_iff₀ hN_pos).mp (lt_of_lt_of_le (by linarith) (le_max_right _ _))
    linarith
  · rw [← openWdrjcc_eq_exactFeasibleSet hN hε hθ X a b d ξ hb]
    intro x hx
    refine mem_wdrjccFeasibleSet_iff.mpr ⟨hx.1, fun P_meas hP ↦ ?_⟩
    have : IsProbabilityMeasure P_meas := hP.1
    have hle : P_meas (safetySet a b d x)ᶜ ≤ P_meas (openSafetySet a b d x)ᶜ :=
      measure_mono (Set.compl_subset_compl.mpr (openSafetySet_subset_safetySet a b d x))
    exact (ENNReal.toReal_mono (measure_ne_top P_meas _) hle).trans (hx.2 P_meas hP)

end WassersteinExactness

section ExactMILP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {L N P : ℕ}

/-- Any point feasible for the exact Big-M MILP formulation belongs to `exactFeasibleSet`
(`manuscript.tex`, Appendix B, eq. `eq:exact_MILP`). -/
theorem exactMilpFeasibleSet_subset_exactFeasibleSet
    (X : Set (EuclideanSpace ℝ (Fin L)))
    (a : Fin P → EuclideanSpace ℝ (Fin L)) (b : Fin P → StrongDual ℝ E)
    (d : Fin P → ℝ) (ξ : Fin N → E) (ε θ M : ℝ) :
    exactMilpFeasibleSet X a b d ξ ε θ M ⊆ exactFeasibleSet X a b d ξ ε θ := by
  intro x hx
  rcases mem_exactMilpFeasibleSet_iff.mp hx with
    ⟨hxX, z, s, r, hbin, hs0, hr0, hbudget, hm1, hm2⟩
  refine mem_exactFeasibleSet_iff.mpr ⟨hxX, s, r, hs0, hr0, hbudget, fun i p ↦ ?_⟩
  rcases (Optimization.isBinary_iff (z i)).mp (hbin i) with hz0 | hz1
  · have h1 := hm1 i p
    rw [hz0, mul_zero, add_zero] at h1
    exact h1.trans (le_max_right _ _)
  · have h2 := hm2 i
    rw [hz1, sub_self, mul_zero] at h2
    exact h2.trans (le_max_left _ _)

/-- Exact equivalence between `exactFeasibleSet` and the Big-M MILP feasible set whenever `M`
dominates all absolute normalized constraint margins (`manuscript.tex`, eq. `eq:exact_MILP`). -/
theorem exactFeasibleSet_eq_exactMilpFeasibleSet [NeZero P] [Nontrivial E]
    {ε θ M : ℝ} (hN : 0 < N) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (X : Set (EuclideanSpace ℝ (Fin L)))
    (a : Fin P → EuclideanSpace ℝ (Fin L)) (b : Fin P → StrongDual ℝ E)
    (d : Fin P → ℝ) (ξ : Fin N → E) (hb : ∀ p, b p ≠ 0)
    (hM_bound : ∀ x ∈ X, ∀ i p, |margin a b d ξ x i p| ≤ M) :
    exactFeasibleSet X a b d ξ ε θ = exactMilpFeasibleSet X a b d ξ ε θ M := by
  classical
  apply Set.Subset.antisymm
  · intro x hx
    have hxX : x ∈ X := (mem_exactFeasibleSet_iff.mp hx).1
    obtain ⟨s, r, _, hr_eq, hs0, hr0, hbudget, _⟩ := lemma1_exact_orderStatistic hN hε hb hx
    let z : Fin N → ℝ := fun i ↦ if unsafeDist a b d x (ξ i) = 0 then 1 else 0
    have hsr_le : ∀ i, s - r i ≤ unsafeDist a b d x (ξ i) := fun i ↦ by
      rw [hr_eq]; linarith [le_max_right (0 : ℝ) (s - unsafeDist a b d x (ξ i))]
    have hdist_le_margin : ∀ i p, unsafeDist a b d x (ξ i) ≠ 0 →
        unsafeDist a b d x (ξ i) ≤ margin a b d ξ x i p := by
      intro i p h0
      have hpos : 0 < unsafeDist a b d x (ξ i) :=
        lt_of_le_of_ne (by rw [unsafeDist_def]; exact Metric.infDist_nonneg) (Ne.symm h0)
      have hle_max : unsafeDist a b d x (ξ i) ≤ max 0 (margin a b d ξ x i p) := by
        rw [unsafeDist_eq_inf'_max a b d ξ hb x i]
        exact Finset.inf'_le (fun q ↦ max 0 (margin a b d ξ x i q)) (Finset.mem_univ p)
      rcases le_total (margin a b d ξ x i p) 0 with hle0 | hge0
      · rw [max_eq_left hle0] at hle_max; linarith
      · rw [max_eq_right hge0] at hle_max; exact hle_max
    refine mem_exactMilpFeasibleSet_iff.mpr
      ⟨hxX, z, s, r, fun i ↦ Optimization.isBinary_ite _, hs0, hr0, hbudget, ?_, ?_⟩
    · intro i p
      by_cases h0 : unsafeDist a b d x (ξ i) = 0
      · have hz : z i = 1 := by simp [z, h0]
        rw [hz, mul_one]
        have hneg : -margin a b d ξ x i p ≤ M := (neg_le_abs _).trans (hM_bound x hxX i p)
        linarith [hsr_le i]
      · have hz : z i = 0 := by simp [z, h0]
        rw [hz, mul_zero, add_zero]
        exact (hsr_le i).trans (hdist_le_margin i p h0)
    · intro i
      by_cases h0 : unsafeDist a b d x (ξ i) = 0
      · have hz : z i = 1 := by simp [z, h0]
        rw [hz, sub_self, mul_zero]
        linarith [hsr_le i]
      · have hz : z i = 0 := by simp [z, h0]
        rw [hz, sub_zero, mul_one]
        exact (hsr_le i).trans
          ((hdist_le_margin i 0 h0).trans ((le_abs_self _).trans (hM_bound x hxX i 0)))
  · exact exactMilpFeasibleSet_subset_exactFeasibleSet X a b d ξ ε θ M

end ExactMILP

section ErratumOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {L N P : ℕ}

/-- Concrete counterexample showing that replacing `\inf_{P ∈ F_N(θ)} P(ξ ∈ S(x)) ≥ 1 - ε` by
`\sup_{P ∈ F_N(θ)} P(ξ ∈ S(x)) ≥ 1 - ε` (as misstated in `manuscript.tex`, eq. `eq:JCC:bilevel`)
is not equivalent to the 1-Wasserstein DRJCC `wdrjccFeasibleSet`. -/
theorem erratum_sup_jcc_not_equiv_wdrjcc :
    let a : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![0]
    let b : Fin 1 → StrongDual ℝ ℝ := ![ContinuousLinearMap.id ℝ ℝ]
    let d : Fin 1 → ℝ := ![-(1 / 2)]
    let ξ : Fin 2 → ℝ := ![0, 0]
    let x : EuclideanSpace ℝ (Fin 1) := 0
    (∃ P_meas ∈ ChanceConstrained.empiricalWassersteinBall 1 Set.univ ξ 1,
      1 - (1 / 4 : ℝ) ≤ P_meas.real (safetySet a b d x)) ∧
    x ∉ wdrjccFeasibleSet Set.univ a b d ξ (1 / 4) 1 := by
  intro a b d ξ x
  have hS : safetySet a b d x = Set.Ici (1 / 2 : ℝ) := by
    ext ζ
    simp only [mem_safetySet_iff, Set.mem_Ici, Fin.forall_fin_one, a, b, d, x,
      Matrix.cons_val_zero, ContinuousLinearMap.id_apply, inner_zero_right, sub_zero]
    constructor <;> intro h <;> linarith
  have hemp :
      (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure ℝ) = Measure.dirac (0 : ℝ) := by
    rw [ChanceConstrained.empiricalFiniteMeasure_eq_finiteProbMeasure (by decide : 0 < 2) ξ,
      finiteProbMeasure_def, Fin.sum_univ_two]
    simp only [ξ, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
    rw [← add_smul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  constructor
  · refine ⟨Measure.dirac (1 / 2 : ℝ), ?_, ?_⟩
    · refine ⟨inferInstance, by simp, ?_⟩
      rw [hemp, TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist, Real.dist_eq]
      norm_num
    · rw [hS, Measure.real_def, Measure.dirac_apply' _ measurableSet_Ici]
      norm_num
  · intro hx
    have hemp_mem : (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure ℝ) ∈
        ChanceConstrained.empiricalWassersteinBall 1 Set.univ ξ 1 :=
      ChanceConstrained.empiricalMeasure_mem_empiricalWassersteinBall 1 Set.univ ξ 1
        (by decide : 0 < 2) (fun _ ↦ Set.mem_univ _)
    have hle := (mem_wdrjccFeasibleSet_iff.mp hx).2 _ hemp_mem
    rw [hemp, hS, Measure.real_def, Measure.dirac_apply' _ measurableSet_Ici.compl] at hle
    norm_num at hle

/-- Sharp repair of eq. `eq:JCC:bilevel`: `x ∈ wdrjccFeasibleSet` holds if and only if
`x ∈ X` and `1 - ε ≤ P_meas.real (safetySet a b d x)` for every `P_meas` in the 1-Wasserstein
ambiguity ball (i.e. `\inf_{P ∈ F_N(θ)} P(ξ ∈ S(x)) ≥ 1 - ε`). -/
theorem inf_safety_iff_mem_wdrjccFeasibleSet [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : Set (EuclideanSpace ℝ (Fin L))}
    {a : Fin P → EuclideanSpace ℝ (Fin L)} {b : Fin P → StrongDual ℝ E}
    {d : Fin P → ℝ} {ξ : Fin N → E} {ε θ : ℝ} {x : EuclideanSpace ℝ (Fin L)} :
    x ∈ wdrjccFeasibleSet X a b d ξ ε θ ↔
      x ∈ X ∧ ∀ P_meas ∈ ChanceConstrained.empiricalWassersteinBall 1 Set.univ ξ θ,
        1 - ε ≤ P_meas.real (safetySet a b d x) := by
  simp only [mem_wdrjccFeasibleSet_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun P_meas hP ↦ ?_
  have : IsProbabilityMeasure P_meas := hP.1
  rw [measureReal_compl (isClosed_safetySet a b d x).measurableSet, probReal_univ]
  constructor <;> intro h <;> linarith

end ErratumOne

section NonVacuity

/-- Non-vacuity witness on `ℝ²` (`L = 2`, `N = 3`, `P = 2`, `ε = 1 / 2`, `θ = 1 / 4`):
`exactFeasibleSet = exactStrenFeasibleSet`, and this common feasible set is nonempty and a proper
subset of `Set.univ`. -/
theorem exactStrenFeasibleSet_nonempty_witness :
    let a : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun p ↦ EuclideanSpace.single p (1 : ℝ)
    let b : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
      fun p ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)))
        (EuclideanSpace.single p (1 : ℝ))
    let d : Fin 2 → ℝ := fun _ ↦ 1
    let ξ : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![2, 2], WithLp.toLp 2 ![3, 3]]
    have hN : 0 < 3 := by decide
    have hε : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
    exactFeasibleSet Set.univ a b d ξ (1 / 2) (1 / 4) =
      exactStrenFeasibleSet hN hε Set.univ a b d ξ (1 / 4) ∧
    (exactStrenFeasibleSet hN hε Set.univ a b d ξ (1 / 4)).Nonempty ∧
    exactStrenFeasibleSet hN hε Set.univ a b d ξ (1 / 4) ≠ Set.univ := by
  intro a b d ξ hN hε
  have hb_norm : ∀ p : Fin 2, ‖b p‖ = 1 := fun p ↦ by
    simp [b, EuclideanSpace.single, PiLp.norm_single]
  have hb_ne : ∀ p : Fin 2, b p ≠ 0 := fun p h0 ↦ by
    have h1 := hb_norm p
    rw [h0, norm_zero] at h1
    norm_num at h1
  have heq :
      exactFeasibleSet Set.univ a b d ξ (1 / 2) (1 / 4) =
        exactStrenFeasibleSet hN hε Set.univ a b d ξ (1 / 4) :=
    theorem1_exactFeasibleSet_eq_exactStrenFeasibleSet hN hε (by norm_num) Set.univ a b d ξ hb_ne
  have hmargin_eval :
      ∀ (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) (p : Fin 2),
        margin a b d ξ x i p = (ξ i).ofLp p + 1 - x.ofLp p := by
    intro x i p
    rw [margin_apply, hb_norm p, div_one]
    simp [a, b, d, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  refine ⟨heq, ?_, ?_⟩
  · rw [← heq]
    refine ⟨WithLp.toLp 2 ![1, 1], mem_exactFeasibleSet_iff.mpr
      ⟨Set.mem_univ _, 2, ![1, 0, 0], by norm_num, ?_, ?_, ?_⟩⟩
    · intro i
      fin_cases i <;> norm_num
    · rw [Fin.sum_univ_three]
      norm_num
    · intro i p
      rw [hmargin_eval]
      fin_cases i <;> fin_cases p <;> simp [ξ] <;> norm_num
  · intro huniv
    have hout : WithLp.toLp 2 ![10, 10] ∈ exactFeasibleSet Set.univ a b d ξ (1 / 2) (1 / 4) := by
      rw [heq, huniv]
      exact Set.mem_univ _
    rcases mem_exactFeasibleSet_iff.mp hout with ⟨_, s, r, hs0, _, hbudget, hmargin⟩
    have hsr : ∀ i : Fin 3, s ≤ r i := by
      intro i
      have hi := hmargin i 0
      rw [hmargin_eval] at hi
      fin_cases i <;> simp [ξ] at hi <;> norm_num at hi <;> simpa using hi
    have hsum : 3 * s ≤ ∑ i : Fin 3, r i := by
      rw [Fin.sum_univ_three]
      linarith [hsr 0, hsr 1, hsr 2]
    linarith

end NonVacuity

end Papers.arxiv_2505_11273

end
